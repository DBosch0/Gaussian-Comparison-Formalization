/-
**`thm:convex` for margin losses `ℓ(z; y) = φ(y z)` with binary labels `y ∈ {±1}`, including logistic regression.**

With binary labels `y_i = sgn (b_i) ∈ {±1}` (`b_i : Bool`), the regularised margin loss
`ℓ_δ(z; y_i) = φ(y_i z) + (δ/2) z² = φ_δ(y_i z)` has Fenchel conjugate `ψ_δ(y_i v)`, so the `L`-row BEN action
is the binary sign flip `sideLMargin := (sideL H hT hμ).signFlip 0` (`Frozen/SignFlip`).

Under `X̃_{ij} = y_i X_{ij}` (`toZeroΩ`):
* the margin-loss gradient flow of `Σ_i φ(y_i (Xw)_i) + Σ_j r(w_j)` equals the `ξ = 0` residual-loss gradient flow
  for `X̃`, with dual variable `v_i = y_i ṽ_i` (`isGFMargin_iff`, `dualVMargin_eq`);
* the Galerkin saddle `(y_L, y_R)` of `sideLMargin` transforms to `(fun i => y_i • y_L i, y_R)`, which solves the
  `ξ = 0` Galerkin equations for `X̃` (`crit_signFlip`), so `lem:galerkin` and `lem:gfstab` transfer with identical
  normalised `L²` norms and error rates (`GalFamM.rate4M`);
* `G ↦ (y_i G_{ij})` is measure-preserving on `gaussPi` for every fixed `y` (`mp_signMat`).

Main results:
* **`convex_margin_core`**: `thm:convex` for any uniformly continuous observable (`UCObs`) of `(y, (v, v), (w, −w))`;
* **`convex_margin_a`**: `thm:convex` class (a) (`UCW2 Φ`) for margin losses with i.i.d. binary labels;
* **`convex_margin_corr`**: correlation functions `p⁻¹ w(t)·w(t')` and `n⁻¹ v(t)·v(t')` in `L²((0,T)²)`;
* **`convex_logistic_a`**: explicit instantiation for the logistic loss `log(1 + e^{-yz})` with `r ≡ 0` (or any `LossHyp r`);
* **`convex_margin_det_R`**: deterministic (conditioned) binary labels `y : ∀ n, Fin (N n) → Bool` for any `R`-side
  class (a) observable `Φ(μ̂^R)`.
-/
import FrozenCGMT.Frozen.SignFlip
import FrozenCGMT.Convex.Logistic
import FrozenCGMT.Convex.ClassA
import FrozenCGMT.W2.JointS

open MeasureTheory RealInnerProductSpace Filter Topology ProbabilityTheory Set
  FrozenCGMT.Bridge FrozenCGMT.Gauss FrozenCGMT.BENP
open scoped ENNReal NNReal

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option linter.style.haveILetI false
set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000

namespace FrozenCGMT.BENRow

/-! ### Common space for binary labels and Gaussian matrices -/

section SpaceM

variable (ι κ : Type*) [Fintype ι] [Fintype κ]

/-- Binary labels and Gaussian matrix. -/
abbrev Ωm := (ι → Bool) × (ι × κ → ℝ)

/-- Their law. -/
noncomputable abbrev PMarg (PY : Measure Bool) : Measure (Ωm ι κ) :=
  (Measure.pi fun _ : ι => PY).prod (Measure.pi fun _ : ι × κ => gaussianReal 0 1)

variable {ι κ}

/-- `X = G/√p` on `Ωm`. -/
noncomputable def XmM (ω : Ωm ι κ) (i : ι) (j : κ) : ℝ := (Real.sqrt (Fintype.card κ))⁻¹ * ω.2 (i, j)

/-- Row sign flip `G ↦ (y_i G_{ij})`. -/
def signMat (y : ι → Bool) (G : ι × κ → ℝ) : ι × κ → ℝ := fun ij => sgn (y ij.1) * G ij

/-- Reduction `(y, G) ↦ (0, signMat y G)` into `Ωc`. -/
def toZeroΩ (ω : Ωm ι κ) : Ωc ι κ := (fun _ => 0, signMat ω.1 ω.2)

lemma Xm_toZeroΩ (ω : Ωm ι κ) (i : ι) (j : κ) : Xm (toZeroΩ ω) i j = sgn (ω.1 i) * XmM ω i j := by
  simp only [Xm, toZeroΩ, signMat, XmM]; ring

lemma continuous_signMat (y : ι → Bool) : Continuous (signMat (κ := κ) y) :=
  continuous_pi fun ij => continuous_const.mul (continuous_apply ij)

lemma continuous_toZeroΩ : Continuous (toZeroΩ (ι := ι) (κ := κ)) :=
  continuous_const.prodMk (continuous_pi fun ij =>
    (continuous_sgn.comp ((continuous_apply ij.1).comp continuous_fst)).mul
      ((continuous_apply ij).comp continuous_snd))

/-- Multiplying a standard normal by `±1` preserves its law. -/
lemma mp_sgn_mul (b : Bool) : MeasurePreserving (fun x : ℝ => sgn b * x) (gaussianReal 0 1) (gaussianReal 0 1) := by
  refine ⟨(continuous_const.mul continuous_id).measurable, ?_⟩
  rw [gaussianReal_map_const_mul]
  simp [sgn_sq]

/-- For every fixed binary label vector `y`, `G ↦ signMat y G` preserves the Gaussian matrix law. -/
theorem mp_signMat (y : ι → Bool) :
    MeasurePreserving (signMat (κ := κ) y)
      (Measure.pi fun _ : ι × κ => gaussianReal 0 1)
      (Measure.pi fun _ : ι × κ => gaussianReal 0 1) :=
  MeasureTheory.measurePreserving_pi (fun _ : ι × κ => gaussianReal 0 1)
    (fun _ : ι × κ => gaussianReal 0 1) (fun ij => mp_sgn_mul (y ij.1))

private lemma ae_eq_zero_pi_dirac (ι : Type*) [Fintype ι] :
    ∀ᵐ y ∂(Measure.pi fun _ : ι => Measure.dirac (0 : ℝ)), y = fun _ => 0 := by
  have hi : ∀ i : ι, ∀ᵐ y ∂(Measure.pi fun _ : ι => Measure.dirac (0 : ℝ)), y i = 0 := fun i => by
    have hmp := measurePreserving_eval (fun _ : ι => Measure.dirac (0 : ℝ)) i
    have h0 : ∀ᵐ x : ℝ ∂(Measure.dirac (0 : ℝ)), x = 0 := (ae_dirac_iff (measurableSet_singleton 0)).2 rfl
    exact hmp.quasiMeasurePreserving.ae h0
  filter_upwards [ae_all_iff.2 hi] with y hy
  exact funext hy

/-- `toZeroΩ` is measure-preserving from `PMarg ι κ PY` to `Pc ι κ (Measure.dirac 0)`. -/
theorem mp_toZeroΩ (PY : Measure Bool) [IsProbabilityMeasure PY] :
    MeasurePreserving (toZeroΩ (ι := ι) (κ := κ)) (PMarg ι κ PY) (Pc ι κ (Measure.dirac 0)) := by
  refine ⟨continuous_toZeroΩ.measurable, ?_⟩
  ext s hs
  rw [Measure.map_apply continuous_toZeroΩ.measurable hs]
  rw [PMarg, Pc, Measure.prod_apply (hs.preimage continuous_toZeroΩ.measurable), Measure.prod_apply hs]
  have hfib : ∀ y : ι → Bool,
      (Measure.pi fun _ : ι × κ => gaussianReal 0 1) (Prod.mk y ⁻¹' (toZeroΩ ⁻¹' s)) =
      (Measure.pi fun _ : ι × κ => gaussianReal 0 1) (Prod.mk (fun _ : ι => (0 : ℝ)) ⁻¹' s) := fun y => by
    have heq : Prod.mk y ⁻¹' (toZeroΩ ⁻¹' s) =
        signMat y ⁻¹' (Prod.mk (fun _ : ι => (0 : ℝ)) ⁻¹' s) := rfl
    rw [heq]
    exact (mp_signMat y).measure_preimage (hs.preimage measurable_prodMk_left).nullMeasurableSet
  simp_rw [hfib, lintegral_const, measure_univ, mul_one]
  have hcongr : ∫⁻ x, (Measure.pi fun _ : ι × κ => gaussianReal 0 1) (Prod.mk x ⁻¹' s)
      ∂(Measure.pi fun _ : ι => Measure.dirac (0 : ℝ)) =
      ∫⁻ _, (Measure.pi fun _ : ι × κ => gaussianReal 0 1) (Prod.mk (fun _ : ι => (0 : ℝ)) ⁻¹' s)
      ∂(Measure.pi fun _ : ι => Measure.dirac (0 : ℝ)) := by
    refine lintegral_congr_ae ?_
    filter_upwards [ae_eq_zero_pi_dirac ι] with y hy
    rw [hy]
  rw [hcongr, lintegral_const, measure_univ, mul_one]

/-- `OpB` is invariant under row sign flips. -/
lemma opB_toZeroΩ_iff (ω : Ωm ι κ) (s : ℝ) : OpB (Xm (toZeroΩ ω)) s ↔ OpB (XmM ω) s := by
  constructor
  · intro h u x
    have h1 := h (fun i => sgn (ω.1 i) * u i) x
    have eb : BENP.bil (Xm (toZeroΩ ω)) (fun i => sgn (ω.1 i) * u i) x = BENP.bil (XmM ω) u x := by
      unfold BENP.bil
      refine Finset.sum_congr rfl fun i _ => ?_
      have hs : ∑ j, Xm (toZeroΩ ω) i j * x j = sgn (ω.1 i) * ∑ j, XmM ω i j * x j := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Xm_toZeroΩ]; ring
      rw [hs]
      calc sgn (ω.1 i) * u i * (sgn (ω.1 i) * ∑ j, XmM ω i j * x j)
          = (sgn (ω.1 i) * sgn (ω.1 i)) * (u i * ∑ j, XmM ω i j * x j) := by ring
        _ = u i * ∑ j, XmM ω i j * x j := by rw [sgn_mul_self, one_mul]
    have eu : ∑ i, (sgn (ω.1 i) * u i) ^ 2 = ∑ i, u i ^ 2 :=
      Finset.sum_congr rfl fun i _ => by rw [mul_pow, sgn_sq, one_mul]
    rw [eb, eu] at h1
    exact h1
  · intro h u x
    have h1 := h (fun i => sgn (ω.1 i) * u i) x
    have eb : BENP.bil (Xm (toZeroΩ ω)) u x = BENP.bil (XmM ω) (fun i => sgn (ω.1 i) * u i) x := by
      unfold BENP.bil
      refine Finset.sum_congr rfl fun i _ => ?_
      have hs : ∑ j, Xm (toZeroΩ ω) i j * x j = sgn (ω.1 i) * ∑ j, XmM ω i j * x j := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Xm_toZeroΩ]; ring
      rw [hs]; ring
    have eu : ∑ i, (sgn (ω.1 i) * u i) ^ 2 = ∑ i, u i ^ 2 :=
      Finset.sum_congr rfl fun i _ => by rw [mul_pow, sgn_sq, one_mul]
    rw [eb, ← eu]
    exact h1

/-- **`‖X‖ ≤ √α + 2` with probability `→ 1`** on `Ωm`. -/
theorem opBM_tendsto {α : ℝ} (hα : 0 < α) (N M : ℕ → ℕ) (hNM : ∀ n, (N n : ℝ) = α * M n)
    (hM : Tendsto M atTop atTop) (PY : Measure Bool) [IsProbabilityMeasure PY] :
    Tendsto (fun n => (PMarg (Fin (N n)) (Fin (M n)) PY).real {ω | ¬ OpB (XmM ω) (Real.sqrt α + 2)})
      atTop (𝓝 0) := by
  have h0 := opB_tendsto hα N M hNM hM (Measure.dirac (0:ℝ))
  refine h0.congr fun n => ?_
  have hset : {ω : Ωm (Fin (N n)) (Fin (M n)) | ¬ OpB (XmM ω) (Real.sqrt α + 2)} =
      toZeroΩ ⁻¹' {ω : Ωc (Fin (N n)) (Fin (M n)) | ¬ OpB (Xm ω) (Real.sqrt α + 2)} := by
    ext ω; simp only [Set.mem_preimage, Set.mem_ofPred_eq, opB_toZeroΩ_iff]
  rw [hset]
  have hm : MeasurableSet {ω : Ωc (Fin (N n)) (Fin (M n)) | ¬ OpB (Xm ω) (Real.sqrt α + 2)} := by
    have : {ω : Ωc (Fin (N n)) (Fin (M n)) | ¬ OpB (Xm ω) (Real.sqrt α + 2)} =
        (⋂ u : Fin (N n) → ℝ, ⋂ x : Fin (M n) → ℝ,
          {ω : Ωc (Fin (N n)) (Fin (M n)) | BENP.bil (Xm ω) u x ^ 2 ≤
            (Real.sqrt α + 2) ^ 2 * (∑ i, u i ^ 2) * ∑ j, x j ^ 2})ᶜ := by
      ext ω; simp [OpB]
    -- Use `IsClosed` directly via continuity of `OpB`? Better: `measureReal_preimage_eq` via `MeasurePreserving`?
    -- Wait: `MeasurePreserving.measure_preimage` needs `NullMeasurableSet`, let's use `IsClosed` of `OpB`!
    rw [this]
    refine MeasurableSet.compl (IsClosed.measurableSet (isClosed_iInter fun u => isClosed_iInter fun x => ?_))
    have hbil : Continuous fun ω : Ωc (Fin (N n)) (Fin (M n)) => BENP.bil (Xm ω) u x := by
      unfold BENP.bil Xm
      fun_prop
    exact isClosed_le (hbil.pow 2) continuous_const
  rw [measureReal_def, measureReal_def, (mp_toZeroΩ PY).measure_preimage hm.nullMeasurableSet]

section SpaceModel

variable {K : Type*} [Fintype K] [DecidableEq K] [DecidableEq ι] [DecidableEq κ]

/-- Projection from the model Gaussian space to `Ωm`. -/
noncomputable def TmM (ω : ((ι → Bool) × (κ → Unit)) × (Fin (NC ι κ K + 1) → ℝ)) : Ωm ι κ :=
  (ω.1.1, fun ij => ω.2 (eC.symm (Sum.inl ij)))

/-- Section of `TmM` with zero source coordinates. -/
noncomputable def SmM (ω : Ωm ι κ) : ((ι → Bool) × (κ → Unit)) × (Fin (NC ι κ K + 1) → ℝ) :=
  ((ω.1, fun _ => ()), fun c => Sum.elim ω.2 (fun _ => 0) (eC c))

lemma continuous_SmM : Continuous (SmM (ι := ι) (κ := κ) (K := K)) := by
  refine (continuous_fst.prodMk continuous_const).prodMk (continuous_pi fun c => ?_)
  rcases h : (eC (ι := ι) (κ := κ) (K := K) c) with ij | l
  · simp only [Sum.elim_inl]; exact (continuous_apply ij).comp continuous_snd
  · simp only [Sum.elim_inr]; exact continuous_const

theorem mp_TM (PY : Measure Bool) [IsProbabilityMeasure PY] :
    MeasurePreserving (TmM (ι := ι) (κ := κ) (K := K))
      (((Measure.pi fun _ : ι => PY).prod (Measure.pi fun _ : κ => Measure.dirac ())).prod
        (gaussPi (NC ι κ K + 1))) (PMarg ι κ PY) := by
  have h1 : MeasurePreserving (Prod.fst : (ι → Bool) × (κ → Unit) → (ι → Bool))
      ((Measure.pi fun _ : ι => PY).prod (Measure.pi fun _ : κ => Measure.dirac ()))
      (Measure.pi fun _ : ι => PY) := measurePreserving_fst
  have h2 := mp_comp (e := fun ij : ι × κ => (eC (ι := ι) (κ := κ) (K := K)).symm (Sum.inl ij))
    (fun a b h => Sum.inl_injective ((eC (ι := ι) (κ := κ) (K := K)).symm.injective h))
  exact h1.prod h2

/-- Transfer of events from the model space to `Ωm`. -/
theorem transferM (PY : Measure Bool) [IsProbabilityMeasure PY]
    {Z : ((ι → Bool) × (κ → Unit)) × (Fin (NC ι κ K + 1) → ℝ) → ℝ} (hZ : Continuous Z)
    (hinv : ∀ ω, Z (SmM (TmM ω)) = Z ω) (c t : ℝ) :
    PMarg ι κ PY {ω | t ≤ |Z (SmM ω) - c|} =
      (((Measure.pi fun _ : ι => PY).prod (Measure.pi fun _ : κ => Measure.dirac ())).prod
        (gaussPi (NC ι κ K + 1))) {ω | t ≤ |Z ω - c|} := by
  have hm : MeasurableSet {ω : Ωm ι κ | t ≤ |Z (SmM ω) - c|} :=
    (isClosed_le continuous_const ((hZ.comp continuous_SmM).sub continuous_const).abs).measurableSet
  rw [← (mp_TM (K := K) PY).measure_preimage hm.nullMeasurableSet]
  congr 1; ext ω; simp only [Set.mem_preimage, Set.mem_ofPred_eq, hinv]

end SpaceModel

end SpaceM

/-! ### Margin-loss gradient flow -/

section FlowM

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Dual variable `v_i = y_i φ'(y_i (Xw)_i)` for a margin loss `φ(y z)`. -/
noncomputable def dualVMargin (X : ι → κ → ℝ) (lp : ℝ → ℝ) (y : ι → Bool)
    (w : EuclideanSpace ℝ κ) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 fun i => sgn (y i) * lp (sgn (y i) * ∑ j, X i j * w j)

/-- Gradient `∇_w [Σ_i φ(y_i (Xw)_i) + Σ_j r(w_j)]`. -/
noncomputable def gradFMargin (X : ι → κ → ℝ) (lp rp : ℝ → ℝ) (y : ι → Bool)
    (w : EuclideanSpace ℝ κ) : EuclideanSpace ℝ κ :=
  WithLp.toLp 2 fun j => (∑ i, X i j * dualVMargin X lp y w i) + rp (w j)

/-- Gradient flow from `0` for the margin-loss objective. -/
def IsGFMargin (X : ι → κ → ℝ) (lp rp : ℝ → ℝ) (y : ι → Bool)
    (γ : ℝ → EuclideanSpace ℝ κ) : Prop :=
  γ 0 = 0 ∧ ∀ t, HasDerivAt γ (-gradFMargin X lp rp y (γ t)) t

lemma dualVMargin_eq (ω : Ωm ι κ) (lp : ℝ → ℝ) (w : EuclideanSpace ℝ κ) (i : ι) :
    dualVMargin (XmM ω) lp ω.1 w i = sgn (ω.1 i) * dualV (Xm (toZeroΩ ω)) lp 0 w i := by
  simp only [dualVMargin, dualV, Pi.zero_apply, sub_zero]
  congr 2
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [Xm_toZeroΩ]; ring

lemma gradFMargin_eq (ω : Ωm ι κ) (lp rp : ℝ → ℝ) (w : EuclideanSpace ℝ κ) :
    gradFMargin (XmM ω) lp rp ω.1 w = gradF (Xm (toZeroΩ ω)) lp rp 0 w := by
  ext j
  show (∑ i, XmM ω i j * dualVMargin (XmM ω) lp ω.1 w i) + rp (w j) =
    (∑ i, Xm (toZeroΩ ω) i j * dualV (Xm (toZeroΩ ω)) lp 0 w i) + rp (w j)
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [dualVMargin_eq, Xm_toZeroΩ]; ring

/-- **The margin-loss gradient flow for `(y, X)` equals the `ξ = 0` residual-loss gradient flow for `X̃ = D_y X`.** -/
theorem isGFMargin_iff (ω : Ωm ι κ) (lp rp : ℝ → ℝ) (γ : ℝ → EuclideanSpace ℝ κ) :
    IsGFMargin (XmM ω) lp rp ω.1 γ ↔ IsGF (Xm (toZeroΩ ω)) lp rp 0 γ := by
  constructor
  · rintro ⟨h0, h1⟩
    exact ⟨h0, fun t => by simpa only [gradFMargin_eq] using h1 t⟩
  · rintro ⟨h0, h1⟩
    exact ⟨h0, fun t => by simpa only [gradFMargin_eq] using h1 t⟩

lemma IsGFMargin.cont {X : ι → κ → ℝ} {lp rp : ℝ → ℝ} {y : ι → Bool} {γ : ℝ → EuclideanSpace ℝ κ}
    (h : IsGFMargin X lp rp y γ) : Continuous γ :=
  continuous_iff_continuousAt.2 fun t => (h.2 t).continuousAt

/-- **The margin-loss gradient flow exists** for any `LossHyp` `l`, `r`. -/
theorem gf0_margin_exists {l r : ℝ → ℝ} {A B₃ B₄ L C₃ C₄ : ℝ} (Hl : LossHyp l A B₃ B₄)
    (Hr : LossHyp r L C₃ C₄) (ω : Ωm ι κ) :
    ∃ γ, IsGFMargin (XmM ω) (iteratedDeriv 1 l) (iteratedDeriv 1 r) ω.1 γ := by
  obtain ⟨γ, hγ⟩ := gf0_exists Hl Hr (Xm (toZeroΩ ω)) 0
  exact ⟨γ, (isGFMargin_iff ω _ _ γ).2 hγ⟩

lemma cont_dualMargin {lp : ℝ → ℝ} (hlp : ContDiff ℝ 1 lp) (ω : Ωm ι κ) {γ : ℝ → EuclideanSpace ℝ κ}
    (hγ : Continuous γ) : Continuous fun t => dualVMargin (XmM ω) lp ω.1 (γ t) := by
  have hc := cont_dual (X := Xm (toZeroΩ ω)) hlp 0 hγ
  have hpi : Continuous fun t => (EuclideanSpace.equiv ι ℝ).symm
      (fun i => sgn (ω.1 i) * dualV (Xm (toZeroΩ ω)) lp 0 (γ t) i) :=
    (EuclideanSpace.equiv ι ℝ).symm.continuous.comp
      (continuous_pi fun i => continuous_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp hc))
  refine hpi.congr fun t => ?_
  ext i
  exact (dualVMargin_eq ω lp (γ t) i).symm

/-- `trL` of the margin-loss dual variable is the sign flip of `trL` for `toZeroΩ ω`. -/
lemma trL_margin_eq {T : ℝ} (hT : 0 < T) {lp : ℝ → ℝ} (hlp : ContDiff ℝ 1 lp) (ω : Ωm ι κ)
    {γ : ℝ → EuclideanSpace ℝ κ} (hγ : Continuous γ) (i : ι) :
    trL hT (cont_dualMargin hlp ω hγ) i =
      sgn (ω.1 i) • trL hT (cont_dual (X := Xm (toZeroΩ ω)) hlp 0 hγ) i := by
  have h1 : trW hT (cont_dualMargin hlp ω hγ) i =
      sgn (ω.1 i) • trW hT (cont_dual (X := Xm (toZeroΩ ω)) hlp 0 hγ) i := by
    have hm1 := memLp_cont hT ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp (cont_dualMargin hlp ω hγ)).continuousOn
    have hm2 := memLp_cont hT ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp
      (cont_dual (X := Xm (toZeroΩ ω)) hlp 0 hγ)).continuousOn
    show hm1.toLp _ = sgn (ω.1 i) • hm2.toLp _
    rw [← MemLp.toLp_const_smul]
    exact MemLp.toLp_congr _ _ (Eventually.of_forall fun t => dualVMargin_eq ω lp (γ t) i)
  exact Prod.ext h1 h1

end FlowM

/-! ### Margin-loss BEN row problem and Galerkin family -/

section MarginRow

variable {Kg : ℕ}

/-- The `L`-row problem for a margin loss with binary labels `Bool`: `f(b; y) = f^L(0; sgn b • y)`. -/
noncomputable def sideLMargin {ψ : ℝ → ℝ} {A κ' B₃ B₄ T μ : ℝ} (H : PsiHyp ψ A κ' B₃ B₄)
    (hT : 0 < T) (hμ : 0 < μ) : RowSide Bool (Fin Kg ⊕ Fin Kg) :=
  (sideL H hT hμ).signFlip 0

lemma sideLMargin_g {ψ : ℝ → ℝ} {A κ' B₃ B₄ T μ : ℝ} (H : PsiHyp ψ A κ' B₃ B₄)
    (hT : 0 < T) (hμ : 0 < μ) (b : Bool) (y : EuclideanSpace ℝ (Fin Kg ⊕ Fin Kg)) :
    (sideLMargin H hT hμ).g b y = sgn b • gL ψ T 0 (sgn b • y) := rfl

/-- The Galerkin saddle of a margin-loss model at `s = 1`. -/
noncomputable def sadM {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {Q : Est.Consts ι κ} {FL : RowSide Bool (Fin Kg ⊕ Fin Kg)} {FR : RowSide Unit (Fin Kg ⊕ Fin Kg)}
    {PY : Measure Bool} {PR : Measure Unit} (S : PopSol Q FL FR PY PR) (H : PopHyp Q FL FR PY PR)
    (ω : ((ι → Bool) × (κ → Unit)) × (Fin (NC ι κ (Fin Kg ⊕ Fin Kg) + 1) → ℝ)) :
    EuclideanSpace ℝ ((ι ⊕ κ) × (Fin Kg ⊕ Fin Kg)) :=
  (S.mdl H ω.1.1 ω.1.2).X (Frozen.Core.thS 1 ω.2)

lemma sadM_inv {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {Q : Est.Consts ι κ} {FL : RowSide Bool (Fin Kg ⊕ Fin Kg)} {FR : RowSide Unit (Fin Kg ⊕ Fin Kg)}
    {PY : Measure Bool} {PR : Measure Unit} (S : PopSol Q FL FR PY PR) (H : PopHyp Q FL FR PY PR)
    (ω : ((ι → Bool) × (κ → Unit)) × (Fin (NC ι κ (Fin Kg ⊕ Fin Kg) + 1) → ℝ)) :
    sadM S H (SmM (TmM ω)) = sadM S H ω := by
  have e1 : (SmM (TmM ω)).1 = ω.1 := Prod.ext rfl (funext fun _ => rfl)
  unfold sadM
  rw [e1]
  refine X_block (S.mdl H ω.1.1 ω.1.2) _ _ fun c => ?_
  rcases h : (eC (ι := ι) (κ := κ) (K := Fin Kg ⊕ Fin Kg) c) with ij | l
  · right
    have : eC.symm (Sum.inl ij) = c := by rw [← h, Equiv.symm_apply_apply]
    simp only [SmM, TmM, h, Sum.elim_inl, this]
  · left
    show RowData.Mc c = 0
    simp [RowData.Mc, h]

lemma continuous_sadM {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {Q : Est.Consts ι κ} {FL : RowSide Bool (Fin Kg ⊕ Fin Kg)} {FR : RowSide Unit (Fin Kg ⊕ Fin Kg)}
    {PY : Measure Bool} {PR : Measure Unit} (S : PopSol Q FL FR PY PR) (H : PopHyp Q FL FR PY PR) :
    Continuous (sadM S H) := by
  have h := (S.family H (fun _ => false, fun _ => ())).continuous_X
  have h2 := h.comp (continuous_fst.prodMk ((continuous_thS 1).comp continuous_snd))
  exact h2

/-- The saddle at `s = 1` solves the margin-loss Galerkin row equations. -/
theorem crit_modelM {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {Q : Est.Consts ι κ} {FL : RowSide Bool (Fin Kg ⊕ Fin Kg)} {FR : RowSide Unit (Fin Kg ⊕ Fin Kg)}
    {PY : Measure Bool} {PR : Measure Unit} (S : PopSol Q FL FR PY PR) (H : PopHyp Q FL FR PY PR)
    (ω : ((ι → Bool) × (κ → Unit)) × (Fin (NC ι κ (Fin Kg ⊕ Fin Kg) + 1) → ℝ)) :
    Crit (XmM (TmM ω)) (fun i => FL.g (ω.1.1 i)) (FR.g ())
      (fun i => rowL (Sum.inl i) (sadM S H ω)) (fun j => rowL (Sum.inr j) (sadM S H ω)) := by
  set z := sadM S H ω
  have h := ((S.mdl H ω.1.1 ω.1.2).X_spec (Frozen.Core.thS 1 ω.2)).1
  have h' : (∑ c, ω.2 c • RowData.Mc c z) + (H.rowData ω.1.1 ω.1.2).gf z = 0 := by
    have : (S.mdl H ω.1.1 ω.1.2).gradΩ (Frozen.Core.thS 1 ω.2) z =
        (∑ c, ω.2 c • RowData.Mc c z) + (H.rowData ω.1.1 ω.1.2).gf z := by
      simp only [Frozen.Data.gradΩ, th1]
      simp only [one_mul, zero_mul, zero_smul, Finset.sum_const_zero, add_zero]
      norm_num; rfl
    rw [← this]; exact h
  have hsum : ∑ c, ω.2 c • RowData.Mc c z =
      ∑ ij : ι × κ, (XmM (TmM ω) ij.1 ij.2) • clm (Est.Emat (K := Fin Kg ⊕ Fin Kg) ij.1 ij.2) z := by
    rw [← (eC (ι := ι) (κ := κ) (K := Fin Kg ⊕ Fin Kg)).symm.sum_comp, Fintype.sum_sum_type]
    have z2 : ∀ l, ω.2 (eC.symm (Sum.inr l)) • RowData.Mc (eC.symm (Sum.inr l)) z = 0 := fun l => by
      simp [RowData.Mc]
    rw [Finset.sum_eq_zero fun l _ => z2 l, add_zero]
    refine Finset.sum_congr rfl fun ij _ => ?_
    simp only [RowData.Mc, Equiv.apply_symm_apply, Sum.elim_inl, RowData.clm_smul',
      ContinuousLinearMap.smul_apply, smul_smul, XmM, TmM]
    congr 1; ring
  rw [hsum] at h'
  constructor
  · intro i
    have hr := congrArg (rowL (Sum.inl i)) h'
    rw [map_add, map_sum, map_zero, RowBase.rowL_gf, Fintype.sum_prod_type] at hr
    simp only [map_smul, rowL_clm_E] at hr
    rw [Finset.sum_eq_single i (fun i' _ hi => by
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [if_neg (by simpa using Ne.symm hi), if_neg Sum.inl_ne_inr, smul_zero]) (by simp)] at hr
    simp at hr; exact hr
  · intro j
    have hr := congrArg (rowL (Sum.inr j)) h'
    rw [map_add, map_sum, map_zero, RowBase.rowL_gf, Fintype.sum_prod_type] at hr
    simp only [map_smul, rowL_clm_E] at hr
    have e : ∀ i : ι, (∑ j' : κ, XmM (TmM ω) i j' • (if (Sum.inr j : ι ⊕ κ) = Sum.inl i then rowL (Sum.inr j') z
        else if (Sum.inr j : ι ⊕ κ) = Sum.inr j' then rowL (Sum.inl i) z else 0)) =
        XmM (TmM ω) i j • rowL (Sum.inl i) z := fun i => by
      rw [Finset.sum_eq_single j (fun j' _ hj => by
        rw [if_neg Sum.inr_ne_inl, if_neg (by simpa using Ne.symm hj), smul_zero]) (by simp)]
      simp
    simp only [e] at hr; exact hr

/-- **Sign-flip equivalence for the Galerkin row equations**: `(y_L, y_R)` solves the margin-loss equations for `(y, X)`
iff `(fun i => sgn (y i) • y_L i, y_R)` solves the `ξ = 0` equations for `X̃ = D_y X`. -/
theorem crit_signFlip {ι κ : Type*} [Fintype ι] [Fintype κ] (ω : Ωm ι κ) {ψ : ℝ → ℝ} {T : ℝ}
    {gR : EuclideanSpace ℝ (Fin Kg ⊕ Fin Kg) → EuclideanSpace ℝ (Fin Kg ⊕ Fin Kg)}
    {yL : ι → EuclideanSpace ℝ (Fin Kg ⊕ Fin Kg)} {yR : κ → EuclideanSpace ℝ (Fin Kg ⊕ Fin Kg)}
    (h : Crit (XmM ω) (fun i y => sgn (ω.1 i) • gL ψ T 0 (sgn (ω.1 i) • y)) gR yL yR) :
    Crit (Xm (toZeroΩ ω)) (fun _ => gL ψ T 0) gR (fun i => sgn (ω.1 i) • yL i) yR := by
  constructor
  · intro i
    have hi := congrArg (fun v => sgn (ω.1 i) • v) (h.1 i)
    simp only [smul_add, smul_zero, Finset.smul_sum, smul_smul, sgn_mul_self, one_smul] at hi
    refine Eq.trans ?_ hi
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Xm_toZeroΩ]
  · intro j
    have hj := h.2 j
    refine Eq.trans ?_ hj
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Xm_toZeroΩ, smul_smul]
    congr 1
    rw [mul_assoc, mul_comm (XmM ω i j), ← mul_assoc, sgn_mul_self, one_mul]

end MarginRow

/-! ### Margin-loss Galerkin family -/

/-- **Margin-loss Galerkin problems at all dimensions and sizes**, with their population fixed points. -/
structure GalFamM (ψ r' : ℝ → ℝ) (T α : ℝ) (PY : Measure Bool) (N M : ℕ → ℕ) where
  Q : ℕ → ∀ n, Est.Consts (Fin (N n)) (Fin (M n))
  same : ∀ K n, SameScalars (Q K n) (Q K 0)
  hα : ∀ K, (Q K 0).α = α
  FL : ∀ K, RowSide Bool (Fin (K + 1) ⊕ Fin (K + 1))
  FR : ∀ K, RowSide Unit (Fin (K + 1) ⊕ Fin (K + 1))
  H : ∀ K, PopHyp (Q K 0) (FL K) (FR K) PY (Measure.dirac ())
  S : ∀ K, PopSol (Q K 0) (FL K) (FR K) PY (Measure.dirac ())
  hgL : ∀ K b y, (FL K).g b y = sgn b • gL ψ T 0 (sgn b • y)
  hgR : ∀ K, RPair T ((FR K).g ()) r'
  h4L : ∀ K, Integrable (fun b => ‖(FL K).g b 0‖ ^ 4) PY
  h4R : ∀ K, Integrable (fun ς => ‖(FR K).g ς 0‖ ^ 4) (Measure.dirac ())

namespace GalFamM

variable {ψ r' : ℝ → ℝ} {T α : ℝ} {PY : Measure Bool} [IsProbabilityMeasure PY] {N M : ℕ → ℕ}
  (D : GalFamM ψ r' T α PY N M)

include D in
lemma hNM (n : ℕ) : (N n : ℝ) = α * M n := by
  have := (D.Q 0 n).hnp; simp only [Fintype.card_fin] at this
  rw [this, (D.same 0 n).hα, D.hα 0]

include D in
lemma N_pos (n : ℕ) : 0 < N n := by
  have := (D.Q 0 n).hn; simp only [Fintype.card_fin] at this
  have h1 : (1 : ℕ) ≤ N n := by exact_mod_cast this
  exact Nat.lt_of_lt_of_le Nat.zero_lt_one h1

include D in
lemma α_pos : 0 < α := by rw [← D.hα 0]; exact (D.Q 0 0).hα

include D in
lemma M_pos (n : ℕ) : 0 < M n := by
  have h1 : (0 : ℝ) < N n := Nat.cast_pos.2 (D.N_pos n)
  have h2 := D.hNM n
  have h3 := D.α_pos
  have : (0 : ℝ) < M n := by nlinarith
  exact_mod_cast this

include D in
lemma card_tendsto (hM : Tendsto M atTop atTop) :
    Tendsto (fun n => (Fintype.card (Fin (N n)) : ℝ)) atTop atTop := by
  have h1 : Tendsto (fun n => α * (M n : ℝ)) atTop atTop :=
    (tendsto_natCast_atTop_atTop.comp hM).const_mul_atTop D.α_pos
  exact h1.congr fun n => by rw [Fintype.card_fin, D.hNM n]

/-- `L`-rows of the Galerkin saddle on `Ωm`. -/
noncomputable def yL (K n : ℕ) (ω : Ωm (Fin (N n)) (Fin (M n))) (i : Fin (N n)) : EKg K :=
  rowL (Sum.inl i) (sadM ((D.S K).transfer (D.Q K n) (D.same K n)) ((D.H K).transfer (D.same K n)) (SmM ω))

/-- `R`-rows of the Galerkin saddle on `Ωm`. -/
noncomputable def yR (K n : ℕ) (ω : Ωm (Fin (N n)) (Fin (M n))) (j : Fin (M n)) : EKg K :=
  rowL (Sum.inr j) (sadM ((D.S K).transfer (D.Q K n) (D.same K n)) ((D.H K).transfer (D.same K n)) (SmM ω))

theorem crit (K n : ℕ) (ω : Ωm (Fin (N n)) (Fin (M n))) :
    Crit (Xm (toZeroΩ ω)) (fun _ => gL ψ T 0) ((D.FR K).g ())
      (fun i => sgn (ω.1 i) • D.yL K n ω i) (D.yR K n ω) := by
  have hc := crit_modelM ((D.S K).transfer (D.Q K n) (D.same K n)) ((D.H K).transfer (D.same K n)) (SmM ω)
  have eT : TmM (K := Fin (K + 1) ⊕ Fin (K + 1)) (SmM ω) = ω := by
    ext i : 2
    · rfl
    · simp [TmM, SmM]
  rw [eT] at hc
  have hcrit : Crit (XmM ω) (fun i y => sgn (ω.1 i) • gL ψ T 0 (sgn (ω.1 i) • y)) ((D.FR K).g ())
      (D.yL K n ω) (D.yR K n ω) := by
    refine ⟨fun i => ?_, fun j => ?_⟩
    · rw [← D.hgL K (ω.1 i)]; exact hc.1 i
    · exact hc.2 j
  exact crit_signFlip ω hcrit

/-- The limit law of `(sgn b, L-row)` on `ℝ × EKg K`. -/
noncomputable def νJ (K : ℕ) : Measure (ℝ × EKg K) :=
  (jointLaw ((D.FL K).withT (D.S K).tL) (D.S K).QR PY).map (Bridge.RowConv.rd sgn)

/-- The limit law of `L`-rows. -/
noncomputable def νL (K : ℕ) : Measure (EKg K) :=
  rowLaw ((D.FL K).withT (D.S K).tL) (D.S K).QR PY

/-- The limit law of `R`-rows. -/
noncomputable def νR (K : ℕ) : Measure (EKg K) :=
  rowLaw ((D.FR K).withT (D.S K).tR) (α • (D.S K).QL) (Measure.dirac ())

instance νJ_prob (K : ℕ) : IsProbabilityMeasure (D.νJ K) := by
  unfold νJ
  have : IsProbabilityMeasure (jointLaw ((D.FL K).withT (D.S K).tL) (D.S K).QR PY) := by
    unfold jointLaw; infer_instance
  exact (Measure.isProbabilityMeasure_map_iff (Bridge.RowConv.cont_rd continuous_sgn).measurable.aemeasurable).2
    inferInstance

instance νL_prob (K : ℕ) : IsProbabilityMeasure (D.νL K) := by unfold νL; infer_instance
instance νR_prob (K : ℕ) : IsProbabilityMeasure (D.νR K) := by unfold νR; infer_instance

theorem momL (K : ℕ) : (Matrix.of fun a b => ∫ y, y a * y b ∂(D.νL K)) = (D.S K).QL := by
  ext a b
  exact (rowLaw_moment ((D.FL K).withT (D.S K).tL) (D.S K).QR PY (D.h4L K) a b).trans ((D.S K).eQL a b)

theorem momR (K : ℕ) : (Matrix.of fun a b => ∫ y, y a * y b ∂(D.νR K)) = (D.S K).QR := by
  ext a b
  have h := rowLaw_moment ((D.FR K).withT (D.S K).tR) (α • (D.S K).QL) (Measure.dirac ()) (D.h4R K) a b
  have h2 := (D.S K).eQR a b
  rw [D.hα K] at h2
  exact h.trans h2

lemma int_νR (K : ℕ) : Integrable (fun y => ‖y‖ ^ 2) (D.νR K) :=
  integrable_sq_of_one_add (integrable_sq_rowLaw _ _ _ (D.h4R K))

lemma int_νJ (K : ℕ) : Integrable (fun q => ‖q‖ ^ 2) (D.νJ K) := by
  set FL := (D.FL K).withT (D.S K).tL
  have h1 : Integrable (fun q : ℝ × EKg K => ‖q.1‖ ^ 2) (D.νJ K) := by
    have hm : (D.νJ K).map Prod.fst = PY.map sgn := by
      rw [νJ, Measure.map_map measurable_fst (Bridge.RowConv.cont_rd continuous_sgn).measurable]
      have : (Prod.fst ∘ Bridge.RowConv.rd (K := Fin (K + 1) ⊕ Fin (K + 1)) sgn) = sgn ∘ Prod.fst := rfl
      rw [this, ← Measure.map_map continuous_sgn.measurable measurable_fst, jointLaw,
        Measure.map_map measurable_fst (measurable_jsol FL)]
      have hpf : (Prod.fst ∘ fun p : Bool × EKg K => (p.1, FL.sol p.1 p.2)) = Prod.fst := rfl
      rw [hpf, Measure.map_fst_prod]
      simp
    refine (integrable_map_measure (cont_nsq _).aestronglyMeasurable measurable_fst.aemeasurable).1 ?_
    rw [hm, integrable_map_measure (cont_nsq _).aestronglyMeasurable continuous_sgn.measurable.aemeasurable]
    exact (integrable_const (1:ℝ)).congr (Eventually.of_forall fun b => by simp)
  have h2 : Integrable (fun q : ℝ × EKg K => ‖q.2‖ ^ 2) (D.νJ K) := by
    have hm : (D.νJ K).map Prod.snd = D.νL K := by
      rw [νJ, Measure.map_map measurable_snd (Bridge.RowConv.cont_rd continuous_sgn).measurable]
      have : (Prod.snd ∘ Bridge.RowConv.rd (K := Fin (K + 1) ⊕ Fin (K + 1)) sgn) = Prod.snd := rfl
      rw [this, jointLaw, Measure.map_map measurable_snd (measurable_jsol FL)]
      rfl
    refine (integrable_map_measure (cont_nsq _).aestronglyMeasurable measurable_snd.aemeasurable).1 ?_
    rw [hm]
    exact integrable_sq_of_one_add (integrable_sq_rowLaw FL (D.S K).QR PY (D.h4L K))
  refine (h1.add h2).mono' (cont_nsq _).aestronglyMeasurable (Eventually.of_forall fun q => ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  exact prod_sq_le q

/-- The decoupled law of `(sgn b, (v₁, v₂))` at Galerkin dimension `K + 1`. -/
noncomputable def lawL (hT : 0 < T) (K : ℕ) : Measure (ℝ × Tr2 T) := (D.νJ K).map (mapL hT)

/-- The decoupled law of `(w, ρ)` at Galerkin dimension `K + 1`. -/
noncomputable def lawR (hT : 0 < T) (K : ℕ) : Measure (Tr2 T) := (D.νR K).map (rdRR hT)

/-- Joint convergence of `(sgn b_i, L-row_i)` on `Ωm`. -/
theorem convLJ (hM : Tendsto M atTop atTop) (K : ℕ) :
    RowConv (fun n => PMarg (Fin (N n)) (Fin (M n)) PY)
      (fun n ω i => (sgn (ω.1 i), D.yL K n ω i)) (D.νJ K) := by
  intro f C hf hC hb t ht
  haveI : ∀ n, Nonempty (Fin (N n)) := fun n => ⟨⟨0, D.N_pos n⟩⟩
  haveI : ∀ n, Nonempty (Fin (M n)) := fun n => ⟨⟨0, D.M_pos n⟩⟩
  have hS := (D.S K).seqHyp (D.H K) (D.h4L K) (D.h4R K) (D.Q K) (D.same K) false () (D.card_tendsto hM)
  have h4sgn : Integrable (fun b : Bool => ‖sgn b‖ ^ 4) PY := by
    have : (fun b : Bool => ‖sgn b‖ ^ 4) = fun _ => (1 : ℝ) := funext fun b => by simp
    rw [this]; exact integrable_const 1
  have hRC := Bridge.rowConvL hS (s := 1) (by norm_num)
  have h := hRC.quad continuous_sgn h4sgn hf hC (fun q => (hb q).trans
      (mul_le_mul_of_nonneg_left (by linarith [prod_sq_le q]) hC)) t ht
  have h' := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h
  refine h'.congr fun n => ?_
  set S' := (D.S K).transfer (D.Q K n) (D.same K n)
  set H' := (D.H K).transfer (D.same K n)
  let Z : ((Fin (N n) → Bool) × (Fin (M n) → Unit)) ×
      (Fin (NC (Fin (N n)) (Fin (M n)) (Fin (K + 1) ⊕ Fin (K + 1)) + 1) → ℝ) → ℝ :=
    fun ω => avg fun i => f (sgn (ω.1.1 i), rowL (Sum.inl i) (sadM S' H' ω))
  have hZ : Continuous Z := by
    have h1 : ∀ i, Continuous fun ω : ((Fin (N n) → Bool) × (Fin (M n) → Unit)) ×
        (Fin (NC (Fin (N n)) (Fin (M n)) (Fin (K + 1) ⊕ Fin (K + 1)) + 1) → ℝ) =>
        f (sgn (ω.1.1 i), rowL (Sum.inl i) (sadM S' H' ω)) := fun i =>
      hf.comp ((continuous_sgn.comp ((continuous_apply i).comp continuous_fst.fst)).prodMk
        ((rowL (Sum.inl i)).continuous.comp (continuous_sadM S' H')))
    exact continuous_avg h1
  have htr := transferM PY hZ (fun ω => by simp only [Z, sadM_inv]; rfl) (∫ y, f y ∂(D.νJ K)) t
  have hl : PMarg (Fin (N n)) (Fin (M n)) PY
      {ω | t ≤ |avg (fun i => f (sgn (ω.1 i), D.yL K n ω i)) - ∫ y, f y ∂(D.νJ K)|} =
    Pn (ι := fun n => Fin (N n)) (κ := fun n => Fin (M n))
      (N := fun n => NC (Fin (N n)) (Fin (M n)) (Fin (K + 1) ⊕ Fin (K + 1))) PY (Measure.dirac ()) n
      {ω | t ≤ |Z ω - ∫ y, f y ∂(D.νJ K)|} := htr
  show (_ : ENNReal).toReal = (_ : Measure _).real _
  rw [measureReal_def, hl]
  refine congrArg (fun B => ENNReal.toReal ((Pn (ι := fun n => Fin (N n)) (κ := fun n => Fin (M n))
      (N := fun n => NC (Fin (N n)) (Fin (M n)) (Fin (K + 1) ⊕ Fin (K + 1))) PY (Measure.dirac ()) n) B)) ?_
  ext ω
  simp only [Set.mem_ofPred_eq, integral_empM' _ hf.measurable]
  rfl

/-- Convergence of `R`-rows on `Ωm`. -/
theorem convR (hM : Tendsto M atTop atTop) (K : ℕ) :
    RowConv (fun n => PMarg (Fin (N n)) (Fin (M n)) PY) (fun n ω => D.yR K n ω) (D.νR K) := by
  intro f C hf hC hb t ht
  haveI : ∀ n, Nonempty (Fin (N n)) := fun n => ⟨⟨0, D.N_pos n⟩⟩
  haveI : ∀ n, Nonempty (Fin (M n)) := fun n => ⟨⟨0, D.M_pos n⟩⟩
  have hS := (D.S K).seqHyp (D.H K) (D.h4L K) (D.h4R K) (D.Q K) (D.same K) false () (D.card_tendsto hM)
  have h := (seqR_joint_weak hS).2 (integrable_const (‖(():Unit)‖ ^ 4)) (fun q => f q.2) C
    (hf.comp continuous_snd) hC (fun q => (hb q.2).trans
      (mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg ‖q.1‖]) hC)) t ht
  have h' := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h
  refine h'.congr fun n => ?_
  set S' := (D.S K).transfer (D.Q K n) (D.same K n)
  set H' := (D.H K).transfer (D.same K n)
  let Z : ((Fin (N n) → Bool) × (Fin (M n) → Unit)) ×
      (Fin (NC (Fin (N n)) (Fin (M n)) (Fin (K + 1) ⊕ Fin (K + 1)) + 1) → ℝ) → ℝ :=
    fun ω => avg fun j => f (rowL (Sum.inr j) (sadM S' H' ω))
  have hZ : Continuous Z := continuous_avg fun j =>
    hf.comp ((rowL (Sum.inr j)).continuous.comp (continuous_sadM S' H'))
  have htr := transferM PY hZ (fun ω => by simp only [Z, sadM_inv]) (∫ y, f y ∂(D.νR K)) t
  have hl : PMarg (Fin (N n)) (Fin (M n)) PY
      {ω | t ≤ |avg (fun j => f (D.yR K n ω j)) - ∫ y, f y ∂(D.νR K)|} =
    Pn (ι := fun n => Fin (N n)) (κ := fun n => Fin (M n))
      (N := fun n => NC (Fin (N n)) (Fin (M n)) (Fin (K + 1) ⊕ Fin (K + 1))) PY (Measure.dirac ()) n
      {ω | t ≤ |Z ω - ∫ y, f y ∂(D.νR K)|} := htr
  show (_ : ENNReal).toReal = (_ : Measure _).real _
  rw [measureReal_def, hl]
  refine congrArg (fun B => ENNReal.toReal ((Pn (ι := fun n => Fin (N n)) (κ := fun n => Fin (M n))
      (N := fun n => NC (Fin (N n)) (Fin (M n)) (Fin (K + 1) ⊕ Fin (K + 1))) PY (Measure.dirac ()) n) B)) ?_
  ext ω
  have e1 : ∫ q : Unit × EKg K, f q.2 ∂(empJR ((D.S K).seqFam (D.H K) (D.Q K) (D.same K) false ()) n ω) =
      Z ω := by
    rw [empJR, integral_empM' (f := fun q : Unit × EKg K => f q.2) _ (hf.comp continuous_snd).measurable]
    rfl
  have e2 : ∫ q : Unit × EKg K, f q.2 ∂(jointLaw ((D.FR K).withT (D.S K).tR)
      ((D.Q K 0).α • ((D.S K).seqFam (D.H K) (D.Q K) (D.same K) false () 0).C₀.QL) (Measure.dirac ())) =
      ∫ y, f y ∂(D.νR K) := by
    rw [D.hα K, GalFamM.νR, ← jointLaw_snd ((D.FR K).withT (D.S K).tR) (α • (D.S K).QL) (Measure.dirac ()),
      integral_map measurable_snd.aemeasurable hf.aestronglyMeasurable]
    rfl
  simp only [Set.mem_ofPred_eq]
  rw [e1, e2]

theorem w2L (hM : Tendsto M atTop atTop) (K : ℕ) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => (PMarg (Fin (N n)) (Fin (M n)) PY).real
      {ω | ENNReal.ofReal ε ≤ W2.W2sq (empM fun i => (sgn (ω.1 i), D.yL K n ω i)) (D.νJ K)})
      atTop (𝓝 0) := by
  haveI : ∀ n, Nonempty (Fin (N n)) := fun n => ⟨⟨0, D.N_pos n⟩⟩
  exact RowConv.w2 (fun n => PMarg (Fin (N n)) (Fin (M n)) PY) (D.convLJ hM K) (D.int_νJ K) hε

theorem w2R (hM : Tendsto M atTop atTop) (K : ℕ) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => (PMarg (Fin (N n)) (Fin (M n)) PY).real
      {ω | ENNReal.ofReal ε ≤ W2.W2sq (empM (D.yR K n ω)) (D.νR K)}) atTop (𝓝 0) := by
  haveI : ∀ n, Nonempty (Fin (M n)) := fun n => ⟨⟨0, D.M_pos n⟩⟩
  exact RowConv.w2 (fun n => PMarg (Fin (N n)) (Fin (M n)) PY) (D.convR hM K) (D.int_νR K) hε

/-- **The limit at fixed `K`**, for functionals of class (a) on `Ωm`. -/
theorem fix (hT : 0 < T) (hM : Tendsto M atTop atTop) {𝒜 : Type*} [PseudoMetricSpace 𝒜]
    {Φ : Measure (ℝ × Tr2 T) → Measure (Tr2 T) → 𝒜} (hΦ : UCW2 Φ) (K : ℕ) {τ : ℝ} (hτ : 0 < τ) :
    Tendsto (fun n => (PMarg (Fin (N n)) (Fin (M n)) PY).real
      {ω | τ < dist (obsΦ Φ n (fun i => sgn (ω.1 i)) (fun i => rdLL hT (D.yL K n ω i))
          fun j => rdRR hT (D.yR K n ω j))
        (Φ (D.lawL hT K) (D.lawR hT K))}) atTop (𝓝 0) := by
  haveI : ∀ n, Nonempty (Fin (N n)) := fun n => ⟨⟨0, D.N_pos n⟩⟩
  haveI : ∀ n, Nonempty (Fin (M n)) := fun n => ⟨⟨0, D.M_pos n⟩⟩
  set f1 : ℝ × EKg K →L[ℝ] ℝ × Tr2 T := mapL hT
  set f2 : EKg K →L[ℝ] Tr2 T := rdRR hT
  have hf1 : Measurable f1 := f1.continuous.measurable
  have hf2 : Measurable f2 := f2.continuous.measurable
  set a := ∫⁻ x, ‖x‖ₑ ^ 2 ∂(D.lawL hT K)
  set b := ∫⁻ x, ‖x‖ₑ ^ 2 ∂(D.lawR hT K)
  have ha : a < ⊤ := lint_map_lt_top f1 (lint_lt_top (D.int_νJ K))
  have hb : b < ⊤ := lint_map_lt_top f2 (lint_lt_top (D.int_νR K))
  set m' : ℝ≥0∞ := 2 * a + 2 * b + 2
  have hm' : m' ≠ ⊤ := by simp [m', ENNReal.mul_eq_top, ha.ne, hb.ne]
  have em : ((m'.toNNReal : ℝ≥0) : ℝ≥0∞) = m' := ENNReal.coe_toNNReal hm'
  obtain ⟨d, hd, hu⟩ := hΦ m'.toNNReal τ hτ
  rw [em] at hu
  set d' := min d (1 / 2)
  have hd' : 0 < d' := lt_min hd (by norm_num)
  set ε := d' / (‖f1‖ ^ 2 + ‖f2‖ ^ 2 + 1)
  have hε : 0 < ε := by positivity
  have hfe : ∀ {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
      (f : E →L[ℝ] F), ‖f‖ ^ 2 ≤ ‖f1‖ ^ 2 + ‖f2‖ ^ 2 + 1 → ‖f‖ₑ ^ 2 * ENNReal.ofReal ε ≤ ENNReal.ofReal d' := by
    intro E F _ _ _ _ f hf
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    simp only [ε]
    rw [← mul_div_assoc, div_le_iff₀ (by positivity), mul_comm]
    exact mul_le_mul_of_nonneg_left hf hd'.le
  have hlt1 : ENNReal.ofReal d' < 1 := by
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff one_pos).2 ((min_le_right _ _).trans_lt (by norm_num))
  have hsum := (D.w2L hM K hε).add (D.w2R hM K hε)
  rw [add_zero] at hsum
  refine squeeze_zero (fun _ => measureReal_nonneg) (fun n => ?_) hsum
  refine (measureReal_mono (show _ ⊆ {ω | ENNReal.ofReal ε ≤ W2.W2sq (empM fun i => (sgn (ω.1 i), D.yL K n ω i)) (D.νJ K)} ∪
    {ω | ENNReal.ofReal ε ≤ W2.W2sq (empM (D.yR K n ω)) (D.νR K)} from fun ω hω => ?_)).trans
    (measureReal_union_le _ _)
  by_contra hn
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le] at hn hω
  refine absurd hω (not_lt.2 ?_)
  have w1 := (W2sq_map_le f1 hn.1).trans (hfe f1 (by nlinarith [sq_nonneg ‖f2‖]))
  have w2 := (W2sq_map_le f2 hn.2).trans (hfe f2 (by nlinarith [sq_nonneg ‖f1‖]))
  rw [map_empM hf1] at w1
  rw [map_empM hf2] at w2
  have k1 := moment_of_W2 (w1.trans_lt hlt1)
  have k2 := moment_of_W2 (w2.trans_lt hlt1)
  have g1 : 2 * a + 2 * 1 ≤ m' := by
    simp only [m', mul_one]; gcongr; exact le_self_add
  have g2 : 2 * b + 2 * 1 ≤ m' := by
    simp only [m', mul_one]; gcongr; exact le_add_self
  have g3 : a ≤ m' := le_trans (by rw [two_mul]; exact le_add_right le_self_add) g1
  have g4 : b ≤ m' := le_trans (by rw [two_mul]; exact le_add_right le_self_add) g2
  have pL : IsProbabilityMeasure (D.lawL hT K) :=
    (Measure.isProbabilityMeasure_map_iff hf1.aemeasurable).2 inferInstance
  have pR : IsProbabilityMeasure (D.lawR hT K) :=
    (Measure.isProbabilityMeasure_map_iff hf2.aemeasurable).2 inferInstance
  have hdd : ENNReal.ofReal d' ≤ ENNReal.ofReal d := ENNReal.ofReal_le_ofReal (min_le_left _ _)
  exact hu _ _ _ _ (empM_prob _) pL (empM_prob _) pR (k1.trans g1) g3 (k2.trans g2) g4 (w1.trans hdd) (w2.trans hdd)

/-- **`lem:galerkin` for the whole margin-loss saddle point, uniformly in `n`.** -/
theorem rate4 {lp : ℝ → ℝ} {A κ' B₃ B₄ μ L : ℝ} (hT : 0 < T)
    (H : PsiHyp ψ A κ' B₃ B₄) (hlp : ∀ u, iteratedDeriv 1 ψ (lp u) = u) (hμ : 0 < μ) (hL : 0 < L)
    (hψ : ML (iteratedDeriv 1 ψ) μ L) (hr : ML r' μ L) (hr1 : ContDiff ℝ 1 r') (hlc : Continuous lp)
    (γ : ∀ n, Ωm (Fin (N n)) (Fin (M n)) → ℝ → EuclideanSpace ℝ (Fin (M n)))
    (hγ : ∀ n ω, IsGFMargin (XmM ω) lp r' ω.1 (γ n ω))
    (cv : ∀ n (ω : Ωm (Fin (N n)) (Fin (M n))), Continuous fun t => dualVMargin (XmM ω) lp ω.1 (γ n ω t)) :
    ∃ c : ℕ → ℝ, Tendsto c atTop (𝓝 0) ∧ ∀ K n, ∀ ω : Ωm (Fin (N n)) (Fin (M n)),
      OpB (XmM ω) (Real.sqrt α + 2) →
      avg (fun i => ‖rdLL hT (D.yL K n ω i) - trL hT (cv n ω) i‖ ^ 2) ≤ c K ∧
      avg (fun j => ‖rdRR hT (D.yR K n ω j) - trR hT (IsGFMargin.cont (hγ n ω)) j‖ ^ 2) ≤ c K := by
  haveI : ∀ n, Nonempty (Fin (N n)) := fun n => ⟨⟨0, D.N_pos n⟩⟩
  haveI : ∀ n, Nonempty (Fin (M n)) := fun n => ⟨⟨0, D.M_pos n⟩⟩
  have hα := D.α_pos
  set s : ℝ := √α + 2
  have hs : 0 ≤ s := by positivity
  have hA := H.hA
  set B₀ : ℝ := B0c α 0 A (lp 0) s (r' 0)
  have hB₀ : 0 ≤ B₀ := by simp only [B₀]; unfold B0c V0c; positivity
  set cd : ℝ := T * (T ^ 2 * (A * s ^ 2 + L) ^ 2 + 2 * (A * s) ^ 2 + 1)
  have hcd : 0 ≤ cd := by positivity
  set dK : ℕ → ℝ := fun K => T ^ 2 * (cd * B₀) / ((2 * ((K + 1 : ℕ) : ℝ) - 1) * (2 * ((K + 1 : ℕ) : ℝ) + 1))
  have hden : ∀ K : ℕ, ((K:ℝ) + 1) ≤ (2 * ((K + 1 : ℕ) : ℝ) - 1) * (2 * ((K + 1 : ℕ) : ℝ) + 1) := fun K => by
    push_cast; nlinarith [(Nat.cast_nonneg K : (0:ℝ) ≤ K)]
  have hden0 : ∀ K : ℕ, (0:ℝ) < (2 * ((K + 1 : ℕ) : ℝ) - 1) * (2 * ((K + 1 : ℕ) : ℝ) + 1) := fun K =>
    lt_of_lt_of_le (by positivity) (hden K)
  have hdK : Tendsto dK atTop (𝓝 0) := by
    have h1 : Tendsto (fun K : ℕ => ((K:ℝ) + 1)) atTop atTop :=
      tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
    exact (tendsto_atTop_mono hden h1).const_div_atTop _
  have hdK0 : ∀ K, 0 ≤ dK K := fun K => div_nonneg (by positivity) (hden0 K).le
  set c1 : ℝ := 2 * ((L + s) ^ 2 / μ ^ 2) + 2
  have hc1 : 0 ≤ c1 := by positivity
  have hnp : ∀ n, (Fintype.card (Fin (N n)) : ℝ) = α * Fintype.card (Fin (M n)) := fun n => by
    rw [Fintype.card_fin, Fintype.card_fin]; exact D.hNM n
  refine ⟨fun K => (1 + α⁻¹) * (c1 * dK K), by simpa using (hdK.const_mul c1).const_mul (1 + α⁻¹),
    fun K n ω hXM => ?_⟩
  have hX : OpB (Xm (toZeroΩ ω)) s := (opB_toZeroΩ_iff ω s).2 hXM
  have hξ : ∑ i : Fin (N n), (0 : ℝ) ^ 2 ≤ 0 * Fintype.card (Fin (N n)) := by simp
  have hγ0 : IsGF (Xm (toZeroΩ ω)) lp r' 0 (γ n ω) := (isGFMargin_iff ω lp r' (γ n ω)).1 (hγ n ω)
  have hsm := gf_smooth H hlp 0 hr1 hγ0
  have hfl := gf_flow H hlp 0 hr1 hγ0 hT
  obtain ⟨g1, -⟩ := galerkin_rate_path (Kg := K + 1) hμ hL hs hT (by omega) hX 0 hψ hr (D.hgR K)
    (D.crit K n ω) hfl hsm
  set z := gfPath (Xm (toZeroΩ ω)) lp r' 0 (γ n ω)
  set d := gfD (Xm (toZeroΩ ω)) lp r' 0 (γ n ω)
  have hD : Dapp (K + 1) T d ≤ dK K * Fintype.card (Fin (M n)) := by
    have e1 := gf_dsq H hlp 0 hs hX hμ.le hL.le hr hr1 hγ0 hT
    have e2 := mul_le_mul_of_nonneg_left
      (gradF0_le (r' := r') H hlp 0 hs hX (hnp n) hξ) hcd
    have e3 : dsq T d ≤ cd * B₀ * Fintype.card (Fin (M n)) :=
      e1.trans (e2.trans (le_of_eq (by ring)))
    calc Dapp (K + 1) T d = T ^ 2 * dsq T d /
          ((2 * ((K + 1 : ℕ) : ℝ) - 1) * (2 * ((K + 1 : ℕ) : ℝ) + 1)) := rfl
      _ ≤ T ^ 2 * (cd * B₀ * Fintype.card (Fin (M n))) /
          ((2 * ((K + 1 : ℕ) : ℝ) - 1) * (2 * ((K + 1 : ℕ) : ℝ) + 1)) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left e3 (sq_nonneg T)) (hden0 K).le
      _ = _ := by simp only [dK]; ring
  set yL0 : Fin (N n) → EKg K := fun i => sgn (ω.1 i) • D.yL K n ω i
  set zK := cpath T yL0 (D.yR K n ω)
  have hb : ∫ t in (0:ℝ)..T, (zK.sub z).sq t ≤ c1 * dK K * Fintype.card (Fin (M n)) :=
    g1.trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hD hc1)
  have hw : ∀ j t, (zK.sub z).w j t = wpath T (Ac T (D.yR K n ω j)) t - γ n ω t j := fun j t => by
    rw [← gf_w H hlp 0 hr1 hγ0 j t]
    exact int_sub (continuous_ser _ _) (cont_of_deriv (hsm.a j)) 0 t
  have hc := IsGFMargin.cont (hγ n ω)
  have cv0 : Continuous fun t => dualV (Xm (toZeroΩ ω)) lp 0 (γ n ω t) := by
    have hpi : Continuous fun t => (EuclideanSpace.equiv (Fin (N n)) ℝ).symm
        (fun i => sgn (ω.1 i) * dualVMargin (XmM ω) lp ω.1 (γ n ω t) i) :=
      (EuclideanSpace.equiv (Fin (N n)) ℝ).symm.continuous.comp
        (continuous_pi fun i => continuous_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp (cv n ω)))
    refine hpi.congr fun t => ?_
    ext i
    show sgn (ω.1 i) * dualVMargin (XmM ω) lp ω.1 (γ n ω t) i = dualV (Xm (toZeroΩ ω)) lp 0 (γ n ω t) i
    rw [dualVMargin_eq ω lp (γ n ω t) i, ← mul_assoc, sgn_mul_self, one_mul]
  have cγ : ∀ j, Continuous fun t => γ n ω t j := fun j =>
    (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp hc
  have cvi0 : ∀ i, Continuous fun t => dualV (Xm (toZeroΩ ω)) lp 0 (γ n ω t) i := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp cv0
  have hsum := int_sq_eq hT (z := zK.sub z)
    (fun j => by rw [show (zK.sub z).w j = _ from funext (hw j)]; exact (continuous_wpath hT _).sub (cγ j))
    (fun i => (continuous_ser _ _).sub (cont_of_deriv (hsm.v2 i)))
    (fun i => (continuous_ser _ _).sub (cont_of_deriv (hsm.v1 i)))
    (fun j => (continuous_ser _ _).sub (cont_of_deriv (hsm.ρ j)))
  rw [hsum] at hb
  simp only [hw] at hb
  have n1 : ∀ j, ‖rdW hT (D.yR K n ω j) - trW hT hc j‖ ^ 2 =
      ∫ t in (0:ℝ)..T, (wpath T (Ac T (D.yR K n ω j)) t - γ n ω t j) ^ 2 := fun j =>
    norm_sub_toLp hT (memW hT _) (memLp_cont hT (cγ j).continuousOn)
  have n2 : ∀ j, ‖rdV hT (D.yR K n ω j) - -trW hT hc j‖ ^ 2 =
      ∫ t in (0:ℝ)..T, (zK.sub z).ρ j t ^ 2 := fun j => by
    rw [trW_neg]
    exact norm_sub_toLp hT (memV hT _) (memLp_cont hT (cγ j).neg.continuousOn)
  have n3 : ∀ i, ‖rdV1 hT (yL0 i) - trW hT cv0 i‖ ^ 2 =
      ∫ t in (0:ℝ)..T, (zK.sub z).v1 i t ^ 2 := fun i =>
    norm_sub_toLp hT (memV1 hT _) (memLp_cont hT (cvi0 i).continuousOn)
  have n4 : ∀ i, ‖rdV hT (yL0 i) - trW hT cv0 i‖ ^ 2 =
      ∫ t in (0:ℝ)..T, (zK.sub z).v2 i t ^ 2 := fun i =>
    norm_sub_toLp hT (memV hT _) (memLp_cont hT (cvi0 i).continuousOn)
  simp only [← n1, ← n2, ← n3, ← n4] at hb
  -- Relate `‖rdLL (D.yL i) - trL (cv) i‖` to `‖rdLL (yL0 i) - trL (cv0) i‖` via sign flip
  have htr_eq : ∀ i, trW hT (cv n ω) i = sgn (ω.1 i) • trW hT cv0 i := fun i => by
    have hm1 := memLp_cont hT ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp (cv n ω)).continuousOn
    have hm2 := memLp_cont hT (cvi0 i).continuousOn
    show hm1.toLp _ = sgn (ω.1 i) • hm2.toLp _
    rw [← MemLp.toLp_const_smul]
    exact MemLp.toLp_congr _ _ (Eventually.of_forall fun t => dualVMargin_eq ω lp (γ n ω t) i)
  have hnormL : ∀ i, ‖rdLL hT (D.yL K n ω i) - trL hT (cv n ω) i‖ =
      ‖rdLL hT (yL0 i) - trL hT cv0 i‖ := fun i => by
    have e : rdLL hT (yL0 i) - trL hT cv0 i =
        sgn (ω.1 i) • (rdLL hT (D.yL K n ω i) - trL hT (cv n ω) i) := by
      simp only [yL0, map_smul, smul_sub, trL, Prod.smul_mk, htr_eq i, sgn_smul_sgn]
    rw [e, norm_sgn_smul]
  have q1 : 0 ≤ ∑ j, ‖rdW hT (D.yR K n ω j) - trW hT hc j‖ ^ 2 := by positivity
  have q2 : 0 ≤ ∑ j, ‖rdV hT (D.yR K n ω j) - -trW hT hc j‖ ^ 2 := by positivity
  have q3 : 0 ≤ ∑ i, ‖rdV1 hT (yL0 i) - trW hT cv0 i‖ ^ 2 := by positivity
  have q4 : 0 ≤ ∑ i, ‖rdV hT (yL0 i) - trW hT cv0 i‖ ^ 2 := by positivity
  have hcK : 0 ≤ c1 * dK K := mul_nonneg hc1 (hdK0 K)
  have hαi : 0 ≤ α⁻¹ := (inv_pos.2 hα).le
  constructor
  · refine avg_le _ ?_
    simp_rw [hnormL]
    have hle : ∑ i, ‖rdLL hT (yL0 i) - trL hT cv0 i‖ ^ 2 ≤
        (∑ i, ‖rdV1 hT (yL0 i) - trW hT cv0 i‖ ^ 2) + ∑ i, ‖rdV hT (yL0 i) - trW hT cv0 i‖ ^ 2 := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun i _ => prod_sq_le _
    have e : (1 + α⁻¹) * (c1 * dK K) * Fintype.card (Fin (N n)) =
        c1 * dK K * Fintype.card (Fin (N n)) + c1 * dK K * Fintype.card (Fin (M n)) := by
      rw [hnp]; field_simp
    have : 0 ≤ c1 * dK K * Fintype.card (Fin (N n)) := mul_nonneg hcK (Nat.cast_nonneg _)
    rw [e]; linarith
  · refine avg_le _ ?_
    have hle : ∑ j, ‖rdRR hT (D.yR K n ω j) - trR hT hc j‖ ^ 2 ≤
        (∑ j, ‖rdW hT (D.yR K n ω j) - trW hT hc j‖ ^ 2) +
          ∑ j, ‖rdV hT (D.yR K n ω j) - -trW hT hc j‖ ^ 2 := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun j _ => prod_sq_le _
    have : 0 ≤ α⁻¹ * (c1 * dK K) * Fintype.card (Fin (M n)) :=
      mul_nonneg (mul_nonneg hαi hcK) (Nat.cast_nonneg _)
    have e : (1 + α⁻¹) * (c1 * dK K) * Fintype.card (Fin (M n)) =
        c1 * dK K * Fintype.card (Fin (M n)) + α⁻¹ * (c1 * dK K) * Fintype.card (Fin (M n)) := by ring
    rw [e]; linarith

end GalFamM

/-! ### Existence of margin-loss Galerkin families -/

/-- **Existence of the margin-loss Galerkin family for strongly convex `ψ` and `r`.** -/
theorem regFamM_exists {ψ : ℝ → ℝ} {A κ' B₃' B₄' T : ℝ} (H : PsiHyp ψ A κ' B₃' B₄') (hT : 0 < T)
    {α : ℝ} (hα : 0 < α) {N M : ℕ → ℕ} (hN : ∀ n, 1 ≤ N n) (hNM : ∀ n, (N n : ℝ) = α * M n)
    (PY : Measure Bool) [IsProbabilityMeasure PY]
    {r : ℝ → ℝ} {Ar Mr B₃ B₄ : ℝ} (Hr : PsiHyp r Ar Mr B₃ B₄) :
    ∃ D : GalFamM ψ (iteratedDeriv 1 r) T α PY N M,
      (∀ K, D.FL K = sideLMargin H hT Hr.inv_pos (Kg := K + 1)) ∧
      (∀ K, D.FR K = sideRreg Hr T H.hA hT (Kg := K + 1)) := by
  let Q : ℕ → ∀ n, Est.Consts (Fin (N n)) (Fin (M n)) := fun K n =>
    mkQ (c₃ := max (c3L T B₃' (Kg := K + 1)) (c3R (Kg := K + 1) T B₃))
      (c₄ := max (c4L T B₄' (Kg := K + 1)) (c4R (Kg := K + 1) T B₄))
      (lt_min Hr.inv_pos (one_div_pos.2 H.hA))
      (le_max_of_le_left (H.c3L_nonneg hT.le (Kg := K + 1)))
      (le_max_of_le_left (H.c4L_nonneg hT.le (Kg := K + 1))) hα (hN n) (hNM n)
  have hsame : ∀ K n, SameScalars (Q K n) (Q K 0) := fun K n => by
    refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hPop0 : ∀ K, PopHyp (Q K 0) (sideL H hT Hr.inv_pos (Kg := K + 1))
      (sideRreg Hr T H.hA hT (Kg := K + 1)) (Measure.dirac (0 : ℝ)) (Measure.dirac ()) := fun K =>
    popHypReg Hr T H hT (Q K 0) rfl (le_max_left _ _) (le_max_left _ _)
      (le_max_right _ _) (le_max_right _ _) (mkQ_ok _ _ _ _ _ _) (Measure.dirac 0)
      (integrable_dirac' (by fun_prop) (by simp))
  have hPop : ∀ K, PopHyp (Q K 0) (sideLMargin H hT Hr.inv_pos (Kg := K + 1))
      (sideRreg Hr T H.hA hT (Kg := K + 1)) PY (Measure.dirac ()) := fun K =>
    { regL := (hPop0 K).regL.signFlip 0
      regR := (hPop0 K).regR
      hμL := (hPop0 K).hμL
      hμR := (hPop0 K).hμR
      hJ := (hPop0 K).hJ
      probL := inferInstance
      probR := inferInstance
      hgL := signFlip_g_integrable (sideL H hT Hr.inv_pos (Kg := K + 1)) 0 PY 2
      hgR := (hPop0 K).hgR
      hQ := (hPop0 K).hQ }
  have hS := fun K => popSol_exists (hPop K)
  let S := fun K => (hS K).some
  refine ⟨{
    Q := Q
    same := hsame
    hα := fun _ => rfl
    FL := fun K => sideLMargin H hT Hr.inv_pos (Kg := K + 1)
    FR := fun K => sideRreg Hr T H.hA hT (Kg := K + 1)
    H := hPop
    S := S
    hgL := fun _ _ _ => rfl
    hgR := fun K => rpair_reg (Hr.cont 1 (by norm_num)) hT
    h4L := fun K => signFlip_g_integrable (sideL H hT Hr.inv_pos (Kg := K + 1)) 0 PY 4
    h4R := fun K => hg4Rreg Hr H hT
  }, fun _ => rfl, fun _ => rfl⟩

/-- The margin-loss Galerkin problems at all `(ε, δ, K, n)`. -/
abbrev CvxFamM {l r : ℝ → ℝ} {A B₃ B₄ : ℝ} (Hl : LossHyp l A B₃ B₄)
    (T α : ℝ) (PY : Measure Bool) (N M : ℕ → ℕ) : Type _ :=
  ∀ e : Idx, GalFamM (psiD Hl e.hδ) (iteratedDeriv 1 (regl r e.ε)) T α PY N M

/-- **The margin-loss fixed points exist for every `(ε, δ, K)`.** -/
theorem convexFamM_exists {l r : ℝ → ℝ} {A B₃ B₄ L C₃ C₄ : ℝ} (Hl : LossHyp l A B₃ B₄)
    (Hr : LossHyp r L C₃ C₄) {T : ℝ} (hT : 0 < T) {α : ℝ} (hα : 0 < α)
    {N M : ℕ → ℕ} (hN : ∀ n, 1 ≤ N n) (hNM : ∀ n, (N n : ℝ) = α * M n)
    (PY : Measure Bool) [IsProbabilityMeasure PY] :
    ∃ D : CvxFamM (r := r) Hl T α PY N M, ∀ e K,
      (D e).FL K = sideLMargin (psiD_hyp Hl e.hδ) hT (Hr.reg e.hε).inv_pos (Kg := K + 1) ∧
      (D e).FR K = sideRreg (Hr.reg e.hε) T (psiD_hyp Hl e.hδ).hA hT (Kg := K + 1) := by
  have h := fun e : Idx => regFamM_exists (psiD_hyp Hl e.hδ) hT hα hN hNM PY (Hr.reg e.hε)
  exact ⟨fun e => (h e).choose, fun e K => ⟨(h e).choose_spec.1 K, (h e).choose_spec.2 K⟩⟩

/-! ### `thm:convex` for margin losses -/

section MainMargin

variable {l r : ℝ → ℝ} {A B₃ B₄ L C₃ C₄ : ℝ} (Hl : LossHyp l A B₃ B₄) (Hr : LossHyp r L C₃ C₄)
  {T α : ℝ} {PY : Measure Bool} [IsProbabilityMeasure PY] {N M : ℕ → ℕ}

include Hr in
/-- **`thm:convex` for margin losses, general uniformly continuous observables (`UCObs`).** -/
theorem convex_margin_core (hT : 0 < T) (hM : Tendsto M atTop atTop)
    (D : CvxFamM (r := r) Hl T α PY N M) {𝒜 : Type*} [MetricSpace 𝒜] [CompleteSpace 𝒜]
    (ζ : ∀ n, (Fin (N n) → ℝ) → (Fin (N n) → Tr2 T) → (Fin (M n) → Tr2 T) → 𝒜) (hζ : UCObs ζ)
    (Lim : Idx → ℕ → 𝒜)
    (hfix : ∀ e K, ∀ τ > 0, Tendsto (fun n => (PMarg (Fin (N n)) (Fin (M n)) PY).real
      {ω | τ < dist (ζ n (fun i => sgn (ω.1 i)) (fun i => rdLL hT ((D e).yL K n ω i))
        fun j => rdRR hT ((D e).yR K n ω j)) (Lim e K)}) atTop (𝓝 0))
    (γ : ∀ n, Ωm (Fin (N n)) (Fin (M n)) → ℝ → EuclideanSpace ℝ (Fin (M n)))
    (hγ : ∀ n ω, IsGFMargin (XmM ω) (iteratedDeriv 1 l) (iteratedDeriv 1 r) ω.1 (γ n ω)) :
    ∃ (Le : Idx → 𝒜) (ℓ : 𝒜), (∀ e, Tendsto (Lim e) atTop (𝓝 (Le e))) ∧ Tendsto Le idxF (𝓝 ℓ) ∧
      ∀ τ > 0, Tendsto (fun n => (PMarg (Fin (N n)) (Fin (M n)) PY).real
        {ω | τ < dist (ζ n (fun i => sgn (ω.1 i))
          (trL hT (cont_dualMargin Hl.cd1 ω (IsGFMargin.cont (hγ n ω))))
          (trR hT (IsGFMargin.cont (hγ n ω)))) ℓ}) atTop (𝓝 0) := by
  let e₁ : Idx := ⟨1, 1, one_pos, le_rfl, one_pos, le_rfl⟩
  haveI : ∀ n, Nonempty (Fin (N n)) := fun n => ⟨⟨0, (D e₁).N_pos n⟩⟩
  haveI : ∀ n, Nonempty (Fin (M n)) := fun n => ⟨⟨0, (D e₁).M_pos n⟩⟩
  have hα := (D e₁).α_pos
  have hA := Hl.hA
  set s : ℝ := √α + 2
  have hs : 0 ≤ s := by positivity
  have hnp : ∀ n, (Fintype.card (Fin (N n)) : ℝ) = α * Fintype.card (Fin (M n)) := fun n => by
    rw [Fintype.card_fin, Fintype.card_fin]; exact (D e₁).hNM n
  have hpn : ∀ (n : ℕ) (B : ℝ), B * Fintype.card (Fin (M n)) = B / α * Fintype.card (Fin (N n)) := fun n B => by
    rw [hnp]; field_simp
  set G : ∀ n, Set (Ωm (Fin (N n)) (Fin (M n))) := fun n => {ω | OpB (XmM ω) s}
  have hG : Tendsto (fun n => (PMarg (Fin (N n)) (Fin (M n)) PY).real (G n)ᶜ) atTop (𝓝 0) :=
    opBM_tendsto hα N M (D e₁).hNM hM PY
  have hξ0 : ∀ n, ∑ i : Fin (N n), (0 : ℝ) ^ 2 ≤ 0 * Fintype.card (Fin (N n)) := fun _ => by simp
  -- regularised flows
  have hex : ∀ (e : Idx) n (ω : Ωm (Fin (N n)) (Fin (M n))),
      ∃ g, IsGFMargin (XmM ω) (iteratedDeriv 1 (regl l e.δ)) (iteratedDeriv 1 (regl r e.ε)) ω.1 g :=
    fun e n ω => by
      obtain ⟨g, hg⟩ := gf_exists' (psiD_hyp Hl e.hδ) (psiD_inv Hl e.hδ) (X := Xm (toZeroΩ ω)) 0
        (add_nonneg Hr.hA e.hε.le) (Hr.reg e.hε).ml ((Hr.reg e.hε).cd1.of_le (by norm_num))
      exact ⟨g, (isGFMargin_iff ω _ _ g).2 hg⟩
  choose g hg using hex
  have clp : ∀ e : Idx, ContDiff ℝ 1 (iteratedDeriv 1 (regl l e.δ)) := fun e =>
    (Hl.reg e.hδ).cd1.of_le (by norm_num)
  have cg : ∀ e n ω, Continuous (g e n ω) := fun e n ω => IsGFMargin.cont (hg e n ω)
  have cgv : ∀ (e : Idx) n (ω : Ωm (Fin (N n)) (Fin (M n))),
      Continuous fun t => dualVMargin (XmM ω) (iteratedDeriv 1 (regl l e.δ)) ω.1 (g e n ω t) :=
    fun e n ω => cont_dualMargin (clp e) ω (cg e n ω)
  have cgv0 : ∀ (e : Idx) n (ω : Ωm (Fin (N n)) (Fin (M n))),
      Continuous fun t => dualV (Xm (toZeroΩ ω)) (iteratedDeriv 1 (regl l e.δ)) 0 (g e n ω t) :=
    fun e n ω => cont_dual (clp e) 0 (cg e n ω)
  have c0 : ∀ n ω, Continuous (γ n ω) := fun n ω => IsGFMargin.cont (hγ n ω)
  have c0v : ∀ n (ω : Ωm (Fin (N n)) (Fin (M n))),
      Continuous fun t => dualVMargin (XmM ω) (iteratedDeriv 1 l) ω.1 (γ n ω t) :=
    fun n ω => cont_dualMargin Hl.cd1 ω (c0 n ω)
  have c0v0 : ∀ n (ω : Ωm (Fin (N n)) (Fin (M n))),
      Continuous fun t => dualV (Xm (toZeroΩ ω)) (iteratedDeriv 1 l) 0 (γ n ω t) :=
    fun n ω => cont_dual Hl.cd1 0 (c0 n ω)
  -- constants (m = 0 since ξ = 0)
  set cw := Cw2 α 0 A (iteratedDeriv 1 l 0) s (iteratedDeriv 1 r 0) T
  set cv := Cv2 α 0 A (iteratedDeriv 1 l 0) s (iteratedDeriv 1 r 0) T
  obtain ⟨hcw, hcv, -, -⟩ : 0 ≤ cw ∧ 0 ≤ cv ∧ _ ∧ _ := consts_mono hα.le le_rfl hA hs zero_le_one le_rfl
  set dw := (Dw α 0 cw s T) ^ 2
  set dv := (Dv α 0 cw s T A) ^ 2
  set mm := T * cw + T * (cv / α)
  have p1 : 0 ≤ T * cw := by positivity
  have p2 : 0 ≤ T * (cv / α) := by positivity
  set DD := T * dw + T * (dv / α)
  have p3 : 0 ≤ T * dw := by positivity
  have p4 : 0 ≤ T * (dv / α) := by positivity
  -- bounds on G n via toZeroΩ
  have bR : ∀ e n, ∀ ω ∈ G n, avg (fun j => ‖trR hT (cg e n ω) j‖ ^ 2) ≤ mm := fun e n ω hω => by
    simp only [norm_trR]
    have hX0 := (opB_toZeroΩ_iff ω s).2 hω
    have hg0 := (isGFMargin_iff ω _ _ _).1 (hg e n ω)
    refine (avg_trW hT (cg e n ω) (B := cw) fun t ht => (reg_bounds Hl Hr hs hX0 hα.le le_rfl (hnp n) (hξ0 n)
      e.hε e.hδ e.hδ1 hg0 ht).1).trans ?_
    simp only [mm]; linarith
  have bL : ∀ e n, ∀ ω ∈ G n, avg (fun i => ‖trL hT (cgv e n ω) i‖ ^ 2) ≤ mm := fun e n ω hω => by
    have heq : ∀ i, ‖trL hT (cgv e n ω) i‖ = ‖trL hT (cgv0 e n ω) i‖ := fun i => by
      rw [trL_margin_eq hT (clp e) ω (cg e n ω) i, norm_sgn_smul]
    simp_rw [heq, norm_trL]
    have hX0 := (opB_toZeroΩ_iff ω s).2 hω
    have hg0 := (isGFMargin_iff ω _ _ _).1 (hg e n ω)
    refine (avg_trW hT (cgv0 e n ω) (B := cv / α) fun t ht => ((reg_bounds Hl Hr hs hX0 hα.le le_rfl (hnp n)
      (hξ0 n) e.hε e.hδ e.hδ1 hg0 ht).2).trans (le_of_eq (hpn n cv))).trans ?_
    simp only [mm]; linarith
  have dR : ∀ (e : Idx) n, ∀ ω ∈ G n, avg (fun j => ‖trR hT (cg e n ω) j - trR hT (c0 n ω) j‖ ^ 2) ≤
      DD * (e.ε + e.δ) ^ 2 := fun e n ω hω => by
    simp only [norm_trR_sub]
    have hX0 := (opB_toZeroΩ_iff ω s).2 hω
    have hg0 := (isGFMargin_iff ω _ _ _).1 (hg e n ω)
    have hγ0 := (isGFMargin_iff ω _ _ _).1 (hγ n ω)
    refine (avg_trW_sub hT (cg e n ω) (c0 n ω) (B := dw * (e.ε + e.δ) ^ 2) fun t ht =>
      (stab Hl Hr hs hX0 hα.le le_rfl (hnp n) (hξ0 n) e.hε e.hδ e.hδ1 hT hγ0 hg0 ht).1).trans ?_
    have := mul_nonneg p4 (sq_nonneg (e.ε + e.δ))
    simp only [DD]; linarith
  have dL : ∀ (e : Idx) n, ∀ ω ∈ G n, avg (fun i => ‖trL hT (cgv e n ω) i - trL hT (c0v n ω) i‖ ^ 2) ≤
      DD * (e.ε + e.δ) ^ 2 := fun e n ω hω => by
    have heq : ∀ i, ‖trL hT (cgv e n ω) i - trL hT (c0v n ω) i‖ =
        ‖trL hT (cgv0 e n ω) i - trL hT (c0v0 n ω) i‖ := fun i => by
      rw [trL_margin_eq hT (clp e) ω (cg e n ω) i, trL_margin_eq hT Hl.cd1 ω (c0 n ω) i,
        ← smul_sub, norm_sgn_smul]
    simp_rw [heq, norm_trL_sub]
    have hX0 := (opB_toZeroΩ_iff ω s).2 hω
    have hg0 := (isGFMargin_iff ω _ _ _).1 (hg e n ω)
    have hγ0 := (isGFMargin_iff ω _ _ _).1 (hγ n ω)
    refine (avg_trW_sub hT (cgv0 e n ω) (c0v0 n ω) (B := dv * (e.ε + e.δ) ^ 2 / α) fun t ht =>
      ((stab Hl Hr hs hX0 hα.le le_rfl (hnp n) (hξ0 n) e.hε e.hδ e.hδ1 hT hγ0 hg0 ht).2).trans
        (le_of_eq (hpn n _))).trans ?_
    have h1 := mul_nonneg p3 (sq_nonneg (e.ε + e.δ))
    have h2 : T * (dv * (e.ε + e.δ) ^ 2 / α) = T * (dv / α) * (e.ε + e.δ) ^ 2 := by ring
    rw [h2]; simp only [DD]; linarith
  -- uniform ball bound (note avg ‖sgn (ω.1 i)‖^2 = 1)
  set m₁ := 2 * mm + 8 * DD + 1
  have hmm : 0 ≤ mm := add_nonneg p1 p2
  have hDD : 0 ≤ DD := add_nonneg p3 p4
  have hξm : ∀ n, ∀ ω : Ωm (Fin (N n)) (Fin (M n)), avg (fun i => ‖sgn (ω.1 i)‖ ^ 2) ≤ m₁ := fun n ω => by
    have : avg (fun i => ‖sgn (ω.1 i)‖ ^ 2) = 1 := by
      simp only [norm_sgn, one_pow, avg, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
      have hpos : (Fintype.card (Fin (N n)) : ℝ) ≠ 0 := by rw [Fintype.card_fin]; exact_mod_cast (D e₁).N_pos n |>.ne'
      exact inv_mul_cancel₀ hpos
    rw [this]; simp only [m₁]; linarith
  have b0R : ∀ n, ∀ ω ∈ G n, avg (fun j => ‖trR hT (c0 n ω) j‖ ^ 2) ≤ m₁ := fun n ω hω => by
    have h1 := avg_sq_tri (trR hT (c0 n ω)) (trR hT (cg e₁ n ω))
    have h2 := bR e₁ n ω hω
    have h3 := dR e₁ n ω hω
    simp only [norm_sub_rev (trR hT (cg e₁ n ω) _)] at h3
    have e4 : (e₁.ε + e₁.δ) ^ 2 = 4 := by norm_num [e₁]
    rw [e4] at h3; simp only [m₁]; linarith
  have b0L : ∀ n, ∀ ω ∈ G n, avg (fun i => ‖trL hT (c0v n ω) i‖ ^ 2) ≤ m₁ := fun n ω hω => by
    have h1 := avg_sq_tri (trL hT (c0v n ω)) (trL hT (cgv e₁ n ω))
    have h2 := bL e₁ n ω hω
    have h3 := dL e₁ n ω hω
    simp only [norm_sub_rev (trL hT (cgv e₁ n ω) _)] at h3
    have e4 : (e₁.ε + e₁.δ) ^ 2 = 4 := by norm_num [e₁]
    rw [e4] at h3; simp only [m₁]; linarith
  have hmm1 : mm ≤ m₁ := by simp only [m₁]; linarith
  have hm1 : 0 ≤ m₁ := hmm.trans hmm1
  have hbad : ∀ {S : ∀ n, Set (Ωm (Fin (N n)) (Fin (M n)))}, (∀ n, ∀ ω ∈ G n, ω ∉ S n) →
      Tendsto (fun n => (PMarg (Fin (N n)) (Fin (M n)) PY).real (S n)) atTop (𝓝 0) := fun {S} h =>
    squeeze_zero (fun _ => measureReal_nonneg)
      (fun n => measureReal_mono (show S n ⊆ (G n)ᶜ from fun ω hω hω' => h n ω hω' hω)) hG
  -- `K → ∞` at fixed `(ε, δ)`
  have inner : ∀ e : Idx, ∃ Linf : 𝒜, Tendsto (Lim e) atTop (𝓝 Linf) ∧
      ∀ τ > 0, Tendsto (fun n => (PMarg (Fin (N n)) (Fin (M n)) PY).real
        {ω | τ < dist (ζ n (fun i => sgn (ω.1 i)) (trL hT (cgv e n ω)) (trR hT (cg e n ω))) Linf})
        atTop (𝓝 0) := by
    intro e
    obtain ⟨c, hc, hrate⟩ := (D e).rate4 hT (psiD_hyp Hl e.hδ) (psiD_inv Hl e.hδ)
      (μ := min (1 / (1 / e.ε)) (1 / (A + e.δ))) (L := max (L + e.ε) (1 / e.δ))
      (lt_min (Hr.reg e.hε).inv_pos (one_div_pos.2 (psiD_hyp Hl e.hδ).hA))
      (lt_max_of_lt_left (Hr.reg e.hε).κ_pos)
      ((psiD_hyp Hl e.hδ).ml.weaken (min_le_right _ _) (le_max_right _ _))
      ((Hr.reg e.hε).ml.weaken (min_le_left _ _) (le_max_left _ _)) ((Hr.reg e.hε).cd1.of_le (by norm_num))
      (clp e).continuous (g e) (hg e) (cgv e)
    refine mo_unif (fun n => PMarg (Fin (N n)) (Fin (M n)) PY) atTop
      (fun K n ω => ζ n (fun i => sgn (ω.1 i)) (fun i => rdLL hT ((D e).yL K n ω i))
        fun j => rdRR hT ((D e).yR K n ω j))
      (fun n ω => ζ n (fun i => sgn (ω.1 i)) (trL hT (cgv e n ω)) (trR hT (cg e n ω))) (Lim e)
      (fun τ hτ => ?_) (hfix e)
    obtain ⟨d, hd, hu⟩ := hζ (2 * m₁ + 2) τ hτ
    filter_upwards [hc.eventually (gt_mem_nhds (lt_min hd one_pos))] with K hK
    have hK1 : c K ≤ d := hK.le.trans (min_le_left _ _)
    have hK2 : c K ≤ 1 := hK.le.trans (min_le_right _ _)
    refine hbad fun n ω hω hn => hn ?_
    obtain ⟨r1, r2⟩ := hrate K n ω hω
    have t1 := avg_sq_tri (fun i => rdLL hT ((D e).yL K n ω i)) (trL hT (cgv e n ω))
    have t2 := avg_sq_tri (fun j => rdRR hT ((D e).yR K n ω j)) (trR hT (cg e n ω))
    have u1 := bL e n ω hω
    have u2 := bR e n ω hω
    exact hu n (fun i => sgn (ω.1 i)) _ _ _ _ ((hξm n ω).trans (by linarith)) (by linarith) (by linarith)
      (by linarith) (by linarith) (r1.trans hK1) (r2.trans hK1)
  choose Le hLe hYe using inner
  -- `(ε, δ) → 0`
  obtain ⟨ℓ, h1, h2⟩ := mo_unif (fun n => PMarg (Fin (N n)) (Fin (M n)) PY) idxF
    (fun e n ω => ζ n (fun i => sgn (ω.1 i)) (trL hT (cgv e n ω)) (trR hT (cg e n ω)))
    (fun n ω => ζ n (fun i => sgn (ω.1 i)) (trL hT (c0v n ω)) (trR hT (c0 n ω))) Le (fun τ hτ => by
      obtain ⟨d, hd, hu⟩ := hζ m₁ τ hτ
      have hlim : Tendsto (fun e : Idx => DD * (e.ε + e.δ) ^ 2) idxF (𝓝 0) := by
        simpa using idxF_sum.const_mul DD
      filter_upwards [hlim.eventually (gt_mem_nhds hd)] with e he
      refine hbad fun n ω hω hn => hn ?_
      exact hu n (fun i => sgn (ω.1 i)) _ _ _ _ (hξm n ω) ((bL e n ω hω).trans hmm1) (b0L n ω hω)
        ((bR e n ω hω).trans hmm1) (b0R n ω hω) ((dL e n ω hω).trans he.le) ((dR e n ω hω).trans he.le)) hYe
  exact ⟨Le, ℓ, hLe, h1, h2⟩

include Hr in
/-- **`thm:convex` class (a) for margin losses** with i.i.d. binary labels `y_i ∈ {±1}`. -/
theorem convex_margin_a (hT : 0 < T) (hM : Tendsto M atTop atTop)
    (D : CvxFamM (r := r) Hl T α PY N M) {𝒜 : Type*} [MetricSpace 𝒜] [CompleteSpace 𝒜]
    (Φ : Measure (ℝ × Tr2 T) → Measure (Tr2 T) → 𝒜) (hΦ : UCW2 Φ)
    (γ : ∀ n, Ωm (Fin (N n)) (Fin (M n)) → ℝ → EuclideanSpace ℝ (Fin (M n)))
    (hγ : ∀ n ω, IsGFMargin (XmM ω) (iteratedDeriv 1 l) (iteratedDeriv 1 r) ω.1 (γ n ω)) :
    ∃ (Le : Idx → 𝒜) (ℓ : 𝒜),
      (∀ e, Tendsto (fun K => Φ ((D e).lawL hT K) ((D e).lawR hT K)) atTop (𝓝 (Le e))) ∧
      Tendsto Le idxF (𝓝 ℓ) ∧
      ∀ τ > 0, Tendsto (fun n => (PMarg (Fin (N n)) (Fin (M n)) PY).real
        {ω | τ < dist (Φ
          (empM fun i => (sgn (ω.1 i), trL hT (cont_dualMargin Hl.cd1 ω (IsGFMargin.cont (hγ n ω))) i))
          (empM (trR hT (IsGFMargin.cont (hγ n ω))))) ℓ}) atTop (𝓝 0) := by
  let e₁ : Idx := ⟨1, 1, one_pos, le_rfl, one_pos, le_rfl⟩
  exact convex_margin_core Hl Hr hT hM D (fun n => obsΦ Φ n) (hΦ.ucObs (D e₁).N_pos (D e₁).M_pos)
    (fun e K => Φ ((D e).lawL hT K) ((D e).lawR hT K))
    (fun e K τ hτ => (D e).fix hT hM hΦ K hτ) γ hγ

include Hr in
/-- **`thm:convex` for margin losses: correlation functions** `p⁻¹ w(t)·w(t')` and `n⁻¹ v(t)·v(t')` in `L²((0,T)²)`. -/
theorem convex_margin_corr (hT : 0 < T) (hM : Tendsto M atTop atTop)
    (D : CvxFamM (r := r) Hl T α PY N M)
    (γ : ∀ n, Ωm (Fin (N n)) (Fin (M n)) → ℝ → EuclideanSpace ℝ (Fin (M n)))
    (hγ : ∀ n ω, IsGFMargin (XmM ω) (iteratedDeriv 1 l) (iteratedDeriv 1 r) ω.1 (γ n ω)) :
    (∃ Le ℓ, (∀ e, Tendsto (fun K => bilLim (tens (μT T)) (rdW hT) ((D e).S K).QR) atTop (𝓝 (Le e))) ∧
      Tendsto Le idxF (𝓝 ℓ) ∧ ∀ τ > 0, Tendsto (fun n => (PMarg (Fin (N n)) (Fin (M n)) PY).real
        {ω | τ < dist (avg fun j => tens (μT T) (trW hT (IsGFMargin.cont (hγ n ω)) j)
          (trW hT (IsGFMargin.cont (hγ n ω)) j)) ℓ}) atTop (𝓝 0)) ∧
    (∃ Le ℓ, (∀ e, Tendsto (fun K => bilLim (tens (μT T)) (rdV hT) ((D e).S K).QL) atTop (𝓝 (Le e))) ∧
      Tendsto Le idxF (𝓝 ℓ) ∧ ∀ τ > 0, Tendsto (fun n => (PMarg (Fin (N n)) (Fin (M n)) PY).real
        {ω | τ < dist (avg fun i =>
          tens (μT T) (trW hT (cont_dualMargin Hl.cd1 ω (IsGFMargin.cont (hγ n ω))) i)
            (trW hT (cont_dualMargin Hl.cd1 ω (IsGFMargin.cont (hγ n ω))) i)) ℓ}) atTop (𝓝 0)) := by
  have hB := lip_bilin (tens (μT T))
  have hBc : Continuous fun f : L2T T => tens (μT T) f f := PLip.continuous hB
  constructor
  · have hΘ : PLip (fun x : Tr2 T => tens (μT T) x.1 x.1) ‖tens (μT T)‖ :=
      PLip.comp_le (norm_nonneg _) hB (π := Prod.fst) norm_fst_le fun x y => norm_fst_le (x - y)
    obtain ⟨Le, ℓ, h1, h2, h3⟩ := convex_margin_a Hl Hr hT hM D _ (UCW2.intR (norm_nonneg _) hΘ) γ hγ
    refine ⟨Le, ℓ, fun e => (h1 e).congr fun K => ?_, h2, fun τ hτ => (h3 τ hτ).congr fun n => ?_⟩
    · have hc : Continuous fun x : Tr2 T => tens (μT T) x.1 x.1 := hBc.comp continuous_fst
      rw [GalFamM.lawR, integral_map (rdRR hT).continuous.measurable.aemeasurable hc.aestronglyMeasurable,
        ← (D e).momR K]
      exact integral_bilLim (tens (μT T)) (rdW hT) ((D e).int_νR K)
    · congr 1; ext ω; simp only [Set.mem_ofPred_eq]
      have hc : Continuous fun x : Tr2 T => tens (μT T) x.1 x.1 := hBc.comp continuous_fst
      rw [integral_empM_vec _ hc]; rfl
  · have hΘ : PLip (fun x : ℝ × Tr2 T => tens (μT T) x.2.2 x.2.2) ‖tens (μT T)‖ :=
      PLip.comp_le (norm_nonneg _) hB (π := fun x : ℝ × Tr2 T => x.2.2)
        (fun x => (norm_snd_le x.2).trans (norm_snd_le x))
        fun x y => (norm_snd_le (x.2 - y.2)).trans (norm_snd_le (x - y))
    obtain ⟨Le, ℓ, h1, h2, h3⟩ := convex_margin_a Hl Hr hT hM D _ (UCW2.intL (norm_nonneg _) hΘ) γ hγ
    refine ⟨Le, ℓ, fun e => (h1 e).congr fun K => ?_, h2, fun τ hτ => (h3 τ hτ).congr fun n => ?_⟩
    · have hc : Continuous fun x : ℝ × Tr2 T => tens (μT T) x.2.2 x.2.2 := hBc.comp continuous_snd.snd
      have hc2 : Continuous fun y : EKg K => tens (μT T) (rdV hT y) (rdV hT y) :=
        hBc.comp (rdV hT).continuous_of_finiteDimensional
      rw [GalFamM.lawL, integral_map (mapL hT).continuous.measurable.aemeasurable hc.aestronglyMeasurable,
        ← (D e).momL K]
      have hν : Integrable (fun y => ‖y‖ ^ 2) ((D e).νL K) :=
        integrable_sq_of_one_add (integrable_sq_rowLaw _ _ _ ((D e).h4L K))
      have hm : ((D e).νJ K).map Prod.snd = (D e).νL K := by
        rw [GalFamM.νJ, Measure.map_map measurable_snd (Bridge.RowConv.cont_rd continuous_sgn).measurable]
        have : (Prod.snd ∘ Bridge.RowConv.rd (K := Fin (K + 1) ⊕ Fin (K + 1)) sgn) = Prod.snd := rfl
        rw [this, jointLaw, Measure.map_map measurable_snd (measurable_jsol _)]; rfl
      rw [← integral_bilLim (tens (μT T)) (rdV hT) hν, ← hm,
        integral_map measurable_snd.aemeasurable hc2.aestronglyMeasurable]
      rfl
    · congr 1; ext ω; simp only [Set.mem_ofPred_eq]
      have hc : Continuous fun x : ℝ × Tr2 T => tens (μT T) x.2.2 x.2.2 := hBc.comp continuous_snd.snd
      rw [integral_empM_vec _ hc]; rfl

end MainMargin

/-! ### Logistic regression (`φ(u) = log(1 + e^{-u})`, unregularised or with any convex `r`) -/

/-- **`thm:convex` class (a) for unregularised logistic regression** (`ℓ(z; y) = log(1 + e^{-yz})`, `r ≡ 0`)
with binary labels `y_i ∈ {±1}`: the fixed points exist for every `(ε, δ, K)` and every class (a) functional
of the empirical trajectory laws converges in probability to the iterated DMFT limit. -/
theorem convex_logistic_a {T α : ℝ} (hT : 0 < T) (hα : 0 < α) {N M : ℕ → ℕ}
    (hN : ∀ n, 1 ≤ N n) (hNM : ∀ n, (N n : ℝ) = α * M n) (hM : Tendsto M atTop atTop)
    (PY : Measure Bool) [IsProbabilityMeasure PY]
    {𝒜 : Type*} [MetricSpace 𝒜] [CompleteSpace 𝒜]
    (Φ : Measure (ℝ × Tr2 T) → Measure (Tr2 T) → 𝒜) (hΦ : UCW2 Φ)
    (γ : ∀ n, Ωm (Fin (N n)) (Fin (M n)) → ℝ → EuclideanSpace ℝ (Fin (M n)))
    (hγ : ∀ n ω, IsGFMargin (XmM ω) (iteratedDeriv 1 logistic) (iteratedDeriv 1 fun _ => (0 : ℝ)) ω.1 (γ n ω)) :
    ∃ (D : CvxFamM (r := fun _ => (0 : ℝ)) logistic_lossHyp T α PY N M) (Le : Idx → 𝒜) (ℓ : 𝒜),
      (∀ e, Tendsto (fun K => Φ ((D e).lawL hT K) ((D e).lawR hT K)) atTop (𝓝 (Le e))) ∧
      Tendsto Le idxF (𝓝 ℓ) ∧
      ∀ τ > 0, Tendsto (fun n => (PMarg (Fin (N n)) (Fin (M n)) PY).real
        {ω | τ < dist (Φ
          (empM fun i => (sgn (ω.1 i), trL hT (cont_dualMargin logistic_lossHyp.cd1 ω (IsGFMargin.cont (hγ n ω))) i))
          (empM (trR hT (IsGFMargin.cont (hγ n ω))))) ℓ}) atTop (𝓝 0) := by
  obtain ⟨D, -⟩ := convexFamM_exists logistic_lossHyp zero_lossHyp hT hα hN hNM PY
  obtain ⟨Le, ℓ, h1, h2, h3⟩ := convex_margin_a logistic_lossHyp zero_lossHyp hT hM D Φ hΦ γ hγ
  exact ⟨D, Le, ℓ, h1, h2, h3⟩

/-! ### Deterministic (conditioned) binary labels: `R`-side class (a) observables -/

/-- **`thm:convex` class (a) for deterministic (conditioned) binary labels** `y : ∀ n, Fin (N n) → Bool`
(arbitrary, with no i.i.d. or frequency-convergence assumption): for any `R`-side class (a) functional `Φ(μ̂^R)`
(such as `p⁻¹ w(t)·w(t')` or `p⁻¹ Σ_j Θ(w_j)`), `Φ(empM (w_j, −w_j))` converges in probability over `G` to
the iterated DMFT limit. -/
theorem convex_margin_det_R {l r : ℝ → ℝ} {A B₃ B₄ L C₃ C₄ : ℝ} (Hl : LossHyp l A B₃ B₄)
    (Hr : LossHyp r L C₃ C₄) {T α : ℝ} (hT : 0 < T) (hα : 0 < α) {N M : ℕ → ℕ}
    (hN : ∀ n, 1 ≤ N n) (hNM : ∀ n, (N n : ℝ) = α * M n) (hM : Tendsto M atTop atTop)
    (y : ∀ n, Fin (N n) → Bool)
    {𝒜 : Type*} [MetricSpace 𝒜] [CompleteSpace 𝒜]
    (Φ : Measure (Tr2 T) → 𝒜) (hΦ : UCW2 (fun (_ : Measure (ℝ × Tr2 T)) (ν : Measure (Tr2 T)) => Φ ν))
    (γ : ∀ n, (Fin (N n) × Fin (M n) → ℝ) → ℝ → EuclideanSpace ℝ (Fin (M n)))
    (hγ : ∀ n G, IsGFMargin (XmM (y n, G)) (iteratedDeriv 1 l) (iteratedDeriv 1 r) (y n) (γ n G)) :
    ∃ (D : CvxFam (r := r) Hl T α (Measure.dirac 0) N M) (Le : Idx → 𝒜) (ℓ : 𝒜),
      (∀ e, Tendsto (fun K => Φ ((D e).lawR hT K)) atTop (𝓝 (Le e))) ∧
      Tendsto Le idxF (𝓝 ℓ) ∧
      ∀ τ > 0, Tendsto (fun n => (Measure.pi fun _ : Fin (N n) × Fin (M n) => gaussianReal 0 1).real
        {G | τ < dist (Φ (empM (trR hT (IsGFMargin.cont (hγ n G))))) ℓ}) atTop (𝓝 0) := by
  obtain ⟨D, -⟩ := convexFam_exists (r := r) Hl Hr hT hα hN hNM (Measure.dirac 0)
    (integrable_dirac' (by fun_prop) (by simp)) (integrable_dirac' (by fun_prop) (by simp))
  -- Build the `ξ = 0` gradient flow `γ₀` on `Ωc`: at `(0, G)` it equals `γ n (signMat (y n) G)`
  have hγ0 : ∀ n (ω : Ωc (Fin (N n)) (Fin (M n))),
      ∃ g, IsGF (Xm ω) (iteratedDeriv 1 l) (iteratedDeriv 1 r) ω.1 g := fun n ω =>
    gf0_exists Hl Hr (Xm ω) ω.1
  choose γ₀ hγ₀ using hγ0
  obtain ⟨Le, ℓ, h1, h2, h3⟩ := convex_a Hl Hr hT hM
    (integrable_dirac' (by fun_prop) (by simp)) D (fun _ ν => Φ ν) hΦ γ₀ hγ₀
  refine ⟨D, Le, ℓ, h1, h2, fun τ hτ => ?_⟩
  refine squeeze_zero (fun _ => measureReal_nonneg) (fun n => ?_) (h3 τ hτ)
  -- By uniqueness of the gradient flow on `[0, T]`, `γ n G = γ₀ n (0, signMat (y n) G)` on `[0, T]`
  have huniq : ∀ G : Fin (N n) × Fin (M n) → ℝ,
      EqOn (γ n G) (γ₀ n (fun _ => 0, signMat (y n) G)) (Icc 0 T) := fun G => by
    have h1g : IsGF (Xm (toZeroΩ (y n, G))) (iteratedDeriv 1 l) (iteratedDeriv 1 r) 0 (γ n G) :=
      (isGFMargin_iff (y n, G) _ _ _).1 (hγ n G)
    have h2g : IsGF (Xm (toZeroΩ (y n, G))) (iteratedDeriv 1 l) (iteratedDeriv 1 r) 0
        (γ₀ n (toZeroΩ (y n, G))) := hγ₀ n (toZeroΩ (y n, G))
    set X := Xm (toZeroΩ (y n, G))
    set s := √(∑ i, ∑ j, X i j ^ 2)
    have hlip : LipschitzWith (A * s ^ 2 + L).toNNReal
        fun w => -gradF X (iteratedDeriv 1 l) (iteratedDeriv 1 r) 0 w := by
      refine LipschitzWith.of_dist_le_mul fun w w' => ?_
      rw [Real.coe_toNNReal _ (by have := Hl.hA; have := Hr.hA; positivity),
        dist_eq_norm, dist_eq_norm, neg_sub_neg, norm_sub_rev]
      exact gradF_lip 0 (Real.sqrt_nonneg _) (opB_fro X) Hl.hA Hr.hA Hl.ml.lip Hr.ml w w'
    exact flow_unique hlip (IsGF.cont 0 h1g).continuousOn (fun t _ => (h1g.2 t).hasDerivWithinAt)
      (IsGF.cont 0 h2g).continuousOn (fun t _ => (h2g.2 t).hasDerivWithinAt) (h1g.1.trans h2g.1.symm)
  set S₀ : Set (Fin (N n) × Fin (M n) → ℝ) :=
    {G | τ < dist (Φ (empM (trR hT (IsGF.cont 0 (hγ₀ n (fun _ => 0, G)))))) ℓ}
  have hpre : {G | τ < dist (Φ (empM (trR hT (IsGFMargin.cont (hγ n G))))) ℓ} =
      signMat (y n) ⁻¹' S₀ := by
    ext G
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, S₀]
    have eW : ∀ j, trW hT (IsGFMargin.cont (hγ n G)) j =
        trW hT (IsGF.cont 0 (hγ₀ n (fun _ => 0, signMat (y n) G))) j := fun j => by
      refine MemLp.toLp_congr _ _ ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      exact congrFun (congrArg WithLp.ofLp (huniq G ⟨ht.1.le, ht.2⟩)) j
    have e : trR hT (IsGFMargin.cont (hγ n G)) =
        trR hT (IsGF.cont 0 (hγ₀ n (fun _ => 0, signMat (y n) G))) := by
      funext j
      exact Prod.ext (eW j) (congrArg Neg.neg (eW j))
    rw [e]
  let eSign : (Fin (N n) × Fin (M n) → ℝ) ≃ᵐ (Fin (N n) × Fin (M n) → ℝ) := {
    toFun := signMat (y n)
    invFun := signMat (y n)
    left_inv := fun G => funext fun ij => by simp [signMat, ← mul_assoc, sgn_mul_self]
    right_inv := fun G => funext fun ij => by simp [signMat, ← mul_assoc, sgn_mul_self]
    measurable_toFun := (continuous_signMat (y n)).measurable
    measurable_invFun := (continuous_signMat (y n)).measurable
  }
  have hmp : MeasurePreserving eSign
      (Measure.pi fun _ : Fin (N n) × Fin (M n) => gaussianReal 0 1)
      (Measure.pi fun _ : Fin (N n) × Fin (M n) => gaussianReal 0 1) :=
    mp_signMat (κ := Fin (M n)) (y n)
  have hPc : Pc (Fin (N n)) (Fin (M n)) (Measure.dirac 0) =
      (Measure.pi fun _ : Fin (N n) × Fin (M n) => gaussianReal 0 1).map
        (fun G => (fun _ : Fin (N n) => (0 : ℝ), G)) := by
    ext s hs
    rw [Pc, Measure.prod_apply hs, Measure.map_apply (measurable_prodMk_left (x := fun _ : Fin (N n) => (0 : ℝ))) hs]
    have hcongr : ∫⁻ x, (Measure.pi fun _ : Fin (N n) × Fin (M n) => gaussianReal 0 1) (Prod.mk x ⁻¹' s)
        ∂(Measure.pi fun _ : Fin (N n) => Measure.dirac (0 : ℝ)) =
        ∫⁻ _, (Measure.pi fun _ : Fin (N n) × Fin (M n) => gaussianReal 0 1)
          (Prod.mk (fun _ : Fin (N n) => (0 : ℝ)) ⁻¹' s)
        ∂(Measure.pi fun _ : Fin (N n) => Measure.dirac (0 : ℝ)) := by
      refine lintegral_congr_ae ?_
      filter_upwards [ae_eq_zero_pi_dirac (Fin (N n))] with x hx
      rw [hx]
    rw [hcongr, lintegral_const, measure_univ, mul_one]
  rw [measureReal_def, measureReal_def, hpre, hPc]
  refine ENNReal.toReal_mono (measure_ne_top _ _) ?_
  rw [show (signMat (y n) ⁻¹' S₀) = eSign ⁻¹' S₀ from rfl, hmp.measure_preimage_equiv]
  exact Measure.le_map_apply (measurable_prodMk_left (x := fun _ : Fin (N n) => (0 : ℝ))).aemeasurable
    {ω : Ωc (Fin (N n)) (Fin (M n)) | τ < dist (Φ (empM (trR hT (IsGF.cont ω.1 (hγ₀ n ω))))) ℓ}

end FrozenCGMT.BENRow
