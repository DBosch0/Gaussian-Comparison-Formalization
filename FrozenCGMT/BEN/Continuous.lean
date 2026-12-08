/-
**The continuous-time limit** (`thm:ben-ct`, and its part of `thm:reg`).

`GalFam`: for every Galerkin dimension `K + 1`, row problems that represent the BEN action, constants for all sizes
`(N n, M n)`, and a population fixed point. `GalFam.ct`: let `w` be the gradient flow of
`Σ_i ℓ((Xw)_i − ξ_i) + Σ_j r(w_j)` from `0`, `v = ℓ'(Xw − ξ)`, with `X_ij = G_ij/√p` and i.i.d. labels. As `n → ∞`, in
probability (`CtConcl`):
* `p⁻¹ w(t)·w(t')` and `n⁻¹ v(t)·v(t')` converge in `L²((0,T)²)` to the limits `K → ∞` of the correlations
  `Σ_ab Q_ab w_a(t) w_b(t')` of the fixed points, and `p⁻¹|w(T)|²` converges to the limit of its Galerkin value;
* the empirical laws of the trajectories `w_j` and `v_i` converge against pseudo-Lipschitz functionals on `L²(0, T)`
  (which contain the `C²` functionals with bounded Hessian, `lip_of_hess`).
-/
import FrozenCGMT.BEN.CtBounds

open MeasureTheory RealInnerProductSpace Filter Topology ProbabilityTheory Set FrozenCGMT.Bridge FrozenCGMT.Gauss
  FrozenCGMT.BENP

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000

namespace FrozenCGMT.BENRow

/-- An average of continuous functions is continuous. -/
lemma continuous_avg {τ Y : Type*} [Fintype τ] [TopologicalSpace Y] {f : τ → Y → ℝ} (h : ∀ j, Continuous (f j)) :
    Continuous fun y => avg fun j => f j y := by
  have h1 : Continuous fun y => ∑ j, f j y := continuous_finsetSum _ fun j _ => h j
  exact h1.const_smul (Fintype.card τ : ℝ)⁻¹

/-- The second moments of the law of `sol` are the integrals of `YQ`. -/
lemma rowLaw_moment {K Ξ : Type*} [Fintype K] [DecidableEq K] [TopologicalSpace Ξ] [MeasurableSpace Ξ]
    [OpensMeasurableSpace Ξ] [SecondCountableTopology Ξ] (G : RowSide Ξ K) (Sg : Matrix K K ℝ) (P : Measure Ξ)
    [IsProbabilityMeasure P] (hg4 : Integrable (fun ξ => ‖G.g ξ 0‖ ^ 4) P) (a b : K) :
    ∫ y, y a * y b ∂(rowLaw G Sg P) = ∫ ξ, YQ G Sg a b ξ ∂P := by
  have hca : ∀ a : K, Continuous fun y : EuclideanSpace ℝ K => y a := fun a =>
    (EuclideanSpace.proj (𝕜 := ℝ) a).continuous
  have hc : Continuous fun y : EuclideanSpace ℝ K => y a * y b := (hca a).mul (hca b)
  rw [rowLaw, integral_map (aemeasurable_sol G Sg P) hc.aestronglyMeasurable]
  have hi : Integrable (fun p : Ξ × EuclideanSpace ℝ K => G.sol p.1 p.2 a * G.sol p.1 p.2 b)
      (P.prod (multivariateGaussian 0 Sg)) := by
    have h1 := (integrable_map_measure (by fun_prop) (aemeasurable_sol G Sg P)).1 (integrable_sq_rowLaw G Sg P hg4)
    refine h1.mono' (hc.comp G.continuous_sol).aestronglyMeasurable (Eventually.of_forall fun p => ?_)
    set y := G.sol p.1 p.2
    show ‖y a * y b‖ ≤ 1 + ‖y‖ ^ 2
    have h1 : |y a| ≤ ‖y‖ := by simpa using PiLp.norm_apply_le y a
    have h2 : |y b| ≤ ‖y‖ := by simpa using PiLp.norm_apply_le y b
    rw [Real.norm_eq_abs, abs_mul]
    nlinarith [mul_le_mul h1 h2 (abs_nonneg _) (norm_nonneg y)]
  rw [integral_prod _ hi]
  rfl

/-! ### The Galerkin problems at all dimensions -/

/-- **The Galerkin problems at all dimensions and sizes**, with their population fixed points. -/
structure GalFam (ψ r' : ℝ → ℝ) (T α : ℝ) (PL : Measure ℝ) (N M : ℕ → ℕ) where
  Q : ℕ → ∀ n, Est.Consts (Fin (N n)) (Fin (M n))
  same : ∀ K n, SameScalars (Q K n) (Q K 0)
  hα : ∀ K, (Q K 0).α = α
  FL : ∀ K, RowSide ℝ (Fin (K + 1) ⊕ Fin (K + 1))
  FR : ∀ K, RowSide Unit (Fin (K + 1) ⊕ Fin (K + 1))
  H : ∀ K, PopHyp (Q K 0) (FL K) (FR K) PL (Measure.dirac ())
  S : ∀ K, PopSol (Q K 0) (FL K) (FR K) PL (Measure.dirac ())
  hgL : ∀ K, (FL K).g = gL ψ T
  hgR : ∀ K, RPair T ((FR K).g ()) r'
  h4L : ∀ K, Integrable (fun ξ => ‖(FL K).g ξ 0‖ ^ 4) PL
  h4R : ∀ K, Integrable (fun ς => ‖(FR K).g ς 0‖ ^ 4) (Measure.dirac ())

namespace GalFam

variable {ψ r' : ℝ → ℝ} {T α : ℝ} {PL : Measure ℝ} [IsProbabilityMeasure PL] {N M : ℕ → ℕ}
  (D : GalFam ψ r' T α PL N M)

/-- The limit law of the `L`-rows. -/
noncomputable def νL (K : ℕ) : Measure (EKg K) := rowLaw ((D.FL K).withT (D.S K).tL) (D.S K).QR PL
/-- The limit law of the `R`-rows. -/
noncomputable def νR (K : ℕ) : Measure (EKg K) :=
  rowLaw ((D.FR K).withT (D.S K).tR) (α • (D.S K).QL) (Measure.dirac ())

theorem momL (K : ℕ) : (Matrix.of fun a b => ∫ y, y a * y b ∂(D.νL K)) = (D.S K).QL := by
  ext a b
  have h := rowLaw_moment ((D.FL K).withT (D.S K).tL) (D.S K).QR PL (D.h4L K) a b
  have h2 := (D.S K).eQL a b
  exact h.trans h2

theorem momR (K : ℕ) : (Matrix.of fun a b => ∫ y, y a * y b ∂(D.νR K)) = (D.S K).QR := by
  ext a b
  have h := rowLaw_moment ((D.FR K).withT (D.S K).tR) (α • (D.S K).QL) (Measure.dirac ()) (D.h4R K) a b
  have h2 := (D.S K).eQR a b
  rw [D.hα K] at h2
  exact h.trans h2

include D

lemma N_pos (n : ℕ) : 0 < N n := by
  have := (D.Q 0 n).hn
  rw [Fintype.card_fin] at this
  exact_mod_cast lt_of_lt_of_le one_pos this

lemma hNM (n : ℕ) : (N n : ℝ) = α * M n := by
  have := (D.Q 0 n).hnp
  rwa [Fintype.card_fin, Fintype.card_fin, (D.same 0 n).hα, D.hα] at this

lemma α_pos : 0 < α := by rw [← D.hα 0]; exact (D.Q 0 0).hα

lemma M_pos (n : ℕ) : 0 < M n := by
  rcases Nat.eq_zero_or_pos (M n) with h | h
  · have h1 := D.hNM n
    have h2 : (0:ℝ) < N n := by exact_mod_cast D.N_pos n
    rw [h] at h1; simp at h1; rw [h1] at h2; simp at h2
  · exact h

/-- The saddle point at Galerkin dimension `K + 1`, on the common space. -/
noncomputable def sd (K n : ℕ) (ω : Ωc (Fin (N n)) (Fin (M n))) :=
  sad ((D.S K).transfer (D.Q K n) (D.same K n)) ((D.H K).transfer (D.same K n)) (Sm ω)

/-- Its `L`-rows and `R`-rows. -/
noncomputable def yL (K n : ℕ) (ω : Ωc (Fin (N n)) (Fin (M n))) (i : Fin (N n)) : EKg K := rowL (Sum.inl i) (D.sd K n ω)
noncomputable def yR (K n : ℕ) (ω : Ωc (Fin (N n)) (Fin (M n))) (j : Fin (M n)) : EKg K := rowL (Sum.inr j) (D.sd K n ω)

omit D in
lemma Tm_Sm {ι κ K Y : Type*} [Fintype ι] [Fintype κ] [Fintype K] [DecidableEq ι] [DecidableEq κ] [DecidableEq K]
    [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y] [SecondCountableTopology Y]
    (ω : ΩcY ι κ Y) : Tm (K := K) (Sm ω) = ω := by
  refine Prod.ext rfl (funext fun ij => ?_)
  simp [Tm, Sm]

/-- **The rows solve the Galerkin equations.** -/
theorem crit (K n : ℕ) (ω : Ωc (Fin (N n)) (Fin (M n))) :
    Crit (Xm ω) (fun i => gL ψ T (ω.1 i)) ((D.FR K).g ()) (D.yL K n ω) (D.yR K n ω) := by
  have h := crit_model ((D.S K).transfer (D.Q K n) (D.same K n)) ((D.H K).transfer (D.same K n)) (Sm ω)
  rw [Tm_Sm, D.hgL] at h
  exact h

omit D in
lemma continuous_sad {ι κ Y : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] {Kg : ℕ}
    [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y] [SecondCountableTopology Y] [Zero Y] {PY : Measure Y}
    {Q : Est.Consts ι κ} {FL : RowSide Y (Fin Kg ⊕ Fin Kg)} {FR : RowSide Unit (Fin Kg ⊕ Fin Kg)}
    {PR : Measure Unit} (S : PopSol Q FL FR PY PR) (H : PopHyp Q FL FR PY PR) : Continuous (sad S H) := by
  have h := (S.family H (fun _ => (0:Y), fun _ => ())).continuous_X
  have h2 := h.comp (continuous_fst.prodMk ((continuous_thS 1).comp continuous_snd))
  exact h2

variable (hM : Tendsto M atTop atTop)
include hM

lemma N_tendsto : Tendsto (fun n => (N n : ℝ)) atTop atTop := by
  simp_rw [D.hNM]
  exact (tendsto_natCast_atTop_atTop.comp hM).const_mul_atTop D.α_pos

lemma card_tendsto : Tendsto (fun n => (Fintype.card (Fin (N n)) : ℝ)) atTop atTop := by
  simp_rw [Fintype.card_fin]; exact D.N_tendsto hM

/-- **Convergence of the `R`-rows on the common space, for every `K`.** -/
theorem convR (K : ℕ) : RowConv (fun n => Pc (Fin (N n)) (Fin (M n)) PL) (D.yR K) (D.νR K) := by
  intro f C hf hC hb t ht
  haveI : ∀ n, Nonempty (Fin (N n)) := fun n => ⟨⟨0, D.N_pos n⟩⟩
  haveI : ∀ n, Nonempty (Fin (M n)) := fun n => ⟨⟨0, D.M_pos n⟩⟩
  have hS := (D.S K).seqHyp (D.H K) (D.h4L K) (D.h4R K) (D.Q K) (D.same K) (0:ℝ) () (D.card_tendsto hM)
  have h := (seqR_joint_weak hS).2 (integrable_const (‖(():Unit)‖ ^ 4)) (fun q => f q.2) C
    (hf.comp continuous_snd) hC (fun q => (hb q.2).trans
      (mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg ‖q.1‖]) hC)) t ht
  have h' := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h
  refine h'.congr fun n => ?_
  set S' := (D.S K).transfer (D.Q K n) (D.same K n)
  set H' := (D.H K).transfer (D.same K n)
  let Z : ((Fin (N n) → ℝ) × (Fin (M n) → Unit)) ×
      (Fin (NC (Fin (N n)) (Fin (M n)) (Fin (K + 1) ⊕ Fin (K + 1)) + 1) → ℝ) → ℝ :=
    fun ω => avg fun j => f (rowL (Sum.inr j) (sad S' H' ω))
  have hZ : Continuous Z := by
    have h1 : ∀ j, Continuous fun ω => f (rowL (Sum.inr j) (sad S' H' ω)) := fun j =>
      hf.comp ((rowL (Sum.inr j)).continuous.comp (continuous_sad S' H'))
    exact continuous_avg h1
  have htr := transfer PL hZ (fun ω => by simp only [Z, sad_inv]) (∫ y, f y ∂(D.νR K)) t
  have hl : Pc (Fin (N n)) (Fin (M n)) PL {ω | t ≤ |avg (fun j => f (D.yR K n ω j)) - ∫ y, f y ∂(D.νR K)|} =
    Pn (ι := fun n => Fin (N n)) (κ := fun n => Fin (M n))
      (N := fun n => NC (Fin (N n)) (Fin (M n)) (Fin (K + 1) ⊕ Fin (K + 1))) PL (Measure.dirac ()) n
      {ω | t ≤ |Z ω - ∫ y, f y ∂(D.νR K)|} := htr
  show (_ : ENNReal).toReal = (_ : Measure _).real _
  rw [measureReal_def, hl]
  refine congrArg (fun B => ENNReal.toReal ((Pn (ι := fun n => Fin (N n)) (κ := fun n => Fin (M n))
      (N := fun n => NC (Fin (N n)) (Fin (M n)) (Fin (K + 1) ⊕ Fin (K + 1))) PL (Measure.dirac ()) n) B)) ?_
  ext ω
  have e1 := integral_empJRR (F := (D.S K).seqFam (D.H K) (D.Q K) (D.same K) (0:ℝ) ()) n ω
    (f := fun q => f q.2) (hf.measurable.comp measurable_snd)
  have e2 : ∫ q, f q.2 ∂(jointLaw ((D.FR K).withT (D.S K).tR) ((D.Q K 0).α • (D.S K).QL) (Measure.dirac ())) =
      ∫ y, f y ∂(D.νR K) := by
    rw [D.hα K, νR, ← jointLaw_snd, integral_map measurable_snd.aemeasurable hf.aestronglyMeasurable]
  simp only [Set.mem_setOf_eq]
  rw [e1]
  refine iff_of_eq (congrArg₂ (fun u v : ℝ => t ≤ |u - v|) rfl e2)

/-- **Convergence of the `L`-rows on the common space, for every `K`.** -/
theorem convL (hm4 : Integrable (fun ξ : ℝ => ‖ξ‖ ^ 4) PL) (K : ℕ) :
    RowConv (fun n => Pc (Fin (N n)) (Fin (M n)) PL) (D.yL K) (D.νL K) := by
  intro f C hf hC hb t ht
  haveI : ∀ n, Nonempty (Fin (N n)) := fun n => ⟨⟨0, D.N_pos n⟩⟩
  haveI : ∀ n, Nonempty (Fin (M n)) := fun n => ⟨⟨0, D.M_pos n⟩⟩
  have hS := (D.S K).seqHyp (D.H K) (D.h4L K) (D.h4R K) (D.Q K) (D.same K) (0:ℝ) () (D.card_tendsto hM)
  have h := (seq_joint_weak hS).2 hm4 (fun q => f q.2) C
    (hf.comp continuous_snd) hC (fun q => (hb q.2).trans
      (mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg ‖q.1‖]) hC)) t ht
  have h' := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h
  refine h'.congr fun n => ?_
  set S' := (D.S K).transfer (D.Q K n) (D.same K n)
  set H' := (D.H K).transfer (D.same K n)
  let Z : ((Fin (N n) → ℝ) × (Fin (M n) → Unit)) ×
      (Fin (NC (Fin (N n)) (Fin (M n)) (Fin (K + 1) ⊕ Fin (K + 1)) + 1) → ℝ) → ℝ :=
    fun ω => avg fun i => f (rowL (Sum.inl i) (sad S' H' ω))
  have hZ : Continuous Z := by
    have h1 : ∀ j, Continuous fun ω => f (rowL (Sum.inl j) (sad S' H' ω)) := fun j =>
      hf.comp ((rowL (Sum.inl j)).continuous.comp (continuous_sad S' H'))
    exact continuous_avg h1
  have htr := transfer PL hZ (fun ω => by simp only [Z, sad_inv]) (∫ y, f y ∂(D.νL K)) t
  have hl : Pc (Fin (N n)) (Fin (M n)) PL {ω | t ≤ |avg (fun j => f (D.yL K n ω j)) - ∫ y, f y ∂(D.νL K)|} =
    Pn (ι := fun n => Fin (N n)) (κ := fun n => Fin (M n))
      (N := fun n => NC (Fin (N n)) (Fin (M n)) (Fin (K + 1) ⊕ Fin (K + 1))) PL (Measure.dirac ()) n
      {ω | t ≤ |Z ω - ∫ y, f y ∂(D.νL K)|} := htr
  show (_ : ENNReal).toReal = (_ : Measure _).real _
  rw [measureReal_def, hl]
  refine congrArg (fun B => ENNReal.toReal ((Pn (ι := fun n => Fin (N n)) (κ := fun n => Fin (M n))
      (N := fun n => NC (Fin (N n)) (Fin (M n)) (Fin (K + 1) ⊕ Fin (K + 1))) PL (Measure.dirac ()) n) B)) ?_
  ext ω
  have e1 := integral_empJ (F := (D.S K).seqFam (D.H K) (D.Q K) (D.same K) (0:ℝ) ()) n ω
    (f := fun q => f q.2) (hf.measurable.comp measurable_snd)
  have e2 : ∫ q, f q.2 ∂(jointLaw ((D.FL K).withT (D.S K).tL) (D.S K).QR PL) =
      ∫ y, f y ∂(D.νL K) := by
    rw [νL, ← jointLaw_snd, integral_map measurable_snd.aemeasurable hf.aestronglyMeasurable]
  simp only [Set.mem_setOf_eq]
  rw [e1]
  refine iff_of_eq (congrArg₂ (fun u v : ℝ => t ≤ |u - v|) rfl e2)

omit D hM in
/-- The good event: `‖X‖ ≤ √α + 2` and `Σξ_i² ≤ (Eξ² + 1) n`. -/
def good (α : ℝ) (PL : Measure ℝ) (n p : ℕ) : Set (Ωc (Fin n) (Fin p)) :=
  {ω | OpB (Xm ω) (√α + 2) ∧ ∑ i, ω.1 i ^ 2 ≤ ((∫ ξ, ξ ^ 2 ∂PL) + 1) * n}

/-- **The good event has probability `→ 1`.** -/
theorem good_tendsto (hm4 : Integrable (fun ξ : ℝ => ‖ξ‖ ^ 4) PL) :
    Tendsto (fun n => (Pc (Fin (N n)) (Fin (M n)) PL).real (good α PL (N n) (M n))ᶜ) atTop (𝓝 0) := by
  have h1 := opB_tendsto D.α_pos N M D.hNM hM PL
  set v := variance (fun ξ : ℝ => ξ ^ 2) PL
  have hY : MemLp (fun ξ : ℝ => ξ ^ 2) 2 PL := by
    refine (memLp_two_iff_integrable_sq (continuous_id.pow 2).aestronglyMeasurable).2 ?_
    refine hm4.congr (Eventually.of_forall fun ξ => ?_)
    show ‖ξ‖ ^ 4 = (ξ ^ 2) ^ 2
    rw [Real.norm_eq_abs, ← sq_abs ξ]; ring
  have h2 : Tendsto (fun n => v / N n) atTop (𝓝 0) := (D.N_tendsto hM).const_div_atTop v
  have h3 := h1.add h2
  rw [add_zero] at h3
  refine squeeze_zero (fun _ => measureReal_nonneg) (fun n => ?_) h3
  haveI : Nonempty (Fin (N n)) := ⟨⟨0, D.N_pos n⟩⟩
  have hN : (0:ℝ) < N n := by exact_mod_cast D.N_pos n
  set B : Set (Fin (N n) → ℝ) :=
    {ξ | (1:ℝ) ≤ |(Fintype.card (Fin (N n)) : ℝ)⁻¹ * ∑ i, ξ i ^ 2 - ∫ x, x ^ 2 ∂PL|}
  have hsub : (good α PL (N n) (M n))ᶜ ⊆ {ω | ¬ OpB (Xm ω) (√α + 2)} ∪ B ×ˢ univ := by
    intro ω hω
    by_cases ho : OpB (Xm ω) (√α + 2)
    · right
      refine ⟨?_, mem_univ _⟩
      have hn : ¬ ∑ i, ω.1 i ^ 2 ≤ ((∫ ξ, ξ ^ 2 ∂PL) + 1) * N n := fun h => hω ⟨ho, h⟩
      rw [not_le] at hn
      have : (∫ ξ, ξ ^ 2 ∂PL) + 1 < (N n : ℝ)⁻¹ * ∑ i, ω.1 i ^ 2 := by
        rw [lt_inv_mul_iff₀ hN]; linarith
      show (1:ℝ) ≤ |_|
      rw [Fintype.card_fin]
      exact le_trans (by linarith) (le_abs_self _)
    · exact Or.inl ho
  refine (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans (add_le_add le_rfl ?_))
  have hch := lln_cheb (τ := Fin (N n)) PL hY one_pos
  rw [measureReal_def, Measure.prod_prod, measure_univ, mul_one]
  have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hch
  rw [ENNReal.toReal_ofReal (by have := variance_nonneg (fun ξ : ℝ => ξ ^ 2) PL; positivity)] at this
  rw [Fintype.card_fin, one_pow, mul_one] at this
  simpa [B] using this

end GalFam

/-! ### The theorem -/

/-- The trajectory `w_j ∈ L²(0, T)`. -/
noncomputable def trW {κ : Type*} [Fintype κ] {T : ℝ} (hT : 0 < T) {γ : ℝ → EuclideanSpace ℝ κ}
    (hγ : Continuous γ) (j : κ) : L2T T :=
  (memLp_cont hT ((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp hγ).continuousOn).toLp fun t => γ t j

/-- Convergence in probability of `avg`s to the limit of their Galerkin values. -/
def CtLim {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] (P : ∀ n, Measure (Ω n)) {A : Type*} [PseudoMetricSpace A]
    (Y : ∀ n, Ω n → A) (LK : ℕ → A) (ℓ : A) : Prop :=
  Tendsto LK atTop (𝓝 ℓ) ∧ ∀ ε > 0, Tendsto (fun n => (P n).real {ω | ε < dist (Y n ω) ℓ}) atTop (𝓝 0)

/-- **The conclusions of `thm:ben-ct`**, for trajectories `w_j, v_i ∈ L²(0, T)` and endpoints `w_j(T)`. -/
structure CtConcl {ψ r' : ℝ → ℝ} {T α : ℝ} {PL : Measure ℝ} [IsProbabilityMeasure PL] {N M : ℕ → ℕ} (hT : 0 < T)
    (D : GalFam ψ r' T α PL N M) (w : ∀ n, Ωc (Fin (N n)) (Fin (M n)) → Fin (M n) → L2T T)
    (v : ∀ n, Ωc (Fin (N n)) (Fin (M n)) → Fin (N n) → L2T T)
    (wT : ∀ n, Ωc (Fin (N n)) (Fin (M n)) → Fin (M n) → ℝ) : Prop where
  /-- `p⁻¹ w(t)·w(t')` in `L²((0,T)²)`. -/
  corrW : ∃ ℓ, CtLim (fun n => Pc (Fin (N n)) (Fin (M n)) PL) (fun n ω => avg fun j => tens (μT T) (w n ω j) (w n ω j))
    (fun K => bilLim (tens (μT T)) (rdW hT) (D.S K).QR) ℓ
  /-- `n⁻¹ v(t)·v(t')` in `L²((0,T)²)`. -/
  corrV : ∃ ℓ, CtLim (fun n => Pc (Fin (N n)) (Fin (M n)) PL) (fun n ω => avg fun i => tens (μT T) (v n ω i) (v n ω i))
    (fun K => bilLim (tens (μT T)) (rdV hT) (D.S K).QL) ℓ
  /-- `p⁻¹ |w(T)|²`. -/
  terminal : ∃ ℓ, CtLim (fun n => Pc (Fin (N n)) (Fin (M n)) PL) (fun n ω => avg fun j => wT n ω j * wT n ω j)
    (fun K => bilLim (ContinuousLinearMap.mul ℝ ℝ) (rdT T) (D.S K).QR) ℓ
  /-- The empirical law of the trajectories `w_j`. -/
  lawW : ∀ (Θ : L2T T → ℝ) (C : ℝ), 0 ≤ C → PLip Θ C → ∃ ℓ, CtLim (fun n => Pc (Fin (N n)) (Fin (M n)) PL)
    (fun n ω => avg fun j => Θ (w n ω j)) (fun K => ∫ y, Θ (rdW hT y) ∂(D.νR K)) ℓ
  /-- The empirical law of the trajectories `v_i`. -/
  lawV : ∀ (Θ : L2T T → ℝ) (C : ℝ), 0 ≤ C → PLip Θ C → ∃ ℓ, CtLim (fun n => Pc (Fin (N n)) (Fin (M n)) PL)
    (fun n ω => avg fun i => Θ (v n ω i)) (fun K => ∫ y, Θ (rdV hT y) ∂(D.νL K)) ℓ

/-- `avg f ≤ B` from `Σ f ≤ B·card`. -/
lemma avg_le {τ : Type*} [Fintype τ] [Nonempty τ] (f : τ → ℝ) {B : ℝ} (h : ∑ j, f j ≤ B * Fintype.card τ) :
    avg f ≤ B := by
  have hk : (0:ℝ) < Fintype.card τ := by exact_mod_cast Fintype.card_pos
  rw [avg, smul_eq_mul, inv_mul_le_iff₀ hk]; linarith

/-- **`thm:ben-ct` and the continuous-time part of `thm:reg`.** -/
theorem GalFam.ct {ψ lp r' : ℝ → ℝ} {T α A κ' B₃ B₄ μ L : ℝ} {PL : Measure ℝ} [IsProbabilityMeasure PL]
    {N M : ℕ → ℕ} (D : GalFam ψ r' T α PL N M) (hM : Tendsto M atTop atTop) (hT : 0 < T)
    (H : PsiHyp ψ A κ' B₃ B₄) (hlp : ∀ u, iteratedDeriv 1 ψ (lp u) = u) (hμ : 0 < μ) (hL : 0 < L)
    (hψ : ML (iteratedDeriv 1 ψ) μ L) (hr : ML r' μ L) (hr1 : ContDiff ℝ 1 r')
    (hm4 : Integrable (fun ξ : ℝ => ‖ξ‖ ^ 4) PL)
    (γ : ∀ n, Ωc (Fin (N n)) (Fin (M n)) → ℝ → EuclideanSpace ℝ (Fin (M n)))
    (hγ : ∀ n ω, IsGF (Xm ω) lp r' ω.1 (γ n ω)) :
    CtConcl hT D (fun n ω => trW hT (IsGF.cont ω.1 (hγ n ω)))
      (fun n ω => trW hT ((dualV_contDiff (X := Xm ω) ω.1 (H.lp_contDiff hlp)).continuous.comp
        (IsGF.cont ω.1 (hγ n ω)))) (fun n ω j => γ n ω T j) := by
  haveI : ∀ n, Nonempty (Fin (N n)) := fun n => ⟨⟨0, D.N_pos n⟩⟩
  haveI : ∀ n, Nonempty (Fin (M n)) := fun n => ⟨⟨0, D.M_pos n⟩⟩
  have hα := D.α_pos
  set s : ℝ := √α + 2
  have hs : 0 ≤ s := by positivity
  set m : ℝ := (∫ ξ, ξ ^ 2 ∂PL) + 1
  have hm : 0 ≤ m := add_nonneg (integral_nonneg fun _ => sq_nonneg _) zero_le_one
  have hA := H.hA
  have hV0 : 0 ≤ V0c α m A (lp 0) := by unfold V0c; positivity
  set B₀ : ℝ := B0c α m A (lp 0) s (r' 0)
  have hB₀ : 0 ≤ B₀ := by simp only [B₀]; unfold B0c; positivity
  set B₁ : ℝ := B1c α m A (lp 0) s (r' 0) T
  set cd : ℝ := T * (T ^ 2 * (A * s ^ 2 + L) ^ 2 + 2 * (A * s) ^ 2 + 1)
  have hcd : 0 ≤ cd := by positivity
  set dK : ℕ → ℝ := fun K => T ^ 2 * (cd * B₀) / ((2 * ((K + 1 : ℕ) : ℝ) - 1) * (2 * ((K + 1 : ℕ) : ℝ) + 1))
  have hden : ∀ K : ℕ, ((K:ℝ) + 1) ≤ (2 * ((K + 1 : ℕ) : ℝ) - 1) * (2 * ((K + 1 : ℕ) : ℝ) + 1) := fun K => by
    push_cast
    nlinarith [(Nat.cast_nonneg K : (0:ℝ) ≤ K)]
  have hden0 : ∀ K : ℕ, (0:ℝ) < (2 * ((K + 1 : ℕ) : ℝ) - 1) * (2 * ((K + 1 : ℕ) : ℝ) + 1) := fun K =>
    lt_of_lt_of_le (by positivity) (hden K)
  have hdK : Tendsto dK atTop (𝓝 0) := by
    have h1 : Tendsto (fun K : ℕ => ((K:ℝ) + 1)) atTop atTop :=
      tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
    exact (tendsto_atTop_mono hden h1).const_div_atTop _
  set c1 : ℝ := 2 * ((L + s) ^ 2 / μ ^ 2) + 2
  set c2 : ℝ := (L + s) ^ 2 / (2 * μ)
  have hc1 : 0 ≤ c1 := by positivity
  have hc2 : 0 ≤ c2 := by positivity
  set G : ∀ n, Set (Ωc (Fin (N n)) (Fin (M n))) := fun n => GalFam.good α PL (N n) (M n)
  have hG : Tendsto (fun n => (Pc (Fin (N n)) (Fin (M n)) PL).real (G n)ᶜ) atTop (𝓝 0) := D.good_tendsto hM hm4
  have hnp : ∀ n, (Fintype.card (Fin (N n)) : ℝ) = α * Fintype.card (Fin (M n)) := fun n => by
    rw [Fintype.card_fin, Fintype.card_fin]; exact D.hNM n
  have hξ : ∀ n, ∀ ω ∈ G n, ∑ i, ω.1 i ^ 2 ≤ m * Fintype.card (Fin (N n)) := fun n ω hω => by
    rw [Fintype.card_fin]; exact hω.2
  -- the constant `p = α⁻¹ n`
  have hpn : ∀ (n : ℕ) (B : ℝ), B * Fintype.card (Fin (M n)) = B / α * Fintype.card (Fin (N n)) := fun n B => by
    rw [hnp]; field_simp
  -- the Galerkin rate on the good event
  have rate : ∀ K n, ∀ ω ∈ G n,
      (∑ j, ∫ t in (0:ℝ)..T, (wpath T (Ac T (D.yR K n ω j)) t - γ n ω t j) ^ 2 ≤
        c1 * dK K * Fintype.card (Fin (M n))) ∧
      (∑ i, ∫ t in (0:ℝ)..T, (ser T (Rc (D.yL K n ω i)) t - dualV (Xm ω) lp ω.1 (γ n ω t) i) ^ 2 ≤
        c1 * dK K * Fintype.card (Fin (M n))) ∧
      ∑ j, (wpath T (Ac T (D.yR K n ω j)) T - γ n ω T j) ^ 2 ≤ c2 * dK K * Fintype.card (Fin (M n)) := by
    intro K n ω hω
    have hX : OpB (Xm ω) s := hω.1
    have hsm := gf_smooth H hlp ω.1 hr1 (hγ n ω)
    have hfl := gf_flow H hlp ω.1 hr1 (hγ n ω) hT
    obtain ⟨g1, g2⟩ := galerkin_rate_path (Kg := K + 1) hμ hL hs hT (by omega) hX ω.1 hψ hr (D.hgR K)
      (D.crit K n ω) hfl hsm
    set z := gfPath (Xm ω) lp r' ω.1 (γ n ω)
    set d := gfD (Xm ω) lp r' ω.1 (γ n ω)
    have hD : Dapp (K + 1) T d ≤ dK K * Fintype.card (Fin (M n)) := by
      have e1 := gf_dsq H hlp ω.1 hs hX hμ.le hL.le hr hr1 (hγ n ω) hT
      have e2 := mul_le_mul_of_nonneg_left
        (gradF0_le (r' := r') H hlp ω.1 hs hX (hnp n) (hξ n ω hω)) hcd
      have e3 : dsq T d ≤ cd * B₀ * Fintype.card (Fin (M n)) := by
        refine e1.trans (e2.trans (le_of_eq ?_)); ring
      calc Dapp (K + 1) T d = T ^ 2 * dsq T d /
            ((2 * ((K + 1 : ℕ) : ℝ) - 1) * (2 * ((K + 1 : ℕ) : ℝ) + 1)) := rfl
        _ ≤ T ^ 2 * (cd * B₀ * Fintype.card (Fin (M n))) /
            ((2 * ((K + 1 : ℕ) : ℝ) - 1) * (2 * ((K + 1 : ℕ) : ℝ) + 1)) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left e3 (sq_nonneg T)) (hden0 K).le
        _ = _ := by simp only [dK]; ring
    have b1 : c1 * Dapp (K + 1) T d ≤ c1 * dK K * Fintype.card (Fin (M n)) := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hD hc1
    have b2 : c2 * Dapp (K + 1) T d ≤ c2 * dK K * Fintype.card (Fin (M n)) := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hD hc2
    set zK := cpath T (D.yL K n ω) (D.yR K n ω)
    have hw : ∀ j t, (zK.sub z).w j t = wpath T (Ac T (D.yR K n ω j)) t - γ n ω t j := fun j t => by
      rw [← gf_w H hlp ω.1 hr1 (hγ n ω) j t]
      exact int_sub (continuous_ser _ _) (cont_of_deriv (hsm.a j)) 0 t
    have cγ : ∀ j, Continuous fun t => γ n ω t j := fun j =>
      (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp (IsGF.cont ω.1 (hγ n ω))
    obtain ⟨p1, p2⟩ := int_sq_parts hT (z := zK.sub z)
      (fun j => by rw [show (zK.sub z).w j = _ from funext (hw j)]; exact (continuous_wpath hT _).sub (cγ j))
      (fun i => (continuous_ser _ _).sub (cont_of_deriv (hsm.v2 i)))
      (fun i => (continuous_ser _ _).sub (cont_of_deriv (hsm.v1 i)))
      (fun j => (continuous_ser _ _).sub (cont_of_deriv (hsm.ρ j)))
    refine ⟨?_, ?_, ?_⟩
    · simp only [hw] at p1
      exact p1.trans (g1.trans b1)
    · exact p2.trans (g1.trans b1)
    · have hz : ∀ j, z.w j T = γ n ω T j := fun j => gf_w H hlp ω.1 hr1 (hγ n ω) j T
      simp only [hz] at g2
      exact g2.trans b2
  -- the three families of rows
  have cγ : ∀ n ω j, Continuous fun t => γ n ω t j := fun n ω j =>
    (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp (IsGF.cont ω.1 (hγ n ω))
  have cv : ∀ n (ω : Ωc (Fin (N n)) (Fin (M n))) i, Continuous fun t => dualV (Xm ω) lp ω.1 (γ n ω t) i :=
    fun n ω i => (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp
      ((dualV_contDiff (X := Xm ω) ω.1 (H.lp_contDiff hlp)).continuous.comp (IsGF.cont ω.1 (hγ n ω)))
  have RW := readout_limit (fun n => Pc (Fin (N n)) (Fin (M n)) PL) D.yR D.νR (D.convR hM)
    (fun K => rdW (Kg := K + 1) hT) (fun n ω => trW hT (IsGF.cont ω.1 (hγ n ω))) (fun K => c1 * dK K)
    (by simpa using hdK.const_mul c1) (m := T * (T ^ 2 * B₀)) G hG
    (fun K n ω hω => avg_le _ (by
      refine le_trans (le_of_eq (Finset.sum_congr rfl fun j _ => ?_)) (rate K n ω hω).1
      exact norm_sub_toLp hT (memW hT _) (memLp_cont hT (cγ n ω j).continuousOn)))
    (fun n ω hω => avg_le _ (by
      have := sum_int_le hT (fun j t => γ n ω t j) (cγ n ω) fun t ht =>
        gf_sq_le H hlp ω.1 hs hω.1 (hnp n) (hξ n ω hω) hμ.le hr (hγ n ω) ht
      refine le_trans (le_of_eq (Finset.sum_congr rfl fun j _ => ?_)) (this.trans (le_of_eq (by ring)))
      exact norm_toLp hT (memLp_cont hT (cγ n ω j).continuousOn)))
  have RV := readout_limit (fun n => Pc (Fin (N n)) (Fin (M n)) PL) D.yL D.νL (D.convL hM hm4)
    (fun K => rdV (Kg := K + 1) hT) (fun n ω => trW hT ((dualV_contDiff (X := Xm ω) ω.1
      (H.lp_contDiff hlp)).continuous.comp (IsGF.cont ω.1 (hγ n ω)))) (fun K => c1 / α * dK K)
    (by simpa using hdK.const_mul (c1 / α)) (m := T * (B₁ / α)) G hG
    (fun K n ω hω => avg_le _ (by
      refine le_trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_)) ((rate K n ω hω).2.1.trans
        (le_of_eq ((hpn n _).trans (by ring))))
      exact norm_sub_toLp hT (memV hT _) (memLp_cont hT (cv n ω i).continuousOn)))
    (fun n ω hω => avg_le _ (by
      have := sum_int_le hT (fun i t => dualV (Xm ω) lp ω.1 (γ n ω t) i) (cv n ω) fun t ht =>
        (gf_v_sq_le H hlp ω.1 hs hω.1 (hnp n) (hξ n ω hω) hμ.le hr (hγ n ω) ht).trans (le_of_eq (hpn n _))
      refine le_trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_)) (this.trans (le_of_eq (by ring)))
      exact norm_toLp hT (memLp_cont hT (cv n ω i).continuousOn)))
  have RT := readout_limit (V := ℝ) (fun n => Pc (Fin (N n)) (Fin (M n)) PL) D.yR D.νR (D.convR hM)
    (fun K => rdT (Kg := K + 1) T) (fun n ω j => γ n ω T j) (fun K => c2 * dK K)
    (by simpa using hdK.const_mul c2) (m := T ^ 2 * B₀) G hG
    (fun K n ω hω => avg_le _ (by
      refine le_trans (le_of_eq (Finset.sum_congr rfl fun j _ => ?_)) (rate K n ω hω).2.2
      rw [Real.norm_eq_abs, sq_abs]; rfl))
    (fun n ω hω => avg_le _ (by
      refine le_trans (le_of_eq (Finset.sum_congr rfl fun j _ => ?_))
        (gf_sq_le H hlp ω.1 hs hω.1 (hnp n) (hξ n ω hω) hμ.le hr (hγ n ω) (right_mem_Icc.2 hT.le))
      rw [Real.norm_eq_abs, sq_abs]))
  refine ⟨?_, ?_, ?_, RW.1, RV.1⟩
  · obtain ⟨ℓ, h1, -, h2⟩ := RW.2 (tens (μT T))
    simp only [D.momR] at h1
    exact ⟨ℓ, h1, h2⟩
  · obtain ⟨ℓ, h1, -, h2⟩ := RV.2 (tens (μT T))
    simp only [D.momL] at h1
    exact ⟨ℓ, h1, h2⟩
  · obtain ⟨ℓ, h1, -, h2⟩ := RT.2 (ContinuousLinearMap.mul ℝ ℝ)
    simp only [D.momR] at h1
    exact ⟨ℓ, h1, h2⟩

end FrozenCGMT.BENRow
