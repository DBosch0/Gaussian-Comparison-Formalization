/-
**The Marchenko–Pastur theorem, as a consequence of `thm:main`.**

`IsMP α μ`: `μ` is a probability measure on `[0, ∞)` whose Stieltjes transform solves `m = (x + α/(1 + m))⁻¹` for all
`x > 0` (the Marchenko–Pastur equation for `XᵀX`, `X ∈ ℝ^{n×p}` with entries `N(0, 1/p)`, `n = αp`).
* `IsMP.unique`: there is at most one such measure.
* `mp_exists`, **`marchenko_pastur`** (`α ≥ 1`): it exists, and for every bounded continuous `f`,
  `∫ f d(esd X) → ∫ f dμ` in probability.

The scalar problem `l·Xr + ½|l|² − (x/2)|r|²` (`k = 1`, `μ = min(1, x)`) has `χ_R(H₁⁻¹) = −p⁻¹tr(XᵀX + x)⁻¹`
(`ent_scalar`), and its fixed point solves the Marchenko–Pastur equation (`scalar_fp`). `thm:main` gives the convergence
of the Stieltjes transform (`stieltjes_prob`), and `Ridge/Stieltjes` gives the rest. The density and the support of `μ`
are not computed.
-/
import FrozenCGMT.Ridge.Link
import FrozenCGMT.Ridge.Stieltjes
import FrozenCGMT.BEN.CtInstances

open MeasureTheory RealInnerProductSpace Matrix Finset FrozenCGMT.Bridge FrozenCGMT.Gauss WithLp Filter Topology
  ProbabilityTheory FrozenCGMT.Stieltjes
open scoped NNReal ENNReal BoundedContinuousFunction

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxSynthPendingDepth 3

namespace FrozenCGMT.Ridge

/-! ### The Marchenko–Pastur equation -/

/-- **The Marchenko–Pastur law**, through the equation of its Stieltjes transform. -/
def IsMP (α : ℝ) (μ : Measure ℝ≥0) : Prop := ∀ x, 0 < x → S μ x = (x + α / (1 + S μ x))⁻¹

lemma S_nonneg (μ : Measure ℝ≥0) {x : ℝ} (hx : 0 < x) : 0 ≤ S μ x :=
  integral_nonneg fun l => (res_pos hx l).le

/-- The Marchenko–Pastur equation has at most one nonnegative solution. -/
lemma mp_root_unique {α x m m' : ℝ} (hα : 0 < α) (hx : 0 < x) (hm : 0 ≤ m) (hm' : 0 ≤ m')
    (h : m = (x + α / (1 + m))⁻¹) (h' : m' = (x + α / (1 + m'))⁻¹) : m = m' := by
  have key : ∀ t : ℝ, 0 ≤ t → t = (x + α / (1 + t))⁻¹ → t * x * (1 + t) + α * t = 1 + t := by
    intro t ht e
    have h1 : 0 < 1 + t := by linarith
    have h2 : 0 < x + α / (1 + t) := by positivity
    have h3 : t * (x + α / (1 + t)) = 1 := by
      nth_rewrite 1 [e]; exact inv_mul_cancel₀ h2.ne'
    field_simp at h3
    linarith
  have e1 := key m hm h
  have e2 := key m' hm' h'
  -- `(m − m')(x(1 + m + m') + α − 1) = 0`, and the second factor is positive
  have hp : 0 < m := by
    rw [h]; have : 0 < 1 + m := by linarith
    positivity
  have hp' : 0 < m' := by
    rw [h']; have : 0 < 1 + m' := by linarith
    positivity
  by_contra hne
  have e3 : (m - m') * (x * (1 + m + m') + α - 1) = 0 := by linear_combination e1 - e2
  have e4 : x * (1 + m + m') + α - 1 = 0 := (mul_eq_zero.1 e3).resolve_left (sub_ne_zero.2 hne)
  have e5 : x * m * m' = -1 := by nlinarith
  have : 0 < x * m * m' := by positivity
  linarith

/-- **The Marchenko–Pastur law is unique.** -/
theorem IsMP.unique {α : ℝ} (hα : 0 < α) {μ ν : Measure ℝ≥0} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : IsMP α μ) (h' : IsMP α ν) : μ = ν :=
  stieltjes_ext fun x hx => mp_root_unique hα hx (S_nonneg μ hx) (S_nonneg ν hx) (h x hx) (h' x hx)

/-! ### Order parameters along a sequence of sizes -/

section Seq

variable {ι κ K : Type*} [Fintype ι] [Fintype κ] [Fintype K] [DecidableEq ι] [DecidableEq κ] [DecidableEq K]
  [Nonempty K] {ΞL ΞR : Type*} [TopologicalSpace ΞL] [TopologicalSpace ΞR] [MeasurableSpace ΞL]
  [MeasurableSpace ΞR] [OpensMeasurableSpace ΞL] [OpensMeasurableSpace ΞR]
  [SecondCountableTopology ΞL] [SecondCountableTopology ΞR]
  {FL : RowSide ΞL K} {FR : RowSide ΞR K} {PL : Measure ΞL} {PR : Measure ΞR} {Q : Est.Consts ι κ}
  {a b : ℕ → Type} [∀ n, Fintype (a n)] [∀ n, Fintype (b n)] [∀ n, DecidableEq (a n)]
  [∀ n, DecidableEq (b n)] [∀ n, Nonempty (a n)] [∀ n, Nonempty (b n)]

omit [Nonempty K] [∀ n, Nonempty (a n)] [∀ n, Nonempty (b n)] in
lemma transfer_target (Sol : PopSol Q FL FR PL PR) {n : ℕ} (Q' : Est.Consts (a n) (b n)) (h : SameScalars Q' Q) :
    (Sol.transfer Q' h).target = Sol.target := by
  have e : (Sol.transfer Q' h).χR = Sol.χR := by rw [PopSol.χR_eq, PopSol.χR_eq]; rfl
  funext i
  unfold PopSol.target
  rw [e]; rfl

/-- **The order parameters at `s = 1` converge in probability** along every sequence of sizes with the same scalars. -/
theorem tendsto_ent_seq (Sol : PopSol Q FL FR PL PR) (H : PopHyp Q FL FR PL PR)
    (hg4L : Integrable (fun ξ => ‖FL.g ξ 0‖ ^ 4) PL) (hg4R : Integrable (fun ς => ‖FR.g ς 0‖ ^ 4) PR)
    (Qn : ∀ n, Est.Consts (a n) (b n)) (hs : ∀ n, SameScalars (Qn n) Q)
    (hn : Tendsto (fun n => (Fintype.card (a n) : ℝ)) atTop atTop) (i : Fin 4 × K × K) {τ : ℝ} (hτ : 0 < τ) :
    haveI := H.probL; haveI := H.probR
    Tendsto (fun m => (((Measure.pi fun _ : a m => PL).prod (Measure.pi fun _ : b m => PR)).prod
        (gaussPi (NC (a m) (b m) K + 1)))
      {p | τ ≤ |ent ((Sol.transfer (Qn m) (hs m)).mdl (H.transfer (hs m)) p.1.1 p.1.2) i
        (Frozen.Core.thS 1 p.2) - Sol.target i|}) atTop (𝓝 0) := by
  have := H.probL; have := H.probR
  obtain ⟨x⟩ : Nonempty ΞL := PL.nonempty_of_neZero
  obtain ⟨y⟩ : Nonempty ΞR := PR.nonempty_of_neZero
  let F : ∀ m, IIDFam (Qn m) (FL.withT Sol.tL) (FR.withT Sol.tR)
      (Option ((a m ⊕ b m) × K)) (NC (a m) (b m) K) := Sol.seqFam H Qn hs x y
  have hsc : ∀ m, SameScalars (Qn m) (Qn 0) := fun m =>
    ⟨(hs m).hμ.trans (hs 0).hμ.symm, (hs m).hc₃.trans (hs 0).hc₃.symm, (hs m).hc₄.trans (hs 0).hc₄.symm,
      (hs m).hπ₀.trans (hs 0).hπ₀.symm, (hs m).hφ₁.trans (hs 0).hφ₁.symm, (hs m).hφ₂.trans (hs 0).hφ₂.symm,
      (hs m).hα.trans (hs 0).hα.symm⟩
  have hsq : Tendsto (fun m => (Qn m).s) atTop atTop := by
    simp only [Est.Consts.s]; exact Real.tendsto_sqrt_atTop.comp hn
  have hb : ∀ ε : ℝ, 0 < ε → ∃ c' b' : ℝ, ∃ e : ENNReal, e ≤ ENNReal.ofReal ε ∧
      ∀ m (t : ℝ), 0 < t → (((Measure.pi fun _ : a m => PL).prod (Measure.pi fun _ : b m => PR)).prod
        (gaussPi (NC (a m) (b m) K + 1)))
        {p | (c' + t) / (Qn m).s ≤ |ent ((F m).m p.1) i (Frozen.Core.thS 1 p.2) - Sol.target i|} ≤
        e + ENNReal.ofReal (b' / t ^ 2) := by
    intro ε hε
    obtain ⟨R, hR1, hR2⟩ := (((tendsto_err0 F PL PR).eventually (ge_mem_nhds (ENNReal.ofReal_pos.2 hε))).and
      (eventually_gt_atTop 0)).exists
    refine ⟨(1 + R) * Real.exp (Kbc (F 0).C₀ (Qn 0) K (Real.sqrt (R ^ 2 + R ^ 2 / (Qn 0).α))) - 1,
      Vc (F 0).C₀ (Qn 0) (Real.sqrt (R ^ 2 + R ^ 2 / (Qn 0).α)), err0 (F 0) PL PR R R R, hR1, fun m t ht => ?_⟩
    have h := Bridge.joint_order (F m) PL PR
      ((Sol.transfer (Qn m) (hs m)).popFP (H.transfer (hs m)) _ _) hg4L hg4R hR2 hR2 hR2 i ht
    have e1 := Kbc_congr (K := K) (F m).C₀ (F 0).C₀ (hsc m) rfl rfl (hsc m).hμ (Real.sqrt (R ^ 2 + R ^ 2 / (Qn 0).α))
    have e2 := Vc_congr (K := K) (F m).C₀ (F 0).C₀ (hsc m) rfl rfl (hsc m).hμ (Real.sqrt (R ^ 2 + R ^ 2 / (Qn 0).α))
    have e3 : tgt (F m).C₀ i = Sol.target i := by
      have : tgt (F m).C₀ i = (Sol.transfer (Qn m) (hs m)).target i := rfl
      rw [this, transfer_target]
    have e4 := err0_congr F PL PR hsc (fun _ => rfl) (fun _ => rfl) m R R R
    rw [(hsc m).hα] at h
    rw [← e1, ← e2, ← e3, ← e4]
    simp only [err0, (hsc m).hα]
    exact h
  exact W2.tendsto_of_scaled_bound _ hsq hb hτ

end Seq

/-! ### The Gaussian matrix on its own space -/

section Space

variable {ι κ K : Type*} [Fintype ι] [Fintype κ] [Fintype K] [DecidableEq ι] [DecidableEq κ] [DecidableEq K]

/-- The law of `n × p` independent standard Gaussians. -/
noncomputable abbrev Pg (ι κ : Type*) [Fintype ι] [Fintype κ] : Measure (ι × κ → ℝ) :=
  Measure.pi fun _ : ι × κ => gaussianReal 0 1

/-- `X = G/√p`. -/
noncomputable def Xc (G : ι × κ → ℝ) : Matrix ι κ ℝ := fun i j => (√(Fintype.card κ : ℝ))⁻¹ * G (i, j)

/-- The matrix coordinates of a point of the Gaussian space of a model. -/
noncomputable def Gc (g : Fin (NC ι κ K + 1) → ℝ) : ι × κ → ℝ := fun ij => g (eC.symm (Sum.inl ij))

lemma Xc_Gc (g : Fin (NC ι κ K + 1) → ℝ) : Xc (Gc g) = Xg g := rfl

/-- A section of `Gc`. -/
noncomputable def sec (G : ι × κ → ℝ) : Fin (NC ι κ K + 1) → ℝ := fun c => Sum.elim G (fun _ => 0) (eC c)

lemma continuous_sec : Continuous (sec (ι := ι) (κ := κ) (K := K)) := by
  refine continuous_pi fun c => ?_
  rcases h : (eC (ι := ι) (κ := κ) (K := K) c) with ij | l
  · simp only [sec, h, Sum.elim_inl]; exact continuous_apply ij
  · simp only [sec, h, Sum.elim_inr]; exact continuous_const

lemma Xg_sec (G : ι × κ → ℝ) : Xg (sec (K := K) G) = Xc G := by
  funext i j; simp [Xg, sec, Xc]

lemma mp_Gc : MeasurePreserving (Gc (ι := ι) (κ := κ) (K := K)) (gaussPi (NC ι κ K + 1)) (Pg ι κ) :=
  BENRow.mp_comp (e := fun ij : ι × κ => (eC (ι := ι) (κ := κ) (K := K)).symm (Sum.inl ij))
    fun _ _ h => Sum.inl_injective ((eC (ι := ι) (κ := κ) (K := K)).symm.injective h)

/-- Preimages under a measure-preserving map have at most the same outer measure (no measurability needed). -/
lemma mp_preimage_le {A B : Type*} [MeasurableSpace A] [MeasurableSpace B] {P : Measure A} {P' : Measure B}
    {T : A → B} (hT : MeasurePreserving T P P') (E : Set B) : P (T ⁻¹' E) ≤ P' E := by
  rw [← hT.map_eq]; exact Measure.le_map_apply hT.measurable.aemeasurable E

variable [Nonempty ι] [Nonempty κ]

/-- **The first moment**: `P(∫ λ d(esd X) > C) ≤ (n/p)/C`. -/
theorem moment_prob {C : ℝ≥0} (hC : 0 < C) :
    Pg ι κ {G | esd (Xc G) ∉ mom C} ≤ ENNReal.ofReal ((Fintype.card ι : ℝ) / Fintype.card κ) / C := by
  have hp : (0:ℝ) < Fintype.card κ := Nat.cast_pos.2 Fintype.card_pos
  set q : (ι × κ → ℝ) → ℝ := fun G => (Fintype.card κ : ℝ)⁻¹ * ∑ i, ∑ j, Xc G i j ^ 2
  have hX : ∀ i j, Continuous fun G : ι × κ → ℝ => Xc G i j := fun i j =>
    continuous_const.mul (continuous_apply (i, j))
  have hqc : Continuous q := continuous_const.mul (continuous_finsetSum _ fun i _ =>
    continuous_finsetSum _ fun j _ => (hX i j).pow 2)
  have hq0 : ∀ G, 0 ≤ q G := fun G => mul_nonneg (inv_nonneg.2 hp.le)
    (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _)
  -- second moments of the coordinates
  have hsq : Integrable (fun x : ℝ => x ^ 2) (gaussianReal 0 1) :=
    (memLp_id_gaussianReal 2).integrable_sq
  have hone : ∫ x, x ^ 2 ∂(gaussianReal 0 1) = 1 := by
    have h := variance_id_gaussianReal (μ := 0) (v := 1)
    rw [variance_of_integral_eq_zero aemeasurable_id (by simp)] at h
    simpa using h
  have hmp : ∀ ij : ι × κ, MeasurePreserving (fun G : ι × κ → ℝ => G ij) (Pg ι κ) (gaussianReal 0 1) :=
    fun ij => measurePreserving_eval (fun _ : ι × κ => gaussianReal 0 1) ij
  have hi : ∀ ij : ι × κ, Integrable (fun G : ι × κ → ℝ => G ij ^ 2) (Pg ι κ) := fun ij =>
    (hmp ij).integrable_comp_of_integrable hsq
  have he : ∀ ij : ι × κ, ∫ G, G ij ^ 2 ∂(Pg ι κ) = 1 := fun ij => by
    rw [← hone, ← (hmp ij).map_eq, integral_map (hmp ij).measurable.aemeasurable
      (continuous_pow 2).aestronglyMeasurable]
  have hXsq : ∀ (G : ι × κ → ℝ) i j, Xc G i j ^ 2 = (Fintype.card κ : ℝ)⁻¹ * G (i, j) ^ 2 := fun G i j => by
    simp only [Xc]; rw [mul_pow, inv_pow, Real.sq_sqrt hp.le]
  have hXi : ∀ i j, Integrable (fun G : ι × κ → ℝ => Xc G i j ^ 2) (Pg ι κ) := fun i j => by
    simp only [hXsq]; exact (hi (i, j)).const_mul _
  have hqi : Integrable q (Pg ι κ) :=
    (integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hXi i j).const_mul _
  have hqe : ∫ G, q G ∂(Pg ι κ) = (Fintype.card ι : ℝ) / Fintype.card κ := by
    simp only [q]
    rw [integral_const_mul, integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hXi i j]
    have : ∀ i : ι, ∫ G, ∑ j, Xc G i j ^ 2 ∂(Pg ι κ) = 1 := fun i => by
      rw [integral_finsetSum _ fun j _ => hXi i j]
      simp only [hXsq, integral_const_mul, he, mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      exact mul_inv_cancel₀ hp.ne'
    simp only [this, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    rw [div_eq_inv_mul]
  have hsub : {G : ι × κ → ℝ | esd (Xc G) ∉ mom C} ⊆ {G | (C : ℝ≥0∞) ≤ ENNReal.ofReal (q G)} := fun G hG => by
    have h : ¬ (∫⁻ l, (l : ℝ≥0∞) ∂(esd (Xc G) : Measure ℝ≥0) ≤ C) := hG
    rw [lintegral_esd, not_le] at h
    exact h.le
  refine (measure_mono hsub).trans ?_
  refine (meas_ge_le_lintegral_div hqc.measurable.ennreal_ofReal.aemeasurable
    (by exact_mod_cast hC.ne') ENNReal.coe_ne_top).trans ?_
  rw [← ofReal_integral_eq_lintegral_ofReal hqi (Eventually.of_forall hq0), hqe]

end Space

/-! ### The scalar problem -/

section Scalar

variable {x : ℝ} (hx : 0 < x)

/-- `f^L(l) = l²/2`. -/
noncomputable def scL : QuadSide ℝ Unit where
  μ := min 1 x
  hμ := lt_min one_pos hx
  J := ContinuousLinearMap.id ℝ _
  hJ _ := le_rfl
  hJJ _ := rfl
  A := ContinuousLinearMap.id ℝ _
  symA _ _ := rfl
  pos w := by
    show _ ≤ ⟪w, w⟫
    rw [real_inner_self_eq_norm_sq]
    nlinarith [min_le_left 1 x, sq_nonneg ‖w‖]
  b := 0
  d _ := 0
  hd := continuous_const
  dc := 0
  hdc _ := by simp

/-- `f^R(r) = −x r²/2`. -/
noncomputable def scR : QuadSide ℝ Unit where
  μ := min 1 x
  hμ := lt_min one_pos hx
  J := -ContinuousLinearMap.id ℝ _
  hJ v := by simp
  hJJ v := by simp
  A := (-x) • ContinuousLinearMap.id ℝ _
  symA v w := by simp [real_inner_smul_left, real_inner_smul_right]
  pos w := by
    have e : (-ContinuousLinearMap.id ℝ (EuclideanSpace ℝ Unit))
        (((-x) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ Unit)) w) = x • w := by simp
    rw [e, real_inner_smul_left, real_inner_self_eq_norm_sq]
    exact mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)
  b := 0
  d _ := 0
  hd := continuous_const
  dc := 0
  hdc _ := by simp

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] {Q : Est.Consts ι κ}

lemma int_dirac (q : ℕ) : Integrable (fun ξ : ℝ => ‖ξ‖ ^ q) (Measure.dirac (0:ℝ)) :=
  integrable_dirac (by simp)

theorem sc_pop (hμ : Q.μ = min 1 x) (hQ : RowData.QOk Q) :
    PopHyp Q (scL hx).toSide (scR hx).toSide (Measure.dirac 0) (Measure.dirac 0) :=
  quad_popHyp hμ.symm hμ.symm rfl hQ (int_dirac 2) (int_dirac 2)

lemma respEnt_scalar (F : QuadSide ℝ Unit) {c : ℝ} (hc : ∀ w : EuclideanSpace ℝ Unit, F.A w = c • w) (t : Cone F.J)
    (ξ : ℝ) (z : EuclideanSpace ℝ Unit) :
    (c + (t : Matrix Unit Unit ℝ) () ()) * (F.toSide.withT t).respEnt ξ z () () = 1 := by
  have h := (F.toSide.withT t).hess_resp ξ z (EuclideanSpace.single () 1)
  rw [F.hess_eq, _root_.add_apply, hc] at h
  have h0 := congrArg (fun y : EuclideanSpace ℝ Unit => y ()) h
  simp only [PiLp.add_apply, PiLp.smul_apply, mclm_apply, smul_eq_mul, Finset.univ_unique, Finset.sum_singleton,
    PUnit.default_eq_unit] at h0
  have e : (EuclideanSpace.single () (1:ℝ) : EuclideanSpace ℝ Unit) () = 1 := by simp
  rw [e] at h0
  show (c + (t : Matrix Unit Unit ℝ) () ()) *
    ((F.toSide.withT t).resp ξ z (EuclideanSpace.single () 1)) () = 1
  linarith

variable (Sol : PopSol Q (scL hx).toSide (scR hx).toSide (Measure.dirac 0) (Measure.dirac 0))

/-- `m = t_L = −χ⁰_R`. -/
noncomputable def mOf : ℝ := (Sol.tL : Matrix Unit Unit ℝ) () ()

lemma mOf_nonneg : 0 ≤ mOf hx Sol := by
  have h : 0 ≤ ⟪mclm (Sol.tL : Matrix Unit Unit ℝ) (EuclideanSpace.single () 1),
    (EuclideanSpace.single () (1:ℝ) : EuclideanSpace ℝ Unit)⟫ := Sol.tL.2 (EuclideanSpace.single () 1)
  rw [inner_mclm] at h
  simpa [mOf] using h

/-- **The fixed point of the scalar problem solves the Marchenko–Pastur equation.** -/
theorem scalar_fp : mOf hx Sol = (x + Q.α / (1 + mOf hx Sol))⁻¹ := by
  set m := mOf hx Sol with hm
  set r : ℝ := (Sol.tR : Matrix Unit Unit ℝ) () () with hr
  have hm0 : 0 ≤ m := mOf_nonneg hx Sol
  have hα := Q.hα
  have h1 : (1 + m) ≠ 0 := by positivity
  -- the `L`-response
  have eL : ∀ ξ z, ((scL hx).toSide.withT Sol.tL).respEnt ξ z () () = (1 + m)⁻¹ := fun ξ z =>
    eq_inv_of_mul_eq_one_right (respEnt_scalar (scL hx) (c := 1) (fun w => (one_smul ℝ w).symm) Sol.tL ξ z)
  have eR : ∀ ξ z, ((scR hx).toSide.withT Sol.tR).respEnt ξ z () () = (-x + r)⁻¹ := fun ξ z =>
    eq_inv_of_mul_eq_one_right (respEnt_scalar (scR hx) (c := -x) (fun w => rfl) Sol.tR ξ z)
  have h2 := Sol.etR () ()
  have h3 := Sol.etL () ()
  simp only [Yχ, rE, eL, eR, integral_const, probReal_univ, smul_eq_mul, one_mul] at h2 h3
  rw [← hr] at h2
  have h4 : -(-x + r)⁻¹ = m := h3
  have h5 : x + Q.α / (1 + m) = -(-x + r) := by rw [← h2, div_eq_mul_inv]; ring
  rw [h5, inv_neg, h4]

lemma Am_L : (scL hx).Am = 1 := by
  have : (scL hx).Am = (Matrix.toEuclideanCLM (n := Unit) (𝕜 := ℝ)).symm 1 := rfl
  rw [this, map_one]

lemma Am_R : (scR hx).Am = (-x) • (1 : Matrix Unit Unit ℝ) := by
  have : (scR hx).Am = (Matrix.toEuclideanCLM (n := Unit) (𝕜 := ℝ)).symm ((-x) • 1) := rfl
  rw [this, map_smul, map_one]

lemma blk_scalar (hB : ∀ σ, Hs (1 : Matrix Unit Unit ℝ) ((-x) • 1) σ * blk 1 ((-x) • 1) σ = 1) (l : ℝ≥0) :
    blk (1 : Matrix Unit Unit ℝ) ((-x) • 1) √(l : ℝ) (Sum.inr ()) (Sum.inr ()) = -res x l := by
  set σ := √(l : ℝ)
  have hσ : σ * σ = l := Real.mul_self_sqrt l.2
  have h1 := congrFun (congrFun (hB σ) (Sum.inl ())) (Sum.inr ())
  have h2 := congrFun (congrFun (hB σ) (Sum.inr ())) (Sum.inr ())
  rw [Matrix.mul_apply] at h1 h2
  generalize blk (1 : Matrix Unit Unit ℝ) ((-x) • 1) σ = W at h1 h2 ⊢
  simp [Hs, Fintype.sum_sum_type] at h1 h2
  set u := W (Sum.inl ()) (Sum.inr ())
  set v := W (Sum.inr ()) (Sum.inr ())
  change u + σ * v = 0 at h1
  change σ * u + -(x * v) = 1 at h2
  have h3 : ((l : ℝ) + x) * -v = 1 := by rw [← hσ]; linear_combination h2 - σ * h1
  show v = -((l : ℝ) + x)⁻¹
  rw [← eq_inv_of_mul_eq_one_right h3, neg_neg]

variable [Nonempty ι] [Nonempty κ] {ρ : Type*} [Fintype ρ] [DecidableEq ρ]

/-- **`χ_R(H₁⁻¹) = −∫ (λ + x)⁻¹ d(esd X)(λ)`** for the scalar problem. -/
theorem ent_scalar (H : PopHyp Q (scL hx).toSide (scR hx).toSide (Measure.dirac 0) (Measure.dirac 0))
    (ε : ι ≃ κ ⊕ ρ) (ξ : ι → ℝ) (ς : κ → ℝ) (g : Fin (NC ι κ Unit + 1) → ℝ) :
    ent (Sol.mdl H ξ ς) (3, (), ()) (Frozen.Core.thS 1 g) = -S (esd (Xg g) : Measure ℝ≥0) x := by
  show Est.χR (Gm (Sol.mdl H ξ ς) (Frozen.Core.thS 1 g)) () () = _
  rw [BENRow.th1, chiR_esd Sol H ξ ς ε]
  have B := bd_path Sol H (sq_nonneg (0:ℝ))
  have eL : AsL Sol ((0:ℝ) ^ 2) = 1 := by simp [AsL, Am_L]
  have eR : AsR Sol ((0:ℝ) ^ 2) = (-x) • 1 := by simp [AsR, Am_R]
  rw [eL, eR] at B
  simp only [eL, eR, one_mul]
  simp_rw [blk_scalar (x := x) B.Hs_blk]
  rw [integral_neg]; rfl

end Scalar

/-! ### The theorem -/

section Main

variable {α : ℝ} (hα : 1 ≤ α) {N M : ℕ → ℕ} (hN : ∀ n, 1 ≤ N n) (hNM : ∀ n, (N n : ℝ) = α * M n)

include hα hN hNM

lemma M_pos (n : ℕ) : 1 ≤ M n := by
  rcases Nat.eq_zero_or_pos (M n) with h | h
  · have h1 := hNM n
    have h2 : (1:ℝ) ≤ N n := by exact_mod_cast hN n
    rw [h, Nat.cast_zero, mul_zero] at h1; linarith
  · exact h

omit hN in
/-- For `α ≥ 1` the `L`-rows split as `κ ⊕ ρ`. -/
lemma split_rows (n : ℕ) : Nonempty (Fin (N n) ≃ Fin (M n) ⊕ Fin (N n - M n)) := by
  have hle : M n ≤ N n := by
    have : (M n : ℝ) ≤ N n := by rw [hNM n]; nlinarith [(Nat.cast_nonneg (M n) : (0:ℝ) ≤ M n)]
    exact_mod_cast this
  exact ⟨Fintype.equivOfCardEq (by simp; omega)⟩

variable (hlim : Tendsto N atTop atTop)
include hlim

/-- **The Stieltjes transform of the empirical law converges in probability** to a solution of the
Marchenko–Pastur equation (by `thm:main`). -/
theorem stieltjes_prob {x : ℝ} (hx : 0 < x) :
    ∃ m : ℝ, 0 ≤ m ∧ m = (x + α / (1 + m))⁻¹ ∧ ∀ τ : ℝ, 0 < τ →
      Tendsto (fun n => haveI : Nonempty (Fin (M n)) := ⟨⟨0, M_pos hα hN hNM n⟩⟩
        Pg (Fin (N n)) (Fin (M n)) {G | τ ≤ |S (esd (Xc G) : Measure ℝ≥0) x - m|}) atTop (𝓝 0) := by
  have hα0 : 0 < α := by linarith
  have hne1 : ∀ n, Nonempty (Fin (M n)) := fun n => ⟨⟨0, M_pos hα hN hNM n⟩⟩
  have hne2 : ∀ n, Nonempty (Fin (N n)) := fun n => ⟨⟨0, hN n⟩⟩
  let Qn : ∀ n, Est.Consts (Fin (N n)) (Fin (M n)) := fun n =>
    BENRow.mkQ (lt_min one_pos hx) le_rfl le_rfl hα0 (hN n) (hNM n)
  have hs : ∀ n, SameScalars (Qn n) (Qn 0) := fun n => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have H : PopHyp (Qn 0) (scL hx).toSide (scR hx).toSide (Measure.dirac 0) (Measure.dirac 0) :=
    sc_pop hx rfl (BENRow.mkQ_ok (lt_min one_pos hx) le_rfl le_rfl hα0 (hN 0) (hNM 0))
  obtain ⟨Sol⟩ := popSol_exists H
  refine ⟨mOf hx Sol, mOf_nonneg hx Sol, scalar_fp hx Sol, fun τ hτ => ?_⟩
  have hcard : Tendsto (fun n => (Fintype.card (Fin (N n)) : ℝ)) atTop atTop := by
    simp only [Fintype.card_fin]; exact tendsto_natCast_atTop_atTop.comp hlim
  have h := tendsto_ent_seq Sol H ((scL hx).integrable_grad 4 (int_dirac 4))
    ((scR hx).integrable_grad 4 (int_dirac 4)) Qn hs hcard (3, (), ()) hτ
  refine h.congr fun n => ?_
  obtain ⟨ε⟩ := split_rows hα hNM n
  -- the event only depends on the matrix
  have hent : ∀ (w : (Fin (N n) → ℝ) × (Fin (M n) → ℝ)) g,
      ent ((Sol.transfer (Qn n) (hs n)).mdl (H.transfer (hs n)) w.1 w.2) (3, (), ()) (Frozen.Core.thS 1 g) =
        -S (esd (Xg g) : Measure ℝ≥0) x := fun w g =>
    ent_scalar hx (Sol.transfer (Qn n) (hs n)) (H.transfer (hs n)) ε w.1 w.2 g
  have htgt : Sol.target (3, (), ()) = -mOf hx Sol := by
    show Sol.χR () () = _
    rw [Sol.χR_eq]; rfl
  have hc : Continuous fun G : Fin (N n) × Fin (M n) → ℝ => S (esd (Xc G) : Measure ℝ≥0) x := by
    have h1 := ((continuous_ent (m := (Sol.transfer (Qn n) (hs n)).mdl (H.transfer (hs n)) 0 0) 1
      (3, (), ())).comp (continuous_sec (K := Unit))).neg
    refine h1.congr fun G => ?_
    show -ent ((Sol.transfer (Qn n) (hs n)).mdl (H.transfer (hs n)) 0 0) (3, (), ())
      (Frozen.Core.thS 1 (sec G)) = _
    rw [hent (0, 0), neg_neg, Xg_sec]
  have hm : MeasurableSet {G : Fin (N n) × Fin (M n) → ℝ |
      τ ≤ |S (esd (Xc G) : Measure ℝ≥0) x - mOf hx Sol|} :=
    (isClosed_le continuous_const (hc.sub continuous_const).abs).measurableSet
  have hT : MeasurePreserving (fun p : ((Fin (N n) → ℝ) × (Fin (M n) → ℝ)) ×
      (Fin (NC (Fin (N n)) (Fin (M n)) Unit + 1) → ℝ) => Gc p.2)
      (((Measure.pi fun _ => Measure.dirac 0).prod (Measure.pi fun _ => Measure.dirac 0)).prod
        (gaussPi (NC (Fin (N n)) (Fin (M n)) Unit + 1))) (Pg (Fin (N n)) (Fin (M n))) :=
    mp_Gc.comp measurePreserving_snd
  rw [← hT.measure_preimage hm.nullMeasurableSet]
  congr 1
  ext p
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, hent p.1, htgt, Xc_Gc]
  rw [← abs_neg]
  ring_nf

/-- The bad events have small probability. -/
lemma bad_small {m : ℝ → ℝ}
    (hm : ∀ x, 0 < x → ∀ τ : ℝ, 0 < τ → Tendsto (fun n => haveI : Nonempty (Fin (M n)) := ⟨⟨0, M_pos hα hN hNM n⟩⟩
        Pg (Fin (N n)) (Fin (M n)) {G | τ ≤ |S (esd (Xc G) : Measure ℝ≥0) x - m x|}) atTop (𝓝 0))
    (F : Finset ({x : ℝ // 0 < x} × {δ : ℝ // 0 < δ})) {C : ℝ≥0} (hC : 0 < C) {δ : ℝ≥0∞} (hδ : 0 < δ) :
    ∀ᶠ n in atTop, haveI : Nonempty (Fin (M n)) := ⟨⟨0, M_pos hα hN hNM n⟩⟩
      Pg (Fin (N n)) (Fin (M n)) {G | ¬ (esd (Xc G) ∈ mom C ∧ ∀ i ∈ F, esd (Xc G) ∈ cond m i)} ≤
        ENNReal.ofReal α / C + δ := by
  have hne1 : ∀ n, Nonempty (Fin (M n)) := fun n => ⟨⟨0, M_pos hα hN hNM n⟩⟩
  have hne2 : ∀ n, Nonempty (Fin (N n)) := fun n => ⟨⟨0, hN n⟩⟩
  have hsum : Tendsto (fun n => ∑ i ∈ F,
      Pg (Fin (N n)) (Fin (M n)) {G | (i.2 : ℝ) ≤ |S (esd (Xc G) : Measure ℝ≥0) i.1 - m i.1|}) atTop (𝓝 0) := by
    have := tendsto_finsetSum F fun i _ => hm i.1 i.1.2 i.2 i.2.2
    simpa using this
  filter_upwards [hsum.eventually (ge_mem_nhds hδ)] with n hn
  have hM : (0:ℝ) < M n := by exact_mod_cast M_pos hα hN hNM n
  have hmom := moment_prob (ι := Fin (N n)) (κ := Fin (M n)) hC
  rw [Fintype.card_fin, Fintype.card_fin, hNM n, mul_div_assoc, div_self hM.ne', mul_one] at hmom
  have hsub : {G : Fin (N n) × Fin (M n) → ℝ | ¬ (esd (Xc G) ∈ mom C ∧ ∀ i ∈ F, esd (Xc G) ∈ cond m i)} ⊆
      {G | esd (Xc G) ∉ mom C} ∪
        ⋃ i ∈ F, {G | (i.2 : ℝ) ≤ |S (esd (Xc G) : Measure ℝ≥0) i.1 - m i.1|} := fun G hG => by
    by_cases h : esd (Xc G) ∈ mom C
    · right
      have h2 : ¬ ∀ i ∈ F, esd (Xc G) ∈ cond m i := fun h3 => hG ⟨h, h3⟩
      push Not at h2
      obtain ⟨i, hi, h4⟩ := h2
      refine Set.mem_iUnion₂.2 ⟨i, hi, ?_⟩
      have h5 : ¬ |S (esd (Xc G) : Measure ℝ≥0) i.1 - m i.1| ≤ i.2 := h4
      exact (not_le.1 h5).le
    · exact Or.inl h
  exact (measure_mono hsub).trans ((measure_union_le _ _).trans
    (add_le_add hmom ((measure_biUnion_finset_le _ _).trans hn)))

/-- **Existence of the Marchenko–Pastur law.** -/
theorem mp_exists : ∃ μ : ProbabilityMeasure ℝ≥0, IsMP α (μ : Measure ℝ≥0) := by
  have hα0 : 0 < α := by linarith
  choose! m h0 h1 h2 using fun (x : ℝ) (hx : 0 < x) => stieltjes_prob hα hN hNM hlim hx
  set C : ℝ≥0 := Real.toNNReal (4 * α)
  have hC : 0 < C := Real.toNNReal_pos.2 (by linarith)
  obtain ⟨μ, hμ⟩ := stieltjes_exists C m fun F => by
    obtain ⟨n, hn⟩ := (bad_small hα hN hNM hlim (m := m) h2 F hC (δ := 1 / 4) (by norm_num)).exists
    have : Nonempty (Fin (M n)) := ⟨⟨0, M_pos hα hN hNM n⟩⟩
    have hlt : ENNReal.ofReal α / C + 1 / 4 < 1 := by
      have e : ENNReal.ofReal α / C = ENNReal.ofReal (1 / 4) := by
        have : (C : ℝ≥0∞) = ENNReal.ofReal (4 * α) := rfl
        rw [this, ← ENNReal.ofReal_div_of_pos (by linarith)]
        congr 1; field_simp
      have e' : (1 / 4 : ℝ≥0∞) = ENNReal.ofReal (1 / 4) := by
        rw [ENNReal.ofReal_div_of_pos (by norm_num)]; simp
      rw [e, e', ← ENNReal.ofReal_add (by norm_num) (by norm_num), ← ENNReal.ofReal_one]
      exact (ENNReal.ofReal_lt_ofReal_iff one_pos).2 (by norm_num)
    by_contra hcon
    push Not at hcon
    have huniv : {G : Fin (N n) × Fin (M n) → ℝ |
        ¬ (esd (Xc G) ∈ mom C ∧ ∀ i ∈ F, esd (Xc G) ∈ cond m i)} = Set.univ := by
      refine Set.eq_univ_of_forall fun G hG => ?_
      obtain ⟨i, hi, h⟩ := hcon _ hG.1
      exact h (hG.2 i hi)
    rw [huniv, measure_univ] at hn
    exact absurd hlt (not_lt.2 hn)
  exact ⟨μ, fun x hx => by rw [hμ x hx]; exact h1 x hx⟩

/-- **Marchenko–Pastur theorem**: for every bounded continuous `f`, `∫ f d(esd X) → ∫ f dμ` in probability. -/
theorem marchenko_pastur {μ : ProbabilityMeasure ℝ≥0} (hμ : IsMP α (μ : Measure ℝ≥0)) (f : ℝ≥0 →ᵇ ℝ) {τ : ℝ}
    (hτ : 0 < τ) :
    Tendsto (fun n => haveI : Nonempty (Fin (M n)) := ⟨⟨0, M_pos hα hN hNM n⟩⟩
      Pg (Fin (N n)) (Fin (M n))
        {G | τ ≤ |∫ l, f l ∂(esd (Xc G) : Measure ℝ≥0) - ∫ l, f l ∂(μ : Measure ℝ≥0)|}) atTop (𝓝 0) := by
  have hα0 : 0 < α := by linarith
  have h2 : ∀ x, 0 < x → ∀ τ : ℝ, 0 < τ →
      Tendsto (fun n => haveI : Nonempty (Fin (M n)) := ⟨⟨0, M_pos hα hN hNM n⟩⟩
        Pg (Fin (N n)) (Fin (M n)) {G | τ ≤ |S (esd (Xc G) : Measure ℝ≥0) x - S (μ : Measure ℝ≥0) x|})
        atTop (𝓝 0) := fun x hx τ hτ => by
    obtain ⟨m, h0, h1, h⟩ := stieltjes_prob hα hN hNM hlim hx
    rw [← mp_root_unique hα0 hx h0 (S_nonneg _ hx) h1 (hμ x hx)]
    exact h τ hτ
  rw [ENNReal.tendsto_nhds_zero]
  intro δ hδ
  by_cases hδt : δ = ⊤
  · exact Eventually.of_forall fun n => hδt ▸ le_top
  have hd : 0 < δ.toReal := ENNReal.toReal_pos hδ.ne' hδt
  set C : ℝ≥0 := Real.toNNReal (2 * α / δ.toReal)
  have hCr : 0 < 2 * α / δ.toReal := by positivity
  have hC : 0 < C := Real.toNNReal_pos.2 hCr
  obtain ⟨F, hF⟩ := stieltjes_close C (μ := μ) f hτ
  filter_upwards [bad_small hα hN hNM hlim (m := S (μ : Measure ℝ≥0)) h2 F hC (ENNReal.half_pos hδ.ne')] with n hn
  have : Nonempty (Fin (M n)) := ⟨⟨0, M_pos hα hN hNM n⟩⟩
  refine (measure_mono fun G hG => ?_).trans (hn.trans (le_of_eq ?_))
  · intro hgood
    exact absurd (hF _ hgood.1 hgood.2) (not_lt.2 hG)
  · have e : ENNReal.ofReal α / C = δ / 2 := by
      have h3 : (C : ℝ≥0∞) = ENNReal.ofReal (2 * α / δ.toReal) := rfl
      rw [h3, ← ENNReal.ofReal_div_of_pos hCr]
      have h4 : α / (2 * α / δ.toReal) = δ.toReal / 2 := by field_simp
      rw [h4, ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_toReal hδt]
      simp
    rw [e, ENNReal.add_halves]

end Main

end FrozenCGMT.Ridge
