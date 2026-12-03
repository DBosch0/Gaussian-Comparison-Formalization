/-
**Quadratic row problems.** A `QuadSide Ξ K` is a row function
`f(y; ξ) = ½⟨A y, y⟩ + ⟨b ξ, y⟩ + d(ξ)` with `A` symmetric and block-definite for the signs `J`, `b` linear in the row
input and `d` of quadratic growth. Its gradient is affine, so all derivatives of order `≥ 3` vanish and (A1), (A3)
hold trivially (`toSide`, `reg`, `growth`). `quad_popHyp` gives the hypotheses of the population problem, so every
consequence of `PopSol` (existence, uniqueness, `Concl`) is available. The response of a row is constant,
`resp = (A + S)⁻¹` (`resp_eq`).
-/
import FrozenCGMT.W2.PopConcl
import FrozenCGMT.W2.PopRates

open MeasureTheory RealInnerProductSpace Matrix FrozenCGMT.Bridge Filter Topology WithLp

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 400000

namespace FrozenCGMT.Ridge

variable {K : Type*} [Fintype K] [DecidableEq K]

local notation "EK" => EuclideanSpace ℝ K

/-- A quadratic row function with linear dependence on the input `ξ`. -/
structure QuadSide (Ξ : Type*) [NormedAddCommGroup Ξ] [NormedSpace ℝ Ξ] (K : Type*) [Fintype K]
    [DecidableEq K] where
  μ : ℝ
  hμ : 0 < μ
  J : EuclideanSpace ℝ K →L[ℝ] EuclideanSpace ℝ K
  hJ : ∀ v, ‖J v‖ ≤ ‖v‖
  hJJ : ∀ v, J (J v) = v
  A : EuclideanSpace ℝ K →L[ℝ] EuclideanSpace ℝ K
  symA : ∀ v w, ⟪A v, w⟫ = ⟪v, A w⟫
  pos : ∀ w, μ * ‖w‖ ^ 2 ≤ ⟪J (A w), w⟫
  b : Ξ →L[ℝ] EuclideanSpace ℝ K
  d : Ξ → ℝ
  hd : Continuous d
  dc : ℝ
  hdc : ∀ ξ, |d ξ| ≤ dc * ‖ξ‖ ^ 2

namespace QuadSide

variable {Ξ : Type*} [NormedAddCommGroup Ξ] [NormedSpace ℝ Ξ] (F : QuadSide Ξ K)

/-- The row gradient `A y + b ξ`. -/
noncomputable def grad (ξ : Ξ) (y : EK) : EK := F.A y + F.b ξ

/-- The row function. -/
noncomputable def fn (ξ : Ξ) (y : EK) : ℝ := 1 / 2 * ⟪F.A y, y⟫ + ⟪F.b ξ, y⟫ + F.d ξ

lemma hasFDerivAt_grad (ξ : Ξ) (y : EK) : HasFDerivAt (F.grad ξ) F.A y :=
  F.A.hasFDerivAt.add_const _

lemma fderiv_grad (ξ : Ξ) : fderiv ℝ (F.grad ξ) = fun _ => F.A :=
  funext fun y => (F.hasFDerivAt_grad ξ y).fderiv

/-- **The quadratic row problem as a `RowSide`.** -/
noncomputable def toSide : RowSide Ξ K where
  μ := F.μ
  hμ := F.hμ
  J := F.J
  hJ := F.hJ
  hJJ := F.hJJ
  S := 0
  g := F.grad
  hdiff ξ y := (F.hasFDerivAt_grad ξ y).differentiableAt
  hcont := (F.A.continuous.comp continuous_snd).add (F.b.continuous.comp continuous_fst)
  hdcont := by simp only [fderiv_grad]; exact continuous_const
  hpos ξ y w := by simp only [fderiv_grad, zero_apply, add_zero]; exact F.pos w
  f := F.fn
  hfcont := by
    unfold fn
    exact ((continuous_const.mul ((F.A.continuous.comp continuous_snd).inner continuous_snd)).add
      ((F.b.continuous.comp continuous_fst).inner continuous_snd)).add (F.hd.comp continuous_fst)

lemma abs_fn_le (ξ : Ξ) (y : EK) :
    |F.fn ξ y| ≤ (‖F.A‖ + 1) * ‖y‖ ^ 2 + (‖F.b‖ ^ 2 + |F.dc|) * ‖ξ‖ ^ 2 := by
  have h1 : |⟪F.A y, y⟫| ≤ ‖F.A‖ * ‖y‖ ^ 2 :=
    (abs_real_inner_le_norm _ _).trans
      ((mul_le_mul_of_nonneg_right (F.A.le_opNorm y) (norm_nonneg _)).trans (by rw [sq, mul_assoc]))
  have h2 : |⟪F.b ξ, y⟫| ≤ ‖F.b‖ * ‖ξ‖ * ‖y‖ :=
    (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (F.b.le_opNorm ξ) (norm_nonneg _))
  have h3 : |F.d ξ| ≤ |F.dc| * ‖ξ‖ ^ 2 :=
    (F.hdc ξ).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg _))
  have h4 : |F.fn ξ y| ≤ 1 / 2 * |⟪F.A y, y⟫| + |⟪F.b ξ, y⟫| + |F.d ξ| := by
    unfold fn
    refine (abs_add_le _ _).trans (add_le_add_left ((abs_add_le _ _).trans ?_) _)
    rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 1 / 2)]
  nlinarith [sq_nonneg (‖F.b‖ * ‖ξ‖ - ‖y‖), abs_nonneg ⟪F.A y, y⟫, sq_nonneg (‖F.b‖ * ‖ξ‖), sq_nonneg ‖y‖]

/-- **(A1) for quadratic rows**: the third and fourth derivatives vanish. -/
theorem reg {c₃ c₄ : ℝ} (h3 : 0 ≤ c₃) (h4 : 0 ≤ c₄) : RowReg F.toSide c₃ c₄ where
  hS := rfl
  hc ξ := F.A.contDiff.add contDiff_const
  hsym ξ y v w := by
    show ⟪fderiv ℝ (F.grad ξ) y v, w⟫ = ⟪v, fderiv ℝ (F.grad ξ) y w⟫
    rw [fderiv_grad]; exact F.symA v w
  hgrad ξ y := by
    show HasFDerivAt (F.fn ξ) (innerSL ℝ (F.A y + F.b ξ)) y
    have h := (((F.A.hasFDerivAt (x := y)).inner ℝ (hasFDerivAt_id y)).const_mul (1 / 2 : ℝ)).add
      ((innerSL ℝ (F.b ξ)).hasFDerivAt (x := y)) |>.add_const (F.d ξ)
    refine h.congr_fderiv ?_
    ext v
    simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      fderivInnerCLM_apply, id_eq, ContinuousLinearMap.id_apply, innerSL_apply_apply, smul_eq_mul,
      add_apply, inner_add_left]
    rw [F.symA v y, real_inner_comm v]; ring
  hpf ξ := by
    refine ⟨(‖F.A‖ + 1) + (‖F.b‖ ^ 2 + |F.dc|) * ‖ξ‖ ^ 2, 2, fun y => (F.abs_fn_le ξ y).trans ?_⟩
    have hy := norm_nonneg y
    have a1 : ‖y‖ ^ 2 ≤ (1 + ‖y‖) ^ 2 := by nlinarith
    have a2 : 1 ≤ (1 + ‖y‖) ^ 2 := by nlinarith
    have b1 : 0 ≤ ‖F.A‖ + 1 := by positivity
    have b2 : 0 ≤ (‖F.b‖ ^ 2 + |F.dc|) * ‖ξ‖ ^ 2 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left a1 b1, mul_le_mul_of_nonneg_left a2 b2]
  h3 ξ y := by
    show ‖fderiv ℝ (fderiv ℝ (F.grad ξ)) y‖ ≤ c₃
    rw [fderiv_grad, fderiv_const_apply, norm_zero]; exact h3
  h4 ξ y := by
    show ‖fderiv ℝ (fderiv ℝ (fderiv ℝ (F.grad ξ))) y‖ ≤ c₄
    have h0 : fderiv ℝ (fun _ : EK => F.A) = fun _ => 0 := funext fun _ => fderiv_const_apply _
    rw [fderiv_grad, h0, fderiv_const_apply, norm_zero]; exact h4

lemma grad_zero (ξ : Ξ) : F.toSide.g ξ 0 = F.b ξ := by
  show F.A 0 + F.b ξ = F.b ξ
  rw [map_zero, zero_add]

variable [MeasurableSpace Ξ] [OpensMeasurableSpace Ξ] [SecondCountableTopology Ξ]

lemma integrable_grad (q : ℕ) {P : Measure Ξ} (h : Integrable (fun ξ : Ξ => ‖ξ‖ ^ q) P) :
    Integrable (fun ξ => ‖F.toSide.g ξ 0‖ ^ q) P := by
  simp_rw [grad_zero]
  refine Integrable.mono' (h.const_mul (‖F.b‖ ^ q)) (F.b.continuous.norm.pow q).aestronglyMeasurable
    (Eventually.of_forall fun ξ => ?_)
  rw [norm_pow, norm_norm, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (F.b.le_opNorm ξ) q

/-- **The quadratic growth of the row function** used by the value statement. -/
theorem growth {P : Measure Ξ} [IsFiniteMeasure P] (h : Integrable (fun ξ : Ξ => ‖ξ‖ ^ 4) P) :
    FGrowth F.toSide P := by
  set c : ℝ := ‖F.A‖ + 1 + (‖F.b‖ ^ 2 + |F.dc|)
  refine ⟨c, by positivity, fun ξ => ‖ξ‖ ^ 2, ?_, fun ξ y => (F.abs_fn_le ξ y).trans ?_⟩
  · refine (memLp_two_iff_integrable_sq (continuous_norm.pow 2).aestronglyMeasurable).2 ?_
    exact h.congr (Eventually.of_forall fun ξ => by simp [← pow_mul])
  · have h1 : 0 ≤ ‖F.A‖ + 1 := by positivity
    have h2 : 0 ≤ ‖F.b‖ ^ 2 + |F.dc| := by positivity
    simp only [c]
    nlinarith [mul_nonneg h1 (sq_nonneg ‖ξ‖), mul_nonneg h2 (sq_nonneg ‖y‖)]

/-- The Hessian of a quadratic row problem with Onsager block `t` is `A + t`. -/
lemma hess_eq (t : Cone F.J) (ξ : Ξ) (z : EK) :
    (F.toSide.withT t).hess ξ z = F.A + mclm (t : Matrix K K ℝ) := by
  have e : (F.toSide.withT t).hess ξ z = fderiv ℝ (F.grad ξ) ((F.toSide.withT t).sol ξ z) +
    ((0 : EK →L[ℝ] EK) + mclm (t : Matrix K K ℝ)) := rfl
  rw [e, fderiv_grad, zero_add]

/-- **The response of a quadratic row is the constant `(A + t)⁻¹`.** -/
lemma resp_eq (t : Cone F.J) (ξ : Ξ) (z : EK) :
    (F.toSide.withT t).resp ξ z = (F.A + mclm (t : Matrix K K ℝ)).inverse := by
  unfold RowSide.resp; rw [hess_eq]

end QuadSide

section Pop

variable {ΞL ΞR : Type*} [NormedAddCommGroup ΞL] [NormedSpace ℝ ΞL] [NormedAddCommGroup ΞR] [NormedSpace ℝ ΞR]
  [MeasurableSpace ΞL] [MeasurableSpace ΞR] [OpensMeasurableSpace ΞL] [OpensMeasurableSpace ΞR]
  [SecondCountableTopology ΞL] [SecondCountableTopology ΞR]
  {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

/-- **The population hypotheses for a quadratic problem.** -/
theorem quad_popHyp {Q : Est.Consts ι κ} {FL : QuadSide ΞL K} {FR : QuadSide ΞR K}
    (hμL : FL.μ = Q.μ) (hμR : FR.μ = Q.μ) (hJ : FR.J = -FL.J) (hQ : RowData.QOk Q)
    {PL : Measure ΞL} {PR : Measure ΞR} [IsProbabilityMeasure PL] [IsProbabilityMeasure PR]
    (h2L : Integrable (fun ξ : ΞL => ‖ξ‖ ^ 2) PL) (h2R : Integrable (fun ξ : ΞR => ‖ξ‖ ^ 2) PR) :
    PopHyp Q FL.toSide FR.toSide PL PR where
  regL := FL.reg Q.hc₃ Q.hc₄
  regR := FR.reg Q.hc₃ Q.hc₄
  hμL := hμL
  hμR := hμR
  hJ := hJ
  probL := inferInstance
  probR := inferInstance
  hgL := FL.integrable_grad 2 h2L
  hgR := FR.integrable_grad 2 h2R
  hQ := hQ

/-- A finite fourth moment implies a finite second moment. -/
lemma sq_of_four {Ξ : Type*} [NormedAddCommGroup Ξ] [MeasurableSpace Ξ] [OpensMeasurableSpace Ξ]
    [SecondCountableTopology Ξ] {P : Measure Ξ} [IsFiniteMeasure P]
    (h : Integrable (fun ξ : Ξ => ‖ξ‖ ^ 4) P) : Integrable (fun ξ : Ξ => ‖ξ‖ ^ 2) P := by
  refine Integrable.mono' ((integrable_const (1:ℝ)).add h) (continuous_norm.pow 2).aestronglyMeasurable
    (Eventually.of_forall fun ξ => ?_)
  rw [norm_pow, norm_norm]
  show ‖ξ‖ ^ 2 ≤ 1 + ‖ξ‖ ^ 4
  nlinarith [sq_nonneg (‖ξ‖ ^ 2 - 1), sq_nonneg (‖ξ‖ ^ 2)]

end Pop

end FrozenCGMT.Ridge
