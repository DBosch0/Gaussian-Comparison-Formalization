/-
**`thm:sgd` conditionally on the masks: the joint order-parameter bound and `thm:obs`.**

As in `MSR/MasksAnn`: the patterns `s_i`, `c_j` are fixed and arbitrary, the row inputs `(y_i, s_i)`, `(w_{0,j}, c_j)`
are independent with laws `μ_y ⊗ δ_{s_i}`, `μ_w ⊗ δ_{c_j}`, and the fixed point is that of the empirical pattern laws.

* `mixL`, `mixR`: given the masks, the row laws of the population problem are mixtures, so every `_ni` theorem
  applies; in particular `thm:obs-w2`(iii) (`MSR/RatesNI`: `joint_fam_L_s_ni`, `joint_plip_L_s_ni`, …);
* `mask_moments`: the row moments needed by `order_L2_ann_ni` and `obs_gen_ann_ni`, from `E|ℓ'(0; y)|³² < ∞`,
  `E|w₀|³² < ∞`;
* **`MaskPop.order_tail_masks`**: `P(|ent_i − target_i| ≥ t/√n) ≤ C/t²` and `E|ent_i − target_i| ≤ C'/√n`, for every
  entry of `(Γ_L, Γ_R, χ_L, χ_R)` and every `s ∈ [0, 1]`;
* **`MaskPop.obs_gen_masks`**: `|E ζ(x_{s₁}) − E ζ(x₀)| ≤ C (M₁ + √n M₂)` for every observable (possibly depending on
  the row inputs) with `E‖∇ζ‖⁴ ≤ M₁⁴`, `E‖∇²ζ‖² ≤ M₂²` along the path.

In both, `E` is over the labels, the initial weights and the Gaussian variables given the masks, and `C` depends on the
masks only through the fixed point (the empirical pattern laws).
-/
import FrozenCGMT.MSR.ObsGenNI
import FrozenCGMT.MSR.RatesNI
import FrozenCGMT.MSR.MasksAnn

open Matrix Finset MeasureTheory ProbabilityTheory
open FrozenCGMT.Bridge FrozenCGMT.Annealed FrozenCGMT.Gauss
open FrozenCGMT.Est (Consts)
open scoped ENNReal

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1600000

namespace FrozenCGMT.MSR

namespace MaskPop

variable {M : ℕ} (D : MaskPop) {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

/-- **Given the masks, the `L`-row law of the SGD population problem is the mixture of the conditional row laws.**
So every `_ni` theorem (`order_L2_ann_ni`, `obs_gen_ann_ni`, `joint_fam_L_s_ni`, `joint_plip_L_s_ni`, …) applies to
SGD given the masks, with `νL i = μ_y ⊗ δ_{s_i}`. -/
lemma mixL [Nonempty ι] (sL : ι → Pat M) {σ : Type*} [Fintype σ] [Nonempty σ] (sR : σ → Pat M) :
    (D.sgd (emp sL) (emp sR)).pop.PL = mixM (fun i => D.μy.prod (Measure.dirac (sL i))) := prod_mixM D.μy _

/-- The `R`-row counterpart of `mixL`, with `νR j = μ_w ⊗ δ_{c_j}`. -/
lemma mixR {σ : Type*} [Fintype σ] [Nonempty σ] (sL : σ → Pat M) [Nonempty κ] (sR : κ → Pat M) :
    (D.sgd (emp sL) (emp sR)).pop.PR = mixM (fun j => D.μw.prod (Measure.dirac (sR j))) := prod_mixM D.μw _

/-- **Row moments for fixed masks.** From `E|ℓ'(0; y)|³² < ∞` and `E|w₀|³² < ∞`: `‖∇f(0; ξ)‖^{32}` is integrable under
the mixtures, and the fourth central moments of `‖∇f(0; ξ)‖²` are bounded row by row, uniformly in the row. -/
lemma mask_moments [Nonempty ι] [Nonempty κ] (sL : ι → Pat M) (sR : κ → Pat M)
    (mL : Integrable (fun y => |D.G.lp y 0| ^ 32) D.μy) (mR : Integrable (fun w => |w| ^ 32) D.μw) :
    let P := (D.sgd (emp sL) (emp sR)).pop
    Integrable (fun ξ => g0sq P.FL ξ ^ 16) P.PL ∧ Integrable (fun ς => g0sq P.FR ς ^ 16) P.PR ∧
    ∃ M4L M4R : ℝ,
      (∀ i, ∫ x, (g0sq P.FL x - ∫ y, g0sq P.FL y ∂P.PL) ^ 4 ∂(D.μy.prod (Measure.dirac (sL i))) ≤ M4L) ∧
      (∀ j, ∫ x, (g0sq P.FR x - ∫ y, g0sq P.FR y ∂P.PR) ^ 4 ∂(D.μw.prod (Measure.dirac (sR j))) ≤ M4R) := by
  intro P
  set E := D.sgd (emp sL) (emp sR)
  set νL : ι → Measure (Inp M) := fun i => D.μy.prod (Measure.dirac (sL i))
  set νR : κ → Measure (Inp M) := fun j => D.μw.prod (Measure.dirac (sR j))
  have := E.pL
  have := E.pR
  have := P.pL
  have := P.pR
  have hcm := E.cm_nonneg
  set aL : ℝ := 3 * (M : ℝ) * E.cm
  set bL : ℝ := (M : ℝ)
  set aR : ℝ := 1
  set bR : ℝ := (M : ℝ) + 3 * (M : ℝ) * (E.cm * |E.G.rp 0|)
  have haL : 0 ≤ aL := by positivity
  have hbL : 0 ≤ bL := by positivity
  have haR : 0 ≤ aR := zero_le_one
  have hbR : 0 ≤ bR := by positivity
  have hleL : ∀ x, ‖(P.FL.R x).gr 0‖ ≤ aL * |E.G.lp x.1 0| + bL := E.norm_grL
  have hleR : ∀ x, ‖(P.FR.R x).gr 0‖ ≤ aR * |x.1| + bR := E.norm_grR
  have hlpc : Continuous fun y : ℝ => D.G.lp y 0 := D.hl0.comp (continuous_id.prodMk continuous_const)
  have iyL : Integrable (fun y => (aL * |D.G.lp y 0| + bL) ^ 8) D.μy :=
    integrable_affine_pow hlpc.aestronglyMeasurable haL hbL (by norm_num) mL
  have iwR : Integrable (fun w : ℝ => (aR * |w| + bR) ^ 8) D.μw :=
    integrable_affine_pow continuous_id.aestronglyMeasurable haR hbR (by norm_num) mR
  have rowL : ∀ i, Integrable (fun x : Inp M => (aL * |E.G.lp x.1 0| + bL) ^ 8) (νL i) ∧
      ∫ x : Inp M, (aL * |E.G.lp x.1 0| + bL) ^ 8 ∂(νL i) = ∫ y, (aL * |D.G.lp y 0| + bL) ^ 8 ∂D.μy :=
    fun i => int_comp_eval_fst D.μy (Measure.dirac (sL i)) iyL
  have rowR : ∀ j, Integrable (fun x : Inp M => (aR * |x.1| + bR) ^ 8) (νR j) ∧
      ∫ x : Inp M, (aR * |x.1| + bR) ^ 8 ∂(νR j) = ∫ w, (aR * |w| + bR) ^ 8 ∂D.μw :=
    fun j => int_comp_eval_fst D.μw (Measure.dirac (sR j)) iwR
  refine ⟨int_g0sqN P.FL P.PL (h := fun x : Inp M => E.G.lp x.1 0) (N := 16)
      (mL.comp_fst (emp sL)) haL hbL hleL,
    int_g0sqN P.FR P.PR (h := fun x : Inp M => x.1) (N := 16) (mR.comp_fst (emp sR)) haR hbR hleR, ?_⟩
  set mL0 := ∫ y, g0sq P.FL y ∂P.PL
  set mR0 := ∫ y, g0sq P.FR y ∂P.PR
  refine ⟨8 * ∫ y, (aL * |D.G.lp y 0| + bL) ^ (2 * 4) ∂D.μy + 8 * mL0 ^ 4,
    8 * ∫ w, (aR * |w| + bR) ^ (2 * 4) ∂D.μw + 8 * mR0 ^ 4, fun i => ?_, fun j => ?_⟩
  · obtain ⟨gi, gb⟩ := row_g0sq_le P.FL (νL i) haL hbL hleL 4 (rowL i).1
    rw [(rowL i).2] at gb
    have hi2 : Integrable (fun x => 8 * g0sq P.FL x ^ 4 + 8 * mL0 ^ 4) (νL i) :=
      (gi.const_mul 8).add (integrable_const _)
    refine (integral_mono_of_nonneg (ae_of_all _ fun x => (even_two_mul 2).pow_nonneg _) hi2
      (ae_of_all _ fun x => sub_pow_four_le _ _)).trans ?_
    rw [integral_add (gi.const_mul 8) (integrable_const _), integral_const_mul, integral_const]
    simp only [probReal_univ, one_smul]
    linarith
  · obtain ⟨gi, gb⟩ := row_g0sq_le P.FR (νR j) haR hbR hleR 4 (rowR j).1
    rw [(rowR j).2] at gb
    have hi2 : Integrable (fun x => 8 * g0sq P.FR x ^ 4 + 8 * mR0 ^ 4) (νR j) :=
      (gi.const_mul 8).add (integrable_const _)
    refine (integral_mono_of_nonneg (ae_of_all _ fun x => (even_two_mul 2).pow_nonneg _) hi2
      (ae_of_all _ fun x => sub_pow_four_le _ _)).trans ?_
    rw [integral_add (gi.const_mul 8) (integrable_const _), integral_const_mul, integral_const]
    simp only [probReal_univ, one_smul]
    linarith

/-- **`thm:sgd` given the masks: the joint order-parameter bound.** For fixed, arbitrary patterns, every entry `i` of
`(Γ_L, Γ_R, χ_L, χ_R)` at every `s ∈ [0, 1]` satisfies `P(|ent_i − target_i| ≥ t/√n) ≤ C/t²` and
`E|ent_i − target_i| ≤ √C/√n`, the target being the fixed point of the empirical pattern laws, `P`, `E` over labels,
initial weights and Gaussian variables given the masks, and `C` independent of `n`, `s`, `t`. -/
theorem order_tail_masks (hM : 0 < M) [Nonempty ι] [Nonempty κ] (sL : ι → Pat M) (sR : κ → Pat M)
    {Q : Consts ι κ} (H : (D.sgd (emp sL) (emp sR)).pop.QHyps Q)
    (mL : Integrable (fun y => |D.G.lp y 0| ^ 32) D.μy) (mR : Integrable (fun w => |w| ^ 32) D.μw) :
    let P := (D.sgd (emp sL) (emp sR)).pop
    let V := P.fp
    let μ := PJN (fun i => D.μy.prod (Measure.dirac (sL i))) (fun j => D.μw.prod (Measure.dirac (sR j)))
      (NC ι κ (SK M))
    ∃ C : ℝ, ∀ (i : Fin 4 × SK M × SK M) (s : ℝ), s ∈ Set.Icc (0 : ℝ) 1 →
      (∀ t : ℝ, 0 < t → μ.real {x | t / Q.s ≤
        |Mask.entC (P.inst V x.1.1 x.1.2).core (sgdCols M).A i (Frozen.Core.thS s x.2) - PopProb.tgtV V i|} ≤ C / t ^ 2) ∧
      ∫ x, |Mask.entC (P.inst V x.1.1 x.1.2).core (sgdCols M).A i (Frozen.Core.thS s x.2) - PopProb.tgtV V i| ∂μ ≤
        Real.sqrt C * Q.s⁻¹ := by
  intro P V μ
  obtain ⟨m16L, m16R, M4L, M4R, h4L, h4R⟩ := D.mask_moments sL sR mL mR
  have hmixL : P.PL = mixM (fun i => D.μy.prod (Measure.dirac (sL i))) := prod_mixM D.μy _
  have hmixR : P.PR = mixM (fun j => D.μw.prod (Measure.dirac (sR j))) := prod_mixM D.μw _
  have := P.pL
  have := P.pR
  have cL := (continuous_g0sq P.FL).aestronglyMeasurable (μ := P.PL)
  have cR := (continuous_g0sq P.FR).aestronglyMeasurable (μ := P.PR)
  have m8L : Integrable (fun ξ => g0sq P.FL ξ ^ 8) P.PL :=
    integrable_pow_of_le cL (fun _ => sq_nonneg _) (by norm_num) m16L
  have m8R : Integrable (fun ς => g0sq P.FR ς ^ 8) P.PR :=
    integrable_pow_of_le cR (fun _ => sq_nonneg _) (by norm_num) m16R
  set C := ∑ i : Fin 4 × SK M × SK M, |P.CL2N V Q i M4L M4R|
  have hCi : ∀ i, P.CL2N V Q i M4L M4R ≤ C := fun i =>
    (le_abs_self _).trans (Finset.single_le_sum (f := fun i => |P.CL2N V Q i M4L M4R|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ i))
  refine ⟨C, fun i s hs => ⟨fun t ht => ?_, ?_⟩⟩
  · exact (P.order_tail_ann_ni V _ _ H hmixL hmixR ⟨_, memS_U ⟨0, hM⟩⟩ P.fp_spec m8L m8R h4L h4R i hs ht).trans
      (div_le_div_of_nonneg_right (hCi i) (by positivity))
  · exact (P.order_L1_ann_ni V _ _ H hmixL hmixR ⟨_, memS_U ⟨0, hM⟩⟩ P.fp_spec m8L m8R h4L h4R i hs).trans
      (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (hCi i)) (inv_nonneg.2 Q.s_pos.le))

/-- **`thm:sgd` given the masks: `thm:obs` with general `M₁, M₂`.** For fixed, arbitrary patterns and every observable
`ζ` (possibly depending on the row inputs) with `E‖∇ζ(x_t)‖⁴ ≤ M₁⁴`, `E‖∇²ζ(x_t)‖² ≤ M₂²` for `t ∈ (0, 1)`:
`|E ζ(x_{s₁}) − E ζ(x₀)| ≤ C (M₁ + √n M₂)`, with `E` over labels, initial weights and Gaussian variables given the
masks, and `C` independent of `n`, `s₁` and `ζ`. -/
theorem obs_gen_masks (hM : 0 < M) [Nonempty ι] [Nonempty κ] (sL : ι → Pat M) (sR : κ → Pat M)
    {Q : Consts ι κ} (H : (D.sgd (emp sL) (emp sR)).pop.QHyps Q)
    (mL : Integrable (fun y => |D.G.lp y 0| ^ 32) D.μy) (mR : Integrable (fun w => |w| ^ 32) D.μw) :
    let P := (D.sgd (emp sL) (emp sR)).pop
    let V := P.fp
    let μ := PJN (fun i => D.μy.prod (Measure.dirac (sL i))) (fun j => D.μw.prod (Measure.dirac (sR j)))
      (NC ι κ (SK M))
    ∃ C : ℝ, ∀ (o : ((ι → Inp M) × (κ → Inp M)) → Frozen.Obs (EuclideanSpace ℝ ((ι ⊕ κ) × SK M))),
      Annealed.MeasObs o → ∀ (s₁ : ℝ), s₁ ∈ Set.Icc (0:ℝ) 1 → ∀ (M₁ M₂ : ℝ), 0 ≤ M₁ → 0 ≤ M₂ →
      Integrable (fun q => (o q.1).Φ ((P.inst V q.1.1 q.1.2).core.X (Frozen.Core.thS s₁ q.2))) μ →
      Integrable (fun q => (o q.1).Φ ((P.inst V q.1.1 q.1.2).core.X (Frozen.Core.thS 0 q.2))) μ →
      (∀ t ∈ Set.Ioo (0:ℝ) 1,
        Integrable (fun q => ‖(o q.1).gΦ ((P.inst V q.1.1 q.1.2).core.X (Frozen.Core.thS t q.2))‖ ^ 4) μ) →
      (∀ t ∈ Set.Ioo (0:ℝ) 1,
        Integrable (fun q => ‖fderiv ℝ (o q.1).gΦ ((P.inst V q.1.1 q.1.2).core.X (Frozen.Core.thS t q.2))‖ ^ 2) μ) →
      (∀ t ∈ Set.Ioo (0:ℝ) 1,
        ∫ q, ‖(o q.1).gΦ ((P.inst V q.1.1 q.1.2).core.X (Frozen.Core.thS t q.2))‖ ^ 4 ∂μ ≤ M₁ ^ 4) →
      (∀ t ∈ Set.Ioo (0:ℝ) 1,
        ∫ q, ‖fderiv ℝ (o q.1).gΦ ((P.inst V q.1.1 q.1.2).core.X (Frozen.Core.thS t q.2))‖ ^ 2 ∂μ ≤ M₂ ^ 2) →
      |∫ q, (o q.1).Φ ((P.inst V q.1.1 q.1.2).core.X (Frozen.Core.thS s₁ q.2)) ∂μ -
        ∫ q, (o q.1).Φ ((P.inst V q.1.1 q.1.2).core.X (Frozen.Core.thS 0 q.2)) ∂μ| ≤ C * (M₁ + Q.s * M₂) := by
  intro P V μ
  obtain ⟨m16L, m16R, M4L, M4R, h4L, h4R⟩ := D.mask_moments sL sR mL mR
  have hmixL : P.PL = mixM (fun i => D.μy.prod (Measure.dirac (sL i))) := prod_mixM D.μy _
  have hmixR : P.PR = mixM (fun j => D.μw.prod (Measure.dirac (sR j))) := prod_mixM D.μw _
  exact ⟨P.CObsGenNI V Q M4L M4R, fun o ho s₁ hs₁ M₁ M₂ hM1 hM2 iΦs iΦ0 ig ih h1 h2 =>
    P.obs_gen_ann_ni V _ _ H hmixL hmixR ⟨_, memS_U ⟨0, hM⟩⟩ P.fp_spec m16L m16R h4L h4R ho hs₁ hM1 hM2
      iΦs iΦ0 ig ih h1 h2⟩

end MaskPop

end FrozenCGMT.MSR
