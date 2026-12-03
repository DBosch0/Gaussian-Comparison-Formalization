/-
**`thm:obs-w2`(iii) with random row inputs, in the paper's hypotheses.**

The row-input space is a normed space and the test function `φ(ξ, a)` satisfies the bounds of `thm:obs-w2`(iii)
in terms of `‖ξ‖`:
* first case: `φ(ξ, ·) ∈ C²`, `‖∇_aφ(ξ, a)‖ ≤ C(1 + ‖a‖ + ‖ξ‖)`, `‖∇²_aφ‖ ≤ C` (here: `≤ C(1 + ‖a‖)`),
  `|φ(ξ, 0)| ≤ C(1 + ‖ξ‖²)`; rate `n^{-1/2}` (`fam_paper_L`, `fam_paper_R`);
* pseudo-Lipschitz case: `|φ(ξ,a) − φ(ξ,a')| ≤ C(1 + ‖a‖ + ‖a'‖ + ‖ξ‖)‖a − a'‖`, `|φ(ξ, 0)| ≤ C(1 + ‖ξ‖²)`;
  rate `n^{-1/4}` (`plip_paper_L`, `plip_paper_R`).
`φ` is only asked to be measurable in `ξ`. The moment hypothesis is `E‖ξ‖⁴ < ∞`; for Gaussian row inputs
(`ass:main`) it holds by Fernique's theorem, and the `_gauss` versions drop it.
-/
import FrozenCGMT.W2.RatesIID2

open Matrix Finset RealInnerProductSpace FrozenCGMT.Gauss MeasureTheory WithLp ProbabilityTheory

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxSynthPendingDepth 3

namespace FrozenCGMT.Bridge

section Moments

variable {Ξ : Type*} [NormedAddCommGroup Ξ] [MeasurableSpace Ξ] [OpensMeasurableSpace Ξ]
  {P : Measure Ξ} [IsProbabilityMeasure P]

lemma int_lin4 (h4 : Integrable (fun ξ : Ξ => ‖ξ‖ ^ 4) P) (C c : ℝ) (hc : 0 ≤ c) :
    Integrable (fun ξ : Ξ => (C * (c + ‖ξ‖)) ^ 4) P := by
  have hm : Measurable fun ξ : Ξ => (C * (c + ‖ξ‖)) ^ 4 := by fun_prop
  refine Integrable.mono' (((integrable_const (1:ℝ)).add h4).const_mul (C ^ 4 * (2 * (c + 1)) ^ 4 * 2 ^ 4))
    hm.aestronglyMeasurable (Filter.Eventually.of_forall fun ξ => ?_)
  have hn := norm_nonneg ξ
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), mul_pow]
  have h1 : (c + ‖ξ‖) ^ 4 ≤ (c + 1) ^ 4 * (1 + ‖ξ‖) ^ 4 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) (by nlinarith) 4
  have h2 := one_add_pow_le ‖ξ‖ hn 4
  have hC : 0 ≤ C ^ 4 := by positivity
  calc C ^ 4 * (c + ‖ξ‖) ^ 4 ≤ C ^ 4 * ((c + 1) ^ 4 * (2 ^ 4 * (1 + ‖ξ‖ ^ 4))) :=
        mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))) hC
    _ ≤ C ^ 4 * (2 * (c + 1)) ^ 4 * 2 ^ 4 * (1 + ‖ξ‖ ^ 4) := by
        have : (c + 1) ^ 4 ≤ (2 * (c + 1)) ^ 4 := pow_le_pow_left₀ (by positivity) (by linarith) 4
        have h0 : 0 ≤ 2 ^ 4 * (1 + ‖ξ‖ ^ 4) := by positivity
        nlinarith [mul_le_mul_of_nonneg_right this h0, mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right this h0) hC]
    _ = _ := by simp only [Pi.add_apply]

lemma memLp_quad (h4 : Integrable (fun ξ : Ξ => ‖ξ‖ ^ 4) P) {f : Ξ → ℝ} (hf : Measurable f) {C : ℝ}
    (hb : ∀ ξ, |f ξ| ≤ C * (1 + ‖ξ‖ ^ 2)) : MemLp f 2 P := by
  refine (memLp_two_iff_integrable_sq hf.aestronglyMeasurable).2 ?_
  refine Integrable.mono' (((integrable_const (1:ℝ)).add h4).const_mul (2 * C ^ 2))
    (hf.pow_const 2).aestronglyMeasurable (Filter.Eventually.of_forall fun ξ => ?_)
  have h := hb ξ
  have h0 : 0 ≤ C * (1 + ‖ξ‖ ^ 2) := (abs_nonneg _).trans h
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  have : f ξ ^ 2 ≤ (C * (1 + ‖ξ‖ ^ 2)) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h 2
  simp only [Pi.add_apply]
  nlinarith [sq_nonneg (‖ξ‖ ^ 2 - 1), sq_nonneg C]

lemma gauss_four {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [CompleteSpace E] [SecondCountableTopology E] (μ : Measure E) [IsGaussian μ] :
    Integrable (fun ξ : E => ‖ξ‖ ^ 4) μ :=
  (IsGaussian.memLp_id μ 4 (by simp)).integrable_norm_pow (p := 4) (by norm_num)

end Moments

open FrozenCGMT.Est (bd vn OpLe Consts)

variable {ι κ K : Type*} [Fintype ι] [Fintype κ] [Fintype K]
  [DecidableEq ι] [DecidableEq κ] [DecidableEq K]

local notation "Sp" => EuclideanSpace ℝ ((ι ⊕ κ) × K)
local notation "EK" => EuclideanSpace ℝ K
local notation "nR" => (Fintype.card ι : ℝ)
local notation "pR" => (Fintype.card κ : ℝ)

variable {N : ℕ} {Λ : Type*} [Fintype Λ]

local notation "γ" => gaussPi (N + 1)
local notation "θs" => Frozen.Core.thS

variable {ΞL ΞR : Type*} [NormedAddCommGroup ΞL] [NormedAddCommGroup ΞR]
  [MeasurableSpace ΞL] [MeasurableSpace ΞR] [BorelSpace ΞL] [BorelSpace ΞR]
  [SecondCountableTopology ΞL] [SecondCountableTopology ΞR]

variable {Q : Consts ι κ} {FL : RowSide ΞL K} {FR : RowSide ΞR K}

/-- **`thm:obs-w2`(iii), first case, annealed, `L`-rows, in the paper's hypotheses** (`E‖ξ‖⁴ < ∞`). -/
theorem fam_paper_L [Nonempty K] [Nonempty ι] [Nonempty κ] (F : IIDFam Q FL FR Λ N)
    (PL : Measure ΞL) (PR : Measure ΞR) [IsProbabilityMeasure PL] [IsProbabilityMeasure PR]
    (fp : PopFP F.C₀ Q FL FR PL PR)
    (hg4L : Integrable (fun ξ => ‖FL.g ξ 0‖ ^ 4) PL) (hg4R : Integrable (fun ς => ‖FR.g ς 0‖ ^ 4) PR)
    (hξ4 : Integrable (fun ξ : ΞL => ‖ξ‖ ^ 4) PL)
    (G : ΞL → RowFn2 K) (hGm : ∀ a, Measurable fun ξ => (G ξ).φ a) {C : ℝ} (hC : 0 ≤ C)
    (hg1 : ∀ ξ, (G ξ).g₁ ≤ C * (1 + ‖ξ‖)) (hg2 : ∀ ξ, (G ξ).g₂ ≤ C) (hk1 : ∀ ξ, (G ξ).k₁ ≤ C)
    (hk2 : ∀ ξ, (G ξ).k₂ ≤ C) (hφ0 : ∀ ξ, |(G ξ).φ 0| ≤ C * (1 + ‖ξ‖ ^ 2)) :
    |∫ p, nR⁻¹ * ∑ i, (G (p.1.1 i)).φ (rowL (Sum.inl i) ((F.m p.1).X (θs 1 p.2)))
        ∂(((Measure.pi fun _ : ι => PL).prod (Measure.pi fun _ : κ => PR)).prod γ) -
        ∫ x, PhiL F (fun ξ a => (G ξ).φ a) x ∂PL| ≤
      (EFam F.C₀ Q K (cG Q FL FR PL PR) (Real.exp (Kbc F.C₀ Q K (cG Q FL FR PL PR)) * (1 + Vβ F PL PR))
          (A := Real.sqrt 2 * (Real.sqrt (∫ x, (C * (1 + ‖x‖)) ^ 2 ∂PL + 1) + C)) (B := C + C)
          (by positivity) (by positivity) +
        variance (fun x => ‖FL.g x 0‖ ^ 2) PL + Q.α * variance (fun x => ‖FR.g x 0‖ ^ 2) PR +
        variance (fun x => (C * (1 + ‖x‖)) ^ 2) PL +
        2 * ∫ x, (|(G x).φ 0| + (C * (1 + ‖x‖)) ^ 2 / 2) ^ 2 ∂PL + 2 * (1 / 2 + C) ^ 2 * MG F PL PR) / Q.s :=
  joint_fam_L F PL PR fp hg4L hg4R G hGm (b := fun x => C * (1 + ‖x‖)) (by fun_prop) hg1
    (int_lin4 hξ4 C 1 zero_le_one) hC hC hC hg2 hk1 hk2 (memLp_quad hξ4 (hGm 0) hφ0)

/-- **`thm:obs-w2`(iii), first case, annealed, `R`-rows, in the paper's hypotheses** (`E‖ς‖⁴ < ∞`). -/
theorem fam_paper_R [Nonempty K] [Nonempty ι] [Nonempty κ] (F : IIDFam Q FL FR Λ N)
    (PL : Measure ΞL) (PR : Measure ΞR) [IsProbabilityMeasure PL] [IsProbabilityMeasure PR]
    (fp : PopFP F.C₀ Q FL FR PL PR)
    (hg4L : Integrable (fun ξ => ‖FL.g ξ 0‖ ^ 4) PL) (hg4R : Integrable (fun ς => ‖FR.g ς 0‖ ^ 4) PR)
    (hξ4 : Integrable (fun ξ : ΞR => ‖ξ‖ ^ 4) PR)
    (G : ΞR → RowFn2 K) (hGm : ∀ a, Measurable fun ξ => (G ξ).φ a) {C : ℝ} (hC : 0 ≤ C)
    (hg1 : ∀ ξ, (G ξ).g₁ ≤ C * (1 + ‖ξ‖)) (hg2 : ∀ ξ, (G ξ).g₂ ≤ C) (hk1 : ∀ ξ, (G ξ).k₁ ≤ C)
    (hk2 : ∀ ξ, (G ξ).k₂ ≤ C) (hφ0 : ∀ ξ, |(G ξ).φ 0| ≤ C * (1 + ‖ξ‖ ^ 2)) :
    |∫ p, pR⁻¹ * ∑ j, (G (p.1.2 j)).φ (rowL (Sum.inr j) ((F.m p.1).X (θs 1 p.2)))
        ∂(((Measure.pi fun _ : ι => PL).prod (Measure.pi fun _ : κ => PR)).prod γ) -
        ∫ x, PhiR F (fun ξ a => (G ξ).φ a) x ∂PR| ≤
      (EFam F.C₀ Q K (cG Q FL FR PL PR) (Real.exp (Kbc F.C₀ Q K (cG Q FL FR PL PR)) * (1 + Vβ F PL PR))
          (A := Real.sqrt 2 * (Real.sqrt Q.α * Real.sqrt (∫ x, (C * (1 + ‖x‖)) ^ 2 ∂PR + 1) + Q.α * C))
          (B := (1 + Q.α) * (C + C)) (by have := Q.hα; positivity) (by have := Q.hα; positivity) +
        variance (fun x => ‖FL.g x 0‖ ^ 2) PL + Q.α * variance (fun x => ‖FR.g x 0‖ ^ 2) PR +
        Q.α * variance (fun x => (C * (1 + ‖x‖)) ^ 2) PR +
        2 * ∫ x, (|(G x).φ 0| + (C * (1 + ‖x‖)) ^ 2 / 2) ^ 2 ∂PR +
        2 * (Q.α * (1 / 2 + C)) ^ 2 * MG F PL PR) / Q.s :=
  joint_fam_R F PL PR fp hg4L hg4R G hGm (b := fun x => C * (1 + ‖x‖)) (by fun_prop) hg1
    (int_lin4 hξ4 C 1 zero_le_one) hC hC hC hg2 hk1 hk2 (memLp_quad hξ4 (hGm 0) hφ0)

/-- **`thm:obs-w2`(iii), pseudo-Lipschitz case, annealed, `L`-rows, in the paper's hypotheses**:
`|φ(ξ,a) − φ(ξ,a')| ≤ C(1 + ‖ξ‖ + ‖a‖ + ‖a'‖)‖a − a'‖`, `|φ(ξ,0)| ≤ C(1 + ‖ξ‖²)`, `E‖ξ‖⁴ < ∞`. -/
theorem plip_paper_L [Nonempty K] [Nonempty ι] [Nonempty κ] (F : IIDFam Q FL FR Λ N)
    (PL : Measure ΞL) (PR : Measure ΞR) [IsProbabilityMeasure PL] [IsProbabilityMeasure PR]
    (fp : PopFP F.C₀ Q FL FR PL PR)
    (hg4L : Integrable (fun ξ => ‖FL.g ξ 0‖ ^ 4) PL) (hg4R : Integrable (fun ς => ‖FR.g ς 0‖ ^ 4) PR)
    (hξ4 : Integrable (fun ξ : ΞL => ‖ξ‖ ^ 4) PL)
    (Φ : ΞL → EK → ℝ) (hΦm : ∀ a, Measurable fun ξ => Φ ξ a) {C : ℝ} (hC : 0 ≤ C)
    (hPL : ∀ ξ, IsPLip (Φ ξ) C (1 + ‖ξ‖)) (hφ0 : ∀ ξ, |Φ ξ 0| ≤ C * (1 + ‖ξ‖ ^ 2)) :
    |∫ p, nR⁻¹ * ∑ i, Φ (p.1.1 i) (rowL (Sum.inl i) ((F.m p.1).X (θs 1 p.2)))
        ∂(((Measure.pi fun _ : ι => PL).prod (Measure.pi fun _ : κ => PR)).prod γ) -
        ∫ x, PhiL F Φ x ∂PL| ≤
      (2 * (C * (Real.sqrt (∫ x, (1 + ‖x‖ + 3) ^ 2 ∂PL + 1) + 2) * M4c F.C₀ (cG Q FL FR PL PR)) +
        EPLS F.C₀ Q K (cG Q FL FR PL PR) (Real.exp (Kbc F.C₀ Q K (cG Q FL FR PL PR)) * (1 + Vβ F PL PR))
          (Real.sqrt_nonneg (∫ x, (1 + ‖x‖ + 3) ^ 2 ∂PL + 1)) hC) / Real.sqrt Q.s +
      (variance (fun x => ‖FL.g x 0‖ ^ 2) PL + Q.α * variance (fun x => ‖FR.g x 0‖ ^ 2) PR +
        variance (fun x => (1 + ‖x‖ + 3) ^ 2) PL +
        2 * ∫ x, (|Φ x 0| + C / 2 * (1 + ‖x‖) ^ 2) ^ 2 ∂PL + 2 * (3 * C / 2) ^ 2 * MG F PL PR) / Q.s := by
  have h4 : Integrable (fun ξ : ΞL => (1 + ‖ξ‖ + 3) ^ 4) PL := by
    have := int_lin4 hξ4 1 4 (by norm_num)
    refine this.congr (Filter.Eventually.of_forall fun ξ => ?_)
    simp only; ring
  have hΦc : ∀ ξ, Continuous (Φ ξ) := fun ξ => (hPL ξ).cont hC (by positivity)
  exact joint_plip_L F PL PR fp hg4L hg4R Φ hΦm (β := fun x => 1 + ‖x‖) (by fun_prop)
    (fun ξ => by positivity) h4 hC hPL (memLp_quad hξ4 (measurable_carath hΦc hΦm |>.comp
      (measurable_id.prodMk measurable_const)) hφ0)

/-- **`thm:obs-w2`(iii), pseudo-Lipschitz case, annealed, `R`-rows, in the paper's hypotheses.** -/
theorem plip_paper_R [Nonempty K] [Nonempty ι] [Nonempty κ] (F : IIDFam Q FL FR Λ N)
    (PL : Measure ΞL) (PR : Measure ΞR) [IsProbabilityMeasure PL] [IsProbabilityMeasure PR]
    (fp : PopFP F.C₀ Q FL FR PL PR)
    (hg4L : Integrable (fun ξ => ‖FL.g ξ 0‖ ^ 4) PL) (hg4R : Integrable (fun ς => ‖FR.g ς 0‖ ^ 4) PR)
    (hξ4 : Integrable (fun ξ : ΞR => ‖ξ‖ ^ 4) PR)
    (Φ : ΞR → EK → ℝ) (hΦm : ∀ a, Measurable fun ξ => Φ ξ a) {C : ℝ} (hC : 0 ≤ C)
    (hPL : ∀ ξ, IsPLip (Φ ξ) C (1 + ‖ξ‖)) (hφ0 : ∀ ξ, |Φ ξ 0| ≤ C * (1 + ‖ξ‖ ^ 2)) :
    |∫ p, pR⁻¹ * ∑ j, Φ (p.1.2 j) (rowL (Sum.inr j) ((F.m p.1).X (θs 1 p.2)))
        ∂(((Measure.pi fun _ : ι => PL).prod (Measure.pi fun _ : κ => PR)).prod γ) -
        ∫ x, PhiR F Φ x ∂PR| ≤
      (2 * (C * (Real.sqrt (∫ x, (1 + ‖x‖ + 3) ^ 2 ∂PR + 1) + 2 * Real.sqrt Q.α) * M4c F.C₀ (cG Q FL FR PL PR)) +
        EPLRS F.C₀ Q K (cG Q FL FR PL PR) (Real.exp (Kbc F.C₀ Q K (cG Q FL FR PL PR)) * (1 + Vβ F PL PR))
          (Real.sqrt_nonneg (∫ x, (1 + ‖x‖ + 3) ^ 2 ∂PR + 1)) hC) / Real.sqrt Q.s +
      (variance (fun x => ‖FL.g x 0‖ ^ 2) PL + Q.α * variance (fun x => ‖FR.g x 0‖ ^ 2) PR +
        Q.α * variance (fun x => (1 + ‖x‖ + 3) ^ 2) PR +
        2 * ∫ x, (|Φ x 0| + C / 2 * (1 + ‖x‖) ^ 2) ^ 2 ∂PR + 2 * (Q.α * (3 * C / 2)) ^ 2 * MG F PL PR) / Q.s := by
  have h4 : Integrable (fun ξ : ΞR => (1 + ‖ξ‖ + 3) ^ 4) PR := by
    have := int_lin4 hξ4 1 4 (by norm_num)
    refine this.congr (Filter.Eventually.of_forall fun ξ => ?_)
    simp only; ring
  have hΦc : ∀ ξ, Continuous (Φ ξ) := fun ξ => (hPL ξ).cont hC (by positivity)
  exact joint_plip_R F PL PR fp hg4L hg4R Φ hΦm (β := fun x => 1 + ‖x‖) (by fun_prop)
    (fun ξ => by positivity) h4 hC hPL (memLp_quad hξ4 (measurable_carath hΦc hΦm |>.comp
      (measurable_id.prodMk measurable_const)) hφ0)

/-! ### Gaussian row inputs (`ass:main`) -/

section Gauss

variable [NormedSpace ℝ ΞL] [NormedSpace ℝ ΞR] [CompleteSpace ΞL] [CompleteSpace ΞR]

/-- **First case, `L`-rows, Gaussian row inputs**: the fourth-moment hypothesis is discharged by Fernique. -/
theorem fam_gauss_L [Nonempty K] [Nonempty ι] [Nonempty κ] (F : IIDFam Q FL FR Λ N)
    (PL : Measure ΞL) (PR : Measure ΞR) [IsGaussian PL] [IsProbabilityMeasure PR]
    (fp : PopFP F.C₀ Q FL FR PL PR)
    (hg4L : Integrable (fun ξ => ‖FL.g ξ 0‖ ^ 4) PL) (hg4R : Integrable (fun ς => ‖FR.g ς 0‖ ^ 4) PR)
    (G : ΞL → RowFn2 K) (hGm : ∀ a, Measurable fun ξ => (G ξ).φ a) {C : ℝ} (hC : 0 ≤ C)
    (hg1 : ∀ ξ, (G ξ).g₁ ≤ C * (1 + ‖ξ‖)) (hg2 : ∀ ξ, (G ξ).g₂ ≤ C) (hk1 : ∀ ξ, (G ξ).k₁ ≤ C)
    (hk2 : ∀ ξ, (G ξ).k₂ ≤ C) (hφ0 : ∀ ξ, |(G ξ).φ 0| ≤ C * (1 + ‖ξ‖ ^ 2)) :
    |∫ p, nR⁻¹ * ∑ i, (G (p.1.1 i)).φ (rowL (Sum.inl i) ((F.m p.1).X (θs 1 p.2)))
        ∂(((Measure.pi fun _ : ι => PL).prod (Measure.pi fun _ : κ => PR)).prod γ) -
        ∫ x, PhiL F (fun ξ a => (G ξ).φ a) x ∂PL| ≤
      (EFam F.C₀ Q K (cG Q FL FR PL PR) (Real.exp (Kbc F.C₀ Q K (cG Q FL FR PL PR)) * (1 + Vβ F PL PR))
          (A := Real.sqrt 2 * (Real.sqrt (∫ x, (C * (1 + ‖x‖)) ^ 2 ∂PL + 1) + C)) (B := C + C)
          (by positivity) (by positivity) +
        variance (fun x => ‖FL.g x 0‖ ^ 2) PL + Q.α * variance (fun x => ‖FR.g x 0‖ ^ 2) PR +
        variance (fun x => (C * (1 + ‖x‖)) ^ 2) PL +
        2 * ∫ x, (|(G x).φ 0| + (C * (1 + ‖x‖)) ^ 2 / 2) ^ 2 ∂PL + 2 * (1 / 2 + C) ^ 2 * MG F PL PR) / Q.s :=
  fam_paper_L F PL PR fp hg4L hg4R (gauss_four PL) G hGm hC hg1 hg2 hk1 hk2 hφ0

/-- **First case, `R`-rows, Gaussian row inputs.** -/
theorem fam_gauss_R [Nonempty K] [Nonempty ι] [Nonempty κ] (F : IIDFam Q FL FR Λ N)
    (PL : Measure ΞL) (PR : Measure ΞR) [IsProbabilityMeasure PL] [IsGaussian PR]
    (fp : PopFP F.C₀ Q FL FR PL PR)
    (hg4L : Integrable (fun ξ => ‖FL.g ξ 0‖ ^ 4) PL) (hg4R : Integrable (fun ς => ‖FR.g ς 0‖ ^ 4) PR)
    (G : ΞR → RowFn2 K) (hGm : ∀ a, Measurable fun ξ => (G ξ).φ a) {C : ℝ} (hC : 0 ≤ C)
    (hg1 : ∀ ξ, (G ξ).g₁ ≤ C * (1 + ‖ξ‖)) (hg2 : ∀ ξ, (G ξ).g₂ ≤ C) (hk1 : ∀ ξ, (G ξ).k₁ ≤ C)
    (hk2 : ∀ ξ, (G ξ).k₂ ≤ C) (hφ0 : ∀ ξ, |(G ξ).φ 0| ≤ C * (1 + ‖ξ‖ ^ 2)) :
    |∫ p, pR⁻¹ * ∑ j, (G (p.1.2 j)).φ (rowL (Sum.inr j) ((F.m p.1).X (θs 1 p.2)))
        ∂(((Measure.pi fun _ : ι => PL).prod (Measure.pi fun _ : κ => PR)).prod γ) -
        ∫ x, PhiR F (fun ξ a => (G ξ).φ a) x ∂PR| ≤
      (EFam F.C₀ Q K (cG Q FL FR PL PR) (Real.exp (Kbc F.C₀ Q K (cG Q FL FR PL PR)) * (1 + Vβ F PL PR))
          (A := Real.sqrt 2 * (Real.sqrt Q.α * Real.sqrt (∫ x, (C * (1 + ‖x‖)) ^ 2 ∂PR + 1) + Q.α * C))
          (B := (1 + Q.α) * (C + C)) (by have := Q.hα; positivity) (by have := Q.hα; positivity) +
        variance (fun x => ‖FL.g x 0‖ ^ 2) PL + Q.α * variance (fun x => ‖FR.g x 0‖ ^ 2) PR +
        Q.α * variance (fun x => (C * (1 + ‖x‖)) ^ 2) PR +
        2 * ∫ x, (|(G x).φ 0| + (C * (1 + ‖x‖)) ^ 2 / 2) ^ 2 ∂PR +
        2 * (Q.α * (1 / 2 + C)) ^ 2 * MG F PL PR) / Q.s :=
  fam_paper_R F PL PR fp hg4L hg4R (gauss_four PR) G hGm hC hg1 hg2 hk1 hk2 hφ0

/-- **Pseudo-Lipschitz case, `L`-rows, Gaussian row inputs.** -/
theorem plip_gauss_L [Nonempty K] [Nonempty ι] [Nonempty κ] (F : IIDFam Q FL FR Λ N)
    (PL : Measure ΞL) (PR : Measure ΞR) [IsGaussian PL] [IsProbabilityMeasure PR]
    (fp : PopFP F.C₀ Q FL FR PL PR)
    (hg4L : Integrable (fun ξ => ‖FL.g ξ 0‖ ^ 4) PL) (hg4R : Integrable (fun ς => ‖FR.g ς 0‖ ^ 4) PR)
    (Φ : ΞL → EK → ℝ) (hΦm : ∀ a, Measurable fun ξ => Φ ξ a) {C : ℝ} (hC : 0 ≤ C)
    (hPL : ∀ ξ, IsPLip (Φ ξ) C (1 + ‖ξ‖)) (hφ0 : ∀ ξ, |Φ ξ 0| ≤ C * (1 + ‖ξ‖ ^ 2)) :
    |∫ p, nR⁻¹ * ∑ i, Φ (p.1.1 i) (rowL (Sum.inl i) ((F.m p.1).X (θs 1 p.2)))
        ∂(((Measure.pi fun _ : ι => PL).prod (Measure.pi fun _ : κ => PR)).prod γ) -
        ∫ x, PhiL F Φ x ∂PL| ≤
      (2 * (C * (Real.sqrt (∫ x, (1 + ‖x‖ + 3) ^ 2 ∂PL + 1) + 2) * M4c F.C₀ (cG Q FL FR PL PR)) +
        EPLS F.C₀ Q K (cG Q FL FR PL PR) (Real.exp (Kbc F.C₀ Q K (cG Q FL FR PL PR)) * (1 + Vβ F PL PR))
          (Real.sqrt_nonneg (∫ x, (1 + ‖x‖ + 3) ^ 2 ∂PL + 1)) hC) / Real.sqrt Q.s +
      (variance (fun x => ‖FL.g x 0‖ ^ 2) PL + Q.α * variance (fun x => ‖FR.g x 0‖ ^ 2) PR +
        variance (fun x => (1 + ‖x‖ + 3) ^ 2) PL +
        2 * ∫ x, (|Φ x 0| + C / 2 * (1 + ‖x‖) ^ 2) ^ 2 ∂PL + 2 * (3 * C / 2) ^ 2 * MG F PL PR) / Q.s :=
  plip_paper_L F PL PR fp hg4L hg4R (gauss_four PL) Φ hΦm hC hPL hφ0

/-- **Pseudo-Lipschitz case, `R`-rows, Gaussian row inputs.** -/
theorem plip_gauss_R [Nonempty K] [Nonempty ι] [Nonempty κ] (F : IIDFam Q FL FR Λ N)
    (PL : Measure ΞL) (PR : Measure ΞR) [IsProbabilityMeasure PL] [IsGaussian PR]
    (fp : PopFP F.C₀ Q FL FR PL PR)
    (hg4L : Integrable (fun ξ => ‖FL.g ξ 0‖ ^ 4) PL) (hg4R : Integrable (fun ς => ‖FR.g ς 0‖ ^ 4) PR)
    (Φ : ΞR → EK → ℝ) (hΦm : ∀ a, Measurable fun ξ => Φ ξ a) {C : ℝ} (hC : 0 ≤ C)
    (hPL : ∀ ξ, IsPLip (Φ ξ) C (1 + ‖ξ‖)) (hφ0 : ∀ ξ, |Φ ξ 0| ≤ C * (1 + ‖ξ‖ ^ 2)) :
    |∫ p, pR⁻¹ * ∑ j, Φ (p.1.2 j) (rowL (Sum.inr j) ((F.m p.1).X (θs 1 p.2)))
        ∂(((Measure.pi fun _ : ι => PL).prod (Measure.pi fun _ : κ => PR)).prod γ) -
        ∫ x, PhiR F Φ x ∂PR| ≤
      (2 * (C * (Real.sqrt (∫ x, (1 + ‖x‖ + 3) ^ 2 ∂PR + 1) + 2 * Real.sqrt Q.α) * M4c F.C₀ (cG Q FL FR PL PR)) +
        EPLRS F.C₀ Q K (cG Q FL FR PL PR) (Real.exp (Kbc F.C₀ Q K (cG Q FL FR PL PR)) * (1 + Vβ F PL PR))
          (Real.sqrt_nonneg (∫ x, (1 + ‖x‖ + 3) ^ 2 ∂PR + 1)) hC) / Real.sqrt Q.s +
      (variance (fun x => ‖FL.g x 0‖ ^ 2) PL + Q.α * variance (fun x => ‖FR.g x 0‖ ^ 2) PR +
        Q.α * variance (fun x => (1 + ‖x‖ + 3) ^ 2) PR +
        2 * ∫ x, (|Φ x 0| + C / 2 * (1 + ‖x‖) ^ 2) ^ 2 ∂PR + 2 * (Q.α * (3 * C / 2)) ^ 2 * MG F PL PR) / Q.s :=
  plip_paper_R F PL PR fp hg4L hg4R (gauss_four PR) Φ hΦm hC hPL hφ0

end Gauss

end FrozenCGMT.Bridge
