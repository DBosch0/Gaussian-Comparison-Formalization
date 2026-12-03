/-
**`thm:obs-w2`(iii) annealed rates for every `s ∈ [0, 1]`.**

Generalizes `FrozenCGMT.W2.RatesIID2` (`joint_gen_L/R`, `joint_fam_L/R`, `joint_plip_L/R`) and
`FrozenCGMT.W2.RatesPaper` (`fam_paper_L/R`, `plip_paper_L/R`, `fam_gauss_L/R`, `plip_gauss_L/R`)
from `s = 1` to any `s₁ ∈ Set.Icc (0:ℝ) 1`, using `rate_fam_L_s`, `rate_fam_R_s`, `rate_plip_LS_s`,
`rate_plip_RS_s` from `FrozenCGMT.W2.RatesFam`.
-/
import FrozenCGMT.W2.RatesPaper

open Matrix Finset RealInnerProductSpace FrozenCGMT.Gauss MeasureTheory WithLp ProbabilityTheory

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxSynthPendingDepth 3

namespace FrozenCGMT.Bridge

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

section GeneralS

variable {ΞL ΞR : Type*} [TopologicalSpace ΞL] [TopologicalSpace ΞR]
  [MeasurableSpace ΞL] [MeasurableSpace ΞR] [OpensMeasurableSpace ΞL] [OpensMeasurableSpace ΞR]
  [SecondCountableTopology ΞL] [SecondCountableTopology ΞR]

variable {Q : Consts ι κ} {FL : RowSide ΞL K} {FR : RowSide ΞR K}

/-- **`thm:obs-w2`(iii), mean error with random row inputs: the general reduction (`L`-rows) for
any `s₁ ∈ [0, 1]`.** -/
theorem joint_gen_L_s {s₁ : ℝ} (hs₁ : s₁ ∈ Set.Icc (0:ℝ) 1)
    [Nonempty K] [Nonempty ι] [Nonempty κ] (F : IIDFam Q FL FR Λ N)
    (PL : Measure ΞL) (PR : Measure ΞR) [IsProbabilityMeasure PL] [IsProbabilityMeasure PR]
    (hg4L : Integrable (fun ξ => ‖FL.g ξ 0‖ ^ 4) PL) (hg4R : Integrable (fun ς => ‖FR.g ς 0‖ ^ 4) PR)
    (Φ : ΞL → EK → ℝ) (hΦm : Measurable fun p : ΞL × EK => Φ p.1 p.2) (hΦc : ∀ ξ, Continuous (Φ ξ))
    {A : ΞL → ℝ} (hA0 : ∀ ξ, 0 ≤ A ξ) (hA2 : MemLp A 2 PL) {Bc : ℝ} (hBc : 0 ≤ Bc)
    (hgr : ∀ ξ a, |Φ ξ a| ≤ A ξ + Bc * ‖a‖ ^ 2)
    {U : (ι → ΞL) × (κ → ΞR) → ℝ}
    (hUi : Integrable U ((Measure.pi fun _ : ι => PL).prod (Measure.pi fun _ : κ => PR)))
    (hU0 : ∀ w, 0 ≤ U w) (G : Set ((ι → ΞL) × (κ → ΞR))) {ε : ℝ} (hε0 : 0 ≤ ε)
    (hε : ((Measure.pi fun _ : ι => PL).prod (Measure.pi fun _ : κ => PR)) Gᶜ ≤ ENNReal.ofReal ε)
    (hq : ∀ w ∈ G, |∫ g, nR⁻¹ * ∑ i, Φ (w.1 i) (rowL (Sum.inl i) ((F.m w).X (θs s₁ g))) ∂γ -
        ∫ g, nR⁻¹ * ∑ i, Φ (w.1 i) (rowL (Sum.inl i) ((F.m w).X (θs 0 g))) ∂γ| ≤ U w) :
    |∫ p, nR⁻¹ * ∑ i, Φ (p.1.1 i) (rowL (Sum.inl i) ((F.m p.1).X (θs s₁ p.2)))
        ∂(((Measure.pi fun _ : ι => PL).prod (Measure.pi fun _ : κ => PR)).prod γ) -
        ∫ x, PhiL F Φ x ∂PL| ≤
      ∫ w, U w ∂((Measure.pi fun _ : ι => PL).prod (Measure.pi fun _ : κ => PR)) + Q.s * ε +
        (2 * ∫ x, A x ^ 2 ∂PL + 2 * Bc ^ 2 * MG F PL PR) / Q.s := by
  set μL := Measure.pi fun _ : ι => PL
  set μR := Measure.pi fun _ : κ => PR
  set μW := μL.prod μR
  have hs := Q.s_pos
  have hn := nR_pos Q
  have hpg : ∀ ξ, PolyGrowth (Φ ξ) := fun ξ => pg_of_quad (hA0 ξ) hBc (hgr ξ)
  set ζ : ℝ → ((ι → ΞL) × (κ → ΞR)) × (Fin (N + 1) → ℝ) → ℝ := fun s p =>
    nR⁻¹ * ∑ i, Φ (p.1.1 i) (rowL (Sum.inl i) ((F.m p.1).X (θs s p.2))) with hζ
  have hζc : ∀ s, Measurable (ζ s) := fun s => by
    have hX : Continuous fun p : ((ι → ΞL) × (κ → ΞR)) × (Fin (N + 1) → ℝ) => (F.m p.1).X (θs s p.2) :=
      F.continuous_X.comp (continuous_fst.prodMk ((continuous_thS (N := N) s).comp continuous_snd))
    exact measurable_const.mul (Finset.measurable_sum _ fun i _ =>
      hΦm.comp (((measurable_pi_apply i).comp (measurable_fst.comp measurable_fst)).prodMk
        ((rowL _).continuous.comp hX).measurable))
  set Ab : (ι → ΞL) × (κ → ΞR) → ℝ := fun w => nR⁻¹ * ∑ i, A (w.1 i)
  set A2 : (ι → ΞL) × (κ → ΞR) → ℝ := fun w => nR⁻¹ * ∑ i, A (w.1 i) ^ 2
  obtain ⟨hAbi, -⟩ := avgL_int (ι := ι) (κ := κ) PL PR (hA2.integrable one_le_two)
  obtain ⟨hA2i, hA2e⟩ := avgL_int (ι := ι) (κ := κ) PL PR hA2.integrable_sq
  obtain ⟨hGi, hGe⟩ := G4_int (ι := ι) (κ := κ) PL PR F hg4L hg4R
  have hzw := fun s (hs : s ∈ Set.Icc (0:ℝ) 1) w => zeta_w F hΦc hBc hgr w hs
  have hs0 : (0:ℝ) ∈ Set.Icc (0:ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hζi : ∀ s ∈ Set.Icc (0:ℝ) 1, Integrable (ζ s) (μW.prod γ) := fun s hs' => by
    refine (integrable_prod_iff (hζc s).aestronglyMeasurable).2
      ⟨Filter.Eventually.of_forall fun w => (hzw s hs' w).1, ?_⟩
    refine Integrable.mono' (hAbi.add ((integrable_const 1).add hGi |>.const_mul Bc))
      (hζc s).aestronglyMeasurable.norm.integral_prod_right' (Filter.Eventually.of_forall fun w => ?_)
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    simp_rw [Real.norm_eq_abs]
    refine (hzw s hs' w).2.trans ?_
    have := sqrt_le_one_add (G4_nonneg F w)
    simp only [Ab, Pi.add_apply]
    nlinarith [mul_le_mul_of_nonneg_left this hBc]
  set E : ℝ → (ι → ΞL) × (κ → ΞR) → ℝ := fun s w => ∫ g, ζ s (w, g) ∂γ with hE
  have hEi : ∀ s ∈ Set.Icc (0:ℝ) 1, Integrable (E s) μW := fun s hs' => (hζi s hs').integral_prod_left
  have hEb : ∀ s ∈ Set.Icc (0:ℝ) 1, ∀ w, |E s w| ≤ Ab w + Bc * Real.sqrt (G4 F w) := fun s hs' w =>
    (abs_integral_le_integral_abs).trans (hzw s hs' w).2
  have hI1 : ∫ p, ζ s₁ p ∂(μW.prod γ) = ∫ w, E s₁ w ∂μW := integral_prod _ (hζi s₁ hs₁)
  have hΦi : Integrable (PhiL F Φ) PL :=
    (memLp_PhiL F PL hg4L hΦm hA2 hBc hgr).integrable one_le_two
  have hI0 : ∫ w, E 0 w ∂μW = ∫ x, PhiL F Φ x ∂PL := by
    rw [integral_congr_ae (Filter.Eventually.of_forall fun w => E0_eq F hΦc hpg w)]
    exact (avgL_int (ι := ι) (κ := κ) PL PR hΦi).2
  set T := toMeasurable μW Gᶜ
  have hT : MeasurableSet T := measurableSet_toMeasurable _ _
  set H : (ι → ΞL) × (κ → ΞR) → ℝ := fun w => U w + Q.s * T.indicator (fun _ => (1:ℝ)) w +
    (8 * A2 w + 8 * Bc ^ 2 * G4 F w) / (4 * Q.s)
  have hpt : ∀ w, |E s₁ w - E 0 w| ≤ H w := by
    intro w
    have hind0 : 0 ≤ T.indicator (fun _ => (1:ℝ)) w := Set.indicator_nonneg (fun _ _ => zero_le_one) _
    have hA20 : 0 ≤ A2 w := by
      simp only [A2]; exact mul_nonneg (inv_nonneg.2 hn.le) (sum_nonneg fun _ _ => sq_nonneg _)
    have hG0 := G4_nonneg F w
    have hlast : 0 ≤ (8 * A2 w + 8 * Bc ^ 2 * G4 F w) / (4 * Q.s) := by positivity
    by_cases hw : w ∈ G
    · have := hq w hw
      simp only [H]
      have : 0 ≤ Q.s * T.indicator (fun _ => (1:ℝ)) w := mul_nonneg hs.le hind0
      linarith
    · have hwT : w ∈ T := subset_toMeasurable _ _ hw
      have hi : T.indicator (fun _ => (1:ℝ)) w = 1 := Set.indicator_of_mem hwT _
      set d := |E s₁ w - E 0 w|
      have hd0 : 0 ≤ d := abs_nonneg _
      have hd : d ≤ 2 * (Ab w + Bc * Real.sqrt (G4 F w)) := by
        have := abs_sub (E s₁ w) (E 0 w)
        linarith [hEb s₁ hs₁ w, hEb 0 hs0 w]
      have hAb : Ab w ^ 2 ≤ A2 w := avg_sq_le (fun i => A (w.1 i))
      have hAb0 : 0 ≤ Ab w := mul_nonneg (inv_nonneg.2 hn.le) (sum_nonneg fun i _ => hA0 _)
      have hsq : (Bc * Real.sqrt (G4 F w)) ^ 2 = Bc ^ 2 * G4 F w := by
        rw [mul_pow, Real.sq_sqrt hG0]
      have hd2 : d ^ 2 ≤ 8 * A2 w + 8 * Bc ^ 2 * G4 F w := by
        have h0 : 0 ≤ Bc * Real.sqrt (G4 F w) := mul_nonneg hBc (Real.sqrt_nonneg _)
        have : d ^ 2 ≤ (2 * (Ab w + Bc * Real.sqrt (G4 F w))) ^ 2 := pow_le_pow_left₀ hd0 hd 2
        nlinarith [sq_nonneg (Ab w - Bc * Real.sqrt (G4 F w))]
      have ham : d ≤ Q.s + d ^ 2 / (4 * Q.s) := by
        rw [← sub_nonneg]
        have e : Q.s + d ^ 2 / (4 * Q.s) - d = (d - 2 * Q.s) ^ 2 / (4 * Q.s) := by field_simp; ring
        rw [e]; positivity
      have : d ^ 2 / (4 * Q.s) ≤ (8 * A2 w + 8 * Bc ^ 2 * G4 F w) / (4 * Q.s) :=
        div_le_div_of_nonneg_right hd2 (by positivity)
      simp only [H, hi, mul_one]
      linarith [hU0 w]
  have hindi : Integrable (T.indicator fun _ => (1:ℝ)) μW := (integrable_const (1:ℝ)).indicator hT
  have j1 : Integrable (fun w => U w + Q.s * T.indicator (fun _ => (1:ℝ)) w) μW :=
    hUi.add (hindi.const_mul _)
  have j2 : Integrable (fun w => (8 * A2 w + 8 * Bc ^ 2 * G4 F w) / (4 * Q.s)) μW :=
    ((hA2i.const_mul 8).add (hGi.const_mul _)).div_const _
  have hHi : Integrable H μW := j1.add j2
  have hint : ∫ w, H w ∂μW = ∫ w, U w ∂μW + Q.s * μW.real T +
      (8 * ∫ x, A x ^ 2 ∂PL + 8 * Bc ^ 2 * MG F PL PR) / (4 * Q.s) := by
    simp only [H]
    have k1 : ∫ w, 8 * A2 w ∂μW = 8 * ∫ x, A x ^ 2 ∂PL := by
      rw [integral_const_mul]; simp only [A2]; rw [hA2e]
    have k2 : ∫ w, 8 * Bc ^ 2 * G4 F w ∂μW = 8 * Bc ^ 2 * MG F PL PR := by
      rw [integral_const_mul, hGe]
    rw [integral_add j1 j2, integral_add hUi (hindi.const_mul _), integral_const_mul (Q.s),
      integral_indicator_const _ hT, integral_div,
      integral_add (hA2i.const_mul 8) (hGi.const_mul _), k1, k2]
    simp
  have hbad : μW.real T ≤ ε := by
    rw [measureReal_def, measure_toMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal hε0 hε
  have hmain : |∫ w, E s₁ w ∂μW - ∫ w, E 0 w ∂μW| ≤ ∫ w, H w ∂μW := by
    rw [← integral_sub (hEi s₁ hs₁) (hEi 0 hs0)]
    exact (abs_integral_le_integral_abs).trans
      (integral_mono ((hEi s₁ hs₁).sub (hEi 0 hs0)).abs hHi hpt)
  rw [← hI0]
  change |∫ p, ζ s₁ p ∂(μW.prod γ) - _| ≤ _
  rw [hI1]
  refine hmain.trans ?_
  rw [hint]
  have := mul_le_mul_of_nonneg_left hbad hs.le
  have e : (8 * ∫ x, A x ^ 2 ∂PL + 8 * Bc ^ 2 * MG F PL PR) / (4 * Q.s) =
      (2 * ∫ x, A x ^ 2 ∂PL + 2 * Bc ^ 2 * MG F PL PR) / Q.s := by field_simp; ring
  linarith

/-- **`thm:obs-w2`(iii), mean error with random row inputs: the general reduction (`R`-rows) for
any `s₁ ∈ [0, 1]`.** -/
theorem joint_gen_R_s {s₁ : ℝ} (hs₁ : s₁ ∈ Set.Icc (0:ℝ) 1)
    [Nonempty K] [Nonempty ι] [Nonempty κ] (F : IIDFam Q FL FR Λ N)
    (PL : Measure ΞL) (PR : Measure ΞR) [IsProbabilityMeasure PL] [IsProbabilityMeasure PR]
    (hg4L : Integrable (fun ξ => ‖FL.g ξ 0‖ ^ 4) PL) (hg4R : Integrable (fun ς => ‖FR.g ς 0‖ ^ 4) PR)
    (Φ : ΞR → EK → ℝ) (hΦm : Measurable fun p : ΞR × EK => Φ p.1 p.2) (hΦc : ∀ ξ, Continuous (Φ ξ))
    {A : ΞR → ℝ} (hA0 : ∀ ξ, 0 ≤ A ξ) (hA2 : MemLp A 2 PR) {Bc : ℝ} (hBc : 0 ≤ Bc)
    (hgr : ∀ ξ a, |Φ ξ a| ≤ A ξ + Bc * ‖a‖ ^ 2)
    {U : (ι → ΞL) × (κ → ΞR) → ℝ}
    (hUi : Integrable U ((Measure.pi fun _ : ι => PL).prod (Measure.pi fun _ : κ => PR)))
    (hU0 : ∀ w, 0 ≤ U w) (G : Set ((ι → ΞL) × (κ → ΞR))) {ε : ℝ} (hε0 : 0 ≤ ε)
    (hε : ((Measure.pi fun _ : ι => PL).prod (Measure.pi fun _ : κ => PR)) Gᶜ ≤ ENNReal.ofReal ε)
    (hq : ∀ w ∈ G, |∫ g, pR⁻¹ * ∑ j, Φ (w.2 j) (rowL (Sum.inr j) ((F.m w).X (θs s₁ g))) ∂γ -
        ∫ g, pR⁻¹ * ∑ j, Φ (w.2 j) (rowL (Sum.inr j) ((F.m w).X (θs 0 g))) ∂γ| ≤ U w) :
    |∫ p, pR⁻¹ * ∑ j, Φ (p.1.2 j) (rowL (Sum.inr j) ((F.m p.1).X (θs s₁ p.2)))
        ∂(((Measure.pi fun _ : ι => PL).prod (Measure.pi fun _ : κ => PR)).prod γ) -
        ∫ x, PhiR F Φ x ∂PR| ≤
      ∫ w, U w ∂((Measure.pi fun _ : ι => PL).prod (Measure.pi fun _ : κ => PR)) + Q.s * ε +
        (2 * ∫ x, A x ^ 2 ∂PR + 2 * (Q.α * Bc) ^ 2 * MG F PL PR) / Q.s := by
  set μL := Measure.pi fun _ : ι => PL
  set μR := Measure.pi fun _ : κ => PR
  set μW := μL.prod μR
  have hs := Q.s_pos
  have hp := pR_pos Q
  have hpg : ∀ ξ, PolyGrowth (Φ ξ) := fun ξ => pg_of_quad (hA0 ξ) hBc (hgr ξ)
  set Bα := Q.α * Bc with hBα_def
  have hBα : 0 ≤ Bα := mul_nonneg Q.hα.le hBc
  set ζ : ℝ → ((ι → ΞL) × (κ → ΞR)) × (Fin (N + 1) → ℝ) → ℝ := fun s p =>
    pR⁻¹ * ∑ j, Φ (p.1.2 j) (rowL (Sum.inr j) ((F.m p.1).X (θs s p.2))) with hζ
  have hζc : ∀ s, Measurable (ζ s) := fun s => by
    have hX : Continuous fun p : ((ι → ΞL) × (κ → ΞR)) × (Fin (N + 1) → ℝ) => (F.m p.1).X (θs s p.2) :=
      F.continuous_X.comp (continuous_fst.prodMk ((continuous_thS (N := N) s).comp continuous_snd))
    exact measurable_const.mul (Finset.measurable_sum _ fun j _ =>
      hΦm.comp (((measurable_pi_apply j).comp (measurable_snd.comp measurable_fst)).prodMk
        ((rowL _).continuous.comp hX).measurable))
  set Ab : (ι → ΞL) × (κ → ΞR) → ℝ := fun w => pR⁻¹ * ∑ j, A (w.2 j)
  set A2 : (ι → ΞL) × (κ → ΞR) → ℝ := fun w => pR⁻¹ * ∑ j, A (w.2 j) ^ 2
  obtain ⟨hAbi, -⟩ := avgR_int (ι := ι) (κ := κ) PL PR (hA2.integrable one_le_two)
  obtain ⟨hA2i, hA2e⟩ := avgR_int (ι := ι) (κ := κ) PL PR hA2.integrable_sq
  obtain ⟨hGi, hGe⟩ := G4_int (ι := ι) (κ := κ) PL PR F hg4L hg4R
  have hzw := fun s (hs : s ∈ Set.Icc (0:ℝ) 1) w => zeta_wR F hΦc hBc hgr w hs
  have hs0 : (0:ℝ) ∈ Set.Icc (0:ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hζi : ∀ s ∈ Set.Icc (0:ℝ) 1, Integrable (ζ s) (μW.prod γ) := fun s hs' => by
    refine (integrable_prod_iff (hζc s).aestronglyMeasurable).2
      ⟨Filter.Eventually.of_forall fun w => (hzw s hs' w).1, ?_⟩
    refine Integrable.mono' (hAbi.add ((integrable_const 1).add hGi |>.const_mul Bα))
      (hζc s).aestronglyMeasurable.norm.integral_prod_right' (Filter.Eventually.of_forall fun w => ?_)
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    simp_rw [Real.norm_eq_abs]
    refine (hzw s hs' w).2.trans ?_
    have := sqrt_le_one_add (G4_nonneg F w)
    simp only [Ab, Pi.add_apply, Bα]
    nlinarith [mul_le_mul_of_nonneg_left this hBα]
  set E : ℝ → (ι → ΞL) × (κ → ΞR) → ℝ := fun s w => ∫ g, ζ s (w, g) ∂γ with hE
  have hEi : ∀ s ∈ Set.Icc (0:ℝ) 1, Integrable (E s) μW := fun s hs' => (hζi s hs').integral_prod_left
  have hEb : ∀ s ∈ Set.Icc (0:ℝ) 1, ∀ w, |E s w| ≤ Ab w + Bα * Real.sqrt (G4 F w) := fun s hs' w =>
    (abs_integral_le_integral_abs).trans (hzw s hs' w).2
  have hI1 : ∫ p, ζ s₁ p ∂(μW.prod γ) = ∫ w, E s₁ w ∂μW := integral_prod _ (hζi s₁ hs₁)
  have hΦi : Integrable (PhiR F Φ) PR :=
    (memLp_PhiR F PR hg4R hΦm hA2 hBc hgr).integrable one_le_two
  have hI0 : ∫ w, E 0 w ∂μW = ∫ x, PhiR F Φ x ∂PR := by
    rw [integral_congr_ae (Filter.Eventually.of_forall fun w => E0_eqR F hΦc hpg w)]
    exact (avgR_int (ι := ι) (κ := κ) PL PR hΦi).2
  set T := toMeasurable μW Gᶜ
  have hT : MeasurableSet T := measurableSet_toMeasurable _ _
  set H : (ι → ΞL) × (κ → ΞR) → ℝ := fun w => U w + Q.s * T.indicator (fun _ => (1:ℝ)) w +
    (8 * A2 w + 8 * Bα ^ 2 * G4 F w) / (4 * Q.s)
  have hpt : ∀ w, |E s₁ w - E 0 w| ≤ H w := by
    intro w
    have hind0 : 0 ≤ T.indicator (fun _ => (1:ℝ)) w := Set.indicator_nonneg (fun _ _ => zero_le_one) _
    have hA20 : 0 ≤ A2 w := by
      simp only [A2]; exact mul_nonneg (inv_nonneg.2 hp.le) (sum_nonneg fun _ _ => sq_nonneg _)
    have hG0 := G4_nonneg F w
    have hlast : 0 ≤ (8 * A2 w + 8 * Bα ^ 2 * G4 F w) / (4 * Q.s) := by positivity
    by_cases hw : w ∈ G
    · have := hq w hw
      simp only [H]
      have : 0 ≤ Q.s * T.indicator (fun _ => (1:ℝ)) w := mul_nonneg hs.le hind0
      linarith
    · have hwT : w ∈ T := subset_toMeasurable _ _ hw
      have hi : T.indicator (fun _ => (1:ℝ)) w = 1 := Set.indicator_of_mem hwT _
      set d := |E s₁ w - E 0 w|
      have hd0 : 0 ≤ d := abs_nonneg _
      have hd : d ≤ 2 * (Ab w + Bα * Real.sqrt (G4 F w)) := by
        have := abs_sub (E s₁ w) (E 0 w)
        linarith [hEb s₁ hs₁ w, hEb 0 hs0 w]
      have hAb : Ab w ^ 2 ≤ A2 w := avg_sq_le (fun j => A (w.2 j))
      have hAb0 : 0 ≤ Ab w := mul_nonneg (inv_nonneg.2 hp.le) (sum_nonneg fun j _ => hA0 _)
      have hsq : (Bα * Real.sqrt (G4 F w)) ^ 2 = Bα ^ 2 * G4 F w := by
        rw [mul_pow, Real.sq_sqrt hG0]
      have hd2 : d ^ 2 ≤ 8 * A2 w + 8 * Bα ^ 2 * G4 F w := by
        have h0 : 0 ≤ Bα * Real.sqrt (G4 F w) := mul_nonneg hBα (Real.sqrt_nonneg _)
        have : d ^ 2 ≤ (2 * (Ab w + Bα * Real.sqrt (G4 F w))) ^ 2 := pow_le_pow_left₀ hd0 hd 2
        nlinarith [sq_nonneg (Ab w - Bα * Real.sqrt (G4 F w))]
      have ham : d ≤ Q.s + d ^ 2 / (4 * Q.s) := by
        rw [← sub_nonneg]
        have e : Q.s + d ^ 2 / (4 * Q.s) - d = (d - 2 * Q.s) ^ 2 / (4 * Q.s) := by field_simp; ring
        rw [e]; positivity
      have : d ^ 2 / (4 * Q.s) ≤ (8 * A2 w + 8 * Bα ^ 2 * G4 F w) / (4 * Q.s) :=
        div_le_div_of_nonneg_right hd2 (by positivity)
      simp only [H, hi, mul_one]
      linarith [hU0 w]
  have hindi : Integrable (T.indicator fun _ => (1:ℝ)) μW := (integrable_const (1:ℝ)).indicator hT
  have j1 : Integrable (fun w => U w + Q.s * T.indicator (fun _ => (1:ℝ)) w) μW :=
    hUi.add (hindi.const_mul _)
  have j2 : Integrable (fun w => (8 * A2 w + 8 * Bα ^ 2 * G4 F w) / (4 * Q.s)) μW :=
    ((hA2i.const_mul 8).add (hGi.const_mul _)).div_const _
  have hHi : Integrable H μW := j1.add j2
  have hint : ∫ w, H w ∂μW = ∫ w, U w ∂μW + Q.s * μW.real T +
      (8 * ∫ x, A x ^ 2 ∂PR + 8 * Bα ^ 2 * MG F PL PR) / (4 * Q.s) := by
    simp only [H]
    have k1 : ∫ w, 8 * A2 w ∂μW = 8 * ∫ x, A x ^ 2 ∂PR := by
      rw [integral_const_mul]; simp only [A2]; rw [hA2e]
    have k2 : ∫ w, 8 * Bα ^ 2 * G4 F w ∂μW = 8 * Bα ^ 2 * MG F PL PR := by
      rw [integral_const_mul, hGe]
    rw [integral_add j1 j2, integral_add hUi (hindi.const_mul _), integral_const_mul (Q.s),
      integral_indicator_const _ hT, integral_div,
      integral_add (hA2i.const_mul 8) (hGi.const_mul _), k1, k2]
    simp
  have hbad : μW.real T ≤ ε := by
    rw [measureReal_def, measure_toMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal hε0 hε
  have hmain : |∫ w, E s₁ w ∂μW - ∫ w, E 0 w ∂μW| ≤ ∫ w, H w ∂μW := by
    rw [← integral_sub (hEi s₁ hs₁) (hEi 0 hs0)]
    exact (abs_integral_le_integral_abs).trans
      (integral_mono ((hEi s₁ hs₁).sub (hEi 0 hs0)).abs hHi hpt)
  rw [← hI0]
  change |∫ p, ζ s₁ p ∂(μW.prod γ) - _| ≤ _
  rw [hI1]
  refine hmain.trans ?_
  rw [hint]
  have := mul_le_mul_of_nonneg_left hbad hs.le
  have e : (8 * ∫ x, A x ^ 2 ∂PR + 8 * Bα ^ 2 * MG F PL PR) / (4 * Q.s) =
      (2 * ∫ x, A x ^ 2 ∂PR + 2 * (Q.α * Bc) ^ 2 * MG F PL PR) / Q.s := by simp only [Bα]; field_simp; ring
  linarith

/-- **`thm:obs-w2`(iii), first case with dependence on `ξ_i`, annealed, `L`-rows, for every
`s₁ ∈ [0, 1]`.** -/
theorem joint_fam_L_s {s₁ : ℝ} (hs₁ : s₁ ∈ Set.Icc (0:ℝ) 1)
    [Nonempty K] [Nonempty ι] [Nonempty κ] (F : IIDFam Q FL FR Λ N)
    (PL : Measure ΞL) (PR : Measure ΞR) [IsProbabilityMeasure PL] [IsProbabilityMeasure PR]
    (fp : PopFP F.C₀ Q FL FR PL PR)
    (hg4L : Integrable (fun ξ => ‖FL.g ξ 0‖ ^ 4) PL) (hg4R : Integrable (fun ς => ‖FR.g ς 0‖ ^ 4) PR)
    (G : ΞL → RowFn2 K) (hGm : ∀ a, Measurable fun ξ => (G ξ).φ a)
    {b : ΞL → ℝ} (hbc : Measurable b) (hb : ∀ ξ, (G ξ).g₁ ≤ b ξ) (hb4 : Integrable (fun ξ => b ξ ^ 4) PL)
    {g2 k1 k2 : ℝ} (hg20 : 0 ≤ g2) (hk10 : 0 ≤ k1) (hk20 : 0 ≤ k2)
    (hg2 : ∀ ξ, (G ξ).g₂ ≤ g2) (hk1 : ∀ ξ, (G ξ).k₁ ≤ k1) (hk2 : ∀ ξ, (G ξ).k₂ ≤ k2)
    (hΦ0 : MemLp (fun ξ => (G ξ).φ 0) 2 PL) :
    |∫ p, nR⁻¹ * ∑ i, (G (p.1.1 i)).φ (rowL (Sum.inl i) ((F.m p.1).X (θs s₁ p.2)))
        ∂(((Measure.pi fun _ : ι => PL).prod (Measure.pi fun _ : κ => PR)).prod γ) -
        ∫ x, PhiL F (fun ξ a => (G ξ).φ a) x ∂PL| ≤
      (EFam F.C₀ Q K (cG Q FL FR PL PR) (Real.exp (Kbc F.C₀ Q K (cG Q FL FR PL PR)) * (1 + Vβ F PL PR))
          (A := Real.sqrt 2 * (Real.sqrt (∫ x, b x ^ 2 ∂PL + 1) + g2)) (B := k1 + k2)
          (by positivity) (by positivity) +
        variance (fun x => ‖FL.g x 0‖ ^ 2) PL + Q.α * variance (fun x => ‖FR.g x 0‖ ^ 2) PR +
        variance (fun x => b x ^ 2) PL +
        2 * ∫ x, (|(G x).φ 0| + b x ^ 2 / 2) ^ 2 ∂PL + 2 * (1 / 2 + g2) ^ 2 * MG F PL PR) / Q.s := by
  set μW := (Measure.pi fun _ : ι => PL).prod (Measure.pi fun _ : κ => PR)
  set c₀ := cG Q FL FR PL PR
  have hc₀ : 0 ≤ c₀ := Real.sqrt_nonneg _
  have hs := Q.s_pos
  have hn := nR_pos Q
  set Kb := Kbc F.C₀ Q K c₀
  have heK := Real.exp_pos Kb
  set Sb := Real.sqrt (∫ x, b x ^ 2 ∂PL + 1)
  have hA' : 0 ≤ Real.sqrt 2 * (Sb + g2) := by positivity
  have hB' : 0 ≤ k1 + k2 := by positivity
  set E0 := EFam F.C₀ Q K c₀ 0 hA' hB'
  set sl := slopeF F.C₀ Q K c₀ hA' hB'
  have hsl := slopeF_nonneg F.C₀ Q hc₀ hA' hB'
  have hE0 : 0 ≤ E0 := by unfold E0 EFam; positivity
  set Φ : ΞL → EK → ℝ := fun ξ a => (G ξ).φ a
  set A : ΞL → ℝ := fun ξ => |(G ξ).φ 0| + b ξ ^ 2 / 2
  set Bc := 1 / 2 + g2
  have hA0 : ∀ ξ, 0 ≤ A ξ := fun ξ => by simp only [A]; positivity
  have hBc : 0 ≤ Bc := by simp only [Bc]; positivity
  have hgr : ∀ ξ a, |Φ ξ a| ≤ A ξ + Bc * ‖a‖ ^ 2 := fun ξ a => by
    have h := (G ξ).abs_le2 a
    have h1 := (G ξ).g₁_nonneg
    have hb' := hb ξ
    have : (G ξ).g₁ ^ 2 ≤ b ξ ^ 2 := pow_le_pow_left₀ h1 hb' 2
    have := mul_le_mul_of_nonneg_right (add_le_add_left (hg2 ξ) (1 / 2 : ℝ)) (sq_nonneg ‖a‖)
    simp only [Φ, A, Bc]; linarith
  have hY := memLp_sq_of_four PL hbc hb4
  have hA2 : MemLp A 2 PL := MemLp.ae_eq (Filter.Eventually.of_forall fun x => by
      show |(G x).φ 0| + 1 / 2 * b x ^ 2 = A x
      simp only [A]; ring) (hΦ0.abs.add (hY.const_mul (1 / 2)))
  set G2 : Set ((ι → ΞL) × (κ → ΞR)) :=
    {w | w ∈ Ggood Q FL FR PL PR ∧ ∑ i, b (w.1 i) ^ 2 / nR ≤ ∫ x, b x ^ 2 ∂PL + 1}
  have hVG : 0 ≤ VG (ι := ι) (κ := κ) FL FR PL PR := by
    unfold VG; exact add_nonneg (div_nonneg (variance_nonneg _ _) (Nat.cast_nonneg _))
      (div_nonneg (variance_nonneg _ _) (Nat.cast_nonneg _))
  have hε : μW G2ᶜ ≤ ENNReal.ofReal (VG (ι := ι) (κ := κ) FL FR PL PR +
      variance (fun x => b x ^ 2) PL / nR) := by
    refine (add_L_le _ _ (Ggood Q FL FR PL PR)
      (fun ξ => ∑ i, b (ξ i) ^ 2 / nR ≤ ∫ x, b x ^ 2 ∂PL + 1)).trans ?_
    rw [ENNReal.ofReal_add hVG (div_nonneg (variance_nonneg _ _) (Nat.cast_nonneg _))]
    exact add_le_add (Ggood_bad PL PR hg4L hg4R) (sq_bad (τ := ι) PL hY)
  set C1 := (E0 + sl * Real.exp Kb) / Q.s
  set C2 := sl * Real.exp Kb
  have hC1 : 0 ≤ C1 := by positivity
  have hC2 : 0 ≤ C2 := by positivity
  set U : (ι → ΞL) × (κ → ΞR) → ℝ := fun w => C1 + C2 * Sβ F PL PR w
  have hSi := Sβ_int F PL PR hg4L hg4R
  have hUi : Integrable U μW := (integrable_const _).add (hSi.const_mul _)
  have hU0 : ∀ w, 0 ≤ U w := fun w => by have := Sβ_nonneg F PL PR w; positivity
  have hcΦ : ∀ ξ, Continuous (Φ ξ) := fun ξ => continuous_iff_continuousAt.2 fun y => ((G ξ).hφ y).continuousAt
  have hmΦ : Measurable fun p : ΞL × EK => Φ p.1 p.2 := measurable_carath hcΦ hGm
  have hq : ∀ w ∈ G2,
      |∫ g, nR⁻¹ * ∑ i, Φ (w.1 i) (rowL (Sum.inl i) ((F.m w).X (θs s₁ g))) ∂γ -
        ∫ g, nR⁻¹ * ∑ i, Φ (w.1 i) (rowL (Sum.inl i) ((F.m w).X (θs 0 g))) ∂γ| ≤ U w := by
    rintro w ⟨hw, hbw⟩
    obtain ⟨hf0, hB⟩ := Ggood_hyps F PL PR hw
    have h1 : Real.sqrt 2 * Real.sqrt (∑ i, (G (w.1 i)).g₁ ^ 2 / nR) ≤ Real.sqrt 2 * (Sb + g2) := by
      refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
      have : ∑ i, (G (w.1 i)).g₁ ^ 2 / nR ≤ ∑ i, b (w.1 i) ^ 2 / nR := sum_le_sum fun i _ =>
        div_le_div_of_nonneg_right (pow_le_pow_left₀ (G _).g₁_nonneg (hb _) 2) hn.le
      have := Real.sqrt_le_sqrt (this.trans hbw)
      linarith
    have h2 : ∀ i, Real.sqrt 2 * (G (w.1 i)).g₂ ≤ Real.sqrt 2 * (Sb + g2) := fun i =>
      mul_le_mul_of_nonneg_left (by linarith [hg2 (w.1 i), Real.sqrt_nonneg (∫ x, b x ^ 2 ∂PL + 1)])
        (Real.sqrt_nonneg _)
    have h3 : ∀ i, (G (w.1 i)).k₁ ≤ (k1 + k2) * Q.s := fun i => by
      have := hk1 (w.1 i); nlinarith [Q.s_one]
    have h4 : ∀ i, (G (w.1 i)).k₂ ≤ k1 + k2 := fun i => by linarith [hk2 (w.1 i)]
    have h5 : ∑ i, (G (w.1 i)).k₁ / nR ≤ k1 + k2 := by
      calc ∑ i, (G (w.1 i)).k₁ / nR ≤ ∑ _i : ι, k1 / nR :=
            sum_le_sum fun i _ => div_le_div_of_nonneg_right (hk1 _) hn.le
        _ = k1 := by rw [sum_const, card_univ, nsmul_eq_mul, mul_div_cancel₀ _ hn.ne']
        _ ≤ _ := by linarith
    have h6 : Real.sqrt (∑ i, (G (w.1 i)).k₂ ^ 2 / nR) ≤ k1 + k2 := by
      have : ∑ i, (G (w.1 i)).k₂ ^ 2 / nR ≤ k2 ^ 2 := by
        calc ∑ i, (G (w.1 i)).k₂ ^ 2 / nR ≤ ∑ _i : ι, k2 ^ 2 / nR :=
              sum_le_sum fun i _ => div_le_div_of_nonneg_right
                (pow_le_pow_left₀ (G _).hk₂ (hk2 _) 2) hn.le
          _ = k2 ^ 2 := by rw [sum_const, card_univ, nsmul_eq_mul, mul_div_cancel₀ _ hn.ne']
      calc _ ≤ Real.sqrt (k2 ^ 2) := Real.sqrt_le_sqrt this
        _ = k2 := Real.sqrt_sq hk20
        _ ≤ _ := by linarith
    have hr := rate_fam_L_s hs₁ (F.H w) hc₀ hf0 hB (fun i => G (w.1 i)) hA' hB' h1 h2 h3 h4 h5 h6
    have hI1 := (zeta_w F hcΦ hBc hgr w hs₁).1
    set c := ∫ g, nR⁻¹ * ∑ i, Φ (w.1 i) (rowL (Sum.inl i) ((F.m w).X (θs 0 g))) ∂γ
    have hD : 0 ≤ Q.s * ‖βv (F.C w) 0‖ := by positivity
    have hEb : 0 ≤ (1 + Q.s * ‖βv (F.C w) 0‖) * Real.exp Kb := by positivity
    rw [EFam_eq F w, EFam_affine F.C₀ Q hc₀ _ _ hEb] at hr
    have hβ := beta0_Sβ F fp w
    have hh1 : |∫ g, nR⁻¹ * ∑ i, Φ (w.1 i) (rowL (Sum.inl i) ((F.m w).X (θs s₁ g))) ∂γ - c| ≤
        ∫ g, |nR⁻¹ * ∑ i, Φ (w.1 i) (rowL (Sum.inl i) ((F.m w).X (θs s₁ g))) - c| ∂γ := by
      have e : ∫ g, nR⁻¹ * ∑ i, Φ (w.1 i) (rowL (Sum.inl i) ((F.m w).X (θs s₁ g))) ∂γ - c =
          ∫ g, (nR⁻¹ * ∑ i, Φ (w.1 i) (rowL (Sum.inl i) ((F.m w).X (θs s₁ g))) - c) ∂γ := by
        rw [integral_sub hI1 (integrable_const c), integral_const]; simp
      rw [e]; exact abs_integral_le_integral_abs
    refine hh1.trans (hr.trans ?_)
    simp only [U, C1, C2]
    have hDle : Q.s * ‖βv (F.C w) 0‖ ≤ Q.s * Sβ F PL PR w := mul_le_mul_of_nonneg_left hβ hs.le
    have key : E0 + sl * ((1 + Q.s * ‖βv (F.C w) 0‖) * Real.exp Kb) ≤
        (E0 + sl * Real.exp Kb) + sl * Real.exp Kb * Q.s * Sβ F PL PR w := by
      nlinarith [mul_le_mul_of_nonneg_left hDle (mul_nonneg hsl heK.le)]
    have := div_le_div_of_nonneg_right key hs.le
    have e : ((E0 + sl * Real.exp Kb) + sl * Real.exp Kb * Q.s * Sβ F PL PR w) / Q.s =
        (E0 + sl * Real.exp Kb) / Q.s + sl * Real.exp Kb * Sβ F PL PR w := by field_simp
    linarith
  have main := joint_gen_L_s hs₁ F PL PR hg4L hg4R Φ hmΦ hcΦ hA0 hA2 hBc hgr hUi hU0 G2
    (add_nonneg hVG (div_nonneg (variance_nonneg _ _) (Nat.cast_nonneg _))) hε hq
  refine main.trans ?_
  have hSm := Sβ_mean F PL PR hg4L hg4R
  have hint : ∫ w, U w ∂μW = C1 + C2 * ∫ w, Sβ F PL PR w ∂μW := by
    simp only [U]
    rw [integral_add (integrable_const _) (hSi.const_mul _), integral_const, integral_const_mul]
    simp [μW]
  rw [hint]
  have hEP : EFam F.C₀ Q K c₀ (Real.exp Kb * (1 + Vβ F PL PR)) hA' hB' =
      E0 + sl * (Real.exp Kb * (1 + Vβ F PL PR)) :=
    EFam_affine F.C₀ Q hc₀ hA' hB' (by have := Vβ_nonneg F PL PR; positivity)
  rw [hEP]
  have hmono : C1 + C2 * ∫ w, Sβ F PL PR w ∂μW ≤ (E0 + sl * (Real.exp Kb * (1 + Vβ F PL PR))) / Q.s := by
    simp only [C1, C2]
    rw [div_add' _ _ _ hs.ne', div_le_div_iff_of_pos_right hs]
    nlinarith [mul_le_mul_of_nonneg_left hSm (mul_nonneg hsl heK.le)]
  have hlast : Q.s * (VG (ι := ι) (κ := κ) FL FR PL PR + variance (fun x => b x ^ 2) PL / nR) =
      (variance (fun x => ‖FL.g x 0‖ ^ 2) PL + Q.α * variance (fun x => ‖FR.g x 0‖ ^ 2) PR +
        variance (fun x => b x ^ 2) PL) / Q.s := by
    rw [← sVG Q]; unfold VG; ring
  rw [hlast]
  have e4 : (E0 + sl * (Real.exp Kb * (1 + Vβ F PL PR)) + variance (fun x => ‖FL.g x 0‖ ^ 2) PL +
      Q.α * variance (fun x => ‖FR.g x 0‖ ^ 2) PR + variance (fun x => b x ^ 2) PL +
      2 * ∫ x, (|(G x).φ 0| + b x ^ 2 / 2) ^ 2 ∂PL + 2 * (1 / 2 + g2) ^ 2 * MG F PL PR) / Q.s =
      (E0 + sl * (Real.exp Kb * (1 + Vβ F PL PR))) / Q.s +
      (variance (fun x => ‖FL.g x 0‖ ^ 2) PL + Q.α * variance (fun x => ‖FR.g x 0‖ ^ 2) PR +
        variance (fun x => b x ^ 2) PL) / Q.s +
      (2 * ∫ x, A x ^ 2 ∂PL + 2 * Bc ^ 2 * MG F PL PR) / Q.s := by simp only [A, Bc]; ring
  rw [e4]
  linarith

/-- **`thm:obs-w2`(iii), first case with dependence on `ς_j`, annealed, `R`-rows, for every
`s₁ ∈ [0, 1]`.** -/
theorem joint_fam_R_s {s₁ : ℝ} (hs₁ : s₁ ∈ Set.Icc (0:ℝ) 1)
    [Nonempty K] [Nonempty ι] [Nonempty κ] (F : IIDFam Q FL FR Λ N)
    (PL : Measure ΞL) (PR : Measure ΞR) [IsProbabilityMeasure PL] [IsProbabilityMeasure PR]
    (fp : PopFP F.C₀ Q FL FR PL PR)
    (hg4L : Integrable (fun ξ => ‖FL.g ξ 0‖ ^ 4) PL) (hg4R : Integrable (fun ς => ‖FR.g ς 0‖ ^ 4) PR)
    (G : ΞR → RowFn2 K) (hGm : ∀ a, Measurable fun ξ => (G ξ).φ a)
    {b : ΞR → ℝ} (hbc : Measurable b) (hb : ∀ ξ, (G ξ).g₁ ≤ b ξ) (hb4 : Integrable (fun ξ => b ξ ^ 4) PR)
    {g2 k1 k2 : ℝ} (hg20 : 0 ≤ g2) (hk10 : 0 ≤ k1) (hk20 : 0 ≤ k2)
    (hg2 : ∀ ξ, (G ξ).g₂ ≤ g2) (hk1 : ∀ ξ, (G ξ).k₁ ≤ k1) (hk2 : ∀ ξ, (G ξ).k₂ ≤ k2)
    (hΦ0 : MemLp (fun ξ => (G ξ).φ 0) 2 PR) :
    |∫ p, pR⁻¹ * ∑ j, (G (p.1.2 j)).φ (rowL (Sum.inr j) ((F.m p.1).X (θs s₁ p.2)))
        ∂(((Measure.pi fun _ : ι => PL).prod (Measure.pi fun _ : κ => PR)).prod γ) -
        ∫ x, PhiR F (fun ξ a => (G ξ).φ a) x ∂PR| ≤
      (EFam F.C₀ Q K (cG Q FL FR PL PR) (Real.exp (Kbc F.C₀ Q K (cG Q FL FR PL PR)) * (1 + Vβ F PL PR))
          (A := Real.sqrt 2 * (Real.sqrt Q.α * Real.sqrt (∫ x, b x ^ 2 ∂PR + 1) + Q.α * g2))
          (B := (1 + Q.α) * (k1 + k2)) (by have := Q.hα; positivity) (by have := Q.hα; positivity) +
        variance (fun x => ‖FL.g x 0‖ ^ 2) PL + Q.α * variance (fun x => ‖FR.g x 0‖ ^ 2) PR +
        Q.α * variance (fun x => b x ^ 2) PR +
        2 * ∫ x, (|(G x).φ 0| + b x ^ 2 / 2) ^ 2 ∂PR + 2 * (Q.α * (1 / 2 + g2)) ^ 2 * MG F PL PR) / Q.s := by
  set μW := (Measure.pi fun _ : ι => PL).prod (Measure.pi fun _ : κ => PR)
  set c₀ := cG Q FL FR PL PR
  have hc₀ : 0 ≤ c₀ := Real.sqrt_nonneg _
  have hs := Q.s_pos
  have hn := pR_pos Q
  have hα := Q.hα
  set Kb := Kbc F.C₀ Q K c₀
  have heK := Real.exp_pos Kb
  set Sb := Real.sqrt (∫ x, b x ^ 2 ∂PR + 1)
  have hA' : 0 ≤ Real.sqrt 2 * (Real.sqrt Q.α * Sb + Q.α * g2) := by positivity
  have hB' : 0 ≤ (1 + Q.α) * (k1 + k2) := by positivity
  set E0 := EFam F.C₀ Q K c₀ 0 hA' hB'
  set sl := slopeF F.C₀ Q K c₀ hA' hB'
  have hsl := slopeF_nonneg F.C₀ Q hc₀ hA' hB'
  have hE0 : 0 ≤ E0 := by unfold E0 EFam; positivity
  set Φ : ΞR → EK → ℝ := fun ξ a => (G ξ).φ a
  set A : ΞR → ℝ := fun ξ => |(G ξ).φ 0| + b ξ ^ 2 / 2
  set Bc := 1 / 2 + g2
  have hA0 : ∀ ξ, 0 ≤ A ξ := fun ξ => by simp only [A]; positivity
  have hBc : 0 ≤ Bc := by simp only [Bc]; positivity
  have hgr : ∀ ξ a, |Φ ξ a| ≤ A ξ + Bc * ‖a‖ ^ 2 := fun ξ a => by
    have h := (G ξ).abs_le2 a
    have h1 := (G ξ).g₁_nonneg
    have hb' := hb ξ
    have : (G ξ).g₁ ^ 2 ≤ b ξ ^ 2 := pow_le_pow_left₀ h1 hb' 2
    have := mul_le_mul_of_nonneg_right (add_le_add_left (hg2 ξ) (1 / 2 : ℝ)) (sq_nonneg ‖a‖)
    simp only [Φ, A, Bc]; linarith
  have hY := memLp_sq_of_four PR hbc hb4
  have hA2 : MemLp A 2 PR := MemLp.ae_eq (Filter.Eventually.of_forall fun x => by
      show |(G x).φ 0| + 1 / 2 * b x ^ 2 = A x
      simp only [A]; ring) (hΦ0.abs.add (hY.const_mul (1 / 2)))
  set G2 : Set ((ι → ΞL) × (κ → ΞR)) :=
    {w | w ∈ Ggood Q FL FR PL PR ∧ ∑ j, b (w.2 j) ^ 2 / pR ≤ ∫ x, b x ^ 2 ∂PR + 1}
  have hVG : 0 ≤ VG (ι := ι) (κ := κ) FL FR PL PR := by
    unfold VG; exact add_nonneg (div_nonneg (variance_nonneg _ _) (Nat.cast_nonneg _))
      (div_nonneg (variance_nonneg _ _) (Nat.cast_nonneg _))
  have hε : μW G2ᶜ ≤ ENNReal.ofReal (VG (ι := ι) (κ := κ) FL FR PL PR +
      variance (fun x => b x ^ 2) PR / pR) := by
    refine (add_R_le _ _ (Ggood Q FL FR PL PR)
      (fun ς => ∑ j, b (ς j) ^ 2 / pR ≤ ∫ x, b x ^ 2 ∂PR + 1)).trans ?_
    rw [ENNReal.ofReal_add hVG (div_nonneg (variance_nonneg _ _) (Nat.cast_nonneg _))]
    exact add_le_add (Ggood_bad PL PR hg4L hg4R) (sq_bad (τ := κ) PR hY)
  set C1 := (E0 + sl * Real.exp Kb) / Q.s
  set C2 := sl * Real.exp Kb
  have hC1 : 0 ≤ C1 := by positivity
  have hC2 : 0 ≤ C2 := by positivity
  set U : (ι → ΞL) × (κ → ΞR) → ℝ := fun w => C1 + C2 * Sβ F PL PR w
  have hSi := Sβ_int F PL PR hg4L hg4R
  have hUi : Integrable U μW := (integrable_const _).add (hSi.const_mul _)
  have hU0 : ∀ w, 0 ≤ U w := fun w => by have := Sβ_nonneg F PL PR w; positivity
  have hcΦ : ∀ ξ, Continuous (Φ ξ) := fun ξ => continuous_iff_continuousAt.2 fun y => ((G ξ).hφ y).continuousAt
  have hmΦ : Measurable fun p : ΞR × EK => Φ p.1 p.2 := measurable_carath hcΦ hGm
  have hsα : Real.sqrt Q.α ≤ 1 + Q.α := sqrt_le_one_add hα.le
  have hsa : 0 ≤ Real.sqrt Q.α := Real.sqrt_nonneg _
  have hq : ∀ w ∈ G2,
      |∫ g, pR⁻¹ * ∑ j, Φ (w.2 j) (rowL (Sum.inr j) ((F.m w).X (θs s₁ g))) ∂γ -
        ∫ g, pR⁻¹ * ∑ j, Φ (w.2 j) (rowL (Sum.inr j) ((F.m w).X (θs 0 g))) ∂γ| ≤ U w := by
    rintro w ⟨hw, hbw⟩
    obtain ⟨hf0, hB⟩ := Ggood_hyps F PL PR hw
    have h1 : Real.sqrt 2 * Real.sqrt Q.α * Real.sqrt (∑ j, (G (w.2 j)).g₁ ^ 2 / pR) ≤
        Real.sqrt 2 * (Real.sqrt Q.α * Sb + Q.α * g2) := by
      have : ∑ j, (G (w.2 j)).g₁ ^ 2 / pR ≤ ∑ j, b (w.2 j) ^ 2 / pR := sum_le_sum fun j _ =>
        div_le_div_of_nonneg_right (pow_le_pow_left₀ (G _).g₁_nonneg (hb _) 2) hn.le
      have h := Real.sqrt_le_sqrt (this.trans hbw)
      have := mul_le_mul_of_nonneg_left h hsa
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
      nlinarith [mul_nonneg hα.le hg20]
    have h2 : ∀ j, Real.sqrt 2 * (Q.α * (G (w.2 j)).g₂) ≤ Real.sqrt 2 * (Real.sqrt Q.α * Sb + Q.α * g2) :=
      fun j => mul_le_mul_of_nonneg_left (by
        nlinarith [mul_le_mul_of_nonneg_left (hg2 (w.2 j)) hα.le, mul_nonneg hsa
          (Real.sqrt_nonneg (∫ x, b x ^ 2 ∂PR + 1))]) (Real.sqrt_nonneg _)
    have hk12 : 0 ≤ k1 + k2 := by positivity
    have h3 : ∀ j, Q.α * (G (w.2 j)).k₁ ≤ (1 + Q.α) * (k1 + k2) * Q.s := fun j => by
      have h := mul_le_mul_of_nonneg_left (hk1 (w.2 j)) hα.le
      have : (1 + Q.α) * (k1 + k2) ≤ (1 + Q.α) * (k1 + k2) * Q.s :=
        le_mul_of_one_le_right (by positivity) Q.s_one
      nlinarith
    have h4 : ∀ j, Q.α * (G (w.2 j)).k₂ ≤ (1 + Q.α) * (k1 + k2) := fun j => by
      have := mul_le_mul_of_nonneg_left (hk2 (w.2 j)) hα.le
      nlinarith
    have h5 : ∑ j, (G (w.2 j)).k₁ / pR ≤ (1 + Q.α) * (k1 + k2) := by
      calc ∑ j, (G (w.2 j)).k₁ / pR ≤ ∑ _j : κ, k1 / pR :=
            sum_le_sum fun j _ => div_le_div_of_nonneg_right (hk1 _) hn.le
        _ = k1 := by rw [sum_const, card_univ, nsmul_eq_mul, mul_div_cancel₀ _ hn.ne']
        _ ≤ _ := by nlinarith
    have h6 : Real.sqrt Q.α * Real.sqrt (∑ j, (G (w.2 j)).k₂ ^ 2 / pR) ≤ (1 + Q.α) * (k1 + k2) := by
      have : ∑ j, (G (w.2 j)).k₂ ^ 2 / pR ≤ k2 ^ 2 := by
        calc ∑ j, (G (w.2 j)).k₂ ^ 2 / pR ≤ ∑ _j : κ, k2 ^ 2 / pR :=
              sum_le_sum fun j _ => div_le_div_of_nonneg_right
                (pow_le_pow_left₀ (G _).hk₂ (hk2 _) 2) hn.le
          _ = k2 ^ 2 := by rw [sum_const, card_univ, nsmul_eq_mul, mul_div_cancel₀ _ hn.ne']
      have h : Real.sqrt (∑ j, (G (w.2 j)).k₂ ^ 2 / pR) ≤ k2 :=
        (Real.sqrt_le_sqrt this).trans (Real.sqrt_sq hk20).le
      calc _ ≤ Real.sqrt Q.α * k2 := mul_le_mul_of_nonneg_left h hsa
        _ ≤ (1 + Q.α) * k2 := mul_le_mul_of_nonneg_right hsα hk20
        _ ≤ _ := by nlinarith
    have hr := rate_fam_R_s hs₁ (F.H w) hc₀ hf0 hB (fun j => G (w.2 j)) hA' hB' h1 h2 h3 h4 h5 h6
    have hI1 := (zeta_wR F hcΦ hBc hgr w hs₁).1
    set c := ∫ g, pR⁻¹ * ∑ j, Φ (w.2 j) (rowL (Sum.inr j) ((F.m w).X (θs 0 g))) ∂γ
    have hD : 0 ≤ Q.s * ‖βv (F.C w) 0‖ := by positivity
    have hEb : 0 ≤ (1 + Q.s * ‖βv (F.C w) 0‖) * Real.exp Kb := by positivity
    rw [EFam_eq F w, EFam_affine F.C₀ Q hc₀ _ _ hEb] at hr
    have hβ := beta0_Sβ F fp w
    have hh1 : |∫ g, pR⁻¹ * ∑ j, Φ (w.2 j) (rowL (Sum.inr j) ((F.m w).X (θs s₁ g))) ∂γ - c| ≤
        ∫ g, |pR⁻¹ * ∑ j, Φ (w.2 j) (rowL (Sum.inr j) ((F.m w).X (θs s₁ g))) - c| ∂γ := by
      have e : ∫ g, pR⁻¹ * ∑ j, Φ (w.2 j) (rowL (Sum.inr j) ((F.m w).X (θs s₁ g))) ∂γ - c =
          ∫ g, (pR⁻¹ * ∑ j, Φ (w.2 j) (rowL (Sum.inr j) ((F.m w).X (θs s₁ g))) - c) ∂γ := by
        rw [integral_sub hI1 (integrable_const c), integral_const]; simp
      rw [e]; exact abs_integral_le_integral_abs
    refine hh1.trans (hr.trans ?_)
    simp only [U, C1, C2]
    have hDle : Q.s * ‖βv (F.C w) 0‖ ≤ Q.s * Sβ F PL PR w := mul_le_mul_of_nonneg_left hβ hs.le
    have key : E0 + sl * ((1 + Q.s * ‖βv (F.C w) 0‖) * Real.exp Kb) ≤
        (E0 + sl * Real.exp Kb) + sl * Real.exp Kb * Q.s * Sβ F PL PR w := by
      nlinarith [mul_le_mul_of_nonneg_left hDle (mul_nonneg hsl heK.le)]
    have := div_le_div_of_nonneg_right key hs.le
    have e : ((E0 + sl * Real.exp Kb) + sl * Real.exp Kb * Q.s * Sβ F PL PR w) / Q.s =
        (E0 + sl * Real.exp Kb) / Q.s + sl * Real.exp Kb * Sβ F PL PR w := by field_simp
    linarith
  have main := joint_gen_R_s hs₁ F PL PR hg4L hg4R Φ hmΦ hcΦ hA0 hA2 hBc hgr hUi hU0 G2
    (add_nonneg hVG (div_nonneg (variance_nonneg _ _) (Nat.cast_nonneg _))) hε hq
  refine main.trans ?_
  have hSm := Sβ_mean F PL PR hg4L hg4R
  have hint : ∫ w, U w ∂μW = C1 + C2 * ∫ w, Sβ F PL PR w ∂μW := by
    simp only [U]
    rw [integral_add (integrable_const _) (hSi.const_mul _), integral_const, integral_const_mul]
    simp [μW]
  rw [hint]
  have hEP : EFam F.C₀ Q K c₀ (Real.exp Kb * (1 + Vβ F PL PR)) hA' hB' =
      E0 + sl * (Real.exp Kb * (1 + Vβ F PL PR)) :=
    EFam_affine F.C₀ Q hc₀ hA' hB' (by have := Vβ_nonneg F PL PR; positivity)
  rw [hEP]
  have hmono : C1 + C2 * ∫ w, Sβ F PL PR w ∂μW ≤ (E0 + sl * (Real.exp Kb * (1 + Vβ F PL PR))) / Q.s := by
    simp only [C1, C2]
    rw [div_add' _ _ _ hs.ne', div_le_div_iff_of_pos_right hs]
    nlinarith [mul_le_mul_of_nonneg_left hSm (mul_nonneg hsl heK.le)]
  have hlast : Q.s * (VG (ι := ι) (κ := κ) FL FR PL PR + variance (fun x => b x ^ 2) PR / pR) =
      (variance (fun x => ‖FL.g x 0‖ ^ 2) PL + Q.α * variance (fun x => ‖FR.g x 0‖ ^ 2) PR +
        Q.α * variance (fun x => b x ^ 2) PR) / Q.s := by
    rw [← sVGR Q]; unfold VG; ring
  rw [hlast]
  have e4 : (E0 + sl * (Real.exp Kb * (1 + Vβ F PL PR)) + variance (fun x => ‖FL.g x 0‖ ^ 2) PL +
      Q.α * variance (fun x => ‖FR.g x 0‖ ^ 2) PR + Q.α * variance (fun x => b x ^ 2) PR +
      2 * ∫ x, (|(G x).φ 0| + b x ^ 2 / 2) ^ 2 ∂PR + 2 * (Q.α * (1 / 2 + g2)) ^ 2 * MG F PL PR) / Q.s =
      (E0 + sl * (Real.exp Kb * (1 + Vβ F PL PR))) / Q.s +
      (variance (fun x => ‖FL.g x 0‖ ^ 2) PL + Q.α * variance (fun x => ‖FR.g x 0‖ ^ 2) PR +
        Q.α * variance (fun x => b x ^ 2) PR) / Q.s +
      (2 * ∫ x, A x ^ 2 ∂PR + 2 * (Q.α * Bc) ^ 2 * MG F PL PR) / Q.s := by simp only [A, Bc]; ring
  rw [e4]
  linarith

/-- **`thm:obs-w2`(iii), pseudo-Lipschitz case, annealed, `L`-rows, for every `s₁ ∈ [0, 1]`.** -/
theorem joint_plip_L_s {s₁ : ℝ} (hs₁ : s₁ ∈ Set.Icc (0:ℝ) 1)
    [Nonempty K] [Nonempty ι] [Nonempty κ] (F : IIDFam Q FL FR Λ N)
    (PL : Measure ΞL) (PR : Measure ΞR) [IsProbabilityMeasure PL] [IsProbabilityMeasure PR]
    (fp : PopFP F.C₀ Q FL FR PL PR)
    (hg4L : Integrable (fun ξ => ‖FL.g ξ 0‖ ^ 4) PL) (hg4R : Integrable (fun ς => ‖FR.g ς 0‖ ^ 4) PR)
    (Φ : ΞL → EK → ℝ) (hΦm' : ∀ a, Measurable fun ξ => Φ ξ a)
    {β : ΞL → ℝ} (hβm : Measurable β) (hβ0 : ∀ ξ, 0 ≤ β ξ) (hβ4 : Integrable (fun ξ => (β ξ + 3) ^ 4) PL)
    {L : ℝ} (hL0 : 0 ≤ L) (hPL : ∀ ξ, IsPLip (Φ ξ) L (β ξ)) (hΦ0 : MemLp (fun ξ => Φ ξ 0) 2 PL) :
    |∫ p, nR⁻¹ * ∑ i, Φ (p.1.1 i) (rowL (Sum.inl i) ((F.m p.1).X (θs s₁ p.2)))
        ∂(((Measure.pi fun _ : ι => PL).prod (Measure.pi fun _ : κ => PR)).prod γ) -
        ∫ x, PhiL F Φ x ∂PL| ≤
      (2 * (L * (Real.sqrt (∫ x, (β x + 3) ^ 2 ∂PL + 1) + 2) * M4c F.C₀ (cG Q FL FR PL PR)) +
        EPLS F.C₀ Q K (cG Q FL FR PL PR) (Real.exp (Kbc F.C₀ Q K (cG Q FL FR PL PR)) * (1 + Vβ F PL PR))
          (Real.sqrt_nonneg (∫ x, (β x + 3) ^ 2 ∂PL + 1)) hL0) / Real.sqrt Q.s +
      (variance (fun x => ‖FL.g x 0‖ ^ 2) PL + Q.α * variance (fun x => ‖FR.g x 0‖ ^ 2) PR +
        variance (fun x => (β x + 3) ^ 2) PL +
        2 * ∫ x, (|Φ x 0| + L / 2 * β x ^ 2) ^ 2 ∂PL + 2 * (3 * L / 2) ^ 2 * MG F PL PR) / Q.s := by
  have hΦc : ∀ ξ, Continuous (Φ ξ) := fun ξ => (hPL ξ).cont hL0 (hβ0 ξ)
  have hΦm : Measurable fun p : ΞL × EK => Φ p.1 p.2 := measurable_carath hΦc hΦm'
  set μW := (Measure.pi fun _ : ι => PL).prod (Measure.pi fun _ : κ => PR)
  set c₀ := cG Q FL FR PL PR
  have hc₀ : 0 ≤ c₀ := Real.sqrt_nonneg _
  have hs := Q.s_pos
  set Kb := Kbc F.C₀ Q K c₀
  have heK := Real.exp_pos Kb
  set Sb := Real.sqrt (∫ x, (β x + 3) ^ 2 ∂PL + 1)
  have hS0 : 0 ≤ Sb := Real.sqrt_nonneg _
  have hq0 : 0 < Real.sqrt Q.s := Real.sqrt_pos.2 hs
  have hq1 : 1 ≤ Real.sqrt Q.s := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt Q.s_one
  set δ := (Real.sqrt Q.s)⁻¹
  have hδ : 0 < δ := inv_pos.2 hq0
  have hδ1 : δ ≤ 1 := inv_le_one_of_one_le₀ hq1
  have hcK := cK_nonneg (K := K)
  have hA' : 0 ≤ Real.sqrt 2 * L * (Sb + 2) := by positivity
  have hB' : 0 ≤ cK K * L * (Sb + 2) := by positivity
  set E0 := EFam F.C₀ Q K c₀ 0 hA' hB'
  set sl := slopeF F.C₀ Q K c₀ hA' hB'
  have hsl := slopeF_nonneg F.C₀ Q hc₀ hA' hB'
  have hE0 : 0 ≤ E0 := by unfold E0 EFam; positivity
  have hM4 := M4c_nonneg F.C₀ hc₀
  set A : ΞL → ℝ := fun ξ => |Φ ξ 0| + L / 2 * β ξ ^ 2
  set Bc := 3 * L / 2
  have hA0 : ∀ ξ, 0 ≤ A ξ := fun ξ => by simp only [A]; positivity
  have hBc : 0 ≤ Bc := by simp only [Bc]; positivity
  have hgr : ∀ ξ a, |Φ ξ a| ≤ A ξ + Bc * ‖a‖ ^ 2 := fun ξ a => by
    have h := hPL ξ a 0
    simp only [norm_zero, add_zero, sub_zero] at h
    have := abs_sub_abs_le_abs_sub (Φ ξ a) (Φ ξ 0)
    have hb := hβ0 ξ
    have hna := norm_nonneg a
    simp only [A, Bc]
    nlinarith [sq_nonneg (β ξ - ‖a‖), mul_nonneg hL0 (sq_nonneg (β ξ - ‖a‖))]
  have hβ2 : MemLp (fun ξ => β ξ ^ 2) 2 PL := by
    refine (memLp_two_iff_integrable_sq (hβm.pow_const 2).aestronglyMeasurable).2 ?_
    refine Integrable.mono' hβ4 ((hβm.pow_const 2).pow_const 2).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ξ => ?_)
    have := hβ0 ξ
    show ‖(β ξ ^ 2) ^ 2‖ ≤ (β ξ + 3) ^ 4
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), ← pow_mul]
    exact pow_le_pow_left₀ this (by linarith) 4
  have hA2 : MemLp A 2 PL := hΦ0.abs.add (hβ2.const_mul (L / 2))
  have hY : MemLp (fun x => (β x + 3) ^ 2) 2 PL := by
    refine (memLp_two_iff_integrable_sq ((hβm.add_const 3).pow_const 2).aestronglyMeasurable).2 ?_
    refine hβ4.congr (Filter.Eventually.of_forall fun x => ?_)
    show (β x + 3) ^ 4 = ((β x + 3) ^ 2) ^ 2; ring
  set G2 : Set ((ι → ΞL) × (κ → ΞR)) :=
    {w | w ∈ Ggood Q FL FR PL PR ∧ Bβ (fun i => β (w.1 i)) ≤ Sb}
  have hε : μW G2ᶜ ≤ ENNReal.ofReal (VG (ι := ι) (κ := κ) FL FR PL PR +
      variance (fun x => (β x + 3) ^ 2) PL / nR) := by
    refine (add_L_le _ _ (Ggood Q FL FR PL PR) (fun ξ => Bβ (fun i => β (ξ i)) ≤ Sb)).trans ?_
    have hVG : 0 ≤ VG (ι := ι) (κ := κ) FL FR PL PR := by
      unfold VG; exact add_nonneg (div_nonneg (variance_nonneg _ _) (Nat.cast_nonneg _))
        (div_nonneg (variance_nonneg _ _) (Nat.cast_nonneg _))
    rw [ENNReal.ofReal_add hVG (div_nonneg (variance_nonneg _ _) (Nat.cast_nonneg _))]
    exact add_le_add (Ggood_bad PL PR hg4L hg4R) (Bβ_bad PL hY)
  have hδs0 : 0 < δ * Q.s := by positivity
  set C1 := 2 * (L * δ * (Sb + 2) * M4c F.C₀ c₀) + (E0 + sl * Real.exp Kb) / (δ * Q.s)
  set C2 := sl * Real.exp Kb * Q.s / (δ * Q.s)
  have hC1 : 0 ≤ C1 := by positivity
  have hC2 : 0 ≤ C2 := by positivity
  set U : (ι → ΞL) × (κ → ΞR) → ℝ := fun w => C1 + C2 * Sβ F PL PR w
  have hSi := Sβ_int F PL PR hg4L hg4R
  have hUi : Integrable U μW := (integrable_const _).add (hSi.const_mul _)
  have hU0 : ∀ w, 0 ≤ U w := fun w => by have := Sβ_nonneg F PL PR w; positivity
  have hq : ∀ w ∈ G2,
      |∫ g, nR⁻¹ * ∑ i, Φ (w.1 i) (rowL (Sum.inl i) ((F.m w).X (θs s₁ g))) ∂γ -
        ∫ g, nR⁻¹ * ∑ i, Φ (w.1 i) (rowL (Sum.inl i) ((F.m w).X (θs 0 g))) ∂γ| ≤ U w := by
    rintro w ⟨hw, hbw⟩
    obtain ⟨hf0, hB⟩ := Ggood_hyps F PL PR hw
    have hr := rate_plip_LS_s hs₁ (F.H w) hc₀ hf0 hB hL0 (φ := fun i => Φ (w.1 i)) (β := fun i => β (w.1 i))
      (fun i => hβ0 _) (fun i => hPL _) hS0 hbw hδ hδ1
    have hI1 := (zeta_w F hΦc hBc hgr w hs₁).1
    set c := ∫ g, nR⁻¹ * ∑ i, Φ (w.1 i) (rowL (Sum.inl i) ((F.m w).X (θs 0 g))) ∂γ
    have hD : 0 ≤ Q.s * ‖βv (F.C w) 0‖ := by positivity
    have hEb : 0 ≤ (1 + Q.s * ‖βv (F.C w) 0‖) * Real.exp Kb := by positivity
    unfold EPLS at hr
    rw [F.M4c_eq w, EFam_eq F w, EFam_affine F.C₀ Q hc₀ _ _ hEb] at hr
    have hβ := beta0_Sβ F fp w
    have h1 : |∫ g, nR⁻¹ * ∑ i, Φ (w.1 i) (rowL (Sum.inl i) ((F.m w).X (θs s₁ g))) ∂γ - c| ≤
        ∫ g, |nR⁻¹ * ∑ i, Φ (w.1 i) (rowL (Sum.inl i) ((F.m w).X (θs s₁ g))) - c| ∂γ := by
      have e : ∫ g, nR⁻¹ * ∑ i, Φ (w.1 i) (rowL (Sum.inl i) ((F.m w).X (θs s₁ g))) ∂γ - c =
          ∫ g, (nR⁻¹ * ∑ i, Φ (w.1 i) (rowL (Sum.inl i) ((F.m w).X (θs s₁ g))) - c) ∂γ := by
        rw [integral_sub hI1 (integrable_const c), integral_const]; simp
      rw [e]; exact abs_integral_le_integral_abs
    refine h1.trans (hr.trans ?_)
    simp only [U, C1, C2]
    have hDle : Q.s * ‖βv (F.C w) 0‖ ≤ Q.s * Sβ F PL PR w := mul_le_mul_of_nonneg_left hβ hs.le
    have key : E0 + sl * ((1 + Q.s * ‖βv (F.C w) 0‖) * Real.exp Kb) ≤
        (E0 + sl * Real.exp Kb) + sl * Real.exp Kb * Q.s * Sβ F PL PR w := by
      nlinarith [mul_le_mul_of_nonneg_left hDle (mul_nonneg hsl heK.le)]
    have := div_le_div_of_nonneg_right key hδs0.le
    have e : ((E0 + sl * Real.exp Kb) + sl * Real.exp Kb * Q.s * Sβ F PL PR w) / (δ * Q.s) =
        (E0 + sl * Real.exp Kb) / (δ * Q.s) + sl * Real.exp Kb * Q.s / (δ * Q.s) * Sβ F PL PR w := by ring
    linarith
  have main := joint_gen_L_s hs₁ F PL PR hg4L hg4R Φ hΦm hΦc hA0 hA2 hBc hgr hUi hU0 G2
    (add_nonneg (add_nonneg (div_nonneg (variance_nonneg _ _) (Nat.cast_nonneg _))
      (div_nonneg (variance_nonneg _ _) (Nat.cast_nonneg _)))
      (div_nonneg (variance_nonneg _ _) (Nat.cast_nonneg _))) hε hq
  refine main.trans ?_
  have hSm := Sβ_mean F PL PR hg4L hg4R
  have hint : ∫ w, U w ∂μW = C1 + C2 * ∫ w, Sβ F PL PR w ∂μW := by
    simp only [U]
    rw [integral_add (integrable_const _) (hSi.const_mul _), integral_const, integral_const_mul]
    simp [μW]
  rw [hint]
  have hEP : EPLS F.C₀ Q K c₀ (Real.exp Kb * (1 + Vβ F PL PR)) hS0 hL0 =
      E0 + sl * (Real.exp Kb * (1 + Vβ F PL PR)) := by
    unfold EPLS
    exact EFam_affine F.C₀ Q hc₀ hA' hB' (by have := Vβ_nonneg F PL PR; positivity)
  rw [hEP]
  have hδs : δ * Q.s = Real.sqrt Q.s := by
    simp only [δ]; nth_rewrite 2 [← Real.mul_self_sqrt hs.le]; field_simp
  have hmono : (E0 + sl * Real.exp Kb) / (δ * Q.s) + C2 * ∫ w, Sβ F PL PR w ∂μW ≤
      (E0 + sl * (Real.exp Kb * (1 + Vβ F PL PR))) / Real.sqrt Q.s := by
    simp only [C2]
    rw [hδs]
    have e : (E0 + sl * Real.exp Kb) / Real.sqrt Q.s + sl * Real.exp Kb * Q.s / Real.sqrt Q.s *
        ∫ w, Sβ F PL PR w ∂μW = (E0 + sl * Real.exp Kb + sl * Real.exp Kb * (Q.s * ∫ w, Sβ F PL PR w ∂μW)) /
          Real.sqrt Q.s := by ring
    rw [e]
    refine div_le_div_of_nonneg_right ?_ hq0.le
    nlinarith [mul_le_mul_of_nonneg_left hSm (mul_nonneg hsl heK.le)]
  have hfirst : 2 * (L * δ * (Sb + 2) * M4c F.C₀ c₀) = 2 * (L * (Sb + 2) * M4c F.C₀ c₀) / Real.sqrt Q.s := by
    simp only [δ]; field_simp
  rw [sVG Q]
  have hC1 : C1 = 2 * (L * (Sb + 2) * M4c F.C₀ c₀) / Real.sqrt Q.s + (E0 + sl * Real.exp Kb) / (δ * Q.s) := by
    simp only [C1]; rw [hfirst]
  have e3 : (2 * (L * (Sb + 2) * M4c F.C₀ c₀) + (E0 + sl * (Real.exp Kb * (1 + Vβ F PL PR)))) /
      Real.sqrt Q.s = 2 * (L * (Sb + 2) * M4c F.C₀ c₀) / Real.sqrt Q.s +
        (E0 + sl * (Real.exp Kb * (1 + Vβ F PL PR))) / Real.sqrt Q.s := by ring
  have e4 : (variance (fun x => ‖FL.g x 0‖ ^ 2) PL + Q.α * variance (fun x => ‖FR.g x 0‖ ^ 2) PR +
      variance (fun x => (β x + 3) ^ 2) PL + 2 * ∫ x, (|Φ x 0| + L / 2 * β x ^ 2) ^ 2 ∂PL +
      2 * Bc ^ 2 * MG F PL PR) / Q.s =
      (variance (fun x => ‖FL.g x 0‖ ^ 2) PL + Q.α * variance (fun x => ‖FR.g x 0‖ ^ 2) PR +
        variance (fun x => (β x + 3) ^ 2) PL) / Q.s +
      (2 * ∫ x, A x ^ 2 ∂PL + 2 * Bc ^ 2 * MG F PL PR) / Q.s := by simp only [A]; ring
  linarith

/-- **`thm:obs-w2`(iii), pseudo-Lipschitz case, annealed, `R`-rows, for every `s₁ ∈ [0, 1]`.** -/
theorem joint_plip_R_s {s₁ : ℝ} (hs₁ : s₁ ∈ Set.Icc (0:ℝ) 1)
    [Nonempty K] [Nonempty ι] [Nonempty κ] (F : IIDFam Q FL FR Λ N)
    (PL : Measure ΞL) (PR : Measure ΞR) [IsProbabilityMeasure PL] [IsProbabilityMeasure PR]
    (fp : PopFP F.C₀ Q FL FR PL PR)
    (hg4L : Integrable (fun ξ => ‖FL.g ξ 0‖ ^ 4) PL) (hg4R : Integrable (fun ς => ‖FR.g ς 0‖ ^ 4) PR)
    (Φ : ΞR → EK → ℝ) (hΦm' : ∀ a, Measurable fun ξ => Φ ξ a)
    {β : ΞR → ℝ} (hβm : Measurable β) (hβ0 : ∀ ξ, 0 ≤ β ξ) (hβ4 : Integrable (fun ξ => (β ξ + 3) ^ 4) PR)
    {L : ℝ} (hL0 : 0 ≤ L) (hPL : ∀ ξ, IsPLip (Φ ξ) L (β ξ)) (hΦ0 : MemLp (fun ξ => Φ ξ 0) 2 PR) :
    |∫ p, pR⁻¹ * ∑ j, Φ (p.1.2 j) (rowL (Sum.inr j) ((F.m p.1).X (θs s₁ p.2)))
        ∂(((Measure.pi fun _ : ι => PL).prod (Measure.pi fun _ : κ => PR)).prod γ) -
        ∫ x, PhiR F Φ x ∂PR| ≤
      (2 * (L * (Real.sqrt (∫ x, (β x + 3) ^ 2 ∂PR + 1) + 2 * Real.sqrt Q.α) * M4c F.C₀ (cG Q FL FR PL PR)) +
        EPLRS F.C₀ Q K (cG Q FL FR PL PR) (Real.exp (Kbc F.C₀ Q K (cG Q FL FR PL PR)) * (1 + Vβ F PL PR))
          (Real.sqrt_nonneg (∫ x, (β x + 3) ^ 2 ∂PR + 1)) hL0) / Real.sqrt Q.s +
      (variance (fun x => ‖FL.g x 0‖ ^ 2) PL + Q.α * variance (fun x => ‖FR.g x 0‖ ^ 2) PR +
        Q.α * variance (fun x => (β x + 3) ^ 2) PR +
        2 * ∫ x, (|Φ x 0| + L / 2 * β x ^ 2) ^ 2 ∂PR + 2 * (Q.α * (3 * L / 2)) ^ 2 * MG F PL PR) / Q.s := by
  have hΦc : ∀ ξ, Continuous (Φ ξ) := fun ξ => (hPL ξ).cont hL0 (hβ0 ξ)
  have hΦm : Measurable fun p : ΞR × EK => Φ p.1 p.2 := measurable_carath hΦc hΦm'
  set μW := (Measure.pi fun _ : ι => PL).prod (Measure.pi fun _ : κ => PR)
  set c₀ := cG Q FL FR PL PR
  have hc₀ : 0 ≤ c₀ := Real.sqrt_nonneg _
  have hs := Q.s_pos
  have hα := Q.hα
  set Kb := Kbc F.C₀ Q K c₀
  have heK := Real.exp_pos Kb
  set Sb := Real.sqrt (∫ x, (β x + 3) ^ 2 ∂PR + 1)
  have hS0 : 0 ≤ Sb := Real.sqrt_nonneg _
  have hq0 : 0 < Real.sqrt Q.s := Real.sqrt_pos.2 hs
  have hq1 : 1 ≤ Real.sqrt Q.s := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt Q.s_one
  set δ := (Real.sqrt Q.s)⁻¹
  have hδ : 0 < δ := inv_pos.2 hq0
  have hδ1 : δ ≤ 1 := inv_le_one_of_one_le₀ hq1
  have hcK := cK_nonneg (K := K)
  have hA' : 0 ≤ Real.sqrt 2 * L * ((Real.sqrt Q.α + Q.α) * (Sb + 2)) := by positivity
  have hB' : 0 ≤ cK K * L * ((1 + Real.sqrt Q.α + Q.α) * (Sb + 2)) := by positivity
  set E0 := EFam F.C₀ Q K c₀ 0 hA' hB'
  set sl := slopeF F.C₀ Q K c₀ hA' hB'
  have hsl := slopeF_nonneg F.C₀ Q hc₀ hA' hB'
  have hE0 : 0 ≤ E0 := by unfold E0 EFam; positivity
  have hM4 := M4c_nonneg F.C₀ hc₀
  set A : ΞR → ℝ := fun ξ => |Φ ξ 0| + L / 2 * β ξ ^ 2
  set Bc := 3 * L / 2
  have hA0 : ∀ ξ, 0 ≤ A ξ := fun ξ => by simp only [A]; positivity
  have hBc : 0 ≤ Bc := by simp only [Bc]; positivity
  have hgr : ∀ ξ a, |Φ ξ a| ≤ A ξ + Bc * ‖a‖ ^ 2 := fun ξ a => by
    have h := hPL ξ a 0
    simp only [norm_zero, add_zero, sub_zero] at h
    have := abs_sub_abs_le_abs_sub (Φ ξ a) (Φ ξ 0)
    have hb := hβ0 ξ
    have hna := norm_nonneg a
    simp only [A, Bc]
    nlinarith [sq_nonneg (β ξ - ‖a‖), mul_nonneg hL0 (sq_nonneg (β ξ - ‖a‖))]
  have hβ2 : MemLp (fun ξ => β ξ ^ 2) 2 PR := by
    refine (memLp_two_iff_integrable_sq (hβm.pow_const 2).aestronglyMeasurable).2 ?_
    refine Integrable.mono' hβ4 ((hβm.pow_const 2).pow_const 2).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ξ => ?_)
    have := hβ0 ξ
    show ‖(β ξ ^ 2) ^ 2‖ ≤ (β ξ + 3) ^ 4
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), ← pow_mul]
    exact pow_le_pow_left₀ this (by linarith) 4
  have hA2 : MemLp A 2 PR := hΦ0.abs.add (hβ2.const_mul (L / 2))
  have hY : MemLp (fun x => (β x + 3) ^ 2) 2 PR := by
    refine (memLp_two_iff_integrable_sq ((hβm.add_const 3).pow_const 2).aestronglyMeasurable).2 ?_
    refine hβ4.congr (Filter.Eventually.of_forall fun x => ?_)
    show (β x + 3) ^ 4 = ((β x + 3) ^ 2) ^ 2; ring
  set G2 : Set ((ι → ΞL) × (κ → ΞR)) :=
    {w | w ∈ Ggood Q FL FR PL PR ∧ BβR (fun j => β (w.2 j)) ≤ Sb}
  have hε : μW G2ᶜ ≤ ENNReal.ofReal (VG (ι := ι) (κ := κ) FL FR PL PR +
      variance (fun x => (β x + 3) ^ 2) PR / pR) := by
    refine (add_R_le _ _ (Ggood Q FL FR PL PR) (fun ς => BβR (fun j => β (ς j)) ≤ Sb)).trans ?_
    have hVG : 0 ≤ VG (ι := ι) (κ := κ) FL FR PL PR := by
      unfold VG; exact add_nonneg (div_nonneg (variance_nonneg _ _) (Nat.cast_nonneg _))
        (div_nonneg (variance_nonneg _ _) (Nat.cast_nonneg _))
    rw [ENNReal.ofReal_add hVG (div_nonneg (variance_nonneg _ _) (Nat.cast_nonneg _))]
    exact add_le_add (Ggood_bad PL PR hg4L hg4R) (BβR_bad PR hY)
  have hδs0 : 0 < δ * Q.s := by positivity
  set C1 := 2 * (L * δ * (Sb + 2 * Real.sqrt Q.α) * M4c F.C₀ c₀) + (E0 + sl * Real.exp Kb) / (δ * Q.s)
  set C2 := sl * Real.exp Kb * Q.s / (δ * Q.s)
  have hC1 : 0 ≤ C1 := by positivity
  have hC2 : 0 ≤ C2 := by positivity
  set U : (ι → ΞL) × (κ → ΞR) → ℝ := fun w => C1 + C2 * Sβ F PL PR w
  have hSi := Sβ_int F PL PR hg4L hg4R
  have hUi : Integrable U μW := (integrable_const _).add (hSi.const_mul _)
  have hU0 : ∀ w, 0 ≤ U w := fun w => by have := Sβ_nonneg F PL PR w; positivity
  have hq : ∀ w ∈ G2,
      |∫ g, pR⁻¹ * ∑ j, Φ (w.2 j) (rowL (Sum.inr j) ((F.m w).X (θs s₁ g))) ∂γ -
        ∫ g, pR⁻¹ * ∑ j, Φ (w.2 j) (rowL (Sum.inr j) ((F.m w).X (θs 0 g))) ∂γ| ≤ U w := by
    rintro w ⟨hw, hbw⟩
    obtain ⟨hf0, hB⟩ := Ggood_hyps F PL PR hw
    have hr := rate_plip_RS_s hs₁ (F.H w) hc₀ hf0 hB hL0 (φ := fun j => Φ (w.2 j)) (β := fun j => β (w.2 j))
      (fun j => hβ0 _) (fun j => hPL _) hS0 hbw hδ hδ1
    have hI1 := (zeta_wR F hΦc hBc hgr w hs₁).1
    set c := ∫ g, pR⁻¹ * ∑ j, Φ (w.2 j) (rowL (Sum.inr j) ((F.m w).X (θs 0 g))) ∂γ
    have hD : 0 ≤ Q.s * ‖βv (F.C w) 0‖ := by positivity
    have hEb : 0 ≤ (1 + Q.s * ‖βv (F.C w) 0‖) * Real.exp Kb := by positivity
    unfold EPLRS at hr
    rw [F.M4c_eq w, EFam_eq F w, EFam_affine F.C₀ Q hc₀ _ _ hEb] at hr
    have hβ := beta0_Sβ F fp w
    have h1 : |∫ g, pR⁻¹ * ∑ j, Φ (w.2 j) (rowL (Sum.inr j) ((F.m w).X (θs s₁ g))) ∂γ - c| ≤
        ∫ g, |pR⁻¹ * ∑ j, Φ (w.2 j) (rowL (Sum.inr j) ((F.m w).X (θs s₁ g))) - c| ∂γ := by
      have e : ∫ g, pR⁻¹ * ∑ j, Φ (w.2 j) (rowL (Sum.inr j) ((F.m w).X (θs s₁ g))) ∂γ - c =
          ∫ g, (pR⁻¹ * ∑ j, Φ (w.2 j) (rowL (Sum.inr j) ((F.m w).X (θs s₁ g))) - c) ∂γ := by
        rw [integral_sub hI1 (integrable_const c), integral_const]; simp
      rw [e]; exact abs_integral_le_integral_abs
    refine h1.trans (hr.trans ?_)
    simp only [U, C1, C2]
    have hDle : Q.s * ‖βv (F.C w) 0‖ ≤ Q.s * Sβ F PL PR w := mul_le_mul_of_nonneg_left hβ hs.le
    have key : E0 + sl * ((1 + Q.s * ‖βv (F.C w) 0‖) * Real.exp Kb) ≤
        (E0 + sl * Real.exp Kb) + sl * Real.exp Kb * Q.s * Sβ F PL PR w := by
      nlinarith [mul_le_mul_of_nonneg_left hDle (mul_nonneg hsl heK.le)]
    have := div_le_div_of_nonneg_right key hδs0.le
    have e : ((E0 + sl * Real.exp Kb) + sl * Real.exp Kb * Q.s * Sβ F PL PR w) / (δ * Q.s) =
        (E0 + sl * Real.exp Kb) / (δ * Q.s) + sl * Real.exp Kb * Q.s / (δ * Q.s) * Sβ F PL PR w := by ring
    linarith
  have main := joint_gen_R_s hs₁ F PL PR hg4L hg4R Φ hΦm hΦc hA0 hA2 hBc hgr hUi hU0 G2
    (add_nonneg (add_nonneg (div_nonneg (variance_nonneg _ _) (Nat.cast_nonneg _))
      (div_nonneg (variance_nonneg _ _) (Nat.cast_nonneg _)))
      (div_nonneg (variance_nonneg _ _) (Nat.cast_nonneg _))) hε hq
  refine main.trans ?_
  have hSm := Sβ_mean F PL PR hg4L hg4R
  have hint : ∫ w, U w ∂μW = C1 + C2 * ∫ w, Sβ F PL PR w ∂μW := by
    simp only [U]
    rw [integral_add (integrable_const _) (hSi.const_mul _), integral_const, integral_const_mul]
    simp [μW]
  rw [hint]
  have hEP : EPLRS F.C₀ Q K c₀ (Real.exp Kb * (1 + Vβ F PL PR)) hS0 hL0 =
      E0 + sl * (Real.exp Kb * (1 + Vβ F PL PR)) := by
    unfold EPLRS
    exact EFam_affine F.C₀ Q hc₀ hA' hB' (by have := Vβ_nonneg F PL PR; positivity)
  rw [hEP]
  have hδs : δ * Q.s = Real.sqrt Q.s := by
    simp only [δ]; nth_rewrite 2 [← Real.mul_self_sqrt hs.le]; field_simp
  have hmono : (E0 + sl * Real.exp Kb) / (δ * Q.s) + C2 * ∫ w, Sβ F PL PR w ∂μW ≤
      (E0 + sl * (Real.exp Kb * (1 + Vβ F PL PR))) / Real.sqrt Q.s := by
    simp only [C2]
    rw [hδs]
    have e : (E0 + sl * Real.exp Kb) / Real.sqrt Q.s + sl * Real.exp Kb * Q.s / Real.sqrt Q.s *
        ∫ w, Sβ F PL PR w ∂μW = (E0 + sl * Real.exp Kb + sl * Real.exp Kb * (Q.s * ∫ w, Sβ F PL PR w ∂μW)) /
          Real.sqrt Q.s := by ring
    rw [e]
    refine div_le_div_of_nonneg_right ?_ hq0.le
    nlinarith [mul_le_mul_of_nonneg_left hSm (mul_nonneg hsl heK.le)]
  have hfirst : 2 * (L * δ * (Sb + 2 * Real.sqrt Q.α) * M4c F.C₀ c₀) =
      2 * (L * (Sb + 2 * Real.sqrt Q.α) * M4c F.C₀ c₀) / Real.sqrt Q.s := by
    simp only [δ]; field_simp
  rw [sVGR Q]
  have hC1 : C1 = 2 * (L * (Sb + 2 * Real.sqrt Q.α) * M4c F.C₀ c₀) / Real.sqrt Q.s +
      (E0 + sl * Real.exp Kb) / (δ * Q.s) := by
    simp only [C1]; rw [hfirst]
  have e3 : (2 * (L * (Sb + 2 * Real.sqrt Q.α) * M4c F.C₀ c₀) + (E0 + sl * (Real.exp Kb * (1 + Vβ F PL PR)))) /
      Real.sqrt Q.s = 2 * (L * (Sb + 2 * Real.sqrt Q.α) * M4c F.C₀ c₀) / Real.sqrt Q.s +
        (E0 + sl * (Real.exp Kb * (1 + Vβ F PL PR))) / Real.sqrt Q.s := by ring
  have e4 : (variance (fun x => ‖FL.g x 0‖ ^ 2) PL + Q.α * variance (fun x => ‖FR.g x 0‖ ^ 2) PR +
      Q.α * variance (fun x => (β x + 3) ^ 2) PR + 2 * ∫ x, (|Φ x 0| + L / 2 * β x ^ 2) ^ 2 ∂PR +
      2 * (Q.α * Bc) ^ 2 * MG F PL PR) / Q.s =
      (variance (fun x => ‖FL.g x 0‖ ^ 2) PL + Q.α * variance (fun x => ‖FR.g x 0‖ ^ 2) PR +
        Q.α * variance (fun x => (β x + 3) ^ 2) PR) / Q.s +
      (2 * ∫ x, A x ^ 2 ∂PR + 2 * (Q.α * Bc) ^ 2 * MG F PL PR) / Q.s := by simp only [A]; ring
  linarith

end GeneralS

section PaperS

variable {ΞL ΞR : Type*} [NormedAddCommGroup ΞL] [NormedAddCommGroup ΞR]
  [MeasurableSpace ΞL] [MeasurableSpace ΞR] [BorelSpace ΞL] [BorelSpace ΞR]
  [SecondCountableTopology ΞL] [SecondCountableTopology ΞR]

variable {Q : Consts ι κ} {FL : RowSide ΞL K} {FR : RowSide ΞR K}

/-- **`thm:obs-w2`(iii), first case, annealed, `L`-rows, paper's hypotheses, for every `s₁ ∈ [0, 1]`.** -/
theorem fam_paper_L_s {s₁ : ℝ} (hs₁ : s₁ ∈ Set.Icc (0:ℝ) 1)
    [Nonempty K] [Nonempty ι] [Nonempty κ] (F : IIDFam Q FL FR Λ N)
    (PL : Measure ΞL) (PR : Measure ΞR) [IsProbabilityMeasure PL] [IsProbabilityMeasure PR]
    (fp : PopFP F.C₀ Q FL FR PL PR)
    (hg4L : Integrable (fun ξ => ‖FL.g ξ 0‖ ^ 4) PL) (hg4R : Integrable (fun ς => ‖FR.g ς 0‖ ^ 4) PR)
    (hξ4 : Integrable (fun ξ : ΞL => ‖ξ‖ ^ 4) PL)
    (G : ΞL → RowFn2 K) (hGm : ∀ a, Measurable fun ξ => (G ξ).φ a) {C : ℝ} (hC : 0 ≤ C)
    (hg1 : ∀ ξ, (G ξ).g₁ ≤ C * (1 + ‖ξ‖)) (hg2 : ∀ ξ, (G ξ).g₂ ≤ C) (hk1 : ∀ ξ, (G ξ).k₁ ≤ C)
    (hk2 : ∀ ξ, (G ξ).k₂ ≤ C) (hφ0 : ∀ ξ, |(G ξ).φ 0| ≤ C * (1 + ‖ξ‖ ^ 2)) :
    |∫ p, nR⁻¹ * ∑ i, (G (p.1.1 i)).φ (rowL (Sum.inl i) ((F.m p.1).X (θs s₁ p.2)))
        ∂(((Measure.pi fun _ : ι => PL).prod (Measure.pi fun _ : κ => PR)).prod γ) -
        ∫ x, PhiL F (fun ξ a => (G ξ).φ a) x ∂PL| ≤
      (EFam F.C₀ Q K (cG Q FL FR PL PR) (Real.exp (Kbc F.C₀ Q K (cG Q FL FR PL PR)) * (1 + Vβ F PL PR))
          (A := Real.sqrt 2 * (Real.sqrt (∫ x, (C * (1 + ‖x‖)) ^ 2 ∂PL + 1) + C)) (B := C + C)
          (by positivity) (by positivity) +
        variance (fun x => ‖FL.g x 0‖ ^ 2) PL + Q.α * variance (fun x => ‖FR.g x 0‖ ^ 2) PR +
        variance (fun x => (C * (1 + ‖x‖)) ^ 2) PL +
        2 * ∫ x, (|(G x).φ 0| + (C * (1 + ‖x‖)) ^ 2 / 2) ^ 2 ∂PL + 2 * (1 / 2 + C) ^ 2 * MG F PL PR) / Q.s :=
  joint_fam_L_s hs₁ F PL PR fp hg4L hg4R G hGm (b := fun x => C * (1 + ‖x‖)) (by fun_prop) hg1
    (int_lin4 hξ4 C 1 zero_le_one) hC hC hC hg2 hk1 hk2 (memLp_quad hξ4 (hGm 0) hφ0)

/-- **`thm:obs-w2`(iii), first case, annealed, `R`-rows, paper's hypotheses, for every `s₁ ∈ [0, 1]`.** -/
theorem fam_paper_R_s {s₁ : ℝ} (hs₁ : s₁ ∈ Set.Icc (0:ℝ) 1)
    [Nonempty K] [Nonempty ι] [Nonempty κ] (F : IIDFam Q FL FR Λ N)
    (PL : Measure ΞL) (PR : Measure ΞR) [IsProbabilityMeasure PL] [IsProbabilityMeasure PR]
    (fp : PopFP F.C₀ Q FL FR PL PR)
    (hg4L : Integrable (fun ξ => ‖FL.g ξ 0‖ ^ 4) PL) (hg4R : Integrable (fun ς => ‖FR.g ς 0‖ ^ 4) PR)
    (hξ4 : Integrable (fun ξ : ΞR => ‖ξ‖ ^ 4) PR)
    (G : ΞR → RowFn2 K) (hGm : ∀ a, Measurable fun ξ => (G ξ).φ a) {C : ℝ} (hC : 0 ≤ C)
    (hg1 : ∀ ξ, (G ξ).g₁ ≤ C * (1 + ‖ξ‖)) (hg2 : ∀ ξ, (G ξ).g₂ ≤ C) (hk1 : ∀ ξ, (G ξ).k₁ ≤ C)
    (hk2 : ∀ ξ, (G ξ).k₂ ≤ C) (hφ0 : ∀ ξ, |(G ξ).φ 0| ≤ C * (1 + ‖ξ‖ ^ 2)) :
    |∫ p, pR⁻¹ * ∑ j, (G (p.1.2 j)).φ (rowL (Sum.inr j) ((F.m p.1).X (θs s₁ p.2)))
        ∂(((Measure.pi fun _ : ι => PL).prod (Measure.pi fun _ : κ => PR)).prod γ) -
        ∫ x, PhiR F (fun ξ a => (G ξ).φ a) x ∂PR| ≤
      (EFam F.C₀ Q K (cG Q FL FR PL PR) (Real.exp (Kbc F.C₀ Q K (cG Q FL FR PL PR)) * (1 + Vβ F PL PR))
          (A := Real.sqrt 2 * (Real.sqrt Q.α * Real.sqrt (∫ x, (C * (1 + ‖x‖)) ^ 2 ∂PR + 1) + Q.α * C))
          (B := (1 + Q.α) * (C + C)) (by have := Q.hα; positivity) (by have := Q.hα; positivity) +
        variance (fun x => ‖FL.g x 0‖ ^ 2) PL + Q.α * variance (fun x => ‖FR.g x 0‖ ^ 2) PR +
        Q.α * variance (fun x => (C * (1 + ‖x‖)) ^ 2) PR +
        2 * ∫ x, (|(G x).φ 0| + (C * (1 + ‖x‖)) ^ 2 / 2) ^ 2 ∂PR +
        2 * (Q.α * (1 / 2 + C)) ^ 2 * MG F PL PR) / Q.s :=
  joint_fam_R_s hs₁ F PL PR fp hg4L hg4R G hGm (b := fun x => C * (1 + ‖x‖)) (by fun_prop) hg1
    (int_lin4 hξ4 C 1 zero_le_one) hC hC hC hg2 hk1 hk2 (memLp_quad hξ4 (hGm 0) hφ0)

/-- **`thm:obs-w2`(iii), pseudo-Lipschitz case, annealed, `L`-rows, paper's hypotheses, for every
`s₁ ∈ [0, 1]`.** -/
theorem plip_paper_L_s {s₁ : ℝ} (hs₁ : s₁ ∈ Set.Icc (0:ℝ) 1)
    [Nonempty K] [Nonempty ι] [Nonempty κ] (F : IIDFam Q FL FR Λ N)
    (PL : Measure ΞL) (PR : Measure ΞR) [IsProbabilityMeasure PL] [IsProbabilityMeasure PR]
    (fp : PopFP F.C₀ Q FL FR PL PR)
    (hg4L : Integrable (fun ξ => ‖FL.g ξ 0‖ ^ 4) PL) (hg4R : Integrable (fun ς => ‖FR.g ς 0‖ ^ 4) PR)
    (hξ4 : Integrable (fun ξ : ΞL => ‖ξ‖ ^ 4) PL)
    (Φ : ΞL → EK → ℝ) (hΦm : ∀ a, Measurable fun ξ => Φ ξ a) {C : ℝ} (hC : 0 ≤ C)
    (hPL : ∀ ξ, IsPLip (Φ ξ) C (1 + ‖ξ‖)) (hφ0 : ∀ ξ, |Φ ξ 0| ≤ C * (1 + ‖ξ‖ ^ 2)) :
    |∫ p, nR⁻¹ * ∑ i, Φ (p.1.1 i) (rowL (Sum.inl i) ((F.m p.1).X (θs s₁ p.2)))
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
  exact joint_plip_L_s hs₁ F PL PR fp hg4L hg4R Φ hΦm (β := fun x => 1 + ‖x‖) (by fun_prop)
    (fun ξ => by positivity) h4 hC hPL (memLp_quad hξ4 (measurable_carath hΦc hΦm |>.comp
      (measurable_id.prodMk measurable_const)) hφ0)

/-- **`thm:obs-w2`(iii), pseudo-Lipschitz case, annealed, `R`-rows, paper's hypotheses, for every
`s₁ ∈ [0, 1]`.** -/
theorem plip_paper_R_s {s₁ : ℝ} (hs₁ : s₁ ∈ Set.Icc (0:ℝ) 1)
    [Nonempty K] [Nonempty ι] [Nonempty κ] (F : IIDFam Q FL FR Λ N)
    (PL : Measure ΞL) (PR : Measure ΞR) [IsProbabilityMeasure PL] [IsProbabilityMeasure PR]
    (fp : PopFP F.C₀ Q FL FR PL PR)
    (hg4L : Integrable (fun ξ => ‖FL.g ξ 0‖ ^ 4) PL) (hg4R : Integrable (fun ς => ‖FR.g ς 0‖ ^ 4) PR)
    (hξ4 : Integrable (fun ξ : ΞR => ‖ξ‖ ^ 4) PR)
    (Φ : ΞR → EK → ℝ) (hΦm : ∀ a, Measurable fun ξ => Φ ξ a) {C : ℝ} (hC : 0 ≤ C)
    (hPL : ∀ ξ, IsPLip (Φ ξ) C (1 + ‖ξ‖)) (hφ0 : ∀ ξ, |Φ ξ 0| ≤ C * (1 + ‖ξ‖ ^ 2)) :
    |∫ p, pR⁻¹ * ∑ j, Φ (p.1.2 j) (rowL (Sum.inr j) ((F.m p.1).X (θs s₁ p.2)))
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
  exact joint_plip_R_s hs₁ F PL PR fp hg4L hg4R Φ hΦm (β := fun x => 1 + ‖x‖) (by fun_prop)
    (fun ξ => by positivity) h4 hC hPL (memLp_quad hξ4 (measurable_carath hΦc hΦm |>.comp
      (measurable_id.prodMk measurable_const)) hφ0)

section GaussS

variable [NormedSpace ℝ ΞL] [NormedSpace ℝ ΞR] [CompleteSpace ΞL] [CompleteSpace ΞR]

/-- **First case, `L`-rows, Gaussian row inputs, for every `s₁ ∈ [0, 1]`.** -/
theorem fam_gauss_L_s {s₁ : ℝ} (hs₁ : s₁ ∈ Set.Icc (0:ℝ) 1)
    [Nonempty K] [Nonempty ι] [Nonempty κ] (F : IIDFam Q FL FR Λ N)
    (PL : Measure ΞL) (PR : Measure ΞR) [IsGaussian PL] [IsProbabilityMeasure PR]
    (fp : PopFP F.C₀ Q FL FR PL PR)
    (hg4L : Integrable (fun ξ => ‖FL.g ξ 0‖ ^ 4) PL) (hg4R : Integrable (fun ς => ‖FR.g ς 0‖ ^ 4) PR)
    (G : ΞL → RowFn2 K) (hGm : ∀ a, Measurable fun ξ => (G ξ).φ a) {C : ℝ} (hC : 0 ≤ C)
    (hg1 : ∀ ξ, (G ξ).g₁ ≤ C * (1 + ‖ξ‖)) (hg2 : ∀ ξ, (G ξ).g₂ ≤ C) (hk1 : ∀ ξ, (G ξ).k₁ ≤ C)
    (hk2 : ∀ ξ, (G ξ).k₂ ≤ C) (hφ0 : ∀ ξ, |(G ξ).φ 0| ≤ C * (1 + ‖ξ‖ ^ 2)) :
    |∫ p, nR⁻¹ * ∑ i, (G (p.1.1 i)).φ (rowL (Sum.inl i) ((F.m p.1).X (θs s₁ p.2)))
        ∂(((Measure.pi fun _ : ι => PL).prod (Measure.pi fun _ : κ => PR)).prod γ) -
        ∫ x, PhiL F (fun ξ a => (G ξ).φ a) x ∂PL| ≤
      (EFam F.C₀ Q K (cG Q FL FR PL PR) (Real.exp (Kbc F.C₀ Q K (cG Q FL FR PL PR)) * (1 + Vβ F PL PR))
          (A := Real.sqrt 2 * (Real.sqrt (∫ x, (C * (1 + ‖x‖)) ^ 2 ∂PL + 1) + C)) (B := C + C)
          (by positivity) (by positivity) +
        variance (fun x => ‖FL.g x 0‖ ^ 2) PL + Q.α * variance (fun x => ‖FR.g x 0‖ ^ 2) PR +
        variance (fun x => (C * (1 + ‖x‖)) ^ 2) PL +
        2 * ∫ x, (|(G x).φ 0| + (C * (1 + ‖x‖)) ^ 2 / 2) ^ 2 ∂PL + 2 * (1 / 2 + C) ^ 2 * MG F PL PR) / Q.s :=
  fam_paper_L_s hs₁ F PL PR fp hg4L hg4R (gauss_four PL) G hGm hC hg1 hg2 hk1 hk2 hφ0

/-- **First case, `R`-rows, Gaussian row inputs, for every `s₁ ∈ [0, 1]`.** -/
theorem fam_gauss_R_s {s₁ : ℝ} (hs₁ : s₁ ∈ Set.Icc (0:ℝ) 1)
    [Nonempty K] [Nonempty ι] [Nonempty κ] (F : IIDFam Q FL FR Λ N)
    (PL : Measure ΞL) (PR : Measure ΞR) [IsProbabilityMeasure PL] [IsGaussian PR]
    (fp : PopFP F.C₀ Q FL FR PL PR)
    (hg4L : Integrable (fun ξ => ‖FL.g ξ 0‖ ^ 4) PL) (hg4R : Integrable (fun ς => ‖FR.g ς 0‖ ^ 4) PR)
    (G : ΞR → RowFn2 K) (hGm : ∀ a, Measurable fun ξ => (G ξ).φ a) {C : ℝ} (hC : 0 ≤ C)
    (hg1 : ∀ ξ, (G ξ).g₁ ≤ C * (1 + ‖ξ‖)) (hg2 : ∀ ξ, (G ξ).g₂ ≤ C) (hk1 : ∀ ξ, (G ξ).k₁ ≤ C)
    (hk2 : ∀ ξ, (G ξ).k₂ ≤ C) (hφ0 : ∀ ξ, |(G ξ).φ 0| ≤ C * (1 + ‖ξ‖ ^ 2)) :
    |∫ p, pR⁻¹ * ∑ j, (G (p.1.2 j)).φ (rowL (Sum.inr j) ((F.m p.1).X (θs s₁ p.2)))
        ∂(((Measure.pi fun _ : ι => PL).prod (Measure.pi fun _ : κ => PR)).prod γ) -
        ∫ x, PhiR F (fun ξ a => (G ξ).φ a) x ∂PR| ≤
      (EFam F.C₀ Q K (cG Q FL FR PL PR) (Real.exp (Kbc F.C₀ Q K (cG Q FL FR PL PR)) * (1 + Vβ F PL PR))
          (A := Real.sqrt 2 * (Real.sqrt Q.α * Real.sqrt (∫ x, (C * (1 + ‖x‖)) ^ 2 ∂PR + 1) + Q.α * C))
          (B := (1 + Q.α) * (C + C)) (by have := Q.hα; positivity) (by have := Q.hα; positivity) +
        variance (fun x => ‖FL.g x 0‖ ^ 2) PL + Q.α * variance (fun x => ‖FR.g x 0‖ ^ 2) PR +
        Q.α * variance (fun x => (C * (1 + ‖x‖)) ^ 2) PR +
        2 * ∫ x, (|(G x).φ 0| + (C * (1 + ‖x‖)) ^ 2 / 2) ^ 2 ∂PR +
        2 * (Q.α * (1 / 2 + C)) ^ 2 * MG F PL PR) / Q.s :=
  fam_paper_R_s hs₁ F PL PR fp hg4L hg4R (gauss_four PR) G hGm hC hg1 hg2 hk1 hk2 hφ0

/-- **Pseudo-Lipschitz case, `L`-rows, Gaussian row inputs, for every `s₁ ∈ [0, 1]`.** -/
theorem plip_gauss_L_s {s₁ : ℝ} (hs₁ : s₁ ∈ Set.Icc (0:ℝ) 1)
    [Nonempty K] [Nonempty ι] [Nonempty κ] (F : IIDFam Q FL FR Λ N)
    (PL : Measure ΞL) (PR : Measure ΞR) [IsGaussian PL] [IsProbabilityMeasure PR]
    (fp : PopFP F.C₀ Q FL FR PL PR)
    (hg4L : Integrable (fun ξ => ‖FL.g ξ 0‖ ^ 4) PL) (hg4R : Integrable (fun ς => ‖FR.g ς 0‖ ^ 4) PR)
    (Φ : ΞL → EK → ℝ) (hΦm : ∀ a, Measurable fun ξ => Φ ξ a) {C : ℝ} (hC : 0 ≤ C)
    (hPL : ∀ ξ, IsPLip (Φ ξ) C (1 + ‖ξ‖)) (hφ0 : ∀ ξ, |Φ ξ 0| ≤ C * (1 + ‖ξ‖ ^ 2)) :
    |∫ p, nR⁻¹ * ∑ i, Φ (p.1.1 i) (rowL (Sum.inl i) ((F.m p.1).X (θs s₁ p.2)))
        ∂(((Measure.pi fun _ : ι => PL).prod (Measure.pi fun _ : κ => PR)).prod γ) -
        ∫ x, PhiL F Φ x ∂PL| ≤
      (2 * (C * (Real.sqrt (∫ x, (1 + ‖x‖ + 3) ^ 2 ∂PL + 1) + 2) * M4c F.C₀ (cG Q FL FR PL PR)) +
        EPLS F.C₀ Q K (cG Q FL FR PL PR) (Real.exp (Kbc F.C₀ Q K (cG Q FL FR PL PR)) * (1 + Vβ F PL PR))
          (Real.sqrt_nonneg (∫ x, (1 + ‖x‖ + 3) ^ 2 ∂PL + 1)) hC) / Real.sqrt Q.s +
      (variance (fun x => ‖FL.g x 0‖ ^ 2) PL + Q.α * variance (fun x => ‖FR.g x 0‖ ^ 2) PR +
        variance (fun x => (1 + ‖x‖ + 3) ^ 2) PL +
        2 * ∫ x, (|Φ x 0| + C / 2 * (1 + ‖x‖) ^ 2) ^ 2 ∂PL + 2 * (3 * C / 2) ^ 2 * MG F PL PR) / Q.s :=
  plip_paper_L_s hs₁ F PL PR fp hg4L hg4R (gauss_four PL) Φ hΦm hC hPL hφ0

/-- **Pseudo-Lipschitz case, `R`-rows, Gaussian row inputs, for every `s₁ ∈ [0, 1]`.** -/
theorem plip_gauss_R_s {s₁ : ℝ} (hs₁ : s₁ ∈ Set.Icc (0:ℝ) 1)
    [Nonempty K] [Nonempty ι] [Nonempty κ] (F : IIDFam Q FL FR Λ N)
    (PL : Measure ΞL) (PR : Measure ΞR) [IsProbabilityMeasure PL] [IsGaussian PR]
    (fp : PopFP F.C₀ Q FL FR PL PR)
    (hg4L : Integrable (fun ξ => ‖FL.g ξ 0‖ ^ 4) PL) (hg4R : Integrable (fun ς => ‖FR.g ς 0‖ ^ 4) PR)
    (Φ : ΞR → EK → ℝ) (hΦm : ∀ a, Measurable fun ξ => Φ ξ a) {C : ℝ} (hC : 0 ≤ C)
    (hPL : ∀ ξ, IsPLip (Φ ξ) C (1 + ‖ξ‖)) (hφ0 : ∀ ξ, |Φ ξ 0| ≤ C * (1 + ‖ξ‖ ^ 2)) :
    |∫ p, pR⁻¹ * ∑ j, Φ (p.1.2 j) (rowL (Sum.inr j) ((F.m p.1).X (θs s₁ p.2)))
        ∂(((Measure.pi fun _ : ι => PL).prod (Measure.pi fun _ : κ => PR)).prod γ) -
        ∫ x, PhiR F Φ x ∂PR| ≤
      (2 * (C * (Real.sqrt (∫ x, (1 + ‖x‖ + 3) ^ 2 ∂PR + 1) + 2 * Real.sqrt Q.α) * M4c F.C₀ (cG Q FL FR PL PR)) +
        EPLRS F.C₀ Q K (cG Q FL FR PL PR) (Real.exp (Kbc F.C₀ Q K (cG Q FL FR PL PR)) * (1 + Vβ F PL PR))
          (Real.sqrt_nonneg (∫ x, (1 + ‖x‖ + 3) ^ 2 ∂PR + 1)) hC) / Real.sqrt Q.s +
      (variance (fun x => ‖FL.g x 0‖ ^ 2) PL + Q.α * variance (fun x => ‖FR.g x 0‖ ^ 2) PR +
        Q.α * variance (fun x => (1 + ‖x‖ + 3) ^ 2) PR +
        2 * ∫ x, (|Φ x 0| + C / 2 * (1 + ‖x‖) ^ 2) ^ 2 ∂PR + 2 * (Q.α * (3 * C / 2)) ^ 2 * MG F PL PR) / Q.s :=
  plip_paper_R_s hs₁ F PL PR fp hg4L hg4R (gauss_four PR) Φ hΦm hC hPL hφ0

end GaussS

end PaperS

end FrozenCGMT.Bridge
