/-
**Row averages for independent, non-identically distributed rows: the forms used by the annealed rates.**

All statements are for row laws `ν_i` and a law `P₀ = mixM ν` (passed as an equation, so that callers keep writing
`P.PL`):

* `int_avg_ni'`: `E n⁻¹Σ_i f(ξ_i) = E_{P₀} f`;
* `lln_cheb_ni'`: `P(|n⁻¹Σ_i Y(ξ_i) − E_{P₀} Y| ≥ c) ≤ Var_{P₀} Y / (n c²)` (Chebyshev with `avg_dev_sq_ni`);
* `integral_abs_dev_le_ni'`: `E|dev| ≤ (Var_{P₀} f)^{1/2} / √n`;
* `int_devSum_ni'`: `E δ ≤ v_S/√n`, `v_S` computed under `P₀`;
* `sq_bad_ni`, `Bβ_bad_ni`, `BβR_bad_ni`: the bad events of `W2/RatesIID2`.
-/
import FrozenCGMT.MSR.ObsVarNI
import FrozenCGMT.W2.RatesIID2

open Matrix Finset MeasureTheory ProbabilityTheory
open FrozenCGMT.Bridge

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false

namespace FrozenCGMT.MSR

section RowNI

variable {σ Ξ : Type*} [Fintype σ] [Nonempty σ] [MeasurableSpace Ξ] (ν : σ → Measure Ξ)
  [∀ i, IsProbabilityMeasure (ν i)]

lemma int_avg_ni' {P0 : Measure Ξ} (h : P0 = mixM ν) {f : Ξ → ℝ} (hf : Integrable f P0) :
    Integrable (fun ξ : σ → Ξ => (Fintype.card σ : ℝ)⁻¹ * ∑ i, f (ξ i)) (Measure.pi ν) ∧
    ∫ ξ, (Fintype.card σ : ℝ)⁻¹ * ∑ i, f (ξ i) ∂(Measure.pi ν) = ∫ x, f x ∂P0 := by
  subst h; exact int_avg_ni ν hf

/-- **Chebyshev for row averages of independent, non-identically distributed rows.** -/
theorem lln_cheb_ni' {P0 : Measure Ξ} (h : P0 = mixM ν) {Y : Ξ → ℝ} (hY : MemLp Y 2 P0) {c : ℝ} (hc : 0 < c) :
    (Measure.pi ν) {ξ | c ≤ |(Fintype.card σ : ℝ)⁻¹ * ∑ i, Y (ξ i) - ∫ x, Y x ∂P0|} ≤
      ENNReal.ofReal (variance Y P0 / (Fintype.card σ * c ^ 2)) := by
  subst h
  obtain ⟨hi, hb⟩ := avg_dev_sq_ni ν hY
  set μ := Measure.pi ν
  set g := fun ξ : σ → Ξ => (Fintype.card σ : ℝ)⁻¹ * ∑ i, Y (ξ i) - ∫ x, Y x ∂(mixM ν)
  have hn : (0:ℝ) < Fintype.card σ := by exact_mod_cast Fintype.card_pos
  have mk := mul_meas_ge_le_integral_of_nonneg (μ := μ)
    (Filter.Eventually.of_forall fun ξ => sq_nonneg (g ξ)) hi (c ^ 2)
  have sub : {ξ | c ≤ |g ξ|} ⊆ {ξ | c ^ 2 ≤ g ξ ^ 2} := fun ξ hξ => by
    simp only [Set.mem_setOf_eq] at hξ ⊢
    rw [← sq_abs (g ξ)]; exact pow_le_pow_left₀ hc.le hξ 2
  have m1 : μ.real {ξ | c ≤ |g ξ|} ≤ μ.real {ξ | c ^ 2 ≤ g ξ ^ 2} := measureReal_mono sub
  have h2 : μ.real {ξ | c ≤ |g ξ|} ≤ variance Y (mixM ν) / (Fintype.card σ * c ^ 2) := by
    rw [le_div_iff₀ (by positivity)]
    have h3 := (mul_le_mul_of_nonneg_left m1 (by positivity : (0:ℝ) ≤ c ^ 2)).trans (mk.trans hb)
    rw [le_div_iff₀ hn] at h3
    have e : μ.real {ξ | c ≤ |g ξ|} * (Fintype.card σ * c ^ 2) =
        c ^ 2 * μ.real {ξ | c ≤ |g ξ|} * Fintype.card σ := by ring
    rw [e]; exact h3
  calc μ {ξ | c ≤ |g ξ|} = ENNReal.ofReal (μ.real {ξ | c ≤ |g ξ|}) :=
        (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal h2

variable [TopologicalSpace Ξ] [OpensMeasurableSpace Ξ] [SecondCountableTopology Ξ]

/-- `E|dev| ≤ (Var f)^{1/2}/√n` for independent, non-identically distributed rows. -/
lemma integral_abs_dev_le_ni' {P0 : Measure Ξ} (h : P0 = mixM ν) {f : Ξ → ℝ} (hf : MemLp f 2 P0) :
    ∫ ξ, |dev P0 f ξ| ∂(Measure.pi ν) ≤ Real.sqrt (variance f P0) / Real.sqrt (Fintype.card σ) := by
  subst h
  obtain ⟨hi, hb⟩ := avg_dev_sq_ni ν hf
  set μ := Measure.pi ν
  have ia := integrable_abs_dev_ni ν (hf.integrable one_le_two)
  have hm : MemLp (fun ξ => |dev (mixM ν) f ξ|) 2 μ :=
    (memLp_two_iff_integrable_sq ia.aestronglyMeasurable).2
      (hi.congr (Filter.Eventually.of_forall fun ξ => by simp only [dev, sq_abs]))
  have hv := variance_nonneg (fun ξ => |dev (mixM ν) f ξ|) μ
  rw [variance_eq_sub hm] at hv
  have e : ∫ ξ, ((fun ξ => |dev (mixM ν) f ξ|) ^ 2) ξ ∂μ =
      ∫ ξ, ((Fintype.card σ : ℝ)⁻¹ * ∑ i, f (ξ i) - ∫ x, f x ∂(mixM ν)) ^ 2 ∂μ := by
    congr 1; ext ξ; simp only [Pi.pow_apply, sq_abs, dev]
  rw [e] at hv
  have h1 : (∫ ξ, |dev (mixM ν) f ξ| ∂μ) ^ 2 ≤ variance f (mixM ν) / Fintype.card σ := by linarith
  have h0 : 0 ≤ ∫ ξ, |dev (mixM ν) f ξ| ∂μ := integral_nonneg fun _ => abs_nonneg _
  rw [← Real.sqrt_div' _ (Nat.cast_nonneg _)]
  calc ∫ ξ, |dev (mixM ν) f ξ| ∂μ = Real.sqrt ((∫ ξ, |dev (mixM ν) f ξ| ∂μ) ^ 2) := (Real.sqrt_sq h0).symm
    _ ≤ _ := Real.sqrt_le_sqrt h1

variable {K τ : Type*} [Fintype K] [DecidableEq K] [Fintype τ] {Y : Lay K} (F : RowFam Ξ Y τ)
  (Sg T : Matrix K K ℝ)

/-- **`E δ ≤ v_S/√n`** for independent, non-identically distributed rows. -/
theorem int_devSum_ni' {P0 : Measure Ξ} (h : P0 = mixM ν) (hT : SOk Y T) (h4 : MemLp (g0sq F) 2 P0) :
    Integrable (devSum F P0 Sg T) (Measure.pi ν) ∧
      ∫ ξ, devSum F P0 Sg T ξ ∂(Measure.pi ν) ≤ vS F P0 Sg T / Real.sqrt (Fintype.card σ) := by
  subst h
  obtain ⟨hQ, hχ⟩ := memLp_rows F (mixM ν) Sg hT h4
  set P := mixM ν
  set μ := Measure.pi ν
  have iQ := fun ab : K × K => integrable_abs_dev_ni ν ((hQ ab.1 ab.2).integrable (by norm_num : (1:ENNReal) ≤ 2))
  have iχ := fun ab : K × K => integrable_abs_dev_ni ν ((hχ ab.1 ab.2).integrable (by norm_num : (1:ENNReal) ≤ 2))
  have i0 := integrable_abs_dev_ni ν (h4.integrable (by norm_num : (1:ENNReal) ≤ 2))
  have i1 : Integrable (fun ξ : σ → Ξ => ∑ ab : K × K,
      (|dev P (F.yQ Sg T ab.1 ab.2) ξ| + |dev P (F.yχ Sg T ab.1 ab.2) ξ|)) μ :=
    integrable_finsetSum _ fun ab _ => (iQ ab).add (iχ ab)
  refine ⟨i1.add i0, ?_⟩
  unfold devSum
  rw [integral_add i1 i0]
  have iab : ∀ ab ∈ (univ : Finset (K × K)), Integrable (fun ξ : σ → Ξ =>
      |dev P (F.yQ Sg T ab.1 ab.2) ξ| + |dev P (F.yχ Sg T ab.1 ab.2) ξ|) μ := fun ab _ => (iQ ab).add (iχ ab)
  rw [integral_finsetSum _ iab]
  unfold vS
  rw [add_div, sum_div]
  refine add_le_add (sum_le_sum fun ab _ => ?_) (integral_abs_dev_le_ni' ν rfl h4)
  rw [integral_add (iQ ab) (iχ ab), add_div]
  exact add_le_add (integral_abs_dev_le_ni' ν rfl (hQ _ _)) (integral_abs_dev_le_ni' ν rfl (hχ _ _))

end RowNI

section Bad

variable {τ Ξ : Type*} [Fintype τ] [Nonempty τ] [MeasurableSpace Ξ] (ν : τ → Measure Ξ)
  [∀ i, IsProbabilityMeasure (ν i)]

/-- `n⁻¹Σ_i b(ξ_i)² ≤ E b² + 1` outside probability `Var b²/n`, non-identically distributed rows. -/
lemma sq_bad_ni {P : Measure Ξ} (hP : P = mixM ν) {b : Ξ → ℝ} (hY : MemLp (fun x => b x ^ 2) 2 P) :
    (Measure.pi ν) {ξ | ¬ ∑ i, b (ξ i) ^ 2 / (Fintype.card τ : ℝ) ≤ ∫ x, b x ^ 2 ∂P + 1} ≤
      ENNReal.ofReal (variance (fun x => b x ^ 2) P / (Fintype.card τ : ℝ)) := by
  have h := lln_cheb_ni' ν hP hY one_pos
  simp only [one_pow, mul_one] at h
  refine (measure_mono fun ξ hξ => ?_).trans h
  simp only [Set.mem_ofPred_eq, not_le] at hξ ⊢
  rw [← Finset.sum_div, ← inv_mul_eq_div] at hξ
  exact le_trans (by linarith) (le_abs_self _)

/-- `B_β(ξ) ≤ S_β` outside probability `Var (β+3)²/n`, non-identically distributed rows. -/
lemma Bβ_bad_ni {P : Measure Ξ} (hP : P = mixM ν) {β : Ξ → ℝ} (hY : MemLp (fun x => (β x + 3) ^ 2) 2 P) :
    (Measure.pi ν) {ξ | ¬ Bβ (fun i => β (ξ i)) ≤ Real.sqrt (∫ x, (β x + 3) ^ 2 ∂P + 1)} ≤
      ENNReal.ofReal (variance (fun x => (β x + 3) ^ 2) P / (Fintype.card τ : ℝ)) := by
  have h := lln_cheb_ni' ν hP hY one_pos
  simp only [one_pow, mul_one] at h
  refine (measure_mono fun ξ hξ => ?_).trans h
  simp only [Set.mem_ofPred_eq] at hξ ⊢
  have hlt : ∫ x, (β x + 3) ^ 2 ∂P + 1 < ∑ i, (β (ξ i) + 3) ^ 2 / (Fintype.card τ : ℝ) := by
    by_contra hc; push Not at hc
    exact hξ (Real.sqrt_le_sqrt hc)
  rw [← Finset.sum_div, ← inv_mul_eq_div] at hlt
  exact le_trans (by linarith) (le_abs_self _)

/-- `B_β^R(ς) ≤ S_β` outside probability `Var (β+3)²/p`, non-identically distributed rows. -/
lemma BβR_bad_ni {P : Measure Ξ} (hP : P = mixM ν) {β : Ξ → ℝ} (hY : MemLp (fun x => (β x + 3) ^ 2) 2 P) :
    (Measure.pi ν) {ξ | ¬ BβR (fun j => β (ξ j)) ≤ Real.sqrt (∫ x, (β x + 3) ^ 2 ∂P + 1)} ≤
      ENNReal.ofReal (variance (fun x => (β x + 3) ^ 2) P / (Fintype.card τ : ℝ)) := by
  have h := lln_cheb_ni' ν hP hY one_pos
  simp only [one_pow, mul_one] at h
  refine (measure_mono fun ξ hξ => ?_).trans h
  simp only [Set.mem_ofPred_eq] at hξ ⊢
  have hlt : ∫ x, (β x + 3) ^ 2 ∂P + 1 < ∑ j, (β (ξ j) + 3) ^ 2 / (Fintype.card τ : ℝ) := by
    by_contra hc; push Not at hc
    exact hξ (Real.sqrt_le_sqrt hc)
  rw [← Finset.sum_div, ← inv_mul_eq_div] at hlt
  exact le_trans (by linarith) (le_abs_self _)

end Bad

end FrozenCGMT.MSR
