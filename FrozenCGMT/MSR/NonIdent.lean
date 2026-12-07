/-
**Independent row inputs that are not identically distributed** (`thm:sgd`, conditionally on the masks).

Conditionally on the masks, the row input of row `i` is `(y_i, s_i)` with `y_i` i.i.d. and the pattern `s_i` fixed: the rows
are independent with laws `ν_i = μ_y ⊗ δ_{s_i}`, and the fixed point is computed under their mixture
`mixM ν = n⁻¹ Σ_i ν_i` (for masks: `μ_y ⊗ π_n`, with `π_n` the empirical law of the patterns). This file proves the
moment bounds on row averages that the annealed proofs need, for any independent rows:

* `integrable_mixM_iff`, `integral_mixM`: integrals under the mixture are averages of the row integrals;
* `int_avg_ni`: `E n⁻¹Σ_i f(ξ_i) = E_{mix} f`;
* `avg_dev_sq_ni`: `E(n⁻¹Σ_i f(ξ_i) − E_{mix} f)² ≤ Var_{mix} f / n` (the same bound as for i.i.d. rows);
* `dev_four_le_ni`: `E(n⁻¹Σ_i f(ξ_i) − E_{mix} f)⁴ ≤ 48 M₄ / n²` if `E_{ν_i}(f − E_{mix} f)⁴ ≤ M₄` for every row.
-/
import FrozenCGMT.Frozen.Sum4
import FrozenCGMT.Annealed.EfronStein

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

namespace FrozenCGMT.MSR

section Mix

variable {σ Ξ : Type*} [Fintype σ] [MeasurableSpace Ξ]

/-- The mixture `n⁻¹ Σ_i ν_i`. -/
noncomputable def mixM (ν : σ → Measure Ξ) : Measure Ξ := ((Fintype.card σ : ℝ≥0∞)⁻¹) • ∑ i, ν i

variable [Nonempty σ] (ν : σ → Measure Ξ) [hν : ∀ i, IsProbabilityMeasure (ν i)]

instance isProb_mixM : IsProbabilityMeasure (mixM ν) := by
  constructor
  have hn : (Fintype.card σ : ℝ≥0∞) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [mixM, Measure.smul_apply, Measure.finsetSum_apply, measure_univ, sum_const,
    card_univ, nsmul_eq_mul, mul_one, smul_eq_mul]
  exact ENNReal.inv_mul_cancel hn (ENNReal.natCast_ne_top _)

lemma integrable_mixM_iff {f : Ξ → ℝ} : Integrable f (mixM ν) ↔ ∀ i, Integrable f (ν i) := by
  have hn : (Fintype.card σ : ℝ≥0∞)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.2 (ENNReal.natCast_ne_top _)
  have hn' : (Fintype.card σ : ℝ≥0∞)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.2 (by exact_mod_cast Fintype.card_ne_zero)
  rw [mixM, integrable_smul_measure hn hn', integrable_finsetSum_measure]
  simp

lemma integral_mixM {f : Ξ → ℝ} (hf : Integrable f (mixM ν)) :
    ∫ x, f x ∂(mixM ν) = (Fintype.card σ : ℝ)⁻¹ * ∑ i, ∫ x, f x ∂(ν i) := by
  have hi := (integrable_mixM_iff ν).1 hf
  rw [mixM, integral_smul_measure, integral_finsetSum_measure fun i _ => hi i]
  simp [ENNReal.toReal_inv]

/-- `E n⁻¹Σ_i f(ξ_i) = E_{mix} f`. -/
lemma int_avg_ni {f : Ξ → ℝ} (hf : Integrable f (mixM ν)) :
    Integrable (fun ξ : σ → Ξ => (Fintype.card σ : ℝ)⁻¹ * ∑ i, f (ξ i)) (Measure.pi ν) ∧
    ∫ ξ, (Fintype.card σ : ℝ)⁻¹ * ∑ i, f (ξ i) ∂(Measure.pi ν) = ∫ x, f x ∂(mixM ν) := by
  have hi := (integrable_mixM_iff ν).1 hf
  have mp : ∀ i, MeasurePreserving (Function.eval i) (Measure.pi ν) (ν i) := fun i => measurePreserving_eval _ i
  have hX : ∀ i, Integrable (fun ξ : σ → Ξ => f (ξ i)) (Measure.pi ν) := fun i =>
    ((mp i).integrable_comp (hi i).aestronglyMeasurable).2 (hi i)
  refine ⟨(integrable_finsetSum _ fun i _ => hX i).const_mul _, ?_⟩
  rw [integral_const_mul, integral_finsetSum _ fun i _ => hX i, integral_mixM ν hf]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  have h := integral_map (μ := Measure.pi ν) (mp i).measurable.aemeasurable (f := f)
    (by rw [(mp i).map_eq]; exact (hi i).aestronglyMeasurable)
  rw [(mp i).map_eq] at h
  exact h.symm

lemma ac_mixM (i : σ) : ν i ≪ mixM ν := by
  intro s hs
  have hs' : mixM ν s = 0 := hs
  simp only [mixM, Measure.smul_apply, Measure.finsetSum_apply, smul_eq_mul] at hs'
  rcases mul_eq_zero.1 hs' with h | h
  · exact absurd h (ENNReal.inv_ne_zero.2 (ENNReal.natCast_ne_top _))
  · exact (Finset.sum_eq_zero_iff.1 h) i (mem_univ i)

lemma memLp_of_mixM {f : Ξ → ℝ} {p : ℝ≥0∞} (hf : MemLp f p (mixM ν)) (i : σ) : MemLp f p (ν i) := by
  have hle : ν i ≤ (Fintype.card σ : ℝ≥0∞) • mixM ν := by
    intro s
    have hn : (Fintype.card σ : ℝ≥0∞) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    simp only [mixM, Measure.smul_apply, Measure.finsetSum_apply, smul_eq_mul]
    rw [← mul_assoc, ENNReal.mul_inv_cancel hn (ENNReal.natCast_ne_top _), one_mul]
    exact Finset.single_le_sum (f := fun j => ν j s) (fun _ _ => zero_le) (mem_univ i)
  exact (hf.smul_measure (ENNReal.natCast_ne_top _)).of_measure_le_smul (c := 1) (by simp) (by simpa using hle)

/-- `E(n⁻¹Σ_i f(ξ_i) − E_{mix} f)² ≤ Var_{mix} f / n`. -/
lemma avg_dev_sq_ni {f : Ξ → ℝ} (hf : MemLp f 2 (mixM ν)) :
    Integrable (fun ξ : σ → Ξ => ((Fintype.card σ : ℝ)⁻¹ * ∑ i, f (ξ i) - ∫ x, f x ∂(mixM ν)) ^ 2) (Measure.pi ν) ∧
    ∫ ξ, ((Fintype.card σ : ℝ)⁻¹ * ∑ i, f (ξ i) - ∫ x, f x ∂(mixM ν)) ^ 2 ∂(Measure.pi ν) ≤
      variance f (mixM ν) / Fintype.card σ := by
  set μ := Measure.pi ν
  have hn : (0 : ℝ) < Fintype.card σ := by exact_mod_cast Fintype.card_pos
  set m := ∫ x, f x ∂(mixM ν)
  have hf1 : Integrable f (mixM ν) := hf.integrable one_le_two
  have hfi : ∀ i, MemLp f 2 (ν i) := memLp_of_mixM ν hf
  have mp : ∀ i, MeasurePreserving (Function.eval i) μ (ν i) := fun i => measurePreserving_eval _ i
  have hX : ∀ i, MemLp (fun ξ : σ → Ξ => f (ξ i)) 2 μ := fun i => (hfi i).comp_measurePreserving (mp i)
  set A : (σ → Ξ) → ℝ := fun ξ => (Fintype.card σ : ℝ)⁻¹ * ∑ i, f (ξ i)
  have hZ : MemLp A 2 μ := (memLp_finsetSum univ fun i _ => hX i).const_mul _
  have hmean : ∫ ξ, A ξ ∂μ = m := (int_avg_ni ν hf1).2
  have hind : iIndepFun (fun i (ξ : σ → Ξ) => f (ξ i)) μ :=
    iIndepFun_pi (X := fun _ => f) fun i => (hfi i).aestronglyMeasurable.aemeasurable
  have hvar : variance A μ = ((Fintype.card σ : ℝ)⁻¹) ^ 2 * ∑ i, variance f (ν i) := by
    simp only [A]
    rw [variance_const_mul]
    have e : (fun ξ : σ → Ξ => ∑ i, f (ξ i)) = ∑ i, fun ξ : σ → Ξ => f (ξ i) := by
      ext ξ; simp [Finset.sum_apply]
    rw [e, IndepFun.variance_sum (fun i _ => hX i) (fun i _ j _ hij => hind.indepFun hij)]
    simp_rw [fun i => (mp i).variance_fun_comp (f := f) (hfi i).aestronglyMeasurable.aemeasurable]
  have hle : ∀ i, variance f (ν i) ≤ ∫ x, (f x - m) ^ 2 ∂(ν i) := fun i => by
    rw [variance_eq_integral (hfi i).aestronglyMeasurable.aemeasurable]
    exact Annealed.ES.V_le_sub_const (μ := ν i) (hfi i) m
  have hsum : ∑ i, ∫ x, (f x - m) ^ 2 ∂(ν i) = (Fintype.card σ : ℝ) * variance f (mixM ν) := by
    have hsq : Integrable (fun x => (f x - m) ^ 2) (mixM ν) := (hf.sub (memLp_const m)).integrable_sq
    rw [variance_eq_integral hf.aestronglyMeasurable.aemeasurable, integral_mixM ν hsq]
    field_simp
  refine ⟨(hZ.sub (memLp_const m)).integrable_sq, ?_⟩
  have e2 : ∫ ξ, (A ξ - m) ^ 2 ∂μ = variance A μ := by
    rw [variance_eq_integral hZ.aestronglyMeasurable.aemeasurable, hmean]
  change ∫ ξ, (A ξ - m) ^ 2 ∂μ ≤ _
  rw [e2, hvar]
  have := Finset.sum_le_sum fun i (_ : i ∈ univ) => hle i
  rw [hsum] at this
  calc ((Fintype.card σ : ℝ)⁻¹) ^ 2 * ∑ i, variance f (ν i)
      ≤ ((Fintype.card σ : ℝ)⁻¹) ^ 2 * ((Fintype.card σ : ℝ) * variance f (mixM ν)) :=
        mul_le_mul_of_nonneg_left this (by positivity)
    _ = variance f (mixM ν) / Fintype.card σ := by field_simp


lemma sq_sq_integral_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {g : Ω → ℝ}
    (hg : MemLp g 4 μ) : (∫ x, g x ∂μ) ^ 4 ≤ ∫ x, g x ^ 4 ∂μ := by
  have h2 : MemLp g 2 μ := hg.mono_exponent (by norm_num)
  have hsq : MemLp (fun x => g x ^ 2) 2 μ :=
    (memLp_two_iff_integrable_sq (hg.aestronglyMeasurable.pow 2)).2
      ((Frozen.integrable_pow4 hg).congr (Filter.Eventually.of_forall fun x => by simp only [Pi.pow_apply]; ring))
  have a := Annealed.ES.sq_integral_le h2
  have b := Annealed.ES.sq_integral_le hsq
  have e : ∀ x, (g x ^ 2) ^ 2 = g x ^ 4 := fun x => by ring
  simp_rw [e] at b
  have h0 : 0 ≤ (∫ x, g x ∂μ) ^ 2 := sq_nonneg _
  calc (∫ x, g x ∂μ) ^ 4 = ((∫ x, g x ∂μ) ^ 2) ^ 2 := by ring
    _ ≤ (∫ x, g x ^ 2 ∂μ) ^ 2 := pow_le_pow_left₀ h0 a 2
    _ ≤ ∫ x, g x ^ 4 ∂μ := b

/-- **`E(n⁻¹Σ_i f(ξ_i) − E_{mix} f)⁴ ≤ 48 M₄ / n²`** if `E_{ν_i}(f − E_{mix} f)⁴ ≤ M₄` for every row. -/
lemma dev_four_le_ni {f : Ξ → ℝ} (hfm : Measurable f) (hf4 : ∀ i, MemLp f 4 (ν i)) (hf : Integrable f (mixM ν))
    {M4 : ℝ} (hM : ∀ i, ∫ x, (f x - ∫ y, f y ∂(mixM ν)) ^ 4 ∂(ν i) ≤ M4) :
    ∫ ξ, ((Fintype.card σ : ℝ)⁻¹ * ∑ i, f (ξ i) - ∫ x, f x ∂(mixM ν)) ^ 4 ∂(Measure.pi ν) ≤
      48 * M4 / (Fintype.card σ : ℝ) ^ 2 := by
  set μ := Measure.pi ν
  set m := ∫ x, f x ∂(mixM ν)
  have hn : (0 : ℝ) < Fintype.card σ := by exact_mod_cast Fintype.card_pos
  set mi : σ → ℝ := fun i => ∫ x, f x ∂(ν i)
  set Z : σ → Ξ → ℝ := fun i x => f x - mi i
  set Y : σ → (σ → Ξ) → ℝ := fun i ξ => Z i (ξ i)
  have mp : ∀ i, MeasurePreserving (Function.eval i) μ (ν i) := fun i => measurePreserving_eval _ i
  have comp : ∀ i (g : Ξ → ℝ), AEStronglyMeasurable g (ν i) → ∫ ξ, g (ξ i) ∂μ = ∫ x, g x ∂(ν i) := fun i g hg => by
    have h := integral_map (μ := μ) (mp i).measurable.aemeasurable (f := g) (by rw [(mp i).map_eq]; exact hg)
    rw [(mp i).map_eq] at h
    exact h.symm
  have hZm : ∀ i, Measurable (Z i) := fun i => hfm.sub measurable_const
  have hZ4 : ∀ i, MemLp (Z i) 4 (ν i) := fun i => (hf4 i).sub (memLp_const _)
  have hind : iIndepFun Y μ := iIndepFun_pi (X := Z) fun i => (hZm i).aemeasurable
  have hM0 : 0 ≤ M4 := by
    have i0 : σ := Classical.arbitrary σ
    exact (integral_nonneg fun x => (even_two_mul 2).pow_nonneg _).trans (hM i0)
  -- per-row moments
  have hW4 : ∀ i, MemLp (fun x => f x - m) 4 (ν i) := fun i => (hf4 i).sub (memLp_const _)
  have hY4 : ∀ i, ∫ x, Z i x ^ 4 ∂(ν i) ≤ 16 * M4 := fun i => by
    set b := mi i - m
    have hb : b = ∫ x, (f x - m) ∂(ν i) := by
      simp only [b, mi]; rw [integral_sub ((hf4 i).integrable (by norm_num)) (integrable_const m)]; simp
    have hb4 : b ^ 4 ≤ ∫ x, (f x - m) ^ 4 ∂(ν i) := by rw [hb]; exact sq_sq_integral_le (hW4 i)
    have hpt : ∀ x, Z i x ^ 4 ≤ 8 * (f x - m) ^ 4 + 8 * b ^ 4 := fun x => by
      have e : Z i x = (f x - m) - b := by simp only [Z, b]; ring
      rw [e]
      nlinarith [sq_nonneg ((f x - m) + b), sq_nonneg ((f x - m) - b), sq_nonneg ((f x - m) ^ 2 - b ^ 2),
        sq_nonneg (f x - m), sq_nonneg b, mul_self_nonneg ((f x - m) * b)]
    have i1 : Integrable (fun x => Z i x ^ 4) (ν i) := Frozen.integrable_pow4 (hZ4 i)
    have i2 : Integrable (fun x => 8 * (f x - m) ^ 4 + 8 * b ^ 4) (ν i) :=
      ((Frozen.integrable_pow4 (hW4 i)).const_mul 8).add (integrable_const _)
    refine (integral_mono i1 i2 hpt).trans ?_
    rw [integral_add ((Frozen.integrable_pow4 (hW4 i)).const_mul 8) (integrable_const _), integral_const_mul,
      integral_const]
    simp only [probReal_univ, one_smul]
    have := hM i
    linarith
  have hY2 : ∀ i, ∫ x, Z i x ^ 2 ∂(ν i) ≤ 4 * Real.sqrt M4 := fun i => by
    have h2 : MemLp (fun x => Z i x ^ 2) 2 (ν i) :=
      (memLp_two_iff_integrable_sq ((hZm i).pow_const 2).aestronglyMeasurable).2
        ((Frozen.integrable_pow4 (hZ4 i)).congr (Filter.Eventually.of_forall fun x => by simp only; ring))
    have a := Annealed.ES.sq_integral_le h2
    have e : ∀ x, (Z i x ^ 2) ^ 2 = Z i x ^ 4 := fun x => by ring
    simp_rw [e] at a
    have h0 : 0 ≤ ∫ x, Z i x ^ 2 ∂(ν i) := integral_nonneg fun _ => sq_nonneg _
    have : (∫ x, Z i x ^ 2 ∂(ν i)) ^ 2 ≤ (4 * Real.sqrt M4) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hM0]; linarith [hY4 i]
    exact pow_le_pow_iff_left₀ h0 (by positivity) two_ne_zero |>.1 this
  have h := Frozen.sum_four_le (μ := μ) hind (fun i => (hZm i).comp (measurable_pi_apply i))
    (fun i => (hZ4 i).comp_measurePreserving (mp i))
    (fun i => by
      rw [comp i (Z i) (hZm i).aestronglyMeasurable]
      simp only [Z, mi]
      rw [integral_sub ((hf4 i).integrable (by norm_num)) (integrable_const _)]
      simp)
    (by positivity : (0:ℝ) ≤ 4 * Real.sqrt M4)
    (fun i => by rw [comp i (fun x => Z i x ^ 2) ((hZm i).pow_const 2).aestronglyMeasurable]; exact hY2 i)
    (fun i => by rw [comp i (fun x => Z i x ^ 4) ((hZm i).pow_const 4).aestronglyMeasurable]; exact hY4 i)
    (by rw [mul_pow, Real.sq_sqrt hM0]; norm_num) univ
  have hmm : (Fintype.card σ : ℝ)⁻¹ * ∑ i, mi i = m := (integral_mixM ν hf).symm
  have e : ∀ ξ : σ → Ξ, ((Fintype.card σ : ℝ)⁻¹ * ∑ i, f (ξ i) - m) ^ 4 =
      ((Fintype.card σ : ℝ)⁻¹) ^ 4 * (∑ i ∈ univ, Y i ξ) ^ 4 := fun ξ => by
    rw [← hmm]
    simp only [Y, Z, Finset.sum_sub_distrib]
    rw [← mul_pow]
    congr 1
    ring
  simp_rw [e]
  rw [integral_const_mul]
  have h4 := h.2
  rw [card_univ] at h4
  calc ((Fintype.card σ : ℝ)⁻¹) ^ 4 * ∫ ξ, (∑ i ∈ univ, Y i ξ) ^ 4 ∂μ
      ≤ ((Fintype.card σ : ℝ)⁻¹) ^ 4 * (3 * (Fintype.card σ : ℝ) ^ 2 * (16 * M4)) :=
        mul_le_mul_of_nonneg_left h4 (by positivity)
    _ = 48 * M4 / (Fintype.card σ : ℝ) ^ 2 := by field_simp; ring

end Mix

end FrozenCGMT.MSR
