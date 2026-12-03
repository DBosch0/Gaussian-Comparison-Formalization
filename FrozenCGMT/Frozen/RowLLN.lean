/-
**The law of large numbers over i.i.d. row inputs** (Chebyshev form). For `ξ = (ξ_i)_{i ∈ τ}` i.i.d. with law `P`
and `Y ∈ L²(P)`: `P^{⊗τ}(|τ|⁻¹ Σ_i Y(ξ_i) − E Y| ≥ c) ≤ Var Y / (|τ| c²)`.
-/
import Mathlib

open MeasureTheory ProbabilityTheory Finset

namespace FrozenCGMT.Bridge

/-- **Row-level LLN.** -/
theorem lln_cheb {τ Ξ : Type*} [Fintype τ] [Nonempty τ] [MeasurableSpace Ξ] (P : Measure Ξ)
    [IsProbabilityMeasure P] {Y : Ξ → ℝ} (hY : MemLp Y 2 P) {c : ℝ} (hc : 0 < c) :
    (Measure.pi fun _ : τ => P) {ξ | c ≤ |(Fintype.card τ : ℝ)⁻¹ * ∑ i, Y (ξ i) - ∫ x, Y x ∂P|} ≤
      ENNReal.ofReal (variance Y P / (Fintype.card τ * c ^ 2)) := by
  set μ := Measure.pi fun _ : τ => P
  have hm : (0 : ℝ) < Fintype.card τ := by exact_mod_cast Fintype.card_pos
  have mp : ∀ i, MeasurePreserving (Function.eval i) μ P := fun i => measurePreserving_eval _ i
  have hX : ∀ i, MemLp (fun ξ : τ → Ξ => Y (ξ i)) 2 μ := fun i => hY.comp_measurePreserving (mp i)
  have hZ : MemLp (fun ξ : τ → Ξ => (Fintype.card τ : ℝ)⁻¹ * ∑ i, Y (ξ i)) 2 μ :=
    (memLp_finsetSum univ fun i _ => hX i).const_mul _
  have hmean : μ[fun ξ : τ → Ξ => (Fintype.card τ : ℝ)⁻¹ * ∑ i, Y (ξ i)] = ∫ x, Y x ∂P := by
    rw [integral_const_mul, integral_finsetSum _ fun i _ => (hX i).integrable one_le_two]
    have e : ∀ i, ∫ ξ, Y (ξ i) ∂μ = ∫ x, Y x ∂P := fun i => by
      have h := integral_map (μ := μ) (mp i).measurable.aemeasurable (f := Y)
        (by rw [(mp i).map_eq]; exact hY.aestronglyMeasurable)
      rw [(mp i).map_eq] at h
      exact h.symm
    simp only [e, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp
  have hind : iIndepFun (fun i (ξ : τ → Ξ) => Y (ξ i)) μ :=
    iIndepFun_pi (X := fun _ => Y) fun _ => hY.aestronglyMeasurable.aemeasurable
  have hvar : variance (fun ξ : τ → Ξ => (Fintype.card τ : ℝ)⁻¹ * ∑ i, Y (ξ i)) μ =
      variance Y P / Fintype.card τ := by
    rw [variance_const_mul]
    have e : (fun ξ : τ → Ξ => ∑ i, Y (ξ i)) = ∑ i, fun ξ : τ → Ξ => Y (ξ i) := by
      ext ξ; simp [Finset.sum_apply]
    rw [e, IndepFun.variance_sum (fun i _ => hX i)
      (fun i _ j _ hij => hind.indepFun hij)]
    simp_rw [fun i => (mp i).variance_fun_comp (f := Y) hY.aestronglyMeasurable.aemeasurable]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp
  have h := meas_ge_le_variance_div_sq hZ hc
  rw [hmean, hvar] at h
  refine h.trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
  field_simp

/-- **Markov over i.i.d. row inputs**: for `Y ≥ 0` integrable, `P^{⊗τ}(Σ_i Y(ξ_i) ≥ c|τ|) ≤ E Y / c`. -/
theorem markov_sum {τ Ξ : Type*} [Fintype τ] [Nonempty τ] [MeasurableSpace Ξ] (P : Measure Ξ)
    [IsProbabilityMeasure P] {Y : Ξ → ℝ} (hY0 : ∀ x, 0 ≤ Y x) (hY : Integrable Y P) {c : ℝ}
    (hc : 0 < c) :
    (Measure.pi fun _ : τ => P) {ξ | c * Fintype.card τ ≤ ∑ i, Y (ξ i)} ≤
      ENNReal.ofReal ((∫ x, Y x ∂P) / c) := by
  set μ := Measure.pi fun _ : τ => P
  have hm : (0 : ℝ) < Fintype.card τ := by exact_mod_cast Fintype.card_pos
  have mp : ∀ i, MeasurePreserving (Function.eval i) μ P := fun i => measurePreserving_eval _ i
  have hXi : ∀ i, Integrable (fun ξ : τ → Ξ => Y (ξ i)) μ := fun i =>
    ((mp i).integrable_comp hY.aestronglyMeasurable).2 hY
  have hint : Integrable (fun ξ : τ → Ξ => ∑ i, Y (ξ i)) μ := integrable_finsetSum _ fun i _ => hXi i
  have e : ∫ ξ, ∑ i, Y (ξ i) ∂μ = Fintype.card τ * ∫ x, Y x ∂P := by
    rw [integral_finsetSum _ fun i _ => hXi i]
    have e : ∀ i, ∫ ξ, Y (ξ i) ∂μ = ∫ x, Y x ∂P := fun i => by
      have h := integral_map (μ := μ) (mp i).measurable.aemeasurable (f := Y)
        (by rw [(mp i).map_eq]; exact hY.aestronglyMeasurable)
      rw [(mp i).map_eq] at h
      exact h.symm
    simp [e]
  have hM := mul_meas_ge_le_integral_of_nonneg
    (Filter.Eventually.of_forall fun ξ => Finset.sum_nonneg fun i _ => hY0 (ξ i)) hint
    (c * Fintype.card τ)
  rw [e] at hM
  have hfin : μ {ξ | c * Fintype.card τ ≤ ∑ i, Y (ξ i)} ≠ ⊤ := measure_ne_top _ _
  rw [← ENNReal.ofReal_toReal hfin]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [le_div_iff₀ hc]
  have : (c * Fintype.card τ) * (μ {ξ | c * Fintype.card τ ≤ ∑ i, Y (ξ i)}).toReal ≤
      Fintype.card τ * ∫ x, Y x ∂P := hM
  nlinarith [ENNReal.toReal_nonneg (a := μ {ξ | c * Fintype.card τ ≤ ∑ i, Y (ξ i)})]

end FrozenCGMT.Bridge
