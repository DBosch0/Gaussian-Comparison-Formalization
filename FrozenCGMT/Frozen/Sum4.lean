/-
**The fourth moment of a sum of independent centred variables**: `E(Σ_{i∈s} Y_i)⁴ ≤ 3|s|² m` if `E Y_i = 0`,
`E Y_i² ≤ v`, `E Y_i⁴ ≤ m` and `v² ≤ m` (`sum_four_le`). For row averages of i.i.d. row inputs:
`E(n⁻¹Σ_i Y(ξ_i) − E Y)⁴ ≤ 3 E(Y − EY)⁴ / n²` (`dev_four_le`), and so `P(|dev| ≥ 1) ≤ 3 E(Y − EY)⁴ / n²`.
-/
import FrozenCGMT.Frozen.RowLLN
import FrozenCGMT.W2.RatesIID

open MeasureTheory ProbabilityTheory Finset

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace FrozenCGMT.Frozen

lemma integrable_pow4 {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f : Ω → ℝ} (h : MemLp f 4 μ) :
    Integrable (fun ω => f ω ^ 4) μ := by
  have h' := h.integrable_norm_pow (p := 4) (by norm_num)
  refine h'.congr (Filter.Eventually.of_forall fun ω => ?_)
  simp only [Real.norm_eq_abs]
  exact (even_two_mul 2).pow_abs (f ω)

lemma integrable_sq_of_pow4 {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ] {f : Ω → ℝ}
    (h : MemLp f 4 μ) : Integrable (fun ω => f ω ^ 2) μ := by
  refine ((integrable_const (1:ℝ)).add (integrable_pow4 h)).mono' (h.aestronglyMeasurable.pow 2)
    (Filter.Eventually.of_forall fun ω => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  simp only [Pi.add_apply]
  nlinarith [sq_nonneg (f ω ^ 2 - 1)]

theorem sum_four_le {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Y : ι → Ω → ℝ} (hind : iIndepFun Y μ) (hmeas : ∀ i, Measurable (Y i)) (h4 : ∀ i, MemLp (Y i) 4 μ)
    (h0 : ∀ i, ∫ ω, Y i ω ∂μ = 0) {v m : ℝ} (hv0 : 0 ≤ v) (hv : ∀ i, ∫ ω, Y i ω ^ 2 ∂μ ≤ v)
    (hm : ∀ i, ∫ ω, Y i ω ^ 4 ∂μ ≤ m) (hvm : v ^ 2 ≤ m) (s : Finset ι) :
    ∫ ω, (∑ i ∈ s, Y i ω) ^ 2 ∂μ ≤ s.card * v ∧ ∫ ω, (∑ i ∈ s, Y i ω) ^ 4 ∂μ ≤ 3 * s.card ^ 2 * m := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    obtain ⟨ih2, ih4⟩ := ih
    set S : Ω → ℝ := fun ω => ∑ i ∈ s, Y i ω with hSd
    have hS4 : MemLp S 4 μ := by
      have := memLp_finsetSum' s (fun i _ => h4 i)
      convert this using 1; ext ω; simp [S, Finset.sum_apply]
    have hSm : Measurable S := Finset.measurable_sum s fun i _ => hmeas i
    have hind' : IndepFun S (Y a) μ := by
      have := hind.indepFun_finsetSum_of_notMem hmeas ha
      convert this using 1; ext ω; simp [S, Finset.sum_apply]
    have e : ∀ ω, ∑ i ∈ insert a s, Y i ω = Y a ω + S ω := fun ω => Finset.sum_insert ha
    simp_rw [e]
    have hY := h4 a
    have iS4 := integrable_pow4 hS4
    have iY4 := integrable_pow4 hY
    have iS2 := integrable_sq_of_pow4 hS4
    have iY2 := integrable_sq_of_pow4 hY
    have iS1 : Integrable S μ := hS4.integrable (by norm_num)
    have iY1 : Integrable (Y a) μ := hY.integrable (by norm_num)
    have iSum : Integrable (fun ω => S ω ^ 4 + Y a ω ^ 4) μ := iS4.add iY4
    have dom : ∀ (f : Ω → ℝ), Measurable f → (∀ ω, |f ω| ≤ S ω ^ 4 + Y a ω ^ 4) → Integrable f μ :=
      fun f hf hb => iSum.mono' hf.aestronglyMeasurable (Filter.Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs]; exact hb ω)
    have hYm := hmeas a
    have ab : ∀ x y : ℝ, |x| * |y| ≤ x ^ 4 + y ^ 4 + 1 := fun x y => by
      nlinarith [sq_nonneg (|x| - |y|), sq_nonneg (x ^ 2 - 1), sq_nonneg (y ^ 2 - 1), abs_nonneg x,
        abs_nonneg y, sq_abs x, sq_abs y]
    -- products
    have i31 : Integrable (fun ω => S ω ^ 3 * Y a ω) μ := by
      refine (iSum.add (integrable_const 1)).mono' ((hSm.pow_const 3).mul hYm).aestronglyMeasurable
        (Filter.Eventually.of_forall fun ω => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_pow]
      simp only [Pi.add_apply]
      have x0 := abs_nonneg (S ω); have y0 := abs_nonneg (Y a ω)
      have hs4 : |S ω| ^ 4 = S ω ^ 4 := (even_two_mul 2).pow_abs _
      have hy4 : |Y a ω| ^ 4 = Y a ω ^ 4 := (even_two_mul 2).pow_abs _
      nlinarith [pow_nonneg x0 2, pow_nonneg x0 3, mul_nonneg (pow_nonneg x0 3) y0,
        sq_nonneg (|S ω| - |Y a ω|), sq_nonneg (|S ω| ^ 2 - |Y a ω| ^ 2), mul_nonneg x0 y0,
        sq_nonneg (|S ω| ^ 2 - |S ω| * |Y a ω|)]
    have i13 : Integrable (fun ω => S ω * Y a ω ^ 3) μ := by
      refine (iSum.add (integrable_const 1)).mono' (hSm.mul (hYm.pow_const 3)).aestronglyMeasurable
        (Filter.Eventually.of_forall fun ω => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_pow]
      simp only [Pi.add_apply]
      have x0 := abs_nonneg (S ω); have y0 := abs_nonneg (Y a ω)
      have hs4 : |S ω| ^ 4 = S ω ^ 4 := (even_two_mul 2).pow_abs _
      have hy4 : |Y a ω| ^ 4 = Y a ω ^ 4 := (even_two_mul 2).pow_abs _
      nlinarith [pow_nonneg y0 2, pow_nonneg y0 3, mul_nonneg x0 (pow_nonneg y0 3),
        sq_nonneg (|S ω| - |Y a ω|), sq_nonneg (|S ω| ^ 2 - |Y a ω| ^ 2), mul_nonneg x0 y0,
        sq_nonneg (|Y a ω| ^ 2 - |S ω| * |Y a ω|)]
    have i22 : Integrable (fun ω => S ω ^ 2 * Y a ω ^ 2) μ := by
      refine iSum.mono' ((hSm.pow_const 2).mul (hYm.pow_const 2)).aestronglyMeasurable
        (Filter.Eventually.of_forall fun ω => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      nlinarith [sq_nonneg (S ω ^ 2 - Y a ω ^ 2)]
    have i11 : Integrable (fun ω => S ω * Y a ω) μ := by
      refine (iS2.add iY2).mono' (hSm.mul hYm).aestronglyMeasurable (Filter.Eventually.of_forall fun ω => ?_)
      rw [Real.norm_eq_abs, abs_mul]
      simp only [Pi.add_apply]
      nlinarith [sq_nonneg (|S ω| - |Y a ω|), sq_abs (S ω), sq_abs (Y a ω)]
    -- independence
    have I31 : ∫ ω, S ω ^ 3 * Y a ω ∂μ = 0 := by
      have h := (hind'.comp (measurable_id.pow_const 3) measurable_id).integral_fun_mul_eq_mul_integral
        (hSm.pow_const 3).aestronglyMeasurable hYm.aestronglyMeasurable
      simp only [Function.comp, id] at h
      rw [h, h0 a, mul_zero]
    have hS0 : ∫ ω, S ω ∂μ = 0 := by
      simp only [S]
      rw [integral_finsetSum _ fun i _ => (h4 i).integrable (by norm_num)]
      simp [h0]
    have I13 : ∫ ω, S ω * Y a ω ^ 3 ∂μ = 0 := by
      have h := (hind'.comp measurable_id (measurable_id.pow_const 3)).integral_fun_mul_eq_mul_integral
        hSm.aestronglyMeasurable (hYm.pow_const 3).aestronglyMeasurable
      simp only [Function.comp, id] at h
      rw [h, hS0, zero_mul]
    have I11 : ∫ ω, S ω * Y a ω ∂μ = 0 := by
      rw [hind'.integral_fun_mul_eq_mul_integral hSm.aestronglyMeasurable hYm.aestronglyMeasurable]
      simp [hS0]
    have I22 : ∫ ω, S ω ^ 2 * Y a ω ^ 2 ∂μ = (∫ ω, S ω ^ 2 ∂μ) * ∫ ω, Y a ω ^ 2 ∂μ := by
      have h := (hind'.comp (measurable_id.pow_const 2) (measurable_id.pow_const 2)).integral_fun_mul_eq_mul_integral
        (hSm.pow_const 2).aestronglyMeasurable (hYm.pow_const 2).aestronglyMeasurable
      simp only [Function.comp, id] at h
      exact h
    have hcard : ((insert a s).card : ℝ) = s.card + 1 := by
      rw [Finset.card_insert_of_notMem ha]; push_cast; ring
    rw [hcard]
    have hS2n : 0 ≤ ∫ ω, S ω ^ 2 ∂μ := integral_nonneg fun ω => sq_nonneg _
    have hY2n : 0 ≤ ∫ ω, Y a ω ^ 2 ∂μ := integral_nonneg fun ω => sq_nonneg _
    have hk : (0:ℝ) ≤ s.card := Nat.cast_nonneg _
    constructor
    · have e2 : ∀ ω, (Y a ω + S ω) ^ 2 = S ω ^ 2 + 2 * (S ω * Y a ω) + Y a ω ^ 2 := fun ω => by ring
      simp_rw [e2]
      have j1 : Integrable (fun ω => 2 * (S ω * Y a ω)) μ := i11.const_mul 2
      have j2 : Integrable (fun ω => S ω ^ 2 + 2 * (S ω * Y a ω)) μ := iS2.add j1
      rw [integral_add j2 iY2, integral_add iS2 j1, integral_const_mul, I11]
      have := hv a
      linarith
    · have e4 : ∀ ω, (Y a ω + S ω) ^ 4 = S ω ^ 4 + 4 * (S ω ^ 3 * Y a ω) + 6 * (S ω ^ 2 * Y a ω ^ 2) +
          4 * (S ω * Y a ω ^ 3) + Y a ω ^ 4 := fun ω => by ring
      simp_rw [e4]
      have k1 : Integrable (fun ω => 4 * (S ω ^ 3 * Y a ω)) μ := i31.const_mul 4
      have k2 : Integrable (fun ω => 6 * (S ω ^ 2 * Y a ω ^ 2)) μ := i22.const_mul 6
      have k3 : Integrable (fun ω => 4 * (S ω * Y a ω ^ 3)) μ := i13.const_mul 4
      have l1 : Integrable (fun ω => S ω ^ 4 + 4 * (S ω ^ 3 * Y a ω)) μ := iS4.add k1
      have l2 : Integrable (fun ω => S ω ^ 4 + 4 * (S ω ^ 3 * Y a ω) + 6 * (S ω ^ 2 * Y a ω ^ 2)) μ := l1.add k2
      have l3 : Integrable (fun ω => S ω ^ 4 + 4 * (S ω ^ 3 * Y a ω) + 6 * (S ω ^ 2 * Y a ω ^ 2) +
          4 * (S ω * Y a ω ^ 3)) μ := l2.add k3
      rw [integral_add l3 iY4, integral_add l2 k3, integral_add l1 k2, integral_add iS4 k1,
        integral_const_mul, integral_const_mul, integral_const_mul, I31, I13, I22]
      have h1 := mul_le_mul ih2 (hv a) hY2n (by positivity)
      have hm0 : 0 ≤ m := (sq_nonneg v).trans hvm
      have h2 : s.card * v * v ≤ s.card * m := by
        rw [mul_assoc, ← sq]; exact mul_le_mul_of_nonneg_left hvm hk
      have := hm a
      nlinarith

/-- **`E(row average − mean)⁴ ≤ 3 E(Y − EY)⁴ / n²`** for i.i.d. row inputs. -/
theorem dev_four_le {τ Ξ : Type*} [Fintype τ] [Nonempty τ] [MeasurableSpace Ξ] (P : Measure Ξ)
    [IsProbabilityMeasure P] {Y : Ξ → ℝ} (hYm : Measurable Y) (hY : MemLp Y 4 P) :
    ∫ ξ, ((Fintype.card τ : ℝ)⁻¹ * ∑ i, Y (ξ i) - ∫ x, Y x ∂P) ^ 4 ∂(Measure.pi fun _ : τ => P) ≤
      3 * (∫ x, (Y x - ∫ y, Y y ∂P) ^ 4 ∂P) / (Fintype.card τ : ℝ) ^ 2 := by
  set μ := Measure.pi fun _ : τ => P
  set c := ∫ y, Y y ∂P
  set Z : Ξ → ℝ := fun x => Y x - c
  have hn : (0 : ℝ) < Fintype.card τ := by exact_mod_cast Fintype.card_pos
  have hZm : Measurable Z := hYm.sub measurable_const
  have hZ4 : MemLp Z 4 P := hY.sub (memLp_const c)
  have mp : ∀ i, MeasurePreserving (Function.eval i) μ P := fun i => measurePreserving_eval _ i
  have hind : iIndepFun (fun i (ξ : τ → Ξ) => Z (ξ i)) μ :=
    iIndepFun_pi (X := fun _ => Z) fun _ => hZm.aemeasurable
  have comp : ∀ (f : Ξ → ℝ), AEStronglyMeasurable f P → ∀ i, ∫ ξ, f (ξ i) ∂μ = ∫ x, f x ∂P := fun f hf i => by
    have h := integral_map (μ := μ) (mp i).measurable.aemeasurable (f := f) (by rw [(mp i).map_eq]; exact hf)
    rw [(mp i).map_eq] at h
    exact h.symm
  have hZ0 : ∫ x, Z x ∂P = 0 := by
    simp only [Z]; rw [integral_sub (hY.integrable (by norm_num)) (integrable_const c)]; simp [c]
  set m := ∫ x, Z x ^ 4 ∂P
  set v := ∫ x, Z x ^ 2 ∂P
  have hv0 : 0 ≤ v := integral_nonneg fun _ => sq_nonneg _
  have hvm : v ^ 2 ≤ m := by
    have := variance_nonneg (fun x => Z x ^ 2) P
    have hm2 : MemLp (fun x => Z x ^ 2) 2 P :=
      (memLp_two_iff_integrable_sq (hZm.pow_const 2).aestronglyMeasurable).2
        ((integrable_pow4 hZ4).congr (Filter.Eventually.of_forall fun x => by simp only; ring))
    rw [variance_eq_sub hm2] at this
    have e : ∫ x, ((fun x => Z x ^ 2) ^ 2) x ∂P = m := by
      simp only [m, Pi.pow_apply]; congr 1; ext x; ring
    rw [e] at this
    linarith
  have h := sum_four_le hind (fun i => hZm.comp (measurable_pi_apply i))
    (fun i => hZ4.comp_measurePreserving (mp i))
    (fun i => by rw [comp Z hZm.aestronglyMeasurable i, hZ0]) hv0
    (fun i => le_of_eq (comp (fun x => Z x ^ 2) (hZm.pow_const 2).aestronglyMeasurable i))
    (fun i => le_of_eq (comp (fun x => Z x ^ 4) (hZm.pow_const 4).aestronglyMeasurable i)) hvm univ
  have e : ∀ ξ : τ → Ξ, ((Fintype.card τ : ℝ)⁻¹ * ∑ i, Y (ξ i) - c) ^ 4 =
      ((Fintype.card τ : ℝ)⁻¹) ^ 4 * (∑ i ∈ univ, Z (ξ i)) ^ 4 := fun ξ => by
    simp only [Z, Finset.sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul]
    field_simp
  simp_rw [e]
  rw [integral_const_mul]
  have h4 := h.2
  rw [card_univ] at h4
  calc ((Fintype.card τ : ℝ)⁻¹) ^ 4 * ∫ ξ, (∑ i ∈ univ, Z (ξ i)) ^ 4 ∂μ
      ≤ ((Fintype.card τ : ℝ)⁻¹) ^ 4 * (3 * (Fintype.card τ : ℝ) ^ 2 * m) :=
        mul_le_mul_of_nonneg_left h4 (by positivity)
    _ = 3 * m / (Fintype.card τ : ℝ) ^ 2 := by field_simp

/-- `E(row average − mean)² = Var Y / n`. -/
theorem avg_dev_sq {τ Ξ : Type*} [Fintype τ] [Nonempty τ] [MeasurableSpace Ξ] (P : Measure Ξ)
    [IsProbabilityMeasure P] {Y : Ξ → ℝ} (hY : MemLp Y 2 P) :
    Integrable (fun ξ => ((Fintype.card τ : ℝ)⁻¹ * ∑ i, Y (ξ i) - ∫ x, Y x ∂P) ^ 2) (Measure.pi fun _ : τ => P) ∧
    ∫ ξ, ((Fintype.card τ : ℝ)⁻¹ * ∑ i, Y (ξ i) - ∫ x, Y x ∂P) ^ 2 ∂(Measure.pi fun _ : τ => P) =
      variance Y P / Fintype.card τ := by
  set μ := Measure.pi fun _ : τ => P
  have hm : (0 : ℝ) < Fintype.card τ := by exact_mod_cast Fintype.card_pos
  have mp : ∀ i, MeasurePreserving (Function.eval i) μ P := fun i => measurePreserving_eval _ i
  have hX : ∀ i, MemLp (fun ξ : τ → Ξ => Y (ξ i)) 2 μ := fun i => hY.comp_measurePreserving (mp i)
  have hZ : MemLp (fun ξ : τ → Ξ => (Fintype.card τ : ℝ)⁻¹ * ∑ i, Y (ξ i)) 2 μ :=
    (memLp_finsetSum univ fun i _ => hX i).const_mul _
  have hmean : μ[fun ξ : τ → Ξ => (Fintype.card τ : ℝ)⁻¹ * ∑ i, Y (ξ i)] = ∫ x, Y x ∂P :=
    FrozenCGMT.Bridge.int_avg P (hY.integrable one_le_two)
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
  set c := ∫ x, Y x ∂P
  refine ⟨(hZ.sub (memLp_const c)).integrable_sq, ?_⟩
  rw [← hvar, variance_eq_integral hZ.aestronglyMeasurable.aemeasurable, hmean]

end FrozenCGMT.Frozen
