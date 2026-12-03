/-
**Row averages over both sides**, `RS a b w = n⁻¹(Σ_i a(ξ_i) + Σ_j b(ς_j))`: mean, variance, all moments. Also the
second moments of the deviations `devLi`, `devRi`, and the integration of a bound over a product (`prod_bound`).
-/
import FrozenCGMT.Ridge.Anneal
import FrozenCGMT.W2.RatesIID

open MeasureTheory ProbabilityTheory Finset FrozenCGMT.Bridge FrozenCGMT.Gauss
open FrozenCGMT.Est (Consts)

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxSynthPendingDepth 3

namespace FrozenCGMT.Annealed

/-- **Integrating a sectionwise bound.** -/
theorem prod_bound {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] {P : Measure Ω₁} {ν : Measure Ω₂}
    [SFinite P] [SFinite ν] {f : Ω₁ × Ω₂ → ℝ} (hm : AEStronglyMeasurable f (P.prod ν)) (h0 : ∀ p, 0 ≤ f p)
    (hs : ∀ w, Integrable (fun g => f (w, g)) ν) {b : Ω₁ → ℝ} (hb : Integrable b P)
    (h : ∀ w, ∫ g, f (w, g) ∂ν ≤ b w) :
    Integrable f (P.prod ν) ∧ ∫ p, f p ∂(P.prod ν) ≤ ∫ w, b w ∂P := by
  have hn : ∀ w, ∫ g, ‖f (w, g)‖ ∂ν = ∫ g, f (w, g) ∂ν := fun w =>
    integral_congr_ae (Filter.Eventually.of_forall fun g => by simp [abs_of_nonneg (h0 _)])
  have hi : Integrable f (P.prod ν) := by
    refine (integrable_prod_iff hm).2 ⟨Filter.Eventually.of_forall hs, ?_⟩
    refine hb.mono' hm.norm.integral_prod_right' (Filter.Eventually.of_forall fun w => ?_)
    rw [hn, Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun g => h0 _)]
    exact h w
  refine ⟨hi, ?_⟩
  rw [integral_prod _ hi]
  exact integral_mono hi.integral_prod_left hb h

/-- **`E (τ⁻¹Σ_i Y(ξ_i) − EY)² = Var Y/|τ|`.** -/
theorem avg_sq_dev {τ Ξ : Type*} [Fintype τ] [Nonempty τ] [MeasurableSpace Ξ] (P : Measure Ξ)
    [IsProbabilityMeasure P] {Y : Ξ → ℝ} (hY : MemLp Y 2 P) :
    Integrable (fun ξ => ((Fintype.card τ : ℝ)⁻¹ * ∑ i, Y (ξ i) - ∫ x, Y x ∂P) ^ 2)
      (Measure.pi fun _ : τ => P) ∧
    ∫ ξ, ((Fintype.card τ : ℝ)⁻¹ * ∑ i, Y (ξ i) - ∫ x, Y x ∂P) ^ 2 ∂(Measure.pi fun _ : τ => P) =
      variance Y P / Fintype.card τ := by
  set μ := Measure.pi fun _ : τ => P
  have hm : (0 : ℝ) < Fintype.card τ := by exact_mod_cast Fintype.card_pos
  have mp : ∀ i, MeasurePreserving (Function.eval i) μ P := fun i => measurePreserving_eval _ i
  have hX : ∀ i, MemLp (fun ξ : τ → Ξ => Y (ξ i)) 2 μ := fun i => hY.comp_measurePreserving (mp i)
  have hZ : MemLp (fun ξ : τ → Ξ => (Fintype.card τ : ℝ)⁻¹ * ∑ i, Y (ξ i)) 2 μ :=
    (memLp_finsetSum univ fun i _ => hX i).const_mul _
  have hmean : μ[fun ξ : τ → Ξ => (Fintype.card τ : ℝ)⁻¹ * ∑ i, Y (ξ i)] = ∫ x, Y x ∂P :=
    int_avg P (hY.integrable one_le_two)
  have hind : iIndepFun (fun i (ξ : τ → Ξ) => Y (ξ i)) μ :=
    iIndepFun_pi (X := fun _ => Y) fun _ => hY.aestronglyMeasurable.aemeasurable
  have hvar : variance (fun ξ : τ → Ξ => (Fintype.card τ : ℝ)⁻¹ * ∑ i, Y (ξ i)) μ =
      variance Y P / Fintype.card τ := by
    rw [variance_const_mul]
    have e : (fun ξ : τ → Ξ => ∑ i, Y (ξ i)) = ∑ i, fun ξ : τ → Ξ => Y (ξ i) := by
      ext ξ; simp [Finset.sum_apply]
    rw [e, IndepFun.variance_sum (fun i _ => hX i) (fun i _ j _ hij => hind.indepFun hij)]
    simp_rw [fun i => (mp i).variance_fun_comp (f := Y) hY.aestronglyMeasurable.aemeasurable]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp
  refine ⟨(hZ.sub (memLp_const _)).integrable_sq, ?_⟩
  rw [← hvar, variance_eq_integral hZ.aestronglyMeasurable.aemeasurable, hmean]

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  {ΞL ΞR : Type*} [MeasurableSpace ΞL] [MeasurableSpace ΞR]

local notation "nR" => (Fintype.card ι : ℝ)
local notation "pR" => (Fintype.card κ : ℝ)
local notation "W" => (ι → ΞL) × (κ → ΞR)

/-- The law of the row inputs. -/
noncomputable abbrev PW (ι κ : Type*) [Fintype ι] [Fintype κ] (PL : Measure ΞL) (PR : Measure ΞR) :
    Measure ((ι → ΞL) × (κ → ΞR)) :=
  (Measure.pi fun _ : ι => PL).prod (Measure.pi fun _ : κ => PR)

/-- `n⁻¹(Σ_i a(ξ_i) + Σ_j b(ς_j))`. -/
noncomputable def RS (a : ΞL → ℝ) (b : ΞR → ℝ) (w : W) : ℝ := nR⁻¹ * (∑ i, a (w.1 i) + ∑ j, b (w.2 j))

lemma RS_nonneg {a : ΞL → ℝ} {b : ΞR → ℝ} (ha : ∀ x, 0 ≤ a x) (hb : ∀ x, 0 ≤ b x) (w : W) : 0 ≤ RS a b w :=
  mul_nonneg (by positivity) (add_nonneg (sum_nonneg fun _ _ => ha _) (sum_nonneg fun _ _ => hb _))

variable (PL : Measure ΞL) (PR : Measure ΞR) [IsProbabilityMeasure PL] [IsProbabilityMeasure PR]

/-- The mean of `RS a b`. -/
noncomputable def RSm (α : ℝ) (a : ΞL → ℝ) (b : ΞR → ℝ) : ℝ := ∫ x, a x ∂PL + α⁻¹ * ∫ x, b x ∂PR

omit [DecidableEq ι] [DecidableEq κ] in
lemma evalL_mp (i : ι) : MeasurePreserving (fun w : W => w.1 i) (PW ι κ PL PR) PL :=
  (measurePreserving_eval (fun _ : ι => PL) i).comp measurePreserving_fst

omit [DecidableEq ι] [DecidableEq κ] in
lemma evalR_mp (j : κ) : MeasurePreserving (fun w : W => w.2 j) (PW ι κ PL PR) PR :=
  (measurePreserving_eval (fun _ : κ => PR) j).comp measurePreserving_snd

omit [DecidableEq ι] [DecidableEq κ] [MeasurableSpace ΞL] [MeasurableSpace ΞR] in
lemma mp_integral {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ] {μ : Measure Ω} {P : Measure Ξ}
    {e : Ω → Ξ} (he : MeasurePreserving e μ P) {f : Ξ → ℝ} (hf : Integrable f P) :
    Integrable (fun w => f (e w)) μ ∧ ∫ w, f (e w) ∂μ = ∫ x, f x ∂P := by
  refine ⟨he.integrable_comp_of_integrable hf, ?_⟩
  have h := integral_map he.measurable.aemeasurable (f := f) (by rw [he.map_eq]; exact hf.aestronglyMeasurable)
  rw [he.map_eq] at h
  exact h.symm

theorem RS_int (Q : Consts ι κ) {a : ΞL → ℝ} {b : ΞR → ℝ} (ha : Integrable a PL) (hb : Integrable b PR) :
    Integrable (RS (ι := ι) (κ := κ) a b) (PW ι κ PL PR) ∧
      ∫ w, RS (ι := ι) (κ := κ) a b w ∂(PW ι κ PL PR) = RSm PL PR Q.α a b := by
  have hn := nR_pos Q
  have hL := fun i : ι => mp_integral (evalL_mp (κ := κ) PL PR i) ha
  have hR := fun j : κ => mp_integral (evalR_mp (ι := ι) PL PR j) hb
  have sL := integrable_finsetSum univ fun i _ => (hL i).1
  have sR := integrable_finsetSum univ fun j _ => (hR j).1
  refine ⟨(sL.add sR).const_mul _, ?_⟩
  simp only [RS, RSm]
  rw [integral_const_mul, integral_add sL sR, integral_finsetSum _ fun i _ => (hL i).1,
    integral_finsetSum _ fun j _ => (hR j).1]
  simp only [(hL _).2, (hR _).2, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [mul_add, ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hn.ne', Ridge.card_ratio Q, one_mul]

/-- `RS(a, b)^k ≤ (1 + α⁻¹)^k RS(a^k, b^k)`. -/
theorem RS_pow_le (Q : Consts ι κ) {a : ΞL → ℝ} {b : ΞR → ℝ} (ha : ∀ x, 0 ≤ a x) (hb : ∀ x, 0 ≤ b x) (k : ℕ)
    (w : W) : RS a b w ^ k ≤ (1 + Q.α⁻¹) ^ k * RS (fun x => a x ^ k) (fun x => b x ^ k) w := by
  have hn := nR_pos Q
  have hα := Q.hα
  have hcard : (Fintype.card (ι ⊕ κ) : ℝ) = nR * (1 + Q.α⁻¹) := by rw [card_sum, np_sum Q]
  rcases k with _ | k
  · simp only [pow_zero, one_mul, RS, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    rw [mul_add, inv_mul_cancel₀ hn.ne']
    have : 0 ≤ nR⁻¹ * pR := by positivity
    linarith
  set f : ι ⊕ κ → ℝ := Sum.elim (fun i => a (w.1 i)) (fun j => b (w.2 j))
  have hf : ∀ r ∈ (univ : Finset (ι ⊕ κ)), 0 ≤ f r := fun r _ => by
    rcases r with i | j; exacts [ha _, hb _]
  have h := pow_sum_div_card_le_sum_pow hf k
  have e1 : ∑ r, f r = ∑ i, a (w.1 i) + ∑ j, b (w.2 j) := by rw [Fintype.sum_sum_type]; rfl
  have e2 : ∑ r, f r ^ (k + 1) = ∑ i, a (w.1 i) ^ (k + 1) + ∑ j, b (w.2 j) ^ (k + 1) := by
    rw [Fintype.sum_sum_type]; rfl
  rw [e1, e2, Finset.card_univ, hcard] at h
  have hc : 0 < nR * (1 + Q.α⁻¹) := by positivity
  rw [div_le_iff₀ (by positivity)] at h
  set T := ∑ i, a (w.1 i) ^ (k + 1) + ∑ j, b (w.2 j) ^ (k + 1)
  have hT : 0 ≤ T := add_nonneg (sum_nonneg fun _ _ => pow_nonneg (ha _) _)
    (sum_nonneg fun _ _ => pow_nonneg (hb _) _)
  have h1 : (1:ℝ) ≤ 1 + Q.α⁻¹ := by have := inv_pos.2 hα; linarith
  calc RS a b w ^ (k + 1) = (nR⁻¹) ^ (k + 1) * (∑ i, a (w.1 i) + ∑ j, b (w.2 j)) ^ (k + 1) := by
        rw [RS, mul_pow]
    _ ≤ (nR⁻¹) ^ (k + 1) * (T * (nR * (1 + Q.α⁻¹)) ^ k) := mul_le_mul_of_nonneg_left h (by positivity)
    _ = (1 + Q.α⁻¹) ^ k * (nR⁻¹ * T) := by
        have e : (nR⁻¹) ^ k * nR ^ k = 1 := by rw [← mul_pow, inv_mul_cancel₀ hn.ne', one_pow]
        rw [mul_pow, pow_succ]
        linear_combination ((1 + Q.α⁻¹) ^ k * nR⁻¹ * T) * e
    _ ≤ (1 + Q.α⁻¹) ^ (k + 1) * (nR⁻¹ * T) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h1 (Nat.le_succ k)) (by positivity)
    _ = _ := rfl

/-- The bound on the `k`-th moment of `RS a b`. -/
noncomputable def RSk (α : ℝ) (a : ΞL → ℝ) (b : ΞR → ℝ) (k : ℕ) : ℝ :=
  (1 + α⁻¹) ^ k * RSm PL PR α (fun x => a x ^ k) (fun x => b x ^ k)

theorem RS_moment (Q : Consts ι κ) {a : ΞL → ℝ} {b : ΞR → ℝ} (ha : ∀ x, 0 ≤ a x) (hb : ∀ x, 0 ≤ b x)
    (ma : AEStronglyMeasurable a PL) (mb : AEStronglyMeasurable b PR) (k : ℕ)
    (hka : Integrable (fun x => a x ^ k) PL) (hkb : Integrable (fun x => b x ^ k) PR) :
    Integrable (fun w => RS (ι := ι) (κ := κ) a b w ^ k) (PW ι κ PL PR) ∧
      ∫ w, RS (ι := ι) (κ := κ) a b w ^ k ∂(PW ι κ PL PR) ≤ RSk PL PR Q.α a b k := by
  obtain ⟨i1, e1⟩ := RS_int PL PR Q hka hkb
  have hm : AEStronglyMeasurable (RS (ι := ι) (κ := κ) a b) (PW ι κ PL PR) := by
    have hL := fun i : ι => ma.comp_measurePreserving (evalL_mp (κ := κ) PL PR i)
    have hR := fun j : κ => mb.comp_measurePreserving (evalR_mp (ι := ι) PL PR j)
    exact ((Finset.aestronglyMeasurable_fun_sum univ fun i _ => hL i).add
      (Finset.aestronglyMeasurable_fun_sum univ fun j _ => hR j)).const_mul _
  have hi : Integrable (fun w => RS (ι := ι) (κ := κ) a b w ^ k) (PW ι κ PL PR) :=
    (i1.const_mul ((1 + Q.α⁻¹) ^ k)).mono' (hm.pow k) (Filter.Eventually.of_forall fun w => by
      rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (RS_nonneg ha hb w) _)]
      exact RS_pow_le Q ha hb k w)
  refine ⟨hi, (integral_mono hi (i1.const_mul _) fun w => RS_pow_le Q ha hb k w).trans (le_of_eq ?_)⟩
  rw [integral_const_mul, e1]; rfl

/-- **`E(RS − E RS)² ≤ 2(Var a + α⁻¹ Var b)/n`.** -/
theorem RS_var [Nonempty ι] [Nonempty κ] (Q : Consts ι κ) {a : ΞL → ℝ} {b : ΞR → ℝ} (ha : MemLp a 2 PL)
    (hb : MemLp b 2 PR) :
    Integrable (fun w => (RS (ι := ι) (κ := κ) a b w - RSm PL PR Q.α a b) ^ 2) (PW ι κ PL PR) ∧
      ∫ w, (RS (ι := ι) (κ := κ) a b w - RSm PL PR Q.α a b) ^ 2 ∂(PW ι κ PL PR) ≤
        2 * (variance a PL + Q.α⁻¹ * variance b PR) / nR := by
  have hn := nR_pos Q
  have hp := pR_pos Q
  have hα := Q.hα
  obtain ⟨iL, eL⟩ := avg_sq_dev (τ := ι) PL ha
  obtain ⟨iR, eR⟩ := avg_sq_dev (τ := κ) PR hb
  set dL : (ι → ΞL) → ℝ := fun ξ => nR⁻¹ * ∑ i, a (ξ i) - ∫ x, a x ∂PL
  set dR : (κ → ΞR) → ℝ := fun ς => pR⁻¹ * ∑ j, b (ς j) - ∫ x, b x ∂PR
  have hsplit : ∀ w : W, RS a b w - RSm PL PR Q.α a b = dL w.1 + Q.α⁻¹ * dR w.2 := fun w => by
    simp only [RS, RSm, dL, dR]
    have e : nR⁻¹ = Q.α⁻¹ * pR⁻¹ := by rw [Q.hnp]; field_simp
    rw [mul_add, mul_sub, ← mul_assoc Q.α⁻¹, ← e]; ring
  have hiL : Integrable (fun w : W => dL w.1 ^ 2) (PW ι κ PL PR) := iL.comp_fst _
  have hiR : Integrable (fun w : W => dR w.2 ^ 2) (PW ι κ PL PR) := iR.comp_snd _
  have hb' : Integrable (fun w : W => 2 * dL w.1 ^ 2 + 2 * Q.α⁻¹ ^ 2 * dR w.2 ^ 2) (PW ι κ PL PR) :=
    (hiL.const_mul _).add (hiR.const_mul _)
  have hpt : ∀ w : W, (RS a b w - RSm PL PR Q.α a b) ^ 2 ≤ 2 * dL w.1 ^ 2 + 2 * Q.α⁻¹ ^ 2 * dR w.2 ^ 2 :=
    fun w => by rw [hsplit]; nlinarith [sq_nonneg (dL w.1 - Q.α⁻¹ * dR w.2)]
  have hi : Integrable (fun w => (RS (ι := ι) (κ := κ) a b w - RSm PL PR Q.α a b) ^ 2) (PW ι κ PL PR) := by
    refine hb'.mono' ?_ (Filter.Eventually.of_forall fun w => ?_)
    · exact (((RS_int PL PR Q (ha.integrable one_le_two) (hb.integrable one_le_two)).1.aestronglyMeasurable).sub
        aestronglyMeasurable_const).pow 2
    · rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hpt w
  refine ⟨hi, (integral_mono hi hb' hpt).trans (le_of_eq ?_)⟩
  have e1 : ∫ w : W, dL w.1 ^ 2 ∂(PW ι κ PL PR) = variance a PL / nR := by
    rw [integral_fun_fst (f := fun ξ => dL ξ ^ 2)]; simpa using eL
  have e2 : ∫ w : W, dR w.2 ^ 2 ∂(PW ι κ PL PR) = variance b PR / pR := by
    rw [integral_fun_snd (f := fun ξ => dR ξ ^ 2)]; simpa using eR
  rw [integral_add (hiL.const_mul _) (hiR.const_mul _), integral_const_mul, integral_const_mul, e1, e2, Q.hnp]
  field_simp

end FrozenCGMT.Annealed
