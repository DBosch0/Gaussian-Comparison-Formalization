/-
**Shifted Legendre polynomials: endpoint values, the derivative identity, spans.**

* `eval_zero_Lp`, `eval_one_Lp`: `Lp n (0) = 1`, `Lp n (1) = (−1)ⁿ`.
* `eq_zero_of_int_sq`: a polynomial with `∫₀¹ r² = 0` is zero.
* `deriv_id`: `Lp'_{n+1} − Lp'_{n−1} = −2(2n+1) Lp_n` for `n ≥ 1`; `deriv_id0`: `Lp'_1 = −2 Lp_0`.
* `span_Lp`: every polynomial of degree `< N` is a combination of `Lp_0, …, Lp_{N−1}`.
-/
import FrozenCGMT.Legendre.Basic

open Polynomial intervalIntegral Nat MeasureTheory

set_option linter.unusedVariables false

namespace FrozenCGMT.Legendre

lemma eval_Lp (n : ℕ) (x : ℝ) : (Lp n).eval x = aeval x (shiftedLegendre n) := by
  rw [Lp, eval_map, aeval_def]; rfl

lemma coeff_Lp' (n k : ℕ) : (Lp n).coeff k = (-1) ^ k * (n.choose k : ℝ) * ((n + k).choose n : ℝ) := by
  rw [Lp, coeff_map, coeff_shiftedLegendre]; simp

lemma eval_zero_Lp (n : ℕ) : (Lp n).eval 0 = 1 := by
  rw [← coeff_zero_eq_eval_zero, coeff_Lp']; simp

lemma eval_one_Lp (n : ℕ) : (Lp n).eval 1 = (-1) ^ n := by
  rw [eval_Lp, shiftedLegendre_eval_symm, sub_self, ← eval_Lp, eval_zero_Lp, mul_one]

/-- A polynomial with vanishing `L²(0,1)` norm is zero. -/
lemma eq_zero_of_int_sq {r : ℝ[X]} (h : ∫ x in (0:ℝ)..1, r.eval x * r.eval x = 0) : r = 0 := by
  by_contra hr
  have hfin : {x | IsRoot r x}.Finite := finite_setOfPred_isRoot hr
  have hpos : 0 < ∫ x in (0:ℝ)..1, r.eval x * r.eval x := by
    rw [integral_pos_iff_support_of_nonneg_ae' (ae_of_all _ fun x => mul_self_nonneg _)
      ((r.continuous.mul r.continuous).intervalIntegrable _ _)]
    refine ⟨one_pos, ?_⟩
    have hsub : Set.Ioc (0:ℝ) 1 \ {x | IsRoot r x} ⊆ Function.support (fun x => r.eval x * r.eval x) ∩
        Set.Ioc 0 1 := by
      intro x hx
      refine ⟨?_, hx.1⟩
      simp only [Function.mem_support, ne_eq, mul_self_eq_zero]
      exact hx.2
    refine lt_of_lt_of_le ?_ (measure_mono hsub)
    rw [measure_diff_null (hfin.countable.measure_zero _)]
    simp
  linarith

/-- The leading-coefficient identity `(n+1)·C(2n+2, n+1) = 2(2n+1)·C(2n, n)`. -/
lemma choose_id (n : ℕ) : ((n : ℝ) + 1) * ((2 * (n + 1)).choose (n + 1) : ℝ) = 2 * (2 * n + 1) * ((2 * n).choose n : ℝ) := by
  have h1 := Nat.add_one_mul_choose_eq (2 * n + 1) n
  have h2 := Nat.add_one_mul_choose_eq (2 * n) n
  have h3 : (2 * n + 1).choose (n + 1) = (2 * n + 1).choose n := by
    rw [Nat.choose_symm_of_eq_add]; ring
  rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring]
  have e1 : ((2 * n + 1 + 1 : ℕ) : ℝ) * ((2 * n + 1).choose n : ℝ) = (((2 * n + 1 + 1).choose (n + 1)) : ℝ) * ((n : ℝ) + 1) := by
    exact_mod_cast h1
  have e2 : ((2 * n + 1 : ℕ) : ℝ) * ((2 * n).choose n : ℝ) = (((2 * n + 1).choose (n + 1)) : ℝ) * ((n : ℝ) + 1) := by
    exact_mod_cast h2
  rw [h3] at e2
  push_cast at e1 e2
  have hn : (n : ℝ) + 1 ≠ 0 := by positivity
  apply mul_left_cancel₀ hn
  nlinarith [e1, e2]

/-- Integration by parts against a polynomial whose endpoint values vanish. -/
lemma ibp0 {p : ℝ[X]} (h0 : p.eval 0 = 0) (h1 : p.eval 1 = 0) (q : ℝ[X]) :
    ∫ x in (0:ℝ)..1, (derivative p).eval x * q.eval x = -∫ x in (0:ℝ)..1, p.eval x * (derivative q).eval x := by
  rw [ibp, h0, h1]; ring

lemma orth_deriv {n : ℕ} {q : ℝ[X]} (hq : q.natDegree ≤ n) :
    ∫ x in (0:ℝ)..1, (Lp n).eval x * (derivative q).eval x = 0 := by
  by_cases hd : derivative q = 0
  · simp [hd]
  · apply orth
    have : q.natDegree ≠ 0 := fun h => hd (by rw [derivative_of_natDegree_zero h])
    exact (natDegree_derivative_lt this).trans_le hq

/-- **The derivative identity.** -/
theorem deriv_id {n : ℕ} (hn : 1 ≤ n) :
    derivative (Lp (n + 1)) - derivative (Lp (n - 1)) = C (-2 * (2 * n + 1) : ℝ) * Lp n := by
  set r := derivative (Lp (n + 1)) - derivative (Lp (n - 1)) - C (-2 * (2 * n + 1 : ℝ)) * Lp n
  -- degree
  have hdeg : r.natDegree < n := by
    have d1 : (derivative (Lp (n + 1))).natDegree ≤ n :=
      (natDegree_derivative_le _).trans (by rw [natDegree_Lp]; omega)
    have d2 : (derivative (Lp (n - 1))).natDegree ≤ n :=
      (natDegree_derivative_le _).trans (by rw [natDegree_Lp]; omega)
    have d3 : (C (-2 * (2 * n + 1 : ℝ)) * Lp n).natDegree ≤ n :=
      (natDegree_C_mul_le _ _).trans (by rw [natDegree_Lp])
    have hle : r.natDegree ≤ n := (natDegree_sub_le_of_le (natDegree_sub_le_of_le d1 d2) d3).trans (by simp)
    have hc : r.coeff n = 0 := by
      simp only [r, coeff_sub, coeff_derivative, coeff_C_mul]
      rw [coeff_eq_zero_of_natDegree_lt (p := Lp (n - 1)) (by rw [natDegree_Lp]; omega), zero_mul, sub_zero,
        coeff_Lp, coeff_Lp]
      have := choose_id n
      rw [pow_succ]
      push_cast
      linear_combination (-(-1 : ℝ) ^ n) * this
    rcases Nat.lt_or_ge r.natDegree n with h | h
    · exact h
    · have hrn : r.natDegree = n := le_antisymm hle h
      by_contra
      have hr0 : r ≠ 0 := by
        intro h0; rw [h0, natDegree_zero] at hrn; omega
      have := leadingCoeff_ne_zero.2 hr0
      rw [leadingCoeff, hrn, hc] at this
      exact this rfl
  -- orthogonality to lower degrees
  have horth : ∀ q : ℝ[X], q.natDegree < n → ∫ x in (0:ℝ)..1, r.eval x * q.eval x = 0 := by
    intro q hq
    set p := Lp (n + 1) - Lp (n - 1)
    have hp0 : p.eval 0 = 0 := by simp [p, eval_zero_Lp]
    have hp1 : p.eval 1 = 0 := by
      simp only [p, eval_sub, eval_one_Lp]
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      simp [pow_succ]
    have e : r = derivative p - C (-2 * (2 * n + 1 : ℝ)) * Lp n := by simp [r, p, derivative_sub]
    have hint : ∀ f g : ℝ[X], IntervalIntegrable (fun x => f.eval x * g.eval x) volume 0 1 :=
      fun f g => (f.continuous.mul g.continuous).intervalIntegrable _ _
    have hsplit : ∫ x in (0:ℝ)..1, r.eval x * q.eval x =
        (∫ x in (0:ℝ)..1, (derivative p).eval x * q.eval x) -
          (-2 * (2 * n + 1 : ℝ)) * ∫ x in (0:ℝ)..1, (Lp n).eval x * q.eval x := by
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub (hint _ _)
        ((hint _ _).const_mul _)]
      refine integral_congr fun x _ => ?_
      simp only [e, eval_sub, eval_mul, eval_C]; ring
    rw [hsplit, orth hq, mul_zero, sub_zero, ibp0 hp0 hp1]
    have hs : ∫ x in (0:ℝ)..1, p.eval x * (derivative q).eval x =
        (∫ x in (0:ℝ)..1, (Lp (n + 1)).eval x * (derivative q).eval x) -
          ∫ x in (0:ℝ)..1, (Lp (n - 1)).eval x * (derivative q).eval x := by
      rw [← intervalIntegral.integral_sub (hint _ _) (hint _ _)]
      exact integral_congr fun x _ => by simp only [p, eval_sub]; ring
    rw [hs, orth_deriv (by omega), orth_deriv (by omega)]; simp
  have := eq_zero_of_int_sq (horth r hdeg)
  simp only [r, sub_eq_zero] at this
  exact this

theorem deriv_id0 : derivative (Lp 1) = C (-2) * Lp 0 := by
  ext k
  simp only [coeff_derivative, coeff_C_mul, coeff_Lp']
  rcases k with _ | k
  · simp
  · simp [Nat.choose_eq_zero_of_lt]

/-- **Span**: every polynomial of degree `< N` is a combination of `Lp_0, …, Lp_{N−1}`. -/
theorem span_Lp : ∀ N : ℕ, ∀ q : ℝ[X], q.natDegree < N ∨ q = 0 →
    ∃ a : ℕ → ℝ, q = ∑ l ∈ Finset.range N, C (a l) * Lp l := by
  intro N
  induction N with
  | zero =>
    intro q hq
    rcases hq with h | h
    · omega
    · exact ⟨0, by simp [h]⟩
  | succ N ih =>
    intro q hq
    have hlead : (Lp N).coeff N ≠ 0 := by
      rw [coeff_Lp]; simp [Nat.choose_pos (show N ≤ 2 * N by omega) |>.ne']
    set c := q.coeff N / (Lp N).coeff N
    set q' := q - C c * Lp N
    have hq' : q'.natDegree < N ∨ q' = 0 := by
      by_cases h0 : q' = 0
      · exact Or.inr h0
      left
      have hle : q'.natDegree ≤ N := by
        refine (natDegree_sub_le_of_le (m := N) (n := N) ?_ ((natDegree_C_mul_le _ _).trans
          (by rw [natDegree_Lp]))).trans (by simp)
        rcases hq with h | h
        · omega
        · simp [h]
      have hc : q'.coeff N = 0 := by
        simp only [q', c, coeff_sub, coeff_C_mul]; field_simp; ring
      rcases Nat.lt_or_ge q'.natDegree N with h | h
      · exact h
      · have hrn : q'.natDegree = N := le_antisymm hle h
        have := leadingCoeff_ne_zero.2 h0
        rw [leadingCoeff, hrn, hc] at this
        exact absurd rfl this
    obtain ⟨a, ha⟩ := ih q' hq'
    refine ⟨Function.update a N c, ?_⟩
    rw [Finset.sum_range_succ, Function.update_self]
    have : ∑ l ∈ Finset.range N, C (Function.update a N c l) * Lp l = ∑ l ∈ Finset.range N, C (a l) * Lp l :=
      Finset.sum_congr rfl fun l hl => by
        rw [Function.update_of_ne (by simp at hl; omega)]
    rw [this, ← ha]; simp [q']

end FrozenCGMT.Legendre
