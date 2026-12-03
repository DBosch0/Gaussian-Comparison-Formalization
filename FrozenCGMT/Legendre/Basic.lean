/-
**Shifted Legendre polynomials on `[0, 1]`: orthogonality and norms.**

`Lp n = shiftedLegendre n` over `ℝ` (Mathlib: definition and Rodrigues' formula `n! Lp n = Dⁿ(Xⁿ(1−X)ⁿ)`).

* `ibp`: integration by parts for polynomials on `[0, 1]`.
* `iterD_vanish`: `Dᵏ(Xⁿ(1−X)ⁿ)` vanishes at `0` and `1` for `k < n`.
* `ibp_iter`: `∫₀¹ Dⁿu · q = (−1)ᵐ ∫₀¹ Dⁿ⁻ᵐu · Dᵐq` for `m ≤ n`.
* `orth`: `∫₀¹ Lp n · q = 0` whenever `deg q < n`; `orth_ne`: `∫ Lp m Lp n = 0` for `m ≠ n`.
* `beta_nat`: `∫₀¹ xᵃ(1−x)ᵇ = a! b!/(a+b+1)!`.
* `norm_sq`: `∫₀¹ Lp n² = 1/(2n+1)`.
-/
import Mathlib

open Polynomial intervalIntegral Nat

set_option linter.unusedVariables false

namespace FrozenCGMT.Legendre

/-- The shifted Legendre polynomial over `ℝ`. -/
noncomputable def Lp (n : ℕ) : ℝ[X] := (shiftedLegendre n).map (Int.castRingHom ℝ)

/-- `uₙ = Xⁿ(1−X)ⁿ`. -/
noncomputable def u (n : ℕ) : ℝ[X] := X ^ n * (1 - X) ^ n

lemma rodrigues (n : ℕ) : (n ! : ℝ[X]) * Lp n = derivative^[n] (u n) := by
  have := congrArg (Polynomial.map (Int.castRingHom ℝ)) (factorial_mul_shiftedLegendre_eq n)
  rw [Polynomial.map_mul, ← iterate_derivative_map] at this
  simpa [Lp, u] using this

/-- **Integration by parts on `[0, 1]`.** -/
lemma ibp (p q : ℝ[X]) :
    ∫ x in (0:ℝ)..1, (derivative p).eval x * q.eval x =
      p.eval 1 * q.eval 1 - p.eval 0 * q.eval 0 - ∫ x in (0:ℝ)..1, p.eval x * (derivative q).eval x := by
  have h := integral_mul_deriv_eq_deriv_mul (a := 0) (b := 1) (u := fun x => q.eval x)
    (v := fun x => p.eval x) (u' := fun x => (derivative q).eval x) (v' := fun x => (derivative p).eval x)
    (fun x _ => q.hasDerivAt x) (fun x _ => p.hasDerivAt x)
    ((derivative q).continuous.intervalIntegrable 0 1) ((derivative p).continuous.intervalIntegrable 0 1)
  have e1 : ∫ x in (0:ℝ)..1, (derivative p).eval x * q.eval x = ∫ x in (0:ℝ)..1, q.eval x * (derivative p).eval x :=
    integral_congr fun x _ => mul_comm _ _
  have e2 : ∫ x in (0:ℝ)..1, p.eval x * (derivative q).eval x = ∫ x in (0:ℝ)..1, (derivative q).eval x * p.eval x :=
    integral_congr fun x _ => mul_comm _ _
  rw [e1, h, e2]; ring

/-- Iterated derivatives keep a factor `(X − a)^{m−k}`. -/
lemma iterD_factor (a : ℝ) (m : ℕ) (g : ℝ[X]) : ∀ k ≤ m, ∃ h : ℝ[X],
    derivative^[k] ((X - C a) ^ m * g) = (X - C a) ^ (m - k) * h := by
  intro k
  induction k with
  | zero => intro _; exact ⟨g, by simp⟩
  | succ k ih =>
    intro hk
    obtain ⟨h, hh⟩ := ih (by omega)
    refine ⟨((m - k : ℕ) : ℝ[X]) * h + (X - C a) * derivative h, ?_⟩
    rw [Function.iterate_succ_apply', hh, derivative_mul, derivative_X_sub_C_pow]
    obtain ⟨j, hj⟩ : ∃ j, m - k = j + 1 := ⟨m - k - 1, by omega⟩
    rw [hj, show m - (k + 1) = j by omega]
    simp only [Nat.cast_add, Nat.cast_one, add_tsub_cancel_right, pow_succ, map_add, map_one, map_natCast]
    ring

lemma eval_iterD_factor (a : ℝ) (m : ℕ) (g : ℝ[X]) {k : ℕ} (hk : k < m) :
    (derivative^[k] ((X - C a) ^ m * g)).eval a = 0 := by
  obtain ⟨h, hh⟩ := iterD_factor a m g k hk.le
  rw [hh, eval_mul, eval_pow, eval_sub, eval_X, eval_C, sub_self, zero_pow (by omega), zero_mul]

lemma iterD_vanish {n k : ℕ} (hk : k < n) :
    (derivative^[k] (u n)).eval 0 = 0 ∧ (derivative^[k] (u n)).eval 1 = 0 := by
  constructor
  · have := eval_iterD_factor 0 n ((1 - X) ^ n) hk
    simpa [u] using this
  · have e : u n = (X - C 1) ^ n * ((-1) ^ n * X ^ n) := by
      simp only [u, map_one]
      rw [show (1 - X : ℝ[X]) = (-1) * (X - 1) by ring, mul_pow]; ring
    rw [e]; exact eval_iterD_factor 1 n _ hk

/-- **Iterated integration by parts.** -/
lemma ibp_iter (n : ℕ) (q : ℝ[X]) : ∀ m ≤ n,
    ∫ x in (0:ℝ)..1, (derivative^[n] (u n)).eval x * q.eval x =
      (-1) ^ m * ∫ x in (0:ℝ)..1, (derivative^[n - m] (u n)).eval x * (derivative^[m] q).eval x := by
  intro m
  induction m with
  | zero => intro _; simp
  | succ m ih =>
    intro hm
    rw [ih (by omega)]
    have e : n - m = (n - (m + 1)) + 1 := by omega
    rw [e, Function.iterate_succ_apply', ibp]
    obtain ⟨h0, h1⟩ := iterD_vanish (n := n) (k := n - (m + 1)) (by omega)
    rw [h0, h1, ← Function.iterate_succ_apply' derivative m q]
    ring

/-- **Orthogonality to lower-degree polynomials.** -/
theorem orth {n : ℕ} {q : ℝ[X]} (hq : q.natDegree < n) : ∫ x in (0:ℝ)..1, (Lp n).eval x * q.eval x = 0 := by
  have h := ibp_iter n q n le_rfl
  rw [iterate_derivative_eq_zero hq] at h
  simp only [eval_zero, mul_zero, integral_zero] at h
  have hf : (n ! : ℝ) ≠ 0 := by positivity
  have e : ∀ x, (derivative^[n] (u n)).eval x = (n ! : ℝ) * (Lp n).eval x := fun x => by
    rw [← rodrigues]; simp
  simp_rw [e, mul_assoc] at h
  rw [intervalIntegral.integral_const_mul] at h
  rcases mul_eq_zero.1 h with h | h
  · exact absurd h hf
  · exact h

lemma natDegree_Lp (n : ℕ) : (Lp n).natDegree = n := by
  rw [Lp, natDegree_map_eq_of_injective (RingHom.injective_int (Int.castRingHom ℝ))]; simp

theorem orth_ne {m n : ℕ} (h : m ≠ n) : ∫ x in (0:ℝ)..1, (Lp m).eval x * (Lp n).eval x = 0 := by
  rcases lt_or_gt_of_ne h with h | h
  · rw [show (∫ x in (0:ℝ)..1, (Lp m).eval x * (Lp n).eval x) = ∫ x in (0:ℝ)..1, (Lp n).eval x * (Lp m).eval x
      from integral_congr fun x _ => mul_comm _ _]
    exact orth (by rw [natDegree_Lp]; exact h)
  · exact orth (by rw [natDegree_Lp]; exact h)

/-- `Dⁿ p = n! · coeff_n(p)` for `deg p ≤ n`. -/
lemma iterD_top (p : ℝ[X]) {n : ℕ} (hp : p.natDegree ≤ n) :
    derivative^[n] p = C ((n ! : ℝ) * p.coeff n) := by
  have hd : (derivative^[n] p).natDegree ≤ 0 := (natDegree_iterate_derivative p n).trans (by omega)
  rw [eq_C_of_natDegree_le_zero hd, coeff_iterate_derivative, zero_add, Nat.descFactorial_self, nsmul_eq_mul]

lemma coeff_Lp (n : ℕ) : (Lp n).coeff n = (-1) ^ n * ((2 * n).choose n : ℝ) := by
  rw [Lp, coeff_map, coeff_shiftedLegendre]; simp [two_mul]

/-- **Beta integral.** -/
theorem beta_nat (a b : ℕ) :
    ∫ x in (0:ℝ)..1, x ^ a * (1 - x) ^ b = (a ! * b ! : ℝ) / ((a + b + 1) ! : ℝ) := by
  induction b generalizing a with
  | zero =>
    simp only [pow_zero, mul_one, integral_pow, one_pow, ne_eq, add_eq_zero, one_ne_zero, and_false,
      not_false_eq_true, zero_pow, sub_zero, factorial_zero, Nat.cast_one, add_zero]
    rw [Nat.factorial_succ]; push_cast
    field_simp
  | succ b ih =>
    have h := ibp (C (1 / ((a : ℝ) + 1)) * X ^ (a + 1)) ((1 - X) ^ (b + 1))
    have hd1 : derivative (C (1 / ((a : ℝ) + 1)) * X ^ (a + 1)) = X ^ a := by
      rw [derivative_C_mul_X_pow]; simp only [Nat.cast_add, Nat.cast_one, add_tsub_cancel_right]
      rw [show (1 / ((a : ℝ) + 1) * ((a : ℝ) + 1)) = 1 by field_simp, C_1, one_mul]
    have hd2 : derivative ((1 - X : ℝ[X]) ^ (b + 1)) = C (-((b : ℝ) + 1)) * (1 - X) ^ b := by
      rw [derivative_pow]; simp [derivative_sub]; ring
    rw [hd1, hd2] at h
    simp only [eval_pow, eval_X, eval_mul, eval_C, eval_sub, eval_one, sub_self, zero_pow
      (Nat.succ_ne_zero b), mul_zero, zero_pow (Nat.succ_ne_zero a), zero_mul, sub_zero] at h
    rw [h]
    have e : ∫ x in (0:ℝ)..1, 1 / ((a : ℝ) + 1) * x ^ (a + 1) * (-((b : ℝ) + 1) * (1 - x) ^ b) =
        -(((b : ℝ) + 1) / ((a : ℝ) + 1)) * ∫ x in (0:ℝ)..1, x ^ (a + 1) * (1 - x) ^ b := by
      rw [← intervalIntegral.integral_const_mul]
      exact integral_congr fun x _ => by ring
    rw [e, ih (a + 1), show a + 1 + b + 1 = a + (b + 1) + 1 by ring]
    rw [Nat.factorial_succ a, Nat.factorial_succ b]
    push_cast
    have : ((a + (b + 1) + 1) ! : ℝ) ≠ 0 := by positivity
    field_simp
    ring

/-- **Norms**: `∫₀¹ Lp n² = 1/(2n+1)`. -/
theorem norm_sq (n : ℕ) : ∫ x in (0:ℝ)..1, (Lp n).eval x * (Lp n).eval x = 1 / (2 * n + 1) := by
  have h := ibp_iter n (Lp n) n le_rfl
  rw [Nat.sub_self, Function.iterate_zero_apply, iterD_top _ (natDegree_Lp n).le, coeff_Lp] at h
  have e : ∀ x, (derivative^[n] (u n)).eval x = (n ! : ℝ) * (Lp n).eval x := fun x => by
    rw [← rodrigues]; simp
  simp_rw [e, mul_assoc] at h
  rw [intervalIntegral.integral_const_mul] at h
  simp only [eval_C, u, eval_mul, eval_pow, eval_X, eval_sub, eval_one] at h
  have e2 : ∫ x in (0:ℝ)..1, x ^ n * (1 - x) ^ n * ((n ! : ℝ) * ((-1) ^ n * ((2 * n).choose n : ℝ))) =
      ((n ! : ℝ) * ((-1) ^ n * ((2 * n).choose n : ℝ))) * ∫ x in (0:ℝ)..1, x ^ n * (1 - x) ^ n := by
    rw [← intervalIntegral.integral_const_mul]; exact integral_congr fun x _ => by ring
  rw [e2, beta_nat] at h
  have hf : (n ! : ℝ) ≠ 0 := by positivity
  have hc : ((2 * n).choose n : ℝ) * n ! * n ! = (2 * n) ! := by
    have := Nat.choose_mul_factorial_mul_factorial (show n ≤ 2 * n by omega)
    rw [show 2 * n - n = n by omega] at this; exact_mod_cast this
  have h2 : ((n + n + 1) ! : ℝ) = (2 * n + 1) * (2 * n) ! := by
    rw [show n + n + 1 = 2 * n + 1 by ring, Nat.factorial_succ]; push_cast; ring
  rw [h2] at h
  have hpow : ((-1 : ℝ) ^ n) * (-1) ^ n = 1 := by rw [← mul_pow]; norm_num
  have h2n : ((2 * n) ! : ℝ) ≠ 0 := by positivity
  apply mul_left_cancel₀ hf
  rw [h]
  field_simp
  rw [sq, hpow, one_mul, ← hc]; ring

end FrozenCGMT.Legendre
