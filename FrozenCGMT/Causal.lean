/-
Paper I, `lem:causal` (Hessian bound for the causal MSR action).

In (dual, primal) ordering the Hessian at the stationary point is `[[0, B], [Bᵀ, 0]]`, and `B` is block
lower-triangular in time with diagonal entries `±1`. Writing `B = J (1 - N)` with `J` a signature
(`J * J = 1`, `‖J‖ ≤ 1`) and `N` nilpotent, `N ^ m = 0` (here `m = 3M + 1`), the Neumann series gives
  `‖B⁻¹‖ ≤ ∑_{r < m} ‖N‖^r ≤ (1 + ‖N‖)^(m - 1)`.

We prove this in an arbitrary complete normed ring (for matrices: any submultiplicative norm with
`‖1‖ = 1`, e.g. the operator norm), together with the fact that a strictly lower-triangular square matrix
of size `m` satisfies `N ^ m = 0`.
-/
import Mathlib

open Finset

namespace FrozenCGMT

section NormedRing

variable {A : Type*} [NormedRing A] [NormOneClass A]

/-- The truncated Neumann series `∑_{r<m} N^r`. -/
def neumann (N : A) (m : ℕ) : A := ∑ r ∈ range m, N ^ r

omit [NormOneClass A] in
lemma neumann_left_inv (N : A) {m : ℕ} (hN : N ^ m = 0) : neumann N m * (1 - N) = 1 := by
  have := geom_sum_mul_neg N m
  simpa [neumann, hN] using this

omit [NormOneClass A] in
lemma neumann_right_inv (N : A) {m : ℕ} (hN : N ^ m = 0) : (1 - N) * neumann N m = 1 := by
  have := mul_neg_geom_sum N m
  simpa [neumann, hN] using this

lemma norm_neumann_le (N : A) (m : ℕ) : ‖neumann N m‖ ≤ ∑ r ∈ range m, ‖N‖ ^ r := by
  unfold neumann
  exact (norm_sum_le _ _).trans (sum_le_sum fun r _ => norm_pow_le N r)

/-- `∑_{r<m} β^r ≤ (1+β)^(m-1)` for `β ≥ 0` (binomial expansion). -/
lemma geom_sum_le_one_add_pow {β : ℝ} (hβ : 0 ≤ β) (m : ℕ) :
    ∑ r ∈ range m, β ^ r ≤ (1 + β) ^ (m - 1) := by
  rcases m with _ | m
  · simp
  · simp only [Nat.add_sub_cancel]
    rw [add_comm 1 β, add_pow]
    refine sum_le_sum fun r hr => ?_
    simp only [one_pow, mul_one]
    have : (1:ℝ) ≤ (m.choose r : ℝ) := by
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr
        (Nat.choose_pos (Nat.lt_succ_iff.mp (mem_range.mp hr))).ne'
    nlinarith [pow_nonneg hβ r]

/-- **`lem:causal`, Neumann bound.** If `B = J * (1 - N)` with `J * J = 1`, `‖J‖ ≤ 1` and `N ^ m = 0`,
then `B` is invertible with explicit two-sided inverse `G = neumann N m * J`, and
`‖G‖ ≤ (1 + ‖N‖)^(m-1)`. -/
theorem causal_inverse_bound (J N : A) {m : ℕ} (hJ : J * J = 1) (hJn : ‖J‖ ≤ 1) (hN : N ^ m = 0) :
    let B := J * (1 - N)
    let G := neumann N m * J
    G * B = 1 ∧ B * G = 1 ∧ ‖G‖ ≤ (1 + ‖N‖) ^ (m - 1) := by
  intro B G
  refine ⟨?_, ?_, ?_⟩
  · simp only [B, G]
    rw [mul_assoc, ← mul_assoc J J, hJ, one_mul, neumann_left_inv N hN]
  · simp only [B, G]
    rw [mul_assoc, ← mul_assoc (1 - N), neumann_right_inv N hN, one_mul, hJ]
  · calc ‖G‖ ≤ ‖neumann N m‖ * ‖J‖ := norm_mul_le _ _
      _ ≤ ‖neumann N m‖ * 1 := by gcongr
      _ ≤ ∑ r ∈ range m, ‖N‖ ^ r := by rw [mul_one]; exact norm_neumann_le N m
      _ ≤ (1 + ‖N‖) ^ (m - 1) := geom_sum_le_one_add_pow (norm_nonneg N) m

end NormedRing

section Triangular

variable {R : Type*} [CommRing R]

/-- Entries of powers of a strictly lower-triangular matrix: `(N^r) i j = 0` unless `j + r ≤ i`. -/
lemma strictLower_pow_apply {m : ℕ} (N : Matrix (Fin m) (Fin m) R)
    (hN : ∀ i j, i ≤ j → N i j = 0) (r : ℕ) :
    ∀ i j : Fin m, (i : ℕ) < j + r → (N ^ r) i j = 0 := by
  induction r with
  | zero =>
    intro i j hij
    simp only [pow_zero, Matrix.one_apply]
    rw [if_neg (by intro h; subst h; omega)]
  | succ r ih =>
    intro i j hij
    rw [pow_succ, Matrix.mul_apply]
    refine sum_eq_zero fun l _ => ?_
    by_cases hl : (i : ℕ) < l + r
    · rw [ih i l hl, zero_mul]
    · rw [hN l j (by rw [Fin.le_def]; omega), mul_zero]

/-- A strictly lower-triangular `m × m` matrix is nilpotent of order `m`. -/
theorem strictLower_pow_eq_zero {m : ℕ} (N : Matrix (Fin m) (Fin m) R)
    (hN : ∀ i j, i ≤ j → N i j = 0) : N ^ m = 0 := by
  ext i j
  exact strictLower_pow_apply N hN m i j (by omega)

end Triangular

end FrozenCGMT
