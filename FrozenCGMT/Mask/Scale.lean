/-
**A random bound on `‖H⁻¹‖`.**

The constants of `lem:crossing` and `lem:firstorder` depend on the bound `k = μ⁻¹` on `‖H⁻¹‖` through powers
`k^d`, `d ≤ 5`. For `k ≥ 1` the pointwise bounds of `Estimates/Assembly` therefore hold with the constants at
`k = 1` and `Z` replaced by `k⁵Z` (`rhs1_le_pow`, `rhs2_le_pow`). Here `k` may depend on the realisation, and
taking expectations only needs the third and fourth moments of `k⁵Z` (`E_rhs1_le_pow`, `E_rhs2_le_pow`).
-/
import FrozenCGMT.Estimates.Assembly

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open Matrix Finset MeasureTheory

namespace FrozenCGMT.Est

variable {ι κ K : Type*} [Fintype ι] [Fintype κ] [Fintype K]
  [DecidableEq ι] [DecidableEq κ] [DecidableEq K]

/-- The constants of `Q` with `μ⁻¹` replaced by `k`. -/
noncomputable def Consts.atK (Q : Consts ι κ) (k : ℝ) (hk : 0 < k) : Consts ι κ :=
  { Q with μ := k⁻¹, hμ := inv_pos.2 hk }

/-- The constants of `Q` with `μ = 1`. -/
noncomputable def Consts.base (Q : Consts ι κ) : Consts ι κ := Q.atK 1 one_pos

@[simp] lemma Consts.atK_μ (Q : Consts ι κ) (k : ℝ) (hk : 0 < k) : (Q.atK k hk).μ⁻¹ = k := inv_inv k

@[simp] lemma Consts.base_μ (Q : Consts ι κ) : Q.base.μ⁻¹ = 1 := inv_inv 1

lemma Consts.V_atK (Q : Consts ι κ) (k : ℝ) (hk : 0 < k) :
    Consts.V (K := K) (Q.atK k hk) = k ^ 3 * Consts.V (K := K) Q.base := by
  simp only [Consts.V, Consts.atK_μ, Consts.base_μ]
  show Q.c₃ * _ * Q.π₀ * Q.β * k ^ 3 = k ^ 3 * (Q.c₃ * _ * Q.π₀ * Q.β * 1 ^ 3)
  ring

namespace Frozen

lemma le_pow5 {a b k : ℝ} {d : ℕ} (hk : 1 ≤ k) (hd : d ≤ 5) (hb : 0 ≤ b) (h : a = k ^ d * b) :
    a ≤ k ^ 5 * b :=
  h.le.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hk hd) hb)

/-- The six constants at `k ≥ 1` are at most `k⁵` times those at `k = 1`. -/
lemma consts_atK (Q : Consts ι κ) {k : ℝ} (hk : 0 < k) (h1 : 1 ≤ k) :
    A1 (K := K) (Q := Q.atK k hk) ≤ k ^ 5 * A1 (K := K) (Q := Q.base) ∧
    B1 (Q := Q.atK k hk) ≤ k ^ 5 * B1 (Q := Q.base) ∧
    C1' (K := K) (Q := Q.atK k hk) ≤ k ^ 5 * C1' (K := K) (Q := Q.base) ∧
    A2 (K := K) (Q := Q.atK k hk) ≤ k ^ 5 * A2 (K := K) (Q := Q.base) ∧
    B2 (K := K) (Q := Q.atK k hk) ≤ k ^ 5 * B2 (K := K) (Q := Q.base) ∧
    C2 (K := K) (Q := Q.atK k hk) ≤ k ^ 5 * C2 (K := K) (Q := Q.base) := by
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14, n15, n16, n17, n18⟩ :=
    Ks_nonneg (K := K) (Q := Q.base)
  have hα : (Q.atK k hk).α = Q.base.α := rfl
  have hc3 : (Q.atK k hk).c₃ = Q.base.c₃ := rfl
  have hc4 : (Q.atK k hk).c₄ = Q.base.c₄ := rfl
  have hπ : (Q.atK k hk).π₀ = Q.base.π₀ := rfl
  have hf1 : (Q.atK k hk).φ₁ = Q.base.φ₁ := rfl
  have hf2 : (Q.atK k hk).φ₂ = Q.base.φ₂ := rfl
  have hβ : (Q.atK k hk).β = Q.base.β := rfl
  have e1 := le_pow5 (d := 2) (a := K1 K (Q.atK k hk)) h1 (by norm_num) n1 (by
    simp only [K1, Consts.atK_μ, Consts.base_μ, hα, hf1]; ring)
  have e2 := le_pow5 (d := 2) (a := K2 K (Q.atK k hk)) h1 (by norm_num) n2 (by
    simp only [K2, Consts.atK_μ, Consts.base_μ, hα, hf2]; ring)
  have e3 := le_pow5 (d := 3) (a := K3 K (Q.atK k hk)) h1 (by norm_num) n3 (by
    simp only [K3, Consts.atK_μ, Consts.base_μ, hα, hf1, hc3]; ring)
  have e4 := le_pow5 (d := 3) (a := K4 K (Q.atK k hk)) h1 (by norm_num) n4 (by
    simp only [K4, Consts.atK_μ, Consts.base_μ, hα, hπ]; ring)
  have e5 := le_pow5 (d := 4) (a := K5 K (Q.atK k hk)) h1 (by norm_num) n5 (by
    simp only [K5, Consts.V_atK, Consts.atK_μ, Consts.base_μ, hα]; ring)
  have e6 := le_pow5 (d := 5) (a := K6 K (Q.atK k hk)) h1 (by norm_num) n6 (by
    simp only [K6, Consts.V_atK, Consts.atK_μ, Consts.base_μ, hα, hc3]; ring)
  have e7 := le_pow5 (d := 4) (a := K7 K (Q.atK k hk)) h1 (by norm_num) n7 (by
    simp only [K7, Consts.atK_μ, Consts.base_μ, hα, hc4, hπ]; ring)
  have e8 := le_pow5 (d := 5) (a := K8 K (Q.atK k hk)) h1 (by norm_num) n8 (by
    simp only [K8, Consts.atK_μ, Consts.base_μ, hα, hc3, hπ]; ring)
  have e9 := le_pow5 (d := 4) (a := K9 K (Q.atK k hk)) h1 (by norm_num) n9 (by
    simp only [K9, Consts.atK_μ, Consts.base_μ, hα, hc3, hπ]; ring)
  have e11 := le_pow5 (d := 1) (a := K11 (Q.atK k hk)) h1 (by norm_num) n11 (by
    simp only [K11, Consts.atK_μ, Consts.base_μ, hf1]; ring)
  have e12 := le_pow5 (d := 2) (a := K12 K (Q.atK k hk)) h1 (by norm_num) n12 (by
    simp only [K12, Consts.atK_μ, Consts.base_μ, hα, hf2]; ring)
  have e13 := le_pow5 (d := 3) (a := K13 K (Q.atK k hk)) h1 (by norm_num) n13 (by
    simp only [K13, Consts.atK_μ, Consts.base_μ, hc3, hβ, hf1]; ring)
  have e14 := le_pow5 (d := 2) (a := K14 K (Q.atK k hk)) h1 (by norm_num) n14 (by
    simp only [K14, Consts.atK_μ, Consts.base_μ, hα, hπ]; ring)
  have e15 := le_pow5 (d := 3) (a := K15 K (Q.atK k hk)) h1 (by norm_num) n15 (by
    simp only [K15, Consts.V_atK])
  have e16 := le_pow5 (d := 5) (a := K16 K (Q.atK k hk)) h1 (by norm_num) n16 (by
    simp only [K16, Consts.V_atK, Consts.atK_μ, Consts.base_μ, hc3, hβ]; ring)
  have e17 := le_pow5 (d := 4) (a := K17 K (Q.atK k hk)) h1 (by norm_num) n17 (by
    simp only [K17, Consts.atK_μ, Consts.base_μ, hα, hc4, hπ]; ring)
  have e18 := le_pow5 (d := 5) (a := K18 K (Q.atK k hk)) h1 (by norm_num) n18 (by
    simp only [K18, Consts.atK_μ, Consts.base_μ, hα, hc3, hπ]; ring)
  unfold A1 B1 C1' A2 B2 C2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

/-- From `k⁵` in the constants to `k⁵Z` in the weights. -/
lemma weight_le {A B C A' B' C' k Z s d d' : ℝ} (h1 : 1 ≤ k) (hZ : 1 ≤ Z) (hs : 0 < s)
    (hd : 0 ≤ d) (hd' : 0 ≤ d') (hA' : 0 ≤ A') (hB' : 0 ≤ B') (hC' : 0 ≤ C')
    (hA : A ≤ k ^ 5 * A') (hB : B ≤ k ^ 5 * B') (hC : C ≤ k ^ 5 * C') :
    A * Z ^ 3 / s + B * Z ^ 2 * d + C * Z ^ 2 * d' ≤
      A' * (k ^ 5 * Z) ^ 3 / s + B' * (k ^ 5 * Z) ^ 2 * d + C' * (k ^ 5 * Z) ^ 2 * d' := by
  have hZ0 : 0 ≤ Z := zero_le_one.trans hZ
  have hk5 : 1 ≤ k ^ 5 := one_le_pow₀ h1
  have hk0 : 0 ≤ k ^ 5 := zero_le_one.trans hk5
  have p3 : k ^ 5 * Z ^ 3 ≤ (k ^ 5 * Z) ^ 3 := by
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (le_self_pow₀ hk5 (by norm_num)) (by positivity)
  have p2 : k ^ 5 * Z ^ 2 ≤ (k ^ 5 * Z) ^ 2 := by
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (le_self_pow₀ hk5 (by norm_num)) (by positivity)
  have a1 : A * Z ^ 3 ≤ A' * (k ^ 5 * Z) ^ 3 := by
    calc A * Z ^ 3 ≤ k ^ 5 * A' * Z ^ 3 := mul_le_mul_of_nonneg_right hA (by positivity)
      _ = A' * (k ^ 5 * Z ^ 3) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left p3 hA'
  have b1 : B * Z ^ 2 ≤ B' * (k ^ 5 * Z) ^ 2 := by
    calc B * Z ^ 2 ≤ k ^ 5 * B' * Z ^ 2 := mul_le_mul_of_nonneg_right hB (by positivity)
      _ = B' * (k ^ 5 * Z ^ 2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left p2 hB'
  have c1 : C * Z ^ 2 ≤ C' * (k ^ 5 * Z) ^ 2 := by
    calc C * Z ^ 2 ≤ k ^ 5 * C' * Z ^ 2 := mul_le_mul_of_nonneg_right hC (by positivity)
      _ = C' * (k ^ 5 * Z ^ 2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left p2 hC'
  exact add_le_add (add_le_add (div_le_div_of_nonneg_right a1 hs.le)
    (mul_le_mul_of_nonneg_right b1 hd)) (mul_le_mul_of_nonneg_right c1 hd')

variable {Q : Consts ι κ}

/-- **Pointwise bound for `prop:O1`, with `‖H⁻¹‖ ≤ k`.** -/
theorem rhs1_le_pow {k : ℝ} (hk : 0 < k) (h1 : 1 ≤ k) (S : Frozen (Q.atK k hk) K) :
    |S.rhs1| ≤ A1 (K := K) (Q := Q.base) * (k ^ 5 * S.Z) ^ 3 / Q.s +
      B1 (Q := Q.base) * (k ^ 5 * S.Z) ^ 2 * S.δχ +
      C1' (K := K) (Q := Q.base) * (k ^ 5 * S.Z) ^ 2 * S.δΔ := by
  obtain ⟨a1, b1, c1, -, -, -⟩ := consts_nonneg (K := K) (Q := Q.base)
  obtain ⟨e1, e2, e3, -, -, -⟩ := consts_atK (K := K) Q hk h1
  exact S.rhs1_le.trans (weight_le h1 S.Z_one Q.s_pos S.hδχ S.hδΔ a1 b1 c1 e1 e2 e3)

/-- **Pointwise bound for `prop:O2`, with `‖H⁻¹‖ ≤ k`.** -/
theorem rhs2_le_pow {k : ℝ} (hk : 0 < k) (h1 : 1 ≤ k) (S : Frozen (Q.atK k hk) K) :
    |S.rhs2| ≤ A2 (K := K) (Q := Q.base) * (k ^ 5 * S.Z) ^ 3 / Q.s +
      B2 (K := K) (Q := Q.base) * (k ^ 5 * S.Z) ^ 2 * S.δχ +
      C2 (K := K) (Q := Q.base) * (k ^ 5 * S.Z) ^ 2 * S.δΔ := by
  obtain ⟨-, -, -, a1, b1, c1⟩ := consts_nonneg (K := K) (Q := Q.base)
  obtain ⟨-, -, -, e1, e2, e3⟩ := consts_atK (K := K) Q hk h1
  exact S.rhs2_le.trans (weight_le h1 S.Z_one Q.s_pos S.hδχ S.hδΔ a1 b1 c1 e1 e2 e3)

section Expectation

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- **Expectation bound for `prop:O1`, with a random bound `k` on `‖H⁻¹‖`**; `W = k⁵Z`. -/
theorem E_rhs1_le_pow {k : Ω → ℝ} (hk : ∀ ω, 0 < k ω) (h1 : ∀ ω, 1 ≤ k ω)
    (S : ∀ ω, Frozen (Q.atK (k ω) (hk ω)) K) {M₃ : ℝ}
    (hZ3 : Integrable (fun ω => (k ω ^ 5 * (S ω).Z) ^ 3) P) (hM : ∫ ω, (k ω ^ 5 * (S ω).Z) ^ 3 ∂P ≤ M₃)
    (hZ : MemLp (fun ω => (k ω ^ 5 * (S ω).Z) ^ 2) 2 P) (hχ : MemLp (fun ω => (S ω).δχ) 2 P)
    (hΔ : MemLp (fun ω => (S ω).δΔ) 2 P) :
    ∫ ω, |(S ω).rhs1| ∂P ≤ A1 (K := K) (Q := Q.base) * M₃ / Q.s +
      (B1 (Q := Q.base) * (Real.sqrt (∫ ω, (k ω ^ 5 * (S ω).Z) ^ 4 ∂P) *
          Real.sqrt (∫ ω, (S ω).δχ ^ 2 ∂P)) +
       C1' (K := K) (Q := Q.base) * (Real.sqrt (∫ ω, (k ω ^ 5 * (S ω).Z) ^ 4 ∂P) *
          Real.sqrt (∫ ω, (S ω).δΔ ^ 2 ∂P))) := by
  obtain ⟨a1, b1, c1, -, -, -⟩ := consts_nonneg (K := K) (Q := Q.base)
  exact E_mix a1 b1 c1 Q.s_pos (fun ω => mul_nonneg (pow_nonneg (hk ω).le 5) (S ω).Z_nonneg)
    (fun ω => (S ω).hδχ) (fun ω => (S ω).hδΔ) (fun ω => rhs1_le_pow (hk ω) (h1 ω) (S ω)) hZ3 hM hZ hχ hΔ

/-- **Expectation bound for `prop:O2`, with a random bound `k` on `‖H⁻¹‖`**; `W = k⁵Z`. -/
theorem E_rhs2_le_pow {k : Ω → ℝ} (hk : ∀ ω, 0 < k ω) (h1 : ∀ ω, 1 ≤ k ω)
    (S : ∀ ω, Frozen (Q.atK (k ω) (hk ω)) K) {M₃ : ℝ}
    (hZ3 : Integrable (fun ω => (k ω ^ 5 * (S ω).Z) ^ 3) P) (hM : ∫ ω, (k ω ^ 5 * (S ω).Z) ^ 3 ∂P ≤ M₃)
    (hZ : MemLp (fun ω => (k ω ^ 5 * (S ω).Z) ^ 2) 2 P) (hχ : MemLp (fun ω => (S ω).δχ) 2 P)
    (hΔ : MemLp (fun ω => (S ω).δΔ) 2 P) :
    ∫ ω, |(S ω).rhs2| ∂P ≤ A2 (K := K) (Q := Q.base) * M₃ / Q.s +
      (B2 (K := K) (Q := Q.base) * (Real.sqrt (∫ ω, (k ω ^ 5 * (S ω).Z) ^ 4 ∂P) *
          Real.sqrt (∫ ω, (S ω).δχ ^ 2 ∂P)) +
       C2 (K := K) (Q := Q.base) * (Real.sqrt (∫ ω, (k ω ^ 5 * (S ω).Z) ^ 4 ∂P) *
          Real.sqrt (∫ ω, (S ω).δΔ ^ 2 ∂P))) := by
  obtain ⟨-, -, -, a1, b1, c1⟩ := consts_nonneg (K := K) (Q := Q.base)
  exact E_mix a1 b1 c1 Q.s_pos (fun ω => mul_nonneg (pow_nonneg (hk ω).le 5) (S ω).Z_nonneg)
    (fun ω => (S ω).hδχ) (fun ω => (S ω).hδΔ) (fun ω => rhs2_le_pow (hk ω) (h1 ω) (S ω)) hZ3 hM hZ hχ hΔ

end Expectation

end Frozen

end FrozenCGMT.Est
