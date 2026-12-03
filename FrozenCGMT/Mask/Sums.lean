/-
**Row-local variables: the coordinate sums when only some columns are coupled.**

Let `A ⊆ K` be the set of columns that the Gaussian matrix `X` couples, and `Π = Pm A` the projection of
`ℝ^{(ι ⊕ κ) × K}` onto them. The operator of `X_ij` is then `p^{-1/2} E_ij Π` (`= p^{-1/2} Π E_ij Π`, since
`Π` commutes with `E_ij`). The variables in the remaining columns are local to a row.

The sums of `Estimates/Sums` become (`sum_O1_mask`, `sum_O2_mask`)
`𝒮[ΠGΠ]` for `𝒮[G]`, `W(Πx)` for `W(x)`, and `C₁(G, NΠ, Πx)` for `C₁(G, N, x)`.
-/
import FrozenCGMT.Estimates.Sums

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

open Matrix Finset

namespace FrozenCGMT.Est

variable {ι κ K : Type*} [Fintype ι] [Fintype κ] [Fintype K]
  [DecidableEq ι] [DecidableEq κ] [DecidableEq K]

local notation "Ix" => (ι ⊕ κ) × K
local notation "pR" => (Fintype.card κ : ℝ)

/-- The projection `Π` onto the coupled columns. -/
def Pm (A : Finset K) : Matrix Ix Ix ℝ := Matrix.diagonal fun y => if y.2 ∈ A then 1 else 0

lemma Pm_T (A : Finset K) : (Pm (ι := ι) (κ := κ) A)ᵀ = Pm A := by
  rw [Pm, Matrix.diagonal_transpose]

lemma Pm_sq (A : Finset K) : Pm (ι := ι) (κ := κ) A * Pm A = Pm A := by
  rw [Pm, Matrix.diagonal_mul_diagonal]
  congr 1; funext y; split_ifs <;> simp

lemma Pm_mulVec (A : Finset K) (x : Ix → ℝ) (y : Ix) :
    (Pm (ι := ι) (κ := κ) A *ᵥ x) y = if y.2 ∈ A then x y else 0 := by
  rw [Pm, Matrix.mulVec_diagonal]; split_ifs <;> simp

lemma opLe_Pm (A : Finset K) : OpLe (Pm (ι := ι) (κ := κ) A) 1 := by
  intro x
  rw [one_mul, vn_eq_sqrt, vn_eq_sqrt]
  refine Real.sqrt_le_sqrt (sum_le_sum fun y _ => ?_)
  rw [Pm_mulVec]
  split_ifs
  · exact le_rfl
  · simpa using sq_nonneg (x y)

/-- `Π` commutes with `E_ij`. -/
lemma Emat_Pm (A : Finset K) (i : ι) (j : κ) :
    Emat (K := K) i j * Pm A = Pm A * Emat i j := by
  ext ⟨r, a⟩ ⟨r', b⟩
  rw [Pm, Matrix.mul_diagonal, Matrix.diagonal_mul]
  rcases r with i' | j' <;> rcases r' with i'' | j'' <;> simp only [Emat, mul_zero, zero_mul]
  all_goals
    by_cases h : a = b
    · subst h; ring
    · simp [h]

variable {c : ℝ}

/-- `(E_ijΠ) x = E_ij (Πx)`. -/
lemma cEP_mulVec (A : Finset K) (i : ι) (j : κ) (x : Ix → ℝ) :
    (c • (Emat i j * Pm A)) *ᵥ x = (c • Emat i j) *ᵥ (Pm A *ᵥ x) := by
  rw [Matrix.mulVec_mulVec, Matrix.smul_mul]

/-- `(E_ijΠ) B (E_ijΠ) = E_ij (ΠBΠ) E_ij`. -/
lemma cEP_mul_cEP (A : Finset K) (i : ι) (j : κ) (B : Matrix Ix Ix ℝ) :
    (c • (Emat i j * Pm A)) * B * (c • (Emat i j * Pm A)) =
      (c • Emat i j) * (Pm A * B * Pm A) * (c • Emat i j) := by
  simp only [Matrix.smul_mul, Matrix.mul_smul]
  congr 2
  conv_lhs => rw [Emat_Pm A i j]
  rw [show Pm A * Emat i j * B * (Pm A * Emat i j) = (Pm A * Emat i j) * B * (Pm A * Emat i j) from rfl,
    ← Emat_Pm A i j]
  nth_rewrite 2 [Emat_Pm A i j]
  simp only [Matrix.mul_assoc]

lemma mask_N (A : Finset K) (i : ι) (j : κ) (N G : Matrix Ix Ix ℝ) :
    trace (N * (c • (Emat i j * Pm A)) * G * (c • (Emat i j * Pm A))) =
      trace (N * (c • Emat i j) * (Pm A * G * Pm A) * (c • Emat i j)) := by
  have h := cEP_mul_cEP (c := c) A i j G
  rw [show N * (c • (Emat i j * Pm A)) * G * (c • (Emat i j * Pm A)) =
      N * ((c • (Emat i j * Pm A)) * G * (c • (Emat i j * Pm A))) by simp only [Matrix.mul_assoc], h]
  simp only [Matrix.mul_assoc]

lemma mask_v (A : Finset K) (i : ι) (j : κ) (G : Matrix Ix Ix ℝ) (x : Ix → ℝ) :
    (c • (Emat i j * Pm A)) *ᵥ (G *ᵥ ((c • (Emat i j * Pm A)) *ᵥ x)) =
      (c • Emat i j) *ᵥ ((Pm A * G * Pm A) *ᵥ ((c • Emat i j) *ᵥ x)) := by
  have h := cEP_mul_cEP (c := c) A i j G
  simp only [Matrix.mulVec_mulVec, ← Matrix.mul_assoc] at h ⊢
  rw [h]

lemma mask_C1 (A : Finset K) (i : ι) (j : κ) (D N G : Matrix Ix Ix ℝ) :
    trace (D * N * (c • (Emat i j * Pm A)) * G) = trace (D * (N * Pm A) * (c • Emat i j) * G) := by
  rw [Emat_Pm]
  simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]

variable {Λ : Type*} [Fintype Λ]

/-- **Coordinate sum for `prop:O2`, coupled columns `A`.** -/
theorem sum_O2_mask (A : Finset K) (hc : c ^ 2 = pR⁻¹) {T : (ι ⊕ κ) → K → K → K → ℝ} (hT : Sym3 T)
    (F : (ι ⊕ κ) → K → K → K → K → ℝ) {G N : Matrix Ix Ix ℝ} (hG : Gᵀ = G) (hN : Nᵀ = N)
    (S0 : Matrix Ix Ix ℝ) (w : Λ → Ix → ℝ) (v x : Ix → ℝ) :
    (∑ i, ∑ j,
        (trace (N * (c • (Emat i j * Pm A)) * G * (c • (Emat i j * Pm A))) -
          2 * trace (D3 T (G *ᵥ ((c • (Emat i j * Pm A)) *ᵥ x)) * N * (c • (Emat i j * Pm A)) * G) +
          trace (N * D3 T (G *ᵥ ((c • (Emat i j * Pm A)) *ᵥ x)) * G *
            D3 T (G *ᵥ ((c • (Emat i j * Pm A)) *ᵥ x))) -
          trace (N * D4m F (G *ᵥ ((c • (Emat i j * Pm A)) *ᵥ x))
            (G *ᵥ ((c • (Emat i j * Pm A)) *ᵥ x))) / 2 -
          v ⬝ᵥ ((c • (Emat i j * Pm A)) *ᵥ (G *ᵥ ((c • (Emat i j * Pm A)) *ᵥ x))) +
          v ⬝ᵥ (D3 T (G *ᵥ ((c • (Emat i j * Pm A)) *ᵥ x)) *ᵥ
            (G *ᵥ ((c • (Emat i j * Pm A)) *ᵥ x))) / 2)) +
      (∑ l, (-trace (N * D3 T (G *ᵥ w l) * G * D3 T (G *ᵥ w l)) +
          trace (N * D4m F (G *ᵥ w l) (G *ᵥ w l)) / 2 -
          v ⬝ᵥ (D3 T (G *ᵥ w l) *ᵥ (G *ᵥ w l)) / 2)) +
      (trace (N * S0) - v ⬝ᵥ (S0 *ᵥ x)) =
    trace (N * (Smat (Pm A * G * Pm A) + S0)) - v ⬝ᵥ ((Smat (Pm A * G * Pm A) + S0) *ᵥ x) +
      nabla3 T v (G * Wmat (Pm A *ᵥ x) * G - G * (∑ l, vecMulVec (w l) (w l)) * G) / 2 -
      nabla4 F N (G * Wmat (Pm A *ᵥ x) * G - G * (∑ l, vecMulVec (w l) (w l)) * G) / 2 +
      calT T G N (G * Wmat (Pm A *ᵥ x) * G - G * (∑ l, vecMulVec (w l) (w l)) * G) -
      2 * C1 pR T G (N * Pm A) (Pm A *ᵥ x) := by
  have L : ∀ φ : Matrix Ix Ix ℝ →ₗ[ℝ] ℝ,
      ∑ i, ∑ j, φ (vecMulVec (G *ᵥ ((c • Emat i j) *ᵥ (Pm A *ᵥ x)))
        (G *ᵥ ((c • Emat i j) *ᵥ (Pm A *ᵥ x)))) = φ (G * Wmat (Pm A *ᵥ x) * G) := fun φ => by
    rw [← sum_qq hc hG (Pm A *ᵥ x), map_sum]; simp only [map_sum]
  have Lr : ∀ φ : Matrix Ix Ix ℝ →ₗ[ℝ] ℝ, ∑ l, φ (vecMulVec (G *ᵥ w l) (G *ᵥ w l)) =
      φ (G * (∑ l, vecMulVec (w l) (w l)) * G) := fun φ => by rw [← sum_rr hG w, map_sum]
  simp only [mask_N, mask_v, mask_C1]
  simp only [cEP_mulVec]
  simp only [rk_calT, rk_nabla4 F hN, rk_nabla3_v hT]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib, ← Finset.sum_div,
    ← Finset.mul_sum]
  rw [L, L, L, Lr, Lr, Lr, sum_NEGE hc, sum_C1 hc, sum_vEq hc]
  simp only [map_sub, Matrix.mul_add, trace_add, add_mulVec, dotProduct_add]
  ring

/-- **Coordinate sum for `prop:O1`, coupled columns `A`.** -/
theorem sum_O1_mask (A : Finset K) (hc : c ^ 2 = pR⁻¹) {T : (ι ⊕ κ) → K → K → K → ℝ} (hT : Sym3 T)
    {G : Matrix Ix Ix ℝ} (hG : Gᵀ = G) (M S0 : Matrix Ix Ix ℝ) (w : Λ → Ix → ℝ) (u x : Ix → ℝ) :
    (∑ i, ∑ j,
        (u ⬝ᵥ ((c • (Emat i j * Pm A)) *ᵥ (G *ᵥ ((c • (Emat i j * Pm A)) *ᵥ x))) -
          (D3 T (G *ᵥ ((c • (Emat i j * Pm A)) *ᵥ x)) *ᵥ u) ⬝ᵥ
            (G *ᵥ ((c • (Emat i j * Pm A)) *ᵥ x)) / 2 +
          (M *ᵥ (G *ᵥ ((c • (Emat i j * Pm A)) *ᵥ x))) ⬝ᵥ
            (G *ᵥ ((c • (Emat i j * Pm A)) *ᵥ x)) / 2)) +
      (∑ l, ((D3 T (G *ᵥ w l) *ᵥ u) ⬝ᵥ (G *ᵥ w l) / 2 - (M *ᵥ (G *ᵥ w l)) ⬝ᵥ (G *ᵥ w l) / 2)) +
      u ⬝ᵥ (S0 *ᵥ x) =
    u ⬝ᵥ ((Smat (Pm A * G * Pm A) + S0) *ᵥ x) +
      trace (M * (G * Wmat (Pm A *ᵥ x) * G - G * (∑ l, vecMulVec (w l) (w l)) * G)) / 2 -
      nabla3 T u (G * Wmat (Pm A *ᵥ x) * G - G * (∑ l, vecMulVec (w l) (w l)) * G) / 2 := by
  have L : ∀ φ : Matrix Ix Ix ℝ →ₗ[ℝ] ℝ,
      ∑ i, ∑ j, φ (vecMulVec (G *ᵥ ((c • Emat i j) *ᵥ (Pm A *ᵥ x)))
        (G *ᵥ ((c • Emat i j) *ᵥ (Pm A *ᵥ x)))) = φ (G * Wmat (Pm A *ᵥ x) * G) := fun φ => by
    rw [← sum_qq hc hG (Pm A *ᵥ x), map_sum]; simp only [map_sum]
  have Lr : ∀ φ : Matrix Ix Ix ℝ →ₗ[ℝ] ℝ, ∑ l, φ (vecMulVec (G *ᵥ w l) (G *ᵥ w l)) =
      φ (G * (∑ l, vecMulVec (w l) (w l)) * G) := fun φ => by rw [← sum_rr hG w, map_sum]
  simp only [mask_v]
  simp only [cEP_mulVec]
  simp only [rk_nabla3_u' hT, rk_trace']
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_div]
  rw [L, L, Lr, Lr, sum_vEq hc]
  simp only [map_sub, trL_apply, Matrix.mul_sub, trace_sub, add_mulVec, dotProduct_add]
  ring

end FrozenCGMT.Est
