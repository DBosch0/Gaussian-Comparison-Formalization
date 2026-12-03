/-
Paper I, `eq:Z` and the Gram blocks of `lem:structure` (ii).

A point is `x = (L, R)` with `L : n × k`, `R : p × k`, and the Frobenius pairing
`⟨(L,R), (L',R')⟩ = tr(LᵀL') + tr(RᵀR')`.

* `bilinear_eq_half_quad`: `Z(x) = tr(Lᵀ X R) = ½ ⟨x, 𝒳 x⟩` with `𝒳 x = (X R, Xᵀ L)`.
* `sum_E_eq`: `∑_{ij} X_ij E_ij x = 𝒳 x`, where `E_ij x = (e_i ρ_jᵀ, e_j ℓ_iᵀ)` (`eq:Z`).
* `gram_blocks`: `∑_j ρ_j ρ_jᵀ = RᵀR` and `∑_i ℓ_i ℓ_iᵀ = LᵀL`, so the `(L_i, L_i)` block of
  `W(x) = p⁻¹ ∑_{ij} (E_ij x)(E_ij x)ᵀ` is `Γ_R` and the `(R_j, R_j)` block is `(n/p) Γ_L = α Γ_L`.
-/
import Mathlib

open Matrix

namespace FrozenCGMT

variable {ι κ k : Type*} [Fintype ι] [Fintype κ] [Fintype k] [DecidableEq ι] [DecidableEq κ]

/-- Frobenius pairing of two points `(L, R)`, `(L', R')`. -/
def pairing (L L' : Matrix ι k ℝ) (R R' : Matrix κ k ℝ) : ℝ := trace (Lᵀ * L') + trace (Rᵀ * R')

/-- `eq:Z`: `tr(LᵀXR) = ½ ⟨x, 𝒳 x⟩` with `𝒳 x = (XR, XᵀL)`. -/
theorem bilinear_eq_half_quad (X : Matrix ι κ ℝ) (L : Matrix ι k ℝ) (R : Matrix κ k ℝ) :
    trace (Lᵀ * X * R) = (1/2 : ℝ) * pairing L (X * R) R (Xᵀ * L) := by
  unfold pairing
  have h : trace (Rᵀ * (Xᵀ * L)) = trace (Lᵀ * X * R) := by
    rw [← trace_transpose, transpose_mul, transpose_mul, transpose_transpose, transpose_transpose,
      Matrix.mul_assoc]
  rw [h, ← Matrix.mul_assoc]
  ring

/-- `eq:Z`: `E_ij x = (e_i ρ_jᵀ, e_j ℓ_iᵀ)` as a pair of matrices. -/
def Eact (i : ι) (j : κ) (L : Matrix ι k ℝ) (R : Matrix κ k ℝ) : Matrix ι k ℝ × Matrix κ k ℝ :=
  (Matrix.of fun i' a => if i' = i then R j a else 0,
   Matrix.of fun j' a => if j' = j then L i a else 0)

/-- `eq:Z`: `∑_{ij} X_ij E_ij x = (X R, Xᵀ L) = 𝒳 x`. -/
theorem sum_E_eq (X : Matrix ι κ ℝ) (L : Matrix ι k ℝ) (R : Matrix κ k ℝ) :
    ∑ i, ∑ j, X i j • Eact i j L R = (X * R, Xᵀ * L) := by
  ext i' a
  · simp only [Eact, Prod.fst_sum, Prod.smul_fst, Matrix.sum_apply, Matrix.smul_apply,
      Matrix.of_apply, smul_eq_mul, mul_ite, mul_zero, Matrix.mul_apply]
    rw [Finset.sum_eq_single i' (fun i _ hi => by simp [Ne.symm hi]) (by simp)]
    simp
  · simp only [Eact, Prod.snd_sum, Prod.smul_snd, Matrix.sum_apply, Matrix.smul_apply,
      Matrix.of_apply, smul_eq_mul, mul_ite, mul_zero, Matrix.mul_apply, transpose_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single i' (fun j _ hj => by simp [Ne.symm hj]) (by simp)]
    simp

/-- `lem:structure` (ii), Gram blocks: `∑_j ρ_j ρ_jᵀ = RᵀR`. -/
theorem gram_blocks (R : Matrix κ k ℝ) : ∑ j, vecMulVec (R j) (R j) = Rᵀ * R := by
  ext a b
  simp [vecMulVec_apply, Matrix.sum_apply, Matrix.mul_apply]

end FrozenCGMT
