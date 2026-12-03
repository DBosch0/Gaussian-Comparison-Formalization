/-
Paper I, `lem:mask` (rank-one part).

A rank-one 0/1 mask `B_a = s_a c_aᵀ` on the data matrix can be moved onto the variables:
  ∑_a L_{·a}ᵀ ((s_a c_aᵀ) ⊙ X) R_{·a} = tr((S ⊙ L)ᵀ X (C ⊙ R)),
where `S = (s_1,…,s_k)` and `C = (c_1,…,c_k)`. The identity holds for arbitrary real `S`, `C`
(the 0/1 property is not needed for the algebra).
-/
import Mathlib

open Matrix

namespace FrozenCGMT

variable {ι κ α : Type*} [Fintype ι] [Fintype κ] [Fintype α]

/-- The masked bilinear form `Z_B(L,R) = ∑_a L_{·a}ᵀ (B_a ⊙ X) R_{·a}`. -/
def maskedForm (B : α → Matrix ι κ ℝ) (X : Matrix ι κ ℝ) (L : Matrix ι α ℝ) (R : Matrix κ α ℝ) : ℝ :=
  ∑ a, ∑ i, ∑ j, L i a * (B a i j * X i j) * R j a

/-- `lem:mask`: for rank-one masks `B_a = s_a c_aᵀ`, the masked form is the unmasked bilinear form
`tr(L̃ᵀ X R̃)` of the masked variables `L̃ = S ⊙ L`, `R̃ = C ⊙ R`. -/
theorem maskedForm_rankOne (S : Matrix ι α ℝ) (C : Matrix κ α ℝ) (X : Matrix ι κ ℝ)
    (L : Matrix ι α ℝ) (R : Matrix κ α ℝ) :
    maskedForm (fun a => fun i j => S i a * C j a) X L R = trace ((S ⊙ L)ᵀ * X * (C ⊙ R)) := by
  simp only [maskedForm, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.hadamard_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  conv_lhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  ring

end FrozenCGMT
