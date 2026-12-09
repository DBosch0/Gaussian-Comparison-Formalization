/-
Paper II, `lem:cov`: the covariances of `Z(x) = tr(LᵀXR)` and of the frozen auxiliary process
`Ψ_Q(x) = √α tr(gᵀRÂ) + tr(hᵀLB̂)`, and their difference `D` (`eq:D`).

* `linform_cov`: `E[(Σ_e c_e x_e)(Σ_e c'_e x_e)] = v Σ_e c_e c'_e` for i.i.d. `N(0, v)` coordinates.
* `cov_Z`: with `X_ij` i.i.d. `N(0, 1/p)`, `E[Z(x)Z(y)] = p⁻¹⟨LᵀL', RᵀR'⟩_F = n⟨Γ_L^{xy}, Γ_R^{xy}⟩_F`.
* `cov_Psi`: with `(g, h)` standard Gaussian, `ÂÂᵀ = Q_L`, `B̂B̂ᵀ = Q_R` (e.g. symmetric square roots),
  `E[Ψ_Q(x)Ψ_Q(y)] = α⟨Q_L, RᵀR'⟩_F + ⟨LᵀL', Q_R⟩_F = n⟨Q_L, Γ_R^{xy}⟩_F + n⟨Γ_L^{xy}, Q_R⟩_F` (`α = n/p`).
* **`lem_cov`**: `D(x,y) = n⟨Γ_L^{xy} − Q_L, Γ_R^{xy} − Q_R⟩_F − n⟨Q_L, Q_R⟩_F`.
-/
import FrozenCGMT.MaskCov
import FrozenCGMT.Static.Shell

open MeasureTheory ProbabilityTheory Finset Matrix
open scoped NNReal

set_option linter.unusedSectionVars false

noncomputable section

namespace FrozenCGMT.Static

/-- Covariance of two linear forms in i.i.d. `N(0, v)` coordinates. -/
theorem linform_cov {E : Type*} [Fintype E] [DecidableEq E] (v : ℝ≥0) (c c' : E → ℝ) :
    ∫ x, (∑ e, c e * x e) * (∑ e, c' e * x e) ∂(gaussV v) = v * ∑ e, c e * c' e := by
  have hZ : ∀ x : E → ℝ, (∑ e, c e * x e) * (∑ e, c' e * x e) = ∑ e, ∑ e', c e * c' e' * (x e * x e') :=
    fun x => by
      rw [sum_mul_sum]
      exact sum_congr rfl fun e _ => sum_congr rfl fun e' _ => by ring
  simp_rw [hZ]
  rw [integral_finsetSum _ fun e _ => integrable_finsetSum _ fun e' _ =>
    (integrable_coord_mul v e e').const_mul _]
  simp_rw [integral_finsetSum _ fun e' _ => (integrable_coord_mul v _ e').const_mul _, integral_const_mul,
    cov_coord, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true, mul_sum]
  exact sum_congr rfl fun e _ => by ring

variable {ι κ k : Type*} [Fintype ι] [Fintype κ] [Fintype k] [DecidableEq ι] [DecidableEq κ] [DecidableEq k]

/-- The matrix `X` with entries read off a vector `x : ι × κ → ℝ`. -/
def Xof (x : ι × κ → ℝ) : Matrix ι κ ℝ := Matrix.of fun i j => x (i, j)

/-- `tr(LᵀXR) = ⟨LRᵀ, X⟩_F`. -/
lemma trace_eq_frob (L : Matrix ι k ℝ) (X : Matrix ι κ ℝ) (R : Matrix κ k ℝ) :
    trace (Lᵀ * X * R) = frob (L * Rᵀ) X := by
  rw [frob_eq_trace, transpose_mul, transpose_transpose, trace_mul_comm (Lᵀ * X) R, Matrix.mul_assoc]

/-- `⟨LᵀL', RᵀR'⟩_F = ⟨LRᵀ, L'R'ᵀ⟩_F`. -/
lemma frob_gram_swap (L L' : Matrix ι k ℝ) (R R' : Matrix κ k ℝ) :
    frob (Lᵀ * L') (Rᵀ * R') = frob (L * Rᵀ) (L' * R'ᵀ) := by
  rw [frob_eq_trace, frob_eq_trace]
  simp only [transpose_mul, transpose_transpose]
  rw [← trace_transpose, transpose_mul, transpose_mul, transpose_transpose, transpose_mul, transpose_transpose]
  simp only [Matrix.mul_assoc]
  rw [trace_mul_comm R'ᵀ]
  simp only [Matrix.mul_assoc]

/-- `tr(LᵀXR)` as a linear form in the entries of `X`. -/
lemma trace_eq_linform (L : Matrix ι k ℝ) (R : Matrix κ k ℝ) (x : ι × κ → ℝ) :
    trace (Lᵀ * Xof x * R : Matrix k k ℝ) = ∑ e : ι × κ, (L * Rᵀ) e.1 e.2 * x e := by
  rw [trace_eq_frob, frob_eq_sum_prod]
  rfl

/-- **`lem:cov`, the process `Z`**: with i.i.d. `N(0, 1/p)` entries, `E[Z(x)Z(y)] = p⁻¹⟨LᵀL', RᵀR'⟩_F`. -/
theorem cov_Z (p : ℝ≥0) (L L' : Matrix ι k ℝ) (R R' : Matrix κ k ℝ) :
    ∫ x : ι × κ → ℝ, trace (Lᵀ * Xof x * R : Matrix k k ℝ) * trace (L'ᵀ * Xof x * R' : Matrix k k ℝ)
      ∂(gaussV p⁻¹) = (p : ℝ)⁻¹ * frob (Lᵀ * L') (Rᵀ * R') := by
  simp_rw [trace_eq_linform]
  rw [linform_cov, NNReal.coe_inv, frob_gram_swap, frob_eq_sum_prod]

/-- `E[Z(x)Z(y)] = n⟨Γ_L^{xy}, Γ_R^{xy}⟩_F`. -/
theorem cov_Z_cg (p : ℝ≥0) {n : ℝ} (hn : n ≠ 0) (L L' : Matrix ι k ℝ) (R R' : Matrix κ k ℝ) :
    ∫ x : ι × κ → ℝ, trace (Lᵀ * Xof x * R : Matrix k k ℝ) * trace (L'ᵀ * Xof x * R' : Matrix k k ℝ)
      ∂(gaussV p⁻¹) = n * frob (cg n L L') (cg (p : ℝ) R R') := by
  rw [cov_Z, cg, cg, frob_smul_left, frob_smul_right]
  field_simp

/-- The frozen auxiliary process `Ψ_Q(x) = √α tr(gᵀRÂ) + tr(hᵀLB̂)`, with `(g, h)` read off one Gaussian vector
on `(κ × k) ⊕ (ι × k)`. -/
def PsiQ (sα : ℝ) (A B : Matrix k k ℝ) (L : Matrix ι k ℝ) (R : Matrix κ k ℝ) (x : (κ × k) ⊕ (ι × k) → ℝ) : ℝ :=
  sα * ∑ e : κ × k, x (Sum.inl e) * (R * A) e.1 e.2 + ∑ e : ι × k, x (Sum.inr e) * (L * B) e.1 e.2

/-- `Ψ_Q` as a linear form. -/
def psiCoef (sα : ℝ) (A B : Matrix k k ℝ) (L : Matrix ι k ℝ) (R : Matrix κ k ℝ) :
    (κ × k) ⊕ (ι × k) → ℝ
  | Sum.inl e => sα * (R * A) e.1 e.2
  | Sum.inr e => (L * B) e.1 e.2

lemma PsiQ_eq (sα : ℝ) (A B : Matrix k k ℝ) (L : Matrix ι k ℝ) (R : Matrix κ k ℝ) (x) :
    PsiQ sα A B L R x = ∑ e, psiCoef sα A B L R e * x e := by
  rw [Fintype.sum_sum_type, PsiQ, mul_sum]
  simp only [psiCoef]
  congr 1 <;> exact sum_congr rfl fun e _ => by ring

/-- `⟨MA, M'A⟩_F = ⟨AAᵀ, MᵀM'⟩_F`. -/
lemma frob_mul_right {m : Type*} [Fintype m] (M M' : Matrix m k ℝ) (A : Matrix k k ℝ) :
    frob (M * A) (M' * A) = frob (A * Aᵀ) (Mᵀ * M') := by
  simp only [frob_eq_trace, transpose_mul, transpose_transpose, Matrix.mul_assoc]
  rw [trace_mul_comm Aᵀ, ← Matrix.mul_assoc A, trace_mul_comm (A * Aᵀ)]
  simp only [Matrix.mul_assoc]

/-- **`lem:cov`, the process `Ψ_Q`**: `E[Ψ_Q(x)Ψ_Q(y)] = α⟨ÂÂᵀ, RᵀR'⟩_F + ⟨B̂B̂ᵀ, LᵀL'⟩_F`. -/
theorem cov_Psi (sα : ℝ) (A B : Matrix k k ℝ) (L L' : Matrix ι k ℝ) (R R' : Matrix κ k ℝ) :
    ∫ x : (κ × k) ⊕ (ι × k) → ℝ, PsiQ sα A B L R x * PsiQ sα A B L' R' x ∂(gaussV 1) =
      sα ^ 2 * frob (A * Aᵀ) (Rᵀ * R') + frob (B * Bᵀ) (Lᵀ * L') := by
  simp_rw [PsiQ_eq]
  rw [linform_cov, NNReal.coe_one, one_mul, Fintype.sum_sum_type]
  simp only [psiCoef]
  rw [← frob_mul_right, ← frob_mul_right, frob_eq_sum_prod, frob_eq_sum_prod, mul_sum]
  congr 1
  exact sum_congr rfl fun e _ => by ring

/-- **`lem:cov`**: the covariance difference
`D(x,y) = E[Z(x)Z(y)] − E[Ψ_Q(x)Ψ_Q(y)] = n⟨Γ_L^{xy} − Q_L, Γ_R^{xy} − Q_R⟩_F − n⟨Q_L, Q_R⟩_F`, for
`X_ij ~ N(0, 1/p)`, `α = n/p` (`sα² = n/p`), `ÂÂᵀ = Q_L`, `B̂B̂ᵀ = Q_R`. -/
theorem lem_cov (p : ℝ≥0) (hp : (p : ℝ) ≠ 0) {n sα : ℝ} (hn : n ≠ 0) (hsα : sα ^ 2 = n / p)
    {A B QL QR : Matrix k k ℝ} (hA : A * Aᵀ = QL) (hB : B * Bᵀ = QR) (L L' : Matrix ι k ℝ)
    (R R' : Matrix κ k ℝ) :
    (∫ x : ι × κ → ℝ, trace (Lᵀ * Xof x * R : Matrix k k ℝ) *
        trace (L'ᵀ * Xof x * R' : Matrix k k ℝ) ∂(gaussV p⁻¹)) -
      ∫ x : (κ × k) ⊕ (ι × k) → ℝ, PsiQ sα A B L R x * PsiQ sα A B L' R' x ∂(gaussV 1) =
      n * frob (cg n L L' - QL) (cg (p : ℝ) R R' - QR) - n * frob QL QR := by
  rw [cov_Z_cg p hn, cov_Psi, hA, hB, hsα, ← covD_eq]
  simp only [cg, frob_smul_left, frob_smul_right, frob_comm QR (Lᵀ * L')]
  field_simp

end FrozenCGMT.Static

end
