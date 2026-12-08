/-
**The trace-norm bounds of `lem:crossing`.**

For a symmetric matrix `A`, the trace norm is `‖A‖_* = Σ_j |λ_j(A)|`. This file proves the two facts the paper uses:
* `abs_trace_mul_le_tnorm`: `|tr(B A)| ≤ ‖B‖ ‖A‖_*` (duality with the operator norm);
* `tnorm_le_rank`: `‖A‖_* ≤ rank(A) ‖A‖`.
With `rank 𝓡 ≤ 2k²` (`Rmat_rank_le`, `lem:structure` (ii)) they give the bounds of the paper:
* `tnorm_AR_le`: `‖H⁻¹𝓡H⁻¹‖_* ≤ 2k² ‖𝓡‖/μ²`;
* `abs_trace_GR_le_rank`: `|tr(H⁻¹𝓡)| ≤ 2k² ‖𝓡‖/μ`;
* `abs_trace_M_AR_le`: `|tr(∇²Φ A_𝓡)| ≤ ‖∇²Φ‖ · 2k² ‖𝓡‖/μ²`, the first display of the `𝓡` terms.
Here `‖𝓡‖` is any `c` with `OpLe 𝓡 c`, e.g. `‖L‖_F‖R‖_F/p` (`Rmat_opLe`).
-/
import FrozenCGMT.Estimates.Expectation
import Mathlib.Analysis.Matrix.Spectrum

open Matrix Finset

set_option linter.unusedSectionVars false

namespace FrozenCGMT.Est

section General

variable {n : Type*} [Fintype n] [DecidableEq n]

lemma vn_euclidean (v : EuclideanSpace ℝ n) : vn (⇑v) = ‖v‖ := by
  rw [vn_eq_sqrt, EuclideanSpace.norm_eq]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Real.norm_eq_abs, sq_abs]

lemma isHermitian_of_transpose {A : Matrix n n ℝ} (h : Aᵀ = A) : A.IsHermitian := by
  show Aᴴ = A
  rw [conjTranspose_eq_transpose_of_trivial]; exact h

variable {A : Matrix n n ℝ} (hA : A.IsHermitian)

/-- The trace norm of a symmetric matrix: the sum of the absolute values of its eigenvalues. -/
noncomputable def tnorm : ℝ := ∑ j, |hA.eigenvalues j|

lemma tnorm_nonneg : 0 ≤ tnorm hA := Finset.sum_nonneg fun _ _ => abs_nonneg _

lemma vn_eig (j : n) : vn (⇑(hA.eigenvectorBasis j)) = 1 := by
  rw [vn_euclidean]; exact hA.eigenvectorBasis.orthonormal.1 j

/-- The trace in the eigenbasis of `A`. -/
lemma trace_eq_sum_eig (M : Matrix n n ℝ) :
    trace M = ∑ j, ⇑(hA.eigenvectorBasis j) ⬝ᵥ (M *ᵥ ⇑(hA.eigenvectorBasis j)) := by
  set U : Matrix n n ℝ := (hA.eigenvectorUnitary : Matrix n n ℝ) with hUd
  have hU : U * Uᵀ = 1 := by
    have := Unitary.coe_mul_star_self hA.eigenvectorUnitary
    rwa [Unitary.coe_star, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] at this
  calc trace M = trace (M * (U * Uᵀ)) := by rw [hU, Matrix.mul_one]
    _ = trace (Uᵀ * (M * U)) := by rw [← Matrix.mul_assoc, trace_mul_comm]
    _ = _ := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply, dotProduct, mulVec, hUd,
        IsHermitian.eigenvectorUnitary_apply]

/-- **Duality**: `|tr(B A)| ≤ ‖B‖ ‖A‖_*`. -/
theorem abs_trace_mul_le_tnorm {B : Matrix n n ℝ} {c : ℝ} (hB : OpLe B c) (hc : 0 ≤ c) :
    |trace (B * A)| ≤ c * tnorm hA := by
  rw [trace_eq_sum_eig hA, tnorm, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [← mulVec_mulVec, hA.mulVec_eigenvectorBasis, mulVec_smul, dotProduct_smul, smul_eq_mul, abs_mul]
  have h := hB.bilin (⇑(hA.eigenvectorBasis j)) (⇑(hA.eigenvectorBasis j))
  rw [vn_eig] at h
  nlinarith [abs_nonneg (hA.eigenvalues j)]

/-- Each eigenvalue is at most the operator norm. -/
lemma abs_eigenvalue_le {c : ℝ} (h : OpLe A c) (j : n) : |hA.eigenvalues j| ≤ c := by
  have := h (⇑(hA.eigenvectorBasis j))
  rwa [hA.mulVec_eigenvectorBasis, vn_smul, vn_eig, mul_one, mul_one] at this

/-- **`‖A‖_* ≤ rank(A) ‖A‖`.** -/
theorem tnorm_le_rank {c : ℝ} (h : OpLe A c) : tnorm hA ≤ A.rank * c := by
  rw [hA.rank_eq_card_non_zero_eigs, Fintype.card_subtype, tnorm]
  rw [← Finset.sum_filter_of_ne (p := fun j => hA.eigenvalues j ≠ 0) (fun j _ hj => by
    intro h0; rw [h0, abs_zero] at hj; exact hj rfl)]
  calc ∑ j ∈ univ.filter (fun j => hA.eigenvalues j ≠ 0), |hA.eigenvalues j|
      ≤ ∑ j ∈ univ.filter (fun j => hA.eigenvalues j ≠ 0), c :=
        Finset.sum_le_sum fun j _ => abs_eigenvalue_le hA h j
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]

end General

/-! ### Trace-norm bounds for `𝓡` -/

section R

variable {ι κ K : Type*} [Fintype ι] [Fintype κ] [Fintype K] [DecidableEq ι] [DecidableEq κ] [DecidableEq K]

local notation "Ix" => (ι ⊕ κ) × K

lemma Rmat_transpose (p : ℝ) (x : Ix → ℝ) : (Rmat p x)ᵀ = Rmat p x := by
  ext ⟨r, a⟩ ⟨r', b⟩
  rcases r with i | j <;> rcases r' with i' | j' <;> rfl

lemma isHermitian_Rmat (p : ℝ) (x : Ix → ℝ) : (Rmat p x).IsHermitian :=
  isHermitian_of_transpose (Rmat_transpose p x)

lemma isHermitian_GRG {G : Matrix Ix Ix ℝ} (hGs : Gᵀ = G) (p : ℝ) (x : Ix → ℝ) :
    (G * Rmat p x * G).IsHermitian :=
  isHermitian_of_transpose (by rw [transpose_mul, transpose_mul, hGs, Rmat_transpose, Matrix.mul_assoc])

/-- **`‖𝓡‖_* ≤ 2k² ‖𝓡‖`.** -/
theorem tnorm_Rmat_le {p c : ℝ} {x : Ix → ℝ} (hR : OpLe (Rmat p x) c) (hc : 0 ≤ c) :
    tnorm (isHermitian_Rmat p x) ≤ 2 * Fintype.card K ^ 2 * c := by
  refine (tnorm_le_rank _ hR).trans ?_
  have := Rmat_rank_le p x
  gcongr
  exact_mod_cast this

/-- **`‖H⁻¹𝓡H⁻¹‖_* ≤ 2k² ‖𝓡‖/μ²`** (before `lem:crossing`). -/
theorem tnorm_AR_le {μ : ℝ} (hμ : 0 < μ) {G : Matrix Ix Ix ℝ} (hG : OpLe G μ⁻¹) (hGs : Gᵀ = G)
    {p c : ℝ} {x : Ix → ℝ} (hR : OpLe (Rmat p x) c) (hc : 0 ≤ c) :
    tnorm (isHermitian_GRG hGs p x) ≤ 2 * Fintype.card K ^ 2 * c / μ ^ 2 := by
  have hμi : 0 ≤ μ⁻¹ := inv_nonneg.2 hμ.le
  have hop : OpLe (G * Rmat p x * G) (μ⁻¹ * c * μ⁻¹) :=
    (hG.mul hR hμi).mul hG (mul_nonneg hμi hc)
  have hrk : (G * Rmat p x * G).rank ≤ 2 * Fintype.card K ^ 2 :=
    (rank_mul_le_left _ _).trans ((rank_mul_le_right _ _).trans (Rmat_rank_le p x))
  refine (tnorm_le_rank _ hop).trans ?_
  have hrk' : ((G * Rmat p x * G).rank : ℝ) ≤ 2 * Fintype.card K ^ 2 := by exact_mod_cast hrk
  calc ((G * Rmat p x * G).rank : ℝ) * (μ⁻¹ * c * μ⁻¹) ≤ 2 * Fintype.card K ^ 2 * (μ⁻¹ * c * μ⁻¹) :=
        mul_le_mul_of_nonneg_right hrk' (by positivity)
    _ = _ := by field_simp

/-- **`|tr(H⁻¹𝓡)| ≤ 2k² ‖𝓡‖/μ`** (last sentence of `lem:crossing`). -/
theorem abs_trace_GR_le_rank {μ : ℝ} (hμ : 0 < μ) {G : Matrix Ix Ix ℝ} (hG : OpLe G μ⁻¹)
    {p c : ℝ} {x : Ix → ℝ} (hR : OpLe (Rmat p x) c) (hc : 0 ≤ c) :
    |trace (G * Rmat p x)| ≤ 2 * Fintype.card K ^ 2 * c / μ := by
  refine (abs_trace_mul_le_tnorm (isHermitian_Rmat p x) hG (inv_nonneg.2 hμ.le)).trans ?_
  have := tnorm_Rmat_le hR hc
  calc μ⁻¹ * tnorm (isHermitian_Rmat p x) ≤ μ⁻¹ * (2 * Fintype.card K ^ 2 * c) :=
        mul_le_mul_of_nonneg_left this (inv_nonneg.2 hμ.le)
    _ = _ := by field_simp

/-- **`|tr(∇²Φ A_𝓡)| ≤ ‖∇²Φ‖ ‖A_𝓡‖_* ≤ ‖∇²Φ‖ · 2k² ‖𝓡‖/μ²`** (first display of the `𝓡` terms). -/
theorem abs_trace_M_AR_le {μ : ℝ} (hμ : 0 < μ) {G : Matrix Ix Ix ℝ} (hG : OpLe G μ⁻¹) (hGs : Gᵀ = G)
    {p c : ℝ} {x : Ix → ℝ} (hR : OpLe (Rmat p x) c) (hc : 0 ≤ c) {M : Matrix Ix Ix ℝ} {φ : ℝ}
    (hM : OpLe M φ) (hφ : 0 ≤ φ) :
    |trace (M * (G * Rmat p x * G))| ≤ φ * (2 * Fintype.card K ^ 2 * c / μ ^ 2) :=
  (abs_trace_mul_le_tnorm _ hM hφ).trans
    (mul_le_mul_of_nonneg_left (tnorm_AR_le hμ hG hGs hR hc) hφ)

end R

/-! ### For one realisation of the frozen path -/

section Rec

variable {ι κ K : Type*} [Fintype ι] [Fintype κ] [Fintype K] [DecidableEq ι] [DecidableEq κ] [DecidableEq K]
  {Q : Consts ι κ} (S : Frozen Q K)

/-- **`‖A_𝓡‖_* ≤ 2k² ‖𝓡‖/μ²` with `‖𝓡‖ ≤ ‖L‖_F‖R‖_F/p`**, for the matrix `A_𝓡 = H⁻¹𝓡H⁻¹` of `lem:crossing`. -/
theorem Frozen.tnorm_AR :
    tnorm (isHermitian_GRG S.hGs (Fintype.card κ) S.xc) ≤
      2 * Fintype.card K ^ 2 * (vn (vL S.xc) * vn (vR S.xc) / Fintype.card κ) / Q.μ ^ 2 :=
  tnorm_AR_le Q.hμ S.hG S.hGs (Rmat_opLe Q.p_pos S.xc)
    (div_nonneg (mul_nonneg (vn_nonneg _) (vn_nonneg _)) Q.p_pos.le)

/-- **`|tr(H⁻¹𝓡)| ≤ 2k² ‖𝓡‖/μ` with `‖𝓡‖ ≤ ‖L‖_F‖R‖_F/p`** (the tenth crossing term, last sentence of
`lem:crossing`). -/
theorem Frozen.abs_trace_GR :
    |trace (S.G * Rmat (Fintype.card κ) S.x)| ≤
      2 * Fintype.card K ^ 2 * (vn (vL S.x) * vn (vR S.x) / Fintype.card κ) / Q.μ :=
  abs_trace_GR_le_rank Q.hμ S.hG (Rmat_opLe Q.p_pos S.x)
    (div_nonneg (mul_nonneg (vn_nonneg _) (vn_nonneg _)) Q.p_pos.le)

end Rec

end FrozenCGMT.Est
