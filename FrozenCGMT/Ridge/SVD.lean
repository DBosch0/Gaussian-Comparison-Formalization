/-
**`prop:svd`: the SVD reduction** of a Hessian `H = [[I ⊗ A_L, X ⊗ I], [Xᵀ ⊗ I, I ⊗ A_R]]`.

* `exists_svd`: for `|κ| ≤ |ι|` (an equivalence `ε : ι ≃ κ ⊕ ρ`), `X = U Σ Vᵀ` with `U`, `V` orthogonal, `σ ≥ 0`,
  and `σ_j²` the eigenvalues of `XᵀX`.
* `dec ε F A`: the block-diagonal matrix with `K ⊕ K` blocks `F_j` (`j ∈ κ`) and `K` blocks `A` (`r ∈ ρ`), in the original
  index set. It is an algebra homomorphism (`dec_mul`, `dec_one`).
* `svd_conj`: **`prop:svd`**, `H = O · dec(H(σ_j), A_L) · Oᵀ` with `O = diag(U, V) ⊗ I` orthogonal.
* `chiR_conj`, `chiL_conj`: normalised partial traces of `O · dec(F, A) · Oᵀ` are averages over the singular values.
* `chiR_inv`, `chiL_inv`, `chiR_gram`, `chiL_gram`: the partial traces of `H⁻¹` and of `H⁻¹ 𝔅 H⁻¹`.
-/
import FrozenCGMT.Frozen.Construct

open Matrix Finset RealInnerProductSpace WithLp
open scoped Kronecker

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace FrozenCGMT.Ridge

open FrozenCGMT.Est (bd χL χR)

variable {ι κ ρ K : Type*} [Fintype ι] [Fintype κ] [Fintype ρ] [Fintype K]
  [DecidableEq ι] [DecidableEq κ] [DecidableEq ρ] [DecidableEq K]

local notation "Ix" => (ι ⊕ κ) × K

/-! ### The singular value decomposition -/

/-- The eigenvalues of `XᵀX`. -/
noncomputable def eig (X : Matrix ι κ ℝ) : κ → ℝ := (isHermitian_conjTranspose_mul_self X).eigenvalues

lemma eig_nonneg (X : Matrix ι κ ℝ) (j : κ) : 0 ≤ eig X j := eigenvalues_conjTranspose_mul_self_nonneg X j

/-- The rectangular diagonal matrix `Σ`. -/
def Sg (ε : ι ≃ κ ⊕ ρ) (σ : κ → ℝ) : Matrix ι κ ℝ := fun i j => if i = ε.symm (Sum.inl j) then σ j else 0

/-- **Singular value decomposition** (`|κ| ≤ |ι|`), with `σ_j = √(eig_j)`. -/
theorem exists_svd (ε : ι ≃ κ ⊕ ρ) (X : Matrix ι κ ℝ) :
    ∃ (U : Matrix ι ι ℝ) (V : Matrix κ κ ℝ), Uᵀ * U = 1 ∧ U * Uᵀ = 1 ∧ Vᵀ * V = 1 ∧ V * Vᵀ = 1 ∧
      X = U * Sg ε (fun j => √(eig X j)) * Vᵀ := by
  set h := isHermitian_conjTranspose_mul_self X with hh
  set v := h.eigenvectorBasis
  have hv : ∀ j, (Xᵀ * X) *ᵥ ofLp (v j) = eig X j • ofLp (v j) := fun j => by
    exact h.mulVec_eigenvectorBasis j
  -- inner products of `X v_j`
  have hip : ∀ j k, (X *ᵥ ofLp (v j)) ⬝ᵥ (X *ᵥ ofLp (v k)) = if j = k then eig X j else 0 := fun j k => by
    have hvv : ofLp (v j) ⬝ᵥ ofLp (v k) = if j = k then 1 else 0 := by
      have := (orthonormal_iff_ite.1 v.orthonormal) j k
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm] at this
      exact this
    rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, hv, smul_dotProduct, hvv]
    split_ifs <;> simp
  -- the normalised vectors
  set u0 : ι → EuclideanSpace ℝ ι := fun i =>
    Sum.elim (fun j => toLp 2 ((√(eig X j))⁻¹ • (X *ᵥ ofLp (v j)))) (fun _ => 0) (ε i)
  set s : Set ι := {i | ∃ j, i = ε.symm (Sum.inl j) ∧ eig X j ≠ 0}
  have hon : Orthonormal ℝ (s.domRestrict u0) := by
    rw [orthonormal_iff_ite]
    rintro ⟨i, j, rfl, hj⟩ ⟨i', k, rfl, hk⟩
    have e1 : ∀ j, u0 (ε.symm (Sum.inl j)) = toLp 2 ((√(eig X j))⁻¹ • (X *ᵥ ofLp (v j))) := fun j => by
      simp [u0]
    show ⟪u0 _, u0 _⟫ = _
    rw [e1, e1, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm, smul_dotProduct,
      dotProduct_smul, hip]
    by_cases hjk : j = k
    · subst hjk
      have hp : 0 < eig X j := lt_of_le_of_ne (eig_nonneg X j) (Ne.symm hj)
      have : √(eig X j) ≠ 0 := (Real.sqrt_pos.2 hp).ne'
      simp only [ite_true, smul_eq_mul]
      field_simp
      exact (Real.sq_sqrt hp.le).symm
    · have : ¬ (⟨ε.symm (Sum.inl j), j, rfl, hj⟩ : s) = ⟨ε.symm (Sum.inl k), k, rfl, hk⟩ := by
        intro h'
        have := congrArg Subtype.val h'
        exact hjk (Sum.inl_injective (ε.symm.injective this))
      simp [hjk, this]
  obtain ⟨u, hu⟩ := hon.exists_orthonormalBasis_extension_of_card_eq (by simp)
  -- `X v_j = σ_j u_j`
  have hXv : ∀ j, X *ᵥ ofLp (v j) = √(eig X j) • ofLp (u (ε.symm (Sum.inl j))) := fun j => by
    by_cases hj : eig X j = 0
    · rw [hj, Real.sqrt_zero, zero_smul]
      have := hip j j
      rw [ite_eq_left rfl, hj] at this
      exact dotProduct_self_eq_zero.1 this
    · rw [hu _ ⟨j, rfl, hj⟩]
      have hp : 0 < eig X j := lt_of_le_of_ne (eig_nonneg X j) (Ne.symm hj)
      simp only [u0, Equiv.apply_symm_apply, Sum.elim_inl, smul_smul]
      rw [mul_inv_cancel₀ (Real.sqrt_pos.2 hp).ne', one_smul]
  set U : Matrix ι ι ℝ := fun i i' => u i' i
  set V : Matrix κ κ ℝ := fun j j' => v j' j
  have hU : Uᵀ * U = 1 := by
    ext a b
    have := (orthonormal_iff_ite.1 u.orthonormal) a b
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm] at this
    rw [Matrix.one_apply, ← this]; rfl
  have hV : Vᵀ * V = 1 := by
    ext a b
    have := (orthonormal_iff_ite.1 v.orthonormal) a b
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm] at this
    rw [Matrix.one_apply, ← this]; rfl
  have hV' : V * Vᵀ = 1 := mul_eq_one_comm.1 hV
  refine ⟨U, V, hU, mul_eq_one_comm.1 hU, hV, hV', ?_⟩
  have hXV : X * V = U * Sg ε (fun j => √(eig X j)) := by
    ext i j
    have h1 : (X * V) i j = (X *ᵥ ofLp (v j)) i := rfl
    rw [h1, hXv, Matrix.mul_apply]
    simp only [Sg, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Pi.smul_apply, smul_eq_mul]
    exact mul_comm _ _
  rw [← hXV, Matrix.mul_assoc, hV', Matrix.mul_one]

/-! ### Block-diagonal matrices in the original indices -/

/-- The reindexing: `L`-row `ε⁻¹(j)` and `R`-row `j` form block `j`; the remaining `L`-rows are single blocks. -/
def Eix (ε : ι ≃ κ ⊕ ρ) : Ix ≃ ((K ⊕ K) × κ) ⊕ (K × ρ) where
  toFun x := Sum.elim (fun i => Sum.elim (fun j => Sum.inl (Sum.inl x.2, j)) (fun r => Sum.inr (x.2, r)) (ε i))
    (fun j => Sum.inl (Sum.inr x.2, j)) x.1
  invFun y := Sum.elim (fun q => Sum.elim (fun a => (Sum.inl (ε.symm (Sum.inl q.2)), a))
    (fun a => (Sum.inr q.2, a)) q.1) (fun q => (Sum.inl (ε.symm (Sum.inr q.2)), q.1)) y
  left_inv := by
    rintro ⟨i | j, a⟩
    · rcases h : ε i with j | r
      · have h2 : ε.symm (Sum.inl j) = i := by rw [← h, Equiv.symm_apply_apply]
        simp only [Sum.elim_inl, Sum.elim_inr, h, h2]
      · have h2 : ε.symm (Sum.inr r) = i := by rw [← h, Equiv.symm_apply_apply]
        simp only [Sum.elim_inl, Sum.elim_inr, h, h2]
    · rfl
  right_inv := by
    rintro (⟨a | a, j⟩ | ⟨a, r⟩) <;> simp

/-- The block-diagonal matrix with blocks `F_j` (`j ∈ κ`) and `A` (`r ∈ ρ`). -/
def dec (ε : ι ≃ κ ⊕ ρ) (F : κ → Matrix (K ⊕ K) (K ⊕ K) ℝ) (A : Matrix K K ℝ) : Matrix Ix Ix ℝ :=
  (fromBlocks (blockDiagonal F) 0 0 (blockDiagonal fun _ : ρ => A)).submatrix (Eix ε) (Eix ε)

lemma dec_mul (ε : ι ≃ κ ⊕ ρ) (F F' : κ → Matrix (K ⊕ K) (K ⊕ K) ℝ) (A A' : Matrix K K ℝ) :
    dec ε F A * dec ε F' A' = dec ε (fun j => F j * F' j) (A * A') := by
  simp only [dec]
  rw [submatrix_mul_equiv, fromBlocks_multiply]
  simp [blockDiagonal_mul]

lemma dec_one (ε : ι ≃ κ ⊕ ρ) : dec (K := K) ε (fun _ => 1) 1 = 1 := by
  simp only [dec]
  have h1 : blockDiagonal (fun _ : κ => (1 : Matrix (K ⊕ K) (K ⊕ K) ℝ)) = 1 := blockDiagonal_one
  have h2 : blockDiagonal (fun _ : ρ => (1 : Matrix K K ℝ)) = 1 := blockDiagonal_one
  rw [h1, h2, fromBlocks_one, submatrix_one_equiv]

/-- The matrix `[[0, X], [Xᵀ, 0]] ⊗ I`. -/
def Xh (X : Matrix ι κ ℝ) : Matrix Ix Ix ℝ := fromBlocks 0 X Xᵀ 0 ⊗ₖ (1 : Matrix K K ℝ)

/-- The Hessian `H(X) = [[I ⊗ A_L, X ⊗ I], [Xᵀ ⊗ I, I ⊗ A_R]]`. -/
def Hm (AL AR : Matrix K K ℝ) (X : Matrix ι κ ℝ) : Matrix Ix Ix ℝ := bd AL AR + Xh X

/-- The `2k × 2k` Hessian `H(σ) = [[A_L, σI], [σI, A_R]]` of one singular value. -/
def Hs (AL AR : Matrix K K ℝ) (σ : ℝ) : Matrix (K ⊕ K) (K ⊕ K) ℝ := fromBlocks AL (σ • 1) (σ • 1) AR

/-- `O = diag(U, V) ⊗ I`. -/
def Rot (U : Matrix ι ι ℝ) (V : Matrix κ κ ℝ) : Matrix Ix Ix ℝ := fromBlocks U 0 0 V ⊗ₖ (1 : Matrix K K ℝ)

lemma bd_kron (A B : Matrix K K ℝ) :
    bd (ι := ι) (κ := κ) A B = (fromBlocks 1 0 0 0 : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ) ⊗ₖ A +
      (fromBlocks 0 0 0 1 : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ) ⊗ₖ B := by
  ext ⟨i | j, a⟩ ⟨i' | j', b⟩ <;> simp [bd, kroneckerMap_apply, Matrix.one_apply]

lemma bd_dec (ε : ι ≃ κ ⊕ ρ) (A B : Matrix K K ℝ) :
    bd (ι := ι) (κ := κ) A B = dec ε (fun _ => fromBlocks A 0 0 B) A := by
  ext ⟨i | j, a⟩ ⟨i' | j', b⟩
  · rcases h : ε i with j | r <;> rcases h' : ε i' with j' | r' <;>
      simp [bd, dec, Eix, h, h', blockDiagonal_apply, ← ε.injective.eq_iff (a := i)]
  · rcases h : ε i with j | r <;> simp [bd, dec, Eix, h, blockDiagonal_apply]
  · rcases h : ε i' with j | r <;> simp [bd, dec, Eix, h, blockDiagonal_apply]
  · simp [bd, dec, Eix, blockDiagonal_apply]

lemma Xh_Sg (ε : ι ≃ κ ⊕ ρ) (σ : κ → ℝ) (AL AR : Matrix K K ℝ) :
    Hm AL AR (Sg ε σ) = dec ε (fun j => Hs AL AR (σ j)) AL := by
  ext ⟨i | j, a⟩ ⟨i' | j', b⟩
  · rcases h : ε i with j | r <;> rcases h' : ε i' with j' | r' <;>
      simp [Hm, Xh, Hs, bd, dec, Eix, h, h', blockDiagonal_apply, kroneckerMap_apply,
        ← ε.injective.eq_iff (a := i)]
  · rcases h : ε i with j | r <;>
      simp [Hm, Xh, Hs, Sg, bd, dec, Eix, h, blockDiagonal_apply, kroneckerMap_apply,
        Equiv.eq_symm_apply, Matrix.one_apply]
    by_cases h1 : j = j'
    · subst h1; simp
    · simp [h1]
  · rcases h : ε i' with j' | r <;>
      simp [Hm, Xh, Hs, Sg, bd, dec, Eix, h, blockDiagonal_apply, kroneckerMap_apply,
        Equiv.eq_symm_apply, Matrix.one_apply]
    by_cases h1 : j = j'
    · subst h1; simp
    · simp [h1, Ne.symm h1]
  · simp [Hm, Xh, Hs, bd, dec, Eix, blockDiagonal_apply, kroneckerMap_apply]

section Rot

variable {U : Matrix ι ι ℝ} {V : Matrix κ κ ℝ}

lemma Rot_transpose : (Rot (K := K) U V)ᵀ = Rot Uᵀ Vᵀ := by
  simp only [Rot]
  rw [← kroneckerMap_transpose]
  simp [fromBlocks_transpose]

lemma Rot_mul (U' : Matrix ι ι ℝ) (V' : Matrix κ κ ℝ) :
    Rot (K := K) U V * Rot U' V' = Rot (U * U') (V * V') := by
  simp only [Rot]
  rw [← mul_kronecker_mul, fromBlocks_multiply]
  simp

lemma Rot_one : Rot (ι := ι) (κ := κ) (K := K) 1 1 = 1 := by
  simp only [Rot]
  rw [fromBlocks_one]
  exact one_kronecker_one

variable (hU : Uᵀ * U = 1) (hU' : U * Uᵀ = 1) (hV : Vᵀ * V = 1) (hV' : V * Vᵀ = 1)

include hU hV in
lemma Rot_tmul : (Rot (K := K) U V)ᵀ * Rot U V = 1 := by rw [Rot_transpose, Rot_mul, hU, hV, Rot_one]

include hU' hV' in
lemma Rot_mult : Rot (K := K) U V * (Rot U V)ᵀ = 1 := by rw [Rot_transpose, Rot_mul, hU', hV', Rot_one]

include hU' hV' in
/-- Row-block-diagonal matrices with identical blocks commute with the rotation. -/
lemma Rot_bd (A B : Matrix K K ℝ) : Rot U V * bd A B * (Rot U V)ᵀ = bd A B := by
  rw [Rot_transpose, bd_kron, Matrix.mul_add, Matrix.add_mul]
  simp only [Rot]
  rw [← mul_kronecker_mul, ← mul_kronecker_mul, ← mul_kronecker_mul, ← mul_kronecker_mul]
  simp [fromBlocks_multiply, hU', hV']

lemma Rot_Xh (S : Matrix ι κ ℝ) : Rot U V * Xh (K := K) S * (Rot U V)ᵀ = Xh (U * S * Vᵀ) := by
  rw [Rot_transpose]
  simp only [Rot, Xh]
  rw [← mul_kronecker_mul, ← mul_kronecker_mul]
  simp [fromBlocks_multiply, Matrix.mul_assoc]

include hU' hV' in
/-- **`prop:svd`**: `H = O · (⊕_j H(σ_j) ⊕ A_L^{⊕(n-p)}) · Oᵀ`. -/
theorem svd_conj (ε : ι ≃ κ ⊕ ρ) {X : Matrix ι κ ℝ} {σ : κ → ℝ} (hX : X = U * Sg ε σ * Vᵀ)
    (AL AR : Matrix K K ℝ) :
    Hm AL AR X = Rot U V * dec ε (fun j => Hs AL AR (σ j)) AL * (Rot U V)ᵀ := by
  rw [← Xh_Sg, Hm, Hm, Matrix.mul_add, Matrix.add_mul, Rot_bd hU' hV', Rot_Xh, hX]

include hU hV in
/-- Conjugation by the rotation is multiplicative. -/
lemma conj_mul (M N : Matrix Ix Ix ℝ) :
    (Rot U V * M * (Rot U V)ᵀ) * (Rot U V * N * (Rot U V)ᵀ) = Rot U V * (M * N) * (Rot U V)ᵀ := by
  have h := Rot_tmul (K := K) hU hV
  calc _ = Rot U V * M * ((Rot U V)ᵀ * Rot U V) * N * (Rot U V)ᵀ := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [h, Matrix.mul_one]; simp only [Matrix.mul_assoc]

/-! ### Partial traces -/

lemma Rot_inl (i : ι) (a : K) (M : Matrix Ix Ix ℝ) (b : K) :
    (Rot (K := K) U V * M * (Rot (K := K) U V)ᵀ : Matrix Ix Ix ℝ) (Sum.inl i, a) (Sum.inl i, b) =
      ∑ x, ∑ y, U i x * U i y * M (Sum.inl x, a) (Sum.inl y, b) := by
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_sum_type, Rot, kroneckerMap_apply,
    transpose_apply, fromBlocks_apply₁₁, fromBlocks_apply₁₂, Matrix.one_apply, Matrix.zero_apply, zero_mul, mul_ite, mul_one,
    mul_zero, ite_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_const_zero, add_zero,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring

lemma Rot_inr (j : κ) (a : K) (M : Matrix Ix Ix ℝ) (b : K) :
    (Rot (K := K) U V * M * (Rot (K := K) U V)ᵀ : Matrix Ix Ix ℝ) (Sum.inr j, a) (Sum.inr j, b) =
      ∑ x, ∑ y, V j x * V j y * M (Sum.inr x, a) (Sum.inr y, b) := by
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_sum_type, Rot, kroneckerMap_apply,
    transpose_apply, fromBlocks_apply₂₁, fromBlocks_apply₂₂, Matrix.one_apply, Matrix.zero_apply, zero_mul, mul_ite, mul_one,
    mul_zero, ite_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_const_zero, zero_add,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring

lemma sum_orth {τ : Type*} [Fintype τ] [DecidableEq τ] {W : Matrix τ τ ℝ} (hW : Wᵀ * W = 1) (f : τ → τ → ℝ) :
    ∑ i, ∑ x, ∑ y, W i x * W i y * f x y = ∑ x, f x x := by
  have h : ∀ x y, ∑ i, W i x * W i y = if x = y then 1 else 0 := fun x y => by
    rw [← Matrix.one_apply, ← hW]; rfl
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul, h]
  simp

include hU in
lemma chiL_rot (M : Matrix Ix Ix ℝ) : χL (Rot U V * M * (Rot U V)ᵀ) = χL M := by
  funext a b
  simp only [χL, Rot_inl]
  rw [sum_orth hU (fun x y => M (Sum.inl x, a) (Sum.inl y, b))]

include hV in
lemma chiR_rot (M : Matrix Ix Ix ℝ) : χR (Rot U V * M * (Rot U V)ᵀ) = χR M := by
  funext a b
  simp only [χR, Rot_inr]
  rw [sum_orth hV (fun x y => M (Sum.inr x, a) (Sum.inr y, b))]

end Rot

lemma chiR_dec (ε : ι ≃ κ ⊕ ρ) (F : κ → Matrix (K ⊕ K) (K ⊕ K) ℝ) (A : Matrix K K ℝ) (a b : K) :
    χR (dec ε F A) a b = (Fintype.card κ : ℝ)⁻¹ * ∑ j, F j (Sum.inr a) (Sum.inr b) := by
  simp [χR, dec, Eix, blockDiagonal_apply]

lemma chiL_dec (ε : ι ≃ κ ⊕ ρ) (F : κ → Matrix (K ⊕ K) (K ⊕ K) ℝ) (A : Matrix K K ℝ) (a b : K) :
    χL (dec ε F A) a b = (Fintype.card ι : ℝ)⁻¹ *
      (∑ j, F j (Sum.inl a) (Sum.inl b) + (Fintype.card ρ : ℝ) * A a b) := by
  simp only [χL]
  rw [← ε.symm.sum_comp, Fintype.sum_sum_type]
  simp [dec, Eix, blockDiagonal_apply]

/-! ### `H⁻¹` and `H⁻¹ 𝔅 H⁻¹` -/

section Inv

variable {AL AR AL' : Matrix K K ℝ} {X : Matrix ι κ ℝ} {s : ℝ} {Hi : ℝ → Matrix (K ⊕ K) (K ⊕ K) ℝ}
  {G : Matrix ((ι ⊕ κ) × K) ((ι ⊕ κ) × K) ℝ}

/-- **`prop:svd` for the inverse** of `H(sX)`: if `H(σ) · Hi(σ) = 1` for all `σ`, `A_L A_L' = 1` and `G H = 1`, then `G` is the
rotated direct sum of the `Hi(s σ_j)` and of copies of `A_L'`. -/
theorem inv_conj (ε : ι ≃ κ ⊕ ρ) (hHi : ∀ σ, Hs AL AR σ * Hi σ = 1) (hA : AL * AL' = 1)
    (hG : G * Hm AL AR (s • X) = 1) :
    ∃ (U : Matrix ι ι ℝ) (V : Matrix κ κ ℝ), Uᵀ * U = 1 ∧ U * Uᵀ = 1 ∧ Vᵀ * V = 1 ∧ V * Vᵀ = 1 ∧
      G = Rot (K := K) U V * dec ε (fun j => Hi (s * √(eig X j))) AL' * (Rot (K := K) U V)ᵀ := by
  obtain ⟨U, V, hU, hU', hV, hV', hX⟩ := exists_svd ε X
  refine ⟨U, V, hU, hU', hV, hV', ?_⟩
  have hX' : s • X = U * Sg ε (fun j => s * √(eig X j)) * Vᵀ := by
    have e : Sg ε (fun j => s * √(eig X j)) = s • Sg ε (fun j => √(eig X j)) := by
      ext i j; simp [Sg]
    rw [e, Matrix.mul_smul, Matrix.smul_mul, ← hX]
  have h1 : Hm AL AR (s • X) * (Rot U V * dec ε (fun j => Hi (s * √(eig X j))) AL' * (Rot (K := K) U V)ᵀ) = 1 := by
    rw [svd_conj hU' hV' ε hX' AL AR, conj_mul hU hV, dec_mul]
    simp only [hHi, hA]
    rw [dec_one, Matrix.mul_one, Rot_mult hU' hV']
  calc G = G * (Hm AL AR (s • X) * (Rot U V * dec ε (fun j => Hi (s * √(eig X j))) AL' * (Rot (K := K) U V)ᵀ)) := by
        rw [h1, Matrix.mul_one]
    _ = _ := by rw [← Matrix.mul_assoc, hG, Matrix.one_mul]

variable (ε : ι ≃ κ ⊕ ρ) (hHi : ∀ σ, Hs AL AR σ * Hi σ = 1) (hA : AL * AL' = 1) (hG : G * Hm AL AR (s • X) = 1)

include ε hHi hA hG

/-- **`prop:svd`**: `χ_R(H⁻¹)` is a linear statistic of the singular values. -/
theorem chiR_inv (a b : K) :
    χR G a b = (Fintype.card κ : ℝ)⁻¹ * ∑ j, Hi (s * √(eig X j)) (Sum.inr a) (Sum.inr b) := by
  obtain ⟨U, V, hU, -, hV, -, rfl⟩ := inv_conj ε hHi hA hG
  rw [chiR_rot hV, chiR_dec]

/-- **`prop:svd`**: `χ_L(H⁻¹)`. -/
theorem chiL_inv (a b : K) :
    χL G a b = (Fintype.card ι : ℝ)⁻¹ *
      (∑ j, Hi (s * √(eig X j)) (Sum.inl a) (Sum.inl b) + (Fintype.card ρ : ℝ) * AL' a b) := by
  obtain ⟨U, V, hU, -, hV, -, rfl⟩ := inv_conj ε hHi hA hG
  rw [chiL_rot hU, chiL_dec]

lemma gram_conj (BL BR : Matrix K K ℝ) :
    ∃ (U : Matrix ι ι ℝ) (V : Matrix κ κ ℝ), Uᵀ * U = 1 ∧ Vᵀ * V = 1 ∧
      G * bd (ι := ι) (κ := κ) BL BR * G = Rot (K := K) U V * dec ε (fun j => Hi (s * √(eig X j)) * fromBlocks BL 0 0 BR * Hi (s * √(eig X j)))
        (AL' * BL * AL') * (Rot (K := K) U V)ᵀ := by
  obtain ⟨U, V, hU, hU', hV, hV', h⟩ := inv_conj ε hHi hA hG
  refine ⟨U, V, hU, hV, ?_⟩
  rw [← dec_mul, ← dec_mul, ← bd_dec ε BL BR, ← conj_mul hU hV, ← conj_mul hU hV, Rot_bd hU' hV', ← h]

/-- **`prop:svd`**: `χ_R(H⁻¹ 𝔅 H⁻¹)`. -/
theorem chiR_gram (BL BR : Matrix K K ℝ) (a b : K) :
    χR (G * bd (ι := ι) (κ := κ) BL BR * G) a b = (Fintype.card κ : ℝ)⁻¹ *
      ∑ j, (Hi (s * √(eig X j)) * fromBlocks BL 0 0 BR * Hi (s * √(eig X j))) (Sum.inr a) (Sum.inr b) := by
  obtain ⟨U, V, hU, hV, h⟩ := gram_conj ε hHi hA hG BL BR
  rw [h, chiR_rot hV, chiR_dec]

/-- **`prop:svd`**: `χ_L(H⁻¹ 𝔅 H⁻¹)`. -/
theorem chiL_gram (BL BR : Matrix K K ℝ) (a b : K) :
    χL (G * bd (ι := ι) (κ := κ) BL BR * G) a b = (Fintype.card ι : ℝ)⁻¹ *
      (∑ j, (Hi (s * √(eig X j)) * fromBlocks BL 0 0 BR * Hi (s * √(eig X j))) (Sum.inl a) (Sum.inl b) +
        (Fintype.card ρ : ℝ) * (AL' * BL * AL') a b) := by
  obtain ⟨U, V, hU, hV, h⟩ := gram_conj ε hHi hA hG BL BR
  rw [h, chiL_rot hU, chiL_dec]

end Inv

end FrozenCGMT.Ridge
