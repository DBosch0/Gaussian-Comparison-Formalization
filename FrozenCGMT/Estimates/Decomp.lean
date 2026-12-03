/-
**`eq:decomp`** of Paper I, at the level of matrices on `(ι ⊕ κ) × K` (`n = |ι|`, `p = |κ|`, `k = |K|`).

* `bd A B = I_n ⊗ A ⊕ I_p ⊗ B`.
* `Smat p G = p⁻¹ Σ_ij E_ij G E_ij` (`𝒮[G]`) splits as `bd (χ_R G) (α χ_L G) + 𝒮_o[G]` (`Smat_eq`).
* `Wmat p x = p⁻¹ Σ_ij (E_ij x)(E_ij x)ᵀ` (`W(x)`) splits as `bd (Γ_R x) (α Γ_L x) + 𝓡` (`Wmat_eq`).
* Hence, with `𝒮₀ = -bd χ⁰_R (α χ⁰_L)` and `𝒢(Q) = bd Q_R (α Q_L)`,
  `Δ𝒮 = 𝒮[G] + 𝒮₀ = D_χ + 𝒮_o[G]` and `W - 𝒢(Q) = D_Δ + 𝓡` (`decomp_S`, `decomp_W`), with the response and
  Gram deviations `D_χ = bd (δχ_R) (α δχ_L)`, `D_Δ = bd (Δ_R) (α Δ_L)`.
* `‖bd A B‖ ≤ ‖A‖_F + |α| ‖B‖_F` in the sense of `OpLe` (`opLe_bd`), with `‖·‖_F` the Frobenius norm.
-/
import FrozenCGMT.Estimates.Expectation

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

open Matrix Finset

namespace FrozenCGMT.Est

variable {ι κ K : Type*} [Fintype ι] [Fintype κ] [Fintype K]
  [DecidableEq ι] [DecidableEq κ] [DecidableEq K]

local notation "Ix" => (ι ⊕ κ) × K

/-- `bd A B = I_n ⊗ A ⊕ I_p ⊗ B`. -/
def bd (A B : Matrix K K ℝ) : Matrix Ix Ix ℝ
  | (Sum.inl i, a), (Sum.inl i', b) => if i = i' then A a b else 0
  | (Sum.inr j, a), (Sum.inr j', b) => if j = j' then B a b else 0
  | (Sum.inl _, _), (Sum.inr _, _) => 0
  | (Sum.inr _, _), (Sum.inl _, _) => 0

lemma bd_blockDiag (A B : Matrix K K ℝ) : BlockDiag (bd (ι := ι) (κ := κ) A B) := by
  intro r r' a b h
  rcases r with i | j <;> rcases r' with i' | j' <;> simp_all [bd]

lemma dblk_bd_inl (A B : Matrix K K ℝ) (i : ι) : dblk (bd (κ := κ) A B) (Sum.inl i) = A := by
  ext a b; simp [dblk, bd]

lemma dblk_bd_inr (A B : Matrix K K ℝ) (j : κ) : dblk (bd (ι := ι) A B) (Sum.inr j) = B := by
  ext a b; simp [dblk, bd]

lemma bd_add (A B A' B' : Matrix K K ℝ) :
    bd (ι := ι) (κ := κ) (A + A') (B + B') = bd A B + bd A' B' := by
  ext ⟨r, a⟩ ⟨r', b⟩; rcases r with i | j <;> rcases r' with i' | j' <;> simp [bd] <;>
    split_ifs <;> simp

lemma bd_neg (A B : Matrix K K ℝ) : bd (ι := ι) (κ := κ) (-A) (-B) = -bd A B := by
  ext ⟨r, a⟩ ⟨r', b⟩; rcases r with i | j <;> rcases r' with i' | j' <;> simp [bd] <;>
    split_ifs <;> simp

lemma bd_sub (A B A' B' : Matrix K K ℝ) :
    bd (ι := ι) (κ := κ) (A - A') (B - B') = bd A B - bd A' B' := by
  rw [sub_eq_add_neg, sub_eq_add_neg, bd_add, bd_neg, ← sub_eq_add_neg]

lemma bd_transpose (A B : Matrix K K ℝ) : (bd (ι := ι) (κ := κ) A B)ᵀ = bd Aᵀ Bᵀ := by
  ext ⟨r, a⟩ ⟨r', b⟩; rcases r with i | j <;> rcases r' with i' | j' <;> simp [bd, eq_comm]

/-! ### Frobenius norm and operator bounds -/

/-- The Frobenius norm. -/
noncomputable def fro (A : Matrix K K ℝ) : ℝ := Real.sqrt (froSq A)

lemma fro_nonneg (A : Matrix K K ℝ) : 0 ≤ fro A := Real.sqrt_nonneg _

lemma opLe_fro (A : Matrix K K ℝ) : OpLe A (fro A) := by
  intro v
  rw [vn_eq_sqrt, vn_eq_sqrt, fro, ← Real.sqrt_mul (froSq_nonneg A)]
  refine Real.sqrt_le_sqrt ?_
  simp only [mulVec, dotProduct, froSq]
  rw [Finset.sum_mul]
  refine sum_le_sum fun a _ => ?_
  exact Finset.sum_mul_sq_le_sq_mul_sq univ (fun b => A a b) v

/-- `‖I_n ⊗ A ⊕ I_p ⊗ B‖ ≤ ‖A‖_F + ‖B‖_F`. -/
lemma opLe_bd (A B : Matrix K K ℝ) : OpLe (bd (ι := ι) (κ := κ) A B) (fro A + fro B) := by
  refine opLe_of_blockDiag (bd_blockDiag A B) (add_nonneg (fro_nonneg _) (fro_nonneg _))
    fun r => ?_
  rcases r with i | j
  · rw [dblk_bd_inl]; exact (opLe_fro A).mono (le_add_of_nonneg_right (fro_nonneg _))
  · rw [dblk_bd_inr]; exact (opLe_fro B).mono (le_add_of_nonneg_left (fro_nonneg _))

/-! ### The averaged blocks and `lem:structure` -/

/-- `n = |ι|`, `p = |κ|` as reals. -/
local notation "nR" => (Fintype.card ι : ℝ)
local notation "pR" => (Fintype.card κ : ℝ)

/-- `χ_L(A) = n⁻¹ Σ_i A_{L_iL_i}`. -/
noncomputable def χL (A : Matrix Ix Ix ℝ) : Matrix K K ℝ :=
  fun a b => nR⁻¹ * ∑ i, A (Sum.inl i, a) (Sum.inl i, b)
/-- `χ_R(A) = p⁻¹ Σ_j A_{R_jR_j}`. -/
noncomputable def χR (A : Matrix Ix Ix ℝ) : Matrix K K ℝ :=
  fun a b => pR⁻¹ * ∑ j, A (Sum.inr j, a) (Sum.inr j, b)
/-- `Γ_L(x) = n⁻¹ LᵀL`. -/
noncomputable def ΓL (x : Ix → ℝ) : Matrix K K ℝ :=
  fun a b => nR⁻¹ * ∑ i, x (Sum.inl i, a) * x (Sum.inl i, b)
/-- `Γ_R(x) = p⁻¹ RᵀR`. -/
noncomputable def ΓR (x : Ix → ℝ) : Matrix K K ℝ :=
  fun a b => pR⁻¹ * ∑ j, x (Sum.inr j, a) * x (Sum.inr j, b)

/-- `𝒮[A] = p⁻¹ Σ_ij E_ij A E_ij`. -/
noncomputable def Smat (A : Matrix Ix Ix ℝ) : Matrix Ix Ix ℝ :=
  pR⁻¹ • ∑ i, ∑ j, Emat i j * A * Emat i j

/-- `W(x) = p⁻¹ Σ_ij (E_ij x)(E_ij x)ᵀ`. -/
noncomputable def Wmat (x : Ix → ℝ) : Matrix Ix Ix ℝ :=
  pR⁻¹ • ∑ i, ∑ j, vecMulVec (Emat i j *ᵥ x) (Emat i j *ᵥ x)

lemma Emat_mul_inl (i : ι) (j : κ) (A : Matrix Ix Ix ℝ) (i' : ι) (a : K) (m : Ix) :
    (Emat i j * A : Matrix Ix Ix ℝ) (Sum.inl i', a) m = if i' = i then A (Sum.inr j, a) m else 0 :=
  Emat_mulVec_inl i j (fun y => A y m) i' a

lemma Emat_mul_inr (i : ι) (j : κ) (A : Matrix Ix Ix ℝ) (j' : κ) (a : K) (m : Ix) :
    (Emat i j * A : Matrix Ix Ix ℝ) (Sum.inr j', a) m = if j' = j then A (Sum.inl i, a) m else 0 :=
  Emat_mulVec_inr i j (fun y => A y m) j' a

lemma Emat_transpose (i : ι) (j : κ) : (Emat (K := K) i j)ᵀ = Emat i j := by
  ext ⟨r, a⟩ ⟨r', b⟩
  rcases r with i' | j' <;> rcases r' with i'' | j'' <;> simp [Emat, transpose_apply, eq_comm]

lemma mul_Emat_apply (i : ι) (j : κ) (A : Matrix Ix Ix ℝ) (m m' : Ix) :
    (A * Emat i j : Matrix Ix Ix ℝ) m m' = (Emat i j * Aᵀ : Matrix Ix Ix ℝ) m' m := by
  rw [← transpose_apply (A * Emat i j), transpose_mul, Emat_transpose]

lemma EAE_ll (i : ι) (j : κ) (A : Matrix Ix Ix ℝ) (i' i'' : ι) (a b : K) :
    (Emat i j * A * Emat i j : Matrix Ix Ix ℝ) (Sum.inl i', a) (Sum.inl i'', b) =
      if i' = i ∧ i'' = i then A (Sum.inr j, a) (Sum.inr j, b) else 0 := by
  rw [mul_Emat_apply, Emat_mul_inl, transpose_apply, Emat_mul_inl]; split_ifs <;> simp_all

lemma EAE_lr (i : ι) (j : κ) (A : Matrix Ix Ix ℝ) (i' : ι) (j'' : κ) (a b : K) :
    (Emat i j * A * Emat i j : Matrix Ix Ix ℝ) (Sum.inl i', a) (Sum.inr j'', b) =
      if i' = i ∧ j'' = j then A (Sum.inr j, a) (Sum.inl i, b) else 0 := by
  rw [mul_Emat_apply, Emat_mul_inr, transpose_apply, Emat_mul_inl]; split_ifs <;> simp_all

lemma EAE_rl (i : ι) (j : κ) (A : Matrix Ix Ix ℝ) (j' : κ) (i'' : ι) (a b : K) :
    (Emat i j * A * Emat i j : Matrix Ix Ix ℝ) (Sum.inr j', a) (Sum.inl i'', b) =
      if j' = j ∧ i'' = i then A (Sum.inl i, a) (Sum.inr j, b) else 0 := by
  rw [mul_Emat_apply, Emat_mul_inl, transpose_apply, Emat_mul_inr]; split_ifs <;> simp_all

lemma EAE_rr (i : ι) (j : κ) (A : Matrix Ix Ix ℝ) (j' j'' : κ) (a b : K) :
    (Emat i j * A * Emat i j : Matrix Ix Ix ℝ) (Sum.inr j', a) (Sum.inr j'', b) =
      if j' = j ∧ j'' = j then A (Sum.inl i, a) (Sum.inl i, b) else 0 := by
  rw [mul_Emat_apply, Emat_mul_inr, transpose_apply, Emat_mul_inr]; split_ifs <;> simp_all

lemma Smat_eq (hn : nR ≠ 0) (A : Matrix Ix Ix ℝ) :
    Smat A = bd (χR A) ((nR / pR) • χL A) + Somat pR A := by
  ext ⟨r, a⟩ ⟨r', b⟩
  simp only [Smat, Matrix.smul_apply, Matrix.sum_apply, Matrix.add_apply, smul_eq_mul]
  rcases r with i' | j' <;> rcases r' with i'' | j'' <;>
    simp only [EAE_ll, EAE_lr, EAE_rl, EAE_rr]
  · rcases eq_or_ne i' i'' with rfl | h
    · simp [bd, Somat, χR, ite_and, Finset.sum_ite_eq', Finset.sum_ite_eq]
    · simp [h, h.symm, bd, Somat, ite_and]
  · simp [bd, Somat, ite_and, Finset.sum_ite_eq', Finset.sum_ite_eq]
  · simp [bd, Somat, ite_and, Finset.sum_ite_eq', Finset.sum_ite_eq]
  · rcases eq_or_ne j' j'' with rfl | h
    · simp [bd, Somat, χL, ite_and, Finset.sum_ite_eq', Finset.sum_ite_eq]; field_simp
    · simp [h, h.symm, bd, Somat, ite_and]

lemma Wmat_eq (hn : nR ≠ 0) (x : Ix → ℝ) :
    Wmat x = bd (ΓR x) ((nR / pR) • ΓL x) + Rmat pR x := by
  ext ⟨r, a⟩ ⟨r', b⟩
  simp only [Wmat, Matrix.smul_apply, Matrix.sum_apply, Matrix.add_apply, vecMulVec_apply, smul_eq_mul]
  rcases r with i' | j' <;> rcases r' with i'' | j'' <;>
    simp only [Emat_mulVec_inl, Emat_mulVec_inr]
  · by_cases h : i' = i'' <;> simp [h, bd, Rmat, ΓR, ite_and, Finset.sum_ite_eq', Finset.sum_ite_eq]
  · simp [bd, Rmat, ite_and, Finset.sum_ite_eq', Finset.sum_ite_eq]; ring
  · simp [bd, Rmat, ite_and, Finset.sum_ite_eq', Finset.sum_ite_eq]; ring
  · rcases eq_or_ne j' j'' with rfl | h
    · simp [bd, Rmat, ΓL, ite_and, Finset.sum_ite_eq', Finset.sum_ite_eq]; field_simp
    · simp [h, h.symm, bd, Rmat, ite_and]

/-! ### `eq:decomp` -/

/-- **`eq:decomp`, response part**: with `𝒮₀ = -(I_n ⊗ χ⁰_R ⊕ I_p ⊗ (n/p) χ⁰_L)`,
`𝒮[A] + 𝒮₀ = D_χ + 𝒮_o[A]` with `D_χ = I_n ⊗ (χ_R - χ⁰_R) ⊕ I_p ⊗ (n/p)(χ_L - χ⁰_L)`. -/
theorem decomp_S (hn : nR ≠ 0) (A : Matrix Ix Ix ℝ) (χ0L χ0R : Matrix K K ℝ) :
    Smat A + -bd χ0R ((nR / pR) • χ0L) =
      bd (χR A - χ0R) ((nR / pR) • (χL A - χ0L)) + Somat pR A := by
  rw [Smat_eq hn, smul_sub, bd_sub]; abel

/-- **`eq:decomp`, Gram part**: `W - 𝒢(Q) = D_Δ + 𝓡` with `𝒢(Q) = I_n ⊗ Q_R ⊕ I_p ⊗ (n/p) Q_L`. -/
theorem decomp_W (hn : nR ≠ 0) (x : Ix → ℝ) (QL QR : Matrix K K ℝ) :
    Wmat x - bd QR ((nR / pR) • QL) = bd (ΓR x - QR) ((nR / pR) • (ΓL x - QL)) + Rmat pR x := by
  rw [Wmat_eq hn, smul_sub, bd_sub]; abel

lemma fro_smul (c : ℝ) (A : Matrix K K ℝ) : fro (c • A) = |c| * fro A := by
  unfold fro froSq
  simp only [Matrix.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]

/-- The bound `‖D‖ ≤ ‖A‖_F + (n/p)‖B‖_F` on the deviation matrices of `eq:decomp`. -/
lemma opLe_bd_smul (A B : Matrix K K ℝ) :
    OpLe (bd (ι := ι) (κ := κ) A ((nR / pR) • B)) (fro A + nR / pR * fro B) := by
  have := opLe_bd (ι := ι) (κ := κ) A ((nR / pR) • B)
  rwa [fro_smul, abs_of_nonneg (by positivity)] at this

end FrozenCGMT.Est
