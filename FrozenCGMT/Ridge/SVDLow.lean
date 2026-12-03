/-
**`prop:svd` and `prop:mp` for `α ≤ 1` (`|ι| ≤ |κ|`).**

* `swapM`: reindexing `((ι ⊕ κ) × K) ≃ ((κ ⊕ ι) × K)` via `Equiv.sumComm`. It is a ring
  homomorphism swapping `χL` and `χR`, `bd BL BR` and `bd BR BL`, and `Hm AL AR X` and `Hm AR AL Xᵀ`.
* `chiL_inv_low`, `chiR_inv_low`, `chiL_gram_low`, `chiR_gram_low`: **`prop:svd` for `|ι| ≤ |κ|`**
  (an equivalence `ε : κ ≃ ι ⊕ ρ`), expressing `χL(H⁻¹)`, `χR(H⁻¹)`, `χL(H⁻¹ 𝔅 H⁻¹)`, `χR(H⁻¹ 𝔅 H⁻¹)`
  in terms of the `|ι|` eigenvalues `eig Xᵀ` of `X Xᵀ` and the `|ρ| = p − n` zero modes `(1 − α) A_R⁻¹`.
* `stieltjes_esd_eq_trace`: `S (esd X) x = |κ|⁻¹ * trace ((Xᵀ * X + x • 1)⁻¹)` for `x > 0`.
* `stieltjes_esd_low`: for any `X : Matrix ι κ ℝ` with `ε : κ ≃ ι ⊕ ρ`,
  `S (esd X) x = (|ι| / |κ|) * S (esd Xᵀ) x + (1 - |ι| / |κ|) * x⁻¹`.
* `marchenko_pastur_lt_one`: **`prop:mp` for `0 < α < 1`** — for `X = G / √p` with `n = α p → ∞`,
  `∫ f d(esd X) → ∫ f d(mpMeasure α)` in probability for every bounded continuous `f : ℝ≥0 →ᵇ ℝ`.
-/
import FrozenCGMT.Ridge.MPDensity

open Matrix Finset RealInnerProductSpace WithLp MeasureTheory Filter Topology ProbabilityTheory
  FrozenCGMT.Stieltjes FrozenCGMT.Gauss
open scoped Kronecker NNReal ENNReal BoundedContinuousFunction

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace FrozenCGMT.Ridge

open FrozenCGMT.Est (bd χL χR)

section SwapSVD

variable {ι κ ρ K : Type*} [Fintype ι] [Fintype κ] [Fintype ρ] [Fintype K]
  [DecidableEq ι] [DecidableEq κ] [DecidableEq ρ] [DecidableEq K]

/-- Swap of `L` and `R` blocks on `(ι ⊕ κ) × K`. -/
def swapIx : (ι ⊕ κ) × K ≃ (κ ⊕ ι) × K :=
  (Equiv.sumComm ι κ).prodCongr (Equiv.refl K)

/-- Swap of `L` and `R` blocks on `K ⊕ K`. -/
def swapK : K ⊕ K ≃ K ⊕ K := Equiv.sumComm K K

/-- Conjugate a matrix by `swapIx`. -/
def swapM (M : Matrix ((ι ⊕ κ) × K) ((ι ⊕ κ) × K) ℝ) : Matrix ((κ ⊕ ι) × K) ((κ ⊕ ι) × K) ℝ :=
  M.submatrix swapIx.symm swapIx.symm

/-- Conjugate a `2k × 2k` block matrix by `swapK`. -/
def swap2 (M : Matrix (K ⊕ K) (K ⊕ K) ℝ) : Matrix (K ⊕ K) (K ⊕ K) ℝ :=
  M.submatrix swapK.symm swapK.symm

lemma swapM_mul (A B : Matrix ((ι ⊕ κ) × K) ((ι ⊕ κ) × K) ℝ) :
    swapM (A * B) = swapM A * swapM B := by
  ext p q
  simp only [swapM, submatrix_apply, Matrix.mul_apply]
  exact (swapIx.symm.sum_comp _).symm

lemma swapM_one : swapM (1 : Matrix ((ι ⊕ κ) × K) ((ι ⊕ κ) × K) ℝ) = 1 := by
  ext p q
  simp only [swapM, submatrix_apply, Matrix.one_apply, EmbeddingLike.apply_eq_iff_eq]

lemma swap2_mul (A B : Matrix (K ⊕ K) (K ⊕ K) ℝ) :
    swap2 (A * B) = swap2 A * swap2 B := by
  ext p q
  simp only [swap2, submatrix_apply, Matrix.mul_apply]
  exact (swapK.symm.sum_comp _).symm

lemma swap2_one : swap2 (1 : Matrix (K ⊕ K) (K ⊕ K) ℝ) = 1 := by
  ext p q
  simp only [swap2, submatrix_apply, Matrix.one_apply, EmbeddingLike.apply_eq_iff_eq]

lemma swap2_Hs (AL AR : Matrix K K ℝ) (σ : ℝ) : swap2 (Hs AL AR σ) = Hs AR AL σ := by
  ext (a | a) (b | b) <;> simp [swap2, swapK, Hs]

lemma swap2_fromBlocks (BL BR : Matrix K K ℝ) :
    swap2 (fromBlocks BL 0 0 BR) = fromBlocks BR 0 0 BL := by
  ext (a | a) (b | b) <;> simp [swap2, swapK]

lemma swapM_bd (BL BR : Matrix K K ℝ) :
    swapM (bd (ι := ι) (κ := κ) BL BR) = bd (ι := κ) (κ := ι) BR BL := by
  ext ⟨i | j, a⟩ ⟨i' | j', b⟩ <;> simp [swapM, swapIx, bd]

lemma swapM_Hm (AL AR : Matrix K K ℝ) (X : Matrix ι κ ℝ) :
    swapM (Hm AL AR X) = Hm AR AL Xᵀ := by
  ext ⟨i | j, a⟩ ⟨i' | j', b⟩ <;> simp [swapM, swapIx, Hm, bd, Xh]

lemma chiL_swapM (M : Matrix ((ι ⊕ κ) × K) ((ι ⊕ κ) × K) ℝ) : χL (swapM M) = χR M := by
  ext a b; simp [χL, χR, swapM, swapIx]

lemma chiR_swapM (M : Matrix ((ι ⊕ κ) × K) ((ι ⊕ κ) × K) ℝ) : χR (swapM M) = χL M := by
  ext a b; simp [χL, χR, swapM, swapIx]

section InvLow

variable {AL AR AR' : Matrix K K ℝ} {X : Matrix ι κ ℝ} {s : ℝ} {Hi : ℝ → Matrix (K ⊕ K) (K ⊕ K) ℝ}
  {G : Matrix ((ι ⊕ κ) × K) ((ι ⊕ κ) × K) ℝ}
  (ε : κ ≃ ι ⊕ ρ) (hHi : ∀ σ, Hs AL AR σ * Hi σ = 1) (hA : AR * AR' = 1) (hG : G * Hm AL AR (s • X) = 1)

include ε hHi hA hG

private lemma hHi_swap (σ : ℝ) : Hs AR AL σ * swap2 (Hi σ) = 1 := by
  rw [← swap2_Hs AL AR σ, ← swap2_mul, hHi σ, swap2_one]

private lemma hG_swap : swapM G * Hm AR AL (s • Xᵀ) = 1 := by
  have ht : (s • X)ᵀ = s • Xᵀ := by ext j i; simp
  rw [← ht, ← swapM_Hm, ← swapM_mul, hG, swapM_one]

/-- **`prop:svd` for `|ι| ≤ |κ|`**: `χ_L(H⁻¹)` is a linear statistic of the `|ι|` eigenvalues of `X Xᵀ`. -/
theorem chiL_inv_low (a b : K) :
    χL G a b = (Fintype.card ι : ℝ)⁻¹ * ∑ i, Hi (s * √(eig Xᵀ i)) (Sum.inl a) (Sum.inl b) := by
  rw [← chiR_swapM G]
  have h := chiR_inv ε (hHi_swap ε hHi hA hG) hA (hG_swap ε hHi hA hG) a b
  simpa [swap2, swapK] using h

/-- **`prop:svd` for `|ι| ≤ |κ|`**: `χ_R(H⁻¹)` is a linear statistic of `eig Xᵀ` plus the `|ρ| = p − n`
zero-mode term `(|ρ|/|κ|) A_R⁻¹`. -/
theorem chiR_inv_low (a b : K) :
    χR G a b = (Fintype.card κ : ℝ)⁻¹ *
      (∑ i, Hi (s * √(eig Xᵀ i)) (Sum.inr a) (Sum.inr b) + (Fintype.card ρ : ℝ) * AR' a b) := by
  rw [← chiL_swapM G]
  have h := chiL_inv ε (hHi_swap ε hHi hA hG) hA (hG_swap ε hHi hA hG) a b
  simpa [swap2, swapK] using h

/-- **`prop:svd` for `|ι| ≤ |κ|`**: `χ_L(H⁻¹ 𝔅 H⁻¹)`. -/
theorem chiL_gram_low (BL BR : Matrix K K ℝ) (a b : K) :
    χL (G * bd (ι := ι) (κ := κ) BL BR * G) a b = (Fintype.card ι : ℝ)⁻¹ *
      ∑ i, (Hi (s * √(eig Xᵀ i)) * fromBlocks BL 0 0 BR * Hi (s * √(eig Xᵀ i))) (Sum.inl a) (Sum.inl b) := by
  rw [← chiR_swapM, swapM_mul, swapM_mul, swapM_bd]
  have h := chiR_gram ε (hHi_swap ε hHi hA hG) hA (hG_swap ε hHi hA hG) BR BL a b
  refine h.trans ?_
  congr 1; refine Finset.sum_congr rfl fun i _ => ?_
  rw [← swap2_fromBlocks BL BR, ← swap2_mul, ← swap2_mul]
  rfl

/-- **`prop:svd` for `|ι| ≤ |κ|`**: `χ_R(H⁻¹ 𝔅 H⁻¹)`. -/
theorem chiR_gram_low (BL BR : Matrix K K ℝ) (a b : K) :
    χR (G * bd (ι := ι) (κ := κ) BL BR * G) a b = (Fintype.card κ : ℝ)⁻¹ *
      (∑ i, (Hi (s * √(eig Xᵀ i)) * fromBlocks BL 0 0 BR * Hi (s * √(eig Xᵀ i))) (Sum.inr a) (Sum.inr b) +
        (Fintype.card ρ : ℝ) * (AR' * BR * AR') a b) := by
  rw [← chiL_swapM, swapM_mul, swapM_mul, swapM_bd]
  have h := chiL_gram ε (hHi_swap ε hHi hA hG) hA (hG_swap ε hHi hA hG) BR BL a b
  refine h.trans ?_
  congr 1; congr 1; refine Finset.sum_congr rfl fun i _ => ?_
  rw [← swap2_fromBlocks BL BR, ← swap2_mul, ← swap2_mul]
  rfl

end InvLow

end SwapSVD

/-! ### Stieltjes identity relating `esd X` and `esd Xᵀ` for `|ι| ≤ |κ|` -/

section StieltjesLow

variable {ι κ ρ : Type*} [Fintype ι] [Fintype κ] [Fintype ρ]
  [DecidableEq ι] [DecidableEq κ] [DecidableEq ρ] [Nonempty ι] [Nonempty κ]

private lemma posDef_XtX_add_smul {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (X : Matrix ι κ ℝ) {x : ℝ} (hx : 0 < x) :
    (Xᵀ * X + x • (1 : Matrix κ κ ℝ)).PosDef := by
  have h1 : (Xᵀ * X).PosSemidef := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using Matrix.posSemidef_conjTranspose_mul_self X
  have h2 : (x • (1 : Matrix κ κ ℝ)).PosDef := Matrix.PosDef.one.smul hx
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨h1.isHermitian.add h2.isHermitian, fun v hv => ?_⟩
  have ha : 0 ≤ star v ⬝ᵥ ((Xᵀ * X) *ᵥ v) := (Matrix.posSemidef_iff_dotProduct_mulVec.1 h1).2 v
  have hb : 0 < star v ⬝ᵥ ((x • (1 : Matrix κ κ ℝ)) *ᵥ v) :=
    (Matrix.posDef_iff_dotProduct_mulVec.1 h2).2 hv
  simp only [Matrix.add_mulVec, dotProduct_add]
  exact add_pos_of_nonneg_of_pos ha hb

/-- `S (esd X) x = |κ|⁻¹ * tr((Xᵀ X + x I)⁻¹)` for any `X : Matrix ι κ ℝ` and `x > 0`. -/
theorem stieltjes_esd_eq_trace (X : Matrix ι κ ℝ) {x : ℝ} (hx : 0 < x) :
    S (esd X : Measure ℝ≥0) x = (Fintype.card κ : ℝ)⁻¹ * trace (Xᵀ * X + x • (1 : Matrix κ κ ℝ))⁻¹ := by
  set M : Matrix κ κ ℝ := Xᵀ * X + x • 1
  have hM_pd : M.PosDef := posDef_XtX_add_smul X hx
  have hM_inv : M⁻¹ * M = 1 := Matrix.nonsing_inv_mul M hM_pd.det_pos.ne'.isUnit
  set h := isHermitian_conjTranspose_mul_self X
  set U : Matrix κ κ ℝ := (h.eigenvectorUnitary : Matrix κ κ ℝ)
  have hU_mul : U * Uᵀ = 1 := by
    have := Matrix.mem_unitaryGroup_iff.1 h.eigenvectorUnitary.2
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using this
  have hU_tmul : Uᵀ * U = 1 := by
    have := Matrix.mem_unitaryGroup_iff'.1 h.eigenvectorUnitary.2
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using this
  have hdiag : Xᵀ * X = U * diagonal (eig X) * Uᵀ := by
    have hspec : Uᵀ * (Xᵀ * X * U) = diagonal (eig X) := by
      ext i j
      have hv := h.mulVec_eigenvectorBasis j
      have hcol : ∀ k, (Xᵀ * X * U) k j = eig X j * U k j := fun k => by
        have := congrFun hv k
        simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply, U,
          Matrix.IsHermitian.eigenvectorUnitary_apply, eig] using this
      simp only [Matrix.mul_apply, transpose_apply, diagonal_apply]
      calc ∑ k, U k i * (Xᵀ * X * U) k j
          = ∑ k, U k i * (eig X j * U k j) := by simp_rw [hcol]
        _ = eig X j * ∑ k, U k i * U k j := by rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
        _ = eig X j * (Uᵀ * U) i j := rfl
        _ = _ := by rw [hU_tmul, Matrix.one_apply]; split_ifs with hij <;> simp [hij]
    calc Xᵀ * X = (U * Uᵀ) * (Xᵀ * X) * (U * Uᵀ) := by rw [hU_mul, Matrix.one_mul, Matrix.mul_one]
      _ = U * (Uᵀ * (Xᵀ * X * U)) * Uᵀ := by simp only [Matrix.mul_assoc]
      _ = U * diagonal (eig X) * Uᵀ := by rw [hspec]
  have hM_diag : M = U * diagonal (fun j => eig X j + x) * Uᵀ := by
    simp only [M, hdiag]
    have h1 : x • (1 : Matrix κ κ ℝ) = U * diagonal (fun _ => x) * Uᵀ := by
      rw [show diagonal (fun _ : κ => x) = x • (1 : Matrix κ κ ℝ) by
        ext i j; simp [diagonal_apply, Matrix.one_apply],
        Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hU_mul]
    rw [h1, ← Matrix.add_mul, ← Matrix.mul_add, ← diagonal_add]
  have hMinv_eq : M⁻¹ = U * diagonal (fun j => (eig X j + x)⁻¹) * Uᵀ := by
    have hprod : M * (U * diagonal (fun j => (eig X j + x)⁻¹) * Uᵀ) = 1 := by
      rw [hM_diag]
      calc U * diagonal (fun j => eig X j + x) * Uᵀ * (U * diagonal (fun j => (eig X j + x)⁻¹) * Uᵀ)
          = U * diagonal (fun j => eig X j + x) * (Uᵀ * U) * diagonal (fun j => (eig X j + x)⁻¹) * Uᵀ := by
            simp only [Matrix.mul_assoc]
        _ = U * (diagonal (fun j => eig X j + x) * diagonal (fun j => (eig X j + x)⁻¹)) * Uᵀ := by
            rw [hU_tmul, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = U * 1 * Uᵀ := by
            congr 2; ext i j
            simp only [diagonal_mul_diagonal, Matrix.one_apply, diagonal_apply]
            split_ifs with hij
            · subst hij; exact mul_inv_cancel₀ (add_pos_of_nonneg_of_pos (eig_nonneg X i) hx).ne'
            · rfl
        _ = 1 := by rw [Matrix.mul_one, hU_mul]
    calc M⁻¹ = M⁻¹ * 1 := (Matrix.mul_one _).symm
      _ = M⁻¹ * (M * (U * diagonal (fun j => (eig X j + x)⁻¹) * Uᵀ)) := by rw [hprod]
      _ = (M⁻¹ * M) * (U * diagonal (fun j => (eig X j + x)⁻¹) * Uᵀ) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hM_inv, Matrix.one_mul]
  have htr : trace M⁻¹ = ∑ j, (eig X j + x)⁻¹ := by
    calc trace M⁻¹ = trace (U * diagonal (fun j => (eig X j + x)⁻¹) * Uᵀ) := by rw [hMinv_eq]
      _ = trace (Uᵀ * (U * diagonal (fun j => (eig X j + x)⁻¹))) := Matrix.trace_mul_comm _ _
      _ = trace (diagonal (fun j => (eig X j + x)⁻¹)) := by rw [← Matrix.mul_assoc, hU_tmul, Matrix.one_mul]
      _ = ∑ j, (eig X j + x)⁻¹ := by simp [trace]
  rw [S, integral_esd, htr]
  congr 1; refine Finset.sum_congr rfl fun j _ => ?_
  simp [res, Real.coe_toNNReal _ (eig_nonneg X j)]

/-- Scaling of the Stieltjes transform: `α * S (esd (√α • Y)) x = S (esd Y) (x / α)` for `α, x > 0`. -/
lemma stieltjes_esd_smul (Y : Matrix κ ι ℝ) {α x : ℝ} (hα : 0 < α) (hx : 0 < x) :
    α * S (esd (Real.sqrt α • Y) : Measure ℝ≥0) x = S (esd Y : Measure ℝ≥0) (x / α) := by
  rw [stieltjes_esd_eq_trace (Real.sqrt α • Y) hx, stieltjes_esd_eq_trace Y (div_pos hx hα)]
  have hmat : (Real.sqrt α • Y)ᵀ * (Real.sqrt α • Y) + x • (1 : Matrix ι ι ℝ) =
      α • (Yᵀ * Y + (x / α) • 1) := by
    ext a b
    simp only [Matrix.add_apply, Matrix.mul_apply, transpose_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.one_apply, mul_add, Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun k _ => ?_
      have hsq : Real.sqrt α * Real.sqrt α = α := Real.mul_self_sqrt hα.le
      calc Real.sqrt α * Y k a * (Real.sqrt α * Y k b)
          = (Real.sqrt α * Real.sqrt α) * (Y k a * Y k b) := by ring
        _ = α * (Y k a * Y k b) := by rw [hsq]
    · split_ifs <;> field_simp [hα.ne']
  set A : Matrix ι ι ℝ := Yᵀ * Y + (x / α) • 1
  have hA_pd : A.PosDef := posDef_XtX_add_smul Y (div_pos hx hα)
  have hA_inv : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A hA_pd.det_pos.ne'.isUnit
  have hinv_smul : (α • A)⁻¹ = α⁻¹ • A⁻¹ := by
    have hprod : (α • A) * (α⁻¹ • A⁻¹) = 1 := by
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hα.ne', one_smul, hA_inv]
    have hunit : IsUnit (α • A).det := (hA_pd.smul hα).det_pos.ne'.isUnit
    calc (α • A)⁻¹ = (α • A)⁻¹ * ((α • A) * (α⁻¹ • A⁻¹)) := by rw [hprod, Matrix.mul_one]
      _ = ((α • A)⁻¹ * (α • A)) * (α⁻¹ • A⁻¹) := by simp only [Matrix.mul_assoc]
      _ = α⁻¹ • A⁻¹ := by rw [Matrix.nonsing_inv_mul _ hunit, Matrix.one_mul]
  rw [hmat, hinv_smul, trace_smul, smul_eq_mul]
  field_simp [hα.ne']

/-- Explicit `2×2` block inverse of `[[1, σ], [σ, -x]]` for `x > 0`. -/
private noncomputable def scalarHi (x σ : ℝ) : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ :=
  (x + σ ^ 2)⁻¹ • fromBlocks (Matrix.of fun _ _ => x) (Matrix.of fun _ _ => σ)
    (Matrix.of fun _ _ => σ) (Matrix.of fun _ _ => -1)

private lemma scalarHi_spec {x : ℝ} (hx : 0 < x) (σ : ℝ) :
    Hs (1 : Matrix (Fin 1) (Fin 1) ℝ) ((-x) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) σ * scalarHi x σ = 1 := by
  have hpos : x + σ ^ 2 ≠ 0 := (by positivity : 0 < x + σ ^ 2).ne'
  ext (a | a) (b | b) <;> fin_cases a <;> fin_cases b <;>
    simp [Hs, scalarHi, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply] <;>
    field_simp [hpos] <;> ring

private lemma scalarAR_inv {x : ℝ} (hx : 0 < x) :
    ((-x) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) * ((-x⁻¹) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) = 1 := by
  ext a b; fin_cases a; fin_cases b; simp [hx.ne']

/-- For any `X : Matrix ι κ ℝ` with `ε : κ ≃ ι ⊕ ρ` and `x > 0`, the Stieltjes transform of `esd X`
satisfies `S (esd X) x = (|ι| / |κ|) * S (esd Xᵀ) x + (1 - |ι| / |κ|) * x⁻¹`. -/
theorem stieltjes_esd_low (ε : κ ≃ ι ⊕ ρ) (X : Matrix ι κ ℝ) {x : ℝ} (hx : 0 < x) :
    S (esd X : Measure ℝ≥0) x =
      ((Fintype.card ι : ℝ) / Fintype.card κ) * S (esd Xᵀ : Measure ℝ≥0) x +
        (1 - (Fintype.card ι : ℝ) / Fintype.card κ) * x⁻¹ := by
  set AL : Matrix (Fin 1) (Fin 1) ℝ := 1
  set AR : Matrix (Fin 1) (Fin 1) ℝ := (-x) • 1
  set AR' : Matrix (Fin 1) (Fin 1) ℝ := (-x⁻¹) • 1
  set M : Matrix κ κ ℝ := Xᵀ * X + x • 1
  have hM_pd : M.PosDef := posDef_XtX_add_smul X hx
  have hM_inv : M⁻¹ * M = 1 := Matrix.nonsing_inv_mul M hM_pd.det_pos.ne'.isUnit
  set G0 : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ :=
    fromBlocks (1 - X * M⁻¹ * Xᵀ) (X * M⁻¹) (M⁻¹ * Xᵀ) (-M⁻¹)
  set G : Matrix ((ι ⊕ κ) × Fin 1) ((ι ⊕ κ) × Fin 1) ℝ := G0 ⊗ₖ 1
  have hH_eq : Hm AL AR ((1 : ℝ) • X) = fromBlocks 1 X Xᵀ ((-x) • 1) ⊗ₖ (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    ext ⟨i | j, a⟩ ⟨i' | j', b⟩ <;> fin_cases a <;> fin_cases b <;>
      simp [Hm, bd, Xh, AL, AR, Matrix.one_apply] <;> split_ifs <;> simp
  have hG0H : G0 * fromBlocks 1 X Xᵀ ((-x) • 1) = 1 := by
    rw [Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one]
    congr 1
    · simp [Matrix.sub_mul]
    · calc (1 - X * M⁻¹ * Xᵀ) * X + X * M⁻¹ * ((-x) • (1 : Matrix κ κ ℝ))
          = X - X * M⁻¹ * (Xᵀ * X) - X * M⁻¹ * (x • (1 : Matrix κ κ ℝ)) := by
            rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one, neg_smul,
              ← sub_eq_add_neg, Matrix.mul_smul, Matrix.mul_one, Matrix.mul_assoc, Matrix.mul_assoc]
        _ = X - X * M⁻¹ * (Xᵀ * X + x • (1 : Matrix κ κ ℝ)) := by rw [sub_sub, ← Matrix.mul_add]
        _ = X - X * (M⁻¹ * M) := by simp only [M, Matrix.mul_assoc]
        _ = 0 := by rw [hM_inv, Matrix.mul_one, sub_self]
    · simp [Matrix.neg_mul]
    · calc M⁻¹ * Xᵀ * X + -M⁻¹ * ((-x) • 1)
          = M⁻¹ * (Xᵀ * X + x • 1) := by
            rw [Matrix.mul_add, Matrix.neg_mul, Matrix.mul_smul, Matrix.mul_one,
              Matrix.mul_assoc, neg_smul, neg_neg, Matrix.mul_smul, Matrix.mul_one]
        _ = 1 := hM_inv
  have hG : G * Hm AL AR ((1 : ℝ) • X) = 1 := by
    rw [hH_eq, ← mul_kronecker_mul, hG0H, Matrix.mul_one, one_kronecker_one]
  have hchiR_1 : χR G 0 0 = -S (esd X : Measure ℝ≥0) x := by
    rw [stieltjes_esd_eq_trace X hx]
    simp only [χR, G, G0, kroneckerMap_apply, fromBlocks_apply₂₂, Matrix.neg_apply, Matrix.one_apply_eq,
      mul_one, Finset.sum_neg_distrib, mul_neg, trace, diag_apply, M]
  have hchiR_2 := chiR_inv_low ε (scalarHi_spec hx) (scalarAR_inv hx) hG 0 0
  have hcard : (Fintype.card κ : ℝ) = Fintype.card ι + Fintype.card ρ := by
    rw [Fintype.card_congr ε, Fintype.card_sum, Nat.cast_add]
  have hp_pos : (0 : ℝ) < Fintype.card κ := Nat.cast_pos.2 Fintype.card_pos
  have hn_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 Fintype.card_pos
  have hS_t : S (esd Xᵀ : Measure ℝ≥0) x = (Fintype.card ι : ℝ)⁻¹ * ∑ i, (eig Xᵀ i + x)⁻¹ := by
    rw [S, integral_esd]
    congr 1; refine Finset.sum_congr rfl fun i _ => ?_
    simp [res, Real.coe_toNNReal _ (eig_nonneg Xᵀ i)]
  rw [hchiR_1] at hchiR_2
  have hsc : ∀ i : ι, scalarHi x (1 * Real.sqrt (eig Xᵀ i)) (Sum.inr 0) (Sum.inr 0) =
      -(eig Xᵀ i + x)⁻¹ := fun i => by
    simp only [scalarHi, Matrix.smul_apply, fromBlocks_apply₂₂, of_apply, smul_eq_mul,
      one_mul, Real.sq_sqrt (eig_nonneg Xᵀ i), mul_neg, mul_one, add_comm x]
  simp only [hsc, AR', Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
    Finset.sum_neg_distrib] at hchiR_2
  have hsum_eq : ∑ i : ι, (eig Xᵀ i + x)⁻¹ = (Fintype.card ι : ℝ) * S (esd Xᵀ : Measure ℝ≥0) x := by
    rw [hS_t, ← mul_assoc, mul_inv_cancel₀ hn_pos.ne', one_mul]
  rw [hsum_eq] at hchiR_2
  have hρ : (Fintype.card ρ : ℝ) = Fintype.card κ - Fintype.card ι := by linarith
  rw [hρ] at hchiR_2
  have hneg : S (esd X : Measure ℝ≥0) x =
      (Fintype.card κ : ℝ)⁻¹ * ((Fintype.card ι : ℝ) * S (esd Xᵀ : Measure ℝ≥0) x +
        ((Fintype.card κ : ℝ) - Fintype.card ι) * x⁻¹) := by linarith
  rw [hneg]
  field_simp [hp_pos.ne']

end StieltjesLow

/-! ### `prop:mp` for `0 < α < 1` -/

section MainLow

variable {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {N M : ℕ → ℕ}
  (hN : ∀ n, 0 < N n) (hNM : ∀ n, (N n : ℝ) = α * M n) (hlim : Tendsto M atTop atTop)

include hα0 hα1 hN hNM hlim

omit hα1 hlim in
private lemma M_pos_low (n : ℕ) : 0 < M n := by
  by_contra h
  have h0 : M n = 0 := Nat.eq_zero_of_not_pos h
  have := hNM n
  rw [h0, Nat.cast_zero, mul_zero] at this
  exact (Nat.cast_pos.2 (hN n)).ne' this

private lemma stieltjes_prob_low {x : ℝ} (hx : 0 < x) {τ : ℝ} (hτ : 0 < τ) :
    Tendsto (fun n => haveI : Nonempty (Fin (M n)) := ⟨⟨0, M_pos_low hα0 hN hNM n⟩⟩
      Pg (Fin (N n)) (Fin (M n))
        {G | τ ≤ |S (esd (Xc G) : Measure ℝ≥0) x - S (mpMeasure α) x|}) atTop (𝓝 0) := by
  have hαi1 : 1 ≤ α⁻¹ := one_le_inv₀ hα0 |>.2 hα1.le
  have hMN : ∀ n, (M n : ℝ) = α⁻¹ * N n := fun n => by
    rw [hNM n]; field_simp [hα0.ne']
  have hM_pos : ∀ n, 0 < M n := M_pos_low hα0 hN hNM
  have hlimN : Tendsto N atTop atTop := by
    rw [tendsto_atTop_atTop] at hlim ⊢
    intro b
    obtain ⟨n₀, hn₀⟩ := hlim ⌈(b : ℝ) / α⌉₊
    refine ⟨n₀, fun n hn => ?_⟩
    have h1 : (b : ℝ) / α ≤ M n := (Nat.le_ceil _).trans (Nat.cast_le.2 (hn₀ n hn))
    have h2 : (b : ℝ) ≤ N n := by
      rw [hNM n]
      exact (div_le_iff₀ hα0).1 h1 |>.trans_eq (mul_comm _ _)
    exact Nat.cast_le.1 h2
  haveI : IsProbabilityMeasure (mpMeasure α⁻¹) := mpMeasure_isProbability (inv_pos.2 hα0)
  haveI : IsProbabilityMeasure (mpMeasure α) := mpMeasure_isProbability hα0
  set μi : ProbabilityMeasure ℝ≥0 := ⟨mpMeasure α⁻¹, mpMeasure_isProbability (inv_pos.2 hα0)⟩
  have hμi : IsMP α⁻¹ (μi : Measure ℝ≥0) := isMP_mpMeasure (inv_pos.2 hα0)
  have hxα : 0 < x / α := div_pos hx hα0
  have hmp_t := marchenko_pastur hαi1 hM_pos hMN hlim hμi (resB (x / α) hxα) hτ
  have hS_rel : S (mpMeasure α) x = S (mpMeasure α⁻¹) (x / α) + (1 - α) * x⁻¹ := by
    set m1 := S (mpMeasure α⁻¹) (x / α)
    set m := m1 + (1 - α) * x⁻¹
    have hm1_nn : 0 ≤ m1 := S_nonneg _ hxα
    have hm1_eq : m1 = (x / α + α⁻¹ / (1 + m1))⁻¹ := isMP_mpMeasure (inv_pos.2 hα0) (x / α) hxα
    have hm1_pos : 0 < m1 := by
      rw [hm1_eq]
      exact inv_pos.2 (add_pos (div_pos hx hα0) (div_pos (inv_pos.2 hα0) (by linarith)))
    have hm_nn : 0 ≤ m := add_nonneg hm1_nn (mul_nonneg (by linarith) (inv_nonneg.2 hx.le))
    have h1m1 : 0 < 1 + m1 := by linarith
    have h1m : 0 < 1 + m := by linarith
    have hq1 : (x / α) * m1 * (1 + m1) + α⁻¹ * m1 = 1 + m1 := by
      have hden : 0 < x / α + α⁻¹ / (1 + m1) := by positivity
      have hmul : m1 * (x / α + α⁻¹ / (1 + m1)) = 1 := by
        nth_rewrite 1 [hm1_eq]; exact inv_mul_cancel₀ hden.ne'
      field_simp [hα0.ne', h1m1.ne'] at hmul ⊢
      linarith
    have hm_eq : m = (x + α / (1 + m))⁻¹ := by
      have hden : 0 < x + α / (1 + m) := by positivity
      rw [eq_comm, inv_eq_iff_eq_inv]
      have hm_pos : 0 < m := lt_of_lt_of_le hm1_pos (le_add_of_nonneg_right (by positivity))
      field_simp [hm_pos.ne', h1m.ne']
      simp only [m]
      field_simp [hx.ne', hα0.ne'] at hq1 ⊢
      nlinarith
    exact mp_root_unique hα0 hx (S_nonneg _ hx) hm_nn (isMP_mpMeasure hα0 x hx) hm_eq
  refine Tendsto.congr (fun n => ?_) hmp_t
  haveI : Nonempty (Fin (M n)) := ⟨⟨0, hM_pos n⟩⟩
  haveI : Nonempty (Fin (N n)) := ⟨⟨0, hN n⟩⟩
  let eG : (Fin (N n) × Fin (M n)) ≃ (Fin (M n) × Fin (N n)) := Equiv.prodComm _ _
  have hmp_eG : MeasurePreserving (fun (G : Fin (N n) × Fin (M n) → ℝ) => G ∘ eG.symm)
      (Pg (Fin (N n)) (Fin (M n))) (Pg (Fin (M n)) (Fin (N n))) :=
    MeasureTheory.measurePreserving_piCongrLeft (fun _ => gaussianReal 0 1) eG
  have hNleM : N n ≤ M n := by
    have : (N n : ℝ) ≤ M n := by rw [hNM n]; nlinarith [Nat.cast_nonneg (α := ℝ) (M n)]
    exact Nat.cast_le.1 this
  let ρn := Fin (M n - N n)
  let εn : Fin (M n) ≃ Fin (N n) ⊕ ρn :=
    (finCongr (Nat.add_sub_of_le hNleM).symm).trans finSumFinEquiv.symm
  have hS_eq : ∀ G : Fin (N n) × Fin (M n) → ℝ,
      S (esd (Xc G) : Measure ℝ≥0) x - S (mpMeasure α) x =
        S (esd (Xc (G ∘ eG.symm)) : Measure ℝ≥0) (x / α) - S (mpMeasure α⁻¹) (x / α) := fun G => by
    have hlow := stieltjes_esd_low εn (Xc G) hx
    have hratio : (Fintype.card (Fin (N n)) : ℝ) / Fintype.card (Fin (M n)) = α := by
      simp only [Fintype.card_fin, hNM n]
      have hMp : (M n : ℝ) ≠ 0 := (Nat.cast_pos.2 (hM_pos n)).ne'
      field_simp [hMp]
    rw [hratio] at hlow
    have hXc_rel : (Xc G)ᵀ = Real.sqrt α • Xc (G ∘ eG.symm) := by
      ext j i
      simp only [transpose_apply, Xc, Matrix.smul_apply, smul_eq_mul, Function.comp_apply, eG,
        Equiv.prodComm_symm, Equiv.prodComm_apply, Prod.swap_prod_mk, Fintype.card_fin]
      rw [hNM n, Real.sqrt_mul hα0.le]
      field_simp [(Real.sqrt_pos.2 hα0).ne', (Real.sqrt_pos.2 (Nat.cast_pos.2 (hM_pos n))).ne']
    have hS_scale := stieltjes_esd_smul (Xc (G ∘ eG.symm)) hα0 hx
    rw [hlow, hXc_rel, hS_scale, hS_rel]; ring
  -- Push forward by `hmp_eG`
  have hpre : {G : Fin (N n) × Fin (M n) → ℝ |
        τ ≤ |S (esd (Xc G) : Measure ℝ≥0) x - S (mpMeasure α) x|} =
      (fun G : Fin (N n) × Fin (M n) → ℝ => G ∘ eG.symm) ⁻¹'
        {H : Fin (M n) × Fin (N n) → ℝ |
          τ ≤ |∫ l, resB (x / α) hxα l ∂(esd (Xc H) : Measure ℝ≥0) - ∫ l, resB (x / α) hxα l ∂(μi : Measure ℝ≥0)|} := by
    ext G
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, resB_apply, μi, ProbabilityMeasure.coe_mk]
    rw [← S, ← S, hS_eq G]
  have hmeas_set : MeasurableSet {H : Fin (M n) × Fin (N n) → ℝ |
      τ ≤ |∫ l, resB (x / α) hxα l ∂(esd (Xc H) : Measure ℝ≥0) - ∫ l, resB (x / α) hxα l ∂(μi : Measure ℝ≥0)|} := by
    have hcont : Continuous fun H : Fin (M n) × Fin (N n) → ℝ =>
        S (esd (Xc H) : Measure ℝ≥0) (x / α) := by
      have heq : (fun H : Fin (M n) × Fin (N n) → ℝ => S (esd (Xc H) : Measure ℝ≥0) (x / α)) =
          fun H => (Fintype.card (Fin (N n)) : ℝ)⁻¹ *
            trace ((Xc H)ᵀ * (Xc H) + (x / α) • (1 : Matrix (Fin (N n)) (Fin (N n)) ℝ))⁻¹ :=
        funext fun H => stieltjes_esd_eq_trace (Xc H) hxα
      rw [heq]
      have hXc_cont : Continuous (fun H : Fin (M n) × Fin (N n) → ℝ => Xc H) :=
        continuous_pi fun i => continuous_pi fun j =>
          continuous_const.mul (continuous_apply (i, j))
      have hM_cont : Continuous (fun H : Fin (M n) × Fin (N n) → ℝ =>
          (Xc H)ᵀ * (Xc H) + (x / α) • (1 : Matrix (Fin (N n)) (Fin (N n)) ℝ)) :=
        (hXc_cont.matrix_transpose.matrix_mul hXc_cont).add continuous_const
      have hinv_cont : Continuous (fun H : Fin (M n) × Fin (N n) → ℝ =>
          ((Xc H)ᵀ * (Xc H) + (x / α) • (1 : Matrix (Fin (N n)) (Fin (N n)) ℝ))⁻¹) :=
        continuous_iff_continuousAt.2 fun H => by
          have hpd : ((Xc H)ᵀ * (Xc H) + (x / α) • (1 : Matrix (Fin (N n)) (Fin (N n)) ℝ)).PosDef :=
            posDef_XtX_add_smul _ hxα
          have heq_inv : (fun H : Fin (M n) × Fin (N n) → ℝ =>
              ((Xc H)ᵀ * (Xc H) + (x / α) • (1 : Matrix (Fin (N n)) (Fin (N n)) ℝ))⁻¹) =
              fun H => ((Xc H)ᵀ * (Xc H) + (x / α) • (1 : Matrix (Fin (N n)) (Fin (N n)) ℝ)).det⁻¹ •
                ((Xc H)ᵀ * (Xc H) + (x / α) • (1 : Matrix (Fin (N n)) (Fin (N n)) ℝ)).adjugate := by
            ext H i j; rw [Matrix.inv_def, Ring.inverse_eq_inv']
          rw [heq_inv]
          exact (hM_cont.matrix_det.continuousAt.inv₀ hpd.det_pos.ne').smul
            hM_cont.matrix_adjugate.continuousAt
      have htr_cont : Continuous (fun H : Fin (M n) × Fin (N n) → ℝ =>
          trace ((Xc H)ᵀ * (Xc H) + (x / α) • (1 : Matrix (Fin (N n)) (Fin (N n)) ℝ))⁻¹) := by
        change Continuous (fun H : Fin (M n) × Fin (N n) → ℝ => ∑ i : Fin (N n),
          ((Xc H)ᵀ * (Xc H) + (x / α) • (1 : Matrix (Fin (N n)) (Fin (N n)) ℝ))⁻¹ i i)
        refine Finset.induction_on (Finset.univ : Finset (Fin (N n))) ?_ ?_
        · simp only [Finset.sum_empty]; exact continuous_const
        · intro a s ha ih
          simp only [Finset.sum_insert ha]
          exact ((continuous_apply a).comp ((continuous_apply a).comp hinv_cont)).add ih
      exact continuous_const.mul htr_cont
    have hcont' : Continuous fun H : Fin (M n) × Fin (N n) → ℝ =>
        ∫ l, resB (x / α) hxα l ∂(esd (Xc H) : Measure ℝ≥0) := hcont
    exact measurableSet_le measurable_const ((hcont'.sub continuous_const).abs).measurable
  rw [hpre, hmp_eG.measure_preimage hmeas_set.nullMeasurableSet]

/-- **`prop:mp` for `0 < α < 1`**: for `X = G / √p` with `n = α p → ∞`, `∫ f d(esd X) → ∫ f d(mpMeasure α)`
in probability for every bounded continuous `f : ℝ≥0 →ᵇ ℝ`. -/
theorem marchenko_pastur_lt_one (f : ℝ≥0 →ᵇ ℝ) {τ : ℝ} (hτ : 0 < τ) :
    Tendsto (fun n => haveI : Nonempty (Fin (M n)) := ⟨⟨0, M_pos_low hα0 hN hNM n⟩⟩
      Pg (Fin (N n)) (Fin (M n))
        {G | τ ≤ |∫ l, f l ∂(esd (Xc G) : Measure ℝ≥0) - ∫ l, f l ∂(mpMeasure α)|}) atTop (𝓝 0) := by
  set μ : ProbabilityMeasure ℝ≥0 := ⟨mpMeasure α, mpMeasure_isProbability hα0⟩
  rw [ENNReal.tendsto_nhds_zero]
  intro δ hδ
  by_cases hδt : δ = ⊤
  · exact Eventually.of_forall fun n => hδt ▸ le_top
  have hd : 0 < δ.toReal := ENNReal.toReal_pos hδ.ne' hδt
  set C : ℝ≥0 := Real.toNNReal (2 * α / δ.toReal)
  have hCr : 0 < 2 * α / δ.toReal := by positivity
  have hC : 0 < C := Real.toNNReal_pos.2 hCr
  obtain ⟨F, hF⟩ := stieltjes_close C (μ := μ) f hτ
  have hM_pos : ∀ n, 0 < M n := M_pos_low hα0 hN hNM
  have hbad : ∀ᶠ n in atTop, haveI : Nonempty (Fin (M n)) := ⟨⟨0, hM_pos n⟩⟩
      Pg (Fin (N n)) (Fin (M n))
        {G | ¬ (esd (Xc G) ∈ mom C ∧ ∀ i ∈ F, esd (Xc G) ∈ cond (S (mpMeasure α)) i)} ≤
      ENNReal.ofReal α / C + δ / 2 := by
    have hall : ∀ᶠ n in atTop, haveI : Nonempty (Fin (M n)) := ⟨⟨0, hM_pos n⟩⟩
        ∑ i ∈ F, Pg (Fin (N n)) (Fin (M n))
          {G | (i.2 : ℝ) ≤ |S (esd (Xc G) : Measure ℝ≥0) i.1 - S (mpMeasure α) i.1|} ≤ δ / 2 := by
      have hsum0 : Tendsto (fun n => haveI : Nonempty (Fin (M n)) := ⟨⟨0, hM_pos n⟩⟩
          ∑ i ∈ F, Pg (Fin (N n)) (Fin (M n))
            {G | (i.2 : ℝ) ≤ |S (esd (Xc G) : Measure ℝ≥0) i.1 - S (mpMeasure α) i.1|}) atTop (𝓝 0) := by
        simpa using tendsto_finsetSum F fun i _ =>
          stieltjes_prob_low hα0 hα1 hN hNM hlim i.1.2 i.2.2
      exact (ENNReal.tendsto_nhds_zero.1 hsum0) (δ / 2) (ENNReal.half_pos hδ.ne')
    filter_upwards [hall] with n hn
    haveI : Nonempty (Fin (M n)) := ⟨⟨0, hM_pos n⟩⟩
    haveI : Nonempty (Fin (N n)) := ⟨⟨0, hN n⟩⟩
    have hmom : Pg (Fin (N n)) (Fin (M n)) {G | esd (Xc G) ∉ mom C} ≤ ENNReal.ofReal α / C := by
      have hm1 := moment_prob (ι := Fin (N n)) (κ := Fin (M n)) hC
      have hcard : (Fintype.card (Fin (N n)) : ℝ) / Fintype.card (Fin (M n)) = α := by
        simp only [Fintype.card_fin, hNM n]
        have hMp : (M n : ℝ) ≠ 0 := (Nat.cast_pos.2 (hM_pos n)).ne'
        field_simp [hMp]
      rwa [hcard] at hm1
    have hsub : {G : Fin (N n) × Fin (M n) → ℝ |
          ¬ (esd (Xc G) ∈ mom C ∧ ∀ i ∈ F, esd (Xc G) ∈ cond (S (mpMeasure α)) i)} ⊆
        {G | esd (Xc G) ∉ mom C} ∪
          ⋃ i ∈ F, {G | i.2 ≤ |S (esd (Xc G) : Measure ℝ≥0) i.1 - S (mpMeasure α) i.1|} := by
      intro G hG
      by_cases h : esd (Xc G) ∈ mom C
      · right
        have h2 : ¬ ∀ i ∈ F, esd (Xc G) ∈ cond (S (mpMeasure α)) i := fun h3 => hG ⟨h, h3⟩
        push Not at h2
        obtain ⟨i, hi, h4⟩ := h2
        refine Set.mem_iUnion₂.2 ⟨i, hi, ?_⟩
        have h5 : ¬ |S (esd (Xc G) : Measure ℝ≥0) i.1 - S (mpMeasure α) i.1| ≤ i.2 := h4
        exact (not_le.1 h5).le
      · exact Or.inl h
    exact (measure_mono hsub).trans ((measure_union_le _ _).trans
      (add_le_add hmom ((measure_biUnion_finset_le _ _).trans hn)))
  filter_upwards [hbad] with n hn
  haveI : Nonempty (Fin (M n)) := ⟨⟨0, hM_pos n⟩⟩
  refine (measure_mono fun G hG => ?_).trans (hn.trans (le_of_eq ?_))
  · intro hgood
    exact absurd (hF _ hgood.1 hgood.2) (not_lt.2 hG)
  · have e : ENNReal.ofReal α / C = δ / 2 := by
      have h3 : (C : ℝ≥0∞) = ENNReal.ofReal (2 * α / δ.toReal) := rfl
      rw [h3, ← ENNReal.ofReal_div_of_pos hCr]
      have h4 : α / (2 * α / δ.toReal) = δ.toReal / 2 := by field_simp
      rw [h4, ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_toReal hδt]
      simp
    rw [e, ENNReal.add_halves]

end MainLow

end FrozenCGMT.Ridge
