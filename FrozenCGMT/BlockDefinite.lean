/-
Paper I, `lem:B` (block-definite matrices), `lem:signs` (i) (inverse signs), and the
strong-monotonicity consequences used in `thm:blockdef`, `lem:regs` and `prop:fp-exist`.

Matrix part. A vector is split as `z = (a, b)` with `a` the min variables and `b` the max variables, and
  `H z = (P a + B b, Bᵀ a - N b)`,   i.e. `H = [[P, B], [Bᵀ, -N]]`.
If `P ⪰ μ` and `N ⪰ μ` as quadratic forms, then
  * `⟨(a, -b), H z⟩ = aᵀPa + bᵀNb ≥ μ ‖z‖²`                      (`block_pairing`, `block_pairing_ge`)
  * `μ² ‖z‖² ≤ ‖H z‖²`, i.e. `‖H z‖ ≥ μ ‖z‖`                      (`block_norm_ge`)
  * the min–min block of `H⁻¹` is positive definite and the max–max block negative definite
    (`inv_minBlock_pos`, `inv_maxBlock_neg`; stated without inverses, through the solution of `H z = (u,0)`
    resp. `H z = (0,v)`, which is what `uᵀ (H⁻¹)₁₁ u` means).
The cross block `B` is arbitrary and no symmetry of `P`, `N` is assumed.

Operator part (any real inner product space). For a `μ`-strongly monotone `F`:
  * `‖x - y‖ ≤ ‖F y‖ / μ` whenever `F x = 0`  (`strongMono_dist_le`); with `y = 0` this is
    `‖x⋆‖ ≤ ‖F 0‖ / μ` (`lem:B`), and with `y = x_{s'}` it is the continuity estimate of `lem:regs`;
  * zeros are unique (`strongMono_zero_unique`);
  * `⟨F ℓ, ℓ⟩ ≥ μ‖ℓ‖² - ‖F 0‖ ‖ℓ‖`   (`strongMono_inner_ge`, used in `prop:fp-exist`);
  * a differentiable `F` whose derivative satisfies `⟨z, DF(x) z⟩ ≥ μ ‖z‖²` everywhere is
    `μ`-strongly monotone (`strongMono_of_deriv`: "integrating along segments" in `lem:B`).
Existence of a zero (Browder–Minty) is not formalised here.
-/
import Mathlib

open Matrix

namespace FrozenCGMT

section Blocks

variable {m M : Type*} [Fintype m] [Fintype M]

/-- The quadratic-form lower bound `P ⪰ μ`. -/
def QuadGe (μ : ℝ) {ι : Type*} [Fintype ι] (P : Matrix ι ι ℝ) : Prop :=
  ∀ a : ι → ℝ, μ * (a ⬝ᵥ a) ≤ a ⬝ᵥ (P *ᵥ a)

lemma dotProduct_mulVec_transpose (B : Matrix m M ℝ) (a : m → ℝ) (b : M → ℝ) :
    b ⬝ᵥ (Bᵀ *ᵥ a) = a ⬝ᵥ (B *ᵥ b) := by
  rw [mulVec_transpose, dotProduct_comm, dotProduct_mulVec]

/-- `⟨(a,-b), H(a,b)⟩ = aᵀPa + bᵀNb`: the cross block cancels. -/
theorem block_pairing (P : Matrix m m ℝ) (B : Matrix m M ℝ) (N : Matrix M M ℝ)
    (a : m → ℝ) (b : M → ℝ) :
    a ⬝ᵥ (P *ᵥ a + B *ᵥ b) - b ⬝ᵥ (Bᵀ *ᵥ a - N *ᵥ b) = a ⬝ᵥ (P *ᵥ a) + b ⬝ᵥ (N *ᵥ b) := by
  rw [dotProduct_add, dotProduct_sub, dotProduct_mulVec_transpose]
  ring

theorem block_pairing_ge {μ : ℝ} {P : Matrix m m ℝ} {N : Matrix M M ℝ} (hP : QuadGe μ P)
    (hN : QuadGe μ N) (B : Matrix m M ℝ) (a : m → ℝ) (b : M → ℝ) :
    μ * (a ⬝ᵥ a + b ⬝ᵥ b) ≤ a ⬝ᵥ (P *ᵥ a + B *ᵥ b) - b ⬝ᵥ (Bᵀ *ᵥ a - N *ᵥ b) := by
  rw [block_pairing]
  have := hP a; have := hN b
  linarith

/-- Coordinatewise AM–GM: `x ⬝ y ≤ (μ/2) x⬝x + (1/(2μ)) y⬝y`. -/
lemma dotProduct_le_amgm {ι : Type*} [Fintype ι] {μ : ℝ} (hμ : 0 < μ) (x y : ι → ℝ) :
    x ⬝ᵥ y ≤ μ / 2 * (x ⬝ᵥ x) + 1 / (2 * μ) * (y ⬝ᵥ y) := by
  simp only [dotProduct, Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  have h : 0 ≤ (μ * x i - y i) ^ 2 / (2 * μ) := by positivity
  have h2 : (μ * x i - y i) ^ 2 / (2 * μ) = μ / 2 * (x i * x i) + 1 / (2 * μ) * (y i * y i) - x i * y i := by
    field_simp; ring
  linarith

/-- **`lem:B`**: `‖H z‖ ≥ μ ‖z‖`, in squared form `μ² ‖z‖² ≤ ‖H z‖²`. -/
theorem block_norm_ge {μ : ℝ} (hμ : 0 < μ) {P : Matrix m m ℝ} {N : Matrix M M ℝ}
    (hP : QuadGe μ P) (hN : QuadGe μ N) (B : Matrix m M ℝ) (a : m → ℝ) (b : M → ℝ) :
    μ ^ 2 * (a ⬝ᵥ a + b ⬝ᵥ b) ≤
      (P *ᵥ a + B *ᵥ b) ⬝ᵥ (P *ᵥ a + B *ᵥ b) + (Bᵀ *ᵥ a - N *ᵥ b) ⬝ᵥ (Bᵀ *ᵥ a - N *ᵥ b) := by
  set u := P *ᵥ a + B *ᵥ b
  set v := Bᵀ *ᵥ a - N *ᵥ b
  have h1 := block_pairing_ge hP hN B a b
  have h2 := dotProduct_le_amgm hμ a u
  have h3 := dotProduct_le_amgm hμ (-b) v
  rw [neg_dotProduct, neg_dotProduct, dotProduct_neg, neg_neg] at h3
  -- μ|z|² ≤ a⬝u - b⬝v ≤ (μ/2)|z|² + (1/(2μ))(|u|²+|v|²)
  have h4 : μ * (a ⬝ᵥ a + b ⬝ᵥ b) ≤ μ / 2 * (a ⬝ᵥ a + b ⬝ᵥ b) + 1 / (2 * μ) * (u ⬝ᵥ u + v ⬝ᵥ v) := by
    nlinarith
  have h5 : μ / 2 * (a ⬝ᵥ a + b ⬝ᵥ b) ≤ 1 / (2 * μ) * (u ⬝ᵥ u + v ⬝ᵥ v) := by linarith
  have h6 := mul_le_mul_of_nonneg_left h5 (by positivity : (0:ℝ) ≤ 2 * μ)
  have e1 : 2 * μ * (μ / 2 * (a ⬝ᵥ a + b ⬝ᵥ b)) = μ ^ 2 * (a ⬝ᵥ a + b ⬝ᵥ b) := by ring
  have e2 : 2 * μ * (1 / (2 * μ) * (u ⬝ᵥ u + v ⬝ᵥ v)) = u ⬝ᵥ u + v ⬝ᵥ v := by field_simp
  linarith

/-- In particular `H` is injective (so, being square, invertible with `‖H⁻¹‖ ≤ 1/μ`). -/
theorem block_injective {μ : ℝ} (hμ : 0 < μ) {P : Matrix m m ℝ} {N : Matrix M M ℝ}
    (hP : QuadGe μ P) (hN : QuadGe μ N) (B : Matrix m M ℝ) (a : m → ℝ) (b : M → ℝ)
    (h1 : P *ᵥ a + B *ᵥ b = 0) (h2 : Bᵀ *ᵥ a - N *ᵥ b = 0) : a = 0 ∧ b = 0 := by
  have h := block_norm_ge hμ hP hN B a b
  rw [h1, h2] at h
  simp only [dotProduct_zero, add_zero] at h
  have ha := dotProduct_self_star_nonneg a
  have hb := dotProduct_self_star_nonneg b
  simp only [star_trivial] at ha hb
  have hμ2 : 0 < μ ^ 2 := by positivity
  have hsum : a ⬝ᵥ a + b ⬝ᵥ b = 0 := by nlinarith
  have ha0 : a ⬝ᵥ a = 0 := by linarith
  have hb0 : b ⬝ᵥ b = 0 := by linarith
  exact ⟨dotProduct_self_eq_zero.mp ha0, dotProduct_self_eq_zero.mp hb0⟩

/-- **`lem:signs` (i), min block**: if `H (a,b) = (u, 0)` with `u ≠ 0`, then `uᵀ a > 0`;
that is, `uᵀ (H⁻¹)₁₁ u > 0`. Quantitatively `uᵀ a ≥ μ (|a|² + |b|²)`. -/
theorem inv_minBlock_pos {μ : ℝ} (hμ : 0 < μ) {P : Matrix m m ℝ} {N : Matrix M M ℝ}
    (hP : QuadGe μ P) (hN : QuadGe μ N) (B : Matrix m M ℝ) (u a : m → ℝ) (b : M → ℝ)
    (h1 : P *ᵥ a + B *ᵥ b = u) (h2 : Bᵀ *ᵥ a - N *ᵥ b = 0) (hu : u ≠ 0) :
    0 < u ⬝ᵥ a := by
  have hge := block_pairing_ge hP hN B a b
  rw [h1, h2, dotProduct_zero, sub_zero] at hge
  rw [dotProduct_comm]
  have ha := dotProduct_self_star_nonneg a
  have hb := dotProduct_self_star_nonneg b
  simp only [star_trivial] at ha hb
  rcases (add_nonneg ha hb).lt_or_eq with hpos | hzero
  · exact lt_of_lt_of_le (mul_pos hμ hpos) hge
  · exfalso
    have ha0 : a = 0 := dotProduct_self_eq_zero.mp (by linarith)
    have hb0 : b = 0 := dotProduct_self_eq_zero.mp (by linarith)
    apply hu
    rw [← h1, ha0, hb0, mulVec_zero, mulVec_zero, add_zero]

/-- **`lem:signs` (i), max block**: if `H (a,b) = (0, v)` with `v ≠ 0`, then `vᵀ b < 0`;
that is, `vᵀ (H⁻¹)₂₂ v < 0`. -/
theorem inv_maxBlock_neg {μ : ℝ} (hμ : 0 < μ) {P : Matrix m m ℝ} {N : Matrix M M ℝ}
    (hP : QuadGe μ P) (hN : QuadGe μ N) (B : Matrix m M ℝ) (a : m → ℝ) (v b : M → ℝ)
    (h1 : P *ᵥ a + B *ᵥ b = 0) (h2 : Bᵀ *ᵥ a - N *ᵥ b = v) (hv : v ≠ 0) :
    v ⬝ᵥ b < 0 := by
  have hge := block_pairing_ge hP hN B a b
  rw [h1, h2, dotProduct_zero, zero_sub] at hge
  rw [dotProduct_comm]
  have ha := dotProduct_self_star_nonneg a
  have hb := dotProduct_self_star_nonneg b
  simp only [star_trivial] at ha hb
  rcases (add_nonneg ha hb).lt_or_eq with hpos | hzero
  · have := mul_pos hμ hpos
    linarith
  · exfalso
    have ha0 : a = 0 := dotProduct_self_eq_zero.mp (by linarith)
    have hb0 : b = 0 := dotProduct_self_eq_zero.mp (by linarith)
    apply hv
    rw [← h2, ha0, hb0, mulVec_zero, mulVec_zero, sub_zero]

/-- **`thm:blockdef`, one block**: adding a positive-semidefinite term (here `(1-s) 𝒮₀` restricted to a
min block, which is `⪰ 0` because `S ∈ 𝒫`) preserves the bound `P ⪰ μ`. For a max block apply it to
`N` and the negated term. `𝒳` contributes nothing to these blocks by the pairing (A2). -/
theorem QuadGe.add_psd {ι : Type*} [Fintype ι] {μ : ℝ} {P S : Matrix ι ι ℝ} (hP : QuadGe μ P)
    (hS : ∀ a : ι → ℝ, 0 ≤ a ⬝ᵥ (S *ᵥ a)) : QuadGe μ (P + S) := by
  intro a
  rw [add_mulVec, dotProduct_add]
  linarith [hP a, hS a]

/-! ### `lem:signs` (i): Schur-complement formulas for `H⁻¹` -/

section Schur

variable [DecidableEq m] [DecidableEq M]

private lemma posDef_mul_inv_transpose {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    {N : Matrix β β ℝ} (hN : N.PosDef) (B : Matrix α β ℝ) :
    (B * N⁻¹ * Bᵀ).PosSemidef := by
  have hNi : N⁻¹.PosDef := hN.inv
  simpa [Matrix.mul_assoc, Matrix.conjTranspose_eq_transpose_of_trivial] using
    hNi.posSemidef.mul_mul_conjTranspose_same B

omit [DecidableEq m] in
/-- `P + B N⁻¹ Bᵀ ≻ 0` when `P, N ≻ 0`. -/
theorem schur1_posDef {P : Matrix m m ℝ} {N : Matrix M M ℝ} (hP : P.PosDef) (hN : N.PosDef)
    (B : Matrix m M ℝ) : (P + B * N⁻¹ * Bᵀ).PosDef :=
  hP.add_posSemidef (posDef_mul_inv_transpose hN B)

omit [DecidableEq M] in
/-- `N + Bᵀ P⁻¹ B ≻ 0` when `P, N ≻ 0`. -/
theorem schur2_posDef {P : Matrix m m ℝ} {N : Matrix M M ℝ} (hP : P.PosDef) (hN : N.PosDef)
    (B : Matrix m M ℝ) : (N + Bᵀ * P⁻¹ * B).PosDef := by
  have h := posDef_mul_inv_transpose hP Bᵀ
  rw [Matrix.transpose_transpose] at h
  exact hN.add_posSemidef h

/-- **`lem:signs` (i), Schur-complement inverse**: for `H = [[P, B], [Bᵀ, -N]]` with `P, N ≻ 0`,
`(H⁻¹)₁₁ = (P + B N⁻¹ Bᵀ)⁻¹ ≻ 0` and `(H⁻¹)₂₂ = -(N + Bᵀ P⁻¹ B)⁻¹ ≺ 0`. -/
theorem inv_fromBlocks_schur {P : Matrix m m ℝ} {N : Matrix M M ℝ} (hP : P.PosDef) (hN : N.PosDef)
    (B : Matrix m M ℝ) :
    let H := Matrix.fromBlocks P B Bᵀ (-N)
    let S₁ := P + B * N⁻¹ * Bᵀ
    let S₂ := N + Bᵀ * P⁻¹ * B
    H⁻¹.toBlocks₁₁ = S₁⁻¹ ∧ H⁻¹.toBlocks₂₂ = -S₂⁻¹ ∧ S₁⁻¹.PosDef ∧ S₂⁻¹.PosDef := by
  intro H S₁ S₂
  have hS₁ : S₁.PosDef := schur1_posDef hP hN B
  have hS₂ : S₂.PosDef := schur2_posDef hP hN B
  have hPmul : P * P⁻¹ = 1 := Matrix.mul_nonsing_inv P hP.det_pos.ne'.isUnit
  have hNmul : N * N⁻¹ = 1 := Matrix.mul_nonsing_inv N hN.det_pos.ne'.isUnit
  have hS₁mul : S₁ * S₁⁻¹ = 1 := Matrix.mul_nonsing_inv S₁ hS₁.det_pos.ne'.isUnit
  have hS₂mul : S₂ * S₂⁻¹ = 1 := Matrix.mul_nonsing_inv S₂ hS₂.det_pos.ne'.isUnit
  let K : Matrix (m ⊕ M) (m ⊕ M) ℝ :=
    Matrix.fromBlocks S₁⁻¹ (P⁻¹ * B * S₂⁻¹) (N⁻¹ * Bᵀ * S₁⁻¹) (-S₂⁻¹)
  have hHK : H * K = 1 := by
    simp only [H, K, Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one]
    congr 1
    · -- (1,1): P S₁⁻¹ + B (N⁻¹ Bᵀ S₁⁻¹) = S₁ S₁⁻¹ = 1
      calc P * S₁⁻¹ + B * (N⁻¹ * Bᵀ * S₁⁻¹)
          = (P + B * N⁻¹ * Bᵀ) * S₁⁻¹ := by simp only [Matrix.add_mul, Matrix.mul_assoc]
        _ = 1 := hS₁mul
    · -- (1,2): P (P⁻¹ B S₂⁻¹) + B (-S₂⁻¹) = 0
      calc P * (P⁻¹ * B * S₂⁻¹) + B * (-S₂⁻¹)
          = (P * P⁻¹) * (B * S₂⁻¹) - B * S₂⁻¹ := by
            simp only [Matrix.mul_neg, Matrix.mul_assoc, sub_eq_add_neg]
        _ = 0 := by rw [hPmul, Matrix.one_mul, sub_self]
    · -- (2,1): Bᵀ S₁⁻¹ + (-N) (N⁻¹ Bᵀ S₁⁻¹) = 0
      calc Bᵀ * S₁⁻¹ + (-N) * (N⁻¹ * Bᵀ * S₁⁻¹)
          = Bᵀ * S₁⁻¹ - (N * N⁻¹) * (Bᵀ * S₁⁻¹) := by
            simp only [Matrix.neg_mul, Matrix.mul_assoc, sub_eq_add_neg]
        _ = 0 := by rw [hNmul, Matrix.one_mul, sub_self]
    · -- (2,2): Bᵀ (P⁻¹ B S₂⁻¹) + (-N) (-S₂⁻¹) = S₂ S₂⁻¹ = 1
      calc Bᵀ * (P⁻¹ * B * S₂⁻¹) + (-N) * (-S₂⁻¹)
          = (N + Bᵀ * P⁻¹ * B) * S₂⁻¹ := by
            simp only [Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.add_mul, Matrix.mul_assoc,
              add_comm]
        _ = 1 := hS₂mul
  have hHinv : H⁻¹ = K := Matrix.inv_eq_right_inv hHK
  refine ⟨?_, ?_, hS₁.inv, hS₂.inv⟩
  · rw [hHinv]; simp [K]
  · rw [hHinv]; simp [K]

end Schur

end Blocks

section Monotone

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

open RealInnerProductSpace

/-- `μ`-strong monotonicity of `F`. -/
def StronglyMonotone (μ : ℝ) (F : E → E) : Prop :=
  ∀ x y, μ * ‖x - y‖ ^ 2 ≤ ⟪F x - F y, x - y⟫

/-- If `F x = 0` then `‖x - y‖ ≤ ‖F y‖ / μ` for every `y`. -/
theorem strongMono_dist_le {μ : ℝ} (hμ : 0 < μ) {F : E → E} (hF : StronglyMonotone μ F)
    {x : E} (hx : F x = 0) (y : E) : ‖x - y‖ ≤ ‖F y‖ / μ := by
  have h := hF x y
  rw [hx, zero_sub, inner_neg_left] at h
  have hcs : -⟪F y, x - y⟫ ≤ ‖F y‖ * ‖x - y‖ := by
    have := abs_real_inner_le_norm (F y) (x - y)
    linarith [neg_abs_le ⟪F y, x - y⟫, le_abs_self (-⟪F y, x - y⟫), abs_neg ⟪F y, x - y⟫]
  rw [le_div_iff₀ hμ]
  rcases (norm_nonneg (x - y)).lt_or_eq with hpos | hzero
  · have : μ * ‖x - y‖ ^ 2 ≤ ‖F y‖ * ‖x - y‖ := h.trans hcs
    nlinarith
  · rw [← hzero]; simp [norm_nonneg]

/-- **`lem:B`**: the saddle point satisfies `‖x⋆‖ ≤ ‖F 0‖ / μ`. -/
theorem strongMono_zero_norm_le {μ : ℝ} (hμ : 0 < μ) {F : E → E} (hF : StronglyMonotone μ F)
    {x : E} (hx : F x = 0) : ‖x‖ ≤ ‖F 0‖ / μ := by
  simpa using strongMono_dist_le hμ hF hx 0

/-- Uniqueness of the saddle point. -/
theorem strongMono_zero_unique {μ : ℝ} (hμ : 0 < μ) {F : E → E} (hF : StronglyMonotone μ F)
    {x y : E} (hx : F x = 0) (hy : F y = 0) : x = y := by
  have := strongMono_dist_le hμ hF hx y
  rw [hy, norm_zero, zero_div] at this
  exact sub_eq_zero.mp (norm_le_zero_iff.mp this)

/-- `⟨F ℓ, ℓ⟩ ≥ μ ‖ℓ‖² - ‖F 0‖ ‖ℓ‖` (first step of the proof of `prop:fp-exist`). -/
theorem strongMono_inner_ge {μ : ℝ} {F : E → E} (hF : StronglyMonotone μ F) (ℓ : E) :
    μ * ‖ℓ‖ ^ 2 - ‖F 0‖ * ‖ℓ‖ ≤ ⟪F ℓ, ℓ⟫ := by
  have h := hF ℓ 0
  rw [sub_zero, inner_sub_left] at h
  have := abs_real_inner_le_norm (F 0) ℓ
  have := neg_abs_le ⟪F 0, ℓ⟫
  linarith

/-- **`lem:B`, "integrating along segments"**: if `F` has derivative `DF x` at every `x`, and
`⟨z, DF x z⟩ ≥ μ ‖z‖²` for all `x, z`, then `F` is `μ`-strongly monotone. -/
theorem strongMono_of_deriv {μ : ℝ} {F : E → E} {DF : E → E →L[ℝ] E}
    (hD : ∀ x, HasFDerivAt F (DF x) x) (hpos : ∀ x z, μ * ‖z‖ ^ 2 ≤ ⟪DF x z, z⟫) :
    StronglyMonotone μ F := by
  intro x y
  set d := x - y
  -- g t = ⟪F (y + t d), d⟫ has derivative ⟪DF (y + t d) d, d⟫ ≥ μ ‖d‖².
  let g : ℝ → ℝ := fun t => ⟪F (y + t • d), d⟫
  have hg : ∀ t, HasDerivAt g ⟪DF (y + t • d) d, d⟫ t := by
    intro t
    have hpath : HasDerivAt (fun t : ℝ => y + t • d) d t := by
      simpa using ((hasDerivAt_id t).smul_const d).const_add y
    have hF' := (hD (y + t • d)).comp_hasDerivAt t hpath
    exact (hF'.inner ℝ (hasDerivAt_const t d)).congr_deriv (by simp)
  obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope g (fun t => ⟪DF (y + t • d) d, d⟫) zero_lt_one
    (fun t _ => (hg t).continuousAt.continuousWithinAt) (fun t _ => hg t)
  have hg1 : g 1 = ⟪F x, d⟫ := by simp [g, d]
  have hg0 : g 0 = ⟪F y, d⟫ := by simp [g]
  rw [hg1, hg0, sub_zero, div_one] at hc
  rw [inner_sub_left, ← hc]
  exact hpos _ _

end Monotone

end FrozenCGMT
