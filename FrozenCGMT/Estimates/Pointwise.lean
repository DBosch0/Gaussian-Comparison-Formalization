/-
Deterministic (pointwise) forms of `lem:crossing` and `lem:firstorder` of Paper I.

Every bound holds at each `s` and every realisation of the disorder. The only random inputs are `‖x‖` and
`‖∇Φ‖` (through `u = H⁻¹∇Φ`). `Expectation.lean` takes expectations.

Setting (`d = (n+p)k`, `G = H⁻¹`):
* `G` symmetric with `‖G‖ ≤ 1/μ`; `N` symmetric with `‖N‖ ≤ ν` (for `N = H⁻¹ΠH⁻¹`, `ν = ‖Π‖/μ²`, see `N_props`);
* `∇³f`, `∇⁴f` row-local with the row-wise bounds `c₃`, `c₄` (`eq:rowbounds`);
* `‖∇²Φ‖ ≤ φ₂` (operator norm only: the nuclear-norm part of `eq:Phiass` is not needed, because the
  rank-one and column decompositions of `Objects.lean` replace the pinching / trace-norm steps);
* `D_χ`, `D_Δ` with `‖D_χ‖ ≤ δ_χ`, `‖D_Δ‖ ≤ δ_Δ`; `A_Δ = G D_Δ G`, `A_𝓡 = G 𝓡 G`.
-/
import FrozenCGMT.Estimates.CrossC1

set_option linter.unusedSectionVars false

open Matrix Finset

namespace FrozenCGMT.Est

variable {ι κ K : Type*} [Fintype ι] [Fintype κ] [Fintype K]
  [DecidableEq ι] [DecidableEq κ] [DecidableEq K]

local notation "Ix" => (ι ⊕ κ) × K

/-- The linear functional `A ↦ tr(M A)`. -/
def trL {α : Type*} [Fintype α] (M : Matrix α α ℝ) : Matrix α α ℝ →ₗ[ℝ] ℝ where
  toFun A := trace (M * A)
  map_add' A B := by simp [Matrix.mul_add, trace_add]
  map_smul' c A := by simp [trace_smul]

@[simp] lemma trL_apply {α : Type*} [Fintype α] (M A : Matrix α α ℝ) : trL M A = trace (M * A) :=
  rfl

lemma trL_rankOne {α : Type*} [Fintype α] {M : Matrix α α ℝ} {c : ℝ} (hM : OpLe M c)
    (a b : α → ℝ) : |trL M (vecMulVec a b)| ≤ c * vn a * vn b := by
  rw [trL_apply, trace_mul_vecMulVec]
  calc |b ⬝ᵥ (M *ᵥ a)| ≤ vn b * (c * vn a) := hM.bilin b a
    _ = c * vn a * vn b := by ring

/-! ### Auxiliary objects -/

/-- `N = H⁻¹ΠH⁻¹` is symmetric with `‖N‖ ≤ ‖Π‖/μ²`. -/
lemma N_props {μ π : ℝ} (hμ : 0 < μ) {G P : Matrix Ix Ix ℝ} (hG : OpLe G μ⁻¹) (hGs : Gᵀ = G)
    (hP : OpLe P π) (hPs : Pᵀ = P) (hπ : 0 ≤ π) :
    OpLe (G * P * G) (μ⁻¹ * π * μ⁻¹) ∧ (G * P * G)ᵀ = G * P * G := by
  have hμ' : 0 ≤ μ⁻¹ := inv_nonneg.mpr hμ.le
  refine ⟨(hG.mul hP hμ').mul hG (mul_nonneg hμ' hπ), ?_⟩
  rw [transpose_mul, transpose_mul, hGs, hPs, Matrix.mul_assoc]

lemma vn_u_le {μ : ℝ} {G : Matrix Ix Ix ℝ} (hG : OpLe G μ⁻¹) (g : Ix → ℝ) :
    vn (G *ᵥ g) ≤ μ⁻¹ * vn g := hG g

/-- `‖v‖ = ‖H⁻¹ w‖ ≤ c₃ k ν √(n+p) / μ`. -/
lemma vn_v_le {μ c₃ ν : ℝ} (hμ : 0 < μ) (hc : 0 ≤ c₃) (hν : 0 ≤ ν)
    {T : (ι ⊕ κ) → K → K → K → ℝ} (hT : ∀ r, TriB (T r) c₃)
    {G N : Matrix Ix Ix ℝ} (hG : OpLe G μ⁻¹) (hN : OpLe N ν) (hNs : Nᵀ = N) :
    vn (G *ᵥ wv T N) ≤ μ⁻¹ * (c₃ * (Fintype.card K : ℝ) * ν * Real.sqrt (Fintype.card (ι ⊕ κ))) :=
  (hG _).trans (mul_le_mul_of_nonneg_left (vn_wv_le hc hν hT hN hNs) (inv_nonneg.mpr hμ.le))

/-- `‖A_Δ‖ = ‖H⁻¹ D_Δ H⁻¹‖ ≤ δ_Δ/μ²`. -/
lemma opLe_AΔ {μ δ : ℝ} (hμ : 0 < μ) (hδ : 0 ≤ δ) {G D : Matrix Ix Ix ℝ} (hG : OpLe G μ⁻¹)
    (hD : OpLe D δ) : OpLe (G * D * G) (μ⁻¹ * δ * μ⁻¹) := by
  have hμ' : 0 ≤ μ⁻¹ := inv_nonneg.mpr hμ.le
  exact (hG.mul hD hμ').mul hG (mul_nonneg hμ' hδ)

/-! ### `lem:crossing`, pointwise -/

/-- Terms 1 and 5: `|uᵀ𝒮_o[H⁻¹]x| ≤ 2k‖u‖‖x‖/(pμ)` (also for `u = v`). -/
theorem cross_S {μ : ℝ} (hμ : 0 < μ) {G : Matrix Ix Ix ℝ} (hG : OpLe G μ⁻¹) {p : ℝ} (hp : 0 < p) (u x : Ix → ℝ) :
    |u ⬝ᵥ (Somat p G *ᵥ x)| ≤ 2 * (Fintype.card K : ℝ) * μ⁻¹ * vn u * vn x / p :=
  Somat_bilin hp (inv_nonneg.mpr hμ.le) hG u x

/-- Term 2: `|tr(∇²Φ A_𝓡)| ≤ 2 φ₂ k ‖x‖² / (pμ²)`. -/
theorem cross_Phi {μ : ℝ} (hμ : 0 < μ) {G : Matrix Ix Ix ℝ} (hG : OpLe G μ⁻¹) (hGs : Gᵀ = G) {p : ℝ} (hp : 0 < p)
    {φ₂ : ℝ} (hφ : 0 ≤ φ₂) {M : Matrix Ix Ix ℝ} (hM : OpLe M φ₂) (x : Ix → ℝ) :
    |trace (M * (G * Rmat p x * G))| ≤ 2 * (φ₂ * μ⁻¹ ^ 2) * (Fintype.card K : ℝ) * vn x ^ 2 / p :=
  by simpa only [trL_apply] using phi_GRG_le (trL M) hφ hp hμ (trL_rankOne hM) hGs hG x

/-- Terms 3 and 6: `|∇³f[u, A_𝓡]| ≤ 2 c₃ ‖u‖ k ‖x‖² / (pμ²)`. -/
theorem cross_nabla3 {μ : ℝ} (hμ : 0 < μ) {G : Matrix Ix Ix ℝ} (hG : OpLe G μ⁻¹) (hGs : Gᵀ = G) {p : ℝ} (hp : 0 < p)
    {c₃ : ℝ} (hc₃ : 0 ≤ c₃) {T : (ι ⊕ κ) → K → K → K → ℝ} (hT : ∀ r, TriB (T r) c₃) (u x : Ix → ℝ) :
    |nabla3 T u (G * Rmat p x * G)| ≤ 2 * (c₃ * vn u * μ⁻¹ ^ 2) * (Fintype.card K : ℝ) * vn x ^ 2 / p :=
  phi_GRG_le (nabla3 T u) (mul_nonneg hc₃ (vn_nonneg u)) hp hμ (nabla3_rankOne hc₃ hT u) hGs hG x

/-- Term 4: `|tr(N 𝒮_o[H⁻¹])| ≤ 2k d ν / (pμ)`. -/
theorem cross_NS {μ : ℝ} (hμ : 0 < μ) {G : Matrix Ix Ix ℝ} (hG : OpLe G μ⁻¹) {p : ℝ} (hp : 0 < p)
    {ν : ℝ} (hν : 0 ≤ ν) {N : Matrix Ix Ix ℝ} (hN : OpLe N ν) (hNs : Nᵀ = N) :
    |trace (N * Somat p G)| ≤ 2 * (Fintype.card K : ℝ) * μ⁻¹ / p * (Fintype.card ((ι ⊕ κ) × K) : ℝ) * ν := by
  rw [trace_mul_comm]
  rw [← trL_apply]
  refine phi_col_le (Kc := 2 * (Fintype.card K : ℝ) * μ⁻¹ / p) (trL (Somat p G))
    (by have := inv_nonneg.mpr hμ.le; positivity) (fun a b => ?_) hN
  rw [trL_apply, trace_mul_vecMulVec]
  calc |b ⬝ᵥ (Somat p G *ᵥ a)| ≤ 2 * (Fintype.card K : ℝ) * μ⁻¹ * vn b * vn a / p :=
        Somat_bilin hp (inv_nonneg.mpr hμ.le) hG b a
    _ = 2 * (Fintype.card K : ℝ) * μ⁻¹ / p * vn a * vn b := by ring

/-- Term 7: `|∇⁴f[A_𝓡, N]| ≤ 2 c₄ k² ν ‖x‖² / (pμ²)`. -/
theorem cross_nabla4 {μ : ℝ} (hμ : 0 < μ) {G : Matrix Ix Ix ℝ} (hG : OpLe G μ⁻¹) (hGs : Gᵀ = G) {p : ℝ} (hp : 0 < p)
    {c₄ : ℝ} (hc₄ : 0 ≤ c₄) {F : (ι ⊕ κ) → K → K → K → K → ℝ} (hF : ∀ r, QuadB (F r) c₄) {ν : ℝ} (hν : 0 ≤ ν) {N : Matrix Ix Ix ℝ} (hN : OpLe N ν) (hNs : Nᵀ = N) (x : Ix → ℝ) :
    |nabla4 F N (G * Rmat p x * G)| ≤ 2 * (c₄ * (Fintype.card K : ℝ) * ν * μ⁻¹ ^ 2) * (Fintype.card K : ℝ) * vn x ^ 2 / p :=
  phi_GRG_le (nabla4 F N) (by positivity) hp hμ (nabla4_rankOne hc₄ hν hF hN hNs) hGs hG x

/-- Term 8: `|𝒯(A_𝓡)| ≤ 2 c₃² k² ν ‖x‖² / (pμ³)`. -/
theorem cross_calT {μ : ℝ} (hμ : 0 < μ) {G : Matrix Ix Ix ℝ} (hG : OpLe G μ⁻¹) (hGs : Gᵀ = G) {p : ℝ} (hp : 0 < p)
    {c₃ : ℝ} (hc₃ : 0 ≤ c₃) {T : (ι ⊕ κ) → K → K → K → ℝ} (hT : ∀ r, TriB (T r) c₃) {ν : ℝ} (hν : 0 ≤ ν) {N : Matrix Ix Ix ℝ} (hN : OpLe N ν) (hNs : Nᵀ = N) (x : Ix → ℝ) :
    |calT T G N (G * Rmat p x * G)| ≤ 2 * ((Fintype.card K : ℝ) * c₃ ^ 2 * ν * μ⁻¹ * μ⁻¹ ^ 2) * (Fintype.card K : ℝ) * vn x ^ 2 / p := by
  have := phi_GRG_le (calT T G N) (by have := inv_nonneg.mpr hμ.le; positivity) hp hμ
    (calT_rankOne hc₃ hμ hν hT hG hGs hN hNs) hGs hG x
  exact this

/-- Term 9: `|C_1| ≤ 2(n+p) k^{3/2} c₃ ν ‖x‖ / (pμ²)`. -/
theorem cross_C1 {μ : ℝ} (hμ : 0 < μ) {G : Matrix Ix Ix ℝ} (hG : OpLe G μ⁻¹) (hGs : Gᵀ = G) {p : ℝ} (hp : 0 < p)
    {c₃ : ℝ} (hc₃ : 0 ≤ c₃) {T : (ι ⊕ κ) → K → K → K → ℝ} (hT : ∀ r, TriB (T r) c₃) {ν : ℝ} (hν : 0 ≤ ν) {N : Matrix Ix Ix ℝ} (hN : OpLe N ν) (hNs : Nᵀ = N) (x : Ix → ℝ) :
    |C1 p T G N x| ≤ 2 * (Fintype.card ι + Fintype.card κ) *
      ((Fintype.card K : ℝ) * Real.sqrt (Fintype.card K : ℝ)) * (c₃ * μ⁻¹ ^ 2 * ν) * vn x / p :=
  C1_le hp hc₃ hμ hν hT hG hGs hN x

/-- Term 10: `|tr(H⁻¹𝓡)| ≤ 2k‖x‖²/(pμ)`. -/
theorem cross_GR {μ : ℝ} (hμ : 0 < μ) {G : Matrix Ix Ix ℝ} (hG : OpLe G μ⁻¹) {p : ℝ} (hp : 0 < p)
    (x : Ix → ℝ) :
    |trace (G * Rmat p x)| ≤ 2 * μ⁻¹ * (Fintype.card K : ℝ) * vn x ^ 2 / p :=
  by simpa only [trL_apply] using phi_R_le (trL G) (inv_nonneg.mpr hμ.le) hp (trL_rankOne hG) x

/-! ### `lem:firstorder`, pointwise -/

/-- Terms 11 and 15: `|uᵀ D_χ x| ≤ δ_χ ‖u‖‖x‖`. -/
theorem fo_D {δχ : ℝ} (hδχ : 0 ≤ δχ) {Dχ : Matrix Ix Ix ℝ} (hDχ : OpLe Dχ δχ) (u x : Ix → ℝ) : |u ⬝ᵥ (Dχ *ᵥ x)| ≤ δχ * vn u * vn x := by
  calc |u ⬝ᵥ (Dχ *ᵥ x)| ≤ vn u * (δχ * vn x) := hDχ.bilin u x
    _ = _ := by ring

/-- Term 12: `|tr(∇²Φ A_Δ)| ≤ φ₂ d δ_Δ/μ²`. -/
theorem fo_Phi {μ : ℝ} (hμ : 0 < μ) {G : Matrix Ix Ix ℝ} (hG : OpLe G μ⁻¹) {δΔ : ℝ} (hδΔ : 0 ≤ δΔ) {DΔ : Matrix Ix Ix ℝ} (hDΔ : OpLe DΔ δΔ)
    {φ₂ : ℝ} (hφ : 0 ≤ φ₂) {M : Matrix Ix Ix ℝ} (hM : OpLe M φ₂) :
    |trace (M * (G * DΔ * G))| ≤ φ₂ * (Fintype.card ((ι ⊕ κ) × K) : ℝ) * (μ⁻¹ * δΔ * μ⁻¹) :=
  by simpa only [trL_apply] using phi_col_le (trL M) hφ (trL_rankOne hM) (opLe_AΔ hμ hδΔ hG hDΔ)

/-- Terms 13 and 16: `|∇³f[u, A_Δ]| ≤ k c₃ √(n+p) ‖u‖ δ_Δ/μ²`. -/
theorem fo_nabla3 {μ : ℝ} (hμ : 0 < μ) {G : Matrix Ix Ix ℝ} (hG : OpLe G μ⁻¹) {δΔ : ℝ} (hδΔ : 0 ≤ δΔ) {DΔ : Matrix Ix Ix ℝ} (hDΔ : OpLe DΔ δΔ)
    {c₃ : ℝ} (hc₃ : 0 ≤ c₃) {T : (ι ⊕ κ) → K → K → K → ℝ} (hT : ∀ r, TriB (T r) c₃) (u : Ix → ℝ) :
    |nabla3 T u (G * DΔ * G)| ≤
      (Fintype.card K : ℝ) * c₃ * Real.sqrt (Fintype.card (ι ⊕ κ)) * vn u * (μ⁻¹ * δΔ * μ⁻¹) :=
  nabla3_le_blockwise hc₃ (by have := inv_nonneg.mpr hμ.le; positivity) hT u
    (opLe_AΔ hμ hδΔ hG hDΔ)

/-- Term 14: `|tr(N D_χ)| ≤ δ_χ d ν`. -/
theorem fo_ND {δχ : ℝ} (hδχ : 0 ≤ δχ) {Dχ : Matrix Ix Ix ℝ} (hDχ : OpLe Dχ δχ) {ν : ℝ} (hν : 0 ≤ ν) {N : Matrix Ix Ix ℝ} (hN : OpLe N ν) (hNs : Nᵀ = N) : |trace (N * Dχ)| ≤ δχ * (Fintype.card ((ι ⊕ κ) × K) : ℝ) * ν := by
  rw [trace_mul_comm]
  simpa only [trL_apply] using phi_col_le (trL Dχ) hδχ (trL_rankOne hDχ) hN

/-- Term 17: `|∇⁴f[A_Δ, N]| ≤ c₄ k ν d δ_Δ/μ²`. -/
theorem fo_nabla4 {μ : ℝ} (hμ : 0 < μ) {G : Matrix Ix Ix ℝ} (hG : OpLe G μ⁻¹) {δΔ : ℝ} (hδΔ : 0 ≤ δΔ) {DΔ : Matrix Ix Ix ℝ} (hDΔ : OpLe DΔ δΔ)
    {c₄ : ℝ} (hc₄ : 0 ≤ c₄) {F : (ι ⊕ κ) → K → K → K → K → ℝ} (hF : ∀ r, QuadB (F r) c₄) {ν : ℝ} (hν : 0 ≤ ν) {N : Matrix Ix Ix ℝ} (hN : OpLe N ν) (hNs : Nᵀ = N) :
    |nabla4 F N (G * DΔ * G)| ≤ c₄ * (Fintype.card K : ℝ) * ν * (Fintype.card ((ι ⊕ κ) × K) : ℝ) * (μ⁻¹ * δΔ * μ⁻¹) :=
  phi_col_le (nabla4 F N) (by positivity) (nabla4_rankOne hc₄ hν hF hN hNs) (opLe_AΔ hμ hδΔ hG hDΔ)

/-- Term 18: `|𝒯(A_Δ)| ≤ k c₃² ν d δ_Δ/μ³`. -/
theorem fo_calT {μ : ℝ} (hμ : 0 < μ) {G : Matrix Ix Ix ℝ} (hG : OpLe G μ⁻¹) (hGs : Gᵀ = G) {δΔ : ℝ} (hδΔ : 0 ≤ δΔ) {DΔ : Matrix Ix Ix ℝ} (hDΔ : OpLe DΔ δΔ)
    {c₃ : ℝ} (hc₃ : 0 ≤ c₃) {T : (ι ⊕ κ) → K → K → K → ℝ} (hT : ∀ r, TriB (T r) c₃) {ν : ℝ} (hν : 0 ≤ ν) {N : Matrix Ix Ix ℝ} (hN : OpLe N ν) (hNs : Nᵀ = N) :
    |calT T G N (G * DΔ * G)| ≤ (Fintype.card K : ℝ) * c₃ ^ 2 * ν * μ⁻¹ * (Fintype.card ((ι ⊕ κ) × K) : ℝ) * (μ⁻¹ * δΔ * μ⁻¹) :=
  phi_col_le (calT T G N) (by have := inv_nonneg.mpr hμ.le; positivity)
    (calT_rankOne hc₃ hμ hν hT hG hGs hN hNs) (opLe_AΔ hμ hδΔ hG hDΔ)

end FrozenCGMT.Est
