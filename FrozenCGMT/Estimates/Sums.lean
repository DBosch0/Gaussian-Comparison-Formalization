/-
Summing the per-coordinate terms of the integrations by parts (Paper I, proofs of `prop:O1`, `prop:O2`).

The Gaussian coordinates are the entries `X_ij` (`M_ij = p^{-1/2} E_ij`, `q_ij = H⁻¹ M_ij x`) and the
coordinates of `ψ = Σ_l g_l w_l` (`r_l = H⁻¹ w_l`, `Σ_l w_l w_lᵀ = 𝒢(Q)`). Every per-coordinate term is
either linear in `M_ij` and `q_ij` or a quadratic form in `q_ij` (`r_l`), so the sums are
`Σ_ij q_ij q_ijᵀ = H⁻¹ W(x) H⁻¹ = Ξ` (`sum_qq`) and `Σ_l r_l r_lᵀ = H⁻¹ 𝒢(Q) H⁻¹ = Ξ_Q` (`sum_rr`).

* `sum_O2`: the sum of the `κ_c ∂²_{g_c}tr(ΠH⁻¹)` terms plus `tr(N𝒮₀) - vᵀ𝒮₀x` is the right-hand side of
  `prop:O2`.
* `sum_O1`: the same for `prop:O1`.

`∇³f_r` is assumed to be a symmetric tensor (`Sym3`), and `N` symmetric.
-/
import FrozenCGMT.Estimates.Assembly

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

open Matrix Finset

namespace FrozenCGMT.Est

variable {ι κ K : Type*} [Fintype ι] [Fintype κ] [Fintype K]
  [DecidableEq ι] [DecidableEq κ] [DecidableEq K]

local notation "Ix" => (ι ⊕ κ) × K

/-! ### Fourth derivative and symmetric tensors -/

/-- `∇⁴f[a, b]`: block `r` has entries `(c, d) ↦ Σ_{a'b'} ∂⁴_{a'b'cd} f_r a_{r,a'} b_{r,b'}`. -/
def D4m {R : Type*} [Fintype R] [DecidableEq R] (F : R → K → K → K → K → ℝ) (a b : R × K → ℝ) :
    Matrix (R × K) (R × K) ℝ :=
  fun m m' => if m.1 = m'.1 then ∑ a', ∑ b', F m.1 a' b' m.2 m'.2 * a (m.1, a') * b (m.1, b') else 0

/-- Symmetry of `∇³f_r` in all three slots. -/
def Sym3 {R : Type*} (T : R → K → K → K → ℝ) : Prop :=
  (∀ r a b c, T r a b c = T r b a c) ∧ (∀ r a b c, T r a b c = T r a c b)

lemma T3_swap12 {t : K → K → K → ℝ} (h : ∀ a b c, t a b c = t b a c) (x y z : K → ℝ) :
    T3 t x y z = T3 t y x z := by
  unfold T3; rw [Finset.sum_comm]
  exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => sum_congr rfl fun c _ => by rw [h]; ring

lemma T3_swap23 {t : K → K → K → ℝ} (h : ∀ a b c, t a b c = t a c b) (x y z : K → ℝ) :
    T3 t x y z = T3 t x z y := by
  unfold T3
  refine sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  exact sum_congr rfl fun b _ => sum_congr rfl fun c _ => by rw [h]; ring

variable {R : Type*} [Fintype R] [DecidableEq R]

/-! ### Rank-one identities -/

lemma rk_calT (T : R → K → K → K → ℝ) (G N : Matrix (R × K) (R × K) ℝ) (a : R × K → ℝ) :
    trace (N * D3 T a * G * D3 T a) = calT T G N (vecMulVec a a) := by
  rw [calT_rankOne_eq, show N * D3 T a * G * D3 T a = N * (D3 T a * G * D3 T a) by
    simp only [Matrix.mul_assoc], trace_mul_comm]

lemma sum4_swap {A B C D : Type*} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    (f : A → B → C → D → ℝ) :
    ∑ c, ∑ d, ∑ a, ∑ b, f c d a b = ∑ a, ∑ b, ∑ c, ∑ d, f c d a b := by
  rw [Finset.sum_comm]
  refine (sum_congr rfl fun d _ => Finset.sum_comm).trans ?_
  rw [Finset.sum_comm]
  refine sum_congr rfl fun a _ => ?_
  refine (sum_congr rfl fun d _ => Finset.sum_comm).trans ?_
  rw [Finset.sum_comm]
  refine sum_congr rfl fun b _ => Finset.sum_comm

lemma rk_nabla4 (F : R → K → K → K → K → ℝ) {N : Matrix (R × K) (R × K) ℝ} (hN : Nᵀ = N)
    (a : R × K → ℝ) : trace (N * D4m F a a) = nabla4 F N (vecMulVec a a) := by
  have hbd : BlockDiag (D4m F a a) := by intro r r' c d h; simp [D4m, h]
  rw [trace_mul_comm, trace_blockDiag_mul hbd]
  change _ = ∑ r, ∑ a', ∑ b', ∑ c, ∑ d, F r a' b' c d * vecMulVec a a (r, a') (r, b') * N (r, c) (r, d)
  refine sum_congr rfl fun r _ => ?_
  simp only [trace, diag_apply, Matrix.mul_apply, dblk, D4m, if_true, vecMulVec_apply, Finset.sum_mul]
  rw [← sum4_swap]
  refine sum_congr rfl fun c _ => sum_congr rfl fun d _ => sum_congr rfl fun a' _ =>
    sum_congr rfl fun b' _ => ?_
  have := congrFun (congrFun hN (r, a')) (r, b')
  simp only [transpose_apply] at this
  rw [this]; ring

lemma rk_nabla3_v {T : R → K → K → K → ℝ} (hT : Sym3 T) (v a : R × K → ℝ) :
    v ⬝ᵥ (D3 T a *ᵥ a) = nabla3 T v (vecMulVec a a) := by
  change _ = trace (D3 T v * vecMulVec a a)
  rw [trace_mul_vecMulVec, dot_D3, dot_D3]
  exact sum_congr rfl fun r _ => T3_swap12 (hT.1 r) _ _ _

lemma rk_nabla3_u {T : R → K → K → K → ℝ} (hT : Sym3 T) (u a : R × K → ℝ) :
    a ⬝ᵥ (D3 T a *ᵥ u) = nabla3 T u (vecMulVec a a) := by
  change _ = trace (D3 T u * vecMulVec a a)
  rw [trace_mul_vecMulVec, dot_D3, dot_D3]
  refine sum_congr rfl fun r _ => ?_
  rw [T3_swap12 (hT.1 r), T3_swap23 (hT.2 r), T3_swap12 (hT.1 r)]

lemma rk_trace (M : Matrix (R × K) (R × K) ℝ) (a : R × K → ℝ) :
    a ⬝ᵥ (M *ᵥ a) = trace (M * vecMulVec a a) := (trace_mul_vecMulVec M a a).symm

/-! ### Sums over the coordinates -/

local notation "nR" => (Fintype.card ι : ℝ)
local notation "pR" => (Fintype.card κ : ℝ)

variable {c : ℝ}

lemma sum_qq (hc : c ^ 2 = pR⁻¹) {G : Matrix Ix Ix ℝ} (hG : Gᵀ = G) (x : Ix → ℝ) :
    ∑ i, ∑ j, vecMulVec (G *ᵥ ((c • Emat i j) *ᵥ x)) (G *ᵥ ((c • Emat i j) *ᵥ x)) =
      G * Wmat x * G := by
  have hc' : c * c = pR⁻¹ := by rw [← hc]; ring
  simp only [Wmat, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sum, Matrix.sum_mul,
    mul_vecMulVec_mul hG, smul_mulVec, mulVec_smul, smul_vecMulVec, vecMulVec_smul, smul_smul, hc',
    Finset.smul_sum]

lemma sum_rr {Λ : Type*} [Fintype Λ] {G : Matrix Ix Ix ℝ} (hG : Gᵀ = G) (w : Λ → Ix → ℝ) :
    ∑ l, vecMulVec (G *ᵥ w l) (G *ᵥ w l) = G * (∑ l, vecMulVec (w l) (w l)) * G := by
  simp only [Matrix.mul_sum, Matrix.sum_mul, mul_vecMulVec_mul hG]

lemma sum_NEGE (hc : c ^ 2 = pR⁻¹) (N G : Matrix Ix Ix ℝ) :
    ∑ i, ∑ j, trace (N * (c • Emat i j) * G * (c • Emat i j)) = trace (N * Smat G) := by
  have hc' : c * c = pR⁻¹ := by rw [← hc]; ring
  simp only [Smat, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sum, trace_sum, trace_smul,
    smul_eq_mul, Matrix.mul_assoc, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [← hc']; ring

lemma sum_C1 (hc : c ^ 2 = pR⁻¹) (T : (ι ⊕ κ) → K → K → K → ℝ) (G N : Matrix Ix Ix ℝ) (x : Ix → ℝ) :
    ∑ i, ∑ j, trace (D3 T (G *ᵥ ((c • Emat i j) *ᵥ x)) * N * (c • Emat i j) * G) =
      C1 pR T G N x := by
  have hc' : c * c = pR⁻¹ := by rw [← hc]; ring
  simp only [C1, smul_mulVec, mulVec_smul, D3_smul, Matrix.mul_smul, Matrix.smul_mul,
    trace_smul, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [← hc']; ring

lemma sum_vEq (hc : c ^ 2 = pR⁻¹) (G : Matrix Ix Ix ℝ) (v x : Ix → ℝ) :
    ∑ i, ∑ j, v ⬝ᵥ ((c • Emat i j) *ᵥ (G *ᵥ ((c • Emat i j) *ᵥ x))) = v ⬝ᵥ (Smat G *ᵥ x) := by
  have hc' : c * c = pR⁻¹ := by rw [← hc]; ring
  simp only [Smat, smul_mulVec, mulVec_smul, Matrix.sum_mulVec, dotProduct_sum,
    dotProduct_smul, smul_eq_mul, Finset.mul_sum, Matrix.mulVec_mulVec, Matrix.mul_assoc,
    Matrix.smul_mul, Matrix.mul_smul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [← hc']; ring

/-! ### The two identities -/

variable {Λ : Type*} [Fintype Λ]

/-- **Coordinate sum for `prop:O2`.** -/
theorem sum_O2 (hc : c ^ 2 = pR⁻¹) {T : (ι ⊕ κ) → K → K → K → ℝ} (hT : Sym3 T)
    (F : (ι ⊕ κ) → K → K → K → K → ℝ) {G N : Matrix Ix Ix ℝ} (hG : Gᵀ = G) (hN : Nᵀ = N)
    (S0 : Matrix Ix Ix ℝ) (w : Λ → Ix → ℝ) (v x : Ix → ℝ) :
    (∑ i, ∑ j,
        (trace (N * (c • Emat i j) * G * (c • Emat i j)) -
          2 * trace (D3 T (G *ᵥ ((c • Emat i j) *ᵥ x)) * N * (c • Emat i j) * G) +
          trace (N * D3 T (G *ᵥ ((c • Emat i j) *ᵥ x)) * G * D3 T (G *ᵥ ((c • Emat i j) *ᵥ x))) -
          trace (N * D4m F (G *ᵥ ((c • Emat i j) *ᵥ x)) (G *ᵥ ((c • Emat i j) *ᵥ x))) / 2 -
          v ⬝ᵥ ((c • Emat i j) *ᵥ (G *ᵥ ((c • Emat i j) *ᵥ x))) +
          v ⬝ᵥ (D3 T (G *ᵥ ((c • Emat i j) *ᵥ x)) *ᵥ (G *ᵥ ((c • Emat i j) *ᵥ x))) / 2)) +
      (∑ l, (-trace (N * D3 T (G *ᵥ w l) * G * D3 T (G *ᵥ w l)) +
          trace (N * D4m F (G *ᵥ w l) (G *ᵥ w l)) / 2 -
          v ⬝ᵥ (D3 T (G *ᵥ w l) *ᵥ (G *ᵥ w l)) / 2)) +
      (trace (N * S0) - v ⬝ᵥ (S0 *ᵥ x)) =
    trace (N * (Smat G + S0)) - v ⬝ᵥ ((Smat G + S0) *ᵥ x) +
      nabla3 T v (G * Wmat x * G - G * (∑ l, vecMulVec (w l) (w l)) * G) / 2 -
      nabla4 F N (G * Wmat x * G - G * (∑ l, vecMulVec (w l) (w l)) * G) / 2 +
      calT T G N (G * Wmat x * G - G * (∑ l, vecMulVec (w l) (w l)) * G) -
      2 * C1 pR T G N x := by
  have L : ∀ φ : Matrix Ix Ix ℝ →ₗ[ℝ] ℝ,
      ∑ i, ∑ j, φ (vecMulVec (G *ᵥ ((c • Emat i j) *ᵥ x)) (G *ᵥ ((c • Emat i j) *ᵥ x))) =
        φ (G * Wmat x * G) := fun φ => by rw [← sum_qq hc hG x, map_sum]; simp only [map_sum]
  have Lr : ∀ φ : Matrix Ix Ix ℝ →ₗ[ℝ] ℝ, ∑ l, φ (vecMulVec (G *ᵥ w l) (G *ᵥ w l)) =
      φ (G * (∑ l, vecMulVec (w l) (w l)) * G) := fun φ => by rw [← sum_rr hG w, map_sum]
  simp only [rk_calT, rk_nabla4 F hN, rk_nabla3_v hT]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib, ← Finset.sum_div,
    ← Finset.mul_sum]
  rw [L, L, L, Lr, Lr, Lr, sum_NEGE hc, sum_C1 hc, sum_vEq hc]
  simp only [map_sub, Matrix.mul_add, trace_add, add_mulVec, dotProduct_add]
  ring

lemma rk_nabla3_u' {T : (ι ⊕ κ) → K → K → K → ℝ} (hT : Sym3 T) (u a : Ix → ℝ) :
    (D3 T a *ᵥ u) ⬝ᵥ a = nabla3 T u (vecMulVec a a) := by
  rw [dotProduct_comm]; exact rk_nabla3_u hT u a

lemma rk_trace' (M : Matrix Ix Ix ℝ) (a : Ix → ℝ) :
    (M *ᵥ a) ⬝ᵥ a = trL M (vecMulVec a a) := by
  rw [dotProduct_comm, trL_apply]; exact rk_trace M a

/-- **Coordinate sum for `prop:O1`.** -/
theorem sum_O1 (hc : c ^ 2 = pR⁻¹) {T : (ι ⊕ κ) → K → K → K → ℝ} (hT : Sym3 T)
    {G : Matrix Ix Ix ℝ} (hG : Gᵀ = G) (M S0 : Matrix Ix Ix ℝ) (w : Λ → Ix → ℝ) (u x : Ix → ℝ) :
    (∑ i, ∑ j,
        (u ⬝ᵥ ((c • Emat i j) *ᵥ (G *ᵥ ((c • Emat i j) *ᵥ x))) -
          (D3 T (G *ᵥ ((c • Emat i j) *ᵥ x)) *ᵥ u) ⬝ᵥ (G *ᵥ ((c • Emat i j) *ᵥ x)) / 2 +
          (M *ᵥ (G *ᵥ ((c • Emat i j) *ᵥ x))) ⬝ᵥ (G *ᵥ ((c • Emat i j) *ᵥ x)) / 2)) +
      (∑ l, ((D3 T (G *ᵥ w l) *ᵥ u) ⬝ᵥ (G *ᵥ w l) / 2 - (M *ᵥ (G *ᵥ w l)) ⬝ᵥ (G *ᵥ w l) / 2)) +
      u ⬝ᵥ (S0 *ᵥ x) =
    u ⬝ᵥ ((Smat G + S0) *ᵥ x) +
      trace (M * (G * Wmat x * G - G * (∑ l, vecMulVec (w l) (w l)) * G)) / 2 -
      nabla3 T u (G * Wmat x * G - G * (∑ l, vecMulVec (w l) (w l)) * G) / 2 := by
  have L : ∀ φ : Matrix Ix Ix ℝ →ₗ[ℝ] ℝ,
      ∑ i, ∑ j, φ (vecMulVec (G *ᵥ ((c • Emat i j) *ᵥ x)) (G *ᵥ ((c • Emat i j) *ᵥ x))) =
        φ (G * Wmat x * G) := fun φ => by rw [← sum_qq hc hG x, map_sum]; simp only [map_sum]
  have Lr : ∀ φ : Matrix Ix Ix ℝ →ₗ[ℝ] ℝ, ∑ l, φ (vecMulVec (G *ᵥ w l) (G *ᵥ w l)) =
      φ (G * (∑ l, vecMulVec (w l) (w l)) * G) := fun φ => by rw [← sum_rr hG w, map_sum]
  simp only [rk_nabla3_u' hT, rk_trace']
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_div]
  rw [L, L, Lr, Lr, sum_vEq hc]
  simp only [map_sub, trL_apply, Matrix.mul_sub, trace_sub, add_mulVec, dotProduct_add]
  ring

end FrozenCGMT.Est
