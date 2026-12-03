/-
Row-local derivative tensors of `lem:crossing` / `lem:firstorder` and their elementary bounds
(`eq:rowbounds` of Paper I).

`T r` is `∇³f_r` (a `k × k × k` array for each row `r`), `F r` is `∇⁴f_r`. The row-wise hypotheses are
`|∇³f_r[x,y,z]| ≤ c₃|x||y||z|` (`TriB`) and `|∇⁴f_r[x,y,z,w]| ≤ c₄|x||y||z||w|` (`QuadB`).

* `D3 T u = ∇³f[u]`, row-block diagonal; `‖∇³f[u]‖ ≤ c₃ ‖u‖` (`opLe_D3`).
* `nabla3 T u A = ∇³f[u, A] = tr(∇³f[u] A)`; rank one: `|∇³f[u, a bᵀ]| ≤ c₃‖u‖|a||b|`.
* `nabla4 F A N = ∇⁴f[A, N]`; rank one: `|∇⁴f[a bᵀ, N]| ≤ c₄ k ‖N‖ |a||b|`.
* `wv T N = w`, `w_c = ∑_{ab} ∂³_{abc} f N_{ab}`; `‖w‖ ≤ c₃ k ‖N‖ √(n+p)`.
* `calT T G N A = 𝒯(A)`; rank one: `|𝒯(a bᵀ)| ≤ k c₃² ‖N‖ |a||b| / μ`.
-/
import FrozenCGMT.Estimates.Objects

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

open Matrix Finset

namespace FrozenCGMT.Est

variable {K : Type*} [Fintype K] [DecidableEq K]

/-- Trilinear form of a `k × k × k` array. -/
def T3 (t : K → K → K → ℝ) (x y z : K → ℝ) : ℝ := ∑ a, ∑ b, ∑ c, t a b c * x a * y b * z c

/-- Quadrilinear form of a `k × k × k × k` array. -/
def F4 (f : K → K → K → K → ℝ) (x y z w : K → ℝ) : ℝ :=
  ∑ a, ∑ b, ∑ c, ∑ d, f a b c d * x a * y b * z c * w d

def TriB (t : K → K → K → ℝ) (c₃ : ℝ) : Prop := ∀ x y z, |T3 t x y z| ≤ c₃ * vn x * vn y * vn z

def QuadB (f : K → K → K → K → ℝ) (c₄ : ℝ) : Prop :=
  ∀ x y z w, |F4 f x y z w| ≤ c₄ * vn x * vn y * vn z * vn w

lemma trace_mul_vecMulVec {α : Type*} [Fintype α] (M : Matrix α α ℝ) (a b : α → ℝ) :
    trace (M * vecMulVec a b) = b ⬝ᵥ (M *ᵥ a) := by
  simp only [trace, diag_apply, Matrix.mul_apply, vecMulVec_apply, dotProduct, mulVec, mul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

variable {R : Type*} [Fintype R] [DecidableEq R]

/-- `∇³f[u]`: block `r` has entries `(b, c) ↦ ∑_a ∂³_{abc} f_r u_{r,a}`. -/
def D3 (T : R → K → K → K → ℝ) (u : R × K → ℝ) : Matrix (R × K) (R × K) ℝ :=
  fun m m' => if m.1 = m'.1 then ∑ a, T m.1 a m.2 m'.2 * u (m.1, a) else 0

lemma D3_blockDiag (T : R → K → K → K → ℝ) (u : R × K → ℝ) : BlockDiag (D3 T u) := by
  intro r r' a b h; simp [D3, h]

lemma sum3_rot {A B C : Type*} [Fintype A] [Fintype B] [Fintype C] (f : A → B → C → ℝ) :
    ∑ b, ∑ c, ∑ a, f a b c = ∑ a, ∑ b, ∑ c, f a b c :=
  calc ∑ b, ∑ c, ∑ a, f a b c = ∑ b, ∑ a, ∑ c, f a b c := sum_congr rfl fun b _ => Finset.sum_comm
    _ = ∑ a, ∑ b, ∑ c, f a b c := Finset.sum_comm

lemma sum3_rot' {A B C : Type*} [Fintype A] [Fintype B] [Fintype C] (f : A → B → C → ℝ) :
    ∑ a, ∑ b, ∑ c, f a b c = ∑ c, ∑ a, ∑ b, f a b c :=
  calc ∑ a, ∑ b, ∑ c, f a b c = ∑ a, ∑ c, ∑ b, f a b c := sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ c, ∑ a, ∑ b, f a b c := Finset.sum_comm

lemma T3_single (t : K → K → K → ℝ) (a : K) (y z : K → ℝ) :
    T3 t (Pi.single a 1) y z = ∑ b, ∑ c, t a b c * y b * z c := by
  simp [T3, Pi.single_apply]

lemma F4_single3 (f : K → K → K → K → ℝ) (x y w : K → ℝ) (c : K) :
    F4 f x y (Pi.single c 1) w = ∑ a, ∑ b, ∑ d, f a b c d * x a * y b * w d := by
  simp only [F4, Pi.single_apply, mul_ite, ite_mul, mul_one, mul_zero, zero_mul]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  rw [Finset.sum_eq_single c (fun c' _ h => by simp [h]) (by simp)]
  simp

lemma dot_dblk_D3 (T : R → K → K → K → ℝ) (u : R × K → ℝ) (r : R) (z y : K → ℝ) :
    z ⬝ᵥ (dblk (D3 T u) r *ᵥ y) = T3 (T r) (blk u r) z y := by
  simp only [dotProduct, mulVec, dblk, D3, ite_true, T3, blk, mul_sum, sum_mul]
  rw [sum3_rot (fun a b c => z b * (T r a b c * u (r, a) * y c))]
  exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => sum_congr rfl fun c _ => by ring

lemma abs_T3_le {t : K → K → K → ℝ} {c₃ : ℝ} (ht : TriB t c₃) (x y z : K → ℝ) :
    |T3 t x y z| ≤ c₃ * vn x * vn y * vn z := ht x y z

/-- `‖(∇³f[u])_rr‖ ≤ c₃ |u_r|`. -/
lemma opLe_dblk_D3 {T : R → K → K → K → ℝ} {c₃ : ℝ} (hc : 0 ≤ c₃) (hT : ∀ r, TriB (T r) c₃)
    (u : R × K → ℝ) (r : R) : OpLe (dblk (D3 T u) r) (c₃ * vn (blk u r)) := by
  refine opLe_of_bilin (mul_nonneg hc (vn_nonneg _)) fun z y => ?_
  rw [dot_dblk_D3]
  have := hT r (blk u r) z y
  linarith

/-- `‖∇³f[u]‖ ≤ c₃ ‖u‖`. -/
lemma opLe_D3 {T : R → K → K → K → ℝ} {c₃ : ℝ} (hc : 0 ≤ c₃) (hT : ∀ r, TriB (T r) c₃)
    (u : R × K → ℝ) : OpLe (D3 T u) (c₃ * vn u) :=
  opLe_of_blockDiag (D3_blockDiag T u) (mul_nonneg hc (vn_nonneg _)) fun r =>
    (opLe_dblk_D3 hc hT u r).mono (mul_le_mul_of_nonneg_left (vn_blk_le u r) hc)

/-- `bᵀ ∇³f[u] a = ∑_r ∇³f_r[u_r, b_r, a_r]`. -/
lemma dot_D3 (T : R → K → K → K → ℝ) (u a b : R × K → ℝ) :
    b ⬝ᵥ (D3 T u *ᵥ a) = ∑ r, T3 (T r) (blk u r) (blk b r) (blk a r) := by
  rw [dot_eq_sum_blk]
  refine sum_congr rfl fun r _ => ?_
  rw [blk_mulVec_of_blockDiag (D3_blockDiag T u), dot_dblk_D3]

lemma D3_add (T : R → K → K → K → ℝ) (u v : R × K → ℝ) : D3 T (u + v) = D3 T u + D3 T v := by
  ext m m'; simp only [D3, Pi.add_apply, Matrix.add_apply, mul_add, sum_add_distrib]
  split_ifs <;> simp

lemma D3_smul (T : R → K → K → K → ℝ) (c : ℝ) (u : R × K → ℝ) : D3 T (c • u) = c • D3 T u := by
  ext m m'; simp only [D3, Pi.smul_apply, Matrix.smul_apply, smul_eq_mul, mul_sum]
  split_ifs
  · rw [mul_sum]; exact sum_congr rfl fun a _ => by ring
  · simp

/-- `∇³f[u]` as a linear map of `u`. -/
def D3L (T : R → K → K → K → ℝ) : (R × K → ℝ) →ₗ[ℝ] Matrix (R × K) (R × K) ℝ where
  toFun := D3 T
  map_add' := D3_add T
  map_smul' := D3_smul T

/-- `∇³f[u]` is linear in `u`: `∇³f[a] = ∑_m a_m ∇³f[e_m]`. -/
lemma D3_eq_sum (T : R → K → K → K → ℝ) (a : R × K → ℝ) :
    D3 T a = ∑ m, a m • D3 T (Pi.single m 1) := by
  have ha : a = ∑ m, a m • (Pi.single m (1 : ℝ) : R × K → ℝ) := by
    ext j; simp [Pi.single_apply]
  change D3L T a = ∑ m, a m • D3L T (Pi.single m 1)
  conv_lhs => rw [ha]
  rw [map_sum]
  simp only [map_smul]

/-- Rank-one bound for `∇³f[u, ·]`. -/
lemma abs_dot_D3_le {T : R → K → K → K → ℝ} {c₃ : ℝ} (hc : 0 ≤ c₃) (hT : ∀ r, TriB (T r) c₃)
    (u a b : R × K → ℝ) : |b ⬝ᵥ (D3 T u *ᵥ a)| ≤ c₃ * vn u * vn a * vn b := by
  rw [dot_D3]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ r, |T3 (T r) (blk u r) (blk b r) (blk a r)|
      ≤ ∑ r, c₃ * vn u * (vn (blk a r) * vn (blk b r)) := by
        refine sum_le_sum fun r _ => (hT r _ _ _).trans ?_
        have := vn_blk_le u r
        have h1 := vn_nonneg (blk a r); have h2 := vn_nonneg (blk b r)
        calc c₃ * vn (blk u r) * vn (blk b r) * vn (blk a r)
            = c₃ * vn (blk u r) * (vn (blk a r) * vn (blk b r)) := by ring
          _ ≤ c₃ * vn u * (vn (blk a r) * vn (blk b r)) := by gcongr
    _ = c₃ * vn u * ∑ r, vn (blk a r) * vn (blk b r) := by rw [mul_sum]
    _ ≤ c₃ * vn u * (vn a * vn b) :=
        mul_le_mul_of_nonneg_left (sum_vn_blk_mul_le a b) (mul_nonneg hc (vn_nonneg _))
    _ = c₃ * vn u * vn a * vn b := by ring

/-- `∇³f[u, A] = tr(∇³f[u] A)`, as a linear functional of `A`. -/
def nabla3 (T : R → K → K → K → ℝ) (u : R × K → ℝ) : Matrix (R × K) (R × K) ℝ →ₗ[ℝ] ℝ where
  toFun A := trace (D3 T u * A)
  map_add' A B := by simp [Matrix.mul_add, trace_add]
  map_smul' c A := by simp [trace_smul]

lemma nabla3_rankOne {T : R → K → K → K → ℝ} {c₃ : ℝ} (hc : 0 ≤ c₃) (hT : ∀ r, TriB (T r) c₃)
    (u a b : R × K → ℝ) : |nabla3 T u (vecMulVec a b)| ≤ c₃ * vn u * vn a * vn b := by
  change |trace (D3 T u * vecMulVec a b)| ≤ _
  rw [trace_mul_vecMulVec]
  exact abs_dot_D3_le hc hT u a b

/-- `∇³f[u, A]` for `A` with `‖A‖ ≤ c`: `≤ k c₃ √(n+p) ‖u‖ c` (blockwise; `lem:firstorder`). -/
lemma nabla3_le_blockwise {T : R → K → K → K → ℝ} {c₃ c : ℝ} (hc₃ : 0 ≤ c₃) (hc : 0 ≤ c)
    (hT : ∀ r, TriB (T r) c₃) (u : R × K → ℝ) {A : Matrix (R × K) (R × K) ℝ} (hA : OpLe A c) :
    |nabla3 T u A| ≤ Fintype.card K * c₃ * Real.sqrt (Fintype.card R) * vn u * c := by
  change |trace (D3 T u * A)| ≤ _
  rw [trace_blockDiag_mul (D3_blockDiag T u)]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ r, |trace (dblk (D3 T u) r * dblk A r)|
      ≤ ∑ r, Fintype.card K * (c₃ * vn (blk u r)) * c := sum_le_sum fun r _ =>
        abs_trace_mul_le_card (opLe_dblk_D3 hc₃ hT u r) (hA.dblk r)
          (mul_nonneg hc₃ (vn_nonneg _)) hc
    _ = Fintype.card K * c₃ * c * ∑ r, vn (blk u r) := by rw [mul_sum]; exact sum_congr rfl fun r _ => by ring
    _ ≤ Fintype.card K * c₃ * c * (Real.sqrt (Fintype.card R) * vn u) :=
        mul_le_mul_of_nonneg_left (sum_vn_blk_le u) (by positivity)
    _ = _ := by ring

/-- `∇⁴f[A, N] = ∑_r ∑ ∂⁴_{abcd} f_r A_{(r,a),(r,b)} N_{(r,c),(r,d)}`, linear in `A`. -/
def nabla4 (F : R → K → K → K → K → ℝ) (N : Matrix (R × K) (R × K) ℝ) :
    Matrix (R × K) (R × K) ℝ →ₗ[ℝ] ℝ where
  toFun A := ∑ r, ∑ a, ∑ b, ∑ c, ∑ d, F r a b c d * A (r, a) (r, b) * N (r, c) (r, d)
  map_add' A B := by
    simp only [Matrix.add_apply, mul_add, add_mul, sum_add_distrib]
  map_smul' c A := by
    simp only [Matrix.smul_apply, smul_eq_mul, RingHom.id_apply, mul_sum]
    exact sum_congr rfl fun r _ => sum_congr rfl fun a _ => sum_congr rfl fun b _ =>
      sum_congr rfl fun c' _ => sum_congr rfl fun d _ => by ring

/-- Contraction of `∇⁴f_r` with a matrix in its last two slots, through rows. -/
lemma F4_rows (f : K → K → K → K → ℝ) (x y : K → ℝ) (M : Matrix K K ℝ) :
    ∑ a, ∑ b, ∑ c, ∑ d, f a b c d * (x a * y b) * M c d =
      ∑ c, F4 f x y (Pi.single c 1) (fun d => M c d) := by
  simp only [F4_single3]
  rw [sum3_rot' (fun a b c => ∑ d, f a b c d * (x a * y b) * M c d)]
  exact sum_congr rfl fun c _ => sum_congr rfl fun a _ => sum_congr rfl fun b _ =>
    sum_congr rfl fun d _ => by ring

/-- Rank-one bound for `∇⁴f[·, N]`, with `N` symmetric and `‖N‖ ≤ ν`. -/
lemma nabla4_rankOne {F : R → K → K → K → K → ℝ} {c₄ ν : ℝ} (hc : 0 ≤ c₄) (hν : 0 ≤ ν)
    (hF : ∀ r, QuadB (F r) c₄) {N : Matrix (R × K) (R × K) ℝ} (hN : OpLe N ν) (hNs : Nᵀ = N)
    (a b : R × K → ℝ) :
    |nabla4 F N (vecMulVec a b)| ≤ (c₄ * Fintype.card K * ν) * vn a * vn b := by
  change |∑ r, ∑ a', ∑ b', ∑ c, ∑ d, F r a' b' c d * vecMulVec a b (r, a') (r, b') * N (r, c) (r, d)| ≤ _
  simp only [vecMulVec_apply]
  have hrow : ∀ r c, vn (fun d => N (r, c) (r, d)) ≤ ν := by
    intro r c
    have h1 : vn (fun d => N (r, c) (r, d)) ≤ vn (fun m => N (r, c) m) :=
      vn_blk_le (fun m => N (r, c) m) r
    rw [row_eq_col hNs (r, c)] at h1
    exact h1.trans (hN.col (r, c))
  have hr : ∀ r, |∑ a', ∑ b', ∑ c, ∑ d, F r a' b' c d * (a (r, a') * b (r, b')) * N (r, c) (r, d)|
      ≤ c₄ * Fintype.card K * ν * (vn (blk a r) * vn (blk b r)) := by
    intro r
    have := F4_rows (F r) (blk a r) (blk b r) (fun c d => N (r, c) (r, d))
    simp only [blk] at this
    rw [this]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ c, |F4 (F r) (blk a r) (blk b r) (Pi.single c 1) (fun d => N (r, c) (r, d))|
        ≤ ∑ _c : K, c₄ * vn (blk a r) * vn (blk b r) * ν := by
          refine sum_le_sum fun c _ => (hF r _ _ _ _).trans ?_
          rw [vn_single, mul_one]
          exact mul_le_mul_of_nonneg_left (hrow r c)
            (mul_nonneg (mul_nonneg hc (vn_nonneg _)) (vn_nonneg _))
      _ = _ := by simp; ring
  calc |∑ r, _| ≤ ∑ r, c₄ * Fintype.card K * ν * (vn (blk a r) * vn (blk b r)) :=
        (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun r _ => by simpa [mul_assoc] using hr r)
    _ = c₄ * Fintype.card K * ν * ∑ r, vn (blk a r) * vn (blk b r) := by rw [mul_sum]
    _ ≤ c₄ * Fintype.card K * ν * (vn a * vn b) :=
        mul_le_mul_of_nonneg_left (sum_vn_blk_mul_le a b) (by positivity)
    _ = _ := by ring

/-- `w_c = ∑_{ab} ∂³_{abc} f N_{ab}` (row-local). -/
def wv (T : R → K → K → K → ℝ) (N : Matrix (R × K) (R × K) ℝ) : R × K → ℝ :=
  fun m => ∑ a, ∑ b, T m.1 a b m.2 * N (m.1, a) (m.1, b)

/-- `‖w‖ ≤ c₃ k ν √(n+p)` for symmetric `N` with `‖N‖ ≤ ν`. -/
lemma vn_wv_le {T : R → K → K → K → ℝ} {c₃ ν : ℝ} (hc : 0 ≤ c₃) (hν : 0 ≤ ν)
    (hT : ∀ r, TriB (T r) c₃) {N : Matrix (R × K) (R × K) ℝ} (hN : OpLe N ν) (hNs : Nᵀ = N) :
    vn (wv T N) ≤ c₃ * Fintype.card K * ν * Real.sqrt (Fintype.card R) := by
  have hrow : ∀ r c, vn (fun d => N (r, c) (r, d)) ≤ ν := by
    intro r c
    have h1 : vn (fun d => N (r, c) (r, d)) ≤ vn (fun m => N (r, c) m) :=
      vn_blk_le (fun m => N (r, c) m) r
    rw [row_eq_col hNs (r, c)] at h1
    exact h1.trans (hN.col (r, c))
  set β := c₃ * Fintype.card K * ν
  have hβ : 0 ≤ β := by positivity
  -- each row block: `e ⬝ w_r = ∑_a ∇³f_r[e_a, N_{r,a,·}, e]`
  have hblk : ∀ r, vn (blk (wv T N) r) ≤ β := by
    intro r
    have hbil : ∀ e : K → ℝ, |e ⬝ᵥ blk (wv T N) r| ≤ β * vn e := by
      intro e
      have hid : e ⬝ᵥ blk (wv T N) r =
          ∑ a, T3 (T r) (Pi.single a 1) (fun b => N (r, a) (r, b)) e := by
        simp only [T3_single, dotProduct, blk, wv, mul_sum]
        rw [← sum3_rot' (fun a b c => e c * (T r a b c * N (r, a) (r, b)))]
        exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => sum_congr rfl fun c _ => by ring
      rw [hid]
      refine (abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ a, |T3 (T r) (Pi.single a 1) (fun b => N (r, a) (r, b)) e|
          ≤ ∑ _a : K, c₃ * ν * vn e := by
            refine sum_le_sum fun a _ => (hT r _ _ _).trans ?_
            rw [vn_single, mul_one]
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hrow r a) hc) (vn_nonneg e)
        _ = β * vn e := by simp [β]; ring
    have h := hbil (blk (wv T N) r)
    rw [abs_of_nonneg (dot_self_nonneg _), ← vn_sq] at h
    rcases (vn_nonneg (blk (wv T N) r)).lt_or_eq with hpos | hzero
    · nlinarith
    · rw [← hzero]; exact hβ
  have hsq : vn (wv T N) ^ 2 ≤ (β * Real.sqrt (Fintype.card R)) ^ 2 := by
    rw [← sum_vn_blk_sq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    calc ∑ r, vn (blk (wv T N) r) ^ 2 ≤ ∑ _r : R, β ^ 2 :=
          sum_le_sum fun r _ => pow_le_pow_left₀ (vn_nonneg _) (hblk r) 2
      _ = β ^ 2 * Fintype.card R := by simp; ring
  exact (pow_le_pow_iff_left₀ (vn_nonneg _) (by positivity) two_ne_zero).mp hsq

/-- `𝒯(A) = ∑_{cd} A_cd tr(∂_c∇²f H⁻¹ ∂_d∇²f N)`, linear in `A`; here `∂_c ∇²f = ∇³f[e_c]`. -/
def calT (T : R → K → K → K → ℝ) (G N : Matrix (R × K) (R × K) ℝ) :
    Matrix (R × K) (R × K) ℝ →ₗ[ℝ] ℝ where
  toFun A := ∑ c, ∑ d, A c d * trace (D3 T (Pi.single c 1) * G * D3 T (Pi.single d 1) * N)
  map_add' A B := by simp only [Matrix.add_apply, add_mul, sum_add_distrib]
  map_smul' c A := by
    simp only [Matrix.smul_apply, smul_eq_mul, RingHom.id_apply, mul_sum]
    exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by ring

lemma calT_rankOne_eq (T : R → K → K → K → ℝ) (G N : Matrix (R × K) (R × K) ℝ) (a b) :
    calT T G N (vecMulVec a b) = trace (D3 T a * G * D3 T b * N) := by
  change ∑ c, ∑ d, vecMulVec a b c d * trace (D3 T (Pi.single c 1) * G * D3 T (Pi.single d 1) * N) = _
  conv_rhs => rw [D3_eq_sum T a, D3_eq_sum T b]
  simp only [Finset.sum_mul, Finset.mul_sum, Matrix.smul_mul, Matrix.mul_smul, trace_sum,
    trace_smul, smul_eq_mul, vecMulVec_apply]
  conv_rhs => rw [Finset.sum_comm]
  exact sum_congr rfl fun c _ => sum_congr rfl fun d _ => by ring

lemma froSq_D3_le {T : R → K → K → K → ℝ} {c₃ : ℝ} (hc : 0 ≤ c₃) (hT : ∀ r, TriB (T r) c₃)
    (u : R × K → ℝ) : froSq (D3 T u) ≤ Fintype.card K * c₃ ^ 2 * vn u ^ 2 := by
  rw [froSq_blockDiag (D3_blockDiag T u), ← sum_vn_blk_sq, mul_sum]
  refine sum_le_sum fun r _ => (froSq_le_card (opLe_dblk_D3 hc hT u r)).trans (le_of_eq ?_)
  ring

/-- Rank-one bound for `𝒯`: `|𝒯(a bᵀ)| ≤ k c₃² ν |a||b| / μ` (symmetric `G`, `N`). -/
lemma calT_rankOne {T : R → K → K → K → ℝ} {c₃ μ ν : ℝ} (hc : 0 ≤ c₃) (hμ : 0 < μ) (hν : 0 ≤ ν)
    (hT : ∀ r, TriB (T r) c₃) {G N : Matrix (R × K) (R × K) ℝ} (hG : OpLe G μ⁻¹) (hGs : Gᵀ = G)
    (hN : OpLe N ν) (hNs : Nᵀ = N) (a b : R × K → ℝ) :
    |calT T G N (vecMulVec a b)| ≤ (Fintype.card K * c₃ ^ 2 * ν * μ⁻¹) * vn a * vn b := by
  rw [calT_rankOne_eq, Matrix.mul_assoc (D3 T a * G)]
  refine (abs_trace_mul_le _ _).trans ?_
  have hμ' : 0 ≤ μ⁻¹ := inv_nonneg.mpr hμ.le
  have h1 : froSq (D3 T a * G) ≤ μ⁻¹ ^ 2 * (Fintype.card K * c₃ ^ 2 * vn a ^ 2) :=
    (froSq_mul_le_right hG hμ' hGs _).trans
      (mul_le_mul_of_nonneg_left (froSq_D3_le hc hT a) (sq_nonneg _))
  have h2 : froSq (D3 T b * N) ≤ ν ^ 2 * (Fintype.card K * c₃ ^ 2 * vn b ^ 2) :=
    (froSq_mul_le_right hN hν hNs _).trans
      (mul_le_mul_of_nonneg_left (froSq_D3_le hc hT b) (sq_nonneg _))
  have hk : (0:ℝ) ≤ Fintype.card K := Nat.cast_nonneg _
  have e1 : Real.sqrt (μ⁻¹ ^ 2 * (Fintype.card K * c₃ ^ 2 * vn a ^ 2)) =
      μ⁻¹ * Real.sqrt (Fintype.card K) * c₃ * vn a := by
    rw [show μ⁻¹ ^ 2 * (Fintype.card K * c₃ ^ 2 * vn a ^ 2) =
      (μ⁻¹ * c₃ * vn a) ^ 2 * Fintype.card K by ring, Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq (by have := vn_nonneg a; positivity)]
    ring
  have e2 : Real.sqrt (ν ^ 2 * (Fintype.card K * c₃ ^ 2 * vn b ^ 2)) =
      ν * Real.sqrt (Fintype.card K) * c₃ * vn b := by
    rw [show ν ^ 2 * (Fintype.card K * c₃ ^ 2 * vn b ^ 2) =
      (ν * c₃ * vn b) ^ 2 * Fintype.card K by ring, Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq (by have := vn_nonneg b; positivity)]
    ring
  calc Real.sqrt (froSq (D3 T a * G)) * Real.sqrt (froSq (D3 T b * N))
      ≤ Real.sqrt (μ⁻¹ ^ 2 * (Fintype.card K * c₃ ^ 2 * vn a ^ 2)) *
          Real.sqrt (ν ^ 2 * (Fintype.card K * c₃ ^ 2 * vn b ^ 2)) :=
        mul_le_mul (Real.sqrt_le_sqrt h1) (Real.sqrt_le_sqrt h2) (Real.sqrt_nonneg _)
          (Real.sqrt_nonneg _)
    _ = (Real.sqrt (Fintype.card K) * Real.sqrt (Fintype.card K)) * c₃ ^ 2 * ν * μ⁻¹ *
          vn a * vn b := by rw [e1, e2]; ring
    _ = _ := by rw [Real.mul_self_sqrt hk]

end FrozenCGMT.Est
