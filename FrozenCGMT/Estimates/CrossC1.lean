/-
The crossing term `C_1 = p⁻¹ ∑_{ij} tr(∇³f[q_ij] N E_ij H⁻¹)` of `prop:O2`, `q_ij = H⁻¹ E_ij x`, and its
bound (proof of `lem:crossing`, "The term `C_1`").

As in the paper, `q_ij = H⁻¹_{·L_i} ρ_j + H⁻¹_{·R_j} ℓ_i` splits `C_1` into four sums `P₁, …, P₄`. In each
one, a row index (`j` or `i`) enters through exactly two factors and is summed first. That sum produces
`H⁻¹ z` or `N z`, where `z` is an `L`- or `R`-column of `x` placed in a given column.
The result is `|C_1| ≤ 2 c₃ ν (n+p) k^{3/2} ‖x‖ / (p μ²)`, with `ν ≥ ‖N‖`.
-/
import FrozenCGMT.Estimates.Tensors

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

open Matrix Finset

namespace FrozenCGMT.Est

variable {ι κ K : Type*} [Fintype ι] [Fintype κ] [Fintype K]
  [DecidableEq ι] [DecidableEq κ] [DecidableEq K]

local notation "Ix" => (ι ⊕ κ) × K

/-- `E_ij`: `I_k` in the blocks `(L_i, R_j)` and `(R_j, L_i)`. -/
def Emat (i : ι) (j : κ) : Matrix Ix Ix ℝ
  | (Sum.inl i', a), (Sum.inr j', b) => if i' = i ∧ j' = j ∧ a = b then 1 else 0
  | (Sum.inr j', a), (Sum.inl i', b) => if i' = i ∧ j' = j ∧ a = b then 1 else 0
  | (Sum.inl _, _), (Sum.inl _, _) => 0
  | (Sum.inr _, _), (Sum.inr _, _) => 0

/-- `C_1 = p⁻¹ ∑_{ij} tr(∇³f[q_ij] N E_ij H⁻¹)` with `q_ij = H⁻¹ E_ij x`. -/
noncomputable def C1 (p : ℝ) (T : (ι ⊕ κ) → K → K → K → ℝ) (G N : Matrix Ix Ix ℝ) (x : Ix → ℝ) : ℝ :=
  p⁻¹ * ∑ i, ∑ j, trace (D3 T (G *ᵥ (Emat i j *ᵥ x)) * N * Emat i j * G)

/-- The trilinear form `Θ(u,v,w) = ∑_r ∇³f_r[u_r, v_r, w_r]`. -/
def Θ (T : (ι ⊕ κ) → K → K → K → ℝ) (u v w : Ix → ℝ) : ℝ :=
  ∑ r, T3 (T r) (blk u r) (blk v r) (blk w r)

section Linearity

variable (T : (ι ⊕ κ) → K → K → K → ℝ)

lemma T3_add1 (t : K → K → K → ℝ) (x x' y z : K → ℝ) : T3 t (x + x') y z = T3 t x y z + T3 t x' y z := by
  simp only [T3, Pi.add_apply, mul_add, add_mul, sum_add_distrib]
lemma T3_add2 (t : K → K → K → ℝ) (x y y' z : K → ℝ) : T3 t x (y + y') z = T3 t x y z + T3 t x y' z := by
  simp only [T3, Pi.add_apply, mul_add, add_mul, sum_add_distrib]
lemma T3_add3 (t : K → K → K → ℝ) (x y z z' : K → ℝ) : T3 t x y (z + z') = T3 t x y z + T3 t x y z' := by
  simp only [T3, Pi.add_apply, mul_add, add_mul, sum_add_distrib]
lemma T3_smul1 (t : K → K → K → ℝ) (c : ℝ) (x y z : K → ℝ) : T3 t (c • x) y z = c * T3 t x y z := by
  simp only [T3, Pi.smul_apply, smul_eq_mul, mul_sum]
  exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => sum_congr rfl fun d _ => by ring
lemma T3_smul2 (t : K → K → K → ℝ) (c : ℝ) (x y z : K → ℝ) : T3 t x (c • y) z = c * T3 t x y z := by
  simp only [T3, Pi.smul_apply, smul_eq_mul, mul_sum]
  exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => sum_congr rfl fun d _ => by ring
lemma T3_smul3 (t : K → K → K → ℝ) (c : ℝ) (x y z : K → ℝ) : T3 t x y (c • z) = c * T3 t x y z := by
  simp only [T3, Pi.smul_apply, smul_eq_mul, mul_sum]
  exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => sum_congr rfl fun d _ => by ring

/-- `Θ` as a linear map in the first slot. -/
def Θ1 (v w : Ix → ℝ) : (Ix → ℝ) →ₗ[ℝ] ℝ where
  toFun u := Θ T u v w
  map_add' u u' := by
    simp only [Θ, ← sum_add_distrib]
    exact sum_congr rfl fun r _ => T3_add1 _ _ _ _ _
  map_smul' c u := by
    simp only [Θ, RingHom.id_apply, smul_eq_mul, mul_sum]
    exact sum_congr rfl fun r _ => T3_smul1 _ c _ _ _

def Θ2 (u w : Ix → ℝ) : (Ix → ℝ) →ₗ[ℝ] ℝ where
  toFun v := Θ T u v w
  map_add' v v' := by
    simp only [Θ, ← sum_add_distrib]
    exact sum_congr rfl fun r _ => T3_add2 _ _ _ _ _
  map_smul' c v := by
    simp only [Θ, RingHom.id_apply, smul_eq_mul, mul_sum]
    exact sum_congr rfl fun r _ => T3_smul2 _ c _ _ _

def Θ3 (u v : Ix → ℝ) : (Ix → ℝ) →ₗ[ℝ] ℝ where
  toFun w := Θ T u v w
  map_add' w w' := by
    simp only [Θ, ← sum_add_distrib]
    exact sum_congr rfl fun r _ => T3_add3 _ _ _ _ _
  map_smul' c w := by
    simp only [Θ, RingHom.id_apply, smul_eq_mul, mul_sum]
    exact sum_congr rfl fun r _ => T3_smul3 _ c _ _ _

lemma Θ_sum1 {α : Type*} (s : Finset α) (c : α → ℝ) (u : α → Ix → ℝ) (v w : Ix → ℝ) :
    Θ T (∑ j ∈ s, c j • u j) v w = ∑ j ∈ s, c j * Θ T (u j) v w := by
  change Θ1 T v w _ = ∑ j ∈ s, c j * Θ1 T v w (u j)
  simp [map_sum, map_smul]

lemma Θ_sum2 {α : Type*} (s : Finset α) (c : α → ℝ) (u w : Ix → ℝ) (v : α → Ix → ℝ) :
    Θ T u (∑ j ∈ s, c j • v j) w = ∑ j ∈ s, c j * Θ T u (v j) w := by
  change Θ2 T u w _ = ∑ j ∈ s, c j * Θ2 T u w (v j)
  simp [map_sum, map_smul]

lemma Θ_sum3 {α : Type*} (s : Finset α) (c : α → ℝ) (u v : Ix → ℝ) (w : α → Ix → ℝ) :
    Θ T u v (∑ j ∈ s, c j • w j) = ∑ j ∈ s, c j * Θ T u v (w j) := by
  change Θ3 T u v _ = ∑ j ∈ s, c j * Θ3 T u v (w j)
  simp [map_sum, map_smul]

lemma Θ_add1 (u u' v w : Ix → ℝ) : Θ T (u + u') v w = Θ T u v w + Θ T u' v w :=
  (Θ1 T v w).map_add u u'

end Linearity

lemma abs_Θ_le {T : (ι ⊕ κ) → K → K → K → ℝ} {c₃ : ℝ} (hc : 0 ≤ c₃) (hT : ∀ r, TriB (T r) c₃)
    (u v w : Ix → ℝ) : |Θ T u v w| ≤ c₃ * vn u * vn v * vn w := by
  unfold Θ
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ r, |T3 (T r) (blk u r) (blk v r) (blk w r)|
      ≤ ∑ r, c₃ * vn v * (vn (blk u r) * vn (blk w r)) := by
        refine sum_le_sum fun r _ => (hT r _ _ _).trans ?_
        have := vn_blk_le v r
        have h1 := vn_nonneg (blk u r); have h2 := vn_nonneg (blk w r)
        calc c₃ * vn (blk u r) * vn (blk v r) * vn (blk w r)
            = c₃ * vn (blk v r) * (vn (blk u r) * vn (blk w r)) := by ring
          _ ≤ c₃ * vn v * (vn (blk u r) * vn (blk w r)) := by gcongr
    _ = c₃ * vn v * ∑ r, vn (blk u r) * vn (blk w r) := by rw [mul_sum]
    _ ≤ c₃ * vn v * (vn u * vn w) :=
        mul_le_mul_of_nonneg_left (sum_vn_blk_mul_le u w) (mul_nonneg hc (vn_nonneg _))
    _ = _ := by ring

section Emat
variable (i : ι) (j : κ)
@[simp] lemma Emat_ll (i' i'' : ι) (a b : K) : Emat i j (Sum.inl i', a) (Sum.inl i'', b) = 0 := rfl
@[simp] lemma Emat_rr (j' j'' : κ) (a b : K) : Emat i j (Sum.inr j', a) (Sum.inr j'', b) = 0 := rfl
@[simp] lemma Emat_lr (i' : ι) (j' : κ) (a b : K) :
    Emat i j (Sum.inl i', a) (Sum.inr j', b) = if i' = i ∧ j' = j ∧ a = b then 1 else 0 := rfl
@[simp] lemma Emat_rl (i' : ι) (j' : κ) (a b : K) :
    Emat i j (Sum.inr j', a) (Sum.inl i', b) = if i' = i ∧ j' = j ∧ a = b then 1 else 0 := rfl
end Emat

/-! ### Step A: `tr(M E_ij)` -/

lemma trace_mul_Emat (M : Matrix Ix Ix ℝ) (i : ι) (j : κ) :
    trace (M * Emat i j) = ∑ a, (M (Sum.inr j, a) (Sum.inl i, a) + M (Sum.inl i, a) (Sum.inr j, a)) := by
  simp only [trace, diag_apply, Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_sum_type,
    Emat_ll, Emat_rr, Emat_lr, Emat_rl, mul_zero, sum_const_zero, add_zero, zero_add]
  simp only [mul_ite, mul_one, mul_zero, ite_and]
  rw [sum_add_distrib, add_comm]
  congr 1
  · refine (Fintype.sum_eq_single j (fun x hx => by simp [hx])).trans ?_
    refine sum_congr rfl fun a _ => ?_
    refine (Fintype.sum_eq_single i (fun x hx => by simp [hx])).trans ?_
    refine (Fintype.sum_eq_single a (fun x hx => by simp [hx])).trans ?_
    simp
  · refine (Fintype.sum_eq_single i (fun x hx => by simp [hx])).trans ?_
    refine sum_congr rfl fun a _ => ?_
    refine (Fintype.sum_eq_single j (fun x hx => by simp [hx])).trans ?_
    refine (Fintype.sum_eq_single a (fun x hx => by simp [hx])).trans ?_
    simp

/-! ### Step B: columns, `q_ij`, and the entries of `H⁻¹ ∇³f[q] N` -/

/-- Column `m` of `A`. -/
def col (A : Matrix Ix Ix ℝ) (m : Ix) : Ix → ℝ := fun y => A y m

lemma col_eq (A : Matrix Ix Ix ℝ) (m : Ix) : col A m = A *ᵥ Pi.single m 1 := by
  ext y; simp [col, mulVec, dotProduct, Pi.single_apply]

lemma vn_col {A : Matrix Ix Ix ℝ} {c : ℝ} (hA : OpLe A c) (m : Ix) : vn (col A m) ≤ c := by
  rw [col_eq]; exact hA.col m

lemma mulVec_eq_sum_col (A : Matrix Ix Ix ℝ) (v : Ix → ℝ) : A *ᵥ v = ∑ m, v m • col A m := by
  ext y; simp [mulVec, dotProduct, col, Finset.sum_apply, mul_comm]

lemma entry_GDN {G N D : Matrix Ix Ix ℝ} (hG : Gᵀ = G) (m m' : Ix) :
    (G * D * N) m m' = col G m ⬝ᵥ (D *ᵥ col N m') := by
  simp only [Matrix.mul_apply, col, dotProduct, mulVec, sum_mul, mul_sum]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun y _ => sum_congr rfl fun z _ => ?_
  have := congrFun (congrFun hG m) y
  simp only [transpose_apply] at this
  rw [this]; ring

lemma Emat_mulVec_inl (i : ι) (j : κ) (x : Ix → ℝ) (i' : ι) (a : K) :
    (Emat i j *ᵥ x) (Sum.inl i', a) = if i' = i then x (Sum.inr j, a) else 0 := by
  simp only [mulVec, dotProduct, Fintype.sum_prod_type, Fintype.sum_sum_type, Emat_ll, Emat_lr,
    zero_mul, sum_const_zero, zero_add]
  split_ifs with h
  · subst h
    refine (Fintype.sum_eq_single j (fun y hy => by simp [hy])).trans ?_
    refine (Fintype.sum_eq_single a (fun y hy => by simp [hy, Ne.symm hy])).trans ?_
    simp
  · simp [h]

lemma Emat_mulVec_inr (i : ι) (j : κ) (x : Ix → ℝ) (j' : κ) (a : K) :
    (Emat i j *ᵥ x) (Sum.inr j', a) = if j' = j then x (Sum.inl i, a) else 0 := by
  simp only [mulVec, dotProduct, Fintype.sum_prod_type, Fintype.sum_sum_type, Emat_rr, Emat_rl,
    zero_mul, sum_const_zero, add_zero]
  split_ifs with h
  · subst h
    refine (Fintype.sum_eq_single i (fun y hy => by simp [hy])).trans ?_
    refine (Fintype.sum_eq_single a (fun y hy => by simp [hy, Ne.symm hy])).trans ?_
    simp
  · simp [h]

/-- `q_ij = H⁻¹ E_ij x = H⁻¹_{·L_i} ρ_j + H⁻¹_{·R_j} ℓ_i`. -/
lemma q_eq (G : Matrix Ix Ix ℝ) (i : ι) (j : κ) (x : Ix → ℝ) : G *ᵥ (Emat i j *ᵥ x) =
    ∑ b, x (Sum.inr j, b) • col G (Sum.inl i, b) + ∑ b, x (Sum.inl i, b) • col G (Sum.inr j, b) := by
  rw [mulVec_eq_sum_col, Fintype.sum_prod_type, Fintype.sum_sum_type]
  simp only [Emat_mulVec_inl, Emat_mulVec_inr, ite_smul, zero_smul]
  congr 1
  · refine (Fintype.sum_eq_single i (fun y hy => by simp [hy])).trans ?_; simp
  · refine (Fintype.sum_eq_single j (fun y hy => by simp [hy])).trans ?_; simp

lemma mulVec_pR (A : Matrix Ix Ix ℝ) (w : Ix → ℝ) (b a : K) :
    A *ᵥ pR w b a = ∑ j, w (Sum.inr j, b) • col A (Sum.inr j, a) := by
  rw [mulVec_eq_sum_col, Fintype.sum_prod_type, Fintype.sum_sum_type]
  simp only [pR, zero_smul, sum_const_zero, zero_add, ite_smul]
  refine sum_congr rfl fun j _ => ?_
  refine (Fintype.sum_eq_single a (fun y hy => by simp [hy])).trans ?_
  simp

lemma mulVec_pL (A : Matrix Ix Ix ℝ) (w : Ix → ℝ) (b a : K) :
    A *ᵥ pL w b a = ∑ i, w (Sum.inl i, b) • col A (Sum.inl i, a) := by
  rw [mulVec_eq_sum_col, Fintype.sum_prod_type, Fintype.sum_sum_type]
  simp only [pL, zero_smul, sum_const_zero, add_zero, ite_smul]
  refine sum_congr rfl fun i _ => ?_
  refine (Fintype.sum_eq_single a (fun y hy => by simp [hy])).trans ?_
  simp

lemma C1_term {G N : Matrix Ix Ix ℝ} (hG : Gᵀ = G) (T : (ι ⊕ κ) → K → K → K → ℝ) (x : Ix → ℝ)
    (i : ι) (j : κ) :
    trace (D3 T (G *ᵥ (Emat i j *ᵥ x)) * N * Emat i j * G) =
      ∑ a, (Θ T (G *ᵥ (Emat i j *ᵥ x)) (col G (Sum.inr j, a)) (col N (Sum.inl i, a)) +
            Θ T (G *ᵥ (Emat i j *ᵥ x)) (col G (Sum.inl i, a)) (col N (Sum.inr j, a))) := by
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← Matrix.mul_assoc, trace_mul_Emat]
  simp only [entry_GDN hG, dot_D3]
  rfl

/-! ### Step C: summing the shared row index first -/

/-- **The identity behind the `C_1` estimate**: `C_1 = p⁻¹ (P₁ + P₃ + P₂ + P₄)`. -/
theorem C1_eq {G N : Matrix Ix Ix ℝ} (hG : Gᵀ = G) (p : ℝ) (T : (ι ⊕ κ) → K → K → K → ℝ)
    (x : Ix → ℝ) :
    C1 p T G N x = p⁻¹ *
      ((∑ i, ∑ a, ∑ b, Θ T (col G (Sum.inl i, b)) (G *ᵥ pR x b a) (col N (Sum.inl i, a)) +
        ∑ j, ∑ a, ∑ b, Θ T (col G (Sum.inr j, b)) (col G (Sum.inr j, a)) (N *ᵥ pL x b a)) +
       (∑ i, ∑ a, ∑ b, Θ T (col G (Sum.inl i, b)) (col G (Sum.inl i, a)) (N *ᵥ pR x b a) +
        ∑ j, ∑ a, ∑ b, Θ T (col G (Sum.inr j, b)) (G *ᵥ pL x b a) (col N (Sum.inr j, a)))) := by
  unfold C1
  congr 1
  simp only [C1_term hG]
  simp only [q_eq, Θ_add1, Θ_sum1, sum_add_distrib]
  simp only [mulVec_pR, mulVec_pL, Θ_sum2, Θ_sum3]
  congr 1 <;> congr 1
  · exact sum_congr rfl fun i _ => (sum3_rot _).symm
  · rw [Finset.sum_comm]
    exact sum_congr rfl fun j _ => (sum3_rot _).symm
  · exact sum_congr rfl fun i _ => (sum3_rot _).symm
  · rw [Finset.sum_comm]
    exact sum_congr rfl fun j _ => (sum3_rot _).symm

/-! ### Step D: the bound -/

lemma abs_Θ_le' {T : (ι ⊕ κ) → K → K → K → ℝ} {c₃ : ℝ} (hc : 0 ≤ c₃) (hT : ∀ r, TriB (T r) c₃)
    {u v w : Ix → ℝ} {cu cv cw : ℝ} (hu : vn u ≤ cu) (hv : vn v ≤ cv) (hw : vn w ≤ cw) :
    |Θ T u v w| ≤ c₃ * cu * cv * cw := by
  refine (abs_Θ_le hc hT u v w).trans ?_
  have hcu : 0 ≤ cu := (vn_nonneg u).trans hu
  have hcv : 0 ≤ cv := (vn_nonneg v).trans hv
  exact mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hu hc) hv (vn_nonneg _)
    (mul_nonneg hc hcu)) hw (vn_nonneg _) (mul_nonneg (mul_nonneg hc hcu) hcv)

lemma triple_le {S : Type*} [Fintype S] (F : S → K → K → ℝ) (c : K → ℝ) {B X : ℝ} (hB : 0 ≤ B)
    (h : ∀ s a b, |F s a b| ≤ B * c b) (hc : ∑ b, c b ≤ Real.sqrt (Fintype.card K) * X) :
    |∑ s, ∑ a, ∑ b, F s a b| ≤
      Fintype.card S * (Fintype.card K * Real.sqrt (Fintype.card K)) * (B * X) := by
  calc |∑ s, ∑ a, ∑ b, F s a b| ≤ ∑ s, ∑ a, ∑ b, |F s a b| := by
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun s _ => ?_)
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun a _ => ?_)
        exact abs_sum_le_sum_abs _ _
    _ ≤ ∑ _s : S, ∑ _a : K, B * (Real.sqrt (Fintype.card K) * X) := by
        refine sum_le_sum fun s _ => sum_le_sum fun a _ => ?_
        calc ∑ b, |F s a b| ≤ ∑ b, B * c b := sum_le_sum fun b _ => h s a b
          _ = B * ∑ b, c b := by rw [mul_sum]
          _ ≤ B * (Real.sqrt (Fintype.card K) * X) := mul_le_mul_of_nonneg_left hc hB
    _ = _ := by simp only [sum_const, card_univ, nsmul_eq_mul]; ring

/-- **The `C_1` bound of `lem:crossing`**: for symmetric `H⁻¹ = G` with `‖G‖ ≤ 1/μ` and `‖N‖ ≤ ν`,
`|C_1| ≤ 2 (n+p) k^{3/2} c₃ ν ‖x‖ / (p μ²)`. With `ν ≤ π₀/(nμ²)` this is `O(‖x‖/p)`. -/
theorem C1_le {p c₃ μ ν : ℝ} (hp : 0 < p) (hc : 0 ≤ c₃) (hμ : 0 < μ) (hν : 0 ≤ ν)
    {T : (ι ⊕ κ) → K → K → K → ℝ} (hT : ∀ r, TriB (T r) c₃)
    {G N : Matrix Ix Ix ℝ} (hG : OpLe G μ⁻¹) (hGs : Gᵀ = G) (hN : OpLe N ν) (x : Ix → ℝ) :
    |C1 p T G N x| ≤ 2 * (Fintype.card ι + Fintype.card κ) *
      (Fintype.card K * Real.sqrt (Fintype.card K)) * (c₃ * μ⁻¹ ^ 2 * ν) * vn x / p := by
  have hμ' : 0 ≤ μ⁻¹ := inv_nonneg.mpr hμ.le
  set B := c₃ * μ⁻¹ ^ 2 * ν
  have hB : 0 ≤ B := by positivity
  have hGR : ∀ b a, vn (G *ᵥ pR x b a) ≤ μ⁻¹ * vn (cR x b) := fun b a => by
    simpa [vn_pR] using hG (pR x b a)
  have hGL : ∀ b a, vn (G *ᵥ pL x b a) ≤ μ⁻¹ * vn (cL x b) := fun b a => by
    simpa [vn_pL] using hG (pL x b a)
  have hNR : ∀ b a, vn (N *ᵥ pR x b a) ≤ ν * vn (cR x b) := fun b a => by
    simpa [vn_pR] using hN (pR x b a)
  have hNL : ∀ b a, vn (N *ᵥ pL x b a) ≤ ν * vn (cL x b) := fun b a => by
    simpa [vn_pL] using hN (pL x b a)
  have e1 : ∀ t : ℝ, c₃ * μ⁻¹ * (μ⁻¹ * t) * ν = B * t := fun t => by simp only [B]; ring
  have e2 : ∀ t : ℝ, c₃ * μ⁻¹ * μ⁻¹ * (ν * t) = B * t := fun t => by simp only [B]; ring
  have h1 := triple_le (S := ι) (fun i a b => Θ T (col G (Sum.inl i, b)) (G *ᵥ pR x b a)
      (col N (Sum.inl i, a))) (fun b => vn (cR x b)) hB
    (fun i a b => (abs_Θ_le' hc hT (vn_col hG _) (hGR b a) (vn_col hN _)).trans (e1 _).le)
    (sum_vn_cR_le x)
  have h3 := triple_le (S := κ) (fun j a b => Θ T (col G (Sum.inr j, b)) (col G (Sum.inr j, a))
      (N *ᵥ pL x b a)) (fun b => vn (cL x b)) hB
    (fun j a b => (abs_Θ_le' hc hT (vn_col hG _) (vn_col hG _) (hNL b a)).trans (e2 _).le)
    (sum_vn_cL_le x)
  have h2 := triple_le (S := ι) (fun i a b => Θ T (col G (Sum.inl i, b)) (col G (Sum.inl i, a))
      (N *ᵥ pR x b a)) (fun b => vn (cR x b)) hB
    (fun i a b => (abs_Θ_le' hc hT (vn_col hG _) (vn_col hG _) (hNR b a)).trans (e2 _).le)
    (sum_vn_cR_le x)
  have h4 := triple_le (S := κ) (fun j a b => Θ T (col G (Sum.inr j, b)) (G *ᵥ pL x b a)
      (col N (Sum.inr j, a))) (fun b => vn (cL x b)) hB
    (fun j a b => (abs_Θ_le' hc hT (vn_col hG _) (hGL b a) (vn_col hN _)).trans (e1 _).le)
    (sum_vn_cL_le x)
  rw [C1_eq hGs, abs_mul, abs_inv, abs_of_pos hp]
  have hsum := (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add h1 h3))
    ((abs_add_le _ _).trans (add_le_add h2 h4)))
  calc p⁻¹ * |_| ≤ p⁻¹ * _ := mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hp.le)
    _ = _ := by ring

end FrozenCGMT.Est
