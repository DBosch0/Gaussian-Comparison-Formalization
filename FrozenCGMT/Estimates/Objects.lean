/-
The objects of `lem:crossing` / `lem:firstorder`, defined as in Paper I, and the generic decompositions
that bound them.

Coordinates are `(ι ⊕ κ) × K`: `inl i` is the `L`-row `i ≤ n`, `inr j` the `R`-row `j ≤ p`, and `K` the
`k` columns. `x` is the saddle point, `G = H⁻¹`.

* `Rmat p x` is `𝓡` of `lem:structure` (ii): `(𝓡)_{L_i R_j} = p⁻¹ ρ_j ℓ_iᵀ`, symmetric.
* `Somat p A` is `𝒮_o[A]` of `lem:structure` (i): `(𝒮_o[A])_{L_i R_j} = p⁻¹ A_{R_j L_i}`, and symmetrically.
* `T3`, `D3 T u` (`= ∇³f[u]`), `nabla3`, `nabla4`, `wv` (`w`), `calT` (`𝒯`), `Emat` (`E_ij`), `C1`.

Generic lemmas:
* `Rmat_decomp`: `𝓡 = p⁻¹ ∑_{a,b} (y_{ab} z_{ab}ᵀ + z_{ab} y_{ab}ᵀ)`, with `y_{ab} = L_{·b} ⊗ e_a` and `z_{ab} = R_{·a} ⊗ e_b`;
* `phi_R_le`, `phi_GRG_le`: a linear functional with `|φ(a bᵀ)| ≤ K |a||b|` satisfies
  `|φ(𝓡)| ≤ 2Kk‖x‖²/p` and `|φ(H⁻¹𝓡H⁻¹)| ≤ 2Kk‖x‖²/(pμ²)` (this replaces the trace-norm bound
  `‖A_𝓡‖_* ≤ 2k²‖𝓡‖/μ²`);
* `phi_col_le`: the same functional satisfies `|φ(A)| ≤ K d ‖A‖` (column decomposition);
* `Somat_bilin`: `|uᵀ 𝒮_o[A] v| ≤ 2k‖A‖|u||v|/p` (`lem:structure` (i), used only in this bilinear form).
-/
import FrozenCGMT.Estimates.Basic

open Matrix Finset

namespace FrozenCGMT.Est

variable {ι κ K : Type*} [Fintype ι] [Fintype κ] [Fintype K]
  [DecidableEq ι] [DecidableEq κ] [DecidableEq K]

/-! ### Column placements -/

/-- `L`-column `src` of `w`, placed in column `dst` (zero on `R`-rows). -/
def pL (w : (ι ⊕ κ) × K → ℝ) (src dst : K) : (ι ⊕ κ) × K → ℝ
  | (Sum.inl i, c) => if c = dst then w (Sum.inl i, src) else 0
  | (Sum.inr _, _) => 0

/-- `R`-column `src` of `w`, placed in column `dst` (zero on `L`-rows). -/
def pR (w : (ι ⊕ κ) × K → ℝ) (src dst : K) : (ι ⊕ κ) × K → ℝ
  | (Sum.inl _, _) => 0
  | (Sum.inr j, c) => if c = dst then w (Sum.inr j, src) else 0

/-- The `L`-column `b` of `w` (a vector in `ℝⁿ`). -/
def cL (w : (ι ⊕ κ) × K → ℝ) (b : K) : ι → ℝ := fun i => w (Sum.inl i, b)

/-- The `R`-column `b` of `w` (a vector in `ℝᵖ`). -/
def cR (w : (ι ⊕ κ) × K → ℝ) (b : K) : κ → ℝ := fun j => w (Sum.inr j, b)

lemma vn_pL (w : (ι ⊕ κ) × K → ℝ) (src dst : K) : vn (pL w src dst) = vn (cL w src) := by
  rw [vn_eq_sqrt, vn_eq_sqrt]
  congr 1
  simp only [Fintype.sum_prod_type, Fintype.sum_sum_type, pL, cL]
  simp

lemma vn_pR (w : (ι ⊕ κ) × K → ℝ) (src dst : K) : vn (pR w src dst) = vn (cR w src) := by
  rw [vn_eq_sqrt, vn_eq_sqrt]
  congr 1
  simp only [Fintype.sum_prod_type, Fintype.sum_sum_type, pR, cR]
  simp

lemma sum_vn_c_sq (w : (ι ⊕ κ) × K → ℝ) :
    ∑ b, vn (cL w b) ^ 2 + ∑ b, vn (cR w b) ^ 2 = vn w ^ 2 := by
  simp only [vn_sq', cL, cR, Fintype.sum_prod_type, Fintype.sum_sum_type]
  congr 1 <;> exact Finset.sum_comm

lemma sum_vn_cL_le (w : (ι ⊕ κ) × K → ℝ) :
    ∑ b, vn (cL w b) ≤ Real.sqrt (Fintype.card K) * vn w := by
  have h := sum_abs_le_sqrt_card univ (fun b => vn (cL w b))
  simp only [abs_of_nonneg (vn_nonneg _), card_univ] at h
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _))
  rw [← Real.sqrt_sq (vn_nonneg w)]
  apply Real.sqrt_le_sqrt
  rw [← sum_vn_c_sq]
  linarith [sum_nonneg fun b (_ : b ∈ univ) => sq_nonneg (vn (cR w b))]

lemma sum_vn_cR_le (w : (ι ⊕ κ) × K → ℝ) :
    ∑ b, vn (cR w b) ≤ Real.sqrt (Fintype.card K) * vn w := by
  have h := sum_abs_le_sqrt_card univ (fun b => vn (cR w b))
  simp only [abs_of_nonneg (vn_nonneg _), card_univ] at h
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _))
  rw [← Real.sqrt_sq (vn_nonneg w)]
  apply Real.sqrt_le_sqrt
  rw [← sum_vn_c_sq]
  linarith [sum_nonneg fun b (_ : b ∈ univ) => sq_nonneg (vn (cL w b))]

/-- `(∑_b ‖w_{L,b}‖)(∑_a ‖w'_{R,a}‖) ≤ k ‖w‖ ‖w'‖`. -/
lemma sum_cL_mul_sum_cR_le (w w' : (ι ⊕ κ) × K → ℝ) :
    (∑ b, vn (cL w b)) * (∑ a, vn (cR w' a)) ≤ Fintype.card K * (vn w * vn w') := by
  have hk : (0:ℝ) ≤ Fintype.card K := Nat.cast_nonneg _
  calc (∑ b, vn (cL w b)) * (∑ a, vn (cR w' a))
      ≤ (Real.sqrt (Fintype.card K) * vn w) * (Real.sqrt (Fintype.card K) * vn w') :=
        mul_le_mul (sum_vn_cL_le w) (sum_vn_cR_le w') (sum_nonneg fun _ _ => vn_nonneg _)
          (mul_nonneg (Real.sqrt_nonneg _) (vn_nonneg _))
    _ = (Real.sqrt (Fintype.card K) * Real.sqrt (Fintype.card K)) * (vn w * vn w') := by ring
    _ = Fintype.card K * (vn w * vn w') := by rw [Real.mul_self_sqrt hk]

lemma sum_cR_mul_sum_cL_le (w w' : (ι ⊕ κ) × K → ℝ) :
    (∑ b, vn (cR w b)) * (∑ a, vn (cL w' a)) ≤ Fintype.card K * (vn w * vn w') := by
  rw [mul_comm, mul_comm (vn w)]
  exact sum_cL_mul_sum_cR_le w' w

/-- The `L`-part of `w` (all `L`-entries). -/
def vL (w : (ι ⊕ κ) × K → ℝ) : ι × K → ℝ := fun p => w (Sum.inl p.1, p.2)

/-- The `R`-part of `w` (all `R`-entries). -/
def vR (w : (ι ⊕ κ) × K → ℝ) : κ × K → ℝ := fun p => w (Sum.inr p.1, p.2)

lemma vn_vL_sq (w : (ι ⊕ κ) × K → ℝ) : vn (vL w) ^ 2 = ∑ b, vn (cL w b) ^ 2 := by
  simp only [vn_sq', vL, cL, Fintype.sum_prod_type]
  exact Finset.sum_comm

lemma vn_vR_sq (w : (ι ⊕ κ) × K → ℝ) : vn (vR w) ^ 2 = ∑ b, vn (cR w b) ^ 2 := by
  simp only [vn_sq', vR, cR, Fintype.sum_prod_type]
  exact Finset.sum_comm

lemma vn_vL_sq_add_vn_vR_sq (w : (ι ⊕ κ) × K → ℝ) :
    vn (vL w) ^ 2 + vn (vR w) ^ 2 = vn w ^ 2 := by
  rw [vn_vL_sq, vn_vR_sq, sum_vn_c_sq]

lemma sum_vn_cL_le_vL (w : (ι ⊕ κ) × K → ℝ) :
    ∑ b, vn (cL w b) ≤ Real.sqrt (Fintype.card K) * vn (vL w) := by
  have h := sum_abs_le_sqrt_card univ (fun b => vn (cL w b))
  simp only [abs_of_nonneg (vn_nonneg _), card_univ] at h
  rw [← vn_vL_sq, Real.sqrt_sq (vn_nonneg _)] at h
  exact h

lemma sum_vn_cR_le_vR (w : (ι ⊕ κ) × K → ℝ) :
    ∑ b, vn (cR w b) ≤ Real.sqrt (Fintype.card K) * vn (vR w) := by
  have h := sum_abs_le_sqrt_card univ (fun b => vn (cR w b))
  simp only [abs_of_nonneg (vn_nonneg _), card_univ] at h
  rw [← vn_vR_sq, Real.sqrt_sq (vn_nonneg _)] at h
  exact h

lemma vL_vR_cs (u v : (ι ⊕ κ) × K → ℝ) :
    vn (vL u) * vn (vR v) + vn (vR u) * vn (vL v) ≤ vn u * vn v := by
  have hsq : (vn (vL u) * vn (vR v) + vn (vR u) * vn (vL v)) ^ 2 ≤ (vn u * vn v) ^ 2 := by
    have hu := vn_vL_sq_add_vn_vR_sq u
    have hv := vn_vL_sq_add_vn_vR_sq v
    have hnonneg : 0 ≤ (vn (vL u) * vn (vL v) - vn (vR u) * vn (vR v)) ^ 2 := sq_nonneg _
    nlinarith
  exact le_of_sq_le_sq hsq (mul_nonneg (vn_nonneg u) (vn_nonneg v))

private lemma opLe_of_bilin' {α : Type*} [Fintype α] {A : Matrix α α ℝ} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ u v, |u ⬝ᵥ (A *ᵥ v)| ≤ c * vn u * vn v) : OpLe A c := by
  intro v
  have h1 := (le_abs_self _).trans (h (A *ᵥ v) v)
  rw [← vn_sq] at h1
  by_cases hv : vn (A *ᵥ v) = 0
  · rw [hv]; exact mul_nonneg hc (vn_nonneg v)
  · have hpos : 0 < vn (A *ᵥ v) := lt_of_le_of_ne (vn_nonneg _) (Ne.symm hv)
    nlinarith

/-! ### `𝓡` and its rank-one decomposition -/

/-- `𝓡` (`lem:structure` (ii)): `(𝓡)_{(L_i,a),(R_j,b)} = p⁻¹ ρ_j(a) ℓ_i(b)`, symmetric, zero on
diagonal blocks. -/
noncomputable def Rmat (p : ℝ) (x : (ι ⊕ κ) × K → ℝ) : Matrix ((ι ⊕ κ) × K) ((ι ⊕ κ) × K) ℝ
  | (Sum.inl i, a), (Sum.inr j, b) => p⁻¹ * x (Sum.inr j, a) * x (Sum.inl i, b)
  | (Sum.inr j, b), (Sum.inl i, a) => p⁻¹ * x (Sum.inr j, a) * x (Sum.inl i, b)
  | (Sum.inl _, _), (Sum.inl _, _) => 0
  | (Sum.inr _, _), (Sum.inr _, _) => 0

lemma Rmat_decomp (p : ℝ) (x : (ι ⊕ κ) × K → ℝ) :
    Rmat p x = p⁻¹ • ∑ a, ∑ b,
      (vecMulVec (pL x b a) (pR x a b) + vecMulVec (pR x a b) (pL x b a)) := by
  ext ⟨r, c⟩ ⟨r', c'⟩
  simp only [Matrix.smul_apply, Matrix.sum_apply, Matrix.add_apply, vecMulVec_apply, smul_eq_mul]
  rcases r with i | j <;> rcases r' with i' | j' <;>
    simp [Rmat, pL, pR, ite_and, Finset.sum_ite_eq', mul_comm, mul_left_comm, mul_assoc]

/-- **Rank-one bound for `𝓡`.** -/
theorem phi_R_le (φ : Matrix ((ι ⊕ κ) × K) ((ι ⊕ κ) × K) ℝ →ₗ[ℝ] ℝ) {Kc p : ℝ} (hK : 0 ≤ Kc)
    (hp : 0 < p) (hφ : ∀ a b, |φ (vecMulVec a b)| ≤ Kc * vn a * vn b)
    (x : (ι ⊕ κ) × K → ℝ) :
    |φ (Rmat p x)| ≤ 2 * Kc * Fintype.card K * vn x ^ 2 / p := by
  rw [Rmat_decomp, map_smul, map_sum, smul_eq_mul, abs_mul, abs_inv, abs_of_pos hp]
  have hterm : ∀ a b, |φ (vecMulVec (pL x b a) (pR x a b) + vecMulVec (pR x a b) (pL x b a))| ≤
      2 * Kc * (vn (cL x b) * vn (cR x a)) := by
    intro a b
    rw [map_add]
    refine (abs_add_le _ _).trans ?_
    have h1 := hφ (pL x b a) (pR x a b)
    have h2 := hφ (pR x a b) (pL x b a)
    rw [vn_pL, vn_pR] at h1 h2
    nlinarith
  have hsum : |∑ a, φ (∑ b, (vecMulVec (pL x b a) (pR x a b) + vecMulVec (pR x a b) (pL x b a)))|
      ≤ 2 * Kc * ((∑ b, vn (cL x b)) * (∑ a, vn (cR x a))) := by
    simp only [map_sum]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    refine (sum_le_sum fun a _ => abs_sum_le_sum_abs _ _).trans ?_
    refine (sum_le_sum fun a _ => sum_le_sum fun b _ => hterm a b).trans ?_
    apply le_of_eq
    rw [Finset.sum_mul_sum, Finset.mul_sum, Finset.sum_comm]
    simp only [Finset.mul_sum]
  have hk := sum_cL_mul_sum_cR_le x x
  have hpinv : 0 < p⁻¹ := inv_pos.mpr hp
  calc p⁻¹ * |∑ a, φ (∑ b, _)| ≤ p⁻¹ * (2 * Kc * ((∑ b, vn (cL x b)) * (∑ a, vn (cR x a)))) :=
        mul_le_mul_of_nonneg_left hsum hpinv.le
    _ ≤ p⁻¹ * (2 * Kc * (Fintype.card K * (vn x * vn x))) := by gcongr
    _ = 2 * Kc * Fintype.card K * vn x ^ 2 / p := by ring

/-- `G (a bᵀ) G = (G a)(G b)ᵀ` for symmetric `G`. -/
lemma mul_vecMulVec_mul {G : Matrix ((ι ⊕ κ) × K) ((ι ⊕ κ) × K) ℝ} (hG : Gᵀ = G) (a b) :
    G * vecMulVec a b * G = vecMulVec (G *ᵥ a) (G *ᵥ b) := by
  ext m m'
  simp only [Matrix.mul_apply, vecMulVec_apply, mulVec, dotProduct, sum_mul, mul_sum]
  refine sum_congr rfl fun j _ => sum_congr rfl fun i _ => ?_
  have := congrFun (congrFun hG j) m'
  simp only [transpose_apply] at this
  rw [← this]
  ring

/-- **Rank-one bound for `A_𝓡 = H⁻¹ 𝓡 H⁻¹`.** -/
theorem phi_GRG_le (φ : Matrix ((ι ⊕ κ) × K) ((ι ⊕ κ) × K) ℝ →ₗ[ℝ] ℝ) {Kc p μ : ℝ}
    (hK : 0 ≤ Kc) (hp : 0 < p) (hμ : 0 < μ)
    (hφ : ∀ a b, |φ (vecMulVec a b)| ≤ Kc * vn a * vn b)
    {G : Matrix ((ι ⊕ κ) × K) ((ι ⊕ κ) × K) ℝ} (hG : Gᵀ = G) (hGn : OpLe G μ⁻¹)
    (x : (ι ⊕ κ) × K → ℝ) :
    |φ (G * Rmat p x * G)| ≤ 2 * (Kc * μ⁻¹ ^ 2) * Fintype.card K * vn x ^ 2 / p := by
  let ψ : Matrix ((ι ⊕ κ) × K) ((ι ⊕ κ) × K) ℝ →ₗ[ℝ] ℝ :=
    { toFun := fun A => φ (G * A * G)
      map_add' := fun A B => by simp [Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun c A => by simp [Matrix.mul_smul, Matrix.smul_mul] }
  have hψ : ∀ a b, |ψ (vecMulVec a b)| ≤ (Kc * μ⁻¹ ^ 2) * vn a * vn b := by
    intro a b
    change |φ (G * vecMulVec a b * G)| ≤ _
    rw [mul_vecMulVec_mul hG]
    refine (hφ _ _).trans ?_
    have h1 := hGn a
    have h2 := hGn b
    have hμ' : 0 ≤ μ⁻¹ := inv_nonneg.mpr hμ.le
    calc Kc * vn (G *ᵥ a) * vn (G *ᵥ b) ≤ Kc * (μ⁻¹ * vn a) * (μ⁻¹ * vn b) :=
          mul_le_mul (mul_le_mul_of_nonneg_left h1 hK) h2 (vn_nonneg _)
            (mul_nonneg hK (mul_nonneg hμ' (vn_nonneg _)))
      _ = Kc * μ⁻¹ ^ 2 * vn a * vn b := by ring
  exact phi_R_le ψ (by positivity) hp hψ x

/-- **Column decomposition**: `|φ(A)| ≤ K d ‖A‖`. -/
theorem phi_col_le {α : Type*} [Fintype α] [DecidableEq α] (φ : Matrix α α ℝ →ₗ[ℝ] ℝ) {Kc c : ℝ}
    (hK : 0 ≤ Kc) (hφ : ∀ a b, |φ (vecMulVec a b)| ≤ Kc * vn a * vn b)
    {A : Matrix α α ℝ} (hA : OpLe A c) :
    |φ A| ≤ Kc * Fintype.card α * c := by
  have hdec : A = ∑ m, vecMulVec (A *ᵥ Pi.single m 1) (Pi.single m 1) := by
    ext i j
    simp [Matrix.sum_apply, vecMulVec_apply, mulVec_single_one, Pi.single_apply]
  rw [hdec, map_sum]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ m, |φ (vecMulVec (A *ᵥ Pi.single m 1) (Pi.single m 1))| ≤ ∑ _m : α, Kc * c := by
        refine sum_le_sum fun m _ => (hφ _ _).trans ?_
        rw [vn_single, mul_one]
        exact mul_le_mul_of_nonneg_left (hA.col m) hK
    _ = Kc * Fintype.card α * c := by simp; ring

/-! ### `𝒮_o` -/

lemma sum4_perm {A B C D : Type*} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    (f : A → B → C → D → ℝ) :
    ∑ i, ∑ a, ∑ j, ∑ b, f i a j b = ∑ a, ∑ b, ∑ j, ∑ i, f i a j b := by
  rw [Finset.sum_comm]
  refine sum_congr rfl fun a _ => ?_
  calc ∑ i, ∑ j, ∑ b, f i a j b = ∑ i, ∑ b, ∑ j, f i a j b :=
        sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ b, ∑ i, ∑ j, f i a j b := Finset.sum_comm
    _ = ∑ b, ∑ j, ∑ i, f i a j b := sum_congr rfl fun b _ => Finset.sum_comm

/-- `𝒮_o[A]` (`lem:structure` (i)). -/
noncomputable def Somat (p : ℝ) (A : Matrix ((ι ⊕ κ) × K) ((ι ⊕ κ) × K) ℝ) :
    Matrix ((ι ⊕ κ) × K) ((ι ⊕ κ) × K) ℝ
  | (Sum.inl i, a), (Sum.inr j, b) => p⁻¹ * A (Sum.inr j, a) (Sum.inl i, b)
  | (Sum.inr j, a), (Sum.inl i, b) => p⁻¹ * A (Sum.inl i, a) (Sum.inr j, b)
  | (Sum.inl _, _), (Sum.inl _, _) => 0
  | (Sum.inr _, _), (Sum.inr _, _) => 0

lemma Somat_decomp (p : ℝ) (A : Matrix ((ι ⊕ κ) × K) ((ι ⊕ κ) × K) ℝ) (u v) :
    u ⬝ᵥ (Somat p A *ᵥ v) = p⁻¹ * ∑ a, ∑ b,
      (pR v b a ⬝ᵥ (A *ᵥ pL u a b) + pL v b a ⬝ᵥ (A *ᵥ pR u a b)) := by
  simp only [dotProduct, mulVec, Fintype.sum_prod_type, Fintype.sum_sum_type, Somat, pL, pR,
    mul_sum, sum_add_distrib]
  simp only [ite_mul, zero_mul, mul_ite, mul_zero, sum_ite_eq', sum_ite_eq, mem_univ, ite_true,
    sum_const_zero, add_zero, zero_add]
  rw [mul_add]
  congr 1
  · simp only [Finset.mul_sum]
    rw [sum4_perm]
    refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => sum_congr rfl fun j _ =>
      sum_congr rfl fun i _ => ?_
    ring
  · simp only [Finset.mul_sum]
    rw [sum4_perm]
    refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => sum_congr rfl fun j _ =>
      sum_congr rfl fun i _ => ?_
    ring

/-- **`lem:structure` (i), bilinear form**: `|uᵀ 𝒮_o[A] v| ≤ 2k‖A‖|u||v|/p`. -/
theorem Somat_bilin {p c : ℝ} (hp : 0 < p) (hc : 0 ≤ c)
    {A : Matrix ((ι ⊕ κ) × K) ((ι ⊕ κ) × K) ℝ} (hA : OpLe A c) (u v) :
    |u ⬝ᵥ (Somat p A *ᵥ v)| ≤ 2 * Fintype.card K * c * vn u * vn v / p := by
  rw [Somat_decomp, abs_mul, abs_inv, abs_of_pos hp]
  have hterm : ∀ a b, |pR v b a ⬝ᵥ (A *ᵥ pL u a b) + pL v b a ⬝ᵥ (A *ᵥ pR u a b)| ≤
      c * (vn (cR v b) * vn (cL u a)) + c * (vn (cL v b) * vn (cR u a)) := by
    intro a b
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · have := hA.bilin (pR v b a) (pL u a b)
      rw [vn_pR, vn_pL] at this; nlinarith [vn_nonneg (cR v b), vn_nonneg (cL u a)]
    · have := hA.bilin (pL v b a) (pR u a b)
      rw [vn_pL, vn_pR] at this; nlinarith [vn_nonneg (cL v b), vn_nonneg (cR u a)]
  have hsum : |∑ a, ∑ b, (pR v b a ⬝ᵥ (A *ᵥ pL u a b) + pL v b a ⬝ᵥ (A *ᵥ pR u a b))| ≤
      c * ((∑ b, vn (cR v b)) * (∑ a, vn (cL u a))) +
        c * ((∑ b, vn (cL v b)) * (∑ a, vn (cR u a))) := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    refine (sum_le_sum fun a _ => abs_sum_le_sum_abs _ _).trans ?_
    refine (sum_le_sum fun a _ => sum_le_sum fun b _ => hterm a b).trans (le_of_eq ?_)
    simp only [sum_add_distrib, Finset.sum_mul, Finset.mul_sum]
  have h1 := sum_cR_mul_sum_cL_le v u
  have h2 := sum_cL_mul_sum_cR_le v u
  have hpinv : 0 < p⁻¹ := inv_pos.mpr hp
  calc p⁻¹ * |_| ≤ p⁻¹ * (c * ((∑ b, vn (cR v b)) * (∑ a, vn (cL u a))) +
        c * ((∑ b, vn (cL v b)) * (∑ a, vn (cR u a)))) := mul_le_mul_of_nonneg_left hsum hpinv.le
    _ ≤ p⁻¹ * (c * (Fintype.card K * (vn v * vn u)) + c * (Fintype.card K * (vn v * vn u))) := by
        gcongr
    _ = 2 * Fintype.card K * c * vn u * vn v / p := by ring

/-- **`lem:structure` (i), tight bilinear form**: `|uᵀ 𝒮_o[A] v| ≤ k‖A‖|u||v|/p`. -/
theorem Somat_bilin_tight {p c : ℝ} (hp : 0 < p) (hc : 0 ≤ c)
    {A : Matrix ((ι ⊕ κ) × K) ((ι ⊕ κ) × K) ℝ} (hA : OpLe A c) (u v) :
    |u ⬝ᵥ (Somat p A *ᵥ v)| ≤ Fintype.card K * c * vn u * vn v / p := by
  rw [Somat_decomp, abs_mul, abs_inv, abs_of_pos hp]
  have hterm : ∀ a b, |pR v b a ⬝ᵥ (A *ᵥ pL u a b) + pL v b a ⬝ᵥ (A *ᵥ pR u a b)| ≤
      c * (vn (cR v b) * vn (cL u a)) + c * (vn (cL v b) * vn (cR u a)) := by
    intro a b
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · have := hA.bilin (pR v b a) (pL u a b)
      rw [vn_pR, vn_pL] at this; nlinarith [vn_nonneg (cR v b), vn_nonneg (cL u a)]
    · have := hA.bilin (pL v b a) (pR u a b)
      rw [vn_pL, vn_pR] at this; nlinarith [vn_nonneg (cL v b), vn_nonneg (cR u a)]
  have hsum : |∑ a, ∑ b, (pR v b a ⬝ᵥ (A *ᵥ pL u a b) + pL v b a ⬝ᵥ (A *ᵥ pR u a b))| ≤
      c * ((∑ b, vn (cR v b)) * (∑ a, vn (cL u a))) +
        c * ((∑ b, vn (cL v b)) * (∑ a, vn (cR u a))) := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    refine (sum_le_sum fun a _ => abs_sum_le_sum_abs _ _).trans ?_
    refine (sum_le_sum fun a _ => sum_le_sum fun b _ => hterm a b).trans (le_of_eq ?_)
    simp only [sum_add_distrib, Finset.sum_mul, Finset.mul_sum]
  have hk : (0 : ℝ) ≤ Fintype.card K := Nat.cast_nonneg _
  have h1 : (∑ b, vn (cR v b)) * (∑ a, vn (cL u a)) ≤
      Fintype.card K * (vn (vL u) * vn (vR v)) := by
    calc (∑ b, vn (cR v b)) * (∑ a, vn (cL u a))
        ≤ (Real.sqrt (Fintype.card K) * vn (vR v)) * (Real.sqrt (Fintype.card K) * vn (vL u)) :=
          mul_le_mul (sum_vn_cR_le_vR v) (sum_vn_cL_le_vL u)
            (sum_nonneg fun _ _ => vn_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (vn_nonneg _))
      _ = (Real.sqrt (Fintype.card K) * Real.sqrt (Fintype.card K)) * (vn (vL u) * vn (vR v)) := by ring
      _ = Fintype.card K * (vn (vL u) * vn (vR v)) := by rw [Real.mul_self_sqrt hk]
  have h2 : (∑ b, vn (cL v b)) * (∑ a, vn (cR u a)) ≤
      Fintype.card K * (vn (vR u) * vn (vL v)) := by
    calc (∑ b, vn (cL v b)) * (∑ a, vn (cR u a))
        ≤ (Real.sqrt (Fintype.card K) * vn (vL v)) * (Real.sqrt (Fintype.card K) * vn (vR u)) :=
          mul_le_mul (sum_vn_cL_le_vL v) (sum_vn_cR_le_vR u)
            (sum_nonneg fun _ _ => vn_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (vn_nonneg _))
      _ = (Real.sqrt (Fintype.card K) * Real.sqrt (Fintype.card K)) * (vn (vR u) * vn (vL v)) := by ring
      _ = Fintype.card K * (vn (vR u) * vn (vL v)) := by rw [Real.mul_self_sqrt hk]
  have hcs := vL_vR_cs u v
  have hpinv : 0 < p⁻¹ := inv_pos.mpr hp
  calc p⁻¹ * |_| ≤ p⁻¹ * (c * (Fintype.card K * (vn (vL u) * vn (vR v))) +
        c * (Fintype.card K * (vn (vR u) * vn (vL v)))) := by
          refine mul_le_mul_of_nonneg_left (hsum.trans ?_) hpinv.le
          gcongr
    _ = p⁻¹ * (Fintype.card K * c * (vn (vL u) * vn (vR v) + vn (vR u) * vn (vL v))) := by ring
    _ ≤ p⁻¹ * (Fintype.card K * c * (vn u * vn v)) := by gcongr
    _ = Fintype.card K * c * vn u * vn v / p := by ring

/-- **`lem:structure` (i), operator norm**: `‖𝒮_o[A]‖ ≤ k‖A‖/p`. -/
theorem Somat_opLe {p c : ℝ} (hp : 0 < p) (hc : 0 ≤ c)
    {A : Matrix ((ι ⊕ κ) × K) ((ι ⊕ κ) × K) ℝ} (hA : OpLe A c) :
    OpLe (Somat p A) (Fintype.card K * c / p) :=
  opLe_of_bilin' (by positivity) fun u v => by
    have := Somat_bilin_tight hp hc hA u v
    linarith [show Fintype.card K * c * vn u * vn v / p =
      (Fintype.card K * c / p) * vn u * vn v by ring]

/-! ### `lem:structure` (ii): rank and operator norm of `𝓡` -/

lemma rank_eq_finrank_mulVecLin {α : Type*} [Fintype α] [DecidableEq α] (A : Matrix α α ℝ) :
    A.rank = Module.finrank ℝ (LinearMap.range A.mulVecLin) := by
  rw [Matrix.rank, Matrix.cRank, Module.finrank, Matrix.range_mulVecLin]

lemma rank_vecMulVec_le_one {α : Type*} [Fintype α] [DecidableEq α] (a b : α → ℝ) :
    (vecMulVec a b).rank ≤ 1 := by
  have hle : LinearMap.range (vecMulVec a b).mulVecLin ≤ Submodule.span ℝ ({a} : Set (α → ℝ)) := by
    rintro _ ⟨v, rfl⟩
    rw [Submodule.mem_span_singleton]
    refine ⟨b ⬝ᵥ v, ?_⟩
    ext i
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, vecMulVec_apply, dotProduct, Pi.smul_apply,
      smul_eq_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [rank_eq_finrank_mulVecLin]
  calc Module.finrank ℝ (LinearMap.range (vecMulVec a b).mulVecLin)
      ≤ Module.finrank ℝ (Submodule.span ℝ (↑({a} : Finset (α → ℝ)) : Set (α → ℝ))) := by
        rw [Finset.coe_singleton]; exact Submodule.finrank_mono hle
    _ ≤ ({a} : Finset (α → ℝ)).card := finrank_span_le_card _
    _ = 1 := Finset.card_singleton a

lemma rank_add_le_rank {α : Type*} [Fintype α] [DecidableEq α] (A B : Matrix α α ℝ) :
    (A + B).rank ≤ A.rank + B.rank := by
  have hle : LinearMap.range (A + B).mulVecLin ≤
      LinearMap.range A.mulVecLin ⊔ LinearMap.range B.mulVecLin := by
    rintro _ ⟨v, rfl⟩
    rw [Matrix.mulVecLin_add, LinearMap.add_apply]
    exact Submodule.add_mem_sup ⟨v, rfl⟩ ⟨v, rfl⟩
  rw [rank_eq_finrank_mulVecLin, rank_eq_finrank_mulVecLin, rank_eq_finrank_mulVecLin]
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq
    (LinearMap.range A.mulVecLin) (LinearMap.range B.mulVecLin)
  have hmono := Submodule.finrank_mono hle
  omega

lemma rank_smul_le_rank {α : Type*} [Fintype α] [DecidableEq α] (c : ℝ) (A : Matrix α α ℝ) :
    (c • A).rank ≤ A.rank := by
  have hle : LinearMap.range (c • A).mulVecLin ≤ LinearMap.range A.mulVecLin := by
    rintro _ ⟨v, rfl⟩
    exact ⟨c • v, by simp⟩
  rw [rank_eq_finrank_mulVecLin, rank_eq_finrank_mulVecLin]
  exact Submodule.finrank_mono hle

lemma rank_sum_le {α β : Type*} [Fintype α] [DecidableEq α] (s : Finset β)
    (f : β → Matrix α α ℝ) :
    (∑ i ∈ s, f i).rank ≤ ∑ i ∈ s, (f i).rank := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [sum_insert ha, sum_insert ha]
    exact (rank_add_le_rank _ _).trans (Nat.add_le_add_left ih _)

/-- **`lem:structure` (ii), rank bound**: `rank 𝓡 ≤ 2k²`. -/
theorem Rmat_rank_le (p : ℝ) (x : (ι ⊕ κ) × K → ℝ) :
    (Rmat p x).rank ≤ 2 * Fintype.card K ^ 2 := by
  rw [Rmat_decomp]
  refine (rank_smul_le_rank _ _).trans ?_
  refine (rank_sum_le univ _).trans ?_
  calc ∑ a : K, (∑ b : K, (vecMulVec (pL x b a) (pR x a b) + vecMulVec (pR x a b) (pL x b a))).rank
      ≤ ∑ a : K, ∑ b : K, (vecMulVec (pL x b a) (pR x a b) + vecMulVec (pR x a b) (pL x b a)).rank :=
        sum_le_sum fun a _ => rank_sum_le univ _
    _ ≤ ∑ _a : K, ∑ _b : K, 2 := by
        refine sum_le_sum fun a _ => sum_le_sum fun b _ => ?_
        refine (rank_add_le_rank _ _).trans ?_
        exact Nat.add_le_add (rank_vecMulVec_le_one _ _) (rank_vecMulVec_le_one _ _)
    _ = 2 * Fintype.card K ^ 2 := by simp [sq]; ring

private lemma sum_dot_mul_dot_le {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (f g : γ → α → ℝ) (h k : γ → β → ℝ) :
    |∑ a : γ, ∑ b : γ, (f a ⬝ᵥ g b) * (h a ⬝ᵥ k b)| ≤
      Real.sqrt (∑ a, vn (f a) ^ 2) * Real.sqrt (∑ b, vn (g b) ^ 2) *
        (Real.sqrt (∑ a, vn (h a) ^ 2) * Real.sqrt (∑ b, vn (k b) ^ 2)) := by
  have hprod : ∑ a : γ, ∑ b : γ, (f a ⬝ᵥ g b) * (h a ⬝ᵥ k b) =
      ∑ q : γ × γ, (f q.1 ⬝ᵥ g q.2) * (h q.1 ⬝ᵥ k q.2) := by
    rw [Fintype.sum_prod_type]
  rw [hprod]
  refine (abs_sum_mul_le_sqrt univ (fun q : γ × γ => f q.1 ⬝ᵥ g q.2)
    (fun q : γ × γ => h q.1 ⬝ᵥ k q.2)).trans ?_
  have h1 : ∑ q : γ × γ, (f q.1 ⬝ᵥ g q.2) ^ 2 ≤ (∑ a, vn (f a) ^ 2) * (∑ b, vn (g b) ^ 2) := by
    calc ∑ q : γ × γ, (f q.1 ⬝ᵥ g q.2) ^ 2
        ≤ ∑ q : γ × γ, (vn (f q.1) * vn (g q.2)) ^ 2 := by
          refine sum_le_sum fun q _ => ?_
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (abs_dot_le _ _) 2
      _ = (∑ a, vn (f a) ^ 2) * (∑ b, vn (g b) ^ 2) := by
          simp only [mul_pow, Fintype.sum_prod_type, Finset.mul_sum, Finset.sum_mul]
          exact Finset.sum_comm
  have h2 : ∑ q : γ × γ, (h q.1 ⬝ᵥ k q.2) ^ 2 ≤ (∑ a, vn (h a) ^ 2) * (∑ b, vn (k b) ^ 2) := by
    calc ∑ q : γ × γ, (h q.1 ⬝ᵥ k q.2) ^ 2
        ≤ ∑ q : γ × γ, (vn (h q.1) * vn (k q.2)) ^ 2 := by
          refine sum_le_sum fun q _ => ?_
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (abs_dot_le _ _) 2
      _ = (∑ a, vn (h a) ^ 2) * (∑ b, vn (k b) ^ 2) := by
          simp only [mul_pow, Fintype.sum_prod_type, Finset.mul_sum, Finset.sum_mul]
          exact Finset.sum_comm
  have hf : 0 ≤ ∑ a, vn (f a) ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have hh : 0 ≤ ∑ a, vn (h a) ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have hs1 : Real.sqrt (∑ q : γ × γ, (f q.1 ⬝ᵥ g q.2) ^ 2) ≤
      Real.sqrt (∑ a, vn (f a) ^ 2) * Real.sqrt (∑ b, vn (g b) ^ 2) := by
    rw [← Real.sqrt_mul hf]; exact Real.sqrt_le_sqrt h1
  have hs2 : Real.sqrt (∑ q : γ × γ, (h q.1 ⬝ᵥ k q.2) ^ 2) ≤
      Real.sqrt (∑ a, vn (h a) ^ 2) * Real.sqrt (∑ b, vn (k b) ^ 2) := by
    rw [← Real.sqrt_mul hh]; exact Real.sqrt_le_sqrt h2
  exact mul_le_mul hs1 hs2 (Real.sqrt_nonneg _)
    (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

lemma Rmat_bilin_tight {p : ℝ} (hp : 0 < p) (x u v : (ι ⊕ κ) × K → ℝ) :
    |u ⬝ᵥ (Rmat p x *ᵥ v)| ≤ (vn (vL x) * vn (vR x) / p) * vn u * vn v := by
  have hsplit : u ⬝ᵥ (Rmat p x *ᵥ v) = p⁻¹ *
      (∑ a : K, ∑ b : K, (cL u a ⬝ᵥ cL x b) * (cR x a ⬝ᵥ cR v b) +
       ∑ b : K, ∑ a : K, (cR u b ⬝ᵥ cR x a) * (cL x b ⬝ᵥ cL v a)) := by
    simp only [dotProduct, mulVec, Fintype.sum_prod_type, Fintype.sum_sum_type, Rmat, cL, cR,
      mul_sum, sum_mul, zero_mul, sum_const_zero, add_zero, zero_add]
    rw [mul_add]
    congr 1
    · simp only [Finset.mul_sum]
      rw [sum4_perm]
      refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
      refine sum_congr rfl fun j _ => sum_congr rfl fun i _ => by ring
    · simp only [Finset.mul_sum]
      rw [sum4_perm]
      refine sum_congr rfl fun b _ => sum_congr rfl fun a _ => ?_
      refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  have h1 := sum_dot_mul_dot_le (cL u) (cL x) (cR x) (cR v)
  rw [← vn_vL_sq, ← vn_vL_sq, ← vn_vR_sq, ← vn_vR_sq,
    Real.sqrt_sq (vn_nonneg _), Real.sqrt_sq (vn_nonneg _),
    Real.sqrt_sq (vn_nonneg _), Real.sqrt_sq (vn_nonneg _)] at h1
  have h2 := sum_dot_mul_dot_le (cR u) (cR x) (cL x) (cL v)
  rw [← vn_vR_sq, ← vn_vR_sq, ← vn_vL_sq, ← vn_vL_sq,
    Real.sqrt_sq (vn_nonneg _), Real.sqrt_sq (vn_nonneg _),
    Real.sqrt_sq (vn_nonneg _), Real.sqrt_sq (vn_nonneg _)] at h2
  rw [hsplit, abs_mul, abs_inv, abs_of_pos hp]
  have hcs := vL_vR_cs u v
  have hpinv : 0 < p⁻¹ := inv_pos.mpr hp
  have hadd := (abs_add_le _ _).trans (add_le_add h1 h2)
  calc p⁻¹ * |_|
      ≤ p⁻¹ * (vn (vL x) * vn (vR x) * (vn (vL u) * vn (vR v) + vn (vR u) * vn (vL v))) := by
        refine mul_le_mul_of_nonneg_left (hadd.trans (le_of_eq ?_)) hpinv.le
        ring
    _ ≤ p⁻¹ * (vn (vL x) * vn (vR x) * (vn u * vn v)) := by
        gcongr
        exact mul_nonneg (vn_nonneg _) (vn_nonneg _)
    _ = (vn (vL x) * vn (vR x) / p) * vn u * vn v := by ring

/-- **`lem:structure` (ii), operator norm**: `‖𝓡‖ ≤ ‖L‖_F ‖R‖_F / p`. -/
theorem Rmat_opLe {p : ℝ} (hp : 0 < p) (x : (ι ⊕ κ) × K → ℝ) :
    OpLe (Rmat p x) (vn (vL x) * vn (vR x) / p) :=
  opLe_of_bilin' (div_nonneg (mul_nonneg (vn_nonneg _) (vn_nonneg _)) hp.le)
    fun u v => Rmat_bilin_tight hp x u v

end FrozenCGMT.Est
