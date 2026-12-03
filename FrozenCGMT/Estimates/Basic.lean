/-
Finite-dimensional toolkit for `lem:crossing` and `lem:firstorder`.

Vectors are plain functions `ι → ℝ` with the Euclidean norm `vn v = √(v ⬝ᵥ v)`. Operator norms are not
computed; a bound `‖A‖ ≤ c` is the predicate `OpLe A c : ∀ v, vn (A v) ≤ c vn v`. Squared Frobenius norms
are `froSq A = ∑ A_ij²`. Rows and blocks: coordinates are `R × K` (row `r`, column `a`), `blk v r` is the
`k`-vector of row `r`, `dblk M r` the `k × k` diagonal block, and `BlockDiag M` says `M` is row-block diagonal.

Trace norms and the pinching inequality, which the paper uses, are not needed: every use is replaced by
Frobenius bounds, rank-one expansions or column decompositions, all proved here.
-/
import Mathlib

open Matrix Finset

namespace FrozenCGMT.Est

section Vectors

variable {ι : Type*} [Fintype ι]

/-- Euclidean norm of a vector. -/
noncomputable def vn (v : ι → ℝ) : ℝ := Real.sqrt (v ⬝ᵥ v)

lemma dot_self_nonneg (v : ι → ℝ) : 0 ≤ v ⬝ᵥ v := by
  simp only [dotProduct]; exact sum_nonneg fun i _ => mul_self_nonneg _

lemma vn_nonneg (v : ι → ℝ) : 0 ≤ vn v := Real.sqrt_nonneg _

lemma vn_sq (v : ι → ℝ) : vn v ^ 2 = v ⬝ᵥ v := Real.sq_sqrt (dot_self_nonneg v)

lemma vn_sq' (v : ι → ℝ) : vn v ^ 2 = ∑ i, v i ^ 2 := by
  rw [vn_sq]; simp [dotProduct, sq]

lemma vn_eq_sqrt (v : ι → ℝ) : vn v = Real.sqrt (∑ i, v i ^ 2) := by
  rw [← vn_sq', Real.sqrt_sq (vn_nonneg v)]

@[simp] lemma vn_zero : vn (0 : ι → ℝ) = 0 := by simp [vn]

/-- Cauchy–Schwarz for finite sums, in square-root form. -/
lemma sum_mul_le_sqrt {α : Type*} (s : Finset α) (f g : α → ℝ) :
    ∑ i ∈ s, f i * g i ≤ Real.sqrt (∑ i ∈ s, f i ^ 2) * Real.sqrt (∑ i ∈ s, g i ^ 2) := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq s f g
  have hf : 0 ≤ ∑ i ∈ s, f i ^ 2 := sum_nonneg fun i _ => sq_nonneg _
  rw [← Real.sqrt_mul hf]
  calc ∑ i ∈ s, f i * g i ≤ |∑ i ∈ s, f i * g i| := le_abs_self _
    _ = Real.sqrt ((∑ i ∈ s, f i * g i) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
    _ ≤ _ := Real.sqrt_le_sqrt h

lemma abs_sum_mul_le_sqrt {α : Type*} (s : Finset α) (f g : α → ℝ) :
    |∑ i ∈ s, f i * g i| ≤ Real.sqrt (∑ i ∈ s, f i ^ 2) * Real.sqrt (∑ i ∈ s, g i ^ 2) := by
  rw [abs_le]
  constructor
  · have := sum_mul_le_sqrt s (fun i => -f i) g
    simp only [neg_mul, sum_neg_distrib, neg_sq] at this
    linarith
  · exact sum_mul_le_sqrt s f g

/-- Cauchy–Schwarz: `|a ⬝ b| ≤ ‖a‖ ‖b‖`. -/
lemma abs_dot_le (a b : ι → ℝ) : |a ⬝ᵥ b| ≤ vn a * vn b := by
  rw [vn_eq_sqrt, vn_eq_sqrt]
  exact abs_sum_mul_le_sqrt univ a b

lemma dot_le (a b : ι → ℝ) : a ⬝ᵥ b ≤ vn a * vn b := (le_abs_self _).trans (abs_dot_le a b)

lemma vn_add_le (a b : ι → ℝ) : vn (a + b) ≤ vn a + vn b := by
  have h : (a + b) ⬝ᵥ (a + b) ≤ (vn a + vn b) ^ 2 := by
    have := dot_le a b
    rw [add_dotProduct, dotProduct_add, dotProduct_add, dotProduct_comm b a, ← vn_sq, ← vn_sq]
    nlinarith
  calc vn (a + b) ≤ Real.sqrt ((vn a + vn b) ^ 2) := Real.sqrt_le_sqrt h
    _ = vn a + vn b := Real.sqrt_sq (add_nonneg (vn_nonneg a) (vn_nonneg b))

lemma vn_smul (c : ℝ) (a : ι → ℝ) : vn (c • a) = |c| * vn a := by
  rw [vn, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc,
    Real.sqrt_mul (mul_self_nonneg c), Real.sqrt_mul_self_eq_abs]
  rfl

lemma vn_neg (a : ι → ℝ) : vn (-a) = vn a := by
  rw [show -a = (-1 : ℝ) • a by simp, vn_smul]; simp

lemma vn_sum_le {α : Type*} (s : Finset α) (f : α → ι → ℝ) :
    vn (∑ i ∈ s, f i) ≤ ∑ i ∈ s, vn (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [sum_insert ha, sum_insert ha]
    exact (vn_add_le _ _).trans (by linarith)

lemma abs_apply_le_vn (v : ι → ℝ) (i : ι) : |v i| ≤ vn v := by
  rw [vn_eq_sqrt, ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (single_le_sum (f := fun j => v j ^ 2) (fun j _ => sq_nonneg _)
    (mem_univ i))

lemma vn_single [DecidableEq ι] (i : ι) : vn (Pi.single i (1 : ℝ)) = 1 := by
  simp [vn, dotProduct, Pi.single_apply]

/-- `∑_{i ∈ s} |f i| ≤ √(#s) √(∑ f²)`. -/
lemma sum_abs_le_sqrt_card {α : Type*} (s : Finset α) (f : α → ℝ) :
    ∑ i ∈ s, |f i| ≤ Real.sqrt s.card * Real.sqrt (∑ i ∈ s, f i ^ 2) := by
  have := sum_mul_le_sqrt s (fun _ => (1 : ℝ)) (fun i => |f i|)
  simpa [sq_abs] using this

/-- `∑_{i ∈ s} a_i b_i ≤ ‖a‖‖b‖` for nonnegative norms of blocks (Cauchy–Schwarz). -/
lemma sum_mul_le_sqrt_sq {α : Type*} (s : Finset α) (f g : α → ℝ) :
    ∑ i ∈ s, f i * g i ≤ Real.sqrt (∑ i ∈ s, f i ^ 2) * Real.sqrt (∑ i ∈ s, g i ^ 2) :=
  sum_mul_le_sqrt s f g

end Vectors

section Operators

variable {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]

/-- Operator-norm bound `‖A‖ ≤ c`. -/
def OpLe (A : Matrix α β ℝ) (c : ℝ) : Prop := ∀ v, vn (A *ᵥ v) ≤ c * vn v

lemma OpLe.bilin {A : Matrix α β ℝ} {c : ℝ} (h : OpLe A c) (a : α → ℝ) (b : β → ℝ) :
    |a ⬝ᵥ (A *ᵥ b)| ≤ vn a * (c * vn b) :=
  (abs_dot_le _ _).trans (mul_le_mul_of_nonneg_left (h b) (vn_nonneg a))

lemma OpLe.mul {A : Matrix α β ℝ} {B : Matrix β γ ℝ} {a b : ℝ} (hA : OpLe A a) (hB : OpLe B b)
    (ha : 0 ≤ a) : OpLe (A * B) (a * b) := by
  intro v
  rw [← mulVec_mulVec]
  calc vn (A *ᵥ (B *ᵥ v)) ≤ a * vn (B *ᵥ v) := hA _
    _ ≤ a * (b * vn v) := mul_le_mul_of_nonneg_left (hB v) ha
    _ = a * b * vn v := by ring

lemma OpLe.nonneg_of_ne [Nonempty β] {A : Matrix α β ℝ} {c : ℝ} (h : OpLe A c) : 0 ≤ c := by
  classical
  obtain ⟨j⟩ := ‹Nonempty β›
  have := h (Pi.single j 1)
  rw [vn_single, mul_one] at this
  exact (vn_nonneg _).trans this

lemma OpLe.mono {A : Matrix α β ℝ} {c c' : ℝ} (h : OpLe A c) (hc : c ≤ c') : OpLe A c' :=
  fun v => (h v).trans (mul_le_mul_of_nonneg_right hc (vn_nonneg v))

/-- A bilinear bound `|z ⬝ A y| ≤ c ‖z‖ ‖y‖` gives `‖A‖ ≤ c`. -/
lemma opLe_of_bilin {A : Matrix α β ℝ} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ (z : α → ℝ) (y : β → ℝ), |z ⬝ᵥ (A *ᵥ y)| ≤ c * vn z * vn y) : OpLe A c := by
  intro y
  have h1 := h (A *ᵥ y) y
  rw [abs_of_nonneg (dot_self_nonneg _), ← vn_sq] at h1
  rcases (vn_nonneg (A *ᵥ y)).lt_or_eq with hpos | hzero
  · nlinarith
  · rw [← hzero]; exact mul_nonneg hc (vn_nonneg y)

lemma OpLe.col [DecidableEq β] {A : Matrix α β ℝ} {c : ℝ} (h : OpLe A c) (j : β) :
    vn (A *ᵥ Pi.single j 1) ≤ c := by
  simpa [vn_single] using h (Pi.single j 1)

/-- For a symmetric `A`, rows equal columns. -/
lemma row_eq_col {A : Matrix α α ℝ} (hA : Aᵀ = A) [DecidableEq α] (i : α) :
    (fun j => A i j) = A *ᵥ Pi.single i 1 := by
  funext j
  rw [mulVec_single_one]
  have := congrFun (congrFun hA j) i
  simpa using this

end Operators

section Frobenius

variable {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]

/-- Squared Frobenius norm. -/
def froSq (A : Matrix α β ℝ) : ℝ := ∑ i, ∑ j, A i j ^ 2

lemma froSq_nonneg (A : Matrix α β ℝ) : 0 ≤ froSq A :=
  sum_nonneg fun i _ => sum_nonneg fun j _ => sq_nonneg _

lemma froSq_transpose (A : Matrix α β ℝ) : froSq Aᵀ = froSq A := by
  unfold froSq; rw [Finset.sum_comm]; rfl

/-- `froSq A = ∑_j ‖A e_j‖²` (columns). -/
lemma froSq_eq_cols (A : Matrix α β ℝ) : froSq A = ∑ j, vn (fun i => A i j) ^ 2 := by
  unfold froSq; rw [Finset.sum_comm]; simp [vn_sq']

/-- `|tr(AB)| ≤ ‖A‖_F ‖B‖_F`. -/
lemma abs_trace_mul_le (A : Matrix α β ℝ) (B : Matrix β α ℝ) :
    |trace (A * B)| ≤ Real.sqrt (froSq A) * Real.sqrt (froSq B) := by
  have e : trace (A * B) = ∑ p : α × β, A p.1 p.2 * Bᵀ p.1 p.2 := by
    simp [trace, Matrix.mul_apply, Fintype.sum_prod_type]
  have hA : froSq A = ∑ p : α × β, A p.1 p.2 ^ 2 := by simp [froSq, Fintype.sum_prod_type]
  have hB : froSq B = ∑ p : α × β, Bᵀ p.1 p.2 ^ 2 := by
    rw [← froSq_transpose]; simp [froSq, Fintype.sum_prod_type]
  rw [e, hA, hB]
  exact abs_sum_mul_le_sqrt univ _ _

/-- `‖A B‖_F ≤ ‖A‖ ‖B‖_F`. -/
lemma froSq_mul_le {A : Matrix α β ℝ} {c : ℝ} (hA : OpLe A c) (hc : 0 ≤ c) (B : Matrix β γ ℝ) :
    froSq (A * B) ≤ c ^ 2 * froSq B := by
  rw [froSq_eq_cols, froSq_eq_cols, mul_sum]
  refine sum_le_sum fun j _ => ?_
  have e : (fun i => (A * B) i j) = A *ᵥ (fun i => B i j) := by
    funext i; simp [Matrix.mul_apply, mulVec, dotProduct]
  rw [e]
  have h := hA (fun i => B i j)
  have h0 := vn_nonneg (A *ᵥ fun i => B i j)
  rw [← mul_pow]
  exact pow_le_pow_left₀ h0 h 2

/-- `‖B A‖_F ≤ ‖B‖_F ‖A‖` for symmetric `A`. -/
lemma froSq_mul_le_right {A : Matrix β β ℝ} {c : ℝ} (hA : OpLe A c) (hc : 0 ≤ c) (hsym : Aᵀ = A)
    (B : Matrix α β ℝ) : froSq (B * A) ≤ c ^ 2 * froSq B := by
  rw [← froSq_transpose, transpose_mul, hsym, ← froSq_transpose B]
  exact froSq_mul_le hA hc _

/-- A `k × k` matrix with `‖X‖ ≤ c` has `‖X‖_F² ≤ k c²`. -/
lemma froSq_le_card [DecidableEq β] {X : Matrix α β ℝ} {c : ℝ} (hX : OpLe X c) :
    froSq X ≤ Fintype.card β * c ^ 2 := by
  rw [froSq_eq_cols]
  calc ∑ j, vn (fun i => X i j) ^ 2 ≤ ∑ _j : β, c ^ 2 := by
        refine sum_le_sum fun j _ => ?_
        have h := hX.col j
        rw [mulVec_single_one] at h
        exact pow_le_pow_left₀ (vn_nonneg _) h 2
    _ = Fintype.card β * c ^ 2 := by simp

/-- `|tr(XY)| ≤ k ‖X‖ ‖Y‖` for `k × k` matrices. -/
lemma abs_trace_mul_le_card [DecidableEq β] {X : Matrix β β ℝ} {Y : Matrix β β ℝ} {c₁ c₂ : ℝ}
    (hX : OpLe X c₁) (hY : OpLe Y c₂) (h₁ : 0 ≤ c₁) (h₂ : 0 ≤ c₂) :
    |trace (X * Y)| ≤ Fintype.card β * c₁ * c₂ := by
  refine (abs_trace_mul_le X Y).trans ?_
  have hk : (0 : ℝ) ≤ Fintype.card β := Nat.cast_nonneg _
  calc Real.sqrt (froSq X) * Real.sqrt (froSq Y)
      ≤ Real.sqrt (Fintype.card β * c₁ ^ 2) * Real.sqrt (Fintype.card β * c₂ ^ 2) :=
        mul_le_mul (Real.sqrt_le_sqrt (froSq_le_card hX)) (Real.sqrt_le_sqrt (froSq_le_card hY))
          (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    _ = Fintype.card β * c₁ * c₂ := by
        rw [Real.sqrt_mul hk, Real.sqrt_mul hk, Real.sqrt_sq h₁, Real.sqrt_sq h₂]
        rw [show √(Fintype.card β : ℝ) * c₁ * (√(Fintype.card β : ℝ) * c₂) =
          (√(Fintype.card β : ℝ) * √(Fintype.card β : ℝ)) * c₁ * c₂ by ring, Real.mul_self_sqrt hk]

end Frobenius

section Blocks

variable {R K : Type*} [Fintype R] [Fintype K] [DecidableEq R]

/-- Row `r` of a vector on `R × K`. -/
def blk (v : R × K → ℝ) (r : R) : K → ℝ := fun a => v (r, a)

/-- The `r`-th diagonal `k × k` block. -/
def dblk (M : Matrix (R × K) (R × K) ℝ) (r : R) : Matrix K K ℝ := fun a b => M (r, a) (r, b)

/-- Row-block-diagonal matrices. -/
def BlockDiag (M : Matrix (R × K) (R × K) ℝ) : Prop := ∀ r r' a b, r ≠ r' → M (r, a) (r', b) = 0

lemma sum_vn_blk_sq (v : R × K → ℝ) : ∑ r, vn (blk v r) ^ 2 = vn v ^ 2 := by
  simp [vn_sq', blk, Fintype.sum_prod_type]

lemma vn_blk_le (v : R × K → ℝ) (r : R) : vn (blk v r) ≤ vn v := by
  have h := single_le_sum (f := fun r => vn (blk v r) ^ 2) (fun _ _ => sq_nonneg _) (mem_univ r)
  rw [sum_vn_blk_sq] at h
  exact (pow_le_pow_iff_left₀ (vn_nonneg _) (vn_nonneg _) two_ne_zero).mp h

/-- `∑_r ‖v_r‖ ≤ √(#rows) ‖v‖`. -/
lemma sum_vn_blk_le (v : R × K → ℝ) :
    ∑ r, vn (blk v r) ≤ Real.sqrt (Fintype.card R) * vn v := by
  have h := sum_abs_le_sqrt_card univ (fun r => vn (blk v r))
  simp only [abs_of_nonneg (vn_nonneg _), card_univ] at h
  rw [sum_vn_blk_sq, Real.sqrt_sq (vn_nonneg v)] at h
  exact h

/-- `∑_r ‖a_r‖ ‖b_r‖ ≤ ‖a‖ ‖b‖`. -/
lemma sum_vn_blk_mul_le (a b : R × K → ℝ) : ∑ r, vn (blk a r) * vn (blk b r) ≤ vn a * vn b := by
  have h := sum_mul_le_sqrt univ (fun r => vn (blk a r)) (fun r => vn (blk b r))
  rw [sum_vn_blk_sq, sum_vn_blk_sq, Real.sqrt_sq (vn_nonneg _), Real.sqrt_sq (vn_nonneg _)] at h
  exact h

lemma dot_eq_sum_blk (a b : R × K → ℝ) : a ⬝ᵥ b = ∑ r, blk a r ⬝ᵥ blk b r := by
  simp [dotProduct, blk, Fintype.sum_prod_type]

lemma blk_mulVec_of_blockDiag {M : Matrix (R × K) (R × K) ℝ} (hM : BlockDiag M)
    (v : R × K → ℝ) (r : R) : blk (M *ᵥ v) r = dblk M r *ᵥ blk v r := by
  funext a
  simp only [blk, dblk, mulVec, dotProduct, Fintype.sum_prod_type]
  rw [sum_eq_single r (fun r' _ hr' => by simp [hM r r' a _ (Ne.symm hr')]) (by simp)]

lemma opLe_of_blockDiag {M : Matrix (R × K) (R × K) ℝ} (hM : BlockDiag M) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ r, OpLe (dblk M r) c) : OpLe M c := by
  intro v
  have hsq : vn (M *ᵥ v) ^ 2 ≤ (c * vn v) ^ 2 := by
    rw [← sum_vn_blk_sq, mul_pow, ← sum_vn_blk_sq, mul_sum]
    refine sum_le_sum fun r _ => ?_
    rw [blk_mulVec_of_blockDiag hM, ← mul_pow]
    exact pow_le_pow_left₀ (vn_nonneg _) (h r _) 2
  exact (pow_le_pow_iff_left₀ (vn_nonneg _) (mul_nonneg hc (vn_nonneg v)) two_ne_zero).mp hsq

/-- Embedding of a `k`-vector into row `r`. -/
def emb (r : R) (y : K → ℝ) : R × K → ℝ := fun m => if m.1 = r then y m.2 else 0

lemma vn_emb (r : R) (y : K → ℝ) : vn (emb r y) = vn y := by
  rw [vn_eq_sqrt, vn_eq_sqrt]
  congr 1
  simp only [emb, Fintype.sum_prod_type]
  rw [sum_eq_single r (fun r' _ hr' => by simp [hr']) (by simp)]
  simp

lemma dblk_mulVec (M : Matrix (R × K) (R × K) ℝ) (r : R) (y : K → ℝ) :
    dblk M r *ᵥ y = blk (M *ᵥ emb r y) r := by
  funext a
  simp only [dblk, blk, emb, mulVec, dotProduct, Fintype.sum_prod_type]
  rw [sum_eq_single r (fun r' _ hr' => by simp [hr']) (by simp)]
  simp

/-- A diagonal block of `A` has `‖A_rr‖ ≤ ‖A‖`. -/
lemma OpLe.dblk {M : Matrix (R × K) (R × K) ℝ} {c : ℝ} (h : OpLe M c) (r : R) :
    OpLe (dblk M r) c := by
  intro y
  rw [dblk_mulVec, ← vn_emb r y]
  exact (vn_blk_le _ r).trans (h _)

lemma trace_blockDiag_mul {M : Matrix (R × K) (R × K) ℝ} (hM : BlockDiag M)
    (A : Matrix (R × K) (R × K) ℝ) : trace (M * A) = ∑ r, trace (dblk M r * dblk A r) := by
  simp only [trace, diag_apply, Matrix.mul_apply, dblk, Fintype.sum_prod_type]
  refine sum_congr rfl fun r _ => sum_congr rfl fun a _ => ?_
  rw [sum_eq_single r (fun r' _ hr' => by simp [hM r r' a _ (Ne.symm hr')]) (by simp)]

lemma froSq_blockDiag {M : Matrix (R × K) (R × K) ℝ} (hM : BlockDiag M) :
    froSq M = ∑ r, froSq (dblk M r) := by
  simp only [froSq, dblk, Fintype.sum_prod_type]
  refine sum_congr rfl fun r _ => sum_congr rfl fun a _ => ?_
  rw [sum_eq_single r (fun r' _ hr' => by simp [hM r r' a _ (Ne.symm hr')]) (by simp)]

end Blocks

end FrozenCGMT.Est
