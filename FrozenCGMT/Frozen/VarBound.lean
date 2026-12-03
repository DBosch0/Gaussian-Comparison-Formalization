/-
**`lem:var`** for Paper I's model: every entry of `Γ_{L,R}(x_s)` and `χ_{L,R}(H_s⁻¹)` has variance
`≤ V/n`, and the resulting form of `thm:main`.

By `var_Φ`, `var_Ψ` it suffices to bound `Σ_c (∂_{g_c}F)²`. With `FΦd_eq`, `Ψd_eq` and the coordinates
(`M_(i,j) = p^{-1/2}E_ij`, `n_l = w_l`):
* `Σ_ij (yᵀE_ij x)² ≤ 2‖y‖²‖x‖²` (`sum_dot_Emat_sq`), `Σ_l (yᵀw_l)² = yᵀ𝒢(Q)y ≤ G₀‖y‖²` (`sum_dot_w_sq`);
* `Σ_ij tr(N E_ij)² ≤ 4k‖N‖_F²` (`sum_trace_Emat_sq`) and `‖N‖_F² ≤ (n+p)k‖N‖²` (`froSq_le`);
* `‖u‖ ≤ φ₁ Z/(μ√n)`, `‖v‖ ≤ c₃ k ν √(n+p)/μ` with `ν = π₀/(μ²n)`.
So `Σ_c (∂_cF)² ≤ K Z⁴/n` and `Var F ≤ K M₄/n` by `apriori4`.
-/
import FrozenCGMT.Frozen.MainVar
import FrozenCGMT.Frozen.Var

open Matrix Finset RealInnerProductSpace FrozenCGMT.Gauss MeasureTheory WithLp

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxSynthPendingDepth 3

namespace FrozenCGMT.Bridge

open FrozenCGMT.Est (Emat bd Smat Wmat Somat Rmat χL χR ΓL ΓR D4m Sym3 wv vn OpLe TriB QuadB fro Consts)

variable {ι κ K : Type*} [Fintype ι] [Fintype κ] [Fintype K]
  [DecidableEq ι] [DecidableEq κ] [DecidableEq K]

local notation "Ix" => (ι ⊕ κ) × K
local notation "Sp" => EuclideanSpace ℝ ((ι ⊕ κ) × K)
local notation "nR" => (Fintype.card ι : ℝ)
local notation "pR" => (Fintype.card κ : ℝ)
local notation "kR" => (Fintype.card K : ℝ)
local notation "𝔾[" m' "]" => Gm (ι := ι) (κ := κ) (K := K) m'

/-! ### Matrix inequalities -/

lemma sum_ite_eq2' {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] (i : α) (f : α → β → ℝ) :
    ∑ x, ∑ y, (if x = i then f x y else 0) = ∑ y, f i y := by
  rw [Finset.sum_comm]; simp [Finset.sum_ite_eq']

lemma dot_Emat (i : ι) (j : κ) (y x : Ix → ℝ) :
    y ⬝ᵥ (Emat (K := K) i j *ᵥ x) =
      (∑ a, y (Sum.inl i, a) * x (Sum.inr j, a)) + ∑ a, y (Sum.inr j, a) * x (Sum.inl i, a) := by
  simp only [dotProduct, Fintype.sum_prod_type, Fintype.sum_sum_type, Est.Emat_mulVec_inl,
    Est.Emat_mulVec_inr, mul_ite, mul_zero, sum_ite_eq2']

lemma vn_sq_split (y : Ix → ℝ) :
    vn y ^ 2 = (∑ i, ∑ a, y (Sum.inl i, a) ^ 2) + ∑ j, ∑ a, y (Sum.inr j, a) ^ 2 := by
  rw [Est.vn_sq', Fintype.sum_prod_type, Fintype.sum_sum_type]

lemma sq_sum_mul_le (f g : K → ℝ) : (∑ a, f a * g a) ^ 2 ≤ (∑ a, f a ^ 2) * ∑ a, g a ^ 2 :=
  Finset.sum_mul_sq_le_sq_mul_sq _ _ _

/-- `Σ_ij (yᵀE_ij x)² ≤ 2‖y‖²‖x‖²`. -/
lemma sum_dot_Emat_sq (y x : Ix → ℝ) :
    ∑ i, ∑ j, (y ⬝ᵥ (Emat (K := K) i j *ᵥ x)) ^ 2 ≤ 2 * vn y ^ 2 * vn x ^ 2 := by
  set yL : ι → ℝ := fun i => ∑ a, y (Sum.inl i, a) ^ 2
  set yR : κ → ℝ := fun j => ∑ a, y (Sum.inr j, a) ^ 2
  set xL : ι → ℝ := fun i => ∑ a, x (Sum.inl i, a) ^ 2
  set xR : κ → ℝ := fun j => ∑ a, x (Sum.inr j, a) ^ 2
  have h1 : ∀ i j, (y ⬝ᵥ (Emat (K := K) i j *ᵥ x)) ^ 2 ≤ 2 * (yL i * xR j) + 2 * (yR j * xL i) :=
    fun i j => by
      rw [dot_Emat]
      have a1 := sq_sum_mul_le (fun a => y (Sum.inl i, a)) (fun a => x (Sum.inr j, a))
      have a2 := sq_sum_mul_le (fun a => y (Sum.inr j, a)) (fun a => x (Sum.inl i, a))
      nlinarith [sq_nonneg ((∑ a, y (Sum.inl i, a) * x (Sum.inr j, a)) -
        ∑ a, y (Sum.inr j, a) * x (Sum.inl i, a))]
  have hs : ∑ i, ∑ j, (2 * (yL i * xR j) + 2 * (yR j * xL i)) =
      2 * ((∑ i, yL i) * ∑ j, xR j) + 2 * ((∑ j, yR j) * ∑ i, xL i) := by
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
  have n1 : 0 ≤ ∑ i, yL i := sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  have n2 : 0 ≤ ∑ j, yR j := sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  have n3 : 0 ≤ ∑ i, xL i := sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  have n4 : 0 ≤ ∑ j, xR j := sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  have ey : vn y ^ 2 = ∑ i, yL i + ∑ j, yR j := vn_sq_split y
  have ex : vn x ^ 2 = ∑ i, xL i + ∑ j, xR j := vn_sq_split x
  calc _ ≤ ∑ i, ∑ j, (2 * (yL i * xR j) + 2 * (yR j * xL i)) :=
        sum_le_sum fun i _ => sum_le_sum fun j _ => h1 i j
    _ = _ := hs
    _ ≤ 2 * vn y ^ 2 * vn x ^ 2 := by
        rw [ey, ex]; nlinarith [mul_nonneg n1 n3, mul_nonneg n2 n4]

/-- `Σ_l (yᵀv_l)² = yᵀ(Σ_l v_l v_lᵀ)y`. -/
lemma sum_dot_w_sq {Λ : Type*} [Fintype Λ] (v : Λ → Ix → ℝ) (y : Ix → ℝ) :
    ∑ l, (y ⬝ᵥ v l) ^ 2 = y ⬝ᵥ ((∑ l, vecMulVec (v l) (v l)) *ᵥ y) := by
  simp only [dotProduct, mulVec, Matrix.sum_apply, vecMulVec_apply, sq, Finset.sum_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  refine sum_congr rfl fun b _ => ?_
  refine sum_congr rfl fun l _ => ?_
  ring

lemma sum_sub_le {f : Ix → ℝ} (hf : ∀ y, 0 ≤ f y) (a : K) :
    ∑ j : κ, f (Sum.inr j, a) ≤ ∑ y, f y := by
  rw [Fintype.sum_prod_type, Fintype.sum_sum_type]
  have h1 : 0 ≤ ∑ i : ι, ∑ b, f (Sum.inl i, b) := sum_nonneg fun _ _ => sum_nonneg fun _ _ => hf _
  have h2 : ∑ j : κ, f (Sum.inr j, a) ≤ ∑ j : κ, ∑ b, f (Sum.inr j, b) :=
    sum_le_sum fun j _ => single_le_sum (f := fun b => f (Sum.inr j, b)) (fun _ _ => hf _) (mem_univ a)
  linarith

lemma sum_sub_le' {f : Ix → ℝ} (hf : ∀ y, 0 ≤ f y) :
    ∑ i : ι, ∑ a : K, f (Sum.inl i, a) ≤ ∑ y, f y := by
  rw [Fintype.sum_prod_type, Fintype.sum_sum_type]
  have : 0 ≤ ∑ j : κ, ∑ b, f (Sum.inr j, b) := sum_nonneg fun _ _ => sum_nonneg fun _ _ => hf _
  linarith

lemma sum_lr_le (A : Matrix Ix Ix ℝ) :
    ∑ i : ι, ∑ j : κ, ∑ a : K, A (Sum.inl i, a) (Sum.inr j, a) ^ 2 ≤ Est.froSq A := by
  calc ∑ i : ι, ∑ j : κ, ∑ a : K, A (Sum.inl i, a) (Sum.inr j, a) ^ 2 =
        ∑ i : ι, ∑ a : K, ∑ j : κ, A (Sum.inl i, a) (Sum.inr j, a) ^ 2 :=
        sum_congr rfl fun i _ => Finset.sum_comm
    _ ≤ ∑ i : ι, ∑ a : K, ∑ y', A (Sum.inl i, a) y' ^ 2 :=
        sum_le_sum fun i _ => sum_le_sum fun a _ =>
          sum_sub_le (f := fun y' => A (Sum.inl i, a) y' ^ 2) (fun _ => sq_nonneg _) a
    _ ≤ ∑ y, ∑ y', A y y' ^ 2 :=
        sum_sub_le' (f := fun y => ∑ y', A y y' ^ 2) fun _ => sum_nonneg fun _ _ => sq_nonneg _
    _ = Est.froSq A := rfl

lemma froSq_transpose (A : Matrix Ix Ix ℝ) : Est.froSq Aᵀ = Est.froSq A := by
  unfold Est.froSq; rw [Finset.sum_comm]; rfl

lemma trace_Emat (A : Matrix Ix Ix ℝ) (i : ι) (j : κ) :
    trace (A * Emat (K := K) i j) =
      (∑ a, A (Sum.inr j, a) (Sum.inl i, a)) + ∑ a, A (Sum.inl i, a) (Sum.inr j, a) := by
  rw [trace_mul_comm]
  simp only [trace, diag_apply, Fintype.sum_prod_type, Fintype.sum_sum_type, Est.Emat_mul_inl,
    Est.Emat_mul_inr, sum_ite_eq2']

lemma sq_sum_le_card (f : K → ℝ) : (∑ a, f a) ^ 2 ≤ kR * ∑ a, f a ^ 2 := by
  have := sq_sum_mul_le f (fun _ => 1)
  simpa [Finset.sum_const, Finset.card_univ, mul_comm] using this

/-- `Σ_ij tr(A E_ij)² ≤ 4k‖A‖_F²`. -/
lemma sum_trace_Emat_sq (A : Matrix Ix Ix ℝ) :
    ∑ i, ∑ j, (trace (A * Emat (K := K) i j)) ^ 2 ≤ 4 * kR * Est.froSq A := by
  have h1 : ∀ i j, (trace (A * Emat (K := K) i j)) ^ 2 ≤
      2 * kR * ∑ a, Aᵀ (Sum.inl i, a) (Sum.inr j, a) ^ 2 +
        2 * kR * ∑ a, A (Sum.inl i, a) (Sum.inr j, a) ^ 2 := fun i j => by
    rw [trace_Emat]
    have a1 := sq_sum_le_card (fun a => A (Sum.inr j, a) (Sum.inl i, a))
    have a2 := sq_sum_le_card (fun a => A (Sum.inl i, a) (Sum.inr j, a))
    simp only [transpose_apply]
    nlinarith [sq_nonneg ((∑ a, A (Sum.inr j, a) (Sum.inl i, a)) - ∑ a, A (Sum.inl i, a) (Sum.inr j, a))]
  have hk : 0 ≤ kR := by positivity
  calc _ ≤ ∑ i, ∑ j, (2 * kR * ∑ a, Aᵀ (Sum.inl i, a) (Sum.inr j, a) ^ 2 +
        2 * kR * ∑ a, A (Sum.inl i, a) (Sum.inr j, a) ^ 2) :=
        sum_le_sum fun i _ => sum_le_sum fun j _ => h1 i j
    _ = 2 * kR * (∑ i, ∑ j, ∑ a, Aᵀ (Sum.inl i, a) (Sum.inr j, a) ^ 2) +
        2 * kR * ∑ i, ∑ j, ∑ a, A (Sum.inl i, a) (Sum.inr j, a) ^ 2 := by
        simp only [Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ 2 * kR * Est.froSq Aᵀ + 2 * kR * Est.froSq A := by
        gcongr <;> exact sum_lr_le _
    _ = _ := by rw [froSq_transpose]; ring

/-- `‖A‖_F² ≤ |Ix| ν²` when `‖A‖ ≤ ν`. -/
lemma froSq_le {A : Matrix Ix Ix ℝ} {ν : ℝ} (hA : OpLe A ν) :
    Est.froSq A ≤ Fintype.card Ix * ν ^ 2 := by
  have hcol : ∀ y', ∑ y, A y y' ^ 2 ≤ ν ^ 2 := fun y' => by
    have h := hA (Pi.single y' 1)
    rw [Est.vn_single, mul_one] at h
    have h0 := Est.vn_nonneg (A *ᵥ Pi.single y' 1)
    have e : vn (A *ᵥ Pi.single y' 1) ^ 2 = ∑ y, A y y' ^ 2 := by
      rw [Est.vn_sq']; simp [mulVec, dotProduct, Pi.single_apply]
    rw [← e]; exact pow_le_pow_left₀ h0 h 2
  unfold Est.froSq
  rw [Finset.sum_comm]
  calc ∑ y', ∑ y, A y y' ^ 2 ≤ ∑ _y' : Ix, ν ^ 2 := sum_le_sum fun y' _ => hcol y'
    _ = _ := by simp [Finset.sum_const, Finset.card_univ]

/-! ### Gradient sums in coordinates -/

variable {N : ℕ} {Λ : Type*} [Fintype Λ]

lemma sum_coords {m : Frozen.Model Sp N} (C : Coords m Λ) (f : Fin (N + 1) → ℝ) :
    ∑ c, f c = (∑ i, ∑ j, f (C.e.symm (Sum.inl (i, j)))) + ∑ l, f (C.e.symm (Sum.inr l)) := by
  rw [← C.e.symm.sum_comp, Fintype.sum_sum_type, Fintype.sum_prod_type]

lemma inner_MX {m : Frozen.Model Sp N} (C : Coords m Λ) (i : ι) (j : κ) (y z : Sp) :
    ⟪y, m.M (C.e.symm (Sum.inl (i, j))) z⟫ = (Real.sqrt pR)⁻¹ * (ofLp y ⬝ᵥ (Emat i j *ᵥ ofLp z)) := by
  rw [C.hMX, inner_eq, ofLp_apply, mat_clm, smul_mulVec, dotProduct_smul, smul_eq_mul]

lemma trL_MX {m : Frozen.Model Sp N} (C : Coords m Λ) (A : Sp →L[ℝ] Sp) (i : ι) (j : κ) :
    Frozen.Core.trL (A ∘L m.M (C.e.symm (Sum.inl (i, j)))) =
      (Real.sqrt pR)⁻¹ * trace (mat A * Emat i j) := by
  rw [C.hMX, trL_eq, mat_comp, mat_clm, Matrix.mul_smul, trace_smul, smul_eq_mul]

lemma inner_nψ {m : Frozen.Model Sp N} (C : Coords m Λ) (l : Λ) (y : Sp) :
    ⟪y, m.nv (C.e.symm (Sum.inr l))⟫ = ofLp y ⬝ᵥ C.w l := by
  rw [C.hnψ, inner_eq, ofLp_toLp]

/-- `‖𝒢(Q)‖ ≤ G₀ = ‖Q_R‖_F + α‖Q_L‖_F`. -/
noncomputable def G0 {m : Frozen.Model Sp N} (C : Coords m Λ) : ℝ := fro C.QR + nR / pR * fro C.QL

lemma G0_nonneg {m : Frozen.Model Sp N} (C : Coords m Λ) : 0 ≤ G0 C :=
  add_nonneg (Est.fro_nonneg _) (mul_nonneg (by positivity) (Est.fro_nonneg _))

lemma sum_w_le {m : Frozen.Model Sp N} (C : Coords m Λ) (y : Sp) :
    ∑ l, ⟪y, m.nv (C.e.symm (Sum.inr l))⟫ ^ 2 ≤ G0 C * ‖y‖ ^ 2 := by
  simp_rw [inner_nψ C]
  rw [sum_dot_w_sq, C.hw]
  have := (Est.opLe_bd_smul (ι := ι) (κ := κ) C.QR C.QL).bilin (ofLp y) (ofLp y)
  rw [vn_ofLp] at this
  refine (le_abs_self _).trans (this.trans (le_of_eq ?_))
  unfold G0; ring

lemma sq_inv_sqrt (Q : Consts ι κ) : ((Real.sqrt pR)⁻¹) ^ 2 = pR⁻¹ := by
  rw [inv_pow, Real.sq_sqrt (pR_pos Q).le]

/-- `Σ_c (a⟪u, M_cx⟫ + b⟪u, n_c⟫)² ≤ (2‖x‖²/p + G₀)‖u‖²`. -/
lemma gradΦ_sum {m : Frozen.Model Sp N} (C : Coords m Λ) (Q : Consts ι κ) (θ : Frozen.Par N)
    (y : Sp) (h1 : |θ.1| ≤ 1) (h2 : |θ.2.1| ≤ 1) :
    ∑ c, (θ.1 * ⟪y, m.M c (m.X θ)⟫ + θ.2.1 * ⟪y, m.nv c⟫) ^ 2 ≤
      (2 * pR⁻¹ * ‖m.X θ‖ ^ 2 + G0 C) * ‖y‖ ^ 2 := by
  have s1 : θ.1 ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg θ.1]
  have s2 : θ.2.1 ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg θ.2.1]
  have hp := pR_pos Q
  rw [sum_coords C]
  have hX : ∑ i, ∑ j, (θ.1 * ⟪y, m.M (C.e.symm (Sum.inl (i, j))) (m.X θ)⟫ +
      θ.2.1 * ⟪y, m.nv (C.e.symm (Sum.inl (i, j)))⟫) ^ 2 ≤ 2 * pR⁻¹ * ‖m.X θ‖ ^ 2 * ‖y‖ ^ 2 := by
    have e : ∀ i j, (θ.1 * ⟪y, m.M (C.e.symm (Sum.inl (i, j))) (m.X θ)⟫ +
        θ.2.1 * ⟪y, m.nv (C.e.symm (Sum.inl (i, j)))⟫) ^ 2 =
        θ.1 ^ 2 * pR⁻¹ * (ofLp y ⬝ᵥ (Emat i j *ᵥ ofLp (m.X θ))) ^ 2 := fun i j => by
      rw [C.hnX, inner_zero_right, mul_zero, add_zero, inner_MX C, mul_pow, mul_pow, sq_inv_sqrt Q]
      ring
    simp_rw [e]
    calc ∑ i, ∑ j, θ.1 ^ 2 * pR⁻¹ * (ofLp y ⬝ᵥ (Emat i j *ᵥ ofLp (m.X θ))) ^ 2 ≤
          ∑ i, ∑ j, pR⁻¹ * (ofLp y ⬝ᵥ (Emat (K := K) i j *ᵥ ofLp (m.X θ))) ^ 2 :=
          sum_le_sum fun i _ => sum_le_sum fun j _ => by
            have := sq_nonneg (ofLp y ⬝ᵥ (Emat (K := K) i j *ᵥ ofLp (m.X θ)))
            have : 0 ≤ pR⁻¹ := by positivity
            nlinarith [mul_nonneg this (sq_nonneg (ofLp y ⬝ᵥ (Emat (K := K) i j *ᵥ ofLp (m.X θ))))]
      _ = pR⁻¹ * ∑ i, ∑ j, (ofLp y ⬝ᵥ (Emat (K := K) i j *ᵥ ofLp (m.X θ))) ^ 2 := by
          simp only [Finset.mul_sum]
      _ ≤ pR⁻¹ * (2 * vn (ofLp y) ^ 2 * vn (ofLp (m.X θ)) ^ 2) :=
          mul_le_mul_of_nonneg_left (sum_dot_Emat_sq _ _) (by positivity)
      _ = _ := by rw [vn_ofLp, vn_ofLp]; ring
  have hψ : ∑ l, (θ.1 * ⟪y, m.M (C.e.symm (Sum.inr l)) (m.X θ)⟫ +
      θ.2.1 * ⟪y, m.nv (C.e.symm (Sum.inr l))⟫) ^ 2 ≤ G0 C * ‖y‖ ^ 2 := by
    refine le_trans ?_ (sum_w_le C y)
    refine sum_le_sum fun l _ => ?_
    rw [C.hMψ, ContinuousLinearMap.zero_apply, inner_zero_right, mul_zero, zero_add, mul_pow]
    nlinarith [sq_nonneg ⟪y, m.nv (C.e.symm (Sum.inr l))⟫]
  nlinarith

/-- `Σ_c (-a tr(NM_c) + a⟪v, M_cx⟫ + b⟪v, n_c⟫)² ≤ 8k‖N‖_F²/p + (4‖x‖²/p + G₀)‖v‖²`. -/
lemma gradΨ_sum {m : Frozen.Model Sp N} (C : Coords m Λ) (Q : Consts ι κ) (A : Sp →L[ℝ] Sp)
    (θ : Frozen.Par N) (y : Sp) (h1 : |θ.1| ≤ 1) (h2 : |θ.2.1| ≤ 1) :
    ∑ c, (-(θ.1 * Frozen.Core.trL (A ∘L m.M c)) + (θ.1 * ⟪y, m.M c (m.X θ)⟫ + θ.2.1 * ⟪y, m.nv c⟫)) ^ 2 ≤
      8 * kR * pR⁻¹ * Est.froSq (mat A) + (4 * pR⁻¹ * ‖m.X θ‖ ^ 2 + G0 C) * ‖y‖ ^ 2 := by
  have s1 : θ.1 ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg θ.1]
  have s2 : θ.2.1 ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg θ.2.1]
  have hp := pR_pos Q
  have hpi : 0 ≤ pR⁻¹ := by positivity
  rw [sum_coords C]
  set t : ι → κ → ℝ := fun i j => trace (mat A * Emat (K := K) i j)
  set d : ι → κ → ℝ := fun i j => ofLp y ⬝ᵥ (Emat (K := K) i j *ᵥ ofLp (m.X θ))
  have hX : ∑ i, ∑ j, (-(θ.1 * Frozen.Core.trL (A ∘L m.M (C.e.symm (Sum.inl (i, j))))) +
      (θ.1 * ⟪y, m.M (C.e.symm (Sum.inl (i, j))) (m.X θ)⟫ +
        θ.2.1 * ⟪y, m.nv (C.e.symm (Sum.inl (i, j)))⟫)) ^ 2 ≤
      8 * kR * pR⁻¹ * Est.froSq (mat A) + 4 * pR⁻¹ * ‖m.X θ‖ ^ 2 * ‖y‖ ^ 2 := by
    have e : ∀ i j, (-(θ.1 * Frozen.Core.trL (A ∘L m.M (C.e.symm (Sum.inl (i, j))))) +
        (θ.1 * ⟪y, m.M (C.e.symm (Sum.inl (i, j))) (m.X θ)⟫ +
          θ.2.1 * ⟪y, m.nv (C.e.symm (Sum.inl (i, j)))⟫)) ^ 2 =
        θ.1 ^ 2 * pR⁻¹ * (d i j - t i j) ^ 2 := fun i j => by
      rw [C.hnX, inner_zero_right, mul_zero, add_zero, inner_MX C, trL_MX C]
      simp only [d, t]
      rw [← sq_inv_sqrt Q]; ring
    simp_rw [e]
    have hb : ∀ i j, θ.1 ^ 2 * pR⁻¹ * (d i j - t i j) ^ 2 ≤ 2 * pR⁻¹ * t i j ^ 2 + 2 * pR⁻¹ * d i j ^ 2 :=
      fun i j => by
        have h0 : 0 ≤ pR⁻¹ * (d i j - t i j) ^ 2 := by positivity
        nlinarith [sq_nonneg (d i j + t i j), mul_nonneg hpi (sq_nonneg (d i j + t i j))]
    calc _ ≤ ∑ i, ∑ j, (2 * pR⁻¹ * t i j ^ 2 + 2 * pR⁻¹ * d i j ^ 2) :=
          sum_le_sum fun i _ => sum_le_sum fun j _ => hb i j
      _ = 2 * pR⁻¹ * (∑ i, ∑ j, t i j ^ 2) + 2 * pR⁻¹ * ∑ i, ∑ j, d i j ^ 2 := by
          simp only [Finset.sum_add_distrib, Finset.mul_sum]
      _ ≤ 2 * pR⁻¹ * (4 * kR * Est.froSq (mat A)) +
          2 * pR⁻¹ * (2 * vn (ofLp y) ^ 2 * vn (ofLp (m.X θ)) ^ 2) := by
          gcongr
          · exact sum_trace_Emat_sq _
          · exact sum_dot_Emat_sq _ _
      _ = _ := by rw [vn_ofLp, vn_ofLp]; ring
  have hψ : ∑ l, (-(θ.1 * Frozen.Core.trL (A ∘L m.M (C.e.symm (Sum.inr l)))) +
      (θ.1 * ⟪y, m.M (C.e.symm (Sum.inr l)) (m.X θ)⟫ + θ.2.1 * ⟪y, m.nv (C.e.symm (Sum.inr l))⟫)) ^ 2 ≤
      G0 C * ‖y‖ ^ 2 := by
    refine le_trans ?_ (sum_w_le C y)
    refine sum_le_sum fun l _ => ?_
    simp only [C.hMψ, ContinuousLinearMap.zero_apply, inner_zero_right, ContinuousLinearMap.comp_zero,
      map_zero, mul_zero, neg_zero, zero_add, mul_pow]
    nlinarith [sq_nonneg ⟪y, m.nv (C.e.symm (Sum.inr l))⟫]
  nlinarith

/-! ### Pointwise bounds in terms of `Z = 1 + ‖x‖/√n` -/

lemma Z_facts (Q : Consts ι κ) (r : ℝ) (hr : 0 ≤ r) :
    Real.sqrt nR + r = Real.sqrt nR * (1 + r / Real.sqrt nR) ∧
      r ^ 2 ≤ nR * (1 + r / Real.sqrt nR) ^ 2 ∧ 1 ≤ 1 + r / Real.sqrt nR := by
  have hn := nR_pos Q
  have hs : 0 < Real.sqrt nR := Real.sqrt_pos.2 hn
  have hq : 0 ≤ r / Real.sqrt nR := div_nonneg hr hs.le
  refine ⟨by field_simp, ?_, by linarith⟩
  have : r = Real.sqrt nR * (r / Real.sqrt nR) := by field_simp
  have h2 : r ^ 2 = nR * (r / Real.sqrt nR) ^ 2 := by
    conv_lhs => rw [this]
    rw [mul_pow, Real.sq_sqrt hn.le]
  rw [h2]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hq (by linarith) 2) hn.le

/-- The constant for observables. -/
noncomputable def KΦ {m : Frozen.Model Sp N} (C : Coords m Λ) (Q : Consts ι κ) : ℝ :=
  (2 * Q.α + G0 C) * Q.φ₁ ^ 2 / Q.μ ^ 2

/-- The constant for responses. -/
noncomputable def KΨ {m : Frozen.Model Sp N} (C : Coords m Λ) (Q : Consts ι κ) : ℝ :=
  8 * kR ^ 2 * (1 + Q.α) * Q.π₀ ^ 2 / Q.μ ^ 4 +
    (4 * Q.α + G0 C) * (Q.c₃ ^ 2 * kR ^ 2 * Q.π₀ ^ 2 * (1 + Q.α⁻¹) / Q.μ ^ 6)

lemma KΦ_nonneg {m : Frozen.Model Sp N} (C : Coords m Λ) (Q : Consts ι κ) : 0 ≤ KΦ C Q := by
  unfold KΦ; have := G0_nonneg C; have := Q.hα; positivity

lemma KΨ_nonneg {m : Frozen.Model Sp N} (C : Coords m Λ) (Q : Consts ι κ) : 0 ≤ KΨ C Q := by
  unfold KΨ; have := G0_nonneg C; have := Q.hα; have := Q.hμ; positivity

/-- `Σ_c (∂_{g_c}Φ)² ≤ K_Φ Z⁴/n`. -/
lemma gradΦ_Z {m : Frozen.Model Sp N} {C : Coords m Λ} {Q : Consts ι κ} {P : Sp →L[ℝ] Sp}
    {o : Frozen.Obs Sp} (H : Hyps C Q P o) (θ : Frozen.Par N) (h1 : |θ.1| ≤ 1) (h2 : |θ.2.1| ≤ 1) :
    ∑ c, (θ.1 * ⟪m.U o θ, m.M c (m.X θ)⟫ + θ.2.1 * ⟪m.U o θ, m.nv c⟫) ^ 2 ≤
      KΦ C Q * (1 + ‖m.X θ‖ / Real.sqrt nR) ^ 4 / nR := by
  have hn := nR_pos Q
  have hμ : 0 < Q.μ := Q.hμ
  set r := ‖m.X θ‖
  set Z := 1 + r / Real.sqrt nR
  obtain ⟨e1, e2, hZ⟩ := Z_facts Q r (norm_nonneg _)
  have hs : 0 < Real.sqrt nR := Real.sqrt_pos.2 hn
  -- ‖u‖² ≤ φ₁²Z²/(nμ²)
  have hU : ‖m.U o θ‖ ≤ Q.φ₁ * Z / (Real.sqrt nR * Q.μ) := by
    refine (m.norm_U_le o θ).trans ?_
    rw [← H.hμ, ← vn_ofLp]
    have := H.hg (m.X θ)
    rw [vn_ofLp (m.X θ), e1] at this
    calc vn (ofLp (o.gΦ (m.X θ))) / Q.μ ≤ Q.φ₁ * (Real.sqrt nR * Z) / nR / Q.μ :=
          div_le_div_of_nonneg_right this hμ.le
      _ = _ := by
          have hsq : Real.sqrt nR * Real.sqrt nR = nR := Real.mul_self_sqrt hn.le
          rw [div_div, div_eq_div_iff (by positivity) (by positivity)]
          linear_combination (Q.φ₁ * Z * Q.μ) * hsq
  have hU2 : ‖m.U o θ‖ ^ 2 ≤ Q.φ₁ ^ 2 * Z ^ 2 / (nR * Q.μ ^ 2) := by
    have h0 : 0 ≤ Q.φ₁ * Z / (Real.sqrt nR * Q.μ) := by have := Q.hφ₁; positivity
    calc ‖m.U o θ‖ ^ 2 ≤ (Q.φ₁ * Z / (Real.sqrt nR * Q.μ)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hU 2
      _ = _ := by rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt hn.le]
  -- 2r²/p + G₀ ≤ (2α + G₀)Z²
  have hA : 2 * pR⁻¹ * r ^ 2 + G0 C ≤ (2 * Q.α + G0 C) * Z ^ 2 := by
    rw [pinv_eq Q]
    have hG := G0_nonneg C
    have hZ2 : 1 ≤ Z ^ 2 := one_le_pow₀ hZ
    have : 2 * (Q.α / nR) * r ^ 2 ≤ 2 * Q.α * Z ^ 2 := by
      have := Q.hα
      calc 2 * (Q.α / nR) * r ^ 2 ≤ 2 * (Q.α / nR) * (nR * Z ^ 2) := by gcongr
        _ = 2 * Q.α * Z ^ 2 := by field_simp
    nlinarith
  have hy := gradΦ_sum C Q θ (m.U o θ) h1 h2
  refine hy.trans ?_
  have hA0 : 0 ≤ 2 * pR⁻¹ * r ^ 2 + G0 C := by have := G0_nonneg C; positivity
  calc (2 * pR⁻¹ * r ^ 2 + G0 C) * ‖m.U o θ‖ ^ 2 ≤
        ((2 * Q.α + G0 C) * Z ^ 2) * (Q.φ₁ ^ 2 * Z ^ 2 / (nR * Q.μ ^ 2)) :=
        mul_le_mul hA hU2 (sq_nonneg _) (by have := G0_nonneg C; have := Q.hα; positivity)
    _ = KΦ C Q * Z ^ 4 / nR := by unfold KΦ; field_simp

lemma card_sum : (Fintype.card (ι ⊕ κ) : ℝ) = nR + pR := by
  rw [Fintype.card_sum, Nat.cast_add]

lemma card_Ix : (Fintype.card Ix : ℝ) = (nR + pR) * kR := by
  rw [Fintype.card_prod, Nat.cast_mul, card_sum]

lemma np_sum (Q : Consts ι κ) : nR + pR = nR * (1 + Q.α⁻¹) := by
  have := pR_pos Q; have := Q.hα.ne'
  rw [Q.hnp]; field_simp

/-- `Σ_c (∂_{g_c}tr(ΠH⁻¹))² ≤ K_Ψ Z⁴/n`. -/
lemma gradΨ_Z {m : Frozen.Model Sp N} {C : Coords m Λ} {Q : Consts ι κ} {P : Sp →L[ℝ] Sp}
    {o : Frozen.Obs Sp} (H : Hyps C Q P o) (θ : Frozen.Par N) (h1 : |θ.1| ≤ 1) (h2 : |θ.2.1| ≤ 1) :
    ∑ c, (-(θ.1 * Frozen.Core.trL (m.Nop P θ ∘L m.M c)) +
      (θ.1 * ⟪m.vv P θ, m.M c (m.X θ)⟫ + θ.2.1 * ⟪m.vv P θ, m.nv c⟫)) ^ 2 ≤
      KΨ C Q * (1 + ‖m.X θ‖ / Real.sqrt nR) ^ 4 / nR := by
  have hn := nR_pos Q
  have hp := pR_pos Q
  have hμ : 0 < Q.μ := Q.hμ
  have hα := Q.hα
  set r := ‖m.X θ‖
  set Z := 1 + r / Real.sqrt nR
  obtain ⟨e1, e2, hZ⟩ := Z_facts Q r (norm_nonneg _)
  have hZ4 : 1 ≤ Z ^ 4 := one_le_pow₀ hZ
  have hZ2 : 1 ≤ Z ^ 2 := one_le_pow₀ hZ
  have hZ24 : Z ^ 2 ≤ Z ^ 4 := pow_le_pow_right₀ hZ (by norm_num)
  set ν := Q.μ⁻¹ * (Q.π₀ / nR) * Q.μ⁻¹
  have hν : 0 ≤ ν := by have := Q.hπ₀; positivity
  have hG : OpLe (𝔾[m] θ) Q.μ⁻¹ := by rw [H.hμ]; exact opLe_mat (m.norm_HiX_le θ)
  have hN : OpLe (mat (m.Nop P θ)) ν := by
    rw [mat_Nop]
    exact (hG.mul H.hP (by positivity)).mul hG (by have := Q.hπ₀; positivity)
  have hF := froSq_le hN
  rw [card_Ix] at hF
  have hw := Est.vn_wv_le Q.hc₃ hν (H.hT (m.X θ)) hN (Nm_symm m H.hPs θ)
  rw [card_sum] at hw
  have hv : ‖m.vv P θ‖ ≤ Q.μ⁻¹ * (Q.c₃ * kR * ν * Real.sqrt (nR + pR)) := by
    rw [← vn_ofLp, ofLp_vv C]
    exact (hG _).trans (mul_le_mul_of_nonneg_left hw (by positivity))
  have hv2 : ‖m.vv P θ‖ ^ 2 ≤ Q.c₃ ^ 2 * kR ^ 2 * Q.π₀ ^ 2 * (1 + Q.α⁻¹) / Q.μ ^ 6 / nR := by
    have h0 : 0 ≤ Q.μ⁻¹ * (Q.c₃ * kR * ν * Real.sqrt (nR + pR)) := by
      have := Q.hc₃; positivity
    calc ‖m.vv P θ‖ ^ 2 ≤ (Q.μ⁻¹ * (Q.c₃ * kR * ν * Real.sqrt (nR + pR))) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hv 2
      _ = _ := by
          rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), np_sum Q]
          simp only [ν]; field_simp
  have hA : 4 * pR⁻¹ * r ^ 2 + G0 C ≤ (4 * Q.α + G0 C) * Z ^ 2 := by
    rw [pinv_eq Q]
    have hG0 := G0_nonneg C
    have : 4 * (Q.α / nR) * r ^ 2 ≤ 4 * Q.α * Z ^ 2 := by
      calc 4 * (Q.α / nR) * r ^ 2 ≤ 4 * (Q.α / nR) * (nR * Z ^ 2) := by gcongr
        _ = 4 * Q.α * Z ^ 2 := by field_simp
    nlinarith
  have ht : 8 * kR * pR⁻¹ * Est.froSq (mat (m.Nop P θ)) ≤
      8 * kR ^ 2 * (1 + Q.α) * Q.π₀ ^ 2 / Q.μ ^ 4 / nR := by
    calc 8 * kR * pR⁻¹ * Est.froSq (mat (m.Nop P θ)) ≤ 8 * kR * pR⁻¹ * ((nR + pR) * kR * ν ^ 2) :=
          mul_le_mul_of_nonneg_left hF (by positivity)
      _ = 8 * kR ^ 2 * (1 + Q.α) * Q.π₀ ^ 2 / Q.μ ^ 4 / nR / nR := by
          rw [pinv_eq Q, np_sum Q]; simp only [ν]; field_simp; ring
      _ ≤ _ := by
          have h0 : 0 ≤ 8 * kR ^ 2 * (1 + Q.α) * Q.π₀ ^ 2 / Q.μ ^ 4 / nR := by
            have := Q.hπ₀; positivity
          exact div_le_self h0 Q.hn
  have hy := gradΨ_sum C Q (m.Nop P θ) θ (m.vv P θ) h1 h2
  refine hy.trans ?_
  have hKv : 0 ≤ Q.c₃ ^ 2 * kR ^ 2 * Q.π₀ ^ 2 * (1 + Q.α⁻¹) / Q.μ ^ 6 / nR := by positivity
  have h3 : (4 * pR⁻¹ * r ^ 2 + G0 C) * ‖m.vv P θ‖ ^ 2 ≤
      ((4 * Q.α + G0 C) * Z ^ 2) * (Q.c₃ ^ 2 * kR ^ 2 * Q.π₀ ^ 2 * (1 + Q.α⁻¹) / Q.μ ^ 6 / nR) :=
    mul_le_mul hA hv2 (sq_nonneg _) (by have := G0_nonneg C; positivity)
  have hT0 : 0 ≤ 8 * kR ^ 2 * (1 + Q.α) * Q.π₀ ^ 2 / Q.μ ^ 4 / nR := by
    have := Q.hπ₀; positivity
  have hB0 : 0 ≤ (4 * Q.α + G0 C) * (Q.c₃ ^ 2 * kR ^ 2 * Q.π₀ ^ 2 * (1 + Q.α⁻¹) / Q.μ ^ 6 / nR) := by
    have := G0_nonneg C; positivity
  calc _ ≤ 8 * kR ^ 2 * (1 + Q.α) * Q.π₀ ^ 2 / Q.μ ^ 4 / nR +
        ((4 * Q.α + G0 C) * Z ^ 2) * (Q.c₃ ^ 2 * kR ^ 2 * Q.π₀ ^ 2 * (1 + Q.α⁻¹) / Q.μ ^ 6 / nR) :=
        add_le_add ht h3
    _ ≤ 8 * kR ^ 2 * (1 + Q.α) * Q.π₀ ^ 2 / Q.μ ^ 4 / nR * Z ^ 4 +
        (4 * Q.α + G0 C) * (Q.c₃ ^ 2 * kR ^ 2 * Q.π₀ ^ 2 * (1 + Q.α⁻¹) / Q.μ ^ 6 / nR) * Z ^ 4 := by
        have := mul_le_mul_of_nonneg_left hZ24 hB0
        nlinarith [mul_le_mul_of_nonneg_left hZ4 hT0]
    _ = KΨ C Q * Z ^ 4 / nR := by unfold KΨ; field_simp

/-! ### Integration -/

local notation "γ" => gaussPi (N + 1)
local notation "θs" => Frozen.Core.thS

lemma sqrt_s_le {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) :
    |Real.sqrt s| ≤ 1 ∧ |Real.sqrt (1 - s)| ≤ 1 := by
  rw [abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_le_one,
    Real.sqrt_le_one]
  constructor <;> linarith [hs.1, hs.2]

lemma int_Z4 (m : Frozen.Model Sp N) (s nn : ℝ) :
    Integrable (fun g => (1 + ‖m.X (θs s g)‖ / Real.sqrt nn) ^ 4) γ := by
  have hc : Continuous (fun g : Fin (N + 1) → ℝ => m.X (Frozen.Core.th (Real.sqrt s) (Real.sqrt (1 - s)) g)) :=
    m.contDiff_X.continuous.comp (Frozen.Core.continuous_th _ _)
  have : PolyGrowth (fun z : Sp => (1 + ‖z‖ / Real.sqrt nn) ^ 4) := by
    have h := ((polyGrowth_const (E := Sp) 1).add (polyGrowth_norm.const_mul (Real.sqrt nn)⁻¹)).pow 4
    simpa [div_eq_inv_mul] using h
  exact (m.pg_comp_X (Real.sqrt s) (Real.sqrt (1 - s)) this).integrable
    ((continuous_const.add (hc.norm.div_const _)).pow 4).aestronglyMeasurable

lemma int_grad_le (m : Frozen.Model Sp N) (s : ℝ) {f : Fin (N + 1) → (Fin (N + 1) → ℝ) → ℝ}
    (hf : ∀ c, Integrable (fun g => f c g ^ 2) γ) {K M nn : ℝ} (hK : 0 ≤ K) (hn : 0 < nn)
    (hpt : ∀ g, ∑ c, f c g ^ 2 ≤ K * (1 + ‖m.X (θs s g)‖ / Real.sqrt nn) ^ 4 / nn)
    (hM : ∫ g, (1 + ‖m.X (θs s g)‖ / Real.sqrt nn) ^ 4 ∂γ ≤ M) :
    ∑ c, ∫ g, f c g ^ 2 ∂γ ≤ K * M / nn := by
  rw [← integral_finsetSum _ fun c _ => hf c]
  have hZ := int_Z4 m s nn
  calc ∫ g, ∑ c, f c g ^ 2 ∂γ ≤ ∫ g, K * (1 + ‖m.X (θs s g)‖ / Real.sqrt nn) ^ 4 / nn ∂γ :=
        integral_mono (integrable_finsetSum _ fun c _ => hf c) ((hZ.const_mul K).div_const nn) hpt
    _ = K * (∫ g, (1 + ‖m.X (θs s g)‖ / Real.sqrt nn) ^ 4 ∂γ) / nn := by
        rw [integral_div, integral_const_mul]
    _ ≤ K * M / nn := by gcongr

/-- **`lem:var`** (Paper I's model): every entry of `Γ_{L,R}(x_s)`, `χ_{L,R}(H_s⁻¹)` has variance
`≤ (K_Φ + K_Ψ) M₄ / n`. -/
theorem var_ent {m : Frozen.Model Sp N} {C : Coords m Λ} {Q : Consts ι κ} (H : MHyps C Q)
    (g4 : PolyGrowth (fun z : Sp => ‖m.D4 z‖)) {c₀ : ℝ} (hc₀ : 0 ≤ c₀)
    (hf0 : ‖m.gf 0‖ ≤ c₀ * Real.sqrt nR) {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) (i : Fin 4 × K × K) :
    ∫ g, ent m i (θs s g) ^ 2 ∂γ - (∫ g, ent m i (θs s g) ∂γ) ^ 2 ≤
      (KΦ C Q + KΨ C Q) * Frozen.Model.M4 m.μ c₀ (trace C.QR + trace C.QL) / nR := by
  have hn := nR_pos Q
  have hT : Tv m.nv ≤ (trace C.QR + trace C.QL) * nR := by rw [Tv_eq C (Q := Q), mul_comm]
  have hM := m.apriori4 hn hc₀ hf0 hT hs
  set M := Frozen.Model.M4 m.μ c₀ (trace C.QR + trace C.QL)
  have hM0 : 0 ≤ M := by
    have := m.hμ
    simp only [M, Frozen.Model.M4]
    have : 0 ≤ (1 + c₀ / m.μ) := by positivity
    positivity
  have hΦ0 := KΦ_nonneg C Q
  have hΨ0 := KΨ_nonneg C Q
  obtain ⟨h1, h2⟩ := sqrt_s_le hs
  set α := Real.sqrt s
  set β := Real.sqrt (1 - s)
  obtain ⟨j, a, b⟩ := i
  have Hj := hyps_obs H a b j
  -- observables
  have caseΦ : ∀ (o : Frozen.Obs Sp) (P' : Sp →L[ℝ] Sp), Hyps C Q P' o →
      (∀ g, ent m (j, a, b) (θs s g) = m.FΦ o α β g) →
      ∫ g, ent m (j, a, b) (θs s g) ^ 2 ∂γ - (∫ g, ent m (j, a, b) (θs s g) ∂γ) ^ 2 ≤
        (KΦ C Q + KΨ C Q) * M / nR := fun o P' Ho he => by
    simp_rw [he]
    refine (m.var_Φ o α β).trans ?_
    refine (int_grad_le m s (f := fun c g => m.FΦd o α β c g)
      (fun c => ((m.pg_FΦd o α β c).pow 2).integrable
        (((m.contDiff_FΦd o α β c).continuous.pow 2).aestronglyMeasurable)) hΦ0 hn
      (fun g => ?_) hM).trans ?_
    · simp_rw [m.FΦd_eq o α β, neg_sq]
      exact gradΦ_Z Ho (Frozen.Core.th α β g) h1 h2
    · gcongr; linarith
  have caseΨ : ∀ (P' : Sp →L[ℝ] Sp) (o : Frozen.Obs Sp), Hyps C Q P' o →
      (∀ g, ent m (j, a, b) (θs s g) = m.Ψ P' (Frozen.Core.th α β g)) →
      ∫ g, ent m (j, a, b) (θs s g) ^ 2 ∂γ - (∫ g, ent m (j, a, b) (θs s g) ∂γ) ^ 2 ≤
        (KΦ C Q + KΨ C Q) * M / nR := fun P' o Ho he => by
    simp_rw [he]
    refine (m.var_Ψ P' g4 α β).trans ?_
    refine (int_grad_le m s (f := fun c g => m.Ψd P' (Frozen.Core.th α β g) c)
      (fun c => (((m.pgP_Ψd P' c).comp (Frozen.Core.norm_th_le α β)).pow 2).integrable
        ((((m.contDiff_Ψd P' c).continuous.comp (Frozen.Core.continuous_th α β)).pow 2).aestronglyMeasurable))
      hΨ0 hn (fun g => ?_) hM).trans ?_
    · simp_rw [m.Ψd_eq P']
      exact gradΨ_Z Ho (Frozen.Core.th α β g) h1 h2
    · gcongr; linarith
  fin_cases j
  · exact caseΦ _ _ Hj fun g => by simp [ent, Frozen.Core.FΦ, obsΦ_L]; rfl
  · exact caseΦ _ _ Hj fun g => by simp [ent, Frozen.Core.FΦ, obsΦ_R]; rfl
  · exact caseΨ _ _ Hj fun g => by simp [ent, Ψ_χL]; rfl
  · exact caseΨ _ _ Hj fun g => by simp [ent, Ψ_χR]; rfl

/-! ### `∇⁴f` is bounded (from the row-wise `c₄` bound) -/

lemma dot_dblk_D4 {R : Type*} [Fintype R] [DecidableEq R] (F : R → K → K → K → K → ℝ)
    (a b : R × K → ℝ) (r : R) (z y : K → ℝ) :
    z ⬝ᵥ (Est.dblk (D4m F a b) r *ᵥ y) = Est.F4 (F r) (Est.blk a r) (Est.blk b r) z y := by
  simp only [dotProduct, mulVec, Est.dblk, D4m, ite_true, Est.F4, Est.blk, Finset.mul_sum,
    Finset.sum_mul]
  have e1 : ∀ f : K → K → K → K → ℝ,
      ∑ c, ∑ d, ∑ a', ∑ b', f c d a' b' = ∑ a', ∑ b', ∑ c, ∑ d, f c d a' b' := fun f => by
    calc ∑ c, ∑ d, ∑ a', ∑ b', f c d a' b' = ∑ c, ∑ a', ∑ b', ∑ d, f c d a' b' :=
          sum_congr rfl fun c _ => by
            rw [Finset.sum_comm]; exact sum_congr rfl fun a' _ => Finset.sum_comm
      _ = ∑ a', ∑ b', ∑ c, ∑ d, f c d a' b' := by
          rw [Finset.sum_comm]; exact sum_congr rfl fun a' _ => Finset.sum_comm
  rw [e1]
  exact sum_congr rfl fun a' _ => sum_congr rfl fun b' _ => sum_congr rfl fun c _ =>
    sum_congr rfl fun d _ => by ring

lemma opLe_D4m {R : Type*} [Fintype R] [DecidableEq R] {F : R → K → K → K → K → ℝ} {c₄ : ℝ}
    (hc : 0 ≤ c₄) (hF : ∀ r, QuadB (F r) c₄) (a b : R × K → ℝ) :
    OpLe (D4m F a b) (c₄ * vn a * vn b) := by
  refine Est.opLe_of_blockDiag (fun r r' x y h => by simp [D4m, h])
    (by have := Est.vn_nonneg a; have := Est.vn_nonneg b; positivity) fun r => ?_
  refine Est.opLe_of_bilin (by have := Est.vn_nonneg a; have := Est.vn_nonneg b; positivity)
    fun z y => ?_
  rw [dot_dblk_D4]
  have h := hF r (Est.blk a r) (Est.blk b r) z y
  have ha := Est.vn_blk_le a r
  have hb := Est.vn_blk_le b r
  have h0 := Est.vn_nonneg (Est.blk a r)
  have h1 := Est.vn_nonneg (Est.blk b r)
  have hz := Est.vn_nonneg z
  have hy := Est.vn_nonneg y
  refine h.trans ?_
  have : c₄ * vn (Est.blk a r) * vn (Est.blk b r) ≤ c₄ * vn a * vn b := by
    have := mul_le_mul ha hb h1 (Est.vn_nonneg a)
    nlinarith [mul_le_mul_of_nonneg_left this hc]
  have := mul_le_mul_of_nonneg_right this (mul_nonneg hz hy)
  nlinarith

lemma norm_le_of_opLe {A : Sp →L[ℝ] Sp} {c : ℝ} (hc : 0 ≤ c) (h : OpLe (mat A) c) : ‖A‖ ≤ c :=
  ContinuousLinearMap.opNorm_le_bound _ hc fun x => by
    rw [← vn_ofLp, ← vn_ofLp, ofLp_apply]; exact h _

/-- `‖∇⁴f(z)‖ ≤ c₄`, so `g4` holds. -/
lemma g4_of_coords {m : Frozen.Model Sp N} {C : Coords m Λ} {Q : Consts ι κ} (H : MHyps C Q) :
    PolyGrowth (fun z : Sp => ‖m.D4 z‖) := by
  have hc := Q.hc₄
  refine (polyGrowth_const Q.c₄).of_le fun z => ?_
  rw [abs_norm]
  refine ContinuousLinearMap.opNorm_le_bound _ hc fun a => ?_
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun b => ?_
  refine norm_le_of_opLe (by positivity) ?_
  rw [C.hD4, ← vn_ofLp, ← vn_ofLp]
  exact opLe_D4m hc (H.hF z) _ _

/-- **`thm:main`, first display, in Paper I's model, with `lem:apriori` and `lem:var` proved.**
Assume (A1)–(A3) in the form `MHyps` (row separability in derivative form, `c₃`, `c₄`, `μ`),
`‖∇f(0)‖ ≤ c₀√n`, and `β(0) = 0` (the fixed-point equations at `s = 0`). Then
`‖β(s)‖ ≤ n^{-1/2}(e^{Ks} − 1)` on `[0,1]`, where `K` depends only on
`(μ, c₃, π₀, φ₁, α, k, c₀, Q_L, Q_R)` and not on `n`. -/
theorem frozen_comparison_full [Nonempty K] {m : Frozen.Model Sp N} {C : Coords m Λ}
    {Q : Consts ι κ} (H : MHyps C Q) {c₀ : ℝ} (hc₀ : 0 ≤ c₀) (hf0 : ‖m.gf 0‖ ≤ c₀ * Real.sqrt nR) (h0 : βv C 0 = 0) :
    let M := Frozen.Model.M4 m.μ c₀ (trace C.QR + trace C.QL)
    let V := (KΦ C Q + KΨ C Q) * M
    ∀ s ∈ Set.Icc (0:ℝ) 1, ‖βv C s‖ ≤ Q.s⁻¹ * (Real.exp (Kc Q K M M (Cvar Q K V) * s) - 1) := by
  intro M V
  have g4 := g4_of_coords H
  have hM0 : 0 ≤ M := by
    have := m.hμ
    simp only [M, Frozen.Model.M4]
    have : 0 ≤ (1 + c₀ / m.μ) := by positivity
    positivity
  have hV : 0 ≤ V := mul_nonneg (add_nonneg (KΦ_nonneg C Q) (KΨ_nonneg C Q)) hM0
  exact frozen_comparison_var H g4 hc₀ hf0 hV
    (fun s hs i => by
      have := var_ent H g4 hc₀ hf0 (Set.Ioo_subset_Icc_self hs) i
      simpa [V, M, mul_div_assoc] using this) h0

/-- **`thm:main`, first display, from a nonzero start**, with `lem:apriori` and `lem:var` discharged:
`‖β(s)‖ + n^{-1/2} ≤ (‖β(0)‖ + n^{-1/2}) e^{Ks}`. -/
theorem frozen_comparison_full_start [Nonempty K] {m : Frozen.Model Sp N} {C : Coords m Λ}
    {Q : Consts ι κ} (H : MHyps C Q) {c₀ : ℝ} (hc₀ : 0 ≤ c₀) (hf0 : ‖m.gf 0‖ ≤ c₀ * Real.sqrt nR):
    let M := Frozen.Model.M4 m.μ c₀ (trace C.QR + trace C.QL)
    let V := (KΦ C Q + KΨ C Q) * M
    ∀ s ∈ Set.Icc (0:ℝ) 1, ‖βv C s‖ + Q.s⁻¹ ≤
      (‖βv C 0‖ + Q.s⁻¹) * Real.exp (Kc Q K M M (Cvar Q K V) * s) := by
  intro M V
  have g4 := g4_of_coords H
  have hM0 : 0 ≤ M := by
    have := m.hμ
    simp only [M, Frozen.Model.M4]
    have : 0 ≤ (1 + c₀ / m.μ) := by positivity
    positivity
  have hV : 0 ≤ V := mul_nonneg (add_nonneg (KΦ_nonneg C Q) (KΨ_nonneg C Q)) hM0
  exact frozen_comparison_var_start H g4 hc₀ hf0 hV
    (fun s hs i => by
      have := var_ent H g4 hc₀ hf0 (Set.Ioo_subset_Icc_self hs) i
      simpa [V, M, mul_div_assoc] using this)

end FrozenCGMT.Bridge
