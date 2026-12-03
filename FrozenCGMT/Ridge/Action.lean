/-
**The regularised ridge action** (`sec:ridge`): `prop:ridge-bd` and `thm:ridge`.

`L = (r, u)`, `R = (z, w̃)` (`Sum.inl` = first component), with the orthonormal Legendre basis on `[0, T]`:
`G = T Ĝ` (`G0`, `BEN/RowR`), `G⁻¹ = Γ` (`Gam`), `m = Λ_T = √T (P_l(1))_l` (`mT`). Row inputs: `(ε, b₂)` and `(w⋆, b₁)`.
* `fL_eq`, `fR_eq`: the quadratic row functions are the paper's `f^L(r, u)` and `f^R(z, a)`, with `w̃ = aGᵀ − w⋆mᵀ`.
* `ridgeL`, `ridgeR`: **`prop:ridge-bd`** (A2)–(A3) with `μ = c_reg`, min `= (r, w̃)`, max `= (u, z)`.
* `ridge_exists` (`S ∈ 𝒫` is part of `PopSol`), `ridge_unique`, `ridge_concl`, `ridge_first`: **`thm:ridge`**, for row
  inputs with finite fourth moments (the paper takes Gaussian ones).
-/
import FrozenCGMT.Ridge.Quad
import FrozenCGMT.BEN.RowR

open MeasureTheory RealInnerProductSpace Matrix FrozenCGMT.Bridge Filter Topology WithLp

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 400000

namespace FrozenCGMT.Ridge

open FrozenCGMT.BENRow (Jd sL sR Gam G0 pv G0_Gam G0_inj elim_dot Jd_sR norm_Jd Jd_Jd sL_sq sR_sq inner_Jd)

variable {Kg : ℕ}

local notation "Ib" => Fin Kg ⊕ Fin Kg
local notation "EB" => EuclideanSpace ℝ (Fin Kg ⊕ Fin Kg)
local notation "Eg" => EuclideanSpace ℝ (Fin Kg)
local notation "I1" => (1 : Matrix (Fin Kg) (Fin Kg) ℝ)

/-- The parameters `(T, λ, D, ν, φ, c_reg)` of the ridge action. -/
structure Par where
  T : ℝ
  lam : ℝ
  D : ℝ
  ν : ℝ
  φ : ℝ
  c : ℝ
  hT : 0 < T
  hD : 0 ≤ D
  hν : 0 ≤ ν
  hφ : 0 ≤ φ
  hc : 0 < c

variable (P : Par)

/-- `m_l = ∫₀ᵀ φ_l = Λ_l(T)`. -/
noncomputable def mT : Fin Kg → ℝ := √P.T • pv

/-- `G = T Ĝ`, `G_{lk} = ∫₀ᵀ φ_l Λ_k`. -/
noncomputable def GT : Matrix (Fin Kg) (Fin Kg) ℝ := P.T • G0

lemma GT_Gam (W : Fin Kg → ℝ) : GT P *ᵥ (Gam P.T *ᵥ W) = W := by
  rw [GT, smul_mulVec, G0_Gam, smul_smul, mul_inv_cancel₀ P.hT.ne', one_smul]

/-- `G⁻¹ = Γ` (the Galerkin integration matrix is invertible). -/
lemma Gam_GT (a : Fin Kg → ℝ) : Gam P.T *ᵥ (GT P *ᵥ a) = a := by
  apply G0_inj
  simp only [mulVecLin_apply]
  rw [G0_Gam, GT, smul_mulVec, smul_smul, inv_mul_cancel₀ P.hT.ne', one_smul]

/-- `q = G⁻ᵀ Λ_T`, so `a·Λ_T = q·(w̃ + w⋆ m)`. -/
noncomputable def qv : Fin Kg → ℝ := (Gam P.T)ᵀ *ᵥ mT P

/-- The `L`-row Hessian `∇²f^L`. -/
noncomputable def AL : Matrix Ib Ib ℝ := fromBlocks (P.c • I1) (-I1) (-I1) (-(P.ν + P.c) • I1)

/-- The `R`-row Hessian `∇²f^R` in the coordinates `(z, w̃)`. -/
noncomputable def AR : Matrix Ib Ib ℝ :=
  fromBlocks (-(2 * P.D + P.c) • I1) (Gam P.T + P.lam • I1) ((Gam P.T)ᵀ + P.lam • I1)
    (P.c • I1 + P.φ • vecMulVec (qv P) (qv P))

lemma AL_symm : (AL (Kg := Kg) P)ᵀ = AL P := by
  simp [AL, fromBlocks_transpose, transpose_smul]

lemma AR_symm : (AR (Kg := Kg) P)ᵀ = AR P := by
  simp [AR, fromBlocks_transpose, transpose_smul, transpose_add, transpose_vecMulVec]

/-! ### Coordinates -/

lemma ip_dot (v w : EB) : ⟪v, w⟫ = ofLp v ⬝ᵥ ofLp w := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]

lemma mclm_toLp {K : Type*} [Fintype K] [DecidableEq K] (M : Matrix K K ℝ) (y : K → ℝ) :
    mclm M (toLp 2 y) = toLp 2 (M *ᵥ y) := by
  ext a; rw [mclm_apply]; rfl

lemma mclm_symm' {K : Type*} [Fintype K] [DecidableEq K] {M : Matrix K K ℝ} (hM : Mᵀ = M)
    (v w : EuclideanSpace ℝ K) : ⟪mclm M v, w⟫ = ⟪v, mclm M w⟫ := by
  rw [inner_mclm, real_inner_comm, inner_mclm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [← congrFun (congrFun hM a) b, transpose_apply]; ring

lemma split_eq (w : EB) : w = toLp 2 (Sum.elim (fun l => w (Sum.inl l)) (fun l => w (Sum.inr l))) := by
  ext i; rcases i with i | i <;> rfl

lemma normsq (x y : Fin Kg → ℝ) : ‖(toLp 2 (Sum.elim x y) : EB)‖ ^ 2 = x ⬝ᵥ x + y ⬝ᵥ y := by
  rw [← real_inner_self_eq_norm_sq, ip_dot]; exact elim_dot _ _ _ _

lemma Jd_sL_toLp (x y : Fin Kg → ℝ) : Jd sL (toLp 2 (Sum.elim x y) : EB) = toLp 2 (Sum.elim (-x) y) := by
  ext i; rcases i with i | i <;> simp [sL]

lemma Jd_sR_toLp (x y : Fin Kg → ℝ) : Jd sR (toLp 2 (Sum.elim x y) : EB) = toLp 2 (Sum.elim x (-y)) := by
  ext i; rcases i with i | i <;> simp [sL, sR]

lemma dsq (x : Fin Kg → ℝ) : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg fun i _ => mul_self_nonneg _

lemma AL_mulVec (x y : Fin Kg → ℝ) :
    AL P *ᵥ Sum.elim x y = Sum.elim (P.c • x - y) (-x - (P.ν + P.c) • y) := by
  rw [AL, fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr]
  simp only [smul_mulVec, neg_mulVec, one_mulVec, neg_smul]
  simp only [sub_eq_add_neg]

lemma AR_mulVec (x y : Fin Kg → ℝ) :
    AR P *ᵥ Sum.elim x y = Sum.elim (-((2 * P.D + P.c) • x) + (Gam P.T *ᵥ y + P.lam • y))
      (((Gam P.T)ᵀ *ᵥ x + P.lam • x) + (P.c • y + (P.φ * (qv P ⬝ᵥ y)) • qv P)) := by
  rw [AR, fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr]
  simp only [smul_mulVec, add_mulVec, one_mulVec, neg_smul, neg_mulVec, vecMulVec_mulVec]
  congr 2
  congr 1
  ext i
  simp [mul_comm, mul_left_comm]
  ring

/-- **(A3), `L`-rows**: min `= r`, max `= u`, `μ = c_reg`. -/
theorem posL (w : EB) : P.c * ‖w‖ ^ 2 ≤ ⟪Jd sR (mclm (AL P) w), w⟫ := by
  rw [split_eq w]
  set x : Fin Kg → ℝ := fun l => w (Sum.inl l)
  set y : Fin Kg → ℝ := fun l => w (Sum.inr l)
  rw [inner_Jd, mclm_toLp, AL_mulVec, Jd_sR_toLp, normsq, ip_dot]
  show _ ≤ Sum.elim _ _ ⬝ᵥ Sum.elim _ _
  rw [elim_dot]
  simp only [sub_dotProduct, neg_dotProduct, dotProduct_neg, smul_dotProduct, smul_eq_mul]
  rw [dotProduct_comm y x]
  nlinarith [mul_nonneg P.hν (dsq y)]

/-- **(A3), `R`-rows**: max `= z`, min `= w̃`, `μ = c_reg`. -/
theorem posR (w : EB) : P.c * ‖w‖ ^ 2 ≤ ⟪Jd sL (mclm (AR P) w), w⟫ := by
  rw [split_eq w]
  set x : Fin Kg → ℝ := fun l => w (Sum.inl l)
  set y : Fin Kg → ℝ := fun l => w (Sum.inr l)
  rw [inner_Jd, mclm_toLp, AR_mulVec, Jd_sL_toLp, normsq, ip_dot]
  show _ ≤ Sum.elim _ _ ⬝ᵥ Sum.elim _ _
  rw [elim_dot]
  have t : ((Gam P.T)ᵀ *ᵥ x) ⬝ᵥ y = (Gam P.T *ᵥ y) ⬝ᵥ x := by
    rw [mulVec_transpose, ← dotProduct_mulVec, dotProduct_comm]
  simp only [add_dotProduct, neg_dotProduct, dotProduct_neg, smul_dotProduct, smul_eq_mul, t]
  rw [dotProduct_comm y x]
  nlinarith [mul_nonneg P.hD (dsq x), mul_nonneg P.hφ (mul_self_nonneg (qv P ⬝ᵥ y))]

/-! ### The row problems -/

/-- The `L`-row source: `(0, b₂ − ε m)`. -/
noncomputable def bL : ℝ × Eg →L[ℝ] EB :=
  LinearMap.toContinuousLinearMap
    { toFun := fun ξ => toLp 2 (Sum.elim (0 : Fin Kg → ℝ) (ofLp ξ.2 - ξ.1 • mT P))
      map_add' := fun ξ ξ' => by ext i; rcases i with i | i <;> simp; ring
      map_smul' := fun s ξ => by ext i; rcases i with i | i <;> simp; ring }

lemma bL_apply (ε : ℝ) (b : Eg) : bL P (ε, b) = toLp 2 (Sum.elim (0 : Fin Kg → ℝ) (ofLp b - ε • mT P)) := rfl

/-- The `R`-row source: `(w⋆(Γm + λm) + b₁, φ w⋆(q·m − 1) q)`. -/
noncomputable def bR : ℝ × Eg →L[ℝ] EB :=
  LinearMap.toContinuousLinearMap
    { toFun := fun ξ => toLp 2 (Sum.elim (ξ.1 • (Gam P.T *ᵥ mT P + P.lam • mT P) + ofLp ξ.2)
        ((ξ.1 * (P.φ * (qv (Kg := Kg) P ⬝ᵥ mT P - 1))) • qv P))
      map_add' := fun ξ ξ' => by ext i; rcases i with i | i <;> simp <;> ring
      map_smul' := fun s ξ => by ext i; rcases i with i | i <;> simp <;> ring }

lemma bR_apply (ws : ℝ) (b : Eg) : bR P (ws, b) =
    toLp 2 (Sum.elim (ws • (Gam P.T *ᵥ mT P + P.lam • mT P) + ofLp b)
        ((ws * (P.φ * (qv (Kg := Kg) P ⬝ᵥ mT P - 1))) • qv P)) := rfl

/-- **The `L`-rows of the ridge action.** -/
noncomputable def ridgeL : QuadSide (ℝ × Eg) Ib where
  μ := P.c
  hμ := P.hc
  J := Jd sR
  hJ v := (norm_Jd sR_sq v).le
  hJJ := Jd_Jd sR_sq
  A := mclm (AL P)
  symA := mclm_symm' (AL_symm P)
  pos := posL P
  b := bL P
  d _ := 0
  hd := continuous_const
  dc := 0
  hdc _ := by simp

/-- **The `R`-rows of the ridge action.** -/
noncomputable def ridgeR : QuadSide (ℝ × Eg) Ib where
  μ := P.c
  hμ := P.hc
  J := Jd sL
  hJ v := (norm_Jd sL_sq v).le
  hJJ := Jd_Jd sL_sq
  A := mclm (AR P)
  symA := mclm_symm' (AR_symm P)
  pos := posR P
  b := bR P
  d ξ := P.φ / 2 * (ξ.1 * (qv (Kg := Kg) P ⬝ᵥ mT P - 1)) ^ 2
  hd := by fun_prop
  dc := P.φ / 2 * (qv (Kg := Kg) P ⬝ᵥ mT P - 1) ^ 2
  hdc ξ := by
    have h1 : 0 ≤ P.φ / 2 * (qv (Kg := Kg) P ⬝ᵥ mT P - 1) ^ 2 :=
      mul_nonneg (by linarith [P.hφ]) (sq_nonneg _)
    have h2 : ξ.1 ^ 2 ≤ ‖ξ‖ ^ 2 := by
      rw [← sq_abs, ← Real.norm_eq_abs]
      exact pow_le_pow_left₀ (norm_nonneg _) (norm_fst_le ξ) 2
    rw [mul_pow, abs_of_nonneg (mul_nonneg (by linarith [P.hφ]) (mul_nonneg (sq_nonneg _) (sq_nonneg _)))]
    nlinarith [mul_le_mul_of_nonneg_left h2 h1]

/-! ### The action is the paper's -/

/-- **The `L`-row function**:
`f^L(r, u) = −u·(εm + r) − (ν/2)|u|² + (c/2)(|r|² − |u|²) + u·b₂`. -/
theorem fL_eq (ε : ℝ) (b r u : Fin Kg → ℝ) :
    (ridgeL P).fn (ε, toLp 2 b) (toLp 2 (Sum.elim r u)) =
      -(u ⬝ᵥ (ε • mT P + r)) - P.ν / 2 * (u ⬝ᵥ u) + P.c / 2 * (r ⬝ᵥ r - u ⬝ᵥ u) + u ⬝ᵥ b := by
  show 1 / 2 * ⟪mclm (AL P) (toLp 2 (Sum.elim r u)), toLp 2 (Sum.elim r u)⟫ +
    ⟪bL P (ε, toLp 2 b), toLp 2 (Sum.elim r u)⟫ + 0 = _
  rw [mclm_toLp, AL_mulVec, bL_apply, ip_dot, ip_dot]
  show 1 / 2 * (Sum.elim _ _ ⬝ᵥ Sum.elim _ _) + Sum.elim _ _ ⬝ᵥ Sum.elim _ _ + 0 = _
  rw [elim_dot, elim_dot]
  simp only [sub_dotProduct, neg_dotProduct, dotProduct_add, dotProduct_smul, smul_dotProduct, smul_eq_mul,
    zero_dotProduct]
  rw [dotProduct_comm u r, dotProduct_comm u (mT P), dotProduct_comm u b]
  ring

/-- **The `R`-row function**: with `w̃ = Ga − w⋆m`,
`f^R(z, a) = z·a + λ z·Ga + (φ/2)(a·Λ_T − w⋆)² + (c/2)|Ga − w⋆m|² − (D + c/2)|z|² + z·b₁`. -/
theorem fR_eq (ws : ℝ) (b z a : Fin Kg → ℝ) :
    (ridgeR P).fn (ws, toLp 2 b) (toLp 2 (Sum.elim z (GT P *ᵥ a - ws • mT P))) =
      z ⬝ᵥ a + P.lam * (z ⬝ᵥ (GT P *ᵥ a)) + P.φ / 2 * (a ⬝ᵥ mT P - ws) ^ 2 +
        P.c / 2 * ((GT P *ᵥ a - ws • mT P) ⬝ᵥ (GT P *ᵥ a - ws • mT P)) -
        (P.D + P.c / 2) * (z ⬝ᵥ z) + z ⬝ᵥ b := by
  set y : Fin Kg → ℝ := GT P *ᵥ a - ws • mT P with hy
  have hG : GT P *ᵥ a = y + ws • mT P := by rw [hy]; abel
  have ha : a = Gam P.T *ᵥ y + ws • (Gam P.T *ᵥ mT P) := by
    rw [← mulVec_smul, ← mulVec_add, ← hG, Gam_GT]
  have hq : a ⬝ᵥ mT P = qv P ⬝ᵥ y + ws * (qv (Kg := Kg) P ⬝ᵥ mT P) := by
    have e : ∀ v : Fin Kg → ℝ, (Gam P.T *ᵥ v) ⬝ᵥ mT P = qv P ⬝ᵥ v := fun v => by
      rw [qv, mulVec_transpose, ← dotProduct_mulVec, dotProduct_comm]
    rw [ha, add_dotProduct, smul_dotProduct, e, e, smul_eq_mul]
  have hz : z ⬝ᵥ a = z ⬝ᵥ (Gam P.T *ᵥ y) + ws * (z ⬝ᵥ (Gam P.T *ᵥ mT P)) := by
    rw [ha, dotProduct_add, dotProduct_smul, smul_eq_mul]
  rw [hq, hz, hG]
  show 1 / 2 * ⟪mclm (AR P) (toLp 2 (Sum.elim z y)), toLp 2 (Sum.elim z y)⟫ +
    ⟪bR P (ws, toLp 2 b), toLp 2 (Sum.elim z y)⟫ +
    P.φ / 2 * (ws * (qv (Kg := Kg) P ⬝ᵥ mT P - 1)) ^ 2 = _
  rw [mclm_toLp, AR_mulVec, bR_apply, ip_dot, ip_dot]
  show 1 / 2 * (Sum.elim _ _ ⬝ᵥ Sum.elim _ _) + Sum.elim _ _ ⬝ᵥ Sum.elim _ _ + _ = _
  rw [elim_dot, elim_dot]
  have t : ((Gam P.T)ᵀ *ᵥ z) ⬝ᵥ y = (Gam P.T *ᵥ y) ⬝ᵥ z := by
    rw [mulVec_transpose, ← dotProduct_mulVec, dotProduct_comm]
  simp only [add_dotProduct, neg_dotProduct, dotProduct_add, dotProduct_smul, smul_dotProduct, smul_eq_mul, t]
  rw [dotProduct_comm z (Gam P.T *ᵥ y), dotProduct_comm z (Gam P.T *ᵥ mT P), dotProduct_comm z y,
    dotProduct_comm z (mT P), dotProduct_comm z b]
  ring

/-! ### `prop:ridge-bd` and `thm:ridge` -/

section Main

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  {Q : Est.Consts ι κ} (hμ : Q.μ = P.c) (hQ : RowData.QOk Q)
  {PL PR : Measure (ℝ × EuclideanSpace ℝ (Fin Kg))} [IsProbabilityMeasure PL] [IsProbabilityMeasure PR]
  (h4L : Integrable (fun ξ : ℝ × EuclideanSpace ℝ (Fin Kg) => ‖ξ‖ ^ 4) PL)
  (h4R : Integrable (fun ξ : ℝ × EuclideanSpace ℝ (Fin Kg) => ‖ξ‖ ^ 4) PR)

include hμ hQ h4L h4R in
/-- **`prop:ridge-bd`**: the ridge action satisfies (A1)–(A3) with `μ = c_reg`. -/
theorem ridge_popHyp : PopHyp Q (ridgeL (Kg := Kg) P).toSide (ridgeR P).toSide PL PR :=
  quad_popHyp hμ.symm hμ.symm
    (by show Jd sL = -Jd sR; rw [Jd_sR, neg_neg]) hQ (sq_of_four h4L) (sq_of_four h4R)

include hμ hQ h4L h4R in
/-- **`prop:ridge-bd`**: the fixed point exists, with Onsager matrices in the cone `𝒫` (part of `PopSol`). -/
theorem ridge_exists : Nonempty (PopSol Q (ridgeL (Kg := Kg) P).toSide (ridgeR P).toSide PL PR) :=
  popSol_exists (ridge_popHyp P hμ hQ h4L h4R)

variable (S : PopSol Q (ridgeL (Kg := Kg) P).toSide (ridgeR P).toSide PL PR)

/-- **`prop:ridge-bd`**: `‖H_s⁻¹‖ ≤ 1/c_reg` for every `s`, every realisation of `X` and every `x`. -/
theorem ridge_hess_inv (ξ : ι → ℝ × EuclideanSpace ℝ (Fin Kg)) (ς : κ → ℝ × EuclideanSpace ℝ (Fin Kg))
    (θ : Frozen.Par (NC ι κ Ib)) :
    ‖(S.mdl (ridge_popHyp P hμ hQ h4L h4R) ξ ς).HiX θ‖ ≤ P.c⁻¹ := by
  rw [← hμ]
  exact (S.mdl (ridge_popHyp P hμ hQ h4L h4R) ξ ς).norm_HiX_le θ

/-- **`thm:ridge`**: the values of `thm:main`, `cor:rowlaw` (and `thm:obs`, `cor:obs-smooth` in the form `Concl`). -/
theorem ridge_concl [Nonempty Ib] [Nonempty ι] [Nonempty κ]
    (w₀ : (ι → ℝ × EuclideanSpace ℝ (Fin Kg)) × (κ → ℝ × EuclideanSpace ℝ (Fin Kg))) :
    Concl (S.family (ridge_popHyp P hμ hQ h4L h4R) w₀) PL PR :=
  S.concl _ ((ridgeL P).integrable_grad 4 h4L) ((ridgeR P).integrable_grad 4 h4R)
    ((ridgeL P).growth h4L) ((ridgeR P).growth h4R) w₀

/-- **`thm:ridge`**: the first display of `thm:main`, for row inputs in the good events. -/
theorem ridge_first [Nonempty Ib] {ξ : ι → ℝ × EuclideanSpace ℝ (Fin Kg)}
    {ς : κ → ℝ × EuclideanSpace ℝ (Fin Kg)} {c₀ : ℝ} (hc₀ : 0 ≤ c₀)
    (hg0 : ∑ i, ‖(ridgeL P).toSide.g (ξ i) 0‖ ^ 2 + ∑ j, ‖(ridgeR P).toSide.g (ς j) 0‖ ^ 2 ≤
      c₀ ^ 2 * (Fintype.card ι : ℝ)) {d : ℝ} (hd : 0 ≤ d)
    (hL : GoodL (S.crd (ridge_popHyp P hμ hQ h4L h4R) ξ ς) Q ((ridgeL P).toSide.withT S.tL) PL d ξ)
    (hR : GoodR (S.crd (ridge_popHyp P hμ hQ h4L h4R) ξ ς) Q ((ridgeR P).toSide.withT S.tR) PR d ς) :
    ∀ s ∈ Set.Icc (0:ℝ) 1, ‖βv (S.crd (ridge_popHyp P hμ hQ h4L h4R) ξ ς) s‖ ≤
      Q.s⁻¹ * ((1 + d) * Real.exp (Kbc (S.crd (ridge_popHyp P hμ hQ h4L h4R) ξ ς) Q Ib c₀) - 1) :=
  S.first (ridge_popHyp P hμ hQ h4L h4R) hc₀ hg0 hd hL hR

include hμ hQ h4L h4R in
/-- **The fixed point of the ridge action is unique** (`cor:fp-unique`). -/
theorem ridge_unique [Nonempty Ib] [Nonempty ι] [Nonempty κ]
    (S' : PopSol Q (ridgeL (Kg := Kg) P).toSide (ridgeR P).toSide PL PR) :
    S.QL = S'.QL ∧ S.QR = S'.QR ∧ S.tL = S'.tL ∧ S.tR = S'.tR :=
  S.unique S' (ridge_popHyp P hμ hQ h4L h4R) ((ridgeL P).integrable_grad 4 h4L)
    ((ridgeR P).integrable_grad 4 h4R)

end Main

end FrozenCGMT.Ridge
