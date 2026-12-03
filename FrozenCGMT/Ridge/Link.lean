/-
**The frozen Hessian of a quadratic problem is `Hm`, and `prop:svd` applies to it.**

* `HX_mat`: `H_s = Hm(A_L + (1−s)t_L, A_R + (1−s)t_R, √s X)`, independently of `x`, the row inputs and the sources.
* `blk`: the inverse `H(σ)⁻¹` of one `2k × 2k` block. By block-definiteness it exists for every real `σ`, is continuous
  in `σ` and has entries `≤ 2/μ` (`Hs_blk`, `continuous_blk`, `abs_blk_le`).
* `esd X`: the empirical law of the eigenvalues of `XᵀX`, as a probability measure on `[0, ∞)`.
* `chiR_esd`, `chiL_esd`: **`prop:svd`**, the responses are linear statistics of `esd X`.
-/
import FrozenCGMT.Ridge.Quad
import FrozenCGMT.Ridge.SVD

open MeasureTheory RealInnerProductSpace Matrix Finset FrozenCGMT.Bridge WithLp
open scoped NNReal ENNReal Kronecker

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxSynthPendingDepth 3

namespace FrozenCGMT.Ridge

open FrozenCGMT.Est (bd χL χR Emat)

variable {ι κ ρ K : Type*} [Fintype ι] [Fintype κ] [Fintype ρ] [Fintype K]
  [DecidableEq ι] [DecidableEq κ] [DecidableEq ρ] [DecidableEq K]

local notation "EK" => EuclideanSpace ℝ K

/-! ### The inverse of one block -/

section Block

variable {μ : ℝ} {J : EuclideanSpace ℝ K →L[ℝ] EuclideanSpace ℝ K} {AL AR : Matrix K K ℝ}

/-- An involution with `‖J‖ ≤ 1` is symmetric. -/
lemma J_symm (hJ : ∀ v, ‖J v‖ ≤ ‖v‖) (hJJ : ∀ v, J (J v) = v) (v w : EK) : ⟪J v, w⟫ = ⟪v, J w⟫ := by
  have hn : ∀ v, ‖J v‖ = ‖v‖ := fun v => le_antisymm (hJ v) (by simpa [hJJ] using hJ (J v))
  let L : EK →ₗᵢ[ℝ] EK := ⟨J.toLinearMap, hn⟩
  have h := L.inner_map_map (J v) w
  have e : L (J v) = v := hJJ v
  rw [e] at h
  exact h.symm

/-- Block-definiteness of a pair of row Hessians. -/
structure BD (μ : ℝ) (J : EuclideanSpace ℝ K →L[ℝ] EuclideanSpace ℝ K) (AL AR : Matrix K K ℝ) : Prop where
  hμ : 0 < μ
  hJ : ∀ v, ‖J v‖ ≤ ‖v‖
  hJJ : ∀ v, J (J v) = v
  posL : ∀ w, μ * ‖w‖ ^ 2 ≤ ⟪J (mclm AL w), w⟫
  posR : ∀ w, μ * ‖w‖ ^ 2 ≤ -⟪J (mclm AR w), w⟫

variable (B : BD μ J AL AR)
include B

lemma BD.coer (σ : ℝ) (y z : EK) :
    μ * (‖y‖ ^ 2 + ‖z‖ ^ 2) ≤ ‖mclm AL y + σ • z‖ * ‖y‖ + ‖σ • y + mclm AR z‖ * ‖z‖ := by
  have h1 := B.posL y
  have h2 := B.posR z
  have h3 : ⟪J (mclm AL y + σ • z), y⟫ ≤ ‖mclm AL y + σ • z‖ * ‖y‖ :=
    (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (B.hJ _) (norm_nonneg _))
  have h4 : -⟪J (σ • y + mclm AR z), z⟫ ≤ ‖σ • y + mclm AR z‖ * ‖z‖ :=
    (neg_le_abs _).trans ((abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right (B.hJ _) (norm_nonneg _)))
  rw [map_add, map_smul, inner_add_left, real_inner_smul_left] at h3 h4
  have h5 : ⟪J z, y⟫ = ⟪J y, z⟫ := by rw [J_symm B.hJ B.hJJ, real_inner_comm]
  rw [h5] at h3
  nlinarith

lemma Hs_toLp (σ : ℝ) (v : K ⊕ K → ℝ) :
    Hs AL AR σ *ᵥ v = Sum.elim (ofLp (mclm AL (toLp 2 (v ∘ Sum.inl)) + σ • toLp 2 (v ∘ Sum.inr)))
      (ofLp (σ • toLp 2 (v ∘ Sum.inl) + mclm AR (toLp 2 (v ∘ Sum.inr)))) := by
  rw [Hs, fromBlocks_mulVec]
  funext i
  rcases i with i | i <;> simp [mclm_apply, mulVec, dotProduct, Matrix.one_apply, Matrix.smul_apply]

lemma BD.inj (σ : ℝ) : Function.Injective (Hs AL AR σ).mulVec := by
  intro v v' hv
  have h0 : Hs AL AR σ *ᵥ (v - v') = 0 := by rw [mulVec_sub]; exact sub_eq_zero.2 hv
  rw [Hs_toLp B] at h0
  set w := v - v'
  have h1 : mclm AL (toLp 2 (w ∘ Sum.inl)) + σ • toLp 2 (w ∘ Sum.inr) = 0 := by
    ext a; exact congrFun h0 (Sum.inl a)
  have h2 : σ • toLp 2 (w ∘ Sum.inl) + mclm AR (toLp 2 (w ∘ Sum.inr)) = 0 := by
    ext a; exact congrFun h0 (Sum.inr a)
  have h := B.coer σ (toLp 2 (w ∘ Sum.inl)) (toLp 2 (w ∘ Sum.inr))
  rw [h1, h2, norm_zero, zero_mul, zero_mul, add_zero] at h
  have hμ := B.hμ
  have hs : ‖(toLp 2 (w ∘ Sum.inl) : EK)‖ ^ 2 + ‖(toLp 2 (w ∘ Sum.inr) : EK)‖ ^ 2 ≤ 0 := by
    by_contra hc; push Not at hc; nlinarith [mul_pos hμ hc]
  have hy : (toLp 2 (w ∘ Sum.inl) : EK) = 0 := by
    rw [← norm_eq_zero, ← sq_eq_zero_iff]; nlinarith [sq_nonneg ‖(toLp 2 (w ∘ Sum.inl) : EK)‖, sq_nonneg ‖(toLp 2 (w ∘ Sum.inr) : EK)‖]
  have hz : (toLp 2 (w ∘ Sum.inr) : EK) = 0 := by
    rw [← norm_eq_zero, ← sq_eq_zero_iff]; nlinarith [sq_nonneg ‖(toLp 2 (w ∘ Sum.inl) : EK)‖, sq_nonneg ‖(toLp 2 (w ∘ Sum.inr) : EK)‖]
  refine sub_eq_zero.1 (funext fun i => ?_)
  rcases i with a | a
  · exact congrArg (fun y : EK => y a) hy
  · exact congrArg (fun y : EK => y a) hz

omit B in
/-- `H(σ)⁻¹`. -/
noncomputable def blk (AL AR : Matrix K K ℝ) (σ : ℝ) : Matrix (K ⊕ K) (K ⊕ K) ℝ := (Hs AL AR σ)⁻¹

lemma BD.isUnit_det (σ : ℝ) : IsUnit (Hs AL AR σ).det :=
  (Matrix.isUnit_iff_isUnit_det _).1 (Matrix.mulVec_injective_iff_isUnit.1 (B.inj σ))

/-- `H(σ) H(σ)⁻¹ = 1` for every real `σ`. -/
lemma BD.Hs_blk (σ : ℝ) : Hs AL AR σ * blk AL AR σ = 1 := mul_nonsing_inv _ (B.isUnit_det σ)

lemma BD.continuous_blk : Continuous (blk AL AR) := by
  have hc : Continuous (Hs AL AR) := by
    refine continuous_matrix fun i j => ?_
    rcases i with i | i <;> rcases j with j | j <;>
      simp only [Hs, fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂,
        Matrix.smul_apply, smul_eq_mul]
    exacts [continuous_const, continuous_id.mul continuous_const, continuous_id.mul continuous_const,
      continuous_const]
  have e : blk AL AR = fun σ => ((Hs AL AR σ).det)⁻¹ • (Hs AL AR σ).adjugate := by
    funext σ; rw [blk, Matrix.inv_def, Ring.inverse_eq_inv']
  rw [e]
  exact (hc.matrix_det.inv₀ fun σ => (B.isUnit_det σ).ne_zero).smul hc.matrix_adjugate

/-- **The entries of `H(σ)⁻¹` are bounded by `2/μ`**, uniformly in `σ`. -/
lemma BD.abs_blk_le (σ : ℝ) (i j : K ⊕ K) : |blk AL AR σ i j| ≤ 2 / μ := by
  have hμ := B.hμ
  set v : K ⊕ K → ℝ := blk AL AR σ *ᵥ Pi.single j 1 with hv
  have hvi : blk AL AR σ i j = v i := by simp [hv]
  have hH : Hs AL AR σ *ᵥ v = Pi.single j 1 := by rw [hv, mulVec_mulVec, B.Hs_blk, one_mulVec]
  set y : EK := toLp 2 (v ∘ Sum.inl)
  set z : EK := toLp 2 (v ∘ Sum.inr)
  rw [Hs_toLp B] at hH
  have hsq : ∀ (u : EK) (f : K → K ⊕ K), Function.Injective f →
      (∀ a, u a = (Pi.single j (1:ℝ) : K ⊕ K → ℝ) (f a)) → ‖u‖ ≤ 1 := by
    intro u f hf hu
    have h1 : ‖u‖ ^ 2 ≤ 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp only [hu, Real.norm_eq_abs, sq_abs]
      calc ∑ a, (Pi.single j (1:ℝ) : K ⊕ K → ℝ) (f a) ^ 2
          = ∑ x ∈ univ.image f, (Pi.single j (1:ℝ) : K ⊕ K → ℝ) x ^ 2 :=
            (Finset.sum_image (f := fun x => (Pi.single j (1:ℝ) : K ⊕ K → ℝ) x ^ 2) fun a _ b _ h => hf h).symm
        _ ≤ ∑ x, (Pi.single j (1:ℝ) : K ⊕ K → ℝ) x ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _
        _ = 1 := by simp [Pi.single_apply]
    nlinarith [norm_nonneg u]
  have hp : ‖mclm AL y + σ • z‖ ≤ 1 := hsq _ Sum.inl Sum.inl_injective fun a => congrFun hH (Sum.inl a)
  have hq : ‖σ • y + mclm AR z‖ ≤ 1 := hsq _ Sum.inr Sum.inr_injective fun a => congrFun hH (Sum.inr a)
  have hc := B.coer σ y z
  have hy := norm_nonneg y
  have hz := norm_nonneg z
  have hc' : μ * (‖y‖ ^ 2 + ‖z‖ ^ 2) ≤ ‖y‖ + ‖z‖ :=
    hc.trans (add_le_add (by nlinarith) (by nlinarith))
  have hM : ∀ r : ℝ, 0 ≤ r → r ^ 2 ≤ ‖y‖ ^ 2 + ‖z‖ ^ 2 → ‖y‖ ≤ r → ‖z‖ ≤ r → r ≤ 2 / μ := by
    intro r hr h1 h2 h3
    rw [le_div_iff₀ hμ]
    by_contra hcon
    push Not at hcon
    have hr' : 0 < r := by by_contra h; push Not at h; nlinarith
    have : μ * r ^ 2 ≤ 2 * r := (mul_le_mul_of_nonneg_left h1 hμ.le).trans (hc'.trans (by linarith))
    nlinarith [mul_lt_mul_of_pos_right hcon hr']
  have hmax : max ‖y‖ ‖z‖ ≤ 2 / μ := by
    refine hM _ (le_max_of_le_left hy) ?_ (le_max_left _ _) (le_max_right _ _)
    rcases max_cases ‖y‖ ‖z‖ with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> nlinarith
  rw [hvi]
  rcases i with a | a
  · exact (PiLp.norm_apply_le y a).trans ((le_max_left _ _).trans hmax)
  · exact (PiLp.norm_apply_le z a).trans ((le_max_right _ _).trans hmax)

/-- `A_L A_L⁻¹ = 1`. -/
lemma BD.AL_inv : AL * AL⁻¹ = 1 := by
  refine mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 (Matrix.mulVec_injective_iff_isUnit.1 ?_))
  intro v v' hv
  have h0 : mclm AL (toLp 2 (v - v')) = 0 := by
    ext a
    rw [mclm_apply]
    have : AL *ᵥ (v - v') = 0 := by rw [mulVec_sub]; exact sub_eq_zero.2 hv
    exact congrFun this a
  have h := B.posL (toLp 2 (v - v'))
  rw [h0, map_zero, inner_zero_left] at h
  have hμ := B.hμ
  have hn : (toLp 2 (v - v') : EK) = 0 := by
    rw [← norm_eq_zero, ← sq_eq_zero_iff]
    nlinarith [sq_nonneg ‖(toLp 2 (v - v') : EK)‖]
  exact sub_eq_zero.1 (funext fun a => congrArg (fun y : EK => y a) hn)

end Block

/-! ### The frozen Hessian -/

/-- `X_ij = g_(i,j)/√p`. -/
noncomputable def Xg (g : Fin (NC ι κ K + 1) → ℝ) : Matrix ι κ ℝ :=
  fun i j => (√(Fintype.card κ : ℝ))⁻¹ * g (eC.symm (Sum.inl (i, j)))

/-- The matrix of `A`. -/
noncomputable def QuadSide.Am {Ξ : Type*} [NormedAddCommGroup Ξ] [NormedSpace ℝ Ξ] (F : QuadSide Ξ K) :
    Matrix K K ℝ := (Matrix.toEuclideanCLM (n := K) (𝕜 := ℝ)).symm F.A

lemma QuadSide.mclm_Am {Ξ : Type*} [NormedAddCommGroup Ξ] [NormedSpace ℝ Ξ] (F : QuadSide Ξ K) :
    mclm F.Am = F.A := (Matrix.toEuclideanCLM (n := K) (𝕜 := ℝ)).apply_symm_apply F.A

lemma mclm_add (A B : Matrix K K ℝ) : mclm (A + B) = mclm A + mclm B :=
  map_add (Matrix.toEuclideanCLM (n := K) (𝕜 := ℝ)) A B

lemma mclm_smul (c : ℝ) (A : Matrix K K ℝ) : mclm (c • A) = c • mclm A :=
  map_smul (Matrix.toEuclideanCLM (n := K) (𝕜 := ℝ)) c A

lemma bd_add (A B A' B' : Matrix K K ℝ) :
    bd (ι := ι) (κ := κ) A B + bd A' B' = bd (A + A') (B + B') := by
  simp only [bd_kron, kronecker_add]; abel

lemma bd_smul' (c : ℝ) (A B : Matrix K K ℝ) : c • bd (ι := ι) (κ := κ) A B = bd (c • A) (c • B) := by
  simp only [bd_kron, kronecker_smul, smul_add]

lemma bd_neg (A B : Matrix K K ℝ) : -bd (ι := ι) (κ := κ) A B = bd (-A) (-B) := by
  have := bd_smul' (ι := ι) (κ := κ) (-1) A B
  simpa using this

section Hess

variable {ΞL ΞR : Type*} [NormedAddCommGroup ΞL] [NormedSpace ℝ ΞL] [NormedAddCommGroup ΞR] [NormedSpace ℝ ΞR]
  [MeasurableSpace ΞL] [MeasurableSpace ΞR] [OpensMeasurableSpace ΞL] [OpensMeasurableSpace ΞR]
  [SecondCountableTopology ΞL] [SecondCountableTopology ΞR]
  {Q : Est.Consts ι κ} {FL : QuadSide ΞL K} {FR : QuadSide ΞR K} {PL : Measure ΞL} {PR : Measure ΞR}
  (S : PopSol Q FL.toSide FR.toSide PL PR) (H : PopHyp Q FL.toSide FR.toSide PL PR)

/-- `A_{L,s} = A_L + b² t_L` (`b² = 1 − s`, `t_L = −χ⁰_R = 2S_L`). -/
noncomputable def AsL (b2 : ℝ) : Matrix K K ℝ := FL.Am + b2 • (S.tL : Matrix K K ℝ)
/-- `A_{R,s} = A_R + b² t_R`. -/
noncomputable def AsR (b2 : ℝ) : Matrix K K ℝ := FR.Am + b2 • (S.tR : Matrix K K ℝ)

include H in
/-- **Block-definiteness along the path.** -/
theorem bd_path {b2 : ℝ} (hb : 0 ≤ b2) : BD Q.μ FL.J (AsL S b2) (AsR S b2) where
  hμ := Q.hμ
  hJ := FL.hJ
  hJJ := FL.hJJ
  posL w := by
    have h1 := FL.pos w
    have h2 : 0 ≤ ⟪FL.J (mclm (S.tL : Matrix K K ℝ) w), w⟫ := S.tL.2 w
    have h3 : FL.μ = Q.μ := H.hμL
    rw [AsL, mclm_add, mclm_smul, FL.mclm_Am, _root_.add_apply, _root_.smul_apply, map_add, map_smul,
      inner_add_left, real_inner_smul_left, ← h3]
    nlinarith [mul_nonneg hb h2]
  posR w := by
    have h1 := FR.pos w
    have h2 : 0 ≤ ⟪FR.J (mclm (S.tR : Matrix K K ℝ) w), w⟫ := S.tR.2 w
    have h3 : FR.μ = Q.μ := H.hμR
    have hJ : FR.J = -FL.J := H.hJ
    rw [hJ] at h1 h2
    simp only [_root_.neg_apply, inner_neg_left] at h1 h2
    rw [AsR, mclm_add, mclm_smul, FR.mclm_Am, _root_.add_apply, _root_.smul_apply, map_add, map_smul,
      inner_add_left, real_inner_smul_left, ← h3]
    nlinarith [mul_nonneg hb h2]

variable (ξ : ι → ΞL) (ς : κ → ΞR)

lemma mat_gf (z : EuclideanSpace ℝ ((ι ⊕ κ) × K)) :
    mat (fderiv ℝ (H.rowData ξ ς).gf z) = bd FL.Am FR.Am := by
  rw [← mat_clm (bd FL.Am FR.Am)]
  congr 1
  ext v ⟨r, a⟩
  rw [← rowL_apply, ← rowL_apply, RowBase.rowL_D1, rowL_clm_bd]
  rcases r with i | j
  · show fderiv ℝ (FL.grad (ξ i)) _ _ a = mclm FL.Am _ a
    rw [FL.fderiv_grad, FL.mclm_Am]
  · show fderiv ℝ (FR.grad (ς j)) _ _ a = mclm FR.Am _ a
    rw [FR.fderiv_grad, FR.mclm_Am]

lemma mat_add' (A B : EuclideanSpace ℝ ((ι ⊕ κ) × K) →L[ℝ] EuclideanSpace ℝ ((ι ⊕ κ) × K)) :
    mat (A + B) = mat A + mat B := map_add (Matrix.toEuclideanCLM (n := (ι ⊕ κ) × K) (𝕜 := ℝ)).symm A B

lemma mat_smul' (c : ℝ) (A : EuclideanSpace ℝ ((ι ⊕ κ) × K) →L[ℝ] EuclideanSpace ℝ ((ι ⊕ κ) × K)) :
    mat (c • A) = c • mat A := map_smul (Matrix.toEuclideanCLM (n := (ι ⊕ κ) × K) (𝕜 := ℝ)).symm c A

lemma mat_sum' {τ : Type*} (s : Finset τ)
    (A : τ → EuclideanSpace ℝ ((ι ⊕ κ) × K) →L[ℝ] EuclideanSpace ℝ ((ι ⊕ κ) × K)) :
    mat (∑ c ∈ s, A c) = ∑ c ∈ s, mat (A c) :=
  map_sum (Matrix.toEuclideanCLM (n := (ι ⊕ κ) × K) (𝕜 := ℝ)).symm A s

lemma mat_X (a : ℝ) (g : Fin (NC ι κ K + 1) → ℝ) :
    mat (∑ c, (a * g c) • RowData.Mc (ι := ι) (κ := κ) (K := K) c) = Xh (a • Xg g) := by
  rw [mat_sum', ← eC.symm.sum_comp, Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp only [mat_smul', RowData.Mc, Equiv.apply_symm_apply, Sum.elim_inl, Sum.elim_inr, mat_clm, mat_zero,
    smul_zero, Finset.sum_const_zero, add_zero]
  ext ⟨i | j, x⟩ ⟨i' | j', y⟩
  · simp [Matrix.sum_apply, Emat, Xh, kroneckerMap_apply]
  · simp only [Matrix.sum_apply, Matrix.smul_apply, Emat, Xh, kroneckerMap_apply, fromBlocks_apply₁₂, smul_eq_mul,
      Xg, Matrix.one_apply]
    rw [Finset.sum_eq_single i (fun b _ hb => Finset.sum_eq_zero fun c _ => by simp [Ne.symm hb]) (by simp),
      Finset.sum_eq_single j' (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
    by_cases h : x = y
    · subst h; simp; ring
    · simp [h]
  · simp only [Matrix.sum_apply, Matrix.smul_apply, Emat, Xh, kroneckerMap_apply, fromBlocks_apply₂₁, smul_eq_mul,
      Xg, Matrix.one_apply, transpose_apply]
    rw [Finset.sum_eq_single i' (fun b _ hb => Finset.sum_eq_zero fun c _ => by simp [Ne.symm hb]) (by simp),
      Finset.sum_eq_single j (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
    by_cases h : x = y
    · subst h; simp; ring
    · simp [h]
  · simp [Matrix.sum_apply, Emat, Xh, kroneckerMap_apply]

/-- **The frozen Hessian**: `H = Hm(A_L + b²t_L, A_R + b²t_R, aX)`. -/
theorem HX_mat (θ : Frozen.Par (NC ι κ K)) :
    mat ((S.mdl H ξ ς).HX θ) = Hm (AsL S (θ.2.1 ^ 2)) (AsR S (θ.2.1 ^ 2)) (θ.1 • Xg θ.2.2) := by
  have hS0 : mat ((S.mdl H ξ ς).S0) = bd (S.tL : Matrix K K ℝ) (S.tR : Matrix K K ℝ) := by
    show mat (clm (S.onsData H ξ ς).S0m) = _
    rw [mat_clm]
    show -bd S.χR (((Fintype.card ι : ℝ) / Fintype.card κ) • S.χL) = _
    rw [np_ratio Q, S.αχL_eq, S.χR_eq, bd_neg, neg_neg, neg_neg]
  have hM := mat_X (ι := ι) (κ := κ) (K := K) θ.1 θ.2.2
  have hg := mat_gf H ξ ς ((S.mdl H ξ ς).X θ)
  show mat ((∑ c, (θ.1 * θ.2.2 c) • RowData.Mc c) +
    fderiv ℝ (H.rowData ξ ς).gf ((S.mdl H ξ ς).X θ) + θ.2.1 ^ 2 • (S.mdl H ξ ς).S0) = _
  rw [mat_add', mat_add', mat_smul', hS0, hM, hg, Hm, AsL, AsR, ← bd_add, ← bd_smul']
  abel

/-- `H⁻¹ H = 1` in matrix form. -/
theorem Gm_mul (θ : Frozen.Par (NC ι κ K)) :
    Gm (S.mdl H ξ ς) θ * Hm (AsL S (θ.2.1 ^ 2)) (AsR S (θ.2.1 ^ 2)) (θ.1 • Xg θ.2.2) = 1 := by
  rw [← HX_mat S H ξ ς θ, Gm, ← mat_comp, (S.mdl H ξ ς).HiX_comp_HX]
  exact map_one (Matrix.toEuclideanCLM (n := (ι ⊕ κ) × K) (𝕜 := ℝ)).symm

end Hess

/-! ### The empirical spectral law -/

section Esd

variable [Nonempty κ]

/-- **The empirical law of the eigenvalues of `XᵀX`.** -/
noncomputable def esd (X : Matrix ι κ ℝ) : ProbabilityMeasure ℝ≥0 :=
  ⟨(Fintype.card κ : ℝ≥0∞)⁻¹ • ∑ j, Measure.dirac (Real.toNNReal (eig X j)), ⟨by
    rw [_root_.smul_apply, _root_.sum_apply]
    simp only [measure_univ, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, smul_eq_mul]
    exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.2 Fintype.card_ne_zero) (ENNReal.natCast_ne_top _)⟩⟩

/-- `∫ f d(esd) = p⁻¹ Σ_j f(λ_j)`. -/
lemma integral_esd (X : Matrix ι κ ℝ) (f : ℝ≥0 → ℝ) :
    ∫ l, f l ∂(esd X : Measure ℝ≥0) = (Fintype.card κ : ℝ)⁻¹ * ∑ j, f (Real.toNNReal (eig X j)) := by
  show ∫ l, f l ∂((Fintype.card κ : ℝ≥0∞)⁻¹ • ∑ j, Measure.dirac (Real.toNNReal (eig X j))) = _
  rw [integral_smul_measure, integral_finsetSum_measure fun j _ => integrable_dirac (by simp)]
  simp [ENNReal.toReal_inv]

/-- `∫ λ d(esd) = p⁻¹ Σ_ij X_ij²`. -/
lemma lintegral_esd (X : Matrix ι κ ℝ) :
    ∫⁻ l, (l : ℝ≥0∞) ∂(esd X : Measure ℝ≥0) =
      ENNReal.ofReal ((Fintype.card κ : ℝ)⁻¹ * ∑ i, ∑ j, X i j ^ 2) := by
  have hp : (0:ℝ) < Fintype.card κ := Nat.cast_pos.2 Fintype.card_pos
  have htr : ∑ j, eig X j = ∑ i, ∑ j, X i j ^ 2 := by
    have h := (isHermitian_conjTranspose_mul_self X).trace_eq_sum_eigenvalues
    simp only [RCLike.ofReal_real_eq_id, id_eq] at h
    rw [show ∑ j, eig X j = ∑ j, (isHermitian_conjTranspose_mul_self X).eigenvalues j from rfl, ← h,
      Finset.sum_comm]
    simp [trace, Matrix.mul_apply, sq]
  show ∫⁻ l, (l : ℝ≥0∞) ∂((Fintype.card κ : ℝ≥0∞)⁻¹ • ∑ j, Measure.dirac (Real.toNNReal (eig X j))) = _
  rw [lintegral_smul_measure, lintegral_finsetSum_measure, ENNReal.ofReal_mul (inv_nonneg.2 hp.le),
    ENNReal.ofReal_inv_of_pos hp, ENNReal.ofReal_natCast, ← htr,
    ENNReal.ofReal_sum_of_nonneg fun j _ => eig_nonneg X j, smul_eq_mul]
  congr 1
  exact Finset.sum_congr rfl fun j _ => by rw [lintegral_dirac]; rfl

end Esd

section Resp

variable [Nonempty κ] {ΞL ΞR : Type*} [NormedAddCommGroup ΞL] [NormedSpace ℝ ΞL] [NormedAddCommGroup ΞR]
  [NormedSpace ℝ ΞR] [MeasurableSpace ΞL] [MeasurableSpace ΞR] [OpensMeasurableSpace ΞL]
  [OpensMeasurableSpace ΞR] [SecondCountableTopology ΞL] [SecondCountableTopology ΞR]
  {Q : Est.Consts ι κ} {FL : QuadSide ΞL K} {FR : QuadSide ΞR K} {PL : Measure ΞL} {PR : Measure ΞR}
  (S : PopSol Q FL.toSide FR.toSide PL PR) (H : PopHyp Q FL.toSide FR.toSide PL PR)
  (ξ : ι → ΞL) (ς : κ → ΞR) (ε : ι ≃ κ ⊕ ρ) (θ : Frozen.Par (NC ι κ K))

include ε

/-- **`prop:svd`**: `χ_R(H⁻¹) = ∫ [H(a√λ)⁻¹]_RR d(esd X)(λ)`. -/
theorem chiR_esd (a b : K) :
    χR (Gm (S.mdl H ξ ς) θ) a b =
      ∫ l, blk (AsL S (θ.2.1 ^ 2)) (AsR S (θ.2.1 ^ 2)) (θ.1 * √((l : ℝ≥0) : ℝ)) (Sum.inr a) (Sum.inr b)
        ∂(esd (Xg θ.2.2) : Measure ℝ≥0) := by
  have B := bd_path S H (sq_nonneg θ.2.1)
  rw [chiR_inv ε B.Hs_blk B.AL_inv (Gm_mul S H ξ ς θ), integral_esd]
  simp only [Real.coe_toNNReal _ (eig_nonneg _ _)]

/-- **`prop:svd`**: `χ_L(H⁻¹) = α⁻¹ ∫ [H(a√λ)⁻¹]_LL d(esd X)(λ) + (1 − α⁻¹) A_L⁻¹`. -/
theorem chiL_esd (a b : K) :
    χL (Gm (S.mdl H ξ ς) θ) a b =
      Q.α⁻¹ * ∫ l, blk (AsL S (θ.2.1 ^ 2)) (AsR S (θ.2.1 ^ 2)) (θ.1 * √((l : ℝ≥0) : ℝ)) (Sum.inl a) (Sum.inl b)
        ∂(esd (Xg θ.2.2) : Measure ℝ≥0) + (1 - Q.α⁻¹) * (AsL S (θ.2.1 ^ 2))⁻¹ a b := by
  have B := bd_path S H (sq_nonneg θ.2.1)
  rw [chiL_inv ε B.Hs_blk B.AL_inv (Gm_mul S H ξ ς θ), integral_esd]
  simp only [Real.coe_toNNReal _ (eig_nonneg _ _)]
  have hp : (0:ℝ) < Fintype.card κ := Nat.cast_pos.2 Fintype.card_pos
  have hc : (Fintype.card ι : ℝ) = Fintype.card κ + Fintype.card ρ := by
    rw [Fintype.card_congr ε, Fintype.card_sum, Nat.cast_add]
  have hα := Q.hα
  have hr : (Fintype.card ρ : ℝ) = (Q.α - 1) * Fintype.card κ := by linarith [Q.hnp]
  rw [Q.hnp, hr]
  field_simp

end Resp

end FrozenCGMT.Ridge
