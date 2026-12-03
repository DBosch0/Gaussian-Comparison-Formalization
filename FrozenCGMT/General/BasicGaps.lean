/-
General-theory gaps from Paper I:
* `lem:stein` (Stein identities `E[ℓ* hᵀ] = -χ⁰_L B̂`, `E[ρ* gᵀ] = -√α χ⁰_R Â` and Sylvester formulas
  for `S_L`, `S_R` at a population fixed point);
* `cor:fp-unique` (`PopSol.ofEqs`: building a `PopSol` from an arbitrary solution of the fixed-point
  equations, discharging the a-priori bound via `FPData.apriori`, and uniqueness `fp_unique_of_eqs`);
* `lem:apriori` (`OpLe_χL`, `OpLe_χR`: `‖χ_L(A)‖ ≤ ‖A‖` and `‖χ_R(A)‖ ≤ ‖A‖` in operator norm, in
  particular `‖χ_{L,R}(H_s⁻¹)‖ ≤ 1/μ`).
-/
import FrozenCGMT.Sylvester
import FrozenCGMT.W2.PopSeq

open Matrix Finset RealInnerProductSpace FrozenCGMT.Gauss MeasureTheory WithLp ProbabilityTheory
open scoped MatrixOrder

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace FrozenCGMT.Bridge

/-! ### `lem:apriori`: matrix operator norm `‖χ_{L,R}(A)‖ ≤ ‖A‖` -/

section ChiNorm

open FrozenCGMT.Est (vn OpLe χL χR)

variable {ι κ K : Type*} [Fintype ι] [Fintype κ] [Fintype K]
  [DecidableEq ι] [DecidableEq κ] [DecidableEq K]

/-- Embedding a `k`-vector into `L`-row `i`. -/
private def embLVec (i : ι) (v : K → ℝ) : (ι ⊕ κ) × K → ℝ
  | (Sum.inl i', a) => if i' = i then v a else 0
  | (Sum.inr _, _) => 0

/-- Embedding a `k`-vector into `R`-row `j`. -/
private def embRVec (j : κ) (v : K → ℝ) : (ι ⊕ κ) × K → ℝ
  | (Sum.inl _, _) => 0
  | (Sum.inr j', a) => if j' = j then v a else 0

private lemma vn_embLVec (i : ι) (v : K → ℝ) : vn (embLVec (κ := κ) i v) = vn v := by
  rw [Est.vn_eq_sqrt, Est.vn_eq_sqrt]
  congr 1
  simp only [Fintype.sum_prod_type, Fintype.sum_sum_type, embLVec]
  simp

private lemma vn_embRVec (j : κ) (v : K → ℝ) : vn (embRVec (ι := ι) j v) = vn v := by
  rw [Est.vn_eq_sqrt, Est.vn_eq_sqrt]
  congr 1
  simp only [Fintype.sum_prod_type, Fintype.sum_sum_type, embRVec]
  simp

private lemma opLe_diagBlockL {A : Matrix ((ι ⊕ κ) × K) ((ι ⊕ κ) × K) ℝ} {c : ℝ}
    (hA : OpLe A c) (i : ι) :
    OpLe (Matrix.of fun a b => A (Sum.inl i, a) (Sum.inl i, b)) c := by
  intro v
  have h1 : vn ((Matrix.of fun a b => A (Sum.inl i, a) (Sum.inl i, b)) *ᵥ v) ≤
      vn (A *ᵥ embLVec i v) := by
    rw [Est.vn_eq_sqrt, Est.vn_eq_sqrt]
    apply Real.sqrt_le_sqrt
    have hmul : ∀ a, ((Matrix.of fun a b => A (Sum.inl i, a) (Sum.inl i, b)) *ᵥ v) a =
        (A *ᵥ embLVec i v) (Sum.inl i, a) := fun a => by
      simp only [mulVec, dotProduct, Matrix.of_apply, Fintype.sum_prod_type, Fintype.sum_sum_type,
        embLVec, mul_ite, mul_zero, sum_const_zero, add_zero]
      rw [Finset.sum_comm]; simp
    simp_rw [hmul]
    rw [Fintype.sum_prod_type, Fintype.sum_sum_type]
    have hle : ∑ a : K, (A *ᵥ embLVec i v) (Sum.inl i, a) ^ 2 ≤
        ∑ i' : ι, ∑ a : K, (A *ᵥ embLVec i v) (Sum.inl i', a) ^ 2 :=
      Finset.single_le_sum (f := fun i' => ∑ a : K, (A *ᵥ embLVec i v) (Sum.inl i', a) ^ 2)
        (fun i' _ => Finset.sum_nonneg fun a _ => sq_nonneg _) (Finset.mem_univ i)
    have hnon : 0 ≤ ∑ j : κ, ∑ a : K, (A *ᵥ embLVec i v) (Sum.inr j, a) ^ 2 := by positivity
    linarith
  calc vn ((Matrix.of fun a b => A (Sum.inl i, a) (Sum.inl i, b)) *ᵥ v)
      ≤ vn (A *ᵥ embLVec i v) := h1
    _ ≤ c * vn (embLVec i v) := hA (embLVec i v)
    _ = c * vn v := by rw [vn_embLVec]

private lemma opLe_diagBlockR {A : Matrix ((ι ⊕ κ) × K) ((ι ⊕ κ) × K) ℝ} {c : ℝ}
    (hA : OpLe A c) (j : κ) :
    OpLe (Matrix.of fun a b => A (Sum.inr j, a) (Sum.inr j, b)) c := by
  intro v
  have h1 : vn ((Matrix.of fun a b => A (Sum.inr j, a) (Sum.inr j, b)) *ᵥ v) ≤
      vn (A *ᵥ embRVec j v) := by
    rw [Est.vn_eq_sqrt, Est.vn_eq_sqrt]
    apply Real.sqrt_le_sqrt
    have hmul : ∀ a, ((Matrix.of fun a b => A (Sum.inr j, a) (Sum.inr j, b)) *ᵥ v) a =
        (A *ᵥ embRVec j v) (Sum.inr j, a) := fun a => by
      simp only [mulVec, dotProduct, Matrix.of_apply, Fintype.sum_prod_type, Fintype.sum_sum_type,
        embRVec, mul_ite, mul_zero, sum_const_zero, zero_add]
      rw [Finset.sum_comm]; simp
    simp_rw [hmul]
    rw [Fintype.sum_prod_type, Fintype.sum_sum_type]
    have hle : ∑ a : K, (A *ᵥ embRVec j v) (Sum.inr j, a) ^ 2 ≤
        ∑ j' : κ, ∑ a : K, (A *ᵥ embRVec j v) (Sum.inr j', a) ^ 2 :=
      Finset.single_le_sum (f := fun j' => ∑ a : K, (A *ᵥ embRVec j v) (Sum.inr j', a) ^ 2)
        (fun j' _ => Finset.sum_nonneg fun a _ => sq_nonneg _) (Finset.mem_univ j)
    have hnon : 0 ≤ ∑ i : ι, ∑ a : K, (A *ᵥ embRVec j v) (Sum.inl i, a) ^ 2 := by positivity
    linarith
  calc vn ((Matrix.of fun a b => A (Sum.inr j, a) (Sum.inr j, b)) *ᵥ v)
      ≤ vn (A *ᵥ embRVec j v) := h1
    _ ≤ c * vn (embRVec j v) := hA (embRVec j v)
    _ = c * vn v := by rw [vn_embRVec]

/-- **`lem:apriori`, matrix operator norm for `χ_L`**: `‖A‖ ≤ c` implies `‖χ_L(A)‖ ≤ c`.
In particular `‖χ_L(H_s⁻¹)‖ ≤ 1/μ`. -/
theorem opLe_χL [Nonempty ι] {A : Matrix ((ι ⊕ κ) × K) ((ι ⊕ κ) × K) ℝ} {c : ℝ}
    (hA : OpLe A c) : OpLe (χL A) c := by
  intro v
  have hn : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have hmv : χL A *ᵥ v = ((Fintype.card ι : ℝ)⁻¹) •
      ∑ i : ι, (Matrix.of fun a b => A (Sum.inl i, a) (Sum.inl i, b)) *ᵥ v := by
    ext a
    simp only [χL, mulVec, dotProduct, Matrix.of_apply, Pi.smul_apply, Finset.sum_apply,
      smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun i _ => by ring
  rw [hmv, Est.vn_smul, abs_of_pos (inv_pos.mpr hn)]
  calc (Fintype.card ι : ℝ)⁻¹ * vn (∑ i : ι, (Matrix.of fun a b => A (Sum.inl i, a) (Sum.inl i, b)) *ᵥ v)
      ≤ (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, vn ((Matrix.of fun a b => A (Sum.inl i, a) (Sum.inl i, b)) *ᵥ v) :=
        mul_le_mul_of_nonneg_left (Est.vn_sum_le _ _) (inv_nonneg.mpr hn.le)
    _ ≤ (Fintype.card ι : ℝ)⁻¹ * ∑ _i : ι, c * vn v :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => opLe_diagBlockL hA i v)
          (inv_nonneg.mpr hn.le)
    _ = c * vn v := by simp [hn.ne']

/-- **`lem:apriori`, matrix operator norm for `χ_R`**: `‖A‖ ≤ c` implies `‖χ_R(A)‖ ≤ c`.
In particular `‖χ_R(H_s⁻¹)‖ ≤ 1/μ`. -/
theorem opLe_χR [Nonempty κ] {A : Matrix ((ι ⊕ κ) × K) ((ι ⊕ κ) × K) ℝ} {c : ℝ}
    (hA : OpLe A c) : OpLe (χR A) c := by
  intro v
  have hp : (0 : ℝ) < Fintype.card κ := Nat.cast_pos.mpr Fintype.card_pos
  have hmv : χR A *ᵥ v = ((Fintype.card κ : ℝ)⁻¹) •
      ∑ j : κ, (Matrix.of fun a b => A (Sum.inr j, a) (Sum.inr j, b)) *ᵥ v := by
    ext a
    simp only [χR, mulVec, dotProduct, Matrix.of_apply, Pi.smul_apply, Finset.sum_apply,
      smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun j _ => by ring
  rw [hmv, Est.vn_smul, abs_of_pos (inv_pos.mpr hp)]
  calc (Fintype.card κ : ℝ)⁻¹ * vn (∑ j : κ, (Matrix.of fun a b => A (Sum.inr j, a) (Sum.inr j, b)) *ᵥ v)
      ≤ (Fintype.card κ : ℝ)⁻¹ * ∑ j : κ, vn ((Matrix.of fun a b => A (Sum.inr j, a) (Sum.inr j, b)) *ᵥ v) :=
        mul_le_mul_of_nonneg_left (Est.vn_sum_le _ _) (inv_nonneg.mpr hp.le)
    _ ≤ (Fintype.card κ : ℝ)⁻¹ * ∑ _j : κ, c * vn v :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => opLe_diagBlockR hA j v)
          (inv_nonneg.mpr hp.le)
    _ = c * vn v := by simp [hp.ne']

end ChiNorm

/-! ### `cor:fp-unique`: building a `PopSol` from an arbitrary solution of the equations -/

section FPOfEqs

variable {ι κ K : Type*} [Fintype ι] [Fintype κ] [Fintype K]
  [DecidableEq ι] [DecidableEq κ] [DecidableEq K]
  {ΞL ΞR : Type*} [TopologicalSpace ΞL] [TopologicalSpace ΞR] [MeasurableSpace ΞL]
  [MeasurableSpace ΞR] [OpensMeasurableSpace ΞL] [OpensMeasurableSpace ΞR]
  [SecondCountableTopology ΞL] [SecondCountableTopology ΞR]
  {FL : RowSide ΞL K} {FR : RowSide ΞR K} {PL : Measure ΞL} {PR : Measure ΞR}
  {Q : Est.Consts ι κ}

/-- Build a `PopSol` from any `(QL, QR, tL, tR)` with PSD `Q` and symmetric `t` in the cone solving
the four fixed-point equations (`def:fp`). The a-priori bound is discharged automatically via
`FPData.apriori`. -/
noncomputable def PopSol.ofEqs (H : PopHyp Q FL FR PL PR)
    (QL QR : Matrix K K ℝ) (tL : Cone FL.J) (tR : Cone FR.J)
    (hQL : QL.PosSemidef) (hQR : QR.PosSemidef)
    (htL : (tL : Matrix K K ℝ)ᵀ = tL) (htR : (tR : Matrix K K ℝ)ᵀ = tR)
    (eQL : ∀ a b, ∫ ξ, YQ (FL.withT tL) QR a b ξ ∂PL = QL a b)
    (eQR : ∀ a b, ∫ ς, YQ (FR.withT tR) (Q.α • QL) a b ς ∂PR = QR a b)
    (etL : ∀ a b, -∫ ς, Yχ (FR.withT tR) (Q.α • QL) a b ς ∂PR = (tL : Matrix K K ℝ) a b)
    (etR : ∀ a b, -(Q.α * ∫ ξ, Yχ (FL.withT tL) QR a b ξ ∂PL) = (tR : Matrix K K ℝ) a b) :
    PopSol Q FL FR PL PR where
  QL := QL
  QR := QR
  tL := tL
  tR := tR
  hQL := hQL
  hQR := hQR
  htL := htL
  htR := htR
  eQL := eQL
  eQR := eQR
  etL := etL
  etR := etR
  bound := by
    let D : FPData ΞL ΞR K := ⟨FL, FR, PL, PR, Q.α⟩
    have HH : FPHyp D := ⟨H.probL, H.probR, Q.hα, H.hJ, H.hμR.trans H.hμL.symm, H.hgL, H.hgR⟩
    set x : Par4 K := mk4 QL QR (tL : Matrix K K ℝ) (tR : Matrix K K ℝ)
    have hx : x ∈ D.Dset := by
      simp only [FPData.Dset, Set.mem_setOf_eq, x, gm_mk4_0, gm_mk4_1, gm_mk4_2, gm_mk4_3]
      exact ⟨hQL, hQR, tL.2, tR.2⟩
    have h1x : (1 : ℝ) • x ∈ D.Dset := by rwa [one_smul]
    have hfp : D.Φ ⟨(1 : ℝ) • x, h1x⟩ = x := by
      have h1e : (1 : ℝ) • x = x := one_smul _ _
      ext m
      rcases m with ⟨r, ⟨a, b⟩⟩
      fin_cases r
      · change D.QLo ⟨(1 : ℝ) • x, h1x⟩ a b = QL a b
        have : (1 : ℝ) • x = x := one_smul _ _
        simp only [FPData.QLo, Matrix.of_apply, FPData.tL, Subtype.coe_mk, h1e, x,
          gm_mk4_1, gm_mk4_2]
        simpa [YQ_withT] using eQL a b
      · change D.QRo ⟨(1 : ℝ) • x, h1x⟩ a b = QR a b
        simp only [FPData.QRo, Matrix.of_apply, FPData.tR, Subtype.coe_mk, h1e, x,
          gm_mk4_0, gm_mk4_3]
        simpa [YQ_withT] using eQR a b
      · change (-D.χRo ⟨(1 : ℝ) • x, h1x⟩) a b = (tL : Matrix K K ℝ) a b
        simp only [Matrix.neg_apply, FPData.χRo, Matrix.of_apply, FPData.tR, Subtype.coe_mk, h1e, x,
          gm_mk4_0, gm_mk4_3]
        simpa [Yχ_withT] using etL a b
      · change (-(D.α • D.χLo ⟨(1 : ℝ) • x, h1x⟩)) a b = (tR : Matrix K K ℝ) a b
        simp only [Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul, FPData.χLo, Matrix.of_apply,
          FPData.tL, Subtype.coe_mk, h1e, x, gm_mk4_1, gm_mk4_2]
        simpa [Yχ_withT, D] using etR a b
    have hb := FPData.apriori HH h1x hfp
    simp only [x, gm_mk4_0, gm_mk4_1, FPData.Bc, D] at hb
    rwa [H.hμL] at hb

/-- **`cor:fp-unique` for arbitrary solutions of the fixed-point equations**: any two solutions
`(QL, QR, tL, tR)` and `(QL', QR', tL', tR')` with PSD `Q` and symmetric `t` in the cone coincide. -/
theorem fp_unique_of_eqs [Nonempty K] [Nonempty ι] [Nonempty κ]
    (H : PopHyp Q FL FR PL PR)
    (hg4L : Integrable (fun ξ => ‖FL.g ξ 0‖ ^ 4) PL)
    (hg4R : Integrable (fun ς => ‖FR.g ς 0‖ ^ 4) PR)
    {QL QR QL' QR' : Matrix K K ℝ} {tL tL' : Cone FL.J} {tR tR' : Cone FR.J}
    (hQL : QL.PosSemidef) (hQR : QR.PosSemidef)
    (htL : (tL : Matrix K K ℝ)ᵀ = tL) (htR : (tR : Matrix K K ℝ)ᵀ = tR)
    (eQL : ∀ a b, ∫ ξ, YQ (FL.withT tL) QR a b ξ ∂PL = QL a b)
    (eQR : ∀ a b, ∫ ς, YQ (FR.withT tR) (Q.α • QL) a b ς ∂PR = QR a b)
    (etL : ∀ a b, -∫ ς, Yχ (FR.withT tR) (Q.α • QL) a b ς ∂PR = (tL : Matrix K K ℝ) a b)
    (etR : ∀ a b, -(Q.α * ∫ ξ, Yχ (FL.withT tL) QR a b ξ ∂PL) = (tR : Matrix K K ℝ) a b)
    (hQL' : QL'.PosSemidef) (hQR' : QR'.PosSemidef)
    (htL' : (tL' : Matrix K K ℝ)ᵀ = tL') (htR' : (tR' : Matrix K K ℝ)ᵀ = tR')
    (eQL' : ∀ a b, ∫ ξ, YQ (FL.withT tL') QR' a b ξ ∂PL = QL' a b)
    (eQR' : ∀ a b, ∫ ς, YQ (FR.withT tR') (Q.α • QL') a b ς ∂PR = QR' a b)
    (etL' : ∀ a b, -∫ ς, Yχ (FR.withT tR') (Q.α • QL') a b ς ∂PR = (tL' : Matrix K K ℝ) a b)
    (etR' : ∀ a b, -(Q.α * ∫ ξ, Yχ (FL.withT tL') QR' a b ξ ∂PL) = (tR' : Matrix K K ℝ) a b) :
    QL = QL' ∧ QR = QR' ∧ tL = tL' ∧ tR = tR' := by
  let S := PopSol.ofEqs H QL QR tL tR hQL hQR htL htR eQL eQR etL etR
  let S' := PopSol.ofEqs H QL' QR' tL' tR' hQL' hQR' htL' htR' eQL' eQR' etL' etR'
  exact PopSol.unique S S' H hg4L hg4R

end FPOfEqs

/-! ### `lem:stein`: Stein identities `E[ℓ* hᵀ] = -χ⁰_L B̂`, `E[ρ* gᵀ] = -√α χ⁰_R Â` and Sylvester forms -/

section SteinLem

variable {K : Type*} [Fintype K] [DecidableEq K]

local notation "EK" => EuclideanSpace ℝ K

/-- Pushing `N(0, I_k)` forward by `mclm B` gives `N(0, B Bᵀ)`. -/
lemma map_mclm_multivariateGaussian_one (B : Matrix K K ℝ) :
    (multivariateGaussian (0 : EK) (1 : Matrix K K ℝ)).map (mclm B) =
      multivariateGaussian (0 : EK) (B * Bᵀ) := by
  have h1 : (1 : Matrix K K ℝ).PosSemidef := Matrix.PosSemidef.one
  have hBB : (B * Bᵀ).PosSemidef := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.PosSemidef.one.mul_mul_conjTranspose_same B
  refine Measure.ext_of_charFun (funext fun t => ?_)
  rw [charFun_multivariateGaussian hBB, charFun_apply,
    integral_map (mclm B).continuous.aemeasurable
      (by fun_prop : Continuous fun z : EK => Complex.exp (⟪z, t⟫ * Complex.I)).aestronglyMeasurable]
  have hinner : ∀ h : EK, ⟪mclm B h, t⟫ = ⟪h, mclm Bᵀ t⟫ := fun h => by
    rw [PiLp.inner_apply, PiLp.inner_apply]
    simp only [mclm_apply, Matrix.transpose_apply, RCLike.inner_apply, conj_trivial,
      Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  simp_rw [hinner]
  rw [← charFun_apply, charFun_multivariateGaussian h1]
  congr 2
  simp only [inner_zero_right, zero_mul, zero_sub, neg_inj]
  congr 2
  have hBt : (mclm Bᵀ t).ofLp = Bᵀ *ᵥ t.ofLp := by
    ext a; simp [mclm_apply, mulVec, dotProduct]
  rw [hBt, Matrix.one_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose,
    Matrix.mulVec_mulVec, dotProduct_comm]

/-- **Row-level Stein identity for `h ~ N(0, I_k)`**:
`E[ℓ*(ξ, B h)_a h_b] = -(E[(∇²ω)⁻¹] * B)_{a b}` where `z = B h ~ N(0, B Bᵀ)`. -/
theorem RowSide.stein_std {Ξ : Type*} [TopologicalSpace Ξ] (F : RowSide Ξ K) (ξ : Ξ)
    (B : Matrix K K ℝ) (a b : K) :
    ∫ h : EK, F.sol ξ (mclm B h) a * h b ∂(multivariateGaussian 0 (1 : Matrix K K ℝ)) =
      -∑ c : K, (∫ z : EK, F.respEnt ξ z a c ∂(multivariateGaussian 0 (B * Bᵀ))) * B c b := by
  set H : EK → ℝ := fun h => F.sol ξ (mclm B h) a
  have hH : ContDiff ℝ 1 H := (F.contDiff_solCoord ξ a).comp (mclm B).contDiff
  have hHb : ∀ h, |H h| ≤ ((1 + ‖F.g ξ 0‖) / F.μ * (1 + ‖mclm B‖)) * (1 + ‖h‖) := fun h => by
    have h1 := F.abs_solCoord_le ξ (mclm B h) a
    have h2 : ‖mclm B h‖ ≤ ‖mclm B‖ * ‖h‖ := (mclm B).le_opNorm h
    have h3 : 0 ≤ (1 + ‖F.g ξ 0‖) / F.μ := div_nonneg (by positivity) F.hμ.le
    calc |H h| ≤ (1 + ‖F.g ξ 0‖) / F.μ * (1 + ‖mclm B h‖) := h1
      _ ≤ (1 + ‖F.g ξ 0‖) / F.μ * (1 + ‖mclm B‖ * ‖h‖) := by gcongr
      _ ≤ (1 + ‖F.g ξ 0‖) / F.μ * ((1 + ‖mclm B‖) * (1 + ‖h‖)) := by
          gcongr; nlinarith [norm_nonneg (mclm B), norm_nonneg h]
      _ = ((1 + ‖F.g ξ 0‖) / F.μ * (1 + ‖mclm B‖)) * (1 + ‖h‖) := by ring
  have hHd : ∀ h, ‖fderiv ℝ H h‖ ≤ F.μ⁻¹ * ‖mclm B‖ := fun h => by
    have hc : HasFDerivAt H
        ((fderiv ℝ (fun z => F.sol ξ z a) (mclm B h)).comp (mclm B)) h :=
      (((F.contDiff_solCoord ξ a).differentiable one_ne_zero) (mclm B h)).hasFDerivAt.comp h
        (mclm B).hasFDerivAt
    rw [hc.fderiv]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_right (F.norm_fderiv_solCoord ξ (mclm B h) a) (norm_nonneg _))
  have hst := stein_mvg (Matrix.PosSemidef.one (n := K)) hH hHb hHd b
  simp only [Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
    ite_true] at hst
  have hcomm : (fun h : EK => F.sol ξ (mclm B h) a * h b) = fun h => h b * H h :=
    funext fun h => mul_comm _ _
  rw [hcomm, hst]
  have hfderiv : ∀ h : EK, fderiv ℝ H h (EuclideanSpace.single b 1) =
      -∑ c : K, F.respEnt ξ (mclm B h) a c * B c b := fun h => by
    have hc : HasFDerivAt H
        ((fderiv ℝ (fun z => F.sol ξ z a) (mclm B h)).comp (mclm B)) h :=
      (((F.contDiff_solCoord ξ a).differentiable one_ne_zero) (mclm B h)).hasFDerivAt.comp h
        (mclm B).hasFDerivAt
    rw [hc.fderiv, ContinuousLinearMap.comp_apply]
    have hBe : mclm B (EuclideanSpace.single b 1) = ∑ c : K, B c b • EuclideanSpace.single c 1 := by
      ext c; simp [mclm_apply, Pi.single_apply]
    rw [hBe, map_sum]
    simp_rw [map_smul, smul_eq_mul, F.fderiv_solCoord]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun c _ => by ring
  simp_rw [hfderiv]
  rw [integral_neg]
  congr 1
  have hint : ∀ c : K, Integrable (fun h : EK => F.respEnt ξ (mclm B h) a c * B c b)
      (multivariateGaussian 0 (1 : Matrix K K ℝ)) := fun c => by
    refine (integrable_const (F.μ⁻¹ * |B c b|)).mono' ?_ (ae_of_all _ fun h => ?_)
    · exact ((F.continuous_respEnt_at ξ a c).comp (mclm B).continuous |>.mul continuous_const).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_right (F.abs_respEnt_le ξ (mclm B h) a c) (abs_nonneg _)
  rw [integral_finsetSum _ fun c _ => hint c]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [integral_mul_const]
  congr 1
  rw [← map_mclm_multivariateGaussian_one B,
    integral_map (mclm B).continuous.aemeasurable (F.continuous_respEnt_at ξ a c).aestronglyMeasurable]

section PopStein

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  {ΞL ΞR : Type*} [TopologicalSpace ΞL] [TopologicalSpace ΞR] [MeasurableSpace ΞL]
  [MeasurableSpace ΞR] [OpensMeasurableSpace ΞL] [OpensMeasurableSpace ΞR]
  [SecondCountableTopology ΞL] [SecondCountableTopology ΞR]
  {FL : RowSide ΞL K} {FR : RowSide ΞR K} {PL : Measure ΞL} {PR : Measure ΞR}
  {Q : Est.Consts ι κ}

private lemma sqrt_mul_transpose {M : Matrix K K ℝ} (hM : M.PosSemidef) :
    CFC.sqrt M * (CFC.sqrt M)ᵀ = M := by
  have h0 : 0 ≤ M := Matrix.nonneg_iff_posSemidef.2 hM
  have hs : (CFC.sqrt M).PosSemidef := Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg M)
  have ht : (CFC.sqrt M)ᵀ = CFC.sqrt M := by
    simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hs.1
  rw [ht, CFC.sqrt_mul_sqrt_self M h0]

/-- **`lem:stein`, L-side**: `E[ℓ* hᵀ] = -χ⁰_L B̂` with `B̂ = Q_R^{1/2}` at a population fixed point. -/
theorem PopSol.stein_L (S : PopSol Q FL FR PL PR) (H : PopHyp Q FL FR PL PR) :
    Matrix.of (fun a b =>
      ∫ ξ, ∫ h : EK, (FL.withT S.tL).sol ξ (mclm (CFC.sqrt S.QR) h) a * h b
        ∂(multivariateGaussian 0 (1 : Matrix K K ℝ)) ∂PL) =
      -(S.χL * CFC.sqrt S.QR) := by
  haveI := H.probL
  ext a b
  simp only [Matrix.of_apply, Matrix.neg_apply, Matrix.mul_apply, PopSol.χL]
  simp_rw [(FL.withT S.tL).stein_std _ (CFC.sqrt S.QR) a b, sqrt_mul_transpose S.hQR]
  rw [integral_neg]
  congr 1
  have hint : ∀ c : K, Integrable (fun ξ => Yχ (FL.withT S.tL) S.QR a c ξ * CFC.sqrt S.QR c b) PL :=
    fun c => by
      have h1 : Integrable (fun ξ => Yχ (FL.withT S.tL) S.QR a c ξ) PL := by
        simpa only [Yχ_withT] using integrable_Yχ_shift FL S.QR PL S.tL a c
      exact h1.mul_const _
  change ∫ ξ, ∑ c : K, Yχ (FL.withT S.tL) S.QR a c ξ * CFC.sqrt S.QR c b ∂PL = _
  rw [integral_finsetSum _ fun c _ => hint c]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [integral_mul_const]

/-- **`lem:stein`, R-side**: `E[ρ* gᵀ] = -√α χ⁰_R Â` with `Â = Q_L^{1/2}` at a population fixed point. -/
theorem PopSol.stein_R (S : PopSol Q FL FR PL PR) (H : PopHyp Q FL FR PL PR) :
    Matrix.of (fun a b =>
      ∫ ς, ∫ g : EK, (FR.withT S.tR).sol ς (mclm (Real.sqrt Q.α • CFC.sqrt S.QL) g) a * g b
        ∂(multivariateGaussian 0 (1 : Matrix K K ℝ)) ∂PR) =
      -(Real.sqrt Q.α • (S.χR * CFC.sqrt S.QL)) := by
  haveI := H.probR
  have hcov : (Real.sqrt Q.α • CFC.sqrt S.QL) * (Real.sqrt Q.α • CFC.sqrt S.QL)ᵀ = Q.α • S.QL := by
    rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      Real.mul_self_sqrt Q.hα.le, sqrt_mul_transpose S.hQL]
  ext a b
  simp only [Matrix.of_apply, Matrix.neg_apply, Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul,
    PopSol.χR]
  simp_rw [(FR.withT S.tR).stein_std _ (Real.sqrt Q.α • CFC.sqrt S.QL) a b, hcov]
  rw [integral_neg]
  congr 1
  have hint : ∀ c : K, Integrable (fun ς =>
      Yχ (FR.withT S.tR) (Q.α • S.QL) a c ς * (Real.sqrt Q.α * CFC.sqrt S.QL c b)) PR := fun c => by
    have h1 : Integrable (fun ς => Yχ (FR.withT S.tR) (Q.α • S.QL) a c ς) PR := by
      simpa only [Yχ_withT] using integrable_Yχ_shift FR (Q.α • S.QL) PR S.tR a c
    exact h1.mul_const _
  change ∫ ς, ∑ c : K, Yχ (FR.withT S.tR) (Q.α • S.QL) a c ς *
      (Real.sqrt Q.α * CFC.sqrt S.QL c b) ∂PR = _
  rw [integral_finsetSum _ fun c _ => hint c, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [integral_mul_const]; ring

/-- **`lem:stein`, Sylvester formula for `S_L`**: if `Â = Q_L^{1/2} ≻ 0`, then
`S_L = -½ χ⁰_R = α^{-1/2} Sylv(Â, sym E[ρ* gᵀ])`. -/
theorem PopSol.sylv_SL (S : PopSol Q FL FR PL PR) (H : PopHyp Q FL FR PL PR)
    (hA : (CFC.sqrt S.QL).PosDef) :
    -(1 / 2 : ℝ) • S.χR =
      (Real.sqrt Q.α)⁻¹ • Sylv (CFC.sqrt S.QL) (symMat (Matrix.of fun a b =>
        ∫ ς, ∫ g : EK, (FR.withT S.tR).sol ς (mclm (Real.sqrt Q.α • CFC.sqrt S.QL) g) a * g b
          ∂(multivariateGaussian 0 (1 : Matrix K K ℝ)) ∂PR)) hA :=
  sylvester_SL Q.hα hA (by rw [S.χR_eq, transpose_neg, S.htL]) ((S.stein_R H).trans (neg_smul _ _).symm) rfl

/-- **`lem:stein`, Sylvester formula for `S_R`**: if `B̂ = Q_R^{1/2} ≻ 0`, then
`S_R = -(α/2) χ⁰_L = α Sylv(B̂, sym E[ℓ* hᵀ])`. -/
theorem PopSol.sylv_SR (S : PopSol Q FL FR PL PR) (H : PopHyp Q FL FR PL PR)
    (hB : (CFC.sqrt S.QR).PosDef) :
    -(Q.α / 2) • S.χL =
      Q.α • Sylv (CFC.sqrt S.QR) (symMat (Matrix.of fun a b =>
        ∫ ξ, ∫ h : EK, (FL.withT S.tL).sol ξ (mclm (CFC.sqrt S.QR) h) a * h b
          ∂(multivariateGaussian 0 (1 : Matrix K K ℝ)) ∂PL)) hB := by
  have hχLt : S.χLᵀ = S.χL := by
    have h : S.χL = -(Q.α⁻¹ • (S.tR : Matrix K K ℝ)) := by
      rw [← smul_neg, ← S.αχL_eq, smul_smul, inv_mul_cancel₀ Q.hα.ne', one_smul]
    rw [h, transpose_neg, transpose_smul, S.htR]
  exact sylvester_SR Q.hα hB hχLt (S.stein_L H) rfl

end PopStein

end SteinLem

end FrozenCGMT.Bridge
