/-
Paper I, `prop:fp-exist`: **existence of the fixed point** of `def:fp`, with `S ∈ 𝒫`, and the a-priori bound.

The Onsager matrices enter the row problems at the Hessian level, `T_L = 2S_L = -χ⁰_R`, `T_R = 2S_R = -αχ⁰_L`
(the convention of `Coords`/`RowSide`, where `S0r C = -χ⁰_R` on `L`-rows). `𝒫` is the cone
`{T : ⟨J T w, w⟩ ≥ 0}` (`Cone`); for symmetric `T` and `J = diag(±1)` this is exactly `def:signs`. Symmetry of `T`
is not needed anywhere (the cancellation only uses that `J` and `Q` are symmetric), so no symmetric-Hessian hypothesis
is assumed.

* `RowSide.shift`: the row problem with an extra Onsager matrix `T ∈ Cone J`, as a `RowSide` over `Ξ × Cone J`, so that
  solutions and responses are jointly continuous in `(ξ, T, z)`.
* `hasFDerivAt_sol`: `∂_z ℓ* = -(∇g + S)⁻¹`.
* `stein_sol`: Stein's lemma `E[z_b ℓ*_a] = -Σ_c Σ_bc E[(∇²ω)⁻¹_ac]` for `z ~ N(0, Σ)`.
* `cont_rE_int`: continuity of `E_ξ E_{z~N(0,Σ)} Φ` in `(Σ, T)` (matrix square root + dominated convergence).
* `apriori_side`, `FPData.apriori`: the a-priori identity and the bound `tr Q_L + α⁻¹tr Q_R ≤ μ⁻²(…)`.
* `psd_YQ`, `cone_Yχ`, `FPData.Φ_mem`: `Φ(𝒟) ⊆ 𝒟` (`lem:signs`).
* **`FPData.fp_exist`**: the fixed point exists (Brouwer continuation `Brouwer.fixed_of_homotopy` along
  `τ ↦ Φ(τ π(x))`, `π` the projection onto `𝒟`) and satisfies the a-priori bound.

Hypotheses (`FPHyp`): probability laws of the row inputs, `α > 0`, `J_R = -J_L`, a common `μ`, and
`E|∇f(0;ξ)|² < ∞` on both sides.
-/
import FrozenCGMT.Frozen.RowMoments
import FrozenCGMT.Topology.Brouwer
import FrozenCGMT.FixedPoint

open Matrix Finset RealInnerProductSpace FrozenCGMT.Gauss MeasureTheory WithLp ProbabilityTheory Filter
  Topology Asymptotics
open scoped MatrixOrder

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace FrozenCGMT.Bridge

variable {K : Type*} [Fintype K] [DecidableEq K]

local notation "EK" => EuclideanSpace ℝ K

/-- A matrix as an operator on `ℝ^K`. -/
noncomputable abbrev mclm (T : Matrix K K ℝ) : EK →L[ℝ] EK := Matrix.toEuclideanCLM (𝕜 := ℝ) (n := K) T

lemma mclm_apply (T : Matrix K K ℝ) (w : EK) (a : K) : mclm T w a = ∑ b, T a b * w b := by
  simp [mclm, ofLp_toEuclideanCLM, mulVec, dotProduct]

lemma inner_mclm (T : Matrix K K ℝ) (v w : EK) : ⟪mclm T v, w⟫ = ∑ a, ∑ b, T a b * v b * w a := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, mclm_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun b _ => by ring

lemma continuous_mclm : Continuous (mclm (K := K)) :=
  LinearMap.continuous_of_finiteDimensional
    (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := K)).toLinearEquiv.toLinearMap

lemma mclm_symm {T : Matrix K K ℝ} (hT : Tᵀ = T) (v w : EK) : ⟪mclm T v, w⟫ = ⟪v, mclm T w⟫ := by
  rw [inner_mclm, real_inner_comm, inner_mclm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  have : T b a = T a b := by simpa using congrFun (congrFun hT a) b
  rw [this]; ring

/-! ### The pairing `J` -/

section JSym

lemma J_norm {J : EK →L[ℝ] EK} (hJ : ∀ v, ‖J v‖ ≤ ‖v‖) (hJJ : ∀ v, J (J v) = v) (v : EK) :
    ‖J v‖ = ‖v‖ :=
  le_antisymm (hJ v) (by simpa [hJJ] using hJ (J v))

lemma J_inner {J : EK →L[ℝ] EK} (hJ : ∀ v, ‖J v‖ ≤ ‖v‖) (hJJ : ∀ v, J (J v) = v) (v w : EK) :
    ⟪J v, J w⟫ = ⟪v, w⟫ := by
  have h1 := J_norm hJ hJJ (v + w)
  rw [map_add] at h1
  have e1 : ‖J v + J w‖ ^ 2 = ‖v + w‖ ^ 2 := by rw [h1]
  rw [norm_add_sq_real, norm_add_sq_real, J_norm hJ hJJ, J_norm hJ hJJ] at e1
  linarith

/-- `J` is self-adjoint. -/
lemma J_symm {J : EK →L[ℝ] EK} (hJ : ∀ v, ‖J v‖ ≤ ‖v‖) (hJJ : ∀ v, J (J v) = v) (v w : EK) :
    ⟪J v, w⟫ = ⟪v, J w⟫ := by
  rw [← J_inner hJ hJJ v (J w), hJJ]

end JSym

/-- The Onsager cone `𝒫_J = {T : ⟨J T w, w⟩ ≥ 0}`. -/
def Cone (J : EK →L[ℝ] EK) : Set (Matrix K K ℝ) := {T | ∀ w, 0 ≤ ⟪J (mclm T w), w⟫}

lemma isClosed_cone (J : EK →L[ℝ] EK) : IsClosed (Cone J) := by
  show IsClosed {T : Matrix K K ℝ | ∀ w, 0 ≤ ⟪J (mclm T w), w⟫}
  simp only [Set.setOf_forall]
  exact isClosed_iInter fun w => isClosed_le continuous_const
    ((J.continuous.comp (continuous_mclm.clm_apply continuous_const)).inner continuous_const)

lemma convex_cone (J : EK →L[ℝ] EK) : Convex ℝ (Cone J) := by
  rintro T hT2 T' hT2' a b ha hb hab
  intro w
  simp only [mclm, map_add, map_smul, add_apply, FunLike.coe_smul,
    Pi.smul_apply, inner_add_left, real_inner_smul_left]
  have := hT2 w; have := hT2' w
  positivity

lemma smul_mem_cone {J : EK →L[ℝ] EK} {T : Matrix K K ℝ} (hT : T ∈ Cone J) {c : ℝ} (hc : 0 ≤ c) :
    c • T ∈ Cone J := by
  intro w
  simp only [mclm, map_smul, FunLike.coe_smul, Pi.smul_apply, real_inner_smul_left]
  exact mul_nonneg hc (hT w)

lemma zero_mem_cone (J : EK →L[ℝ] EK) : (0 : Matrix K K ℝ) ∈ Cone J :=
  fun w => by simp

/-! ### The row problem with an Onsager term -/

namespace RowSide

variable {Ξ : Type*} [TopologicalSpace Ξ]

/-- The row problem with the extra Hessian-level Onsager matrix `T ∈ 𝒫_J`: `z + g(ξ, y) + T y + S y = 0`. -/
noncomputable def shift (F : RowSide Ξ K) : RowSide (Ξ × Cone F.J) K where
  μ := F.μ
  hμ := F.hμ
  J := F.J
  hJ := F.hJ
  hJJ := F.hJJ
  S := F.S
  g p y := F.g p.1 y + mclm (p.2 : Matrix K K ℝ) y
  hdiff p := (F.hdiff p.1).add (mclm _).differentiable
  hcont := (F.hcont.comp (continuous_fst.fst.prodMk continuous_snd)).add
    ((continuous_mclm.comp (continuous_subtypeVal.comp continuous_fst.snd)).clm_apply continuous_snd)
  hdcont := by
    have e : ∀ p : (Ξ × Cone F.J) × EK, fderiv ℝ (fun y => F.g p.1.1 y + mclm (p.1.2 : Matrix K K ℝ) y) p.2 =
        fderiv ℝ (F.g p.1.1) p.2 + mclm (p.1.2 : Matrix K K ℝ) := fun p =>
      (((F.hdiff p.1.1) p.2).hasFDerivAt.add (mclm _).hasFDerivAt).fderiv
    simp_rw [e]
    exact (F.hdcont.comp (continuous_fst.fst.prodMk continuous_snd)).add
      (continuous_mclm.comp (continuous_subtypeVal.comp continuous_fst.snd))
  hpos p y w := by
    have e : fderiv ℝ (fun y => F.g p.1 y + mclm (p.2 : Matrix K K ℝ) y) y =
        fderiv ℝ (F.g p.1) y + mclm (p.2 : Matrix K K ℝ) :=
      (((F.hdiff p.1) y).hasFDerivAt.add (mclm _).hasFDerivAt).fderiv
    rw [e]
    have h1 := F.hpos p.1 y w
    have h2 := p.2.2 w
    simp only [add_apply, map_add, inner_add_left] at h1 ⊢
    linarith
  f p y := F.f p.1 y
  hfcont := F.hfcont.comp (continuous_fst.fst.prodMk continuous_snd)

lemma shift_g0 (F : RowSide Ξ K) (p : Ξ × Cone F.J) : F.shift.g p 0 = F.g p.1 0 := by
  simp [shift]

variable (F : RowSide Ξ K)

lemma resp_hess (ξ : Ξ) (z w : EK) : F.resp ξ z (F.hess ξ z w) = w := by
  have h := F.hess_resp ξ z (F.hess ξ z w)
  have hinj := F.hess_norm_ge ξ z (F.resp ξ z (F.hess ξ z w) - w)
  rw [map_sub, h, sub_self, norm_zero] at hinj
  have := F.hμ
  set d := F.resp ξ z (F.hess ξ z w) - w
  have hd : ‖d‖ ≤ 0 := by nlinarith [norm_nonneg d]
  exact sub_eq_zero.1 (norm_le_zero_iff.1 hd)

lemma sol_lip (ξ : Ξ) (z z' : EK) : ‖F.sol ξ z' - F.sol ξ z‖ ≤ ‖z' - z‖ / F.μ := by
  refine (strongMono_dist_le F.hμ (F.strongMono_Fm ξ z') (F.Fm_sol ξ z') _).trans ?_
  refine div_le_div_of_nonneg_right ?_ F.hμ.le
  have e : F.Fm ξ z' (F.sol ξ z) = F.J (z' - z) := by
    have h := F.sol_spec ξ z
    unfold Fm; congr 1
    linear_combination (norm := module) h
  rw [e]; exact F.hJ _

/-- **The derivative of the row solution in the noise**: `∂_z ℓ* = -(∇g(ℓ*) + S)⁻¹`. -/
theorem hasFDerivAt_sol (ξ : Ξ) (z : EK) : HasFDerivAt (F.sol ξ) (-F.resp ξ z) z := by
  set y := F.sol ξ z
  set D := fderiv ℝ (F.g ξ) y
  have hg : (fun y' => F.g ξ y' - F.g ξ y - D (y' - y)) =o[𝓝 y] (fun y' => y' - y) :=
    ((F.hdiff ξ) y).hasFDerivAt.isLittleO
  have hsc : Continuous (F.sol ξ) := F.continuous_sol.comp (continuous_const.prodMk continuous_id)
  have h1 := hg.comp_tendsto (hsc.tendsto z)
  have h2 : (fun z' => F.sol ξ z' - y) =O[𝓝 z] (fun z' => z' - z) :=
    IsBigO.of_bound (1 / F.μ) (Eventually.of_forall fun z' => by
      rw [one_div, ← div_eq_inv_mul]; exact F.sol_lip ξ z z')
  have h3 := (h1.trans_isBigO h2)
  have h4 := (F.resp ξ z).isBigO_comp (fun z' => F.g ξ (F.sol ξ z') - F.g ξ y - D (F.sol ξ z' - y)) (𝓝 z)
  refine HasFDerivAt.of_isLittleO ?_
  have key : ∀ z', F.sol ξ z' - F.sol ξ z - (-F.resp ξ z) (z' - z) =
      -F.resp ξ z (F.g ξ (F.sol ξ z') - F.g ξ y - D (F.sol ξ z' - y)) := fun z' => by
    have hs := F.sol_spec ξ z'
    have hs0 := F.sol_spec ξ z
    have hH : F.hess ξ z (F.sol ξ z' - y) =
        -(z' - z) - (F.g ξ (F.sol ξ z') - F.g ξ y - D (F.sol ξ z' - y)) := by
      simp only [hess, add_apply, map_sub]
      linear_combination (norm := module) hs - hs0
    have := congrArg (F.resp ξ z) hH
    rw [F.resp_hess] at this
    rw [neg_apply, sub_neg_eq_add]
    rw [map_sub, map_neg] at this
    show F.sol ξ z' - y + _ = _
    generalize F.g ξ (F.sol ξ z') - F.g ξ y - D (F.sol ξ z' - y) = r at this ⊢
    rw [this]; abel
  simp_rw [key]
  exact (h4.trans_isLittleO h3).neg_left

/-- `ℓ*_a` is `C¹` in the noise. -/
lemma contDiff_solCoord (ξ : Ξ) (a : K) : ContDiff ℝ 1 (fun z => F.sol ξ z a) := by
  refine contDiff_one_iff_hasFDerivAt.2 ⟨fun z => (EuclideanSpace.proj a).comp (-F.resp ξ z), ?_, fun z => ?_⟩
  · exact continuous_const.clm_comp ((F.continuous_resp.comp
      (continuous_const.prodMk continuous_id)).neg)
  · exact (EuclideanSpace.proj a).hasFDerivAt.comp z (F.hasFDerivAt_sol ξ z)

lemma fderiv_solCoord (ξ : Ξ) (z : EK) (a c : K) :
    fderiv ℝ (fun z => F.sol ξ z a) z (EuclideanSpace.single c 1) = -F.respEnt ξ z a c := by
  have h := (EuclideanSpace.proj a).hasFDerivAt.comp z (F.hasFDerivAt_sol ξ z)
  rw [show (fun z => F.sol ξ z a) = (EuclideanSpace.proj a) ∘ F.sol ξ from rfl, h.fderiv]
  simp [respEnt]

lemma norm_resp_op (ξ : Ξ) (z : EK) : ‖F.resp ξ z‖ ≤ F.μ⁻¹ :=
  ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.2 F.hμ.le) fun v => by
    rw [← div_eq_inv_mul]; exact F.norm_resp_le ξ z v

lemma norm_fderiv_solCoord (ξ : Ξ) (z : EK) (a : K) :
    ‖fderiv ℝ (fun z => F.sol ξ z a) z‖ ≤ F.μ⁻¹ := by
  have h := (EuclideanSpace.proj a).hasFDerivAt.comp z (F.hasFDerivAt_sol ξ z)
  rw [show (fun z => F.sol ξ z a) = (EuclideanSpace.proj a) ∘ F.sol ξ from rfl, h.fderiv]
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  have h1 : ‖(EuclideanSpace.proj a : EK →L[ℝ] ℝ)‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
      rw [one_mul]; simpa using PiLp.norm_apply_le v a
  rw [norm_neg]
  calc ‖(EuclideanSpace.proj a : EK →L[ℝ] ℝ)‖ * ‖F.resp ξ z‖ ≤ 1 * F.μ⁻¹ :=
        mul_le_mul h1 (F.norm_resp_op ξ z) (norm_nonneg _) zero_le_one
    _ = F.μ⁻¹ := one_mul _

lemma abs_solCoord_le (ξ : Ξ) (z : EK) (a : K) :
    |F.sol ξ z a| ≤ (1 + ‖F.g ξ 0‖) / F.μ * (1 + ‖z‖) := by
  refine (show |F.sol ξ z a| ≤ ‖F.sol ξ z‖ by simpa using PiLp.norm_apply_le (F.sol ξ z) a).trans ((F.norm_sol_le ξ z).trans ?_)
  rw [div_mul_eq_mul_div]
  refine div_le_div_of_nonneg_right ?_ F.hμ.le
  nlinarith [norm_nonneg z, norm_nonneg (F.g ξ 0)]

end RowSide

/-! ### Stein's lemma for the row noise -/

/-- `g ↦ Σ_c g_c u_c` as a continuous linear map. -/
noncomputable def nmL {D : ℕ} (u : Fin D → EK) : (Fin D → ℝ) →L[ℝ] EK :=
  ∑ c, (ContinuousLinearMap.proj c).smulRight (u c)

lemma nmL_apply {D : ℕ} (u : Fin D → EK) (g : Fin D → ℝ) : nmL u g = noiseMap u g := by
  simp [nmL, noiseMap]

lemma nmL_single {D : ℕ} (u : Fin D → EK) (c : Fin D) : nmL u (Pi.single c 1) = u c := by
  simp [nmL, Pi.single_apply]

lemma basis_expand (v : EK) : v = ∑ c, v c • EuclideanSpace.single c (1 : ℝ) := by
  ext a; simp [Pi.single_apply]

/-- **Stein's lemma** for `z = Σ_c g_c u_c`: `E[z_b h(z)] = Σ_c Σ_bc E[∂_c h(z)]`, `Σ = Σ_c u_c u_cᵀ`. -/
theorem stein_noise {D : ℕ} (u : Fin (D + 1) → EK) {h : EK → ℝ} (hh : ContDiff ℝ 1 h) {C M : ℝ}
    (hb : ∀ z, |h z| ≤ C * (1 + ‖z‖)) (hd : ∀ z, ‖fderiv ℝ h z‖ ≤ M) (b : K) :
    ∫ z, z b * h z ∂(multivariateGaussian 0 (noiseCov u)) =
      ∑ c, noiseCov u b c * ∫ z, fderiv ℝ h z (EuclideanSpace.single c 1)
        ∂(multivariateGaussian 0 (noiseCov u)) := by
  set N := nmL u
  have hhc : Continuous h := hh.continuous
  have hdc : ∀ e : EK, Continuous fun z => fderiv ℝ h z e := fun e =>
    (hh.continuous_fderiv one_ne_zero).clm_apply continuous_const
  rw [← integral_noise u (by fun_prop : Continuous fun z : EK => z b * h z).aestronglyMeasurable]
  have hrhs : ∀ c, ∫ z, fderiv ℝ h z (EuclideanSpace.single c 1) ∂(multivariateGaussian 0 (noiseCov u)) =
      ∫ g, fderiv ℝ h (N g) (EuclideanSpace.single c 1) ∂(gaussPi (D + 1)) := fun c => by
    rw [← integral_noise u (hdc _).aestronglyMeasurable]
    simp_rw [N, nmL_apply]
  simp_rw [hrhs, ← nmL_apply u]
  -- the composite `F = h ∘ N`
  set Fc : (Fin (D + 1) → ℝ) → ℝ := fun g => h (N g)
  have hF : ContDiff ℝ 1 Fc := hh.comp N.contDiff
  have hNb : ∀ g, ‖N g‖ ≤ (‖N‖ + 1) * (1 + ‖g‖) := fun g =>
    (N.le_opNorm g).trans (by nlinarith [norm_nonneg N, norm_nonneg g])
  have hpg : PolyGrowth h := ⟨C, 1, fun z => by simpa using hb z⟩
  have hFg : PolyGrowth Fc := hpg.comp hNb
  have hpd : ∀ c g, pd Fc c g = fderiv ℝ h (N g) (u c) := fun c g => by
    have e := ((hh.differentiable one_ne_zero) (N g)).hasFDerivAt.comp g N.hasFDerivAt
    rw [pd, show Fc = h ∘ N from rfl, e.fderiv, ContinuousLinearMap.comp_apply, nmL_single]
  have hop : ∀ z (e : EK), |fderiv ℝ h z e| ≤ M * ‖e‖ := fun z e => by
    rw [← Real.norm_eq_abs]
    exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right (hd _) (norm_nonneg _))
  have hpdg : ∀ c, PolyGrowth (pd Fc c) := fun c => ⟨M * ‖u c‖, 0, fun g => by
    rw [hpd, pow_zero, mul_one]; exact hop _ _⟩
  have hint : ∀ c, Integrable (fun g => g c * Fc g) (gaussPi (D + 1)) := fun c =>
    (hFg.mul_coord c).integrable (by have := hF.continuous; fun_prop)
  have hintd : ∀ e : EK, Integrable (fun g => fderiv ℝ h (N g) e) (gaussPi (D + 1)) := fun e =>
    (integrable_const (M * ‖e‖)).mono' ((hdc e).comp N.continuous).aestronglyMeasurable
      (ae_of_all _ fun g => by rw [Real.norm_eq_abs]; exact hop _ _)
  -- expand `z_b = Σ_c g_c (u_c)_b`
  have e1 : ∀ g, (N g) b * h (N g) = ∑ c, u c b * (g c * Fc g) := fun g => by
    have : (N g) b = ∑ c, g c * u c b := by
      rw [nmL_apply, noiseMap]; simp
    rw [this, Finset.sum_mul]
    exact Finset.sum_congr rfl fun c _ => by simp only [Fc]; ring
  rw [show (fun g => (N g) b * h (N g)) = fun g => ∑ c, u c b * (g c * Fc g) from funext e1,
    integral_finsetSum _ fun c _ => (hint c).const_mul _]
  simp_rw [integral_const_mul]
  simp_rw [fun c => gaussian_ibp c hF hFg (hpdg c), hpd]
  -- expand `u_c` in the basis
  have e2 : ∀ c g, fderiv ℝ h (N g) (u c) = ∑ c', u c c' * fderiv ℝ h (N g) (EuclideanSpace.single c' 1) :=
    fun c g => by
      conv_lhs => rw [basis_expand (u c)]
      simp [map_sum, map_smul]
  simp_rw [e2]
  simp_rw [integral_finsetSum _ fun c' _ => (hintd _).const_mul _, integral_const_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c' _ => ?_
  have hc : noiseCov u b c' = ∑ c, u c b * u c c' := by
    unfold noiseCov; rw [Matrix.sum_apply]; simp [vecMulVec_apply]
  rw [hc, Finset.sum_mul]
  exact Finset.sum_congr rfl fun c _ => by ring

/-- Every PSD matrix is a noise covariance `Σ_c u_c u_cᵀ` (columns of `Σ^{1/2}`). -/
lemma exists_noise {Sg : Matrix K K ℝ} (hS : Sg.PosSemidef) :
    ∃ u : Fin (Fintype.card K + 1) → EK, noiseCov u = Sg := by
  set M := CFC.sqrt Sg
  have h0 : 0 ≤ Sg := Matrix.nonneg_iff_posSemidef.2 hS
  have hMM : M * M = Sg := CFC.sqrt_mul_sqrt_self Sg h0
  have hMt : Mᵀ = M := by
    have : M.PosSemidef := Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg Sg)
    have := this.1
    simp only [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] at this
    exact this
  set e := Fintype.equivFin K
  refine ⟨Fin.snoc (α := fun _ => EK) (fun i => WithLp.toLp 2 (fun a => M a (e.symm i))) 0, ?_⟩
  ext a b
  unfold noiseCov
  rw [Matrix.sum_apply, Fin.sum_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last, vecMulVec_apply, PiLp.toLp_apply]
  simp only [WithLp.ofLp_zero, Pi.zero_apply, mul_zero, add_zero]
  rw [Equiv.sum_comp e.symm (fun k => M a k * M b k), ← hMM]
  rw [Matrix.mul_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [show M b k = M k b by simpa using congrFun (congrFun hMt k) b]

/-- **Stein's lemma** for `z ~ N(0, Σ)`, `Σ ⪰ 0`. -/
theorem stein_mvg {Sg : Matrix K K ℝ} (hS : Sg.PosSemidef) {h : EK → ℝ} (hh : ContDiff ℝ 1 h) {C M : ℝ}
    (hb : ∀ z, |h z| ≤ C * (1 + ‖z‖)) (hd : ∀ z, ‖fderiv ℝ h z‖ ≤ M) (b : K) :
    ∫ z, z b * h z ∂(multivariateGaussian 0 Sg) =
      ∑ c, Sg b c * ∫ z, fderiv ℝ h z (EuclideanSpace.single c 1) ∂(multivariateGaussian 0 Sg) := by
  obtain ⟨u, rfl⟩ := exists_noise hS
  exact stein_noise u hh hb hd b

/-- **Stein's lemma for the row solution**: `E[z_b ℓ*_a] = -Σ_c Σ_bc E[(∇²ω)⁻¹_ac]`. -/
theorem RowSide.stein_sol {Ξ : Type*} [TopologicalSpace Ξ] (F : RowSide Ξ K) (ξ : Ξ) {Sg : Matrix K K ℝ}
    (hS : Sg.PosSemidef) (a b : K) :
    ∫ z, z b * F.sol ξ z a ∂(multivariateGaussian 0 Sg) =
      -∑ c, Sg b c * ∫ z, F.respEnt ξ z a c ∂(multivariateGaussian 0 Sg) := by
  rw [stein_mvg hS (F.contDiff_solCoord ξ a) (fun z => F.abs_solCoord_le ξ z a)
    (fun z => F.norm_fderiv_solCoord ξ z a) b, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  simp_rw [F.fderiv_solCoord, integral_neg]; ring

/-! ### Continuity of row expectations in the covariance and the Onsager matrix -/

lemma cont_sqrt_psd : ContinuousOn (fun S : Matrix K K ℝ => CFC.sqrt S) {S | S.PosSemidef} := by
  open scoped Matrix.Norms.L2Operator in
  exact (CFC.continuousOn_sqrt (A := Matrix K K ℝ)).mono fun S (hS : S.PosSemidef) =>
    Matrix.nonneg_iff_posSemidef.2 hS

lemma rE_eq_std {Ξ : Type*} (Sg : Matrix K K ℝ) (Φ : Ξ → EK → ℝ) (ξ : Ξ) (hΦ : Continuous (Φ ξ)) :
    rE Sg Φ ξ = ∫ v, Φ ξ (mclm (CFC.sqrt Sg) v) ∂(stdGaussian EK) := by
  unfold rE multivariateGaussian
  rw [integral_map (by fun_prop : Continuous fun x : EK =>
      (0 : EK) + toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt Sg) x).aemeasurable hΦ.aestronglyMeasurable]
  simp [mclm]

lemma integrable_sq_std : Integrable (fun v : EK => ‖v‖ ^ 2) (stdGaussian EK) :=
  (memLp_two_iff_integrable_sq_norm aestronglyMeasurable_id).1 IsGaussian.memLp_two_id

/-- **Continuity of averaged row expectations**: `x ↦ E_ξ E_{z ~ N(0, Σ(x))} Φ(x, ξ, z)` is continuous when `Σ` is
continuous and PSD-valued, `Φ` is jointly continuous and `|Φ| ≤ c₁ + c₂|z|² + h(ξ)` with `h` integrable. -/
theorem cont_rE_int {Ξ : Type*} [TopologicalSpace Ξ] [MeasurableSpace Ξ] [OpensMeasurableSpace Ξ]
    [SecondCountableTopology Ξ] {X : Type*} [TopologicalSpace X] [FirstCountableTopology X]
    (P : Measure Ξ) [IsProbabilityMeasure P] {Sg : X → Matrix K K ℝ} (hSg : Continuous Sg)
    (hpsd : ∀ x, (Sg x).PosSemidef) {Φ : X → Ξ → EK → ℝ}
    (hΦ : Continuous fun q : X × Ξ × EK => Φ q.1 q.2.1 q.2.2) {c₁ c₂ : ℝ} (hc₂ : 0 ≤ c₂) {h : Ξ → ℝ}
    (hh : Integrable h P) (hb : ∀ x ξ z, |Φ x ξ z| ≤ c₁ + c₂ * ‖z‖ ^ 2 + h ξ) :
    Continuous fun x => ∫ ξ, rE (Sg x) (Φ x) ξ ∂P := by
  set A : X → EK →L[ℝ] EK := fun x => mclm (CFC.sqrt (Sg x))
  have hA : Continuous A := continuous_mclm.comp (cont_sqrt_psd.comp_continuous hSg hpsd)
  have hΦ2 : ∀ x, Continuous fun p : Ξ × EK => Φ x p.1 p.2 := fun x =>
    hΦ.comp (continuous_const.prodMk continuous_id)
  have hΦx : ∀ x ξ, Continuous (Φ x ξ) := fun x ξ =>
    hΦ.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))
  have hmeas : ∀ x, AEStronglyMeasurable (fun ξ => rE (Sg x) (Φ x) ξ) P := fun x =>
    (RowSide.stronglyMeasurable_rowE (Sg x) (hΦ2 x)).aestronglyMeasurable
  have hrw : ∀ x ξ, rE (Sg x) (Φ x) ξ = ∫ v, Φ x ξ (A x v) ∂(stdGaussian EK) := fun x ξ =>
    rE_eq_std _ _ _ (hΦx x ξ)
  set m2 := ∫ v, ‖v‖ ^ 2 ∂(stdGaussian EK)
  rw [continuous_iff_continuousAt]
  intro x₀
  set s := ‖A x₀‖ + 1
  have hev : ∀ᶠ x in 𝓝 x₀, ‖A x‖ ≤ s :=
    ((hA.norm.tendsto x₀).eventually (Iio_mem_nhds (lt_add_one _))).mono fun x hx => hx.le
  have hpt : ∀ x, ‖A x‖ ≤ s → ∀ ξ v, |Φ x ξ (A x v)| ≤ |c₁| + c₂ * s ^ 2 * ‖v‖ ^ 2 + |h ξ| :=
    fun x hx ξ v => by
      have h1 : ‖A x v‖ ≤ s * ‖v‖ := ((A x).le_opNorm v).trans
        (mul_le_mul_of_nonneg_right hx (norm_nonneg v))
      have h2 : ‖A x v‖ ^ 2 ≤ s ^ 2 * ‖v‖ ^ 2 := by
        rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) h1 2
      have := hb x ξ (A x v)
      have := le_abs_self c₁; have := le_abs_self (h ξ)
      nlinarith
  have hbi : ∀ ξ, Integrable (fun v : EK => |c₁| + c₂ * s ^ 2 * ‖v‖ ^ 2 + |h ξ|) (stdGaussian EK) :=
    fun ξ => ((integrable_const _).add (integrable_sq_std.const_mul _)).add (integrable_const _)
  have hbint : ∀ ξ, ∫ v, (|c₁| + c₂ * s ^ 2 * ‖v‖ ^ 2 + |h ξ|) ∂(stdGaussian EK) =
      |c₁| + c₂ * s ^ 2 * m2 + |h ξ| := fun ξ => by
    have i1 : Integrable (fun v : EK => |c₁| + c₂ * s ^ 2 * ‖v‖ ^ 2) (stdGaussian EK) :=
      (integrable_const _).add (integrable_sq_std.const_mul _)
    rw [integral_add i1 (integrable_const _),
      integral_add (integrable_const _) (integrable_sq_std.const_mul _), integral_const_mul]
    simp [m2]
  refine continuousAt_of_dominated (bound := fun ξ => |c₁| + c₂ * s ^ 2 * m2 + |h ξ|)
    (Eventually.of_forall hmeas) (hev.mono fun x hx => ae_of_all _ fun ξ => ?_)
    ((integrable_const _).add hh.abs) (ae_of_all _ fun ξ => ?_)
  · rw [hrw, Real.norm_eq_abs, ← hbint ξ]
    refine (abs_integral_le_integral_abs).trans (integral_mono_of_nonneg (ae_of_all _ fun v => abs_nonneg _)
      (hbi ξ) (ae_of_all _ fun v => hpt x hx ξ v))
  · simp_rw [hrw]
    refine continuousAt_of_dominated (bound := fun v => |c₁| + c₂ * s ^ 2 * ‖v‖ ^ 2 + |h ξ|)
      (Eventually.of_forall fun x => ((hΦx x ξ).comp (A x).continuous).aestronglyMeasurable)
      (hev.mono fun x hx => ae_of_all _ fun v => by rw [Real.norm_eq_abs]; exact hpt x hx ξ v)
      (hbi ξ) (ae_of_all _ fun v => ?_)
    have hc : Continuous fun x => (x, ξ, A x v) :=
      continuous_id.prodMk (continuous_const.prodMk (hA.clm_apply continuous_const))
    exact (hΦ.comp hc).continuousAt

/-! ### Integrability of row quantities -/

lemma int_z (Sg : Matrix K K ℝ) {φ : EK → ℝ} (hφ : Continuous φ) {c₁ c₂ : ℝ}
    (hb : ∀ z, |φ z| ≤ c₁ + c₂ * ‖z‖ ^ 2) : Integrable φ (multivariateGaussian 0 Sg) :=
  ((integrable_const c₁).add ((integrable_normSq_gauss Sg).const_mul c₂)).mono' hφ.aestronglyMeasurable
    (ae_of_all _ fun z => by rw [Real.norm_eq_abs]; exact hb z)

section IntRE

variable {Ξ : Type*} [TopologicalSpace Ξ] [MeasurableSpace Ξ] [OpensMeasurableSpace Ξ]
  [SecondCountableTopology Ξ]

lemma integrable_rE (Sg : Matrix K K ℝ) (P : Measure Ξ) [IsProbabilityMeasure P] {Φ : Ξ → EK → ℝ}
    (hΦ : Continuous fun p : Ξ × EK => Φ p.1 p.2) {c₁ c₂ : ℝ} {h : Ξ → ℝ} (hh : Integrable h P)
    (hb : ∀ ξ z, |Φ ξ z| ≤ c₁ + c₂ * ‖z‖ ^ 2 + h ξ) : Integrable (rE Sg Φ) P := by
  set m2 := ∫ z, ‖z‖ ^ 2 ∂(multivariateGaussian (0 : EK) Sg)
  have hΦx : ∀ ξ, Continuous (Φ ξ) := fun ξ => hΦ.comp (continuous_const.prodMk continuous_id)
  refine ((integrable_const (c₁ + c₂ * m2)).add hh).mono'
    (RowSide.stronglyMeasurable_rowE Sg hΦ).aestronglyMeasurable (ae_of_all _ fun ξ => ?_)
  have hi : Integrable (fun z : EK => (c₁ + h ξ) + c₂ * ‖z‖ ^ 2) (multivariateGaussian 0 Sg) :=
    (integrable_const _).add ((integrable_normSq_gauss Sg).const_mul c₂)
  rw [Real.norm_eq_abs]
  refine (abs_integral_le_integral_abs).trans ?_
  refine (integral_mono_of_nonneg (ae_of_all _ fun z => abs_nonneg _) hi
    (ae_of_all _ fun z => by have := hb ξ z; linarith)).trans (le_of_eq ?_)
  rw [integral_add (integrable_const _) ((integrable_normSq_gauss Sg).const_mul c₂), integral_const_mul]
  simp [m2]; ring

end IntRE

namespace RowSide

variable {Ξ : Type*} [TopologicalSpace Ξ] (F : RowSide Ξ K)

lemma sol_sq_le' (ξ : Ξ) (z : EK) :
    ‖F.sol ξ z‖ ^ 2 ≤ 2 / F.μ ^ 2 * (‖z‖ ^ 2 + ‖F.g ξ 0‖ ^ 2) := by
  have h := F.norm_sol_le ξ z
  have hμ := F.hμ
  have h0 : 0 ≤ ‖F.sol ξ z‖ := norm_nonneg _
  have h1 : ‖F.sol ξ z‖ ^ 2 ≤ ((‖z‖ + ‖F.g ξ 0‖) / F.μ) ^ 2 := pow_le_pow_left₀ h0 h 2
  refine h1.trans ?_
  rw [div_pow, div_mul_eq_mul_div, div_le_div_iff_of_pos_right (by positivity)]
  nlinarith [sq_nonneg (‖z‖ - ‖F.g ξ 0‖)]

lemma abs_solmul_le (ξ : Ξ) (z : EK) (a b : K) :
    |F.sol ξ z a * F.sol ξ z b| ≤ 0 + 2 / F.μ ^ 2 * ‖z‖ ^ 2 + 2 / F.μ ^ 2 * ‖F.g ξ 0‖ ^ 2 := by
  have ha := PiLp.norm_apply_le (F.sol ξ z) a
  have hb := PiLp.norm_apply_le (F.sol ξ z) b
  rw [Real.norm_eq_abs] at ha hb
  rw [abs_mul]
  have := F.sol_sq_le' ξ z
  calc |F.sol ξ z a| * |F.sol ξ z b| ≤ ‖F.sol ξ z‖ * ‖F.sol ξ z‖ :=
        mul_le_mul ha hb (abs_nonneg _) (norm_nonneg _)
    _ ≤ _ := by nlinarith

lemma abs_zsol_le (ξ : Ξ) (z : EK) (a b : K) :
    |z b * F.sol ξ z a| ≤ 0 + (1 + 2 / F.μ ^ 2) * ‖z‖ ^ 2 + 2 / F.μ ^ 2 * ‖F.g ξ 0‖ ^ 2 := by
  have ha := PiLp.norm_apply_le (F.sol ξ z) a
  have hb := PiLp.norm_apply_le z b
  rw [Real.norm_eq_abs] at ha hb
  rw [abs_mul]
  have := F.sol_sq_le' ξ z
  have h1 : |z b| * |F.sol ξ z a| ≤ ‖z‖ * ‖F.sol ξ z‖ := mul_le_mul hb ha (abs_nonneg _) (norm_nonneg _)
  nlinarith [sq_nonneg (‖z‖ - ‖F.sol ξ z‖)]

lemma abs_normsq_le (ξ : Ξ) (z : EK) :
    |‖F.sol ξ z‖ ^ 2| ≤ 0 + 2 / F.μ ^ 2 * ‖z‖ ^ 2 + 2 / F.μ ^ 2 * ‖F.g ξ 0‖ ^ 2 := by
  rw [abs_of_nonneg (sq_nonneg _)]; have := F.sol_sq_le' ξ z; linarith

lemma abs_respEnt_le' (ξ : Ξ) (z : EK) (a b : K) :
    |F.respEnt ξ z a b| ≤ F.μ⁻¹ + 0 * ‖z‖ ^ 2 + (fun _ : Ξ => (0 : ℝ)) ξ := by
  simpa using F.abs_respEnt_le ξ z a b

lemma continuous_zsol (a b : K) : Continuous fun p : Ξ × EK => p.2 b * F.sol p.1 p.2 a :=
  ((PiLp.continuous_apply 2 _ b).comp continuous_snd).mul
    ((PiLp.continuous_apply 2 _ a).comp F.continuous_sol)

lemma continuous_normsq : Continuous fun p : Ξ × EK => ‖F.sol p.1 p.2‖ ^ 2 :=
  F.continuous_sol.norm.pow 2

lemma continuous_solmul_at (ξ : Ξ) (a b : K) : Continuous fun z => F.sol ξ z b * F.sol ξ z a := by
  have h : Continuous (F.sol ξ) := F.continuous_sol.comp (continuous_const.prodMk continuous_id)
  exact ((PiLp.continuous_apply 2 _ b).comp h).mul ((PiLp.continuous_apply 2 _ a).comp h)

lemma continuous_zsol_at (ξ : Ξ) (a b : K) : Continuous fun z : EK => z b * F.sol ξ z a := by
  have h : Continuous (F.sol ξ) := F.continuous_sol.comp (continuous_const.prodMk continuous_id)
  exact (PiLp.continuous_apply 2 _ b).mul ((PiLp.continuous_apply 2 _ a).comp h)

lemma continuous_respEnt_at (ξ : Ξ) (a b : K) : Continuous fun z => F.respEnt ξ z a b := by
  have h : Continuous fun z : EK => ((ξ, z) : Ξ × EK) := continuous_const.prodMk continuous_id
  have h2 := (F.continuous_respEnt a b).comp h
  exact h2

lemma continuous_g0 : Continuous fun ξ => ‖F.g ξ 0‖ ^ 2 :=
  (F.hcont.comp (continuous_id.prodMk continuous_const)).norm.pow 2

end RowSide

/-! ### The matrix of `J` -/

/-- The matrix of a linear map in the standard basis. -/
noncomputable def jmat (J : EK →L[ℝ] EK) : Matrix K K ℝ := Matrix.of fun a b => J (EuclideanSpace.single b 1) a

lemma eq_mclm_mat (J : EK →L[ℝ] EK) (v : EK) : J v = mclm (jmat J) v := by
  ext a
  rw [mclm_apply]
  conv_lhs => rw [basis_expand v]
  simp [jmat, map_sum, map_smul, mul_comm]

lemma jmat_symm {J : EK →L[ℝ] EK} (hJ : ∀ v, ‖J v‖ ≤ ‖v‖) (hJJ : ∀ v, J (J v) = v) (a b : K) :
    jmat J a b = jmat J b a := by
  simp only [jmat, Matrix.of_apply]
  have h := J_symm hJ hJJ (EuclideanSpace.single b 1) (EuclideanSpace.single a 1)
  simp only [EuclideanSpace.inner_single_right, EuclideanSpace.inner_single_left, map_one,
    one_mul, conj_trivial] at h
  exact h

/-! ### One side of the a-priori identity -/

section Side

variable {Ξ : Type*} [TopologicalSpace Ξ] [MeasurableSpace Ξ] [OpensMeasurableSpace Ξ]
  [SecondCountableTopology Ξ]

lemma cont_at (F : RowSide Ξ K) (t : Cone F.J) {φ : (Ξ × Cone F.J) × EK → ℝ} (hφ : Continuous φ) :
    Continuous fun p : Ξ × EK => φ ((p.1, t), p.2) :=
  hφ.comp ((continuous_fst.prodMk continuous_const).prodMk continuous_snd)

lemma integrable_YQ_shift (F : RowSide Ξ K) (Sg : Matrix K K ℝ) (P : Measure Ξ) [IsProbabilityMeasure P]
    (hg2 : Integrable (fun ξ => ‖F.g ξ 0‖ ^ 2) P) (t : Cone F.J) (a b : K) :
    Integrable (fun ξ => YQ F.shift Sg a b (ξ, t)) P := by
  refine integrable_rE Sg P (cont_at F t (cont_solmul F.shift a b)) (c₁ := 0) (c₂ := 2 / F.μ ^ 2)
    (hg2.const_mul (2 / F.μ ^ 2)) fun ξ z => ?_
  have := F.shift.abs_solmul_le (ξ, t) z a b
  rw [RowSide.shift_g0] at this
  exact this

lemma integrable_Yχ_shift (F : RowSide Ξ K) (Sg : Matrix K K ℝ) (P : Measure Ξ) [IsProbabilityMeasure P]
    (t : Cone F.J) (a b : K) : Integrable (fun ξ => Yχ F.shift Sg a b (ξ, t)) P :=
  integrable_rE Sg P (cont_at F t (F.shift.continuous_respEnt a b)) (integrable_const (0 : ℝ))
    fun ξ z => F.shift.abs_respEnt_le' (ξ, t) z a b

/-- Strong monotonicity at `0`: `(μ/2)‖y‖² − ‖g(0)‖²/(2μ) ≤ ⟨J(g y + S y), y⟩`. -/
lemma RowSide.mono_lower {Ξ : Type*} [TopologicalSpace Ξ] (F : RowSide Ξ K) (ξ : Ξ) (y : EK) :
    F.μ / 2 * ‖y‖ ^ 2 - ‖F.g ξ 0‖ ^ 2 / (2 * F.μ) ≤ ⟪F.J (F.g ξ y + F.S y), y⟫ := by
  have hmono := F.strongMono_Fm ξ 0 y 0
  have e1 : F.Fm ξ 0 y = F.J (F.g ξ y + F.S y) := by simp [RowSide.Fm]
  have e2 : F.Fm ξ 0 0 = F.J (F.g ξ 0) := by simp [RowSide.Fm]
  rw [e1, e2, sub_zero, inner_sub_left] at hmono
  have hg0 : -(‖F.g ξ 0‖ * ‖y‖) ≤ ⟪F.J (F.g ξ 0), y⟫ := by
    have h1 := abs_real_inner_le_norm (F.J (F.g ξ 0)) y
    have h2 : ‖F.J (F.g ξ 0)‖ * ‖y‖ ≤ ‖F.g ξ 0‖ * ‖y‖ :=
      mul_le_mul_of_nonneg_right (F.hJ _) (norm_nonneg _)
    have := neg_abs_le ⟪F.J (F.g ξ 0), y⟫
    linarith
  have := amgm_lower F.hμ ‖y‖ ‖F.g ξ 0‖
  linarith

lemma int_sum1 {α : Type*} [MeasurableSpace α] {μ : Measure α} (c : K → ℝ) (f : K → α → ℝ)
    (hf : ∀ a, Integrable (f a) μ) : ∫ x, ∑ a, c a * f a x ∂μ = ∑ a, c a * ∫ x, f a x ∂μ := by
  rw [integral_finsetSum _ fun a _ => (hf a).const_mul (c a)]
  exact Finset.sum_congr rfl fun a _ => integral_const_mul _ _

lemma int_sum2 {α : Type*} [MeasurableSpace α] {μ : Measure α} (c : K → K → ℝ) (f : K → K → α → ℝ)
    (hf : ∀ a b, Integrable (f a b) μ) :
    ∫ x, ∑ a, ∑ b, c a b * f a b x ∂μ = ∑ a, ∑ b, c a b * ∫ x, f a b x ∂μ := by
  rw [integral_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => (hf a b).const_mul (c a b)]
  exact Finset.sum_congr rfl fun a _ => int_sum1 (c a) (f a) (hf a)

/-- Pointwise form of the a-priori identity: stationarity paired with `J ℓ*`. -/
lemma apriori_pt (F : RowSide Ξ K) (t : Cone F.J) (ξ : Ξ) (z : EK) :
    F.μ / 2 * ∑ a, F.shift.sol (ξ, t) z a * F.shift.sol (ξ, t) z a - ‖F.g ξ 0‖ ^ 2 / (2 * F.μ) ≤
      -∑ a, ∑ b, jmat F.J a b * (z b * F.shift.sol (ξ, t) z a) -
        ∑ a, ∑ b, (jmat F.J * (t : Matrix K K ℝ)) a b *
          (F.shift.sol (ξ, t) z b * F.shift.sol (ξ, t) z a) := by
  set T : Matrix K K ℝ := (t : Matrix K K ℝ)
  set s := F.shift.sol (ξ, t) z
  have hst : z + (F.g ξ s + mclm T s) + F.S s = 0 := F.shift.sol_spec (ξ, t) z
  have he : F.J (F.g ξ s + F.S s) = -mclm (jmat F.J) z - mclm (jmat F.J * T) s := by
    have : F.g ξ s + F.S s = -z - mclm T s := by linear_combination (norm := module) hst
    rw [this, map_sub, map_neg, eq_mclm_mat F.J z, eq_mclm_mat F.J (mclm T s),
      show mclm (jmat F.J * T) = mclm (jmat F.J) * mclm T from map_mul _ _ _]; rfl
  have hin : ⟪F.J (F.g ξ s + F.S s), s⟫ = -∑ a, ∑ b, jmat F.J a b * (z b * s a) -
      ∑ a, ∑ b, (jmat F.J * T) a b * (s b * s a) := by
    rw [he, inner_sub_left, inner_neg_left, inner_mclm, inner_mclm]
    simp only [mul_assoc]
  have hns : ‖s‖ ^ 2 = ∑ a, s a * s a := by
    rw [EuclideanSpace.norm_sq_eq]; simp [sq]
  rw [← hns, ← hin]
  exact F.mono_lower ξ s

lemma iQz (F : RowSide Ξ K) (Sg : Matrix K K ℝ) (t : Cone F.J) (ξ : Ξ) (a b : K) :
    Integrable (fun z => F.shift.sol (ξ, t) z b * F.shift.sol (ξ, t) z a)
      (multivariateGaussian 0 Sg) := by
  have hc := F.shift.continuous_solmul_at (ξ, t) a b
  have hb : ∀ z, |F.shift.sol (ξ, t) z b * F.shift.sol (ξ, t) z a| ≤
      2 / F.μ ^ 2 * ‖F.g ξ 0‖ ^ 2 + 2 / F.μ ^ 2 * ‖z‖ ^ 2 := fun z => by
    have h1 := F.shift.abs_solmul_le (ξ, t) z b a
    have h2 : F.shift.g (ξ, t) 0 = F.g ξ 0 := RowSide.shift_g0 F (ξ, t)
    have h3 : F.shift.μ = F.μ := rfl
    rw [h2, h3] at h1
    linarith
  exact int_z Sg hc hb

lemma iZz (F : RowSide Ξ K) (Sg : Matrix K K ℝ) (t : Cone F.J) (ξ : Ξ) (a b : K) :
    Integrable (fun z : EK => z b * F.shift.sol (ξ, t) z a) (multivariateGaussian 0 Sg) := by
  have hc := F.shift.continuous_zsol_at (ξ, t) a b
  have hb : ∀ z : EK, |z b * F.shift.sol (ξ, t) z a| ≤
      2 / F.μ ^ 2 * ‖F.g ξ 0‖ ^ 2 + (1 + 2 / F.μ ^ 2) * ‖z‖ ^ 2 := fun z => by
    have h1 := F.shift.abs_zsol_le (ξ, t) z a b
    have h2 : F.shift.g (ξ, t) 0 = F.g ξ 0 := RowSide.shift_g0 F (ξ, t)
    have h3 : F.shift.μ = F.μ := rfl
    rw [h2, h3] at h1
    linarith
  exact int_z Sg hc hb

set_option maxHeartbeats 1000000 in
/-- The a-priori inequality for one input `ξ` (integrated over the noise, with Stein's lemma). -/
lemma apriori_xi (F : RowSide Ξ K) (Sg : Matrix K K ℝ) (hS : Sg.PosSemidef) (t : Cone F.J) (ξ : Ξ) :
    F.μ / 2 * ∑ a, YQ F.shift Sg a a (ξ, t) - ‖F.g ξ 0‖ ^ 2 / (2 * F.μ) ≤
      ∑ a, ∑ b, jmat F.J a b * ∑ c, Sg b c * Yχ F.shift Sg a c (ξ, t) -
        ∑ a, ∑ b, (jmat F.J * (t : Matrix K K ℝ)) a b * YQ F.shift Sg b a (ξ, t) := by
  set N := multivariateGaussian (0 : EK) Sg
  set s := F.shift.sol (ξ, t)
  have iQ : ∀ a b, Integrable (fun z => s z b * s z a) N := iQz F Sg t ξ
  have iZ : ∀ a b, Integrable (fun z : EK => z b * s z a) N := iZz F Sg t ξ
  have iA : Integrable (fun z => ∑ a, s z a * s z a) N := integrable_finsetSum _ fun a _ => iQ a a
  have iB : Integrable (fun z => ∑ a, ∑ b, jmat F.J a b * (z b * s z a)) N :=
    integrable_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => (iZ a b).const_mul _
  have iC : Integrable (fun z => ∑ a, ∑ b, (jmat F.J * (t : Matrix K K ℝ)) a b * (s z b * s z a)) N :=
    integrable_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => (iQ a b).const_mul _
  have hm : ∫ z, (F.μ / 2 * ∑ a, s z a * s z a - ‖F.g ξ 0‖ ^ 2 / (2 * F.μ)) ∂N ≤
      ∫ z, (-∑ a, ∑ b, jmat F.J a b * (z b * s z a) - ∑ a, ∑ b, (jmat F.J * (t : Matrix K K ℝ)) a b * (s z b * s z a)) ∂N :=
    integral_mono ((iA.const_mul (F.μ / 2)).sub (integrable_const (‖F.g ξ 0‖ ^ 2 / (2 * F.μ))))
      (iB.neg.sub iC) (apriori_pt F t ξ)
  have eA : ∫ z, (F.μ / 2 * ∑ a, s z a * s z a - ‖F.g ξ 0‖ ^ 2 / (2 * F.μ)) ∂N =
      F.μ / 2 * ∑ a, YQ F.shift Sg a a (ξ, t) - ‖F.g ξ 0‖ ^ 2 / (2 * F.μ) := by
    rw [integral_sub (iA.const_mul _) (integrable_const _), integral_const_mul,
      integral_finsetSum _ fun a _ => iQ a a, integral_const, probReal_univ, one_smul]
    rfl
  have eB : ∫ z, ∑ a, ∑ b, jmat F.J a b * (z b * s z a) ∂N =
      -∑ a, ∑ b, jmat F.J a b * ∑ c, Sg b c * Yχ F.shift Sg a c (ξ, t) := by
    refine (int_sum2 (jmat F.J) (fun a b z => z b * s z a) iZ).trans ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    have e : ∫ x, x b * s x a ∂N = -∑ c, Sg b c * Yχ F.shift Sg a c (ξ, t) :=
      F.shift.stein_sol (ξ, t) hS a b
    rw [e, mul_neg]
  have eC : ∫ z, ∑ a, ∑ b, (jmat F.J * (t : Matrix K K ℝ)) a b * (s z b * s z a) ∂N =
      ∑ a, ∑ b, (jmat F.J * (t : Matrix K K ℝ)) a b * YQ F.shift Sg b a (ξ, t) := by
    exact int_sum2 (jmat F.J * (t : Matrix K K ℝ)) (fun a b z => s z b * s z a) iQ
  rw [eA, integral_sub (f := fun z => -∑ a, ∑ b, jmat F.J a b * (z b * s z a))
    (g := fun z => ∑ a, ∑ b, (jmat F.J * (t : Matrix K K ℝ)) a b * (s z b * s z a)) iB.neg iC,
    integral_neg, eB, eC, neg_neg] at hm
  exact hm

/-- **One side of the a-priori identity** (`prop:fp-exist`): with `Q = E ℓℓᵀ`, `χ = E(∇²ω)⁻¹` for the row problem with
noise `N(0, Σ)` and Onsager term `T ∈ 𝒫_J`,
`(μ/2) tr Q − E|∇f(0)|²/(2μ) ≤ Σ_ab J_ab Σ_c Σ_bc χ_ac − Σ_ab (JT)_ab Q_ba`, by strong monotonicity and Stein's lemma. -/
theorem apriori_side (F : RowSide Ξ K) (Sg : Matrix K K ℝ) (hS : Sg.PosSemidef) (P : Measure Ξ)
    [IsProbabilityMeasure P] (hg2 : Integrable (fun ξ => ‖F.g ξ 0‖ ^ 2) P) (t : Cone F.J) :
    F.μ / 2 * ∑ a, ∫ ξ, YQ F.shift Sg a a (ξ, t) ∂P - (∫ ξ, ‖F.g ξ 0‖ ^ 2 ∂P) / (2 * F.μ) ≤
      ∑ a, ∑ b, jmat F.J a b * ∑ c, Sg b c * ∫ ξ, Yχ F.shift Sg a c (ξ, t) ∂P -
        ∑ a, ∑ b, (jmat F.J * (t : Matrix K K ℝ)) a b * ∫ ξ, YQ F.shift Sg b a (ξ, t) ∂P := by
  have iYQ := integrable_YQ_shift F Sg P hg2 t
  have iYχ := integrable_Yχ_shift F Sg P t
  have iA : Integrable (fun ξ => ∑ a, YQ F.shift Sg a a (ξ, t)) P :=
    integrable_finsetSum _ fun a _ => iYQ a a
  have iB : Integrable (fun ξ => ∑ a, ∑ b, jmat F.J a b * ∑ c, Sg b c * Yχ F.shift Sg a c (ξ, t)) P :=
    integrable_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ =>
      (integrable_finsetSum _ fun c _ => (iYχ a c).const_mul _).const_mul _
  have iC : Integrable (fun ξ => ∑ a, ∑ b, (jmat F.J * (t : Matrix K K ℝ)) a b * YQ F.shift Sg b a (ξ, t)) P :=
    integrable_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => (iYQ b a).const_mul _
  have hm : ∫ ξ, (F.μ / 2 * ∑ a, YQ F.shift Sg a a (ξ, t) - ‖F.g ξ 0‖ ^ 2 / (2 * F.μ)) ∂P ≤
      ∫ ξ, (∑ a, ∑ b, jmat F.J a b * ∑ c, Sg b c * Yχ F.shift Sg a c (ξ, t) -
        ∑ a, ∑ b, (jmat F.J * (t : Matrix K K ℝ)) a b * YQ F.shift Sg b a (ξ, t)) ∂P :=
    integral_mono ((iA.const_mul (F.μ / 2)).sub (hg2.div_const (2 * F.μ))) (iB.sub iC)
      (apriori_xi F Sg hS t)
  rw [integral_sub (iA.const_mul _) (hg2.div_const _), integral_const_mul,
    integral_finsetSum _ fun a _ => iYQ a a, integral_div,
    integral_sub (f := fun ξ => ∑ a, ∑ b, jmat F.J a b * ∑ c, Sg b c * Yχ F.shift Sg a c (ξ, t))
      (g := fun ξ => ∑ a, ∑ b, (jmat F.J * (t : Matrix K K ℝ)) a b * YQ F.shift Sg b a (ξ, t)) iB iC] at hm
  have eB : ∫ ξ, ∑ a, ∑ b, jmat F.J a b * ∑ c, Sg b c * Yχ F.shift Sg a c (ξ, t) ∂P =
      ∑ a, ∑ b, jmat F.J a b * ∑ c, Sg b c * ∫ ξ, Yχ F.shift Sg a c (ξ, t) ∂P := by
    refine (int_sum2 (jmat F.J) (fun a b ξ => ∑ c, Sg b c * Yχ F.shift Sg a c (ξ, t))
      fun a b => integrable_finsetSum _ fun c _ => (iYχ a c).const_mul _).trans ?_
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [int_sum1 (fun c => Sg b c) (fun c ξ => Yχ F.shift Sg a c (ξ, t)) fun c => iYχ a c]
  have eC : ∫ ξ, ∑ a, ∑ b, (jmat F.J * (t : Matrix K K ℝ)) a b * YQ F.shift Sg b a (ξ, t) ∂P =
      ∑ a, ∑ b, (jmat F.J * (t : Matrix K K ℝ)) a b * ∫ ξ, YQ F.shift Sg b a (ξ, t) ∂P := by
    exact int_sum2 (jmat F.J * (t : Matrix K K ℝ)) (fun a b ξ => YQ F.shift Sg b a (ξ, t))
      fun a b => iYQ b a
  rw [eB, eC] at hm
  exact hm

end Side

/-! ### The parameter space: four `k × k` matrices -/

/-- The parameter space `(Q_L, Q_R, T_L, T_R)`, as a Euclidean space. -/
abbrev Par4 (K : Type*) [Fintype K] := EuclideanSpace ℝ (Fin 4 × K × K)

/-- The `i`-th matrix of a parameter. -/
def gm (i : Fin 4) (v : Par4 K) : Matrix K K ℝ := Matrix.of fun a b => v (i, a, b)

/-- A parameter from four matrices. -/
noncomputable def mk4 (A B C D : Matrix K K ℝ) : Par4 K :=
  WithLp.toLp 2 fun q => ![A, B, C, D] q.1 q.2.1 q.2.2

@[simp] lemma gm_mk4_0 (A B C D : Matrix K K ℝ) : gm 0 (mk4 A B C D) = A := by ext; simp [gm, mk4]
@[simp] lemma gm_mk4_1 (A B C D : Matrix K K ℝ) : gm 1 (mk4 A B C D) = B := by ext; simp [gm, mk4]
@[simp] lemma gm_mk4_2 (A B C D : Matrix K K ℝ) : gm 2 (mk4 A B C D) = C := by ext; simp [gm, mk4]
@[simp] lemma gm_mk4_3 (A B C D : Matrix K K ℝ) : gm 3 (mk4 A B C D) = D := by ext; simp [gm, mk4]

lemma gm_smul (i : Fin 4) (c : ℝ) (v : Par4 K) : gm i (c • v) = c • gm i v := by ext; simp [gm]

lemma gm_add (i : Fin 4) (v w : Par4 K) : gm i (v + w) = gm i v + gm i w := by ext; simp [gm]

lemma gm_zero (i : Fin 4) : gm i (0 : Par4 K) = 0 := by ext; simp [gm]

lemma continuous_gm (i : Fin 4) : Continuous (gm (K := K) i) :=
  continuous_pi fun a => continuous_pi fun b => PiLp.continuous_apply 2 _ (i, a, b)

lemma continuous_mk4 : Continuous fun p : (Matrix K K ℝ × Matrix K K ℝ) × (Matrix K K ℝ × Matrix K K ℝ) =>
    mk4 p.1.1 p.1.2 p.2.1 p.2.2 := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun q => ?_)
  rcases q with ⟨i, a, b⟩
  fin_cases i <;> simp <;> fun_prop

lemma mk4_gm (v : Par4 K) : mk4 (gm 0 v) (gm 1 v) (gm 2 v) (gm 3 v) = v := by
  ext ⟨i, a, b⟩; fin_cases i <;> simp [gm, mk4]

/-- `‖v‖ ≤ √(#entries) · M` if every entry is at most `M` in absolute value. -/
lemma norm_par_le {ι : Type*} [Fintype ι] (v : EuclideanSpace ℝ ι) {M : ℝ} (hM : ∀ i, |v i| ≤ M) :
    ‖v‖ ≤ √(Fintype.card ι) * M := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · rw [EuclideanSpace.norm_eq]; simp
  obtain ⟨i₀⟩ := hι
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM i₀)
  rw [EuclideanSpace.norm_eq, ← Real.sqrt_sq hM0, ← Real.sqrt_mul (Nat.cast_nonneg _)]
  refine Real.sqrt_le_sqrt ?_
  calc ∑ i, ‖v i‖ ^ 2 ≤ ∑ _i : ι, M ^ 2 := Finset.sum_le_sum fun i _ => by
        rw [Real.norm_eq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hM i) 2
    _ = _ := by simp

/-- For a PSD matrix, `|Q_ab| ≤ tr Q`. -/
lemma abs_le_trace {Q : Matrix K K ℝ} (hQ : Q.PosSemidef) (a b : K) : |Q a b| ≤ Q.trace := by
  have hd : ∀ c, 0 ≤ Q c c := fun c => hQ.diag_nonneg
  have htr : ∀ c, Q c c ≤ Q.trace := fun c =>
    Finset.single_le_sum (f := fun c => Q c c) (fun c _ => hd c) (Finset.mem_univ c)
  have hsym : Q b a = Q a b := by
    have := hQ.1; simpa using congrFun (congrFun this a) b
  by_cases hab : a = b
  · subst hab; rw [abs_of_nonneg (hd a)]; exact htr a
  have hq : ∀ s : ℝ, 0 ≤ Q a a + s * Q a b + s * Q b a + s ^ 2 * Q b b := fun s => by
    have h := hQ.dotProduct_mulVec_nonneg (Pi.single a 1 + s • Pi.single b 1)
    have e : star (Pi.single a 1 + s • Pi.single b 1) ⬝ᵥ Q *ᵥ (Pi.single a 1 + s • Pi.single b 1) =
        Q a a + s * Q a b + s * Q b a + s ^ 2 * Q b b := by
      simp only [star_trivial, mulVec_add, mulVec_smul, dotProduct_add, add_dotProduct, dotProduct_smul,
        smul_dotProduct, mulVec_single_one, single_one_dotProduct, smul_eq_mul]
      simp [col, transpose_apply]
      ring
    rwa [e] at h
  have h1 := hq 1
  have h2 := hq (-1)
  rw [hsym] at h1 h2
  have hsum : Q a a + Q b b ≤ Q.trace := by
    have := Finset.add_le_sum (f := fun c => Q c c) (fun c _ => hd c) (Finset.mem_univ a)
      (Finset.mem_univ b) hab
    simpa [Matrix.trace] using this
  rw [abs_le]; constructor <;> nlinarith [hd a, hd b]

/-! ### The fixed-point map of `def:fp` -/

/-- The data of `prop:fp-exist`: the two row problems, the row-input laws and `α = n/p`. -/
structure FPData (ΞL ΞR : Type*) [TopologicalSpace ΞL] [TopologicalSpace ΞR] [MeasurableSpace ΞL]
    [MeasurableSpace ΞR] (K : Type*) [Fintype K] [DecidableEq K] where
  FL : RowSide ΞL K
  FR : RowSide ΞR K
  PL : Measure ΞL
  PR : Measure ΞR
  α : ℝ

variable {ΞL ΞR : Type*} [TopologicalSpace ΞL] [TopologicalSpace ΞR] [MeasurableSpace ΞL]
  [MeasurableSpace ΞR] [OpensMeasurableSpace ΞL] [OpensMeasurableSpace ΞR]
  [SecondCountableTopology ΞL] [SecondCountableTopology ΞR]

/-- The hypotheses of `prop:fp-exist` in row form: probability laws, `α > 0`, the pairing `J_R = -J_L` (A2),
a common monotonicity constant `μ` (A3), and `E|∇f(0)|² < ∞` on both sides. -/
structure FPHyp (D : FPData ΞL ΞR K) : Prop where
  probL : IsProbabilityMeasure D.PL
  probR : IsProbabilityMeasure D.PR
  hα : 0 < D.α
  hJ : D.FR.J = -D.FL.J
  hμ : D.FR.μ = D.FL.μ
  hgL : Integrable (fun ξ => ‖D.FL.g ξ 0‖ ^ 2) D.PL
  hgR : Integrable (fun ς => ‖D.FR.g ς 0‖ ^ 2) D.PR

namespace FPData

variable (D : FPData ΞL ΞR K)

/-- The domain `𝒟 = {Q_L, Q_R ⪰ 0, T_L ∈ 𝒫_{J_L}, T_R ∈ 𝒫_{J_R}}`. -/
def Dset : Set (Par4 K) :=
  {v | (gm 0 v).PosSemidef ∧ (gm 1 v).PosSemidef ∧ gm 2 v ∈ Cone D.FL.J ∧ gm 3 v ∈ Cone D.FR.J}

lemma isClosed_Dset : IsClosed D.Dset :=
  (isClosed_setOfPred_posSemidef.preimage (continuous_gm 0)).inter
    ((isClosed_setOfPred_posSemidef.preimage (continuous_gm 1)).inter
      (((isClosed_cone _).preimage (continuous_gm 2)).inter ((isClosed_cone _).preimage (continuous_gm 3))))

lemma convex_Dset : Convex ℝ D.Dset := by
  rintro v ⟨h0, h1, h2, h3⟩ w ⟨h0', h1', h2', h3'⟩ a b ha hb hab
  simp only [Dset, Set.mem_setOf_eq, gm_add, gm_smul]
  exact ⟨(h0.smul ha).add (h0'.smul hb), (h1.smul ha).add (h1'.smul hb),
    convex_cone _ h2 h2' ha hb hab, convex_cone _ h3 h3' ha hb hab⟩

lemma zero_mem_Dset : (0 : Par4 K) ∈ D.Dset := by
  simp only [Dset, Set.mem_setOf_eq, gm_zero]
  exact ⟨PosSemidef.zero, PosSemidef.zero, zero_mem_cone _, zero_mem_cone _⟩

lemma smul_mem_Dset {v : Par4 K} (hv : v ∈ D.Dset) {c : ℝ} (hc : 0 ≤ c) : c • v ∈ D.Dset := by
  obtain ⟨h0, h1, h2, h3⟩ := hv
  simp only [Dset, Set.mem_setOf_eq, gm_smul]
  exact ⟨h0.smul hc, h1.smul hc, smul_mem_cone h2 hc, smul_mem_cone h3 hc⟩

/-- The Onsager matrices of a parameter in `𝒟`. -/
def tL (v : D.Dset) : Cone D.FL.J := ⟨gm 2 v, v.2.2.2.1⟩
def tR (v : D.Dset) : Cone D.FR.J := ⟨gm 3 v, v.2.2.2.2⟩

lemma continuous_tL : Continuous D.tL :=
  ((continuous_gm 2).comp continuous_subtypeVal).subtype_mk _
lemma continuous_tR : Continuous D.tR :=
  ((continuous_gm 3).comp continuous_subtypeVal).subtype_mk _

/-- The row averages at a parameter: `Q_L = E ℓℓᵀ` (noise `N(0, Q_R)`, Onsager term `T_L`), `Q_R = E ρρᵀ`
(noise `N(0, αQ_L)`, Onsager term `T_R`), and the responses `χ_L`, `χ_R`. -/
noncomputable def QLo (v : D.Dset) : Matrix K K ℝ :=
  Matrix.of fun a b => ∫ ξ, YQ D.FL.shift (gm 1 v) a b (ξ, D.tL v) ∂D.PL
noncomputable def QRo (v : D.Dset) : Matrix K K ℝ :=
  Matrix.of fun a b => ∫ ς, YQ D.FR.shift (D.α • gm 0 v) a b (ς, D.tR v) ∂D.PR
noncomputable def χLo (v : D.Dset) : Matrix K K ℝ :=
  Matrix.of fun a b => ∫ ξ, Yχ D.FL.shift (gm 1 v) a b (ξ, D.tL v) ∂D.PL
noncomputable def χRo (v : D.Dset) : Matrix K K ℝ :=
  Matrix.of fun a b => ∫ ς, Yχ D.FR.shift (D.α • gm 0 v) a b (ς, D.tR v) ∂D.PR

/-- **The fixed-point map of `def:fp`**: `(Q_L, Q_R, T_L, T_R) ↦ (E ℓℓᵀ, E ρρᵀ, -χ_R, -αχ_L)`. -/
noncomputable def Φ (v : D.Dset) : Par4 K := mk4 (D.QLo v) (D.QRo v) (-D.χRo v) (-(D.α • D.χLo v))

end FPData

lemma cont_param {X Ξ C : Type*} [TopologicalSpace X] [TopologicalSpace Ξ] [TopologicalSpace C]
    {τ : X → C} (hτ : Continuous τ) {φ : (Ξ × C) × EK → ℝ} (hφ : Continuous φ) :
    Continuous fun q : X × Ξ × EK => φ ((q.2.1, τ q.1), q.2.2) :=
  hφ.comp ((continuous_snd.fst.prodMk (hτ.comp continuous_fst)).prodMk continuous_snd.snd)

lemma RowSide.abs_solmul_shift {Ξ : Type*} [TopologicalSpace Ξ] (F : RowSide Ξ K) (t : Cone F.J)
    (ξ : Ξ) (z : EK) (a b : K) :
    |F.shift.sol (ξ, t) z a * F.shift.sol (ξ, t) z b| ≤
      0 + 2 / F.μ ^ 2 * ‖z‖ ^ 2 + 2 / F.μ ^ 2 * ‖F.g ξ 0‖ ^ 2 := by
  have h1 := F.shift.abs_solmul_le (ξ, t) z a b
  have h2 : F.shift.g (ξ, t) 0 = F.g ξ 0 := RowSide.shift_g0 F (ξ, t)
  have h3 : F.shift.μ = F.μ := rfl
  rw [h2, h3] at h1
  exact h1

namespace FPData

variable {D : FPData ΞL ΞR K} (H : FPHyp D)
include H

lemma continuous_QLo : Continuous D.QLo := continuous_pi fun a => continuous_pi fun b => by
  haveI := H.probL
  have hμ := D.FL.hμ
  exact cont_rE_int D.PL (Sg := fun v : D.Dset => gm 1 (v : Par4 K))
    ((continuous_gm 1).comp continuous_subtypeVal) (fun v => v.2.2.1)
    (Φ := fun v ξ z => D.FL.shift.sol (ξ, D.tL v) z a * D.FL.shift.sol (ξ, D.tL v) z b)
    (cont_param D.continuous_tL (cont_solmul D.FL.shift a b)) (c₁ := 0) (c₂ := 2 / D.FL.μ ^ 2)
    (by positivity) (H.hgL.const_mul _) fun v ξ z => D.FL.abs_solmul_shift _ ξ z a b

lemma continuous_QRo : Continuous D.QRo := continuous_pi fun a => continuous_pi fun b => by
  haveI := H.probR
  have hμ := D.FR.hμ
  exact cont_rE_int D.PR (Sg := fun v : D.Dset => D.α • gm 0 (v : Par4 K))
    (((continuous_gm 0).comp continuous_subtypeVal).const_smul D.α)
    (fun v => v.2.1.smul H.hα.le)
    (Φ := fun v ξ z => D.FR.shift.sol (ξ, D.tR v) z a * D.FR.shift.sol (ξ, D.tR v) z b)
    (cont_param D.continuous_tR (cont_solmul D.FR.shift a b)) (c₁ := 0) (c₂ := 2 / D.FR.μ ^ 2)
    (by positivity) (H.hgR.const_mul _) fun v ξ z => D.FR.abs_solmul_shift _ ξ z a b

lemma continuous_χLo : Continuous D.χLo := continuous_pi fun a => continuous_pi fun b => by
  haveI := H.probL
  exact cont_rE_int D.PL (Sg := fun v : D.Dset => gm 1 (v : Par4 K))
    ((continuous_gm 1).comp continuous_subtypeVal) (fun v => v.2.2.1)
    (Φ := fun v ξ z => D.FL.shift.respEnt (ξ, D.tL v) z a b)
    (cont_param D.continuous_tL (D.FL.shift.continuous_respEnt a b)) le_rfl (integrable_const (0 : ℝ))
    fun v ξ z => D.FL.shift.abs_respEnt_le' _ z a b

lemma continuous_χRo : Continuous D.χRo := continuous_pi fun a => continuous_pi fun b => by
  haveI := H.probR
  exact cont_rE_int D.PR (Sg := fun v : D.Dset => D.α • gm 0 (v : Par4 K))
    (((continuous_gm 0).comp continuous_subtypeVal).const_smul D.α)
    (fun v => v.2.1.smul H.hα.le)
    (Φ := fun v ξ z => D.FR.shift.respEnt (ξ, D.tR v) z a b)
    (cont_param D.continuous_tR (D.FR.shift.continuous_respEnt a b)) le_rfl (integrable_const (0 : ℝ))
    fun v ξ z => D.FR.shift.abs_respEnt_le' _ z a b

/-- **The fixed-point map is continuous** on `𝒟`. -/
theorem continuous_Φ : Continuous D.Φ :=
  continuous_mk4.comp (((continuous_QLo H).prodMk (continuous_QRo H)).prodMk
    ((continuous_χRo H).neg.prodMk ((continuous_χLo H).const_smul D.α).neg))

end FPData

/-! ### Invariance of `𝒟` (`lem:signs`) -/

/-- `⟨(∇²ω)⁻¹ w, J w⟩ ≥ 0`, written in entries. -/
lemma RowSide.resp_form_nonneg {Ξ : Type*} [TopologicalSpace Ξ] (F : RowSide Ξ K) (ξ : Ξ) (z w : EK) :
    0 ≤ ∑ a, ∑ b, (w b * F.J w a) * F.respEnt ξ z a b := by
  set v := F.resp ξ z w
  have hv : ∀ a, ∑ b, w b * F.respEnt ξ z a b = v a := fun a => by
    simp only [RowSide.respEnt, v]
    conv_rhs => rw [basis_expand w]
    simp [map_sum, map_smul]
  have e : ∑ a, ∑ b, (w b * F.J w a) * F.respEnt ξ z a b = ⟪v, F.J w⟫ := by
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← hv a]
    simp only [RCLike.inner_apply, conj_trivial, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => by ring
  rw [e]
  have hw : w = F.hess ξ z v := (F.hess_resp ξ z w).symm
  have hp := F.hpos ξ (F.sol ξ z) v
  have e2 : ⟪v, F.J w⟫ = ⟪F.J (F.hess ξ z v), v⟫ := by
    rw [real_inner_comm, hw]
  rw [e2]
  have : F.hess ξ z v = fderiv ℝ (F.g ξ) (F.sol ξ z) v + F.S v := rfl
  rw [this]
  exact le_trans (mul_nonneg F.hμ.le (sq_nonneg _)) hp

/-- **`lem:signs` (ii), pointwise strict sign**: `⟨(∇²ω)⁻¹ w, J w⟩ > 0` for `w ≠ 0`. -/
lemma RowSide.resp_form_pos {Ξ : Type*} [TopologicalSpace Ξ] (F : RowSide Ξ K) (ξ : Ξ) (z w : EK)
    (hw : w ≠ 0) :
    0 < ∑ a, ∑ b, (w b * F.J w a) * F.respEnt ξ z a b := by
  set v := F.resp ξ z w
  have hv : ∀ a, ∑ b, w b * F.respEnt ξ z a b = v a := fun a => by
    simp only [RowSide.respEnt, v]
    conv_rhs => rw [basis_expand w]
    simp [map_sum, map_smul]
  have e : ∑ a, ∑ b, (w b * F.J w a) * F.respEnt ξ z a b = ⟪v, F.J w⟫ := by
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← hv a]
    simp only [RCLike.inner_apply, conj_trivial, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => by ring
  rw [e]
  have hw' : w = F.hess ξ z v := (F.hess_resp ξ z w).symm
  have hv0 : v ≠ 0 := by
    intro h0; apply hw; rw [hw', h0, map_zero]
  have hp := F.hpos ξ (F.sol ξ z) v
  have e2 : ⟪v, F.J w⟫ = ⟪F.J (F.hess ξ z v), v⟫ := by
    rw [real_inner_comm, hw']
  rw [e2]
  have : F.hess ξ z v = fderiv ℝ (F.g ξ) (F.sol ξ z) v + F.S v := rfl
  rw [this]
  exact lt_of_lt_of_le (mul_pos F.hμ (sq_pos_of_pos (norm_pos_iff.mpr hv0))) hp

section Inv

variable {Ξ : Type*} [TopologicalSpace Ξ] [MeasurableSpace Ξ] [OpensMeasurableSpace Ξ]
  [SecondCountableTopology Ξ]

lemma iRz (F : RowSide Ξ K) (Sg : Matrix K K ℝ) (t : Cone F.J) (ξ : Ξ) (a b : K) :
    Integrable (fun z => F.shift.respEnt (ξ, t) z a b) (multivariateGaussian 0 Sg) := by
  have hc := F.shift.continuous_respEnt_at (ξ, t) a b
  exact int_z Sg hc (c₁ := F.shift.μ⁻¹) (c₂ := 0) fun z => by
    simpa using F.shift.abs_respEnt_le (ξ, t) z a b

/-- `E ℓℓᵀ ⪰ 0`. -/
theorem psd_YQ (F : RowSide Ξ K) (Sg : Matrix K K ℝ) (P : Measure Ξ) [IsProbabilityMeasure P]
    (hg2 : Integrable (fun ξ => ‖F.g ξ 0‖ ^ 2) P) (t : Cone F.J) :
    (Matrix.of fun a b => ∫ ξ, YQ F.shift Sg a b (ξ, t) ∂P).PosSemidef := by
  have hsym : ∀ ξ a b, YQ F.shift Sg a b (ξ, t) = YQ F.shift Sg b a (ξ, t) := fun ξ a b => by
    simp only [YQ, rE]; congr 1; funext z; ring
  rw [posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x => ?_⟩
  · ext a b
    simp only [conjTranspose_apply, Matrix.of_apply, star_trivial]
    exact integral_congr_ae (ae_of_all _ fun ξ => hsym ξ b a)
  · have e : star x ⬝ᵥ (Matrix.of fun a b => ∫ ξ, YQ F.shift Sg a b (ξ, t) ∂P) *ᵥ x =
        ∑ a, ∑ b, (x a * x b) * ∫ ξ, YQ F.shift Sg a b (ξ, t) ∂P := by
      simp only [star_trivial, dotProduct, mulVec, Matrix.of_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
    rw [e, ← int_sum2 (fun a b => x a * x b) (fun a b ξ => YQ F.shift Sg a b (ξ, t))
      (integrable_YQ_shift F Sg P hg2 t)]
    refine integral_nonneg fun ξ => ?_
    have e2 : ∑ a, ∑ b, (x a * x b) * YQ F.shift Sg a b (ξ, t) =
        ∫ z, (∑ a, x a * F.shift.sol (ξ, t) z a) ^ 2 ∂(multivariateGaussian 0 Sg) := by
      show ∑ a, ∑ b, (x a * x b) * ∫ z, F.shift.sol (ξ, t) z a * F.shift.sol (ξ, t) z b
        ∂(multivariateGaussian 0 Sg) = _
      rw [← int_sum2 (fun a b => x a * x b)
        (fun a b z => F.shift.sol (ξ, t) z a * F.shift.sol (ξ, t) z b) fun a b => iQz F Sg t ξ b a]
      congr 1; funext z
      rw [sq, Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
    rw [e2]
    exact integral_nonneg fun z => sq_nonneg _

/-- `-c E[(∇²ω)⁻¹] ∈ 𝒫_{J'}` for the paired `J' = -J` and `c ≥ 0` (`lem:signs`). -/
theorem cone_Yχ (F : RowSide Ξ K) (Sg : Matrix K K ℝ) (P : Measure Ξ) [IsProbabilityMeasure P]
    (t : Cone F.J) {J' : EK →L[ℝ] EK} (hJ' : J' = -F.J) {c : ℝ} (hc : 0 ≤ c) :
    -(c • Matrix.of fun a b => ∫ ξ, Yχ F.shift Sg a b (ξ, t) ∂P) ∈ Cone J' := by
  intro w
  set M := Matrix.of fun a b => ∫ ξ, Yχ F.shift Sg a b (ξ, t) ∂P
  have e : ⟪J' (mclm (-(c • M)) w), w⟫ = c * ⟪F.J (mclm M w), w⟫ := by
    rw [hJ']
    simp [mclm, map_neg, map_smul, inner_neg_left, real_inner_smul_left]
  rw [e]
  refine mul_nonneg hc ?_
  rw [J_symm F.hJ F.hJJ, inner_mclm]
  have e2 : ∑ a, ∑ b, M a b * w b * F.J w a = ∑ a, ∑ b, (w b * F.J w a) * M a b :=
    Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  rw [e2]
  show 0 ≤ ∑ a, ∑ b, (w b * F.J w a) * ∫ ξ, Yχ F.shift Sg a b (ξ, t) ∂P
  rw [← int_sum2 (fun a b => w b * F.J w a) (fun a b ξ => Yχ F.shift Sg a b (ξ, t))
    (integrable_Yχ_shift F Sg P t)]
  refine integral_nonneg fun ξ => ?_
  show 0 ≤ ∑ a, ∑ b, (w b * F.J w a) * ∫ z, F.shift.respEnt (ξ, t) z a b ∂(multivariateGaussian 0 Sg)
  rw [← int_sum2 (fun a b => w b * F.J w a) (fun a b z => F.shift.respEnt (ξ, t) z a b)
    (iRz F Sg t ξ)]
  exact integral_nonneg fun z => F.shift.resp_form_nonneg (ξ, t) z w

/-- **`lem:signs` (ii), strict sign of `χ⁰`**: `⟨J χ⁰ w, w⟩ > 0` for all `w ≠ 0`. -/
theorem strict_Yχ (F : RowSide Ξ K) (Sg : Matrix K K ℝ) (P : Measure Ξ) [IsProbabilityMeasure P]
    (t : Cone F.J) {w : EK} (hw : w ≠ 0) :
    0 < ⟪F.J (mclm (Matrix.of fun a b => ∫ ξ, Yχ F.shift Sg a b (ξ, t) ∂P) w), w⟫ := by
  set M := Matrix.of fun a b => ∫ ξ, Yχ F.shift Sg a b (ξ, t) ∂P
  rw [J_symm F.hJ F.hJJ, inner_mclm]
  have e2 : ∑ a, ∑ b, M a b * w b * F.J w a = ∑ a, ∑ b, (w b * F.J w a) * M a b :=
    Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  rw [e2]
  show 0 < ∑ a, ∑ b, (w b * F.J w a) * ∫ ξ, Yχ F.shift Sg a b (ξ, t) ∂P
  rw [← int_sum2 (fun a b => w b * F.J w a) (fun a b ξ => Yχ F.shift Sg a b (ξ, t))
    (integrable_Yχ_shift F Sg P t)]
  have hpos_ξ : ∀ ξ, 0 < ∑ a, ∑ b, (w b * F.J w a) * Yχ F.shift Sg a b (ξ, t) := by
    intro ξ
    show 0 < ∑ a, ∑ b, (w b * F.J w a) * ∫ z, F.shift.respEnt (ξ, t) z a b
      ∂(multivariateGaussian 0 Sg)
    rw [← int_sum2 (fun a b => w b * F.J w a) (fun a b z => F.shift.respEnt (ξ, t) z a b)
      (iRz F Sg t ξ)]
    have hint : Integrable (fun z => ∑ a, ∑ b, (w b * F.J w a) * F.shift.respEnt (ξ, t) z a b)
        (multivariateGaussian 0 Sg) :=
      integrable_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ =>
        (iRz F Sg t ξ a b).const_mul _
    refine (integral_pos_iff_support_of_nonneg
      (f := fun z => ∑ a, ∑ b, (w b * F.J w a) * F.shift.respEnt (ξ, t) z a b)
      (fun z => F.shift.resp_form_nonneg (ξ, t) z w) hint).2 ?_
    have hsupp : Function.support (fun z => ∑ a, ∑ b, (w b * F.J w a) * F.shift.respEnt (ξ, t) z a b) =
        Set.univ := by
      ext z; simp only [Function.mem_support, Set.mem_univ, iff_true]
      exact (F.shift.resp_form_pos (ξ, t) z w hw).ne'
    rw [hsupp, measure_univ]; exact zero_lt_one
  have hint_ξ : Integrable (fun ξ => ∑ a, ∑ b, (w b * F.J w a) * Yχ F.shift Sg a b (ξ, t)) P :=
    integrable_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ =>
      (integrable_Yχ_shift F Sg P t a b).const_mul _
  refine (integral_pos_iff_support_of_nonneg
    (f := fun ξ => ∑ a, ∑ b, (w b * F.J w a) * Yχ F.shift Sg a b (ξ, t))
    (fun ξ => (hpos_ξ ξ).le) hint_ξ).2 ?_
  have hsupp : Function.support (fun ξ => ∑ a, ∑ b, (w b * F.J w a) * Yχ F.shift Sg a b (ξ, t)) =
      Set.univ := by
    ext ξ; simp [(hpos_ξ ξ).ne']
  rw [hsupp, measure_univ]; exact zero_lt_one

/-- **`lem:signs` (ii)**: `χ⁰` is strictly positive on min columns (`J w = w`). -/
theorem Yχ_min_pos (F : RowSide Ξ K) (Sg : Matrix K K ℝ) (P : Measure Ξ) [IsProbabilityMeasure P]
    (t : Cone F.J) {w : EK} (hw : w ≠ 0) (hmin : F.J w = w) :
    0 < ⟪mclm (Matrix.of fun a b => ∫ ξ, Yχ F.shift Sg a b (ξ, t) ∂P) w, w⟫ := by
  have h := strict_Yχ F Sg P t hw
  rwa [J_symm F.hJ F.hJJ, hmin] at h

/-- **`lem:signs` (ii)**: `χ⁰` is strictly negative on max columns (`J w = -w`). -/
theorem Yχ_max_neg (F : RowSide Ξ K) (Sg : Matrix K K ℝ) (P : Measure Ξ) [IsProbabilityMeasure P]
    (t : Cone F.J) {w : EK} (hw : w ≠ 0) (hmax : F.J w = -w) :
    ⟪mclm (Matrix.of fun a b => ∫ ξ, Yχ F.shift Sg a b (ξ, t) ∂P) w, w⟫ < 0 := by
  have h := strict_Yχ F Sg P t hw
  rw [J_symm F.hJ F.hJJ, hmax, inner_neg_right] at h
  linarith

end Inv

/-! ### The cancellation (`apriori_cancellation` in entries) -/

/-- `U(J, Q, χ) = Σ_ab J_ab Σ_c Q_bc χ_ac`. -/
def Uf (J Q χ : Matrix K K ℝ) : ℝ := ∑ a, ∑ b, J a b * ∑ c, Q b c * χ a c
/-- `W(J, χ, Q) = Σ_ab (Jχ)_ab Q_ba`. -/
def Wf (J χ Q : Matrix K K ℝ) : ℝ := ∑ a, ∑ b, (J * χ) a b * Q b a

lemma Uf_eq_Wf {J Q χ : Matrix K K ℝ} (hJ : ∀ a b, J a b = J b a) (hQ : ∀ a b, Q a b = Q b a) :
    Uf J Q χ = Wf J χ Q := by
  simp only [Uf, Wf, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
  -- `Σ_a Σ_b Σ_c J_ab Q_bc χ_ac = Σ_a Σ_b Σ_d J_ad χ_db Q_ba`
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [hJ a b, hQ b c]; ring

lemma Uf_smul_Q (J Q χ : Matrix K K ℝ) (r : ℝ) : Uf J (r • Q) χ = r * Uf J Q χ := by
  simp only [Uf, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun c _ => by ring

lemma Uf_neg_J (J Q χ : Matrix K K ℝ) : Uf (-J) Q χ = -Uf J Q χ := by
  simp only [Uf, Matrix.neg_apply, neg_mul, Finset.sum_neg_distrib]

lemma Wf_smul_χ (J χ Q : Matrix K K ℝ) (r : ℝ) : Wf J (r • χ) Q = r * Wf J χ Q := by
  simp only [Wf, Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

lemma Wf_neg_J (J χ Q : Matrix K K ℝ) : Wf (-J) χ Q = -Wf J χ Q := by
  simp only [Wf, Matrix.neg_mul, Matrix.neg_apply, neg_mul, Finset.sum_neg_distrib]

lemma jmat_neg (J : EK →L[ℝ] EK) : jmat (-J) = -jmat J := by
  ext a b; simp [jmat]

lemma abs_int_le {Ξ : Type*} [MeasurableSpace Ξ] {P : Measure Ξ} [IsProbabilityMeasure P] {f : Ξ → ℝ}
    {C : ℝ} (hf : ∀ x, |f x| ≤ C) : |∫ x, f x ∂P| ≤ C := by
  have h := norm_integral_le_of_norm_le_const (μ := P) (C := C) (ae_of_all _ fun x => by
    rw [Real.norm_eq_abs]; exact hf x)
  simpa [Real.norm_eq_abs] using h

lemma abs_Yχ_le {Ξ : Type*} [TopologicalSpace Ξ] (F : RowSide Ξ K) (Sg : Matrix K K ℝ) (p : Ξ) (a b : K) :
    |Yχ F Sg a b p| ≤ F.μ⁻¹ :=
  abs_int_le fun z => F.abs_respEnt_le p z a b

namespace FPData

variable {D : FPData ΞL ΞR K} (H : FPHyp D)
include H

/-- **`Φ(𝒟) ⊆ 𝒟`** (`lem:signs`). -/
theorem Φ_mem (v : D.Dset) : D.Φ v ∈ D.Dset := by
  haveI := H.probL; haveI := H.probR
  simp only [Φ, Dset, Set.mem_setOf_eq, gm_mk4_0, gm_mk4_1, gm_mk4_2, gm_mk4_3]
  refine ⟨psd_YQ D.FL _ D.PL H.hgL _, psd_YQ D.FR _ D.PR H.hgR _, ?_,
    cone_Yχ D.FL _ D.PL _ H.hJ H.hα.le⟩
  have := cone_Yχ D.FR (D.α • gm 0 (v : Par4 K)) D.PR (D.tR v) (J' := D.FL.J)
    (by rw [H.hJ, neg_neg]) zero_le_one
  rwa [one_smul] at this

/-- The a-priori constant `B = E|∇f^L(0)|² + α⁻¹ E|∇f^R(0)|²`. -/
noncomputable def Bc (D : FPData ΞL ΞR K) : ℝ :=
  (∫ ξ, ‖D.FL.g ξ 0‖ ^ 2 ∂D.PL) + D.α⁻¹ * ∫ ς, ‖D.FR.g ς 0‖ ^ 2 ∂D.PR

omit H in
lemma Bc_nonneg (hα : 0 < D.α) : 0 ≤ D.Bc :=
  add_nonneg (integral_nonneg fun _ => sq_nonneg _)
    (mul_nonneg (inv_nonneg.2 hα.le) (integral_nonneg fun _ => sq_nonneg _))

set_option maxHeartbeats 1000000 in
/-- **The a-priori bound of `prop:fp-exist`**: every fixed point `x = Φ(τx)` of the homotopy (`τ ≥ 0`) satisfies
`tr Q_L + α⁻¹ tr Q_R ≤ μ⁻² (E|∇f^L(0)|² + α⁻¹ E|∇f^R(0)|²)`. -/
theorem apriori {τ : ℝ} {x : Par4 K} (hy : τ • x ∈ D.Dset) (hx : D.Φ ⟨τ • x, hy⟩ = x) :
    (gm 0 x).trace + D.α⁻¹ * (gm 1 x).trace ≤ (D.FL.μ ^ 2)⁻¹ * D.Bc := by
  haveI := H.probL; haveI := H.probR
  set y : D.Dset := ⟨τ • x, hy⟩
  have hμ := D.FL.hμ
  have hα := H.hα
  have h0 : gm 0 x = D.QLo y := by rw [← hx]; simp [Φ]
  have h1 : gm 1 x = D.QRo y := by rw [← hx]; simp [Φ]
  have h2 : gm 2 x = -D.χRo y := by rw [← hx]; simp [Φ]
  have h3 : gm 3 x = -(D.α • D.χLo y) := by rw [← hx]; simp [Φ]
  have hy1 : gm 1 (y : Par4 K) = τ • gm 1 x := gm_smul 1 τ x
  have hy0 : gm 0 (y : Par4 K) = τ • gm 0 x := gm_smul 0 τ x
  have ht2 : ((D.tL y : Cone D.FL.J) : Matrix K K ℝ) = τ • gm 2 x := gm_smul 2 τ x
  have ht3 : ((D.tR y : Cone D.FR.J) : Matrix K K ℝ) = τ • gm 3 x := gm_smul 3 τ x
  -- the two sides
  have sL := apriori_side D.FL (gm 1 (y : Par4 K)) hy.2.1 D.PL H.hgL (D.tL y)
  have sR := apriori_side D.FR (D.α • gm 0 (y : Par4 K)) (hy.1.smul hα.le) D.PR H.hgR (D.tR y)
  set J := jmat D.FL.J
  have hJs : ∀ a b, J a b = J b a := jmat_symm D.FL.hJ D.FL.hJJ
  have hJR : jmat D.FR.J = -J := by rw [H.hJ, jmat_neg]
  set QL := gm 0 x
  set QR := gm 1 x
  set χL := D.χLo y
  set χR := D.χRo y
  have hQL : ∀ a b, QL a b = QL b a := fun a b => by
    have := (Φ_mem H y).1; rw [hx] at this
    simpa using congrFun (congrFun this.1 b) a
  have hQR : ∀ a b, QR a b = QR b a := fun a b => by
    have := (Φ_mem H y).2.1; rw [hx] at this
    simpa using congrFun (congrFun this.1 b) a
  -- rewrite the two sides in terms of `U`, `W`
  have eL1 : ∑ a, ∑ b, J a b * ∑ c, gm 1 (y : Par4 K) b c * ∫ ξ, Yχ D.FL.shift (gm 1 (y : Par4 K)) a c
      (ξ, D.tL y) ∂D.PL = τ * Uf J QR χL := by
    rw [hy1, ← Uf_smul_Q]; rfl
  have eL2 : ∑ a, ∑ b, (J * ((D.tL y : Cone D.FL.J) : Matrix K K ℝ)) a b *
      ∫ ξ, YQ D.FL.shift (gm 1 (y : Par4 K)) b a (ξ, D.tL y) ∂D.PL = -τ * Wf J χR QL := by
    rw [ht2, h2, h0, show τ • -χR = (-τ) • χR by simp, ← Wf_smul_χ]; rfl
  have eR1 : ∑ a, ∑ b, jmat D.FR.J a b * ∑ c, (D.α • gm 0 (y : Par4 K)) b c *
      ∫ ς, Yχ D.FR.shift (D.α • gm 0 (y : Par4 K)) a c (ς, D.tR y) ∂D.PR =
      -(D.α * τ) * Uf J QL χR := by
    show Uf (jmat D.FR.J) (D.α • gm 0 (y : Par4 K)) χR = _
    rw [hJR, Uf_neg_J, hy0, smul_smul, Uf_smul_Q]; ring
  have eR2 : ∑ a, ∑ b, (jmat D.FR.J * ((D.tR y : Cone D.FR.J) : Matrix K K ℝ)) a b *
      ∫ ς, YQ D.FR.shift (D.α • gm 0 (y : Par4 K)) b a (ς, D.tR y) ∂D.PR =
      D.α * τ * Wf J χL QR := by
    show Wf (jmat D.FR.J) ((D.tR y : Cone D.FR.J) : Matrix K K ℝ) (D.QRo y) = _
    rw [hJR, Wf_neg_J, ht3, h3, ← h1, show τ • -(D.α • χL) = (-(D.α * τ)) • χL by
      rw [smul_neg, smul_smul, neg_smul, mul_comm], Wf_smul_χ]; ring
  have eL1' : ∑ a, ∑ b, J a b * ∑ c, gm 1 (y : Par4 K) b c * ∫ ξ, Yχ D.FL.shift (gm 1 (y : Par4 K)) a c
      (ξ, D.tL y) ∂D.PL = τ * Uf J QR χL := eL1
  have htL : QL.trace = ∑ a, ∫ ξ, YQ D.FL.shift (gm 1 (y : Par4 K)) a a (ξ, D.tL y) ∂D.PL := by
    rw [h0]; rfl
  have htR : QR.trace = ∑ a, ∫ ς, YQ D.FR.shift (D.α • gm 0 (y : Par4 K)) a a (ς, D.tR y) ∂D.PR := by
    rw [h1]; rfl
  rw [eL1', eL2, ← htL] at sL
  rw [eR1, eR2, ← htR, H.hμ] at sR
  have u1 := Uf_eq_Wf (χ := χL) hJs hQR
  have u2 := Uf_eq_Wf (χ := χR) hJs hQL
  set bL := ∫ ξ, ‖D.FL.g ξ 0‖ ^ 2 ∂D.PL
  set bR := ∫ ς, ‖D.FR.g ς 0‖ ^ 2 ∂D.PR
  have hαi : 0 < D.α⁻¹ := inv_pos.2 hα
  have sR' := mul_le_mul_of_nonneg_left sR hαi.le
  have hcancel : D.α⁻¹ * (-(D.α * τ) * Uf J QL χR - D.α * τ * Wf J χL QR) =
      -(τ * Uf J QR χL) - τ * Wf J χR QL := by
    rw [u1, u2]; field_simp; ring
  rw [hcancel] at sR'
  have hsum : D.FL.μ / 2 * (QL.trace + D.α⁻¹ * QR.trace) ≤ (bL + D.α⁻¹ * bR) / (2 * D.FL.μ) := by
    have e : D.α⁻¹ * (D.FL.μ / 2 * QR.trace - bR / (2 * D.FL.μ)) =
        D.FL.μ / 2 * (D.α⁻¹ * QR.trace) - D.α⁻¹ * bR / (2 * D.FL.μ) := by ring
    rw [e] at sR'
    have e2 : (bL + D.α⁻¹ * bR) / (2 * D.FL.μ) = bL / (2 * D.FL.μ) + D.α⁻¹ * bR / (2 * D.FL.μ) := by
      ring
    rw [e2]; nlinarith
  show QL.trace + D.α⁻¹ * QR.trace ≤ (D.FL.μ ^ 2)⁻¹ * (bL + D.α⁻¹ * bR)
  have := mul_le_mul_of_nonneg_left hsum (by positivity : (0 : ℝ) ≤ 2 * D.FL.μ)
  have e3 : 2 * D.FL.μ * ((bL + D.α⁻¹ * bR) / (2 * D.FL.μ)) = bL + D.α⁻¹ * bR := by field_simp
  rw [e3] at this
  have hm2 : D.FL.μ ^ 2 * (QL.trace + D.α⁻¹ * QR.trace) ≤ bL + D.α⁻¹ * bR := by nlinarith
  calc QL.trace + D.α⁻¹ * QR.trace = (D.FL.μ ^ 2)⁻¹ * (D.FL.μ ^ 2 * (QL.trace + D.α⁻¹ * QR.trace)) := by
        field_simp
    _ ≤ (D.FL.μ ^ 2)⁻¹ * (bL + D.α⁻¹ * bR) :=
        mul_le_mul_of_nonneg_left hm2 (by positivity)


/-- The radius `R₀` of the a-priori ball. -/
noncomputable def R0 (D : FPData ΞL ΞR K) : ℝ :=
  √(Fintype.card (Fin 4 × K × K)) * ((D.FL.μ ^ 2)⁻¹ * D.Bc + D.α * ((D.FL.μ ^ 2)⁻¹ * D.Bc) +
    D.FL.μ⁻¹ + D.α * D.FL.μ⁻¹)

set_option maxHeartbeats 1000000 in
/-- **Every fixed point of the homotopy lies in the ball of radius `R₀`.** -/
theorem norm_le_R0 {τ : ℝ} {x : Par4 K} (hy : τ • x ∈ D.Dset) (hx : D.Φ ⟨τ • x, hy⟩ = x) :
    ‖x‖ ≤ D.R0 := by
  haveI := H.probL; haveI := H.probR
  set y : D.Dset := ⟨τ • x, hy⟩
  have hμ := D.FL.hμ
  have hα := H.hα
  have hxD : x ∈ D.Dset := hx ▸ Φ_mem H y
  have hB := Bc_nonneg (D := D) hα
  have hap := apriori H hy hx
  have tL0 := hxD.1.trace_nonneg
  have tR0 := hxD.2.1.trace_nonneg
  set M := (D.FL.μ ^ 2)⁻¹ * D.Bc
  have hM : 0 ≤ M := by positivity
  have hQL : (gm 0 x).trace ≤ M := by nlinarith [mul_nonneg (inv_nonneg.2 hα.le) tR0]
  have hQR : (gm 1 x).trace ≤ D.α * M := by
    have h := (le_add_of_nonneg_left tL0).trans hap
    have := mul_le_mul_of_nonneg_left h hα.le
    rwa [← mul_assoc, mul_inv_cancel₀ hα.ne', one_mul] at this
  have h2 : gm 2 x = -D.χRo y := by rw [← hx]; simp [Φ]
  have h3 : gm 3 x = -(D.α • D.χLo y) := by rw [← hx]; simp [Φ]
  have hμi : 0 ≤ D.FL.μ⁻¹ := inv_nonneg.2 hμ.le
  refine norm_par_le x fun ⟨i, a, b⟩ => ?_
  have hent : x (i, a, b) = gm i x a b := rfl
  rw [hent]
  fin_cases i
  · have := abs_le_trace hxD.1 a b
    show |gm 0 x a b| ≤ _
    nlinarith [mul_nonneg hα.le hM, mul_nonneg hα.le hμi]
  · have := abs_le_trace hxD.2.1 a b
    show |gm 1 x a b| ≤ _
    nlinarith [mul_nonneg hα.le hM, mul_nonneg hα.le hμi]
  · show |gm 2 x a b| ≤ _
    have e : gm 2 x a b = -∫ ς, Yχ D.FR.shift (D.α • gm 0 (y : Par4 K)) a b (ς, D.tR y) ∂D.PR := by
      rw [h2]; rfl
    have hb : |∫ ς, Yχ D.FR.shift (D.α • gm 0 (y : Par4 K)) a b (ς, D.tR y) ∂D.PR| ≤ D.FL.μ⁻¹ := by
      refine abs_int_le fun ς => ?_
      have := abs_Yχ_le D.FR.shift (D.α • gm 0 (y : Par4 K)) (ς, D.tR y) a b
      rwa [show D.FR.shift.μ = D.FL.μ from H.hμ] at this
    rw [e, abs_neg]
    nlinarith [mul_nonneg hα.le hM, mul_nonneg hα.le hμi]
  · show |gm 3 x a b| ≤ _
    have e : gm 3 x a b = -(D.α * ∫ ξ, Yχ D.FL.shift (gm 1 (y : Par4 K)) a b (ξ, D.tL y) ∂D.PL) := by
      rw [h3]; rfl
    have hb : |∫ ξ, Yχ D.FL.shift (gm 1 (y : Par4 K)) a b (ξ, D.tL y) ∂D.PL| ≤ D.FL.μ⁻¹ :=
      abs_int_le fun ξ => abs_Yχ_le D.FL.shift (gm 1 (y : Par4 K)) (ξ, D.tL y) a b
    rw [e, abs_neg, abs_mul, abs_of_pos hα]
    have := mul_le_mul_of_nonneg_left hb hα.le
    nlinarith [mul_nonneg hα.le hM]

set_option maxHeartbeats 1000000 in
/-- **`prop:fp-exist`: existence of the fixed point.** Under the row form of (A1)–(A3) (`FPHyp`), the map `Φ` of
`def:fp` has a fixed point in `𝒟`, i.e. `Q_L ⪰ 0`, `Q_R ⪰ 0`, `T_L = -χ⁰_R ∈ 𝒫_{J_L}`, `T_R = -αχ⁰_L ∈ 𝒫_{J_R}`;
and it satisfies the a-priori bound. Proof: Brouwer continuation (`Brouwer.fixed_of_homotopy`) along
`τ ↦ Φ(τ · π(x))` with `π` the projection onto `𝒟`; at `τ = 0` the map is constant, and every fixed point lies in
the ball of radius `R₀` (`norm_le_R0`). -/
theorem fp_exist : ∃ x, ∃ hx : x ∈ D.Dset, D.Φ ⟨x, hx⟩ = x ∧
    (gm 0 x).trace + D.α⁻¹ * (gm 1 x).trace ≤ (D.FL.μ ^ 2)⁻¹ * D.Bc := by
  set π := Brouwer.cproj ⟨0, D.zero_mem_Dset⟩ D.isClosed_Dset D.convex_Dset
  have hπ : ∀ x, π x ∈ D.Dset := Brouwer.cproj_mem _ _ _
  have hπc : Continuous π := Brouwer.continuous_cproj _ _ _
  have hmem : ∀ (τ : ℝ) x, max τ 0 • π x ∈ D.Dset := fun τ x => D.smul_mem_Dset (c := max τ 0) (hπ x) (le_max_right τ 0)
  set F : ℝ → Par4 K → Par4 K := fun τ x => D.Φ ⟨max τ 0 • π x, hmem τ x⟩
  have hFc : Continuous fun q : ℝ × Par4 K => F q.1 q.2 :=
    (continuous_Φ H).comp (Continuous.subtype_mk
      ((continuous_fst.max continuous_const).smul (hπc.comp continuous_snd)) _)
  set c := D.Φ ⟨0, D.zero_mem_Dset⟩
  have hF0 : ∀ x, F 0 x = c := fun x => by
    simp only [F, c]; congr 1; ext1; simp
  -- fixed points of the homotopy
  have hfix : ∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ x, F τ x = x →
      ∃ hx : x ∈ D.Dset, ∃ hy : τ • x ∈ D.Dset, D.Φ ⟨τ • x, hy⟩ = x := fun τ hτ x hFx => by
    have hxD : x ∈ D.Dset := hFx ▸ Φ_mem H _
    have hπx : π x = x := Brouwer.cproj_eq _ _ _ hxD
    have hmax : max τ 0 = τ := max_eq_left hτ.1
    refine ⟨hxD, D.smul_mem_Dset hxD hτ.1, ?_⟩
    have e : (⟨τ • x, D.smul_mem_Dset hxD hτ.1⟩ : D.Dset) = ⟨max τ 0 • π x, hmem τ x⟩ := by
      ext1; simp [hmax, hπx]
    rw [e]; exact hFx
  have hR0 : ∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ x, F τ x = x → ‖x‖ ≤ D.R0 := fun τ hτ x hFx => by
    obtain ⟨-, hy, h⟩ := hfix τ hτ x hFx
    exact norm_le_R0 H hy h
  have hc : ‖c‖ < D.R0 + 1 := by
    have := hR0 0 ⟨le_rfl, zero_le_one⟩ c (hF0 c)
    linarith
  obtain ⟨x, -, hx⟩ := Brouwer.fixed_of_homotopy (F := F) (R := D.R0 + 1) hFc.continuousOn
    (fun x _ => hF0 x) hc (fun τ hτ x _ hFx => (hR0 τ hτ x hFx).trans_lt (lt_add_one _))
  obtain ⟨hxD, hy, h⟩ := hfix 1 ⟨zero_le_one, le_rfl⟩ x hx
  have e : (⟨(1 : ℝ) • x, hy⟩ : D.Dset) = ⟨x, hxD⟩ := by ext1; simp
  refine ⟨x, hxD, ?_, ?_⟩
  · rw [← e]; exact h
  · exact apriori H hy h

end FPData

/-! ### The fixed point in the form of `PopFP` -/

namespace RowSide

variable {Ξ : Type*} [TopologicalSpace Ξ]

/-- The row problem with the Onsager matrix `T` added to `S`. -/
noncomputable def withT (F : RowSide Ξ K) (t : Cone F.J) : RowSide Ξ K where
  μ := F.μ
  hμ := F.hμ
  J := F.J
  hJ := F.hJ
  hJJ := F.hJJ
  S := F.S + mclm (t : Matrix K K ℝ)
  g := F.g
  hdiff := F.hdiff
  hcont := F.hcont
  hdcont := F.hdcont
  hpos ξ y w := by
    have h1 := F.hpos ξ y w
    have h2 := t.2 w
    simp only [add_apply, map_add, inner_add_left] at h1 ⊢
    linarith
  f := F.f
  hfcont := F.hfcont

lemma withT_sol (F : RowSide Ξ K) (t : Cone F.J) (ξ : Ξ) (z : EK) :
    (F.withT t).sol ξ z = F.shift.sol (ξ, t) z := by
  refine ((F.withT t).sol_unique ?_).symm
  have h := F.shift.sol_spec (ξ, t) z
  show z + F.g ξ _ + (F.S + mclm (t : Matrix K K ℝ)) _ = 0
  rw [add_apply]
  have : z + (F.g ξ (F.shift.sol (ξ, t) z) + mclm (t : Matrix K K ℝ) (F.shift.sol (ξ, t) z)) +
      F.S (F.shift.sol (ξ, t) z) = 0 := h
  linear_combination (norm := module) this

lemma withT_hess (F : RowSide Ξ K) (t : Cone F.J) (ξ : Ξ) (z : EK) :
    (F.withT t).hess ξ z = F.shift.hess (ξ, t) z := by
  have e : fderiv ℝ (fun y => F.g ξ y + mclm (t : Matrix K K ℝ) y) (F.shift.sol (ξ, t) z) =
      fderiv ℝ (F.g ξ) (F.shift.sol (ξ, t) z) + mclm (t : Matrix K K ℝ) :=
    (((F.hdiff ξ) _).hasFDerivAt.add (mclm _).hasFDerivAt).fderiv
  show fderiv ℝ (F.g ξ) ((F.withT t).sol ξ z) + (F.S + mclm (t : Matrix K K ℝ)) =
    fderiv ℝ (fun y => F.g ξ y + mclm (t : Matrix K K ℝ) y) (F.shift.sol (ξ, t) z) + F.S
  rw [withT_sol, e]; abel

lemma withT_respEnt (F : RowSide Ξ K) (t : Cone F.J) (ξ : Ξ) (z : EK) (a b : K) :
    (F.withT t).respEnt ξ z a b = F.shift.respEnt (ξ, t) z a b := by
  simp only [respEnt, resp, withT_hess]

end RowSide

lemma YQ_withT {Ξ : Type*} [TopologicalSpace Ξ] (F : RowSide Ξ K) (t : Cone F.J) (Sg : Matrix K K ℝ)
    (a b : K) (ξ : Ξ) : YQ (F.withT t) Sg a b ξ = YQ F.shift Sg a b (ξ, t) := by
  simp only [YQ, rE, RowSide.withT_sol]

lemma Yχ_withT {Ξ : Type*} [TopologicalSpace Ξ] (F : RowSide Ξ K) (t : Cone F.J) (Sg : Matrix K K ℝ)
    (a b : K) (ξ : Ξ) : Yχ (F.withT t) Sg a b ξ = Yχ F.shift Sg a b (ξ, t) := by
  simp only [Yχ, rE, RowSide.withT_respEnt]

/-- **`prop:fp-exist`, row form.** There are `Q_L, Q_R ⪰ 0` and Onsager matrices `T_L ∈ 𝒫_{J_L}`, `T_R ∈ 𝒫_{J_R}`
such that, for the row problems `F_L + T_L`, `F_R + T_R` (`RowSide.withT`), with noise `N(0, Q_R)` and `N(0, αQ_L)`,
`Q_L = E Y^Q_L`, `Q_R = E Y^Q_R`, `T_L = -E Y^χ_R`, `T_R = -α E Y^χ_L` (the equations of `PopFP` with
`χ⁰_L = E Y^χ_L`, `χ⁰_R = E Y^χ_R`), and `tr Q_L + α⁻¹ tr Q_R ≤ μ⁻²(E|∇f^L(0)|² + α⁻¹E|∇f^R(0)|²)`. -/
theorem fp_exist_rows {D : FPData ΞL ΞR K} (H : FPHyp D) :
    ∃ (QL QR : Matrix K K ℝ) (tL : Cone D.FL.J) (tR : Cone D.FR.J),
      QL.PosSemidef ∧ QR.PosSemidef ∧
      (∀ a b, ∫ ξ, YQ (D.FL.withT tL) QR a b ξ ∂D.PL = QL a b) ∧
      (∀ a b, ∫ ς, YQ (D.FR.withT tR) (D.α • QL) a b ς ∂D.PR = QR a b) ∧
      (∀ a b, -∫ ς, Yχ (D.FR.withT tR) (D.α • QL) a b ς ∂D.PR = (tL : Matrix K K ℝ) a b) ∧
      (∀ a b, -(D.α * ∫ ξ, Yχ (D.FL.withT tL) QR a b ξ ∂D.PL) = (tR : Matrix K K ℝ) a b) ∧
      QL.trace + D.α⁻¹ * QR.trace ≤ (D.FL.μ ^ 2)⁻¹ * D.Bc := by
  obtain ⟨x, hx, hfp, hb⟩ := FPData.fp_exist H
  set v : D.Dset := ⟨x, hx⟩
  have h0 : D.QLo v = gm 0 x := by rw [← hfp]; simp [FPData.Φ, v]
  have h1 : D.QRo v = gm 1 x := by rw [← hfp]; simp [FPData.Φ, v]
  have h2 : -D.χRo v = gm 2 x := by rw [← hfp]; simp [FPData.Φ, v]
  have h3 : -(D.α • D.χLo v) = gm 3 x := by rw [← hfp]; simp [FPData.Φ, v]
  refine ⟨gm 0 x, gm 1 x, D.tL v, D.tR v, hx.1, hx.2.1, fun a b => ?_, fun a b => ?_, fun a b => ?_,
    fun a b => ?_, hb⟩
  · simp_rw [YQ_withT]; exact congrFun (congrFun h0 a) b
  · simp_rw [YQ_withT]; exact congrFun (congrFun h1 a) b
  · simp_rw [Yχ_withT]; exact congrFun (congrFun h2 a) b
  · simp_rw [Yχ_withT]; exact congrFun (congrFun h3 a) b

/-! ### Symmetric fixed points

When the row Jacobians are symmetric, the fixed point can be taken with symmetric Onsager matrices (and hence
symmetric `χ⁰_L`, `χ⁰_R`), as needed for a symmetric `𝒮₀` in the frozen model. -/

namespace RowSide

variable {Ξ : Type*} [TopologicalSpace Ξ]

/-- Symmetric row Jacobians and symmetric `S`. -/
def HessSym (F : RowSide Ξ K) : Prop :=
  (∀ ξ y v w, ⟪fderiv ℝ (F.g ξ) y v, w⟫ = ⟪v, fderiv ℝ (F.g ξ) y w⟫) ∧ ∀ v w, ⟪F.S v, w⟫ = ⟪v, F.S w⟫

lemma respEnt_eq_inner (F : RowSide Ξ K) (ξ : Ξ) (z : EK) (a b : K) :
    F.respEnt ξ z a b = ⟪F.resp ξ z (EuclideanSpace.single b 1), EuclideanSpace.single a 1⟫ := by
  simp [respEnt, EuclideanSpace.inner_single_right]

lemma respEnt_symm (F : RowSide Ξ K) (ξ : Ξ) (z : EK)
    (h : ∀ v w, ⟪F.hess ξ z v, w⟫ = ⟪v, F.hess ξ z w⟫) (a b : K) :
    F.respEnt ξ z a b = F.respEnt ξ z b a := by
  have key : ∀ v w, ⟪F.resp ξ z v, w⟫ = ⟪v, F.resp ξ z w⟫ := fun v w => by
    conv_lhs => rw [← F.hess_resp ξ z w]
    rw [← h, F.hess_resp, real_inner_comm]
  rw [respEnt_eq_inner, respEnt_eq_inner, key, real_inner_comm]

lemma withT_hessSym (F : RowSide Ξ K) (hF : F.HessSym) (t : Cone F.J) (ht : (t : Matrix K K ℝ)ᵀ = t)
    (ξ : Ξ) (z : EK) (v w : EK) : ⟪(F.withT t).hess ξ z v, w⟫ = ⟪v, (F.withT t).hess ξ z w⟫ := by
  show ⟪(fderiv ℝ (F.g ξ) _ + (F.S + mclm (t : Matrix K K ℝ))) v, w⟫ =
    ⟪v, (fderiv ℝ (F.g ξ) _ + (F.S + mclm (t : Matrix K K ℝ))) w⟫
  simp only [ContinuousLinearMap.add_apply, inner_add_left, inner_add_right]
  rw [hF.1, hF.2, mclm_symm ht]

end RowSide

lemma Yχ_shift_symm {Ξ : Type*} [TopologicalSpace Ξ] (F : RowSide Ξ K) (hF : F.HessSym) (t : Cone F.J)
    (ht : (t : Matrix K K ℝ)ᵀ = t) (Sg : Matrix K K ℝ) (a b : K) (ξ : Ξ) :
    Yχ F.shift Sg a b (ξ, t) = Yχ F.shift Sg b a (ξ, t) := by
  rw [← Yχ_withT, ← Yχ_withT]
  simp only [Yχ, rE]
  congr 1; funext z
  exact RowSide.respEnt_symm _ ξ z (RowSide.withT_hessSym F hF t ht ξ z) a b

/-- The symmetry hypothesis on both sides. -/
structure FPSym (D : FPData ΞL ΞR K) : Prop where
  hL : D.FL.HessSym
  hR : D.FR.HessSym

namespace FPData

variable (D : FPData ΞL ΞR K)

/-- `𝒟` with symmetric Onsager matrices. -/
def DsetS : Set (Par4 K) := D.Dset ∩ {v | (gm 2 v)ᵀ = gm 2 v ∧ (gm 3 v)ᵀ = gm 3 v}

lemma isClosed_DsetS : IsClosed D.DsetS := by
  refine D.isClosed_Dset.inter ?_
  exact (isClosed_eq ((continuous_gm 2).matrix_transpose) (continuous_gm 2)).inter
    (isClosed_eq ((continuous_gm 3).matrix_transpose) (continuous_gm 3))

lemma convex_DsetS : Convex ℝ D.DsetS := by
  refine D.convex_Dset.inter ?_
  rintro v ⟨h2, h3⟩ w ⟨h2', h3'⟩ a b _ _ _
  simp only [Set.mem_setOf_eq, gm_add, gm_smul, Matrix.transpose_add, Matrix.transpose_smul]
  rw [h2, h3, h2', h3']; exact ⟨rfl, rfl⟩

lemma zero_mem_DsetS : (0 : Par4 K) ∈ D.DsetS :=
  ⟨D.zero_mem_Dset, by simp [gm_zero]⟩

lemma smul_mem_DsetS {v : Par4 K} (hv : v ∈ D.DsetS) {c : ℝ} (hc : 0 ≤ c) : c • v ∈ D.DsetS := by
  refine ⟨D.smul_mem_Dset hv.1 hc, ?_⟩
  simp only [Set.mem_setOf_eq, gm_smul, Matrix.transpose_smul]
  rw [hv.2.1, hv.2.2]; exact ⟨rfl, rfl⟩

end FPData

namespace FPData

variable {D : FPData ΞL ΞR K} (H : FPHyp D)
include H

set_option maxHeartbeats 1000000 in
/-- **Existence on an invariant subset.** If `D' ⊆ 𝒟` is closed, convex, contains `0`, is closed under scaling by
`c ≥ 0` and `Φ(D') ⊆ D'`, then `Φ` has a fixed point in `D'`. -/
theorem fp_exist_sub (D' : Set (Par4 K)) (hsub : D' ⊆ D.Dset) (h0 : (0 : Par4 K) ∈ D')
    (hcl : IsClosed D') (hcv : Convex ℝ D') (hsm : ∀ v ∈ D', ∀ c : ℝ, 0 ≤ c → c • v ∈ D')
    (hinv : ∀ v : D.Dset, (v : Par4 K) ∈ D' → D.Φ v ∈ D') :
    ∃ x ∈ D', ∃ hx : x ∈ D.Dset, D.Φ ⟨x, hx⟩ = x ∧
      (gm 0 x).trace + D.α⁻¹ * (gm 1 x).trace ≤ (D.FL.μ ^ 2)⁻¹ * D.Bc := by
  set π := Brouwer.cproj ⟨0, h0⟩ hcl hcv
  have hπ : ∀ x, π x ∈ D' := Brouwer.cproj_mem _ _ _
  have hπc : Continuous π := Brouwer.continuous_cproj _ _ _
  have hmem' : ∀ (τ : ℝ) x, max τ 0 • π x ∈ D' := fun τ x => hsm _ (hπ x) _ (le_max_right τ 0)
  have hmem : ∀ (τ : ℝ) x, max τ 0 • π x ∈ D.Dset := fun τ x => hsub (hmem' τ x)
  set F : ℝ → Par4 K → Par4 K := fun τ x => D.Φ ⟨max τ 0 • π x, hmem τ x⟩
  have hFc : Continuous fun q : ℝ × Par4 K => F q.1 q.2 :=
    (continuous_Φ H).comp (Continuous.subtype_mk
      ((continuous_fst.max continuous_const).smul (hπc.comp continuous_snd)) _)
  set c := D.Φ ⟨0, D.zero_mem_Dset⟩
  have hF0 : ∀ x, F 0 x = c := fun x => by
    simp only [F, c]; congr 1; ext1; simp
  have hfix : ∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ x, F τ x = x →
      x ∈ D' ∧ ∃ hx : x ∈ D.Dset, ∃ hy : τ • x ∈ D.Dset, D.Φ ⟨τ • x, hy⟩ = x := fun τ hτ x hFx => by
    have hxD' : x ∈ D' := hFx ▸ hinv _ (hmem' τ x)
    have hxD : x ∈ D.Dset := hsub hxD'
    have hπx : π x = x := Brouwer.cproj_eq _ _ _ hxD'
    have hmax : max τ 0 = τ := max_eq_left hτ.1
    refine ⟨hxD', hxD, D.smul_mem_Dset hxD hτ.1, ?_⟩
    have e : (⟨τ • x, D.smul_mem_Dset hxD hτ.1⟩ : D.Dset) = ⟨max τ 0 • π x, hmem τ x⟩ := by
      ext1; simp [hmax, hπx]
    rw [e]; exact hFx
  have hR0 : ∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ x, F τ x = x → ‖x‖ ≤ D.R0 := fun τ hτ x hFx => by
    obtain ⟨-, -, hy, h⟩ := hfix τ hτ x hFx
    exact norm_le_R0 H hy h
  have hc : ‖c‖ < D.R0 + 1 := by
    have := hR0 0 ⟨le_rfl, zero_le_one⟩ c (hF0 c)
    linarith
  obtain ⟨x, -, hx⟩ := Brouwer.fixed_of_homotopy (F := F) (R := D.R0 + 1) hFc.continuousOn
    (fun x _ => hF0 x) hc (fun τ hτ x _ hFx => (hR0 τ hτ x hFx).trans_lt (lt_add_one _))
  obtain ⟨hxD', hxD, hy, h⟩ := hfix 1 ⟨zero_le_one, le_rfl⟩ x hx
  have e : (⟨(1 : ℝ) • x, hy⟩ : D.Dset) = ⟨x, hxD⟩ := by ext1; simp
  refine ⟨x, hxD', hxD, ?_, ?_⟩
  · rw [← e]; exact h
  · exact apriori H hy h

/-- `Φ` preserves symmetry of the Onsager matrices under symmetric Jacobians. -/
theorem Φ_memS (HS : FPSym D) (v : D.Dset) (hv : (v : Par4 K) ∈ D.DsetS) : D.Φ v ∈ D.DsetS := by
  refine ⟨Φ_mem H v, ?_⟩
  simp only [Φ, Set.mem_setOf_eq, gm_mk4_2, gm_mk4_3]
  constructor
  · ext a b
    simp only [Matrix.transpose_apply, Matrix.neg_apply, χRo, Matrix.of_apply]
    congr 1
    exact integral_congr_ae (ae_of_all _ fun ς =>
      Yχ_shift_symm D.FR HS.hR (D.tR v) hv.2.2 _ b a ς)
  · ext a b
    simp only [Matrix.transpose_apply, Matrix.neg_apply, Matrix.smul_apply, χLo, Matrix.of_apply,
      smul_eq_mul]
    congr 2
    exact integral_congr_ae (ae_of_all _ fun ξ =>
      Yχ_shift_symm D.FL HS.hL (D.tL v) hv.2.1 _ b a ξ)

/-- **`prop:fp-exist` with symmetric Onsager matrices.** -/
theorem fp_exist_sym (HS : FPSym D) : ∃ x ∈ D.DsetS, ∃ hx : x ∈ D.Dset, D.Φ ⟨x, hx⟩ = x ∧
    (gm 0 x).trace + D.α⁻¹ * (gm 1 x).trace ≤ (D.FL.μ ^ 2)⁻¹ * D.Bc :=
  fp_exist_sub H D.DsetS (fun _ h => h.1) D.zero_mem_DsetS D.isClosed_DsetS D.convex_DsetS
    (fun _ hv _ hc => D.smul_mem_DsetS hv hc) (fun v hv => Φ_memS H HS v hv)

end FPData
