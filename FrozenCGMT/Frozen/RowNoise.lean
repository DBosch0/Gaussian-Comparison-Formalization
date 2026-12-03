/-
**The law of a row's noise.** For vectors `u_c ∈ ℝ^k`, the image of the standard Gaussian `g ∈ ℝ^D` under
`g ↦ Σ_c g_c u_c` is the centred Gaussian `N(0, Σ_c u_c u_cᵀ)` (`map_noise`), by comparing characteristic
functions. In the frozen model the noise of row `r` at `s = 0` is `Σ_c g_c rowL_r(n_c)`, so its law depends only on
the covariance block `Q_R` (or `αQ_L`), not on the row.
-/
import FrozenCGMT.Frozen.RowMain

open Matrix Finset RealInnerProductSpace FrozenCGMT.Gauss MeasureTheory WithLp ProbabilityTheory Complex

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace FrozenCGMT.Bridge

variable {K : Type*} [Fintype K] [DecidableEq K]

local notation "EK" => EuclideanSpace ℝ K

/-- `g ↦ Σ_c g_c u_c`. -/
noncomputable def noiseMap {D : ℕ} (u : Fin D → EK) (g : Fin D → ℝ) : EK := ∑ c, g c • u c

/-- `Σ_c u_c u_cᵀ`. -/
noncomputable def noiseCov {D : ℕ} (u : Fin D → EK) : Matrix K K ℝ :=
  ∑ c, vecMulVec (ofLp (u c)) (ofLp (u c))

lemma continuous_noiseMap {D : ℕ} (u : Fin D → EK) : Continuous (noiseMap u) := by
  unfold noiseMap; fun_prop

lemma noiseCov_posSemidef {D : ℕ} (u : Fin D → EK) : (noiseCov u).PosSemidef :=
  posSemidef_sum _ fun c _ => by simpa using posSemidef_vecMulVec_self_star (ofLp (u c))

lemma quad_noiseCov {D : ℕ} (u : Fin D → EK) (t : EK) :
    ofLp t ⬝ᵥ noiseCov u *ᵥ ofLp t = ∑ c, ⟪u c, t⟫ ^ 2 := by
  simp only [noiseCov, sum_mulVec, dotProduct_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [vecMulVec_mulVec, dotProduct_smul, op_smul_eq_mul]
  have e1 : ofLp (u c) ⬝ᵥ ofLp t = ⟪u c, t⟫ := by
    simp [PiLp.inner_apply, dotProduct, mul_comm]
  have e2 : ofLp t ⬝ᵥ ofLp (u c) = ⟪u c, t⟫ := by
    simp [PiLp.inner_apply, dotProduct]
  rw [e1, e2, sq]

/-- **The row noise is Gaussian with covariance `Σ_c u_c u_cᵀ`.** -/
theorem map_noise {D : ℕ} (u : Fin D → EK) :
    (gaussPi D).map (noiseMap u) = multivariateGaussian 0 (noiseCov u) := by
  apply Measure.ext_of_charFun
  ext t
  rw [charFun_multivariateGaussian (noiseCov_posSemidef u), charFun_apply,
    integral_map (continuous_noiseMap u).measurable.aemeasurable
      (by fun_prop : Continuous fun x : EK => exp (⟪x, t⟫ * I)).aestronglyMeasurable]
  simp_rw [noiseMap, sum_inner, ofReal_sum, Finset.sum_mul, exp_sum]
  rw [integral_fintype_prod_eq_prod (f := fun c x => exp (⟪x • u c, t⟫ * I))]
  simp_rw [real_inner_smul_left, mul_comm _ (⟪_, _⟫), ofReal_mul, ← charFun_apply_real,
    charFun_gaussianReal]
  rw [quad_noiseCov, ← exp_sum]
  congr 1
  simp only [ofReal_zero, mul_zero, zero_mul, NNReal.coe_one, ofReal_one, one_mul, zero_sub,
    inner_zero_right, ofReal_sum, ofReal_pow, Finset.sum_neg_distrib, Finset.sum_div, real_inner_comm]

/-- Expectations of functions of the row noise: `E F(Σ_c g_c u_c) = ∫ F dN(0, Σ_c u_c u_cᵀ)`. -/
lemma integral_noise {D : ℕ} (u : Fin D → EK) {F : EK → ℝ}
    (hF : AEStronglyMeasurable F (multivariateGaussian 0 (noiseCov u))) :
    ∫ g, F (noiseMap u g) ∂(gaussPi D) = ∫ z, F z ∂(multivariateGaussian 0 (noiseCov u)) := by
  rw [← map_noise u] at hF ⊢
  exact (integral_map (continuous_noiseMap u).measurable.aemeasurable hF).symm

end FrozenCGMT.Bridge
