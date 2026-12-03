/-
Correlated Gaussian integration by parts, `E[ψ_a F(ψ)] = Σ_b 𝒢_ab E[∂_b F(ψ)]` for `ψ = A g` with
`𝒢 = A Aᵀ`. This is the form used in `prop:V`, `prop:O1` and `prop:O2`: `ψ ∼ N(0, 𝒢(Q))`, and
`X_ij = p^{-1/2} g_ij`.
Also the variance form of the Poincaré inequality.
-/
import FrozenCGMT.Gaussian.Poincare

open MeasureTheory ProbabilityTheory Real Matrix

namespace FrozenCGMT.Gauss

variable {n m : ℕ}

/-- The matrix `A` as a continuous linear map. -/
noncomputable abbrev Lmat (A : Matrix (Fin m) (Fin (n + 1)) ℝ) : (Fin (n + 1) → ℝ) →L[ℝ] (Fin m → ℝ) :=
  LinearMap.toContinuousLinearMap (Matrix.toLin' A)

lemma Lmat_apply (A : Matrix (Fin m) (Fin (n + 1)) ℝ) (x : Fin (n + 1) → ℝ) : Lmat A x = A *ᵥ x := rfl

lemma pd_comp_mat (A : Matrix (Fin m) (Fin (n + 1)) ℝ) {F : (Fin m → ℝ) → ℝ}
    (hF : Differentiable ℝ F) (c : Fin (n + 1)) (x : Fin (n + 1) → ℝ) :
    pd (fun g => F (A *ᵥ g)) c x = ∑ b, A b c * pd F b (A *ᵥ x) := by
  have h : HasFDerivAt (fun g => F (Lmat A g)) ((fderiv ℝ F (Lmat A x)).comp (Lmat A)) x :=
    (hF _).hasFDerivAt.comp x (Lmat A).hasFDerivAt
  simp only [Lmat_apply] at h
  rw [pd, h.fderiv, ContinuousLinearMap.comp_apply, fderiv_apply_eq_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Lmat_apply, mulVec_single_one]; rfl

lemma PolyGrowth.comp_mat {F : (Fin m → ℝ) → ℝ} (hF : PolyGrowth F)
    (A : Matrix (Fin m) (Fin (n + 1)) ℝ) : PolyGrowth (fun g => F (A *ᵥ g)) :=
  hF.comp (K := ‖Lmat A‖) fun x => by
    rw [← Lmat_apply]
    exact ((Lmat A).le_opNorm x).trans (by nlinarith [norm_nonneg (Lmat A), norm_nonneg x])

/-- **Correlated Gaussian integration by parts**: for `g` standard Gaussian, `ψ = A g`,
`E[ψ_a F(ψ)] = Σ_b (A Aᵀ)_ab E[∂_b F(ψ)]`. -/
theorem gaussian_ibp_corr (A : Matrix (Fin m) (Fin (n + 1)) ℝ) {F : (Fin m → ℝ) → ℝ}
    (hF : ContDiff ℝ 1 F) (hg : PolyGrowth F) (hg' : ∀ b, PolyGrowth (pd F b)) (a : Fin m) :
    ∫ g, (A *ᵥ g) a * F (A *ᵥ g) ∂(gaussPi (n + 1)) =
      ∑ b, (A * Aᵀ) a b * ∫ g, pd F b (A *ᵥ g) ∂(gaussPi (n + 1)) := by
  have hd : Differentiable ℝ F := hF.differentiable (by norm_num)
  have hpc : ∀ b, Continuous (pd F b) := fun b =>
    (hF.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hcA : Continuous (fun g : Fin (n + 1) → ℝ => A *ᵥ g) := (Lmat A).continuous
  have hFA : ContDiff ℝ 1 (fun g => F (A *ᵥ g)) := hF.comp (Lmat A).contDiff
  have ipd : ∀ b, Integrable (fun g => pd F b (A *ᵥ g)) (gaussPi (n + 1)) := fun b =>
    ((hg' b).comp_mat A).integrable ((hpc b).comp hcA).aestronglyMeasurable
  -- coordinate-wise IBP
  have hc : ∀ c, ∫ g, g c * F (A *ᵥ g) ∂(gaussPi (n + 1)) =
      ∑ b, A b c * ∫ g, pd F b (A *ᵥ g) ∂(gaussPi (n + 1)) := by
    intro c
    have hpdc : pd (fun g => F (A *ᵥ g)) c = fun x => ∑ b, A b c * pd F b (A *ᵥ x) :=
      funext (pd_comp_mat A hd c)
    rw [gaussian_ibp c hFA (hg.comp_mat A)
      (by rw [hpdc]; exact PolyGrowth.sum _ fun b => ((hg' b).comp_mat A).const_mul _), hpdc,
      integral_finsetSum _ fun b _ => (ipd b).const_mul _]
    simp only [integral_const_mul]
  have ic : ∀ c, Integrable (fun g : Fin (n + 1) → ℝ => g c * F (A *ᵥ g)) (gaussPi (n + 1)) :=
    fun c => ((hg.comp_mat A).mul_coord c).integrable
      ((continuous_apply c).mul (hd.continuous.comp hcA)).aestronglyMeasurable
  calc ∫ g, (A *ᵥ g) a * F (A *ᵥ g) ∂(gaussPi (n + 1))
      = ∫ g, ∑ c, A a c * (g c * F (A *ᵥ g)) ∂(gaussPi (n + 1)) := by
        congr 1; funext g; simp only [mulVec, dotProduct, Finset.sum_mul]
        exact Finset.sum_congr rfl fun c _ => by ring
    _ = ∑ c, A a c * ∑ b, A b c * ∫ g, pd F b (A *ᵥ g) ∂(gaussPi (n + 1)) := by
        rw [integral_finsetSum _ fun c _ => (ic c).const_mul _]
        simp only [integral_const_mul, hc]
    _ = _ := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Matrix.mul_apply, Finset.sum_mul]
        exact Finset.sum_congr rfl fun c _ => by rw [transpose_apply]; ring

/-- **Gaussian Poincaré, variance form** (`lem:var`): `Var F ≤ E‖∇F‖²`. -/
theorem variance_le_gradSq {F : (Fin (n + 1) → ℝ) → ℝ} (hF : ContDiff ℝ 2 F) (h0 : PolyGrowth F)
    (h1 : ∀ a, PolyGrowth (pd F a)) (h2 : ∀ a b, PolyGrowth (pd (pd F a) b)) :
    variance F (gaussPi (n + 1)) ≤ ∑ a, ∫ x, pd F a x ^ 2 ∂(gaussPi (n + 1)) := by
  have hm : MemLp F 2 (gaussPi (n + 1)) := by
    refine (memLp_two_iff_integrable_sq_norm hF.continuous.aestronglyMeasurable).2 ?_
    exact (by simpa [Real.norm_eq_abs, sq_abs] using h0.pow 2 : PolyGrowth fun x => ‖F x‖ ^ 2)
      |>.integrable (by have := hF.continuous; fun_prop)
  rw [variance_eq_sub hm]
  simpa [Pi.pow_apply] using gaussian_poincare hF h0 h1 h2

end FrozenCGMT.Gauss
