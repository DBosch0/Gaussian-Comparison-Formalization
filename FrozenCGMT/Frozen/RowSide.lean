/-
**Row problems as functions of the row input.** A `RowSide Ξ K` is one side (`L` or `R`) of (A1): a family of row
gradients `g(ξ, ·) = ∇_ℓ f(·; ξ)` indexed by the row input `ξ ∈ Ξ`, the min/max sign `J` and the Onsager block `S`.
For noise `z ∈ ℝ^k` the row problem `z + g(ξ, y) + S y = 0` has a unique solution `sol ξ z` (`sol_spec`,
`sol_unique`), with `‖sol ξ z‖ ≤ (‖z‖ + ‖g(ξ,0)‖)/μ`. The solution and the response `resp ξ z = (∇g + S)⁻¹` are
continuous in `(ξ, z)`, so the row expectations `ξ ↦ ∫ F(sol ξ z) dN(0, Σ)(z)` are measurable.
-/
import FrozenCGMT.Frozen.RowNoise

open Matrix Finset RealInnerProductSpace FrozenCGMT.Gauss MeasureTheory WithLp ProbabilityTheory

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace FrozenCGMT.Bridge

variable {K : Type*} [Fintype K] [DecidableEq K]

local notation "EK" => EuclideanSpace ℝ K

/-- One side of (A1), as a family over the row input `ξ`. -/
structure RowSide (Ξ : Type*) [TopologicalSpace Ξ] (K : Type*) [Fintype K] [DecidableEq K] where
  μ : ℝ
  hμ : 0 < μ
  J : EuclideanSpace ℝ K →L[ℝ] EuclideanSpace ℝ K
  hJ : ∀ v, ‖J v‖ ≤ ‖v‖
  hJJ : ∀ v, J (J v) = v
  S : EuclideanSpace ℝ K →L[ℝ] EuclideanSpace ℝ K
  g : Ξ → EuclideanSpace ℝ K → EuclideanSpace ℝ K
  hdiff : ∀ ξ, Differentiable ℝ (g ξ)
  hcont : Continuous (fun p : Ξ × EuclideanSpace ℝ K => g p.1 p.2)
  hdcont : Continuous (fun p : Ξ × EuclideanSpace ℝ K => fderiv ℝ (g p.1) p.2)
  hpos : ∀ ξ y w, μ * ‖w‖ ^ 2 ≤ ⟪J (fderiv ℝ (g ξ) y w + S w), w⟫
  /-- The row objective `f(·; ξ)` (only its continuity is used here). -/
  f : Ξ → EuclideanSpace ℝ K → ℝ
  hfcont : Continuous (fun p : Ξ × EuclideanSpace ℝ K => f p.1 p.2)

namespace RowSide

variable {Ξ : Type*} [TopologicalSpace Ξ] (F : RowSide Ξ K)

/-- The row map `y ↦ J(z + g(ξ, y) + S y)`. -/
noncomputable def Fm (ξ : Ξ) (z y : EK) : EK := F.J (z + F.g ξ y + F.S y)

lemma hasFDerivAt_Fm (ξ : Ξ) (z y : EK) :
    HasFDerivAt (F.Fm ξ z) (F.J ∘L (fderiv ℝ (F.g ξ) y + F.S)) y := by
  have h := ((hasFDerivAt_const z y).add ((F.hdiff ξ y).hasFDerivAt)).add F.S.hasFDerivAt
  have h2 := F.J.hasFDerivAt.comp y h
  show HasFDerivAt (fun y => F.J (z + F.g ξ y + F.S y)) _ y
  exact h2.congr_fderiv (by ext w; simp)

lemma pos_Fm (ξ : Ξ) (y w : EK) : F.μ * ‖w‖ ^ 2 ≤ ⟪(F.J ∘L (fderiv ℝ (F.g ξ) y + F.S)) w, w⟫ := by
  simpa using F.hpos ξ y w

lemma strongMono_Fm (ξ : Ξ) (z : EK) : StronglyMonotone F.μ (F.Fm ξ z) :=
  strongMono_of_deriv (F.hasFDerivAt_Fm ξ z) (F.pos_Fm ξ)

/-- The solution of the row problem with input `ξ` and noise `z`. -/
noncomputable def sol (ξ : Ξ) (z : EK) : EK :=
  Classical.choose (existsUnique_zero_of_deriv F.hμ (F.hasFDerivAt_Fm ξ z) (F.pos_Fm ξ)).exists

lemma Fm_sol (ξ : Ξ) (z : EK) : F.Fm ξ z (F.sol ξ z) = 0 :=
  (Classical.choose_spec (existsUnique_zero_of_deriv F.hμ (F.hasFDerivAt_Fm ξ z) (F.pos_Fm ξ)).exists).1

lemma sol_spec (ξ : Ξ) (z : EK) : z + F.g ξ (F.sol ξ z) + F.S (F.sol ξ z) = 0 := by
  have h := congrArg F.J (F.Fm_sol ξ z)
  rwa [Fm, F.hJJ, map_zero] at h

lemma sol_unique {ξ : Ξ} {z y : EK} (h : z + F.g ξ y + F.S y = 0) : y = F.sol ξ z :=
  strongMono_zero_unique F.hμ (F.strongMono_Fm ξ z) (by simp [Fm, h]) (F.Fm_sol ξ z)

lemma norm_sol_le (ξ : Ξ) (z : EK) : ‖F.sol ξ z‖ ≤ (‖z‖ + ‖F.g ξ 0‖) / F.μ := by
  refine (strongMono_zero_norm_le F.hμ (F.strongMono_Fm ξ z) (F.Fm_sol ξ z)).trans ?_
  refine div_le_div_of_nonneg_right ?_ F.hμ.le
  refine (F.hJ _).trans ?_
  simpa using norm_add_le z (F.g ξ 0)

lemma continuous_sol : Continuous (fun p : Ξ × EK => F.sol p.1 p.2) := by
  rw [continuous_iff_continuousAt]
  intro p₀
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have hb : ∀ p : Ξ × EK, ‖F.sol p.1 p.2 - F.sol p₀.1 p₀.2‖ ≤ ‖F.Fm p.1 p.2 (F.sol p₀.1 p₀.2)‖ / F.μ :=
    fun p => strongMono_dist_le F.hμ (F.strongMono_Fm p.1 p.2) (F.Fm_sol p.1 p.2) _
  have hc : Continuous (fun p : Ξ × EK => ‖F.Fm p.1 p.2 (F.sol p₀.1 p₀.2)‖ / F.μ) := by
    unfold Fm
    have h1 : Continuous (fun p : Ξ × EK => F.g p.1 (F.sol p₀.1 p₀.2)) :=
      F.hcont.comp (continuous_fst.prodMk continuous_const)
    fun_prop
  have hlim := hc.tendsto p₀
  simp only [F.Fm_sol, norm_zero, zero_div] at hlim
  exact squeeze_zero (fun p => norm_nonneg _) hb hlim

/-- The Hessian of the row problem at the solution. -/
noncomputable def hess (ξ : Ξ) (z : EK) : EK →L[ℝ] EK := fderiv ℝ (F.g ξ) (F.sol ξ z) + F.S

lemma hess_norm_ge (ξ : Ξ) (z w : EK) : F.μ * ‖w‖ ≤ ‖F.hess ξ z w‖ := by
  have h := F.hpos ξ (F.sol ξ z) w
  have h2 : ⟪F.J (F.hess ξ z w), w⟫ ≤ ‖F.hess ξ z w‖ * ‖w‖ :=
    (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (F.hJ _) (norm_nonneg _))
  have e : F.hess ξ z w = fderiv ℝ (F.g ξ) (F.sol ξ z) w + F.S w := rfl
  rw [← e] at h
  rcases (norm_nonneg w).lt_or_eq with hw | hw
  · nlinarith
  · rw [← hw]; simp

lemma hess_invertible (ξ : Ξ) (z : EK) : (F.hess ξ z).IsInvertible :=
  isInvertible_of_injective fun v w h => by
    have := F.hess_norm_ge ξ z (v - w)
    rw [map_sub, h, sub_self, norm_zero] at this
    have := F.hμ
    exact sub_eq_zero.1 (norm_eq_zero.1 (le_antisymm (by nlinarith [norm_nonneg (v - w)])
      (norm_nonneg _)))

/-- The response `(∇g + S)⁻¹` at the solution. -/
noncomputable def resp (ξ : Ξ) (z : EK) : EK →L[ℝ] EK := (F.hess ξ z).inverse

lemma hess_resp (ξ : Ξ) (z v : EK) : F.hess ξ z (F.resp ξ z v) = v := by
  obtain ⟨e, he⟩ := F.hess_invertible ξ z
  simp [resp, ← he]

lemma norm_resp_le (ξ : Ξ) (z v : EK) : ‖F.resp ξ z v‖ ≤ ‖v‖ / F.μ := by
  rw [le_div_iff₀ F.hμ, mul_comm]
  have := F.hess_norm_ge ξ z (F.resp ξ z v)
  rwa [F.hess_resp] at this

lemma continuous_hess : Continuous (fun p : Ξ × EK => F.hess p.1 p.2) := by
  unfold hess
  exact (F.hdcont.comp (continuous_fst.prodMk F.continuous_sol)).add continuous_const

set_option synthInstance.maxHeartbeats 400000 in
lemma continuous_resp : Continuous (fun p : Ξ × EK => F.resp p.1 p.2) := by
  rw [continuous_iff_continuousAt]
  intro p
  obtain ⟨e, he⟩ := F.hess_invertible p.1 p.2
  have h := NormedRing.inverse_continuousAt (ContinuousLinearEquiv.toUnit e)
  rw [ContinuousLinearMap.ringInverse_eq_inverse] at h
  have he' : ((ContinuousLinearEquiv.toUnit e : (EK →L[ℝ] EK)ˣ) : EK →L[ℝ] EK) = F.hess p.1 p.2 := he
  rw [he'] at h
  exact h.comp (f := fun p : Ξ × EK => F.hess p.1 p.2) F.continuous_hess.continuousAt

/-- An entry of the response. -/
noncomputable def respEnt (ξ : Ξ) (z : EK) (a b : K) : ℝ :=
  F.resp ξ z (EuclideanSpace.single b 1) a

lemma continuous_respEnt (a b : K) : Continuous (fun p : Ξ × EK => F.respEnt p.1 p.2 a b) := by
  unfold respEnt
  simp_rw [apply_eq_inner]
  exact continuous_const.inner (F.continuous_resp.clm_apply continuous_const)

lemma abs_respEnt_le (ξ : Ξ) (z : EK) (a b : K) : |F.respEnt ξ z a b| ≤ F.μ⁻¹ := by
  unfold respEnt
  rw [apply_eq_inner]
  refine (abs_real_inner_le_norm _ _).trans ?_
  have h := F.norm_resp_le ξ z (EuclideanSpace.single b 1)
  simp only [EuclideanSpace.single, PiLp.norm_single, norm_one] at h ⊢
  rw [one_mul]; simpa [div_eq_inv_mul] using h

/-- The value of the row problem at its solution, `ω(ξ, z) = ⟨z, y⟩ + f(y; ξ) + ⟨S y, y⟩/2`. -/
noncomputable def omega (ξ : Ξ) (z : EK) : ℝ :=
  ⟪z, F.sol ξ z⟫ + F.f ξ (F.sol ξ z) + ⟪F.S (F.sol ξ z), F.sol ξ z⟫ / 2

lemma continuous_omega : Continuous (fun p : Ξ × EK => F.omega p.1 p.2) := by
  unfold omega
  have h1 := F.continuous_sol
  have h2 : Continuous (fun p : Ξ × EK => F.f p.1 (F.sol p.1 p.2)) :=
    F.hfcont.comp (continuous_fst.prodMk h1)
  fun_prop

/-! ### Row expectations -/

variable [MeasurableSpace Ξ] [OpensMeasurableSpace Ξ] [SecondCountableTopology Ξ]

/-- The row expectation `ξ ↦ ∫ Φ(ξ, z) dN(0, Σ)(z)`. -/
noncomputable def rowE (Sg : Matrix K K ℝ) (Φ : Ξ → EK → ℝ) (ξ : Ξ) : ℝ :=
  ∫ z, Φ ξ z ∂(multivariateGaussian 0 Sg)

lemma stronglyMeasurable_rowE (Sg : Matrix K K ℝ) {Φ : Ξ → EK → ℝ}
    (hΦ : Continuous (fun p : Ξ × EK => Φ p.1 p.2)) :
    StronglyMeasurable (rowE Sg Φ) :=
  StronglyMeasurable.integral_prod_right' (f := fun p : Ξ × EK => Φ p.1 p.2) hΦ.stronglyMeasurable

end RowSide

end FrozenCGMT.Bridge
