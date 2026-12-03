/-
**Families of frozen-path models.** A family `w ↦ m w` of models that share `μ, J, M, n, 𝒮₀` and whose `∇f` and `∇²f`
are jointly continuous in `(w, x)`. Then the saddle point `x_w(θ)` and the inverse Hessian `H_w(θ)⁻¹` are jointly
continuous in `(w, θ)`. This gives the joint measurability of the events of `thm:main` in the row inputs and the
Gaussian variables.
-/
import FrozenCGMT.Frozen.O2

open RealInnerProductSpace FrozenCGMT.Gauss MeasureTheory Finset

set_option linter.unusedSectionVars false

namespace FrozenCGMT.Frozen

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {N : ℕ}
variable {W : Type*} [TopologicalSpace W]

/-- The models `m w` share all linear data with `m₀`. -/
structure SameLin (mf : W → Model E N) (m₀ : Model E N) : Prop where
  hμ : ∀ w, (mf w).μ = m₀.μ
  hJ : ∀ w, (mf w).J = m₀.J
  hM : ∀ w, (mf w).M = m₀.M
  hnv : ∀ w, (mf w).nv = m₀.nv
  hS0 : ∀ w, (mf w).S0 = m₀.S0

namespace SameLin

variable {mf : W → Model E N} {m₀ : Model E N} (hs : SameLin mf m₀)
include hs

lemma gradΩ_eq (w : W) (θ : Par N) (x : E) : (mf w).gradΩ θ x =
    (∑ c, (θ.1 * θ.2.2 c) • m₀.M c x) + (∑ c, (θ.2.1 * θ.2.2 c) • m₀.nv c) + (mf w).gf x +
      θ.2.1 ^ 2 • m₀.S0 x := by
  simp only [Data.gradΩ, hs.hM w, hs.hnv w, hs.hS0 w]

lemma Hop_eq (w : W) (θ : Par N) (x : E) : (mf w).Hop θ x =
    (∑ c, (θ.1 * θ.2.2 c) • m₀.M c) + fderiv ℝ (mf w).gf x + θ.2.1 ^ 2 • m₀.S0 := by
  simp only [Data.Hop, hs.hM w, hs.hS0 w]

lemma continuous_gradΩ (hc : Continuous fun p : W × E => (mf p.1).gf p.2) :
    Continuous fun q : (W × Par N) × E => (mf q.1.1).gradΩ q.1.2 q.2 := by
  simp only [hs.gradΩ_eq]
  have h1 : Continuous fun q : (W × Par N) × E => (mf q.1.1).gf q.2 :=
    hc.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)
  fun_prop

/-- **The saddle point is jointly continuous in `(w, θ)`.** -/
theorem continuous_X (hc : Continuous fun p : W × E => (mf p.1).gf p.2) :
    Continuous fun p : W × Par N => (mf p.1).X p.2 := by
  rw [continuous_iff_continuousAt]
  intro p₀
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have hμ := m₀.hμ
  have hmono : ∀ p : W × Par N, StronglyMonotone m₀.μ (fun x => (mf p.1).J ((mf p.1).gradΩ p.2 x)) :=
    fun p => by
      rw [← hs.hμ p.1]
      exact strongMono_of_deriv (fun x => (mf p.1).J.hasFDerivAt.comp x
        ((mf p.1).hasFDerivAt_gradΩ p.2 x)) (fun x w => by simpa using (mf p.1).Hop_pos p.2 x w)
  have hb : ∀ p : W × Par N, ‖(mf p.1).X p.2 - (mf p₀.1).X p₀.2‖ ≤
      ‖m₀.J ((mf p.1).gradΩ p.2 ((mf p₀.1).X p₀.2))‖ / m₀.μ := fun p => by
    have h := strongMono_dist_le hμ (hmono p) (x := (mf p.1).X p.2)
      (by simp [((mf p.1).X_spec p.2).1]) ((mf p₀.1).X p₀.2)
    rwa [hs.hJ p.1] at h
  have hcont : Continuous fun p : W × Par N =>
      ‖m₀.J ((mf p.1).gradΩ p.2 ((mf p₀.1).X p₀.2))‖ / m₀.μ := by
    have := (hs.continuous_gradΩ hc).comp (continuous_id.prodMk continuous_const :
      Continuous fun p : W × Par N => (p, (mf p₀.1).X p₀.2))
    exact ((m₀.J.continuous.comp this).norm).div_const _
  have hlim := hcont.tendsto p₀
  simp only [((mf p₀.1).X_spec p₀.2).1, map_zero, norm_zero, zero_div] at hlim
  exact squeeze_zero (fun p => norm_nonneg _) hb hlim

lemma continuous_HX (hc : Continuous fun p : W × E => (mf p.1).gf p.2)
    (hdc : Continuous fun p : W × E => fderiv ℝ (mf p.1).gf p.2) :
    Continuous fun p : W × Par N => (mf p.1).HX p.2 := by
  simp only [Core.HX, hs.Hop_eq]
  have hX := hs.continuous_X hc
  have h1 : Continuous fun p : W × Par N => fderiv ℝ (mf p.1).gf ((mf p.1).X p.2) :=
    hdc.comp (continuous_fst.prodMk hX)
  fun_prop

set_option synthInstance.maxHeartbeats 400000 in
/-- **The inverse Hessian is jointly continuous in `(w, θ)`.** -/
theorem continuous_HiX (hc : Continuous fun p : W × E => (mf p.1).gf p.2)
    (hdc : Continuous fun p : W × E => fderiv ℝ (mf p.1).gf p.2) :
    Continuous fun p : W × Par N => (mf p.1).HiX p.2 := by
  rw [continuous_iff_continuousAt]
  intro p
  obtain ⟨e, he⟩ := (mf p.1).Hop_invertible p.2 ((mf p.1).X p.2)
  have h := NormedRing.inverse_continuousAt (ContinuousLinearEquiv.toUnit e)
  rw [ContinuousLinearMap.ringInverse_eq_inverse] at h
  have he' : ((ContinuousLinearEquiv.toUnit e : (E →L[ℝ] E)ˣ) : E →L[ℝ] E) = (mf p.1).HX p.2 := he
  rw [he'] at h
  exact h.comp (f := fun p : W × Par N => (mf p.1).HX p.2) (hs.continuous_HX hc hdc).continuousAt

end SameLin

end FrozenCGMT.Frozen
