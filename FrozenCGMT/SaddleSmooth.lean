/-
**`lem:deriv` and the smoothness part of `thm:blockdef` / `lem:regs`**: smooth dependence of the saddle
point on the parameters.

Let `G : P × E → E` be `Cⁿ` (`n ≥ 1`; in the paper `G(θ, x) = ∇Ω_θ(x)` with
`θ = (s, X, ψ)` and `n = 3`), and suppose the partial derivative in `x` is uniformly block-definite:
`⟨∂ₓG(θ,z) w, w⟩ ≥ μ‖w‖²`. Then for each `θ` there is a unique zero `x θ`. The map `θ ↦ x θ` is
continuous, indeed `Cⁿ`, and `Dx(θ) = -(∂ₓG)⁻¹ ∂_θ G`. With `θ = s`, `X_ij` and `ψ` this is `lem:deriv`.
-/
import FrozenCGMT.Existence

open RealInnerProductSpace

namespace FrozenCGMT

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- An injective endomorphism of a finite-dimensional space is invertible. -/
lemma isInvertible_of_injective {f : E →L[ℝ] E} (hf : Function.Injective f) : f.IsInvertible := by
  have hb : Function.Bijective f.toLinearMap :=
    ⟨hf, LinearMap.injective_iff_surjective.1 hf⟩
  exact ⟨(LinearEquiv.ofBijective f.toLinearMap hb).toContinuousLinearEquiv, by ext; rfl⟩

/-- The partial derivative `∂ₓG(θ, z)`. -/
noncomputable def pdx (G : P × E → E) (θ : P) (z : E) : E →L[ℝ] E :=
  fderiv ℝ G (θ, z) ∘L ContinuousLinearMap.inr ℝ P E

/-- The partial derivative `∂_θG(θ, z)`. -/
noncomputable def pdθ (G : P × E → E) (θ : P) (z : E) : P →L[ℝ] E :=
  fderiv ℝ G (θ, z) ∘L ContinuousLinearMap.inl ℝ P E

variable {μ : ℝ} {G : P × E → E} {n : WithTop ℕ∞}

lemma hasFDerivAt_slice (hG : Differentiable ℝ G) (θ : P) (z : E) :
    HasFDerivAt (fun z => G (θ, z)) (pdx G θ z) z :=
  (hG _).hasFDerivAt.comp z (hasFDerivAt_prodMk_right θ z)

lemma strongMono_slice (hG : Differentiable ℝ G)
    (hpos : ∀ θ z w, μ * ‖w‖ ^ 2 ≤ ⟪pdx G θ z w, w⟫) (θ : P) :
    StronglyMonotone μ (fun z => G (θ, z)) :=
  strongMono_of_deriv (hasFDerivAt_slice hG θ) (hpos θ)

/-- **Existence and uniqueness of the saddle point for every parameter.** -/
theorem saddle_existsUnique (hμ : 0 < μ) (hG : Differentiable ℝ G)
    (hpos : ∀ θ z w, μ * ‖w‖ ^ 2 ≤ ⟪pdx G θ z w, w⟫) (θ : P) :
    ∃! x, G (θ, x) = 0 ∧ ‖x‖ ≤ ‖G (θ, 0)‖ / μ :=
  existsUnique_zero_of_deriv hμ (hasFDerivAt_slice hG θ) (hpos θ)

/-- Continuity of the saddle point (the first step of `lem:regs`):
`‖x θ - x θ'‖ ≤ ‖G(θ, x θ')‖ / μ`. -/
theorem saddle_continuous (hμ : 0 < μ) (hG : Differentiable ℝ G)
    (hpos : ∀ θ z w, μ * ‖w‖ ^ 2 ≤ ⟪pdx G θ z w, w⟫) {x : P → E} (hx : ∀ θ, G (θ, x θ) = 0) :
    Continuous x := by
  rw [continuous_iff_continuousAt]
  intro θ₀
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have hb : ∀ θ, ‖x θ - x θ₀‖ ≤ ‖G (θ, x θ₀)‖ / μ := fun θ =>
    strongMono_dist_le hμ (strongMono_slice hG hpos θ) (hx θ) (x θ₀)
  have hlim : Filter.Tendsto (fun θ => ‖G (θ, x θ₀)‖ / μ) (nhds θ₀) (nhds 0) := by
    have : Continuous (fun θ => ‖G (θ, x θ₀)‖ / μ) := by
      have := hG.continuous; fun_prop
    simpa [hx θ₀] using this.tendsto θ₀
  exact squeeze_zero (fun θ => norm_nonneg _) hb hlim

/-- **`lem:deriv`**: the saddle point is `Cⁿ` in the parameters, with
`Dx(θ) = -(∂ₓG)⁻¹ ∘ ∂_θG`. -/
theorem saddle_contDiff (hμ : 0 < μ) (hG : ContDiff ℝ n G) (hn : n ≠ 0)
    (hpos : ∀ θ z w, μ * ‖w‖ ^ 2 ≤ ⟪pdx G θ z w, w⟫) {x : P → E} (hx : ∀ θ, G (θ, x θ) = 0) :
    ContDiff ℝ n x ∧
      ∀ θ, HasFDerivAt x (-(pdx G θ (x θ)).inverse ∘L pdθ G θ (x θ)) θ := by
  have hd : Differentiable ℝ G := hG.differentiable hn
  have hxc := saddle_continuous hμ hd hpos hx
  have hinv : ∀ θ z, (pdx G θ z).IsInvertible := fun θ z =>
    isInvertible_of_injective fun w₁ w₂ h => by
      have h0 : pdx G θ z (w₁ - w₂) = 0 := by rw [map_sub, h, sub_self]
      have := hpos θ z (w₁ - w₂)
      rw [h0, inner_zero_left] at this
      have : ‖w₁ - w₂‖ ^ 2 ≤ 0 := by nlinarith
      exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (w₁ - w₂)]))
  have key : ∀ θ₀, ∃ ψ : P → E, x =ᶠ[nhds θ₀] ψ ∧ ContDiffAt ℝ n ψ θ₀ ∧
      HasFDerivAt ψ (-(pdx G θ₀ (x θ₀)).inverse ∘L pdθ G θ₀ (x θ₀)) θ₀ := by
    intro θ₀
    set u : P × E := (θ₀, x θ₀)
    have cdf : ContDiffAt ℝ n G u := hG.contDiffAt
    have if₂ := hinv θ₀ (x θ₀)
    refine ⟨cdf.implicitFunction hn if₂, ?_, cdf.contDiffAt_implicitFunction hn if₂,
      (cdf.hasStrictFDerivAt_implicitFunction hn if₂).hasFDerivAt⟩
    have hev := cdf.eventually_apply_eq_iff_implicitFunction hn if₂
    have ht : Filter.Tendsto (fun θ => (θ, x θ)) (nhds θ₀) (nhds u) :=
      (continuous_id.prodMk hxc).tendsto θ₀
    filter_upwards [ht.eventually hev] with θ hθ
    have : G (θ, x θ) = G u := by rw [hx θ, hx θ₀]
    exact (hθ.mp this).symm
  refine ⟨contDiff_iff_contDiffAt.2 fun θ₀ => ?_, fun θ₀ => ?_⟩
  · obtain ⟨ψ, he, hc, -⟩ := key θ₀
    exact hc.congr_of_eventuallyEq he
  · obtain ⟨ψ, he, -, hD⟩ := key θ₀
    exact hD.congr_of_eventuallyEq he

end FrozenCGMT
