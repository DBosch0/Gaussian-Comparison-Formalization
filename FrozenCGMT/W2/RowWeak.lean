/-
**`thm:obs-w2`(i)–(ii) for the empirical law of the rows `ℓ_i(x_s)`**, from `cor:rowlaw`.

Let `ν n ω` be random probability measures on `ℝ^k` (the empirical row laws `n⁻¹Σ_i δ_{ℓ_i(x_s)}` along a sequence
of problems) and `μ` a probability measure (the row law of `ℓ*`). Suppose that for every row function `φ` of
`cor:rowlaw` (`C²`, bounded Hessian) `∫ φ dν_n → ∫ φ dμ` in probability. `tendsto_of_scaled_bound` gives this from the
non-asymptotic bounds of `cor:rowlaw` when their constants are uniform along the sequence. Then
(`rowlaw_weak`):

* (i) `∫ g dν_n → ∫ g dμ` in probability for every bounded continuous `g`, and `∫ |ℓ|² dν_n → ∫ |ℓ|² dμ`.
  This is weak convergence plus convergence of second moments, the form of `W₂ → 0` that the proof uses;
* (ii) for every bounded measurable `f` that is continuous `μ`-a.e., and for every continuous `f` with
  `|f(a)| ≤ C(1+|a|²)`, `∫ f dν_n → ∫ f dμ` in probability; for bounded `f` also in `L¹`.
-/
import FrozenCGMT.W2.Smooth

open MeasureTheory Filter Topology Set

set_option linter.unusedSectionVars false

namespace FrozenCGMT.W2

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
  {P : ∀ n, Measure (Ω n)} {ν : ∀ n, Ω n → Measure (EuclideanSpace ℝ ι)}
  {μ : Measure (EuclideanSpace ℝ ι)}

lemma continuous_rowFn' (F : Bridge.RowFn ι) : Continuous F.φ :=
  continuous_iff_continuousAt.2 fun y => (F.hφ y).continuousAt

/-- `1 + ‖y‖²` as a row function. -/
noncomputable def sqRowFn : Bridge.RowFn ι where
  φ y := 1 + ‖y‖ ^ 2
  gφ y := (2 : ℝ) • y
  hφ y := by
    have h := ((hasFDerivAt_id y).norm_sq).const_add 1
    refine h.congr_fderiv ?_
    ext v
    simp [real_inner_smul_left]
  hgφ := contDiff_const_smul _
  h₁ := 0
  h₂ := 2
  hb1 := by simp
  hb2 y := by
    rw [show (fun y : EuclideanSpace ℝ ι => (2 : ℝ) • y) =
        ⇑((2 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ ι)) from rfl]
    rw [ContinuousLinearMap.fderiv, norm_smul]
    have := ContinuousLinearMap.norm_id_le (𝕜 := ℝ) (E := EuclideanSpace ℝ ι)
    rw [Real.norm_two]; linarith

/-- **`thm:obs-w2`(i)–(ii), `L`-rows.** -/
theorem rowlaw_weak [IsProbabilityMeasure μ] (hν : ∀ n ω, IsProbabilityMeasure (ν n ω))
    (hwμ : Integrable (fun y => 1 + ‖y‖ ^ 2) μ) (hwν : ∀ n ω, Integrable (fun y => 1 + ‖y‖ ^ 2) (ν n ω))
    (hrow : ∀ F : Bridge.RowFn ι, ConvP P ν μ F.φ) :
    (∀ (g : EuclideanSpace ℝ ι → ℝ) (M : ℝ), Continuous g → (∀ x, |g x| ≤ M) → ConvP P ν μ g) ∧
    ConvP P ν μ (fun y => ‖y‖ ^ 2) ∧
    (∀ (f : EuclideanSpace ℝ ι → ℝ) (M : ℝ), Measurable f → (∀ x, |f x| ≤ M) →
      (∀ᵐ x ∂μ, ContinuousAt f x) → ConvP P ν μ f) ∧
    (∀ (f : EuclideanSpace ℝ ι → ℝ) (C : ℝ), Continuous f → 0 ≤ C → (∀ x, |f x| ≤ C * (1 + ‖x‖ ^ 2)) →
      ConvP P ν μ f) := by
  -- bounded Lipschitz test functions
  have hLip : ∀ (K : NNReal) (g : EuclideanSpace ℝ ι → ℝ) (M : ℝ), LipschitzWith K g →
      (∀ x, |g x| ≤ M) → ConvP P ν μ g := fun K g M hg hM =>
    convP_of_unif hν hg.continuous hM fun η hη => by
      obtain ⟨F, hF⟩ := exists_rowFn_close hg hM hη
      exact ⟨F.φ, continuous_rowFn' F, hF, hrow F⟩
  have hae : ∀ (f : EuclideanSpace ℝ ι → ℝ) (M : ℝ), Measurable f → (∀ x, |f x| ≤ M) →
      (∀ᵐ x ∂μ, ContinuousAt f x) → ConvP P ν μ f := fun f M hfm hM hc =>
    convP_aecont hν hLip hfm hM hc
  have hbc : ∀ (g : EuclideanSpace ℝ ι → ℝ) (M : ℝ), Continuous g → (∀ x, |g x| ≤ M) → ConvP P ν μ g :=
    fun g M hg hM => hae g M hg.measurable hM (ae_of_all _ fun x => hg.continuousAt)
  have hw : ConvP P ν μ (fun y : EuclideanSpace ℝ ι => 1 + ‖y‖ ^ 2) := hrow sqRowFn
  have hwc : Continuous (fun y : EuclideanSpace ℝ ι => 1 + ‖y‖ ^ 2) := by fun_prop
  have hw0 : ∀ y : EuclideanSpace ℝ ι, 0 ≤ 1 + ‖y‖ ^ 2 := fun y => by positivity
  have hq : ∀ (f : EuclideanSpace ℝ ι → ℝ) (C : ℝ), Continuous f → 0 ≤ C →
      (∀ x, |f x| ≤ C * (1 + ‖x‖ ^ 2)) → ConvP P ν μ f := fun f C hf hC hfw =>
    convP_quad hν hbc hwc hw0 hwμ hwν hw hf hC hfw
  refine ⟨hbc, hq _ 1 (by fun_prop) zero_le_one fun x => ?_, hae, hq⟩
  rw [abs_of_nonneg (by positivity)]; linarith

/-- **`thm:obs-w2`(ii), `L¹` form**: for bounded `μ`-a.e. continuous `f`, `E|∫ f dν_n − ∫ f dμ| → 0`. -/
theorem rowlaw_weak_L1 [IsProbabilityMeasure μ] (hP : ∀ n, IsProbabilityMeasure (P n))
    (hν : ∀ n ω, IsProbabilityMeasure (ν n ω))
    (hwμ : Integrable (fun y => 1 + ‖y‖ ^ 2) μ) (hwν : ∀ n ω, Integrable (fun y => 1 + ‖y‖ ^ 2) (ν n ω))
    (hrow : ∀ F : Bridge.RowFn ι, ConvP P ν μ F.φ)
    {f : EuclideanSpace ℝ ι → ℝ} (hfm : Measurable f) {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ x, |f x| ≤ M)
    (hc : ∀ᵐ x ∂μ, ContinuousAt f x) (hmeas : ∀ n, Measurable fun ω => ∫ x, f x ∂(ν n ω)) :
    Tendsto (fun n => ∫ ω, |∫ x, f x ∂(ν n ω) - ∫ x, f x ∂μ| ∂(P n)) atTop (𝓝 0) :=
  convL1_of_convP hP hν hfm.aestronglyMeasurable hM0 hM (fun _ _ => hfm.aestronglyMeasurable) hmeas
    ((rowlaw_weak hν hwμ hwν hrow).2.2.1 f M hfm hM hc)

end FrozenCGMT.W2
