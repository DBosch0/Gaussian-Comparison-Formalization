/-
**`AO*(ν)` as a number.** `AO*(ν) = inf_{τ∈[0,1]} [d₀(√α − τ)² + sup_{θ>−m}(τ²/M(θ) − θ)]` (an extended real; the paper
writes `min`, which is attained since the bracket is lower semicontinuous). `lt_AOstar_iff`: for `α ≥ 1`,
`c < AO*(ν)` iff every `τ ∈ [0,1]` has a `θ > −m` with `d₀(√α−τ)² + τ²/M(θ) − θ > c`; this is the form used in
`gedge_full` and `scrit`. `gedge_AO` and `scrit_AO` restate them with `c < AO*`.
-/
import FrozenCGMT.Gaussian.Scrit

open MeasureTheory ProbabilityTheory Real Finset Filter Topology Metric

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace FrozenCGMT.Gauss

/-- `AO* = inf_{τ∈[0,1]} sup_{θ>−m} [d₀(√α−τ)² + τ²/M(θ) − θ]` in `EReal`. -/
noncomputable def AOstar (d0 α m : ℝ) (M : ℝ → ℝ) : EReal :=
  ⨅ τ : Set.Icc (0:ℝ) 1, ⨆ θ : Set.Ioi (-m), ((d0 * (√α - τ) ^ 2 + (τ : ℝ) ^ 2 / M θ - θ : ℝ) : EReal)

/-- **`c < AO*(ν)` in the "every `τ` has a `θ`" form.** -/
theorem lt_AOstar_iff {d0 α m c : ℝ} (M : ℝ → ℝ) (hα : 1 ≤ α) :
    (c : EReal) < AOstar d0 α m M ↔
      ∀ τ ∈ Set.Icc (0:ℝ) 1, ∃ θ, -m < θ ∧ c < d0 * (√α - τ) ^ 2 + τ ^ 2 / M θ - θ := by
  have hsα : 1 ≤ √α := by rw [show (1:ℝ) = √1 by simp]; exact Real.sqrt_le_sqrt hα
  have hf : ∀ τ ∈ Set.Icc (0:ℝ) 1, ∀ θ, fLim d0 α M τ θ = d0 * (√α - τ) ^ 2 + τ ^ 2 / M θ - θ :=
    fun τ hτ θ => by unfold fLim; rw [max_eq_left (by linarith [hτ.2])]
  constructor
  · intro h τ hτ
    have h1 : (c : EReal) < ⨆ θ : Set.Ioi (-m), ((d0 * (√α - τ) ^ 2 + τ ^ 2 / M θ - θ : ℝ) : EReal) :=
      lt_of_lt_of_le h (iInf_le (fun τ : Set.Icc (0:ℝ) 1 =>
        ⨆ θ : Set.Ioi (-m), ((d0 * (√α - τ) ^ 2 + (τ : ℝ) ^ 2 / M θ - θ : ℝ) : EReal)) ⟨τ, hτ⟩)
    obtain ⟨θ, hθ⟩ := lt_iSup_iff.1 h1
    exact ⟨θ, θ.2, EReal.coe_lt_coe_iff.1 hθ⟩
  · intro h
    have hcov' : ∀ τ ∈ Set.Icc (0:ℝ) 1, ∃ θ, -m < θ ∧ c < fLim d0 α M τ θ := fun τ hτ => by
      obtain ⟨θ, h1, h2⟩ := h τ hτ; exact ⟨θ, h1, by rw [hf τ hτ]; exact h2⟩
    obtain ⟨Θ, hΘ, η, hη, δ1, hδ1, -, hmar⟩ := finite_margin M hcov'
    have hle : ((c + η : ℝ) : EReal) ≤ AOstar d0 α m M := by
      refine le_iInf fun τ => ?_
      obtain ⟨θ, hθΘ, hθ⟩ := hmar τ ⟨τ.2.1, by linarith [τ.2.2]⟩
      rw [hf τ τ.2] at hθ
      exact le_trans (EReal.coe_le_coe_iff.2 hθ.le) (le_iSup (fun θ : Set.Ioi (-m) =>
        ((d0 * (√α - τ) ^ 2 + (τ : ℝ) ^ 2 / M θ - θ : ℝ) : EReal)) ⟨θ, hΘ θ hθΘ⟩)
    exact lt_of_lt_of_le (EReal.coe_lt_coe_iff.2 (by linarith)) hle

/-- **`lem:gedge`** with `c < AO*(ν)`. -/
theorem gedge_AO (ν : Measure ℝ) [IsProbabilityMeasure ν] (nseq : ℕ → ℕ) {α d0 m Λ c : ℝ} (hα : 1 ≤ α)
    (hd0 : 0 < d0) (hm : ν (Set.Iio m) = 0) (hΛ : cdf ν Λ = 1)
    (hc : (c : EReal) < AOstar d0 α m (Mcoup ν))
    (hr : Tendsto (fun p : ℕ => (nseq p : ℝ) / p) atTop (𝓝 α)) :
    Tendsto (fun p => (gaussPi (nseq p * p + p + nseq p + 1)).real
      {x | ∃ lam : Fin p → ℝ, (∀ j, lam j ≤ Λ) ∧ Dom ν lam ∧ ∃ v : Fin p → ℝ, enrm v = 1 ∧
        ∃ d : Fin (nseq p) → ℝ, (∀ i, d0 ≤ d i) ∧ quadH (1 / √p) d lam x v < c}) atTop (𝓝 0) :=
  gedge_full ν nseq hα hd0 hm hΛ ((lt_AOstar_iff (Mcoup ν) hα).1 hc) hr

/-- **`prop:Scrit`** with `AO*(ν^♭) > μ`. -/
theorem scrit_AO (ρ : Measure ℝ) [IsProbabilityMeasure ρ] (nseq : ℕ → ℕ) {α d0 μ a Λ L3 δ δ' ε' ϱ : ℝ}
    (hα : 1 ≤ α) (hd0 : 0 < d0)
    (hr : Tendsto (fun p : ℕ => (nseq p : ℝ) / p) atTop (𝓝 α))
    {r2 : ℝ → ℝ} (hrc : Continuous r2) (hL3 : 0 ≤ L3) (hL : ∀ s t, |r2 s - r2 t| ≤ L3 * |s - t|)
    (ha : ∀ t, -a ≤ r2 t) (hΛ : ∀ t, r2 t ≤ Λ)
    (w0 : ∀ p, (Fin (nseq p * p + p + nseq p + 1) → ℝ) → Fin p → ℝ)
    (hW : ∀ φ : ℝ → ℝ, Continuous φ → (∀ t, 0 ≤ φ t ∧ φ t ≤ 1) → ∀ ε > 0,
      Tendsto (fun p => (gaussPi (nseq p * p + p + nseq p + 1)).real
        {x | ε < |(p : ℝ)⁻¹ * ∑ j, φ (w0 p x j) - ∫ t, φ t ∂ρ|}) atTop (𝓝 0))
    (hδ : 0 < δ) (hδ' : 0 < δ') (hε' : 0 < ε')
    (hc : (μ : EReal) < AOstar d0 α (-a)
      (Mcoup (flatMeasure (ρ.map r2) a (L3 * δ + δ') (by positivity : 0 ≤ (ϱ / δ) ^ 2 + ε')))) :
    Tendsto (fun p => (gaussPi (nseq p * p + p + nseq p + 1)).real
      {x | ∃ w : Fin p → ℝ, enrm (w - w0 p x) ≤ ϱ * √p ∧ ∃ v : Fin p → ℝ, enrm v = 1 ∧
        ∃ d : Fin (nseq p) → ℝ, (∀ i, d0 ≤ d i) ∧ quadH (1 / √p) d (fun j => r2 (w j)) x v < μ}) atTop (𝓝 0) :=
  scrit ρ nseq hα hd0 hr hrc hL3 hL ha hΛ w0 hW hδ hδ' hε'
    (fun τ hτ => by
      obtain ⟨θ, h1, h2⟩ := (lt_AOstar_iff _ hα).1 hc τ hτ
      exact ⟨θ, by linarith, h2⟩)

end FrozenCGMT.Gauss
