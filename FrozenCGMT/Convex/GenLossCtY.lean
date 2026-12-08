/-
**`thm:convex` in continuous time with labels in any finite-dimensional space.**

`Convex/GenLossCt` proves the three-index `(ε, δ, K)` limit for smooth convex parametric losses `ℓ(y, z)` with labels
`y` in a finite-dimensional real normed space `Y`. This file packages its class (a) conclusion with the Galerkin fixed
points and the gradient flows constructed rather than assumed (`convexGenY_a`). The hypotheses are those of the
theorem: `GenLossHyp ℓ` (convex, `C⁴` in `z`, bounded `ℓ''`, `ℓ'''`, `ℓ''''`, continuous in `(y, z)`), a merely
convex regulariser, and `E‖y‖⁴`, `E ℓ'(0; y)⁴ < ∞`. The regularisation is `ℓ_δ = ℓ + (δ/2) z²`, the case `c_y = 0` of
the theorem. `convexVec_a` is the instance `Y = ℝ^d` (vector labels).
-/
import FrozenCGMT.Convex.GenLossCt

open MeasureTheory Filter Topology
open FrozenCGMT.Bridge FrozenCGMT.Gauss FrozenCGMT.BENP
open scoped ENNReal NNReal

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

namespace FrozenCGMT.BENRow

variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y] [MeasurableSpace Y]
  [BorelSpace Y]

/-- **`thm:convex` class (a), labels in a finite-dimensional space `Y`.** For every functional `Φ` of the empirical
trajectory laws that is uniformly continuous for `W₂` on sets of bounded second moment, `Φ(μ̂^L, μ̂^R)` of the
gradient flow converges in probability to `lim_{ε,δ→0} lim_{K→∞}` of the decoupled (DMFT) prediction, and all limits
exist. -/
theorem convexGenY_a {ℓ : Y → ℝ → ℝ} {r : ℝ → ℝ} {A B₃ B₄ L C₃ C₄ T α : ℝ}
    (Hl : GenLossHyp ℓ A B₃ B₄) (Hr : LossHyp r L C₃ C₄)
    (hT : 0 < T) (hα : 0 < α) {N M : ℕ → ℕ} (hN : ∀ n, 1 ≤ N n)
    (hNM : ∀ n, (N n : ℝ) = α * M n) (hM : Tendsto M atTop atTop)
    {PL : Measure Y} [IsProbabilityMeasure PL] (hm4 : Integrable (fun ξ : Y => ‖ξ‖ ^ 4) PL)
    (hgp4 : Integrable (fun ξ : Y => (iteratedDeriv 1 (ℓ ξ) 0) ^ 4) PL)
    {𝒜 : Type*} [MetricSpace 𝒜] [CompleteSpace 𝒜]
    {Φ : Measure (Y × Tr2 T) → Measure (Tr2 T) → 𝒜} (hΦ : UCW2 Φ) :
    ∃ (D : CvxFamGen Hl r T α PL N M)
      (γ : ∀ n, ΩcY (Fin (N n)) (Fin (M n)) Y → ℝ → EuclideanSpace ℝ (Fin (M n)))
      (hγ : ∀ n ω, IsGFGen ℓ r (Xm ω) ω.1 (γ n ω))
      (Le : Idx → 𝒜) (ℓ0 : 𝒜),
      (∀ e, Tendsto (fun K => Φ ((D e).lawL hT K) ((D e).lawR hT K)) atTop (𝓝 (Le e))) ∧
      Tendsto Le idxF (𝓝 ℓ0) ∧
      ∀ τ > 0, Tendsto (fun n => (Pc (Fin (N n)) (Fin (M n)) PL).real
        {ω | τ < dist (Φ (empM fun i => (ω.1 i, trL hT (cont_vGen Hl (X := Xm ω) ω.1
            (continuous_iff_continuousAt.2 fun t => (hγ n ω).2 t |>.continuousAt)) i))
          (empM (trR hT (continuous_iff_continuousAt.2 fun t => (hγ n ω).2 t |>.continuousAt)))) ℓ0})
        atTop (𝓝 0) := by
  have hc : Continuous fun y : Y => iteratedDeriv 1 (ℓ y) 0 :=
    Hl.c1.comp (f := fun y : Y => (y, (0 : ℝ))) (continuous_id.prodMk continuous_const)
  have hgp2 : Integrable (fun y => (iteratedDeriv 1 (ℓ y) 0) ^ 2) PL := by
    refine (hgp4.add (integrable_const (1 : ℝ))).mono' (hc.pow 2).aestronglyMeasurable
      (Eventually.of_forall fun y => ?_)
    show ‖(iteratedDeriv 1 (ℓ y) 0) ^ 2‖ ≤ (iteratedDeriv 1 (ℓ y) 0) ^ 4 + 1
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    nlinarith [sq_nonneg ((iteratedDeriv 1 (ℓ y) 0) ^ 2 - 1)]
  obtain ⟨D, -⟩ := convexGenFam_exists Hl Hr hT hα hN hNM PL hgp2 hgp4
  have hγ_ex : ∀ n (ω : ΩcY (Fin (N n)) (Fin (M n)) Y), ∃ γ, IsGFGen ℓ r (Xm ω) ω.1 γ := fun n ω => by
    obtain ⟨w0, -, h0, -, hd0, -⟩ := gfstab_genLoss_exists Hl Hr (Xm ω) ω.1 (T := T) le_rfl le_rfl
    exact ⟨w0, h0, hd0⟩
  choose γ hγ using hγ_ex
  obtain ⟨Le, ℓ0, h1, h2, h3⟩ := convexGen_a Hl Hr hT hM hm4 hgp4 D hΦ γ hγ
  exact ⟨D, γ, hγ, Le, ℓ0, h1, h2, h3⟩

/-- **`thm:convex` class (a) with vector labels `y ∈ ℝ^d`.** -/
theorem convexVec_a {d : ℕ} {ℓ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ} {r : ℝ → ℝ} {A B₃ B₄ L C₃ C₄ T α : ℝ}
    (Hl : GenLossHyp ℓ A B₃ B₄) (Hr : LossHyp r L C₃ C₄)
    (hT : 0 < T) (hα : 0 < α) {N M : ℕ → ℕ} (hN : ∀ n, 1 ≤ N n)
    (hNM : ∀ n, (N n : ℝ) = α * M n) (hM : Tendsto M atTop atTop)
    {PL : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure PL]
    (hm4 : Integrable (fun ξ : EuclideanSpace ℝ (Fin d) => ‖ξ‖ ^ 4) PL)
    (hgp4 : Integrable (fun ξ => (iteratedDeriv 1 (ℓ ξ) 0) ^ 4) PL)
    {𝒜 : Type*} [MetricSpace 𝒜] [CompleteSpace 𝒜]
    {Φ : Measure (EuclideanSpace ℝ (Fin d) × Tr2 T) → Measure (Tr2 T) → 𝒜} (hΦ : UCW2 Φ) :
    ∃ (D : CvxFamGen Hl r T α PL N M)
      (γ : ∀ n, ΩcY (Fin (N n)) (Fin (M n)) (EuclideanSpace ℝ (Fin d)) → ℝ → EuclideanSpace ℝ (Fin (M n)))
      (hγ : ∀ n ω, IsGFGen ℓ r (Xm ω) ω.1 (γ n ω))
      (Le : Idx → 𝒜) (ℓ0 : 𝒜),
      (∀ e, Tendsto (fun K => Φ ((D e).lawL hT K) ((D e).lawR hT K)) atTop (𝓝 (Le e))) ∧
      Tendsto Le idxF (𝓝 ℓ0) ∧
      ∀ τ > 0, Tendsto (fun n => (Pc (Fin (N n)) (Fin (M n)) PL).real
        {ω | τ < dist (Φ (empM fun i => (ω.1 i, trL hT (cont_vGen Hl (X := Xm ω) ω.1
            (continuous_iff_continuousAt.2 fun t => (hγ n ω).2 t |>.continuousAt)) i))
          (empM (trR hT (continuous_iff_continuousAt.2 fun t => (hγ n ω).2 t |>.continuousAt)))) ℓ0})
        atTop (𝓝 0) :=
  convexGenY_a Hl Hr hT hα hN hNM hM hm4 hgp4 hΦ

end FrozenCGMT.BENRow
