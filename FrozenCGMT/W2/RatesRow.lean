/-
**`thm:obs-w2`(iii), first case, for the frozen comparison.** For a row function `φ` (`C²`, `|∇φ(a)| ≤ h₁ + h₂|a|`,
`|∇²φ| ≤ h₂`), the tail bound of `rowlaw_LE` integrates to the mean error
`E|n⁻¹Σ_i φ(ℓ_i(x₁)) − E n⁻¹Σ_i φ(ℓ_i(x₀))| ≤ (K_O⁺ + 2√(K_Φ M₄))/√n` (`rate_rowlaw_L`); likewise for the `R`-rows
(`rate_rowlaw_R`). Row inputs are fixed (quenched), as in `rowlaw_LE`.
-/
import FrozenCGMT.W2.Rates
import FrozenCGMT.Frozen.RowMain
import FrozenCGMT.Frozen.VarBound

open Matrix Finset FrozenCGMT.Gauss MeasureTheory

set_option linter.unusedSectionVars false

namespace FrozenCGMT.Bridge

open FrozenCGMT.Est (Consts)

variable {ι κ K : Type*} [Fintype ι] [Fintype κ] [Fintype K]
  [DecidableEq ι] [DecidableEq κ] [DecidableEq K]

local notation "Sp" => EuclideanSpace ℝ ((ι ⊕ κ) × K)
local notation "nR" => (Fintype.card ι : ℝ)
local notation "pR" => (Fintype.card κ : ℝ)

variable {N : ℕ} {Λ : Type*} [Fintype Λ]

local notation "γ" => gaussPi (N + 1)
local notation "θs" => Frozen.Core.thS

/-- The mean form of a tail bound with any offset `c` (offset `max c 0`). -/
lemma mean_of_tail' {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ] {X : α → ℝ}
    (hX : AEMeasurable X μ) {c s B : ℝ} (hs : 0 < s) (hB : 0 ≤ B)
    (h : ∀ t : ℝ, 0 < t → μ {ω | (c + t) / s ≤ |X ω|} ≤ ENNReal.ofReal (B / t ^ 2)) :
    ∫ ω, |X ω| ∂μ ≤ (max c 0 + 2 * Real.sqrt B) / s :=
  W2.mean_of_tail hX (le_max_right _ _) hs hB fun t ht => (measure_mono fun ω hω => by
    simp only [Set.mem_ofPred_eq] at hω ⊢
    refine le_trans ?_ hω
    exact div_le_div_of_nonneg_right (by linarith [le_max_left c 0]) hs.le).trans (h t ht)

/-- **Mean error `O(n^{-1/2})` for the `L`-rows** (quenched). -/
theorem rate_rowlaw_L [Nonempty K] {m : Frozen.Model Sp N} {C : Coords m Λ} {Q : Consts ι κ}
    (H : MHyps C Q) {c₀ : ℝ} (hc₀ : 0 ≤ c₀) (hf0 : ‖m.gf 0‖ ≤ c₀ * Real.sqrt nR) {Eb : ℝ}
    (hB : ∀ s ∈ Set.Icc (0:ℝ) 1, ‖βv C s‖ + Q.s⁻¹ ≤ Eb * Q.s⁻¹)
    (F : RowFn K) (hF1 : Real.sqrt 2 * F.h₁ ≤ Q.φ₁) (hF2 : Real.sqrt 2 * F.h₂ ≤ Q.φ₁)
    (hF3 : F.h₂ ≤ Q.φ₂) :
    ∫ g, |nR⁻¹ * ∑ i, F.φ (rowL (Sum.inl i) (m.X (θs 1 g))) -
        ∫ g, nR⁻¹ * ∑ i, F.φ (rowL (Sum.inl i) (m.X (θs 0 g))) ∂γ| ∂γ ≤
      (max (KOE C Q K c₀ Eb) 0 + 2 * Real.sqrt (KΦ C Q * M4c C c₀)) / Q.s := by
  have hX : Continuous fun g => nR⁻¹ * ∑ i, F.φ (rowL (Sum.inl i) (m.X (θs 1 g))) -
      ∫ g, nR⁻¹ * ∑ i, F.φ (rowL (Sum.inl i) (m.X (θs 0 g))) ∂γ :=
    (continuous_const.mul (continuous_finsetSum _ fun i _ => (continuous_rowFn F).comp
      ((rowL _).continuous.comp (continuous_X_s 1)))).sub continuous_const
  exact mean_of_tail' hX.measurable.aemeasurable Q.s_pos
    (mul_nonneg (KΦ_nonneg C Q) (M4c_nonneg C hc₀))
    fun t ht => rowlaw_LE H hc₀ hf0 hB F hF1 hF2 hF3 ht

/-- **Mean error `O(n^{-1/2})` for the `R`-rows** (quenched). -/
theorem rate_rowlaw_R [Nonempty K] {m : Frozen.Model Sp N} {C : Coords m Λ} {Q : Consts ι κ}
    (H : MHyps C Q) {c₀ : ℝ} (hc₀ : 0 ≤ c₀) (hf0 : ‖m.gf 0‖ ≤ c₀ * Real.sqrt nR) {Eb : ℝ}
    (hB : ∀ s ∈ Set.Icc (0:ℝ) 1, ‖βv C s‖ + Q.s⁻¹ ≤ Eb * Q.s⁻¹)
    (F : RowFn K) (hF1 : Real.sqrt 2 * Real.sqrt Q.α * F.h₁ ≤ Q.φ₁)
    (hF2 : Real.sqrt 2 * Q.α * F.h₂ ≤ Q.φ₁) (hF3 : Q.α * F.h₂ ≤ Q.φ₂) :
    ∫ g, |pR⁻¹ * ∑ j, F.φ (rowL (Sum.inr j) (m.X (θs 1 g))) -
        ∫ g, pR⁻¹ * ∑ j, F.φ (rowL (Sum.inr j) (m.X (θs 0 g))) ∂γ| ∂γ ≤
      (max (KOE C Q K c₀ Eb) 0 + 2 * Real.sqrt (KΦ C Q * M4c C c₀)) / Q.s := by
  have hX : Continuous fun g => pR⁻¹ * ∑ j, F.φ (rowL (Sum.inr j) (m.X (θs 1 g))) -
      ∫ g, pR⁻¹ * ∑ j, F.φ (rowL (Sum.inr j) (m.X (θs 0 g))) ∂γ :=
    (continuous_const.mul (continuous_finsetSum _ fun j _ => (continuous_rowFn F).comp
      ((rowL _).continuous.comp (continuous_X_s 1)))).sub continuous_const
  exact mean_of_tail' hX.measurable.aemeasurable Q.s_pos
    (mul_nonneg (KΦ_nonneg C Q) (M4c_nonneg C hc₀))
    fun t ht => rowlaw_RE H hc₀ hf0 hB F hF1 hF2 hF3 ht

end FrozenCGMT.Bridge
