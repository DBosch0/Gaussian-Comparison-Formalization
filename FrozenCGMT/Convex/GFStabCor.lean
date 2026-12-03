/-
**`lem:gfstab`, the "in particular" clause**: uniform stability of gradient flow on the high-probability
operator-norm event `‖X‖ ≤ √α + 2`.

* `gfstab_in_particular`: for `‖X‖ ≤ √α + 2`, `0 ≤ ε`, `0 ≤ δ ≤ 1`, `t ∈ [0, T]`,
  `‖w_{ε,δ}(t) − w₀(t)‖ ≤ C(T, α)(ε + δ)(‖∇Φ₀(0)‖ + ‖c‖)` and
  `‖v_{ε,δ}(t) − v₀(t)‖ ≤ C_v(T, α, A)(ε + δ)(‖∇Φ₀(0)‖ + ‖c‖)`, with constants depending only on
  `(T, α)` (and `A`), independent of `n`, `p`, `ε`, `δ`, `X`.
* `opnorm_le_sqrt_add_two`: for `X = G / √p` with `n(p)/p → α > 0`, `P(‖X‖ > √α + 2) → 0`
  (immediate from `opnorm_tail` with `ε = 1`).
-/
import FrozenCGMT.GFStab
import FrozenCGMT.Gaussian.OpNorm

open Real Set MeasureTheory Filter Topology
open scoped InnerProductSpace RealInnerProductSpace

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace FrozenCGMT

section InParticular

variable {E Fn : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup Fn] [InnerProductSpace ℝ Fn] [CompleteSpace Fn]

/-- The stability constant `C(T, s) = T(T(1 + s)(1 + s²) + s)` of `lem:gfstab`. -/
def gfStabConst (T s : ℝ) : ℝ := T * (T * (1 + s) * (1 + s ^ 2) + s)

lemma gfStabConst_mono {T s₁ s₂ : ℝ} (hT : 0 ≤ T) (hs₁ : 0 ≤ s₁) (h : s₁ ≤ s₂) :
    gfStabConst T s₁ ≤ gfStabConst T s₂ := by
  unfold gfStabConst
  have h1 : 1 + s₁ ≤ 1 + s₂ := by linarith
  have h2 : 1 + s₁ ^ 2 ≤ 1 + s₂ ^ 2 := by nlinarith
  have h3 : (1 + s₁) * (1 + s₁ ^ 2) ≤ (1 + s₂) * (1 + s₂ ^ 2) :=
    mul_le_mul h1 h2 (by positivity) (by linarith)
  have h4 : T * (1 + s₁) * (1 + s₁ ^ 2) ≤ T * (1 + s₂) * (1 + s₂ ^ 2) := by
    rw [mul_assoc, mul_assoc]; exact mul_le_mul_of_nonneg_left h3 hT
  exact mul_le_mul_of_nonneg_left (by linarith) hT

/-- **`lem:gfstab`, the "in particular" clause**: whenever `‖X‖ ≤ √α + 2` (an event of probability
`→ 1` by `opnorm_le_sqrt_add_two`), the primal and dual gradient-flow perturbations satisfy
`‖w_{ε,δ}(t) − w₀(t)‖ ≤ C(T, α)(ε + δ)(‖∇Φ₀(0)‖ + ‖c‖)` and
`‖v_{ε,δ}(t) − v₀(t)‖ ≤ (A(√α + 2) C(T, α) + (1 + T(√α + 2)(1 + √α + 2)))(ε + δ)(‖∇Φ₀(0)‖ + ‖c‖)`
for all `t ∈ [0, T]`, `0 ≤ ε`, `0 ≤ δ ≤ 1`, with constants independent of `n, p, ε, δ, X`. -/
theorem gfstab_in_particular {Φ0 : E → ℝ} {G0 : E → E} (hc : ConvexOn ℝ univ Φ0)
    (hG : ∀ w, HasFDerivAt Φ0 (innerSL ℝ (G0 w)) w) (X : E →L[ℝ] Fn) (c : Fn)
    {α ε δ T : ℝ} (hα : 0 ≤ α) (hX : ‖X‖ ≤ Real.sqrt α + 2)
    (hε : 0 ≤ ε) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1)
    {w0 w1 : ℝ → E} (hc0 : Continuous w0) (hc1 : Continuous w1)
    (h00 : w0 0 = 0) (h10 : w1 0 = 0)
    (hd0 : ∀ t, 0 ≤ t → HasDerivWithinAt w0 (-G0 (w0 t)) (Ici t) t)
    (hd1 : ∀ t, 0 ≤ t → HasDerivWithinAt w1
      (-(G0 (w1 t) + ε • w1 t + δ • (ContinuousLinearMap.adjoint X) (X (w1 t) - c))) (Ici t) t) :
    (∀ t ∈ Icc 0 T,
      ‖w1 t - w0 t‖ ≤ gfStabConst T (Real.sqrt α + 2) * (ε + δ) * (‖G0 0‖ + ‖c‖)) ∧
    (∀ {A : ℝ} (hA : 0 ≤ A) (dl : Fn → Fn), (∀ z z', ‖dl z - dl z'‖ ≤ A * ‖z - z'‖) →
      ∀ t ∈ Icc 0 T,
        ‖(dl (X (w1 t)) + δ • (X (w1 t) - c)) - dl (X (w0 t))‖ ≤
          (A * (Real.sqrt α + 2) * gfStabConst T (Real.sqrt α + 2) +
            (1 + T * (Real.sqrt α + 2) * (1 + (Real.sqrt α + 2)))) *
            (ε + δ) * (‖G0 0‖ + ‖c‖)) := by
  obtain ⟨-, h2, h3⟩ := gfstab hc hG X c hε hδ hc0 hc1 h00 h10 hd0 hd1
  set s := Real.sqrt α + 2
  have hs : 0 ≤ s := by positivity
  have hprimal : ∀ t ∈ Icc 0 T, ‖w1 t - w0 t‖ ≤ gfStabConst T s * (ε + δ) * (‖G0 0‖ + ‖c‖) := by
    intro t ht
    have hT : 0 ≤ T := ht.1.trans ht.2
    have hmono := gfStabConst_mono hT (norm_nonneg X) hX
    have hK : 0 ≤ (ε + δ) * (‖G0 0‖ + ‖c‖) := by positivity
    calc ‖w1 t - w0 t‖ ≤ gfStabConst T ‖X‖ * (ε + δ) * (‖G0 0‖ + ‖c‖) := h3 hδ1 t ht
      _ = gfStabConst T ‖X‖ * ((ε + δ) * (‖G0 0‖ + ‖c‖)) := by ring
      _ ≤ gfStabConst T s * ((ε + δ) * (‖G0 0‖ + ‖c‖)) := mul_le_mul_of_nonneg_right hmono hK
      _ = _ := by ring
  refine ⟨hprimal, fun {A} hA dl hdl t ht => ?_⟩
  have hT : 0 ≤ T := ht.1.trans ht.2
  have hK : 0 ≤ ‖G0 0‖ + ‖c‖ := by positivity
  have hw := hprimal t ht
  have hw1 : ‖w1 t‖ ≤ T * (1 + s) * (‖G0 0‖ + ‖c‖) := by
    have hb := h2 t ht
    have h1 : ‖G0 0‖ + δ * ‖X‖ * ‖c‖ ≤ (1 + s) * (‖G0 0‖ + ‖c‖) := by
      have : δ * ‖X‖ ≤ s := by nlinarith [norm_nonneg X]
      nlinarith [norm_nonneg (G0 0), norm_nonneg c]
    calc ‖w1 t‖ ≤ t * (‖G0 0‖ + δ * ‖X‖ * ‖c‖) := hb
      _ ≤ T * (‖G0 0‖ + δ * ‖X‖ * ‖c‖) := mul_le_mul_of_nonneg_right ht.2 (by positivity)
      _ ≤ T * ((1 + s) * (‖G0 0‖ + ‖c‖)) := mul_le_mul_of_nonneg_left h1 hT
      _ = _ := by ring
  have hres : ‖X (w1 t) - c‖ ≤ (1 + T * s * (1 + s)) * (‖G0 0‖ + ‖c‖) := by
    have h1 : ‖X (w1 t) - c‖ ≤ ‖X‖ * ‖w1 t‖ + ‖c‖ :=
      (norm_sub_le _ _).trans (add_le_add (X.le_opNorm _) le_rfl)
    have h2' : ‖X‖ * ‖w1 t‖ ≤ s * (T * (1 + s) * (‖G0 0‖ + ‖c‖)) :=
      mul_le_mul hX hw1 (norm_nonneg _) hs
    nlinarith [norm_nonneg (G0 0), norm_nonneg c]
  have hdual := gfstab_dual X c hδ hA dl hdl (w0 t) (w1 t)
  have hterm1 : A * ‖X‖ * ‖w1 t - w0 t‖ ≤ A * s * (gfStabConst T s * (ε + δ) * (‖G0 0‖ + ‖c‖)) := by
    refine mul_le_mul (mul_le_mul_of_nonneg_left hX hA) hw (norm_nonneg _) (by positivity)
  have hterm2 : δ * ‖X (w1 t) - c‖ ≤ (ε + δ) * ((1 + T * s * (1 + s)) * (‖G0 0‖ + ‖c‖)) := by
    have hδle : δ ≤ ε + δ := by linarith
    exact mul_le_mul hδle hres (norm_nonneg _) (by positivity)
  linarith

end InParticular

/-- High-probability event `‖G / √p‖ ≤ √α + 2` for `n(p)/p → α > 0` (`opnorm_tail` with `ε = 1`). -/
theorem opnorm_le_sqrt_add_two (nseq : ℕ → ℕ) {α : ℝ} (hα : 0 < α)
    (hr : Tendsto (fun p : ℕ => (nseq p : ℝ) / p) atTop (𝓝 α)) :
    Tendsto (fun p => (Gauss.gaussPi (nseq p * p + p + nseq p + 1)).real
      {x | ∃ v ∈ Gauss.Sph p, (Real.sqrt α + 2) * Real.sqrt p < Gauss.enrm (Gauss.Gv x v)})
      atTop (𝓝 0) := by
  have h := Gauss.opnorm_tail nseq hα hr (ε := 1) zero_lt_one
  have heq : Real.sqrt α + 1 + 1 = Real.sqrt α + 2 := by ring
  simpa only [heq] using h

end FrozenCGMT
