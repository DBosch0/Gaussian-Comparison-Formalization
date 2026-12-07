/-
**`prop:ben-principle` (b), under the paper's hypotheses, with sources.**

`ℓ` convex and `C²` with `ℓ'' ≤ A` (`DLossHyp ℓ' A`), `r` convex and `C²` with `r''` bounded (`ML r' 0 L`), `ψ*` convex with
`ψ*' ∘ ℓ' = id` (the Legendre relation) and quadratic growth (needed for the `L²` formulation), and `C¹` sources that are
Lipschitz in time (zero sources included):
* `gs_unique`: the flow with sources from `0` is unique on `[0, T]` (`ODE_solution_unique`, time-dependent field);
* **`gs_principle_gen`**: it exists, and its path `(w, v, v, −w)` is a saddle point of the BEN functional with sources, with
  value `0` (in the normalisation of `actSrc`); if `ψ*` and `r` are strictly convex, it is the unique saddle point (a.e.);
* `gs_principle`: the same under `ass:ben` (`PsiHyp`), unique for strongly convex `r`.
-/
import FrozenCGMT.BEN.GradFlowH1

open MeasureTheory intervalIntegral RealInnerProductSpace Set
open scoped NNReal

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace FrozenCGMT.BENP

/-- A `c`-convex function with `c ≥ 0` is convex. -/
lemma SC.zero {f f' : ℝ → ℝ} {c : ℝ} (h : SC f f' c) (hc : 0 ≤ c) : SC f f' 0 where
  cont := h.cont
  low a b := by
    have := h.low a b
    have : 0 ≤ c / 2 * (b - a) ^ 2 := by positivity
    simp only [zero_div, zero_mul, add_zero]; linarith
  growth := h.growth

/-- A `c`-convex function with `c > 0` is strictly convex. -/
lemma SC.strictConv {f f' : ℝ → ℝ} {c : ℝ} (h : SC f f' c) (hc : 0 < c) : StrictConv f f' where
  toSC := h.zero hc.le
  strict a b hab := by
    have := h.low a b
    have h2 : c / 2 * (b - a) ^ 2 ≤ 0 := by linarith
    have h3 : (b - a) ^ 2 ≤ 0 := by
      by_contra hn; rw [not_le] at hn; nlinarith [mul_pos (half_pos hc) hn]
    have : b - a = 0 := by nlinarith [sq_nonneg (b - a)]
    linarith

end FrozenCGMT.BENP

namespace FrozenCGMT.BENRow

open FrozenCGMT.BENP

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

local notation "Ew" => EuclideanSpace ℝ κ

/-- **The flow with sources is unique.** -/
theorem gs_unique {X : ι → κ → ℝ} {s A μ L : ℝ} {lp r' : ℝ → ℝ} (H : DLossHyp lp A) (ξ : ι → ℝ) (hs : 0 ≤ s)
    (hX : OpB X s) (hL : 0 ≤ L) (hr : ML r' μ L) {hsL : ι → ℝ → ℝ} {hsR : κ → ℝ → ℝ} {γ γ' : ℝ → Ew}
    (hγ : ∀ t, HasDerivAt γ (-Gs X lp r' ξ hsL hsR t (γ t)) t)
    (hγ' : ∀ t, HasDerivAt γ' (-Gs X lp r' ξ hsL hsR t (γ' t)) t) (h0 : γ 0 = γ' 0) (T : ℝ) :
    EqOn γ γ' (Icc 0 T) := by
  have hA := H.hA
  have hlip : ∀ t, LipschitzWith (A * s ^ 2 + L).toNNReal fun x => -Gs X lp r' ξ hsL hsR t x := fun t => by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [Real.coe_toNNReal _ (by positivity), dist_eq_norm, dist_eq_norm,
      show -Gs X lp r' ξ hsL hsR t x - -Gs X lp r' ξ hsL hsR t y =
        -(Gs X lp r' ξ hsL hsR t x - Gs X lp r' ξ hsL hsR t y) by abel, norm_neg]
    have e : Gs X lp r' ξ hsL hsR t x - Gs X lp r' ξ hsL hsR t y =
        gradF X lp r' (xiT ξ hsL t) x - gradF X lp r' (xiT ξ hsL t) y := by simp only [Gs]; abel
    rw [e]; exact gradF_lip _ hs hX hA hL H.lip hr x y
  exact ODE_solution_unique (v := fun t x => -Gs X lp r' ξ hsL hsR t x) hlip
    (fun t _ => (hγ t).continuousAt.continuousWithinAt) (fun t _ => (hγ t).hasDerivWithinAt)
    (fun t _ => (hγ' t).continuousAt.continuousWithinAt) (fun t _ => (hγ' t).hasDerivWithinAt) h0

/-- **`prop:ben-principle` (b) with sources, under the paper's hypotheses.** -/
theorem gs_principle_gen {X : ι → κ → ℝ} {s A μ L NL NR T : ℝ} {ψ dψ lp r r' : ℝ → ℝ}
    (H : DLossHyp lp A) (hlp : ∀ u, dψ (lp u) = u) (ξ : ι → ℝ)
    (hψ : ∀ i, SC (fun v => ψ v + ξ i * v) (fun v => dψ v + ξ i) 0) (hs : 0 ≤ s)
    (hX : OpB X s) (hμ : 0 ≤ μ) (hL : 0 ≤ L) (hr : ML r' μ L) (hr1 : ContDiff ℝ 1 r') (hrs : SC r r' 0)
    {hsL : ι → ℝ → ℝ} {hsR : κ → ℝ → ℝ} (cL : ∀ i, ContDiff ℝ 1 (hsL i))
    (cR : ∀ j, ContDiff ℝ 1 (hsR j)) (hNL : 0 ≤ NL) (hNR : 0 ≤ NR)
    (lL : ∀ t t', ‖svec hsL t - svec hsL t'‖ ≤ NL * |t - t'|)
    (lR : ∀ t t', ‖svec hsR t - svec hsR t'‖ ≤ NR * |t - t'|) (hT : 0 < T) :
    ∃ γ : ℝ → Ew, γ 0 = 0 ∧ (∀ t, HasDerivAt γ (-Gs X lp r' ξ hsL hsR t (γ t)) t) ∧
      (∀ γ' : ℝ → Ew, γ' 0 = 0 → (∀ t, HasDerivAt γ' (-Gs X lp r' ξ hsL hsR t (γ' t)) t) →
        EqOn γ' γ (Icc 0 T)) ∧
      FlowSrc X (fun i v => dψ v + ξ i) r' hsL hsR T (gsPath X lp r' ξ hsL hsR γ) ∧
      IsSaddleSrc X (fun i v => ψ v + ξ i * v) r hsL hsR T (gsPath X lp r' ξ hsL hsR γ) ∧
      actSrc X (fun i v => ψ v + ξ i * v) r hsL hsR T (gsPath X lp r' ξ hsL hsR γ) = 0 ∧
      ((∀ i, StrictConv (fun v => ψ v + ξ i * v) (fun v => dψ v + ξ i)) → StrictConv r r' →
        ∀ z', IsSaddleSrc X (fun i v => ψ v + ξ i * v) r hsL hsR T z' →
        (∀ j, z'.w j =ᵐ[μT T] (gsPath X lp r' ξ hsL hsR γ).w j) ∧
        (∀ i, z'.v2 i =ᵐ[μT T] (gsPath X lp r' ξ hsL hsR γ).v2 i) ∧
        (∀ i, z'.v1 i =ᵐ[μT T] (gsPath X lp r' ξ hsL hsR γ).v1 i) ∧
        ∀ j, z'.ρ j =ᵐ[μT T] (gsPath X lp r' ξ hsL hsR γ).ρ j) := by
  obtain ⟨γ, h0, hγ⟩ := gs_exists H hlp ξ hs hX hμ hL hr hr1 cL cR hNL hNR lL lR
  have hz := gs_flowSrc H hlp ξ hr1 cL cR h0 hγ hT
  have hhL : ∀ i, MemLp (hsL i) 2 (μT T) := fun i => memLp_cont hT (cL i).continuous.continuousOn
  have hhR : ∀ j, MemLp (hsR j) 2 (μT T) := fun j => memLp_cont hT (cR j).continuous.continuousOn
  obtain ⟨hsad, hval⟩ := ben_saddle_src hψ hrs hhL hhR hT hz
  exact ⟨γ, h0, hγ, fun γ' h0' hγ' => gs_unique H ξ hs hX hL hr hγ' hγ (h0'.trans h0.symm) T, hz, hsad, hval,
    fun hψs hrs' z' hz' => ben_unique_strict_src hψs hrs' hhL hhR hT hz hz'⟩

/-- **`prop:ben-principle` (b) with sources, under `ass:ben`.** -/
theorem gs_principle {X : ι → κ → ℝ} {s A κ' B₃ B₄ μ L NL NR cr T : ℝ} {ψ lp r r' : ℝ → ℝ}
    (H : PsiHyp ψ A κ' B₃ B₄) (hlp : ∀ u, iteratedDeriv 1 ψ (lp u) = u) (ξ : ι → ℝ) (hs : 0 ≤ s)
    (hX : OpB X s) (hμ : 0 ≤ μ) (hL : 0 ≤ L) (hr : ML r' μ L) (hr1 : ContDiff ℝ 1 r') (hrs : SC r r' cr)
    (hcr : 0 ≤ cr) {hsL : ι → ℝ → ℝ} {hsR : κ → ℝ → ℝ} (cL : ∀ i, ContDiff ℝ 1 (hsL i))
    (cR : ∀ j, ContDiff ℝ 1 (hsR j)) (hNL : 0 ≤ NL) (hNR : 0 ≤ NR)
    (lL : ∀ t t', ‖svec hsL t - svec hsL t'‖ ≤ NL * |t - t'|)
    (lR : ∀ t t', ‖svec hsR t - svec hsR t'‖ ≤ NR * |t - t'|) (hT : 0 < T) :
    ∃ γ : ℝ → Ew, γ 0 = 0 ∧ (∀ t, HasDerivAt γ (-Gs X lp r' ξ hsL hsR t (γ t)) t) ∧
      (∀ γ' : ℝ → Ew, γ' 0 = 0 → (∀ t, HasDerivAt γ' (-Gs X lp r' ξ hsL hsR t (γ' t)) t) →
        EqOn γ' γ (Icc 0 T)) ∧
      IsSaddleSrc X (fun i v => ψ v + ξ i * v) r hsL hsR T (gsPath X lp r' ξ hsL hsR γ) ∧
      actSrc X (fun i v => ψ v + ξ i * v) r hsL hsR T (gsPath X lp r' ξ hsL hsR γ) = 0 ∧
      (0 < cr → ∀ z', IsSaddleSrc X (fun i v => ψ v + ξ i * v) r hsL hsR T z' →
        (∀ j, z'.w j =ᵐ[μT T] (gsPath X lp r' ξ hsL hsR γ).w j) ∧
        (∀ i, z'.v2 i =ᵐ[μT T] (gsPath X lp r' ξ hsL hsR γ).v2 i) ∧
        (∀ i, z'.v1 i =ᵐ[μT T] (gsPath X lp r' ξ hsL hsR γ).v1 i) ∧
        ∀ j, z'.ρ j =ᵐ[μT T] (gsPath X lp r' ξ hsL hsR γ).ρ j) := by
  have hA := one_div_pos.2 H.hA
  obtain ⟨γ, h0, hγ, hu, -, hsad, hval, hun⟩ := gs_principle_gen (H.loss hlp) hlp ξ
    (fun i => (H.sc (ξ i)).zero hA.le) hs hX hμ hL hr hr1 (hrs.zero hcr) cL cR hNL hNR lL lR hT
  exact ⟨γ, h0, hγ, hu, hsad, hval, fun hc => hun (fun i => (H.sc (ξ i)).strictConv hA) (hrs.strictConv hc)⟩

end FrozenCGMT.BENRow
