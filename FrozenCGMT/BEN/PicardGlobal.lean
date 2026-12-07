/-
**Global Picard–Lindelöf and Carathéodory ODE existence on `[0, T]` and `ℝ`**, via Banach fixed point
(Bielecki exponential weighting on `C([0, R], E)`).

1. **`caratheodory_existsUnique`**: for `v : ℝ → E → E` globally `K`-Lipschitz in `x` on `[0, T]` and
   with `t ↦ v t (γ t)` integrable on `[0, T]` for every continuous `γ`, there is a unique continuous
   `γ : ℝ → E` solving `γ(t) = x₀ + ∫₀ᵗ v(s, γ(s)) ds` on `[0, T]`.
2. **`picard_global_Icc`** & **`picard_global`**: for `v : ℝ → E → E` continuous in `t` and globally
   `K`-Lipschitz in `x`, there is a unique global `C¹` solution `γ : ℝ → E` with `γ(0) = x₀` and
   `HasDerivAt γ (v t (γ t)) t` for every `t : ℝ`.
3. Applications to the BEN gradient flow with sources `Gs X lp r' ξ hsL hsR`:
   * **`gs_exists_cont`**: global `C¹` solution for merely continuous sources `hsL, hsR` (no `C¹` or
     Lipschitz-in-time assumption).
   * **`galerkin_rate_H1_exists`**, **`galerkin_rate_H1_norm_exists`**: `lem:galerkin` with `H¹(0, T)`
     sources (`BEN/GalerkinH1`), with the flow-existence hypothesis discharged.
   * **`gs_exists_L2`**: unique `H¹(0, T)` Carathéodory solution for `L²(0, T)` sources `hsL, hsR`,
     whose path `gsPathL2` satisfies `FlowSrc` (used in `BEN/PrincipleDomain` for `prop:ben-principle`
     with `L²(0, T)` sources).
-/
import FrozenCGMT.BEN.GalerkinH1
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Topology.ContinuousMap.Compact

open MeasureTheory intervalIntegral RealInnerProductSpace Set Filter Topology
open scoped NNReal

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace FrozenCGMT.BENRow

open FrozenCGMT.BENP

/-! ### Abstract Carathéodory & Picard–Lindelöf global existence -/

section AbstractODE

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Extend a function on `Icc (0 : ℝ) T` continuously to `ℝ` by clamping to `[0, T]`. -/
def clampIcc (T : ℝ) (hT : 0 ≤ T) (t : ℝ) : Icc (0 : ℝ) T :=
  ⟨max 0 (min t T), le_max_left _ _, max_le hT (min_le_right _ _)⟩

lemma continuous_clampIcc {T : ℝ} (hT : 0 ≤ T) : Continuous (clampIcc T hT) :=
  Continuous.subtype_mk (continuous_const.max (continuous_id.min continuous_const)) _

lemma clampIcc_of_mem {T : ℝ} (hT : 0 ≤ T) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    (clampIcc T hT t : ℝ) = t := by
  simp only [clampIcc, min_eq_left ht.2, max_eq_right ht.1]

/-- Weighted evaluation `t ↦ e^{λ t} • u(clamp(t))` of `u ∈ C([0, T], E)`. -/
noncomputable def expEval {T : ℝ} (hT : 0 ≤ T) (lam : ℝ) (u : C(Icc (0 : ℝ) T, E)) (t : ℝ) : E :=
  Real.exp (lam * t) • u (clampIcc T hT t)

lemma continuous_expEval {T : ℝ} (hT : 0 ≤ T) (lam : ℝ) (u : C(Icc (0 : ℝ) T, E)) :
    Continuous (expEval hT lam u) :=
  (Real.continuous_exp.comp (continuous_const.mul continuous_id)).smul
    (u.continuous.comp (continuous_clampIcc hT))

lemma integral_exp_mul {lam t : ℝ} (hlam : lam ≠ 0) :
    ∫ s in (0 : ℝ)..t, Real.exp (lam * s) = (Real.exp (lam * t) - 1) / lam := by
  have hd : ∀ s ∈ uIcc (0 : ℝ) t,
      HasDerivAt (fun x => Real.exp (lam * x) / lam) (Real.exp (lam * s)) s := fun s _ => by
    have h1 : HasDerivAt (fun x => lam * x) lam s := by
      simpa using (hasDerivAt_id s).const_mul lam
    have h2 := (Real.hasDerivAt_exp (lam * s)).comp s h1
    have h3 := h2.div_const lam
    rwa [mul_div_cancel_right₀ _ hlam] at h3
  have hi : IntervalIntegrable (fun s => Real.exp (lam * s)) volume 0 t :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi]
  simp [sub_div]

/-- **Carathéodory global existence & uniqueness on `[0, T]`** via Bielecki-weighted Banach fixed point:
if `v : ℝ → E → E` is globally `K`-Lipschitz in `x` on `[0, T]` and `t ↦ v t (γ t)` is integrable
on `[0, T]` for every continuous `γ : ℝ → E`, then there is a unique continuous `γ : ℝ → E`
satisfying `γ t = x₀ + ∫ s in 0..t, v s (γ s)` for all `t ∈ [0, T]`. -/
theorem caratheodory_existsUnique {T K : ℝ} (hT : 0 ≤ T) (hK : 0 ≤ K) (x₀ : E)
    (v : ℝ → E → E)
    (hlip : ∀ t ∈ Icc (0 : ℝ) T, ∀ x y : E, ‖v t x - v t y‖ ≤ K * ‖x - y‖)
    (hint : ∀ γ : ℝ → E, Continuous γ → IntervalIntegrable (fun t => v t (γ t)) volume 0 T) :
    ∃ γ : ℝ → E, Continuous γ ∧
      (∀ t ∈ Icc (0 : ℝ) T, γ t = x₀ + ∫ s in (0 : ℝ)..t, v s (γ s)) ∧
      (∀ γ' : ℝ → E, ContinuousOn γ' (Icc 0 T) →
        (∀ t ∈ Icc (0 : ℝ) T, γ' t = x₀ + ∫ s in (0 : ℝ)..t, v s (γ' s)) →
        EqOn γ' γ (Icc 0 T)) := by
  set lam : ℝ := 2 * K + 1 with hlam_def
  have hlam : 0 < lam := by linarith
  set q : ℝ≥0 := ⟨K / lam, div_nonneg hK hlam.le⟩
  have hq : q < 1 := by
    change K / lam < 1
    rw [div_lt_one hlam]; linarith
  -- Define the Bielecki-conjugated Picard operator on `C(Icc 0 T, E)`.
  let Ψ : C(Icc (0 : ℝ) T, E) → C(Icc (0 : ℝ) T, E) := fun u =>
    ⟨fun t => Real.exp (-lam * (t : ℝ)) • (x₀ + ∫ s in (0 : ℝ)..(t : ℝ), v s (expEval hT lam u s)),
      by
        have hi := hint (expEval hT lam u) (continuous_expEval hT lam u)
        have hcont : ContinuousOn (fun t : ℝ => ∫ s in (0 : ℝ)..t, v s (expEval hT lam u s)) (Icc 0 T) := by
          have hi' : IntegrableOn (fun t => v t (expEval hT lam u t)) (uIcc 0 T) volume := by
            rw [uIcc_of_le hT]; exact (intervalIntegrable_iff_integrableOn_Icc_of_le hT).1 hi
          have := intervalIntegral.continuousOn_primitive_interval hi'
          rwa [uIcc_of_le hT] at this
        have hc1 : Continuous (fun t : Icc (0 : ℝ) T => Real.exp (-lam * (t : ℝ))) :=
          Real.continuous_exp.comp (continuous_const.mul continuous_subtypeVal)
        have hc2 : Continuous (fun t : Icc (0 : ℝ) T => x₀ + ∫ s in (0 : ℝ)..(t : ℝ), v s (expEval hT lam u s)) :=
          continuous_const.add (hcont.comp_continuous continuous_subtypeVal fun t => t.2)
        exact hc1.smul hc2⟩
  -- `Ψ` is a `q`-contraction in the sup norm on `C(Icc 0 T, E)`.
  have hcon : ContractingWith q Ψ := by
    refine ⟨hq, LipschitzWith.of_dist_le_mul fun u₁ u₂ => ?_⟩
    refine (ContinuousMap.dist_le (mul_nonneg (NNReal.coe_nonneg q) dist_nonneg)).2 fun t => ?_
    have ht0 : 0 ≤ (t : ℝ) := t.2.1
    have htT : (t : ℝ) ≤ T := t.2.2
    have hsub : uIcc (0 : ℝ) (t : ℝ) ⊆ uIcc (0 : ℝ) T := by
      rw [uIcc_of_le ht0, uIcc_of_le hT]; exact Icc_subset_Icc_right htT
    have hi1 : IntervalIntegrable (fun s => v s (expEval hT lam u₁ s)) volume 0 (t : ℝ) :=
      (hint _ (continuous_expEval hT lam u₁)).mono_set hsub
    have hi2 : IntervalIntegrable (fun s => v s (expEval hT lam u₂ s)) volume 0 (t : ℝ) :=
      (hint _ (continuous_expEval hT lam u₂)).mono_set hsub
    have hdiff : Ψ u₁ t - Ψ u₂ t =
        Real.exp (-lam * (t : ℝ)) •
          ∫ s in (0 : ℝ)..(t : ℝ), (v s (expEval hT lam u₁ s) - v s (expEval hT lam u₂ s)) := by
      simp only [Ψ, ContinuousMap.coe_mk]
      rw [← smul_sub, add_sub_add_left_eq_sub, ← intervalIntegral.integral_sub hi1 hi2]
    rw [dist_eq_norm, hdiff, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    have hbound : ‖∫ s in (0 : ℝ)..(t : ℝ), (v s (expEval hT lam u₁ s) - v s (expEval hT lam u₂ s))‖ ≤
        ∫ s in (0 : ℝ)..(t : ℝ), (K * dist u₁ u₂) * Real.exp (lam * s) := by
      refine (intervalIntegral.norm_integral_le_integral_norm ht0).trans ?_
      refine intervalIntegral.integral_mono_on ht0 (hi1.sub hi2).norm
        ((continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))).intervalIntegrable _ _)
        fun s hs => ?_
      have hsT : s ∈ Icc (0 : ℝ) T := ⟨hs.1, hs.2.trans htT⟩
      calc ‖v s (expEval hT lam u₁ s) - v s (expEval hT lam u₂ s)‖
          ≤ K * ‖expEval hT lam u₁ s - expEval hT lam u₂ s‖ := hlip s hsT _ _
        _ = K * (Real.exp (lam * s) * ‖u₁ (clampIcc T hT s) - u₂ (clampIcc T hT s)‖) := by
            simp only [expEval, ← smul_sub, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
        _ ≤ K * (Real.exp (lam * s) * dist u₁ u₂) := by
            gcongr
            rw [← dist_eq_norm]
            exact ContinuousMap.dist_apply_le_dist _
        _ = (K * dist u₁ u₂) * Real.exp (lam * s) := by ring
    have hint_exp : ∫ s in (0 : ℝ)..(t : ℝ), (K * dist u₁ u₂) * Real.exp (lam * s) =
        (K * dist u₁ u₂) * ((Real.exp (lam * (t : ℝ)) - 1) / lam) := by
      rw [intervalIntegral.integral_const_mul, integral_exp_mul hlam.ne']
    calc Real.exp (-lam * (t : ℝ)) *
          ‖∫ s in (0 : ℝ)..(t : ℝ), (v s (expEval hT lam u₁ s) - v s (expEval hT lam u₂ s))‖
        ≤ Real.exp (-lam * (t : ℝ)) * ((K * dist u₁ u₂) * ((Real.exp (lam * (t : ℝ)) - 1) / lam)) := by
          rw [← hint_exp]
          exact mul_le_mul_of_nonneg_left hbound (Real.exp_pos _).le
      _ = (K / lam * dist u₁ u₂) * (1 - Real.exp (-lam * (t : ℝ))) := by
          have hexp : Real.exp (-lam * (t : ℝ)) * Real.exp (lam * (t : ℝ)) = 1 := by
            rw [← Real.exp_add]; simp
          calc Real.exp (-lam * (t : ℝ)) * (K * dist u₁ u₂ * ((Real.exp (lam * (t : ℝ)) - 1) / lam))
              = (K / lam * dist u₁ u₂) * (Real.exp (-lam * (t : ℝ)) * Real.exp (lam * (t : ℝ)) -
                  Real.exp (-lam * (t : ℝ))) := by ring
            _ = (K / lam * dist u₁ u₂) * (1 - Real.exp (-lam * (t : ℝ))) := by rw [hexp]
      _ ≤ (q : ℝ) * dist u₁ u₂ := by
          have h1 : 1 - Real.exp (-lam * (t : ℝ)) ≤ 1 := by linarith [Real.exp_pos (-lam * (t : ℝ))]
          have h2 : 0 ≤ K / lam * dist u₁ u₂ := mul_nonneg (div_nonneg hK hlam.le) dist_nonneg
          calc (K / lam * dist u₁ u₂) * (1 - Real.exp (-lam * (t : ℝ)))
              ≤ (K / lam * dist u₁ u₂) * 1 := mul_le_mul_of_nonneg_left h1 h2
            _ = (q : ℝ) * dist u₁ u₂ := by rw [mul_one]; rfl
  -- Banach fixed point!
  let u₀ : C(Icc (0 : ℝ) T, E) := ContinuousMap.const _ x₀
  let u : C(Icc (0 : ℝ) T, E) := hcon.fixedPoint Ψ
  have hu : Ψ u = u := hcon.fixedPoint_isFixedPt
  refine ⟨expEval hT lam u, continuous_expEval hT lam u, fun t ht => ?_, fun γ' hc' hγ' => ?_⟩
  · have hpt := congrFun (congrArg DFunLike.coe hu) ⟨t, ht⟩
    simp only [Ψ, ContinuousMap.coe_mk] at hpt
    have hcl : clampIcc T hT t = ⟨t, ht⟩ := Subtype.ext (clampIcc_of_mem hT ht)
    simp only [expEval, hcl]
    rw [← hpt, smul_smul, ← Real.exp_add]
    simp only [neg_mul, add_neg_cancel, Real.exp_zero, one_smul]
    rfl
  · -- Uniqueness: `u' t = e^{-λ t} • γ' t` is also a fixed point of `Ψ`.
    let u' : C(Icc (0 : ℝ) T, E) :=
      ⟨fun t => Real.exp (-lam * (t : ℝ)) • γ' (t : ℝ),
        (Real.continuous_exp.comp (continuous_const.mul continuous_subtypeVal)).smul
          (hc'.comp_continuous continuous_subtypeVal fun t => t.2)⟩
    have heval : ∀ s ∈ Icc (0 : ℝ) T, expEval hT lam u' s = γ' s := fun s hs => by
      have hcl : clampIcc T hT s = ⟨s, hs⟩ := Subtype.ext (clampIcc_of_mem hT hs)
      simp only [expEval, hcl, u', ContinuousMap.coe_mk, smul_smul, ← Real.exp_add]
      simp
    have hfp' : Function.IsFixedPt Ψ u' := by
      ext t
      simp only [Ψ, ContinuousMap.coe_mk, u']
      congr 1
      have hcongr : ∫ s in (0 : ℝ)..(t : ℝ), v s (expEval hT lam u' s) =
          ∫ s in (0 : ℝ)..(t : ℝ), v s (γ' s) :=
        intervalIntegral.integral_congr fun s hs => by
          rw [uIcc_of_le t.2.1] at hs
          rw [heval s ⟨hs.1, hs.2.trans t.2.2⟩]
      rw [hcongr, ← hγ' (t : ℝ) t.2]
    have heq : u' = u := hcon.fixedPoint_unique hfp'
    intro t ht
    rw [← heval t ht, heq]

/-- Joint continuity from continuity in `t` and uniform Lipschitzness in `x`. -/
lemma continuous_comp_of_lip {K : ℝ} (hK : 0 ≤ K) {v : ℝ → E → E}
    (hvt : ∀ x, Continuous (fun t => v t x))
    (hlip : ∀ t x y, ‖v t x - v t y‖ ≤ K * ‖x - y‖)
    {γ : ℝ → E} (hγ : Continuous γ) :
    Continuous (fun t => v t (γ t)) := by
  rw [continuous_iff_continuousAt]
  intro t₀
  rw [Metric.continuousAt_iff]
  intro ε hε
  have h1 := Metric.continuousAt_iff.1 ((hvt (γ t₀)).continuousAt (x := t₀)) (ε / 2) (half_pos hε)
  obtain ⟨δ₁, hδ₁, h1⟩ := h1
  have h2 := Metric.continuousAt_iff.1 (hγ.continuousAt (x := t₀)) (ε / (2 * (K + 1))) (by positivity)
  obtain ⟨δ₂, hδ₂, h2⟩ := h2
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun t ht => ?_⟩
  have ht1 : dist t t₀ < δ₁ := lt_of_lt_of_le ht (min_le_left _ _)
  have ht2 : dist t t₀ < δ₂ := lt_of_lt_of_le ht (min_le_right _ _)
  calc dist (v t (γ t)) (v t₀ (γ t₀))
      ≤ dist (v t (γ t)) (v t (γ t₀)) + dist (v t (γ t₀)) (v t₀ (γ t₀)) := dist_triangle _ _ _
    _ = ‖v t (γ t) - v t (γ t₀)‖ + dist (v t (γ t₀)) (v t₀ (γ t₀)) := by rw [dist_eq_norm]
    _ ≤ K * ‖γ t - γ t₀‖ + dist (v t (γ t₀)) (v t₀ (γ t₀)) := add_le_add_left (hlip t _ _) _
    _ < K * (ε / (2 * (K + 1))) + ε / 2 := by
        have hlt2 : ‖γ t - γ t₀‖ < ε / (2 * (K + 1)) := by rw [← dist_eq_norm]; exact h2 ht2
        have hmul : K * ‖γ t - γ t₀‖ ≤ K * (ε / (2 * (K + 1))) :=
          mul_le_mul_of_nonneg_left hlt2.le hK
        have hlt1 := h1 ht1
        linarith
    _ ≤ ε / 2 + ε / 2 := by
        have : K * (ε / (2 * (K + 1))) ≤ ε / 2 := by
          rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith
        linarith
    _ = ε := add_halves ε

/-- **Global Picard–Lindelöf on `[0, R]`**: `γ 0 = x₀`, `HasDerivWithinAt γ (v t (γ t)) (Icc 0 R) t`
for `t ∈ [0, R]`, and `HasDerivAt γ (v t (γ t)) t` on `(0, R)`. -/
lemma picard_global_Icc {R K : ℝ} (hR : 0 ≤ R) (hK : 0 ≤ K) (x₀ : E) (v : ℝ → E → E)
    (hvt : ∀ x, Continuous (fun t => v t x))
    (hlip : ∀ t x y, ‖v t x - v t y‖ ≤ K * ‖x - y‖) :
    ∃ γ : ℝ → E, Continuous γ ∧ γ 0 = x₀ ∧
      (∀ t ∈ Icc (0 : ℝ) R, γ t = x₀ + ∫ s in (0 : ℝ)..t, v s (γ s)) ∧
      (∀ t ∈ Icc (0 : ℝ) R, HasDerivWithinAt γ (v t (γ t)) (Icc 0 R) t) ∧
      (∀ t ∈ Ioo (0 : ℝ) R, HasDerivAt γ (v t (γ t)) t) := by
  obtain ⟨γ, hc, heq, _⟩ := caratheodory_existsUnique hR hK x₀ v
    (fun t _ x y => hlip t x y)
    (fun g hg => (continuous_comp_of_lip hK hvt hlip hg).intervalIntegrable _ _)
  have hvc : Continuous (fun s => v s (γ s)) := continuous_comp_of_lip hK hvt hlip hc
  have hdw : ∀ t ∈ Icc (0 : ℝ) R, HasDerivWithinAt γ (v t (γ t)) (Icc 0 R) t := fun t ht => by
    have hd : HasDerivAt (fun x => x₀ + ∫ s in (0 : ℝ)..x, v s (γ s)) (v t (γ t)) t := by
      simpa using (intervalIntegral.integral_hasDerivAt_right
        (hvc.intervalIntegrable _ _) (hvc.stronglyMeasurableAtFilter volume (𝓝 t))
        hvc.continuousAt).const_add x₀
    exact hd.hasDerivWithinAt.congr heq (heq t ht)
  have hda : ∀ t ∈ Ioo (0 : ℝ) R, HasDerivAt γ (v t (γ t)) t := fun t ht =>
    (hdw t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  refine ⟨γ, hc, ?_, heq, hdw, hda⟩
  simpa using heq 0 ⟨le_rfl, hR⟩

/-- **Global Picard–Lindelöf on `ℝ`**: if `v : ℝ → E → E` is continuous in `t` and globally
`K`-Lipschitz in `x`, then there is a unique `γ : ℝ → E` with `γ 0 = x₀` and
`∀ t, HasDerivAt γ (v t (γ t)) t`. -/
theorem picard_global {K : ℝ} (hK : 0 ≤ K) (x₀ : E) (v : ℝ → E → E)
    (hvt : ∀ x, Continuous (fun t => v t x))
    (hlip : ∀ t x y, ‖v t x - v t y‖ ≤ K * ‖x - y‖) :
    ∃ γ : ℝ → E, γ 0 = x₀ ∧ (∀ t : ℝ, HasDerivAt γ (v t (γ t)) t) := by
  -- For each `n : ℕ`, solve forward on `[0, n]` and backward on `[-n, 0]`.
  have hexP : ∀ n : ℕ, ∃ γ : ℝ → E, Continuous γ ∧ γ 0 = x₀ ∧
      (∀ t ∈ Icc (0 : ℝ) n, γ t = x₀ + ∫ s in (0 : ℝ)..t, v s (γ s)) ∧
      (∀ t ∈ Icc (0 : ℝ) n, HasDerivWithinAt γ (v t (γ t)) (Icc 0 n) t) ∧
      (∀ t ∈ Ioo (0 : ℝ) n, HasDerivAt γ (v t (γ t)) t) := fun n =>
    picard_global_Icc (Nat.cast_nonneg n) hK x₀ v hvt hlip
  let vNeg : ℝ → E → E := fun t x => -v (-t) x
  have hvtN : ∀ x, Continuous (fun t => vNeg t x) := fun x =>
    ((hvt x).comp continuous_neg).neg
  have hlipN : ∀ t x y, ‖vNeg t x - vNeg t y‖ ≤ K * ‖x - y‖ := fun t x y => by
    simp only [vNeg, neg_sub_neg]
    rw [norm_sub_rev]
    exact hlip (-t) x y
  have hexN : ∀ n : ℕ, ∃ γ : ℝ → E, Continuous γ ∧ γ 0 = x₀ ∧
      (∀ t ∈ Icc (0 : ℝ) n, γ t = x₀ + ∫ s in (0 : ℝ)..t, vNeg s (γ s)) ∧
      (∀ t ∈ Icc (0 : ℝ) n, HasDerivWithinAt γ (vNeg t (γ t)) (Icc 0 n) t) ∧
      (∀ t ∈ Ioo (0 : ℝ) n, HasDerivAt γ (vNeg t (γ t)) t) := fun n =>
    picard_global_Icc (Nat.cast_nonneg n) hK x₀ vNeg hvtN hlipN
  choose γP hcP h0P heqP hdwP hdaP using hexP
  choose γN hcN h0N heqN hdwN hdaN using hexN
  -- Consistency: for `m ≤ n`, `γP m = γP n` on `[0, m]` and `γN m = γN n` on `[0, m]`.
  have hconP : ∀ {m n : ℕ}, m ≤ n → ∀ t ∈ Icc (0 : ℝ) m, γP m t = γP n t := by
    intro m n hmn
    obtain ⟨_, _, _, huniq⟩ := caratheodory_existsUnique (Nat.cast_nonneg m) hK x₀ v
      (fun t _ x y => hlip t x y)
      (fun g hg => (continuous_comp_of_lip hK hvt hlip hg).intervalIntegrable _ _)
    have hmnR : (m : ℝ) ≤ n := Nat.cast_le.2 hmn
    have hm := huniq (γP m) (hcP m).continuousOn (heqP m)
    have hn := huniq (γP n) (hcP n).continuousOn (fun t ht => heqP n t ⟨ht.1, ht.2.trans hmnR⟩)
    intro t ht
    exact (hm ht).trans (hn ht).symm
  have hconN : ∀ {m n : ℕ}, m ≤ n → ∀ t ∈ Icc (0 : ℝ) m, γN m t = γN n t := by
    intro m n hmn
    obtain ⟨_, _, _, huniq⟩ := caratheodory_existsUnique (Nat.cast_nonneg m) hK x₀ vNeg
      (fun t _ x y => hlipN t x y)
      (fun g hg => (continuous_comp_of_lip hK hvtN hlipN hg).intervalIntegrable _ _)
    have hmnR : (m : ℝ) ≤ n := Nat.cast_le.2 hmn
    have hm := huniq (γN m) (hcN m).continuousOn (heqN m)
    have hn := huniq (γN n) (hcN n).continuousOn (fun t ht => heqN n t ⟨ht.1, ht.2.trans hmnR⟩)
    intro t ht
    exact (hm ht).trans (hn ht).symm
  -- Assemble the global solution `γ` on `ℝ`.
  let γ : ℝ → E := fun t => if 0 ≤ t then γP (Nat.ceil t + 1) t else γN (Nat.ceil (-t) + 1) (-t)
  have hγ_pos : ∀ {n : ℕ} {t : ℝ}, 0 ≤ t → t ≤ n → γ t = γP n t := by
    intro n t ht0 htn
    have : γ t = γP (Nat.ceil t + 1) t := by simp [γ, ht0]
    rw [this]
    set m := Nat.ceil t + 1
    have htm : t ≤ m := (Nat.le_ceil t).trans (by exact_mod_cast Nat.le_succ _)
    rcases le_total m n with hmn | hnm
    · exact hconP hmn t ⟨ht0, htm⟩
    · exact (hconP hnm t ⟨ht0, htn⟩).symm
  have hγ_neg : ∀ {n : ℕ} {t : ℝ}, t ≤ 0 → -t ≤ n → γ t = γN n (-t) := by
    intro n t ht0 htn
    by_cases h0 : t = 0
    · subst h0
      have : γ 0 = γP (Nat.ceil (0 : ℝ) + 1) 0 := by simp [γ]
      rw [this, neg_zero, h0P, h0N]
    · have hnot : ¬ (0 ≤ t) := not_le.2 (lt_of_le_of_ne ht0 h0)
      have : γ t = γN (Nat.ceil (-t) + 1) (-t) := by simp [γ, hnot]
      rw [this]
      set m := Nat.ceil (-t) + 1
      have htm : -t ≤ m := (Nat.le_ceil (-t)).trans (by exact_mod_cast Nat.le_succ _)
      rcases le_total m n with hmn | hnm
      · exact hconN hmn (-t) ⟨neg_nonneg.2 ht0, htm⟩
      · exact (hconN hnm (-t) ⟨neg_nonneg.2 ht0, htn⟩).symm
  refine ⟨γ, ?_, fun t => ?_⟩
  · exact (hγ_pos (n := 1) le_rfl (by norm_num)).trans (h0P 1)
  · rcases lt_trichotomy t 0 with ht | rfl | ht
    · -- `t < 0`: agree with `s ↦ γN n (-s)` on `(-n, 0)`.
      set n := Nat.ceil (-t) + 2
      have htn : -t < n := lt_of_le_of_lt (Nat.le_ceil (-t)) (by exact_mod_cast Nat.lt_add_of_pos_right (by norm_num : 0 < 2))
      have hd1 : HasDerivAt (fun s => γN n (-s)) (v t (γN n (-t))) t := by
        have h1 := hdaN n (-t) ⟨neg_pos.2 ht, htn⟩
        have h2 := h1.scomp t (hasDerivAt_neg t)
        simpa [vNeg, neg_neg, Function.comp_def] using h2
      have hev : γ =ᶠ[𝓝 t] fun s => γN n (-s) := by
        filter_upwards [Ioo_mem_nhds (by linarith : -(n : ℝ) < t) ht] with s hs
        exact hγ_neg hs.2.le (by linarith [hs.1])
      rw [hγ_neg ht.le htn.le]
      exact hd1.congr_of_eventuallyEq hev
    · -- `t = 0`: combine right derivative (`Icc 0 1`) and left derivative (`Icc (-1) 0`).
      have h0eq : γ 0 = x₀ := (hγ_pos (n := 1) le_rfl (by norm_num)).trans (h0P 1)
      have hdR : HasDerivWithinAt γ (v 0 (γ 0)) (Ici (0 : ℝ)) 0 := by
        have h1 := hdwP 1 0 ⟨le_rfl, by norm_num⟩
        rw [h0P 1, ← h0eq] at h1
        have h2 : HasDerivWithinAt γ (v 0 (γ 0)) (Icc (0 : ℝ) 1) 0 :=
          h1.congr (fun s hs => hγ_pos hs.1 hs.2) (hγ_pos le_rfl (by norm_num))
        exact h2.mono_of_mem_nhdsWithin (Icc_mem_nhdsGE (by norm_num : (0 : ℝ) < 1))
      have hdL : HasDerivWithinAt γ (v 0 (γ 0)) (Iic (0 : ℝ)) 0 := by
        have h1 := hdwN 1 0 ⟨le_rfl, by norm_num⟩
        have hneg : HasDerivWithinAt (fun s : ℝ => -s) (-1) (Icc (-1 : ℝ) 0) 0 :=
          (hasDerivAt_neg (0 : ℝ)).hasDerivWithinAt
        have hmaps : MapsTo (fun s : ℝ => -s) (Icc (-1 : ℝ) 0) (Icc (0 : ℝ) (1 : ℕ)) :=
          fun s hs => ⟨by linarith [hs.2], by norm_num; linarith [hs.1]⟩
        have hcomp := h1.hasFDerivWithinAt.comp_hasDerivWithinAt (0 : ℝ) hneg hmaps
        simp only [Function.comp_def, neg_zero, ContinuousLinearMap.toSpanSingleton_apply,
          vNeg, neg_smul, one_smul, neg_neg, h0N 1, ← h0eq] at hcomp
        have h2 : HasDerivWithinAt γ (v 0 (γ 0)) (Icc (-1 : ℝ) 0) 0 :=
          hcomp.congr (fun s hs => hγ_neg hs.2 (by norm_num; linarith [hs.1]))
            (hγ_neg le_rfl (by norm_num))
        exact h2.mono_of_mem_nhdsWithin (Icc_mem_nhdsLE (by norm_num : (-1 : ℝ) < 0))
      rw [← hasDerivWithinAt_univ, ← Iic_union_Ici (a := (0 : ℝ))]
      exact hdL.union hdR
    · -- `t > 0`: agree with `γP n` on `(0, n)`.
      set n := Nat.ceil t + 2
      have htn : t < n := lt_of_le_of_lt (Nat.le_ceil t) (by exact_mod_cast Nat.lt_add_of_pos_right (by norm_num : 0 < 2))
      have hd1 := hdaP n t ⟨ht, htn⟩
      have hev : γ =ᶠ[𝓝 t] γP n := by
        filter_upwards [Ioo_mem_nhds ht htn] with s hs
        exact hγ_pos hs.1.le hs.2.le
      rw [hγ_pos ht.le htn.le]
      exact hd1.congr_of_eventuallyEq hev

end AbstractODE

/-! ### Applications to BEN gradient flow with continuous (`H¹`) and `L²(0, T)` sources -/

section BENFlow

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

local notation "Ew" => EuclideanSpace ℝ κ

lemma DLossHyp.continuous {lp : ℝ → ℝ} {A : ℝ} (H : DLossHyp lp A) : Continuous lp :=
  (LipschitzWith.of_dist_le_mul (K := A.toNNReal) fun x y => by
    rw [Real.coe_toNNReal _ H.hA, Real.dist_eq, Real.dist_eq]
    exact H.lip x y).continuous

/-- **Global `C¹` existence of the BEN gradient flow for merely continuous sources**
(removing the `C¹` and global-Lipschitz-in-time assumptions of `gs_exists`). -/
theorem gs_exists_cont {X : ι → κ → ℝ} {s A μ L : ℝ} {dψ lp r' : ℝ → ℝ}
    (H : DLossHyp lp A) (hlp : ∀ u, dψ (lp u) = u) (ξ : ι → ℝ) (hs : 0 ≤ s) (hX : OpB X s)
    (hL : 0 ≤ L) (hr : ML r' μ L) {hsL : ι → ℝ → ℝ} {hsR : κ → ℝ → ℝ}
    (cL : ∀ i, Continuous (hsL i)) (cR : ∀ j, Continuous (hsR j)) :
    ∃ γ : ℝ → Ew, γ 0 = 0 ∧ (∀ t, HasDerivAt γ (-Gs X lp r' ξ hsL hsR t (γ t)) t) := by
  have hK : 0 ≤ A * s ^ 2 + L := by have := H.hA; positivity
  refine picard_global hK 0 (fun t x => -Gs X lp r' ξ hsL hsR t x) (fun x => ?_) (fun t x y => ?_)
  · -- `t ↦ -Gs ... t x` is continuous
    have hGs : Continuous (fun t => Gs X lp r' ξ hsL hsR t x) := by
      have h1 : Continuous (fun t => (WithLp.toLp 2 (fun j => ∑ i, X i j *
          lp ((∑ k, X i k * x k) - ξ i + hsL i t) + r' (x j)) : Ew)) := by
        refine (EuclideanSpace.equiv κ ℝ).symm.continuous.comp (continuous_pi fun j => ?_)
        exact (continuous_finsetSum _ fun i _ => continuous_const.mul
          (H.continuous.comp (continuous_const.add (cL i)))).add continuous_const
      have h2 : Continuous (svec hsR) := svec_continuous cR
      convert h1.add h2 using 1
      ext t j
      simp only [Gs, gradF, dualV, xiT, svec, PiLp.add_apply, PiLp.toLp_apply]
      congr 1; congr 1
      exact Finset.sum_congr rfl fun i _ => by congr 2; ring
    exact hGs.neg
  · rw [show -Gs X lp r' ξ hsL hsR t x - -Gs X lp r' ξ hsL hsR t y =
      -(Gs X lp r' ξ hsL hsR t x - Gs X lp r' ξ hsL hsR t y) by abel, norm_neg]
    exact Gs_lipx H hlp ξ hs hX hL hr t x y

/-- **`lem:galerkin` with `H¹(0, T)` sources, with flow existence proved** (discharging the flow
hypothesis of `galerkin_rate_H1`). -/
theorem galerkin_rate_H1_exists {Kg : ℕ} {X : ι → κ → ℝ} {s A κ' B₃ B₄ μ L T G0 dL dR : ℝ}
    {ψ lp r' : ℝ → ℝ}
    (H : PsiHyp ψ A κ' B₃ B₄) (hlp : ∀ u, iteratedDeriv 1 ψ (lp u) = u) (ξ : ι → ℝ) (hs : 0 ≤ s)
    (hX : OpB X s) (hμ : 0 < μ) (hL : 0 < L) (hψ : ML (iteratedDeriv 1 ψ) μ L) (hr : ML r' μ L)
    (hr1 : ContDiff ℝ 1 r') {hsL dhL : ι → ℝ → ℝ} {hsR dhR : κ → ℝ → ℝ}
    (cL : ∀ i, Continuous (hsL i)) (cR : ∀ j, Continuous (hsR j))
    (mL : ∀ i, MemLp (dhL i) 2 (μT T)) (mR : ∀ j, MemLp (dhR j) 2 (μT T))
    (eL : ∀ i, ∀ t ∈ Icc 0 T, hsL i t = hsL i 0 + ∫ u in (0:ℝ)..t, dhL i u)
    (eR : ∀ j, ∀ t ∈ Icc 0 T, hsR j t = hsR j 0 + ∫ u in (0:ℝ)..t, dhR j u)
    (hT : 0 < T) (hK : 1 ≤ Kg) (hp : 0 < Fintype.card κ)
    (hG0 : ‖Gs X lp r' ξ hsL hsR 0 0‖ ^ 2 ≤ G0 * Fintype.card κ)
    (hdL : ∑ i, ∫ t in (0:ℝ)..T, dhL i t ^ 2 ≤ dL * Fintype.card κ)
    (hdR : ∑ j, ∫ t in (0:ℝ)..T, dhR j t ^ 2 ≤ dR * Fintype.card κ)
    {gR : EuclideanSpace ℝ (Fin Kg ⊕ Fin Kg) → EuclideanSpace ℝ (Fin Kg ⊕ Fin Kg)} (hR : RPair T gR r')
    {yL : ι → EuclideanSpace ℝ (Fin Kg ⊕ Fin Kg)} {yR : κ → EuclideanSpace ℝ (Fin Kg ⊕ Fin Kg)}
    (hcL : ∀ i, (∑ j, X i j • yR j) + gL ψ T (ξ i) (yL i) + bLs T (hsL i) (cL i) = 0)
    (hcR : ∀ j, (∑ i, X i j • yL i) + gR (yR j) + bRs hT (hsR j) (cR j) = 0) :
    ∃ γ : ℝ → Ew, γ 0 = 0 ∧ (∀ t, HasDerivAt γ (-Gs X lp r' ξ hsL hsR t (γ t)) t) ∧
      FlowSrc X (fun i v => iteratedDeriv 1 ψ v + ξ i) r' hsL hsR T (gsPath X lp r' ξ hsL hsR γ) ∧
      ∫ t in (0:ℝ)..T, ((cpath T yL yR).sub (gsPath X lp r' ξ hsL hsR γ)).sq t ≤
        (2 * ((L + s) ^ 2 / μ ^ 2) + 2) *
          (T ^ 2 * (C1norm G0 dL dR A s L T * Fintype.card κ) / ((2 * Kg - 1) * (2 * Kg + 1))) ∧
      ∑ j, ((cpath T yL yR).w j T - γ T j) ^ 2 ≤
        (L + s) ^ 2 / (2 * μ) *
          (T ^ 2 * (C1norm G0 dL dR A s L T * Fintype.card κ) / ((2 * Kg - 1) * (2 * Kg + 1))) := by
  obtain ⟨γ, h0, hγ⟩ := gs_exists_cont (H.loss hlp) hlp ξ hs hX hL.le hr cL cR
  obtain ⟨hfl, h1, h2⟩ := galerkin_rate_H1 H hlp ξ hs hX hμ hL hψ hr hr1 cL cR mL mR eL eR
    hT hK hp hG0 hdL hdR hR hcL hcR h0 hγ
  exact ⟨γ, h0, hγ, hfl, h1, h2⟩

/-- **Normalized `lem:galerkin` with `H¹(0, T)` sources, with flow existence proved** (discharging the
flow hypothesis of `galerkin_rate_H1_norm`). -/
theorem galerkin_rate_H1_norm_exists {Kg : ℕ} {X : ι → κ → ℝ} {s A κ' B₃ B₄ μ L T G0 dL dR α : ℝ}
    {ψ lp r' : ℝ → ℝ}
    (H : PsiHyp ψ A κ' B₃ B₄) (hlp : ∀ u, iteratedDeriv 1 ψ (lp u) = u) (ξ : ι → ℝ) (hs : 0 ≤ s)
    (hX : OpB X s) (hμ : 0 < μ) (hL : 0 < L) (hψ : ML (iteratedDeriv 1 ψ) μ L) (hr : ML r' μ L)
    (hr1 : ContDiff ℝ 1 r') {hsL dhL : ι → ℝ → ℝ} {hsR dhR : κ → ℝ → ℝ}
    (cL : ∀ i, Continuous (hsL i)) (cR : ∀ j, Continuous (hsR j))
    (mL : ∀ i, MemLp (dhL i) 2 (μT T)) (mR : ∀ j, MemLp (dhR j) 2 (μT T))
    (eL : ∀ i, ∀ t ∈ Icc 0 T, hsL i t = hsL i 0 + ∫ u in (0:ℝ)..t, dhL i u)
    (eR : ∀ j, ∀ t ∈ Icc 0 T, hsR j t = hsR j 0 + ∫ u in (0:ℝ)..t, dhR j u)
    (hT : 0 < T) (hK : 1 ≤ Kg) (hp : 0 < Fintype.card κ) (hα : 0 < α)
    (hnp : (Fintype.card ι : ℝ) = α * Fintype.card κ) (hG0n : 0 ≤ G0) (hdLn : 0 ≤ dL) (hdRn : 0 ≤ dR)
    (hG0 : ‖Gs X lp r' ξ hsL hsR 0 0‖ ^ 2 ≤ G0 * Fintype.card κ)
    (hdL : ∑ i, ∫ t in (0:ℝ)..T, dhL i t ^ 2 ≤ dL * Fintype.card κ)
    (hdR : ∑ j, ∫ t in (0:ℝ)..T, dhR j t ^ 2 ≤ dR * Fintype.card κ)
    {gR : EuclideanSpace ℝ (Fin Kg ⊕ Fin Kg) → EuclideanSpace ℝ (Fin Kg ⊕ Fin Kg)} (hR : RPair T gR r')
    {yL : ι → EuclideanSpace ℝ (Fin Kg ⊕ Fin Kg)} {yR : κ → EuclideanSpace ℝ (Fin Kg ⊕ Fin Kg)}
    (hcL : ∀ i, (∑ j, X i j • yR j) + gL ψ T (ξ i) (yL i) + bLs T (hsL i) (cL i) = 0)
    (hcR : ∀ j, (∑ i, X i j • yL i) + gR (yR j) + bRs hT (hsR j) (cR j) = 0) :
    ∃ γ : ℝ → Ew, γ 0 = 0 ∧ (∀ t, HasDerivAt γ (-Gs X lp r' ξ hsL hsR t (γ t)) t) ∧
      let Cp := α⁻¹ * ((2 * ((L + s) ^ 2 / μ ^ 2) + 2) * (T ^ 2 * C1norm G0 dL dR A s L T))
      let Ce := α⁻¹ * ((L + s) ^ 2 / (2 * μ) * (T ^ 2 * C1norm G0 dL dR A s L T))
      (Fintype.card ι : ℝ)⁻¹ * (∫ t in (0:ℝ)..T, ((cpath T yL yR).sub (gsPath X lp r' ξ hsL hsR γ)).sq t) ≤
          Cp / ((2 * Kg - 1) * (2 * Kg + 1)) ∧
        (Fintype.card ι : ℝ)⁻¹ * (∑ j, ((cpath T yL yR).w j T - γ T j) ^ 2) ≤ Ce / ((2 * Kg - 1) * (2 * Kg + 1)) ∧
        Real.sqrt ((Fintype.card ι : ℝ)⁻¹ *
            (∫ t in (0:ℝ)..T, ((cpath T yL yR).sub (gsPath X lp r' ξ hsL hsR γ)).sq t)) ≤ Real.sqrt Cp / Kg ∧
        Real.sqrt ((Fintype.card ι : ℝ)⁻¹ * (∑ j, ((cpath T yL yR).w j T - γ T j) ^ 2)) ≤ Real.sqrt Ce / Kg := by
  obtain ⟨γ, h0, hγ⟩ := gs_exists_cont (H.loss hlp) hlp ξ hs hX hL.le hr cL cR
  exact ⟨γ, h0, hγ, galerkin_rate_H1_norm H hlp ξ hs hX hμ hL hψ hr hr1 cL cR mL mR eL eR
    hT hK hp hα hnp hG0n hdLn hdRn hG0 hdL hdR hR hcL hcR h0 hγ⟩

/-! ### Carathéodory `H¹(0, T)` flow for `L²(0, T)` sources -/

/-- The BEN path built from a Carathéodory `H¹(0, T)` flow `γ` with `L²(0, T)` sources.
Its `w`-component is `prim a` (which agrees with `γ` on `[0, T]`), `ρ = -w`, and `v₁ = v₂`. -/
noncomputable def gsPathL2 (X : ι → κ → ℝ) (lp r' : ℝ → ℝ) (ξ : ι → ℝ)
    (hsL : ι → ℝ → ℝ) (hsR : κ → ℝ → ℝ) (γ : ℝ → Ew) : Path ι κ where
  a j t := -(Gs X lp r' ξ hsL hsR t (γ t)) j
  v2 i t := lp ((∑ j, X i j * prim (fun s => -(Gs X lp r' ξ hsL hsR s (γ s)) j) t) - ξ i + hsL i t)
  v1 i t := lp ((∑ j, X i j * prim (fun s => -(Gs X lp r' ξ hsL hsR s (γ s)) j) t) - ξ i + hsL i t)
  ρ j t := -prim (fun s => -(Gs X lp r' ξ hsL hsR s (γ s)) j) t

lemma memLp_Gs_of_L2 {X : ι → κ → ℝ} {s A μ L T : ℝ} {lp r' : ℝ → ℝ}
    (H : DLossHyp lp A) (ξ : ι → ℝ) (hs : 0 ≤ s) (hX : OpB X s)
    (hL : 0 ≤ L) (hr : ML r' μ L) (hT : 0 < T)
    {hsL : ι → ℝ → ℝ} {hsR : κ → ℝ → ℝ}
    (hhL : ∀ i, MemLp (hsL i) 2 (μT T)) (hhR : ∀ j, MemLp (hsR j) 2 (μT T))
    {γ : ℝ → Ew} (hγ : Continuous γ) :
    MemLp (fun t => -Gs X lp r' ξ hsL hsR t (γ t)) 2 (μT T) := by
  have hA := H.hA
  have hcoord : ∀ j, MemLp (fun t => -(Gs X lp r' ξ hsL hsR t (γ t)) j) 2 (μT T) := fun j => by
    have hterm : ∀ i, MemLp (fun t => X i j * lp ((∑ k, X i k * γ t k) - ξ i + hsL i t)) 2 (μT T) := fun i => by
      have harg : MemLp (fun t => (∑ k, X i k * γ t k) - ξ i + hsL i t) 2 (μT T) := by
        have hc : Continuous (fun t => (∑ k, X i k * γ t k) - ξ i) :=
          (continuous_finsetSum _ fun k _ => continuous_const.mul ((EuclideanSpace.proj k).continuous.comp hγ)).sub
            continuous_const
        exact (memLp_cont hT hc.continuousOn).add (hhL i)
      have hlp_m : MemLp (fun t => lp ((∑ k, X i k * γ t k) - ξ i + hsL i t)) 2 (μT T) := by
        have hdom : MemLp (fun t => |lp 0| + A * |(∑ k, X i k * γ t k) - ξ i + hsL i t|) 2 (μT T) :=
          (memLp_const _).add (harg.norm.const_mul A)
        refine hdom.mono' (H.continuous.comp_aestronglyMeasurable harg.aestronglyMeasurable) ?_
        filter_upwards with t
        rw [Real.norm_eq_abs]
        have := H.lip ((∑ k, X i k * γ t k) - ξ i + hsL i t) 0
        rw [sub_zero] at this
        have htri : |lp ((∑ k, X i k * γ t k) - ξ i + hsL i t)| - |lp 0| ≤
            |lp ((∑ k, X i k * γ t k) - ξ i + hsL i t) - lp 0| := abs_sub_abs_le_abs_sub _ _
        linarith
      exact hlp_m.const_mul (X i j)
    have hr_m : MemLp (fun t => r' (γ t j)) 2 (μT T) := by
      have hrc : Continuous r' := by
        refine Metric.continuous_iff.2 fun x ε hε => ⟨ε / (L + 1), by positivity, fun y hy => ?_⟩
        rw [Real.dist_eq] at hy ⊢
        have := hr.lip x y
        calc |r' y - r' x| = |r' x - r' y| := abs_sub_comm _ _
          _ ≤ L * |x - y| := this
          _ = L * |y - x| := by rw [abs_sub_comm]
          _ ≤ L * (ε / (L + 1)) := mul_le_mul_of_nonneg_left hy.le hL
          _ < ε := by
            rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
            nlinarith
      exact memLp_cont hT (hrc.comp ((EuclideanSpace.proj j).continuous.comp hγ)).continuousOn
    have hsum : MemLp (fun t => (∑ i, X i j * lp ((∑ k, X i k * γ t k) - ξ i + hsL i t)) + r' (γ t j) + hsR j t)
        2 (μT T) :=
      ((memLp_finsetSum Finset.univ fun i _ => hterm i).add hr_m).add (hhR j)
    refine hsum.neg.ae_eq (Filter.Eventually.of_forall fun t => ?_)
    simp only [Pi.neg_apply, Gs, gradF, dualV, xiT, svec, PiLp.add_apply, PiLp.toLp_apply]
    congr 1; congr 1; congr 1
    exact Finset.sum_congr rfl fun i _ => by congr 2; ring
  -- Combine coordinates into `Ew = EuclideanSpace ℝ κ`.
  classical
  have hsumE : MemLp (fun t => ∑ j : κ, (-(Gs X lp r' ξ hsL hsR t (γ t)) j) • EuclideanSpace.single j (1 : ℝ))
      2 (μT T) :=
    memLp_finsetSum Finset.univ fun j _ =>
      (ContinuousLinearMap.toSpanSingleton ℝ (EuclideanSpace.single j (1 : ℝ))).comp_memLp' (hcoord j)
  refine hsumE.ae_eq (Filter.Eventually.of_forall fun t => ?_)
  ext k
  simp [Pi.single_apply]

/-- **Carathéodory `H¹(0, T)` existence & uniqueness of the BEN gradient flow for `L²(0, T)` sources**:
there is a unique continuous `γ` on `[0, T]` with `γ(t) = ∫₀ᵗ (-Gs ... s (γ s)) ds`, and its path
`gsPathL2` satisfies `FlowSrc` on `(0, T]`. -/
theorem gs_exists_L2 {X : ι → κ → ℝ} {s A μ L T : ℝ} {dψ lp r' : ℝ → ℝ}
    (H : DLossHyp lp A) (hlp : ∀ u, dψ (lp u) = u) (ξ : ι → ℝ) (hs : 0 ≤ s) (hX : OpB X s)
    (hL : 0 ≤ L) (hr : ML r' μ L) (hT : 0 < T)
    {hsL : ι → ℝ → ℝ} {hsR : κ → ℝ → ℝ}
    (hhL : ∀ i, MemLp (hsL i) 2 (μT T)) (hhR : ∀ j, MemLp (hsR j) 2 (μT T)) :
    ∃ γ : ℝ → Ew, Continuous γ ∧ γ 0 = 0 ∧
      (∀ t ∈ Icc (0 : ℝ) T, γ t = ∫ u in (0 : ℝ)..t, -Gs X lp r' ξ hsL hsR u (γ u)) ∧
      (∀ γ' : ℝ → Ew, ContinuousOn γ' (Icc 0 T) →
        (∀ t ∈ Icc (0 : ℝ) T, γ' t = ∫ u in (0 : ℝ)..t, -Gs X lp r' ξ hsL hsR u (γ' u)) →
        EqOn γ' γ (Icc 0 T)) ∧
      FlowSrc X (fun i v => dψ v + ξ i) r' hsL hsR T (gsPathL2 X lp r' ξ hsL hsR γ) := by
  have hA := H.hA
  have hK : 0 ≤ A * s ^ 2 + L := by positivity
  have hint : ∀ g : ℝ → Ew, Continuous g →
      IntervalIntegrable (fun t => -Gs X lp r' ξ hsL hsR t (g t)) volume 0 T := fun g hg =>
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).2
      ((memLp_Gs_of_L2 H ξ hs hX hL hr hT hhL hhR hg).integrable one_le_two)
  obtain ⟨γ, hγc, hγeq, hγuniq⟩ := caratheodory_existsUnique hT.le hK 0
    (fun t x => -Gs X lp r' ξ hsL hsR t x)
    (fun t _ x y => by
      rw [show -Gs X lp r' ξ hsL hsR t x - -Gs X lp r' ξ hsL hsR t y =
        -(Gs X lp r' ξ hsL hsR t x - Gs X lp r' ξ hsL hsR t y) by abel, norm_neg]
      exact Gs_lipx H hlp ξ hs hX hL hr t x y)
    hint
  simp only [zero_add] at hγeq hγuniq
  have h0 : γ 0 = 0 := by simpa using hγeq 0 ⟨le_rfl, hT.le⟩
  have hmG : MemLp (fun t => -Gs X lp r' ξ hsL hsR t (γ t)) 2 (μT T) :=
    memLp_Gs_of_L2 H ξ hs hX hL hr hT hhL hhR hγc
  have ha_mem : ∀ j, MemLp (fun t => -(Gs X lp r' ξ hsL hsR t (γ t)) j) 2 (μT T) := fun j =>
    ((EuclideanSpace.proj j : Ew →L[ℝ] ℝ).comp_memLp' hmG).ae_eq (Filter.Eventually.of_forall fun t => by simp)
  have hw_eq : ∀ j, ∀ t ∈ Icc (0 : ℝ) T,
      prim (fun u => -(Gs X lp r' ξ hsL hsR u (γ u)) j) t = γ t j := fun j t ht => by
    have hsub : uIcc (0 : ℝ) t ⊆ uIcc (0 : ℝ) T := by
      rw [uIcc_of_le ht.1, uIcc_of_le hT.le]; exact Icc_subset_Icc_right ht.2
    have hi : IntervalIntegrable (fun u => -Gs X lp r' ξ hsL hsR u (γ u)) volume 0 t :=
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).2 (hmG.integrable one_le_two)).mono_set hsub
    have hproj := (EuclideanSpace.proj j : Ew →L[ℝ] ℝ).intervalIntegral_comp_comm hi
    exact hproj.trans (congrArg (fun x : Ew => x.ofLp j) (hγeq t ht).symm)
  have hv_mem : ∀ i, MemLp ((gsPathL2 X lp r' ξ hsL hsR γ).v2 i) 2 (μT T) := fun i => by
    have harg : MemLp (fun t => (∑ j, X i j * prim (fun u => -(Gs X lp r' ξ hsL hsR u (γ u)) j) t) -
        ξ i + hsL i t) 2 (μT T) :=
      ((memLp_finsetSum Finset.univ fun j _ => (memLp_prim hT (ha_mem j)).const_mul (X i j)).sub
        (memLp_const _)).add (hhL i)
    have hdom : MemLp (fun t => |lp 0| + A * |(∑ j, X i j * prim (fun u => -(Gs X lp r' ξ hsL hsR u (γ u)) j) t) -
        ξ i + hsL i t|) 2 (μT T) :=
      (memLp_const _).add (harg.norm.const_mul A)
    refine hdom.mono' (H.continuous.comp_aestronglyMeasurable harg.aestronglyMeasurable) ?_
    filter_upwards with t
    rw [Real.norm_eq_abs]
    have := H.lip ((∑ j, X i j * prim (fun u => -(Gs X lp r' ξ hsL hsR u (γ u)) j) t) - ξ i + hsL i t) 0
    rw [sub_zero] at this
    have htri : |lp ((∑ j, X i j * prim (fun u => -(Gs X lp r' ξ hsL hsR u (γ u)) j) t) - ξ i + hsL i t)| -
        |lp 0| ≤
        |lp ((∑ j, X i j * prim (fun u => -(Gs X lp r' ξ hsL hsR u (γ u)) j) t) - ξ i + hsL i t) - lp 0| :=
      abs_sub_abs_le_abs_sub _ _
    simp only [gsPathL2]; linarith
  have hadm : (gsPathL2 X lp r' ξ hsL hsR γ).Adm T :=
    ⟨ha_mem, hv_mem, hv_mem, fun j => (memLp_prim hT (ha_mem j)).neg⟩
  have hflow : FlowSrc X (fun i v => dψ v + ξ i) r' hsL hsR T (gsPathL2 X lp r' ξ hsL hsR γ) :=
    { adm := hadm
      dual := fun t ht i => by
        simp only [gsPathL2, Path.w, hlp]
        ring
      grad := fun t ht j => by
        simp only [gsPathL2, Path.w]
        rw [hw_eq j t (Ioc_subset_Icc_self ht)]
        have h1 : ∑ i, X i j * lp (∑ k, X i k * prim (fun u => -(Gs X lp r' ξ hsL hsR u (γ u)) k) t -
              ξ i + hsL i t) =
            ∑ i, X i j * lp (∑ k, X i k * γ t k - (ξ i - hsL i t)) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          congr 2
          have hsum : ∑ k, X i k * prim (fun u => -(Gs X lp r' ξ hsL hsR u (γ u)) k) t =
              ∑ k, X i k * γ t k :=
            Finset.sum_congr rfl fun k _ => by rw [hw_eq k t (Ioc_subset_Icc_self ht)]
          rw [hsum]; ring
        rw [h1]
        simp only [Gs, gradF, dualV, xiT, svec, PiLp.add_apply, PiLp.toLp_apply]
        ring
      v12 := rfl
      ρw := fun j t => rfl }
  exact ⟨γ, hγc, h0, hγeq, hγuniq, hflow⟩

end BENFlow

end FrozenCGMT.BENRow
