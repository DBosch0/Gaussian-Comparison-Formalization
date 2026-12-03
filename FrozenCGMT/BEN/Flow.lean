/-
**Global gradient flows.** For a `C¹`, globally Lipschitz `F`, the equation `w' = −F(w)`, `w(0) = x`, has a unique
solution, on all of `ℝ` (`flow_exists`, `flow_unique`): Picard–Lindelöf with a step that does not depend on the
initial point, extended by Mathlib's uniform time lemma.
-/
import Mathlib

open Set Metric
open scoped NNReal Manifold ContDiff

namespace FrozenCGMT.BENP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Local existence with a uniform step. -/
lemma flow_local {v : E → E} {K : ℝ≥0} (hK : LipschitzWith K v) :
    ∃ ε > 0, ∀ x : E, ∃ γ : ℝ → E, γ 0 = x ∧ ∀ t ∈ Ioo (-ε) ε, HasDerivAt γ (v (γ t)) t := by
  set ε : ℝ := 1 / (2 * (K + 1))
  have hK0 : (0:ℝ) ≤ K := K.2
  have hε : 0 < ε := by positivity
  have hεK : (K + 1 : ℝ) * ε = 1 / 2 := by simp only [ε]; field_simp
  refine ⟨ε, hε, fun x => ?_⟩
  set a : ℝ≥0 := ‖v x‖₊
  have hb : ∀ y ∈ closedBall x a, ‖v y‖ ≤ ((K + 1) * a : ℝ≥0) := fun y hy => by
    have h1 := hK.dist_le_mul y x
    rw [dist_eq_norm, dist_eq_norm] at h1
    have h2 : ‖y - x‖ ≤ a := by rw [← dist_eq_norm]; exact hy
    have h3 : ‖v y‖ ≤ ‖v y - v x‖ + ‖v x‖ := norm_le_norm_sub_add _ _
    have h4 : (K : ℝ) * ‖y - x‖ ≤ K * a := mul_le_mul_of_nonneg_left h2 hK0
    have h5 : (a : ℝ) = ‖v x‖ := rfl
    push_cast
    linarith
  have hP : IsPicardLindelof (fun _ : ℝ => v) (tmin := -ε) (tmax := ε) ⟨0, by simp [hε.le]⟩ x a 0
      ((K + 1) * a) K := by
    refine .of_time_independent hb (hK.lipschitzOnWith) ?_
    have ha : (0:ℝ) ≤ a := a.2
    simp only [sub_zero, zero_sub, neg_neg, max_self, NNReal.coe_zero]
    push_cast
    calc (K + 1 : ℝ) * a * ε = (K + 1) * ε * a := by ring
      _ = 1 / 2 * a := by rw [hεK]
      _ ≤ a := by linarith
  obtain ⟨γ, h0, hγ⟩ := hP.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  exact ⟨γ, h0, fun t ht => (hγ t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)⟩

/-- **Global existence.** -/
theorem flow_exists {v : E → E} {K : ℝ≥0} (hK : LipschitzWith K v) (hv : ContDiff ℝ 1 v) (x : E) :
    ∃ γ : ℝ → E, γ 0 = x ∧ ∀ t, HasDerivAt γ (v (γ t)) t := by
  obtain ⟨ε, hε, h⟩ := flow_local hK
  obtain ⟨γ, h0, hγ⟩ := exists_isMIntegralCurve_of_isMIntegralCurveOn (I := 𝓘(ℝ, E)) (M := E)
    (v := fun x => v x) (contMDiff_vectorSpace_iff_contDiff.2 hv) hε (fun x => by
      obtain ⟨γ, h0, hγ⟩ := h x
      refine ⟨γ, h0, fun t ht => HasMFDerivAt.hasMFDerivWithinAt ?_⟩
      have h1 : HasFDerivAt γ (ContinuousLinearMap.toSpanSingleton ℝ (v (γ t))) t := (hγ t ht).hasFDerivAt
      exact hasMFDerivAt_iff_hasFDerivAt.2 h1) x
  refine ⟨γ, h0, fun t => ?_⟩
  have h2 : HasFDerivAt γ ((1 : ℝ →L[ℝ] ℝ).smulRight (v (γ t))) t := hasMFDerivAt_iff_hasFDerivAt.1 (hγ t)
  exact h2.hasDerivAt.congr_deriv (by simp)

omit [CompleteSpace E] in
/-- **Uniqueness**, on every `[0, T]`, among continuous curves with right derivatives. -/
theorem flow_unique {v : E → E} {K : ℝ≥0} (hK : LipschitzWith K v) {f g : ℝ → E} {T : ℝ}
    (hf : ContinuousOn f (Icc 0 T)) (hf' : ∀ t ∈ Ico 0 T, HasDerivWithinAt f (v (f t)) (Ici t) t)
    (hg : ContinuousOn g (Icc 0 T)) (hg' : ∀ t ∈ Ico 0 T, HasDerivWithinAt g (v (g t)) (Ici t) t)
    (h0 : f 0 = g 0) : EqOn f g (Icc 0 T) :=
  ODE_solution_unique (v := fun _ => v) (fun _ => hK) hf hf' hg hg' h0

end FrozenCGMT.BENP
