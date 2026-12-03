/-
**`thm:obs-w2`(iii), first case: the mean error is `O(n^{-1/2})`.** A tail bound
`P(|X| ≥ (c + t)/s) ≤ B/t²` for all `t > 0` integrates (layer cake) to `E|X| ≤ (c + 2√B)/s` (`mean_of_tail`).
-/
import Mathlib

open MeasureTheory Filter Topology Set

namespace FrozenCGMT.W2

/-- **Mean from a Chebyshev-type tail.** -/
theorem mean_of_tail {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ] {X : α → ℝ}
    (hX : AEMeasurable X μ) {c s B : ℝ} (hc : 0 ≤ c) (hs : 0 < s) (hB : 0 ≤ B)
    (h : ∀ t : ℝ, 0 < t → μ {ω | (c + t) / s ≤ |X ω|} ≤ ENNReal.ofReal (B / t ^ 2)) :
    ∫ ω, |X ω| ∂μ ≤ (c + 2 * Real.sqrt B) / s := by
  set r := Real.sqrt B
  have hr : 0 ≤ r := Real.sqrt_nonneg B
  set T := (c + r) / s
  have hT : 0 ≤ T := by positivity
  set f : ℝ → ℝ := fun u => -(B / s) * (s * u - c)⁻¹
  set f' : ℝ → ℝ := fun u => B / (s * u - c) ^ 2
  have hpos : ∀ u ∈ Ioi T, 0 < s * u - c := fun u hu => by
    have : (c + r) / s < u := hu
    rw [div_lt_iff₀ hs] at this; linarith
  have hderiv : ∀ u ∈ Ioi T, HasDerivAt f (f' u) u := fun u hu => by
    have h0 := (hpos u hu).ne'
    have h1 : HasDerivAt (fun u => s * u - c) s u := by
      simpa using ((hasDerivAt_id u).const_mul s).sub_const c
    have h2 := (h1.inv h0).const_mul (-(B / s))
    convert h2 using 1
    simp only [f']
    field_simp
  have hf'0 : ∀ u ∈ Ioi T, 0 ≤ f' u := fun u _ => by simp only [f']; positivity
  have hcont : ContinuousWithinAt f (Ici T) T := by
    rcases hB.eq_or_lt with hB0 | hBpos
    · have : f = fun _ => 0 := by funext u; simp [f, ← hB0]
      rw [this]; exact continuousWithinAt_const
    · have hsT : s * T - c = r := by simp only [T]; field_simp; ring
      have hr0 : 0 < r := Real.sqrt_pos.2 hBpos
      refine (ContinuousAt.continuousWithinAt ?_)
      refine continuousAt_const.mul ((continuousAt_const.mul continuousAt_id).sub continuousAt_const |>.inv₀ ?_)
      show s * T - c ≠ 0; rw [hsT]; exact hr0.ne'
  have hlim : Tendsto f atTop (𝓝 0) := by
    have : Tendsto (fun u => s * u - c) atTop atTop :=
      tendsto_atTop_add_const_right _ _ (tendsto_id.const_mul_atTop hs)
    simpa [f] using (tendsto_inv_atTop_zero.comp this).const_mul (-(B / s))
  have hint := integrableOn_Ioi_deriv_of_nonneg hcont hderiv hf'0 hlim
  have hval : ∫ u in Ioi T, f' u = r / s := by
    rw [integral_Ioi_of_hasDerivAt_of_tendsto hcont hderiv hint hlim]
    have hsT : s * T - c = r := by simp only [T]; field_simp; ring
    simp only [f, hsT]
    by_cases h0 : r = 0
    · have : B = 0 := by
        have := Real.sq_sqrt hB; rw [← this]; simp [r] at h0; simp [h0]
      simp [h0, this]
    · have hBr : B = r * r := (Real.mul_self_sqrt hB).symm
      rw [hBr]; field_simp; ring
  -- layer cake
  have hXa : AEMeasurable (fun ω => |X ω|) μ := continuous_abs.measurable.comp_aemeasurable hX
  have hlc := lintegral_eq_lintegral_meas_lt μ (ae_of_all _ fun ω => abs_nonneg (X ω)) hXa
  have hsplit : Ioi (0 : ℝ) ⊆ Ioc 0 T ∪ Ioi T := fun u hu => by
    by_cases huT : u ≤ T
    · exact Or.inl ⟨hu, huT⟩
    · exact Or.inr (lt_of_not_ge huT)
  have hmain : ∫⁻ ω, ENNReal.ofReal |X ω| ∂μ ≤ ENNReal.ofReal T + ENNReal.ofReal (r / s) := by
    rw [hlc]
    refine (lintegral_mono_set hsplit).trans ((lintegral_union_le _ _ _).trans (add_le_add ?_ ?_))
    · calc ∫⁻ u in Ioc 0 T, μ {a | u < |X a|} ≤ ∫⁻ _u in Ioc 0 T, 1 := lintegral_mono fun u => prob_le_one
        _ = ENNReal.ofReal T := by simp [Real.volume_Ioc]
    · calc ∫⁻ u in Ioi T, μ {a | u < |X a|} ≤ ∫⁻ u in Ioi T, ENNReal.ofReal (f' u) := by
            refine setLIntegral_mono' measurableSet_Ioi fun u hu => ?_
            have ht := hpos u hu
            have e : (c + (s * u - c)) / s = u := by field_simp; ring
            calc μ {a | u < |X a|} ≤ μ {ω | (c + (s * u - c)) / s ≤ |X ω|} :=
                  measure_mono fun ω hω => by
                    simp only [Set.mem_ofPred_eq, e] at hω ⊢; exact hω.le
              _ ≤ _ := h _ ht
        _ = ENNReal.ofReal (r / s) := by
            rw [← hval, ofReal_integral_eq_lintegral_ofReal hint
              ((ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ hf'0))]
  have hfin : ENNReal.ofReal T + ENNReal.ofReal (r / s) = ENNReal.ofReal ((c + 2 * r) / s) := by
    rw [← ENNReal.ofReal_add hT (by positivity)]
    congr 1; simp only [T]; field_simp; ring
  rw [hfin] at hmain
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun ω => abs_nonneg (X ω)) hXa.aestronglyMeasurable]
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) hmain

end FrozenCGMT.W2
