import FrozenCGMT.Frozen.Sum4
open MeasureTheory
lemma memLp_four' {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f : Ω → ℝ} (hf : AEStronglyMeasurable f μ)
    (h : Integrable (fun x => f x ^ 4) μ) : MemLp f 4 μ := by
  rw [← memLp_norm_rpow_iff hf (q := 4) (by norm_num) (by norm_num),
    ENNReal.div_self (by norm_num) (by norm_num), memLp_one_iff_integrable]
  refine h.congr (ae_of_all _ fun x => ?_)
  simp only [ENNReal.toReal_ofNat, Real.norm_eq_abs]
  rw [show (4:ℝ) = ((4:ℕ):ℝ) by norm_num, Real.rpow_natCast]
  exact ((even_two_mul 2).pow_abs (f x)).symm
