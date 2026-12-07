/-
**The moment and growth hypotheses of `PopSol.concl` for affine row sides.**

For `F.affine π a b` (objective `f(π ς; y − a ς) + ⟪b ς, y⟫`):
* `affine_g4`: `E‖g(π ς, −a ς) + b ς‖⁴ < ∞`, given `E‖g(π ς, 0)‖⁴`, `E‖a‖⁴`, `E‖b‖⁴ < ∞` and
  `‖g(ξ, −a) − g(ξ, 0)‖ ≤ L_g‖a‖`;
* `FGrowth.affine`: quadratic growth of `f` passes to the affine side, given `E‖a‖⁴`, `E‖b‖⁴ < ∞`.
So every conclusion of `PopSol.concl` (`thm:main`, `cor:rowlaw`, `thm:obs`, `cor:obs-smooth`) and `PopSol.unique`
(`cor:fp-unique`) applies to row problems with sources and shifts.
-/
import FrozenCGMT.W2.PopConcl
import FrozenCGMT.Frozen.AffineInput

open MeasureTheory RealInnerProductSpace

set_option linter.unusedSectionVars false

namespace FrozenCGMT.Bridge

variable {K : Type*} [Fintype K] [DecidableEq K]

local notation "EK" => EuclideanSpace ℝ K

variable {Ξ Ξ' : Type*} [TopologicalSpace Ξ] [TopologicalSpace Ξ'] [MeasurableSpace Ξ] [MeasurableSpace Ξ']
  [OpensMeasurableSpace Ξ'] (F : RowSide Ξ K) {π : Ξ' → Ξ} {a b : Ξ' → EuclideanSpace ℝ K} (hπ : Continuous π)
  (ha : Continuous a) (hb : Continuous b) {P' : Measure Ξ'} [IsProbabilityMeasure P']

lemma pow4_add3_le (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    (x + y + z) ^ 4 ≤ 27 * (x ^ 4 + y ^ 4 + z ^ 4) := by
  nlinarith [sq_nonneg (x - y), sq_nonneg (y - z), sq_nonneg (x - z), sq_nonneg (x + y + z),
    mul_nonneg hx hy, mul_nonneg hy hz, mul_nonneg hx hz, sq_nonneg (x ^ 2 - y ^ 2), sq_nonneg (y ^ 2 - z ^ 2),
    sq_nonneg (x ^ 2 - z ^ 2), sq_nonneg (x * y - y * z), sq_nonneg (x * y - x * z), sq_nonneg (x * z - y * z)]

/-- **Fourth moments of the gradient at `0` for an affine side.** -/
theorem affine_g4 {Lg : ℝ} (hLg : 0 ≤ Lg) (hlip : ∀ p, ‖F.g (π p) (-a p) - F.g (π p) 0‖ ≤ Lg * ‖a p‖)
    (hg : Integrable (fun p => ‖F.g (π p) 0‖ ^ 4) P') (ha4 : Integrable (fun p => ‖a p‖ ^ 4) P')
    (hb4 : Integrable (fun p => ‖b p‖ ^ 4) P') :
    Integrable (fun p => ‖(F.affine π a b hπ ha hb).g p 0‖ ^ 4) P' := by
  have hc : Continuous fun p => (F.affine π a b hπ ha hb).g p 0 :=
    (F.affine π a b hπ ha hb).hcont.comp (continuous_id.prodMk continuous_const)
  refine Integrable.mono' (((hg.add (ha4.const_mul (Lg ^ 4))).add hb4).const_mul 27)
    ((hc.norm.pow 4).aestronglyMeasurable) (Filter.Eventually.of_forall fun p => ?_)
  rw [norm_pow, norm_norm]
  show ‖F.g (π p) (0 - a p) + b p‖ ^ 4 ≤ 27 * (‖F.g (π p) 0‖ ^ 4 + Lg ^ 4 * ‖a p‖ ^ 4 + ‖b p‖ ^ 4)
  rw [zero_sub]
  have h1 : ‖F.g (π p) (-a p) + b p‖ ≤ ‖F.g (π p) 0‖ + Lg * ‖a p‖ + ‖b p‖ := by
    have := norm_le_norm_sub_add (F.g (π p) (-a p)) (F.g (π p) 0)
    have := norm_add_le (F.g (π p) (-a p)) (b p)
    linarith [hlip p]
  have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 4
  have h3 := pow4_add3_le _ _ _ (norm_nonneg (F.g (π p) 0)) (mul_nonneg hLg (norm_nonneg (a p)))
    (norm_nonneg (b p))
  rw [mul_pow] at h3
  linarith

omit [OpensMeasurableSpace Ξ'] in
/-- **Quadratic growth for an affine side.** -/
theorem FGrowth.affine' {c : ℝ} (hc : 0 ≤ c) {h : Ξ → ℝ} (hh : MemLp (fun p => h (π p)) 2 P')
    (hf : ∀ ξ y, |F.f ξ y| ≤ c * (‖y‖ ^ 2 + h ξ)) (ha4 : MemLp (fun p => ‖a p‖ ^ 2) 2 P')
    (hb4 : MemLp (fun p => ‖b p‖ ^ 2) 2 P') : FGrowth (F.affine π a b hπ ha hb) P' := by
  refine ⟨⟨2 * c + 1, by positivity, fun p => |h (π p)| + 2 * ‖a p‖ ^ 2 + ‖b p‖ ^ 2,
    (hh.abs.add (ha4.const_mul 2)).add hb4, fun p y => ?_⟩⟩
  rw [RowSide.affine_f]
  have e1 := hf (π p) (y - a p)
  have hya : ‖y - a p‖ ^ 2 ≤ 2 * ‖y‖ ^ 2 + 2 * ‖a p‖ ^ 2 := by
    have := norm_sub_le y (a p)
    have := pow_le_pow_left₀ (norm_nonneg _) this 2
    nlinarith [sq_nonneg (‖y‖ - ‖a p‖)]
  have e2 : |⟪b p, y⟫| ≤ ‖b p‖ ^ 2 / 2 + ‖y‖ ^ 2 / 2 := by
    refine (abs_real_inner_le_norm _ _).trans ?_
    nlinarith [sq_nonneg (‖b p‖ - ‖y‖)]
  have hab := le_abs_self (h (π p))
  have e3 : c * (‖y - a p‖ ^ 2 + h (π p)) ≤ c * (2 * ‖y‖ ^ 2 + 2 * ‖a p‖ ^ 2 + |h (π p)|) :=
    mul_le_mul_of_nonneg_left (by linarith) hc
  have := abs_add_le (F.f (π p) (y - a p)) ⟪b p, y⟫
  have n1 := sq_nonneg ‖y‖
  have n2 := sq_nonneg ‖a p‖
  have n3 := sq_nonneg ‖b p‖
  have n4 := abs_nonneg (h (π p))
  nlinarith [mul_nonneg hc n1, mul_nonneg hc n2, mul_nonneg hc n3, mul_nonneg hc n4]

/-- **Quadratic growth for an affine side**, from that of `F` under the image law. -/
theorem FGrowth.affine (hπm : Measurable π) (hF : FGrowth F (P'.map π))
    (ha4 : MemLp (fun p => ‖a p‖ ^ 2) 2 P') (hb4 : MemLp (fun p => ‖b p‖ ^ 2) 2 P') :
    FGrowth (F.affine π a b hπ ha hb) P' := by
  obtain ⟨c, hc, h, hh, hf⟩ := hF.ex
  exact FGrowth.affine' F hπ ha hb hc ((memLp_map_measure_iff hh.aestronglyMeasurable hπm.aemeasurable).1 hh)
    hf ha4 hb4

end FrozenCGMT.Bridge
