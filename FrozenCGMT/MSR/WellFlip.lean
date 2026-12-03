/-
**The closing remark of `thm:longtime`**: the fraction of coordinates that end in the well opposite to their
initialisation.

If `L_∞` puts no mass on `{w₀w_∞ = 0}`, then in probability
`p⁻¹ #{j : w_{0,j}w_{∞,j} < 0} → L_∞(w₀w_∞ < 0) = lim_T L_T(w₀w_T < 0)` (`longtime_flip`).
-/
import FrozenCGMT.MSR.LongTimeGD

open Finset MeasureTheory ProbabilityTheory Filter Topology FrozenCGMT.LongTime FrozenCGMT.Bridge
open scoped ENNReal

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 400000

namespace FrozenCGMT.MSR

/-- The pairs with opposite signs. -/
def flip2 : Set (EuclideanSpace ℝ (Fin 2)) := {x | x 0 * x 1 < 0}

/-- The pairs with a vanishing coordinate. -/
def wall2 : Set (EuclideanSpace ℝ (Fin 2)) := {x | x 0 * x 1 = 0}

/-- An indicator function is continuous off the frontier. -/
lemma continuousAt_indicator_one {E : Type*} [TopologicalSpace E] {A : Set E} {x : E} (hx : x ∉ frontier A) :
    ContinuousAt (A.indicator fun _ => (1:ℝ)) x := by
  by_cases h : x ∈ closure A
  · have hi : x ∈ interior A := by
      by_contra hn
      exact hx ⟨h, hn⟩
    refine (continuousAt_const (y := (1:ℝ))).congr ?_
    filter_upwards [isOpen_interior.mem_nhds hi] with y hy
    simp [interior_subset hy]
  · refine (continuousAt_const (y := (0:ℝ))).congr ?_
    filter_upwards [isClosed_closure.isOpen_compl.mem_nhds h] with y hy
    have : y ∉ A := fun hA => hy (subset_closure hA)
    simp [this]

lemma cont_prod2 : Continuous fun x : EuclideanSpace ℝ (Fin 2) => x 0 * x 1 := by fun_prop

lemma isOpen_flip2 : IsOpen flip2 := isOpen_lt cont_prod2 continuous_const

lemma frontier_flip2 : frontier flip2 ⊆ wall2 := frontier_lt_subset_eq cont_prod2 continuous_const

namespace GDPop

variable {D : GDPop} {q : ℕ → ℕ}

variable (D) in
/-- The fraction of coordinates with `w_{0,j}w_{∞,j} < 0`. -/
noncomputable def flipFrac {n p : ℕ} (ω : Ωg (Fin n) (Fin p)) : ℝ :=
  open Classical in ((univ.filter fun j : Fin p => D.wt ω 0 j * D.winf ω j < 0).card : ℝ) / p

lemma flipFrac_eq {n p : ℕ} (ω : Ωg (Fin n) (Fin p)) :
    ∫ x, flip2.indicator (fun _ => (1:ℝ)) x ∂(D.empInf ω) = D.flipFrac ω := by
  classical
  rw [empInf, integral_empM, flipFrac, Fintype.card_fin, inv_mul_eq_div]
  congr 1
  rw [card_filter, Nat.cast_sum]
  refine sum_congr rfl fun j _ => ?_
  simp only [Set.indicator, flip2, Set.mem_ofPred_eq]
  show (if D.wt ω 0 j * D.winf ω j < 0 then (1:ℝ) else 0) = _
  split_ifs <;> simp

/-- **The closing remark of `thm:longtime`, for gradient descent.** Under the hypotheses of `longtime_gd`, let `L_∞` be
the limit law. If `L_∞(w₀w_∞ = 0) = 0`, the fraction of coordinates that end in the opposite well converges in
probability to `L_∞(w₀w_∞ < 0)`, and this is the limit of `L_T(w₀w_T < 0)`. -/
theorem longtime_flip (Z : D.SizesQ q) {T : ℕ} {d1 Λ μ ϱ : ℝ} (hd1 : 0 ≤ d1)
    (hℓ1 : ∀ y t, deriv (D.G.lp y) t ≤ d1) (hΛ : ∀ t, deriv D.G.rp t ≤ Λ) (hμ : 0 < μ) (hϱ : 0 < ϱ)
    (hη : 0 < D.G.η) (hηL : D.G.η * (d1 * (√D.α + 2) ^ 2 + Λ) ≤ 1) (hS : D.HypS q T ϱ μ)
    (hg : √(D.gD2 T) < μ * ϱ) :
    ∃ Linf : ProbabilityMeasure (EuclideanSpace ℝ (Fin 2)),
      (∀ s, W2.W2 (D.lawPair (T + s)) Linf ≤ ENNReal.ofReal ((1 - D.G.η * μ) ^ s * ϱ)) ∧
      (∀ ε : ℝ≥0∞, 0 < ε → Tendsto (fun k => (D.Pq q k).real {ω | ε < W2.W2 (D.empInf ω) Linf}) atTop (𝓝 0)) ∧
      ((Linf : Measure _) wall2 = 0 →
        (∀ t : ℝ, 0 < t → Tendsto (fun k => D.Pq q k {ω | t ≤ |D.flipFrac ω - (Linf : Measure _).real flip2|})
          atTop (𝓝 0)) ∧
        Tendsto (fun s => (D.lawPair s).real flip2) atTop (𝓝 ((Linf : Measure _).real flip2))) := by
  have := Z.neκ
  have := Z.neι
  obtain ⟨Linf, hb, hW, hζ⟩ := longtime_gd Z hd1 hℓ1 hΛ hμ hϱ hη hηL hS hg
  refine ⟨Linf, hb, hW, fun h0 => ?_⟩
  have hfr : (Linf : Measure _) (frontier flip2) = 0 := measure_mono_null frontier_flip2 h0
  have hbq : ∀ (f : EuclideanSpace ℝ (Fin 2) → ℝ) (C : ℝ), (∀ x, |f x| ≤ C) →
      ∀ x, |f x| ≤ |C| * (1 + ‖x‖ ^ 2) := fun f C h x => by
    have h1 := (h x).trans (le_abs_self C)
    nlinarith [mul_nonneg (abs_nonneg C) (sq_nonneg ‖x‖)]
  constructor
  · have hc : W2.ConvP (D.Pq q) (fun k ω => D.empInf ω) (Linf : Measure _) (flip2.indicator fun _ => (1:ℝ)) := by
      refine W2.convP_aecont (M := 1) (fun k ω => empM_prob _)
        (fun K g M hg hM => (hζ g hg.continuous |M| (abs_nonneg _) (hbq g M hM)).1)
        (measurable_const.indicator isOpen_flip2.measurableSet) (fun x => ?_) ?_
      · by_cases hx : x ∈ flip2 <;> simp [hx]
      · have h1 : ∀ᵐ x ∂(Linf : Measure _), x ∉ frontier flip2 := measure_eq_zero_iff_ae_notMem.1 hfr
        filter_upwards [h1] with x hx
        exact (continuousAt_indicator_one hx)
    intro t ht
    have h := hc t ht
    have e : ∫ x, flip2.indicator (fun _ => (1:ℝ)) x ∂(Linf : Measure _) = (Linf : Measure _).real flip2 := by
      rw [integral_indicator_const _ isOpen_flip2.measurableSet, smul_eq_mul, mul_one]
    simp only [flipFrac_eq, e] at h
    exact h
  · rw [← tendsto_add_atTop_iff_nat T]
    let L : ℕ → ProbabilityMeasure (EuclideanSpace ℝ (Fin 2)) := fun s => ⟨D.lawPair (T + s), inferInstance⟩
    have hL : Tendsto L atTop (𝓝 Linf) := by
      rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
      intro f
      exact (hζ f f.continuous |‖f‖| (abs_nonneg _) (hbq f ‖f‖ fun x => f.norm_coe_le_norm x)).2.2
    have h1 := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' hL hfr
    have h2 := (ENNReal.tendsto_toReal (measure_ne_top (Linf : Measure _) flip2)).comp h1
    refine h2.congr fun s => ?_
    show (D.lawPair (T + s)).real flip2 = _
    rw [add_comm]

end GDPop

end FrozenCGMT.MSR
