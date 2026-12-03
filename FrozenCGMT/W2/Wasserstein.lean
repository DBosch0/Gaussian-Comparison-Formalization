/-
**The quadratic Wasserstein distance and `thm:obs-w2`(i).**

`W2sq μ ν = inf_π ∫ ‖x − y‖² dπ` over couplings `π` of `μ` and `ν` (Mathlib has no Wasserstein distance; this is the
standard definition, with values in `[0, ∞]`).

* `W2sq_le_partition`: for a finite family `ψ_a ≥ 0` with `Σ_a ψ_a ≤ 1` and `ψ_a` supported in the ball of radius
  `δ` about `z_a`, an explicit coupling (match the masses `min(∫ψ_a dν, ∫ψ_a dμ)` cell by cell, couple the rest
  independently) gives
  `W₂²(ν, μ) ≤ (2δ)² + 2T_ν + 2T_μ + 2Σ_a (‖z_a‖ + δ)² |∫ψ_a dν − ∫ψ_a dμ|`, `T_ρ = ∫‖x‖²(1 − Σψ) dρ`.
* `w2_of_convP`: if `∫ f dν_n → ∫ f dμ` in probability for every continuous `f` of quadratic growth, then
  `W₂(ν_n, μ) → 0` in probability.
-/
import FrozenCGMT.W2.ChaosGen

open MeasureTheory Filter Topology Finset
open scoped ENNReal

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace FrozenCGMT.W2

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

/-- `π` is a coupling of `μ` and `ν`. -/
structure IsCoupling (π : Measure (E × E)) (μ ν : Measure E) : Prop where
  fst : π.map Prod.fst = μ
  snd : π.map Prod.snd = ν

/-- The squared quadratic Wasserstein distance. -/
noncomputable def W2sq (μ ν : Measure E) : ℝ≥0∞ :=
  ⨅ (π : Measure (E × E)) (_ : IsCoupling π μ ν), ∫⁻ p, ‖p.1 - p.2‖ₑ ^ 2 ∂π

lemma W2sq_le {π : Measure (E × E)} {μ ν : Measure E} (h : IsCoupling π μ ν) :
    W2sq μ ν ≤ ∫⁻ p, ‖p.1 - p.2‖ₑ ^ 2 ∂π :=
  iInf₂_le π h

lemma withDensity_fsum {α : Type*} [Fintype α] (ρ : Measure E) (c : α → ℝ≥0∞) (ψ : α → E → ℝ≥0∞)
    (hψ : ∀ a, Measurable (ψ a)) :
    ρ.withDensity (fun x => ∑ a, c a * ψ a x) = ∑ a, c a • ρ.withDensity (ψ a) := by
  classical
  have key : ∀ s : Finset α,
      ρ.withDensity (fun x => ∑ a ∈ s, c a * ψ a x) = ∑ a ∈ s, c a • ρ.withDensity (ψ a) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using (withDensity_zero (μ := ρ))
    | insert a s ha ih =>
      rw [sum_insert ha, ← ih, ← withDensity_smul _ (hψ a)]
      rw [show (fun x => ∑ b ∈ insert a s, c b * ψ b x) =
          (c a • ψ a) + (fun x => ∑ b ∈ s, c b * ψ b x) from funext fun x => by simp [sum_insert ha]]
      exact withDensity_add_left ((hψ a).const_smul _) _
  exact key univ

lemma sq_add_le_two (a b : ℝ≥0∞) : (a + b) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := by
  rcases eq_or_ne a ∞ with rfl | ha
  · simp
  rcases eq_or_ne b ∞ with rfl | hb
  · simp
  lift a to NNReal using ha
  lift b to NNReal using hb
  rw [← ENNReal.coe_add, ← ENNReal.coe_pow, ← ENNReal.coe_pow, ← ENNReal.coe_pow]
  have : (a + b) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := by
    rw [← NNReal.coe_le_coe]; push_cast; nlinarith [sq_nonneg ((a : ℝ) - b)]
  exact_mod_cast this

/-- `m/(a b) · b = m/a` when `m ≤ b`. -/
lemma div_mul_mul_cancel_right {m a b : ℝ≥0∞} (hb : b ≠ ∞) (hmb : m ≤ b) : m / (a * b) * b = m / a := by
  rcases eq_or_ne b 0 with rfl | hb0
  · have : m = 0 := le_antisymm hmb bot_le
    simp [this]
  rw [div_eq_mul_inv, div_eq_mul_inv, ENNReal.mul_inv (Or.inr hb) (Or.inr hb0), mul_assoc, mul_assoc,
    ENNReal.inv_mul_cancel hb0 hb, mul_one]

lemma div_mul_mul_cancel_left {m a b : ℝ≥0∞} (ha : a ≠ ∞) (hma : m ≤ a) : m / (a * b) * a = m / b := by
  rw [mul_comm a b]; exact div_mul_mul_cancel_right ha hma

lemma div_mul_le' (x y : ℝ≥0∞) : x / y * y ≤ x := by rw [mul_comm]; exact ENNReal.mul_div_le

lemma inv_smul_smul_univ {ρ : Measure E} {r : ℝ≥0∞} (hr : ρ Set.univ = r) (hr1 : r ≠ ∞) :
    r⁻¹ • (r • ρ) = ρ := by
  rcases eq_or_ne r 0 with rfl | hr0
  · have : ρ = 0 := Measure.measure_univ_eq_zero.1 hr
    simp [this]
  rw [smul_smul, ENNReal.inv_mul_cancel hr0 hr1, one_smul]

lemma withDensity_univ (ρ : Measure E) (f : E → ℝ≥0∞) : ρ.withDensity f Set.univ = ∫⁻ x, f x ∂ρ := by
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]

section Coupling

variable {α : Type*} [Fintype α] {ψ : α → E → ℝ≥0∞} (hψ : ∀ a, Measurable (ψ a))
  (hsum : ∀ x, ∑ a, ψ a x ≤ 1)
include hψ hsum

lemma fsum_le_one {s : α → ℝ≥0∞} (hs : ∀ a, s a ≤ 1) (x : E) : ∑ a, s a * ψ a x ≤ 1 :=
  (sum_le_sum fun a _ => mul_le_of_le_one_left' (hs a)).trans (hsum x)

/-- `ρ = Σ_a s_a ψ_a ρ + r_ρ`, `r_ρ = (1 − Σ_a s_a ψ_a) ρ`. -/
lemma decomp (ρ : Measure E) {s : α → ℝ≥0∞} (hs : ∀ a, s a ≤ 1) :
    ρ = ∑ a, s a • ρ.withDensity (ψ a) + ρ.withDensity (fun x => 1 - ∑ a, s a * ψ a x) := by
  have hf : Measurable fun x => ∑ a, s a * ψ a x :=
    Finset.measurable_sum _ fun a _ => (hψ a).const_mul _
  conv_lhs => rw [← withDensity_one (μ := ρ)]
  have e : (1 : E → ℝ≥0∞) = (fun x => ∑ a, s a * ψ a x) + (fun x => 1 - ∑ a, s a * ψ a x) :=
    funext fun x => (add_tsub_cancel_of_le (fsum_le_one hψ hsum hs x)).symm
  rw [e, withDensity_add_left hf, withDensity_fsum ρ s ψ hψ]

lemma res_univ (ρ : Measure E) [IsProbabilityMeasure ρ] {s : α → ℝ≥0∞} (hs : ∀ a, s a ≤ 1) :
    ρ.withDensity (fun x => 1 - ∑ a, s a * ψ a x) Set.univ = 1 - ∑ a, s a * ∫⁻ x, ψ a x ∂ρ := by
  have h := congrArg (fun m : Measure E => m Set.univ) (decomp hψ hsum ρ hs)
  simp only [Measure.add_apply, FunLike.coe_sum, Finset.sum_apply, smul_apply,
    smul_eq_mul, withDensity_univ, measure_univ] at h
  refine ENNReal.eq_sub_of_add_eq ?_ ?_
  · refine ne_top_of_le_ne_top ENNReal.one_ne_top ?_
    calc ∑ a, s a * ∫⁻ x, ψ a x ∂ρ = ∫⁻ x, ∑ a, s a * ψ a x ∂ρ := by
          rw [lintegral_finsetSum _ fun a _ => (hψ a).const_mul _]
          exact sum_congr rfl fun a _ => (lintegral_const_mul _ (hψ a)).symm
      _ ≤ ∫⁻ _x, 1 ∂ρ := lintegral_mono fun x => fsum_le_one hψ hsum hs x
      _ = 1 := by simp
  · rw [withDensity_univ, add_comm]; exact h.symm

/-- The residual second moment: `∫ ‖x‖² d r_ρ ≤ T_ρ + Σ_a (‖z_a‖ + δ)² (1 − s_a) ∫ψ_a dρ`. -/
lemma res_moment (ρ : Measure E) {s : α → ℝ≥0∞} (hs : ∀ a, s a ≤ 1) (z : α → E) {δ : ℝ≥0∞}
    (hsupp : ∀ a x, ψ a x ≠ 0 → ‖x - z a‖ₑ ≤ δ) :
    ∫⁻ x, ‖x‖ₑ ^ 2 ∂(ρ.withDensity fun x => 1 - ∑ a, s a * ψ a x) ≤
      ∫⁻ x, ‖x‖ₑ ^ 2 * (1 - ∑ a, ψ a x) ∂ρ +
        ∑ a, (‖z a‖ₑ + δ) ^ 2 * ((1 - s a) * ∫⁻ x, ψ a x ∂ρ) := by
  have hf : Measurable fun x => 1 - ∑ a, s a * ψ a x :=
    measurable_const.sub (Finset.measurable_sum _ fun a _ => (hψ a).const_mul _)
  have hn : Measurable fun x : E => ‖x‖ₑ ^ 2 := by fun_prop
  rw [lintegral_withDensity_eq_lintegral_mul _ hf hn]
  have hpt : ∀ x, (1 - ∑ a, s a * ψ a x) * ‖x‖ₑ ^ 2 ≤
      ‖x‖ₑ ^ 2 * (1 - ∑ a, ψ a x) + ∑ a, (‖z a‖ₑ + δ) ^ 2 * ((1 - s a) * ψ a x) := fun x => by
    have h1 : 1 - ∑ a, s a * ψ a x ≤ (1 - ∑ a, ψ a x) + ∑ a, (1 - s a) * ψ a x := by
      rw [tsub_le_iff_right]
      have e : ∑ a, ψ a x = ∑ a, (1 - s a) * ψ a x + ∑ a, s a * ψ a x := by
        rw [← sum_add_distrib]
        refine sum_congr rfl fun a _ => ?_
        rw [← add_mul, tsub_add_cancel_of_le (hs a), one_mul]
      calc (1 : ℝ≥0∞) ≤ (1 - ∑ a, ψ a x) + ∑ a, ψ a x := le_tsub_add
        _ = _ := by rw [e, add_assoc]
    calc (1 - ∑ a, s a * ψ a x) * ‖x‖ₑ ^ 2 ≤ ((1 - ∑ a, ψ a x) + ∑ a, (1 - s a) * ψ a x) * ‖x‖ₑ ^ 2 :=
          mul_le_mul_left h1 _
      _ = ‖x‖ₑ ^ 2 * (1 - ∑ a, ψ a x) + ∑ a, ‖x‖ₑ ^ 2 * ((1 - s a) * ψ a x) := by
          rw [add_mul, Finset.sum_mul, mul_comm]
          congr 1
          exact sum_congr rfl fun a _ => mul_comm _ _
      _ ≤ _ := by
          refine add_le_add le_rfl (sum_le_sum fun a _ => ?_)
          by_cases h : ψ a x = 0
          · simp [h]
          · refine mul_le_mul_left ?_ _
            refine pow_le_pow_left₀ bot_le ?_ 2
            calc ‖x‖ₑ = ‖z a + (x - z a)‖ₑ := by rw [add_sub_cancel]
              _ ≤ ‖z a‖ₑ + ‖x - z a‖ₑ := enorm_add_le _ _
              _ ≤ ‖z a‖ₑ + δ := add_le_add le_rfl (hsupp a x h)
  refine (lintegral_mono hpt).trans (le_of_eq ?_)
  have hm1 : Measurable fun x => ‖x‖ₑ ^ 2 * (1 - ∑ a, ψ a x) :=
    hn.mul (measurable_const.sub (Finset.measurable_sum _ fun a _ => hψ a))
  rw [lintegral_add_left hm1, lintegral_finsetSum _ fun a _ => ((hψ a).const_mul _).const_mul _]
  congr 1
  refine sum_congr rfl fun a _ => ?_
  rw [lintegral_const_mul _ ((hψ a).const_mul _), lintegral_const_mul _ (hψ a)]

/-- **The partition coupling bound.** -/
theorem W2sq_le_partition (ν μ : Measure E) [IsProbabilityMeasure ν] [IsProbabilityMeasure μ] (z : α → E)
    {δ : ℝ≥0∞} (hsupp : ∀ a x, ψ a x ≠ 0 → ‖x - z a‖ₑ ≤ δ) :
    W2sq ν μ ≤ (2 * δ) ^ 2 +
      2 * (∫⁻ x, ‖x‖ₑ ^ 2 * (1 - ∑ a, ψ a x) ∂ν + ∑ a, (‖z a‖ₑ + δ) ^ 2 *
        (∫⁻ x, ψ a x ∂ν - min (∫⁻ x, ψ a x ∂ν) (∫⁻ x, ψ a x ∂μ))) +
      2 * (∫⁻ x, ‖x‖ₑ ^ 2 * (1 - ∑ a, ψ a x) ∂μ + ∑ a, (‖z a‖ₑ + δ) ^ 2 *
        (∫⁻ x, ψ a x ∂μ - min (∫⁻ x, ψ a x ∂ν) (∫⁻ x, ψ a x ∂μ))) := by
  set A : α → ℝ≥0∞ := fun a => ∫⁻ x, ψ a x ∂ν
  set B : α → ℝ≥0∞ := fun a => ∫⁻ x, ψ a x ∂μ
  set Mm : α → ℝ≥0∞ := fun a => min (A a) (B a)
  have hle1 : ∀ (ρ : Measure E) [IsProbabilityMeasure ρ] a, ∫⁻ x, ψ a x ∂ρ ≤ 1 := fun ρ _ a =>
    (lintegral_mono fun x => (single_le_sum (fun b _ => bot_le) (mem_univ a)).trans (hsum x)).trans
      (by simp)
  have hAt : ∀ a, A a ≠ ∞ := fun a => ne_top_of_le_ne_top ENNReal.one_ne_top (hle1 ν a)
  have hBt : ∀ a, B a ≠ ∞ := fun a => ne_top_of_le_ne_top ENNReal.one_ne_top (hle1 μ a)
  set sν : α → ℝ≥0∞ := fun a => Mm a / A a
  set sμ : α → ℝ≥0∞ := fun a => Mm a / B a
  have hsν : ∀ a, sν a ≤ 1 := fun a => ENNReal.div_le_of_le_mul (by rw [one_mul]; exact min_le_left _ _)
  have hsμ : ∀ a, sμ a ≤ 1 := fun a => ENNReal.div_le_of_le_mul (by rw [one_mul]; exact min_le_right _ _)
  have hsνA : ∀ a, sν a * A a = Mm a := fun a =>
    ENNReal.div_mul_cancel' (fun h => by simp [Mm, h]) (fun h => absurd h (hAt a))
  have hsμB : ∀ a, sμ a * B a = Mm a := fun a =>
    ENNReal.div_mul_cancel' (fun h => by simp [Mm, h]) (fun h => absurd h (hBt a))
  set rν := ν.withDensity fun x => 1 - ∑ a, sν a * ψ a x
  set rμ := μ.withDensity fun x => 1 - ∑ a, sμ a * ψ a x
  set r : ℝ≥0∞ := 1 - ∑ a, Mm a
  have hrν : rν Set.univ = r := by
    rw [res_univ hψ hsum ν hsν]; simp only [r]; congr 1; exact sum_congr rfl fun a _ => hsνA a
  have hrμ : rμ Set.univ = r := by
    rw [res_univ hψ hsum μ hsμ]; simp only [r]; congr 1; exact sum_congr rfl fun a _ => hsμB a
  have hr1 : r ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self
  set νa : α → Measure E := fun a => ν.withDensity (ψ a)
  set μa : α → Measure E := fun a => μ.withDensity (ψ a)
  set π : Measure (E × E) := ∑ a, (Mm a / (A a * B a)) • (νa a).prod (μa a) + r⁻¹ • rν.prod rμ
  have hcoup : IsCoupling π ν μ := by
    constructor
    · rw [Measure.map_add _ _ measurable_fst, Measure.map_finset_sum measurable_fst.aemeasurable,
        Measure.map_smul, Measure.map_fst_prod, hrμ, inv_smul_smul_univ hrν hr1]
      conv_rhs => rw [decomp hψ hsum ν hsν]
      congr 1
      refine sum_congr rfl fun a _ => ?_
      rw [Measure.map_smul, Measure.map_fst_prod, smul_smul]
      simp only [μa, withDensity_univ]
      rw [div_mul_mul_cancel_right (hBt a) (min_le_right _ _)]
      all_goals exact measurable_fst.aemeasurable
    · rw [Measure.map_add _ _ measurable_snd, Measure.map_finset_sum measurable_snd.aemeasurable,
        Measure.map_smul, Measure.map_snd_prod, hrν, inv_smul_smul_univ hrμ hr1]
      conv_rhs => rw [decomp hψ hsum μ hsμ]
      congr 1
      refine sum_congr rfl fun a _ => ?_
      rw [Measure.map_smul, Measure.map_snd_prod, smul_smul]
      simp only [νa, withDensity_univ]
      rw [div_mul_mul_cancel_left (hAt a) (min_le_left _ _)]
      all_goals exact measurable_snd.aemeasurable
  refine (W2sq_le hcoup).trans ?_
  -- the cost
  have hc : Measurable fun p : E × E => ‖p.1 - p.2‖ₑ ^ 2 := by fun_prop
  have hmatch : ∀ a, ∫⁻ p, ‖p.1 - p.2‖ₑ ^ 2 ∂((νa a).prod (μa a)) ≤ (2 * δ) ^ 2 * (A a * B a) := fun a => by
    simp only [νa, μa]
    have hψa := hψ a
    have hpp : Measurable fun z : E × E => ψ a z.1 * ψ a z.2 := by fun_prop
    rw [prod_withDensity (hψ a) (hψ a), lintegral_withDensity_eq_lintegral_mul _ hpp hc]
    calc ∫⁻ p, ((fun z : E × E => ψ a z.1 * ψ a z.2) * fun p : E × E => ‖p.1 - p.2‖ₑ ^ 2) p ∂(ν.prod μ) ≤
          ∫⁻ p, (2 * δ) ^ 2 * (ψ a p.1 * ψ a p.2) ∂(ν.prod μ) := lintegral_mono fun p => by
          simp only [Pi.mul_apply]
          by_cases h1 : ψ a p.1 = 0
          · simp [h1]
          by_cases h2 : ψ a p.2 = 0
          · simp [h2]
          rw [mul_comm]
          refine mul_le_mul_left ?_ _
          refine pow_le_pow_left₀ bot_le ?_ 2
          calc ‖p.1 - p.2‖ₑ = ‖(p.1 - z a) - (p.2 - z a)‖ₑ := by rw [sub_sub_sub_cancel_right]
            _ ≤ ‖p.1 - z a‖ₑ + ‖p.2 - z a‖ₑ := enorm_sub_le
            _ ≤ δ + δ := add_le_add (hsupp a _ h1) (hsupp a _ h2)
            _ = 2 * δ := (two_mul δ).symm
      _ = (2 * δ) ^ 2 * (A a * B a) := by
          rw [lintegral_const_mul _ hpp, lintegral_prod_mul (hψ a).aemeasurable (hψ a).aemeasurable]
  have hfst : ∀ (α' β' : Measure E) [SFinite α'] [SFinite β'],
      ∫⁻ p, ‖p.1‖ₑ ^ 2 ∂(α'.prod β') = (∫⁻ x, ‖x‖ₑ ^ 2 ∂α') * β' Set.univ := fun α' β' _ _ => by
    have := lintegral_prod_mul (μ := α') (ν := β') (f := fun x => ‖x‖ₑ ^ 2) (g := fun _ => 1)
      (by fun_prop) aemeasurable_const
    simpa using this
  have hsnd : ∀ (α' β' : Measure E) [SFinite α'] [SFinite β'],
      ∫⁻ p, ‖p.2‖ₑ ^ 2 ∂(α'.prod β') = α' Set.univ * ∫⁻ x, ‖x‖ₑ ^ 2 ∂β' := fun α' β' _ _ => by
    have := lintegral_prod_mul (μ := α') (ν := β') (f := fun _ => 1) (g := fun x => ‖x‖ₑ ^ 2)
      aemeasurable_const (by fun_prop)
    simpa using this
  haveI : IsFiniteMeasure rν := by
    refine ⟨?_⟩; rw [hrν]; exact lt_top_iff_ne_top.2 hr1
  haveI : IsFiniteMeasure rμ := by
    refine ⟨?_⟩; rw [hrμ]; exact lt_top_iff_ne_top.2 hr1
  have hrest : ∫⁻ p, ‖p.1 - p.2‖ₑ ^ 2 ∂(rν.prod rμ) ≤
      2 * ((∫⁻ x, ‖x‖ₑ ^ 2 ∂rν) * r) + 2 * (r * ∫⁻ x, ‖x‖ₑ ^ 2 ∂rμ) := by
    calc ∫⁻ p, ‖p.1 - p.2‖ₑ ^ 2 ∂(rν.prod rμ) ≤ ∫⁻ p, (2 * ‖p.1‖ₑ ^ 2 + 2 * ‖p.2‖ₑ ^ 2) ∂(rν.prod rμ) :=
          lintegral_mono fun p => (pow_le_pow_left₀ bot_le (enorm_sub_le) 2).trans (sq_add_le_two _ _)
      _ = _ := by
          rw [lintegral_add_left (by fun_prop), lintegral_const_mul _ (by fun_prop),
            lintegral_const_mul _ (by fun_prop), hfst, hsnd, hrν, hrμ]
  have hIν := res_moment hψ hsum ν hsν z hsupp
  have hIμ := res_moment hψ hsum μ hsμ z hsupp
  have h1A : ∀ a, (1 - sν a) * ∫⁻ x, ψ a x ∂ν = A a - Mm a := fun a => by
    rw [ENNReal.sub_mul (fun _ _ => hAt a), one_mul, hsνA]
  have h1B : ∀ a, (1 - sμ a) * ∫⁻ x, ψ a x ∂μ = B a - Mm a := fun a => by
    rw [ENNReal.sub_mul (fun _ _ => hBt a), one_mul, hsμB]
  simp only [h1A, h1B] at hIν hIμ
  have hMm1 : ∑ a, Mm a ≤ 1 := by
    calc ∑ a, Mm a ≤ ∑ a, A a := sum_le_sum fun a _ => min_le_left _ _
      _ = ∫⁻ x, ∑ a, ψ a x ∂ν := (lintegral_finsetSum _ fun a _ => hψ a).symm
      _ ≤ ∫⁻ _x, 1 ∂ν := lintegral_mono hsum
      _ = 1 := by simp
  simp only [π]
  rw [lintegral_add_measure, lintegral_finsetSum_measure]
  simp only [lintegral_smul_measure, smul_eq_mul]
  have hA' : ∑ a, Mm a / (A a * B a) * ∫⁻ p, ‖p.1 - p.2‖ₑ ^ 2 ∂((νa a).prod (μa a)) ≤ (2 * δ) ^ 2 := by
    calc _ ≤ ∑ a, Mm a / (A a * B a) * ((2 * δ) ^ 2 * (A a * B a)) :=
          sum_le_sum fun a _ => mul_le_mul' le_rfl (hmatch a)
      _ = ∑ a, (2 * δ) ^ 2 * (Mm a / (A a * B a) * (A a * B a)) :=
          sum_congr rfl fun a _ => by ring
      _ ≤ ∑ a, (2 * δ) ^ 2 * Mm a := sum_le_sum fun a _ => mul_le_mul' le_rfl (div_mul_le' _ _)
      _ = (2 * δ) ^ 2 * ∑ a, Mm a := (Finset.mul_sum _ _ _).symm
      _ ≤ (2 * δ) ^ 2 * 1 := mul_le_mul' le_rfl hMm1
      _ = (2 * δ) ^ 2 := mul_one _
  have hB' : r⁻¹ * ∫⁻ p, ‖p.1 - p.2‖ₑ ^ 2 ∂(rν.prod rμ) ≤
      2 * ∫⁻ x, ‖x‖ₑ ^ 2 ∂rν + 2 * ∫⁻ x, ‖x‖ₑ ^ 2 ∂rμ := by
    calc r⁻¹ * ∫⁻ p, ‖p.1 - p.2‖ₑ ^ 2 ∂(rν.prod rμ) ≤
          r⁻¹ * (2 * ((∫⁻ x, ‖x‖ₑ ^ 2 ∂rν) * r) + 2 * (r * ∫⁻ x, ‖x‖ₑ ^ 2 ∂rμ)) :=
          mul_le_mul' le_rfl hrest
      _ = (r⁻¹ * r) * (2 * ∫⁻ x, ‖x‖ₑ ^ 2 ∂rν + 2 * ∫⁻ x, ‖x‖ₑ ^ 2 ∂rμ) := by ring
      _ ≤ 1 * (2 * ∫⁻ x, ‖x‖ₑ ^ 2 ∂rν + 2 * ∫⁻ x, ‖x‖ₑ ^ 2 ∂rμ) :=
          mul_le_mul' (ENNReal.inv_mul_le_one r) le_rfl
      _ = _ := one_mul _
  calc _ ≤ (2 * δ) ^ 2 + (2 * ∫⁻ x, ‖x‖ₑ ^ 2 ∂rν + 2 * ∫⁻ x, ‖x‖ₑ ^ 2 ∂rμ) := add_le_add hA' hB'
    _ ≤ _ := by
        rw [add_assoc]
        exact add_le_add le_rfl (add_le_add (mul_le_mul' le_rfl hIν) (mul_le_mul' le_rfl hIμ))

end Coupling

/-! ### A partition of unity on a ball -/

section Pou

/-- The tent `max 0 (min 1 (2 − 2 d(x, c)/δ))`: `1` on `B(c, δ/2)`, `0` off `B(c, δ)`. -/
noncomputable def tent (δ : ℝ) (c x : E) : ℝ := max 0 (min 1 (2 - 2 * dist x c / δ))

lemma continuous_tent (δ : ℝ) (c : E) : Continuous (tent δ c) := by
  unfold tent; fun_prop

lemma tent_nonneg (δ : ℝ) (c x : E) : 0 ≤ tent δ c x := le_max_left _ _

lemma tent_le_one (δ : ℝ) (c x : E) : tent δ c x ≤ 1 :=
  max_le zero_le_one (min_le_left _ _)

lemma tent_eq_one {δ : ℝ} (hδ : 0 < δ) {c x : E} (h : dist x c < δ / 2) : tent δ c x = 1 := by
  have : 1 ≤ 2 - 2 * dist x c / δ := by
    rw [le_sub_iff_add_le, ← le_sub_iff_add_le', div_le_iff₀ hδ]; linarith
  simp [tent, min_eq_left this]

lemma dist_lt_of_tent_ne {δ : ℝ} (hδ : 0 < δ) {c x : E} (h : tent δ c x ≠ 0) : dist x c < δ := by
  by_contra hc
  push_neg at hc
  have : 2 - 2 * dist x c / δ ≤ 0 := by
    rw [sub_nonpos, le_div_iff₀ hδ]; linarith
  exact h (by simp [tent, min_le_of_right_le this])

variable (t : Finset E) (δ : ℝ)

/-- The normalised tents `ψ_c = tent_c / max(1, Σ_c' tent_c')`. -/
noncomputable def pou (c : t) (x : E) : ℝ := tent δ (c : E) x / max 1 (∑ c' : t, tent δ (c' : E) x)

lemma max_sum_pos (x : E) : 0 < max 1 (∑ c' : t, tent δ (c' : E) x) := lt_of_lt_of_le one_pos (le_max_left _ _)

lemma continuous_pou (c : t) : Continuous (pou t δ c) :=
  (continuous_tent δ (c : E)).div (continuous_const.max (continuous_finsetSum _ fun c' _ => continuous_tent δ (c' : E)))
    fun x => (max_sum_pos t δ x).ne'

lemma pou_nonneg (c : t) (x : E) : 0 ≤ pou t δ c x :=
  div_nonneg (tent_nonneg _ _ _) (max_sum_pos t δ x).le

lemma sum_pou (x : E) : ∑ c : t, pou t δ c x = (∑ c' : t, tent δ (c' : E) x) / max 1 (∑ c' : t, tent δ (c' : E) x) := by
  simp only [pou, ← Finset.sum_div]

lemma sum_pou_le_one (x : E) : ∑ c : t, pou t δ c x ≤ 1 := by
  rw [sum_pou, div_le_one (max_sum_pos t δ x)]; exact le_max_right _ _

lemma pou_le_one (c : t) (x : E) : pou t δ c x ≤ 1 :=
  (single_le_sum (fun c' _ => pou_nonneg t δ c' x) (mem_univ c)).trans (sum_pou_le_one t δ x)

lemma sum_pou_eq_one {δ : ℝ} (hδ : 0 < δ) {x : E} {c : E} (hc : c ∈ t) (h : dist x c < δ / 2) :
    ∑ c' : t, pou t δ c' x = 1 := by
  have h1 : 1 ≤ ∑ c' : t, tent δ (c' : E) x := by
    have := single_le_sum (f := fun c' : t => tent δ (c' : E) x) (fun c' _ => tent_nonneg _ _ _)
      (mem_univ ⟨c, hc⟩)
    simpa [tent_eq_one hδ h] using this
  rw [sum_pou, max_eq_right h1, div_self (by linarith)]

lemma dist_lt_of_pou_ne {δ : ℝ} (hδ : 0 < δ) {c : t} {x : E} (h : pou t δ c x ≠ 0) : dist x (c : E) < δ :=
  dist_lt_of_tent_ne hδ fun h0 => h (by simp [pou, h0])

/-- The tail weight `h₀(x) = ‖x‖²(1 − Σ_c ψ_c(x))`. -/
noncomputable def hTail (x : E) : ℝ := ‖x‖ ^ 2 * (1 - ∑ c : t, pou t δ c x)

lemma continuous_hTail : Continuous (hTail t δ) :=
  (continuous_norm.pow 2).mul (continuous_const.sub (continuous_finsetSum _ fun c _ => continuous_pou t δ c))

lemma hTail_nonneg (x : E) : 0 ≤ hTail t δ x :=
  mul_nonneg (sq_nonneg _) (sub_nonneg.2 (sum_pou_le_one t δ x))

lemma hTail_le (x : E) : hTail t δ x ≤ ‖x‖ ^ 2 := by
  have h0 : 0 ≤ ∑ c : t, pou t δ c x := sum_nonneg fun c _ => pou_nonneg t δ c x
  calc hTail t δ x ≤ ‖x‖ ^ 2 * 1 :=
        mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
    _ = _ := mul_one _

end Pou

lemma sub_min_le_ofReal {a b : ℝ} (hb : 0 ≤ b) :
    ENNReal.ofReal a - min (ENNReal.ofReal a) (ENNReal.ofReal b) ≤ ENNReal.ofReal |a - b| := by
  rcases le_total (ENNReal.ofReal a) (ENNReal.ofReal b) with h | h
  · rw [min_eq_left h, tsub_self]; exact bot_le
  · rw [min_eq_right h, ← ENNReal.ofReal_sub _ hb]
    exact ENNReal.ofReal_le_ofReal (le_abs_self _)

/-- **The partition bound in real form.** -/
theorem W2sq_le_real (ν μ : Measure E) [IsProbabilityMeasure ν] [IsProbabilityMeasure μ]
    (hwν : Integrable (fun x => ‖x‖ ^ 2) ν) (hwμ : Integrable (fun x => ‖x‖ ^ 2) μ)
    (t : Finset E) {δ R : ℝ} (hδ : 0 < δ) (hR : ∀ c ∈ t, ‖c‖ ≤ R) :
    W2sq ν μ ≤ ENNReal.ofReal ((2 * δ) ^ 2 +
      2 * (∫ x, hTail t δ x ∂ν + (R + δ) ^ 2 * ∑ c : t, |∫ x, pou t δ c x ∂ν - ∫ x, pou t δ c x ∂μ|) +
      2 * (∫ x, hTail t δ x ∂μ + (R + δ) ^ 2 * ∑ c : t, |∫ x, pou t δ c x ∂ν - ∫ x, pou t δ c x ∂μ|)) := by
  set ψ : t → E → ℝ≥0∞ := fun c x => ENNReal.ofReal (pou t δ c x)
  have hψm : ∀ c, Measurable (ψ c) := fun c => ENNReal.measurable_ofReal.comp (continuous_pou t δ c).measurable
  have hψs : ∀ x, ∑ c, ψ c x = ENNReal.ofReal (∑ c : t, pou t δ c x) := fun x =>
    (ENNReal.ofReal_sum_of_nonneg fun c _ => pou_nonneg t δ c x).symm
  have hsum : ∀ x, ∑ c, ψ c x ≤ 1 := fun x => by
    rw [hψs, ← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (sum_pou_le_one t δ x)
  have hsupp : ∀ c x, ψ c x ≠ 0 → ‖x - (c : E)‖ₑ ≤ ENNReal.ofReal δ := fun c x h => by
    have hp : pou t δ c x ≠ 0 := fun h0 => h (by simp [ψ, h0])
    rw [← ofReal_norm, ← dist_eq_norm]
    exact ENNReal.ofReal_le_ofReal (dist_lt_of_pou_ne t hδ hp).le
  have hb := W2sq_le_partition hψm hsum ν μ (fun c => (c : E)) hsupp
  refine hb.trans ?_
  -- conversions
  have hint : ∀ (ρ : Measure E) [IsProbabilityMeasure ρ] (c : t),
      ∫⁻ x, ψ c x ∂ρ = ENNReal.ofReal (∫ x, pou t δ c x ∂ρ) := fun ρ _ c =>
    (ofReal_integral_eq_lintegral_ofReal (integrable_bdd (continuous_pou t δ c).aestronglyMeasurable
      (M := 1) fun x => by rw [abs_of_nonneg (pou_nonneg t δ c x)]; exact pou_le_one t δ c x)
      (ae_of_all _ fun x => pou_nonneg t δ c x)).symm
  have htail : ∀ (ρ : Measure E), Integrable (fun x => ‖x‖ ^ 2) ρ →
      ∫⁻ x, ‖x‖ₑ ^ 2 * (1 - ∑ c, ψ c x) ∂ρ = ENNReal.ofReal (∫ x, hTail t δ x ∂ρ) := fun ρ hw => by
    rw [ofReal_integral_eq_lintegral_ofReal (hw.mono' (continuous_hTail t δ).aestronglyMeasurable
      (ae_of_all _ fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hTail_nonneg t δ x)]; exact hTail_le t δ x))
      (ae_of_all _ fun x => hTail_nonneg t δ x)]
    refine lintegral_congr fun x => ?_
    have h0 : 0 ≤ ∑ c : t, pou t δ c x := sum_nonneg fun c _ => pou_nonneg t δ c x
    rw [hψs, hTail, ENNReal.ofReal_mul (sq_nonneg _), ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm,
      ENNReal.ofReal_sub _ h0, ENNReal.ofReal_one]
  have hcR : ∀ c : t, (‖(c : E)‖ₑ + ENNReal.ofReal δ) ^ 2 ≤ ENNReal.ofReal ((R + δ) ^ 2) := fun c => by
    rw [← ofReal_norm, ← ENNReal.ofReal_add (norm_nonneg _) hδ.le, ← ENNReal.ofReal_pow (by positivity)]
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by positivity) (by linarith [hR c c.2]) 2)
  set D : ℝ := ∑ c : t, |∫ x, pou t δ c x ∂ν - ∫ x, pou t δ c x ∂μ|
  have hD0 : 0 ≤ D := sum_nonneg fun c _ => abs_nonneg _
  have hsumν : ∑ c : t, (‖(c : E)‖ₑ + ENNReal.ofReal δ) ^ 2 *
      (∫⁻ x, ψ c x ∂ν - min (∫⁻ x, ψ c x ∂ν) (∫⁻ x, ψ c x ∂μ)) ≤ ENNReal.ofReal ((R + δ) ^ 2 * D) := by
    rw [ENNReal.ofReal_mul (by positivity), show D = ∑ c : t, |∫ x, pou t δ c x ∂ν - ∫ x, pou t δ c x ∂μ|
      from rfl, ENNReal.ofReal_sum_of_nonneg fun c _ => abs_nonneg _, Finset.mul_sum]
    refine sum_le_sum fun c _ => mul_le_mul' (hcR c) ?_
    rw [hint ν c, hint μ c]
    exact sub_min_le_ofReal (integral_nonneg fun x => pou_nonneg t δ c x)
  have hsumμ : ∑ c : t, (‖(c : E)‖ₑ + ENNReal.ofReal δ) ^ 2 *
      (∫⁻ x, ψ c x ∂μ - min (∫⁻ x, ψ c x ∂ν) (∫⁻ x, ψ c x ∂μ)) ≤ ENNReal.ofReal ((R + δ) ^ 2 * D) := by
    rw [ENNReal.ofReal_mul (by positivity), show D = ∑ c : t, |∫ x, pou t δ c x ∂ν - ∫ x, pou t δ c x ∂μ|
      from rfl, ENNReal.ofReal_sum_of_nonneg fun c _ => abs_nonneg _, Finset.mul_sum]
    refine sum_le_sum fun c _ => mul_le_mul' (hcR c) ?_
    rw [hint ν c, hint μ c, min_comm, abs_sub_comm]
    exact sub_min_le_ofReal (integral_nonneg fun x => pou_nonneg t δ c x)
  have hTν := integral_nonneg (μ := ν) fun x => hTail_nonneg t δ x
  have hTμ := integral_nonneg (μ := μ) fun x => hTail_nonneg t δ x
  rw [htail ν hwν, htail μ hwμ]
  have e2 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by simp
  have e2δ : (2 * ENNReal.ofReal δ) ^ 2 = ENNReal.ofReal ((2 * δ) ^ 2) := by
    rw [e2, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_pow (by positivity)]
  rw [e2δ, ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_mul (by norm_num),
    ENNReal.ofReal_add hTν (by positivity), ENNReal.ofReal_add hTμ (by positivity), ← e2]
  gcongr

/-! ### Convergence in probability in `W₂` -/

section Asymp

variable [ProperSpace E] {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
  {ν : ∀ n, Ω n → Measure E} {μ : Measure E}

lemma tendsto_tail (hwμ : Integrable (fun x => ‖x‖ ^ 2) μ) :
    Tendsto (fun N : ℕ => ∫ x, Set.indicator {x : E | (N : ℝ) < ‖x‖} (fun x => ‖x‖ ^ 2) x ∂μ) atTop
      (𝓝 0) := by
  have hm : ∀ N : ℕ, MeasurableSet {x : E | (N : ℝ) < ‖x‖} := fun N =>
    measurableSet_lt measurable_const continuous_norm.measurable
  have h := tendsto_integral_of_dominated_convergence (fun x : E => ‖x‖ ^ 2)
    (F := fun (N : ℕ) x => Set.indicator {x : E | (N : ℝ) < ‖x‖} (fun x => ‖x‖ ^ 2) x) (f := fun _ => 0)
    (fun N => ((continuous_norm.pow 2).measurable.indicator (hm N)).aestronglyMeasurable) hwμ
    (fun N => ae_of_all _ fun x => by
      rw [Real.norm_eq_abs]
      by_cases hx : x ∈ {x : E | (N : ℝ) < ‖x‖}
      · rw [Set.indicator_of_mem hx, abs_of_nonneg (sq_nonneg _)]
      · rw [Set.indicator_of_notMem hx, abs_zero]; exact sq_nonneg _)
    (ae_of_all _ fun x => by
      obtain ⟨N₀, hN₀⟩ := exists_nat_gt ‖x‖
      refine tendsto_atTop_of_eventually_const (i₀ := N₀) fun N hN => ?_
      have : x ∉ {x : E | (N : ℝ) < ‖x‖} := by
        simp only [Set.mem_setOf_eq, not_lt]
        exact hN₀.le.trans (by exact_mod_cast hN)
      rw [Set.indicator_of_notMem this])
  simpa using h

/-- **`W₂` convergence in probability** from convergence in probability of `∫ f dν_n` for every continuous `f` with
`|f| ≤ 1 + ‖x‖²` (`thm:obs-w2`(i) from (ii)). -/
theorem w2_of_convP (hν : ∀ n ω, IsProbabilityMeasure (ν n ω)) [IsProbabilityMeasure μ]
    (hwν : ∀ n ω, Integrable (fun x => ‖x‖ ^ 2) (ν n ω)) (hwμ : Integrable (fun x => ‖x‖ ^ 2) μ)
    (hq : ∀ f : E → ℝ, Continuous f → (∀ x, |f x| ≤ 1 + ‖x‖ ^ 2) → ConvP P ν μ f) :
    ∀ ε : ℝ, 0 < ε → Tendsto (fun n => P n {ω | ENNReal.ofReal ε ≤ W2sq (ν n ω) μ}) atTop (𝓝 0) := by
  intro ε hε
  set δ := Real.sqrt ε / 4
  have hδ : 0 < δ := by positivity
  have hδ2 : (2 * δ) ^ 2 = ε / 4 := by
    simp only [δ]; rw [mul_pow, div_pow, Real.sq_sqrt hε.le]; ring
  obtain ⟨N, hN⟩ : ∃ N : ℕ, ∫ x, Set.indicator {x : E | (N : ℝ) < ‖x‖} (fun x => ‖x‖ ^ 2) x ∂μ < ε / 32 :=
    ((tendsto_order.1 (tendsto_tail hwμ)).2 _ (by positivity)).exists
  set R : ℝ := (N : ℝ)
  obtain ⟨t, htK, hcov⟩ := (isCompact_closedBall (0 : E) R).elim_nhds_subcover
    (fun x => Metric.ball x (δ / 2)) (fun x _ => Metric.ball_mem_nhds x (by positivity))
  have hR : ∀ c ∈ t, ‖c‖ ≤ R := fun c hc => by simpa using htK c hc
  have hTi : ∀ (ρ : Measure E), Integrable (fun x => ‖x‖ ^ 2) ρ → Integrable (hTail t δ) ρ := fun ρ hw =>
    hw.mono' (continuous_hTail t δ).aestronglyMeasurable (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hTail_nonneg t δ x)]; exact hTail_le t δ x)
  have hTμ : ∫ x, hTail t δ x ∂μ ≤ ε / 32 := by
    refine (integral_mono (hTi μ hwμ) (hwμ.indicator (measurableSet_lt measurable_const
      continuous_norm.measurable)) fun x => ?_).trans hN.le
    by_cases hx : x ∈ {x : E | (N : ℝ) < ‖x‖}
    · rw [Set.indicator_of_mem hx]; exact hTail_le t δ x
    · rw [Set.indicator_of_notMem hx]
      simp only [Set.mem_setOf_eq, not_lt] at hx
      obtain ⟨c, hc, hxc⟩ := Set.mem_iUnion₂.1 (hcov (mem_closedBall_zero_iff.2 hx))
      rw [hTail, sum_pou_eq_one t hδ hc (Metric.mem_ball.1 hxc), sub_self, mul_zero]
  set C : ℝ := (R + δ) ^ 2
  have hC : 0 ≤ C := sq_nonneg _
  set k : ℝ := (t.card : ℝ)
  have hk : 0 ≤ k := Nat.cast_nonneg _
  set τ : ℝ := ε / (16 * ((C + 1) * (k + 1)))
  have hτ : 0 < τ := by positivity
  have hCτ : C * (k * τ) ≤ ε / 16 := by
    have h1 : C * k ≤ (C + 1) * (k + 1) := by nlinarith
    have h2 : (C + 1) * (k + 1) * τ = ε / 16 := by
      simp only [τ]; field_simp
    nlinarith
  have hsub : ∀ n, {ω | ENNReal.ofReal ε ≤ W2sq (ν n ω) μ} ⊆
      {ω | ε / 8 ≤ |∫ x, hTail t δ x ∂(ν n ω) - ∫ x, hTail t δ x ∂μ|} ∪
        ⋃ c : t, {ω | τ ≤ |∫ x, pou t δ c x ∂(ν n ω) - ∫ x, pou t δ c x ∂μ|} := fun n ω hω => by
    haveI := hν n ω
    by_contra hc
    simp only [Set.mem_union, Set.mem_iUnion, Set.mem_setOf_eq, not_or, not_exists, not_le] at hc
    obtain ⟨h1, h2⟩ := hc
    have hb := W2sq_le_real (ν n ω) μ (hwν n ω) hwμ t hδ hR
    set D := ∑ c : t, |∫ x, pou t δ c x ∂(ν n ω) - ∫ x, pou t δ c x ∂μ|
    have hD : D ≤ k * τ := by
      calc D ≤ ∑ _c : t, τ := sum_le_sum fun c _ => (h2 c).le
        _ = k * τ := by simp [k]
    have hD0 : 0 ≤ D := sum_nonneg fun c _ => abs_nonneg _
    have hTν : ∫ x, hTail t δ x ∂(ν n ω) < ε / 32 + ε / 8 := by
      have := (abs_lt.1 h1).2; linarith
    have hTμ0 := integral_nonneg (μ := μ) fun x => hTail_nonneg t δ x
    have hTν0 := integral_nonneg (μ := ν n ω) fun x => hTail_nonneg t δ x
    have hCD : C * D ≤ ε / 16 := (mul_le_mul_of_nonneg_left hD hC).trans hCτ
    have hX : (2 * δ) ^ 2 + 2 * (∫ x, hTail t δ x ∂(ν n ω) + C * D) +
        2 * (∫ x, hTail t δ x ∂μ + C * D) < ε := by
      rw [hδ2]; nlinarith
    have hle := hω.trans hb
    rw [ENNReal.ofReal_le_ofReal_iff (by positivity)] at hle
    linarith
  have hT := hq (hTail t δ) (continuous_hTail t δ) (fun x => by
    rw [abs_of_nonneg (hTail_nonneg t δ x)]; linarith [hTail_le t δ x]) (ε / 8) (by positivity)
  have hP : ∀ c : t, Tendsto (fun n => P n {ω | τ ≤ |∫ x, pou t δ c x ∂(ν n ω) - ∫ x, pou t δ c x ∂μ|})
      atTop (𝓝 0) := fun c =>
    hq (pou t δ c) (continuous_pou t δ c) (fun x => by
      rw [abs_of_nonneg (pou_nonneg t δ c x)]; linarith [pou_le_one t δ c x, sq_nonneg ‖x‖]) τ hτ
  have hsum := hT.add (tendsto_finsetSum (univ : Finset t) fun c _ => hP c)
  simp only [Finset.sum_const_zero, add_zero] at hsum
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum (fun _ => bot_le)
    fun n => (measure_mono (hsub n)).trans ((measure_union_le _ _).trans
      (add_le_add le_rfl (measure_iUnion_fintype_le _ _)))

end Asymp

end FrozenCGMT.W2

/-! ### `thm:obs-w2`(i) for the model along the sequence -/

namespace FrozenCGMT.Bridge

open FrozenCGMT.Est (Consts)
open W2 (W2sq)

section SeqW2

variable {K : Type*} [Fintype K] [DecidableEq K] [Nonempty K]
  {ΞL ΞR : Type*} [TopologicalSpace ΞL] [TopologicalSpace ΞR]
  [MeasurableSpace ΞL] [MeasurableSpace ΞR] [BorelSpace ΞL] [BorelSpace ΞR]
  [SecondCountableTopology ΞL] [SecondCountableTopology ΞR]
  {FL : RowSide ΞL K} {FR : RowSide ΞR K}
  {ι κ Λ : ℕ → Type*} [∀ n, Fintype (ι n)] [∀ n, Fintype (κ n)] [∀ n, Fintype (Λ n)]
  [∀ n, DecidableEq (ι n)] [∀ n, DecidableEq (κ n)] [∀ n, Nonempty (ι n)] [∀ n, Nonempty (κ n)]
  {N : ℕ → ℕ} {Q : ∀ n, Consts (ι n) (κ n)}
  {F : ∀ n, IIDFam (Q n) FL FR (Λ n) (N n)} {PL : Measure ΞL} {PR : Measure ΞR}
  [IsProbabilityMeasure PL] [IsProbabilityMeasure PR]

lemma integrable_sq_of_one_add {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] {ρ : Measure E}
    [IsFiniteMeasure ρ] (h : Integrable (fun y => 1 + ‖y‖ ^ 2) ρ) : Integrable (fun y => ‖y‖ ^ 2) ρ := by
  refine (h.sub (integrable_const 1)).congr (ae_of_all _ fun y => ?_)
  simp

/-- **`thm:obs-w2`(i), `L`-rows**: `W₂(n⁻¹Σ_i δ_{ℓ_i(x₁)}, Law(ℓ*)) → 0` in probability. -/
theorem seq_w2 (S : SeqHyp F PL PR) (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n => Pn PL PR n {ω | ENNReal.ofReal ε ≤ W2sq (empM (rowv F n ω))
      (rowLaw FL (F 0).C₀.QR PL)}) atTop (𝓝 0) :=
  W2.w2_of_convP (fun n ω => empM_prob _) (fun n ω => integrable_empM _ _)
    (integrable_sq_of_one_add (integrable_sq_rowLaw FL _ PL S.hg4L))
    (fun f hf hb => (seq_rowlaw_weak' S).2.2.2 f 1 hf zero_le_one fun x => by rw [one_mul]; exact hb x)
    ε hε

/-- **`thm:obs-w2`(i), `R`-rows**: `W₂(p⁻¹Σ_j δ_{ρ_j(x₁)}, Law(ρ*)) → 0` in probability. -/
theorem seq_w2R (S : SeqHyp F PL PR) (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n => Pn PL PR n {ω | ENNReal.ofReal ε ≤ W2sq (empM (rowvR F n ω))
      (rowLaw FR ((Q 0).α • (F 0).C₀.QL) PR)}) atTop (𝓝 0) :=
  W2.w2_of_convP (fun n ω => empM_prob _) (fun n ω => integrable_empM _ _)
    (integrable_sq_of_one_add (integrable_sq_rowLaw FR _ PR S.hg4R))
    (fun f hf hb => (seq_rowlawR_weak' S).2.2.2 f 1 hf zero_le_one fun x => by rw [one_mul]; exact hb x)
    ε hε

end SeqW2

end FrozenCGMT.Bridge
