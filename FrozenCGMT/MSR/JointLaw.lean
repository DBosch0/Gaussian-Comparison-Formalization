/-
**`thm:obs-w2`(i)–(ii) for an MSR action, jointly in `(ξ_i, ℓ_i)`.**

Sizes `|ι_n| = α|κ_n| → ∞`, i.i.d. row inputs, and the fixed point `V = P.fp`, as in `MSR/Limit`.

* `lawJ`: the law of `(ξ, sol(ξ, z))`, for an input `ξ` and the noise `z`.
* `conv_quenched`: a bound conditional on the good row inputs, together with the convergence of the conditional mean,
  gives convergence in probability jointly over the row inputs and `X`.
* `convJL`, `convJR`: convergence for continuous bounded `g(ξ, a)` that are Lipschitz in `a` uniformly in `ξ`. This uses
  the conditional rate of `MSR/RatesW2` and the law of large numbers for `ξ ↦ E_z g(ξ, sol(ξ, z))`.
* **`weakJL`, `weakJR`**: for a continuous readout `j` of the input into a normed space `E`, convergence of the empirical
  law of `(j(ξ_i), ℓ_i)` for bounded a.e. continuous test functions (also in `L¹`: `weakJL_L1`, `weakJR_L1`) and, if
  `E‖j(ξ)‖⁴ < ∞`, for continuous ones of quadratic growth. **`w2JL`, `w2JR`**: `W₂` convergence if `E` is also proper,
  with the sup-norm metric on `E × ℝ^k`. With `j = id` this is the joint law of `(ξ_i, ℓ_i)`. The readout is there for
  inputs that are not in a normed space (the labels and masks of SGD).
-/
import FrozenCGMT.MSR.RatesW2
import FrozenCGMT.MSR.Limit
import FrozenCGMT.W2.ChaosJoint

open Matrix Finset RealInnerProductSpace FrozenCGMT.Gauss MeasureTheory WithLp ProbabilityTheory Filter Topology

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000

namespace FrozenCGMT.MSR

open FrozenCGMT.Bridge
open FrozenCGMT.Est (Consts)

variable {K τ : Type*} [Fintype K] [Fintype τ] [DecidableEq K]

local notation "EK" => EuclideanSpace ℝ K
local notation "θs" => Frozen.Core.thS

/-! ### The law of `(ξ, sol(ξ, z))` -/

section LawJ

variable {Ξ : Type*} [TopologicalSpace Ξ] [MeasurableSpace Ξ] [OpensMeasurableSpace Ξ]
  [SecondCountableTopology Ξ] {Y : Lay K} (F : RowFam Ξ Y τ) (Sg T : Matrix K K ℝ) (P : Measure Ξ)

/-- The law of `(ξ, sol(ξ, z))`. -/
noncomputable def lawJ : Measure (Ξ × EuclideanSpace ℝ K) :=
  (P.prod (multivariateGaussian 0 Sg)).map (fun p => (p.1, F.sol p.1 T p.2))

lemma measurable_jsolM : Measurable fun p : Ξ × EuclideanSpace ℝ K => (p.1, F.sol p.1 T p.2) :=
  measurable_fst.prodMk (F.continuous_sol T).measurable

instance lawJ_prob [IsProbabilityMeasure P] : IsProbabilityMeasure (lawJ F Sg T P) := by
  unfold lawJ
  exact (Measure.isProbabilityMeasure_map_iff (measurable_jsolM F T).aemeasurable).2 inferInstance

lemma lawJ_fst [IsProbabilityMeasure P] : (lawJ F Sg T P).map Prod.fst = P := by
  rw [lawJ, Measure.map_map measurable_fst (measurable_jsolM F T)]
  exact (Measure.map_fst_prod).trans (by simp)

lemma lawJ_snd : (lawJ F Sg T P).map Prod.snd = lawF F Sg T P := by
  rw [lawJ, Measure.map_map measurable_snd (measurable_jsolM F T)]
  rfl

/-- `ξ ↦ E_z g(ξ, sol(ξ, z))`. -/
noncomputable def barJ (g : Ξ × EuclideanSpace ℝ K → ℝ) : Ξ → ℝ := Bridge.rE Sg fun ξ z => g (ξ, F.sol ξ T z)

lemma cont_gsol {g : Ξ × EuclideanSpace ℝ K → ℝ} (hg : Continuous g) :
    Continuous fun p : Ξ × EuclideanSpace ℝ K => g (p.1, F.sol p.1 T p.2) :=
  hg.comp (continuous_fst.prodMk (F.continuous_sol T))

lemma memLp_barJ [IsProbabilityMeasure P] {g : Ξ × EuclideanSpace ℝ K → ℝ} (hg : Continuous g) {B : ℝ}
    (hB : ∀ q, |g q| ≤ B) : MemLp (barJ F Sg T g) 2 P :=
  memLp_rE Sg P (Φ := fun ξ z => g (ξ, F.sol ξ T z)) (cont_gsol F T hg) (h := fun _ => 0) (c₁ := B) (c₂ := 0)
    (by simp) le_rfl fun ξ z => by simpa using hB (ξ, F.sol ξ T z)

lemma integral_lawJ [IsProbabilityMeasure P] {g : Ξ × EuclideanSpace ℝ K → ℝ} (hg : Continuous g) {B : ℝ}
    (hB : ∀ q, |g q| ≤ B) : ∫ q, g q ∂(lawJ F Sg T P) = ∫ x, barJ F Sg T g x ∂P := by
  have hi : Integrable (fun p : Ξ × EuclideanSpace ℝ K => g (p.1, F.sol p.1 T p.2))
      (P.prod (multivariateGaussian 0 Sg)) :=
    (integrable_const B).mono' (cont_gsol F T hg).aestronglyMeasurable (ae_of_all _ fun p => hB _)
  rw [lawJ, integral_map (measurable_jsolM F T).aemeasurable hg.aestronglyMeasurable, integral_prod _ hi]
  rfl

/-- The average of `g(ξ_i, ·)` at `s = 0`. -/
lemma mean_sideJ {ι κ σ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] [Fintype σ]
    (x : σ → Ξ) (Q : MProb ι κ K τ) (e : σ → ι ⊕ κ) (hS : ∀ i, noiseCov (Q.ur (e i)) = Sg)
    {g : Ξ × EuclideanSpace ℝ K → ℝ} (hg : Continuous g) {B : ℝ} (hB : ∀ q, |g q| ≤ B) :
    ∫ w, (Fintype.card σ : ℝ)⁻¹ * ∑ i, g (x i, F.sol (x i) T (noiseMap (Q.ur (e i)) w))
      ∂(gaussPi (NC ι κ K + 1)) = (Fintype.card σ : ℝ)⁻¹ * ∑ i, barJ F Sg T g (x i) := by
  have hc : ∀ i, Continuous fun z => g (x i, F.sol (x i) T z) := fun i =>
    cont_fix (f := fun x z => g (x, F.sol x T z)) (cont_gsol F T hg) (x i)
  have hi : ∀ i, Integrable (fun w => g (x i, F.sol (x i) T (noiseMap (Q.ur (e i)) w)))
      (gaussPi (NC ι κ K + 1)) := fun i =>
    PopProb.int_row Q (e i) (f := fun z => g (x i, F.sol (x i) T z)) (hc i) (c₁ := B) (c₂ := 0)
      fun z => by simpa using hB (x i, F.sol (x i) T z)
  rw [integral_const_mul, integral_finsetSum _ fun i _ => hi i]
  congr 1
  exact sum_congr rfl fun i _ => PopProb.law_row Q (e i) (hS i) (f := fun z => g (x i, F.sol (x i) T z)) (hc i)

end LawJ

/-- A function that is `L`-Lipschitz is pseudo-Lipschitz with `β = 1`. -/
lemma isPLip_of_lip {φ : EK → ℝ} {L : ℝ} (hL : 0 ≤ L) (h : ∀ a b, |φ a - φ b| ≤ L * ‖a - b‖) :
    IsPLip φ L 1 := fun a b => (h a b).trans (by
  have h1 := norm_nonneg a
  have h2 := norm_nonneg b
  exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hL (by linarith)) (norm_nonneg _))

lemma rms_one {σ : Type*} [Fintype σ] [Nonempty σ] :
    Real.sqrt (∑ _i : σ, ((1:ℝ) + 3) ^ 2 / (Fintype.card σ : ℝ)) ≤ 4 := by
  have hn : (Fintype.card σ : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have e : ∑ _i : σ, ((1:ℝ) + 3) ^ 2 / (Fintype.card σ : ℝ) = 4 ^ 2 := by
    rw [sum_const, card_univ, nsmul_eq_mul, mul_div_cancel₀ _ hn]; norm_num
  rw [e, Real.sqrt_sq (by norm_num)]

lemma abs_avg_le {σ : Type*} [Fintype σ] [Nonempty σ] {f : σ → ℝ} {B : ℝ} (h : ∀ i, |f i| ≤ B) :
    |(Fintype.card σ : ℝ)⁻¹ * ∑ i, f i| ≤ B := by
  have hn : (0:ℝ) < Fintype.card σ := Nat.cast_pos.2 Fintype.card_pos
  rw [abs_mul, abs_of_pos (inv_pos.2 hn), inv_mul_le_iff₀ hn]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun i _ => h i).trans ?_)
  simp

/-! ### From bounded Lipschitz functions to the full statements -/

section Gen

variable {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedAddCommGroup E₂] [MeasurableSpace E₁] [BorelSpace E₁]
  [MeasurableSpace E₂] [BorelSpace E₂] [SecondCountableTopology E₁] [SecondCountableTopology E₂]
  {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {Pr : ∀ n, Measure (Ω n)}
  {σ : ℕ → Type*} [∀ n, Fintype (σ n)] [∀ n, Nonempty (σ n)]

lemma integrable_pairSq {J : Measure (E₁ × E₂)} [IsProbabilityMeasure J]
    (h1 : Integrable (fun x => ‖x‖ ^ 2) (J.map Prod.fst)) (h2 : Integrable (fun x => ‖x‖ ^ 2) (J.map Prod.snd)) :
    Integrable (fun q : E₁ × E₂ => ‖q.1‖ ^ 2) J ∧ Integrable (fun q : E₁ × E₂ => ‖q.2‖ ^ 2) J :=
  ⟨(integrable_map_measure (cont_nsq _).aestronglyMeasurable measurable_fst.aemeasurable).1 h1,
    (integrable_map_measure (cont_nsq _).aestronglyMeasurable measurable_snd.aemeasurable).1 h2⟩

/-- **Quadratic growth for pairs**: the second moments of both components converge. -/
theorem quad_pair {J : Measure (E₁ × E₂)} [IsProbabilityMeasure J] (Y : ∀ n, Ω n → σ n → E₁ × E₂)
    (hbc : ∀ (g : E₁ × E₂ → ℝ) (M : ℝ), Continuous g → (∀ x, |g x| ≤ M) →
      W2.ConvP Pr (fun n ω => empM (Y n ω)) J g)
    (h1 : Integrable (fun x => ‖x‖ ^ 2) (J.map Prod.fst)) (h2 : Integrable (fun x => ‖x‖ ^ 2) (J.map Prod.snd))
    (c1 : W2.ConvP Pr (fun n ω => empM fun i => (Y n ω i).1) (J.map Prod.fst) fun x => ‖x‖ ^ 2)
    (c2 : W2.ConvP Pr (fun n ω => empM fun i => (Y n ω i).2) (J.map Prod.snd) fun x => ‖x‖ ^ 2)
    {f : E₁ × E₂ → ℝ} {C : ℝ} (hf : Continuous f) (hC : 0 ≤ C)
    (hfw : ∀ q, |f q| ≤ C * (1 + ‖q.1‖ ^ 2 + ‖q.2‖ ^ 2)) :
    W2.ConvP Pr (fun n ω => empM (Y n ω)) J f := by
  obtain ⟨i1, i2⟩ := integrable_pairSq h1 h2
  have hwc : Continuous fun q : E₁ × E₂ => 1 + ‖q.1‖ ^ 2 + ‖q.2‖ ^ 2 := by fun_prop
  have hw : Integrable (fun q : E₁ × E₂ => 1 + ‖q.1‖ ^ 2 + ‖q.2‖ ^ 2) J := ((integrable_const 1).add i1).add i2
  have hI : ∫ q, (1 + ‖q.1‖ ^ 2 + ‖q.2‖ ^ 2) ∂J =
      1 + ∫ x, ‖x‖ ^ 2 ∂(J.map Prod.fst) + ∫ x, ‖x‖ ^ 2 ∂(J.map Prod.snd) := by
    have e1 := integral_add (μ := J) (f := fun q : E₁ × E₂ => 1 + ‖q.1‖ ^ 2)
      (g := fun q => ‖q.2‖ ^ 2) ((integrable_const 1).add i1) i2
    have e2 := integral_add (μ := J) (f := fun _ : E₁ × E₂ => (1 : ℝ))
      (g := fun q => ‖q.1‖ ^ 2) (integrable_const 1) i1
    rw [e1, e2, integral_map measurable_fst.aemeasurable (cont_nsq _).aestronglyMeasurable,
      integral_map measurable_snd.aemeasurable (cont_nsq _).aestronglyMeasurable]
    simp
  refine W2.convP_quad (fun n ω => empM_prob _) hbc hwc (fun q => by positivity) hw
    (fun n ω => integrable_empM _ _) (fun t ht => ?_) hf hC hfw
  refine W2.tendsto_zero_of_sub (fun n => ?_) (c1 (t / 2) (half_pos ht)) (c2 (t / 2) (half_pos ht))
  intro ω hω
  simp only [Set.mem_setOf_eq, Set.mem_union, hI, integral_empM] at hω ⊢
  by_contra hc
  push Not at hc
  have hn : (Fintype.card (σ n) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have e : (Fintype.card (σ n) : ℝ)⁻¹ * ∑ i, (1 + ‖(Y n ω i).1‖ ^ 2 + ‖(Y n ω i).2‖ ^ 2) -
      (1 + ∫ x, ‖x‖ ^ 2 ∂(J.map Prod.fst) + ∫ x, ‖x‖ ^ 2 ∂(J.map Prod.snd)) =
      ((Fintype.card (σ n) : ℝ)⁻¹ * ∑ i, ‖(Y n ω i).1‖ ^ 2 - ∫ x, ‖x‖ ^ 2 ∂(J.map Prod.fst)) +
      ((Fintype.card (σ n) : ℝ)⁻¹ * ∑ i, ‖(Y n ω i).2‖ ^ 2 - ∫ x, ‖x‖ ^ 2 ∂(J.map Prod.snd)) := by
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    field_simp
    ring
  rw [e] at hω
  have := abs_add_le ((Fintype.card (σ n) : ℝ)⁻¹ * ∑ i, ‖(Y n ω i).1‖ ^ 2 - ∫ x, ‖x‖ ^ 2 ∂(J.map Prod.fst))
    ((Fintype.card (σ n) : ℝ)⁻¹ * ∑ i, ‖(Y n ω i).2‖ ^ 2 - ∫ x, ‖x‖ ^ 2 ∂(J.map Prod.snd))
  linarith [hc.1, hc.2]

lemma norm_prod_sq (q : E₁ × E₂) : ‖q‖ ^ 2 ≤ ‖q.1‖ ^ 2 + ‖q.2‖ ^ 2 := by
  rw [Prod.norm_def]
  rcases le_total ‖q.1‖ ‖q.2‖ with h | h
  · rw [max_eq_right h]; nlinarith [sq_nonneg ‖q.1‖]
  · rw [max_eq_left h]; nlinarith [sq_nonneg ‖q.2‖]

lemma integrable_prodSq {J : Measure (E₁ × E₂)} [IsProbabilityMeasure J]
    (h1 : Integrable (fun x => ‖x‖ ^ 2) (J.map Prod.fst)) (h2 : Integrable (fun x => ‖x‖ ^ 2) (J.map Prod.snd)) :
    Integrable (fun q : E₁ × E₂ => ‖q‖ ^ 2) J := by
  obtain ⟨i1, i2⟩ := integrable_pairSq h1 h2
  exact (i1.add i2).mono' (cont_nsq _).aestronglyMeasurable (ae_of_all _ fun q => by
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]; exact norm_prod_sq q)

lemma memLp_sqj {Ξ : Type*} [TopologicalSpace Ξ] [MeasurableSpace Ξ] [OpensMeasurableSpace Ξ] {P : Measure Ξ}
    {j : Ξ → E₁} (h4 : Integrable (fun x => ‖j x‖ ^ 4) P) (hj : Continuous j) : MemLp (fun x => ‖j x‖ ^ 2) 2 P := by
  have hm : AEStronglyMeasurable (fun x => ‖j x‖ ^ 2) P :=
    (by fun_prop : Continuous fun x => ‖j x‖ ^ 2).measurable.aestronglyMeasurable
  refine (memLp_two_iff_integrable_sq hm).2 (h4.congr (ae_of_all _ fun x => ?_))
  simp only; ring

lemma int_sqj {Ξ : Type*} [TopologicalSpace Ξ] [MeasurableSpace Ξ] [OpensMeasurableSpace Ξ] {P : Measure Ξ}
    [IsProbabilityMeasure P] {j : Ξ → E₁} (h4 : Integrable (fun x => ‖j x‖ ^ 4) P) (hj : Continuous j) :
    Integrable (fun x => ‖x‖ ^ 2) (P.map j) :=
  (integrable_map_measure (cont_nsq _).aestronglyMeasurable hj.measurable.aemeasurable).2
    ((memLp_sqj h4 hj).integrable one_le_two)

end Gen

namespace PopProb

section Conv

variable {ΞL ΞR : Type*} [TopologicalSpace ΞL] [MeasurableSpace ΞL] [OpensMeasurableSpace ΞL]
  [SecondCountableTopology ΞL] [TopologicalSpace ΞR] [MeasurableSpace ΞR] [OpensMeasurableSpace ΞR]
  [SecondCountableTopology ΞR]
variable {S : Cols K} {P : PopProb S τ ΞL ΞR}
variable {ι κ : ℕ → Type*} [∀ n, Fintype (ι n)] [∀ n, Fintype (κ n)]
  [∀ n, DecidableEq (ι n)] [∀ n, DecidableEq (κ n)] [∀ n, Nonempty (ι n)] [∀ n, Nonempty (κ n)]

/-- **From conditional bounds to joint convergence in probability.** `X` is close to `Y` in `L¹(X)` on the good row
inputs, and `Y`, which depends on the row inputs only, converges to `c`. -/
theorem conv_quenched (Z : P.Sizes ι κ)
    (X : ∀ n, (((ι n → ΞL) × (κ n → ΞR)) × (Fin (NC (ι n) (κ n) K + 1) → ℝ)) → ℝ)
    (Y : ∀ n, ((ι n → ΞL) × (κ n → ΞR)) → ℝ) {c : ℝ}
    (hX : ∀ n, Measurable (X n)) (hY : ∀ n, Measurable (Y n)) {B : ℝ} (hXB : ∀ n q, |X n q| ≤ B)
    (hq : ∀ d : ℝ, 0 < d → ∃ C : ℝ, ∀ n w, P.GoodS P.fp (P.cst Z.hα 0 (Z.hnp n) (one_le_card (ι n))) d w →
      ∫ g, |X n (w, g) - Y n w| ∂(gaussPi (NC (ι n) (κ n) K + 1)) ≤
        C / Real.sqrt (P.cst Z.hα 0 (Z.hnp n) (one_le_card (ι n))).s)
    (hc : ∀ t : ℝ, 0 < t → Tendsto (fun n => ((Measure.pi fun _ : ι n => P.PL).prod
      (Measure.pi fun _ : κ n => P.PR)) {w | t ≤ |Y n w - c|}) atTop (𝓝 0))
    {t : ℝ} (ht : 0 < t) : Tendsto (fun n => P.PJ (ι n) (κ n) {q | t ≤ |X n q - c|}) atTop (𝓝 0) := by
  have := P.pL
  have := P.pR
  set Q := fun n => P.cst Z.hα 0 (Z.hnp n) (one_le_card (ι n)) with hQ
  have hs : Tendsto (fun n => Real.sqrt (Q n).s) atTop atTop := by
    simp only [Est.Consts.s]
    exact Real.tendsto_sqrt_atTop.comp (Real.tendsto_sqrt_atTop.comp Z.hn)
  have ht2 := half_pos ht
  refine ENNReal.tendsto_atTop_zero.2 fun ε hε => ?_
  have hε2 : 0 < ε / 2 := ENNReal.half_pos hε.ne'
  obtain ⟨d, hd1, hd⟩ := (((P.tendsto_errG P.fp 0).eventually (ge_mem_nhds hε2)).and
    (eventually_gt_atTop 0)).exists
  have hd1' : P.errG P.fp d ≤ ε / 2 := le_trans le_self_add hd1
  obtain ⟨C, hC⟩ := hq d hd
  -- the bound for one `n`
  have hb : ∀ n, P.PJ (ι n) (κ n) {q | t ≤ |X n q - c|} ≤ P.errG P.fp d +
      (ENNReal.ofReal (C / Real.sqrt (Q n).s / (t / 2)) + ((Measure.pi fun _ : ι n => P.PL).prod
        (Measure.pi fun _ : κ n => P.PR)) {w | t / 2 ≤ |Y n w - c|}) := fun n => by
    set A : Set (((ι n → ΞL) × (κ n → ΞR)) × (Fin (NC (ι n) (κ n) K + 1) → ℝ)) :=
      {q | t / 2 ≤ |X n q - Y n q.1|} with hA
    have hAm : MeasurableSet A :=
      measurableSet_le measurable_const (((hX n).sub ((hY n).comp measurable_fst)).abs)
    have hsub : {q | t ≤ |X n q - c|} ⊆ A ∪ {q | q.1 ∈ {w | t / 2 ≤ |Y n w - c|}} := fun q hq' => by
      by_contra h
      simp only [hA, Set.mem_union, Set.mem_setOf_eq, not_or, not_le] at h hq'
      have := abs_sub_le (X n q) (Y n q.1) c
      linarith [h.1, h.2]
    have h1 : P.PJ (ι n) (κ n) A ≤ P.errG P.fp d + ENNReal.ofReal (C / Real.sqrt (Q n).s / (t / 2)) := by
      refine (prod_le_of_sections _ (gaussPi (NC (ι n) (κ n) K + 1)) hAm {w | P.GoodS P.fp (Q n) d w}
        (ε := ENNReal.ofReal (C / Real.sqrt (Q n).s / (t / 2))) fun w hw => ?_).trans ?_
      · have hm : Measurable fun g => X n (w, g) := (hX n).comp measurable_prodMk_left
        have hi : Integrable (fun g => |X n (w, g) - Y n w|) (gaussPi (NC (ι n) (κ n) K + 1)) :=
          (((integrable_const B).mono' hm.aestronglyMeasurable (ae_of_all _ fun g => hXB n _)).sub
            (integrable_const _)).abs
        have hmk := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun g => abs_nonneg (X n (w, g) - Y n w))
          hi (t / 2)
        have h2 := hmk.trans (hC n w hw)
        have h3 : (gaussPi (NC (ι n) (κ n) K + 1)).real {g | t / 2 ≤ |X n (w, g) - Y n w|} ≤
            C / Real.sqrt (Q n).s / (t / 2) := by
          rw [le_div_iff₀ ht2, mul_comm]; exact h2
        rw [← ENNReal.ofReal_toReal (measure_ne_top (gaussPi (NC (ι n) (κ n) K + 1)) _)]
        exact ENNReal.ofReal_le_ofReal h3
      · exact add_le_add (P.goodS_prob P.fp (Q n) rfl Z.mL Z.mR hd) le_rfl
    refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
    rw [← add_assoc]
    exact add_le_add h1 (prod_fst_le _ _ _)
  have h0 : Tendsto (fun n => ENNReal.ofReal (C / Real.sqrt (Q n).s / (t / 2)) +
      ((Measure.pi fun _ : ι n => P.PL).prod (Measure.pi fun _ : κ n => P.PR)) {w | t / 2 ≤ |Y n w - c|})
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun n => C / Real.sqrt (Q n).s / (t / 2)) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := C)).div_atTop hs |>.div_const (t / 2)
    simpa using (ENNReal.tendsto_ofReal h1).add (hc _ ht2)
  obtain ⟨N, hN⟩ := ENNReal.tendsto_atTop_zero.1 h0 _ hε2
  exact ⟨N, fun n hn => (hb n).trans ((add_le_add hd1' (hN n hn)).trans (ENNReal.add_halves ε).le)⟩

/-- The law of large numbers for the `L`-inputs. -/
lemma lln_inL (Z : P.Sizes ι κ) {Y : ΞL → ℝ} (hY : MemLp Y 2 P.PL) (t : ℝ) (ht : 0 < t) :
    Tendsto (fun n => ((Measure.pi fun _ : ι n => P.PL).prod (Measure.pi fun _ : κ n => P.PR))
      {w | t ≤ |(Fintype.card (ι n) : ℝ)⁻¹ * ∑ i, Y (w.1 i) - ∫ x, Y x ∂P.PL|}) atTop (𝓝 0) := by
  have := P.pL
  have := P.pR
  have h0 : Tendsto (fun n => ENNReal.ofReal (variance Y P.PL / ((Fintype.card (ι n) : ℝ) * t ^ 2)))
      atTop (𝓝 0) := by
    have : Tendsto (fun n => variance Y P.PL / ((Fintype.card (ι n) : ℝ) * t ^ 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (Z.hn.atTop_mul_const (by positivity))
    simpa using ENNReal.tendsto_ofReal this
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0 (fun _ => bot_le) fun n =>
    (prod_fst_le (Measure.pi fun _ : ι n => P.PL) (Measure.pi fun _ : κ n => P.PR)
      {ξ | t ≤ |(Fintype.card (ι n) : ℝ)⁻¹ * ∑ i, Y (ξ i) - ∫ x, Y x ∂P.PL|}).trans (lln_cheb P.PL hY ht)

/-- The law of large numbers for the `R`-inputs. -/
lemma lln_inR (Z : P.Sizes ι κ) {Y : ΞR → ℝ} (hY : MemLp Y 2 P.PR) (t : ℝ) (ht : 0 < t) :
    Tendsto (fun n => ((Measure.pi fun _ : ι n => P.PL).prod (Measure.pi fun _ : κ n => P.PR))
      {w | t ≤ |(Fintype.card (κ n) : ℝ)⁻¹ * ∑ j, Y (w.2 j) - ∫ x, Y x ∂P.PR|}) atTop (𝓝 0) := by
  have := P.pL
  have := P.pR
  have h0 : Tendsto (fun n => ENNReal.ofReal (variance Y P.PR / ((Fintype.card (κ n) : ℝ) * t ^ 2)))
      atTop (𝓝 0) := by
    have : Tendsto (fun n => variance Y P.PR / ((Fintype.card (κ n) : ℝ) * t ^ 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (Z.hp.atTop_mul_const (by positivity))
    simpa using ENNReal.tendsto_ofReal this
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0 (fun _ => bot_le) fun n =>
    (prod_snd_le (Measure.pi fun _ : ι n => P.PL) (Measure.pi fun _ : κ n => P.PR)
      {ς | t ≤ |(Fintype.card (κ n) : ℝ)⁻¹ * ∑ j, Y (ς j) - ∫ x, Y x ∂P.PR|}).trans (lln_cheb P.PR hY ht)

variable (P) in
/-- The pairs `(ξ_i, ℓ_i)`. -/
noncomputable def pairL {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (q : ((ι → ΞL) × (κ → ΞR)) × (Fin (NC ι κ K + 1) → ℝ)) (i : ι) : ΞL × EuclideanSpace ℝ K :=
  (q.1.1 i, P.rows q (Sum.inl i))

variable (P) in
/-- The pairs `(ς_j, ρ_j)`. -/
noncomputable def pairR {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (q : ((ι → ΞL) × (κ → ΞR)) × (Fin (NC ι κ K + 1) → ℝ)) (j : κ) : ΞR × EuclideanSpace ℝ K :=
  (q.1.2 j, P.rows q (Sum.inr j))

variable (P) in
/-- The limit law of `(ξ_i, ℓ_i)`. -/
noncomputable def limJL : Measure (ΞL × EuclideanSpace ℝ K) := lawJ P.FL P.fp.QR (-P.fp.χR) P.PL

variable (P) in
/-- The limit law of `(ς_j, ρ_j)`. -/
noncomputable def limJR : Measure (ΞR × EuclideanSpace ℝ K) :=
  lawJ P.FR (P.α • P.fp.QL) (-(P.α • P.fp.χL)) P.PR

instance limJL_prob : IsProbabilityMeasure P.limJL := by
  have := P.pL; unfold limJL; infer_instance

instance limJR_prob : IsProbabilityMeasure P.limJR := by
  have := P.pR; unfold limJR; infer_instance

lemma continuous_pairL {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] (i : ι) :
    Continuous fun q : ((ι → ΞL) × (κ → ΞR)) × (Fin (NC ι κ K + 1) → ℝ) => P.pairL q i :=
  ((continuous_apply i).comp (continuous_fst.comp continuous_fst)).prodMk (P.continuous_rows _)

lemma continuous_pairR {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] (j : κ) :
    Continuous fun q : ((ι → ΞL) × (κ → ΞR)) × (Fin (NC ι κ K + 1) → ℝ) => P.pairR q j :=
  ((continuous_apply j).comp (continuous_snd.comp continuous_fst)).prodMk (P.continuous_rows _)

/-- **Joint row averages, `L`-rows**: `g` is continuous, bounded, and Lipschitz in `a` uniformly in `ξ`. -/
theorem convJL (Z : P.Sizes ι κ) {g : ΞL × EuclideanSpace ℝ K → ℝ} (hg : Continuous g) {B L : ℝ}
    (hB : ∀ q, |g q| ≤ B) (hL0 : 0 ≤ L) (hL : ∀ ξ a b, |g (ξ, a) - g (ξ, b)| ≤ L * ‖a - b‖) :
    W2.ConvP (fun n => P.PJ (ι n) (κ n)) (fun n q => empM (P.pairL q)) P.limJL g := by
  have := P.pL
  have := P.pR
  intro t ht
  have hm := memLp_barJ P.FL P.fp.QR (-P.fp.χR) P.PL hg hB
  have hbm : Measurable (barJ P.FL P.fp.QR (-P.fp.χR) g) :=
    (RowSide.stronglyMeasurable_rowE P.fp.QR (cont_gsol P.FL (-P.fp.χR) hg)).measurable
  have hsc : ∀ n, SameScalars (P.cst Z.hα 0 (Z.hnp n) (one_le_card (ι n)))
      (P.cst Z.hα 0 (Z.hnp 0) (one_le_card (ι 0))) := fun n => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have : Nonempty K := Z.hA.to_type
  refine (conv_quenched Z (fun n q => (Fintype.card (ι n) : ℝ)⁻¹ * ∑ i, g (P.pairL q i))
    (fun n w => (Fintype.card (ι n) : ℝ)⁻¹ * ∑ i, barJ P.FL P.fp.QR (-P.fp.χR) g (w.1 i))
    (c := ∫ x, barJ P.FL P.fp.QR (-P.fp.χR) g x ∂P.PL)
    (fun n => ?_) (fun n => ?_) (B := B) (fun n q => abs_avg_le fun i => hB _) (fun d hd => ?_)
    (fun t ht => lln_inL Z hm t ht) ht).congr fun n => ?_
  · exact (continuous_const.mul (continuous_finsetSum _ fun i _ => hg.comp (continuous_pairL i))).measurable
  · exact (Finset.measurable_sum _ fun i _ =>
      hbm.comp ((measurable_pi_apply i).comp measurable_fst)).const_mul _
  · refine ⟨2 * (L * (4 + 2) * P.Mo P.fp d) +
      P.rateE P.fp (P.cst Z.hα 0 (Z.hnp 0) (one_le_card (ι 0))) d _ _ (plA_L hL0 (by norm_num : (0:ℝ) ≤ 4))
        (plB_L (K := K) hL0 (by norm_num : (0:ℝ) ≤ 4)), fun n w hw => ?_⟩
    have h := (P.rates_msr (P.cst_hyps Z.hα 0 (Z.hnp n) (one_le_card (ι n))) Z.hA P.fp_spec hd.le
      (ξ := w.1) (ς := w.2) hw).plipL 1 ⟨zero_le_one, le_rfl⟩ (fun i a => g (w.1 i, a)) (fun _ => 1) L 4 hL0 (by norm_num)
      (fun _ => zero_le_one) (fun i => isPLip_of_lip hL0 (hL (w.1 i))) rms_one
    rw [P.rateE_congr P.fp (hsc n)] at h
    have e : ∫ z, (Fintype.card (ι n) : ℝ)⁻¹ * ∑ i, g (w.1 i,
        rowL (Sum.inl i) ((P.inst P.fp w.1 w.2).core.X (θs 0 z))) ∂(gaussPi (NC (ι n) (κ n) K + 1)) =
        (Fintype.card (ι n) : ℝ)⁻¹ * ∑ i, barJ P.FL P.fp.QR (-P.fp.χR) g (w.1 i) := by
      simp_rw [P.xL_eq P.fp w.1 w.2]
      exact mean_sideJ P.FL P.fp.QR (-P.fp.χR) w.1 (P.inst P.fp w.1 w.2) Sum.inl
        (fun i => (P.inst P.fp w.1 w.2).noiseCov_ur (Sum.inl i)) hg hB
    rw [e] at h
    exact h
  · simp only [integral_empM' _ hg.measurable, limJL, integral_lawJ P.FL P.fp.QR (-P.fp.χR) P.PL hg hB]

/-- **Joint row averages, `R`-rows.** -/
theorem convJR (Z : P.Sizes ι κ) {g : ΞR × EuclideanSpace ℝ K → ℝ} (hg : Continuous g) {B L : ℝ}
    (hB : ∀ q, |g q| ≤ B) (hL0 : 0 ≤ L) (hL : ∀ ξ a b, |g (ξ, a) - g (ξ, b)| ≤ L * ‖a - b‖) :
    W2.ConvP (fun n => P.PJ (ι n) (κ n)) (fun n q => empM (P.pairR q)) P.limJR g := by
  have := P.pL
  have := P.pR
  intro t ht
  set Sg := P.α • P.fp.QL with hSg
  set T := -(P.α • P.fp.χL) with hT
  have hm := memLp_barJ P.FR Sg T P.PR hg hB
  have hbm : Measurable (barJ P.FR Sg T g) :=
    (RowSide.stronglyMeasurable_rowE Sg (cont_gsol P.FR T hg)).measurable
  have hsc : ∀ n, SameScalars (P.cst Z.hα 0 (Z.hnp n) (one_le_card (ι n)))
      (P.cst Z.hα 0 (Z.hnp 0) (one_le_card (ι 0))) := fun n => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have : Nonempty K := Z.hA.to_type
  refine (conv_quenched Z (fun n q => (Fintype.card (κ n) : ℝ)⁻¹ * ∑ j, g (P.pairR q j))
    (fun n w => (Fintype.card (κ n) : ℝ)⁻¹ * ∑ j, barJ P.FR Sg T g (w.2 j))
    (c := ∫ x, barJ P.FR Sg T g x ∂P.PR)
    (fun n => ?_) (fun n => ?_) (B := B) (fun n q => abs_avg_le fun i => hB _) (fun d hd => ?_)
    (fun t ht => lln_inR Z hm t ht) ht).congr fun n => ?_
  · exact (continuous_const.mul (continuous_finsetSum _ fun i _ => hg.comp (continuous_pairR i))).measurable
  · exact (Finset.measurable_sum _ fun i _ =>
      hbm.comp ((measurable_pi_apply i).comp measurable_snd)).const_mul _
  · refine ⟨2 * (L * (4 + 2 * Real.sqrt P.α) * P.Mo P.fp d) +
      P.rateE P.fp (P.cst Z.hα 0 (Z.hnp 0) (one_le_card (ι 0))) d _ _
        (plA_R Z.hα.le hL0 (by norm_num : (0:ℝ) ≤ 4))
        (plB_R (K := K) Z.hα.le hL0 (by norm_num : (0:ℝ) ≤ 4)), fun n w hw => ?_⟩
    have hα : (Fintype.card (ι n) : ℝ) / (Fintype.card (κ n) : ℝ) = P.α :=
      np_ratio (P.cst Z.hα 0 (Z.hnp n) (one_le_card (ι n)))
    have h := (P.rates_msr (P.cst_hyps Z.hα 0 (Z.hnp n) (one_le_card (ι n))) Z.hA P.fp_spec hd.le
      (ξ := w.1) (ς := w.2) hw).plipR 1 ⟨zero_le_one, le_rfl⟩ (fun j a => g (w.2 j, a)) (fun _ => 1) L 4 hL0 (by norm_num)
      (fun _ => zero_le_one) (fun j => isPLip_of_lip hL0 (hL (w.2 j))) rms_one
    rw [P.rateE_congr P.fp (hsc n)] at h
    have e : ∫ z, (Fintype.card (κ n) : ℝ)⁻¹ * ∑ j, g (w.2 j,
        rowL (Sum.inr j) ((P.inst P.fp w.1 w.2).core.X (θs 0 z))) ∂(gaussPi (NC (ι n) (κ n) K + 1)) =
        (Fintype.card (κ n) : ℝ)⁻¹ * ∑ j, barJ P.FR Sg T g (w.2 j) := by
      simp_rw [P.xR_eq P.fp w.1 w.2 hα]
      exact mean_sideJ P.FR Sg T w.2 (P.inst P.fp w.1 w.2) Sum.inr
        (fun j => by rw [hSg, ← hα]; exact (P.inst P.fp w.1 w.2).noiseCov_ur (Sum.inr j)) hg hB
    rw [e] at h
    exact h
  · simp only [integral_empM' _ hg.measurable, limJR, integral_lawJ P.FR _ _ P.PR hg hB]; rfl

end Conv

section Lside

variable {ΞL ΞR : Type*} [TopologicalSpace ΞL] [MeasurableSpace ΞL] [OpensMeasurableSpace ΞL]
  [SecondCountableTopology ΞL] [TopologicalSpace ΞR] [MeasurableSpace ΞR] [OpensMeasurableSpace ΞR]
  [SecondCountableTopology ΞR]
  {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
variable {S : Cols K} {P : PopProb S τ ΞL ΞR}
variable {ι κ : ℕ → Type*} [∀ n, Fintype (ι n)] [∀ n, Fintype (κ n)]
  [∀ n, DecidableEq (ι n)] [∀ n, DecidableEq (κ n)] [∀ n, Nonempty (ι n)] [∀ n, Nonempty (κ n)]

variable (P) in
/-- The pairs `(j(ξ), row)`, for a readout `j` of the input. -/
noncomputable def pairJL (j : ΞL → E) {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (q : ((ι → ΞL) × (κ → ΞR)) × (Fin (NC ι κ K + 1) → ℝ)) (i : ι) : E × EuclideanSpace ℝ K :=
  (j (P.pairL q i).1, (P.pairL q i).2)

variable (P) in
/-- The limit law of `(j(ξ), row)`. -/
noncomputable def limJLj (j : ΞL → E) : Measure (E × EuclideanSpace ℝ K) :=
  P.limJL.map fun q => (j q.1, q.2)

lemma cont_jL {j : ΞL → E} (hj : Continuous j) :
    Continuous fun q : ΞL × EuclideanSpace ℝ K => (j q.1, q.2) :=
  (hj.comp continuous_fst).prodMk continuous_snd

lemma limJLj_prob {j : ΞL → E} (hj : Continuous j) : IsProbabilityMeasure (P.limJLj j) := by
  unfold limJLj
  exact (Measure.isProbabilityMeasure_map_iff (cont_jL hj).measurable.aemeasurable).2 inferInstance

lemma limJLj_fst {j : ΞL → E} (hj : Continuous j) :
    (P.limJLj j).map Prod.fst = P.PL.map j := by
  have := P.pL
  rw [limJLj, Measure.map_map measurable_fst (cont_jL hj).measurable]
  have e : P.limJL.map Prod.fst = P.PL := lawJ_fst P.FL _ _ P.PL
  rw [← e, Measure.map_map hj.measurable measurable_fst]
  rfl

lemma limJLj_snd {j : ΞL → E} (hj : Continuous j) : (P.limJLj j).map Prod.snd = P.limL := by
  rw [limJLj, Measure.map_map measurable_snd (cont_jL hj).measurable]
  exact lawJ_snd P.FL _ _ P.PL

/-- **`thm:obs-w2`(ii) for an MSR action, jointly with a continuous readout `j(ξ)` of the row inputs, `L`-rows**: bounded a.e. continuous test functions,
and continuous ones of quadratic growth if the inputs have finite fourth moments. -/
theorem weakJL (Z : P.Sizes ι κ) {j : ΞL → E} (hj : Continuous j) :
    (∀ (f : E × EuclideanSpace ℝ K → ℝ) (M : ℝ), Measurable f → (∀ q, |f q| ≤ M) →
      (∀ᵐ q ∂(P.limJLj j), ContinuousAt f q) →
      W2.ConvP (fun n => P.PJ (ι n) (κ n)) (fun n q => empM (P.pairJL j q)) (P.limJLj j) f) ∧
    (Integrable (fun x => ‖j x‖ ^ 4) P.PL →
      ∀ (f : E × EuclideanSpace ℝ K → ℝ) (C : ℝ), Continuous f → 0 ≤ C →
      (∀ q, |f q| ≤ C * (1 + ‖q.1‖ ^ 2 + ‖q.2‖ ^ 2)) →
      W2.ConvP (fun n => P.PJ (ι n) (κ n)) (fun n q => empM (P.pairJL j q)) (P.limJLj j) f) := by
  have := P.pL
  have := limJLj_prob (P := P) hj
  have hae : ∀ (f : E × EuclideanSpace ℝ K → ℝ) (M : ℝ), Measurable f → (∀ q, |f q| ≤ M) →
      (∀ᵐ q ∂(P.limJLj j), ContinuousAt f q) →
      W2.ConvP (fun n => P.PJ (ι n) (κ n)) (fun n q => empM (P.pairJL j q)) (P.limJLj j) f :=
    fun f M hfm hM hc => W2.convP_aecont (fun n ω => empM_prob _) (fun Kg g M hg hM => by
      have hgj : Continuous fun q : ΞL × EuclideanSpace ℝ K => g (j q.1, q.2) :=
        hg.continuous.comp (cont_jL (K := K) hj)
      refine convP_congr (f := fun q : ΞL × EuclideanSpace ℝ K => g (j q.1, q.2)) (fun n ω => ?_) ?_
        (convJL Z (g := fun q => g (j q.1, q.2)) hgj (fun q => hM _) Kg.2 fun ξ a b => ?_)
      · rw [integral_empM' _ hg.continuous.measurable, integral_empM' _ hgj.measurable]; rfl
      · rw [limJLj, integral_map (cont_jL hj).measurable.aemeasurable hg.continuous.aestronglyMeasurable]
      · have h := hg.dist_le_mul (j ξ, a) (j ξ, b)
        rwa [Real.dist_eq, Prod.dist_eq, dist_self, max_eq_right dist_nonneg, dist_eq_norm] at h) hfm hM hc
  refine ⟨hae, fun h4 f C hf hC hfw => ?_⟩
  have e1 := limJLj_fst (P := P) hj
  have e2 := limJLj_snd (P := P) hj
  have m2 := memLp_sqj h4 hj
  have eI : ∫ x, ‖x‖ ^ 2 ∂(P.PL.map j) = ∫ x, ‖j x‖ ^ 2 ∂P.PL :=
    integral_map hj.measurable.aemeasurable (cont_nsq _).aestronglyMeasurable
  refine quad_pair (fun n q => P.pairJL j q) (fun g M hg hM => hae g M hg.measurable hM
    (ae_of_all _ fun x => hg.continuousAt)) ?_ ?_ ?_ ?_ hf hC hfw
  · rw [e1]; exact int_sqj h4 hj
  · rw [e2]; exact sq_of_one (integrable_sq_lawF P.FL P.fp.QR P.PL P.fp.sokL Z.mL)
  · rw [e1]
    intro t ht
    rw [eI]
    have hp : ∀ n, {q : ((ι n → ΞL) × (κ n → ΞR)) × (Fin (NC (ι n) (κ n) K + 1) → ℝ) |
        t ≤ |∫ x, ‖x‖ ^ 2 ∂(empM fun i => (P.pairJL j q i).1) - ∫ x, ‖j x‖ ^ 2 ∂P.PL|} =
        {q | q.1 ∈ {w : (ι n → ΞL) × (κ n → ΞR) | t ≤ |(Fintype.card (ι n) : ℝ)⁻¹ * ∑ i, ‖j (w.1 i)‖ ^ 2 -
          ∫ x, ‖j x‖ ^ 2 ∂P.PL|}} := fun n => by
      ext q; simp only [Set.mem_setOf_eq, integral_empM]; rfl
    have := P.pL
    have := P.pR
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (lln_inL Z m2 t ht) (fun _ => bot_le) fun n => ?_
    simp only [hp]
    exact prod_fst_le _ _ _
  · rw [e2]; exact (weakL Z).2.1

/-- **`thm:obs-w2`(ii) in `L¹`, jointly with a continuous readout `j(ξ)` of the row inputs, `L`-rows.** -/
theorem weakJL_L1 (Z : P.Sizes ι κ) {j : ΞL → E} (hj : Continuous j) {f : E × EuclideanSpace ℝ K → ℝ} (hfm : Measurable f) {M : ℝ}
    (hM0 : 0 ≤ M) (hM : ∀ q, |f q| ≤ M) (hc : ∀ᵐ q ∂(P.limJLj j), ContinuousAt f q) :
    Tendsto (fun n => ∫ q, |∫ y, f y ∂(empM (P.pairJL j q)) - ∫ y, f y ∂(P.limJLj j)| ∂(P.PJ (ι n) (κ n)))
      atTop (𝓝 0) := by
  have := limJLj_prob (P := P) hj
  refine W2.convL1_of_convP (fun n => P.PJ_prob) (fun n q => empM_prob _) hfm.aestronglyMeasurable hM0 hM
    (fun _ _ => hfm.aestronglyMeasurable) (fun n => ?_) ((weakJL Z hj).1 f M hfm hM hc)
  simp only [integral_empM' _ hfm]
  exact (Finset.measurable_sum _ fun i _ => hfm.comp ((cont_jL hj).comp (continuous_pairL i)).measurable).const_mul _

/-- **`thm:obs-w2`(i) for an MSR action, jointly with a continuous readout `j(ξ)` of the row inputs, `L`-rows** (sup-norm metric on `Ξ × ℝ^k`). -/
theorem w2JL [ProperSpace E] (Z : P.Sizes ι κ) {j : ΞL → E} (hj : Continuous j) (h4 : Integrable (fun x => ‖j x‖ ^ 4) P.PL) :
    ∀ ε : ℝ, 0 < ε → Tendsto (fun n => P.PJ (ι n) (κ n)
      {q | ENNReal.ofReal ε ≤ W2.W2sq (empM (P.pairJL j q)) (P.limJLj j)}) atTop (𝓝 0) := by
  have := P.pL
  have := limJLj_prob (P := P) hj
  refine W2.w2_of_convP (fun n q => empM_prob _) (fun n q => integrable_empM _ _) (integrable_prodSq ?_ ?_)
    fun f hf hb => (weakJL Z hj).2 h4 f 1 hf zero_le_one fun q => by
      rw [one_mul]; exact (hb q).trans (by linarith [norm_prod_sq q])
  · rw [limJLj_fst hj]; exact int_sqj h4 hj
  · rw [limJLj_snd hj]
    exact sq_of_one (integrable_sq_lawF P.FL P.fp.QR P.PL P.fp.sokL Z.mL)

end Lside

section Rside

variable {ΞL ΞR : Type*} [TopologicalSpace ΞL] [MeasurableSpace ΞL] [OpensMeasurableSpace ΞL]
  [SecondCountableTopology ΞL] [TopologicalSpace ΞR] [MeasurableSpace ΞR] [OpensMeasurableSpace ΞR]
  [SecondCountableTopology ΞR]
  {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
variable {S : Cols K} {P : PopProb S τ ΞL ΞR}
variable {ι κ : ℕ → Type*} [∀ n, Fintype (ι n)] [∀ n, Fintype (κ n)]
  [∀ n, DecidableEq (ι n)] [∀ n, DecidableEq (κ n)] [∀ n, Nonempty (ι n)] [∀ n, Nonempty (κ n)]

variable (P) in
/-- The pairs `(j(ξ), row)`, for a readout `j` of the input. -/
noncomputable def pairJR (j : ΞR → E) {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (q : ((ι → ΞL) × (κ → ΞR)) × (Fin (NC ι κ K + 1) → ℝ)) (i : κ) : E × EuclideanSpace ℝ K :=
  (j (P.pairR q i).1, (P.pairR q i).2)

variable (P) in
/-- The limit law of `(j(ξ), row)`. -/
noncomputable def limJRj (j : ΞR → E) : Measure (E × EuclideanSpace ℝ K) :=
  P.limJR.map fun q => (j q.1, q.2)

lemma cont_jR {j : ΞR → E} (hj : Continuous j) :
    Continuous fun q : ΞR × EuclideanSpace ℝ K => (j q.1, q.2) :=
  (hj.comp continuous_fst).prodMk continuous_snd

lemma limJRj_prob {j : ΞR → E} (hj : Continuous j) : IsProbabilityMeasure (P.limJRj j) := by
  unfold limJRj
  exact (Measure.isProbabilityMeasure_map_iff (cont_jR hj).measurable.aemeasurable).2 inferInstance

lemma limJRj_fst {j : ΞR → E} (hj : Continuous j) :
    (P.limJRj j).map Prod.fst = P.PR.map j := by
  have := P.pR
  rw [limJRj, Measure.map_map measurable_fst (cont_jR hj).measurable]
  have e : P.limJR.map Prod.fst = P.PR := lawJ_fst P.FR _ _ P.PR
  rw [← e, Measure.map_map hj.measurable measurable_fst]
  rfl

lemma limJRj_snd {j : ΞR → E} (hj : Continuous j) : (P.limJRj j).map Prod.snd = P.limR := by
  rw [limJRj, Measure.map_map measurable_snd (cont_jR hj).measurable]
  exact lawJ_snd P.FR _ _ P.PR

/-- **`thm:obs-w2`(ii) for an MSR action, jointly with a continuous readout `j(ξ)` of the row inputs, `R`-rows**: bounded a.e. continuous test functions,
and continuous ones of quadratic growth if the inputs have finite fourth moments. -/
theorem weakJR (Z : P.Sizes ι κ) {j : ΞR → E} (hj : Continuous j) :
    (∀ (f : E × EuclideanSpace ℝ K → ℝ) (M : ℝ), Measurable f → (∀ q, |f q| ≤ M) →
      (∀ᵐ q ∂(P.limJRj j), ContinuousAt f q) →
      W2.ConvP (fun n => P.PJ (ι n) (κ n)) (fun n q => empM (P.pairJR j q)) (P.limJRj j) f) ∧
    (Integrable (fun x => ‖j x‖ ^ 4) P.PR →
      ∀ (f : E × EuclideanSpace ℝ K → ℝ) (C : ℝ), Continuous f → 0 ≤ C →
      (∀ q, |f q| ≤ C * (1 + ‖q.1‖ ^ 2 + ‖q.2‖ ^ 2)) →
      W2.ConvP (fun n => P.PJ (ι n) (κ n)) (fun n q => empM (P.pairJR j q)) (P.limJRj j) f) := by
  have := P.pR
  have := limJRj_prob (P := P) hj
  have hae : ∀ (f : E × EuclideanSpace ℝ K → ℝ) (M : ℝ), Measurable f → (∀ q, |f q| ≤ M) →
      (∀ᵐ q ∂(P.limJRj j), ContinuousAt f q) →
      W2.ConvP (fun n => P.PJ (ι n) (κ n)) (fun n q => empM (P.pairJR j q)) (P.limJRj j) f :=
    fun f M hfm hM hc => W2.convP_aecont (fun n ω => empM_prob _) (fun Kg g M hg hM => by
      have hgj : Continuous fun q : ΞR × EuclideanSpace ℝ K => g (j q.1, q.2) :=
        hg.continuous.comp (cont_jR (K := K) hj)
      refine convP_congr (f := fun q : ΞR × EuclideanSpace ℝ K => g (j q.1, q.2)) (fun n ω => ?_) ?_
        (convJR Z (g := fun q => g (j q.1, q.2)) hgj (fun q => hM _) Kg.2 fun ξ a b => ?_)
      · rw [integral_empM' _ hg.continuous.measurable, integral_empM' _ hgj.measurable]; rfl
      · rw [limJRj, integral_map (cont_jR hj).measurable.aemeasurable hg.continuous.aestronglyMeasurable]
      · have h := hg.dist_le_mul (j ξ, a) (j ξ, b)
        rwa [Real.dist_eq, Prod.dist_eq, dist_self, max_eq_right dist_nonneg, dist_eq_norm] at h) hfm hM hc
  refine ⟨hae, fun h4 f C hf hC hfw => ?_⟩
  have e1 := limJRj_fst (P := P) hj
  have e2 := limJRj_snd (P := P) hj
  have m2 := memLp_sqj h4 hj
  have eI : ∫ x, ‖x‖ ^ 2 ∂(P.PR.map j) = ∫ x, ‖j x‖ ^ 2 ∂P.PR :=
    integral_map hj.measurable.aemeasurable (cont_nsq _).aestronglyMeasurable
  refine quad_pair (fun n q => P.pairJR j q) (fun g M hg hM => hae g M hg.measurable hM
    (ae_of_all _ fun x => hg.continuousAt)) ?_ ?_ ?_ ?_ hf hC hfw
  · rw [e1]; exact int_sqj h4 hj
  · rw [e2]; exact sq_of_one (integrable_sq_lawF P.FR (P.α • P.fp.QL) P.PR (P.fp.sokR P.α) Z.mR)
  · rw [e1]
    intro t ht
    rw [eI]
    have hp : ∀ n, {q : ((ι n → ΞL) × (κ n → ΞR)) × (Fin (NC (ι n) (κ n) K + 1) → ℝ) |
        t ≤ |∫ x, ‖x‖ ^ 2 ∂(empM fun i => (P.pairJR j q i).1) - ∫ x, ‖j x‖ ^ 2 ∂P.PR|} =
        {q | q.1 ∈ {w : (ι n → ΞL) × (κ n → ΞR) | t ≤ |(Fintype.card (κ n) : ℝ)⁻¹ * ∑ i, ‖j (w.2 i)‖ ^ 2 -
          ∫ x, ‖j x‖ ^ 2 ∂P.PR|}} := fun n => by
      ext q; simp only [Set.mem_setOf_eq, integral_empM]; rfl
    have := P.pL
    have := P.pR
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (lln_inR Z m2 t ht) (fun _ => bot_le) fun n => ?_
    simp only [hp]
    exact prod_fst_le _ _ _
  · rw [e2]; exact (weakR Z).2.1

/-- **`thm:obs-w2`(ii) in `L¹`, jointly with a continuous readout `j(ξ)` of the row inputs, `R`-rows.** -/
theorem weakJR_L1 (Z : P.Sizes ι κ) {j : ΞR → E} (hj : Continuous j) {f : E × EuclideanSpace ℝ K → ℝ} (hfm : Measurable f) {M : ℝ}
    (hM0 : 0 ≤ M) (hM : ∀ q, |f q| ≤ M) (hc : ∀ᵐ q ∂(P.limJRj j), ContinuousAt f q) :
    Tendsto (fun n => ∫ q, |∫ y, f y ∂(empM (P.pairJR j q)) - ∫ y, f y ∂(P.limJRj j)| ∂(P.PJ (ι n) (κ n)))
      atTop (𝓝 0) := by
  have := limJRj_prob (P := P) hj
  refine W2.convL1_of_convP (fun n => P.PJ_prob) (fun n q => empM_prob _) hfm.aestronglyMeasurable hM0 hM
    (fun _ _ => hfm.aestronglyMeasurable) (fun n => ?_) ((weakJR Z hj).1 f M hfm hM hc)
  simp only [integral_empM' _ hfm]
  exact (Finset.measurable_sum _ fun i _ => hfm.comp ((cont_jR hj).comp (continuous_pairR i)).measurable).const_mul _

/-- **`thm:obs-w2`(i) for an MSR action, jointly with a continuous readout `j(ξ)` of the row inputs, `R`-rows** (sup-norm metric on `Ξ × ℝ^k`). -/
theorem w2JR [ProperSpace E] (Z : P.Sizes ι κ) {j : ΞR → E} (hj : Continuous j) (h4 : Integrable (fun x => ‖j x‖ ^ 4) P.PR) :
    ∀ ε : ℝ, 0 < ε → Tendsto (fun n => P.PJ (ι n) (κ n)
      {q | ENNReal.ofReal ε ≤ W2.W2sq (empM (P.pairJR j q)) (P.limJRj j)}) atTop (𝓝 0) := by
  have := P.pR
  have := limJRj_prob (P := P) hj
  refine W2.w2_of_convP (fun n q => empM_prob _) (fun n q => integrable_empM _ _) (integrable_prodSq ?_ ?_)
    fun f hf hb => (weakJR Z hj).2 h4 f 1 hf zero_le_one fun q => by
      rw [one_mul]; exact (hb q).trans (by linarith [norm_prod_sq q])
  · rw [limJRj_fst hj]; exact int_sqj h4 hj
  · rw [limJRj_snd hj]
    exact sq_of_one (integrable_sq_lawF P.FR (P.α • P.fp.QL) P.PR (P.fp.sokR P.α) Z.mR)

end Rside

end PopProb

end FrozenCGMT.MSR
