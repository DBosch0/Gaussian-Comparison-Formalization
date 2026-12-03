/-
**Tools for `thm:obs-w2`(i)–(ii) at every `s ∈ [0,1]` and in `L¹`**, shared by the convex model and MSR actions.

* `conv_good`: bounds on good row inputs, with an error that tends to zero, and the convergence of the conditional mean
  give convergence in probability jointly over the row inputs and the Gaussian variables. `X` need not be bounded.
* `convL1_of_sq`: convergence in probability and bounded second moments give convergence in `L¹`.
* `avg_input_sq`: `E(n⁻¹Σ Y(ξ_i))² ≤ E Y(ξ)²`.
* **`RowConv`**: from test functions `g(ξ, a)` that are pseudo-Lipschitz in `a` uniformly in `ξ` (bounded Lipschitz
  ones and `‖a‖²`), the law of large numbers for the inputs, and `E(n⁻¹Σ‖ℓ_i‖²)² ≤ H`, to `thm:obs-w2`(i)–(ii) for the
  pairs `(j(ξ_i), ℓ_i)`, in probability and in `L¹` for both classes of test functions.
-/
import FrozenCGMT.MSR.JointLaw

open Finset MeasureTheory ProbabilityTheory Filter Topology FrozenCGMT.Gauss

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace FrozenCGMT.Bridge

open W2 (ConvP W2sq)
open MSR (quad_pair integrable_prodSq norm_prod_sq memLp_sqj int_sqj)
open MSR.PopProb (prod_fst_le)

/-! ### Convergence in probability and in `L¹` -/

/-- **From conditional bounds on good sets to joint convergence in probability.** -/
theorem conv_good {W G : ℕ → Type*} [∀ n, MeasurableSpace (W n)] [∀ n, MeasurableSpace (G n)]
    {PW : ∀ n, Measure (W n)} {PG : ∀ n, Measure (G n)} [∀ n, IsProbabilityMeasure (PW n)]
    [∀ n, IsProbabilityMeasure (PG n)] {X : ∀ n, W n × G n → ℝ} {Y : ∀ n, W n → ℝ} {c : ℝ}
    (hX : ∀ n, Measurable (X n)) (hY : ∀ n, Measurable (Y n))
    (hXi : ∀ n w, Integrable (fun g => X n (w, g)) (PG n))
    (hq : ∀ ε : ENNReal, 0 < ε → ∃ (A : ∀ n, Set (W n)) (r : ℕ → ℝ), Tendsto r atTop (𝓝 0) ∧
      (∀ᶠ n in atTop, PW n (A n)ᶜ ≤ ε) ∧ ∀ n, ∀ w ∈ A n, ∫ g, |X n (w, g) - Y n w| ∂(PG n) ≤ r n)
    (hc : ∀ t : ℝ, 0 < t → Tendsto (fun n => PW n {w | t ≤ |Y n w - c|}) atTop (𝓝 0))
    {t : ℝ} (ht : 0 < t) :
    Tendsto (fun n => ((PW n).prod (PG n)) {q | t ≤ |X n q - c|}) atTop (𝓝 0) := by
  have ht2 := half_pos ht
  refine ENNReal.tendsto_atTop_zero.2 fun ε hε => ?_
  have hε2 : 0 < ε / 2 := ENNReal.half_pos hε.ne'
  obtain ⟨A, r, hr, hA, hAr⟩ := hq _ hε2
  have hb : ∀ n, ((PW n).prod (PG n)) {q | t ≤ |X n q - c|} ≤ PW n (A n)ᶜ +
      (ENNReal.ofReal (r n / (t / 2)) + PW n {w | t / 2 ≤ |Y n w - c|}) := fun n => by
    set D : Set (W n × G n) := {q | t / 2 ≤ |X n q - Y n q.1|} with hD
    have hDm : MeasurableSet D :=
      measurableSet_le measurable_const (((hX n).sub ((hY n).comp measurable_fst)).abs)
    have hsub : {q | t ≤ |X n q - c|} ⊆ D ∪ {q | q.1 ∈ {w | t / 2 ≤ |Y n w - c|}} := fun q hq' => by
      by_contra h
      simp only [hD, Set.mem_union, Set.mem_ofPred_eq, not_or, not_le] at h hq'
      have := abs_sub_le (X n q) (Y n q.1) c
      linarith [h.1, h.2]
    have h1 : ((PW n).prod (PG n)) D ≤ PW n (A n)ᶜ + ENNReal.ofReal (r n / (t / 2)) := by
      refine (prod_le_of_sections _ (PG n) hDm (A n) (ε := ENNReal.ofReal (r n / (t / 2)))
        fun w hw => ?_)
      have hi : Integrable (fun g => |X n (w, g) - Y n w|) (PG n) :=
        ((hXi n w).sub (integrable_const _)).abs
      have hmk := mul_meas_ge_le_integral_of_nonneg
        (ae_of_all _ fun g => abs_nonneg (X n (w, g) - Y n w)) hi (t / 2)
      have h3 : (PG n).real {g | t / 2 ≤ |X n (w, g) - Y n w|} ≤ r n / (t / 2) := by
        rw [le_div_iff₀ ht2, mul_comm]; exact hmk.trans (hAr n w hw)
      rw [← ENNReal.ofReal_toReal (measure_ne_top (PG n) _)]
      exact ENNReal.ofReal_le_ofReal h3
    refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
    rw [← add_assoc]
    exact add_le_add h1 (prod_fst_le _ _ _)
  have h0 : Tendsto (fun n => ENNReal.ofReal (r n / (t / 2)) + PW n {w | t / 2 ≤ |Y n w - c|})
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun n => r n / (t / 2)) atTop (𝓝 0) := by simpa using hr.div_const (t / 2)
    simpa using (ENNReal.tendsto_ofReal h1).add (hc _ ht2)
  refine eventually_atTop.1 ?_
  filter_upwards [hA, (ENNReal.tendsto_nhds_zero.1 h0) _ hε2] with n h1 h2 using
    (hb n).trans ((add_le_add h1 h2).trans (ENNReal.add_halves ε).le)

/-- **Convergence in probability and bounded second moments give convergence in `L¹`.** -/
theorem convL1_of_sq {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {Pr : ∀ n, Measure (Ω n)}
    (hP : ∀ n, IsProbabilityMeasure (Pr n)) {X : ∀ n, Ω n → ℝ} {c H : ℝ} (hX : ∀ n, Measurable (X n))
    (hi : ∀ n, Integrable (fun ω => X n ω ^ 2) (Pr n)) (hH : ∀ n, ∫ ω, X n ω ^ 2 ∂(Pr n) ≤ H)
    (hc : ∀ t : ℝ, 0 < t → Tendsto (fun n => Pr n {ω | t ≤ |X n ω - c|}) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ ω, |X n ω - c| ∂(Pr n)) atTop (𝓝 0) := by
  have hH0 : 0 ≤ H := (integral_nonneg fun ω => sq_nonneg _).trans (hH 0)
  set M := 2 * H + 2 * c ^ 2 + 1 with hM
  have hM0 : 0 < M := by positivity
  rw [Metric.tendsto_atTop]
  intro ε hε
  -- on `{|X - c| ≥ t}`: `|X - c| ≤ a |X - c|² + (4a)⁻¹ 1`, with `a = ε/(4M)`
  set a := ε / (4 * M) with ha
  have ha0 : 0 < a := by positivity
  have hl := hc (ε / 4) (by linarith)
  rw [ENNReal.tendsto_nhds_zero] at hl
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hl (ENNReal.ofReal (a * ε)) (ENNReal.ofReal_pos.2 (by positivity)))
  refine ⟨N, fun n hn => ?_⟩
  have := hP n
  set A := {ω | ε / 4 ≤ |X n ω - c|} with hA
  have hAm : MeasurableSet A := measurableSet_le measurable_const ((hX n).sub_const _).abs
  have hA1 : (Pr n).real A ≤ a * ε := ENNReal.toReal_le_of_le_ofReal (by positivity) (hN n hn)
  have hdm : Measurable fun ω => (X n ω - c) ^ 2 := ((hX n).sub_const _).pow_const 2
  have hb : ∀ ω, (X n ω - c) ^ 2 ≤ 2 * X n ω ^ 2 + 2 * c ^ 2 := fun ω => by
    nlinarith [sq_nonneg (X n ω + c)]
  have hbi : Integrable (fun ω => 2 * X n ω ^ 2 + 2 * c ^ 2) (Pr n) :=
    ((hi n).const_mul 2).add (integrable_const _)
  have hdi : Integrable (fun ω => (X n ω - c) ^ 2) (Pr n) :=
    hbi.mono' hdm.aestronglyMeasurable (ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hb ω)
  have hdI : ∫ ω, (X n ω - c) ^ 2 ∂(Pr n) ≤ M := by
    refine (integral_mono hdi hbi hb).trans ?_
    rw [integral_add ((hi n).const_mul 2) (integrable_const _), integral_const_mul]
    simp only [integral_const, probReal_univ, one_smul]
    linarith [hH n]
  have hAi : Integrable (A.indicator fun _ => (4 * a)⁻¹) (Pr n) := (integrable_const _).indicator hAm
  have hpt : ∀ ω, |X n ω - c| ≤ (ε / 4 + a * (X n ω - c) ^ 2) + A.indicator (fun _ => (4 * a)⁻¹) ω := fun ω => by
    by_cases h : ω ∈ A
    · rw [Set.indicator_of_mem h, ← sq_abs (X n ω - c)]
      set y := |X n ω - c|
      have e : a * y ^ 2 + (4 * a)⁻¹ - y = a * (y - (2 * a)⁻¹) ^ 2 := by field_simp; ring
      have : 0 ≤ a * (y - (2 * a)⁻¹) ^ 2 := by positivity
      linarith
    · rw [Set.indicator_of_notMem h]
      simp only [hA, Set.mem_ofPred_eq, not_le] at h
      have : 0 ≤ a * (X n ω - c) ^ 2 := by positivity
      linarith
  have h1i : Integrable (fun ω => ε / 4 + a * (X n ω - c) ^ 2) (Pr n) :=
    (integrable_const _).add (hdi.const_mul a)
  have hle : ∫ ω, |X n ω - c| ∂(Pr n) ≤ ε / 4 + a * M + (4 * a)⁻¹ * (a * ε) := by
    refine (integral_mono_of_nonneg (ae_of_all _ fun ω => abs_nonneg _) (h1i.add hAi)
      (ae_of_all _ hpt)).trans ?_
    simp only [Pi.add_apply]
    rw [integral_add h1i hAi, integral_add (integrable_const _) (hdi.const_mul a), integral_const_mul,
      integral_indicator_const _ hAm]
    simp only [integral_const, probReal_univ, one_smul, smul_eq_mul]
    have k1 := mul_le_mul_of_nonneg_left hdI ha0.le
    have k2 := mul_le_mul_of_nonneg_left hA1 (inv_nonneg.2 (by positivity : 0 ≤ 4 * a))
    linarith [mul_comm ((Pr n).real A) (4 * a)⁻¹]
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun ω => abs_nonneg _)]
  have e1 : a * M = ε / 4 := by rw [ha]; field_simp
  have e2 : (4 * a)⁻¹ * (a * ε) = ε / 4 := by field_simp
  linarith

/-- `E(n⁻¹Σ Y(ξ_i))² ≤ E Y(ξ)²` for identically distributed `ξ_i`. -/
lemma avg_input_sq {Ω Ξ σ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ] [Fintype σ] [Nonempty σ]
    {Pr : Measure Ω} {P : Measure Ξ} {ξ : Ω → σ → Ξ} (hξ : ∀ i, MeasurePreserving (fun ω => ξ ω i) Pr P)
    {Y : Ξ → ℝ} (hYm : Measurable Y) (hY : MemLp Y 2 P) :
    Integrable (fun ω => ((Fintype.card σ : ℝ)⁻¹ * ∑ i, Y (ξ ω i)) ^ 2) Pr ∧
      ∫ ω, ((Fintype.card σ : ℝ)⁻¹ * ∑ i, Y (ξ ω i)) ^ 2 ∂Pr ≤ ∫ x, Y x ^ 2 ∂P := by
  have hn : (Fintype.card σ : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have hi : ∀ i, Integrable (fun ω => Y (ξ ω i) ^ 2) Pr := fun i =>
    (hξ i).integrable_comp_of_integrable (g := fun x => Y x ^ 2) hY.integrable_sq
  have hv : ∀ i, ∫ ω, Y (ξ ω i) ^ 2 ∂Pr = ∫ x, Y x ^ 2 ∂P := fun i => by
    rw [← (hξ i).map_eq, integral_map (hξ i).measurable.aemeasurable
      (hYm.pow_const 2).aestronglyMeasurable]
  have hs : Integrable (fun ω => (Fintype.card σ : ℝ)⁻¹ * ∑ i, Y (ξ ω i) ^ 2) Pr :=
    (integrable_finsetSum _ fun i _ => hi i).const_mul _
  have hm : Measurable fun ω => ((Fintype.card σ : ℝ)⁻¹ * ∑ i, Y (ξ ω i)) ^ 2 :=
    ((Finset.measurable_sum _ fun i _ => hYm.comp (hξ i).measurable).const_mul _).pow_const 2
  have hI := hs.mono' hm.aestronglyMeasurable (ae_of_all _ fun ω => by
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact avg_sq_le _)
  refine ⟨hI, (integral_mono hI hs fun ω => avg_sq_le _).trans (le_of_eq ?_)⟩
  rw [integral_const_mul, integral_finsetSum _ fun i _ => hi i]
  simp only [hv, sum_const, card_univ, nsmul_eq_mul]
  field_simp

section Growth

variable {K : Type*} [Fintype K] [DecidableEq K]

/-- Growth of a pseudo-Lipschitz function. -/
lemma plip_growth {φ : EuclideanSpace ℝ K → ℝ} {B L : ℝ} (hL0 : 0 ≤ L) (hB : |φ 0| ≤ B) (hL : IsPLip φ L 1)
    (a : EuclideanSpace ℝ K) : |φ a| ≤ (B + L) + 2 * L * ‖a‖ ^ 2 := by
  have h := hL a 0
  simp only [norm_zero, add_zero, sub_zero] at h
  have h1 : |φ a| ≤ |φ a - φ 0| + |φ 0| := by simpa using abs_add_le (φ a - φ 0) (φ 0)
  have h2 : L * (1 + ‖a‖) * ‖a‖ ≤ L * (1 + 2 * ‖a‖ ^ 2) := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (‖a‖ - 1)]) hL0
  nlinarith

/-- The row average of functions of quadratic growth has polynomial growth. -/
lemma pg_rowavg {ι κ σ Ξ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] [Fintype σ] [Nonempty σ]
    (x : σ → Ξ) (e : σ → ι ⊕ κ) {g : Ξ × EuclideanSpace ℝ K → ℝ} {a b : ℝ} (hb : 0 ≤ b)
    (hg : ∀ ξ v, |g (ξ, v)| ≤ a + b * ‖v‖ ^ 2) :
    PolyGrowth fun z : EuclideanSpace ℝ ((ι ⊕ κ) × K) =>
      (Fintype.card σ : ℝ)⁻¹ * ∑ i, g (x i, rowL (e i) z) := by
  obtain ⟨i₀⟩ := ‹Nonempty σ›
  have ha : 0 ≤ a := by have := (abs_nonneg _).trans (hg (x i₀) 0); simpa using this
  haveI : Nonempty σ := ⟨i₀⟩
  refine ⟨a + b, 2, fun z => MSR.abs_avg_le fun i => (hg _ _).trans ?_⟩
  have h1 := pow_le_pow_left₀ (norm_nonneg _) (norm_rowL_le (e i) z) 2
  have h2 := norm_nonneg z
  nlinarith [mul_le_mul_of_nonneg_left h1 hb, mul_nonneg ha h2, mul_nonneg hb h2, mul_nonneg ha (sq_nonneg ‖z‖)]

end Growth

/-! ### The row law, jointly with the inputs -/

section Full

variable {K : Type*} [Fintype K] [DecidableEq K]
  {Ξ : Type*} [TopologicalSpace Ξ] [MeasurableSpace Ξ] [OpensMeasurableSpace Ξ] [SecondCountableTopology Ξ]
  {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
  {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {σ : ℕ → Type*} [∀ n, Fintype (σ n)] [∀ n, Nonempty (σ n)]

/-- **The inputs of the row law**: the pairs `(ξ_i, ℓ_i)`, their limit law `J`, convergence for the test functions that are
pseudo-Lipschitz in `a`, and `E(n⁻¹Σ‖ℓ_i‖²)² ≤ H`. -/
structure RowConv (Pr : ∀ n, Measure (Ω n)) (y : ∀ n, Ω n → σ n → Ξ × EuclideanSpace ℝ K)
    (J : Measure (Ξ × EuclideanSpace ℝ K)) (P : Measure Ξ) (H : ℝ) : Prop where
  pr : ∀ n, IsProbabilityMeasure (Pr n)
  pJ : IsProbabilityMeasure J
  fst : J.map Prod.fst = P
  sq : Integrable (fun a => ‖a‖ ^ 2) (J.map Prod.snd)
  meas : ∀ n i, Measurable fun ω => y n ω i
  inp : ∀ n i, MeasurePreserving (fun ω => (y n ω i).1) (Pr n) P
  lln : ∀ Y : Ξ → ℝ, MemLp Y 2 P → ∀ t : ℝ, 0 < t → Tendsto (fun n => Pr n
    {ω | t ≤ |(Fintype.card (σ n) : ℝ)⁻¹ * ∑ i, Y (y n ω i).1 - ∫ x, Y x ∂P|}) atTop (𝓝 0)
  conv : ∀ (g : Ξ × EuclideanSpace ℝ K → ℝ) (B L : ℝ), Continuous g → 0 ≤ L → (∀ ξ, |g (ξ, 0)| ≤ B) →
    (∀ ξ, IsPLip (fun a => g (ξ, a)) L 1) → ConvP Pr (fun n ω => empM (y n ω)) J g
  int4 : ∀ n, Integrable (fun ω => ((Fintype.card (σ n) : ℝ)⁻¹ * ∑ i, ‖(y n ω i).2‖ ^ 2) ^ 2) (Pr n)
  mom4 : ∀ n, ∫ ω, ((Fintype.card (σ n) : ℝ)⁻¹ * ∑ i, ‖(y n ω i).2‖ ^ 2) ^ 2 ∂(Pr n) ≤ H

namespace RowConv

variable {Pr : ∀ n, Measure (Ω n)} {y : ∀ n, Ω n → σ n → Ξ × EuclideanSpace ℝ K}
  {J : Measure (Ξ × EuclideanSpace ℝ K)} {P : Measure Ξ} {H : ℝ} (R : RowConv Pr y J P H)

/-- The pair `(j(ξ), a)`. -/
def rd (j : Ξ → E) (q : Ξ × EuclideanSpace ℝ K) : E × EuclideanSpace ℝ K := (j q.1, q.2)

lemma cont_rd {j : Ξ → E} (hj : Continuous j) : Continuous (rd (K := K) j) :=
  (hj.comp continuous_fst).prodMk continuous_snd

include R

lemma prob_rd {j : Ξ → E} (hj : Continuous j) : IsProbabilityMeasure (J.map (rd j)) := by
  have := R.pJ
  exact (Measure.isProbabilityMeasure_map_iff (cont_rd hj).measurable.aemeasurable).2 inferInstance

lemma rd_fst {j : Ξ → E} (hj : Continuous j) : (J.map (rd j)).map Prod.fst = P.map j := by
  rw [Measure.map_map measurable_fst (cont_rd hj).measurable, ← R.fst,
    Measure.map_map hj.measurable measurable_fst]
  rfl

omit R in
lemma rd_snd {j : Ξ → E} (hj : Continuous j) : (J.map (rd j)).map Prod.snd = J.map Prod.snd := by
  rw [Measure.map_map measurable_snd (cont_rd hj).measurable]
  rfl

/-- **Bounded a.e. continuous test functions, in probability.** -/
theorem weak {j : Ξ → E} (hj : Continuous j) {f : E × EuclideanSpace ℝ K → ℝ} {M : ℝ} (hfm : Measurable f)
    (hM : ∀ q, |f q| ≤ M) (hc : ∀ᵐ q ∂(J.map (rd j)), ContinuousAt f q) :
    ConvP Pr (fun n ω => empM fun i => rd j (y n ω i)) (J.map (rd j)) f := by
  have := R.prob_rd hj
  refine W2.convP_aecont (fun n ω => empM_prob _) (fun Kg g M hg hM => ?_) hfm hM hc
  have hgj : Continuous fun q : Ξ × EuclideanSpace ℝ K => g (rd j q) := hg.continuous.comp (cont_rd hj)
  refine convP_congr (f := fun q : Ξ × EuclideanSpace ℝ K => g (rd j q)) (fun n ω => ?_) ?_
    (R.conv (fun q => g (rd j q)) M Kg hgj Kg.2 (fun ξ => hM _) fun ξ => ?_)
  · rw [integral_empM' _ hg.continuous.measurable, integral_empM' _ hgj.measurable]
  · rw [integral_map (cont_rd hj).measurable.aemeasurable hg.continuous.aestronglyMeasurable]
  · refine MSR.isPLip_of_lip Kg.2 fun a b => ?_
    have h := hg.dist_le_mul (j ξ, a) (j ξ, b)
    rwa [Real.dist_eq, Prod.dist_eq, dist_self, max_eq_right dist_nonneg, dist_eq_norm] at h

omit R in
lemma isPLip_sq : IsPLip (fun a : EuclideanSpace ℝ K => ‖a‖ ^ 2) 1 1 := fun a b => by
  have h := abs_norm_sub_norm_le a b
  have ha := norm_nonneg a
  have hb := norm_nonneg b
  have e : ‖a‖ ^ 2 - ‖b‖ ^ 2 = (‖a‖ + ‖b‖) * (‖a‖ - ‖b‖) := by ring
  rw [e, abs_mul, abs_of_nonneg (add_nonneg ha hb)]
  exact mul_le_mul (by linarith) h (abs_nonneg _) (by positivity)

/-- The second moments of the rows converge. -/
lemma conv_sq : ConvP Pr (fun n ω => empM fun i => (y n ω i).2) (J.map Prod.snd) fun a => ‖a‖ ^ 2 := by
  have hc : Continuous fun q : Ξ × EuclideanSpace ℝ K => ‖q.2‖ ^ 2 := by fun_prop
  refine convP_congr (f := fun q : Ξ × EuclideanSpace ℝ K => ‖q.2‖ ^ 2) (fun n ω => ?_) ?_
    (R.conv (fun q => ‖q.2‖ ^ 2) 0 1 hc zero_le_one (fun ξ => by simp) fun ξ => isPLip_sq)
  · rw [integral_empM' _ (cont_nsq _).measurable, integral_empM' _ hc.measurable]
  · rw [integral_map measurable_snd.aemeasurable (cont_nsq _).aestronglyMeasurable]

/-- **Continuous test functions of quadratic growth, in probability.** -/
theorem quad {j : Ξ → E} (hj : Continuous j) (h4 : Integrable (fun x => ‖j x‖ ^ 4) P)
    {f : E × EuclideanSpace ℝ K → ℝ} {C : ℝ} (hf : Continuous f) (hC : 0 ≤ C)
    (hfw : ∀ q, |f q| ≤ C * (1 + ‖q.1‖ ^ 2 + ‖q.2‖ ^ 2)) :
    ConvP Pr (fun n ω => empM fun i => rd j (y n ω i)) (J.map (rd j)) f := by
  have := R.prob_rd hj
  have := R.pJ
  have : IsProbabilityMeasure P := by
    rw [← R.fst]
    exact (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).2 inferInstance
  have e1 := R.rd_fst hj
  have e2 := rd_snd (J := J) hj
  refine quad_pair (fun n ω i => rd j (y n ω i)) (fun g M hg hM => R.weak hj hg.measurable hM
    (ae_of_all _ fun x => hg.continuousAt)) ?_ ?_ ?_ ?_ hf hC hfw
  · rw [e1]; exact int_sqj h4 hj
  · rw [e2]; exact R.sq
  · rw [e1]
    intro t ht
    have eI : ∫ x, ‖x‖ ^ 2 ∂(P.map j) = ∫ x, ‖j x‖ ^ 2 ∂P :=
      integral_map hj.measurable.aemeasurable (cont_nsq _).aestronglyMeasurable
    refine (R.lln _ (memLp_sqj h4 hj) t ht).congr fun n => ?_
    simp only [integral_empM, eI, rd]
  · rw [e2]; exact R.conv_sq

/-- The average of a measurable test function is measurable. -/
lemma meas_avg {j : Ξ → E} (hj : Continuous j) {f : E × EuclideanSpace ℝ K → ℝ} (hfm : Measurable f) (n : ℕ) :
    Measurable fun ω => ∫ q, f q ∂(empM fun i => rd j (y n ω i)) := by
  simp only [integral_empM' _ hfm]
  exact (Finset.measurable_sum _ fun i _ => hfm.comp ((cont_rd hj).measurable.comp (R.meas n i))).const_mul _

/-- **Bounded a.e. continuous test functions, in `L¹`.** -/
theorem weak_L1 {j : Ξ → E} (hj : Continuous j) {f : E × EuclideanSpace ℝ K → ℝ} {M : ℝ} (hfm : Measurable f)
    (hM : ∀ q, |f q| ≤ M) (hc : ∀ᵐ q ∂(J.map (rd j)), ContinuousAt f q) :
    Tendsto (fun n => ∫ ω, |∫ q, f q ∂(empM fun i => rd j (y n ω i)) - ∫ q, f q ∂(J.map (rd j))| ∂(Pr n))
      atTop (𝓝 0) := by
  have := R.prob_rd hj
  exact W2.convL1_of_convP R.pr (fun n q => empM_prob _) hfm.aestronglyMeasurable
    ((abs_nonneg _).trans (hM 0)) hM (fun _ _ => hfm.aestronglyMeasurable) (fun n => R.meas_avg hj hfm n)
    (R.weak hj hfm hM hc)

/-- **Continuous test functions of quadratic growth, in `L¹`.** -/
theorem quad_L1 {j : Ξ → E} (hj : Continuous j) (h4 : Integrable (fun x => ‖j x‖ ^ 4) P)
    {f : E × EuclideanSpace ℝ K → ℝ} {C : ℝ} (hf : Continuous f) (hC : 0 ≤ C)
    (hfw : ∀ q, |f q| ≤ C * (1 + ‖q.1‖ ^ 2 + ‖q.2‖ ^ 2)) :
    Tendsto (fun n => ∫ ω, |∫ q, f q ∂(empM fun i => rd j (y n ω i)) - ∫ q, f q ∂(J.map (rd j))| ∂(Pr n))
      atTop (𝓝 0) := by
  have hjm : Measurable fun x => ‖j x‖ ^ 2 := (by fun_prop : Continuous fun x => ‖j x‖ ^ 2).measurable
  have hb := fun n => avg_input_sq (R.inp n) hjm (memLp_sqj h4 hj)
  set U : ∀ n, Ω n → ℝ := fun n ω => (Fintype.card (σ n) : ℝ)⁻¹ * ∑ i, ‖j (y n ω i).1‖ ^ 2 with hU
  set V : ∀ n, Ω n → ℝ := fun n ω => (Fintype.card (σ n) : ℝ)⁻¹ * ∑ i, ‖(y n ω i).2‖ ^ 2 with hV
  have hpt : ∀ n ω, (∫ q, f q ∂(empM fun i => rd j (y n ω i))) ^ 2 ≤
      3 * C ^ 2 * (1 + U n ω ^ 2 + V n ω ^ 2) := fun n ω => by
    have hn : (0:ℝ) < Fintype.card (σ n) := Nat.cast_pos.2 Fintype.card_pos
    have hU0 : 0 ≤ U n ω := by simp only [hU]; positivity
    have hV0 : 0 ≤ V n ω := by simp only [hV]; positivity
    have h1 : |∫ q, f q ∂(empM fun i => rd j (y n ω i))| ≤ C * (1 + U n ω + V n ω) := by
      rw [integral_empM' _ hf.measurable, abs_mul, abs_of_pos (inv_pos.2 hn), inv_mul_le_iff₀ hn]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun i _ => hfw _).trans (le_of_eq ?_))
      simp only [hU, hV, rd, ← mul_sum, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, mul_one]
      field_simp
    have h2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
    rw [sq_abs, mul_pow] at h2
    refine h2.trans ?_
    have h3 : (1 + U n ω + V n ω) ^ 2 ≤ 3 * (1 + U n ω ^ 2 + V n ω ^ 2) := by
      nlinarith [sq_nonneg (1 - U n ω), sq_nonneg (1 - V n ω), sq_nonneg (U n ω - V n ω)]
    nlinarith [mul_le_mul_of_nonneg_left h3 (sq_nonneg C)]
  have hbi : ∀ n, Integrable (fun ω => 3 * C ^ 2 * (1 + U n ω ^ 2 + V n ω ^ 2)) (Pr n) := fun n => by
    have := R.pr n
    exact (((integrable_const 1).add (hb n).1).add (R.int4 n)).const_mul _
  have hi : ∀ n, Integrable (fun ω => (∫ q, f q ∂(empM fun i => rd j (y n ω i))) ^ 2) (Pr n) := fun n =>
    (hbi n).mono' ((R.meas_avg hj hf.measurable n).pow_const 2).aestronglyMeasurable (ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hpt n ω)
  refine convL1_of_sq R.pr (H := 3 * C ^ 2 * (1 + ∫ x, (‖j x‖ ^ 2) ^ 2 ∂P + H))
    (fun n => R.meas_avg hj hf.measurable n) hi (fun n => ?_) (R.quad hj h4 hf hC hfw)
  have := R.pr n
  refine (integral_mono (hi n) (hbi n) (hpt n)).trans ?_
  have i1 : Integrable (fun ω => 1 + U n ω ^ 2) (Pr n) := (integrable_const 1).add (hb n).1
  rw [integral_const_mul, integral_add i1 (R.int4 n), integral_add (integrable_const 1) (hb n).1]
  simp only [integral_const, probReal_univ, one_smul]
  have k1 := (hb n).2
  have k2 := R.mom4 n
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

/-- **`W₂` convergence, in probability** (sup-norm metric on `E × ℝ^k`). -/
theorem w2 [ProperSpace E] {j : Ξ → E} (hj : Continuous j) (h4 : Integrable (fun x => ‖j x‖ ^ 4) P)
    (ε : ℝ) (hε : 0 < ε) : Tendsto (fun n => Pr n
      {ω | ENNReal.ofReal ε ≤ W2sq (empM fun i => rd j (y n ω i)) (J.map (rd j))}) atTop (𝓝 0) := by
  have := R.prob_rd hj
  have := R.pJ
  have : IsProbabilityMeasure P := by
    rw [← R.fst]
    exact (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).2 inferInstance
  refine W2.w2_of_convP (fun n q => empM_prob _) (fun n q => integrable_empM _ _) (integrable_prodSq ?_ ?_)
    (fun f hf hb => R.quad hj h4 hf zero_le_one fun q => by
      rw [one_mul]; exact (hb q).trans (by linarith [norm_prod_sq q])) ε hε
  · rw [R.rd_fst hj]; exact int_sqj h4 hj
  · rw [rd_snd hj]; exact R.sq

/-- **The rows alone**, with no moment condition on the inputs: bounded a.e. continuous test functions, continuous ones of
quadratic growth, both in probability and in `L¹`, and `W₂`. -/
theorem rows :
    (∀ (f : EuclideanSpace ℝ K → ℝ) (M : ℝ), Measurable f → (∀ a, |f a| ≤ M) →
      (∀ᵐ a ∂(J.map Prod.snd), ContinuousAt f a) →
      ConvP Pr (fun n ω => empM fun i => (y n ω i).2) (J.map Prod.snd) f ∧
      Tendsto (fun n => ∫ ω, |∫ a, f a ∂(empM fun i => (y n ω i).2) - ∫ a, f a ∂(J.map Prod.snd)| ∂(Pr n))
        atTop (𝓝 0)) ∧
    (∀ (f : EuclideanSpace ℝ K → ℝ) (C : ℝ), Continuous f → 0 ≤ C → (∀ a, |f a| ≤ C * (1 + ‖a‖ ^ 2)) →
      ConvP Pr (fun n ω => empM fun i => (y n ω i).2) (J.map Prod.snd) f ∧
      Tendsto (fun n => ∫ ω, |∫ a, f a ∂(empM fun i => (y n ω i).2) - ∫ a, f a ∂(J.map Prod.snd)| ∂(Pr n))
        atTop (𝓝 0)) ∧
    ∀ ε : ℝ, 0 < ε → Tendsto (fun n => Pr n
      {ω | ENNReal.ofReal ε ≤ W2sq (empM fun i => (y n ω i).2) (J.map Prod.snd)}) atTop (𝓝 0) := by
  have := R.pJ
  have hJ2 : IsProbabilityMeasure (J.map Prod.snd) :=
    (Measure.isProbabilityMeasure_map_iff measurable_snd.aemeasurable).2 inferInstance
  have hj : Continuous fun _ : Ξ => (0:ℝ) := continuous_const
  have h4 : Integrable (fun _ : Ξ => ‖(0:ℝ)‖ ^ 4) P := by simp
  have e2 := rd_snd (J := J) hj
  have eL : ∀ {f : EuclideanSpace ℝ K → ℝ}, Measurable f → ∀ n ω,
      ∫ q : ℝ × EuclideanSpace ℝ K, f q.2 ∂(empM fun i => rd (fun _ => (0:ℝ)) (y n ω i)) =
        ∫ a, f a ∂(empM fun i => (y n ω i).2) := fun {f} hf n ω => by
    rw [integral_empM' (f := fun q : ℝ × EuclideanSpace ℝ K => f q.2) _ (hf.comp measurable_snd), integral_empM' _ hf]; rfl
  have eJ : ∀ {f : EuclideanSpace ℝ K → ℝ}, Measurable f →
      ∫ q : ℝ × EuclideanSpace ℝ K, f q.2 ∂(J.map (rd fun _ => (0:ℝ))) = ∫ a, f a ∂(J.map Prod.snd) := fun {f} hf => by
    rw [← e2, integral_map measurable_snd.aemeasurable hf.aestronglyMeasurable]
  have hq : ∀ (f : EuclideanSpace ℝ K → ℝ) (C : ℝ), Continuous f → 0 ≤ C → (∀ a, |f a| ≤ C * (1 + ‖a‖ ^ 2)) →
      ConvP Pr (fun n ω => empM fun i => (y n ω i).2) (J.map Prod.snd) f ∧
      Tendsto (fun n => ∫ ω, |∫ a, f a ∂(empM fun i => (y n ω i).2) - ∫ a, f a ∂(J.map Prod.snd)| ∂(Pr n))
        atTop (𝓝 0) := fun f C hf hC hfw => by
    have hfc : Continuous fun q : ℝ × EuclideanSpace ℝ K => f q.2 := hf.comp continuous_snd
    have hw : ∀ q : ℝ × EuclideanSpace ℝ K, |f q.2| ≤ C * (1 + ‖q.1‖ ^ 2 + ‖q.2‖ ^ 2) := fun q =>
      (hfw q.2).trans (mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg ‖q.1‖]) hC)
    have h1 := R.quad hj h4 hfc hC hw
    have h2 := R.quad_L1 hj h4 hfc hC hw
    simp only [ConvP, eL hf.measurable, eJ hf.measurable] at h1 h2
    exact ⟨h1, h2⟩
  refine ⟨fun f M hfm hM hc => ?_, hq, fun ε hε => ?_⟩
  · have hm : Measurable fun q : ℝ × EuclideanSpace ℝ K => f q.2 := hfm.comp measurable_snd
    have hc' : ∀ᵐ q ∂(J.map (rd fun _ : Ξ => (0:ℝ))), ContinuousAt (fun q : ℝ × EuclideanSpace ℝ K => f q.2) q := by
      rw [← e2] at hc
      filter_upwards [ae_of_ae_map measurable_snd.aemeasurable hc] with q h
      exact ContinuousAt.comp (f := Prod.snd) h continuousAt_snd
    have h1 := R.weak hj hm (fun q => hM q.2) hc'
    have h2 := R.weak_L1 hj hm (fun q => hM q.2) hc'
    simp only [ConvP, eL hfm, eJ hfm] at h1 h2
    exact ⟨h1, h2⟩
  · exact W2.w2_of_convP (fun n q => empM_prob _) (fun n q => integrable_empM _ _) R.sq
      (fun f hf hb => (hq f 1 hf zero_le_one fun a => by rw [one_mul]; exact hb a).1) ε hε

end RowConv

end Full

end FrozenCGMT.Bridge
