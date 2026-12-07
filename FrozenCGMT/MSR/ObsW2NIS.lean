/-
**`thm:sgd` with non-i.i.d. masks (and general non-identically-distributed MSR row inputs):
`thm:obs-w2`(i)–(ii) at every `s ∈ [0, 1]` and in `L¹`, jointly with the row inputs.**

Closes the `thm:obs-w2`(i)–(ii) gaps for non-i.i.d. masks (`s < 1`, `L¹` convergence, and joint dependence on
the row inputs `(j(ξ_i), ℓ_i(x_s))` and `(j'(ς_j), ρ_j(x_s))`):
* `RowConvNI`: generalises `Bridge.RowConv` (`W2/ConvGood`) from identically distributed inputs to independent
  non-identically-distributed inputs whose mixture is `P`, supplying `weak`, `weak_L1`, `quad`, `quad_L1`,
  `w2`, and `rows`.
* `avg_input_sq_ni`, `PopProb.X4_total_ni`, `PopProb.goodS_prob_ni`: non-i.i.d. second-moment and good-event
  bounds via `int_avg_ni'` and `int_devSum_ni'` (`MSR/RowNI`).
* `PopProb.rowConvL_ni`, `PopProb.rowConvR_ni`: full `RowConvNI` for `L`-rows and `R`-rows of any MSR action
  at every `s ∈ [0, 1]` under `P.PL = mixM (νL n)` and `P.PR = mixM (νR n)`.
-/
import FrozenCGMT.MSR.JointLawS
import FrozenCGMT.MSR.RatesNI

open Matrix Finset MeasureTheory ProbabilityTheory Filter Topology RealInnerProductSpace
open FrozenCGMT.Gauss FrozenCGMT.Bridge
open FrozenCGMT.Est (Consts)

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000

namespace FrozenCGMT.MSR

open W2 (ConvP W2sq)

/-! ### `RowConvNI`: `thm:obs-w2`(i)–(ii) in probability, `L¹`, and `W₂` for non-i.i.d. inputs -/

section RowConvNI

variable {K : Type*} [Fintype K] [DecidableEq K]
  {Ξ : Type*} [TopologicalSpace Ξ] [MeasurableSpace Ξ] [OpensMeasurableSpace Ξ] [SecondCountableTopology Ξ]
  {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
  {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {σ : ℕ → Type*} [∀ n, Fintype (σ n)] [∀ n, Nonempty (σ n)]

/-- Non-i.i.d. version of `Bridge.RowConv`: replaces per-coordinate identical distribution (`inp`) by the
mixture second-moment bound `inp_sq`. -/
structure RowConvNI (Pr : ∀ n, Measure (Ω n)) (y : ∀ n, Ω n → σ n → Ξ × EuclideanSpace ℝ K)
    (J : Measure (Ξ × EuclideanSpace ℝ K)) (P : Measure Ξ) (H : ℝ) : Prop where
  pr : ∀ n, IsProbabilityMeasure (Pr n)
  pJ : IsProbabilityMeasure J
  fst : J.map Prod.fst = P
  sq : Integrable (fun a => ‖a‖ ^ 2) (J.map Prod.snd)
  meas : ∀ n i, Measurable fun ω => y n ω i
  inp_sq : ∀ Y : Ξ → ℝ, Measurable Y → MemLp Y 2 P → ∀ n,
    Integrable (fun ω => ((Fintype.card (σ n) : ℝ)⁻¹ * ∑ i, Y (y n ω i).1) ^ 2) (Pr n) ∧
    ∫ ω, ((Fintype.card (σ n) : ℝ)⁻¹ * ∑ i, Y (y n ω i).1) ^ 2 ∂(Pr n) ≤ ∫ x, Y x ^ 2 ∂P
  lln : ∀ Y : Ξ → ℝ, MemLp Y 2 P → ∀ t : ℝ, 0 < t → Tendsto (fun n => Pr n
    {ω | t ≤ |(Fintype.card (σ n) : ℝ)⁻¹ * ∑ i, Y (y n ω i).1 - ∫ x, Y x ∂P|}) atTop (𝓝 0)
  conv : ∀ (g : Ξ × EuclideanSpace ℝ K → ℝ) (B L : ℝ), Continuous g → 0 ≤ L → (∀ ξ, |g (ξ, 0)| ≤ B) →
    (∀ ξ, IsPLip (fun a => g (ξ, a)) L 1) → ConvP Pr (fun n ω => empM (y n ω)) J g
  int4 : ∀ n, Integrable (fun ω => ((Fintype.card (σ n) : ℝ)⁻¹ * ∑ i, ‖(y n ω i).2‖ ^ 2) ^ 2) (Pr n)
  mom4 : ∀ n, ∫ ω, ((Fintype.card (σ n) : ℝ)⁻¹ * ∑ i, ‖(y n ω i).2‖ ^ 2) ^ 2 ∂(Pr n) ≤ H

namespace RowConvNI

variable {Pr : ∀ n, Measure (Ω n)} {y : ∀ n, Ω n → σ n → Ξ × EuclideanSpace ℝ K}
  {J : Measure (Ξ × EuclideanSpace ℝ K)} {P : Measure Ξ} {H : ℝ} (R : RowConvNI Pr y J P H)

include R

lemma prob_rd {j : Ξ → E} (hj : Continuous j) : IsProbabilityMeasure (J.map (RowConv.rd j)) := by
  have := R.pJ
  exact (Measure.isProbabilityMeasure_map_iff (RowConv.cont_rd hj).measurable.aemeasurable).2 inferInstance

lemma rd_fst {j : Ξ → E} (hj : Continuous j) : (J.map (RowConv.rd j)).map Prod.fst = P.map j := by
  rw [Measure.map_map measurable_fst (RowConv.cont_rd hj).measurable, ← R.fst,
    Measure.map_map hj.measurable measurable_fst]
  rfl

/-- **Bounded a.e. continuous test functions, in probability.** -/
theorem weak {j : Ξ → E} (hj : Continuous j) {f : E × EuclideanSpace ℝ K → ℝ} {M : ℝ} (hfm : Measurable f)
    (hM : ∀ q, |f q| ≤ M) (hc : ∀ᵐ q ∂(J.map (RowConv.rd j)), ContinuousAt f q) :
    ConvP Pr (fun n ω => empM fun i => RowConv.rd j (y n ω i)) (J.map (RowConv.rd j)) f := by
  have := R.pr
  have := R.prob_rd hj
  refine W2.convP_aecont (fun n ω => empM_prob _) (fun Kg g M hg hM => ?_) hfm hM hc
  have hgj : Continuous fun q : Ξ × EuclideanSpace ℝ K => g (RowConv.rd j q) :=
    hg.continuous.comp (RowConv.cont_rd hj)
  refine convP_congr (f := fun q : Ξ × EuclideanSpace ℝ K => g (RowConv.rd j q)) (fun n ω => ?_) ?_
    (R.conv (fun q => g (RowConv.rd j q)) M Kg hgj Kg.2 (fun ξ => hM _) fun ξ => ?_)
  · rw [integral_empM' _ hg.continuous.measurable, integral_empM' _ hgj.measurable]
  · rw [integral_map (RowConv.cont_rd hj).measurable.aemeasurable hg.continuous.aestronglyMeasurable]
  · refine isPLip_of_lip Kg.2 fun a b => ?_
    have h := hg.dist_le_mul (j ξ, a) (j ξ, b)
    rwa [Real.dist_eq, Prod.dist_eq, dist_self, max_eq_right dist_nonneg, dist_eq_norm] at h

lemma conv_sq : ConvP Pr (fun n ω => empM fun i => (y n ω i).2) (J.map Prod.snd) fun a => ‖a‖ ^ 2 := by
  have hc : Continuous fun q : Ξ × EuclideanSpace ℝ K => ‖q.2‖ ^ 2 := by fun_prop
  refine convP_congr (f := fun q : Ξ × EuclideanSpace ℝ K => ‖q.2‖ ^ 2) (fun n ω => ?_) ?_
    (R.conv (fun q => ‖q.2‖ ^ 2) 0 1 hc zero_le_one (fun ξ => by simp) fun ξ => RowConv.isPLip_sq)
  · rw [integral_empM' _ (cont_nsq _).measurable, integral_empM' _ hc.measurable]
  · rw [integral_map measurable_snd.aemeasurable (cont_nsq _).aestronglyMeasurable]

/-- **Continuous test functions of quadratic growth, in probability.** -/
theorem quad {j : Ξ → E} (hj : Continuous j) (h4 : Integrable (fun x => ‖j x‖ ^ 4) P)
    {f : E × EuclideanSpace ℝ K → ℝ} {C : ℝ} (hf : Continuous f) (hC : 0 ≤ C)
    (hfw : ∀ q, |f q| ≤ C * (1 + ‖q.1‖ ^ 2 + ‖q.2‖ ^ 2)) :
    ConvP Pr (fun n ω => empM fun i => RowConv.rd j (y n ω i)) (J.map (RowConv.rd j)) f := by
  have := R.prob_rd hj
  have := R.pJ
  have : IsProbabilityMeasure P := by
    rw [← R.fst]
    exact (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).2 inferInstance
  have e1 := R.rd_fst hj
  have e2 := RowConv.rd_snd (J := J) hj
  refine quad_pair (fun n ω i => RowConv.rd j (y n ω i)) (fun g M hg hM => R.weak hj hg.measurable hM
    (ae_of_all _ fun x => hg.continuousAt)) ?_ ?_ ?_ ?_ hf hC hfw
  · rw [e1]; exact int_sqj h4 hj
  · rw [e2]; exact R.sq
  · rw [e1]
    intro t ht
    have eI : ∫ x, ‖x‖ ^ 2 ∂(P.map j) = ∫ x, ‖j x‖ ^ 2 ∂P :=
      integral_map hj.measurable.aemeasurable (cont_nsq _).aestronglyMeasurable
    refine (R.lln _ (memLp_sqj h4 hj) t ht).congr fun n => ?_
    simp only [integral_empM, eI, RowConv.rd]
  · rw [e2]; exact R.conv_sq

lemma meas_avg {j : Ξ → E} (hj : Continuous j) {f : E × EuclideanSpace ℝ K → ℝ} (hfm : Measurable f) (n : ℕ) :
    Measurable fun ω => ∫ q, f q ∂(empM fun i => RowConv.rd j (y n ω i)) := by
  simp only [integral_empM' _ hfm]
  exact (Finset.measurable_sum _ fun i _ => hfm.comp ((RowConv.cont_rd hj).measurable.comp (R.meas n i))).const_mul _

/-- **Bounded a.e. continuous test functions, in `L¹`.** -/
theorem weak_L1 {j : Ξ → E} (hj : Continuous j) {f : E × EuclideanSpace ℝ K → ℝ} {M : ℝ} (hfm : Measurable f)
    (hM : ∀ q, |f q| ≤ M) (hc : ∀ᵐ q ∂(J.map (RowConv.rd j)), ContinuousAt f q) :
    Tendsto (fun n => ∫ ω, |∫ q, f q ∂(empM fun i => RowConv.rd j (y n ω i)) - ∫ q, f q ∂(J.map (RowConv.rd j))| ∂(Pr n))
      atTop (𝓝 0) := by
  have := R.pr
  refine convL1_of_sq R.pr (H := M ^ 2) (R.meas_avg hj hfm) (fun n => ?_) (fun n => ?_) (R.weak hj hfm hM hc)
  · refine (integrable_const (M ^ 2)).mono' ((R.meas_avg hj hfm n).pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs, integral_empM' _ hfm]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_avg_le fun i => hM _) 2
  · refine (integral_mono_of_nonneg (ae_of_all _ fun ω => sq_nonneg _) (integrable_const (M ^ 2))
      (ae_of_all _ fun ω => ?_)).trans (by simp)
    rw [← sq_abs, integral_empM' _ hfm]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_avg_le fun i => hM _) 2

/-- **Continuous test functions of quadratic growth, in `L¹`.** -/
theorem quad_L1 {j : Ξ → E} (hj : Continuous j) (h4 : Integrable (fun x => ‖j x‖ ^ 4) P)
    {f : E × EuclideanSpace ℝ K → ℝ} {C : ℝ} (hf : Continuous f) (hC : 0 ≤ C)
    (hfw : ∀ q, |f q| ≤ C * (1 + ‖q.1‖ ^ 2 + ‖q.2‖ ^ 2)) :
    Tendsto (fun n => ∫ ω, |∫ q, f q ∂(empM fun i => RowConv.rd j (y n ω i)) - ∫ q, f q ∂(J.map (RowConv.rd j))| ∂(Pr n))
      atTop (𝓝 0) := by
  have := R.pr
  have := R.pJ
  have : IsProbabilityMeasure P := by
    rw [← R.fst]
    exact (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).2 inferInstance
  have hsqj := memLp_sqj h4 hj
  have hj2m : Measurable fun x : Ξ => ‖j x‖ ^ 2 := (cont_nsq _).measurable.comp hj.measurable
  set Hq := 3 * C ^ 2 * (1 + (∫ x, (‖j x‖ ^ 2) ^ 2 ∂P) + H)
  have hdom : ∀ n, Integrable (fun ω => (∫ q, f q ∂(empM fun i => RowConv.rd j (y n ω i))) ^ 2) (Pr n) ∧
      ∫ ω, (∫ q, f q ∂(empM fun i => RowConv.rd j (y n ω i))) ^ 2 ∂(Pr n) ≤ Hq := fun n => by
    obtain ⟨i1, m1⟩ := R.inp_sq (fun x => ‖j x‖ ^ 2) hj2m hsqj n
    have i2 := R.int4 n
    have m2 := R.mom4 n
    set A : Ω n → ℝ := fun ω => (Fintype.card (σ n) : ℝ)⁻¹ * ∑ i, ‖j (y n ω i).1‖ ^ 2
    set B : Ω n → ℝ := fun ω => (Fintype.card (σ n) : ℝ)⁻¹ * ∑ i, ‖(y n ω i).2‖ ^ 2
    have hpt : ∀ ω, (∫ q, f q ∂(empM fun i => RowConv.rd j (y n ω i))) ^ 2 ≤
        3 * C ^ 2 * (1 + A ω ^ 2 + B ω ^ 2) := fun ω => by
      have hab : |∫ q, f q ∂(empM fun i => RowConv.rd j (y n ω i))| ≤ C * (1 + A ω + B ω) := by
        rw [integral_empM' _ hf.measurable]
        have hn : (0 : ℝ) < Fintype.card (σ n) := Nat.cast_pos.2 Fintype.card_pos
        have h1 : |(Fintype.card (σ n) : ℝ)⁻¹ * ∑ i, f (RowConv.rd j (y n ω i))| ≤
            (Fintype.card (σ n) : ℝ)⁻¹ * ∑ i, C * (1 + ‖j (y n ω i).1‖ ^ 2 + ‖(y n ω i).2‖ ^ 2) := by
          rw [abs_mul, abs_of_nonneg (inv_nonneg.2 hn.le)]
          exact mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun i _ => hfw _)) (inv_nonneg.2 hn.le)
        refine h1.trans (le_of_eq ?_)
        simp only [A, B, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        field_simp
      rw [← sq_abs]
      refine (pow_le_pow_left₀ (abs_nonneg _) hab 2).trans ?_
      rw [mul_pow]
      have h3 : (1 + A ω + B ω) ^ 2 ≤ 3 * (1 + A ω ^ 2 + B ω ^ 2) := by
        nlinarith [sq_nonneg (1 - A ω), sq_nonneg (1 - B ω), sq_nonneg (A ω - B ω)]
      nlinarith [sq_nonneg C]
    have i1A : Integrable (fun ω => 1 + A ω ^ 2) (Pr n) := (integrable_const 1).add i1
    have iD : Integrable (fun ω => 3 * C ^ 2 * (1 + A ω ^ 2 + B ω ^ 2)) (Pr n) :=
      (i1A.add i2).const_mul (3 * C ^ 2)
    have hi : Integrable (fun ω => (∫ q, f q ∂(empM fun i => RowConv.rd j (y n ω i))) ^ 2) (Pr n) :=
      iD.mono' ((R.meas_avg hj hf.measurable n).pow_const 2).aestronglyMeasurable
        (ae_of_all _ fun ω => by rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hpt ω)
    refine ⟨hi, (integral_mono hi iD hpt).trans ?_⟩
    rw [integral_const_mul, integral_add i1A i2, integral_add (integrable_const 1) i1, integral_const]
    simp only [probReal_univ, one_smul, Hq]
    nlinarith [sq_nonneg C]
  exact convL1_of_sq R.pr (R.meas_avg hj hf.measurable) (fun n => (hdom n).1) (fun n => (hdom n).2)
    (R.quad hj h4 hf hC hfw)

/-- **`W₂` convergence in probability** for proper `E`. -/
theorem w2 [ProperSpace E] {j : Ξ → E} (hj : Continuous j) (h4 : Integrable (fun x => ‖j x‖ ^ 4) P)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => Pr n {ω | ENNReal.ofReal ε ≤ W2sq (empM fun i => RowConv.rd j (y n ω i)) (J.map (RowConv.rd j))})
      atTop (𝓝 0) := by
  have := R.pr
  have := R.prob_rd hj
  have := R.pJ
  have : IsProbabilityMeasure P := by
    rw [← R.fst]
    exact (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).2 inferInstance
  refine W2.w2_of_convP (fun n q => empM_prob _) (fun n q => integrable_empM _ _) (integrable_prodSq ?_ ?_)
    (fun f hf hb => R.quad hj h4 hf zero_le_one fun q => by
      rw [one_mul]; exact (hb q).trans (by linarith [norm_prod_sq q])) ε hε
  · rw [R.rd_fst hj]; exact int_sqj h4 hj
  · rw [RowConv.rd_snd hj]; exact R.sq

end RowConvNI

end RowConvNI

/-! ### Non-i.i.d. `avg_input_sq`, `X4_total`, and `goodS_prob` -/

section AuxNI

/-- Non-i.i.d. version of `avg_input_sq`: for independent coordinates with laws `ν i` and mixture `P = mixM ν`,
`E(n⁻¹ ∑ Y(ξ_i))² ≤ ∫ Y² dP`. -/
lemma avg_input_sq_ni {Ξ σ : Type*} [MeasurableSpace Ξ] [Fintype σ] [Nonempty σ]
    {ν : σ → Measure Ξ} [∀ i, IsProbabilityMeasure (ν i)] {P : Measure Ξ} (hm : P = mixM ν)
    {Y : Ξ → ℝ} (hYm : Measurable Y) (hY : MemLp Y 2 P) :
    Integrable (fun ξ : σ → Ξ => ((Fintype.card σ : ℝ)⁻¹ * ∑ i, Y (ξ i)) ^ 2) (Measure.pi ν) ∧
      ∫ ξ : σ → Ξ, ((Fintype.card σ : ℝ)⁻¹ * ∑ i, Y (ξ i)) ^ 2 ∂(Measure.pi ν) ≤ ∫ x, Y x ^ 2 ∂P := by
  obtain ⟨hs, he⟩ := int_avg_ni' ν hm hY.integrable_sq
  have hm_sq : Measurable fun ξ : σ → Ξ => ((Fintype.card σ : ℝ)⁻¹ * ∑ i, Y (ξ i)) ^ 2 :=
    ((Finset.measurable_sum _ fun i _ => hYm.comp (measurable_pi_apply i)).const_mul _).pow_const 2
  have hI := hs.mono' hm_sq.aestronglyMeasurable (ae_of_all _ fun ξ => by
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact avg_sq_le _)
  exact ⟨hI, (integral_mono hI hs fun ξ => avg_sq_le _).trans he.le⟩

end AuxNI

/-! ### `PopProb.rowConvL_ni` and `PopProb.rowConvR_ni` at every `s ∈ [0, 1]` -/

section PopProbNI

variable {K τ ΞL ΞR : Type*} [Fintype K] [Fintype τ] [DecidableEq K]
  [TopologicalSpace ΞL] [MeasurableSpace ΞL] [OpensMeasurableSpace ΞL] [SecondCountableTopology ΞL]
  [TopologicalSpace ΞR] [MeasurableSpace ΞR] [OpensMeasurableSpace ΞR] [SecondCountableTopology ΞR]
  {S : Cols K} (P : PopProb S τ ΞL ΞR)

local notation "θs" => Frozen.Core.thS

/-- **`E(‖x_s‖²/n)² ≤ H₄` for non-i.i.d. row inputs with mixture `(P.PL, P.PR)`**, every `s ∈ [0, 1]`. -/
theorem PopProb.X4_total_ni {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    [Nonempty ι] [Nonempty κ]
    (νL : ι → Measure ΞL) (νR : κ → Measure ΞR) [∀ i, IsProbabilityMeasure (νL i)] [∀ j, IsProbabilityMeasure (νR j)]
    (hmL : P.PL = mixM νL) (hmR : P.PR = mixM νR)
    {Q : Consts ι κ} (hα : Q.α = P.α)
    (mL : MemLp (g0sq P.FL) 2 P.PL) (mR : MemLp (g0sq P.FR) 2 P.PR)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    Integrable (fun q : ((ι → ΞL) × (κ → ΞR)) × (Fin (NC ι κ K + 1) → ℝ) =>
      (‖(P.inst P.fp q.1.1 q.1.2).core.X (θs s q.2)‖ ^ 2 / Fintype.card ι) ^ 2) (PJN νL νR (NC ι κ K)) ∧
    ∫ q : ((ι → ΞL) × (κ → ΞR)) × (Fin (NC ι κ K + 1) → ℝ),
      (‖(P.inst P.fp q.1.1 q.1.2).core.X (θs s q.2)‖ ^ 2 / Fintype.card ι) ^ 2 ∂(PJN νL νR (NC ι κ K)) ≤
        P.H4 P.fp := by
  have := P.pL; have := P.pR
  obtain ⟨u1, u2⟩ := P.Ux_moment (ι := ι) (κ := κ) P.fp hα
  set μL := Measure.pi νL
  set μR := Measure.pi νR
  set PP := μL.prod μR
  obtain ⟨iL0, vL0⟩ := avg_input_sq_ni hmL (continuous_g0sq P.FL).measurable mL
  obtain ⟨iR0, vR0⟩ := avg_input_sq_ni hmR (continuous_g0sq P.FR).measurable mR
  obtain ⟨iL, eL⟩ := int_comp_eval_fst μL μR iL0
  obtain ⟨iR, eR⟩ := int_comp_eval_snd μL μR iR0
  set aL : (ι → ΞL) × (κ → ΞR) → ℝ := fun w => (Fintype.card ι : ℝ)⁻¹ * ∑ i, g0sq P.FL (w.1 i)
  set aR : (ι → ΞL) × (κ → ΞR) → ℝ := fun w => (Fintype.card κ : ℝ)⁻¹ * ∑ j, g0sq P.FR (w.2 j)
  have iL2 : Integrable (fun w => 2 * aL w ^ 2) PP := iL.const_mul 2
  have iR2 : Integrable (fun w => 2 * P.α⁻¹ ^ 2 * aR w ^ 2) PP := iR.const_mul _
  have iS : Integrable (fun w => 2 * aL w ^ 2 + 2 * P.α⁻¹ ^ 2 * aR w ^ 2) PP := iL2.add iR2
  have iB : Integrable (fun w => 1 + (2 * aL w ^ 2 + 2 * P.α⁻¹ ^ 2 * aR w ^ 2)) PP := (integrable_const 1).add iS
  have hprod := iB.mul_prod u1
  have hle : ∀ q : ((ι → ΞL) × (κ → ΞR)) × (Fin (NC ι κ K + 1) → ℝ),
      (‖(P.inst P.fp q.1.1 q.1.2).core.X (θs s q.2)‖ ^ 2 / Fintype.card ι) ^ 2 ≤
        (1 + (2 * aL q.1 ^ 2 + 2 * P.α⁻¹ ^ 2 * aR q.1 ^ 2)) * P.Ux P.fp q.2 := fun q => by
    refine (P.X4_le P.fp hα q.1.1 q.1.2 hs q.2).trans (mul_le_mul_of_nonneg_right ?_ (by unfold PopProb.Ux; positivity))
    have e : ‖(P.inst P.fp q.1.1 q.1.2).base.gf 0‖ ^ 2 / Fintype.card ι = aL q.1 + P.α⁻¹ * aR q.1 := by
      rw [P.gf0_sq]; simp only [aL, aR]; rw [Q.hnp, hα]; field_simp
    rw [e]; nlinarith [sq_nonneg (aL q.1 - P.α⁻¹ * aR q.1)]
  have hc : Continuous fun q : ((ι → ΞL) × (κ → ΞR)) × (Fin (NC ι κ K + 1) → ℝ) =>
      (‖(P.inst P.fp q.1.1 q.1.2).core.X (θs s q.2)‖ ^ 2 / Fintype.card ι) ^ 2 := by
    exact (((P.continuous_Xs (ι := ι) (κ := κ) P.fp s).norm.pow 2).div_const _).pow 2
  have hi := hprod.mono' hc.measurable.aestronglyMeasurable (ae_of_all _ fun q => by
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]; exact hle q)
  refine ⟨hi, (integral_mono hi hprod hle).trans ?_⟩
  have e0 := integral_prod_mul (μ := PP) (ν := gaussPi (NC ι κ K + 1))
    (fun w => 1 + (2 * aL w ^ 2 + 2 * P.α⁻¹ ^ 2 * aR w ^ 2)) (P.Ux (ι := ι) (κ := κ) P.fp)
  refine (le_of_eq e0).trans ?_
  have e1 : ∫ w, (1 + (2 * aL w ^ 2 + 2 * P.α⁻¹ ^ 2 * aR w ^ 2)) ∂PP =
      1 + (2 * ∫ w, aL w ^ 2 ∂PP + 2 * P.α⁻¹ ^ 2 * ∫ w, aR w ^ 2 ∂PP) := by
    rw [integral_add (integrable_const 1) iS, integral_add iL2 iR2, integral_const_mul, integral_const_mul]
    simp
  rw [e1, eL, eR]
  have hU0 : 0 ≤ ∫ g, P.Ux (ι := ι) (κ := κ) P.fp g ∂(gaussPi (NC ι κ K + 1)) :=
    integral_nonneg fun g => by unfold PopProb.Ux; positivity
  have hb0 : 0 ≤ 2 * ∫ ξ, g0sq P.FL ξ ^ 2 ∂P.PL + 2 * P.α⁻¹ ^ 2 * ∫ ς, g0sq P.FR ς ^ 2 ∂P.PR := by
    have a1 := integral_nonneg (μ := P.PL) fun ξ => sq_nonneg (g0sq P.FL ξ)
    have a2 := integral_nonneg (μ := P.PR) fun ς => sq_nonneg (g0sq P.FR ς)
    positivity
  unfold PopProb.H4
  refine mul_le_mul ?_ u2 hU0 (by linarith)
  have := mul_le_mul_of_nonneg_left vR0 (show 0 ≤ 2 * P.α⁻¹ ^ 2 by positivity)
  linarith

/-- Non-i.i.d. probability bound on `¬ GoodS V Q d w`: `O(1/d)` via `int_devSum_ni'` and Markov. -/
lemma PopProb.goodS_prob_ni {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    [Nonempty ι] [Nonempty κ]
    (V : KP S) (νL : ι → Measure ΞL) (νR : κ → Measure ΞR)
    [∀ i, IsProbabilityMeasure (νL i)] [∀ j, IsProbabilityMeasure (νR j)]
    (hmL : P.PL = mixM νL) (hmR : P.PR = mixM νR)
    (Q : Consts ι κ) (hα : Q.α = P.α)
    (mL : MemLp (g0sq P.FL) 2 P.PL) (mR : MemLp (g0sq P.FR) 2 P.PR) {d : ℝ} (hd : 0 < d) :
    ((Measure.pi νL).prod (Measure.pi νR)) {w | ¬ P.GoodS V Q d w} ≤
      ENNReal.ofReal ((vS P.FL P.PL V.QR (-V.χR) + Real.sqrt P.α * vS P.FR P.PR (P.α • V.QL) (-(P.α • V.χL))) / d) := by
  have := P.pL; have := P.pR
  have hs0 := Q.s_pos
  have hδ : 0 < d * Q.s⁻¹ := mul_pos hd (inv_pos.2 hs0)
  obtain ⟨iL, bL⟩ := int_devSum_ni' νL P.FL V.QR (-V.χR) hmL V.sokL mL
  obtain ⟨iR, bR⟩ := int_devSum_ni' νR P.FR (P.α • V.QL) (-(P.α • V.χL)) hmR (V.sokR P.α) mR
  have hL : (Measure.pi νL) {ξ | ¬ Good P.FL P.PL V.QR (-V.χR) (d * Q.s⁻¹) ξ} ≤
      ENNReal.ofReal (vS P.FL P.PL V.QR (-V.χR) / d) := by
    have hsub : {ξ : ι → ΞL | ¬ Good P.FL P.PL V.QR (-V.χR) (d * Q.s⁻¹) ξ} ⊆
        {ξ : ι → ΞL | d * Q.s⁻¹ ≤ devSum P.FL P.PL V.QR (-V.χR) ξ} := fun ξ hξ => by
      by_contra hc; simp only [Set.mem_ofPred_eq, not_le] at hc
      exact hξ (good_devSum _ _ _ _ _ hc.le)
    refine (measure_mono hsub).trans ?_
    have hmk := mul_meas_ge_le_integral_of_nonneg
      (ae_of_all _ fun ξ => devSum_nonneg P.FL P.PL V.QR (-V.χR) ξ) iL (d * Q.s⁻¹)
    have hreal : (Measure.pi νL).real {ξ | d * Q.s⁻¹ ≤ devSum P.FL P.PL V.QR (-V.χR) ξ} ≤
        vS P.FL P.PL V.QR (-V.χR) / d := by
      rw [le_div_iff₀ hd]
      have h1 : d * Q.s⁻¹ * (Measure.pi νL).real {ξ | d * Q.s⁻¹ ≤ devSum P.FL P.PL V.QR (-V.χR) ξ} ≤
          vS P.FL P.PL V.QR (-V.χR) / Q.s := hmk.trans bL
      have := mul_le_mul_of_nonneg_right h1 hs0.le
      have e1 : d * Q.s⁻¹ * (Measure.pi νL).real {ξ | d * Q.s⁻¹ ≤ devSum P.FL P.PL V.QR (-V.χR) ξ} * Q.s =
          (Measure.pi νL).real {ξ | d * Q.s⁻¹ ≤ devSum P.FL P.PL V.QR (-V.χR) ξ} * d := by
        field_simp [hs0.ne']
      have e2 : vS P.FL P.PL V.QR (-V.χR) / Q.s * Q.s = vS P.FL P.PL V.QR (-V.χR) :=
        div_mul_cancel₀ _ hs0.ne'
      linarith
    rw [← ENNReal.ofReal_toReal (measure_ne_top (Measure.pi νL) _)]
    exact ENNReal.ofReal_le_ofReal hreal
  have hR : (Measure.pi νR) {ς | ¬ Good P.FR P.PR (P.α • V.QL) (-(P.α • V.χL)) (d * Q.s⁻¹) ς} ≤
      ENNReal.ofReal (Real.sqrt P.α * vS P.FR P.PR (P.α • V.QL) (-(P.α • V.χL)) / d) := by
    have hsub : {ς : κ → ΞR | ¬ Good P.FR P.PR (P.α • V.QL) (-(P.α • V.χL)) (d * Q.s⁻¹) ς} ⊆
        {ς : κ → ΞR | d * Q.s⁻¹ ≤ devSum P.FR P.PR (P.α • V.QL) (-(P.α • V.χL)) ς} := fun ς hς => by
      by_contra hc; simp only [Set.mem_ofPred_eq, not_le] at hc
      exact hς (good_devSum _ _ _ _ _ hc.le)
    refine (measure_mono hsub).trans ?_
    have hmk := mul_meas_ge_le_integral_of_nonneg
      (ae_of_all _ fun ς => devSum_nonneg P.FR P.PR (P.α • V.QL) (-(P.α • V.χL)) ς) iR (d * Q.s⁻¹)
    have hsq : Q.s / Real.sqrt (Fintype.card κ : ℝ) = Real.sqrt P.α := by
      have hp : (0 : ℝ) < Fintype.card κ := pR_pos Q
      have hα0 : 0 < P.α := hα ▸ Q.hα
      have e : (Fintype.card ι : ℝ) = P.α * Fintype.card κ := hα ▸ Q.hnp
      show Real.sqrt (Fintype.card ι : ℝ) / Real.sqrt (Fintype.card κ : ℝ) = Real.sqrt P.α
      rw [e, Real.sqrt_mul hα0.le, mul_div_cancel_right₀ _ (Real.sqrt_pos.2 hp).ne']
    have hreal : (Measure.pi νR).real {ς | d * Q.s⁻¹ ≤ devSum P.FR P.PR (P.α • V.QL) (-(P.α • V.χL)) ς} ≤
        Real.sqrt P.α * vS P.FR P.PR (P.α • V.QL) (-(P.α • V.χL)) / d := by
      rw [le_div_iff₀ hd]
      have h1 : d * Q.s⁻¹ * (Measure.pi νR).real {ς | d * Q.s⁻¹ ≤ devSum P.FR P.PR (P.α • V.QL) (-(P.α • V.χL)) ς} ≤
          vS P.FR P.PR (P.α • V.QL) (-(P.α • V.χL)) / Real.sqrt (Fintype.card κ : ℝ) := hmk.trans bR
      have := mul_le_mul_of_nonneg_right h1 hs0.le
      have e1 : d * Q.s⁻¹ * (Measure.pi νR).real {ς | d * Q.s⁻¹ ≤ devSum P.FR P.PR (P.α • V.QL) (-(P.α • V.χL)) ς} * Q.s =
          (Measure.pi νR).real {ς | d * Q.s⁻¹ ≤ devSum P.FR P.PR (P.α • V.QL) (-(P.α • V.χL)) ς} * d := by
        field_simp [hs0.ne']
      have e2 : vS P.FR P.PR (P.α • V.QL) (-(P.α • V.χL)) / Real.sqrt (Fintype.card κ : ℝ) * Q.s =
          Real.sqrt P.α * vS P.FR P.PR (P.α • V.QL) (-(P.α • V.χL)) := by
        rw [← hsq]; ring
      linarith
    rw [← ENNReal.ofReal_toReal (measure_ne_top (Measure.pi νR) _)]
    exact ENNReal.ofReal_le_ofReal hreal
  have hsub : {w : (ι → ΞL) × (κ → ΞR) | ¬ P.GoodS V Q d w} ⊆
      {w | w.1 ∈ {ξ : ι → ΞL | ¬ Good P.FL P.PL V.QR (-V.χR) (d * Q.s⁻¹) ξ}} ∪
      {w | w.2 ∈ {ς : κ → ΞR | ¬ Good P.FR P.PR (P.α • V.QL) (-(P.α • V.χL)) (d * Q.s⁻¹) ς}} := fun w hw => by
    by_contra h; simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at h; exact hw h
  have hvL : 0 ≤ vS P.FL P.PL V.QR (-V.χR) :=
    (div_nonneg_iff.1 ((integral_nonneg fun ξ => devSum_nonneg _ _ _ _ ξ).trans bL)).elim
      (fun h => h.1) (fun h => absurd h.2 (not_le.2 hs0))
  have hvR : 0 ≤ vS P.FR P.PR (P.α • V.QL) (-(P.α • V.χL)) :=
    (integral_nonneg fun ς => devSum_nonneg _ _ _ _ ς).trans bR |> fun h =>
      (div_nonneg_iff.1 h).elim (fun h => h.1) (fun h => absurd h.2 (not_le.2 (Real.sqrt_pos.2 (pR_pos Q))))
  calc ((Measure.pi νL).prod (Measure.pi νR)) {w | ¬ P.GoodS V Q d w}
      ≤ ((Measure.pi νL).prod (Measure.pi νR)) {w | w.1 ∈ _} +
          ((Measure.pi νL).prod (Measure.pi νR)) {w | w.2 ∈ _} :=
        (measure_mono hsub).trans (measure_union_le _ _)
    _ ≤ (Measure.pi νL) _ + (Measure.pi νR) _ := add_le_add (PopProb.prod_fst_le _ _ _) (PopProb.prod_snd_le _ _ _)
    _ ≤ ENNReal.ofReal (vS P.FL P.PL V.QR (-V.χR) / d) +
          ENNReal.ofReal (Real.sqrt P.α * vS P.FR P.PR (P.α • V.QL) (-(P.α • V.χL)) / d) := add_le_add hL hR
    _ = ENNReal.ofReal ((vS P.FL P.PL V.QR (-V.χR) + Real.sqrt P.α * vS P.FR P.PR (P.α • V.QL) (-(P.α • V.χL))) / d) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← add_div]

/-- **`thm:obs-w2`(i)–(ii) for non-i.i.d. row inputs (in particular `thm:sgd` with arbitrary masks) at every
`s ∈ [0, 1]`**, `L`-rows: full `RowConvNI` (convergence in probability, `L¹`, and `W₂`, jointly with row inputs). -/
theorem PopProb.rowConvL_ni [Nonempty K] {ι κ : ℕ → Type*} [∀ n, Fintype (ι n)] [∀ n, Fintype (κ n)]
    [∀ n, DecidableEq (ι n)] [∀ n, DecidableEq (κ n)] [∀ n, Nonempty (ι n)] [∀ n, Nonempty (κ n)]
    (Z : P.Sizes ι κ) (νL : ∀ n, ι n → Measure ΞL) (νR : ∀ n, κ n → Measure ΞR)
    [∀ n i, IsProbabilityMeasure (νL n i)] [∀ n j, IsProbabilityMeasure (νR n j)]
    (hmL : ∀ n, P.PL = mixM (νL n)) (hmR : ∀ n, P.PR = mixM (νR n))
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    RowConvNI (fun n => PJN (νL n) (νR n) (NC (ι n) (κ n) K)) (fun n q => P.pairLs s q)
      P.limJL P.PL (1 * P.H4 P.fp) := by
  have := P.pL; have := P.pR
  have hα := Z.hα
  -- `mom4`
  have key : ∀ n, Integrable (fun q => ((Fintype.card (ι n) : ℝ)⁻¹ * ∑ i, ‖(P.pairLs s q i).2‖ ^ 2) ^ 2)
      (PJN (νL n) (νR n) (NC (ι n) (κ n) K)) ∧
      ∫ q, ((Fintype.card (ι n) : ℝ)⁻¹ * ∑ i, ‖(P.pairLs s q i).2‖ ^ 2) ^ 2
        ∂(PJN (νL n) (νR n) (NC (ι n) (κ n) K)) ≤ 1 * P.H4 P.fp := fun n => by
    set Q := P.cst Z.hα 0 (Z.hnp n) (one_le_card (ι n))
    obtain ⟨hI, hM⟩ := P.X4_total_ni (νL n) (νR n) (hmL n) (hmR n) (Q := Q) rfl Z.mL Z.mR hs
    have hpt : ∀ q : ((ι n → ΞL) × (κ n → ΞR)) × (Fin (NC (ι n) (κ n) K + 1) → ℝ),
        ((Fintype.card (ι n) : ℝ)⁻¹ * ∑ i, ‖(P.pairLs s q i).2‖ ^ 2) ^ 2 ≤
        1 * (‖(P.inst P.fp q.1.1 q.1.2).core.X (θs s q.2)‖ ^ 2 / Fintype.card (ι n)) ^ 2 := fun q => by
      have h1 : ∑ i, ‖(P.pairLs s q i).2‖ ^ 2 ≤ ‖(P.inst P.fp q.1.1 q.1.2).core.X (θs s q.2)‖ ^ 2 := by
        rw [← sum_norm_rowL_sq, Fintype.sum_sum_type]
        exact le_add_of_nonneg_right (sum_nonneg fun _ _ => sq_nonneg _)
      have h2 := pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left h1
        (inv_nonneg.2 (Nat.cast_nonneg (Fintype.card (ι n))))) 2
      refine h2.trans (le_of_eq ?_); rw [one_mul]; congr 1; ring
    have hc : Continuous fun q : ((ι n → ΞL) × (κ n → ΞR)) × (Fin (NC (ι n) (κ n) K + 1) → ℝ) =>
        ((Fintype.card (ι n) : ℝ)⁻¹ * ∑ i, ‖(P.pairLs s q i).2‖ ^ 2) ^ 2 :=
      (continuous_const.mul (continuous_finsetSum _ fun i _ =>
        (continuous_snd.comp (P.continuous_pairLs s i)).norm.pow 2)).pow 2
    have hi := (hI.const_mul 1).mono' hc.measurable.aestronglyMeasurable (ae_of_all _ fun q => by
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]; exact hpt q)
    refine ⟨hi, (integral_mono hi (hI.const_mul 1) hpt).trans ?_⟩
    rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left hM zero_le_one
  -- `inp_sq`
  have hinp_sq : ∀ Y : ΞL → ℝ, Measurable Y → MemLp Y 2 P.PL → ∀ n,
      Integrable (fun q : ((ι n → ΞL) × (κ n → ΞR)) × (Fin (NC (ι n) (κ n) K + 1) → ℝ) =>
        ((Fintype.card (ι n) : ℝ)⁻¹ * ∑ i, Y (q.1.1 i)) ^ 2) (PJN (νL n) (νR n) (NC (ι n) (κ n) K)) ∧
      ∫ q : ((ι n → ΞL) × (κ n → ΞR)) × (Fin (NC (ι n) (κ n) K + 1) → ℝ),
        ((Fintype.card (ι n) : ℝ)⁻¹ * ∑ i, Y (q.1.1 i)) ^ 2 ∂(PJN (νL n) (νR n) (NC (ι n) (κ n) K)) ≤
        ∫ x, Y x ^ 2 ∂P.PL := fun Y hYm hY n => by
    obtain ⟨i0, v0⟩ := avg_input_sq_ni (hmL n) hYm hY
    obtain ⟨i1, e1⟩ := int_comp_eval_fst (Measure.pi (νL n)) (Measure.pi (νR n)) i0
    obtain ⟨i2, e2⟩ := int_comp_eval_fst ((Measure.pi (νL n)).prod (Measure.pi (νR n)))
      (gaussPi (NC (ι n) (κ n) K + 1)) i1
    exact ⟨i2, (e2.trans e1).le.trans v0⟩
  -- `lln`
  have hlln : ∀ Y : ΞL → ℝ, MemLp Y 2 P.PL → ∀ t : ℝ, 0 < t →
      Tendsto (fun n => PJN (νL n) (νR n) (NC (ι n) (κ n) K)
        {q | t ≤ |(Fintype.card (ι n) : ℝ)⁻¹ * ∑ i, Y (q.1.1 i) - ∫ x, Y x ∂P.PL|}) atTop (𝓝 0) := by
    intro Y hY t ht
    have h0 : Tendsto (fun n => ENNReal.ofReal (variance Y P.PL / ((Fintype.card (ι n) : ℝ) * t ^ 2))) atTop (𝓝 0) := by
      have : Tendsto (fun n => variance Y P.PL / ((Fintype.card (ι n) : ℝ) * t ^ 2)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (Z.hn.atTop_mul_const (sq_pos_of_pos ht))
      simpa using ENNReal.tendsto_ofReal this
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0 (fun _ => bot_le) fun n => ?_
    refine (PopProb.prod_fst_le ((Measure.pi (νL n)).prod (Measure.pi (νR n))) (gaussPi (NC (ι n) (κ n) K + 1))
      {w | t ≤ |(Fintype.card (ι n) : ℝ)⁻¹ * ∑ i, Y (w.1 i) - ∫ x, Y x ∂P.PL|}).trans ?_
    refine (PopProb.prod_fst_le (Measure.pi (νL n)) (Measure.pi (νR n))
      {ξ | t ≤ |(Fintype.card (ι n) : ℝ)⁻¹ * ∑ i, Y (ξ i) - ∫ x, Y x ∂P.PL|}).trans ?_
    exact lln_cheb_ni' (νL n) (hmL n) hY ht
  -- `conv`
  have hconv : ∀ (g : ΞL × EuclideanSpace ℝ K → ℝ) (B L : ℝ), Continuous g → 0 ≤ L → (∀ ξ, |g (ξ, 0)| ≤ B) →
      (∀ ξ, IsPLip (fun a => g (ξ, a)) L 1) →
      ConvP (fun n => PJN (νL n) (νR n) (NC (ι n) (κ n) K)) (fun n q => empM (P.pairLs s q)) P.limJL g := by
    intro g B L hg hL0 hB hL t ht
    set Sg := P.fp.QR
    set T := -P.fp.χR
    have hok := P.fp.sokL
    have hL2 : 0 ≤ 2 * L := by linarith
    have hgb : ∀ ξ a, |g (ξ, a)| ≤ (B + L) + 2 * L * ‖a‖ ^ 2 := fun ξ a => plip_growth hL0 (hB ξ) (hL ξ) a
    set Q := fun n => P.cst Z.hα 0 (Z.hnp n) (one_le_card (ι n))
    have hsc : ∀ n, SameScalars (Q n) (Q 0) := fun n => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    have hsq : Tendsto (fun n => Real.sqrt (Q n).s) atTop atTop := by
      simp only [Est.Consts.s]
      exact Real.tendsto_sqrt_atTop.comp (Real.tendsto_sqrt_atTop.comp Z.hn)
    have hbar : MemLp (barJ P.FL Sg T g) 2 P.PL := memLp_barQ P.FL Sg P.PL hok hg hL2 hgb Z.mL
    have hbm : Measurable (barJ P.FL Sg T g) :=
      (RowSide.stronglyMeasurable_rowE Sg (cont_gsol P.FL T hg)).measurable
    have hc_lln : ∀ r : ℝ, 0 < r → Tendsto (fun n => ((Measure.pi (νL n)).prod (Measure.pi (νR n)))
        {w | r ≤ |(Fintype.card (ι n) : ℝ)⁻¹ * ∑ i, barJ P.FL Sg T g (w.1 i) - ∫ q, g q ∂P.limJL|}) atTop (𝓝 0) := by
      intro r hr
      have eI : ∫ q, g q ∂P.limJL = ∫ x, barJ P.FL Sg T g x ∂P.PL :=
        integral_lawQ P.FL Sg P.PL hok hg hL2 hgb Z.mL
      rw [eI]
      have h0 : Tendsto (fun n => ENNReal.ofReal (variance (barJ P.FL Sg T g) P.PL /
          ((Fintype.card (ι n) : ℝ) * r ^ 2))) atTop (𝓝 0) := by
        have : Tendsto (fun n => variance (barJ P.FL Sg T g) P.PL /
            ((Fintype.card (ι n) : ℝ) * r ^ 2)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop (Z.hn.atTop_mul_const (sq_pos_of_pos hr))
        simpa using ENNReal.tendsto_ofReal this
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0 (fun _ => bot_le) fun n =>
        (PopProb.prod_fst_le (Measure.pi (νL n)) (Measure.pi (νR n)) _).trans (lln_cheb_ni' (νL n) (hmL n) hbar hr)
    have hG := conv_good (W := fun n => (ι n → ΞL) × (κ n → ΞR))
      (G := fun n => Fin (NC (ι n) (κ n) K + 1) → ℝ)
      (PW := fun n => (Measure.pi (νL n)).prod (Measure.pi (νR n)))
      (PG := fun n => gaussPi (NC (ι n) (κ n) K + 1))
      (X := fun n q => (Fintype.card (ι n) : ℝ)⁻¹ * ∑ i, g (P.pairLs s q i))
      (Y := fun n w => (Fintype.card (ι n) : ℝ)⁻¹ * ∑ i, barJ P.FL Sg T g (w.1 i))
      (c := ∫ q, g q ∂P.limJL)
      (fun n => (Finset.measurable_sum _ fun i _ => hg.measurable.comp
        (((measurable_pi_apply i).comp (measurable_fst.comp measurable_fst)).prodMk
          ((rowL _).continuous.comp (P.continuous_Xs P.fp s)).measurable)).const_mul _)
      (fun n => (Finset.measurable_sum _ fun i _ => hbm.comp
        ((measurable_pi_apply i).comp measurable_fst)).const_mul _)
      (fun n w => by
        have hc : Continuous fun z => (Fintype.card (ι n) : ℝ)⁻¹ * ∑ i, g (P.pairLs s (w, z) i) :=
          continuous_const.mul (continuous_finsetSum _ fun i _ =>
            hg.comp ((P.continuous_pairLs s i).comp (continuous_const.prodMk continuous_id)))
        exact ((P.inst P.fp w.1 w.2).core.pg_comp_X (Real.sqrt s) (Real.sqrt (1 - s))
          (pg_rowavg w.1 (Sum.inl : ι n → ι n ⊕ κ n) hL2 hgb)).integrable hc.aestronglyMeasurable)
      (fun ε hε => by
        set Kerr := vS P.FL P.PL P.fp.QR (-P.fp.χR) + Real.sqrt P.α * vS P.FR P.PR (P.α • P.fp.QL) (-(P.α • P.fp.χL))
        have hlim : Tendsto (fun d : ℝ => ENNReal.ofReal (Kerr / d)) atTop (𝓝 0) := by
          simpa using ENNReal.tendsto_ofReal (tendsto_const_nhds.div_atTop tendsto_id)
        obtain ⟨d, hd1, hd⟩ := ((hlim.eventually (ge_mem_nhds hε)).and (eventually_gt_atTop (0 : ℝ))).exists
        set C := 2 * (L * (4 + 2) * P.Mo P.fp d) + P.rateE P.fp (Q 0) d _ _ (plA_L hL0 (by norm_num : (0 : ℝ) ≤ 4))
          (plB_L (K := K) hL0 (by norm_num : (0 : ℝ) ≤ 4))
        refine ⟨fun n => {w | P.GoodS P.fp (Q n) d w}, fun n => C / Real.sqrt (Q n).s,
          tendsto_const_nhds.div_atTop hsq,
          Eventually.of_forall fun n => (P.goodS_prob_ni P.fp (νL n) (νR n) (hmL n) (hmR n) (Q n) rfl Z.mL Z.mR hd).trans hd1,
          fun n w hw => ?_⟩
        have h := (P.rates_msr (P.cst_hyps Z.hα 0 (Z.hnp n) (one_le_card (ι n))) Z.hA P.fp_spec hd.le
          (ξ := w.1) (ς := w.2) hw).plipL s hs (fun i a => g (w.1 i, a)) (fun _ => 1) L 4 hL0 (by norm_num)
          (fun _ => zero_le_one) (fun i => hL (w.1 i)) rms_one
        rw [P.rateE_congr P.fp (hsc n)] at h
        have e : ∫ z, (Fintype.card (ι n) : ℝ)⁻¹ * ∑ i, g (w.1 i,
            rowL (Sum.inl i) ((P.inst P.fp w.1 w.2).core.X (θs 0 z))) ∂(gaussPi (NC (ι n) (κ n) K + 1)) =
            (Fintype.card (ι n) : ℝ)⁻¹ * ∑ i, barJ P.FL Sg T g (w.1 i) := by
          simp_rw [P.xL_eq P.fp w.1 w.2]
          exact mean_sideQ P.FL Sg hok hg hL2 hgb w.1 (P.inst P.fp w.1 w.2) Sum.inl
            (fun i => (P.inst P.fp w.1 w.2).noiseCov_ur (Sum.inl i))
        rwa [e] at h)
      hc_lln ht
    simpa only [integral_empM' _ hg.measurable] using hG
  exact
  { pr := fun n => inferInstance
    pJ := inferInstance
    fst := lawJ_fst P.FL _ _ P.PL
    sq := by
      have e : P.limJL.map Prod.snd = P.limL := lawJ_snd P.FL _ _ P.PL
      rw [e]; exact sq_of_one (integrable_sq_lawF P.FL P.fp.QR P.PL P.fp.sokL Z.mL)
    meas := fun n i => ((measurable_pi_apply i).comp (measurable_fst.comp measurable_fst)).prodMk
      ((rowL _).continuous.comp (P.continuous_Xs P.fp s)).measurable
    inp_sq := hinp_sq
    lln := hlln
    conv := hconv
    int4 := fun n => (key n).1
    mom4 := fun n => (key n).2 }

/-- **`thm:obs-w2`(i)–(ii) for non-i.i.d. row inputs (in particular `thm:sgd` with arbitrary masks) at every
`s ∈ [0, 1]`**, `R`-rows: full `RowConvNI` (convergence in probability, `L¹`, and `W₂`, jointly with row inputs). -/
theorem PopProb.rowConvR_ni [Nonempty K] {ι κ : ℕ → Type*} [∀ n, Fintype (ι n)] [∀ n, Fintype (κ n)]
    [∀ n, DecidableEq (ι n)] [∀ n, DecidableEq (κ n)] [∀ n, Nonempty (ι n)] [∀ n, Nonempty (κ n)]
    (Z : P.Sizes ι κ) (νL : ∀ n, ι n → Measure ΞL) (νR : ∀ n, κ n → Measure ΞR)
    [∀ n i, IsProbabilityMeasure (νL n i)] [∀ n j, IsProbabilityMeasure (νR n j)]
    (hmL : ∀ n, P.PL = mixM (νL n)) (hmR : ∀ n, P.PR = mixM (νR n))
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    RowConvNI (fun n => PJN (νL n) (νR n) (NC (ι n) (κ n) K)) (fun n q => P.pairRs s q)
      P.limJR P.PR (P.α ^ 2 * P.H4 P.fp) := by
  have := P.pL; have := P.pR
  have hα := Z.hα
  -- `mom4`
  have key : ∀ n, Integrable (fun q => ((Fintype.card (κ n) : ℝ)⁻¹ * ∑ j, ‖(P.pairRs s q j).2‖ ^ 2) ^ 2)
      (PJN (νL n) (νR n) (NC (ι n) (κ n) K)) ∧
      ∫ q, ((Fintype.card (κ n) : ℝ)⁻¹ * ∑ j, ‖(P.pairRs s q j).2‖ ^ 2) ^ 2
        ∂(PJN (νL n) (νR n) (NC (ι n) (κ n) K)) ≤ P.α ^ 2 * P.H4 P.fp := fun n => by
    set Q := P.cst Z.hα 0 (Z.hnp n) (one_le_card (ι n))
    obtain ⟨hI, hM⟩ := P.X4_total_ni (νL n) (νR n) (hmL n) (hmR n) (Q := Q) rfl Z.mL Z.mR hs
    have hpt : ∀ q : ((ι n → ΞL) × (κ n → ΞR)) × (Fin (NC (ι n) (κ n) K + 1) → ℝ),
        ((Fintype.card (κ n) : ℝ)⁻¹ * ∑ j, ‖(P.pairRs s q j).2‖ ^ 2) ^ 2 ≤
        P.α ^ 2 * (‖(P.inst P.fp q.1.1 q.1.2).core.X (θs s q.2)‖ ^ 2 / Fintype.card (ι n)) ^ 2 := fun q => by
      have h1 : ∑ j, ‖(P.pairRs s q j).2‖ ^ 2 ≤ ‖(P.inst P.fp q.1.1 q.1.2).core.X (θs s q.2)‖ ^ 2 := by
        rw [← sum_norm_rowL_sq, Fintype.sum_sum_type]
        exact le_add_of_nonneg_left (sum_nonneg fun _ _ => sq_nonneg _)
      have h2 := pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left h1
        (inv_nonneg.2 (Nat.cast_nonneg (Fintype.card (κ n))))) 2
      refine h2.trans (le_of_eq ?_)
      have hp : (Fintype.card (κ n) : ℝ) ≠ 0 := (pR_pos Q).ne'
      have hn : (Fintype.card (ι n) : ℝ) ≠ 0 := (nR_pos Q).ne'
      have he : (Fintype.card (ι n) : ℝ) = P.α * Fintype.card (κ n) := Z.hnp n
      rw [he]; field_simp
    have hc : Continuous fun q : ((ι n → ΞL) × (κ n → ΞR)) × (Fin (NC (ι n) (κ n) K + 1) → ℝ) =>
        ((Fintype.card (κ n) : ℝ)⁻¹ * ∑ j, ‖(P.pairRs s q j).2‖ ^ 2) ^ 2 :=
      (continuous_const.mul (continuous_finsetSum _ fun j _ =>
        (continuous_snd.comp (P.continuous_pairRs s j)).norm.pow 2)).pow 2
    have hi := (hI.const_mul (P.α ^ 2)).mono' hc.measurable.aestronglyMeasurable (ae_of_all _ fun q => by
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]; exact hpt q)
    refine ⟨hi, (integral_mono hi (hI.const_mul (P.α ^ 2)) hpt).trans ?_⟩
    rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left hM (sq_nonneg _)
  -- `inp_sq`
  have hinp_sq : ∀ Y : ΞR → ℝ, Measurable Y → MemLp Y 2 P.PR → ∀ n,
      Integrable (fun q : ((ι n → ΞL) × (κ n → ΞR)) × (Fin (NC (ι n) (κ n) K + 1) → ℝ) =>
        ((Fintype.card (κ n) : ℝ)⁻¹ * ∑ j, Y (q.1.2 j)) ^ 2) (PJN (νL n) (νR n) (NC (ι n) (κ n) K)) ∧
      ∫ q : ((ι n → ΞL) × (κ n → ΞR)) × (Fin (NC (ι n) (κ n) K + 1) → ℝ),
        ((Fintype.card (κ n) : ℝ)⁻¹ * ∑ j, Y (q.1.2 j)) ^ 2 ∂(PJN (νL n) (νR n) (NC (ι n) (κ n) K)) ≤
        ∫ x, Y x ^ 2 ∂P.PR := fun Y hYm hY n => by
    obtain ⟨i0, v0⟩ := avg_input_sq_ni (hmR n) hYm hY
    obtain ⟨i1, e1⟩ := int_comp_eval_snd (Measure.pi (νL n)) (Measure.pi (νR n)) i0
    obtain ⟨i2, e2⟩ := int_comp_eval_fst ((Measure.pi (νL n)).prod (Measure.pi (νR n)))
      (gaussPi (NC (ι n) (κ n) K + 1)) i1
    exact ⟨i2, (e2.trans e1).le.trans v0⟩
  -- `lln`
  have hlln : ∀ Y : ΞR → ℝ, MemLp Y 2 P.PR → ∀ t : ℝ, 0 < t →
      Tendsto (fun n => PJN (νL n) (νR n) (NC (ι n) (κ n) K)
        {q | t ≤ |(Fintype.card (κ n) : ℝ)⁻¹ * ∑ j, Y (q.1.2 j) - ∫ x, Y x ∂P.PR|}) atTop (𝓝 0) := by
    intro Y hY t ht
    have hcardR : Tendsto (fun n => (Fintype.card (κ n) : ℝ)) atTop atTop := by
      have e : (fun n => (Fintype.card (κ n) : ℝ)) = fun n => (Fintype.card (ι n) : ℝ) / P.α := by
        funext n; rw [Z.hnp n, mul_div_cancel_left₀ _ hα.ne']
      rw [e]; exact Z.hn.atTop_div_const hα
    have h0 : Tendsto (fun n => ENNReal.ofReal (variance Y P.PR / ((Fintype.card (κ n) : ℝ) * t ^ 2))) atTop (𝓝 0) := by
      have : Tendsto (fun n => variance Y P.PR / ((Fintype.card (κ n) : ℝ) * t ^ 2)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (hcardR.atTop_mul_const (sq_pos_of_pos ht))
      simpa using ENNReal.tendsto_ofReal this
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0 (fun _ => bot_le) fun n => ?_
    refine (PopProb.prod_fst_le ((Measure.pi (νL n)).prod (Measure.pi (νR n))) (gaussPi (NC (ι n) (κ n) K + 1))
      {w | t ≤ |(Fintype.card (κ n) : ℝ)⁻¹ * ∑ j, Y (w.2 j) - ∫ x, Y x ∂P.PR|}).trans ?_
    refine (PopProb.prod_snd_le (Measure.pi (νL n)) (Measure.pi (νR n))
      {ς | t ≤ |(Fintype.card (κ n) : ℝ)⁻¹ * ∑ j, Y (ς j) - ∫ x, Y x ∂P.PR|}).trans ?_
    exact lln_cheb_ni' (νR n) (hmR n) hY ht
  -- `conv`
  have hconv : ∀ (g : ΞR × EuclideanSpace ℝ K → ℝ) (B L : ℝ), Continuous g → 0 ≤ L → (∀ ς, |g (ς, 0)| ≤ B) →
      (∀ ς, IsPLip (fun a => g (ς, a)) L 1) →
      ConvP (fun n => PJN (νL n) (νR n) (NC (ι n) (κ n) K)) (fun n q => empM (P.pairRs s q)) P.limJR g := by
    intro g B L hg hL0 hB hL t ht
    set Sg := P.α • P.fp.QL
    set T := -(P.α • P.fp.χL)
    have hok := P.fp.sokR P.α
    have hL2 : 0 ≤ 2 * L := by linarith
    have hgb : ∀ ς a, |g (ς, a)| ≤ (B + L) + 2 * L * ‖a‖ ^ 2 := fun ς a => plip_growth hL0 (hB ς) (hL ς) a
    set Q := fun n => P.cst Z.hα 0 (Z.hnp n) (one_le_card (ι n))
    have hsc : ∀ n, SameScalars (Q n) (Q 0) := fun n => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    have hsq : Tendsto (fun n => Real.sqrt (Q n).s) atTop atTop := by
      simp only [Est.Consts.s]
      exact Real.tendsto_sqrt_atTop.comp (Real.tendsto_sqrt_atTop.comp Z.hn)
    have hcardR : Tendsto (fun n => (Fintype.card (κ n) : ℝ)) atTop atTop := by
      have e : (fun n => (Fintype.card (κ n) : ℝ)) = fun n => (Fintype.card (ι n) : ℝ) / P.α := by
        funext n; rw [Z.hnp n, mul_div_cancel_left₀ _ hα.ne']
      rw [e]; exact Z.hn.atTop_div_const hα
    have hbar : MemLp (barJ P.FR Sg T g) 2 P.PR := memLp_barQ P.FR Sg P.PR hok hg hL2 hgb Z.mR
    have hbm : Measurable (barJ P.FR Sg T g) :=
      (RowSide.stronglyMeasurable_rowE Sg (cont_gsol P.FR T hg)).measurable
    have hc_lln : ∀ r : ℝ, 0 < r → Tendsto (fun n => ((Measure.pi (νL n)).prod (Measure.pi (νR n)))
        {w | r ≤ |(Fintype.card (κ n) : ℝ)⁻¹ * ∑ j, barJ P.FR Sg T g (w.2 j) - ∫ q, g q ∂P.limJR|}) atTop (𝓝 0) := by
      intro r hr
      have eI : ∫ q, g q ∂P.limJR = ∫ x, barJ P.FR Sg T g x ∂P.PR :=
        integral_lawQ P.FR Sg P.PR hok hg hL2 hgb Z.mR
      rw [eI]
      have h0 : Tendsto (fun n => ENNReal.ofReal (variance (barJ P.FR Sg T g) P.PR /
          ((Fintype.card (κ n) : ℝ) * r ^ 2))) atTop (𝓝 0) := by
        have : Tendsto (fun n => variance (barJ P.FR Sg T g) P.PR /
            ((Fintype.card (κ n) : ℝ) * r ^ 2)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop (hcardR.atTop_mul_const (sq_pos_of_pos hr))
        simpa using ENNReal.tendsto_ofReal this
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0 (fun _ => bot_le) fun n =>
        (PopProb.prod_snd_le (Measure.pi (νL n)) (Measure.pi (νR n)) _).trans (lln_cheb_ni' (νR n) (hmR n) hbar hr)
    have hG := conv_good (W := fun n => (ι n → ΞL) × (κ n → ΞR))
      (G := fun n => Fin (NC (ι n) (κ n) K + 1) → ℝ)
      (PW := fun n => (Measure.pi (νL n)).prod (Measure.pi (νR n)))
      (PG := fun n => gaussPi (NC (ι n) (κ n) K + 1))
      (X := fun n q => (Fintype.card (κ n) : ℝ)⁻¹ * ∑ j, g (P.pairRs s q j))
      (Y := fun n w => (Fintype.card (κ n) : ℝ)⁻¹ * ∑ j, barJ P.FR Sg T g (w.2 j))
      (c := ∫ q, g q ∂P.limJR)
      (fun n => (Finset.measurable_sum _ fun j _ => hg.measurable.comp
        (((measurable_pi_apply j).comp (measurable_snd.comp measurable_fst)).prodMk
          ((rowL _).continuous.comp (P.continuous_Xs P.fp s)).measurable)).const_mul _)
      (fun n => (Finset.measurable_sum _ fun j _ => hbm.comp
        ((measurable_pi_apply j).comp measurable_snd)).const_mul _)
      (fun n w => by
        have hc : Continuous fun z => (Fintype.card (κ n) : ℝ)⁻¹ * ∑ j, g (P.pairRs s (w, z) j) :=
          continuous_const.mul (continuous_finsetSum _ fun j _ =>
            hg.comp ((P.continuous_pairRs s j).comp (continuous_const.prodMk continuous_id)))
        exact ((P.inst P.fp w.1 w.2).core.pg_comp_X (Real.sqrt s) (Real.sqrt (1 - s))
          (pg_rowavg w.2 (Sum.inr : κ n → ι n ⊕ κ n) hL2 hgb)).integrable hc.aestronglyMeasurable)
      (fun ε hε => by
        set Kerr := vS P.FL P.PL P.fp.QR (-P.fp.χR) + Real.sqrt P.α * vS P.FR P.PR (P.α • P.fp.QL) (-(P.α • P.fp.χL))
        have hlim : Tendsto (fun d : ℝ => ENNReal.ofReal (Kerr / d)) atTop (𝓝 0) := by
          simpa using ENNReal.tendsto_ofReal (tendsto_const_nhds.div_atTop tendsto_id)
        obtain ⟨d, hd1, hd⟩ := ((hlim.eventually (ge_mem_nhds hε)).and (eventually_gt_atTop (0 : ℝ))).exists
        set C := 2 * (L * (4 + 2 * Real.sqrt P.α) * P.Mo P.fp d) + P.rateE P.fp (Q 0) d _ _
          (plA_R Z.hα.le hL0 (by norm_num : (0 : ℝ) ≤ 4))
          (plB_R (K := K) Z.hα.le hL0 (by norm_num : (0 : ℝ) ≤ 4))
        refine ⟨fun n => {w | P.GoodS P.fp (Q n) d w}, fun n => C / Real.sqrt (Q n).s,
          tendsto_const_nhds.div_atTop hsq,
          Eventually.of_forall fun n => (P.goodS_prob_ni P.fp (νL n) (νR n) (hmL n) (hmR n) (Q n) rfl Z.mL Z.mR hd).trans hd1,
          fun n w hw => ?_⟩
        have hαn : (Fintype.card (ι n) : ℝ) / (Fintype.card (κ n) : ℝ) = P.α := np_ratio (Q n)
        have h := (P.rates_msr (P.cst_hyps Z.hα 0 (Z.hnp n) (one_le_card (ι n))) Z.hA P.fp_spec hd.le
          (ξ := w.1) (ς := w.2) hw).plipR s hs (fun j a => g (w.2 j, a)) (fun _ => 1) L 4 hL0 (by norm_num)
          (fun _ => zero_le_one) (fun j => hL (w.2 j)) rms_one
        rw [P.rateE_congr P.fp (hsc n)] at h
        have e : ∫ z, (Fintype.card (κ n) : ℝ)⁻¹ * ∑ j, g (w.2 j,
            rowL (Sum.inr j) ((P.inst P.fp w.1 w.2).core.X (θs 0 z))) ∂(gaussPi (NC (ι n) (κ n) K + 1)) =
            (Fintype.card (κ n) : ℝ)⁻¹ * ∑ j, barJ P.FR Sg T g (w.2 j) := by
          simp_rw [P.xR_eq P.fp w.1 w.2 hαn]
          exact mean_sideQ P.FR Sg hok hg hL2 hgb w.2 (P.inst P.fp w.1 w.2) Sum.inr
            (fun j => by rw [show Sg = P.α • P.fp.QL from rfl, ← hαn]; exact (P.inst P.fp w.1 w.2).noiseCov_ur (Sum.inr j))
        rwa [e] at h)
      hc_lln ht
    simpa only [integral_empM' _ hg.measurable] using hG
  exact
  { pr := fun n => inferInstance
    pJ := inferInstance
    fst := lawJ_fst P.FR _ _ P.PR
    sq := by
      have e : P.limJR.map Prod.snd = P.limR := lawJ_snd P.FR _ _ P.PR
      rw [e]; exact sq_of_one (integrable_sq_lawF P.FR (P.α • P.fp.QL) P.PR (P.fp.sokR P.α) Z.mR)
    meas := fun n j => ((measurable_pi_apply j).comp (measurable_snd.comp measurable_fst)).prodMk
      ((rowL _).continuous.comp (P.continuous_Xs P.fp s)).measurable
    inp_sq := hinp_sq
    lln := hlln
    conv := hconv
    int4 := fun n => (key n).1
    mom4 := fun n => (key n).2 }

end PopProbNI

end FrozenCGMT.MSR
