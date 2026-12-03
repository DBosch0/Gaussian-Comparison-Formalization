/-
**Tools for `thm:convex`.**

* `mo_unif`: the Moore–Osgood argument in `ε`–`δ` form, along any filter.
* `W2sq_map_le`, `moment_of_W2`: `W₂` under bounded linear maps, and second moments of `W₂`-close laws. The spaces need
  not be proper.
* `plip_W2`: integrals of pseudo-Lipschitz functions with values in a Banach space are uniformly continuous for `W₂` on
  sets of bounded second moment.
* `ofReal_avg`, `lint_empM`: second moments of empirical laws.
-/
import FrozenCGMT.Convex.Rate
import FrozenCGMT.W2.Triangle

open MeasureTheory Filter Topology
open scoped ENNReal NNReal

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace FrozenCGMT.BENRow

open FrozenCGMT.W2 FrozenCGMT.Bridge

/-- **Moore–Osgood, `ε`–`δ` form.** -/
theorem mo_unif {A : Type*} [MetricSpace A] [CompleteSpace A] {Ω : ℕ → Type*} [∀ p, MeasurableSpace (Ω p)]
    (P : ∀ p, Measure (Ω p)) [∀ p, IsProbabilityMeasure (P p)] {I : Type*} (Fi : Filter I) [Fi.NeBot]
    (Y : I → ∀ p, Ω p → A) (Yinf : ∀ p, Ω p → A) (L : I → A)
    (hE : ∀ τ > 0, ∀ᶠ i in Fi, Tendsto (fun p => (P p).real {ω | ¬ dist (Y i p ω) (Yinf p ω) ≤ τ}) atTop (𝓝 0))
    (hY : ∀ i, ∀ ε > 0, Tendsto (fun p => (P p).real {ω | ε < dist (Y i p ω) (L i)}) atTop (𝓝 0)) :
    ∃ Linf : A, Tendsto L Fi (𝓝 Linf) ∧
      ∀ ε > 0, Tendsto (fun p => (P p).real {ω | ε < dist (Yinf p ω) Linf}) atTop (𝓝 0) := by
  have hLL : ∀ τ > 0, ∀ i j,
      Tendsto (fun p => (P p).real {ω | ¬ dist (Y i p ω) (Yinf p ω) ≤ τ}) atTop (𝓝 0) →
      Tendsto (fun p => (P p).real {ω | ¬ dist (Y j p ω) (Yinf p ω) ≤ τ}) atTop (𝓝 0) →
      dist (L i) (L j) ≤ 4 * τ := by
    intro τ hτ i j hi hj
    obtain ⟨p, ω, hω⟩ := LongTime.exists_good P (s := ![
      fun p => {ω | ¬ dist (Y i p ω) (Yinf p ω) ≤ τ},
      fun p => {ω | ¬ dist (Y j p ω) (Yinf p ω) ≤ τ},
      fun p => {ω | τ < dist (Y i p ω) (L i)},
      fun p => {ω | τ < dist (Y j p ω) (L j)}])
      (fun k => by fin_cases k; exacts [hi, hj, hY i _ hτ, hY j _ hτ])
    have h0 : dist (Y i p ω) (Yinf p ω) ≤ τ := not_not.1 (hω 0)
    have h1 : dist (Y j p ω) (Yinf p ω) ≤ τ := not_not.1 (hω 1)
    have h2 : dist (Y i p ω) (L i) ≤ τ := not_lt.1 (hω 2)
    have h3 : dist (Y j p ω) (L j) ≤ τ := not_lt.1 (hω 3)
    have t1 := dist_triangle4 (L i) (Y i p ω) (Yinf p ω) (L j)
    have t2 := dist_triangle (Yinf p ω) (Y j p ω) (L j)
    rw [dist_comm (L i) (Y i p ω)] at t1
    rw [dist_comm (Yinf p ω) (Y j p ω)] at t2
    linarith
  have hcau : Cauchy (Fi.map L) := by
    refine Metric.cauchy_iff.2 ⟨Filter.map_neBot, fun ε hε => ?_⟩
    refine ⟨_, Filter.image_mem_map (hE (ε / 8) (by positivity)), ?_⟩
    rintro _ ⟨i, hi, rfl⟩ _ ⟨j, hj, rfl⟩
    have := hLL (ε / 8) (by positivity) i j hi hj
    linarith
  obtain ⟨Linf, hLim⟩ := CompleteSpace.complete hcau
  have hLim' : Tendsto L Fi (𝓝 Linf) := hLim
  refine ⟨Linf, hLim', fun ε hε => ?_⟩
  obtain ⟨i, hi, hi'⟩ := ((hE (ε / 4) (by positivity)).and
    (hLim'.eventually (Metric.ball_mem_nhds Linf (show (0:ℝ) < ε / 4 by positivity)))).exists
  have hdi : dist (L i) Linf < ε / 4 := hi'
  have hsum := hi.add (hY i (ε / 4) (by positivity))
  rw [add_zero] at hsum
  refine squeeze_zero (fun _ => measureReal_nonneg) (fun p => ?_) hsum
  refine (measureReal_mono (show {ω | ε < dist (Yinf p ω) Linf} ⊆
      {ω | ¬ dist (Y i p ω) (Yinf p ω) ≤ ε / 4} ∪ {ω | ε / 4 < dist (Y i p ω) (L i)} from fun ω hω => ?_)).trans
    (measureReal_union_le _ _)
  by_contra hn
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not, not_lt] at hn hω
  have := dist_triangle4 (Yinf p ω) (Y i p ω) (L i) Linf
  rw [dist_comm (Yinf p ω) (Y i p ω)] at this
  linarith

/-! ### `W₂` -/

section W

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

/-- A near-optimal coupling. -/
lemma exists_coupling {μ ν : Measure E} {c : ℝ≥0∞} (h : W2sq μ ν < c) :
    ∃ π : Measure (E × E), IsCoupling π μ ν ∧ ∫⁻ p, ‖p.1 - p.2‖ₑ ^ 2 ∂π < c := by
  unfold W2sq at h
  obtain ⟨π, hπ⟩ := iInf_lt_iff.1 h
  obtain ⟨h1, h2⟩ := iInf_lt_iff.1 hπ
  exact ⟨π, h1, h2⟩

/-- **`W₂` under a bounded linear map.** -/
theorem W2sq_map_le [NormedSpace ℝ E] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace F]
    [BorelSpace F] [SecondCountableTopology F] (f : E →L[ℝ] F) {μ ν : Measure E} {c : ℝ≥0∞} (h : W2sq μ ν < c) :
    W2sq (μ.map f) (ν.map f) ≤ ‖f‖ₑ ^ 2 * c := by
  obtain ⟨π, hπ, hc⟩ := exists_coupling h
  have hf : Measurable f := f.continuous.measurable
  have hff : Measurable (Prod.map f f) := hf.prodMap hf
  have hcp : IsCoupling (π.map (Prod.map f f)) (μ.map f) (ν.map f) := by
    constructor
    · rw [Measure.map_map measurable_fst hff, ← hπ.fst, Measure.map_map hf measurable_fst]; rfl
    · rw [Measure.map_map measurable_snd hff, ← hπ.snd, Measure.map_map hf measurable_snd]; rfl
  refine (W2sq_le hcp).trans ?_
  have hm : Measurable fun p : F × F => ‖p.1 - p.2‖ₑ ^ 2 :=
    ((measurable_fst.sub measurable_snd).eNorm).pow_const 2
  have hmE : Measurable fun p : E × E => ‖p.1 - p.2‖ₑ ^ 2 :=
    ((measurable_fst.sub measurable_snd).eNorm).pow_const 2
  rw [lintegral_map hm hff]
  calc ∫⁻ p, ‖(Prod.map f f p).1 - (Prod.map f f p).2‖ₑ ^ 2 ∂π
      ≤ ∫⁻ p, ‖f‖ₑ ^ 2 * ‖p.1 - p.2‖ₑ ^ 2 ∂π := by
        refine lintegral_mono fun p => ?_
        simp only [Prod.map_fst, Prod.map_snd]
        rw [← map_sub, ← mul_pow]
        exact pow_le_pow_left' (f.le_opENorm _) 2
    _ = ‖f‖ₑ ^ 2 * ∫⁻ p, ‖p.1 - p.2‖ₑ ^ 2 ∂π := lintegral_const_mul _ hmE
    _ ≤ _ := by gcongr

/-- `‖x‖² ≤ 2‖y‖² + 2‖x − y‖²` in `[0, ∞]`. -/
lemma enorm_sq_tri {V : Type*} [NormedAddCommGroup V] (x y : V) :
    ‖x‖ₑ ^ 2 ≤ 2 * ‖y‖ₑ ^ 2 + 2 * ‖x - y‖ₑ ^ 2 := by
  have h : ‖x‖ ^ 2 ≤ 2 * ‖y‖ ^ 2 + 2 * ‖x - y‖ ^ 2 := by
    have h1 : ‖x‖ ≤ ‖x - y‖ + ‖y‖ := norm_le_norm_sub_add x y
    have h2 := pow_le_pow_left₀ (norm_nonneg x) h1 2
    nlinarith [sq_nonneg (‖x - y‖ - ‖y‖)]
  have h' := ENNReal.ofReal_le_ofReal h
  rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul zero_le_two,
    ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_pow (norm_nonneg _), ENNReal.ofReal_pow (norm_nonneg _),
    ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, ofReal_norm, ofReal_norm] at h'
  simpa using h'

/-- **Second moments of `W₂`-close laws.** -/
theorem moment_of_W2 {μ ν : Measure E} {c : ℝ≥0∞} (h : W2sq μ ν < c) :
    ∫⁻ x, ‖x‖ₑ ^ 2 ∂μ ≤ 2 * ∫⁻ x, ‖x‖ₑ ^ 2 ∂ν + 2 * c := by
  obtain ⟨π, hπ, hc⟩ := exists_coupling h
  have hn : Measurable fun x : E => ‖x‖ₑ ^ 2 := measurable_eNorm.pow_const 2
  have hmE : Measurable fun p : E × E => ‖p.1 - p.2‖ₑ ^ 2 :=
    ((measurable_fst.sub measurable_snd).eNorm).pow_const 2
  rw [← hπ.fst, ← hπ.snd, lintegral_map hn measurable_fst, lintegral_map hn measurable_snd]
  calc ∫⁻ p, ‖p.1‖ₑ ^ 2 ∂π ≤ ∫⁻ p, (2 * ‖p.2‖ₑ ^ 2 + 2 * ‖p.1 - p.2‖ₑ ^ 2) ∂π :=
        lintegral_mono fun p => enorm_sq_tri _ _
    _ = 2 * ∫⁻ p, ‖p.2‖ₑ ^ 2 ∂π + 2 * ∫⁻ p, ‖p.1 - p.2‖ₑ ^ 2 ∂π := by
        have hn2 : Measurable fun p : E × E => ‖p.2‖ₑ ^ 2 := hn.comp measurable_snd
        rw [lintegral_add_right _ (hmE.const_mul 2), lintegral_const_mul _ hn2, lintegral_const_mul _ hmE]
    _ ≤ _ := by gcongr

/-- A bound on `∫⁻ ‖f‖²` as a real integral. -/
lemma sq_of_lint {X V : Type*} [MeasurableSpace X] [NormedAddCommGroup V] {μ : Measure X} {f : X → V}
    (hf : AEStronglyMeasurable f μ) {m : ℝ} (hm : 0 ≤ m) (h : ∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ ≤ ENNReal.ofReal m) :
    Integrable (fun x => ‖f x‖ ^ 2) μ ∧ ∫ x, ‖f x‖ ^ 2 ∂μ ≤ m := by
  have hme : AEStronglyMeasurable (fun x => ‖f x‖ ^ 2) μ := hf.norm.pow 2
  have e : ∀ x, ENNReal.ofReal (‖f x‖ ^ 2) = ‖f x‖ₑ ^ 2 := fun x => by
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  constructor
  · refine ⟨hme, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun x => by positivity)]
    simp only [e]
    exact h.trans_lt ENNReal.ofReal_lt_top
  · rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun x => by positivity) hme]
    simp only [e]
    exact ENNReal.toReal_le_of_le_ofReal hm h

/-- **Integrals of pseudo-Lipschitz functions are uniformly continuous for `W₂`** on sets of bounded second moment. -/
theorem plip_W2 {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [CompleteSpace A] {Θ : E → A} {C : ℝ}
    (hC : 0 ≤ C) (hΘ : PLip Θ C) (m : ℝ≥0) {τ : ℝ} (hτ : 0 < τ) :
    ∃ d : ℝ, 0 < d ∧ ∀ μ ν : Measure E, IsProbabilityMeasure μ → IsProbabilityMeasure ν →
      ∫⁻ x, ‖x‖ₑ ^ 2 ∂μ ≤ m → ∫⁻ x, ‖x‖ₑ ^ 2 ∂ν ≤ m → W2sq μ ν ≤ ENNReal.ofReal d →
      dist (∫ x, Θ x ∂μ) (∫ x, Θ x ∂ν) ≤ τ := by
  set B : ℝ := 3 / 2 * (1 + 2 * m)
  have hB : 0 < B := by positivity
  set la : ℝ := τ / (2 * (C + 1) * B)
  have hla : 0 < la := by positivity
  set d : ℝ := τ * la / (2 * (C + 1))
  have hd : 0 < d := by positivity
  refine ⟨d, hd, fun μ ν hμ hν h1 h2 hW => ?_⟩
  have hlt : W2sq μ ν < ENNReal.ofReal (2 * d) :=
    hW.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (by linarith))
  obtain ⟨π, hπ, hc⟩ := exists_coupling hlt
  have hΘc : Continuous Θ := PLip.continuous hΘ
  have hπp : IsProbabilityMeasure π := by
    constructor
    have := congrArg (fun m : Measure E => m Set.univ) hπ.fst
    simp only [Measure.map_apply measurable_fst MeasurableSet.univ, Set.preimage_univ, measure_univ] at this
    exact this
  have hn : Measurable fun x : E => ‖x‖ₑ ^ 2 := measurable_eNorm.pow_const 2
  have hm0 : (0:ℝ) ≤ m := m.2
  have em : (m : ℝ≥0∞) = ENNReal.ofReal m := by rw [ENNReal.ofReal_coe_nnreal]
  rw [← hπ.fst, lintegral_map hn measurable_fst, em] at h1
  rw [← hπ.snd, lintegral_map hn measurable_snd, em] at h2
  obtain ⟨i1, b1⟩ := sq_of_lint (f := fun p : E × E => p.1) measurable_fst.aestronglyMeasurable hm0 h1
  obtain ⟨i2, b2⟩ := sq_of_lint (f := fun p : E × E => p.2) measurable_snd.aestronglyMeasurable hm0 h2
  obtain ⟨i3, b3⟩ := sq_of_lint (f := fun p : E × E => p.1 - p.2)
    (measurable_fst.sub measurable_snd).aestronglyMeasurable (by positivity) hc.le
  -- integrability of `Θ`
  have hΘi : ∀ {g : E × E → E}, Continuous g → Integrable (fun p => ‖g p‖ ^ 2) π →
      Integrable (fun p => Θ (g p)) π := fun {g} hg hi => by
    refine Integrable.mono' (((integrable_const (‖Θ 0‖ + C)).add (hi.const_mul (2 * C))))
      (hΘc.comp hg).aestronglyMeasurable (Eventually.of_forall fun p => ?_)
    have h := hΘ (g p) 0
    rw [sub_zero, norm_zero, add_zero] at h
    have h' : ‖Θ (g p)‖ ≤ ‖Θ (g p) - Θ 0‖ + ‖Θ 0‖ := norm_le_norm_sub_add _ _
    show ‖Θ (g p)‖ ≤ ‖Θ 0‖ + C + 2 * C * ‖g p‖ ^ 2
    have h3 : C * (1 + ‖g p‖) * ‖g p‖ ≤ C * (1 + 2 * ‖g p‖ ^ 2) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (‖g p‖ - 1)]) hC
    nlinarith
  have j1 := hΘi continuous_fst i1
  have j2 := hΘi continuous_snd i2
  rw [← hπ.fst, ← hπ.snd, integral_map measurable_fst.aemeasurable hΘc.aestronglyMeasurable,
    integral_map measurable_snd.aemeasurable hΘc.aestronglyMeasurable, dist_eq_norm, ← integral_sub j1 j2]
  have iR : Integrable (fun p : E × E => C * (la * (3 / 2 * (1 + ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2)) +
      1 / (2 * la) * ‖p.1 - p.2‖ ^ 2)) π :=
    (((((integrable_const 1).add i1).add i2).const_mul (3 / 2) |>.const_mul la).add
      (i3.const_mul (1 / (2 * la)))).const_mul C
  refine (norm_integral_le_of_norm_le iR (Eventually.of_forall fun p => ?_)).trans ?_
  · refine (hΘ p.1 p.2).trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hC
    set a := ‖p.1‖
    set b := ‖p.2‖
    set c := ‖p.1 - p.2‖
    have k1 : (1 + a + b) * c ≤ la / 2 * (1 + a + b) ^ 2 + 1 / (2 * la) * c ^ 2 := by
      have h := sq_nonneg (la * (1 + a + b) - c)
      have e : la / 2 * (1 + a + b) ^ 2 + 1 / (2 * la) * c ^ 2 - (1 + a + b) * c =
        1 / (2 * la) * (la * (1 + a + b) - c) ^ 2 := by field_simp; ring
      have : 0 ≤ 1 / (2 * la) * (la * (1 + a + b) - c) ^ 2 := by positivity
      linarith
    have k2 : (1 + a + b) ^ 2 ≤ 3 * (1 + a ^ 2 + b ^ 2) := by
      nlinarith [sq_nonneg (1 - a), sq_nonneg (1 - b), sq_nonneg (a - b)]
    have k3 := mul_le_mul_of_nonneg_left k2 (by positivity : 0 ≤ la / 2)
    linarith
  · have e : ∫ p : E × E, C * (la * (3 / 2 * (1 + ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2)) + 1 / (2 * la) * ‖p.1 - p.2‖ ^ 2) ∂π =
        C * (la * (3 / 2 * (1 + (∫ p : E × E, ‖p.1‖ ^ 2 ∂π) + ∫ p : E × E, ‖p.2‖ ^ 2 ∂π)) +
          1 / (2 * la) * ∫ p : E × E, ‖p.1 - p.2‖ ^ 2 ∂π) := by
      have i12 : Integrable (fun p : E × E => 1 + ‖p.1‖ ^ 2) π := (integrable_const 1).add i1
      have i123 : Integrable (fun p : E × E => 1 + ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) π := i12.add i2
      rw [integral_const_mul, integral_add ((i123.const_mul (3 / 2)).const_mul la) (i3.const_mul _),
        integral_const_mul, integral_const_mul, integral_const_mul, integral_add i12 i2,
        integral_add (integrable_const 1) i1]
      simp
    rw [e]
    have k1 : la * (3 / 2 * (1 + (∫ p : E × E, ‖p.1‖ ^ 2 ∂π) + ∫ p : E × E, ‖p.2‖ ^ 2 ∂π)) ≤ la * B :=
      mul_le_mul_of_nonneg_left (by simp only [B]; linarith) hla.le
    have k2 : 1 / (2 * la) * ∫ p : E × E, ‖p.1 - p.2‖ ^ 2 ∂π ≤ 1 / (2 * la) * (2 * d) :=
      mul_le_mul_of_nonneg_left b3 (by positivity)
    have e1 : la * B = τ / (2 * (C + 1)) := by simp only [la]; field_simp
    have e2 : 1 / (2 * la) * (2 * d) = τ / (2 * (C + 1)) := by simp only [d]; field_simp
    rw [e1] at k1
    rw [e2] at k2
    refine (mul_le_mul_of_nonneg_left (add_le_add k1 k2) hC).trans ?_
    have e3 : C * (τ / (2 * (C + 1)) + τ / (2 * (C + 1))) = τ * (C / (C + 1)) := by field_simp; ring
    rw [e3]
    exact mul_le_of_le_one_right hτ.le ((div_le_one (by positivity)).2 (by linarith))

end W

/-! ### Averages and empirical laws -/

lemma avg_mono {τ : Type*} [Fintype τ] {f g : τ → ℝ} (h : ∀ j, f j ≤ g j) : avg f ≤ avg g :=
  mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => h j) (inv_nonneg.2 (Nat.cast_nonneg _))

lemma avg_nonneg {τ : Type*} [Fintype τ] {f : τ → ℝ} (h : ∀ j, 0 ≤ f j) : 0 ≤ avg f :=
  mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) (Finset.sum_nonneg fun j _ => h j)

lemma avg_add {τ : Type*} [Fintype τ] (f g : τ → ℝ) : avg (fun j => f j + g j) = avg f + avg g := by
  simp only [avg, Finset.sum_add_distrib, smul_add]

/-- `avg ‖x‖² ≤ 2 avg ‖y‖² + 2 avg ‖x − y‖²`. -/
lemma avg_sq_tri {τ V : Type*} [Fintype τ] [NormedAddCommGroup V] (x y : τ → V) :
    avg (fun j => ‖x j‖ ^ 2) ≤ 2 * avg (fun j => ‖y j‖ ^ 2) + 2 * avg (fun j => ‖x j - y j‖ ^ 2) := by
  have h : avg (fun j => ‖x j‖ ^ 2) ≤ avg fun j => (‖y j‖ ^ 2 + ‖y j‖ ^ 2) + (‖x j - y j‖ ^ 2 + ‖x j - y j‖ ^ 2) :=
    avg_mono fun j => by
      have h1 : ‖x j‖ ≤ ‖x j - y j‖ + ‖y j‖ := norm_le_norm_sub_add _ _
      have h2 := pow_le_pow_left₀ (norm_nonneg (x j)) h1 2
      nlinarith [sq_nonneg (‖x j - y j‖ - ‖y j‖)]
  rw [avg_add, avg_add, avg_add] at h
  linarith

lemma ofReal_avg {τ V : Type*} [Fintype τ] [Nonempty τ] [NormedAddCommGroup V] (x : τ → V) :
    ENNReal.ofReal (avg fun j => ‖x j‖ ^ 2) = (Fintype.card τ : ℝ≥0∞)⁻¹ * ∑ j, ‖x j‖ₑ ^ 2 := by
  have hk : (0:ℝ) < Fintype.card τ := by exact_mod_cast Fintype.card_pos
  rw [avg, smul_eq_mul, ENNReal.ofReal_mul (inv_nonneg.2 hk.le), ENNReal.ofReal_inv_of_pos hk,
    ENNReal.ofReal_natCast, ENNReal.ofReal_sum_of_nonneg fun j _ => by positivity]
  congr 1
  exact Finset.sum_congr rfl fun j _ => by rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

lemma lint_empM {τ V : Type*} [Fintype τ] [Nonempty τ] [NormedAddCommGroup V] [MeasurableSpace V] [BorelSpace V]
    (x : τ → V) : ∫⁻ y, ‖y‖ₑ ^ 2 ∂(empM x) = ENNReal.ofReal (avg fun j => ‖x j‖ ^ 2) := by
  rw [ofReal_avg, empM, lintegral_smul_measure, lintegral_finsetSum_measure, smul_eq_mul]
  congr 1
  exact Finset.sum_congr rfl fun j _ => lintegral_dirac' _ (measurable_eNorm.pow_const 2)

lemma map_empM {τ V W : Type*} [Fintype τ] [MeasurableSpace V] [MeasurableSpace W] {f : V → W} (hf : Measurable f)
    (x : τ → V) : (empM x).map f = empM fun j => f (x j) := by
  rw [empM, empM, Measure.map_smul, Measure.map_finset_sum hf.aemeasurable]
  · simp only [Measure.map_dirac' hf]
  · exact hf.aemeasurable

end FrozenCGMT.BENRow
