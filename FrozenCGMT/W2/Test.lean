/-
**From `W₂` convergence to test functions of quadratic growth** (the last clause of `thm:longtime`(iii)).

* `lip_W2`: `|∫g dν − ∫g dμ| ≤ K W₂(ν, μ)` for bounded `K`-Lipschitz `g` (any coupling, `L¹ ≤ L²`).
* `W2sq_dirac`: `W₂²(μ, δ₀) = ∫‖x‖² dμ`; hence second moments are `W₂`-continuous.
* `convP_of_W2`: if `W₂(ν_n, μ) → 0` in probability, `μ` and every `ν_n(ω)` have finite second moments, then
  `∫ζ dν_n → ∫ζ dμ` in probability for every continuous `ζ` with `|ζ| ≤ C(1 + ‖x‖²)`.
* `tendsto_integral_of_W2`: the deterministic version.
-/
import FrozenCGMT.W2.Complete
import FrozenCGMT.W2.ConvP

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace FrozenCGMT.W2

variable {E : Type*} [NormedAddCommGroup E] [ProperSpace E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E] [StandardBorelSpace E]

lemma cost1_le (π : Measure (E × E)) [IsProbabilityMeasure π] :
    ∫⁻ p, ‖p.1 - p.2‖ₑ ∂π ≤ cost π ^ (1 / 2 : ℝ) := by
  have hm : AEStronglyMeasurable (fun p : E × E => p.1 - p.2) π :=
    (continuous_fst.sub continuous_snd).aestronglyMeasurable
  have h := eLpNorm_le_eLpNorm_of_exponent_le (f := fun p : E × E => p.1 - p.2) (μ := π)
    (p := 1) (q := 2) (by norm_num)
  rw [eLpNorm_one_eq_lintegral_eNorm hm,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hm] at h
  simpa [cost, ENNReal.rpow_two] using h

/-- **Lipschitz test functions are controlled by `W₂`.** -/
theorem lip_W2 (μ ν : Measure E) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {K : ℝ≥0} (hK : K ≠ 0)
    {g : E → ℝ} (hg : LipschitzWith K g) {M : ℝ} (hM : ∀ x, |g x| ≤ M) :
    ENNReal.ofReal |∫ x, g x ∂ν - ∫ x, g x ∂μ| ≤ K * W2 ν μ := by
  unfold W2 W2sq
  have hr : (0:ℝ) < 1 / 2 := by norm_num
  simp_rw [ENNReal.iInf_rpow_of_pos hr]
  rw [ENNReal.mul_iInf_of_ne (by exact_mod_cast hK) ENNReal.coe_ne_top]
  refine le_iInf fun π => ?_
  rw [ENNReal.mul_iInf_of_ne (by exact_mod_cast hK) ENNReal.coe_ne_top]
  refine le_iInf fun h => ?_
  have : IsProbabilityMeasure π := isProb_of_coupling h
  have hgc := hg.continuous
  have i1 : Integrable (fun p : E × E => g p.1) π :=
    integrable_bdd (hgc.comp continuous_fst).aestronglyMeasurable fun p => hM _
  have i2 : Integrable (fun p : E × E => g p.2) π :=
    integrable_bdd (hgc.comp continuous_snd).aestronglyMeasurable fun p => hM _
  have e1 : ∫ x, g x ∂ν = ∫ p, g p.1 ∂π := by
    rw [← h.fst, integral_map measurable_fst.aemeasurable hgc.aestronglyMeasurable]
  have e2 : ∫ x, g x ∂μ = ∫ p, g p.2 ∂π := by
    rw [← h.snd, integral_map measurable_snd.aemeasurable hgc.aestronglyMeasurable]
  rw [e1, e2, ← integral_sub i1 i2, ← Real.enorm_eq_ofReal_abs]
  refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
  calc ∫⁻ p, ‖g p.1 - g p.2‖ₑ ∂π ≤ ∫⁻ p, K * ‖p.1 - p.2‖ₑ ∂π := by
        refine lintegral_mono fun p => ?_
        rw [← edist_eq_enorm_sub, ← edist_eq_enorm_sub]
        exact hg.edist_le_mul _ _
    _ = K * ∫⁻ p, ‖p.1 - p.2‖ₑ ∂π := lintegral_const_mul' _ _ ENNReal.coe_ne_top
    _ ≤ K * cost π ^ (1 / 2 : ℝ) := by gcongr; exact cost1_le π

lemma W2sq_dirac (μ : Measure E) [IsProbabilityMeasure μ] :
    W2sq μ (Measure.dirac 0) = ∫⁻ x, ‖x‖ₑ ^ 2 ∂μ := by
  refine le_antisymm ?_ (moment_le_W2sq _)
  refine (W2sq_le (π := μ.prod (Measure.dirac 0)) ⟨by simp, by simp⟩).trans (le_of_eq ?_)
  rw [lintegral_prod _ measurable_costFn.aemeasurable]
  refine lintegral_congr fun x => ?_
  rw [lintegral_dirac' _ (by fun_prop), sub_zero]

/-- The second moment as a real integral. -/
lemma integral_sq_eq (ρ : Measure E) (hρ : ∫⁻ x, ‖x‖ₑ ^ 2 ∂ρ ≠ ⊤) :
    ∫ x, ‖x‖ ^ 2 ∂ρ = (∫⁻ x, ‖x‖ₑ ^ 2 ∂ρ).toReal := by
  rw [integral_eq_lintegral_of_nonneg_ae (f := fun x : E => ‖x‖ ^ 2) (ae_of_all _ fun x => by positivity)
    (((continuous_norm.pow 2).aestronglyMeasurable (μ := ρ)) : AEStronglyMeasurable (fun x : E => ‖x‖ ^ 2) ρ)]
  congr 1
  refine lintegral_congr fun x => ?_
  rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

lemma integrable_sq (ρ : Measure E) (hρ : ∫⁻ x, ‖x‖ₑ ^ 2 ∂ρ ≠ ⊤) : Integrable (fun x => ‖x‖ ^ 2) ρ := by
  refine ⟨(continuous_norm.pow 2).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm]
  refine lt_of_le_of_lt (le_of_eq (lintegral_congr fun x => ?_)) hρ.lt_top
  rw [Real.eNorm_eq_ofReal (by positivity), ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

/-- **Second moments are `W₂`-continuous**: if `W₂(ν, μ) ≤ δ ≤ 1`, the second moments differ by at most
`δ(2√m_μ + 1)`. -/
lemma moment_close (μ ν : Measure E) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : ∫⁻ x, ‖x‖ₑ ^ 2 ∂μ ≠ ⊤) (hν : ∫⁻ x, ‖x‖ₑ ^ 2 ∂ν ≠ ⊤) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hW : W2 ν μ ≤ ENNReal.ofReal δ) :
    |∫ x, ‖x‖ ^ 2 ∂ν - ∫ x, ‖x‖ ^ 2 ∂μ| ≤ δ * (2 * √(∫ x, ‖x‖ ^ 2 ∂μ) + 1) := by
  set mμ := ∫⁻ x, ‖x‖ₑ ^ 2 ∂μ
  set mν := ∫⁻ x, ‖x‖ₑ ^ 2 ∂ν
  have dμ : W2 μ (Measure.dirac 0) = mμ ^ (1 / 2 : ℝ) := by rw [W2, W2sq_dirac]
  have dν : W2 ν (Measure.dirac 0) = mν ^ (1 / 2 : ℝ) := by rw [W2, W2sq_dirac]
  have t1 : mν ^ (1 / 2 : ℝ) ≤ ENNReal.ofReal δ + mμ ^ (1 / 2 : ℝ) := by
    rw [← dν, ← dμ]; exact (W2_triangle _ μ _).trans (by gcongr)
  have t2 : mμ ^ (1 / 2 : ℝ) ≤ ENNReal.ofReal δ + mν ^ (1 / 2 : ℝ) := by
    rw [← dν, ← dμ]; exact (W2_triangle _ ν _).trans (by rw [W2_comm]; gcongr)
  have fμ : mμ ^ (1 / 2 : ℝ) ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by norm_num) hμ
  have fν : mν ^ (1 / 2 : ℝ) ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by norm_num) hν
  set a := (mν ^ (1 / 2 : ℝ)).toReal
  set b := (mμ ^ (1 / 2 : ℝ)).toReal
  have ha : 0 ≤ a := ENNReal.toReal_nonneg
  have hb : 0 ≤ b := ENNReal.toReal_nonneg
  have r1 : a ≤ δ + b := by
    have := (ENNReal.toReal_le_toReal fν (by simp [hμ])).2 t1
    rwa [ENNReal.toReal_add ENNReal.ofReal_ne_top fμ, ENNReal.toReal_ofReal hδ0] at this
  have r2 : b ≤ δ + a := by
    have := (ENNReal.toReal_le_toReal fμ (by simp [hν])).2 t2
    rwa [ENNReal.toReal_add ENNReal.ofReal_ne_top fν, ENNReal.toReal_ofReal hδ0] at this
  have sq : ∀ m : ℝ≥0∞, m ≠ ⊤ → ((m ^ (1 / 2 : ℝ)).toReal) ^ 2 = m.toReal := fun m hm => by
    rw [← ENNReal.toReal_pow, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num
  have eν : ∫ x, ‖x‖ ^ 2 ∂ν = a ^ 2 := by rw [integral_sq_eq ν hν, sq _ hν]
  have eμ : ∫ x, ‖x‖ ^ 2 ∂μ = b ^ 2 := by rw [integral_sq_eq μ hμ, sq _ hμ]
  rw [eν, eμ, Real.sqrt_sq hb, abs_le]
  constructor <;> nlinarith

section Prob

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
  {ν : ∀ n, Ω n → Measure E} {μ : Measure E}

lemma squeeze_sets {A B : ∀ n, Set (Ω n)} (h : ∀ n, A n ⊆ B n)
    (hB : Tendsto (fun n => P n (B n)) atTop (𝓝 0)) : Tendsto (fun n => P n (A n)) atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hB (fun _ => bot_le)
    fun n => measure_mono (h n)

/-- **`W₂` convergence in probability gives convergence of quadratic-growth test functions.** -/
theorem convP_of_W2 [IsProbabilityMeasure μ] (hν : ∀ n ω, IsProbabilityMeasure (ν n ω))
    (hμm : ∫⁻ x, ‖x‖ₑ ^ 2 ∂μ ≠ ⊤) (hνm : ∀ n ω, ∫⁻ x, ‖x‖ₑ ^ 2 ∂(ν n ω) ≠ ⊤)
    (hW : ∀ δ : ℝ, 0 < δ → Tendsto (fun n => P n {ω | ENNReal.ofReal δ < W2 (ν n ω) μ}) atTop (𝓝 0))
    {f : E → ℝ} (hfc : Continuous f) {C : ℝ} (hC : 0 ≤ C) (hfw : ∀ x, |f x| ≤ C * (1 + ‖x‖ ^ 2)) :
    ConvP P ν μ f := by
  -- bounded Lipschitz test functions
  have hLip : ∀ (K : ℝ≥0) (g : E → ℝ) (M : ℝ), LipschitzWith K g → (∀ x, |g x| ≤ M) → ConvP P ν μ g := by
    intro K g M hg hM t ht
    set δ := t / (2 * ((K : ℝ) + 1))
    have hK1 : (0:ℝ) < (K : ℝ) + 1 := by positivity
    have hδ : 0 < δ := by positivity
    refine squeeze_sets (fun n ω hω => ?_) (hW δ hδ)
    simp only [Set.mem_ofPred_eq] at hω ⊢
    by_contra hle
    rw [not_lt] at hle
    have := hν n ω
    have h1 := lip_W2 μ (ν n ω) (K := K + 1) (by positivity) (hg.weaken (by simp)) hM
    have h2 : ((K + 1 : ℝ≥0) : ℝ≥0∞) * W2 (ν n ω) μ ≤ ENNReal.ofReal (t / 2) := by
      calc ((K + 1 : ℝ≥0) : ℝ≥0∞) * W2 (ν n ω) μ ≤ ((K + 1 : ℝ≥0) : ℝ≥0∞) * ENNReal.ofReal δ := by gcongr
        _ = ENNReal.ofReal (((K : ℝ) + 1) * δ) := by
            rw [ENNReal.ofReal_mul hK1.le]; congr 1
            rw [← ENNReal.ofReal_coe_nnreal]; simp
        _ = ENNReal.ofReal (t / 2) := by congr 1; simp only [δ]; field_simp
    have h3 := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 (h1.trans h2)
    linarith
  have hbc : ∀ (g : E → ℝ) (M : ℝ), Continuous g → (∀ x, |g x| ≤ M) → ConvP P ν μ g :=
    fun g M hg hM => convP_aecont hν hLip hg.measurable hM (ae_of_all _ fun x => hg.continuousAt)
  -- the weight `w = 1 + ‖x‖²`
  set w : E → ℝ := fun x => 1 + ‖x‖ ^ 2
  have hwc : Continuous w := continuous_const.add (continuous_norm.pow 2)
  have hwint : ∀ ρ : Measure E, IsProbabilityMeasure ρ → ∫⁻ x, ‖x‖ₑ ^ 2 ∂ρ ≠ ⊤ → Integrable w ρ :=
    fun ρ _ hρ => (integrable_const 1).add (integrable_sq ρ hρ)
  have hwe : ∀ ρ : Measure E, IsProbabilityMeasure ρ → ∫⁻ x, ‖x‖ₑ ^ 2 ∂ρ ≠ ⊤ →
      ∫ x, w x ∂ρ = 1 + ∫ x, ‖x‖ ^ 2 ∂ρ := fun ρ _ hρ => by
    simp only [w]
    rw [integral_add (integrable_const 1) (integrable_sq ρ hρ)]
    simp
  have hw : ConvP P ν μ w := by
    intro t ht
    set s := 2 * √(∫ x, ‖x‖ ^ 2 ∂μ) + 1
    have hs : 0 < s := by positivity
    set δ := min 1 (t / (2 * s))
    have hδ : 0 < δ := lt_min one_pos (by positivity)
    refine squeeze_sets (fun n ω hω => ?_) (hW δ hδ)
    simp only [Set.mem_ofPred_eq] at hω ⊢
    by_contra hle
    rw [not_lt] at hle
    have := hν n ω
    have h1 := moment_close μ (ν n ω) hμm (hνm n ω) hδ.le (min_le_left _ _) hle
    rw [hwe _ (hν n ω) (hνm n ω), hwe _ inferInstance hμm, add_sub_add_left_eq_sub] at hω
    have h2 : δ * s ≤ t / 2 := by
      calc δ * s ≤ t / (2 * s) * s := by gcongr; exact min_le_right _ _
        _ = t / 2 := by field_simp
    linarith
  exact convP_quad hν hbc hwc (fun x => by positivity) (hwint μ inferInstance hμm)
    (fun n ω => hwint _ (hν n ω) (hνm n ω)) hw hfc hC hfw

end Prob

/-- **Deterministic version**: `W₂(ν_n, μ) → 0` gives `∫ζ dν_n → ∫ζ dμ` for continuous `ζ` of quadratic growth. -/
theorem tendsto_integral_of_W2 {ν : ℕ → Measure E} {μ : Measure E} [IsProbabilityMeasure μ]
    (hν : ∀ n, IsProbabilityMeasure (ν n)) (hμm : ∫⁻ x, ‖x‖ₑ ^ 2 ∂μ ≠ ⊤)
    (hνm : ∀ n, ∫⁻ x, ‖x‖ₑ ^ 2 ∂(ν n) ≠ ⊤) (hW : Tendsto (fun n => W2 (ν n) μ) atTop (𝓝 0))
    {f : E → ℝ} (hfc : Continuous f) {C : ℝ} (hC : 0 ≤ C) (hfw : ∀ x, |f x| ≤ C * (1 + ‖x‖ ^ 2)) :
    Tendsto (fun n => ∫ x, f x ∂(ν n)) atTop (𝓝 (∫ x, f x ∂μ)) := by
  have hc := convP_of_W2 (Ω := fun _ => Unit) (P := fun _ => Measure.dirac ()) (ν := fun n _ => ν n)
    (μ := μ) (fun n _ => hν n) hμm (fun n _ => hνm n) (fun δ hδ => by
      have hev : ∀ᶠ n in atTop, W2 (ν n) μ < ENNReal.ofReal δ :=
        hW.eventually (gt_mem_nhds (by simpa using hδ))
      refine tendsto_nhds_of_eventually_eq ?_
      filter_upwards [hev] with n hn
      have : {ω : Unit | ENNReal.ofReal δ < W2 (ν n) μ} = ∅ := by
        ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]; exact hn.le
      rw [this, measure_empty]) hfc hC hfw
  rw [Metric.tendsto_atTop]
  intro t ht
  have h := hc (t / 2) (by linarith)
  have hev : ∀ᶠ n in atTop, (Measure.dirac () : Measure Unit)
      {ω | t / 2 ≤ |∫ x, f x ∂(ν n) - ∫ x, f x ∂μ|} < 1 := h.eventually (gt_mem_nhds one_pos)
  obtain ⟨N, hN⟩ := hev.exists_forall_of_atTop
  refine ⟨N, fun n hn => ?_⟩
  have := hN n hn
  by_contra hcon
  rw [Real.dist_eq, not_lt] at hcon
  have hmem : () ∈ {ω : Unit | t / 2 ≤ |∫ x, f x ∂(ν n) - ∫ x, f x ∂μ|} := by
    simp only [Set.mem_ofPred_eq]; linarith
  rw [Measure.dirac_apply' _ MeasurableSet.of_discrete, Set.indicator_of_mem hmem] at this
  simp at this

lemma tendsto_meas_of_real {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (P n)] {A : ∀ n, Set (Ω n)}
    (h : Tendsto (fun n => (P n).real (A n)) atTop (𝓝 0)) : Tendsto (fun n => P n (A n)) atTop (𝓝 0) := by
  rw [← ENNReal.ofReal_zero]
  have := ENNReal.tendsto_ofReal h
  refine this.congr fun n => ?_
  rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]

/-- **`thm:longtime`(iii), the test-function clause.** Under the hypotheses of `longtime_W2_full`, with the random
laws of finite second moment: for every continuous `ζ` with `|ζ| ≤ C(1 + ‖x‖²)` there is the limit law `L_∞` with
(a) `∫ζ dL̂_∞ → ∫ζ dL_∞` in probability (`lim_n` of the `T = ∞` averages), (b) `∫ζ dL̂_T → ∫ζ dL_T` in probability
for each `T`, and (c) `∫ζ dL_T → ∫ζ dL_∞` as `T → ∞`; so `lim_T lim_n = E_{L_∞} ζ`. -/
theorem longtime_zeta {Ω : ℕ → Type*} [∀ p, MeasurableSpace (Ω p)] (P : ∀ p, Measure (Ω p))
    [∀ p, IsProbabilityMeasure (P p)] (Lh : ℕ → ∀ p, Ω p → Measure E) (Lhi : ∀ p, Ω p → Measure E)
    (hLh : ∀ T p ω, IsProbabilityMeasure (Lh T p ω)) (hLhi : ∀ p ω, IsProbabilityMeasure (Lhi p ω))
    (hLhm : ∀ T p ω, ∫⁻ x, ‖x‖ₑ ^ 2 ∂(Lh T p ω) ≠ ⊤) (hLhim : ∀ p ω, ∫⁻ x, ‖x‖ₑ ^ 2 ∂(Lhi p ω) ≠ ⊤)
    (L : ℕ → Measure E) [hL : ∀ T, IsProbabilityMeasure (L T)] (c : ℕ → ℝ≥0∞)
    (hcA : Antitone c) (hc0 : c 0 ≠ ⊤) (hc : Tendsto c atTop (𝓝 0))
    (hm : ∫⁻ x, ‖x‖ₑ ^ 2 ∂(L 0) ≠ ⊤)
    (h1 : ∀ T, Tendsto (fun p => (P p).real {ω | ¬ W2 (Lh T p ω) (Lhi p ω) ≤ c T}) atTop (𝓝 0))
    (h2 : ∀ T, ∀ ε : ℝ≥0∞, 0 < ε →
      Tendsto (fun p => (P p).real {ω | ε < W2 (Lh T p ω) (L T)}) atTop (𝓝 0)) :
    ∃ Linf : ProbabilityMeasure E, (∀ T, W2 (L T) Linf ≤ c T) ∧
      ∀ (ζ : E → ℝ), Continuous ζ → ∀ C : ℝ, 0 ≤ C → (∀ x, |ζ x| ≤ C * (1 + ‖x‖ ^ 2)) →
        ConvP P Lhi (Linf : Measure E) ζ ∧ (∀ T, ConvP P (Lh T) (L T) ζ) ∧
        Tendsto (fun T => ∫ x, ζ x ∂(L T)) atTop (𝓝 (∫ x, ζ x ∂(Linf : Measure E))) := by
  obtain ⟨Linf, hbd, hconv⟩ := longtime_W2_full P Lh Lhi hLh hLhi L c hcA hc0 hc hm h1 h2
  -- finite second moments of the DMFT laws and of `L_∞`
  have mom : ∀ ρ : Measure E, IsProbabilityMeasure ρ → W2 ρ (L 0) ≠ ⊤ → ∫⁻ x, ‖x‖ₑ ^ 2 ∂ρ ≠ ⊤ := by
    intro ρ _ hρ
    have h0 : W2 (L 0) (Measure.dirac 0) ≠ ⊤ := by
      rw [W2, W2sq_dirac]; exact ENNReal.rpow_ne_top_of_nonneg (by norm_num) hm
    have h3 : W2 ρ (Measure.dirac 0) ≠ ⊤ :=
      ne_top_of_le_ne_top (by simp [hρ, h0]) (W2_triangle ρ (L 0) _)
    rw [W2, W2sq_dirac] at h3
    intro htop; rw [htop, ENNReal.top_rpow_of_pos (by norm_num)] at h3; exact h3 rfl
  have hcn : ∀ T, c T ≠ ⊤ := fun T => ne_top_of_le_ne_top hc0 (hcA (Nat.zero_le T))
  have hLm : ∀ T, ∫⁻ x, ‖x‖ₑ ^ 2 ∂(L T) ≠ ⊤ := fun T => by
    refine mom _ (hL T) ?_
    have hle : W2 (L T) (L 0) ≤ c T + c 0 := by
      refine (W2_triangle (L T) (Linf : Measure E) (L 0)).trans ?_
      rw [W2_comm (Linf : Measure E)]
      exact add_le_add (hbd T) (hbd 0)
    exact ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hcn T, hcn 0⟩) hle
  have hLinfm : ∫⁻ x, ‖x‖ₑ ^ 2 ∂(Linf : Measure E) ≠ ⊤ := mom _ inferInstance (by
    rw [W2_comm]; exact ne_top_of_le_ne_top (hcn 0) (hbd 0))
  refine ⟨Linf, hbd, fun ζ hζ C hC hζw => ⟨?_, fun T => ?_, ?_⟩⟩
  · exact convP_of_W2 hLhi hLinfm hLhim (fun δ hδ =>
      tendsto_meas_of_real (hconv _ (by simpa using hδ))) hζ hC hζw
  · exact convP_of_W2 (hLh T) (hLm T) (hLhm T) (fun δ hδ =>
      tendsto_meas_of_real (h2 T _ (by simpa using hδ))) hζ hC hζw
  · exact tendsto_integral_of_W2 hL hLinfm hLm
      (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hc (fun _ => bot_le) hbd) hζ hC hζw

end FrozenCGMT.W2
