/-
**(H3) of `lem:gedge`: the counter-monotone sums.** With `S(t) = P(G² > t)` and `F_ν^{-1}(u) = inf{y : u ≤ F_ν(y)}`,
the limit is
`M(θ) = E[G² / (Λ + θ)]`, `Λ = F_ν^{-1}(S(G²))` (`Mcoup`).
`Λ` is a nonincreasing function of `|G|` (largest `|G|` with smallest `Λ`) and has law `ν` (`map_coupling`): this is the
counter-monotone coupling of `lem:gedge`. We prove `P(M_p^cm(θ) > M(θ) + δ) → 0` (`H3_holds`) and assemble `lem:gedge`
without further hypotheses (`gedge_full`).

Proof of (H3): the rank of `g_j²` in decreasing order is at least `p S_p(g_j²)` (`rank_ge`), so on the event
`S_p ≥ S − η` (a Glivenko–Cantelli-type event on a finite grid, `grid_event`) `M_p^cm(θ) ≤ p⁻¹ Σ_j Y_η(g_j)` with
`Y_η(x) = x² h_η(x²)` (`Mcm_le_hEta`), an i.i.d. average (`lln_sub`), and `E Y_η → M(θ)` as `η → 0` by dominated
convergence and left-continuity of `F_ν^{-1}` (`tendsto_EY`).
-/
import FrozenCGMT.Gaussian.GedgeLimit

open MeasureTheory ProbabilityTheory Real Finset Matrix Filter Topology Metric

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace FrozenCGMT.Gauss

local notation "γ₁" => gaussianReal 0 1

/-! ### The quantile function -/

section Quantile

variable (ν : Measure ℝ) [IsProbabilityMeasure ν]

/-- `F_ν^{-1}(u) = inf {y : u ≤ F_ν(y)}`. -/
noncomputable def Finv (u : ℝ) : ℝ := sInf {y | u ≤ cdf ν y}

lemma qν_eq_Finv {p : ℕ} (i : Fin p) : qν ν p i = Finv ν (((i : ℝ) + 1 / 2) / p) := rfl

lemma Finv_bdd {u : ℝ} (hu : 0 < u) : BddBelow {y | u ≤ cdf ν y} := by
  obtain ⟨y0, hy0⟩ := Filter.eventually_atBot.1
    ((tendsto_cdf_atBot (μ := ν)).eventually (Iio_mem_nhds hu))
  refine ⟨y0, fun y hy => ?_⟩
  by_contra h
  push_neg at h
  exact absurd (show u ≤ cdf ν y from hy) (not_le.2 (hy0 y h.le))

lemma Finv_mem {Λ u : ℝ} (hΛ : cdf ν Λ = 1) (hu : u ≤ 1) : Λ ∈ {y | u ≤ cdf ν y} := by
  show u ≤ cdf ν Λ; rw [hΛ]; exact hu

lemma Finv_le {u y : ℝ} (hu : 0 < u) (hy : u ≤ cdf ν y) : Finv ν u ≤ y := csInf_le (Finv_bdd ν hu) hy

lemma Finv_le_top {Λ u : ℝ} (hΛ : cdf ν Λ = 1) (hu : 0 < u) (hu1 : u ≤ 1) : Finv ν u ≤ Λ :=
  Finv_le ν hu (by rw [hΛ]; exact hu1)

lemma le_Finv {m Λ u : ℝ} (hm : ν (Set.Iio m) = 0) (hΛ : cdf ν Λ = 1) (hu : 0 < u) (hu1 : u ≤ 1) :
    m ≤ Finv ν u := by
  refine le_csInf ⟨Λ, Finv_mem ν hΛ hu1⟩ fun y hy => ?_
  by_contra h
  push_neg at h
  have h0 : cdf ν y = 0 := by
    rw [cdf_eq_real, measureReal_def]
    have : ν (Set.Iic y) = 0 := measure_mono_null (Set.Iic_subset_Iio.2 h) hm
    simp [this]
  have : u ≤ cdf ν y := hy
  linarith

lemma Finv_mono {Λ u v : ℝ} (hΛ : cdf ν Λ = 1) (hu : 0 < u) (huv : u ≤ v) (hv : v ≤ 1) :
    Finv ν u ≤ Finv ν v :=
  csInf_le_csInf (Finv_bdd ν hu) ⟨Λ, Finv_mem ν hΛ hv⟩ fun y (hy : v ≤ cdf ν y) => show u ≤ cdf ν y from huv.trans hy

lemma m_le_Λ {m Λ : ℝ} (hm : ν (Set.Iio m) = 0) (hΛ : cdf ν Λ = 1) : m ≤ Λ := by
  by_contra h
  push_neg at h
  have : cdf ν Λ = 0 := by
    rw [cdf_eq_real, measureReal_def]
    have : ν (Set.Iic Λ) = 0 := measure_mono_null (Set.Iic_subset_Iio.2 h) hm
    simp [this]
  rw [hΛ] at this; exact one_ne_zero this

/-- **Left-continuity of the quantile function.** -/
lemma Finv_left {Λ s ε : ℝ} (hΛ : cdf ν Λ = 1) (hs : 0 < s) (hs1 : s ≤ 1) (hε : 0 < ε) :
    ∃ η0 > 0, ∀ η, 0 < η → η < η0 → Finv ν s - ε < Finv ν (s - η) := by
  set y' := Finv ν s - ε / 2
  have hF : cdf ν y' < s := by
    by_contra h
    push_neg at h
    have := Finv_le ν hs h
    simp only [y'] at this
    linarith
  refine ⟨s - cdf ν y', by linarith, fun η hη hη0 => ?_⟩
  have : y' ≤ Finv ν (s - η) := le_csInf ⟨Λ, Finv_mem ν hΛ (by linarith)⟩ fun y (hy : s - η ≤ cdf ν y) => by
    by_contra h
    push_neg at h
    have := monotone_cdf ν h.le
    linarith
  simp only [y'] at this
  linarith

end Quantile

/-! ### The Gaussian survival function `S(t) = P(G² > t)` -/

section Survival

/-- `S(t) = P(G² > t)`. -/
noncomputable def Sg (t : ℝ) : ℝ := (gaussianReal 0 1).real {x | t < x ^ 2}

lemma measurableSet_sq_gt (t : ℝ) : MeasurableSet {x : ℝ | t < x ^ 2} :=
  measurableSet_lt measurable_const (by fun_prop)

lemma Sg_le_one (t : ℝ) : Sg t ≤ 1 := by
  unfold Sg; rw [measureReal_def]; exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)

lemma Sg_nonneg (t : ℝ) : 0 ≤ Sg t := by unfold Sg; exact measureReal_nonneg

lemma Sg_anti : Antitone Sg := fun t t' h =>
  measureReal_mono (show {x : ℝ | t' < x ^ 2} ⊆ {x | t < x ^ 2} from fun x hx => lt_of_le_of_lt h hx)

lemma Sg_pos (t : ℝ) : 0 < Sg t := by
  set a := √|t| + 1
  have hsub : Set.Ioi a ⊆ {x : ℝ | t < x ^ 2} := fun x (hx : a < x) => by
    show t < x ^ 2
    have h1 : 0 ≤ √|t| := Real.sqrt_nonneg _
    have h2 : (√|t|) ^ 2 = |t| := Real.sq_sqrt (abs_nonneg t)
    nlinarith [le_abs_self t]
  have hpos : 0 < γ₁ (Set.Ioi a) := by
    rw [gaussianReal_apply 0 one_ne_zero, setLIntegral_pos_iff (measurable_gaussianPDF 0 1)]
    have : Function.support (gaussianPDF 0 1) = Set.univ := by
      ext x
      simp only [Function.mem_support, Set.mem_univ, iff_true, gaussianPDF, ne_eq, ENNReal.ofReal_eq_zero, not_le]
      exact gaussianPDFReal_pos 0 1 x one_ne_zero
    rw [this, Set.univ_inter, Real.volume_Ioi]
    exact ENNReal.zero_lt_top
  unfold Sg
  exact ENNReal.toReal_pos (measure_mono hsub |>.trans_lt' hpos).ne' (measure_ne_top _ _)

lemma integral_sq_gauss : ∫ x, x ^ 2 ∂γ₁ = 1 := by
  have hv := variance_eq_sub (memLp_id_gaussianReal (μ := 0) (v := 1) 2)
  have h0 : ∫ t, id t ∂γ₁ = 0 := integral_id_gaussianReal
  rw [variance_id_gaussianReal, h0] at hv
  have h2 : ∫ t, (id ^ 2 : ℝ → ℝ) t ∂γ₁ = ∫ t, t ^ 2 ∂γ₁ := rfl
  rw [← h2]
  simp only [NNReal.coe_one] at hv
  linarith

lemma integrable_sq_gauss : Integrable (fun x : ℝ => x ^ 2) γ₁ :=
  (memLp_two_iff_integrable_sq (memLp_id_gaussianReal (μ := 0) (v := 1) 2).aestronglyMeasurable).1
    (memLp_id_gaussianReal 2)

lemma memLp_sq_gauss : MemLp (fun x : ℝ => x ^ 2) 2 γ₁ := by
  refine (memLp_two_iff_integrable_sq (by fun_prop)).2 ?_
  have h := (memLp_id_gaussianReal' (μ := 0) (v := 1) ((4 : ℕ) : ENNReal) (by simp)).integrable_norm_pow
    (by norm_num)
  refine h.congr (Filter.Eventually.of_forall fun x => ?_)
  simp only [id, Real.norm_eq_abs]
  rw [← sq_abs x]; ring

/-- Markov: `S(t) ≤ 1/t`. -/
lemma Sg_le_inv {t : ℝ} (ht : 0 < t) : Sg t ≤ 1 / t := by
  have h := mul_meas_ge_le_integral_of_nonneg (Filter.Eventually.of_forall fun x => sq_nonneg x)
    integrable_sq_gauss t
  rw [integral_sq_gauss] at h
  have h2 : Sg t ≤ (gaussianReal 0 1).real {x | t ≤ x ^ 2} :=
    measureReal_mono (show {x : ℝ | t < x ^ 2} ⊆ {x | t ≤ x ^ 2} from fun x (hx : t < x ^ 2) => show t ≤ x ^ 2 from le_of_lt hx)
  rw [le_div_iff₀ ht]
  nlinarith

lemma Sg_eq_integral (t : ℝ) : Sg t = ∫ x, ({x : ℝ | t < x ^ 2}).indicator 1 x ∂γ₁ :=
  (integral_indicator_one (μ := gaussianReal 0 1) (measurableSet_sq_gt t)).symm

/-- `S` is continuous: `G²` has no atoms. -/
lemma continuous_Sg : Continuous Sg := by
  have := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
  rw [continuous_iff_continuousAt]
  intro t0
  have e : Sg = fun t => ∫ x, ({x : ℝ | t < x ^ 2}).indicator 1 x ∂γ₁ := funext Sg_eq_integral
  rw [e]
  refine continuousAt_of_dominated (bound := fun _ => 1) ?_ ?_ (integrable_const _) ?_
  · exact Filter.Eventually.of_forall fun t =>
      (measurable_const.indicator (measurableSet_sq_gt t)).aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun t => Filter.Eventually.of_forall fun x => ?_
    by_cases h : t < x ^ 2 <;> simp [Set.indicator, h]
  · have hnull : γ₁ {x : ℝ | x ^ 2 = t0} = 0 := by
      refine measure_mono_null (t := {√t0} ∪ {-√t0}) (fun x (hx : x ^ 2 = t0) => ?_)
        (measure_union_null (measure_singleton _) (measure_singleton _))
      have h1 : |x| = √t0 := by rw [← hx, Real.sqrt_sq_eq_abs]
      rcases (abs_eq (Real.sqrt_nonneg t0)).1 h1 with h | h
      · exact Or.inl h
      · exact Or.inr h
    rw [ae_iff]
    refine measure_mono_null (fun x hx => ?_) hnull
    have hx' : ¬ ContinuousAt (fun t => ({x : ℝ | t < x ^ 2}).indicator 1 x) t0 := hx
    show x ^ 2 = t0
    by_contra hne
    apply hx'
    rcases lt_or_gt_of_ne hne with h | h
    · refine ContinuousAt.congr (f := fun _ : ℝ => (0:ℝ)) continuousAt_const ?_
      filter_upwards [Ioi_mem_nhds h] with t ht
      have ht' : x ^ 2 < t := ht
      simp [Set.indicator, not_lt.2 (le_of_lt ht')]
    · refine ContinuousAt.congr (f := fun _ : ℝ => (1:ℝ)) continuousAt_const ?_
      filter_upwards [Iio_mem_nhds h] with t ht
      have ht' : t < x ^ 2 := ht
      simp [Set.indicator, ht']

end Survival

/-! ### The coupling constant -/

section Coup

variable (ν : Measure ℝ) [IsProbabilityMeasure ν]

/-- `M(θ) = E[G²/(Λ + θ)]` with `Λ = F_ν^{-1}(S(G²))` (counter-monotone coupling). -/
noncomputable def Mcoup (θ : ℝ) : ℝ := ∫ x, x ^ 2 / (Finv ν (Sg (x ^ 2)) + θ) ∂γ₁

/-- `h_η(t) = 1/(F_ν^{-1}(S(t) − η) + θ)` if `S(t) > η`, else `1/(m + θ)`. -/
noncomputable def hEta (m θ η t : ℝ) : ℝ := if η < Sg t then 1 / (Finv ν (Sg t - η) + θ) else 1 / (m + θ)

variable {m Λ θ : ℝ} (hm : ν (Set.Iio m) = 0) (hΛ : cdf ν Λ = 1) (hθ : -m < θ)
include hm hΛ hθ

lemma den_pos {u : ℝ} (hu : 0 < u) (hu1 : u ≤ 1) : 0 < Finv ν u + θ := by
  linarith [le_Finv ν hm hΛ hu hu1]

lemma hEta_le {η : ℝ} (hη : 0 ≤ η) (t : ℝ) : hEta ν m θ η t ≤ 1 / (m + θ) := by
  unfold hEta
  split_ifs with h
  · have h1 : 0 < Sg t - η := by linarith
    have h2 : Sg t - η ≤ 1 := by linarith [Sg_le_one t]
    exact one_div_le_one_div_of_le (by linarith) (by linarith [le_Finv ν hm hΛ h1 h2])
  · exact le_rfl

lemma hEta_nonneg {η : ℝ} (hη : 0 ≤ η) (t : ℝ) : 0 ≤ hEta ν m θ η t := by
  unfold hEta
  split_ifs with h
  · exact (one_div_pos.2 (den_pos ν hm hΛ hθ (by linarith) (by linarith [Sg_le_one t]))).le
  · exact (one_div_pos.2 (by linarith)).le

lemma hEta_mono {η : ℝ} (hη : 0 ≤ η) : Monotone (hEta ν m θ η) := by
  intro t t' htt
  by_cases h' : η < Sg t'
  · have h : η < Sg t := lt_of_lt_of_le h' (Sg_anti htt)
    simp only [hEta, h, h', ite_true]
    have hu : 0 < Sg t' - η := by linarith
    exact one_div_le_one_div_of_le (den_pos ν hm hΛ hθ hu (by linarith [Sg_le_one t']))
      (by linarith [Finv_mono ν hΛ hu (by linarith [Sg_anti htt]) (by linarith [Sg_le_one t] : Sg t - η ≤ 1)])
  · have : hEta ν m θ η t' = 1 / (m + θ) := by simp [hEta, h']
    rw [this]; exact hEta_le ν hm hΛ hθ hη t

lemma measurable_hEta {η : ℝ} (hη : 0 ≤ η) : Measurable (hEta ν m θ η) := (hEta_mono ν hm hΛ hθ hη).measurable

lemma hEta_zero (t : ℝ) : hEta ν m θ 0 t = 1 / (Finv ν (Sg t) + θ) := by
  simp [hEta, Sg_pos t]

/-- `Y_η(x) = x² h_η(x²)`. -/
lemma memLp_Y {η : ℝ} (hη : 0 ≤ η) : MemLp (fun x : ℝ => x ^ 2 * hEta ν m θ η (x ^ 2)) 2 γ₁ := by
  have hmeas : Measurable fun x : ℝ => x ^ 2 * hEta ν m θ η (x ^ 2) :=
    (measurable_id.pow_const 2).mul ((measurable_hEta ν hm hΛ hθ hη).comp (measurable_id.pow_const 2))
  refine (memLp_sq_gauss.const_mul (1 / (m + θ))).of_le hmeas.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (hEta_nonneg ν hm hΛ hθ hη _)),
    abs_of_nonneg (mul_nonneg (one_div_pos.2 (by linarith)).le (sq_nonneg _)), mul_comm]
  exact mul_le_mul_of_nonneg_right (hEta_le ν hm hΛ hθ hη _) (sq_nonneg _)

lemma Mcoup_eq : Mcoup ν θ = ∫ x, x ^ 2 * hEta ν m θ 0 (x ^ 2) ∂γ₁ := by
  unfold Mcoup
  congr 1; ext x; rw [hEta_zero ν hm hΛ hθ, mul_one_div]

lemma Mcoup_pos : 0 < Mcoup ν θ := by
  have hΛθ : 0 < Λ + θ := by linarith [m_le_Λ ν hm hΛ]
  have h1 : ∫ x, x ^ 2 * (1 / (Λ + θ)) ∂γ₁ ≤ ∫ x, x ^ 2 * hEta ν m θ 0 (x ^ 2) ∂γ₁ := by
    refine integral_mono (integrable_sq_gauss.mul_const _) ((memLp_Y ν hm hΛ hθ le_rfl).integrable one_le_two)
      fun x => mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    rw [hEta_zero ν hm hΛ hθ]
    exact one_div_le_one_div_of_le (den_pos ν hm hΛ hθ (Sg_pos _) (Sg_le_one _))
      (by linarith [Finv_le_top ν hΛ (Sg_pos (x ^ 2)) (Sg_le_one _)])
  rw [integral_mul_const, integral_sq_gauss, one_mul] at h1
  rw [Mcoup_eq ν hm hΛ hθ]
  exact lt_of_lt_of_le (one_div_pos.2 hΛθ) h1

/-- **`E Y_η → M(θ)` as `η = 1/(n+1) → 0`** (dominated convergence, left-continuity of `F_ν^{-1}`). -/
lemma tendsto_EY : Tendsto (fun n : ℕ => ∫ x, x ^ 2 * hEta ν m θ (1 / ((n : ℝ) + 1)) (x ^ 2) ∂γ₁) atTop
    (𝓝 (Mcoup ν θ)) := by
  have hη : ∀ n : ℕ, (0:ℝ) ≤ 1 / ((n : ℝ) + 1) := fun n => by positivity
  rw [Mcoup_eq ν hm hΛ hθ]
  refine tendsto_integral_of_dominated_convergence (fun x => 1 / (m + θ) * x ^ 2)
    (fun n => (memLp_Y ν hm hΛ hθ (hη n)).aestronglyMeasurable) (integrable_sq_gauss.const_mul _)
    (fun n => Filter.Eventually.of_forall fun x => ?_) (Filter.Eventually.of_forall fun x => ?_)
  · rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (hEta_nonneg ν hm hΛ hθ (hη n) _)), mul_comm]
    exact mul_le_mul_of_nonneg_right (hEta_le ν hm hΛ hθ (hη n) _) (sq_nonneg _)
  · refine Tendsto.const_mul _ ?_
    set s := Sg (x ^ 2)
    have hs := Sg_pos (x ^ 2)
    have hs1 := Sg_le_one (x ^ 2)
    rw [hEta_zero ν hm hΛ hθ]
    have h0 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    have hF : Tendsto (fun n : ℕ => Finv ν (s - 1 / ((n : ℝ) + 1))) atTop (𝓝 (Finv ν s)) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨η0, hη0, hl⟩ := Finv_left ν hΛ hs hs1 hε
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 h0 (min η0 s) (lt_min hη0 hs)
      refine ⟨N, fun n hn => ?_⟩
      have hd := hN n hn
      rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)] at hd
      have hpos : (0:ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      have h1 := hl _ hpos (lt_of_lt_of_le hd (min_le_left _ _))
      have h2 := Finv_mono ν hΛ (by linarith [min_le_right η0 s]) (by linarith : s - 1 / ((n : ℝ) + 1) ≤ s) hs1
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith
    have hev : ∀ᶠ n : ℕ in atTop, hEta ν m θ (1 / ((n : ℝ) + 1)) (x ^ 2) =
        1 / (Finv ν (s - 1 / ((n : ℝ) + 1)) + θ) := by
      filter_upwards [h0.eventually (gt_mem_nhds hs)] with n hn
      have hn' : 1 / ((n : ℝ) + 1) < Sg (x ^ 2) := hn
      simp only [hEta, s, hn', ite_true]
    refine Tendsto.congr' (EventuallyEq.symm hev) ?_
    exact tendsto_const_nhds.div (hF.add tendsto_const_nhds) (den_pos ν hm hΛ hθ hs hs1).ne'

end Coup

/-! ### LLN over a subfamily of coordinates -/

section LLN

/-- **Chebyshev LLN for `k` distinct coordinates of `gaussPi D`.** -/
theorem lln_sub {D k : ℕ} [NeZero k] (ι : Fin k → Fin D) (hι : Function.Injective ι) {Y : ℝ → ℝ}
    (hY : MemLp Y 2 γ₁) {c : ℝ} (hc : 0 < c) :
    (gaussPi D).real {x | c ≤ |(k : ℝ)⁻¹ * ∑ i, Y (x (ι i)) - ∫ t, Y t ∂γ₁|} ≤
      variance Y γ₁ / (k * c ^ 2) := by
  set μ := gaussPi D
  have hm : (0 : ℝ) < k := by exact_mod_cast Nat.pos_of_neZero k
  have mp : ∀ i, MeasurePreserving (fun x : Fin D → ℝ => x (ι i)) μ γ₁ := fun i =>
    measurePreserving_eval (fun _ : Fin D => gaussianReal 0 1) (ι i)
  have hX : ∀ i, MemLp (fun x : Fin D → ℝ => Y (x (ι i))) 2 μ := fun i => hY.comp_measurePreserving (mp i)
  have hZ : MemLp (fun x : Fin D → ℝ => (k : ℝ)⁻¹ * ∑ i, Y (x (ι i))) 2 μ :=
    (memLp_finsetSum univ fun i _ => hX i).const_mul _
  have hmean : μ[fun x : Fin D → ℝ => (k : ℝ)⁻¹ * ∑ i, Y (x (ι i))] = ∫ t, Y t ∂γ₁ := by
    rw [integral_const_mul, integral_finsetSum _ fun i _ => (hX i).integrable one_le_two]
    have e : ∀ i, ∫ x, Y (x (ι i)) ∂μ = ∫ t, Y t ∂γ₁ := fun i => by
      have h := integral_map (μ := μ) (mp i).measurable.aemeasurable (f := Y)
        (by rw [(mp i).map_eq]; exact hY.aestronglyMeasurable)
      rw [(mp i).map_eq] at h
      exact h.symm
    simp only [e, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  have hind : iIndepFun (fun i (x : Fin D → ℝ) => Y (x (ι i))) μ :=
    (iIndepFun_pi (X := fun _ : Fin D => Y) fun _ => hY.aestronglyMeasurable.aemeasurable).precomp hι
  have hvar : variance (fun x : Fin D → ℝ => (k : ℝ)⁻¹ * ∑ i, Y (x (ι i))) μ = variance Y γ₁ / k := by
    rw [variance_const_mul]
    have e : (fun x : Fin D → ℝ => ∑ i, Y (x (ι i))) = ∑ i, fun x : Fin D → ℝ => Y (x (ι i)) := by
      ext x; simp [Finset.sum_apply]
    rw [e, IndepFun.variance_sum (fun i _ => hX i) (fun i _ j _ hij => hind.indepFun hij)]
    simp_rw [fun i => (mp i).variance_fun_comp (f := Y) hY.aestronglyMeasurable.aemeasurable]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  have h := meas_ge_le_variance_div_sq hZ hc
  rw [hmean, hvar] at h
  rw [measureReal_def]
  refine (ENNReal.toReal_le_of_le_ofReal (by have := variance_nonneg Y γ₁; positivity) h).trans (le_of_eq ?_)
  field_simp

lemma tendsto_const_div_p (V c : ℝ) : Tendsto (fun p : ℕ => V / ((p : ℝ) * c)) atTop (𝓝 0) := by
  have h := (tendsto_one_div_atTop_nhds_zero_nat).const_mul (V / c)
  rw [mul_zero] at h
  refine h.congr' (Filter.eventually_gt_atTop 0 |>.mono fun p hp => ?_)
  have : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne'
  by_cases hc : c = 0
  · simp [hc]
  · field_simp

end LLN

/-! ### Ranks and the empirical survival function -/

section Rank

/-- The empirical survival function `S_p(t) = p⁻¹ #{j : t < g_j²}`. -/
noncomputable def Sp {p : ℕ} (g : Fin p → ℝ) (t : ℝ) : ℝ := ((univ.filter fun j => t < g j ^ 2).card : ℝ) / p

lemma Sp_anti {p : ℕ} (g : Fin p → ℝ) : Antitone (Sp g) := fun t t' h => by
  unfold Sp
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  exact_mod_cast Finset.card_le_card fun j hj => by
    simp only [Finset.mem_filter, mem_univ, true_and] at hj ⊢; linarith

lemma Sp_nonneg {p : ℕ} (g : Fin p → ℝ) (t : ℝ) : 0 ≤ Sp g t := by unfold Sp; positivity

/-- The decreasing rank of `g_j²` is at least the number of strictly larger entries. -/
lemma rank_ge {p : ℕ} (g : Fin p → ℝ) (j : Fin p) :
    ((univ.filter fun j' => g j ^ 2 < g j' ^ 2).card : ℝ) ≤ ((τg g j : ℕ) : ℝ) := by
  have hτ : τg g = (Tuple.sort fun j => -(g j ^ 2))⁻¹ := rfl
  have e : ∀ k, Tuple.sort (fun j => -(g j ^ 2)) ((Tuple.sort fun j => -(g j ^ 2))⁻¹ k) = k := fun k => by simp
  have hsub : (univ.filter fun j' => g j ^ 2 < g j' ^ 2).image (⇑(Tuple.sort fun j => -(g j ^ 2))⁻¹) ⊆
      Finset.Iio ((Tuple.sort fun j => -(g j ^ 2))⁻¹ j) := by
    intro r hr
    obtain ⟨j', hj', rfl⟩ := Finset.mem_image.1 hr
    have hlt := (Finset.mem_filter.1 hj').2
    rw [Finset.mem_Iio]
    by_contra h
    push_neg at h
    have := Tuple.monotone_sort (fun j => -(g j ^ 2)) h
    simp only [Function.comp, e] at this
    linarith
  have := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ (Tuple.sort fun j => -(g j ^ 2))⁻¹.injective, Fin.card_Iio] at this
  rw [hτ]; exact_mod_cast this

variable (ν : Measure ℝ) [IsProbabilityMeasure ν]

/-- **Deterministic bound**: on `{S_p(g_j²) ≥ S(g_j²) − η ∀ j}`, `M_p^cm(θ) ≤ p⁻¹ Σ_j g_j² h_η(g_j²)`. -/
lemma Mcm_le_hEta {p : ℕ} (hp : 0 < p) {m Λ θ η : ℝ} (hm : ν (Set.Iio m) = 0) (hΛ : cdf ν Λ = 1)
    (hθ : -m < θ) (hη : 0 ≤ η) (g : Fin p → ℝ) (hG : ∀ j, Sg (g j ^ 2) - η ≤ Sp g (g j ^ 2)) :
    Mcm ν p θ g ≤ (p : ℝ)⁻¹ * ∑ j, g j ^ 2 * hEta ν m θ η (g j ^ 2) := by
  have hp' : (0:ℝ) < p := by exact_mod_cast hp
  unfold Mcm
  rw [one_div]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => ?_) (by positivity)
  rw [div_eq_mul_one_div]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  set r := τg g j
  have hq : qν ν p r = Finv ν (((r : ℝ) + 1 / 2) / p) := qν_eq_Finv ν r
  have hqm : m ≤ qν ν p r := le_qν ν hm r
  unfold hEta
  split_ifs with h
  · have hu : 0 < Sg (g j ^ 2) - η := by linarith
    have huv : Sg (g j ^ 2) - η ≤ ((r : ℝ) + 1 / 2) / p := by
      have h1 := hG j
      have h2 : Sp g (g j ^ 2) ≤ (r : ℝ) / p := div_le_div_of_nonneg_right (rank_ge g j) hp'.le
      have h3 : (r : ℝ) / p ≤ ((r : ℝ) + 1 / 2) / p := div_le_div_of_nonneg_right (by linarith) hp'.le
      linarith
    have hmono := Finv_mono ν hΛ hu huv (thr_lt_one r).le
    rw [hq]
    exact one_div_le_one_div_of_le (den_pos ν hm hΛ hθ hu (by linarith [Sg_le_one (g j ^ 2)])) (by linarith)
  · exact one_div_le_one_div_of_le (by linarith) (by linarith)

end Rank

/-! ### The grid event and (H3) -/

section Grid

/-- **A finite grid controls the survival function**: for every antitone `q ≥ 0`, `q > S − η/2` on the grid
implies `q ≥ S − η` on `[0, ∞)`. -/
lemma grid_exists {η : ℝ} (hη : 0 < η) : ∃ K : ℕ, ∃ t : Fin (K + 1) → ℝ, ∀ q : ℝ → ℝ, Antitone q →
    (∀ s, 0 ≤ q s) → (∀ k, Sg (t k) - η / 2 < q (t k)) → ∀ s, 0 ≤ s → Sg s - η ≤ q s := by
  set T := 2 / η
  have hT : 0 < T := by positivity
  have hST : Sg T ≤ η / 2 := by
    have := Sg_le_inv hT; simp only [T] at this; rw [one_div_div] at this; exact this
  have huc := isCompact_Icc.uniformContinuousOn_of_continuous (s := Set.Icc (0:ℝ) T) continuous_Sg.continuousOn
  obtain ⟨δu, hδu, hu⟩ := Metric.uniformContinuousOn_iff.1 huc (η / 2) (by positivity)
  obtain ⟨K, hK⟩ := exists_nat_gt (T / δu)
  have hK0 : (0:ℝ) < K := lt_of_le_of_lt (by positivity) hK
  refine ⟨K, fun k => (k : ℝ) * T / K, fun q hq hq0 hgrid s hs => ?_⟩
  by_cases hsT : T ≤ s
  · have := Sg_anti hsT
    linarith [hq0 s]
  · push_neg at hsT
    set a := s * K / T
    have ha0 : 0 ≤ a := by positivity
    have haK : a ≤ K := by
      simp only [a]; rw [div_le_iff₀ hT]; nlinarith
    set k := ⌈a⌉₊
    have hkK : k ≤ K := Nat.ceil_le.2 haK
    have hk1 : (a : ℝ) ≤ k := Nat.le_ceil a
    have hk2 : (k : ℝ) < a + 1 := Nat.ceil_lt_add_one ha0
    set tk := (k : ℝ) * T / K
    have hts : s ≤ tk := by
      simp only [tk]; rw [le_div_iff₀ hK0]
      have : s * K = a * T := by simp only [a]; field_simp
      nlinarith
    have htk : tk - s < δu := by
      have h1 : tk < s + T / K := by
        simp only [tk]
        have : (k : ℝ) * T < (a + 1) * T := mul_lt_mul_of_pos_right hk2 hT
        have e : (a + 1) * T / K = s + T / K := by simp only [a]; field_simp
        rw [← e]; exact div_lt_div_of_pos_right this hK0
      have h2 : T / K < δu := by
        rw [div_lt_iff₀ hK0]; rw [div_lt_iff₀ hδu] at hK; linarith
      linarith
    have htkT : tk ≤ T := by
      simp only [tk]; rw [div_le_iff₀ hK0]
      have : (k : ℝ) ≤ K := by exact_mod_cast hkK
      nlinarith
    have hd := hu s ⟨hs, hsT.le⟩ tk ⟨by linarith, htkT⟩
      (by rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (by linarith)]; exact htk)
    rw [Real.dist_eq] at hd
    have hg := hgrid ⟨k, by omega⟩
    have hmono := hq hts
    simp only at hg
    linarith [le_abs_self (Sg s - Sg tk)]

/-- The indicator of `{y : t < y²}`. -/
noncomputable def ind (t : ℝ) : ℝ → ℝ := ({y : ℝ | t < y ^ 2}).indicator 1

lemma memLp_ind (t : ℝ) : MemLp (ind t) 2 γ₁ :=
  MemLp.of_bound ((measurable_const.indicator (measurableSet_sq_gt t)).aestronglyMeasurable) 1
    (Filter.Eventually.of_forall fun y => by
      unfold ind; by_cases h : t < y ^ 2 <;> simp [Set.indicator, h])

lemma Sp_eq_avg {k : ℕ} (g : Fin k → ℝ) (t : ℝ) : Sp g t = (k : ℝ)⁻¹ * ∑ i, ind t (g i) := by
  unfold Sp ind
  simp only [Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply]
  rw [Finset.sum_boole, div_eq_inv_mul]

/-- **The grid event has small probability.** -/
lemma grid_prob {D k : ℕ} [NeZero k] (ι : Fin k → Fin D) (hι : Function.Injective ι) {η : ℝ} (hη : 0 < η)
    {K : ℕ} {t : Fin (K + 1) → ℝ} (ht : ∀ q : ℝ → ℝ, Antitone q →
      (∀ s, 0 ≤ q s) → (∀ k, Sg (t k) - η / 2 < q (t k)) → ∀ s, 0 ≤ s → Sg s - η ≤ q s) :
    (gaussPi D).real {x | ∃ j, Sp (fun i => x (ι i)) (x (ι j) ^ 2) < Sg (x (ι j) ^ 2) - η} ≤
      ∑ k', variance (ind (t k')) γ₁ / (k * (η / 2) ^ 2) := by
  have hsub : {x : Fin D → ℝ | ∃ j, Sp (fun i => x (ι i)) (x (ι j) ^ 2) < Sg (x (ι j) ^ 2) - η} ⊆
      ⋃ k', {x | η / 2 ≤ |(k : ℝ)⁻¹ * ∑ i, ind (t k') (x (ι i)) - ∫ y, ind (t k') y ∂γ₁|} := by
    rintro x ⟨j, hj⟩
    by_contra hno
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_le] at hno
    have hgrid : ∀ k', Sg (t k') - η / 2 < Sp (fun i => x (ι i)) (t k') := fun k' => by
      have h1 := hno k'
      rw [← Sp_eq_avg, ind, ← Sg_eq_integral] at h1
      linarith [neg_abs_le (Sp (fun i => x (ι i)) (t k') - Sg (t k'))]
    have := ht _ (Sp_anti _) (Sp_nonneg _) hgrid _ (sq_nonneg (x (ι j)))
    linarith
  refine (measureReal_mono hsub).trans ((measureReal_iUnion_fintype_le _).trans ?_)
  exact Finset.sum_le_sum fun k' _ => lln_sub ι hι (memLp_ind (t k')) (by positivity)

end Grid

section H3

variable (ν : Measure ℝ) [IsProbabilityMeasure ν]

/-- **(H3)**: `P(M_p^cm(θ) > M(θ) + δ) → 0`. -/
theorem H3_holds (nseq : ℕ → ℕ) {m Λ θ : ℝ} (hm : ν (Set.Iio m) = 0) (hΛ : cdf ν Λ = 1) (hθ : -m < θ)
    (δ : ℝ) (hδ : 0 < δ) :
    Tendsto (fun p => (gaussPi (nseq p * p + p + nseq p + 1)).real
      {x | Mcoup ν θ + δ < Mcm ν p θ (gB (nseq p) x)}) atTop (𝓝 0) := by
  -- choose `η`
  obtain ⟨n, hn⟩ := ((tendsto_EY ν hm hΛ hθ).eventually (gt_mem_nhds (by linarith : Mcoup ν θ < Mcoup ν θ + δ / 2))).exists
  set η : ℝ := 1 / ((n : ℝ) + 1)
  have hη : 0 < η := by positivity
  set Y : ℝ → ℝ := fun y => y ^ 2 * hEta ν m θ η (y ^ 2)
  have hY := memLp_Y ν hm hΛ hθ hη.le
  obtain ⟨K, t, ht⟩ := grid_exists hη
  set u : ℕ → ℝ := fun p => ∑ k', variance (ind (t k')) γ₁ / (p * (η / 2) ^ 2) +
    variance Y γ₁ / (p * (δ / 2) ^ 2)
  have hu : Tendsto u atTop (𝓝 0) := by
    have := (tendsto_finsetSum (univ : Finset (Fin (K + 1)))
      fun k' _ => tendsto_const_div_p (variance (ind (t k')) γ₁) ((η / 2) ^ 2)).add
      (tendsto_const_div_p (variance Y γ₁) ((δ / 2) ^ 2))
    simpa using this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
    (Filter.Eventually.of_forall fun p => measureReal_nonneg) ?_
  filter_upwards [Filter.eventually_gt_atTop 0] with p hp
  have : NeZero p := ⟨hp.ne'⟩
  set μ := gaussPi (nseq p * p + p + nseq p + 1)
  set ι := ig (nseq p) (p := p)
  have hsub : {x | Mcoup ν θ + δ < Mcm ν p θ (gB (nseq p) x)} ⊆
      {x | ∃ j, Sp (fun i => x (ι i)) (x (ι j) ^ 2) < Sg (x (ι j) ^ 2) - η} ∪
        {x | δ / 2 ≤ |(p : ℝ)⁻¹ * ∑ i, Y (x (ι i)) - ∫ y, Y y ∂γ₁|} := by
    intro x hx
    by_contra hno
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_exists, not_lt, not_le] at hno hx
    obtain ⟨h1, h2⟩ := hno
    have hb := Mcm_le_hEta ν hp hm hΛ hθ hη.le (gB (nseq p) x) h1
    have : (p : ℝ)⁻¹ * ∑ i, Y (x (ι i)) = (p : ℝ)⁻¹ * ∑ j, gB (nseq p) x j ^ 2 * hEta ν m θ η (gB (nseq p) x j ^ 2) :=
      rfl
    have hn' : ∫ y, Y y ∂γ₁ < Mcoup ν θ + δ / 2 := hn
    linarith [le_abs_self ((p : ℝ)⁻¹ * ∑ i, Y (x (ι i)) - ∫ y, Y y ∂γ₁)]
  refine (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans (add_le_add ?_ ?_))
  · exact grid_prob ι (injective_ig _ p) hη ht
  · exact lln_sub ι (injective_ig _ p) hY (by positivity)

/-- **`lem:gedge`.** Let `X = G/√p` with `n(p)/p → α ≥ 1`, `d₀ > 0`, and `ν` a probability law with
`ν(−∞, m) = 0` and `F_ν(Λ) = 1`. Let `M(θ) = E[G²/(Λ'+θ)]` under the counter-monotone coupling (`Mcoup`), and let `c < AO*(ν)`, in the form
"every `τ ∈ [0,1]` has `θ > −m` with `d₀(√α − τ)² + τ²/M(θ) − θ > c`". Then
`P(∃ λ ≤ Λ whose empirical law dominates ν, ∃ ‖v‖ = 1, ∃ d ≥ d₀ : vᵀ(Xᵀdiag(d)X + diag λ)v < c) → 0`. -/
theorem gedge_full (nseq : ℕ → ℕ) {α d0 m Λ c : ℝ} (hα : 1 ≤ α) (hd0 : 0 < d0)
    (hm : ν (Set.Iio m) = 0) (hΛ : cdf ν Λ = 1)
    (hcov : ∀ τ ∈ Set.Icc (0:ℝ) 1, ∃ θ, -m < θ ∧ c < d0 * (√α - τ) ^ 2 + τ ^ 2 / Mcoup ν θ - θ)
    (hr : Tendsto (fun p : ℕ => (nseq p : ℝ) / p) atTop (𝓝 α)) :
    Tendsto (fun p => (gaussPi (nseq p * p + p + nseq p + 1)).real
      {x | ∃ lam : Fin p → ℝ, (∀ j, lam j ≤ Λ) ∧ Dom ν lam ∧ ∃ v : Fin p → ℝ, enrm v = 1 ∧
        ∃ d : Fin (nseq p) → ℝ, (∀ i, d0 ≤ d i) ∧ quadH (1 / √p) d lam x v < c}) atTop (𝓝 0) :=
  gedge_limit' ν nseq (Mcoup ν) hα hd0 hm hΛ (fun θ hθ => Mcoup_pos ν hm hΛ hθ) hcov hr
    (fun θ hθ δ hδ => H3_holds ν nseq hm hΛ hθ δ hδ)

end H3

/-! ### `M(θ)` is the counter-monotone coupling: `Λ' = F_ν^{-1}(S(G²))` has law `ν` -/

section CouplingLaw

lemma null_sq_eq (t0 : ℝ) : γ₁ {x : ℝ | x ^ 2 = t0} = 0 := by
  have := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
  refine measure_mono_null (t := {√t0} ∪ {-√t0}) (fun x (hx : x ^ 2 = t0) => ?_)
    (measure_union_null (measure_singleton _) (measure_singleton _))
  have h1 : |x| = √t0 := by rw [← hx, Real.sqrt_sq_eq_abs]
  rcases (abs_eq (Real.sqrt_nonneg t0)).1 h1 with h | h
  · exact Or.inl h
  · exact Or.inr h

lemma Sg_zero : Sg 0 = 1 := by
  have e : {x : ℝ | (0:ℝ) < x ^ 2} = {0}ᶜ := by
    ext x; simp [sq_pos_iff]
  have := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
  unfold Sg
  rw [e, measureReal_compl (measurableSet_singleton 0), probReal_univ, measureReal_def, measure_singleton]
  simp

/-- **Probability integral transform**: `P(S(G²) ≤ v) = v` for `v ∈ [0, 1]`. -/
lemma pit {v : ℝ} (hv0 : 0 ≤ v) (hv1 : v ≤ 1) : (gaussianReal 0 1).real {x | Sg (x ^ 2) ≤ v} = v := by
  rcases hv1.eq_or_lt with rfl | hv1
  · have : {x : ℝ | Sg (x ^ 2) ≤ 1} = Set.univ := Set.eq_univ_of_forall fun x => Sg_le_one _
    rw [this, probReal_univ]
  rcases hv0.eq_or_lt with rfl | hv0
  · have : {x : ℝ | Sg (x ^ 2) ≤ 0} = ∅ := Set.eq_empty_of_forall_notMem fun x hx =>
      absurd (Sg_pos (x ^ 2)) (not_lt.2 hx)
    rw [this, measureReal_empty]
  set A := {t : ℝ | 0 ≤ t ∧ Sg t ≤ v}
  have hA : A.Nonempty := ⟨2 / v, by positivity, by
    have := Sg_le_inv (by positivity : (0:ℝ) < 2 / v)
    rw [one_div_div] at this; linarith⟩
  have hAb : BddBelow A := ⟨0, fun t ht => ht.1⟩
  have hAc : IsClosed A := (isClosed_le continuous_const continuous_id).inter
    (isClosed_le continuous_Sg continuous_const)
  set t0 := sInf A
  have ht0 : t0 ∈ A := hAc.csInf_mem hA hAb
  have hSt0 : Sg t0 = v := by
    refine le_antisymm ht0.2 ?_
    rcases ht0.1.eq_or_lt with h0 | h0
    · rw [← h0, Sg_zero]; exact hv1.le
    · by_contra hlt
      push_neg at hlt
      -- by continuity some `t < t0` has `S(t) ≤ v`
      have hc := continuous_Sg.continuousAt (x := t0)
      obtain ⟨ε, hε, hεc⟩ := Metric.continuousAt_iff.1 hc (v - Sg t0) (by linarith)
      set t := max (t0 - ε / 2) (t0 / 2)
      have htt : t < t0 := max_lt (by linarith) (by linarith)
      have ht0' : 0 ≤ t := le_max_of_le_right (by linarith)
      have hd : dist t t0 < ε := by
        rw [Real.dist_eq, abs_of_neg (by linarith)]
        linarith [le_max_left (t0 - ε / 2) (t0 / 2)]
      have h1 := hεc hd
      rw [Real.dist_eq] at h1
      have hA' : t ∈ A := ⟨ht0', by linarith [le_abs_self (Sg t - Sg t0)]⟩
      exact absurd (csInf_le hAb hA') (not_le.2 htt)
  have hset : {x : ℝ | Sg (x ^ 2) ≤ v} = {x | t0 ≤ x ^ 2} := by
    ext x
    simp only [Set.mem_ofPred_eq]
    constructor
    · intro h; exact csInf_le hAb ⟨sq_nonneg x, h⟩
    · intro h; exact (Sg_anti h).trans ht0.2
  rw [hset]
  have h1 : (gaussianReal 0 1).real {x : ℝ | t0 ≤ x ^ 2} ≤ Sg t0 := by
    have e : {x : ℝ | t0 ≤ x ^ 2} = {x | t0 < x ^ 2} ∪ {x | x ^ 2 = t0} := by
      ext x; simp only [Set.mem_ofPred_eq, Set.mem_union]
      constructor
      · intro h; rcases h.lt_or_eq with h | h; exact Or.inl h; exact Or.inr h.symm
      · rintro (h | h); exact h.le; exact h.ge
    rw [e]
    refine (measureReal_union_le _ _).trans ?_
    rw [measureReal_def (s := {x : ℝ | x ^ 2 = t0}), null_sq_eq, ENNReal.toReal_zero, add_zero]
    rfl
  have h2 : Sg t0 ≤ (gaussianReal 0 1).real {x : ℝ | t0 ≤ x ^ 2} :=
    measureReal_mono (show {x : ℝ | t0 < x ^ 2} ⊆ {x | t0 ≤ x ^ 2} from fun x (hx : t0 < x ^ 2) =>
      show t0 ≤ x ^ 2 from hx.le)
  linarith

variable (ν : Measure ℝ) [IsProbabilityMeasure ν]

lemma cdf_Finv_ge {u : ℝ} (hu : 0 < u) {Λ : ℝ} (hΛ : cdf ν Λ = 1) (hu1 : u ≤ 1) : u ≤ cdf ν (Finv ν u) := by
  have hrc := (cdf ν).right_continuous (Finv ν u)
  refine ge_of_tendsto (hrc.mono_left (nhdsWithin_mono _ Set.Ioi_subset_Ici_self)) ?_
  filter_upwards [self_mem_nhdsWithin] with y (hy : Finv ν u < y)
  obtain ⟨y', hy', hyy⟩ := exists_lt_of_csInf_lt ⟨Λ, Finv_mem ν hΛ hu1⟩ hy
  exact le_trans hy' (monotone_cdf ν hyy.le)

/-- The Galois connection `F_ν^{-1}(u) ≤ y ↔ u ≤ F_ν(y)` on `(0, 1]`. -/
lemma Finv_le_iff {u y Λ : ℝ} (hu : 0 < u) (hu1 : u ≤ 1) (hΛ : cdf ν Λ = 1) :
    Finv ν u ≤ y ↔ u ≤ cdf ν y :=
  ⟨fun h => (cdf_Finv_ge ν hu hΛ hu1).trans (monotone_cdf ν h), Finv_le ν hu⟩

/-- `Λ' = F_ν^{-1}(S(G²))` is a nonincreasing function of `G²`. -/
lemma antitone_coupling {Λ : ℝ} (hΛ : cdf ν Λ = 1) : Antitone fun t => Finv ν (Sg t) := fun t t' h =>
  Finv_mono ν hΛ (Sg_pos t') (Sg_anti h) (Sg_le_one t)

/-- **`Λ' = F_ν^{-1}(S(G²))` has law `ν`**, so `M(θ) = E[G²/(Λ'+θ)]` is `E[G²/(Λ+θ)]` under the counter-monotone
coupling of `lem:gedge`. -/
theorem map_coupling {Λ : ℝ} (hΛ : cdf ν Λ = 1) : (gaussianReal 0 1).map (fun x => Finv ν (Sg (x ^ 2))) = ν := by
  have hmeas : Measurable fun x : ℝ => Finv ν (Sg (x ^ 2)) :=
    (antitone_coupling ν hΛ).measurable.comp (measurable_id.pow_const 2)
  refine Measure.ext_of_Iic _ _ fun y => ?_
  rw [Measure.map_apply hmeas measurableSet_Iic, ← ofReal_cdf]
  have e : (fun x : ℝ => Finv ν (Sg (x ^ 2))) ⁻¹' Set.Iic y = {x | Sg (x ^ 2) ≤ cdf ν y} := by
    ext x
    simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_ofPred_eq]
    exact Finv_le_iff ν (Sg_pos _) (Sg_le_one _) hΛ
  rw [e, ← ofReal_measureReal, pit (cdf_nonneg ν y) (cdf_le_one ν y)]

end CouplingLaw

end FrozenCGMT.Gauss
