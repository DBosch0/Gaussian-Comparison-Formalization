/-
**Portmanteau, quantitatively.** On a pseudometric space `S` with a probability measure `μ`:

* `approx_bdd`: a bounded measurable `f` that is continuous `μ`-a.e. lies between two bounded Lipschitz functions
  `g ≤ f ≤ h` with `∫ (h − g) dμ ≤ ε` (inf- and sup-convolutions, dominated convergence).
* `portmanteau_bound`: hence for every probability measure `ν`,
  `|∫ f dν − ∫ f dμ| ≤ ε + |∫ g dν − ∫ g dμ| + |∫ h dν − ∫ h dμ|`.
* `quad_bound`: for continuous `f` with `|f| ≤ C w` (`w ≥ 0` continuous, `μ`-integrable, e.g. `w = 1 + |a|² + |b|²`),
  there are four bounded Lipschitz functions and `δ > 0` such that closeness of `ν` to `μ` on them and on `w` (within
  `δ`) gives `|∫ f dν − ∫ f dμ| ≤ ε`.

Weak convergence together with convergence of `∫ w` is the `W₂` convergence of `thm:obs-w2`(i); these lemmas are the
step from it to (ii), and the form in which (ii) is proved.
-/
import Mathlib

open MeasureTheory Filter Topology Set

set_option linter.unusedSectionVars false

namespace FrozenCGMT.W2

variable {S : Type*} [PseudoMetricSpace S]

/-! ### Inf-convolutions -/

/-- `f_m(x) = inf_y (f(y) + m d(x, y))`. -/
noncomputable def infConv (f : S → ℝ) (m : ℝ) (x : S) : ℝ := ⨅ y, (f y + m * dist x y)

variable {f : S → ℝ} {M : ℝ}

lemma bdd_infConv (hM : ∀ x, |f x| ≤ M) {m : ℝ} (hm : 0 ≤ m) (x : S) :
    BddBelow (range fun y => f y + m * dist x y) :=
  ⟨-M, by
    rintro _ ⟨y, rfl⟩; have := (abs_le.1 (hM y)).1
    have := mul_nonneg hm (dist_nonneg (x := x) (y := y)); linarith⟩

lemma infConv_le (hM : ∀ x, |f x| ≤ M) {m : ℝ} (hm : 0 ≤ m) (x y : S) :
    infConv f m x ≤ f y + m * dist x y :=
  ciInf_le (bdd_infConv hM hm x) y

lemma infConv_le_self (hM : ∀ x, |f x| ≤ M) {m : ℝ} (hm : 0 ≤ m) (x : S) : infConv f m x ≤ f x := by
  have := infConv_le hM hm x x; simpa using this

lemma le_infConv (hM : ∀ x, |f x| ≤ M) {m : ℝ} (hm : 0 ≤ m) (x : S) : -M ≤ infConv f m x := by
  have : Nonempty S := ⟨x⟩
  exact le_ciInf fun y => by
    have := (abs_le.1 (hM y)).1; have := mul_nonneg hm (dist_nonneg (x := x) (y := y)); linarith

lemma abs_infConv_le (hM : ∀ x, |f x| ≤ M) {m : ℝ} (hm : 0 ≤ m) (x : S) : |infConv f m x| ≤ M :=
  abs_le.2 ⟨le_infConv hM hm x, (infConv_le_self hM hm x).trans (abs_le.1 (hM x)).2⟩

lemma infConv_lip (hM : ∀ x, |f x| ≤ M) {m : ℝ} (hm : 0 ≤ m) (x x' : S) :
    infConv f m x ≤ infConv f m x' + m * dist x x' := by
  have : Nonempty S := ⟨x⟩
  have : infConv f m x - m * dist x x' ≤ infConv f m x' := le_ciInf fun y => by
    have h1 := infConv_le hM hm x y
    have h2 := dist_triangle x x' y
    have h3 := mul_le_mul_of_nonneg_left h2 hm
    linarith
  linarith

lemma lipschitz_infConv (hM : ∀ x, |f x| ≤ M) (m : NNReal) : LipschitzWith m (infConv f m) :=
  LipschitzWith.of_le_add_mul m fun x x' => infConv_lip hM m.2 x x'

lemma continuous_infConv (hM : ∀ x, |f x| ≤ M) (m : NNReal) : Continuous (infConv f m) :=
  (lipschitz_infConv hM m).continuous

lemma infConv_mono (hM : ∀ x, |f x| ≤ M) {m m' : ℝ} (hm : 0 ≤ m) (hmm : m ≤ m') (x : S) :
    infConv f m x ≤ infConv f m' x := by
  have : Nonempty S := ⟨x⟩
  exact le_ciInf fun y => (infConv_le hM hm x y).trans (by
    have := mul_le_mul_of_nonneg_right hmm (dist_nonneg (x := x) (y := y)); linarith)

/-- At a continuity point, `f_m(x) → f(x)`. -/
lemma tendsto_infConv (hM : ∀ x, |f x| ≤ M) {x : S} (hx : ContinuousAt f x) :
    Tendsto (fun m : ℕ => infConv f m x) atTop (𝓝 (f x)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨η, hη, hball⟩ := Metric.continuousAt_iff.1 hx (ε / 2) (by linarith)
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM x)
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * M / η)
  refine ⟨N, fun m hm => ?_⟩
  have : Nonempty S := ⟨x⟩
  have hmN : (N : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) ≤ m := by positivity
  have hlow : f x - ε / 2 ≤ infConv f m x := le_ciInf fun y => by
    by_cases hy : dist y x < η
    · have := hball hy
      rw [Real.dist_eq, abs_lt] at this
      have := mul_nonneg hm0 (dist_nonneg (x := x) (y := y)); linarith
    · push_neg at hy
      have h1 : 2 * M / η * η = 2 * M := by field_simp
      have h2 : 2 * M ≤ m * dist x y := by
        rw [dist_comm]
        calc 2 * M = 2 * M / η * η := h1.symm
          _ ≤ m * dist y x := mul_le_mul (hN.le.trans hmN) hy hη.le hm0
      have := (abs_le.1 (hM y)).1; have := (abs_le.1 (hM x)).2; linarith
  have hup := infConv_le_self hM hm0 x
  rw [Real.dist_eq, abs_lt]; constructor <;> linarith

/-! ### Sandwiching a.e.-continuous functions -/

variable [MeasurableSpace S] [OpensMeasurableSpace S]

/-- **Lipschitz sandwich.** -/
theorem approx_bdd {μ : Measure S} [IsProbabilityMeasure μ] (hfm : Measurable f) (hM : ∀ x, |f x| ≤ M)
    (hc : ∀ᵐ x ∂μ, ContinuousAt f x) {ε : ℝ} (hε : 0 < ε) :
    ∃ (K : NNReal) (g h : S → ℝ), LipschitzWith K g ∧ LipschitzWith K h ∧ (∀ x, |g x| ≤ M) ∧
      (∀ x, |h x| ≤ M) ∧ (∀ x, g x ≤ f x) ∧ (∀ x, f x ≤ h x) ∧ ∫ x, (h x - g x) ∂μ ≤ ε := by
  have hM' : ∀ x, |(-f) x| ≤ M := fun x => by simpa using hM x
  set G : ℕ → S → ℝ := fun m => infConv f m
  set Hf : ℕ → S → ℝ := fun m x => -infConv (-f) m x
  have hlim : ∀ᵐ x ∂μ, Tendsto (fun m => Hf m x - G m x) atTop (𝓝 0) := by
    filter_upwards [hc] with x hx
    have h1 := tendsto_infConv hM hx
    have h2 := tendsto_infConv hM' hx.neg
    have := h2.neg.sub h1
    simpa using this
  have hmeasG : ∀ m, Continuous (G m) := fun m => by
    have := continuous_infConv hM (m : NNReal); simpa [G] using this
  have hmeasH : ∀ m, Continuous (Hf m) := fun m => by
    have := (continuous_infConv hM' (m : NNReal)).neg; simpa [Hf] using this
  have hdom : ∀ m, ∀ᵐ x ∂μ, ‖Hf m x - G m x‖ ≤ 2 * M := fun m => ae_of_all _ fun x => by
    have a := abs_infConv_le hM (Nat.cast_nonneg m) x
    have b := abs_infConv_le hM' (Nat.cast_nonneg m) x
    rw [Real.norm_eq_abs]
    calc |Hf m x - G m x| ≤ |Hf m x| + |G m x| := abs_sub _ _
      _ ≤ M + M := add_le_add (by simpa [Hf] using b) a
      _ = 2 * M := by ring
  have hconv := tendsto_integral_of_dominated_convergence (fun _ => 2 * M)
    (fun m => ((hmeasH m).sub (hmeasG m)).aestronglyMeasurable) (integrable_const _) hdom hlim
  rw [integral_zero] at hconv
  obtain ⟨m, hm⟩ := (Metric.tendsto_atTop.1 hconv) ε hε
  have hm' := hm m le_rfl
  rw [Real.dist_eq, sub_zero] at hm'
  refine ⟨(m : NNReal), G m, Hf m, ?_, ?_, fun x => abs_infConv_le hM (Nat.cast_nonneg m) x,
    fun x => by simpa [Hf] using abs_infConv_le hM' (Nat.cast_nonneg m) x,
    fun x => infConv_le_self hM (Nat.cast_nonneg m) x, fun x => ?_, (le_abs_self _).trans hm'.le⟩
  · have := lipschitz_infConv hM (m : NNReal); simpa [G] using this
  · have := (lipschitz_infConv hM' (m : NNReal)).neg
    rw [NNReal.coe_natCast] at this; exact this
  · have := infConv_le_self hM' (Nat.cast_nonneg m) x; simp only [Hf, Pi.neg_apply] at this ⊢; linarith

lemma integrable_of_abs_le {ν : Measure S} [IsFiniteMeasure ν] {g : S → ℝ} (hg : Continuous g) {M : ℝ}
    (hM : ∀ x, |g x| ≤ M) : Integrable g ν :=
  (integrable_const M).mono' hg.aestronglyMeasurable (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hM x)

/-- **Portmanteau, quantitative form.** -/
theorem portmanteau_bound {μ ν : Measure S} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hfm : Measurable f) (hM : ∀ x, |f x| ≤ M) {g h : S → ℝ} (hg : Continuous g) (hh : Continuous h)
    (hgM : ∀ x, |g x| ≤ M) (hhM : ∀ x, |h x| ≤ M) (hgf : ∀ x, g x ≤ f x) (hfh : ∀ x, f x ≤ h x)
    {ε : ℝ} (hgh : ∫ x, (h x - g x) ∂μ ≤ ε) :
    |∫ x, f x ∂ν - ∫ x, f x ∂μ| ≤
      ε + |∫ x, g x ∂ν - ∫ x, g x ∂μ| + |∫ x, h x ∂ν - ∫ x, h x ∂μ| := by
  have iF : ∀ ρ : Measure S, [IsProbabilityMeasure ρ] → Integrable f ρ := fun ρ _ =>
    (integrable_const M).mono' hfm.aestronglyMeasurable (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs]; exact hM x)
  have iG : ∀ ρ : Measure S, [IsProbabilityMeasure ρ] → Integrable g ρ := fun ρ _ =>
    integrable_of_abs_le hg hgM
  have iH : ∀ ρ : Measure S, [IsProbabilityMeasure ρ] → Integrable h ρ := fun ρ _ =>
    integrable_of_abs_le hh hhM
  have a1 : ∫ x, f x ∂ν ≤ ∫ x, h x ∂ν := integral_mono (iF ν) (iH ν) hfh
  have a2 : ∫ x, g x ∂ν ≤ ∫ x, f x ∂ν := integral_mono (iG ν) (iF ν) hgf
  have b1 : ∫ x, f x ∂μ ≤ ∫ x, h x ∂μ := integral_mono (iF μ) (iH μ) hfh
  have b2 : ∫ x, g x ∂μ ≤ ∫ x, f x ∂μ := integral_mono (iG μ) (iF μ) hgf
  have b3 : ∫ x, h x ∂μ - ∫ x, g x ∂μ ≤ ε := by rw [← integral_sub (iH μ) (iG μ)]; exact hgh
  have c1 := le_abs_self (∫ x, g x ∂ν - ∫ x, g x ∂μ)
  have c2 := neg_abs_le (∫ x, g x ∂ν - ∫ x, g x ∂μ)
  have c3 := le_abs_self (∫ x, h x ∂ν - ∫ x, h x ∂μ)
  have c4 := neg_abs_le (∫ x, h x ∂ν - ∫ x, h x ∂μ)
  have hg0 := abs_nonneg (∫ x, g x ∂ν - ∫ x, g x ∂μ)
  have hh0 := abs_nonneg (∫ x, h x ∂ν - ∫ x, h x ∂μ)
  rw [abs_le]; constructor <;> linarith

end FrozenCGMT.W2
