/-
**Convergence in probability of integrals against random measures** (the form of `thm:obs-w2`(i)–(ii)).

For random measures `ν n ω` on a pseudometric space `S` and a deterministic `μ`, `ConvP P ν μ f` says
`∫ f dν_n → ∫ f dμ` in probability. We prove:

* `convP_aecont`: `ConvP` for every bounded Lipschitz function implies `ConvP` for every bounded measurable `f`
  that is continuous `μ`-a.e. (portmanteau);
* `convP_quad`: `ConvP` for bounded continuous functions and for one continuous weight `w ≥ 0` implies `ConvP` for
  every continuous `f` with `|f| ≤ C w` (with `w = 1 + |a|²` this is "weak convergence plus second moments", the
  `W₂` form of `thm:obs-w2`(i), giving (ii));
* `convL1_of_convP`: for bounded `f` convergence also holds in `L¹`;
* `convP_of_unif`: `ConvP` passes to uniform limits;
* `tendsto_of_scaled_bound`: the non-asymptotic bounds of `cor:rowlaw`,
  `P(|X_n| ≥ (c + t)/s_n) ≤ a + b/t²` with `a` arbitrarily small and `s_n → ∞`, give convergence in probability.
-/
import FrozenCGMT.W2.Portmanteau

open MeasureTheory Filter Topology Set

set_option linter.unusedSectionVars false

namespace FrozenCGMT.W2

variable {S : Type*} [PseudoMetricSpace S] [MeasurableSpace S] [OpensMeasurableSpace S]
  {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]

/-- `∫ f dν_n → ∫ f dμ` in probability. -/
def ConvP (P : ∀ n, Measure (Ω n)) (ν : ∀ n, Ω n → Measure S) (μ : Measure S) (f : S → ℝ) : Prop :=
  ∀ t : ℝ, 0 < t → Tendsto (fun n => P n {ω | t ≤ |∫ x, f x ∂(ν n ω) - ∫ x, f x ∂μ|}) atTop (𝓝 0)

variable {P : ∀ n, Measure (Ω n)} {ν : ∀ n, Ω n → Measure S} {μ : Measure S}

lemma tendsto_zero_of_sub {A B C : ∀ n, Set (Ω n)} (h : ∀ n, A n ⊆ B n ∪ C n)
    (hB : Tendsto (fun n => P n (B n)) atTop (𝓝 0)) (hC : Tendsto (fun n => P n (C n)) atTop (𝓝 0)) :
    Tendsto (fun n => P n (A n)) atTop (𝓝 0) := by
  have h0 : Tendsto (fun n => P n (B n) + P n (C n)) atTop (𝓝 0) := by simpa using hB.add hC
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0 (fun _ => bot_le)
    fun n => (measure_mono (h n)).trans (measure_union_le _ _)

lemma tendsto_zero_of_sub3 {A B C D : ∀ n, Set (Ω n)} (h : ∀ n, A n ⊆ B n ∪ C n ∪ D n)
    (hB : Tendsto (fun n => P n (B n)) atTop (𝓝 0)) (hC : Tendsto (fun n => P n (C n)) atTop (𝓝 0))
    (hD : Tendsto (fun n => P n (D n)) atTop (𝓝 0)) :
    Tendsto (fun n => P n (A n)) atTop (𝓝 0) :=
  tendsto_zero_of_sub h (tendsto_zero_of_sub (fun n => subset_rfl) hB hC) hD

lemma integrable_bdd {ρ : Measure S} [IsFiniteMeasure ρ] {g : S → ℝ} (hg : AEStronglyMeasurable g ρ) {M : ℝ}
    (hM : ∀ x, |g x| ≤ M) : Integrable g ρ :=
  (integrable_const M).mono' hg (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hM x)

/-- **Portmanteau**: from bounded Lipschitz test functions to bounded `μ`-a.e. continuous ones. -/
theorem convP_aecont [IsProbabilityMeasure μ] (hν : ∀ n ω, IsProbabilityMeasure (ν n ω))
    (hLip : ∀ (K : NNReal) (g : S → ℝ) (M : ℝ), LipschitzWith K g → (∀ x, |g x| ≤ M) → ConvP P ν μ g)
    {f : S → ℝ} (hfm : Measurable f) {M : ℝ} (hM : ∀ x, |f x| ≤ M) (hc : ∀ᵐ x ∂μ, ContinuousAt f x) :
    ConvP P ν μ f := by
  intro t ht
  obtain ⟨K, g, h, hgL, hhL, hgM, hhM, hgf, hfh, hgh⟩ := approx_bdd hfm hM hc (ε := t / 3) (by linarith)
  refine tendsto_zero_of_sub (fun n => ?_) (hLip K g M hgL hgM (t / 3) (by linarith))
    (hLip K h M hhL hhM (t / 3) (by linarith))
  intro ω hω
  have := hν n ω
  have hb := portmanteau_bound (ν := ν n ω) hfm hM hgL.continuous hhL.continuous hgM hhM hgf hfh hgh
  simp only [mem_setOf_eq] at hω
  by_contra hn
  simp only [mem_union, mem_setOf_eq, not_or, not_le] at hn
  linarith [hn.1, hn.2]

/-- **Quadratic growth**: weak convergence in probability plus convergence of `∫ w`. -/
theorem convP_quad [IsProbabilityMeasure μ] (hν : ∀ n ω, IsProbabilityMeasure (ν n ω))
    (hbc : ∀ (g : S → ℝ) (M : ℝ), Continuous g → (∀ x, |g x| ≤ M) → ConvP P ν μ g)
    {w : S → ℝ} (hwc : Continuous w) (hw0 : ∀ x, 0 ≤ w x) (hwμ : Integrable w μ)
    (hwν : ∀ n ω, Integrable w (ν n ω)) (hw : ConvP P ν μ w)
    {f : S → ℝ} (hfc : Continuous f) {C : ℝ} (hC : 0 ≤ C) (hfw : ∀ x, |f x| ≤ C * w x) :
    ConvP P ν μ f := by
  intro t ht
  set mR : ℕ → S → ℝ := fun R x => min (w x) R
  set fR : ℕ → S → ℝ := fun R x => max (-(C * R)) (min (f x) (C * R))
  -- the truncation error
  have hdiff : ∀ R x, |f x - fR R x| ≤ C * (w x - mR R x) := fun R x => by
    have h1 := hfw x
    have hR : (0 : ℝ) ≤ R := Nat.cast_nonneg R
    simp only [fR, mR]
    rcases le_total (w x) R with hwR | hwR
    · rw [min_eq_left hwR, sub_self, mul_zero]
      have : |f x| ≤ C * R := h1.trans (mul_le_mul_of_nonneg_left hwR hC)
      rw [abs_le] at this
      rw [min_eq_left this.2, max_eq_right this.1, sub_self, abs_zero]
    · rw [min_eq_right hwR]
      have hCR : 0 ≤ C * R := mul_nonneg hC hR
      rw [abs_le] at h1 ⊢
      constructor
      · rcases le_total (f x) (C * R) with h2 | h2
        · rw [min_eq_left h2]
          rcases le_total (-(C * R)) (f x) with h3 | h3
          · rw [max_eq_right h3]; nlinarith
          · rw [max_eq_left h3]; nlinarith
        · rw [min_eq_right h2, max_eq_right (by linarith)]; nlinarith
      · rcases le_total (f x) (C * R) with h2 | h2
        · rw [min_eq_left h2]
          rcases le_total (-(C * R)) (f x) with h3 | h3
          · rw [max_eq_right h3]; nlinarith
          · rw [max_eq_left h3]; nlinarith
        · rw [min_eq_right h2, max_eq_right (by linarith)]; nlinarith
  have hmR0 : ∀ R x, 0 ≤ mR R x := fun R x => le_min (hw0 x) (Nat.cast_nonneg R)
  have hmRw : ∀ R x, mR R x ≤ w x := fun R x => min_le_left _ _
  have hmRc : ∀ R, Continuous (mR R) := fun R => hwc.min continuous_const
  have hfRc : ∀ R, Continuous (fR R) := fun R => continuous_const.max (hfc.min continuous_const)
  have hmRb : ∀ R x, |mR R x| ≤ R := fun R x => by
    rw [abs_of_nonneg (hmR0 R x)]; exact min_le_right _ _
  have hfRb : ∀ R x, |fR R x| ≤ C * R := fun R x => by
    have hCR : 0 ≤ C * (R : ℝ) := mul_nonneg hC (Nat.cast_nonneg R)
    rw [abs_le]; constructor
    · exact le_max_left _ _
    · exact max_le (by linarith) (min_le_right _ _)
  -- choose `R` with `2 C ∫ (w − m_R) dμ ≤ t/4`
  have hconv : Tendsto (fun R : ℕ => ∫ x, mR R x ∂μ) atTop (𝓝 (∫ x, w x ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence w (fun R => (hmRc R).aestronglyMeasurable) hwμ
      (fun R => ae_of_all _ fun x => by rw [Real.norm_eq_abs, abs_of_nonneg (hmR0 R x)]; exact hmRw R x)
      (ae_of_all _ fun x => ?_)
    obtain ⟨R₀, hR₀⟩ := exists_nat_ge (w x)
    exact tendsto_atTop_of_eventually_const (i₀ := R₀) fun R hR =>
      min_eq_left (hR₀.trans (by exact_mod_cast hR))
  obtain ⟨R, hR⟩ := (Metric.tendsto_atTop.1 hconv) (t / (8 * (C + 1))) (by positivity)
  have hER := hR R le_rfl
  rw [Real.dist_eq] at hER
  set E := ∫ x, w x ∂μ - ∫ x, mR R x ∂μ
  have hE0 : 0 ≤ E := by
    simp only [E, sub_nonneg]
    exact integral_mono (integrable_bdd (hmRc R).aestronglyMeasurable (hmRb R)) hwμ (hmRw R)
  have hEt : 2 * C * E ≤ t / 4 := by
    have h1 : E < t / (8 * (C + 1)) := by rw [abs_lt] at hER; simp only [E]; linarith [hER.1]
    have h2 : C * (t / (8 * (C + 1))) ≤ t / 8 := by
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    nlinarith
  -- the pointwise estimate
  have key : ∀ (ρ : Measure S) [IsProbabilityMeasure ρ], Integrable w ρ →
      |∫ x, f x ∂ρ - ∫ x, fR R x ∂ρ| ≤ C * (∫ x, w x ∂ρ - ∫ x, mR R x ∂ρ) := by
    intro ρ _ hwρ
    have iF : Integrable f ρ := (hwρ.const_mul C).mono' hfc.aestronglyMeasurable
      (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hfw x)
    have iFR : Integrable (fR R) ρ := integrable_bdd (hfRc R).aestronglyMeasurable (hfRb R)
    have iM : Integrable (mR R) ρ := integrable_bdd (hmRc R).aestronglyMeasurable (hmRb R)
    rw [← integral_sub iF iFR, ← integral_sub hwρ iM, ← integral_const_mul]
    refine (abs_integral_le_integral_abs).trans (integral_mono (iF.sub iFR).abs ((hwρ.sub iM).const_mul C)
      (hdiff R))
  have hbF := hbc (fR R) (C * R) (hfRc R) (hfRb R)
  have hbM := hbc (mR R) R (hmRc R) (hmRb R)
  refine tendsto_zero_of_sub3 (fun n => ?_) (hbF (t / 4) (by linarith))
    (hbM (t / (4 * (C + 1))) (by positivity)) (hw (t / (4 * (C + 1))) (by positivity))
  intro ω hω
  have := hν n ω
  simp only [mem_setOf_eq] at hω
  have k1 := key (ν n ω) (hwν n ω)
  have k2 := key μ hwμ
  set a := |∫ x, w x ∂(ν n ω) - ∫ x, w x ∂μ|
  set b := |∫ x, mR R x ∂(ν n ω) - ∫ x, mR R x ∂μ|
  set c := |∫ x, fR R x ∂(ν n ω) - ∫ x, fR R x ∂μ|
  have hbound : |∫ x, f x ∂(ν n ω) - ∫ x, f x ∂μ| ≤ c + C * (a + b + 2 * E) := by
    have e1 := le_abs_self (∫ x, w x ∂(ν n ω) - ∫ x, w x ∂μ)
    have e2 := neg_abs_le (∫ x, mR R x ∂(ν n ω) - ∫ x, mR R x ∂μ)
    have hk : C * (∫ x, w x ∂(ν n ω) - ∫ x, mR R x ∂(ν n ω)) ≤ C * (a + b + E) :=
      mul_le_mul_of_nonneg_left (by simp only [E, a, b] at *; linarith) hC
    calc |∫ x, f x ∂(ν n ω) - ∫ x, f x ∂μ| ≤ |∫ x, f x ∂(ν n ω) - ∫ x, fR R x ∂(ν n ω)| + c +
          |∫ x, f x ∂μ - ∫ x, fR R x ∂μ| := by
          have := abs_add_three (∫ x, f x ∂(ν n ω) - ∫ x, fR R x ∂(ν n ω))
            (∫ x, fR R x ∂(ν n ω) - ∫ x, fR R x ∂μ) (∫ x, fR R x ∂μ - ∫ x, f x ∂μ)
          rw [abs_sub_comm (∫ x, fR R x ∂μ)] at this
          convert this using 2; ring
      _ ≤ C * (a + b + E) + c + C * E := by
          have := k2; simp only [E] at hk ⊢; linarith
      _ = c + C * (a + b + 2 * E) := by ring
  by_contra hn
  simp only [mem_union, mem_setOf_eq, not_or, not_le] at hn
  obtain ⟨⟨hc', hb'⟩, ha'⟩ := hn
  have hCa : C * a ≤ (C + 1) * a := by nlinarith [abs_nonneg (∫ x, w x ∂(ν n ω) - ∫ x, w x ∂μ)]
  have hCb : C * b ≤ (C + 1) * b := by nlinarith [abs_nonneg (∫ x, mR R x ∂(ν n ω) - ∫ x, mR R x ∂μ)]
  have hC1 : (0 : ℝ) < C + 1 := by linarith
  have ha2 : (C + 1) * a < t / 4 := by
    have := mul_lt_mul_of_pos_left ha' hC1; rwa [mul_div_assoc', mul_comm 4, ← div_div,
      mul_div_cancel_left₀ _ hC1.ne'] at this
  have hb2 : (C + 1) * b < t / 4 := by
    have := mul_lt_mul_of_pos_left hb' hC1; rwa [mul_div_assoc', mul_comm 4, ← div_div,
      mul_div_cancel_left₀ _ hC1.ne'] at this
  nlinarith

/-- `ConvP` passes to uniform limits. -/
theorem convP_of_unif [IsProbabilityMeasure μ] (hν : ∀ n ω, IsProbabilityMeasure (ν n ω))
    {g : S → ℝ} (hg : Continuous g) {M : ℝ} (hM : ∀ x, |g x| ≤ M)
    (happ : ∀ η : ℝ, 0 < η → ∃ g' : S → ℝ, Continuous g' ∧ (∀ x, |g x - g' x| ≤ η) ∧ ConvP P ν μ g') :
    ConvP P ν μ g := by
  intro t ht
  obtain ⟨g', hg'c, hgg', hg'⟩ := happ (t / 4) (by linarith)
  refine tendsto_zero_of_sub (C := fun _ => ∅) (fun n => ?_) (hg' (t / 2) (by linarith)) (by simp)
  intro ω hω
  have := hν n ω
  simp only [mem_setOf_eq] at hω
  have hb : ∀ (ρ : Measure S) [IsProbabilityMeasure ρ], |∫ x, g x ∂ρ - ∫ x, g' x ∂ρ| ≤ t / 4 := by
    intro ρ _
    have i1 : Integrable g ρ := integrable_bdd hg.aestronglyMeasurable hM
    have i2 : Integrable g' ρ := integrable_bdd hg'c.aestronglyMeasurable (M := M + t / 4) fun x => by
      have := hgg' x; have := hM x
      calc |g' x| = |g x - (g x - g' x)| := by ring_nf
        _ ≤ |g x| + |g x - g' x| := abs_sub _ _
        _ ≤ M + t / 4 := by linarith
    rw [← integral_sub i1 i2]
    refine (abs_integral_le_integral_abs).trans ?_
    calc ∫ x, |g x - g' x| ∂ρ ≤ ∫ _x, t / 4 ∂ρ :=
          integral_mono (i1.sub i2).abs (integrable_const _) hgg'
      _ = t / 4 := by simp
  have h1 := hb (ν n ω)
  have h2 := hb μ
  left
  simp only [mem_setOf_eq]
  have := abs_add_three (∫ x, g x ∂(ν n ω) - ∫ x, g' x ∂(ν n ω)) (∫ x, g' x ∂(ν n ω) - ∫ x, g' x ∂μ)
    (∫ x, g' x ∂μ - ∫ x, g x ∂μ)
  rw [abs_sub_comm (∫ x, g' x ∂μ)] at this
  have e : ∫ x, g x ∂(ν n ω) - ∫ x, g' x ∂(ν n ω) + (∫ x, g' x ∂(ν n ω) - ∫ x, g' x ∂μ) +
      (∫ x, g' x ∂μ - ∫ x, g x ∂μ) = ∫ x, g x ∂(ν n ω) - ∫ x, g x ∂μ := by ring
  rw [e] at this
  linarith

/-- **`L¹` convergence** for bounded `f`. -/
theorem convL1_of_convP (hP : ∀ n, IsProbabilityMeasure (P n)) (hν : ∀ n ω, IsProbabilityMeasure (ν n ω))
    [IsProbabilityMeasure μ] {f : S → ℝ} (hfm : AEStronglyMeasurable f μ) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ x, |f x| ≤ M) (hfν : ∀ n ω, AEStronglyMeasurable f (ν n ω))
    (hmeas : ∀ n, Measurable fun ω => ∫ x, f x ∂(ν n ω)) (hf : ConvP P ν μ f) :
    Tendsto (fun n => ∫ ω, |∫ x, f x ∂(ν n ω) - ∫ x, f x ∂μ| ∂(P n)) atTop (𝓝 0) := by
  have hbd : ∀ (ρ : Measure S) [IsProbabilityMeasure ρ], AEStronglyMeasurable f ρ → |∫ x, f x ∂ρ| ≤ M := by
    intro ρ _ hρ
    refine (abs_integral_le_integral_abs).trans ?_
    calc ∫ x, |f x| ∂ρ ≤ ∫ _x, M ∂ρ := integral_mono (integrable_bdd hρ hM).abs (integrable_const _) hM
      _ = M := by simp
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hl := hf (ε / 2) (by linarith)
  rw [ENNReal.tendsto_nhds_zero] at hl
  obtain ⟨N, hN⟩ := eventually_atTop.1
    (hl (ENNReal.ofReal (ε / (4 * (2 * M + 1)))) (ENNReal.ofReal_pos.2 (by positivity)))
  refine ⟨N, fun n hn => ?_⟩
  have := hP n
  set X : Ω n → ℝ := fun ω => |∫ x, f x ∂(ν n ω) - ∫ x, f x ∂μ|
  set A := {ω | ε / 2 ≤ X ω}
  have hA : MeasurableSet A := measurableSet_le measurable_const ((hmeas n).sub_const _).abs
  have hXb : ∀ ω, X ω ≤ 2 * M := fun ω => by
    have := hν n ω
    have h1 := hbd (ν n ω) (hfν n ω)
    have h2 := hbd μ hfm
    exact (abs_sub _ _).trans (by linarith)
  have hX0 : ∀ ω, 0 ≤ X ω := fun ω => abs_nonneg _
  have hpt : ∀ ω, X ω ≤ ε / 2 + A.indicator (fun _ => 2 * M) ω := fun ω => by
    by_cases h : ω ∈ A
    · rw [indicator_of_mem h]; linarith [hXb ω]
    · rw [indicator_of_notMem h]; simp only [A, mem_setOf_eq, not_le] at h; linarith
  have iX : Integrable X (P n) := (integrable_const (2 * M)).mono'
    ((hmeas n).sub_const _).abs.aestronglyMeasurable
    (ae_of_all _ fun ω => by rw [Real.norm_eq_abs, abs_of_nonneg (hX0 ω)]; exact hXb ω)
  have hPA : (P n A).toReal ≤ ε / (4 * (2 * M + 1)) :=
    ENNReal.toReal_le_of_le_ofReal (by positivity) (hN n hn)
  have hint : ∫ ω, X ω ∂(P n) ≤ ε / 2 + 2 * M * (P n A).toReal := by
    calc ∫ ω, X ω ∂(P n) ≤ ∫ ω, (ε / 2 + A.indicator (fun _ => 2 * M) ω) ∂(P n) :=
          integral_mono iX ((integrable_const _).add ((integrable_const _).indicator hA)) hpt
      _ = ε / 2 + 2 * M * (P n A).toReal := by
          rw [integral_add (integrable_const _) ((integrable_const _).indicator hA), integral_indicator hA]
          simp [Measure.real, mul_comm]
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg hX0)]
  have : 2 * M * (P n A).toReal ≤ ε / 4 := by
    calc 2 * M * (P n A).toReal ≤ (2 * M + 1) * (ε / (4 * (2 * M + 1))) :=
          mul_le_mul (by linarith) hPA ENNReal.toReal_nonneg (by linarith)
      _ = ε / 4 := by field_simp
  linarith

/-- **From the non-asymptotic bounds to convergence in probability.** -/
theorem tendsto_of_scaled_bound (X : ∀ n, Ω n → ℝ) {s : ℕ → ℝ} (hs : Tendsto s atTop atTop)
    (hb : ∀ ε : ℝ, 0 < ε → ∃ c b : ℝ, ∃ a : ENNReal, a ≤ ENNReal.ofReal ε ∧
      ∀ n (t : ℝ), 0 < t → P n {ω | (c + t) / s n ≤ |X n ω|} ≤ a + ENNReal.ofReal (b / t ^ 2))
    {τ : ℝ} (hτ : 0 < τ) : Tendsto (fun n => P n {ω | τ ≤ |X n ω|}) atTop (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  rcases eq_or_ne ε ⊤ with h | h
  · simp [h]
  have hε' : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' h
  obtain ⟨c, b, a, ha, hab⟩ := hb (ε.toReal / 2) (by linarith)
  -- `t_n = τ s_n − c → ∞`
  have ht : Tendsto (fun n => τ * s n - c) atTop atTop :=
    tendsto_atTop_add_const_right _ _ (hs.const_mul_atTop hτ)
  have hbt : Tendsto (fun n => |b| / (τ * s n - c) ^ 2) atTop (𝓝 0) :=
    (tendsto_const_nhds.div_atTop ((tendsto_pow_atTop two_ne_zero).comp ht))
  filter_upwards [ht.eventually_gt_atTop 0, hs.eventually_gt_atTop 0,
    (tendsto_order.1 hbt).2 (ε.toReal / 2) (by linarith)] with n h1 h2 h3
  have e : (c + (τ * s n - c)) / s n = τ := by field_simp; ring
  have := hab n (τ * s n - c) h1
  rw [e] at this
  refine this.trans ?_
  have hb' : ENNReal.ofReal (b / (τ * s n - c) ^ 2) ≤ ENNReal.ofReal (ε.toReal / 2) := by
    refine ENNReal.ofReal_le_ofReal ?_
    have : b / (τ * s n - c) ^ 2 ≤ |b| / (τ * s n - c) ^ 2 :=
      div_le_div_of_nonneg_right (le_abs_self b) (by positivity)
    linarith
  calc a + ENNReal.ofReal (b / (τ * s n - c) ^ 2) ≤ ENNReal.ofReal (ε.toReal / 2) +
        ENNReal.ofReal (ε.toReal / 2) := add_le_add ha hb'
    _ = ENNReal.ofReal ε.toReal := by rw [← ENNReal.ofReal_add (by linarith) (by linarith)]; ring_nf
    _ = ε := ENNReal.ofReal_toReal h

end FrozenCGMT.W2
