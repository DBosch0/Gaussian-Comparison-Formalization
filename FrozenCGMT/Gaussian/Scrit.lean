/-
**`prop:Scrit`: a DMFT-checkable criterion for (S).** Let `r''` be `L₃`-Lipschitz with `−a ≤ r'' ≤ Λ`, `ρ` the
(DMFT) law of a coordinate of `w_{T₀}` and `ν = r''_# ρ`. If the empirical law of `w_{T₀}` converges weakly to `ρ` in
probability (the input supplied by `thm:nonconvex` and `thm:obs-w2` for gradient descent, which are not formalised
for GD and are a hypothesis here), then for `κ = (ϱ/δ)²` and the law `ν^♭` with distribution function
`F_♭(x) = 0` (`x < −a`), `min(1, F_ν(x + L₃δ + δ') + κ + ε')` (`x ≥ −a`),
`AO*(ν^♭) > μ` implies (S_{T₀,ϱ,μ}): with probability `→ 1`, `λ_min(Xᵀdiag(d)X + diag r''(w)) ≥ μ` for all
`‖w − w_{T₀}‖ ≤ ϱ√p` and all `d ≥ d₀` (`scrit`).

* `levy_event`: weak convergence gives `F_{w_{T₀}}(y) ≤ F_ν(y + δ') + ε'` for all `y`, with probability `→ 1`
  (continuous bumps on a finite grid).
* `ball_count`: on the ball, `F_w(y) ≤ F_{w_{T₀}}(y + L₃δ) + κ` (at most `κp` coordinates move by more than `δ`).
* `flatMeasure`: the law `ν^♭`, with `cdf ν^♭ = F_♭` (`cdf_flat`).
-/
import FrozenCGMT.Gaussian.GedgeH3

open MeasureTheory ProbabilityTheory Real Finset Matrix Filter Topology Metric

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace FrozenCGMT.Gauss

/-! ### Empirical distribution functions and bumps -/

section Emp

/-- `F_w(y) = p⁻¹ #{j : r''(w_j) ≤ y}`. -/
noncomputable def Femp (r2 : ℝ → ℝ) {p : ℕ} (w : Fin p → ℝ) (y : ℝ) : ℝ :=
  ((univ.filter fun j => r2 (w j) ≤ y).card : ℝ) / p

lemma Femp_mono (r2 : ℝ → ℝ) {p : ℕ} (w : Fin p → ℝ) : Monotone (Femp r2 w) := fun y y' h => by
  unfold Femp
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  exact_mod_cast Finset.card_le_card fun j hj => by
    simp only [Finset.mem_filter, mem_univ, true_and] at hj ⊢; linarith

lemma Femp_nonneg (r2 : ℝ → ℝ) {p : ℕ} (w : Fin p → ℝ) (y : ℝ) : 0 ≤ Femp r2 w y := by unfold Femp; positivity

lemma Femp_le_one (r2 : ℝ → ℝ) {p : ℕ} (w : Fin p → ℝ) (y : ℝ) : Femp r2 w y ≤ 1 := by
  unfold Femp
  rcases Nat.eq_zero_or_pos p with h | h
  · subst h; simp
  · rw [div_le_one (by exact_mod_cast h)]
    exact_mod_cast (Finset.card_filter_le _ _).trans (by simp)

/-- A continuous bump: `1` on `{r'' ≤ y}`, `0` on `{r'' ≥ y + δ}`. -/
noncomputable def bump (r2 : ℝ → ℝ) (y δ : ℝ) (t : ℝ) : ℝ := max 0 (min 1 (1 - (r2 t - y) / δ))

variable {r2 : ℝ → ℝ}

lemma bump_nonneg (y δ t : ℝ) : 0 ≤ bump r2 y δ t := le_max_left _ _

lemma bump_le_one (y δ t : ℝ) : bump r2 y δ t ≤ 1 := max_le zero_le_one (min_le_left _ _)

lemma bump_eq_one {y δ t : ℝ} (hδ : 0 < δ) (h : r2 t ≤ y) : bump r2 y δ t = 1 := by
  have : 1 ≤ 1 - (r2 t - y) / δ := by
    have : (r2 t - y) / δ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le
    linarith
  simp [bump, min_eq_left this]

lemma bump_eq_zero {y δ t : ℝ} (hδ : 0 < δ) (h : y + δ < r2 t) : bump r2 y δ t = 0 := by
  have : 1 - (r2 t - y) / δ ≤ 0 := by
    have : 1 ≤ (r2 t - y) / δ := by rw [le_div_iff₀ hδ]; linarith
    linarith
  simp [bump, min_eq_right (this.trans zero_le_one), max_eq_left this]

lemma continuous_bump (hr : Continuous r2) (y δ : ℝ) : Continuous (bump r2 y δ) := by
  unfold bump; fun_prop

lemma Femp_le_avg {p : ℕ} (w : Fin p → ℝ) {y δ : ℝ} (hδ : 0 < δ) :
    Femp r2 w y ≤ (p : ℝ)⁻¹ * ∑ j, bump r2 y δ (w j) := by
  unfold Femp
  rw [div_eq_inv_mul]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  split_ifs with h
  · rw [bump_eq_one hδ h]; simp
  · simp only [Nat.cast_zero]; exact bump_nonneg _ _ _

variable (ρ : Measure ℝ) [IsProbabilityMeasure ρ]

lemma integral_bump_le (hr : Continuous r2) {y δ : ℝ} (hδ : 0 < δ) :
    ∫ t, bump r2 y δ t ∂ρ ≤ cdf (ρ.map r2) (y + δ) := by
  have hs : MeasurableSet (r2 ⁻¹' Set.Iic (y + δ)) := hr.measurable measurableSet_Iic
  have h1 : ∫ t, bump r2 y δ t ∂ρ ≤ ∫ t, (r2 ⁻¹' Set.Iic (y + δ)).indicator 1 t ∂ρ := by
    refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun t => bump_nonneg _ _ _)
      ((integrable_const (1:ℝ)).indicator hs |>.congr (by rfl)) (Filter.Eventually.of_forall fun t => ?_)
    by_cases h : r2 t ≤ y + δ
    · simp only [Set.indicator, Set.mem_preimage, Set.mem_Iic, h, if_true, Pi.one_apply]
      exact bump_le_one _ _ _
    · push_neg at h
      rw [bump_eq_zero hδ h]
      exact Set.indicator_nonneg (fun _ _ => zero_le_one) _
  rw [integral_indicator_one hs] at h1
  rw [cdf_eq_real, map_measureReal_apply hr.measurable measurableSet_Iic]
  exact h1

lemma cdf_map_top {Λ : ℝ} (hΛ : ∀ t, r2 t ≤ Λ) (hr : Continuous r2) {z : ℝ} (hz : Λ ≤ z) :
    cdf (ρ.map r2) z = 1 := by
  rw [cdf_eq_real, map_measureReal_apply hr.measurable measurableSet_Iic]
  have : r2 ⁻¹' Set.Iic z = Set.univ := Set.eq_univ_of_forall fun t => (hΛ t).trans hz
  rw [this, probReal_univ]

end Emp

/-! ### The time-`T₀` event -/

section Levy

variable (ρ : Measure ℝ) [IsProbabilityMeasure ρ] {r2 : ℝ → ℝ}

/-- **Deterministic grid step**: if the bump averages are `ε'`-close to their means on the grid, then
`F_w(y) ≤ F_ν(y + δ') + ε'` for all `y`. -/
lemma levy_det (hr : Continuous r2) {a Λ δ' ε' : ℝ} (ha : ∀ t, -a ≤ r2 t) (hΛ : ∀ t, r2 t ≤ Λ) (hδ' : 0 < δ')
    (hε' : 0 < ε') {p : ℕ} (w : Fin p → ℝ)
    (hg : ∀ k : Fin (⌈(Λ + a) / (δ' / 2)⌉₊ + 1), (p : ℝ)⁻¹ * ∑ j, bump r2 (-a + k * (δ' / 2)) (δ' / 2) (w j) ≤
      ∫ t, bump r2 (-a + k * (δ' / 2)) (δ' / 2) t ∂ρ + ε') (y : ℝ) :
    Femp r2 w y ≤ cdf (ρ.map r2) (y + δ') + ε' := by
  have hc0 := cdf_nonneg (ρ.map r2) (y + δ')
  by_cases hy : y < -a
  · have : Femp r2 w y = 0 := by
      unfold Femp
      have : (univ.filter fun j => r2 (w j) ≤ y) = ∅ :=
        Finset.filter_eq_empty_iff.2 fun j _ => not_le.2 (lt_of_lt_of_le hy (ha _))
      simp [this]
    linarith
  push_neg at hy
  by_cases hyΛ : Λ ≤ y
  · rw [cdf_map_top ρ hΛ hr (by linarith)]
    linarith [Femp_le_one r2 w y]
  push_neg at hyΛ
  have hd : 0 < δ' / 2 := by positivity
  set b := (y + a) / (δ' / 2)
  have hb0 : 0 ≤ b := div_nonneg (by linarith) hd.le
  set k := ⌈b⌉₊
  have hkK : k ≤ ⌈(Λ + a) / (δ' / 2)⌉₊ := Nat.ceil_mono (div_le_div_of_nonneg_right (by linarith) hd.le)
  have hk1 : b ≤ k := Nat.le_ceil b
  have hk2 : (k : ℝ) < b + 1 := Nat.ceil_lt_add_one hb0
  set yk := -a + k * (δ' / 2)
  have hyk1 : y ≤ yk := by
    have : y + a = b * (δ' / 2) := by simp only [b]; field_simp
    simp only [yk]; nlinarith
  have hyk2 : yk < y + δ' / 2 := by
    have : y + a = b * (δ' / 2) := by simp only [b]; field_simp
    simp only [yk]; nlinarith
  have h1 := Femp_mono r2 w hyk1
  have h2 := Femp_le_avg (r2 := r2) w (y := yk) hd
  have h3 := hg ⟨k, by omega⟩
  have h4 := integral_bump_le ρ hr (y := yk) hd
  have h5 := monotone_cdf (ρ.map r2) (show yk + δ' / 2 ≤ y + δ' by linarith)
  simp only at h3
  linarith

/-- **The time-`T₀` event.** If the empirical law of `w_{T₀}` converges weakly to `ρ` in probability (tested on
continuous `[0,1]`-valued `φ`), then with probability `→ 1`, `F_{w_{T₀}}(y) ≤ F_ν(y + δ') + ε'` for all `y`. -/
theorem levy_event {Ω : ℕ → Type*} [∀ p, MeasurableSpace (Ω p)] (P : ∀ p, Measure (Ω p))
    [∀ p, IsProbabilityMeasure (P p)] (q : ℕ → ℕ) (w0 : ∀ p, Ω p → Fin (q p) → ℝ)
    (hW : ∀ φ : ℝ → ℝ, Continuous φ → (∀ t, 0 ≤ φ t ∧ φ t ≤ 1) → ∀ ε > 0,
      Tendsto (fun p => (P p).real {ω | ε < |(q p : ℝ)⁻¹ * ∑ j, φ (w0 p ω j) - ∫ t, φ t ∂ρ|}) atTop (𝓝 0))
    (hr : Continuous r2) {a Λ : ℝ} (ha : ∀ t, -a ≤ r2 t) (hΛ : ∀ t, r2 t ≤ Λ) {δ' ε' : ℝ} (hδ' : 0 < δ')
    (hε' : 0 < ε') :
    Tendsto (fun p => (P p).real {ω | ∃ y, cdf (ρ.map r2) (y + δ') + ε' < Femp r2 (w0 p ω) y}) atTop (𝓝 0) := by
  set K := ⌈(Λ + a) / (δ' / 2)⌉₊
  set φ : Fin (K + 1) → ℝ → ℝ := fun k => bump r2 (-a + k * (δ' / 2)) (δ' / 2)
  have hu := tendsto_finsetSum (univ : Finset (Fin (K + 1))) fun k _ =>
    hW (φ k) (continuous_bump hr _ _) (fun t => ⟨bump_nonneg _ _ _, bump_le_one _ _ _⟩) ε' hε'
  simp only [Finset.sum_const_zero] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
    (Filter.Eventually.of_forall fun p => measureReal_nonneg) (Filter.Eventually.of_forall fun p => ?_)
  refine (measureReal_mono ?_).trans (measureReal_iUnion_fintype_le _)
  rintro ω ⟨y, hy⟩
  by_contra hno
  simp only [Set.mem_iUnion, Set.mem_setOf_eq, not_exists, not_lt] at hno
  have := levy_det ρ hr ha hΛ (by positivity) hε' (w0 p ω)
    (fun k => by have := hno k; linarith [le_abs_self ((q p : ℝ)⁻¹ * ∑ j, φ k (w0 p ω j) - ∫ t, φ k t ∂ρ)]) y
  linarith

end Levy

/-! ### The ball -/

section Ball

variable {r2 : ℝ → ℝ}

/-- **The ball step**: if `‖w − w₀‖ ≤ ϱ√p`, then `F_w(y) ≤ F_{w₀}(y + L₃δ) + (ϱ/δ)²`. -/
lemma ball_count {p : ℕ} (hp : 0 < p) {L3 δ ϱ : ℝ} (hδ : 0 < δ) (hL3 : 0 ≤ L3)
    (hL : ∀ s t, |r2 s - r2 t| ≤ L3 * |s - t|) (w w0 : Fin p → ℝ) (hw : enrm (w - w0) ≤ ϱ * √p) (y : ℝ) :
    Femp r2 w y ≤ Femp r2 w0 (y + L3 * δ) + (ϱ / δ) ^ 2 := by
  have hp' : (0:ℝ) < p := by exact_mod_cast hp
  set A := univ.filter fun j => δ < |w j - w0 j|
  have hA : (A.card : ℝ) ≤ (ϱ / δ) ^ 2 * p := by
    have h1 : (A.card : ℝ) * δ ^ 2 ≤ ∑ j, (w j - w0 j) ^ 2 := by
      calc (A.card : ℝ) * δ ^ 2 = ∑ j ∈ A, δ ^ 2 := by simp
        _ ≤ ∑ j ∈ A, (w j - w0 j) ^ 2 := Finset.sum_le_sum fun j hj => by
            have := (Finset.mem_filter.1 hj).2
            rw [← sq_abs (w j - w0 j)]
            exact pow_le_pow_left₀ hδ.le this.le 2
        _ ≤ ∑ j, (w j - w0 j) ^ 2 := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            fun j _ _ => sq_nonneg _
    have h2 : ∑ j, (w j - w0 j) ^ 2 ≤ ϱ ^ 2 * p := by
      have e : enrm (w - w0) ^ 2 = ∑ j, (w j - w0 j) ^ 2 := by rw [enrm_sq]; rfl
      rw [← e]
      have h0 := enrm_nonneg (w - w0)
      calc enrm (w - w0) ^ 2 ≤ (ϱ * √p) ^ 2 := pow_le_pow_left₀ h0 hw 2
        _ = ϱ ^ 2 * p := by rw [mul_pow, Real.sq_sqrt hp'.le]
    rw [div_pow, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    linarith
  have hsub : (univ.filter fun j => r2 (w j) ≤ y) ⊆ (univ.filter fun j => r2 (w0 j) ≤ y + L3 * δ) ∪ A := by
    intro j hj
    simp only [Finset.mem_filter, mem_univ, true_and, Finset.mem_union, A] at hj ⊢
    by_cases hjA : δ < |w j - w0 j|
    · exact Or.inr hjA
    · left
      push_neg at hjA
      have := hL (w0 j) (w j)
      rw [abs_sub_comm (w0 j)] at this
      have h2 : L3 * |w j - w0 j| ≤ L3 * δ := mul_le_mul_of_nonneg_left hjA hL3
      linarith [le_abs_self (r2 (w0 j) - r2 (w j))]
  have hc := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  unfold Femp
  rw [div_add' _ _ _ hp'.ne', div_le_div_iff_of_pos_right hp']
  have : (((univ.filter fun j => r2 (w j) ≤ y).card : ℕ) : ℝ) ≤
      ((univ.filter fun j => r2 (w0 j) ≤ y + L3 * δ).card : ℝ) + A.card := by exact_mod_cast hc
  linarith

end Ball

/-! ### The law `ν^♭` -/

section Flat

variable (ν : Measure ℝ) [IsProbabilityMeasure ν]

/-- `F_♭(x) = 0` for `x < −a`, `min(1, F_ν(x + s) + κ)` for `x ≥ −a`. -/
noncomputable def Fflat (a s κ : ℝ) (x : ℝ) : ℝ := if x < -a then 0 else min 1 (cdf ν (x + s) + κ)

variable (a s : ℝ) {κ : ℝ} (hκ : 0 ≤ κ)
include hκ

lemma Fflat_mono : Monotone (Fflat ν a s κ) := fun x y h => by
  unfold Fflat
  by_cases hy : y < -a
  · have hx : x < -a := lt_of_le_of_lt h hy
    simp [hx, hy]
  · by_cases hx : x < -a
    · simp only [hx, hy, if_true, if_false]
      exact le_min zero_le_one (add_nonneg (cdf_nonneg _ _) hκ)
    · simp only [hx, hy, if_false]
      exact min_le_min le_rfl (by linarith [monotone_cdf ν (show x + s ≤ y + s by linarith)])

lemma Fflat_rc (x : ℝ) : ContinuousWithinAt (Fflat ν a s κ) (Set.Ici x) x := by
  by_cases hx : x < -a
  · refine (continuousAt_const (y := (0:ℝ))).continuousWithinAt.congr_of_eventuallyEq ?_ (by simp [Fflat, hx])
    filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hx)] with y hy
    simp [Fflat, show y < -a from hy]
  · push_neg at hx
    have hc : ContinuousWithinAt (fun y => min 1 (cdf ν (y + s) + κ)) (Set.Ici x) x := by
      have hf : ContinuousWithinAt (fun y : ℝ => y + s) (Set.Ici x) x :=
        (continuous_id.add continuous_const).continuousWithinAt
      have h1 : ContinuousWithinAt (fun y => cdf ν (y + s)) (Set.Ici x) x :=
        ContinuousWithinAt.comp (f := fun y : ℝ => y + s) (t := Set.Ici (x + s))
          ((cdf ν).right_continuous (x + s)) hf fun y (hy : y ∈ Set.Ici x) => by
          simp only [Set.mem_Ici] at hy ⊢; linarith
      exact continuousWithinAt_const.min (h1.add continuousWithinAt_const)
    refine hc.congr (fun y (hy : x ≤ y) => ?_) ?_
    · simp [Fflat, not_lt.2 (le_trans hx hy)]
    · simp [Fflat, not_lt.2 hx]

/-- `F_♭` as a Stieltjes function. -/
noncomputable def flatSF : StieltjesFunction ℝ where
  toFun := Fflat ν a s κ
  mono' := Fflat_mono ν a s hκ
  right_continuous' := Fflat_rc ν a s hκ

lemma flat_bot : Tendsto (flatSF ν a s hκ) atBot (𝓝 0) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Filter.eventually_lt_atBot (-a)] with x hx
  show 0 = Fflat ν a s κ x
  simp [Fflat, hx]

lemma flat_top : Tendsto (flatSF ν a s hκ) atTop (𝓝 1) := by
  have h : Tendsto (fun x => min 1 (cdf ν (x + s) + κ)) atTop (𝓝 (min 1 (1 + κ))) :=
    tendsto_const_nhds.min (((tendsto_cdf_atTop (μ := ν)).comp (tendsto_atTop_add_const_right _ s
      tendsto_id)).add tendsto_const_nhds)
  rw [min_eq_left (by linarith)] at h
  refine h.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop (-a)] with x hx
  show min 1 (cdf ν (x + s) + κ) = Fflat ν a s κ x
  simp [Fflat, not_lt.2 hx]

/-- **`ν^♭`**: `ν_{T₀}` shifted down by `s`, with the mass below `−a` and an extra top mass `κ` placed at `−a`. -/
noncomputable def flatMeasure : Measure ℝ := (flatSF ν a s hκ).measure

instance : IsProbabilityMeasure (flatMeasure ν a s hκ) :=
  StieltjesFunction.isProbabilityMeasure _ (flat_bot ν a s hκ) (flat_top ν a s hκ)

lemma cdf_flat : cdf (flatMeasure ν a s hκ) = Fflat ν a s κ := by
  have := cdf_measure_stieltjesFunction (flatSF ν a s hκ) (flat_bot ν a s hκ) (flat_top ν a s hκ)
  exact congrArg (fun f : StieltjesFunction ℝ => (f : ℝ → ℝ)) this

lemma flat_Iio : flatMeasure ν a s hκ (Set.Iio (-a)) = 0 := by
  have e : Set.Iio (-a) = ⋃ n : ℕ, Set.Iic (-a - 1 / ((n : ℝ) + 1)) := by
    ext x
    simp only [Set.mem_Iio, Set.mem_iUnion, Set.mem_Iic]
    constructor
    · intro h
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (by linarith : 0 < -a - x)
      exact ⟨n, by linarith⟩
    · rintro ⟨n, hn⟩
      have : 0 < 1 / ((n : ℝ) + 1) := by positivity
      linarith
  rw [e]
  refine measure_iUnion_null fun n => ?_
  rw [← ofReal_cdf, cdf_flat ν a _ hκ]
  have h0 : 0 < 1 / ((n : ℝ) + 1) := by positivity
  have : -a - 1 / ((n : ℝ) + 1) < -a := by linarith
  simp only [Fflat, this, ite_true, ENNReal.ofReal_zero]

lemma cdf_flat_top {Λ : ℝ} (hs : 0 ≤ s) (hΛ : cdf ν Λ = 1) (haΛ : -a ≤ Λ) :
    cdf (flatMeasure ν a s hκ) Λ = 1 := by
  rw [cdf_flat ν a _ hκ]
  have h1 : cdf ν (Λ + s) = 1 := le_antisymm (cdf_le_one _ _) (hΛ ▸ monotone_cdf ν (by linarith))
  simp only [Fflat, not_lt.2 haΛ, ite_false, h1]
  exact min_eq_left (by linarith)

end Flat

/-! ### `prop:Scrit` -/

section Main

variable (ρ : Measure ℝ) [IsProbabilityMeasure ρ]

/-- **The deterministic step of `prop:Scrit`**: the time-`T₀` event and the edge event give the Hessian bound. -/
theorem scrit_det {n p : ℕ} (hp : 0 < p) {d0 μ a Λ L3 δ δ' ε' ϱ : ℝ} (hδ : 0 < δ) (hL3 : 0 ≤ L3) {r2 : ℝ → ℝ}
    (hL : ∀ s t, |r2 s - r2 t| ≤ L3 * |s - t|) (ha : ∀ t, -a ≤ r2 t) (hΛ : ∀ t, r2 t ≤ Λ) (hε' : 0 < ε')
    (w0 : Fin p → ℝ) (hlev : ∀ y, ¬ cdf (ρ.map r2) (y + δ') + ε' < Femp r2 w0 y)
    {x : Fin (n * p + p + n + 1) → ℝ}
    (hgd : x ∉ {x | ∃ lam : Fin p → ℝ, (∀ j, lam j ≤ Λ) ∧
      Dom (flatMeasure (ρ.map r2) a (L3 * δ + δ') (by positivity : 0 ≤ (ϱ / δ) ^ 2 + ε')) lam ∧
      ∃ v : Fin p → ℝ, enrm v = 1 ∧ ∃ d : Fin n → ℝ, (∀ i, d0 ≤ d i) ∧ quadH (1 / √p) d lam x v < μ}) :
    ¬ ∃ w : Fin p → ℝ, enrm (w - w0) ≤ ϱ * √p ∧ ∃ v : Fin p → ℝ, enrm v = 1 ∧
        ∃ d : Fin n → ℝ, (∀ i, d0 ≤ d i) ∧ quadH (1 / √p) d (fun j => r2 (w j)) x v < μ := by
  set ν := ρ.map r2
  have hκ : 0 ≤ (ϱ / δ) ^ 2 + ε' := by positivity
  set νf := flatMeasure ν a (L3 * δ + δ') hκ
  rintro ⟨w, hw, v, hv, d, hd, hq⟩
  simp only [not_lt] at hlev
  have hdom : Dom νf (fun j => r2 (w j)) := fun y => by
    have hp' : (0:ℝ) < p := by exact_mod_cast hp
    rw [cdf_flat ν a _ hκ]
    by_cases hy : y < -a
    · have : (univ.filter fun j => r2 (w j) ≤ y) = ∅ :=
        Finset.filter_eq_empty_iff.2 fun j _ => not_le.2 (lt_of_lt_of_le hy (ha _))
      simp [this, Fflat, hy]
    · simp only [Fflat, hy, if_false]
      have hb := ball_count hp hδ hL3 hL w w0 hw y
      have hl := hlev (y + L3 * δ)
      have e : y + L3 * δ + δ' = y + (L3 * δ + δ') := by ring
      rw [e] at hl
      have hF : Femp r2 w y ≤ min 1 (cdf ν (y + (L3 * δ + δ')) + ((ϱ / δ) ^ 2 + ε')) :=
        le_min (Femp_le_one r2 w y) (by linarith)
      unfold Femp at hF
      rwa [div_le_iff₀ hp', mul_comm] at hF
  exact hgd ⟨fun j => r2 (w j), fun j => hΛ _, hdom, v, hv, d, hd, hq⟩

/-- **`prop:Scrit`.** Setting: `X = G/√p`, `n(p)/p → α ≥ 1`, `d₀ > 0`; `r''` continuous, `L₃`-Lipschitz, with
`−a ≤ r'' ≤ Λ`; `w_{T₀}` any function of the Gaussian vector whose empirical law converges weakly to `ρ` in
probability (`hW`); `ν = r''_# ρ`, `κ = (ϱ/δ)²`, and `ν^♭ = flatMeasure ν` with shift `L₃δ + δ'` and extra mass
`κ + ε'`. If `AO*(ν^♭) > μ` (in the form `hcov`), then with probability `→ 1`,
`vᵀ(Xᵀdiag(d)X + diag r''(w))v ≥ μ` for all `‖w − w_{T₀}‖ ≤ ϱ√p`, `d ≥ d₀`, `‖v‖ = 1`: this is (S_{T₀,ϱ,μ}). -/
theorem scrit (nseq : ℕ → ℕ) {α d0 μ a Λ L3 δ δ' ε' ϱ : ℝ} (hα : 1 ≤ α) (hd0 : 0 < d0)
    (hr : Tendsto (fun p : ℕ => (nseq p : ℝ) / p) atTop (𝓝 α))
    {r2 : ℝ → ℝ} (hrc : Continuous r2) (hL3 : 0 ≤ L3) (hL : ∀ s t, |r2 s - r2 t| ≤ L3 * |s - t|)
    (ha : ∀ t, -a ≤ r2 t) (hΛ : ∀ t, r2 t ≤ Λ)
    (w0 : ∀ p, (Fin (nseq p * p + p + nseq p + 1) → ℝ) → Fin p → ℝ)
    (hW : ∀ φ : ℝ → ℝ, Continuous φ → (∀ t, 0 ≤ φ t ∧ φ t ≤ 1) → ∀ ε > 0,
      Tendsto (fun p => (gaussPi (nseq p * p + p + nseq p + 1)).real
        {x | ε < |(p : ℝ)⁻¹ * ∑ j, φ (w0 p x j) - ∫ t, φ t ∂ρ|}) atTop (𝓝 0))
    (hδ : 0 < δ) (hδ' : 0 < δ') (hε' : 0 < ε')
    (hcov : ∀ τ ∈ Set.Icc (0:ℝ) 1, ∃ θ, a < θ ∧ μ < d0 * (√α - τ) ^ 2 +
      τ ^ 2 / Mcoup (flatMeasure (ρ.map r2) a (L3 * δ + δ') (by positivity : 0 ≤ (ϱ / δ) ^ 2 + ε')) θ - θ) :
    Tendsto (fun p => (gaussPi (nseq p * p + p + nseq p + 1)).real
      {x | ∃ w : Fin p → ℝ, enrm (w - w0 p x) ≤ ϱ * √p ∧ ∃ v : Fin p → ℝ, enrm v = 1 ∧
        ∃ d : Fin (nseq p) → ℝ, (∀ i, d0 ≤ d i) ∧ quadH (1 / √p) d (fun j => r2 (w j)) x v < μ}) atTop (𝓝 0) := by
  set ν := ρ.map r2
  have hκ : 0 ≤ (ϱ / δ) ^ 2 + ε' := by positivity
  set νf := flatMeasure ν a (L3 * δ + δ') hκ
  have hνΛ : cdf ν Λ = 1 := cdf_map_top ρ hΛ hrc le_rfl
  have haΛ : -a ≤ Λ := (ha 0).trans (hΛ 0)
  have hm : νf (Set.Iio (-a)) = 0 := flat_Iio ν a _ hκ
  have hΛf : cdf νf Λ = 1 := cdf_flat_top ν a _ hκ (by positivity) hνΛ haΛ
  have hcov' : ∀ τ ∈ Set.Icc (0:ℝ) 1, ∃ θ, -(-a) < θ ∧ μ < d0 * (√α - τ) ^ 2 + τ ^ 2 / Mcoup νf θ - θ :=
    fun τ hτ => by obtain ⟨θ, h1, h2⟩ := hcov τ hτ; exact ⟨θ, by linarith, h2⟩
  have hG := gedge_full νf nseq hα hd0 hm hΛf hcov' hr
  have hLv := levy_event ρ (fun p => gaussPi (nseq p * p + p + nseq p + 1)) (fun p => p) w0 hW hrc ha hΛ hδ' hε'
  have hsum := hLv.add hG
  rw [zero_add] at hsum
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
    (Filter.Eventually.of_forall fun p => measureReal_nonneg) ?_
  filter_upwards [Filter.eventually_gt_atTop 0] with p hp
  refine (measureReal_mono ?_).trans (measureReal_union_le _ _)
  rintro x hx
  by_contra hno
  simp only [Set.mem_union, not_or] at hno
  exact scrit_det ρ hp hδ hL3 hL ha hΛ hε' (w0 p x) (not_exists.1 hno.1) hno.2 hx

end Main

end FrozenCGMT.Gauss
