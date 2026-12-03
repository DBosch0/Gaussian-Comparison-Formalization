/-
**`lem:gedge`, the remaining steps**: dominance and order statistics, removal of the `u`-radius condition,
reduction of the auxiliary problem to the scalar function `H_p(τ, θ)`, and the limit `p → ∞`.

* `dom_perm`: if the empirical law of `λ ∈ ℝ^p` stochastically dominates `ν`
  (`#{j : λ_j ≤ x} ≤ p F_ν(x)` for all `x`), there is a permutation `σ` with `λ_j ≥ q_{σ j}`, where
  `q_i = F_ν^{-1}((i + ½)/p)` (`qν`, `i = 0, …, p−1`).
* `gedge_gordon'`: `gedge_gordon` without the radius event (let `ρ → ∞`).
* `ao_reduce`: on the auxiliary side, `aoBound ≥ H_p(τ, θ) = d₀((a_p − τ)₊)² + τ²/M_p^cm(θ) − θ`, with `τ ∈ [0, ‖g‖/√p]`,
  `a_p = ‖h‖/√p` and `M_p^cm(θ) = p⁻¹ Σ_i g_{↓i}²/(q_i + θ)` the counter-monotone sum.
* `gedge_limit`: the limit `p → ∞`.
-/
import FrozenCGMT.Gaussian.Gedge
import FrozenCGMT.Gaussian.Poincare

open MeasureTheory ProbabilityTheory Real Finset Matrix Filter Topology Metric

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace FrozenCGMT.Gauss

section OrderStat

variable (ν : Measure ℝ) [IsProbabilityMeasure ν] {p : ℕ}

/-- The quantiles `q_i = inf {y : F_ν(y) ≥ (i + ½)/p}`, `i = 0, …, p − 1`. -/
noncomputable def qν (p : ℕ) (i : Fin p) : ℝ := sInf {y | ((i : ℝ) + 1 / 2) / p ≤ cdf ν y}

/-- The empirical law of `λ` stochastically dominates `ν`: `#{j : λ_j ≤ x} ≤ p F_ν(x)`. -/
def Dom (lam : Fin p → ℝ) : Prop := ∀ x, ((univ.filter fun j => lam j ≤ x).card : ℝ) ≤ p * cdf ν x

lemma thr_pos (i : Fin p) : 0 < ((i : ℝ) + 1 / 2) / p := by
  have : 0 < p := Fin.pos i
  positivity

lemma thr_lt_one (i : Fin p) : ((i : ℝ) + 1 / 2) / p < 1 := by
  have hp : (0:ℝ) < p := by exact_mod_cast Fin.pos i
  rw [div_lt_one hp]
  have : (i : ℝ) + 1 ≤ p := by exact_mod_cast i.isLt
  linarith

lemma qset_bdd (i : Fin p) : BddBelow {y | ((i : ℝ) + 1 / 2) / p ≤ cdf ν y} := by
  obtain ⟨y0, hy0⟩ := Filter.eventually_atBot.1
    ((tendsto_cdf_atBot (μ := ν)).eventually (Iio_mem_nhds (thr_pos i)))
  refine ⟨y0, fun y hy => ?_⟩
  by_contra h
  push_neg at h
  have := hy0 y h.le
  exact absurd hy (not_le.2 this)

lemma qset_nonempty (i : Fin p) : {y | ((i : ℝ) + 1 / 2) / p ≤ cdf ν y}.Nonempty := by
  obtain ⟨y0, hy0⟩ := Filter.eventually_atTop.1
    ((tendsto_cdf_atTop (μ := ν)).eventually (Ioi_mem_nhds (thr_lt_one i)))
  exact ⟨y0, (hy0 y0 le_rfl).le⟩

lemma qν_le (i : Fin p) {y : ℝ} (hy : ((i : ℝ) + 1 / 2) / p ≤ cdf ν y) : qν ν p i ≤ y :=
  csInf_le (qset_bdd ν i) hy

lemma qν_mono : Monotone (qν ν p) := fun i i' h =>
  csInf_le_csInf (qset_bdd ν i) (qset_nonempty ν i') fun y hy => by
    have : ((i : ℝ) + 1 / 2) / p ≤ ((i' : ℝ) + 1 / 2) / p := by
      have hp : (0:ℝ) ≤ p := Nat.cast_nonneg _
      gcongr; exact_mod_cast h
    exact this.trans hy

lemma le_qν {m : ℝ} (hm : ν (Set.Iio m) = 0) (i : Fin p) : m ≤ qν ν p i := by
  refine le_csInf (qset_nonempty ν i) fun y hy => ?_
  by_contra h
  push_neg at h
  have h0 : cdf ν y = 0 := by
    rw [cdf_eq_real, measureReal_def]
    have : ν (Set.Iic y) = 0 := measure_mono_null (Set.Iic_subset_Iio.2 h) hm
    simp [this]
  have := thr_pos (p := p) i
  rw [Set.mem_setOf_eq, h0] at hy
  linarith

lemma qν_le_top {Λ : ℝ} (hΛ : cdf ν Λ = 1) (i : Fin p) : qν ν p i ≤ Λ :=
  qν_le ν i (by rw [hΛ]; exact (thr_lt_one i).le)

/-- **Dominance gives the order statistics**: there is `σ` with `q_{σ j} ≤ λ_j`. -/
lemma dom_perm {lam : Fin p → ℝ} (hd : Dom ν lam) : ∃ σ : Equiv.Perm (Fin p), ∀ j, qν ν p (σ j) ≤ lam j := by
  refine ⟨(Tuple.sort lam)⁻¹, fun j => qν_le ν _ ?_⟩
  set i := (Tuple.sort lam)⁻¹ j
  have hj : Tuple.sort lam i = j := by simp [i]
  have hsub : (Finset.Iic i).image (Tuple.sort lam) ⊆ univ.filter fun k => lam k ≤ lam j := by
    intro k hk
    obtain ⟨i', hi', rfl⟩ := Finset.mem_image.1 hk
    simp only [Finset.mem_filter, mem_univ, true_and]
    rw [← hj]
    exact Tuple.monotone_sort lam (Finset.mem_Iic.1 hi')
  have hcard : ((i : ℕ) + 1 : ℝ) ≤ p * cdf ν (lam j) := by
    have h1 := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ (Tuple.sort lam).injective, Fin.card_Iic] at h1
    exact le_trans (by exact_mod_cast h1) (hd (lam j))
  have hp : (0:ℝ) < p := by exact_mod_cast Fin.pos j
  rw [div_le_iff₀ hp]
  linarith

end OrderStat

/-! ### The index set `S_w = {‖v‖ = 1} × D_p` -/

section IndexSet

variable (ν : Measure ℝ) [IsProbabilityMeasure ν] {p : ℕ}

/-- The unit sphere. -/
def Sph (p : ℕ) : Set (Fin p → ℝ) := {v | enrm v = 1}

/-- `D_p = {λ ≤ Λ : ∃ σ, λ_j ≥ q_{σ j}}`, a compact set containing every `λ ≤ Λ` that dominates `ν`. -/
def Dp (p : ℕ) (Λ : ℝ) : Set (Fin p → ℝ) :=
  {lam | (∀ j, lam j ≤ Λ) ∧ ∃ σ : Equiv.Perm (Fin p), ∀ j, qν ν p (σ j) ≤ lam j}

lemma isCompact_Sph : IsCompact (Sph p) := by
  refine Metric.isCompact_of_isClosed_isBounded (isClosed_eq continuous_enrm continuous_const) ?_
  refine (Metric.isBounded_closedBall (x := (0 : Fin p → ℝ)) (r := 1)).subset fun v hv => ?_
  rw [Metric.mem_closedBall, dist_zero_right]
  refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => ?_
  rw [Real.norm_eq_abs]
  exact (abs_le_enrm v i).trans (le_of_eq hv)

lemma isCompact_Dp {m Λ : ℝ} (hm : ν (Set.Iio m) = 0) : IsCompact (Dp ν p Λ) := by
  refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
  · have : Dp ν p Λ = (⋂ j, {lam : Fin p → ℝ | lam j ≤ Λ}) ∩
        ⋃ σ : Equiv.Perm (Fin p), ⋂ j, {lam : Fin p → ℝ | qν ν p (σ j) ≤ lam j} := by
      ext lam; simp [Dp]
    rw [this]
    exact (isClosed_iInter fun j => isClosed_le (continuous_apply j) continuous_const).inter
      (isClosed_iUnion_of_finite fun σ => isClosed_iInter fun j => isClosed_le continuous_const (continuous_apply j))
  · refine (Metric.isBounded_closedBall (x := (0 : Fin p → ℝ)) (r := max |m| |Λ|)).subset fun lam hl => ?_
    rw [Metric.mem_closedBall, dist_zero_right]
    refine (pi_norm_le_iff_of_nonneg (le_max_of_le_left (abs_nonneg _))).2 fun j => ?_
    obtain ⟨h1, σ, h2⟩ := hl
    have h3 := (le_qν ν hm (σ j)).trans (h2 j)
    rw [Real.norm_eq_abs, abs_le]
    constructor
    · linarith [neg_abs_le m, le_max_left |m| |Λ|]
    · linarith [h1 j, le_abs_self Λ, le_max_right |m| |Λ|]

lemma Sw_nonempty [NeZero p] {Λ : ℝ} (hΛ : cdf ν Λ = 1) : (Sph p ×ˢ Dp ν p Λ).Nonempty := by
  refine ⟨(Pi.single 0 1, fun _ => Λ), ?_, fun _ => le_rfl, 1, fun j => qν_le_top ν hΛ _⟩
  show enrm _ = 1
  unfold enrm; simp [Pi.single_apply, apply_ite (fun t : ℝ => t ^ 2)]

end IndexSet

/-! ### Removing the radius condition -/

section Radius

variable {n p : ℕ}

lemma continuous_gB : Continuous (gB n (p := p)) := continuous_pi fun j => continuous_apply _
lemma continuous_hB : Continuous (hB (n := n) p) := continuous_pi fun i => continuous_apply _

/-- `gedge_gordon` with the radius event removed (`ρ → ∞`). -/
theorem gedge_gordon' [NeZero n] {s d0 ε c : ℝ} (hs : 0 < s) (hd0 : 0 < d0) (hε : 0 < ε)
    {Sw : Set ((Fin p → ℝ) × (Fin p → ℝ))} (hSw : IsCompact Sw) (hw0 : Sw.Nonempty)
    (hunit : ∀ w ∈ Sw, enrm w.1 = 1) :
    (gaussPi (n * p + p + n + 1)).real
        {x | ∃ w ∈ Sw, ∃ d : Fin n → ℝ, (∀ i, d0 ≤ d i) ∧ quadH s d w.2 x w.1 < c} ≤
      2 * (gaussPi (n * p + p + n + 1)).real
        {x | ∃ w ∈ Sw, ∀ θ, (∀ j, 0 < w.2 j + θ) → aoBound (d0 * s ^ 2) x w θ ≤ c + ε} := by
  set μ := gaussPi (n * p + p + n + 1)
  set Y : ℕ → Set (Fin (n * p + p + n + 1) → ℝ) :=
    fun k => {x | (k : ℝ) < 2 * (d0 * s ^ 2) * (enrm (gB n x) + enrm (hB p x))}
  set E := {x | ∃ w ∈ Sw, ∀ θ, (∀ j, 0 < w.2 j + θ) → aoBound (d0 * s ^ 2) x w θ ≤ c + ε}
  have key : ∀ k : ℕ, μ.real {x | ∃ w ∈ Sw, ∃ d : Fin n → ℝ, (∀ i, d0 ≤ d i) ∧ quadH s d w.2 x w.1 < c} ≤
      2 * (μ.real (Y k) + μ.real E) := fun k => by
    refine (gedge_gordon hs hd0 (Nat.cast_nonneg k) hε hSw hw0 hunit).trans ?_
    refine mul_le_mul_of_nonneg_left ((measureReal_mono fun x hx => hx).trans ?_) (by norm_num)
    exact measureReal_union_le (Y k) E
  have hYc : ∀ k, MeasurableSet (Y k) := fun k =>
    measurableSet_lt measurable_const (by
      exact (continuous_const.mul ((continuous_enrm.comp continuous_gB).add
        (continuous_enrm.comp continuous_hB))).measurable)
  have hYa : Antitone Y := fun k k' h x (hx : (k' : ℝ) < _) =>
    show (k : ℝ) < _ from lt_of_le_of_lt (by exact_mod_cast h) hx
  have hY0 : ⋂ k, Y k = ∅ := by
    ext x
    simp only [Set.mem_iInter, Set.mem_empty_iff_false, iff_false, not_forall]
    obtain ⟨k, hk⟩ := exists_nat_gt (2 * (d0 * s ^ 2) * (enrm (gB n x) + enrm (hB p x)))
    exact ⟨k, fun h => lt_asymm h hk⟩
  have tY : Tendsto (fun k => μ.real (Y k)) atTop (𝓝 0) := by
    have := (ENNReal.tendsto_toReal (measure_ne_top μ _)).comp
      (tendsto_measure_iInter_atTop (fun k => (hYc k).nullMeasurableSet) hYa ⟨0, measure_ne_top μ _⟩)
    rw [hY0, measure_empty, ENNReal.toReal_zero] at this
    exact this
  have hlim : Tendsto (fun k => 2 * (μ.real (Y k) + μ.real E)) atTop (𝓝 (2 * (0 + μ.real E))) :=
    (tY.add tendsto_const_nhds).const_mul 2
  rw [zero_add] at hlim
  exact le_of_tendsto_of_tendsto' tendsto_const_nhds hlim key

end Radius

/-! ### Reduction of the auxiliary problem to `H_p(τ, θ)` -/

section Reduce

variable (ν : Measure ℝ) [IsProbabilityMeasure ν] {n p : ℕ}

/-- The sorting permutation of `g²` in decreasing order: `g_{τ⁻¹ i}² = g_{↓i}²`. -/
noncomputable def τg (g : Fin p → ℝ) : Equiv.Perm (Fin p) := (Tuple.sort fun j => -(g j ^ 2))⁻¹

/-- The counter-monotone sum `M_p^cm(θ) = p⁻¹ Σ_i g_{↓i}²/(q_i + θ)`. -/
noncomputable def Mcm (p : ℕ) (θ : ℝ) (g : Fin p → ℝ) : ℝ :=
  (1 / (p : ℝ)) * ∑ j, g j ^ 2 / (qν ν p (τg g j) + θ)

/-- `H_p(τ, θ) = d₀ ((a − τ)₊)² + τ²/M − θ`. -/
noncomputable def Hp (d0 a M τ θ : ℝ) : ℝ := d0 * max (a - τ) 0 ^ 2 + τ ^ 2 / M - θ

lemma monovary_cm {m θ : ℝ} (hm : ν (Set.Iio m) = 0) (hθ : -m < θ) (g : Fin p → ℝ) :
    Monovary (fun j => g j ^ 2) fun j => 1 / (qν ν p (τg g j) + θ) := by
  intro i j hij
  have hpos : ∀ k, 0 < qν ν p k + θ := fun k => by linarith [le_qν ν hm k]
  have h1 : qν ν p (τg g j) < qν ν p (τg g i) := by
    rw [one_div_lt_one_div (hpos _) (hpos _)] at hij; linarith
  have h2 : τg g j < τg g i := by
    by_contra h; push_neg at h; exact absurd (qν_mono ν h) (not_le.2 h1)
  have h3 := Tuple.monotone_sort (fun j => -(g j ^ 2)) h2.le
  have e : ∀ k, Tuple.sort (fun j => -(g j ^ 2)) ((Tuple.sort fun j => -(g j ^ 2))⁻¹ k) = k := fun k => by simp
  simp only [Function.comp, τg, e] at h3
  linarith

lemma Mcm_nonneg {m θ : ℝ} (hm : ν (Set.Iio m) = 0) (hθ : -m < θ) (g : Fin p → ℝ) : 0 ≤ Mcm ν p θ g :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ =>
    div_nonneg (sq_nonneg _) (by linarith [le_qν ν hm (τg g j)]))

/-- **Reduction**: `aoBound ≥ H_p(−gᵀv/√p, θ)` for `w = (v, λ) ∈ S_w`, `θ > −m`. -/
lemma ao_reduce {m Λ d0 θ : ℝ} (hp : 0 < p) (hm : ν (Set.Iio m) = 0) (hθ : -m < θ)
    (x : Fin (n * p + p + n + 1) → ℝ) {w : (Fin p → ℝ) × (Fin p → ℝ)} (hw : w.2 ∈ Dp ν p Λ) :
    Hp d0 (enrm (hB p x) / √p) (Mcm ν p θ (gB n x)) (-(∑ j, gB n x j * w.1 j) / √p) θ ≤
      aoBound (d0 * (1 / √p) ^ 2) x w θ := by
  obtain ⟨-, σ, hσ⟩ := hw
  set g := gB n x
  have hadm : ∀ j, 0 < w.2 j + θ := fun j => by linarith [le_qν ν hm (σ j), hσ j]
  have hq : ∀ i, 0 < qν ν p i + θ := fun i => by linarith [le_qν ν hm i]
  have hr := rearr_le (fun j => g j ^ 2) (qν ν p) w.2 (fun j => sq_nonneg _) hq σ (τg g) hσ
    (monovary_cm ν hm hθ g)
  have hp' : (0:ℝ) < p := by exact_mod_cast hp
  have hpM : ∑ j, g j ^ 2 / (qν ν p (τg g j) + θ) = p * Mcm ν p θ g := by
    unfold Mcm; field_simp
  have hge := aoBound_ge (a := d0 * (1 / √p) ^ 2) x w hadm (hr.trans (le_of_eq hpM))
  refine le_trans (le_of_eq ?_) hge
  have hs : (√p) ^ 2 = p := Real.sq_sqrt hp'.le
  have hs0 : 0 < √p := Real.sqrt_pos.2 hp'
  unfold Hp
  have e1 : max (enrm (hB p x) / √p - -(∑ j, g j * w.1 j) / √p) 0 =
      max (enrm (hB p x) + ∑ j, g j * w.1 j) 0 / √p := by
    rw [← max_div_div_right hs0.le, zero_div]; congr 1; ring
  rw [e1, div_pow, hs]
  rw [neg_div, neg_sq, div_pow, hs, div_div]
  field_simp
  simp only [hs]
  ring

lemma Hp_mono_neg {d0 a M τ θ : ℝ} (hd0 : 0 ≤ d0) (ha : 0 ≤ a) (hM : 0 ≤ M) (hτ : τ ≤ 0) :
    Hp d0 a M 0 θ ≤ Hp d0 a M τ θ := by
  unfold Hp
  have h1 : max (a - 0) 0 ^ 2 ≤ max (a - τ) 0 ^ 2 :=
    pow_le_pow_left₀ (le_max_right _ _) (max_le_max (by linarith) le_rfl) 2
  have h2 : 0 ≤ τ ^ 2 / M := div_nonneg (sq_nonneg _) hM
  have h3 : (0:ℝ) ^ 2 / M = 0 := by simp
  rw [h3]
  nlinarith [mul_le_mul_of_nonneg_left h1 hd0]

/-- **The auxiliary event reduces to `H_p`**: if some `(v, λ) ∈ S_w` has `aoBound ≤ c + ε` for all admissible `θ`,
then some `τ ∈ [0, ‖g‖/√p]` has `H_p(τ, θ) ≤ c + ε` for all `θ ∈ Θ`, for any finite `Θ ⊂ (−m, ∞)`. -/
lemma ao_event {m Λ d0 ε c : ℝ} (hp : 0 < p) (hd0 : 0 ≤ d0) (hm : ν (Set.Iio m) = 0) (Θ : Finset ℝ)
    (hΘ : ∀ θ ∈ Θ, -m < θ) (x : Fin (n * p + p + n + 1) → ℝ)
    (hx : ∃ w ∈ Sph p ×ˢ Dp ν p Λ, ∀ θ, (∀ j, 0 < w.2 j + θ) → aoBound (d0 * (1 / √p) ^ 2) x w θ ≤ c + ε) :
    ∃ τ, 0 ≤ τ ∧ τ ≤ enrm (gB n x) / √p ∧
      ∀ θ ∈ Θ, Hp d0 (enrm (hB p x) / √p) (Mcm ν p θ (gB n x)) τ θ ≤ c + ε := by
  obtain ⟨w, ⟨hv, hl⟩, hw⟩ := hx
  set τw := -(∑ j, gB n x j * w.1 j) / √p
  have hp' : (0:ℝ) < p := by exact_mod_cast hp
  have hs0 : 0 < √p := Real.sqrt_pos.2 hp'
  have hb : ∀ θ ∈ Θ, Hp d0 (enrm (hB p x) / √p) (Mcm ν p θ (gB n x)) τw θ ≤ c + ε := fun θ hθ => by
    obtain ⟨-, σ, hσ⟩ := id hl
    have hadm : ∀ j, 0 < w.2 j + θ := fun j => by linarith [le_qν ν hm (σ j), hσ j, hΘ θ hθ]
    exact (ao_reduce ν hp hm (hΘ θ hθ) x hl).trans (hw θ hadm)
  have hτw : τw ≤ enrm (gB n x) / √p := by
    have := inner_le_enrm (fun j => -gB n x j) w.1
    have e : enrm (fun j => -gB n x j) = enrm (gB n x) := by unfold enrm; simp
    rw [e, show enrm w.1 = 1 from hv, mul_one] at this
    simp only [neg_mul, Finset.sum_neg_distrib] at this
    exact div_le_div_of_nonneg_right this hs0.le
  by_cases h0 : 0 ≤ τw
  · exact ⟨τw, h0, hτw, hb⟩
  · push_neg at h0
    refine ⟨0, le_rfl, div_nonneg (enrm_nonneg _) hs0.le, fun θ hθ => ?_⟩
    exact (Hp_mono_neg hd0 (div_nonneg (enrm_nonneg _) hs0.le) (Mcm_nonneg ν hm (hΘ θ hθ) _) h0.le).trans
      (hb θ hθ)

end Reduce

/-! ### Deterministic analysis of the limit -/

section Limit

/-- The limit objective `f(τ, θ) = d₀((√α − τ)₊)² + τ²/M(θ) − θ`. -/
noncomputable def fLim (d0 α : ℝ) (M : ℝ → ℝ) (τ θ : ℝ) : ℝ := d0 * max (√α - τ) 0 ^ 2 + τ ^ 2 / M θ - θ

lemma continuous_fLim (d0 α : ℝ) (M : ℝ → ℝ) (θ : ℝ) : Continuous fun τ => fLim d0 α M τ θ := by
  unfold fLim; fun_prop

/-- **Compactness with a margin** (replaces the finite-intersection argument): if every `τ ∈ [0,1]` has some
`θ > −m` with `f(τ, θ) > c`, then a finite `Θ ⊂ (−m, ∞)`, `η > 0` and `δ₁ ∈ (0, 1]` give
`max_{θ ∈ Θ} f(τ, θ) > c + η` for all `τ ∈ [0, 1 + δ₁]`. -/
lemma finite_margin {d0 α m c : ℝ} (M : ℝ → ℝ)
    (hcov : ∀ τ ∈ Set.Icc (0:ℝ) 1, ∃ θ, -m < θ ∧ c < fLim d0 α M τ θ) :
    ∃ Θ : Finset ℝ, (∀ θ ∈ Θ, -m < θ) ∧ ∃ η > 0, ∃ δ1 > 0, δ1 ≤ 1 ∧
      ∀ τ ∈ Set.Icc (0:ℝ) (1 + δ1), ∃ θ ∈ Θ, c + η < fLim d0 α M τ θ := by
  let U : {θ : ℝ // -m < θ} → Set ℝ := fun θ => {τ | c < fLim d0 α M τ θ}
  have hU : ∀ θ, IsOpen (U θ) := fun θ => isOpen_lt continuous_const (continuous_fLim d0 α M θ)
  have hcover : Set.Icc (0:ℝ) 1 ⊆ ⋃ θ, U θ := fun τ hτ => by
    obtain ⟨θ, hθ, h⟩ := hcov τ hτ
    exact Set.mem_iUnion.2 ⟨⟨θ, hθ⟩, h⟩
  obtain ⟨t, ht⟩ := isCompact_Icc.elim_finite_subcover U hU hcover
  set Θ := t.map (Function.Embedding.subtype _)
  have hΘ : ∀ θ ∈ Θ, -m < θ := fun θ h => by
    obtain ⟨θ', _, rfl⟩ := Finset.mem_map.1 h; exact θ'.2
  have hne : Θ.Nonempty := by
    obtain ⟨θ', h1, _⟩ := Set.mem_iUnion₂.1 (ht (Set.left_mem_Icc.2 zero_le_one))
    exact ⟨θ'.1, Finset.mem_map.2 ⟨θ', h1, rfl⟩⟩
  set φ : ℝ → ℝ := fun τ => Θ.sup' hne fun θ => fLim d0 α M τ θ
  have hφc : Continuous φ := Continuous.finset_sup'_apply hne fun θ _ => continuous_fLim d0 α M θ
  have hφ : ∀ τ ∈ Set.Icc (0:ℝ) 1, c < φ τ := fun τ hτ => by
    obtain ⟨θ', h1, h2⟩ := Set.mem_iUnion₂.1 (ht hτ)
    exact lt_of_lt_of_le h2 (Finset.le_sup' (fun θ => fLim d0 α M τ θ) (Finset.mem_map.2 ⟨θ', h1, rfl⟩))
  obtain ⟨τ0, hτ0, hmin⟩ := isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.2 zero_le_one) hφc.continuousOn
  set η := (φ τ0 - c) / 2
  have hc0 := hφ τ0 hτ0
  have hη : 0 < η := by show 0 < (φ τ0 - c) / 2; linarith
  have h1 : c + η < φ 1 := by
    have h2 : φ τ0 ≤ φ 1 := hmin (Set.right_mem_Icc.2 zero_le_one)
    show c + (φ τ0 - c) / 2 < φ 1; linarith
  obtain ⟨δ, hδ, hδc⟩ := Metric.continuous_iff.1 hφc 1 (φ 1 - (c + η)) (by linarith)
  refine ⟨Θ, hΘ, η, hη, min (δ / 2) 1, by positivity, min_le_right _ _, fun τ hτ => ?_⟩
  have hφτ : c + η < φ τ := by
    by_cases h : τ ≤ 1
    · have h2 : φ τ0 ≤ φ τ := hmin ⟨hτ.1, h⟩
      show c + (φ τ0 - c) / 2 < φ τ; linarith
    · push_neg at h
      have hd : dist τ 1 < δ := by
        rw [Real.dist_eq, abs_of_pos (by linarith)]
        linarith [hτ.2, min_le_left (δ / 2) 1]
      have := hδc τ hd
      rw [Real.dist_eq] at this
      linarith [neg_abs_le (φ τ - φ 1)]
  obtain ⟨θ, hθ, heq⟩ := Finset.exists_mem_eq_sup' hne fun θ => fLim d0 α M τ θ
  exact ⟨θ, hθ, by simp only [φ] at hφτ; rw [heq] at hφτ; exact hφτ⟩

/-- **Perturbation**: `H_p ≥ f − δ(2d₀√α + 4/M²)` for `τ ∈ [0, 2]`, `|a − √α| ≤ δ` and `0 ≤ M_p ≤ M + δ`. -/
lemma Hp_ge {d0 α a Mp τ θ δ : ℝ} (M : ℝ → ℝ) (hd0 : 0 ≤ d0) (hMθ : 0 < M θ) (hτ0 : 0 ≤ τ) (hτ2 : τ ≤ 2)
    (hδ : 0 ≤ δ) (ha : |a - √α| ≤ δ) (hMp0 : 0 ≤ Mp) (hMp : Mp ≤ M θ + δ) (hz : Mp = 0 → τ = 0) :
    fLim d0 α M τ θ - δ * (2 * d0 * √α + 4 / M θ ^ 2) ≤ Hp d0 a Mp τ θ := by
  unfold fLim Hp
  set A := max (a - τ) 0
  set B := max (√α - τ) 0
  have hsα := Real.sqrt_nonneg α
  have hB0 : 0 ≤ B := le_max_right _ _
  have hBα : B ≤ √α := max_le (by linarith) hsα
  have hA : B - δ ≤ A := by
    have : √α - τ - δ ≤ a - τ := by linarith [(abs_le.1 ha).1]
    calc B - δ = max (√α - τ - δ) (-δ) := by simp only [B]; rw [← max_sub_sub_right, zero_sub]
      _ ≤ max (a - τ) 0 := max_le_max this (by linarith)
  have hA0 : 0 ≤ A := le_max_right _ _
  have hsq : B ^ 2 - 2 * √α * δ ≤ A ^ 2 := by
    rcases le_total B δ with h | h
    · nlinarith
    · nlinarith
  have hq : τ ^ 2 / M θ - 4 * δ / M θ ^ 2 ≤ τ ^ 2 / Mp := by
    rcases hMp0.eq_or_lt with h0 | hpos
    · have hτ' := hz h0.symm
      have : 0 ≤ 4 * δ / M θ ^ 2 := by positivity
      rw [hτ']; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div]; linarith
    · have h1 : τ ^ 2 / (M θ + δ) ≤ τ ^ 2 / Mp := div_le_div_of_nonneg_left (sq_nonneg _) hpos hMp
      have h2 : τ ^ 2 / M θ - τ ^ 2 / (M θ + δ) ≤ 4 * δ / M θ ^ 2 := by
        have hMδ : 0 < M θ + δ := by linarith
        have e : τ ^ 2 / M θ - τ ^ 2 / (M θ + δ) = τ ^ 2 * δ / (M θ * (M θ + δ)) := by
          field_simp; ring
        have h4 : τ ^ 2 ≤ 4 := by nlinarith
        rw [e]
        calc τ ^ 2 * δ / (M θ * (M θ + δ)) ≤ 4 * δ / (M θ * (M θ + δ)) :=
              div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h4 hδ) (by positivity)
          _ ≤ 4 * δ / M θ ^ 2 :=
              div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith)
      linarith
  have : 4 / M θ ^ 2 * δ = 4 * δ / M θ ^ 2 := by ring
  nlinarith [mul_le_mul_of_nonneg_left hsq hd0]

end Limit

/-! ### Chi-square concentration (Gaussian Poincaré + Chebyshev) -/

section Chi

variable {N k : ℕ} (ι : Fin k → Fin (N + 1))

/-- `χ(x) = Σ_i x_{ι i}²`. -/
def chi (x : Fin (N + 1) → ℝ) : ℝ := ∑ i, x (ι i) ^ 2

/-- The fibre counts of `ι`. -/
def cnt (a : Fin (N + 1)) : ℝ := ((univ.filter fun i => ι i = a).card : ℝ)

lemma integral_coord_sq {D : ℕ} (a : Fin D) : ∫ x, x a ^ 2 ∂(gaussPi D) = 1 := by
  have mp := measurePreserving_eval (fun _ : Fin D => gaussianReal 0 1) a
  have h := integral_map (μ := gaussPi D) mp.measurable.aemeasurable (f := fun t : ℝ => t ^ 2)
    (by rw [mp.map_eq]; fun_prop)
  rw [mp.map_eq] at h
  have hv := variance_eq_sub (memLp_id_gaussianReal (μ := 0) (v := 1) 2)
  have h0 : ∫ t, id t ∂(gaussianReal 0 1) = 0 := integral_id_gaussianReal
  rw [variance_id_gaussianReal, h0] at hv
  have h2 : ∫ t, (id ^ 2 : ℝ → ℝ) t ∂(gaussianReal 0 1) = ∫ t, t ^ 2 ∂(gaussianReal 0 1) := rfl
  have h3 : ∫ x, x a ^ 2 ∂(gaussPi D) = ∫ t, t ^ 2 ∂(gaussianReal 0 1) := h.symm
  rw [h3, ← h2]
  simp only [NNReal.coe_one] at hv
  linarith

lemma pd_chi (a : Fin (N + 1)) (x : Fin (N + 1) → ℝ) : pd (chi ι) a x = 2 * x a * cnt ι a := by
  have hd : Differentiable ℝ (chi ι) := by unfold chi; fun_prop
  refine pd_eq_of_hasDerivAt (hd x) a ?_
  have e : (fun t : ℝ => chi ι (x + t • Pi.single a 1)) =
      fun t => ∑ i, (x (ι i) + t * (Pi.single a (1:ℝ) : Fin (N + 1) → ℝ) (ι i)) ^ 2 := by
    ext t; simp [chi, smul_eq_mul]
  rw [e]
  have hD : HasDerivAt (fun t : ℝ => ∑ i, (x (ι i) + t * (Pi.single a (1:ℝ) : Fin (N + 1) → ℝ) (ι i)) ^ 2)
      (∑ i, 2 * (x (ι i) + 0 * (Pi.single a (1:ℝ) : Fin (N + 1) → ℝ) (ι i)) *
        (Pi.single a (1:ℝ) : Fin (N + 1) → ℝ) (ι i)) 0 := by
    refine HasDerivAt.fun_sum fun i _ => ?_
    have h1 : HasDerivAt (fun t : ℝ => x (ι i) + t * (Pi.single a (1:ℝ) : Fin (N + 1) → ℝ) (ι i))
        ((Pi.single a (1:ℝ) : Fin (N + 1) → ℝ) (ι i)) 0 := by
      simpa using ((hasDerivAt_id (0:ℝ)).mul_const ((Pi.single a (1:ℝ) : Fin (N + 1) → ℝ) (ι i))).const_add
        (x (ι i))
    convert h1.fun_pow' 2 using 1
    simp [Finset.sum_range_succ]
    ring
  convert hD using 1
  simp only [zero_mul, add_zero]
  simp only [Pi.single_apply, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
  have : ∀ i ∈ univ.filter fun i => ι i = a, 2 * x (ι i) = 2 * x a := fun i hi => by
    rw [(Finset.mem_filter.1 hi).2]
  rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul, cnt]
  ring

lemma polyGrowth_chi : PolyGrowth (chi ι) := by
  refine ⟨k, 2, fun x => ?_⟩
  unfold chi
  rw [abs_of_nonneg (Finset.sum_nonneg fun i _ => sq_nonneg _)]
  calc ∑ i, x (ι i) ^ 2 ≤ ∑ _i : Fin k, (1 + ‖x‖) ^ 2 := Finset.sum_le_sum fun i _ => by
        have h1 : |x (ι i)| ≤ ‖x‖ := by rw [← Real.norm_eq_abs]; exact norm_le_pi_norm x _
        have h2 : 0 ≤ ‖x‖ := norm_nonneg _
        nlinarith [abs_nonneg (x (ι i)), sq_abs (x (ι i))]
    _ = k * (1 + ‖x‖) ^ 2 := by simp

lemma cnt_le_one (hι : Function.Injective ι) (a : Fin (N + 1)) : cnt ι a ≤ 1 := by
  unfold cnt
  exact_mod_cast Finset.card_le_one.2 fun i hi j hj =>
    hι (((Finset.mem_filter.1 hi).2 : ι i = a).trans ((Finset.mem_filter.1 hj).2 : ι j = a).symm)

lemma sum_cnt : ∑ a, cnt ι a = k := by
  unfold cnt
  rw [← Nat.cast_sum, ← Finset.card_eq_sum_card_fiberwise (fun i _ => mem_univ (ι i))]
  simp

lemma integral_chi : ∫ x, chi ι x ∂(gaussPi (N + 1)) = k := by
  unfold chi
  rw [integral_finsetSum _ fun i _ => ?_]
  · simp [integral_coord_sq]
  · exact ((polyGrowth_of_abs_le_norm (f := fun x : Fin (N + 1) → ℝ => x (ι i))
      fun x => by rw [← Real.norm_eq_abs]; exact norm_le_pi_norm x _).pow 2).integrable
        (Continuous.aestronglyMeasurable (by fun_prop))

/-- **Chi-square concentration**: `P(|χ − k| ≥ c) ≤ 4k/c²`. -/
lemma chi_conc (hι : Function.Injective ι) {c : ℝ} (hc : 0 < c) :
    (gaussPi (N + 1)).real {x | c ≤ |chi ι x - k|} ≤ 4 * k / c ^ 2 := by
  set μ := gaussPi (N + 1)
  have hcd : ContDiff ℝ 2 (chi ι) := by unfold chi; fun_prop
  have hp1 : ∀ a, pd (chi ι) a = fun x => 2 * cnt ι a * x a := fun a => by
    ext x; rw [pd_chi]; ring
  have hp2 : ∀ a b, pd (pd (chi ι) a) b = fun _ => 2 * cnt ι a * (if b = a then 1 else 0) := fun a b => by
    ext x
    rw [hp1]
    refine pd_eq_of_hasDerivAt (by fun_prop) b ?_
    have : HasDerivAt (fun t : ℝ => 2 * cnt ι a * (x a + t * (Pi.single b (1:ℝ) : Fin (N + 1) → ℝ) a))
        (2 * cnt ι a * (Pi.single b (1:ℝ) : Fin (N + 1) → ℝ) a) 0 := by
      simpa using (((hasDerivAt_id (0:ℝ)).mul_const ((Pi.single b (1:ℝ) : Fin (N + 1) → ℝ) a)).const_add
        (x a)).const_mul (2 * cnt ι a)
    convert this using 1
    simp [Pi.single_apply, eq_comm]
  have hcoord : ∀ a, PolyGrowth fun x : Fin (N + 1) → ℝ => x a := fun a =>
    polyGrowth_of_abs_le_norm fun x => by rw [← Real.norm_eq_abs]; exact norm_le_pi_norm x _
  have hP := gaussian_poincare hcd (polyGrowth_chi ι)
    (fun a => by rw [hp1]; exact (hcoord a).const_mul _)
    (fun a b => by rw [hp2]; exact polyGrowth_const _)
  have hgrad : ∑ a, ∫ x, pd (chi ι) a x ^ 2 ∂μ ≤ 4 * k := by
    simp_rw [hp1]
    have e : ∀ a, ∫ x, (2 * cnt ι a * x a) ^ 2 ∂μ = 4 * cnt ι a ^ 2 := fun a => by
      simp_rw [mul_pow]
      rw [integral_const_mul, integral_coord_sq]; ring
    simp_rw [e]
    rw [← sum_cnt ι, Finset.mul_sum]
    refine Finset.sum_le_sum fun a _ => ?_
    have h0 : 0 ≤ cnt ι a := Nat.cast_nonneg _
    nlinarith [cnt_le_one ι hι a]
  have hmem : MemLp (chi ι) 2 μ := by
    refine (memLp_two_iff_integrable_sq hcd.continuous.aestronglyMeasurable).2 ?_
    exact ((polyGrowth_chi ι).pow 2).integrable (hcd.continuous.pow 2).aestronglyMeasurable
  have hvar : variance (chi ι) μ ≤ 4 * k := by
    rw [variance_eq_sub hmem]
    exact le_trans (le_of_eq rfl) (hP.trans hgrad)
  have hch := meas_ge_le_variance_div_sq hmem hc
  rw [integral_chi] at hch
  rw [measureReal_def]
  refine (ENNReal.toReal_le_of_le_ofReal (div_nonneg (variance_nonneg _ _) (sq_nonneg _)) hch).trans ?_
  exact div_le_div_of_nonneg_right hvar (by positivity)

end Chi

section Main

variable (ν : Measure ℝ) [IsProbabilityMeasure ν]

lemma enrm_eq_zero_of_Mcm {p : ℕ} {m θ : ℝ} (hp : 0 < p) (hm : ν (Set.Iio m) = 0) (hθ : -m < θ)
    (g : Fin p → ℝ) (h : Mcm ν p θ g = 0) : enrm g = 0 := by
  unfold Mcm at h
  have hp0 : (0:ℝ) < p := by exact_mod_cast hp
  have hp' : (1 / (p : ℝ)) ≠ 0 := by positivity
  have hS := (mul_eq_zero.1 h).resolve_left hp'
  have hpos : ∀ j, 0 < qν ν p (τg g j) + θ := fun j => by linarith [le_qν ν hm (τg g j)]
  have hg : ∀ j, g j = 0 := fun j => by
    have := (Finset.sum_eq_zero_iff_of_nonneg fun j _ =>
      div_nonneg (sq_nonneg (g j)) (hpos j).le).1 hS j (mem_univ j)
    exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 ((div_eq_zero_iff.1 this).resolve_right (hpos j).ne')
  unfold enrm; simp [hg]

/-- **`lem:gedge`, conditional on the convergence of the norms and of the counter-monotone sums.**
Let `n = n(p)`, `X = G/√p`, `d₀ > 0`, `ν` a probability law with `ν(−∞, m) = 0` and `F_ν(Λ) = 1`, `α ≥ 1`, and let
`M(θ) > 0` (`θ > −m`) be the limiting values. Assume `c < AO*(ν)` in the form: every `τ ∈ [0, 1]` has some
`θ > −m` with `d₀(√α − τ)² + τ²/M(θ) − θ > c`. Assume, in probability,
(H1) `‖h‖/√p → √α`, (H2) `‖g‖/√p ≤ 1 + δ` with probability `→ 1`, (H3) `M_p^cm(θ) ≤ M(θ) + δ` with probability `→ 1`.
Then `P(∃ λ ≤ Λ dominating ν, ∃ ‖v‖ = 1, ∃ d ≥ d₀, vᵀ(Xᵀdiag(d)X + diag λ)v < c) → 0`. -/
theorem gedge_limit (nseq : ℕ → ℕ) {α d0 m Λ c : ℝ} (M : ℝ → ℝ) (hα : 1 ≤ α) (hd0 : 0 < d0)
    (hm : ν (Set.Iio m) = 0) (hΛ : cdf ν Λ = 1) (hM : ∀ θ, -m < θ → 0 < M θ)
    (hcov : ∀ τ ∈ Set.Icc (0:ℝ) 1, ∃ θ, -m < θ ∧ c < d0 * (√α - τ) ^ 2 + τ ^ 2 / M θ - θ)
    (hn : ∀ᶠ p in atTop, 0 < nseq p)
    (H1 : ∀ δ > 0, Tendsto (fun p => (gaussPi (nseq p * p + p + nseq p + 1)).real
      {x | δ < |enrm (hB (n := nseq p) p x) / √p - √α|}) atTop (𝓝 0))
    (H2 : ∀ δ > 0, Tendsto (fun p => (gaussPi (nseq p * p + p + nseq p + 1)).real
      {x | 1 + δ < enrm (gB (nseq p) x) / √p}) atTop (𝓝 0))
    (H3 : ∀ θ, -m < θ → ∀ δ > 0, Tendsto (fun p => (gaussPi (nseq p * p + p + nseq p + 1)).real
      {x | M θ + δ < Mcm ν p θ (gB (nseq p) x)}) atTop (𝓝 0)) :
    Tendsto (fun p => (gaussPi (nseq p * p + p + nseq p + 1)).real
      {x | ∃ lam : Fin p → ℝ, (∀ j, lam j ≤ Λ) ∧ Dom ν lam ∧ ∃ v : Fin p → ℝ, enrm v = 1 ∧
        ∃ d : Fin (nseq p) → ℝ, (∀ i, d0 ≤ d i) ∧ quadH (1 / √p) d lam x v < c}) atTop (𝓝 0) := by
  have hsα : 1 ≤ √α := by rw [show (1:ℝ) = √1 by simp]; exact Real.sqrt_le_sqrt hα
  have hcov' : ∀ τ ∈ Set.Icc (0:ℝ) 1, ∃ θ, -m < θ ∧ c < fLim d0 α M τ θ := fun τ hτ => by
    obtain ⟨θ, hθ, h⟩ := hcov τ hτ
    refine ⟨θ, hθ, ?_⟩
    unfold fLim; rw [max_eq_left (by linarith [hτ.2])]; exact h
  obtain ⟨Θ, hΘ, η, hη, δ1, hδ1, hδ1le, hmar⟩ := finite_margin M hcov'
  set K := ∑ θ ∈ Θ, (2 * d0 * √α + 4 / M θ ^ 2) + 1
  have hk0 : ∀ θ ∈ Θ, 0 ≤ 2 * d0 * √α + 4 / M θ ^ 2 := fun θ _ => by positivity
  have hK : 0 < K := by
    have := Finset.sum_nonneg hk0; simp only [K]; linarith
  set δ := min δ1 (η / (2 * K))
  have hδ : 0 < δ := lt_min hδ1 (by positivity)
  have hδK : ∀ θ ∈ Θ, δ * (2 * d0 * √α + 4 / M θ ^ 2) ≤ η / 2 := fun θ hθ => by
    have h1 : 2 * d0 * √α + 4 / M θ ^ 2 ≤ K := by
      have := Finset.single_le_sum hk0 hθ; simp only [K]; linarith
    calc δ * (2 * d0 * √α + 4 / M θ ^ 2) ≤ (η / (2 * K)) * K :=
          mul_le_mul (min_le_right _ _) h1 (hk0 θ hθ) (by positivity)
      _ = η / 2 := by field_simp
  set ε := η / 4
  have hε : 0 < ε := by positivity
  -- the bounding sequence
  set u : ℕ → ℝ := fun p => 2 * ((gaussPi (nseq p * p + p + nseq p + 1)).real
      {x | δ < |enrm (hB (n := nseq p) p x) / √p - √α|} +
    (gaussPi (nseq p * p + p + nseq p + 1)).real {x | 1 + δ < enrm (gB (nseq p) x) / √p} +
    ∑ θ ∈ Θ, (gaussPi (nseq p * p + p + nseq p + 1)).real {x | M θ + δ < Mcm ν p θ (gB (nseq p) x)})
  have hu : Tendsto u atTop (𝓝 0) := by
    have := (((H1 δ hδ).add (H2 δ hδ)).add
      (tendsto_finsetSum Θ fun θ hθ => H3 θ (hΘ θ hθ) δ hδ)).const_mul 2
    simpa using this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
    (Filter.Eventually.of_forall fun p => measureReal_nonneg) ?_
  filter_upwards [hn, Filter.eventually_gt_atTop 0] with p hnp hp
  have : NeZero (nseq p) := ⟨hnp.ne'⟩
  have : NeZero p := ⟨hp.ne'⟩
  set μ := gaussPi (nseq p * p + p + nseq p + 1)
  have hp' : (0:ℝ) < p := by exact_mod_cast hp
  have hs0 : 0 < √(p:ℝ) := Real.sqrt_pos.2 hp'
  set Sw := Sph p ×ˢ Dp ν p Λ
  have hSw : IsCompact Sw := (isCompact_Sph).prod (isCompact_Dp ν hm)
  -- step 1: dominance
  have s1 : {x | ∃ lam : Fin p → ℝ, (∀ j, lam j ≤ Λ) ∧ Dom ν lam ∧ ∃ v : Fin p → ℝ, enrm v = 1 ∧
        ∃ d : Fin (nseq p) → ℝ, (∀ i, d0 ≤ d i) ∧ quadH (1 / √p) d lam x v < c} ⊆
      {x | ∃ w ∈ Sw, ∃ d : Fin (nseq p) → ℝ, (∀ i, d0 ≤ d i) ∧ quadH (1 / √p) d w.2 x w.1 < c} := by
    rintro x ⟨lam, hl, hdom, v, hv, d, hd, hq⟩
    exact ⟨(v, lam), ⟨hv, hl, dom_perm ν hdom⟩, d, hd, hq⟩
  -- step 2: Gordon
  have s2 := gedge_gordon' (n := nseq p) (s := 1 / √p) (c := c) (by positivity) hd0 hε hSw (Sw_nonempty ν hΛ)
    (fun w hw => hw.1)
  -- step 3: reduction to `H_p`
  have s3 : {x | ∃ w ∈ Sw, ∀ θ, (∀ j, 0 < w.2 j + θ) → aoBound (d0 * (1 / √p) ^ 2) x w θ ≤ c + ε} ⊆
      {x | ∃ τ, 0 ≤ τ ∧ τ ≤ enrm (gB (nseq p) x) / √p ∧ ∀ θ ∈ Θ,
        Hp d0 (enrm (hB (n := nseq p) p x) / √p) (Mcm ν p θ (gB (nseq p) x)) τ θ ≤ c + ε} :=
    fun x hx => ao_event ν hp hd0.le hm Θ hΘ x hx
  -- step 4: the good event excludes `H_p ≤ c + ε`
  have s4 : {x | ∃ τ, 0 ≤ τ ∧ τ ≤ enrm (gB (nseq p) x) / √p ∧ ∀ θ ∈ Θ,
        Hp d0 (enrm (hB (n := nseq p) p x) / √p) (Mcm ν p θ (gB (nseq p) x)) τ θ ≤ c + ε} ⊆
      ({x | δ < |enrm (hB (n := nseq p) p x) / √p - √α|} ∪ {x | 1 + δ < enrm (gB (nseq p) x) / √p}) ∪
        ⋃ θ ∈ Θ, {x | M θ + δ < Mcm ν p θ (gB (nseq p) x)} := by
    rintro x ⟨τ, hτ0, hτg, hτH⟩
    by_contra hno
    simp only [Set.mem_union, Set.mem_iUnion, Set.mem_ofPred_eq, not_or, not_exists, not_lt] at hno
    obtain ⟨⟨h1, h2⟩, h3⟩ := hno
    have hτ1 : τ ≤ 1 + δ1 := hτg.trans (h2.trans (by linarith [min_le_left δ1 (η / (2 * K))]))
    obtain ⟨θ, hθ, hf⟩ := hmar τ ⟨hτ0, hτ1⟩
    have hz : Mcm ν p θ (gB (nseq p) x) = 0 → τ = 0 := fun h0 => by
      have := enrm_eq_zero_of_Mcm ν hp hm (hΘ θ hθ) _ h0
      rw [this, zero_div] at hτg; linarith
    have hge := Hp_ge (a := enrm (hB (n := nseq p) p x) / √p) M hd0.le (hM θ (hΘ θ hθ)) hτ0 (by linarith)
      hδ.le h1 (Mcm_nonneg ν hm (hΘ θ hθ) _) (h3 θ hθ) hz
    have := hτH θ hθ
    have := hδK θ hθ
    simp only [ε] at *
    linarith
  calc μ.real _ ≤ μ.real {x | ∃ w ∈ Sw, ∃ d : Fin (nseq p) → ℝ, (∀ i, d0 ≤ d i) ∧
        quadH (1 / √p) d w.2 x w.1 < c} := measureReal_mono s1
    _ ≤ 2 * μ.real {x | ∃ w ∈ Sw, ∀ θ, (∀ j, 0 < w.2 j + θ) →
        aoBound (d0 * (1 / √p) ^ 2) x w θ ≤ c + ε} := s2
    _ ≤ 2 * μ.real (({x | δ < |enrm (hB (n := nseq p) p x) / √p - √α|} ∪
          {x | 1 + δ < enrm (gB (nseq p) x) / √p}) ∪
        ⋃ θ ∈ Θ, {x | M θ + δ < Mcm ν p θ (gB (nseq p) x)}) :=
        mul_le_mul_of_nonneg_left (measureReal_mono (s3.trans s4)) (by norm_num)
    _ ≤ u p := by
        refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
        refine (measureReal_union_le _ _).trans (add_le_add (measureReal_union_le _ _)
          (measureReal_biUnion_finset_le Θ _))

end Main

end FrozenCGMT.Gauss

namespace FrozenCGMT.Gauss

section Norms

lemma abs_sqrt_sub_sqrt_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) : |√a - √b| ≤ |a - b| / √b := by
  have hsb : 0 < √b := Real.sqrt_pos.2 hb
  have hsa : 0 ≤ √a := Real.sqrt_nonneg a
  have e : a - b = (√a - √b) * (√a + √b) := by
    rw [show (√a - √b) * (√a + √b) = √a ^ 2 - √b ^ 2 by ring, Real.sq_sqrt ha, Real.sq_sqrt hb.le]
  rw [e, abs_mul, abs_of_pos (by linarith : 0 < √a + √b), le_div_iff₀ hsb]
  exact mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)

lemma enrm_comp_sq {N k : ℕ} (ι : Fin k → Fin (N + 1)) (x : Fin (N + 1) → ℝ) :
    enrm (fun i => x (ι i)) = √(chi ι x) := rfl

/-- **Norm concentration**: `P(δ < |√χ/√p − √b|) ≤ 16k/(p²δ²b)` once `|k/p − b| ≤ δ√b/2`. -/
lemma norm_conc {N k p : ℕ} (ι : Fin k → Fin (N + 1)) (hι : Function.Injective ι) (hp : 0 < p) {b δ : ℝ}
    (hb : 0 < b) (hδ : 0 < δ) (hk : |(k : ℝ) / p - b| ≤ δ * √b / 2) :
    (gaussPi (N + 1)).real {x | δ < |√(chi ι x) / √p - √b|} ≤ 16 * k / (p ^ 2 * δ ^ 2 * b) := by
  have hp' : (0:ℝ) < p := by exact_mod_cast hp
  have hsp : 0 < √(p:ℝ) := Real.sqrt_pos.2 hp'
  have hsb : 0 < √b := Real.sqrt_pos.2 hb
  set c := p * (δ * √b / 2)
  have hc : 0 < c := by positivity
  have hsub : {x | δ < |√(chi ι x) / √p - √b|} ⊆ {x | c ≤ |chi ι x - k|} := fun x hx => by
    simp only [Set.mem_setOf_eq] at hx ⊢
    have h0 : 0 ≤ chi ι x := Finset.sum_nonneg fun i _ => sq_nonneg _
    have e : √(chi ι x) / √p = √(chi ι x / p) := by rw [Real.sqrt_div h0]
    rw [e] at hx
    have h1 := abs_sqrt_sub_sqrt_le (div_nonneg h0 hp'.le) hb
    have h2 : δ * √b < |chi ι x / p - b| := by
      have := lt_of_lt_of_le hx h1
      rwa [lt_div_iff₀ hsb] at this
    have h3 : |chi ι x / p - b| ≤ |chi ι x / p - k / p| + |(k:ℝ) / p - b| := abs_sub_le _ _ _
    have h4 : |chi ι x / p - k / p| = |chi ι x - k| / p := by
      rw [← sub_div, abs_div, abs_of_pos hp']
    rw [h4] at h3
    have h5 : δ * √b / 2 < |chi ι x - k| / p := by linarith
    rw [lt_div_iff₀ hp'] at h5
    simp only [c]; linarith
  refine (measureReal_mono hsub).trans ((chi_conc ι hι hc).trans (le_of_eq ?_))
  simp only [c]
  rw [mul_pow, div_pow, mul_pow, Real.sq_sqrt hb.le]
  field_simp
  ring

lemma injective_ih (n p : ℕ) : Function.Injective (ih (n := n) p) := fun a b h => by
  simp only [ih, Fin.ext_iff, Fin.coe_castSucc, Fin.coe_natAdd] at h
  exact Fin.ext (by omega)

lemma injective_ig (n p : ℕ) : Function.Injective (ig n (p := p)) := fun a b h => by
  simp only [ig, Fin.ext_iff, Fin.coe_castSucc, Fin.coe_castAdd, Fin.coe_natAdd] at h
  exact Fin.ext (by omega)

/-- The bound `16k/(p²δ²b)` tends to zero when `k(p)/p` converges. -/
lemma tendsto_bound (kseq : ℕ → ℕ) {α δ b : ℝ} (hk : Tendsto (fun p : ℕ => (kseq p : ℝ) / p) atTop (𝓝 α)) :
    Tendsto (fun p : ℕ => 16 * (kseq p : ℝ) / ((p:ℝ) ^ 2 * δ ^ 2 * b)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun p : ℕ => (1 : ℝ) / p) atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
  have := ((hk.mul h1).const_mul (16 / (δ ^ 2 * b)))
  rw [mul_zero, mul_zero] at this
  refine this.congr' (Filter.eventually_gt_atTop 0 |>.mono fun p hp => ?_)
  have : (0:ℝ) < p := by exact_mod_cast hp
  by_cases h : δ ^ 2 * b = 0
  · have h2 : (p:ℝ) ^ 2 * δ ^ 2 * b = 0 := by rw [mul_assoc, h, mul_zero]
    show _ = 16 * (kseq p : ℝ) / ((p:ℝ) ^ 2 * δ ^ 2 * b)
    rw [h2, h]; simp
  · field_simp

/-- (H1) from `n(p)/p → α`: `‖h‖/√p → √α` in probability. -/
lemma H1_of_ratio (nseq : ℕ → ℕ) {α : ℝ} (hα : 0 < α)
    (hr : Tendsto (fun p : ℕ => (nseq p : ℝ) / p) atTop (𝓝 α)) (δ : ℝ) (hδ : 0 < δ) :
    Tendsto (fun p => (gaussPi (nseq p * p + p + nseq p + 1)).real
      {x | δ < |enrm (hB (n := nseq p) p x) / √p - √α|}) atTop (𝓝 0) := by
  have hev : ∀ᶠ p : ℕ in atTop, |(nseq p : ℝ) / p - α| ≤ δ * √α / 2 := by
    have : 0 < δ * √α / 2 := by have := Real.sqrt_pos.2 hα; positivity
    filter_upwards [(Metric.tendsto_nhds.1 hr) _ this] with p hp
    rw [Real.dist_eq] at hp; exact hp.le
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (tendsto_bound nseq (δ := δ) (b := α) hr)
    (Filter.Eventually.of_forall fun p => measureReal_nonneg) ?_
  filter_upwards [hev, Filter.eventually_gt_atTop 0] with p hp hp0
  exact norm_conc (ih p) (injective_ih _ p) hp0 hα hδ hp

/-- (H2): `‖g‖/√p ≤ 1 + δ` with probability `→ 1`. -/
lemma H2_auto (nseq : ℕ → ℕ) (δ : ℝ) (hδ : 0 < δ) :
    Tendsto (fun p => (gaussPi (nseq p * p + p + nseq p + 1)).real
      {x | 1 + δ < enrm (gB (nseq p) x) / √p}) atTop (𝓝 0) := by
  have hr : Tendsto (fun p : ℕ => (p : ℝ) / p) atTop (𝓝 1) :=
    tendsto_const_nhds.congr' (Filter.eventually_gt_atTop 0 |>.mono fun p hp => by
      have : (p:ℝ) ≠ 0 := by exact_mod_cast hp.ne'
      field_simp)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_bound (fun p => p) (δ := δ) (b := 1) hr)
    (Filter.Eventually.of_forall fun p => measureReal_nonneg) ?_
  filter_upwards [Filter.eventually_gt_atTop 0] with p hp0
  have hk : |(p : ℝ) / p - 1| ≤ δ * √1 / 2 := by
    have : (p:ℝ) ≠ 0 := by exact_mod_cast hp0.ne'
    rw [div_self this, sub_self, abs_zero]; positivity
  refine (measureReal_mono ?_).trans
    (norm_conc (ig (nseq p) (p := p)) (injective_ig _ p) hp0 one_pos hδ hk)
  intro x hx
  have hx' : 1 + δ < √(chi (ig (nseq p) (p := p)) x) / √p := hx
  show δ < |√(chi (ig (nseq p) (p := p)) x) / √p - √1|
  rw [Real.sqrt_one]
  exact lt_of_lt_of_le (by linarith) (le_abs_self _)

end Norms

variable (ν : Measure ℝ) [IsProbabilityMeasure ν]

/-- **`lem:gedge`, conditional only on the counter-monotone sums (H3).** As `gedge_limit`, with (H1), (H2) proved
from `n(p)/p → α`. -/
theorem gedge_limit' (nseq : ℕ → ℕ) {α d0 m Λ c : ℝ} (M : ℝ → ℝ) (hα : 1 ≤ α) (hd0 : 0 < d0)
    (hm : ν (Set.Iio m) = 0) (hΛ : cdf ν Λ = 1) (hM : ∀ θ, -m < θ → 0 < M θ)
    (hcov : ∀ τ ∈ Set.Icc (0:ℝ) 1, ∃ θ, -m < θ ∧ c < d0 * (√α - τ) ^ 2 + τ ^ 2 / M θ - θ)
    (hr : Tendsto (fun p : ℕ => (nseq p : ℝ) / p) atTop (𝓝 α))
    (H3 : ∀ θ, -m < θ → ∀ δ > 0, Tendsto (fun p => (gaussPi (nseq p * p + p + nseq p + 1)).real
      {x | M θ + δ < Mcm ν p θ (gB (nseq p) x)}) atTop (𝓝 0)) :
    Tendsto (fun p => (gaussPi (nseq p * p + p + nseq p + 1)).real
      {x | ∃ lam : Fin p → ℝ, (∀ j, lam j ≤ Λ) ∧ Dom ν lam ∧ ∃ v : Fin p → ℝ, enrm v = 1 ∧
        ∃ d : Fin (nseq p) → ℝ, (∀ i, d0 ≤ d i) ∧ quadH (1 / √p) d lam x v < c}) atTop (𝓝 0) := by
  have hα0 : 0 < α := by linarith
  have hn : ∀ᶠ p in atTop, 0 < nseq p := by
    filter_upwards [(Metric.tendsto_nhds.1 hr) α hα0, Filter.eventually_gt_atTop 0] with p hp hp0
    rw [Real.dist_eq] at hp
    have h1 : 0 < (nseq p : ℝ) / p := by linarith [neg_abs_le ((nseq p : ℝ) / p - α)]
    have : (0:ℝ) < nseq p := by
      have hp' : (0:ℝ) < p := by exact_mod_cast hp0
      by_contra h; push_neg at h
      exact absurd h1 (not_lt.2 (div_nonpos_of_nonpos_of_nonneg h hp'.le))
    exact_mod_cast this
  exact gedge_limit ν nseq M hα hd0 hm hΛ hM hcov hn (H1_of_ratio nseq hα0 hr) (H2_auto nseq) H3

end FrozenCGMT.Gauss
