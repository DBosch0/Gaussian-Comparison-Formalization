/-
**Gradient flows of convex `C¹` functions exist** (no Lipschitz condition): the existence half of `lem:gfstab`.

`lem:gfstab` takes `Φ₀` convex and `C¹`, so `∇Φ₀` is continuous and monotone but need not be Lipschitz, and
Picard–Lindelöf does not apply. Mathlib has no Peano theorem. We prove existence directly, for any continuous monotone
field `F` on a finite-dimensional inner-product space (`mono_flow_exists`): there is a continuous `w` with `w(0) = x₀` and
right derivative `w'(t) = −F(w(t))` on `[0, T)`.

Proof (Euler polygons):
* `eul`: the Euler nodes `w_{m+1} = w_m − h F(w_m)`; `pol`: the polygon `x₀ − ∫₀ᵗ F(w_{⌊s/h⌋})ds`, with
  `pol(mh) = w_m` and `pol' = −F(w_{⌊t/h⌋})` from the right (`pol_seg`, `pol_deriv`);
* a priori bound (`eul_bound`): by monotonicity, `‖w_m − x₀‖² ≤ (‖F(x₀)‖² + 1)((1 + h)^m − 1)` as long as
  `mh ≤ T + 1` and `hL² ≤ 1`, `L` a bound of `‖F‖` on the ball; so every polygon stays in a fixed compact ball;
* uniform Cauchy (`flow_compare` with the monotone `F`): `pol_h' = −F(pol_h) + p_h` with `‖p_h‖ ≤ ω(hL)`, `ω` the
  modulus of continuity of `F` on the ball, so `sup_{[0,T]}‖pol_h − pol_{h'}‖ ≤ T(ω(hL) + ω(h'L))`;
* the uniform limit solves `w(t) = x₀ − ∫₀ᵗ F(w)` on `[0, T]`, hence `w' = −F(w)`.

`gfstab_general` then states `lem:gfstab` for convex `C¹` `Φ₀` with the flows constructed, on `[0, T]`.
-/
import FrozenCGMT.GFStab

open Real Set MeasureTheory Filter Topology Metric
open scoped InnerProductSpace RealInnerProductSpace

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace FrozenCGMT.MonoFlow

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- The Euler nodes `w_{m+1} = w_m − h F(w_m)`. -/
noncomputable def eul (F : E → E) (x0 : E) (h : ℝ) : ℕ → E
  | 0 => x0
  | m + 1 => eul F x0 h m - h • F (eul F x0 h m)

/-- The step integrand `s ↦ F(w_{⌊s/h⌋})`. -/
noncomputable def stp (F : E → E) (x0 : E) (h s : ℝ) : E := F (eul F x0 h ⌊s / h⌋₊)

/-- The Euler polygon `x₀ − ∫₀ᵗ F(w_{⌊s/h⌋}) ds`. -/
noncomputable def pol (F : E → E) (x0 : E) (h t : ℝ) : E := x0 - ∫ s in (0:ℝ)..t, stp F x0 h s

variable {F : E → E} {x0 : E} {h : ℝ}

lemma floor_eq_of_mem (hh : 0 < h) {m : ℕ} {s : ℝ} (h1 : m * h ≤ s) (h2 : s < (m + 1) * h) :
    ⌊s / h⌋₊ = m := by
  rw [Nat.floor_eq_iff (div_nonneg (le_trans (by positivity) h1) hh.le)]
  constructor
  · rw [le_div_iff₀ hh]; exact h1
  · rw [div_lt_iff₀ hh]; exact h2

lemma stp_eq (hh : 0 < h) {m : ℕ} {s : ℝ} (h1 : m * h ≤ s) (h2 : s < (m + 1) * h) :
    stp F x0 h s = F (eul F x0 h m) := by
  unfold stp; rw [floor_eq_of_mem hh h1 h2]

lemma floor_mul_le (hh : 0 < h) {t : ℝ} (ht : 0 ≤ t) : (⌊t / h⌋₊ : ℝ) * h ≤ t := by
  have := Nat.floor_le (div_nonneg ht hh.le)
  rwa [le_div_iff₀ hh] at this

lemma lt_floor_add_one_mul (hh : 0 < h) (t : ℝ) : t < ((⌊t / h⌋₊ : ℝ) + 1) * h := by
  have := Nat.lt_floor_add_one (t / h)
  rwa [div_lt_iff₀ hh] at this

lemma stronglyMeasurable_stp : StronglyMeasurable (stp F x0 h) := by
  unfold stp
  exact (StronglyMeasurable.of_discrete (f := fun m : ℕ => F (eul F x0 h m))).comp_measurable
    (Nat.measurable_floor.comp (measurable_id.div_const h))

lemma norm_stp_le (hh : 0 < h) {r : ℝ} {s : ℝ} (hs : s ≤ r) :
    ‖stp F x0 h s‖ ≤ ∑ m ∈ Finset.range (⌊r / h⌋₊ + 1), ‖F (eul F x0 h m)‖ := by
  unfold stp
  refine Finset.single_le_sum (f := fun m => ‖F (eul F x0 h m)‖) (fun _ _ => norm_nonneg _) ?_
  rw [Finset.mem_range, Nat.lt_succ_iff]
  exact Nat.floor_le_floor (div_le_div_of_nonneg_right hs hh.le)

lemma intervalIntegrable_stp (hh : 0 < h) (a b : ℝ) : IntervalIntegrable (stp F x0 h) volume a b := by
  refine IntegrableOn.intervalIntegrable ?_
  refine Measure.integrableOn_of_bounded (M := ∑ m ∈ Finset.range (⌊max a b / h⌋₊ + 1), ‖F (eul F x0 h m)‖)
    (by simp [Real.volume_Icc, uIcc]) stronglyMeasurable_stp.aestronglyMeasurable ?_
  refine (ae_restrict_iff' measurableSet_uIcc).2 (Eventually.of_forall fun s hs => norm_stp_le hh ?_)
  exact hs.2.trans (by simp [uIcc])

lemma continuous_pol (hh : 0 < h) : Continuous (pol F x0 h) :=
  continuous_const.sub (intervalIntegral.continuous_primitive (fun a b => intervalIntegrable_stp hh a b) 0)

lemma ae_ne (c : ℝ) : ∀ᵐ x ∂(volume : Measure ℝ), x ≠ c := by
  simp [ae_iff, measure_singleton]

/-- `pol(mh) = w_m`, and `pol` is affine on `[mh, (m+1)h]`. -/
lemma pol_node_seg (hh : 0 < h) (m : ℕ) :
    pol F x0 h (m * h) = eul F x0 h m ∧ ∀ t ∈ Icc ((m:ℝ) * h) ((m + 1) * h),
      pol F x0 h t = eul F x0 h m - (t - m * h) • F (eul F x0 h m) := by
  have seg : ∀ m : ℕ, pol F x0 h (m * h) = eul F x0 h m → ∀ t ∈ Icc ((m:ℝ) * h) ((m + 1) * h),
      pol F x0 h t = eul F x0 h m - (t - m * h) • F (eul F x0 h m) := fun m hm t ht => by
    have hadd := intervalIntegral.integral_add_adjacent_intervals (intervalIntegrable_stp (F := F) (x0 := x0) hh 0 (m * h))
      (intervalIntegrable_stp hh (m * h) t)
    have hc : ∫ s in ((m:ℝ) * h)..t, stp F x0 h s = ∫ s in ((m:ℝ) * h)..t, F (eul F x0 h m) := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [ae_ne (((m:ℝ) + 1) * h)] with s hs hsI
      rw [uIoc_of_le ht.1] at hsI
      exact stp_eq hh hsI.1.le (lt_of_le_of_ne (hsI.2.trans ht.2) hs)
    rw [intervalIntegral.integral_const] at hc
    have : pol F x0 h t = pol F x0 h (m * h) - ∫ s in ((m:ℝ) * h)..t, stp F x0 h s := by
      unfold pol; rw [← hadd]; abel
    rw [this, hm, hc]
  have node : ∀ m : ℕ, pol F x0 h (m * h) = eul F x0 h m := by
    intro m
    induction m with
    | zero => simp [pol, eul]
    | succ m ih =>
      have := seg m ih (((m:ℝ) + 1) * h) ⟨by nlinarith, le_rfl⟩
      push_cast
      rw [this]
      simp only [eul]
      congr 1
      ring_nf
  exact ⟨node m, seg m (node m)⟩

/-- For `t ≥ 0` and `m = ⌊t/h⌋`: `pol(t) = w_m − (t − mh) F(w_m)` and `stp(t) = F(w_m)`. -/
lemma pol_at (hh : 0 < h) {t : ℝ} (ht : 0 ≤ t) :
    pol F x0 h t = eul F x0 h ⌊t / h⌋₊ - (t - ⌊t / h⌋₊ * h) • F (eul F x0 h ⌊t / h⌋₊) :=
  (pol_node_seg hh ⌊t / h⌋₊).2 t ⟨floor_mul_le hh ht, (lt_floor_add_one_mul hh t).le⟩

/-- The right derivative of the polygon. -/
lemma pol_deriv (hh : 0 < h) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (pol F x0 h) (-stp F x0 h t) (Ici t) t := by
  set m := ⌊t / h⌋₊
  set g : ℝ → E := fun u => eul F x0 h m - (u - m * h) • F (eul F x0 h m)
  have hg : HasDerivWithinAt g (-F (eul F x0 h m)) (Ici t) t := by
    have := (((hasDerivAt_id t).sub_const ((m:ℝ) * h)).smul_const (F (eul F x0 h m))).const_sub (eul F x0 h m)
    simpa using this.hasDerivWithinAt
  have hst : stp F x0 h t = F (eul F x0 h m) := rfl
  rw [hst]
  refine hg.congr_of_eventuallyEq ?_ (pol_at hh ht)
  filter_upwards [Ico_mem_nhdsGE (lt_floor_add_one_mul hh t)] with u hu
  exact (pol_node_seg hh m).2 u ⟨(floor_mul_le hh ht).trans hu.1, hu.2.le⟩

/-! ### A priori bound -/

/-- **Discrete a priori bound**, from monotonicity: `‖w_m − x₀‖² ≤ (‖F(x₀)‖² + 1)((1 + h)^m − 1)` for `mh ≤ T'`, if
`‖F‖ ≤ L` on the ball of radius `((‖F(x₀)‖² + 1) e^{T'})^{1/2}` and `hL² ≤ 1`. -/
lemma eul_bound (hmono : ∀ x y, 0 ≤ ⟪F x - F y, x - y⟫) (hh : 0 < h) {Tp L : ℝ}
    (hL : ∀ y ∈ closedBall x0 (√((‖F x0‖ ^ 2 + 1) * exp Tp)), ‖F y‖ ≤ L) (hhL : h * L ^ 2 ≤ 1) :
    ∀ m : ℕ, (m:ℝ) * h ≤ Tp → ‖eul F x0 h m - x0‖ ^ 2 ≤ (‖F x0‖ ^ 2 + 1) * ((1 + h) ^ m - 1) := by
  set A := ‖F x0‖ ^ 2 + 1
  have hA : 0 < A := by positivity
  intro m
  induction m with
  | zero => intro _; simp [eul]
  | succ m ih =>
    intro hm
    push_cast at hm
    have hm' : (m:ℝ) * h ≤ Tp := by nlinarith
    have ih' := ih hm'
    set d := eul F x0 h m - x0
    -- `w_m` is in the ball
    have hpow : (1 + h) ^ m ≤ exp ((m:ℝ) * h) := by
      rw [show exp ((m:ℝ) * h) = exp h ^ m by rw [← Real.exp_natCast_mul]]
      exact pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp h]) m
    have hin : eul F x0 h m ∈ closedBall x0 (√(A * exp Tp)) := by
      rw [mem_closedBall, dist_eq_norm]
      refine Real.le_sqrt_of_sq_le (ih'.trans ?_)
      have := mul_le_mul_of_nonneg_left (hpow.trans (exp_le_exp.2 hm')) hA.le
      linarith
    have hFL := hL _ hin
    have hmon := hmono (eul F x0 h m) x0
    have e1 : eul F x0 h (m + 1) - x0 = d - h • F (eul F x0 h m) := by
      simp only [eul, d]; abel
    rw [e1, norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_of_nonneg hh.le]
    have i1 : ⟪d, F x0⟫ ≤ ⟪d, F (eul F x0 h m)⟫ := by
      have : ⟪F (eul F x0 h m) - F x0, d⟫ = ⟪d, F (eul F x0 h m)⟫ - ⟪d, F x0⟫ := by
        rw [inner_sub_left, real_inner_comm d, real_inner_comm d]
      linarith
    have i2 : -(‖d‖ * ‖F x0‖) ≤ ⟪d, F x0⟫ := by
      have := abs_real_inner_le_norm d (F x0); rw [abs_le] at this; linarith [this.1]
    have i3 : 2 * (‖d‖ * ‖F x0‖) ≤ ‖d‖ ^ 2 + ‖F x0‖ ^ 2 := by nlinarith [sq_nonneg (‖d‖ - ‖F x0‖)]
    have i4 : (h * ‖F (eul F x0 h m)‖) ^ 2 ≤ h := by
      have : ‖F (eul F x0 h m)‖ ^ 2 ≤ L ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hFL 2
      rw [mul_pow]
      nlinarith
    have hd2 : ‖d‖ ^ 2 ≤ A * ((1 + h) ^ m - 1) := ih'
    have s1 : ‖d‖ ^ 2 - 2 * (h * ⟪d, F (eul F x0 h m)⟫) + (h * ‖F (eul F x0 h m)‖) ^ 2 ≤
        ‖d‖ ^ 2 * (1 + h) + h * A := by
      have := mul_le_mul_of_nonneg_left i3 hh.le
      have := mul_le_mul_of_nonneg_left (i2.trans i1) hh.le
      simp only [A]; nlinarith
    have s2 : ‖d‖ ^ 2 * (1 + h) ≤ A * ((1 + h) ^ m - 1) * (1 + h) :=
      mul_le_mul_of_nonneg_right hd2 (by linarith)
    have e : A * ((1 + h) ^ m - 1) * (1 + h) + h * A = A * ((1 + h) ^ m * (1 + h) - 1) := by ring
    rw [pow_succ (1 + h) m]
    linarith

/-! ### Existence -/

/-- **Gradient flows of continuous monotone fields exist** on `[0, T]` (finite dimension): there is a continuous
`w : ℝ → E` with `w(0) = x₀` and right derivative `−F(w(t))` at every `t ∈ [0, T)`. -/
theorem mono_flow_exists [FiniteDimensional ℝ E] (hFc : Continuous F) (hmono : ∀ x y, 0 ≤ ⟪F x - F y, x - y⟫)
    (x0 : E) {T : ℝ} (hT : 0 ≤ T) :
    ∃ w : ℝ → E, Continuous w ∧ w 0 = x0 ∧ ∀ t ∈ Ico 0 T, HasDerivWithinAt w (-F (w t)) (Ici t) t := by
  set A := ‖F x0‖ ^ 2 + 1
  set R := √(A * exp (T + 1))
  set B := closedBall x0 (R + 1)
  have hR : 0 ≤ R := Real.sqrt_nonneg _
  obtain ⟨L0, hL0⟩ := (isCompact_closedBall x0 (R + 1)).exists_bound_of_continuousOn hFc.continuousOn
  set L := max L0 1
  have hL1 : 1 ≤ L := le_max_right _ _
  have hLB : ∀ y ∈ B, ‖F y‖ ≤ L := fun y hy => (hL0 y hy).trans (le_max_left _ _)
  have hLR : ∀ y ∈ closedBall x0 R, ‖F y‖ ≤ L := fun y hy =>
    hLB y (closedBall_subset_closedBall (by linarith) hy)
  have uc := Metric.uniformContinuousOn_iff.1
    ((isCompact_closedBall x0 (R + 1)).uniformContinuousOn_of_continuous hFc.continuousOn)
  -- good steps
  have good : ∀ h : ℝ, 0 < h → h * L ^ 2 ≤ 1 → ∀ t ∈ Icc (0:ℝ) T,
      eul F x0 h ⌊t / h⌋₊ ∈ B ∧ ‖pol F x0 h t - eul F x0 h ⌊t / h⌋₊‖ ≤ h * L ∧
        stp F x0 h t = F (eul F x0 h ⌊t / h⌋₊) ∧ pol F x0 h t ∈ B := by
    intro h hh hhL t ht
    set m := ⌊t / h⌋₊
    have hmT : (m:ℝ) * h ≤ T + 1 := (floor_mul_le hh ht.1).trans (by linarith [ht.2])
    have hb := eul_bound hmono hh hLR hhL m hmT
    have hpow : (1 + h) ^ m ≤ exp ((m:ℝ) * h) := by
      rw [show exp ((m:ℝ) * h) = exp h ^ m by rw [← Real.exp_natCast_mul]]
      exact pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp h]) m
    have hinR : ‖eul F x0 h m - x0‖ ≤ R := by
      refine Real.le_sqrt_of_sq_le (hb.trans ?_)
      have hA : 0 < A := by positivity
      have := mul_le_mul_of_nonneg_left (hpow.trans (exp_le_exp.2 hmT)) hA.le
      linarith
    have hhL1 : h * L ≤ 1 := by nlinarith
    have hFm := hLR _ (by rw [mem_closedBall, dist_eq_norm]; exact hinR)
    have hp : ‖pol F x0 h t - eul F x0 h m‖ ≤ h * L := by
      rw [pol_at hh ht.1, sub_sub_cancel_left, norm_neg, norm_smul]
      have h1 : 0 ≤ t - m * h := sub_nonneg.2 (floor_mul_le hh ht.1)
      have h2 : t - m * h ≤ h := by have := lt_floor_add_one_mul hh t; linarith
      rw [Real.norm_of_nonneg h1]
      exact mul_le_mul h2 hFm (norm_nonneg _) hh.le
    refine ⟨?_, hp, rfl, ?_⟩
    · rw [mem_closedBall, dist_eq_norm]; linarith
    · rw [mem_closedBall, dist_eq_norm]
      calc ‖pol F x0 h t - x0‖ ≤ ‖pol F x0 h t - eul F x0 h m‖ + ‖eul F x0 h m - x0‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ ≤ R + 1 := by linarith
  -- the perturbation is small
  have pert : ∀ ε > 0, ∃ η > 0, ∀ h : ℝ, 0 < h → h * L ^ 2 ≤ 1 → h * L < η → ∀ t ∈ Icc (0:ℝ) T,
      ‖F (pol F x0 h t) - stp F x0 h t‖ < ε := by
    intro ε hε
    obtain ⟨η, hη, hu⟩ := uc ε hε
    refine ⟨η, hη, fun h hh hhL hη' t ht => ?_⟩
    obtain ⟨g1, g2, g3, g4⟩ := good h hh hhL t ht
    rw [g3, ← dist_eq_norm]
    exact hu _ g4 _ g1 (by rw [dist_eq_norm]; linarith)
  -- comparison of two polygons
  have pol0 : ∀ h, pol F x0 h 0 = x0 := fun h => by simp [pol]
  have cmp : ∀ ε > 0, ∃ η > 0, ∀ h h' : ℝ, 0 < h → h * L ^ 2 ≤ 1 → h * L < η → 0 < h' → h' * L ^ 2 ≤ 1 →
      h' * L < η → ∀ t ∈ Icc (0:ℝ) T, ‖pol F x0 h t - pol F x0 h' t‖ ≤ 2 * ε * T := by
    intro ε hε
    obtain ⟨η, hη, hP⟩ := pert ε hε
    refine ⟨η, hη, fun h h' hh hhL hη1 hh' hhL' hη2 t ht => ?_⟩
    have := flow_compare hmono (continuous_pol hh).continuousOn (continuous_pol hh').continuousOn
      (p := fun s => F (pol F x0 h s) - stp F x0 h s) (q := fun s => F (pol F x0 h' s) - stp F x0 h' s)
      (m := fun _ => 2 * ε)
      (fun s hs => (pol_deriv hh hs.1).congr_deriv (by abel))
      (fun s hs => (pol_deriv hh' hs.1).congr_deriv (by abel)) continuous_const
      (fun s hs => by
        have a := hP h hh hhL hη1 s (Ico_subset_Icc_self hs)
        have b := hP h' hh' hhL' hη2 s (Ico_subset_Icc_self hs)
        exact (norm_sub_le _ _).trans (by linarith)) t ht
    rw [pol0, pol0, sub_self, norm_zero, zero_add, intervalIntegral.integral_const, smul_eq_mul, sub_zero] at this
    exact this.trans (by nlinarith [ht.2])
  -- the sequence of polygons
  set hk : ℕ → ℝ := fun k => 1 / (L ^ 2 * (k + 1))
  have hk0 : ∀ k, 0 < hk k := fun k => by simp only [hk]; positivity
  have hkL : ∀ k, hk k * L ^ 2 ≤ 1 := fun k => by
    simp only [hk]
    rw [div_mul_eq_mul_div, one_mul, div_le_one (by positivity)]
    nlinarith
  have hkη : ∀ k, hk k * L ≤ 1 / (k + 1) := fun k => by
    simp only [hk]
    rw [div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) (by positivity)]
    have h1 : L ≤ L ^ 2 := by nlinarith
    have := mul_le_mul_of_nonneg_right h1 (by positivity : (0:ℝ) ≤ (k:ℝ) + 1)
    linarith
  set u : ℕ → ℝ → E := fun k => pol F x0 (hk k)
  have small : ∀ η > 0, ∃ N : ℕ, ∀ k ≥ N, hk k * L < η := fun η hη => by
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hη
    refine ⟨N, fun k hk' => (hkη k).trans_lt (lt_of_le_of_lt ?_ hN)⟩
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hk' 1)
  have ucs : UniformCauchySeqOn u atTop (Icc 0 T) := by
    rw [Metric.uniformCauchySeqOn_iff]
    intro ε hε
    obtain ⟨η, hη, hc⟩ := cmp (ε / (4 * (T + 1))) (by positivity)
    obtain ⟨N, hN⟩ := small η hη
    refine ⟨N, fun k hkN j hjN t ht => ?_⟩
    rw [dist_eq_norm]
    refine (hc _ _ (hk0 k) (hkL k) (hN k hkN) (hk0 j) (hkL j) (hN j hjN) t ht).trans_lt ?_
    have : 2 * (ε / (4 * (T + 1))) * T = ε * (T / (2 * (T + 1))) := by field_simp; ring
    rw [this]
    have : T / (2 * (T + 1)) < 1 := by rw [div_lt_one (by positivity)]; linarith
    nlinarith
  have lim : ∀ t ∈ Icc (0:ℝ) T, Tendsto (fun k => u k t) atTop (𝓝 (limUnder atTop fun k => u k t)) :=
    fun t ht => tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete (ucs.cauchySeq ht))
  set w0 : ℝ → E := fun t => limUnder atTop fun k => u k t
  have tu : TendstoUniformlyOn u w0 atTop (Icc 0 T) := ucs.tendstoUniformlyOn_of_tendsto lim
  have w0c : ContinuousOn w0 (Icc 0 T) :=
    tu.continuousOn (Eventually.frequently (Eventually.of_forall fun k => (continuous_pol (hk0 k)).continuousOn))
  have w0B : ∀ t ∈ Icc (0:ℝ) T, w0 t ∈ B := fun t ht =>
    isClosed_closedBall.mem_of_tendsto (lim t ht)
      (Eventually.of_forall fun k => (good (hk k) (hk0 k) (hkL k) t ht).2.2.2)
  -- the clamped limit
  set cl : ℝ → ℝ := fun s => max 0 (min s T)
  have clc : Continuous cl := continuous_const.max (continuous_id.min continuous_const)
  have clI : ∀ s, cl s ∈ Icc (0:ℝ) T := fun s => ⟨le_max_left _ _, max_le hT (min_le_right _ _)⟩
  have clE : ∀ s ∈ Icc (0:ℝ) T, cl s = s := fun s hs => by
    simp only [cl]; rw [min_eq_left hs.2, max_eq_right hs.1]
  set W : ℝ → E := fun s => w0 (cl s)
  have Wc : Continuous W := w0c.comp_continuous clc clI
  have WE : ∀ s ∈ Icc (0:ℝ) T, W s = w0 s := fun s hs => by simp only [W]; rw [clE s hs]
  have FWc : Continuous fun s => F (W s) := hFc.comp Wc
  -- the integral equation
  have ieq : ∀ t ∈ Icc (0:ℝ) T, w0 t = x0 - ∫ s in (0:ℝ)..t, F (W s) := by
    intro t ht
    have hI : Tendsto (fun k => ∫ s in (0:ℝ)..t, stp F x0 (hk k) s) atTop (𝓝 (∫ s in (0:ℝ)..t, F (W s))) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      set ε2 := ε / (4 * (T + 1))
      have hε2 : 0 < ε2 := by positivity
      obtain ⟨η, hη, hP⟩ := pert ε2 hε2
      obtain ⟨η2, hη2, hu2⟩ := uc ε2 hε2
      obtain ⟨N, hN⟩ := small η hη
      filter_upwards [eventually_ge_atTop N, Metric.tendstoUniformlyOn_iff.1 tu η2 hη2] with k hkN hk2
      rw [dist_eq_norm, ← intervalIntegral.integral_sub (intervalIntegrable_stp (hk0 k) 0 t)
        (FWc.intervalIntegrable 0 t)]
      have hb : ∀ x ∈ uIoc (0:ℝ) t, ‖stp F x0 (hk k) x - F (W x)‖ ≤ 2 * ε2 := fun x hx => by
        rw [uIoc_of_le ht.1] at hx
        have hxI : x ∈ Icc (0:ℝ) T := ⟨hx.1.le, hx.2.trans ht.2⟩
        have a := hP (hk k) (hk0 k) (hkL k) (hN k hkN) x hxI
        have b := hu2 _ ((good (hk k) (hk0 k) (hkL k) x hxI).2.2.2) _ (w0B x hxI)
          (by rw [dist_comm]; exact hk2 x hxI)
        rw [dist_eq_norm] at b
        rw [WE x hxI]
        calc ‖stp F x0 (hk k) x - F (w0 x)‖
            ≤ ‖F (u k x) - stp F x0 (hk k) x‖ + ‖F (u k x) - F (w0 x)‖ := by
              rw [← norm_neg (F (u k x) - stp F x0 (hk k) x)]
              refine (norm_sub_le_norm_sub_add_norm_sub _ (F (u k x)) _).trans (le_of_eq ?_)
              rw [norm_neg, ← norm_neg (stp F x0 (hk k) x - F (u k x))]; congr 2; abel
          _ ≤ 2 * ε2 := by linarith
      refine (intervalIntegral.norm_integral_le_of_norm_le_const hb).trans_lt ?_
      rw [sub_zero, abs_of_nonneg ht.1]
      have : 2 * ε2 * t ≤ 2 * ε2 * T := by nlinarith [ht.2]
      have : 2 * ε2 * T < ε := by
        simp only [ε2]
        have : 2 * (ε / (4 * (T + 1))) * T = ε * (T / (2 * (T + 1))) := by field_simp; ring
        rw [this]
        have : T / (2 * (T + 1)) < 1 := by rw [div_lt_one (by positivity)]; linarith
        nlinarith
      linarith
    exact tendsto_nhds_unique (lim t ht) (tendsto_const_nhds.sub hI)
  refine ⟨W, Wc, ?_, fun t ht => ?_⟩
  · rw [WE 0 ⟨le_rfl, hT⟩, ieq 0 ⟨le_rfl, hT⟩, intervalIntegral.integral_same, sub_zero]
  · have htI : t ∈ Icc (0:ℝ) T := Ico_subset_Icc_self ht
    have hI := ((FWc.integral_hasStrictDerivAt 0 t).hasDerivAt.const_sub x0).hasDerivWithinAt (s := Ici t)
    refine hI.congr_of_eventuallyEq ?_ ?_
    · filter_upwards [Icc_mem_nhdsGE_of_mem ht] with s hs
      rw [WE s hs, ieq s hs]
    · rw [WE t htI, ieq t htI]

end FrozenCGMT.MonoFlow

namespace FrozenCGMT

variable {E Fn : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup Fn] [InnerProductSpace ℝ Fn] [CompleteSpace Fn]

/-- **`lem:gfstab` with the flows needed only on `[0, T)`.** -/
theorem gfstab_loc {Φ0 : E → ℝ} {G0 : E → E} (hc : ConvexOn ℝ univ Φ0)
    (hG : ∀ w, HasFDerivAt Φ0 (innerSL ℝ (G0 w)) w) (X : E →L[ℝ] Fn) (c : Fn) {ε δ T : ℝ}
    (hε : 0 ≤ ε) (hδ : 0 ≤ δ) {w0 w1 : ℝ → E} (hc0 : Continuous w0) (hc1 : Continuous w1)
    (h00 : w0 0 = 0) (h10 : w1 0 = 0)
    (hd0 : ∀ t ∈ Ico 0 T, HasDerivWithinAt w0 (-G0 (w0 t)) (Ici t) t)
    (hd1 : ∀ t ∈ Ico 0 T, HasDerivWithinAt w1
      (-(G0 (w1 t) + ε • w1 t + δ • (ContinuousLinearMap.adjoint X) (X (w1 t) - c))) (Ici t) t) :
    (∀ t ∈ Icc 0 T, ‖w1 t - w0 t‖ ≤ ∫ s in (0:ℝ)..t, (ε * ‖w1 s‖ + δ * ‖X‖ * ‖X (w1 s) - c‖)) ∧
    (∀ t ∈ Icc 0 T, ‖w1 t‖ ≤ t * (‖G0 0‖ + δ * ‖X‖ * ‖c‖)) ∧
    (δ ≤ 1 → ∀ t ∈ Icc 0 T, ‖w1 t - w0 t‖ ≤
      T * (T * (1 + ‖X‖) * (1 + ‖X‖ ^ 2) + ‖X‖) * (ε + δ) * (‖G0 0‖ + ‖c‖)) := by
  set Xa := ContinuousLinearMap.adjoint X
  have hXa : ‖Xa‖ = ‖X‖ := LinearIsometryEquiv.norm_map _ _
  have hmono0 := grad_monotone hc hG
  set G1 : E → E := fun w => G0 w + ε • w + δ • Xa (X w - c)
  have hmono1 : ∀ x y, 0 ≤ ⟪G1 x - G1 y, x - y⟫ := fun x y => by
    have e : G1 x - G1 y = (G0 x - G0 y) + ε • (x - y) + δ • Xa (X (x - y)) := by
      simp only [G1, map_sub, smul_sub]; abel
    rw [e, inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      ContinuousLinearMap.adjoint_inner_left, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
    have := hmono0 x y
    positivity
  set pert : ℝ → E := fun s => ε • w1 s + δ • Xa (X (w1 s) - c)
  set m : ℝ → ℝ := fun s => ε * ‖w1 s‖ + δ * ‖X‖ * ‖X (w1 s) - c‖
  have hmc : Continuous m := by
    simp only [m]
    exact (continuous_const.mul hc1.norm).add (continuous_const.mul ((X.continuous.comp hc1).sub
      continuous_const).norm)
  have hpm : ∀ s, ‖-pert s - 0‖ ≤ m s := fun s => by
    rw [sub_zero, norm_neg]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg hε, Real.norm_of_nonneg hδ]
    have := Xa.le_opNorm (X (w1 s) - c)
    rw [hXa] at this
    nlinarith [norm_nonneg (X (w1 s) - c), norm_nonneg X]
  -- (i)
  have part1 : ∀ t ∈ Icc 0 T, ‖w1 t - w0 t‖ ≤ ∫ s in (0:ℝ)..t, m s := by
    intro t ht
    have := flow_compare hmono0 hc1.continuousOn hc0.continuousOn
      (p := fun s => -pert s) (q := fun _ => 0)
      (fun s hs => by
        convert hd1 s hs using 1; simp only [pert]; abel)
      (fun s hs => by simpa using hd0 s hs) hmc (fun s _ => hpm s) t ht
    simpa [h00, h10] using this
  -- (ii): compare `w1` with the constant curve `0`
  have part2 : ∀ t ∈ Icc 0 T, ‖w1 t‖ ≤ t * (‖G0 0‖ + δ * ‖X‖ * ‖c‖) := by
    intro t ht
    have hG10 : G1 0 = G0 0 - δ • Xa c := by simp [G1, sub_eq_add_neg]
    have hq : ‖G1 0‖ ≤ ‖G0 0‖ + δ * ‖X‖ * ‖c‖ := by
      rw [hG10]
      refine (norm_sub_le _ _).trans ?_
      rw [norm_smul, Real.norm_of_nonneg hδ]
      have := Xa.le_opNorm c; rw [hXa] at this
      nlinarith [norm_nonneg c, norm_nonneg X]
    have := flow_compare hmono1 hc1.continuousOn (continuousOn_const (c := (0:E)))
      (p := fun _ => 0) (q := fun _ => G1 0) (m := fun _ => ‖G1 0‖)
      (fun s hs => by simpa [G1] using hd1 s hs)
      (fun s hs => by simpa using (hasDerivWithinAt_const s (Ici s) (0:E)))
      continuous_const (fun s _ => by simp) t ht
    simp only [h10, sub_zero, sub_self, norm_zero, zero_add, intervalIntegral.integral_const,
      smul_eq_mul] at this
    calc ‖w1 t‖ ≤ t * ‖G1 0‖ := this
      _ ≤ t * (‖G0 0‖ + δ * ‖X‖ * ‖c‖) := mul_le_mul_of_nonneg_left hq ht.1
  refine ⟨part1, part2, fun hδ1 t ht => ?_⟩
  -- (iii)
  set K := ‖G0 0‖ + ‖c‖
  have hK : 0 ≤ K := by positivity
  set nX := ‖X‖
  have hnX : 0 ≤ nX := norm_nonneg _
  have hmb : ∀ s ∈ Icc 0 t, m s ≤ (T * (1 + nX) * (1 + nX ^ 2) + nX) * (ε + δ) * K := by
    intro s hs
    have hsT : s ≤ T := hs.2.trans ht.2
    have hw : ‖w1 s‖ ≤ T * (1 + nX) * K := by
      have := part2 s ⟨hs.1, hsT⟩
      have h1 : ‖G0 0‖ + δ * nX * ‖c‖ ≤ (1 + nX) * K := by
        simp only [K]
        nlinarith [mul_le_mul_of_nonneg_right hδ1 (mul_nonneg hnX (norm_nonneg c)),
          mul_nonneg hnX (norm_nonneg (G0 0)), norm_nonneg c]
      calc ‖w1 s‖ ≤ s * (‖G0 0‖ + δ * nX * ‖c‖) := this
        _ ≤ T * ((1 + nX) * K) := mul_le_mul hsT h1 (by positivity) (hs.1.trans hsT)
        _ = T * (1 + nX) * K := by ring
    have hXw : ‖X (w1 s) - c‖ ≤ nX * (T * (1 + nX) * K) + K := by
      refine (norm_sub_le _ _).trans (add_le_add ((X.le_opNorm _).trans
        (mul_le_mul_of_nonneg_left hw hnX)) ?_)
      simp only [K]; linarith [norm_nonneg (G0 0)]
    simp only [m]
    have a1 : ε * ‖w1 s‖ ≤ ε * (T * (1 + nX) * K) := mul_le_mul_of_nonneg_left hw hε
    have a2 : δ * nX * ‖X (w1 s) - c‖ ≤ δ * nX * (nX * (T * (1 + nX) * K) + K) :=
      mul_le_mul_of_nonneg_left hXw (by positivity)
    have hT : 0 ≤ T := ht.1.trans ht.2
    nlinarith [mul_nonneg hε (mul_nonneg (mul_nonneg hT (by positivity : (0:ℝ) ≤ 1 + nX)) hK),
      mul_nonneg hδ (mul_nonneg (mul_nonneg hT (by positivity : (0:ℝ) ≤ 1 + nX)) hK),
      mul_nonneg hε (mul_nonneg hnX hK), mul_nonneg hδ (mul_nonneg hnX hK),
      mul_nonneg (mul_nonneg hε hT) (mul_nonneg (by positivity : (0:ℝ) ≤ 1 + nX) (mul_nonneg (sq_nonneg nX) hK)),
      mul_nonneg (mul_nonneg hδ hT) (mul_nonneg (by positivity : (0:ℝ) ≤ 1 + nX) (mul_nonneg (sq_nonneg nX) hK))]
  have hint : ∫ s in (0:ℝ)..t, m s ≤ ∫ s in (0:ℝ)..t, (T * (1 + nX) * (1 + nX ^ 2) + nX) * (ε + δ) * K :=
    intervalIntegral.integral_mono_on ht.1 (hmc.intervalIntegrable 0 t) intervalIntegrable_const hmb
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hint
  calc ‖w1 t - w0 t‖ ≤ ∫ s in (0:ℝ)..t, m s := part1 t ht
    _ ≤ t * ((T * (1 + nX) * (1 + nX ^ 2) + nX) * (ε + δ) * K) := hint
    _ ≤ T * ((T * (1 + nX) * (1 + nX ^ 2) + nX) * (ε + δ) * K) :=
        mul_le_mul_of_nonneg_right ht.2 (by have := ht.1.trans ht.2; positivity)
    _ = _ := by ring

/-- **`lem:gfstab` for a convex `C¹` `Φ₀`, with the flows constructed** (finite dimension, no Lipschitz condition on
`∇Φ₀`): the gradient flows of `Φ₀` and of `Φ_{ε,δ} = Φ₀ + (ε/2)‖w‖² + (δ/2)‖Xw − c‖²` from `0` exist on `[0, T]`
(`MonoFlow.mono_flow_exists`), and they satisfy the three bounds of `lem:gfstab`. -/
theorem gfstab_general [FiniteDimensional ℝ E] {Φ0 : E → ℝ} {G0 : E → E} (hc : ConvexOn ℝ univ Φ0)
    (hG : ∀ w, HasFDerivAt Φ0 (innerSL ℝ (G0 w)) w) (hGc : Continuous G0)
    (X : E →L[ℝ] Fn) (c : Fn) {ε δ T : ℝ} (hε : 0 ≤ ε) (hδ : 0 ≤ δ) (hT : 0 ≤ T) :
    ∃ w0 w1 : ℝ → E, Continuous w0 ∧ Continuous w1 ∧ w0 0 = 0 ∧ w1 0 = 0 ∧
      (∀ t ∈ Ico 0 T, HasDerivWithinAt w0 (-G0 (w0 t)) (Ici t) t) ∧
      (∀ t ∈ Ico 0 T, HasDerivWithinAt w1
        (-(G0 (w1 t) + ε • w1 t + δ • (ContinuousLinearMap.adjoint X) (X (w1 t) - c))) (Ici t) t) ∧
      (∀ t ∈ Icc 0 T, ‖w1 t - w0 t‖ ≤ ∫ s in (0:ℝ)..t, (ε * ‖w1 s‖ + δ * ‖X‖ * ‖X (w1 s) - c‖)) ∧
      (∀ t ∈ Icc 0 T, ‖w1 t‖ ≤ t * (‖G0 0‖ + δ * ‖X‖ * ‖c‖)) ∧
      (δ ≤ 1 → ∀ t ∈ Icc 0 T, ‖w1 t - w0 t‖ ≤
        T * (T * (1 + ‖X‖) * (1 + ‖X‖ ^ 2) + ‖X‖) * (ε + δ) * (‖G0 0‖ + ‖c‖)) := by
  set Xa := ContinuousLinearMap.adjoint X
  have hmono0 := grad_monotone hc hG
  set G1 : E → E := fun w => G0 w + ε • w + δ • Xa (X w - c)
  have hG1c : Continuous G1 :=
    (hGc.add (continuous_const.smul continuous_id)).add
      (continuous_const.smul (Xa.continuous.comp ((X.continuous).sub continuous_const)))
  have hmono1 : ∀ x y, 0 ≤ ⟪G1 x - G1 y, x - y⟫ := fun x y => by
    have e : G1 x - G1 y = (G0 x - G0 y) + ε • (x - y) + δ • Xa (X (x - y)) := by
      simp only [G1, map_sub, smul_sub]; abel
    rw [e, inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      ContinuousLinearMap.adjoint_inner_left, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
    have := hmono0 x y
    positivity
  obtain ⟨w0, hc0, h00, hd0⟩ := MonoFlow.mono_flow_exists hGc hmono0 0 hT
  obtain ⟨w1, hc1, h10, hd1⟩ := MonoFlow.mono_flow_exists hG1c hmono1 0 hT
  obtain ⟨g1, g2, g3⟩ := gfstab_loc hc hG X c hε hδ hc0 hc1 h00 h10 hd0 hd1
  exact ⟨w0, w1, hc0, hc1, h00, h10, hd0, hd1, g1, g2, g3⟩

end FrozenCGMT
