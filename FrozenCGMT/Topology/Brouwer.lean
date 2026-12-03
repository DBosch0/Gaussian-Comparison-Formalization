/-
**Brouwer's fixed point theorem** (needed for `prop:fp-exist`), by the analytic argument:

* a `C¹` self-map `p` of the closed unit ball without fixed points gives a `C¹` retraction `r` of a neighbourhood
  of the ball onto the unit sphere (`r x = x + τ(x)(x − p x)`), so `det Dr = 0`;
* `P(t) = ∫_B det(I + t D(r − id))` is a polynomial in `t` (Lagrange interpolation in `t`);
* for small `t`, `x ↦ x + t(r x − x)` is a `C¹` diffeomorphism of the ball onto itself, so `P(t) = vol(B)` by the
  change of variables formula; hence `P(1) = vol(B) > 0`, contradicting `det Dr = 0`;
* a continuous self-map without fixed points is approximated by a smooth one without fixed points.
-/
import Mathlib

open Polynomial MeasureTheory Metric Set Filter Topology

noncomputable section

namespace FrozenCGMT.Brouwer

/-! ### Polynomials in `t` -/

/-- An integral of polynomials of degree `≤ n` in `t` which is constant on an interval is constant. -/
lemma integral_const_of_poly {E : Type*} [MeasurableSpace E] {μ : Measure E} (F : ℝ → E → ℝ)
    (n : ℕ) (hF : ∀ x, ∃ q : ℝ[X], q.natDegree ≤ n ∧ ∀ t, F t x = q.eval t)
    (hint : ∀ t, Integrable (F t) μ) {ε c : ℝ} (hε : 0 < ε) (hc : ∀ t ∈ Ioo 0 ε, ∫ x, F t x ∂μ = c) :
    ∀ t, ∫ x, F t x ∂μ = c := by
  classical
  set s : Finset ℕ := Finset.range (n + 1)
  set v : ℕ → ℝ := fun i => (i : ℝ)
  have hv : Set.InjOn v s := fun i _ j _ h => by simpa [v] using h
  have hrep : ∀ t x, F t x = ∑ i ∈ s, F (v i) x * (Lagrange.basis s v i).eval t := fun t x => by
    obtain ⟨q, hq, hqe⟩ := hF x
    have hdeg : q.degree < (s.card : WithBot ℕ) := by
      rw [Finset.card_range]
      exact (degree_le_of_natDegree_le hq).trans_lt (WithBot.coe_lt_coe.2 (Nat.lt_succ_self n))
    have e := congrArg (eval t) (Lagrange.eq_interpolate hv hdeg)
    rw [Lagrange.interpolate_apply, eval_finsetSum] at e
    rw [hqe, e]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [eval_mul, eval_C, hqe]
  set PP : ℝ[X] := ∑ i ∈ s, C (∫ x, F (v i) x ∂μ) * Lagrange.basis s v i
  have hP : ∀ t, ∫ x, F t x ∂μ = PP.eval t := fun t => by
    simp_rw [hrep t]
    rw [integral_finsetSum _ fun i _ => (hint _).mul_const _, eval_finsetSum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_mul_const, eval_mul, eval_C]
  have hz : PP - C c = 0 := by
    refine eq_zero_of_infinite_isRoot _ ((Set.Ioo_infinite hε).mono fun t ht => ?_)
    simp only [Set.mem_setOf_eq, IsRoot, eval_sub, eval_C, ← hP t, hc t ht, sub_self]
  intro t
  rw [hP t, ← sub_eq_zero, ← eval_C (a := c) (x := t), ← eval_sub, hz, eval_zero]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- `t ↦ det(1 + tA)` is a polynomial of degree `≤ dim E`. -/
lemma det_poly (A : E →L[ℝ] E) : ∃ q : ℝ[X], q.natDegree ≤ Module.finrank ℝ E ∧
    ∀ t : ℝ, (ContinuousLinearMap.id ℝ E + t • A).det = q.eval t := by
  classical
  set b := Module.finBasis ℝ E
  set M := LinearMap.toMatrix b b (A : E →ₗ[ℝ] E)
  refine ⟨Matrix.det ((X : ℝ[X]) • M.map C + (1 : Matrix (Fin (Module.finrank ℝ E))
    (Fin (Module.finrank ℝ E)) ℝ).map C), ?_, fun t => ?_⟩
  · simpa using natDegree_det_X_add_C_le M 1
  · rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix b]
    have e1 : ((ContinuousLinearMap.id ℝ E + t • A : E →L[ℝ] E) : E →ₗ[ℝ] E) =
        LinearMap.id + t • (A : E →ₗ[ℝ] E) := by ext; simp
    rw [e1, map_add, map_smul, LinearMap.toMatrix_id]
    have e2 := RingHom.map_det (evalRingHom t) ((X : ℝ[X]) • M.map C + (1 : Matrix _ _ ℝ).map C)
    rw [coe_evalRingHom] at e2
    rw [e2]
    congr 1
    ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply,
      Matrix.one_apply, M, smul_eq_mul, eval_add, eval_mul, eval_X, eval_C]
    split_ifs <;> simp <;> ring

/-! ### The retraction onto the sphere -/

open RealInnerProductSpace

section Retraction

variable (p : E → E)

/-- `u = x − p x`. -/
def uu (x : E) : E := x - p x
def aa (x : E) : ℝ := ⟪x, uu p x⟫
def bb (x : E) : ℝ := ‖uu p x‖ ^ 2
def DD (x : E) : ℝ := aa p x ^ 2 + bb p x * (1 - ‖x‖ ^ 2)
/-- `τ ≥ 0` with `‖x + τ u‖ = 1`. -/
def tt (x : E) : ℝ := (-aa p x + Real.sqrt (DD p x)) / bb p x
/-- `w = r − id`. -/
def ww (x : E) : E := tt p x • uu p x
/-- The open set where the construction is smooth. -/
def UU : Set E := {x | 0 < bb p x ∧ 0 < DD p x}

variable {p}

lemma isOpen_UU (hp : Continuous p) : IsOpen (UU p) := by
  have h1 : Continuous (bb p) := by unfold bb uu; fun_prop
  have h2 : Continuous (DD p) := by unfold DD aa bb uu; fun_prop
  exact (isOpen_lt (continuous_const : Continuous fun _ : E => (0 : ℝ)) h1).inter
    (isOpen_lt (continuous_const : Continuous fun _ : E => (0 : ℝ)) h2)

variable (hpB : ∀ x ∈ closedBall (0 : E) 1, ‖p x‖ ≤ 1) (hfix : ∀ x ∈ closedBall (0 : E) 1, p x ≠ x)
include hpB hfix

lemma bb_pos {x : E} (hx : x ∈ closedBall (0 : E) 1) : 0 < bb p x := by
  unfold bb uu
  have : x - p x ≠ 0 := sub_ne_zero.2 (hfix x hx).symm
  positivity

lemma aa_pos_sphere {x : E} (hx : ‖x‖ = 1) : 0 < aa p x := by
  have hxB : x ∈ closedBall (0 : E) 1 := by simp [hx]
  have hb : 0 < ‖x - p x‖ ^ 2 := bb_pos hpB hfix hxB
  have hp1 := hpB x hxB
  have e1 : ‖x - p x‖ ^ 2 = ‖x‖ ^ 2 - 2 * ⟪x, p x⟫ + ‖p x‖ ^ 2 := norm_sub_sq_real x (p x)
  have e2 : aa p x = ‖x‖ ^ 2 - ⟪x, p x⟫ := by
    unfold aa uu; rw [inner_sub_right, real_inner_self_eq_norm_sq]
  rw [e2, hx]
  rw [e1, hx] at hb
  nlinarith [norm_nonneg (p x)]

lemma subset_UU : closedBall (0 : E) 1 ⊆ UU p := fun x hx => by
  refine ⟨bb_pos hpB hfix hx, ?_⟩
  have hb := bb_pos hpB hfix hx
  have hx1 : ‖x‖ ≤ 1 := by simpa using hx
  unfold DD
  rcases hx1.lt_or_eq with h | h
  · have : 0 < 1 - ‖x‖ ^ 2 := by nlinarith [norm_nonneg x]
    nlinarith [sq_nonneg (aa p x)]
  · have := aa_pos_sphere hpB hfix h
    rw [h]; nlinarith

lemma ww_sphere {x : E} (hx : ‖x‖ = 1) : ww p x = 0 := by
  have ha := aa_pos_sphere hpB hfix hx
  have e : DD p x = aa p x ^ 2 := by unfold DD; rw [hx]; ring
  simp [ww, tt, e, Real.sqrt_sq ha.le]

omit hpB hfix in
lemma norm_r {x : E} (hx : x ∈ UU p) : ‖x + ww p x‖ = 1 := by
  obtain ⟨hb, hD⟩ := hx
  have hS := Real.sq_sqrt hD.le
  have h2 : ‖x + ww p x‖ ^ 2 = ‖x‖ ^ 2 + 2 * tt p x * aa p x + tt p x ^ 2 * bb p x := by
    unfold ww aa bb
    rw [@norm_add_sq_real, inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    ring
  have h3 : ‖x‖ ^ 2 + 2 * tt p x * aa p x + tt p x ^ 2 * bb p x = 1 := by
    unfold tt
    have hS' : Real.sqrt (DD p x) ^ 2 = aa p x ^ 2 + bb p x * (1 - ‖x‖ ^ 2) := hS
    field_simp
    linear_combination hS'
  have : ‖x + ww p x‖ ^ 2 = 1 := h2.trans h3
  nlinarith [norm_nonneg (x + ww p x)]

omit hpB hfix in
lemma contDiffOn_ww (hp : ContDiff ℝ 1 p) : ContDiffOn ℝ 1 (ww p) (UU p) := by
  have hu : ContDiff ℝ 1 (uu p) := contDiff_id.sub hp
  have ha : ContDiff ℝ 1 (aa p) := contDiff_id.inner ℝ hu
  have hb : ContDiff ℝ 1 (bb p) := (contDiff_norm_sq ℝ).comp hu
  have hD : ContDiff ℝ 1 (DD p) := (ha.pow 2).add (hb.mul (contDiff_const.sub (contDiff_norm_sq ℝ)))
  have hsq : ContDiffOn ℝ 1 (fun x => Real.sqrt (DD p x)) (UU p) :=
    hD.contDiffOn.sqrt fun x hx => hx.2.ne'
  have ht : ContDiffOn ℝ 1 (tt p) (UU p) :=
    (ha.contDiffOn.neg.add hsq).div hb.contDiffOn fun x hx => hx.1.ne'
  exact ht.smul hu.contDiffOn

omit hpB hfix in
/-- `det(I + Dw) = 0` on `U`: `r = id + w` maps `U` into the sphere. -/
lemma det_Dr {x : E} (hp : ContDiff ℝ 1 p) (hx : x ∈ UU p) :
    (ContinuousLinearMap.id ℝ E + fderiv ℝ (ww p) x).det = 0 := by
  have hU := isOpen_UU hp.continuous
  have hw : HasFDerivAt (ww p) (fderiv ℝ (ww p) x) x :=
    (((contDiffOn_ww hp).contDiffAt (hU.mem_nhds hx)).differentiableAt one_ne_zero).hasFDerivAt
  set Dr := ContinuousLinearMap.id ℝ E + fderiv ℝ (ww p) x
  have hr : HasFDerivAt (fun y => y + ww p y) Dr x := (hasFDerivAt_id x).add hw
  have h1 := hr.norm_sq
  have h2 : HasFDerivAt (fun y => ‖y + ww p y‖ ^ 2) (0 : E →L[ℝ] ℝ) x := by
    refine (hasFDerivAt_const (1 : ℝ) x).congr_of_eventuallyEq ?_
    filter_upwards [hU.mem_nhds hx] with y hy
    rw [norm_r hy, one_pow]
  have h3 := h1.unique h2
  by_contra hdet
  have hu : IsUnit (Dr : E →ₗ[ℝ] E) :=
    (LinearMap.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 hdet)
  obtain ⟨v, hv⟩ := (LinearMap.isUnit_iff_range_eq_top _).1 hu ▸
    (Submodule.mem_top (x := x + ww p x))
  have h4 := congrArg (fun L : E →L[ℝ] ℝ => L v) h3
  simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.zero_apply] at h4
  have hv' : Dr v = x + ww p x := hv
  rw [hv', innerSL_apply_apply, real_inner_self_eq_norm_sq, norm_r hx] at h4
  norm_num at h4

end Retraction

/-! ### No `C¹` retraction of the ball onto the sphere -/

lemma det_ne_zero_of_injective {M : E →L[ℝ] E} (h : Function.Injective M) : M.det ≠ 0 := by
  have hu : IsUnit (M : E →ₗ[ℝ] E) := (LinearMap.isUnit_iff_ker_eq_bot _).2 (LinearMap.ker_eq_bot.2 h)
  exact ((LinearMap.isUnit_iff_isUnit_det _).1 hu).ne_zero

lemma norm_add_ge {A : E →L[ℝ] E} (hA : ‖A‖ ≤ 1 / 2) (v : E) : ‖v‖ / 2 ≤ ‖v + A v‖ := by
  have h1 := A.le_opNorm v
  have h2 := norm_sub_norm_le v (-(A v))
  rw [sub_neg_eq_add, norm_neg] at h2
  nlinarith [norm_nonneg v]

lemma injective_add {A : E →L[ℝ] E} (hA : ‖A‖ ≤ 1 / 2) :
    Function.Injective (ContinuousLinearMap.id ℝ E + A) := by
  intro u v h
  have h' : (ContinuousLinearMap.id ℝ E + A) (u - v) = 0 := by rw [map_sub, h, sub_self]
  have := norm_add_ge hA (u - v)
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.id_apply] at h'
  rw [h', norm_zero] at this
  exact sub_eq_zero.1 (norm_le_zero_iff.1 (by linarith [norm_nonneg (u - v)]))

/-- `det(I + A) > 0` for `‖A‖ ≤ 1/2` (by the intermediate value theorem along `s ↦ det(I + sA)`). -/
lemma det_pos {A : E →L[ℝ] E} (hA : ‖A‖ ≤ 1 / 2) : 0 < (ContinuousLinearMap.id ℝ E + A).det := by
  set g : ℝ → ℝ := fun s => (ContinuousLinearMap.id ℝ E + s • A).det
  have hg : Continuous g := ContinuousLinearMap.continuous_det.comp
    (continuous_const.add (continuous_id.smul continuous_const))
  have hne : ∀ s ∈ Icc (0 : ℝ) 1, g s ≠ 0 := fun s hs => by
    refine det_ne_zero_of_injective (injective_add ?_)
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hs.1]
    nlinarith [hs.2, norm_nonneg A]
  have g0 : g 0 = 1 := by
    simp only [g, zero_smul, add_zero]
    rw [ContinuousLinearMap.det, ContinuousLinearMap.coe_id, LinearMap.det_id]
  by_contra hneg
  have h1 : g 1 ≤ 0 := by simpa [g] using not_lt.1 hneg
  obtain ⟨s, hs, hgs⟩ := intermediate_value_Icc' zero_le_one hg.continuousOn
    (⟨h1, by rw [g0]; exact zero_le_one⟩ : (0 : ℝ) ∈ Icc (g 1) (g 0))
  exact hne s hs hgs

set_option maxHeartbeats 2000000 in
/-- **No `C¹` retraction**: there is no `w`, `C¹` near the closed ball, with `‖x + w x‖ = 1` on the ball, `w = 0` on
the sphere and `det(I + Dw) = 0` on the ball. -/
theorem no_retraction [Nontrivial E] {w : E → E} {U : Set E} (hU : IsOpen U)
    (hBU : closedBall (0 : E) 1 ⊆ U) (hw : ContDiffOn ℝ 1 w U)
    (hr1 : ∀ x ∈ closedBall (0 : E) 1, ‖x + w x‖ = 1) (hsph : ∀ x : E, ‖x‖ = 1 → w x = 0)
    (hdet : ∀ x ∈ closedBall (0 : E) 1, (ContinuousLinearMap.id ℝ E + fderiv ℝ w x).det = 0) :
    False := by
  let _ : MeasurableSpace E := borel E
  have _ : BorelSpace E := ⟨rfl⟩
  set μ : Measure E := Measure.addHaar
  set B := closedBall (0 : E) 1
  have hBc : IsCompact B := isCompact_closedBall 0 1
  have hfc : ContinuousOn (fderiv ℝ w) U := hw.continuousOn_fderiv_of_isOpen hU le_rfl
  have hder : ∀ x ∈ U, HasFDerivAt w (fderiv ℝ w x) x := fun x hx =>
    ((hw.contDiffAt (hU.mem_nhds hx)).differentiableAt one_ne_zero).hasFDerivAt
  obtain ⟨L₀, hL₀⟩ := hBc.exists_bound_of_continuousOn (hfc.mono hBU)
  set L := max L₀ 0
  have hL : 0 ≤ L := le_max_right _ _
  have hDL : ∀ x ∈ B, ‖fderiv ℝ w x‖ ≤ L := fun x hx => (hL₀ x hx).trans (le_max_left _ _)
  have hlip : ∀ x ∈ B, ∀ y ∈ B, ‖w y - w x‖ ≤ L * ‖y - x‖ := fun x hx y hy =>
    (convex_closedBall (0 : E) 1).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun z hz => (hder z (hBU hz)).hasFDerivWithinAt) hDL hx hy
  set ε := min (1 / 2) (1 / (2 * L + 1))
  have hε : 0 < ε := lt_min (by norm_num) (by positivity)
  -- the integrand
  set F : ℝ → E → ℝ := fun t x => (ContinuousLinearMap.id ℝ E + t • fderiv ℝ w x).det
  have hFc : ∀ t, ContinuousOn (F t) B := fun t =>
    ContinuousLinearMap.continuous_det.comp_continuousOn
      (continuousOn_const.add ((hfc.mono hBU).const_smul t))
  have hint : ∀ t, Integrable (F t) (μ.restrict B) := fun t => (hFc t).integrableOn_compact hBc
  -- for small `t`, the integral is `vol(B)`
  have hsmall : ∀ t ∈ Ioo 0 ε, ∫ x, F t x ∂(μ.restrict B) = (μ B).toReal := by
    intro t ht
    have ht0 : 0 < t := ht.1
    have ht1 : t < 1 / 2 := lt_of_lt_of_le ht.2 (min_le_left _ _)
    have htL : t * L ≤ 1 / 2 := by
      have h1 : t < 1 / (2 * L + 1) := lt_of_lt_of_le ht.2 (min_le_right _ _)
      rw [lt_div_iff₀ (by positivity)] at h1
      nlinarith
    set f : E → E := fun x => x + t • w x
    have hA : ∀ x ∈ B, ‖t • fderiv ℝ w x‖ ≤ 1 / 2 := fun x hx => by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht0]
      nlinarith [hDL x hx, norm_nonneg (fderiv ℝ w x)]
    have hfd : ∀ x ∈ U, HasFDerivAt f (ContinuousLinearMap.id ℝ E + t • fderiv ℝ w x) x :=
      fun x hx => (hasFDerivAt_id x).add ((hder x hx).const_smul t)
    -- injectivity on `B`
    have hinj : InjOn f B := fun x hx y hy hxy => by
      have e : x - y = t • (w y - w x) := by
        have : x + t • w x = y + t • w y := hxy
        rw [smul_sub]; linear_combination (norm := module) this
      have h1 := hlip x hx y hy
      have h2 : ‖x - y‖ ≤ t * L * ‖x - y‖ :=
        calc ‖x - y‖ = t * ‖w y - w x‖ := by rw [e, norm_smul, Real.norm_eq_abs, abs_of_pos ht0]
          _ ≤ t * (L * ‖y - x‖) := mul_le_mul_of_nonneg_left h1 ht0.le
          _ = t * L * ‖x - y‖ := by rw [norm_sub_rev]; ring
      exact sub_eq_zero.1 (norm_le_zero_iff.1 (by nlinarith [norm_nonneg (x - y)]))
    -- `f` maps `B` into `B`, and the open ball into the open ball
    have hconv : ∀ x, f x = (1 - t) • x + t • (x + w x) := fun x => by
      simp only [f]; module
    have hmapB : ∀ x ∈ B, ‖f x‖ ≤ 1 := fun x hx => by
      rw [hconv]
      have hx1 : ‖x‖ ≤ 1 := by simpa [B] using hx
      calc ‖(1 - t) • x + t • (x + w x)‖ ≤ (1 - t) * ‖x‖ + t * ‖x + w x‖ := by
            refine (norm_add_le _ _).trans ?_
            rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (by linarith),
              abs_of_pos ht0]
        _ ≤ 1 := by rw [hr1 x hx]; nlinarith
    have hmapb : ∀ x ∈ ball (0 : E) 1, ‖f x‖ < 1 := fun x hx => by
      rw [hconv]
      have hx1 : ‖x‖ < 1 := by simpa using hx
      calc ‖(1 - t) • x + t • (x + w x)‖ ≤ (1 - t) * ‖x‖ + t * ‖x + w x‖ := by
            refine (norm_add_le _ _).trans ?_
            rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (by linarith),
              abs_of_pos ht0]
        _ < 1 := by rw [hr1 x (ball_subset_closedBall hx)]; nlinarith
    -- the image of the open ball is open
    have hopen : IsOpen (f '' ball (0 : E) 1) := by
      rw [isOpen_iff_mem_nhds]
      rintro _ ⟨x, hx, rfl⟩
      have hxU : x ∈ U := hBU (ball_subset_closedBall hx)
      have hinjA := injective_add (hA x (ball_subset_closedBall hx))
      set e : E ≃L[ℝ] E := (LinearEquiv.ofInjectiveEndo _ hinjA).toContinuousLinearEquiv
      have he : (e : E →L[ℝ] E) = ContinuousLinearMap.id ℝ E + t • fderiv ℝ w x := by
        ext v; rfl
      have hcd : ContDiffAt ℝ 1 f x :=
        contDiffAt_id.add (contDiffAt_const.smul (hw.contDiffAt (hU.mem_nhds hxU)))
      have hs : HasStrictFDerivAt f (e : E →L[ℝ] E) x :=
        hcd.hasStrictFDerivAt (he ▸ hfd x hxU) one_ne_zero
      rw [← hs.map_nhds_eq_of_equiv]
      exact image_mem_map (isOpen_ball.mem_nhds hx)
    have hfcont : ContinuousOn f B := fun x hx =>
      (hfd x (hBU hx)).continuousAt.continuousWithinAt
    have hcl : closure (f '' ball (0 : E) 1) ∩ ball 0 1 ⊆ f '' ball (0 : E) 1 := by
      rintro y ⟨hy, hyb⟩
      have hcB : IsClosed (f '' B) := (hBc.image_of_continuousOn hfcont).isClosed
      obtain ⟨x, hx, rfl⟩ := closure_minimal (image_mono ball_subset_closedBall) hcB hy
      refine ⟨x, ?_, rfl⟩
      have hx1 : ‖x‖ ≤ 1 := by simpa [B] using hx
      rcases hx1.lt_or_eq with h | h
      · simpa using h
      · exfalso
        have : f x = x := by simp [f, hsph x h]
        rw [this] at hyb
        simp [h] at hyb
    have hsurj : ball (0 : E) 1 ⊆ f '' ball (0 : E) 1 :=
      (isPreconnected_ball).subset_of_closure_inter_subset hopen
        ⟨f 0, by simpa using hmapb 0 (by simp), 0, by simp, rfl⟩ hcl
    have hvol : μ (f '' B) = μ B := by
      refine le_antisymm (measure_mono fun y ⟨x, hx, hxy⟩ => ?_) ?_
      · rw [← hxy]; simpa [B] using hmapB x hx
      · rw [Measure.addHaar_closedBall_eq_addHaar_ball]
        exact measure_mono (hsurj.trans (image_mono ball_subset_closedBall))
    have hcv := lintegral_abs_det_fderiv_eq_addHaar_image μ measurableSet_closedBall
      (fun x hx => (hfd x (hBU hx)).hasFDerivWithinAt) hinj
    have hpos : ∀ x ∈ B, 0 < F t x := fun x hx => det_pos (hA x hx)
    have hlin : ∫⁻ x in B, ENNReal.ofReal |(ContinuousLinearMap.id ℝ E + t • fderiv ℝ w x).det| ∂μ =
        ∫⁻ x in B, ENNReal.ofReal (F t x) ∂μ :=
      setLIntegral_congr_fun measurableSet_closedBall fun x hx => by
        rw [abs_of_pos (hpos x hx)]
    rw [hlin, hvol, ← ofReal_integral_eq_lintegral_ofReal (hint t)
      ((ae_restrict_iff' measurableSet_closedBall).2 (Filter.Eventually.of_forall
        fun x hx => (hpos x hx).le))] at hcv
    have hfin : μ B ≠ ⊤ := hBc.measure_lt_top.ne
    rw [← hcv, ENNReal.toReal_ofReal (integral_nonneg_of_ae ((ae_restrict_iff'
      measurableSet_closedBall).2 (Filter.Eventually.of_forall fun x hx => (hpos x hx).le)))]
  -- hence also at `t = 1`, where the integrand vanishes
  have hall := integral_const_of_poly F (Module.finrank ℝ E)
    (fun x => det_poly (fderiv ℝ w x)) hint hε hsmall 1
  have h0 : ∫ x, F 1 x ∂(μ.restrict B) = 0 := by
    refine (setIntegral_congr_fun measurableSet_closedBall fun x hx => ?_).trans (integral_zero _ _)
    simpa [F] using hdet x hx
  have hBpos : 0 < (μ B).toReal :=
    ENNReal.toReal_pos (measure_closedBall_pos μ 0 one_pos).ne' hBc.measure_lt_top.ne
  rw [hall] at h0
  linarith

/-! ### Brouwer's fixed point theorem -/

/-- Brouwer for `C¹` maps of the closed unit ball. -/
theorem brouwer_smooth {p : E → E} (hp : ContDiff ℝ 1 p)
    (hpB : ∀ x ∈ closedBall (0 : E) 1, ‖p x‖ ≤ 1) : ∃ x ∈ closedBall (0 : E) 1, p x = x := by
  by_contra hcon
  push_neg at hcon
  rcases subsingleton_or_nontrivial E with hE | hE
  · exact hcon 0 (by simp) (Subsingleton.elim _ _)
  · have hsub := subset_UU hpB hcon
    exact no_retraction (isOpen_UU hp.continuous) hsub (contDiffOn_ww hp)
      (fun x hx => norm_r (hsub hx)) (fun x hx => ww_sphere hpB hcon hx)
      (fun x hx => det_Dr hp (hsub hx))

/-- The radial projection onto the closed unit ball. -/
def proj (x : E) : E := (max 1 ‖x‖)⁻¹ • x

lemma continuous_proj : Continuous (proj (E := E)) :=
  ((continuous_const.max continuous_norm).inv₀ fun x => (lt_of_lt_of_le one_pos
    (le_max_left _ _)).ne').smul continuous_id

lemma proj_mem (x : E) : proj x ∈ closedBall (0 : E) 1 := by
  have h1 : 0 < max 1 ‖x‖ := lt_of_lt_of_le one_pos (le_max_left _ _)
  rw [mem_closedBall_zero_iff, proj, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos h1,
    inv_mul_le_iff₀ h1, mul_one]
  exact le_max_right _ _

lemma proj_eq {x : E} (hx : x ∈ closedBall (0 : E) 1) : proj x = x := by
  have : max 1 ‖x‖ = 1 := max_eq_left (by simpa using hx)
  simp [proj, this]

/-- **Brouwer's fixed point theorem** on the closed unit ball. -/
theorem brouwer_unit {f : E → E} (hf : ContinuousOn f (closedBall (0 : E) 1))
    (hmaps : ∀ x ∈ closedBall (0 : E) 1, ‖f x‖ ≤ 1) : ∃ x ∈ closedBall (0 : E) 1, f x = x := by
  by_contra hcon
  push_neg at hcon
  set B := closedBall (0 : E) 1
  have hBc : IsCompact B := isCompact_closedBall 0 1
  have hdc : ContinuousOn (fun x => ‖x - f x‖) B := (continuousOn_id.sub hf).norm
  obtain ⟨x₀, hx₀, hmin⟩ := hBc.exists_isMinOn ⟨0, by simp [B]⟩ hdc
  set δ := ‖x₀ - f x₀‖
  have hδ : 0 < δ := norm_pos_iff.2 (sub_ne_zero.2 (hcon x₀ hx₀).symm)
  have hδle : ∀ x ∈ B, δ ≤ ‖x - f x‖ := fun x hx => hmin hx
  set ε := δ / 4
  have hε : 0 < ε := by positivity
  have hft : Continuous (f ∘ proj) := hf.comp_continuous continuous_proj proj_mem
  obtain ⟨g₀, hg₀, hap, -⟩ := hft.exists_contDiff_approx (1 : ℕ∞) (ε := fun _ => ε)
    continuous_const fun _ => hε
  set g : E → E := fun x => (1 + ε)⁻¹ • g₀ x
  have hg : ContDiff ℝ 1 g := contDiff_const.smul hg₀
  have hfx : ∀ x ∈ B, ‖g₀ x - f x‖ < ε := fun x hx => by
    have := hap x; rwa [dist_eq_norm, Function.comp_apply, proj_eq hx] at this
  have hg₀n : ∀ x ∈ B, ‖g₀ x‖ ≤ 1 + ε := fun x hx => by
    have h1 := norm_le_insert' (g₀ x) (f x)
    have := hfx x hx
    have := hmaps x hx
    linarith [norm_sub_norm_le (g₀ x) (f x)]
  have h1ε : 0 < 1 + ε := by linarith
  have hgB : ∀ x ∈ B, ‖g x‖ ≤ 1 := fun x hx => by
    simp only [g, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos h1ε]
    rw [inv_mul_le_iff₀ h1ε, mul_one]; exact hg₀n x hx
  obtain ⟨x, hx, hgx⟩ := brouwer_smooth hg hgB
  have hgg : ‖g x - g₀ x‖ ≤ ε := by
    have e : g x - g₀ x = (-(ε / (1 + ε))) • g₀ x := by
      simp only [g]
      rw [show -(ε / (1 + ε)) = (1 + ε)⁻¹ - 1 by field_simp; ring, sub_smul, one_smul]
    rw [e, norm_smul, norm_neg, Real.norm_eq_abs, abs_of_pos (by positivity)]
    calc ε / (1 + ε) * ‖g₀ x‖ ≤ ε / (1 + ε) * (1 + ε) :=
          mul_le_mul_of_nonneg_left (hg₀n x hx) (by positivity)
      _ = ε := by field_simp
  have : ‖x - f x‖ < δ := by
    calc ‖x - f x‖ = ‖(g x - g₀ x) + (g₀ x - f x)‖ := by rw [hgx]; abel_nf
      _ ≤ ‖g x - g₀ x‖ + ‖g₀ x - f x‖ := norm_add_le _ _
      _ < ε + ε := by linarith [hfx x hx]
      _ < δ := by simp only [ε]; linarith
  exact absurd (hδle x hx) (not_le.2 this)

/-- **Brouwer's fixed point theorem** on a closed ball. -/
theorem brouwer {f : E → E} {c : E} {R : ℝ} (hR : 0 ≤ R) (hf : ContinuousOn f (closedBall c R))
    (hmaps : MapsTo f (closedBall c R) (closedBall c R)) : ∃ x ∈ closedBall c R, f x = x := by
  rcases hR.lt_or_eq with hR | hR
  · set h : E → E := fun x => R⁻¹ • (f (c + R • x) - c)
    have hin : ∀ x ∈ closedBall (0 : E) 1, c + R • x ∈ closedBall c R := fun x hx => by
      rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_pos hR]
      have : ‖x‖ ≤ 1 := by simpa using hx
      nlinarith
    have hc : ContinuousOn h (closedBall (0 : E) 1) :=
      continuousOn_const.smul ((hf.comp (continuousOn_const.add (continuousOn_const.smul
        continuousOn_id)) hin).sub continuousOn_const)
    have hm : ∀ x ∈ closedBall (0 : E) 1, ‖h x‖ ≤ 1 := fun x hx => by
      have := hmaps (hin x hx)
      rw [mem_closedBall, dist_eq_norm] at this
      simp only [h, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hR]
      rw [inv_mul_le_iff₀ hR, mul_one]; exact this
    obtain ⟨x, hx, hfx⟩ := brouwer_unit hc hm
    refine ⟨c + R • x, hin x hx, ?_⟩
    have : f (c + R • x) - c = R • x := by
      have := congrArg (fun v => R • v) hfx
      simpa [h, smul_smul, hR.ne'] using this
    exact sub_eq_iff_eq_add'.1 this
  · subst hR
    refine ⟨c, by simp, ?_⟩
    have := hmaps (show c ∈ closedBall c 0 by simp)
    simpa using this

/-! ### Continuation (Leray–Schauder with a constant start) -/

/-- The radial projection onto `closedBall 0 R`. -/
def projR (R : ℝ) (x : E) : E := R • proj (R⁻¹ • x)

lemma continuous_projR (R : ℝ) : Continuous (projR (E := E) R) :=
  continuous_const.smul (continuous_proj.comp (continuous_const.smul continuous_id))

lemma projR_mem {R : ℝ} (hR : 0 < R) (x : E) : projR R x ∈ closedBall (0 : E) R := by
  have := proj_mem (R⁻¹ • x)
  rw [mem_closedBall_zero_iff] at this ⊢
  rw [projR, norm_smul, Real.norm_eq_abs, abs_of_pos hR]
  nlinarith [norm_nonneg (proj (R⁻¹ • x))]

lemma projR_eq {R : ℝ} (hR : 0 < R) {x : E} (hx : x ∈ closedBall (0 : E) R) : projR R x = x := by
  have : R⁻¹ • x ∈ closedBall (0 : E) 1 := by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hR),
      inv_mul_le_iff₀ hR, mul_one]
    simpa using hx
  rw [projR, proj_eq this, smul_smul, mul_inv_cancel₀ hR.ne', one_smul]

/-- **Continuation.** Let `F : [0,1] × B̄_R → E` be continuous with `F₀ ≡ c`, `‖c‖ < R`, and suppose no `F_τ` has
a fixed point on the sphere `‖x‖ = R`. Then `F₁` has a fixed point. (The fixed points of all `F_τ` form a compact set
`Σ`; with a Urysohn function `φ` equal to `1` on `Σ` and `0` off the open ball, Brouwer applies to
`x ↦ F_{φ(x)}(π_R x)` on a large ball.) -/
theorem fixed_of_homotopy {F : ℝ → E → E} {R : ℝ}
    (hF : ContinuousOn (fun q : ℝ × E => F q.1 q.2) (Icc 0 1 ×ˢ closedBall 0 R)) {c : E}
    (hF0 : ∀ x ∈ closedBall (0 : E) R, F 0 x = c) (hc : ‖c‖ < R)
    (hbd : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ x ∈ closedBall (0 : E) R, F τ x = x → ‖x‖ < R) :
    ∃ x ∈ closedBall (0 : E) R, F 1 x = x := by
  have hR : 0 < R := lt_of_le_of_lt (norm_nonneg c) hc
  have hcB : c ∈ closedBall (0 : E) R := by simpa using hc.le
  rcases subsingleton_or_nontrivial E with hE | hE
  · exact ⟨c, hcB, Subsingleton.elim _ _⟩
  set K0 := Icc (0 : ℝ) 1 ×ˢ closedBall (0 : E) R
  have hK0 : IsCompact K0 := isCompact_Icc.prod (isCompact_closedBall 0 R)
  -- the fixed-point set
  set K := K0 ∩ (fun q : ℝ × E => F q.1 q.2 - q.2) ⁻¹' {0}
  have hKc : IsCompact K := hK0.of_isClosed_subset
    ((hF.sub continuousOn_snd).preimage_isClosed_of_isClosed hK0.isClosed isClosed_singleton)
    Set.inter_subset_left
  set S := Prod.snd '' K
  have hSc : IsClosed S := (hKc.image continuous_snd).isClosed
  have hcS : c ∈ S := ⟨(0, c), ⟨⟨⟨le_rfl, zero_le_one⟩, hcB⟩, by simp [hF0 c hcB]⟩, rfl⟩
  have hSmem : ∀ x ∈ S, ∃ τ ∈ Icc (0 : ℝ) 1, x ∈ closedBall (0 : E) R ∧ F τ x = x := by
    rintro x ⟨⟨τ, y⟩, ⟨⟨hτ, hy⟩, hfy⟩, rfl⟩
    exact ⟨τ, hτ, hy, sub_eq_zero.1 hfy⟩
  have hSlt : ∀ x ∈ S, ‖x‖ < R := fun x hx => by
    obtain ⟨τ, hτ, hxB, hfx⟩ := hSmem x hx
    exact hbd τ hτ x hxB hfx
  -- the complement of the open ball
  set A := {x : E | R ≤ ‖x‖}
  have hAc : IsClosed A := isClosed_le continuous_const continuous_norm
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  have hAne : A.Nonempty := ⟨(R / ‖v‖) • v, by
    simp only [A, Set.mem_setOf_eq, norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos hR,
      abs_norm]
    rw [div_mul_cancel₀ _ (norm_ne_zero_iff.2 hv)]⟩
  have hden : ∀ x, 0 < infDist x A + infDist x S := fun x => by
    rcases (infDist_nonneg (x := x) (s := A)).lt_or_eq with h | h
    · exact add_pos_of_pos_of_nonneg h infDist_nonneg
    · rcases (infDist_nonneg (x := x) (s := S)).lt_or_eq with h' | h'
      · exact add_pos_of_nonneg_of_pos infDist_nonneg h'
      · exfalso
        have hxA : x ∈ A := (hAc.mem_iff_infDist_zero hAne).2 h.symm
        have hxS : x ∈ S := (hSc.mem_iff_infDist_zero ⟨c, hcS⟩).2 h'.symm
        exact absurd hxA (not_le.2 (hSlt x hxS))
  set φ : E → ℝ := fun x => infDist x A / (infDist x A + infDist x S)
  have hφc : Continuous φ := (continuous_infDist_pt A).div
    ((continuous_infDist_pt A).add (continuous_infDist_pt S)) fun x => (hden x).ne'
  have hφI : ∀ x, φ x ∈ Icc (0 : ℝ) 1 := fun x =>
    ⟨div_nonneg infDist_nonneg (hden x).le,
      (div_le_one (hden x)).2 (le_add_of_nonneg_right infDist_nonneg)⟩
  have hφA : ∀ x ∈ A, φ x = 0 := fun x hx => by
    simp [φ, infDist_zero_of_mem hx]
  have hφS : ∀ x ∈ S, φ x = 1 := fun x hx => by
    have h0 : infDist x S = 0 := infDist_zero_of_mem hx
    have h1 : infDist x A ≠ 0 := by
      intro h; have := hden x; rw [h, h0] at this; simp at this
    simp [φ, h0, h1]
  -- the auxiliary map
  set G : E → E := fun x => F (φ x) (projR R x)
  have hGc : Continuous G := hF.comp_continuous (hφc.prodMk (continuous_projR R))
    fun x => ⟨hφI x, projR_mem hR x⟩
  obtain ⟨M, hM⟩ := hK0.exists_bound_of_continuousOn hF
  set M' := max M R
  have hGM : ∀ x, ‖G x‖ ≤ M' := fun x =>
    (hM (φ x, projR R x) ⟨hφI x, projR_mem hR x⟩).trans (le_max_left _ _)
  obtain ⟨x, -, hx⟩ := brouwer (c := (0 : E)) (R := M') (le_max_of_le_right hR.le) hGc.continuousOn
    fun y _ => mem_closedBall_zero_iff.2 (hGM y)
  -- the fixed point lies in the open ball
  have hxR : ‖x‖ < R := by
    by_contra hge
    push_neg at hge
    have : G x = c := by simp only [G]; rw [hφA x hge]; exact hF0 _ (projR_mem hR x)
    rw [this] at hx
    rw [← hx] at hge
    exact absurd hge (not_le.2 hc)
  have hxB : x ∈ closedBall (0 : E) R := by simpa using hxR.le
  have hfx : F (φ x) x = x := by
    have := hx; simp only [G, projR_eq hR hxB] at this; exact this
  have hxS : x ∈ S := ⟨(φ x, x), ⟨⟨hφI x, hxB⟩, by simp [hfx]⟩, rfl⟩
  refine ⟨x, hxB, ?_⟩
  rw [← hφS x hxS]; exact hfx

/-! ### Projection onto a closed convex set -/

section CProj

variable {D : Set E} (hne : D.Nonempty) (hcl : IsClosed D) (hcv : Convex ℝ D)

/-- The metric projection onto a closed convex set. -/
def cproj (x : E) : E :=
  Classical.choose (exists_norm_eq_iInf_of_complete_convex hne hcl.isComplete hcv x)

lemma cproj_mem (x : E) : cproj hne hcl hcv x ∈ D :=
  (Classical.choose_spec (exists_norm_eq_iInf_of_complete_convex hne hcl.isComplete hcv x)).1

lemma cproj_inner (x : E) : ∀ w ∈ D, ⟪x - cproj hne hcl hcv x, w - cproj hne hcl hcv x⟫ ≤ 0 :=
  (norm_eq_iInf_iff_real_inner_le_zero hcv (cproj_mem hne hcl hcv x)).1
    (Classical.choose_spec (exists_norm_eq_iInf_of_complete_convex hne hcl.isComplete hcv x)).2

lemma cproj_eq {x : E} (hx : x ∈ D) : cproj hne hcl hcv x = x := by
  set y := cproj hne hcl hcv x
  have h := cproj_inner hne hcl hcv x x hx
  have : ⟪x - y, x - y⟫ ≤ 0 := h
  rw [real_inner_self_eq_norm_sq] at this
  exact (sub_eq_zero.1 (norm_eq_zero.1 (by nlinarith [norm_nonneg (x - y)]))).symm

lemma cproj_lip (x x' : E) : ‖cproj hne hcl hcv x - cproj hne hcl hcv x'‖ ≤ ‖x - x'‖ := by
  set y := cproj hne hcl hcv x
  set y' := cproj hne hcl hcv x'
  have h1 := cproj_inner hne hcl hcv x y' (cproj_mem hne hcl hcv x')
  have h2 := cproj_inner hne hcl hcv x' y (cproj_mem hne hcl hcv x)
  have h3 : ‖y - y'‖ ^ 2 ≤ ⟪x - x', y - y'⟫ := by
    have e : ⟪x - x', y - y'⟫ - ‖y - y'‖ ^ 2 =
        -⟪x - y, y' - y⟫ - ⟪x' - y', y - y'⟫ := by
      rw [← real_inner_self_eq_norm_sq]
      simp only [inner_sub_left, inner_sub_right, real_inner_comm]; ring
    linarith
  have h4 := real_inner_le_norm (x - x') (y - y')
  rcases (norm_nonneg (y - y')).lt_or_eq with h | h
  · nlinarith
  · rw [← h]; exact norm_nonneg _

lemma continuous_cproj : Continuous (cproj hne hcl hcv) :=
  LipschitzWith.continuous (K := 1) (LipschitzWith.of_dist_le_mul fun x x' => by
    simpa [dist_eq_norm] using cproj_lip hne hcl hcv x x')

end CProj

end FrozenCGMT.Brouwer
