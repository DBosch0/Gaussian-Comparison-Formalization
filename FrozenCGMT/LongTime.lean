/-
Paper I, `thm:longtime` (long-time limit of gradient descent).

Part (i) (`gd_longtime`): gradient descent `w_{t+1} = w_t - η G(w_t)` in a real Hilbert space.
Hypothesis (S) is encoded as: for any `x, y` in the ball `B = closedBall w₀ ϱ`,
`G y - G x = H̄ (y - x)` for a symmetric `H̄` with `μ ≤ H̄ ≤ L` (the averaged Hessian of the proof).
If `ηL ≤ 1` and `‖G w₀‖ < μ ϱ`, then for all `t`:
  `‖G w_t‖ ≤ (1-ημ)^t ‖G w₀‖`, `‖w_t - w₀‖ ≤ ‖G w₀‖/μ`, the iterates converge to some `wlim` with
  `‖w_t - wlim‖ ≤ (1-ημ)^t ‖G w₀‖ / μ`, `G wlim = 0`, and `wlim` is the unique zero of `G` in `B`.
(The paper's normalisation `p^{-1/2}‖·‖` and the shift `t ↦ t - T₀` are immaterial.)

Parts (ii)–(iii) (`limits_commute`): the triangle-inequality argument that turns
"`W₂(L̂_T, L̂_∞) ≤ r_T` uniformly in `n`" and "`W₂(L̂_T, L_T) → 0` as `n → ∞` for each `T`"
into existence of `L_∞ = lim_T L_T`, the rate `W₂(L_T, L_∞) ≤ r_T`, and `W₂(L̂_∞, L_∞) → 0`.
It is stated in an arbitrary complete metric space (e.g. the Wasserstein space), for deterministic
sequences; the paper's version holds on events of probability tending to one, which is not formalised.
-/
import Mathlib

open Filter Topology Metric RealInnerProductSpace

namespace FrozenCGMT

section Contraction

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Cauchy–Schwarz for a symmetric positive semidefinite operator. -/
lemma psd_cauchySchwarz (A : E →L[ℝ] E) (hsym : ∀ u v, ⟪A u, v⟫ = ⟪u, A v⟫)
    (hpos : ∀ u, 0 ≤ ⟪A u, u⟫) (x y : E) :
    ⟪A x, y⟫ ^ 2 ≤ ⟪A x, x⟫ * ⟪A y, y⟫ := by
  have hq : ∀ t : ℝ, 0 ≤ ⟪A y, y⟫ * (t * t) + 2 * ⟪A x, y⟫ * t + ⟪A x, x⟫ := by
    intro t
    have h := hpos (x + t • y)
    have hyx : ⟪A y, x⟫ = ⟪A x, y⟫ := by rw [hsym, real_inner_comm]
    simp only [map_add, map_smul, inner_add_left, inner_add_right, inner_smul_left,
      inner_smul_right, RCLike.conj_to_real, hyx] at h
    nlinarith
  have := discrim_le_zero hq
  unfold discrim at this
  nlinarith

/-- **One step of `thm:longtime` (i)**: `‖(I - η H) g‖ ≤ (1 - ημ) ‖g‖` for symmetric `H` with
`μ ≤ H ≤ L` and `ηL ≤ 1`. -/
theorem gd_contraction (H : E →L[ℝ] E) (hsym : ∀ u v, ⟪H u, v⟫ = ⟪u, H v⟫) {μ L η : ℝ}
    (hlow : ∀ u, μ * ‖u‖ ^ 2 ≤ ⟪H u, u⟫) (hup : ∀ u, ⟪H u, u⟫ ≤ L * ‖u‖ ^ 2)
    (hη : 0 ≤ η) (hηL : η * L ≤ 1) (hμL : μ ≤ L) (g : E) :
    ‖g - η • H g‖ ≤ (1 - η * μ) * ‖g‖ := by
  set A : E →L[ℝ] E := ContinuousLinearMap.id ℝ E - η • H
  set c := 1 - η * μ
  have hc : 0 ≤ c := by nlinarith
  have hA : ∀ u, A u = u - η • H u := fun u => rfl
  have hAin : ∀ u, ⟪A u, u⟫ = ‖u‖ ^ 2 - η * ⟪H u, u⟫ := by
    intro u; rw [hA, inner_sub_left, inner_smul_left, real_inner_self_eq_norm_sq]; rfl
  have hsymA : ∀ u v, ⟪A u, v⟫ = ⟪u, A v⟫ := by
    intro u v
    rw [hA, hA, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, hsym]; rfl
  have hposA : ∀ u, 0 ≤ ⟪A u, u⟫ := by
    intro u; rw [hAin]; have := hup u; nlinarith [sq_nonneg ‖u‖]
  have hupA : ∀ u, ⟪A u, u⟫ ≤ c * ‖u‖ ^ 2 := by
    intro u; rw [hAin]; have := hlow u; nlinarith [sq_nonneg ‖u‖]
  rw [← hA]
  set y := A g
  have hcs := psd_cauchySchwarz A hsymA hposA g y
  have hyy : ⟪A g, y⟫ = ‖y‖ ^ 2 := real_inner_self_eq_norm_sq y
  rw [hyy] at hcs
  have h1 := hupA g
  have h2 := hupA y
  have h3 : ‖y‖ ^ 2 * ‖y‖ ^ 2 ≤ (c * ‖g‖ ^ 2) * (c * ‖y‖ ^ 2) := by
    have := hposA y
    calc ‖y‖ ^ 2 * ‖y‖ ^ 2 = (‖y‖ ^ 2) ^ 2 := by ring
      _ ≤ ⟪A g, g⟫ * ⟪A y, y⟫ := hcs
      _ ≤ (c * ‖g‖ ^ 2) * (c * ‖y‖ ^ 2) := by
        apply mul_le_mul h1 h2 this (by positivity)
  have hy2 : ‖y‖ ^ 2 ≤ (c * ‖g‖) ^ 2 := by
    rcases (sq_nonneg ‖y‖).lt_or_eq with hpos | hzero
    · have h3' : ‖y‖ ^ 2 * ‖y‖ ^ 2 ≤ (c * ‖g‖) ^ 2 * ‖y‖ ^ 2 := by
        have e : (c * ‖g‖ ^ 2) * (c * ‖y‖ ^ 2) = (c * ‖g‖) ^ 2 * ‖y‖ ^ 2 := by ring
        linarith
      exact le_of_mul_le_mul_right h3' hpos
    · rw [← hzero]; positivity
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp hy2

/-- Partial geometric sums: `η ∑_{s<t} (1-ημ)^s ≤ 1/μ`. -/
lemma eta_geom_le {η μ : ℝ} (hημ : 0 < η * μ) (hημ1 : η * μ ≤ 1) (hμ : 0 < μ) (t : ℕ) :
    η * ∑ s ∈ Finset.range t, (1 - η * μ) ^ s ≤ 1 / μ := by
  have hη : 0 < η := by
    by_contra h; push Not at h; nlinarith
  have hgeom := geom_sum_eq (x := 1 - η * μ) (by linarith) t
  rw [hgeom]
  have hpow : 0 ≤ (1 - η * μ) ^ t := pow_nonneg (by linarith) t
  rw [show (1 - η * μ - 1) = -(η * μ) by ring]
  rw [div_neg, ← neg_div, neg_sub, mul_div_assoc', div_le_div_iff₀ (by positivity) hμ]
  nlinarith

/-- **`thm:longtime` (i)**, bounds along the trajectory. -/
theorem gd_longtime_bounds (G : E → E) (w : ℕ → E) {η μ L ϱ : ℝ}
    (hw : ∀ t, w (t + 1) = w t - η • G (w t))
    (hS : ∀ x ∈ closedBall (w 0) ϱ, ∀ y ∈ closedBall (w 0) ϱ, ∃ H : E →L[ℝ] E,
      (∀ u v, ⟪H u, v⟫ = ⟪u, H v⟫) ∧ (∀ u, μ * ‖u‖ ^ 2 ≤ ⟪H u, u⟫) ∧
      (∀ u, ⟪H u, u⟫ ≤ L * ‖u‖ ^ 2) ∧ G y - G x = H (y - x))
    (hμ : 0 < μ) (hη : 0 < η) (hηL : η * L ≤ 1) (hμL : μ ≤ L)
    (hg0 : ‖G (w 0)‖ < μ * ϱ) :
    ∀ t, ‖G (w t)‖ ≤ (1 - η * μ) ^ t * ‖G (w 0)‖ ∧
      ‖w t - w 0‖ ≤ η * (∑ s ∈ Finset.range t, (1 - η * μ) ^ s) * ‖G (w 0)‖ := by
  have hημ : 0 < η * μ := mul_pos hη hμ
  have hημ1 : η * μ ≤ 1 := by nlinarith
  have hball : ∀ t, η * (∑ s ∈ Finset.range t, (1 - η * μ) ^ s) * ‖G (w 0)‖ ≤ ϱ := by
    intro t
    have := eta_geom_le hημ hημ1 hμ t
    have hϱ : ‖G (w 0)‖ / μ ≤ ϱ := by rw [div_le_iff₀ hμ]; linarith
    calc η * (∑ s ∈ Finset.range t, (1 - η * μ) ^ s) * ‖G (w 0)‖
        ≤ 1 / μ * ‖G (w 0)‖ := mul_le_mul_of_nonneg_right this (norm_nonneg _)
      _ = ‖G (w 0)‖ / μ := by ring
      _ ≤ ϱ := hϱ
  intro t
  induction t with
  | zero => simp
  | succ t ih =>
    obtain ⟨ihG, ihw⟩ := ih
    have hwt : w t ∈ closedBall (w 0) ϱ := by
      rw [mem_closedBall, dist_eq_norm]; exact ihw.trans (hball t)
    have hdisp : ‖w (t + 1) - w 0‖ ≤
        η * (∑ s ∈ Finset.range (t + 1), (1 - η * μ) ^ s) * ‖G (w 0)‖ := by
      rw [hw, Finset.sum_range_succ]
      calc ‖w t - η • G (w t) - w 0‖ = ‖(w t - w 0) - η • G (w t)‖ := by congr 1; abel
        _ ≤ ‖w t - w 0‖ + ‖η • G (w t)‖ := norm_sub_le _ _
        _ ≤ η * (∑ s ∈ Finset.range t, (1 - η * μ) ^ s) * ‖G (w 0)‖ +
              η * ((1 - η * μ) ^ t * ‖G (w 0)‖) := by
          rw [norm_smul, Real.norm_of_nonneg hη.le]; gcongr
        _ = _ := by ring
    have hwt1 : w (t + 1) ∈ closedBall (w 0) ϱ := by
      rw [mem_closedBall, dist_eq_norm]; exact hdisp.trans (hball (t + 1))
    refine ⟨?_, hdisp⟩
    obtain ⟨H, hsym, hlow, hup, hGH⟩ := hS (w t) hwt (w (t + 1)) hwt1
    have hstep : G (w (t + 1)) = G (w t) - η • H (G (w t)) := by
      have : w (t + 1) - w t = -(η • G (w t)) := by rw [hw]; abel
      rw [sub_eq_iff_eq_add.mp hGH, this, map_neg, map_smul]; abel
    rw [hstep, pow_succ]
    calc ‖G (w t) - η • H (G (w t))‖ ≤ (1 - η * μ) * ‖G (w t)‖ :=
          gd_contraction H hsym hlow hup hη.le hηL hμL _
      _ ≤ (1 - η * μ) * ((1 - η * μ) ^ t * ‖G (w 0)‖) :=
          mul_le_mul_of_nonneg_left ihG (by linarith)
      _ = _ := by ring

/-- **`thm:longtime` (i)**, convergence, criticality and uniqueness in the ball. -/
theorem gd_longtime [CompleteSpace E] (G : E → E) (hGc : Continuous G) (w : ℕ → E) {η μ L ϱ : ℝ}
    (hw : ∀ t, w (t + 1) = w t - η • G (w t))
    (hS : ∀ x ∈ closedBall (w 0) ϱ, ∀ y ∈ closedBall (w 0) ϱ, ∃ H : E →L[ℝ] E,
      (∀ u v, ⟪H u, v⟫ = ⟪u, H v⟫) ∧ (∀ u, μ * ‖u‖ ^ 2 ≤ ⟪H u, u⟫) ∧
      (∀ u, ⟪H u, u⟫ ≤ L * ‖u‖ ^ 2) ∧ G y - G x = H (y - x))
    (hμ : 0 < μ) (hη : 0 < η) (hηL : η * L ≤ 1) (hμL : μ ≤ L)
    (hg0 : ‖G (w 0)‖ < μ * ϱ) :
    ∃ wlim : E, Tendsto w atTop (𝓝 wlim) ∧
      (∀ t, ‖w t - wlim‖ ≤ (1 - η * μ) ^ t * ‖G (w 0)‖ / μ) ∧
      G wlim = 0 ∧ wlim ∈ closedBall (w 0) ϱ ∧
      (∀ z ∈ closedBall (w 0) ϱ, G z = 0 → z = wlim) := by
  have hb := gd_longtime_bounds G w hw hS hμ hη hηL hμL hg0
  have hημ : 0 < η * μ := mul_pos hη hμ
  have hημ1 : η * μ ≤ 1 := by nlinarith
  set r := 1 - η * μ
  have hr0 : 0 ≤ r := by simp only [r]; linarith
  have hr1 : r < 1 := by simp only [r]; linarith
  set g0 := ‖G (w 0)‖
  have hstep : ∀ t, dist (w t) (w (t + 1)) ≤ (η * g0) * r ^ t := by
    intro t
    rw [dist_eq_norm, hw, sub_sub_cancel, norm_smul, Real.norm_of_nonneg hη.le]
    calc η * ‖G (w t)‖ ≤ η * (r ^ t * g0) := by gcongr; exact (hb t).1
      _ = η * g0 * r ^ t := by ring
  obtain ⟨wlim, hlim⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric r (η * g0) hr1 hstep)
  refine ⟨wlim, hlim, ?_, ?_, ?_, ?_⟩
  · intro t
    have := dist_le_of_le_geometric_of_tendsto r (η * g0) hr1 hstep hlim t
    rw [dist_eq_norm] at this
    calc ‖w t - wlim‖ ≤ η * g0 * r ^ t / (1 - r) := this
      _ = r ^ t * g0 / μ := by
        simp only [r]; field_simp; ring
  · -- `G (w t) → G wlim` and `‖G (w t)‖ ≤ r^t g0 → 0`.
    have h1 : Tendsto (fun t => G (w t)) atTop (𝓝 (G wlim)) := (hGc.tendsto wlim).comp hlim
    have h2 : Tendsto (fun t => G (w t)) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hgeo : Tendsto (fun t => r ^ t * g0) atTop (𝓝 0) := by
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).mul_const g0
      exact squeeze_zero (fun _ => norm_nonneg _) (fun t => (hb t).1) hgeo
    exact tendsto_nhds_unique h1 h2
  · have hmem : ∀ t, w t ∈ closedBall (w 0) ϱ := by
      intro t
      rw [mem_closedBall, dist_eq_norm]
      refine (hb t).2.trans ?_
      have := eta_geom_le hημ hημ1 hμ t
      have hϱ : g0 / μ ≤ ϱ := by rw [div_le_iff₀ hμ]; linarith
      calc η * (∑ s ∈ Finset.range t, (1 - η * μ) ^ s) * g0 ≤ 1 / μ * g0 :=
            mul_le_mul_of_nonneg_right this (norm_nonneg _)
        _ = g0 / μ := by ring
        _ ≤ ϱ := hϱ
    exact isClosed_closedBall.mem_of_tendsto hlim (Eventually.of_forall hmem)
  · intro z hz hGz
    have hwlimmem : wlim ∈ closedBall (w 0) ϱ := by
      have hmem : ∀ t, w t ∈ closedBall (w 0) ϱ := by
        intro t
        rw [mem_closedBall, dist_eq_norm]
        refine (hb t).2.trans ?_
        have := eta_geom_le hημ hημ1 hμ t
        have hϱ : g0 / μ ≤ ϱ := by rw [div_le_iff₀ hμ]; linarith
        calc η * (∑ s ∈ Finset.range t, (1 - η * μ) ^ s) * g0 ≤ 1 / μ * g0 :=
              mul_le_mul_of_nonneg_right this (norm_nonneg _)
          _ = g0 / μ := by ring
          _ ≤ ϱ := hϱ
      exact isClosed_closedBall.mem_of_tendsto hlim (Eventually.of_forall hmem)
    have hGlim : G wlim = 0 := by
      have h1 : Tendsto (fun t => G (w t)) atTop (𝓝 (G wlim)) := (hGc.tendsto wlim).comp hlim
      have h2 : Tendsto (fun t => G (w t)) atTop (𝓝 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        have hgeo : Tendsto (fun t => r ^ t * g0) atTop (𝓝 0) := by
          simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).mul_const g0
        exact squeeze_zero (fun _ => norm_nonneg _) (fun t => (hb t).1) hgeo
      exact tendsto_nhds_unique h1 h2
    obtain ⟨H, -, hlow, -, hGH⟩ := hS wlim hwlimmem z hz
    rw [hGz, hGlim, sub_zero] at hGH
    have h := hlow (z - wlim)
    rw [← hGH, inner_zero_left] at h
    have : ‖z - wlim‖ ^ 2 ≤ 0 := by nlinarith
    have : ‖z - wlim‖ = 0 := by nlinarith [norm_nonneg (z - wlim)]
    exact sub_eq_zero.mp (norm_eq_zero.mp this)

end Contraction

section Limits

variable {M : Type*} [MetricSpace M] [CompleteSpace M]

/-- **`thm:longtime` (ii)–(iii)**: commutation of `n → ∞` and `T → ∞`.
`Lhat n T` is the empirical law at size `n` and time `T`, `Linf n` the empirical law of the limit
point, `L T` the DMFT law at time `T`, and `r` the (antitone, vanishing) contraction rate. -/
theorem limits_commute (Lhat : ℕ → ℕ → M) (Linf : ℕ → M) (L : ℕ → M) (r : ℕ → ℝ)
    (hr : Antitone r) (hr0 : Tendsto r atTop (𝓝 0))
    (hunif : ∀ᶠ n in atTop, ∀ T, dist (Lhat n T) (Linf n) ≤ r T)
    (hfix : ∀ T, Tendsto (fun n => dist (Lhat n T) (L T)) atTop (𝓝 0)) :
    ∃ Llim : M, Tendsto L atTop (𝓝 Llim) ∧ (∀ T, dist (L T) Llim ≤ r T) ∧
      Tendsto (fun n => dist (Linf n) Llim) atTop (𝓝 0) := by
  -- `dist (L T) (L T') ≤ r T + r T'`
  have hpair : ∀ T T', dist (L T) (L T') ≤ r T + r T' := by
    intro T T'
    have hlim : Tendsto (fun n => dist (Lhat n T) (L T) + r T + r T' + dist (Lhat n T') (L T'))
        atTop (𝓝 (0 + r T + r T' + 0)) :=
      (((hfix T).add tendsto_const_nhds).add tendsto_const_nhds).add (hfix T')
    rw [add_zero, zero_add] at hlim
    refine le_of_tendsto_of_tendsto tendsto_const_nhds hlim ?_
    filter_upwards [hunif] with n hn
    have a1 := dist_triangle (L T) (Lhat n T) (L T')
    have a2 := dist_triangle (Lhat n T) (Linf n) (L T')
    have a3 := dist_triangle (Linf n) (Lhat n T') (L T')
    have c1 := dist_comm (L T) (Lhat n T)
    have c2 := dist_comm (Linf n) (Lhat n T')
    linarith [hn T, hn T']
  have hcauchy : CauchySeq L := by
    refine cauchySeq_of_le_tendsto_0 (fun N => 2 * r N) (fun a b N ha hb => ?_) ?_
    · calc dist (L a) (L b) ≤ r a + r b := hpair a b
        _ ≤ r N + r N := add_le_add (hr ha) (hr hb)
        _ = 2 * r N := by ring
    · simpa using hr0.const_mul 2
  obtain ⟨Llim, hL⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hrate : ∀ T, dist (L T) Llim ≤ r T := by
    intro T
    have h1 : Tendsto (fun T' => dist (L T) (L T')) atTop (𝓝 (dist (L T) Llim)) :=
      tendsto_const_nhds.dist hL
    have h2 : Tendsto (fun T' => r T + r T') atTop (𝓝 (r T + 0)) := tendsto_const_nhds.add hr0
    rw [add_zero] at h2
    exact le_of_tendsto_of_tendsto' h1 h2 (hpair T)
  refine ⟨Llim, hL, hrate, ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨T, hT⟩ := (Metric.tendsto_atTop.mp hr0) (ε / 4) (by positivity)
  have hTr : r T < ε / 4 := by
    have := hT T le_rfl
    rw [Real.dist_eq, sub_zero] at this
    exact (le_abs_self _).trans_lt this
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp hunif
  obtain ⟨N₂, hN₂⟩ := (Metric.tendsto_atTop.mp (hfix T)) (ε / 4) (by positivity)
  refine ⟨max N₁ N₂, fun n hn => ?_⟩
  have h1 := hN₁ n (le_of_max_le_left hn) T
  have h2 := hN₂ n (le_of_max_le_right hn)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg] at h2
  rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg]
  calc dist (Linf n) Llim ≤ dist (Linf n) (Lhat n T) + dist (Lhat n T) (L T) + dist (L T) Llim :=
        dist_triangle4 _ _ _ _
    _ < ε / 4 + ε / 4 + ε / 4 := by
        have := hrate T
        have := dist_comm (Linf n) (Lhat n T)
        linarith
    _ < ε := by linarith

end Limits

end FrozenCGMT
