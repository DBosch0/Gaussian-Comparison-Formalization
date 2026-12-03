/-
**`thm:longtime`(i), deterministic core: gradient descent on a ball of strong convexity.**
Let `F = ∇Φ` with symmetric continuous derivative `DF = ∇²Φ`, and `μ‖v‖² ≤ ⟨∇²Φ(w)v, v⟩ ≤ L‖v‖²` on
`B = B̄(w₀, R)`, `0 < η ≤ 1/L`, `‖∇Φ(w₀)‖ ≤ μR`. Then the iterates `w_{t+1} = w_t − η∇Φ(w_t)` stay in `B`,
`‖∇Φ(w_t)‖ ≤ (1−ημ)^t‖∇Φ(w₀)‖`, `w_t → w_∞` with `‖w_t − w_∞‖ ≤ (1−ημ)^t‖∇Φ(w₀)‖/μ`, `∇Φ(w_∞) = 0`,
`w_∞` is the unique critical point in `B`, `∇²Φ(w_∞) ⪰ μ`, and `w_∞` is a strict minimiser of `Φ` on `B`
(`gd_ball`).

The proof follows the paper: on each segment `[w_t, w_{t+1}] ⊂ B`, `∇Φ(w_{t+1}) = (I − ηH̄)∇Φ(w_t)` with
`H̄ = ∫₀¹ ∇²Φ` (`avgH`), and `‖I − ηH̄‖ ≤ 1 − ημ` (`contr`, via Cauchy–Schwarz for the positive form `I − ηH̄`).
-/
import Mathlib

open MeasureTheory Real Filter Topology Metric Set
open scoped InnerProductSpace RealInnerProductSpace

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace FrozenCGMT.LongTime

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Cauchy–Schwarz for a symmetric positive semidefinite operator. -/
lemma psd_cs {A : E →L[ℝ] E} (hsym : ∀ u v, ⟪A u, v⟫ = ⟪u, A v⟫) (hpos : ∀ v, 0 ≤ ⟪A v, v⟫) (u v : E) :
    ⟪A u, v⟫ ^ 2 ≤ ⟪A u, u⟫ * ⟪A v, v⟫ := by
  have h : ∀ t : ℝ, 0 ≤ ⟪A v, v⟫ * (t * t) + (2 * ⟪A u, v⟫) * t + ⟪A u, u⟫ := fun t => by
    have := hpos (u + t • v)
    simp only [map_add, map_smul, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real] at this
    have e : ⟪A v, u⟫ = ⟪A u, v⟫ := by rw [hsym, real_inner_comm]
    rw [e] at this
    nlinarith
  have := discrim_le_zero h
  unfold discrim at this
  nlinarith

/-- **Contraction**: `‖v − ηHv‖ ≤ (1 − ημ)‖v‖`. -/
lemma contr {H : E →L[ℝ] E} {μ L η : ℝ} (hsym : ∀ u v, ⟪H u, v⟫ = ⟪u, H v⟫)
    (hlow : ∀ v, μ * ‖v‖ ^ 2 ≤ ⟪H v, v⟫) (hup : ∀ v, ⟪H v, v⟫ ≤ L * ‖v‖ ^ 2)
    (hη : 0 < η) (hηL : η * L ≤ 1) (hμL : μ ≤ L) (v : E) :
    ‖v - η • H v‖ ≤ (1 - η * μ) * ‖v‖ := by
  set A : E →L[ℝ] E := ContinuousLinearMap.id ℝ E - η • H
  have hA : ∀ v, A v = v - η • H v := fun v => by simp [A]
  have hAsym : ∀ u v, ⟪A u, v⟫ = ⟪u, A v⟫ := fun u v => by
    rw [hA, hA, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, hsym]
    simp
  have hAq : ∀ v, ⟪A v, v⟫ = ‖v‖ ^ 2 - η * ⟪H v, v⟫ := fun v => by
    rw [hA, inner_sub_left, inner_smul_left, real_inner_self_eq_norm_sq]; simp
  have hc : 0 ≤ 1 - η * μ := by nlinarith
  have hApos : ∀ v, 0 ≤ ⟪A v, v⟫ := fun v => by
    rw [hAq]; nlinarith [hup v, sq_nonneg ‖v‖]
  have hAup : ∀ v, ⟪A v, v⟫ ≤ (1 - η * μ) * ‖v‖ ^ 2 := fun v => by
    rw [hAq]; nlinarith [hlow v]
  rw [← hA]
  have hcs := psd_cs hAsym hApos v (A v)
  rw [real_inner_self_eq_norm_sq] at hcs
  have h1 := hAup v
  have h2 := hAup (A v)
  have h3 : ‖A v‖ ^ 2 * ‖A v‖ ^ 2 ≤ ((1 - η * μ) * ‖v‖ ^ 2) * ((1 - η * μ) * ‖A v‖ ^ 2) := by
    calc ‖A v‖ ^ 2 * ‖A v‖ ^ 2 = (‖A v‖ ^ 2) ^ 2 := by ring
      _ ≤ ⟪A v, v⟫ * ⟪A (A v), A v⟫ := hcs
      _ ≤ _ := mul_le_mul h1 h2 (hApos _) (by positivity)
  rcases (norm_nonneg (A v)).eq_or_lt with h0 | h0
  · rw [← h0]; positivity
  · have h4 : ‖A v‖ ^ 2 ≤ ((1 - η * μ) * ‖v‖) ^ 2 := by
      have hpos : 0 < ‖A v‖ ^ 2 := by positivity
      nlinarith
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 h4

variable {F : E → E} {DF : E → E →L[ℝ] E}

/-- **The averaged Hessian** on a segment in the region of the bounds. -/
lemma avgH (hF : ∀ w, HasFDerivAt F (DF w) w) (hDc : Continuous DF)
    (hsym : ∀ w u v, ⟪DF w u, v⟫ = ⟪u, DF w v⟫) {S : Set E} {μ L : ℝ}
    (hlow : ∀ w ∈ S, ∀ v, μ * ‖v‖ ^ 2 ≤ ⟪DF w v, v⟫) (hup : ∀ w ∈ S, ∀ v, ⟪DF w v, v⟫ ≤ L * ‖v‖ ^ 2)
    {a b : E} (hseg : ∀ s ∈ Icc (0:ℝ) 1, a + s • (b - a) ∈ S) :
    ∃ H : E →L[ℝ] E, F b - F a = H (b - a) ∧ (∀ u v, ⟪H u, v⟫ = ⟪u, H v⟫) ∧
      (∀ v, μ * ‖v‖ ^ 2 ≤ ⟪H v, v⟫) ∧ ∀ v, ⟪H v, v⟫ ≤ L * ‖v‖ ^ 2 := by
  set γ : ℝ → E := fun s => a + s • (b - a)
  have hγc : Continuous γ := by fun_prop
  set K : ℝ → E →L[ℝ] E := fun s => DF (γ s)
  have hKc : Continuous K := hDc.comp hγc
  have hKi : IntervalIntegrable K volume 0 1 := hKc.intervalIntegrable 0 1
  set H := ∫ s in (0:ℝ)..1, K s
  have happ : ∀ v, H v = ∫ s in (0:ℝ)..1, K s v := fun v => ContinuousLinearMap.intervalIntegral_apply hKi v
  have hin : ∀ u v, ⟪H u, v⟫ = ∫ s in (0:ℝ)..1, ⟪K s u, v⟫ := fun u v => by
    rw [happ]
    have h := (innerSL ℝ v).intervalIntegral_comp_comm (μ := volume)
      ((hKc.clm_apply (continuous_const (y := u))).intervalIntegrable (μ := volume) 0 1)
    simp only [innerSL_apply_apply] at h
    rw [real_inner_comm, ← h]
    congr 1; ext s; exact real_inner_comm _ _
  have hcont : ∀ u v, Continuous fun s => ⟪K s u, v⟫ := fun u v =>
    (hKc.clm_apply continuous_const).inner continuous_const
  refine ⟨H, ?_, fun u v => ?_, fun v => ?_, fun v => ?_⟩
  · have hd : ∀ s ∈ uIcc (0:ℝ) 1, HasDerivAt (fun s => F (γ s)) (K s (b - a)) s := fun s _ => by
      have hγ : HasDerivAt γ (b - a) s := by
        show HasDerivAt (fun s : ℝ => a + s • (b - a)) (b - a) s
        simpa using ((hasDerivAt_id s).smul_const (b - a)).const_add a
      exact (hF (γ s)).comp_hasDerivAt s hγ
    rw [happ, intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((hKc.clm_apply continuous_const).intervalIntegrable 0 1)]
    simp [γ]
  · rw [hin, show ⟪u, H v⟫ = ⟪H v, u⟫ from real_inner_comm _ _, hin]
    congr 1; ext s; exact (hsym _ u v).trans (real_inner_comm _ _)
  · rw [hin]
    have : ∫ s in (0:ℝ)..1, μ * ‖v‖ ^ 2 ≤ ∫ s in (0:ℝ)..1, ⟪K s v, v⟫ :=
      intervalIntegral.integral_mono_on zero_le_one intervalIntegrable_const ((hcont v v).intervalIntegrable 0 1)
        fun s hs => hlow _ (hseg s hs) v
    simpa using this
  · rw [hin]
    have : ∫ s in (0:ℝ)..1, ⟪K s v, v⟫ ≤ ∫ s in (0:ℝ)..1, L * ‖v‖ ^ 2 :=
      intervalIntegral.integral_mono_on zero_le_one ((hcont v v).intervalIntegrable 0 1) intervalIntegrable_const
        fun s hs => hup _ (hseg s hs) v
    simpa using this

lemma seg_mem {w0 a b : E} {R : ℝ} (ha : a ∈ closedBall w0 R) (hb : b ∈ closedBall w0 R) :
    ∀ s ∈ Icc (0:ℝ) 1, a + s • (b - a) ∈ closedBall w0 R := fun s hs => by
  have := (convex_closedBall w0 R).add_smul_sub_mem ha hb hs
  exact this

/-- **`thm:longtime`(i), deterministic core.** -/
theorem gd_ball (hF : ∀ w, HasFDerivAt F (DF w) w) (hDc : Continuous DF)
    (hsym : ∀ w u v, ⟪DF w u, v⟫ = ⟪u, DF w v⟫) {w0 : E} {R μ L η : ℝ} (hμ : 0 < μ) (hμL : μ ≤ L)
    (hlow : ∀ w ∈ closedBall w0 R, ∀ v, μ * ‖v‖ ^ 2 ≤ ⟪DF w v, v⟫)
    (hup : ∀ w ∈ closedBall w0 R, ∀ v, ⟪DF w v, v⟫ ≤ L * ‖v‖ ^ 2)
    (hη : 0 < η) (hηL : η * L ≤ 1) (hg : ‖F w0‖ ≤ μ * R)
    (w : ℕ → E) (hw0 : w 0 = w0) (hstep : ∀ t, w (t + 1) = w t - η • F (w t)) :
    (∀ t, w t ∈ closedBall w0 R ∧ ‖F (w t)‖ ≤ (1 - η * μ) ^ t * ‖F w0‖) ∧
    ∃ winf ∈ closedBall w0 R, Tendsto w atTop (𝓝 winf) ∧
      (∀ t, ‖w t - winf‖ ≤ (1 - η * μ) ^ t * ‖F w0‖ / μ) ∧ F winf = 0 ∧
      (∀ z ∈ closedBall w0 R, F z = 0 → z = winf) ∧ (∀ v, μ * ‖v‖ ^ 2 ≤ ⟪DF winf v, v⟫) := by
  set q := 1 - η * μ
  set G := ‖F w0‖
  have hq0 : 0 ≤ q := by nlinarith
  have hq1 : q < 1 := by simp only [q]; nlinarith
  have hR : 0 ≤ R := by have := norm_nonneg (F w0); nlinarith
  -- induction: position, displacement and gradient
  have key : ∀ t, w t ∈ closedBall w0 R ∧ ‖w t - w0‖ ≤ (1 - q ^ t) * G / μ ∧ ‖F (w t)‖ ≤ q ^ t * G := by
    intro t
    induction t with
    | zero => refine ⟨by rw [hw0]; exact mem_closedBall_self hR, by simp [hw0], by simp [hw0, G]⟩
    | succ t ih =>
      obtain ⟨hm, hd, hgt⟩ := ih
      have hdisp : ‖w (t + 1) - w0‖ ≤ (1 - q ^ (t + 1)) * G / μ := by
        rw [hstep]
        calc ‖w t - η • F (w t) - w0‖ = ‖(w t - w0) - η • F (w t)‖ := by abel_nf
          _ ≤ ‖w t - w0‖ + η * ‖F (w t)‖ := by
              refine (norm_sub_le _ _).trans ?_; rw [norm_smul, Real.norm_of_nonneg hη.le]
          _ ≤ (1 - q ^ t) * G / μ + η * (q ^ t * G) := add_le_add hd (mul_le_mul_of_nonneg_left hgt hη.le)
          _ = (1 - q ^ (t + 1)) * G / μ := by simp only [q]; field_simp; ring
      have hmem : w (t + 1) ∈ closedBall w0 R := by
        rw [mem_closedBall, dist_eq_norm]
        refine hdisp.trans ?_
        have hG0 : 0 ≤ G := norm_nonneg _
        have : (1 - q ^ (t + 1)) * G ≤ G := by
          have : 0 ≤ q ^ (t + 1) := pow_nonneg hq0 _
          nlinarith
        calc (1 - q ^ (t + 1)) * G / μ ≤ G / μ := div_le_div_of_nonneg_right this hμ.le
          _ ≤ R := by rw [div_le_iff₀ hμ]; linarith
      obtain ⟨H, hH, hHs, hHl, hHu⟩ := avgH hF hDc hsym hlow hup (seg_mem hm hmem)
      have hgrad : F (w (t + 1)) = F (w t) - η • H (F (w t)) := by
        have : F (w (t + 1)) = F (w t) + H (w (t + 1) - w t) := by rw [← hH]; abel
        rw [this, hstep, show w t - η • F (w t) - w t = -(η • F (w t)) by abel, map_neg, map_smul]
        abel
      refine ⟨hmem, hdisp, ?_⟩
      rw [hgrad]
      calc ‖F (w t) - η • H (F (w t))‖ ≤ q * ‖F (w t)‖ := contr hHs hHl hHu hη hηL hμL _
        _ ≤ q * (q ^ t * G) := mul_le_mul_of_nonneg_left hgt hq0
        _ = q ^ (t + 1) * G := by ring
  -- Cauchy sequence and limit
  have hstepd : ∀ t, dist (w t) (w (t + 1)) ≤ (η * G) * q ^ t := fun t => by
    rw [dist_eq_norm, hstep, show w t - (w t - η • F (w t)) = η • F (w t) by abel, norm_smul,
      Real.norm_of_nonneg hη.le]
    calc η * ‖F (w t)‖ ≤ η * (q ^ t * G) := mul_le_mul_of_nonneg_left (key t).2.2 hη.le
      _ = η * G * q ^ t := by ring
  obtain ⟨winf, hlim⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric q (η * G) hq1 hstepd)
  have hwinf : winf ∈ closedBall w0 R :=
    isClosed_closedBall.mem_of_tendsto hlim (Filter.Eventually.of_forall fun t => (key t).1)
  have hrate : ∀ t, ‖w t - winf‖ ≤ q ^ t * G / μ := fun t => by
    have := dist_le_of_le_geometric_of_tendsto q (η * G) hq1 hstepd hlim t
    rw [dist_eq_norm] at this
    refine this.trans (le_of_eq ?_)
    simp only [q]; field_simp; ring
  have hFc : Continuous F := continuous_iff_continuousAt.2 fun w => (hF w).continuousAt
  have hF0 : F winf = 0 := by
    have h1 : Tendsto (fun t => F (w t)) atTop (𝓝 (F winf)) := (hFc.tendsto winf).comp hlim
    have h2 : Tendsto (fun t => F (w t)) atTop (𝓝 0) := by
      have hpow : Tendsto (fun t => q ^ t * G) atTop (𝓝 0) := by
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).mul_const G
      exact squeeze_zero_norm (fun t => (key t).2.2) hpow
    exact tendsto_nhds_unique h1 h2
  refine ⟨fun t => ⟨(key t).1, (key t).2.2⟩, winf, hwinf, hlim, hrate, hF0, fun z hz hFz => ?_,
    hlow winf hwinf⟩
  obtain ⟨H, hH, hHs, hHl, hHu⟩ := avgH hF hDc hsym hlow hup (seg_mem hwinf hz)
  rw [hFz, hF0, sub_zero] at hH
  have h1 := hHl (z - winf)
  rw [← hH, inner_zero_left] at h1
  have : ‖z - winf‖ ^ 2 ≤ 0 := by nlinarith
  have : ‖z - winf‖ = 0 := by nlinarith [norm_nonneg (z - winf)]
  exact sub_eq_zero.1 (norm_eq_zero.1 this)

/-- **Strict minimiser**: a critical point in `B` is the strict minimum of `Φ` on `B`. -/
theorem crit_strict_min {Φ : E → ℝ} (hΦ : ∀ w, HasFDerivAt Φ (innerSL ℝ (F w)) w)
    (hF : ∀ w, HasFDerivAt F (DF w) w) (hDc : Continuous DF)
    (hsym : ∀ w u v, ⟪DF w u, v⟫ = ⟪u, DF w v⟫) {w0 : E} {R μ L : ℝ} (hμ : 0 < μ)
    (hlow : ∀ w ∈ closedBall w0 R, ∀ v, μ * ‖v‖ ^ 2 ≤ ⟪DF w v, v⟫)
    (hup : ∀ w ∈ closedBall w0 R, ∀ v, ⟪DF w v, v⟫ ≤ L * ‖v‖ ^ 2)
    {winf : E} (hwinf : winf ∈ closedBall w0 R) (hF0 : F winf = 0) :
    ∀ z ∈ closedBall w0 R, z ≠ winf → Φ winf < Φ z := by
  intro z hz hne
  set d := z - winf
  have hd : d ≠ 0 := sub_ne_zero.2 hne
  set γ : ℝ → E := fun s => winf + s • d
  have hγd : ∀ s, HasDerivAt γ d s := fun s => by
    show HasDerivAt (fun s : ℝ => winf + s • d) d s
    simpa using ((hasDerivAt_id s).smul_const d).const_add winf
  have hφ : ∀ s, HasDerivAt (fun s => Φ (γ s)) ⟪F (γ s), d⟫ s := fun s => by
    have := (hΦ (γ s)).comp_hasDerivAt s (hγd s)
    simp only [innerSL_apply_apply] at this
    exact this
  obtain ⟨c, hc, hceq⟩ := exists_hasDerivAt_eq_slope (fun s => Φ (γ s)) (fun s => ⟪F (γ s), d⟫) zero_lt_one
    (continuous_iff_continuousAt.2 fun s => (hφ s).continuousAt).continuousOn (fun s _ => hφ s)
  have hseg := seg_mem hwinf hz
  have hγc : γ c ∈ closedBall w0 R := hseg c ⟨hc.1.le, hc.2.le⟩
  obtain ⟨H, hH, hHs, hHl, hHu⟩ := avgH hF hDc hsym hlow hup (seg_mem hwinf hγc)
  rw [hF0, sub_zero, show γ c - winf = c • d by simp [γ]] at hH
  have h1 : ⟪F (γ c), d⟫ = c * ⟪H d, d⟫ := by
    rw [hH, map_smul, inner_smul_left]; simp
  have h2 : 0 < ⟪H d, d⟫ := lt_of_lt_of_le (by positivity) (hHl d)
  have h3 : 0 < ⟪F (γ c), d⟫ := by rw [h1]; exact mul_pos hc.1 h2
  rw [hceq] at h3
  have e1 : γ 1 = z := by simp [γ, d]
  have e0 : γ 0 = winf := by simp [γ]
  simp only [e1, e0, sub_zero, div_one] at h3
  linarith

end FrozenCGMT.LongTime
