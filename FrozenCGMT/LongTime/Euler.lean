/-
**The Euler error for a Lipschitz vector field** (`rem:gd-ct`).

Let `γ' = v(γ)` on `[0, T]` with `v` `L`-Lipschitz, and let `u_{k+1} = u_k + η v(u_k)`, `u_0 = γ(0)`. Then
* `flow_speed`: `‖v(γ(t))‖ ≤ ‖v(γ(0))‖e^{LT}`;
* `euler_at`: `‖u_{⌊t/η⌋} - γ(t)‖ ≤ (LTe^{LT} + 1)e^{LT}‖v(γ(0))‖ η` for `t ∈ [0, T]`.
The constants depend on `L` and `T` only, not on the dimension.
-/
import Mathlib

set_option linter.unusedVariables false

open Set

namespace FrozenCGMT.LongTime

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- `γ` solves `γ' = v(γ)` on `[0, ∞)` (right derivatives). -/
structure IsFlow (v : E → E) (γ : ℝ → E) : Prop where
  cont : ContinuousOn γ (Ici 0)
  deriv : ∀ t, 0 ≤ t → HasDerivWithinAt γ (v (γ t)) (Ici t) t

lemma IsFlow.of_hasDerivAt {v : E → E} {γ : ℝ → E} (h : ∀ t, HasDerivAt γ (v (γ t)) t) : IsFlow v γ :=
  ⟨fun t _ => (h t).continuousAt.continuousWithinAt, fun t _ => (h t).hasDerivWithinAt⟩

variable {v : E → E} {γ : ℝ → E} {L T : ℝ}

/-- The speed of the flow. -/
lemma flow_speed (hL : 0 < L) (hv : ∀ x y, ‖v x - v y‖ ≤ L * ‖x - y‖) (h : IsFlow v γ) {t : ℝ}
    (ht : t ∈ Icc 0 T) : ‖v (γ t)‖ ≤ ‖v (γ 0)‖ * Real.exp (L * T) := by
  have h1 := norm_le_gronwallBound_of_norm_deriv_right_le (f := fun s => γ s - γ 0) (f' := fun s => v (γ s))
    (δ := 0) (K := L) (ε := ‖v (γ 0)‖) (a := 0) (b := T)
    ((h.cont.mono Icc_subset_Ici_self).sub continuousOn_const)
    (fun s hs => (h.deriv s hs.1).sub_const _) (by simp)
    (fun s _ => by
      have e : v (γ s) = (v (γ s) - v (γ 0)) + v (γ 0) := by abel
      rw [e]
      exact (norm_add_le _ _).trans (add_le_add (hv _ _) le_rfl)) t ht
  rw [gronwallBound_of_K_ne_0 hL.ne'] at h1
  simp only [zero_mul, zero_add, sub_zero] at h1
  have e : v (γ t) = (v (γ t) - v (γ 0)) + v (γ 0) := by abel
  have h2 : ‖v (γ t)‖ ≤ L * ‖γ t - γ 0‖ + ‖v (γ 0)‖ := by
    rw [e]; exact (norm_add_le _ _).trans (add_le_add (hv _ _) le_rfl)
  have h3 : L * ‖γ t - γ 0‖ ≤ ‖v (γ 0)‖ * (Real.exp (L * t) - 1) := by
    refine (mul_le_mul_of_nonneg_left h1 hL.le).trans (le_of_eq ?_)
    field_simp
  have h4 : Real.exp (L * t) ≤ Real.exp (L * T) := Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ht.2 hL.le)
  calc ‖v (γ t)‖ ≤ ‖v (γ 0)‖ * Real.exp (L * t) := by linarith
    _ ≤ _ := mul_le_mul_of_nonneg_left h4 (norm_nonneg _)

/-- The modulus of continuity of the flow. -/
lemma flow_move (hL : 0 < L) (hv : ∀ x y, ‖v x - v y‖ ≤ L * ‖x - y‖) (h : IsFlow v γ) {a t : ℝ}
    (ha : 0 ≤ a) (hat : a ≤ t) (ht : t ≤ T) :
    ‖γ t - γ a‖ ≤ ‖v (γ 0)‖ * Real.exp (L * T) * (t - a) :=
  norm_image_sub_le_of_norm_deriv_right_le_segment (f' := fun s => v (γ s))
    (h.cont.mono (Icc_subset_Ici_self.trans (Ici_subset_Ici.2 ha))) (fun s hs => h.deriv s (ha.trans hs.1))
    (fun s hs => flow_speed hL hv h ⟨ha.trans hs.1, hs.2.le.trans ht⟩) t ⟨hat, le_rfl⟩

/-- The local error of one Euler step. -/
lemma euler_step (hL : 0 < L) (hv : ∀ x y, ‖v x - v y‖ ≤ L * ‖x - y‖) (h : IsFlow v γ) {a η : ℝ}
    (ha : 0 ≤ a) (hη : 0 ≤ η) (ht : a + η ≤ T) :
    ‖γ (a + η) - γ a - η • v (γ a)‖ ≤ L * (‖v (γ 0)‖ * Real.exp (L * T)) * η * η := by
  set B := ‖v (γ 0)‖ * Real.exp (L * T)
  have hB : 0 ≤ B := by positivity
  have h1 := norm_image_sub_le_of_norm_deriv_right_le_segment
    (f := fun s => γ s - (s - a) • v (γ a)) (f' := fun s => v (γ s) - v (γ a)) (a := a) (b := a + η)
    (C := L * B * η)
    ((h.cont.mono (Icc_subset_Ici_self.trans (Ici_subset_Ici.2 ha))).sub (by fun_prop))
    (fun s hs => by
      have h2 : HasDerivWithinAt (fun s : ℝ => (s - a) • v (γ a)) ((1:ℝ) • v (γ a)) (Ici s) s :=
        (((hasDerivAt_id s).sub_const a).smul_const (v (γ a))).hasDerivWithinAt
      rw [one_smul] at h2
      exact (h.deriv s (ha.trans hs.1)).sub h2)
    (fun s hs => by
      refine (hv _ _).trans ?_
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ hL.le
      refine (flow_move hL hv h ha hs.1 (hs.2.le.trans ht)).trans ?_
      exact mul_le_mul_of_nonneg_left (by linarith [hs.2]) hB)
    (a + η) ⟨by linarith, le_rfl⟩
  simp only [add_sub_cancel_left, sub_self, zero_smul, sub_zero] at h1
  rwa [sub_right_comm]

/-- **The Euler error on the grid.** -/
lemma euler_grid (hL : 0 < L) (hv : ∀ x y, ‖v x - v y‖ ≤ L * ‖x - y‖) (h : IsFlow v γ) {η : ℝ} (hη : 0 ≤ η)
    {u : ℕ → E} (h0 : u 0 = γ 0) (hu : ∀ k, u (k + 1) = u k + η • v (u k)) (k : ℕ) (hk : k * η ≤ T) :
    ‖u k - γ (k * η)‖ ≤ k * η * (L * (‖v (γ 0)‖ * Real.exp (L * T)) * η) * Real.exp (L * (k * η)) := by
  set A := L * (‖v (γ 0)‖ * Real.exp (L * T)) * η
  have hA : 0 ≤ A := by positivity
  induction k with
  | zero => simp [h0]
  | succ k ih =>
    push_cast at hk ⊢
    have hk' : (k:ℝ) * η ≤ T := by linarith
    have ha : 0 ≤ (k:ℝ) * η := by positivity
    have e : u (k + 1) - γ ((k + 1) * η) = (u k - γ (k * η)) + η • (v (u k) - v (γ (k * η))) -
        (γ (k * η + η) - γ (k * η) - η • v (γ (k * η))) := by
      rw [hu, show ((k:ℝ) + 1) * η = k * η + η by ring, smul_sub]; abel
    have h1 := euler_step (T := T) hL hv h ha hη (by linarith)
    have h2 : ‖η • (v (u k) - v (γ (k * η)))‖ ≤ L * η * ‖u k - γ (k * η)‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hη]
      nlinarith [mul_le_mul_of_nonneg_left (hv (u k) (γ (k * η))) hη]
    have h3 : ‖u (k + 1) - γ ((k + 1) * η)‖ ≤ (1 + L * η) * ‖u k - γ (k * η)‖ + A * η := by
      rw [e]
      refine (norm_sub_le _ _).trans ?_
      refine (add_le_add ((norm_add_le _ _).trans (add_le_add le_rfl h2)) h1).trans (le_of_eq ?_)
      ring
    have h4 : 1 + L * η ≤ Real.exp (L * η) := by linarith [Real.add_one_le_exp (L * η)]
    have h5 : Real.exp (L * ((k + 1) * η)) = Real.exp (L * η) * Real.exp (L * (k * η)) := by
      rw [← Real.exp_add]; congr 1; ring
    have h6 : 1 ≤ Real.exp (L * ((k + 1) * η)) := Real.one_le_exp (by positivity)
    calc ‖u (k + 1) - γ ((k + 1) * η)‖ ≤ (1 + L * η) * ‖u k - γ (k * η)‖ + A * η := h3
      _ ≤ Real.exp (L * η) * (k * η * A * Real.exp (L * (k * η))) + A * η * Real.exp (L * ((k + 1) * η)) := by
          refine add_le_add (mul_le_mul h4 (ih hk') (norm_nonneg _) (Real.exp_pos _).le) ?_
          exact le_mul_of_one_le_right (by positivity) h6
      _ = _ := by rw [h5]; ring

/-- **The Euler error at every time**, with constants that depend on `L` and `T` only. -/
theorem euler_at (hL : 0 < L) (hv : ∀ x y, ‖v x - v y‖ ≤ L * ‖x - y‖) (h : IsFlow v γ) {η : ℝ} (hη : 0 < η)
    {u : ℕ → E} (h0 : u 0 = γ 0) (hu : ∀ k, u (k + 1) = u k + η • v (u k)) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ‖u ⌊t / η⌋₊ - γ t‖ ≤ (L * T * Real.exp (L * T) + 1) * Real.exp (L * T) * ‖v (γ 0)‖ * η := by
  set k := ⌊t / η⌋₊
  set B := ‖v (γ 0)‖ * Real.exp (L * T)
  have hB : 0 ≤ B := by positivity
  have hT : 0 ≤ T := ht.1.trans ht.2
  have hk : (k:ℝ) * η ≤ t := (le_div_iff₀ hη).1 (Nat.floor_le (div_nonneg ht.1 hη.le))
  have hk' : t - k * η ≤ η := by
    have h1 := (div_lt_iff₀ hη).1 (Nat.lt_floor_add_one (t / η))
    show t - (⌊t / η⌋₊ : ℝ) * η ≤ η
    linarith
  have h1 := euler_grid hL hv h hη.le h0 hu k (hk.trans ht.2)
  have h2 := flow_move hL hv h (by positivity : 0 ≤ (k:ℝ) * η) hk ht.2
  have h3 : k * η * (L * B * η) * Real.exp (L * (k * η)) ≤ T * (L * B * η) * Real.exp (L * T) := by
    have := hk.trans ht.2
    gcongr
  have h4 : B * (t - k * η) ≤ B * η := mul_le_mul_of_nonneg_left hk' hB
  calc ‖u k - γ t‖ ≤ ‖u k - γ (k * η)‖ + ‖γ t - γ (k * η)‖ := by
        rw [norm_sub_rev (γ t)]; exact norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ T * (L * B * η) * Real.exp (L * T) + B * η := add_le_add (h1.trans h3) (h2.trans h4)
    _ = _ := by simp only [B]; ring

end FrozenCGMT.LongTime
