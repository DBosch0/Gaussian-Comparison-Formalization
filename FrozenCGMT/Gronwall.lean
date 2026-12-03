/-
Paper I, proof of `thm:main` (Section `sec:proof-main`): the Grönwall closure, and the value increment.

The analytic content of the proof of the main theorem, once the exact integration-by-parts identities
(`prop:V`, `prop:O1`, `prop:O2`) and the bounds on the remaining terms (`lem:crossing`, `lem:firstorder`,
`lem:var`) are available, is:

* the deviation of the means `m(s) = (E Γ(x_s) - Q, E χ(H_s⁻¹) - χ⁰)` vanishes at `s = 0` (the rows of
  `x_0` are exact copies of the row problems), is continuous on `[0,1]`, differentiable on `(0,1)`, and
  `‖m'(s)‖ ≤ C (‖m(s)‖ + ε)` with `ε = n^{-1/2}`;
* hence `‖m(s)‖ ≤ ε (e^{C s} - 1)`.

`frozen_gronwall` proves exactly this implication (with derivatives only on the open interval, as in the
paper, where `∂_s Ω_s` has `s^{-1/2}` and `(1-s)^{-1/2}` singularities). `value_increment` proves the
value step: if `E V(s) - n c⋆ s` has derivative bounded by `K` on `(0,1)` and is continuous on `[0,1]`,
then `|E V(1) - E V(0) - n c⋆| ≤ K`.
-/
import Mathlib

open Set Filter Topology

namespace FrozenCGMT

/-- A Grönwall bound that only needs derivatives on the open interval `(a, b)`:
if `f` is continuous on `[a,b]`, `f a = 0`, differentiable on `(a,b)` with
`‖f'(x)‖ ≤ K ‖f x‖ + ε` and `K > 0`, then `‖f x‖ ≤ (ε / K) (e^{K (x - a)} - 1)` on `[a,b]`. -/
theorem norm_le_gronwall_of_open {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f f' : ℝ → E} {K ε a b : ℝ} (hK : 0 < K)
    (hf : ContinuousOn f (Icc a b))
    (hf' : ∀ x ∈ Ioo a b, HasDerivAt f (f' x) x)
    (ha : f a = 0)
    (bound : ∀ x ∈ Ioo a b, ‖f' x‖ ≤ K * ‖f x‖ + ε) :
    ∀ x ∈ Icc a b, ‖f x‖ ≤ ε / K * (Real.exp (K * (x - a)) - 1) := by
  intro x hx
  rcases eq_or_lt_of_le hx.1 with rfl | hax
  · simp [ha]
  -- Apply the Mathlib bound on `[c, x]` for `c ∈ (a, x)` and let `c → a`.
  have key : ∀ c ∈ Ioo a x,
      ‖f x‖ ≤ ‖f c‖ * Real.exp (K * (x - c)) + ε / K * (Real.exp (K * (x - c)) - 1) := by
    intro c hc
    have hsub : Icc c x ⊆ Icc a b := Icc_subset_Icc hc.1.le hx.2
    have h := norm_le_gronwallBound_of_norm_deriv_right_le (f' := f') (δ := ‖f c‖) (K := K) (ε := ε)
      (hf.mono hsub) ?_ le_rfl ?_ x ⟨hc.2.le, le_rfl⟩
    · rwa [gronwallBound_of_K_ne_0 hK.ne'] at h
    · intro y hy
      have hy' : y ∈ Ioo a b := ⟨hc.1.trans_le hy.1, hy.2.trans_le hx.2⟩
      exact (hf' y hy').hasDerivWithinAt
    · intro y hy
      exact bound y ⟨hc.1.trans_le hy.1, hy.2.trans_le hx.2⟩
  -- The right-hand side is continuous in `c` at `c = a`.
  have hcont : ContinuousWithinAt
      (fun c => ‖f c‖ * Real.exp (K * (x - c)) + ε / K * (Real.exp (K * (x - c)) - 1))
      (Icc a x) a := by
    have h1 : ContinuousWithinAt (fun c => ‖f c‖) (Icc a x) a :=
      ((hf.mono (Icc_subset_Icc le_rfl hx.2)).norm) a ⟨le_rfl, hax.le⟩
    have h2 : Continuous (fun c : ℝ => Real.exp (K * (x - c))) := by fun_prop
    exact (h1.mul h2.continuousWithinAt).add
      (continuousWithinAt_const.mul (h2.continuousWithinAt.sub continuousWithinAt_const))
  have hlim := (hcont.mono Ioo_subset_Icc_self).tendsto
  have hne : (𝓝[Ioo a x] a).NeBot := left_nhdsWithin_Ioo_neBot hax
  have := ge_of_tendsto hlim (eventually_nhdsWithin_of_forall key)
  simpa [ha] using this

/-- **Grönwall closure of the frozen comparison** (proof of `thm:main`).
Let `m : ℝ → E` be the deviation of the means from their decoupled values. If `m 0 = 0`
(exact decoupling at `s = 0`), `m` is continuous on `[0,1]`, differentiable on `(0,1)`, and
`‖m'(s)‖ ≤ C (‖m s‖ + ε)` (identities + crossing/first-order bounds + Poincaré), then
`‖m s‖ ≤ ε (e^{C s} - 1)` for all `s ∈ [0,1]`. With `ε = n^{-1/2}` this is the `C/√n` bound. -/
theorem frozen_gronwall {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m m' : ℝ → E} {C ε : ℝ} (hC : 0 < C)
    (hcont : ContinuousOn m (Icc 0 1))
    (hderiv : ∀ s ∈ Ioo (0:ℝ) 1, HasDerivAt m (m' s) s)
    (h0 : m 0 = 0)
    (hbound : ∀ s ∈ Ioo (0:ℝ) 1, ‖m' s‖ ≤ C * (‖m s‖ + ε)) :
    ∀ s ∈ Icc (0:ℝ) 1, ‖m s‖ ≤ ε * (Real.exp (C * s) - 1) := by
  intro s hs
  have h := norm_le_gronwall_of_open (K := C) (ε := C * ε) hC hcont hderiv h0
    (fun x hx => by have := hbound x hx; linarith) s hs
  rw [sub_zero, mul_div_cancel_left₀ ε hC.ne'] at h
  exact h

/-- **Grönwall from a nonzero start**: without `m 0 = 0`, `‖m s‖ + ε ≤ (‖m 0‖ + ε) e^{C s}`. -/
theorem frozen_gronwall_start {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m m' : ℝ → E} {C ε : ℝ} (hC : 0 < C)
    (hcont : ContinuousOn m (Icc 0 1))
    (hderiv : ∀ s ∈ Ioo (0:ℝ) 1, HasDerivAt m (m' s) s)
    (hbound : ∀ s ∈ Ioo (0:ℝ) 1, ‖m' s‖ ≤ C * (‖m s‖ + ε)) :
    ∀ s ∈ Icc (0:ℝ) 1, ‖m s‖ + ε ≤ (‖m 0‖ + ε) * Real.exp (C * s) := by
  intro s hs
  have h := frozen_gronwall (m := fun t => m t - m 0) (m' := m') (ε := ‖m 0‖ + ε) hC
    (hcont.sub continuousOn_const) (fun t ht => (hderiv t ht).sub_const _) (sub_self _)
    (fun t ht => by
      have h1 := hbound t ht
      have h2 : ‖m t‖ ≤ ‖m t - m 0‖ + ‖m 0‖ := by
        have := norm_add_le (m t - m 0) (m 0); rwa [sub_add_cancel] at this
      nlinarith) s hs
  have h2 : ‖m s‖ ≤ ‖m s - m 0‖ + ‖m 0‖ := by
    have := norm_add_le (m s - m 0) (m 0); rwa [sub_add_cancel] at this
  nlinarith

/-- Corollary in the form used in the paper: `‖m s‖ ≤ (e^{C} - 1) ε` uniformly on `[0,1]`. -/
theorem frozen_gronwall_uniform {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m m' : ℝ → E} {C ε : ℝ} (hC : 0 < C) (hε : 0 ≤ ε)
    (hcont : ContinuousOn m (Icc 0 1))
    (hderiv : ∀ s ∈ Ioo (0:ℝ) 1, HasDerivAt m (m' s) s)
    (h0 : m 0 = 0)
    (hbound : ∀ s ∈ Ioo (0:ℝ) 1, ‖m' s‖ ≤ C * (‖m s‖ + ε)) :
    ∀ s ∈ Icc (0:ℝ) 1, ‖m s‖ ≤ (Real.exp C - 1) * ε := by
  intro s hs
  have h := frozen_gronwall hC hcont hderiv h0 hbound s hs
  have : Real.exp (C * s) ≤ Real.exp C := by
    apply Real.exp_le_exp.mpr
    nlinarith [hs.2]
  nlinarith

/-- **Value increment** (proof of `thm:main`, value statement). If `v(s) = E V(s)` is continuous on
`[0,1]`, differentiable on `(0,1)`, and `|v'(s) - n c⋆| ≤ K` there (the remainder in `prop:V` is
`O(1)`), then `|v 1 - v 0 - n c⋆| ≤ K`. -/
theorem value_increment {v v' : ℝ → ℝ} {c K : ℝ}
    (hcont : ContinuousOn v (Icc 0 1))
    (hderiv : ∀ s ∈ Ioo (0:ℝ) 1, HasDerivAt v (v' s) s)
    (hbound : ∀ s ∈ Ioo (0:ℝ) 1, |v' s - c| ≤ K) :
    |v 1 - v 0 - c| ≤ K := by
  set g : ℝ → ℝ := fun s => v s - c * s with hgdef
  have hg : ContinuousOn g (Icc 0 1) := hcont.sub (continuous_const.mul continuous_id).continuousOn
  have hg' : ∀ s ∈ Ioo (0:ℝ) 1, HasDerivAt g (v' s - c) s := by
    intro s hs
    have h := (hderiv s hs).sub ((hasDerivAt_id s).const_mul c)
    simp only [id_eq, mul_one] at h
    exact h
  obtain ⟨s, hs, hs'⟩ := exists_hasDerivAt_eq_slope g (fun s => v' s - c) zero_lt_one hg hg'
  have e : v 1 - v 0 - c = g 1 - g 0 := by simp only [hgdef]; ring
  rw [e]
  simp only [sub_zero, div_one] at hs'
  rw [← hs']
  exact hbound s hs

end FrozenCGMT
