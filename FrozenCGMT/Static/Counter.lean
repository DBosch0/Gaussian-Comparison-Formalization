/-
Paper II, `prop:counter` (a finite-`n` counterexample for `k ≥ 2`) and the reduction of the orbit model of
`sec:orbit` to six Gaussian coefficients.

**Status: partly proved.** Proved: `max_cos_pert`, and the gap `prop_counter_gap` from the stub `prop_counter`.
Stubs (`sorry`): `orbit_reduction`, `prop_counter`, `prop_counter_k`. See the README, section "Paper II".
The orbit algebra (`orbit_field`, `trace_mul_rot`, `orbit_bracket`, …) is in `Static/Orbit` and is proved.

* `orbit_reduction` (`sec:orbit`, `prop:counter` Step 1): on the rotation orbits, `V_t/n` is the min–max of
  `c₁cos(θ+φ) − c₂cos φ + n^{-1/2} ρ_t(θ,φ)`, with `ρ_t` built from six i.i.d. `N(0,2)` coefficients (`rhoT`).
* `max_cos_pert` (Step 2): the one-dimensional second-order expansion of `max_η [c cos η + ε q(η)]`.
* `prop_counter`: `E V_t = n(c₁ − c₂) + 1/c₁ − (2+2t)/c₂ + O(n^{-1/2})`; `prop_counter_gap`: `E V₁ − E V₀ = −2/c₂ +
  O(n^{-1/2})`, negative for large `n`.
* `prop_counter_k`: the case `k > 2` for a landscape bounded on the orbits (fixed extra columns add a common
  Gaussian variable to `H_t`).
-/
import FrozenCGMT.Static.Model
import FrozenCGMT.Static.Orbit

open Finset Real MeasureTheory Matrix Filter Topology
open FrozenCGMT.Gauss

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace FrozenCGMT.Static

/-- `z(ψ) = a₁ cos ψ + a₂ sin ψ`. -/
def zc (a₁ a₂ ψ : ℝ) : ℝ := a₁ * cos ψ + a₂ * sin ψ

/-- `ρ_t(θ,φ) = √t z(φ − θ) + √(1−t) (a(φ) + b(θ))`, with coefficients `ω = (g₁, g₂, a₁, a₂, b₁, b₂)`. -/
def rhoT (t : ℝ) (ω : Fin 6 → ℝ) (θ φ : ℝ) : ℝ :=
  √t * zc (ω 0) (ω 1) (φ - θ) + √(1 - t) * (zc (ω 2) (ω 3) φ + zc (ω 4) (ω 5) θ)

/-- The orbit-model value `V_t = n min_φ max_θ [c₁cos(θ+φ) − c₂cos φ + n^{-1/2} ρ_t(θ,φ)]`. -/
def Vorb (c₁ c₂ : ℝ) (n : ℕ) (t : ℝ) (ω : Fin 6 → ℝ) : ℝ :=
  n * ⨅ φ : ℝ, ⨆ θ : ℝ, (c₁ * cos (θ + φ) - c₂ * cos φ + (√(n : ℝ))⁻¹ * rhoT t ω θ φ)

/-- The law of the six coefficients: i.i.d. `N(0, 2)`. -/
abbrev gauss6 : Measure (Fin 6 → ℝ) := gaussV 2

/-- **Stub. `sec:orbit` / `prop:counter`, Step 1.** On the rotation orbits `I_L = {L₀O_θ}`, `I_R = {R₀O_φ}` of the
shells with `Q = I` (`k = 2`), and `f(θ,φ) = n c₁cos(θ+φ) − n c₂cos φ`, the value `E V_t` of the concrete model is the
mean of `Vorb` under i.i.d. `N(0, 2)` coefficients. (`Â = B̂ = I`.) -/
theorem orbit_reduction {n p : ℕ} (hn : 0 < n) (hp : 0 < p) {L0 : Mat n 2} {R0 : Mat p 2}
    (hL0 : OnShell (n : ℝ) 1 L0) (hR0 : OnShell (p : ℝ) 1 R0) (c₁ c₂ t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    EVc 1 1 (Set.range fun θ : ℝ => L0 * rot θ) (Set.range fun φ : ℝ => R0 * rot φ)
        (fun L R => (n : ℝ) * c₁ * ((L0ᵀ * L) 0 0 / n * ((R0ᵀ * R) 0 0 / p) -
            (L0ᵀ * L) 1 0 / n * ((R0ᵀ * R) 1 0 / p)) - (n : ℝ) * c₂ * ((R0ᵀ * R) 0 0 / p)) t =
      ∫ ω, Vorb c₁ c₂ n t ω ∂gauss6 := by
  sorry

/-- **`prop:counter`, Step 2** (a one-dimensional lemma). For `c > 0` there are `ε₀ > 0` and `C` such that, for
`2π`-periodic `q ∈ C²` with `|q|, |q'|, |q''| ≤ κ` and `0 ≤ ε`, `εκ ≤ ε₀`: the maximum of `J(η) = c cos η + ε q(η)`
is `c + ε q(0) + ε² q'(0)²/(2c) + O(ε³κ³)`, attained at a unique `η* ∈ (−π/3, π/3)` with
`η* = ε q'(0)/c + O(ε²κ²)`. -/
theorem max_cos_pert {c : ℝ} (hc : 0 < c) :
    ∃ ε₀ > 0, ∃ C, ∀ (q : ℝ → ℝ) (κ ε : ℝ), ContDiff ℝ 2 q → Function.Periodic q (2 * π) → 0 ≤ κ →
      (∀ x, |q x| ≤ κ ∧ |deriv q x| ≤ κ ∧ |deriv (deriv q) x| ≤ κ) → 0 ≤ ε → ε * κ ≤ ε₀ →
      |(⨆ η : ℝ, (c * cos η + ε * q η)) - (c + ε * q 0 + ε ^ 2 * deriv q 0 ^ 2 / (2 * c))| ≤ C * (ε * κ) ^ 3 ∧
      ∃ η, |η| < π / 3 ∧ c * cos η + ε * q η = (⨆ η : ℝ, (c * cos η + ε * q η)) ∧
        (∀ η', |η'| < π / 3 → c * cos η' + ε * q η' = (⨆ η : ℝ, (c * cos η + ε * q η)) → η' = η) ∧
        |η - ε * deriv q 0 / c| ≤ C * (ε * κ) ^ 2 := by
  refine ⟨c / 5, by positivity, 12 / c ^ 2, ?_⟩
  intro q κ ε hq2 hqper hκ hqb hε hεκ
  set J : ℝ → ℝ := fun η => c * cos η + ε * q η
  have hq1 : ContDiff ℝ 1 q := hq2.of_le (by norm_num)
  have hq'_c1 : ContDiff ℝ 1 (deriv q) := (contDiff_succ_iff_deriv.1 hq2).2.2
  have hq''_cont : Continuous (deriv (deriv q)) := (contDiff_succ_iff_deriv (n := 0)).1 hq'_c1 |>.2.2.continuous
  have hq_diff : Differentiable ℝ q := hq1.differentiable (by norm_num)
  have hq'_diff : Differentiable ℝ (deriv q) := hq'_c1.differentiable (by norm_num)
  have hJ_cont : Continuous J := (continuous_const.mul continuous_cos).add (continuous_const.mul hq2.continuous)
  have hJ_per : Function.Periodic J (2 * π) := fun x => by
    simp only [J, cos_add_two_pi, hqper x]
  -- Global maximum is attained on `[-π, π]`
  have hIcc_ne : (Set.Icc (-π) π).Nonempty := ⟨0, by linarith [pi_pos], by linarith [pi_pos]⟩
  obtain ⟨η, hη_mem, hη_max_Icc⟩ := isCompact_Icc.exists_isMaxOn hIcc_ne hJ_cont.continuousOn
  have hη_max : ∀ x : ℝ, J x ≤ J η := fun x => by
    have h2π : (0 : ℝ) < 2 * π := by positivity
    let k : ℤ := ⌊(x + π) / (2 * π)⌋
    let y : ℝ := x - k * (2 * π)
    have hy1 : -π ≤ y := by
      have hk := Int.floor_le ((x + π) / (2 * π))
      have : (k : ℝ) * (2 * π) ≤ x + π := (le_div_iff₀ h2π).1 hk
      dsimp only [y]; linarith
    have hy2 : y ≤ π := by
      have hk := Int.lt_floor_add_one ((x + π) / (2 * π))
      have : x + π < ((k : ℝ) + 1) * (2 * π) := (div_lt_iff₀ h2π).1 hk
      dsimp only [y]; linarith
    have hJxy : J x = J y := by
      have hx : x = y + k * (2 * π) := by dsimp only [y]; ring
      rw [hx]; exact hJ_per.int_mul k y
    rw [hJxy]
    exact hη_max_Icc ⟨hy1, hy2⟩
  have hsup_eq : (⨆ x : ℝ, J x) = J η :=
    le_antisymm (ciSup_le hη_max) (le_ciSup ⟨J η, Set.forall_mem_range.2 hη_max⟩ η)
  -- `|η| < π / 3`
  have hη_lt : |η| < π / 3 := by
    by_contra hge
    push Not at hge
    have hcos_le : cos η ≤ 1 / 2 := by
      rw [← cos_abs]
      have habs_le : |η| ≤ π := abs_le.2 hη_mem
      have := Real.strictAntiOn_cos.antitoneOn ⟨by positivity, by linarith [pi_pos]⟩
        ⟨abs_nonneg η, habs_le⟩ hge
      rwa [cos_pi_div_three] at this
    have hJη : J η ≤ c / 2 + ε * κ := by
      have h1 : ε * q η ≤ ε * κ := mul_le_mul_of_nonneg_left ((abs_le.1 (hqb η).1).2) hε
      dsimp only [J]; nlinarith
    have hJ0 : c - ε * κ ≤ J 0 := by
      have h1 : -(ε * κ) ≤ ε * q 0 := by
        have := mul_le_mul_of_nonneg_left ((abs_le.1 (hqb 0).1).1) hε
        linarith
      simp only [J, cos_zero, mul_one]; linarith
    have h0le := hη_max 0
    linarith
  -- Derivatives of `J`
  have hJ_deriv : ∀ x, HasDerivAt J (-c * sin x + ε * deriv q x) x := fun x => by
    have h1 : HasDerivAt (fun x => c * cos x) (c * (-sin x)) x := (hasDerivAt_cos x).const_mul c
    have h2 : HasDerivAt (fun x => ε * q x) (ε * deriv q x) x := (hq_diff x).hasDerivAt.const_mul ε
    convert h1.add h2 using 1; ring
  have hJ'_deriv : ∀ x, HasDerivAt (fun x => -c * sin x + ε * deriv q x)
      (-c * cos x + ε * deriv (deriv q) x) x := fun x => by
    have h1 : HasDerivAt (fun x => -c * sin x) (-c * cos x) x := (hasDerivAt_sin x).const_mul (-c)
    have h2 : HasDerivAt (fun x => ε * deriv q x) (ε * deriv (deriv q) x) x :=
      (hq'_diff x).hasDerivAt.const_mul ε
    exact h1.add h2
  -- `J'` is strictly decreasing on `(-π/3, π/3)`, giving uniqueness
  have hJ'_anti : StrictAntiOn (fun x => -c * sin x + ε * deriv q x) (Set.Ioo (-(π / 3)) (π / 3)) := by
    refine strictAntiOn_of_deriv_neg (convex_Ioo _ _)
      (((continuous_const.mul continuous_sin).add (continuous_const.mul hq'_diff.continuous)).continuousOn) ?_
    intro x hx
    rw [interior_Ioo] at hx
    rw [(hJ'_deriv x).deriv]
    have hcos_ge : 1 / 2 ≤ cos x := by
      rw [← cos_abs]
      have habs : |x| ≤ π / 3 := (abs_lt.2 hx).le
      have := Real.strictAntiOn_cos.antitoneOn ⟨abs_nonneg x, by linarith [pi_pos]⟩
        ⟨by positivity, by linarith [pi_pos]⟩ habs
      rwa [cos_pi_div_three] at this
    have hq2_le : ε * deriv (deriv q) x ≤ ε * κ :=
      mul_le_mul_of_nonneg_left ((abs_le.1 (hqb x).2.2).2) hε
    nlinarith
  have huniq : ∀ η', |η'| < π / 3 → J η' = (⨆ x : ℝ, J x) → η' = η := fun η' hη' hval => by
    have hmax1 : IsLocalMax J η := Filter.Eventually.of_forall hη_max
    have hmax2 : IsLocalMax J η' := Filter.Eventually.of_forall fun x => by
      rw [hval, hsup_eq]; exact hη_max x
    have hz1 : -c * sin η + ε * deriv q η = 0 := by
      rw [← (hJ_deriv η).deriv]; exact hmax1.deriv_eq_zero
    have hz2 : -c * sin η' + ε * deriv q η' = 0 := by
      rw [← (hJ_deriv η').deriv]; exact hmax2.deriv_eq_zero
    rcases lt_trichotomy η' η with hlt | heq | hgt
    · have := hJ'_anti (abs_lt.1 hη') (abs_lt.1 hη_lt) hlt; linarith
    · exact heq
    · have := hJ'_anti (abs_lt.1 hη_lt) (abs_lt.1 hη') hgt; linarith
  -- Stationarity at `η`: `c * sin η = ε * deriv q η`
  have hstat : c * sin η = ε * deriv q η := by
    have hmax1 : IsLocalMax J η := Filter.Eventually.of_forall hη_max
    have hz : -c * sin η + ε * deriv q η = 0 := by
      rw [← (hJ_deriv η).deriv]; exact hmax1.deriv_eq_zero
    linarith
  -- Elementary trig bounds on `[-π/3, π/3]`
  have hsin_ge : |η| / 2 ≤ |sin η| := by
    have hpos : ∀ t ∈ Set.Icc (0 : ℝ) (π / 3), t / 2 ≤ sin t := fun t ht => by
      have hm : MonotoneOn (fun x => sin x - x / 2) (Set.Icc 0 (π / 3)) :=
        monotoneOn_of_deriv_nonneg (convex_Icc _ _)
          ((continuous_sin.sub (continuous_id.div_const 2)).continuousOn)
          (fun x _ => ((hasDerivAt_sin x).sub ((hasDerivAt_id' x).div_const 2)).differentiableAt.differentiableWithinAt)
          fun x hx => by
            rw [interior_Icc] at hx
            have hd : HasDerivAt (fun x => sin x - x / 2) (cos x - 1 / 2) x :=
              (hasDerivAt_sin x).sub ((hasDerivAt_id' x).div_const 2)
            rw [hd.deriv]
            have := Real.strictAntiOn_cos.antitoneOn ⟨hx.1.le, by linarith [hx.2, pi_pos]⟩
              ⟨by positivity, by linarith [pi_pos]⟩ hx.2.le
            rw [cos_pi_div_three] at this; linarith
      have h0 := hm ⟨le_rfl, by positivity⟩ ht ht.1
      simp only [sin_zero, zero_div, sub_zero] at h0; linarith
    have habs_sin : |sin η| = sin |η| := by
      rcases le_total 0 η with h | h
      · rw [abs_of_nonneg h, abs_of_nonneg (sin_nonneg_of_nonneg_of_le_pi h (by linarith [abs_of_nonneg h, pi_pos]))]
      · rw [abs_of_nonpos h, sin_neg, abs_of_nonpos (by
          have := sin_nonneg_of_nonneg_of_le_pi (neg_nonneg.2 h) (by linarith [abs_of_nonpos h, pi_pos])
          rw [sin_neg] at this; linarith)]
    rw [habs_sin]
    exact hpos |η| ⟨abs_nonneg η, hη_lt.le⟩
  have hη_bound : |η| ≤ 2 * (ε * κ) / c := by
    have hsin_le : |sin η| ≤ ε * κ / c := by
      rw [le_div_iff₀ hc]
      calc |sin η| * c = |c * sin η| := by rw [abs_mul, abs_of_pos hc, mul_comm]
        _ = |ε * deriv q η| := by rw [hstat]
        _ = ε * |deriv q η| := by rw [abs_mul, abs_of_nonneg hε]
        _ ≤ ε * κ := mul_le_mul_of_nonneg_left (hqb η).2.1 hε
    have h2 : 2 * (ε * κ / c) = 2 * (ε * κ) / c := by ring
    linarith
  -- `|sin x - x| ≤ |x| ^ 2 / 2` and `|cos x - (1 - x^2 / 2)| ≤ |x| ^ 3`
  have hsin_sub : ∀ x : ℝ, |sin x - x| ≤ |x| ^ 2 / 2 := fun x => by
    have hpos : ∀ t : ℝ, 0 ≤ t → |sin t - t| ≤ t ^ 2 / 2 := fun t ht => by
      have h1 : ∀ u : ℝ, 0 ≤ u → 1 - cos u ≤ u := fun u hu => by
        have hm : MonotoneOn (fun s => s - (1 - cos s)) (Set.Ici 0) :=
          monotoneOn_of_deriv_nonneg (convex_Ici 0)
            ((continuous_id.sub (continuous_const.sub continuous_cos)).continuousOn)
            (fun s _ => ((hasDerivAt_id' s).sub ((hasDerivAt_const s 1).sub (hasDerivAt_cos s))).differentiableAt.differentiableWithinAt)
            fun s _ => by
              have hd : HasDerivAt (fun s => s - (1 - cos s)) (1 - sin s) s := by
                convert (hasDerivAt_id' s).sub ((hasDerivAt_const s 1).sub (hasDerivAt_cos s)) using 1; ring
              rw [hd.deriv]; linarith [sin_le_one s]
        have h0 := hm (Set.self_mem_Ici) hu hu
        simp only [cos_zero, sub_self] at h0; linarith
      have hle1 : sin t ≤ t := Real.sin_le ht
      have hge1 : t - sin t ≤ t ^ 2 / 2 := by
        have hm : MonotoneOn (fun s => s ^ 2 / 2 - (s - sin s)) (Set.Ici 0) :=
          monotoneOn_of_deriv_nonneg (convex_Ici 0)
            (((continuous_id.pow 2).div_const 2 |>.sub (continuous_id.sub continuous_sin)).continuousOn)
            (fun s _ => ((((hasDerivAt_pow 2 s).div_const 2).sub
              ((hasDerivAt_id' s).sub (hasDerivAt_sin s)))).differentiableAt.differentiableWithinAt)
            fun s hs => by
              rw [interior_Ici] at hs
              have hd : HasDerivAt (fun s => s ^ 2 / 2 - (s - sin s)) (s - (1 - cos s)) s := by
                convert ((hasDerivAt_pow 2 s).div_const 2).sub ((hasDerivAt_id' s).sub (hasDerivAt_sin s)) using 1
                ring
              rw [hd.deriv]; linarith [h1 s hs.le]
        have h0 := hm Set.self_mem_Ici ht ht
        simp only [zero_pow two_ne_zero, zero_div, sin_zero, sub_self] at h0; linarith
      rw [abs_le]; constructor <;> linarith
    rcases le_total 0 x with h | h
    · rw [abs_of_nonneg h]; exact hpos x h
    · have h' := hpos (-x) (neg_nonneg.2 h)
      rw [sin_neg, neg_sq] at h'
      have heq : -sin x - -x = -(sin x - x) := by ring
      rw [heq, abs_neg] at h'
      rw [abs_of_nonpos h, neg_sq]; exact h'
  have hcos_sub : ∀ x : ℝ, |cos x - (1 - x ^ 2 / 2)| ≤ |x| ^ 3 / 6 := fun x => by
    have hpos : ∀ t : ℝ, 0 ≤ t → |cos t - (1 - t ^ 2 / 2)| ≤ t ^ 3 / 6 := fun t ht => by
      have hge : 1 - t ^ 2 / 2 ≤ cos t := by
        have hm : MonotoneOn (fun s => cos s - (1 - s ^ 2 / 2)) (Set.Ici 0) :=
          monotoneOn_of_deriv_nonneg (convex_Ici 0)
            ((continuous_cos.sub (continuous_const.sub ((continuous_id.pow 2).div_const 2))).continuousOn)
            (fun s _ => ((hasDerivAt_cos s).sub ((hasDerivAt_const s 1).sub
              ((hasDerivAt_pow 2 s).div_const 2))).differentiableAt.differentiableWithinAt)
            fun s hs => by
              rw [interior_Ici] at hs
              have hd : HasDerivAt (fun s => cos s - (1 - s ^ 2 / 2)) (s - sin s) s := by
                convert (hasDerivAt_cos s).sub ((hasDerivAt_const s 1).sub ((hasDerivAt_pow 2 s).div_const 2)) using 1
                ring
              rw [hd.deriv]; linarith [Real.sin_le hs.le]
        have h0 := hm Set.self_mem_Ici ht ht
        simp only [cos_zero, zero_pow two_ne_zero, zero_div, sub_zero, sub_self] at h0; linarith
      have hle : cos t - (1 - t ^ 2 / 2) ≤ t ^ 3 / 6 := by
        have hm : MonotoneOn (fun s => s ^ 3 / 6 - (cos s - (1 - s ^ 2 / 2))) (Set.Ici 0) :=
          monotoneOn_of_deriv_nonneg (convex_Ici 0)
            ((((continuous_id.pow 3).div_const 6).sub
              (continuous_cos.sub (continuous_const.sub ((continuous_id.pow 2).div_const 2)))).continuousOn)
            (fun s _ => (((hasDerivAt_pow 3 s).div_const 6).sub ((hasDerivAt_cos s).sub
              ((hasDerivAt_const s 1).sub ((hasDerivAt_pow 2 s).div_const 2)))).differentiableAt.differentiableWithinAt)
            fun s hs => by
              rw [interior_Ici] at hs
              have hd : HasDerivAt (fun s => s ^ 3 / 6 - (cos s - (1 - s ^ 2 / 2))) (s ^ 2 / 2 - (s - sin s)) s := by
                convert ((hasDerivAt_pow 3 s).div_const 6).sub ((hasDerivAt_cos s).sub
                  ((hasDerivAt_const s 1).sub ((hasDerivAt_pow 2 s).div_const 2))) using 1
                ring
              rw [hd.deriv]
              have hs1 := (abs_le.1 (hsin_sub s)).1
              rw [abs_of_nonneg hs.le] at hs1; linarith
        have h0 := hm Set.self_mem_Ici ht ht
        simp only [zero_pow (by norm_num : 3 ≠ 0), zero_pow two_ne_zero, zero_div, cos_zero, sub_zero, sub_self] at h0
        linarith
      rw [abs_of_nonneg (by linarith)]; exact hle
    rcases le_total 0 x with h | h
    · rw [abs_of_nonneg h]; exact hpos x h
    · have h' := hpos (-x) (neg_nonneg.2 h)
      rw [cos_neg, neg_sq] at h'
      rwa [abs_of_nonpos h]
  -- Bound `|deriv q η - deriv q 0| ≤ κ * |η|` and `|q η - (q 0 + deriv q 0 * η)| ≤ κ * |η|^2 / 2`
  have hq'_sub : ∀ x : ℝ, |deriv q x - deriv q 0| ≤ κ * |x| := fun x => by
    have hftc : deriv q x - deriv q 0 = ∫ t in (0 : ℝ)..x, deriv (deriv q) t :=
      (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => (hq'_diff t).hasDerivAt)
        (hq''_cont.intervalIntegrable 0 x)).symm
    rw [hftc]
    rcases le_total 0 x with h | h
    · rw [abs_of_nonneg h]
      calc |∫ t in (0 : ℝ)..x, deriv (deriv q) t|
          ≤ ∫ t in (0 : ℝ)..x, |deriv (deriv q) t| := intervalIntegral.abs_integral_le_integral_abs h
        _ ≤ ∫ _t in (0 : ℝ)..x, κ := intervalIntegral.integral_mono_on h
            (hq''_cont.abs.intervalIntegrable 0 x)
            intervalIntegrable_const (fun t _ => (hqb t).2.2)
        _ = κ * x := by rw [intervalIntegral.integral_const]; simp [mul_comm]
    · rw [intervalIntegral.integral_symm, abs_neg, abs_of_nonpos h]
      calc |∫ t in x..(0 : ℝ), deriv (deriv q) t|
          ≤ ∫ t in x..(0 : ℝ), |deriv (deriv q) t| := intervalIntegral.abs_integral_le_integral_abs h
        _ ≤ ∫ _t in x..(0 : ℝ), κ := intervalIntegral.integral_mono_on h
            (hq''_cont.abs.intervalIntegrable x 0)
            intervalIntegrable_const (fun t _ => (hqb t).2.2)
        _ = κ * (-x) := by rw [intervalIntegral.integral_const]; simp [mul_comm]
  have hq_sub : |q η - (q 0 + deriv q 0 * η)| ≤ κ * |η| ^ 2 / 2 := by
    have hftc : q η - (q 0 + deriv q 0 * η) = ∫ t in (0 : ℝ)..η, (deriv q t - deriv q 0) := by
      have h1 : q η - q 0 = ∫ t in (0 : ℝ)..η, deriv q t :=
        (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => (hq_diff t).hasDerivAt)
          (hq'_diff.continuous.intervalIntegrable 0 η)).symm
      rw [intervalIntegral.integral_sub (hq'_diff.continuous.intervalIntegrable 0 η) intervalIntegrable_const,
        intervalIntegral.integral_const, ← h1]
      simp; ring
    rw [hftc]
    rcases le_total 0 η with h | h
    · rw [abs_of_nonneg h]
      calc |∫ t in (0 : ℝ)..η, (deriv q t - deriv q 0)|
          ≤ ∫ t in (0 : ℝ)..η, |deriv q t - deriv q 0| := intervalIntegral.abs_integral_le_integral_abs h
        _ ≤ ∫ t in (0 : ℝ)..η, κ * t := intervalIntegral.integral_mono_on h
            ((hq'_diff.continuous.sub continuous_const).abs.intervalIntegrable 0 η)
            ((continuous_const.mul continuous_id).intervalIntegrable 0 η)
            (fun t ht => by have := hq'_sub t; rwa [abs_of_nonneg ht.1] at this)
        _ = κ * η ^ 2 / 2 := by
            rw [intervalIntegral.integral_const_mul, integral_id]; ring
    · rw [intervalIntegral.integral_symm, abs_neg, abs_of_nonpos h]
      calc |∫ t in η..(0 : ℝ), (deriv q t - deriv q 0)|
          ≤ ∫ t in η..(0 : ℝ), |deriv q t - deriv q 0| := intervalIntegral.abs_integral_le_integral_abs h
        _ ≤ ∫ t in η..(0 : ℝ), κ * (-t) := intervalIntegral.integral_mono_on h
            ((hq'_diff.continuous.sub continuous_const).abs.intervalIntegrable η 0)
            ((continuous_const.mul continuous_neg).intervalIntegrable η 0)
            (fun t ht => by have := hq'_sub t; rwa [abs_of_nonpos ht.2] at this)
        _ = κ * (-η) ^ 2 / 2 := by
            rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_neg, integral_id]; ring
  -- Bound `|η - ε * deriv q 0 / c| ≤ (4 / c^2) * (ε * κ)^2`
  have hη_exp : |η - ε * deriv q 0 / c| ≤ 4 / c ^ 2 * (ε * κ) ^ 2 := by
    have halg : η - ε * deriv q 0 / c = (η - sin η) + ε / c * (deriv q η - deriv q 0) := by
      have h1 : sin η = ε * deriv q η / c := by rw [eq_div_iff hc.ne', mul_comm]; exact hstat
      rw [h1]; field_simp [hc.ne']; ring
    rw [halg]
    have h1 : |η - sin η| ≤ |η| ^ 2 / 2 := by rw [abs_sub_comm]; exact hsin_sub η
    have h2 : |η| ^ 2 ≤ (2 * (ε * κ) / c) ^ 2 := pow_le_pow_left₀ (abs_nonneg η) hη_bound 2
    have h3 : |ε / c * (deriv q η - deriv q 0)| ≤ 2 / c ^ 2 * (ε * κ) ^ 2 := by
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ ε / c)]
      calc ε / c * |deriv q η - deriv q 0| ≤ ε / c * (κ * |η|) :=
            mul_le_mul_of_nonneg_left (hq'_sub η) (by positivity)
        _ ≤ ε / c * (κ * (2 * (ε * κ) / c)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hη_bound hκ) (by positivity)
        _ = 2 / c ^ 2 * (ε * κ) ^ 2 := by ring
    have h4 : (2 * (ε * κ) / c) ^ 2 / 2 = 2 / c ^ 2 * (ε * κ) ^ 2 := by ring
    calc |(η - sin η) + ε / c * (deriv q η - deriv q 0)|
        ≤ |η - sin η| + |ε / c * (deriv q η - deriv q 0)| := abs_add_le _ _
      _ ≤ 2 / c ^ 2 * (ε * κ) ^ 2 + 2 / c ^ 2 * (ε * κ) ^ 2 := by linarith
      _ = 4 / c ^ 2 * (ε * κ) ^ 2 := by ring
  -- Bound `|J η - (c + ε q 0 + ε^2 q'(0)^2 / (2 c))| ≤ (12 / c^2) * (ε * κ)^3`
  have hval_exp : |J η - (c + ε * q 0 + ε ^ 2 * deriv q 0 ^ 2 / (2 * c))| ≤ 12 / c ^ 2 * (ε * κ) ^ 3 := by
    have halg : J η - (c + ε * q 0 + ε ^ 2 * deriv q 0 ^ 2 / (2 * c)) =
        c * (cos η - (1 - η ^ 2 / 2)) + ε * (q η - (q 0 + deriv q 0 * η)) -
          c / 2 * (η - ε * deriv q 0 / c) ^ 2 := by
      simp only [J]; field_simp [hc.ne']; ring
    rw [halg]
    have h1 : |c * (cos η - (1 - η ^ 2 / 2))| ≤ 4 / (3 * c ^ 2) * (ε * κ) ^ 3 := by
      rw [abs_mul, abs_of_pos hc]
      have hη3 : |η| ^ 3 ≤ (2 * (ε * κ) / c) ^ 3 := pow_le_pow_left₀ (abs_nonneg η) hη_bound 3
      calc c * |cos η - (1 - η ^ 2 / 2)| ≤ c * (|η| ^ 3 / 6) :=
            mul_le_mul_of_nonneg_left (hcos_sub η) hc.le
        _ ≤ c * ((2 * (ε * κ) / c) ^ 3 / 6) := by gcongr
        _ = 4 / (3 * c ^ 2) * (ε * κ) ^ 3 := by field_simp [hc.ne']; ring
    have h2 : |ε * (q η - (q 0 + deriv q 0 * η))| ≤ 2 / c ^ 2 * (ε * κ) ^ 3 := by
      rw [abs_mul, abs_of_nonneg hε]
      have hη2 : |η| ^ 2 ≤ (2 * (ε * κ) / c) ^ 2 := pow_le_pow_left₀ (abs_nonneg η) hη_bound 2
      calc ε * |q η - (q 0 + deriv q 0 * η)| ≤ ε * (κ * |η| ^ 2 / 2) :=
            mul_le_mul_of_nonneg_left hq_sub hε
        _ ≤ ε * (κ * (2 * (ε * κ) / c) ^ 2 / 2) := by gcongr
        _ = 2 / c ^ 2 * (ε * κ) ^ 3 := by ring
    have h3 : |c / 2 * (η - ε * deriv q 0 / c) ^ 2| ≤ 8 / (5 * c ^ 2) * (ε * κ) ^ 3 := by
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ c / 2), abs_pow]
      have hsq : |η - ε * deriv q 0 / c| ^ 2 ≤ (4 / c ^ 2 * (ε * κ) ^ 2) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) hη_exp 2
      have h4 : (ε * κ) ^ 4 ≤ (c / 5) * (ε * κ) ^ 3 := by
        have : (ε * κ) ^ 4 = (ε * κ) * (ε * κ) ^ 3 := by ring
        rw [this]; exact mul_le_mul_of_nonneg_right hεκ (by positivity)
      calc c / 2 * |η - ε * deriv q 0 / c| ^ 2
          ≤ c / 2 * (4 / c ^ 2 * (ε * κ) ^ 2) ^ 2 := mul_le_mul_of_nonneg_left hsq (by positivity)
        _ = 8 / c ^ 3 * (ε * κ) ^ 4 := by field_simp [hc.ne']; ring
        _ ≤ 8 / c ^ 3 * ((c / 5) * (ε * κ) ^ 3) := mul_le_mul_of_nonneg_left h4 (by positivity)
        _ = 8 / (5 * c ^ 2) * (ε * κ) ^ 3 := by field_simp [hc.ne']
    have htri : |c * (cos η - (1 - η ^ 2 / 2)) + ε * (q η - (q 0 + deriv q 0 * η)) -
          c / 2 * (η - ε * deriv q 0 / c) ^ 2| ≤
        |c * (cos η - (1 - η ^ 2 / 2))| + |ε * (q η - (q 0 + deriv q 0 * η))| +
          |c / 2 * (η - ε * deriv q 0 / c) ^ 2| := by
      linarith [abs_sub (c * (cos η - (1 - η ^ 2 / 2)) + ε * (q η - (q 0 + deriv q 0 * η)))
          (c / 2 * (η - ε * deriv q 0 / c) ^ 2),
        abs_add_le (c * (cos η - (1 - η ^ 2 / 2))) (ε * (q η - (q 0 + deriv q 0 * η)))]
    have hcoef : (4 / (3 * c ^ 2) + 2 / c ^ 2 + 8 / (5 * c ^ 2)) * (ε * κ) ^ 3 ≤ 12 / c ^ 2 * (ε * κ) ^ 3 := by
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      have hc2 : 0 < c ^ 2 := sq_pos_of_pos hc
      have : 4 / (3 * c ^ 2) + 2 / c ^ 2 + 8 / (5 * c ^ 2) = (74 / 15) / c ^ 2 := by field_simp; ring
      rw [this, div_le_div_iff_of_pos_right hc2]; norm_num
    linarith
  refine ⟨by rwa [hsup_eq], η, hη_lt, hsup_eq.symm, huniq, ?_⟩
  refine hη_exp.trans ?_
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  exact div_le_div_of_nonneg_right (by norm_num) (sq_nonneg c)

/-- **Stub. `prop:counter`**: `E V_t = n(c₁ − c₂) + 1/c₁ − (2+2t)/c₂ + O(n^{-1/2})`, uniformly in `t ∈ [0,1]`. -/
theorem prop_counter {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) :
    ∃ C, ∀ n : ℕ, 0 < n → ∀ t ∈ Set.Icc (0 : ℝ) 1,
      |∫ ω, Vorb c₁ c₂ n t ω ∂gauss6 - (n * (c₁ - c₂) + 1 / c₁ - (2 + 2 * t) / c₂)| ≤ C / √(n : ℝ) := by
  sorry

/-- **`prop:counter`, the gap** (from the stub `prop_counter`): `E V₁ − E V₀ = −2/c₂ + O(n^{-1/2})`, so `E V₁ < E V₀` for all large `n`:
Gordon's inequality fails at finite `n` for `k = 2`. -/
theorem prop_counter_gap {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) :
    (∃ C, ∀ n : ℕ, 0 < n →
      |∫ ω, Vorb c₁ c₂ n 1 ω ∂gauss6 - ∫ ω, Vorb c₁ c₂ n 0 ω ∂gauss6 + 2 / c₂| ≤ C / √(n : ℝ)) ∧
    ∀ᶠ n : ℕ in atTop, ∫ ω, Vorb c₁ c₂ n 1 ω ∂gauss6 < ∫ ω, Vorb c₁ c₂ n 0 ω ∂gauss6 := by
  obtain ⟨C, hC⟩ := prop_counter hc₁ hc₂
  have h01 : ∀ n : ℕ, 0 < n →
      |∫ ω, Vorb c₁ c₂ n 1 ω ∂gauss6 - ∫ ω, Vorb c₁ c₂ n 0 ω ∂gauss6 + 2 / c₂| ≤ 2 * C / √(n : ℝ) := by
    intro n hn
    have h1 := hC n hn 1 ⟨zero_le_one, le_rfl⟩
    have h0 := hC n hn 0 ⟨le_rfl, zero_le_one⟩
    rw [abs_le] at h0 h1 ⊢
    have e : 2 * C / √(n : ℝ) = C / √(n : ℝ) + C / √(n : ℝ) := by ring
    have e1 : (2 + 2 * 1 : ℝ) / c₂ = 2 / c₂ + 2 / c₂ := by ring
    have e0 : (2 + 2 * 0 : ℝ) / c₂ = 2 / c₂ := by ring
    rw [e0] at h0
    rw [e1] at h1
    obtain ⟨a0, b0⟩ := h0
    obtain ⟨a1, b1⟩ := h1
    constructor <;> linarith
  refine ⟨⟨2 * C, h01⟩, ?_⟩
  -- `2C/√n < 2/c₂` for large `n`
  have hlim : Tendsto (fun n : ℕ => 2 * C / √(n : ℝ)) atTop (𝓝 0) := by
    have : Tendsto (fun n : ℕ => √(n : ℝ)) atTop atTop :=
      Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
    simpa using this.const_div_atTop (2 * C)
  have hev := (hlim.eventually (gt_mem_nhds (show (0 : ℝ) < 2 / c₂ by positivity)))
  filter_upwards [hev, eventually_gt_atTop 0] with n hn hn0
  have := abs_le.1 (h01 n hn0)
  linarith [this.2]

/-- Append `j` fixed columns: `[L₀, L₁]`. -/
def appendCols {n j : ℕ} (L0 : Mat n 2) (L1 : Mat n j) : Mat n (2 + j) :=
  Matrix.of fun i a => Fin.addCases (fun a => L0 i a) (fun b => L1 i b) a

/-- The first two columns of an `n × (2 + j)` matrix. -/
def take2 {n j : ℕ} (L : Mat n (2 + j)) : Mat n 2 := Matrix.of fun i a => L i (Fin.castAdd j a)

/-- **Stub. `prop:counter`, `k > 2`.** With `Q = I_k`, the orbits acting on the first two columns and the other
columns fixed (`L = [L₀O_θ, L₁]`, `R = [R₀O_φ, R₁]`, on the shells), both `tr(LᵀXR)` and `Ψ_Q` are sums over columns,
so `H_t` is the `k = 2` field plus a centred variable that does not depend on `(θ, φ)`. Hence `E V_t` is unchanged,
for any landscape `f` of the first two columns that is bounded on the orbits (as in the paper). Without the bound the
statement can fail: `sSup` of an unbounded set is `0` in Lean, so `V_t` need not shift by the added variable. -/
theorem prop_counter_k {n p j : ℕ} (hn : 0 < n) (hp : 0 < p) {L0 : Mat n 2} {R0 : Mat p 2} {L1 : Mat n j}
    {R1 : Mat p j} (hL : OnShell (n : ℝ) 1 (appendCols L0 L1)) (hR : OnShell (p : ℝ) 1 (appendCols R0 R1))
    (f : Mat n 2 → Mat p 2 → ℝ) (hfb : ∃ B, ∀ θ φ : ℝ, |f (L0 * rot θ) (R0 * rot φ)| ≤ B)
    (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    EVc 1 1 (Set.range fun θ : ℝ => appendCols (L0 * rot θ) L1) (Set.range fun φ : ℝ => appendCols (R0 * rot φ) R1)
        (fun L R => f (take2 L) (take2 R)) t =
      EVc 1 1 (Set.range fun θ : ℝ => L0 * rot θ) (Set.range fun φ : ℝ => R0 * rot φ) f t := by
  sorry

end FrozenCGMT.Static

end
