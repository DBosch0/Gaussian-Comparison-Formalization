/-
**`lem:galerkin`: the structure of the BEN operator and the time-direction estimates.**

* `galerkin_struct`: for `F = S + M + B + c` with `S` linear and skew (`⟨Sz, z⟩ = 0`: the min–max couplings
  `v₁ᵀXw`, `v₂ᵀXρ`, `∫ρ·w'`), `B` linear and positive (`β(e) = ⟨Be, e⟩`: the boundary term `½|w(T)|²`),
  `M` `μ`-strongly monotone and `L`-Lipschitz (the diagonal terms `λw`, `λρ`, `∇ψ*(v₁)`, `∇ψ*(v₂)`), and the
  Galerkin data `z_K, ẑ ∈ V` with `⟨S_D δ, e⟩ = ⟨Bδ, e⟩ = 0` for the derivative part `S_D` of `S` (`S = S_X + S_D`)
  and `‖S_X‖ ≤ s`: `‖z_K − z_∞‖ ≤ (1 + (L + s)/μ)‖z_∞ − ẑ‖`.
* `psi_mono`, `psi_lip`: `1/A ≤ ψ*'' ≤ κ*` gives `(ψ*'(a) − ψ*'(b))(a − b) ≥ (a − b)²/A` and
  `|ψ*'(a) − ψ*'(b)| ≤ κ*|a − b|`.
* `orth_T`: `(I − P)g` is `L²(0,T)`-orthogonal to every polynomial of degree `< K` in `t` (so the derivative coupling
  `∫ δ_ρ e_w'` vanishes); `boundary_T`: `∫₀ᵀ (I − P)g = 0` for `K ≥ 1` (so `δ_w(T) = 0`).
* `prim_bound`: `∫₀ᵀ (∫₀ᵗ d)² dt ≤ T² ∫₀ᵀ d²` (from `δ_w' = (I − P)w'` to `δ_w`).
* `rate_coords`: the coordinatewise rate `Σ_c ∫₀ᵀ (g_c − P g_c)² ≤ T² Σ_c ∫₀ᵀ g_c'² / ((2K−1)(2K+1))`.
-/
import FrozenCGMT.Galerkin
import FrozenCGMT.Legendre.Approx
import FrozenCGMT.GFStab

open RealInnerProductSpace Polynomial intervalIntegral MeasureTheory Filter Topology Set

set_option linter.unusedVariables false

namespace FrozenCGMT

/-- **The structured Céa estimate.** -/
theorem galerkin_struct {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (SX SD B : H →L[ℝ] H) (M : H → H) (c : H) (V : Submodule ℝ H) {μ L s : ℝ} (hμ : 0 < μ) (hL : 0 ≤ L)
    (hs : 0 ≤ s) (hskew : ∀ z, ⟪(SX + SD) z, z⟫ = 0) (hB : ∀ z, 0 ≤ ⟪B z, z⟫)
    (hM : ∀ z z', μ * ‖z - z'‖ ^ 2 ≤ ⟪M z - M z', z - z'⟫) (hML : ∀ z z', ‖M z - M z'‖ ≤ L * ‖z - z'‖)
    (hSX : ‖SX‖ ≤ s) {zK zinf zhat : H} (hzK : zK ∈ V) (hzhat : zhat ∈ V)
    (horth : ∀ ζ ∈ V, ⟪((SX + SD) zK + M zK + B zK + c) - ((SX + SD) zinf + M zinf + B zinf + c), ζ⟫ = 0)
    (hD : ∀ e ∈ V, ⟪SD (zinf - zhat), e⟫ = 0) (hBe : ∀ e ∈ V, ⟪B (zinf - zhat), e⟫ = 0) :
    ‖zK - zinf‖ ≤ (1 + (L + s) / μ) * ‖zinf - zhat‖ ∧
      ⟪B (zK - zhat), zK - zhat⟫ ≤ (L + s) * ‖zinf - zhat‖ * ‖zK - zhat‖ := by
  set F : H → H := fun z => (SX + SD) z + M z + B z + c
  have hmono : ∀ z z', μ * ‖z - z'‖ ^ 2 + ⟪B (z - z'), z - z'⟫ ≤ ⟪F z - F z', z - z'⟫ := by
    intro z z'
    have e : F z - F z' = (SX + SD) (z - z') + (M z - M z') + B (z - z') := by
      simp only [F, map_sub]; abel
    rw [e, inner_add_left, inner_add_left, hskew, zero_add]
    linarith [hM z z']
  refine galerkin_cea F V hμ (by positivity) (fun e => ⟪B e, e⟫) hB hmono hzK hzhat horth ?_
  intro e he
  have e1 : F zinf - F zhat = SX (zinf - zhat) + SD (zinf - zhat) + (M zinf - M zhat) + B (zinf - zhat) := by
    simp only [F, map_sub, ContinuousLinearMap.add_apply]; abel
  rw [e1, inner_add_left, inner_add_left, inner_add_left, hD e he, hBe e he, add_zero, add_zero]
  have t1 : ⟪SX (zinf - zhat), e⟫ ≤ s * ‖zinf - zhat‖ * ‖e‖ :=
    (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right ((SX.le_opNorm _).trans
      (mul_le_mul_of_nonneg_right hSX (norm_nonneg _))) (norm_nonneg _))
  have t2 : ⟪M zinf - M zhat, e⟫ ≤ L * ‖zinf - zhat‖ * ‖e‖ :=
    (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hML _ _) (norm_nonneg _))
  nlinarith [t1, t2]

/-- `1/A ≤ ψ*''` gives strong monotonicity of `ψ*'`. -/
theorem psi_mono {f f' : ℝ → ℝ} {A : ℝ} (hA : 0 < A) (hd : ∀ x, HasDerivAt f (f' x) x)
    (hlow : ∀ x, 1 / A ≤ f' x) (a b : ℝ) : (a - b) ^ 2 / A ≤ (f a - f b) * (a - b) := by
  rcases lt_trichotomy a b with h | h | h
  · obtain ⟨c, -, hc⟩ := exists_hasDerivAt_eq_slope f f' h (fun x _ => (hd x).continuousAt.continuousWithinAt)
      fun x _ => hd x
    have : f b - f a = f' c * (b - a) := by rw [hc]; field_simp [sub_ne_zero.2 h.ne']
    have h1 := hlow c
    have : (f a - f b) * (a - b) = f' c * (a - b) ^ 2 := by linear_combination (b - a) * this
    rw [this, div_eq_mul_one_div, mul_comm]
    exact mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
  · subst h; simp
  · obtain ⟨c, -, hc⟩ := exists_hasDerivAt_eq_slope f f' h (fun x _ => (hd x).continuousAt.continuousWithinAt)
      fun x _ => hd x
    have : f a - f b = f' c * (a - b) := by rw [hc]; field_simp [sub_ne_zero.2 h.ne']
    have h1 := hlow c
    rw [this, show f' c * (a - b) * (a - b) = f' c * (a - b) ^ 2 by ring, div_eq_mul_one_div, mul_comm]
    exact mul_le_mul_of_nonneg_right h1 (sq_nonneg _)

/-- `|ψ*''| ≤ κ*` gives the Lipschitz bound on `ψ*'`. -/
theorem psi_lip {f f' : ℝ → ℝ} {κ : ℝ} (hd : ∀ x, HasDerivAt f (f' x) x) (hup : ∀ x, |f' x| ≤ κ) (a b : ℝ) :
    |f a - f b| ≤ κ * |a - b| := by
  have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := f) (s := Set.univ) (C := κ)
    (fun x _ => (hd x).hasDerivWithinAt) (fun x _ => by rw [Real.norm_eq_abs]; exact hup x) convex_univ
    (Set.mem_univ b) (Set.mem_univ a)
  simpa [Real.norm_eq_abs] using this

open Legendre

/-- The rescaled projection on `[0, T]`. -/
noncomputable def PT (T : ℝ) (g : ℝ → ℝ) (K : ℕ) (x : ℝ) : ℝ := (Pp (fun s => g (T * s)) K).eval (x / T)

lemma cv_T {T : ℝ} (hT : 0 < T) (f : ℝ → ℝ) : ∫ x in (0:ℝ)..T, f x = T * ∫ s in (0:ℝ)..1, f (T * s) := by
  rw [intervalIntegral.integral_comp_mul_left f hT.ne', smul_eq_mul, mul_zero, mul_one]
  field_simp

lemma comp_cont {T : ℝ} (hT : 0 < T) {g : ℝ → ℝ} (hg : ContinuousOn g (Set.Icc 0 T)) :
    ContinuousOn (fun s => g (T * s)) (Set.Icc 0 1) :=
  hg.comp (continuousOn_const.mul continuousOn_id) fun s hs => ⟨by nlinarith [hs.1], by nlinarith [hs.2]⟩

/-- **The derivative coupling vanishes**: `(I − P)g ⊥ q(t/T)` for `deg q < K`. -/
theorem orth_T {T : ℝ} (hT : 0 < T) {g : ℝ → ℝ} (hg : ContinuousOn g (Set.Icc 0 T)) {K : ℕ} {q : ℝ[X]}
    (hq : q.natDegree < K ∨ q = 0) : ∫ x in (0:ℝ)..T, (g x - PT T g K x) * q.eval (x / T) = 0 := by
  rw [cv_T hT]
  have h := orth_res (comp_cont hT hg) (K := K) hq
  simp only [PT, mul_div_cancel_left₀ _ hT.ne']
  rw [h, mul_zero]

/-- **The boundary term vanishes**: `∫₀ᵀ (I − P)g = 0` for `K ≥ 1`. -/
theorem boundary_T {T : ℝ} (hT : 0 < T) {g : ℝ → ℝ} (hg : ContinuousOn g (Set.Icc 0 T)) {K : ℕ} (hK : 1 ≤ K) :
    ∫ x in (0:ℝ)..T, (g x - PT T g K x) = 0 := by
  have := orth_T hT hg (K := K) (q := 1) (Or.inl (by rw [natDegree_one]; omega))
  simpa using this

/-- **From `δ_w'` to `δ_w`**: `∫₀ᵀ (∫₀ᵗ d)² ≤ T² ∫₀ᵀ d²`. -/
theorem prim_bound {T : ℝ} (hT : 0 < T) {d : ℝ → ℝ} (hd : Continuous d) :
    ∫ t in (0:ℝ)..T, (∫ s in (0:ℝ)..t, d s) ^ 2 ≤ T ^ 2 * ∫ s in (0:ℝ)..T, d s ^ 2 := by
  have hpt : ∀ t ∈ Set.Icc (0:ℝ) T, (∫ s in (0:ℝ)..t, d s) ^ 2 ≤ T * ∫ s in (0:ℝ)..T, d s ^ 2 := by
    intro t ht
    -- Cauchy–Schwarz: `(∫₀ᵗ d)² ≤ t ∫₀ᵗ d²`
    have cs : (∫ s in (0:ℝ)..t, d s) ^ 2 ≤ t * ∫ s in (0:ℝ)..t, d s ^ 2 := by
      have h0 : 0 ≤ ∫ s in (0:ℝ)..t, (d s - (∫ r in (0:ℝ)..t, d r) / t) ^ 2 :=
        intervalIntegral.integral_nonneg ht.1 fun s _ => sq_nonneg _
      rcases ht.1.eq_or_lt with h | h
      · subst h; simp
      set m := ∫ r in (0:ℝ)..t, d r
      have hi : IntervalIntegrable (fun s => d s ^ 2) volume 0 t := (hd.pow 2).intervalIntegrable _ _
      have e : ∫ s in (0:ℝ)..t, (d s - m / t) ^ 2 = (∫ s in (0:ℝ)..t, d s ^ 2) - 2 * (m / t) * m + (m / t) ^ 2 * t := by
        have : (fun s => (d s - m / t) ^ 2) = fun s => d s ^ 2 - 2 * (m / t) * d s + (m / t) ^ 2 := by
          funext s; ring
        rw [this, intervalIntegral.integral_add (hi.sub ((hd.intervalIntegrable _ _).const_mul _))
          intervalIntegrable_const, intervalIntegral.integral_sub hi ((hd.intervalIntegrable _ _).const_mul _),
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const]
        simp; ring
      rw [e] at h0
      have : (m / t) ^ 2 * t = m ^ 2 / t := by field_simp
      rw [this] at h0
      have h2 : m ^ 2 / t ≤ ∫ s in (0:ℝ)..t, d s ^ 2 := by
        have : 2 * (m / t) * m = 2 * (m ^ 2 / t) := by ring
        linarith
      rw [div_le_iff₀ h] at h2; linarith
    have mono : ∫ s in (0:ℝ)..t, d s ^ 2 ≤ ∫ s in (0:ℝ)..T, d s ^ 2 :=
      intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2 (ae_of_all _ fun s => sq_nonneg _)
        ((hd.pow 2).intervalIntegrable _ _)
    have hnn : 0 ≤ ∫ s in (0:ℝ)..t, d s ^ 2 := intervalIntegral.integral_nonneg ht.1 fun s _ => sq_nonneg _
    calc (∫ s in (0:ℝ)..t, d s) ^ 2 ≤ t * ∫ s in (0:ℝ)..t, d s ^ 2 := cs
      _ ≤ T * ∫ s in (0:ℝ)..T, d s ^ 2 := mul_le_mul ht.2 mono hnn hT.le
  have hc : Continuous fun t => (∫ s in (0:ℝ)..t, d s) ^ 2 :=
    (intervalIntegral.continuous_primitive (fun a b => hd.intervalIntegrable a b) 0).pow 2
  calc ∫ t in (0:ℝ)..T, (∫ s in (0:ℝ)..t, d s) ^ 2 ≤ ∫ t in (0:ℝ)..T, T * ∫ s in (0:ℝ)..T, d s ^ 2 :=
        intervalIntegral.integral_mono_on hT.le (hc.intervalIntegrable _ _) intervalIntegrable_const hpt
    _ = T ^ 2 * ∫ s in (0:ℝ)..T, d s ^ 2 := by simp; ring

/-- **The coordinatewise rate.** -/
theorem rate_coords {ι : Type*} (S : Finset ι) {T : ℝ} (hT : 0 < T) {g g' : ι → ℝ → ℝ}
    (hd : ∀ c ∈ S, ∀ x ∈ Set.Icc (0:ℝ) T, HasDerivAt (g c) (g' c x) x)
    (hg' : ∀ c ∈ S, ContinuousOn (g' c) (Set.Icc 0 T)) {K : ℕ} (hK : 1 ≤ K) :
    ∑ c ∈ S, ∫ x in (0:ℝ)..T, (g c x - PT T (g c) K x) * (g c x - PT T (g c) K x) ≤
      T ^ 2 * (∑ c ∈ S, ∫ x in (0:ℝ)..T, g' c x * g' c x) / ((2 * K - 1) * (2 * K + 1)) := by
  rw [Finset.mul_sum, Finset.sum_div]
  exact Finset.sum_le_sum fun c hc => legendre_rate_T hT (hd c hc) (hg' c hc) hK

/-- **The regularity input of `lem:galerkin`**: along a flow `a' = −F(a)` of a monotone `F` (gradient flow of a
convex function) the speed is nonincreasing, `‖F(a(t))‖ ≤ ‖F(a(0))‖` (so `‖w'(t)‖ ≤ ‖w'(0)‖`, and with
`∇²Φ ≤ L_Φ` also `‖w''(t)‖ ≤ L_Φ‖w'(0)‖`). -/
theorem gf_speed {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {F : E → E}
    (hF : ∀ x y, 0 ≤ ⟪F x - F y, x - y⟫) {a : ℝ → E} (hc : ContinuousOn a (Ici 0))
    (hd : ∀ t, 0 ≤ t → HasDerivWithinAt a (-F (a t)) (Ici t) t) {t : ℝ} (ht : 0 ≤ t) :
    ‖F (a t)‖ ≤ ‖F (a 0)‖ := by
  -- comparison with the shifted flow
  have hcmp : ∀ h > 0, ‖a (t + h) - a t‖ ≤ ‖a h - a 0‖ := by
    intro h hh
    have hb' : ∀ s ∈ Ico 0 t, HasDerivWithinAt (fun s => a (s + h)) (-F (a (s + h)) + 0) (Ici s) s := by
      intro s hs
      have h1 := hd (s + h) (by linarith [hs.1])
      have h2 : HasDerivWithinAt (fun s : ℝ => s + h) 1 (Ici s) s := (hasDerivAt_id s |>.add_const h).hasDerivWithinAt
      have := h1.scomp s h2 (fun x hx => by simp only [mem_Ici] at hx ⊢; linarith)
      simpa [Function.comp_def] using this
    have ha' : ∀ s ∈ Ico 0 t, HasDerivWithinAt a (-F (a s) + 0) (Ici s) s := fun s hs => by
      simpa using hd s hs.1
    have hcb : ContinuousOn (fun s => a (s + h)) (Icc 0 t) :=
      hc.comp (continuousOn_id.add continuousOn_const) fun s hs => by simp only [mem_Ici]; linarith [hs.1]
    have := flow_compare hF hcb (hc.mono Icc_subset_Ici_self) hb' ha' (m := fun _ => 0) continuous_const
      (fun s _ => by simp) t ⟨ht, le_rfl⟩
    simpa [add_comm h] using this
  -- pass to the limit `h → 0⁺`
  have lim : ∀ τ, 0 ≤ τ → Tendsto (fun h => ‖a (τ + h) - a τ‖ / h) (𝓝[>] 0) (𝓝 ‖F (a τ)‖) := by
    intro τ hτ
    have hs := (hasDerivWithinAt_iff_tendsto_slope.1 (hd τ hτ))
    rw [Ici_sdiff_left] at hs
    have hmap : Tendsto (fun h : ℝ => τ + h) (𝓝[>] 0) (𝓝[>] τ) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have : Tendsto (fun h : ℝ => τ + h) (𝓝 0) (𝓝 (τ + 0)) := tendsto_const_nhds.add tendsto_id
        rw [add_zero] at this
        exact this.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with h hh; simp only [mem_Ioi] at hh ⊢; linarith
    have := (hs.comp hmap).norm
    rw [norm_neg] at this
    refine this.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with h hh
    simp only [Function.comp_apply, slope, vsub_eq_sub, add_sub_cancel_left, norm_smul, norm_inv,
      Real.norm_eq_abs, abs_of_pos (show (0:ℝ) < h from hh)]
    rw [div_eq_inv_mul]
  refine le_of_tendsto_of_tendsto (lim t ht) (by simpa using lim 0 le_rfl) ?_
  filter_upwards [self_mem_nhdsWithin] with h hh
  exact div_le_div_of_nonneg_right (by simpa using hcmp h hh) (le_of_lt hh)

/-- **`lem:galerkin`, assembled**: the structured Céa estimate with the coordinatewise Legendre rate gives
`‖z_K − z_∞‖ ≤ (1 + (L + s)/μ) · T √G / K` whenever `‖z_∞ − ẑ‖² ≤ T² G/((2K−1)(2K+1))`. -/
theorem galerkin_rate {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (SX SD B : H →L[ℝ] H) (M : H → H) (c : H) (V : Submodule ℝ H) {μ L s : ℝ} (hμ : 0 < μ) (hL : 0 ≤ L)
    (hs : 0 ≤ s) (hskew : ∀ z, ⟪(SX + SD) z, z⟫ = 0) (hB : ∀ z, 0 ≤ ⟪B z, z⟫)
    (hM : ∀ z z', μ * ‖z - z'‖ ^ 2 ≤ ⟪M z - M z', z - z'⟫) (hML : ∀ z z', ‖M z - M z'‖ ≤ L * ‖z - z'‖)
    (hSX : ‖SX‖ ≤ s) {zK zinf zhat : H} (hzK : zK ∈ V) (hzhat : zhat ∈ V)
    (horth : ∀ ζ ∈ V, ⟪((SX + SD) zK + M zK + B zK + c) - ((SX + SD) zinf + M zinf + B zinf + c), ζ⟫ = 0)
    (hD : ∀ e ∈ V, ⟪SD (zinf - zhat), e⟫ = 0) (hBe : ∀ e ∈ V, ⟪B (zinf - zhat), e⟫ = 0)
    {T G : ℝ} (hT : 0 < T) (hG : 0 ≤ G) {K : ℕ} (hK : 1 ≤ K)
    (happ : ‖zinf - zhat‖ ^ 2 ≤ T ^ 2 * G / ((2 * K - 1) * (2 * K + 1))) :
    ‖zK - zinf‖ ≤ (1 + (L + s) / μ) * (T * √G / K) := by
  have h1 := (galerkin_struct SX SD B M c V hμ hL hs hskew hB hM hML hSX hzK hzhat horth hD hBe).1
  have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have h2 : ‖zinf - zhat‖ ≤ T * √G / K := by
    have hD' : (K : ℝ) ^ 2 ≤ (2 * K - 1) * (2 * K + 1) := by nlinarith
    have : ‖zinf - zhat‖ ^ 2 ≤ (T * √G / K) ^ 2 := by
      rw [div_pow, mul_pow, Real.sq_sqrt hG]
      refine happ.trans ?_
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) hD'
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 this
  exact h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))

end FrozenCGMT
