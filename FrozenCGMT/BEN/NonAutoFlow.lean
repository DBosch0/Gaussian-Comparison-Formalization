/-
**Non-autonomous gradient-type flows.** For `G : ℝ → E → E` jointly `C¹`, monotone and `L_w`-Lipschitz in `x`, and
`M_t`-Lipschitz in `t`:
* `na_flow_exists`: the flow `w' = −G(t, w)`, `w(0) = w₀`, exists on `ℝ` (the autonomous flow of `(t, x) ↦ (1, −G(t, x))`
  on `ℝ × E`, `BENP.flow_exists`);
* `na_hasDerivAt_u`: `u(t) = G(t, w(t))` is differentiable, `u' = DG(t, w)(1, −u)`;
* `na_speed`: **`‖u(t)‖ ≤ ‖G(0, w₀)‖ + M_t t`** for `t ≥ 0` (energy estimate: `⟪u, u'⟫ ≤ M_t‖u‖`, since `D_xG ⪰ 0`).
This replaces `gf_speed` (`‖w'‖` nonincreasing) for flows with time-dependent sources.
-/
import FrozenCGMT.BEN.Flow

open Set Metric
open scoped NNReal RealInnerProductSpace

namespace FrozenCGMT.BENP

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- The hypotheses on the time-dependent field. -/
structure NAField (G : ℝ → E → E) (Lw Mt : ℝ) : Prop where
  cd : ContDiff ℝ 1 fun p : ℝ × E => G p.1 p.2
  mono : ∀ t x y, 0 ≤ ⟪G t x - G t y, x - y⟫
  lipx : ∀ t x y, ‖G t x - G t y‖ ≤ Lw * ‖x - y‖
  lipt : ∀ t t' x, ‖G t x - G t' x‖ ≤ Mt * |t - t'|
  hLw : 0 ≤ Lw
  hMt : 0 ≤ Mt

omit [CompleteSpace E] in
/-- **The derivative of a map Lipschitz in each variable**: `‖DK(t, x)(1, y)‖ ≤ K_t + K_x‖y‖`. -/
theorem fderiv_prod_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {K : ℝ × E → F}
    {Kt Kx : ℝ} (hKt : 0 ≤ Kt) (hKx : 0 ≤ Kx) (ht : ∀ t t' x, ‖K (t, x) - K (t', x)‖ ≤ Kt * |t - t'|)
    (hx : ∀ t x y, ‖K (t, x) - K (t, y)‖ ≤ Kx * ‖x - y‖) {p : ℝ × E} (hd : DifferentiableAt ℝ K p) (y : E) :
    ‖fderiv ℝ K p ((1 : ℝ), y)‖ ≤ Kt + Kx * ‖y‖ := by
  have hc : HasDerivAt (fun τ : ℝ => (p.1 + τ, p.2 + τ • y)) ((1 : ℝ), y) 0 := by
    refine ((hasDerivAt_id (0 : ℝ)).const_add p.1).prodMk ?_
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const y).const_add p.2
  have hp : HasFDerivAt K (fderiv ℝ K p) (p.1 + 0, p.2 + (0 : ℝ) • y) := by simpa using hd.hasFDerivAt
  have hD : HasDerivAt (fun τ : ℝ => K (p.1 + τ, p.2 + τ • y)) (fderiv ℝ K p ((1 : ℝ), y)) 0 := by
    have := hp.comp_hasDerivAt (0 : ℝ) hc; exact this
  have hn : 0 ≤ Kt + Kx * ‖y‖ := by positivity
  have hl : LipschitzWith (Kt + Kx * ‖y‖).toNNReal fun τ : ℝ => K (p.1 + τ, p.2 + τ • y) := by
    refine LipschitzWith.of_dist_le_mul fun a b => ?_
    rw [Real.coe_toNNReal _ hn, dist_eq_norm, Real.dist_eq]
    have h1 := ht (p.1 + a) (p.1 + b) (p.2 + a • y)
    have h2 := hx (p.1 + b) (p.2 + a • y) (p.2 + b • y)
    rw [show p.1 + a - (p.1 + b) = a - b by ring] at h1
    rw [show p.2 + a • y - (p.2 + b • y) = (a - b) • y by rw [sub_smul]; abel, norm_smul,
      Real.norm_eq_abs] at h2
    have t1 := norm_sub_le_norm_sub_add_norm_sub (K (p.1 + a, p.2 + a • y)) (K (p.1 + b, p.2 + a • y))
      (K (p.1 + b, p.2 + b • y))
    have := abs_nonneg (a - b)
    nlinarith [norm_nonneg y]
  have := norm_deriv_le_of_lipschitz (𝕜 := ℝ) (x₀ := 0) hl
  rwa [hD.deriv, Real.coe_toNNReal _ hn] at this

omit [CompleteSpace E] in
/-- `‖DK(t, x)(1, y)‖ ≤ ‖DK(t, x)(1, 0)‖ + K_x‖y‖` for `K` that is `K_x`-Lipschitz in `x`. -/
theorem fderiv_prod_le' {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {K : ℝ × E → F}
    {Kx : ℝ} (hKx : 0 ≤ Kx) (hx : ∀ t x y, ‖K (t, x) - K (t, y)‖ ≤ Kx * ‖x - y‖) {p : ℝ × E}
    (hd : DifferentiableAt ℝ K p) (y : E) :
    ‖fderiv ℝ K p ((1 : ℝ), y)‖ ≤ ‖fderiv ℝ K p ((1 : ℝ), (0 : E))‖ + Kx * ‖y‖ := by
  have e : ((1 : ℝ), y) = ((1 : ℝ), (0 : E)) + ((0 : ℝ), y) := by simp
  rw [e, map_add]
  refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
  have hc : HasDerivAt (fun τ : ℝ => (p.1, p.2 + τ • y)) ((0 : ℝ), y) 0 := by
    refine (hasDerivAt_const 0 p.1).prodMk ?_
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const y).const_add p.2
  have hp : HasFDerivAt K (fderiv ℝ K p) (p.1, p.2 + (0 : ℝ) • y) := by simpa using hd.hasFDerivAt
  have hD : HasDerivAt (fun τ : ℝ => K (p.1, p.2 + τ • y)) (fderiv ℝ K p ((0 : ℝ), y)) 0 := by
    have := hp.comp_hasDerivAt (0 : ℝ) hc; exact this
  have hn : 0 ≤ Kx * ‖y‖ := by positivity
  have hl : LipschitzWith (Kx * ‖y‖).toNNReal fun τ : ℝ => K (p.1, p.2 + τ • y) := by
    refine LipschitzWith.of_dist_le_mul fun a b => ?_
    rw [Real.coe_toNNReal _ hn, dist_eq_norm, Real.dist_eq]
    have h2 := hx p.1 (p.2 + a • y) (p.2 + b • y)
    rw [show p.2 + a • y - (p.2 + b • y) = (a - b) • y by rw [sub_smul]; abel, norm_smul,
      Real.norm_eq_abs] at h2
    linarith [show Kx * (|a - b| * ‖y‖) = Kx * ‖y‖ * |a - b| by ring]
  have := norm_deriv_le_of_lipschitz (𝕜 := ℝ) (x₀ := 0) hl
  rwa [hD.deriv, Real.coe_toNNReal _ hn] at this

/-- **Domination of derivatives**: if `‖f(τ) − f(s)‖ ≤ c‖g(τ) − g(s)‖ + ‖k(τ) − k(s)‖`, then
`‖f'(s)‖ ≤ c‖g'(s)‖ + ‖k'(s)‖`. -/
theorem norm_deriv_le_dom {F F₁ F₂ : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup F₁]
    [NormedSpace ℝ F₁] [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] {f : ℝ → F} {g : ℝ → F₁} {k : ℝ → F₂}
    {f' : F} {g' : F₁} {k' : F₂} {s c : ℝ} (hf : HasDerivAt f f' s) (hg : HasDerivAt g g' s)
    (hk : HasDerivAt k k' s) (hc : 0 ≤ c) (h : ∀ τ, ‖f τ - f s‖ ≤ c * ‖g τ - g s‖ + ‖k τ - k s‖) :
    ‖f'‖ ≤ c * ‖g'‖ + ‖k'‖ := by
  have t1 := (hf.tendsto_slope_zero).norm
  have t2 := (((hg.tendsto_slope_zero).norm).const_mul c).add (hk.tendsto_slope_zero).norm
  refine le_of_tendsto_of_tendsto t1 t2 (Filter.Eventually.of_forall fun t => ?_)
  simp only [norm_smul, norm_inv, Real.norm_eq_abs]
  have := h (s + t)
  have ha : 0 ≤ |t|⁻¹ := inv_nonneg.2 (abs_nonneg t)
  calc |t|⁻¹ * ‖f (s + t) - f s‖ ≤ |t|⁻¹ * (c * ‖g (s + t) - g s‖ + ‖k (s + t) - k s‖) :=
        mul_le_mul_of_nonneg_left this ha
    _ = c * (|t|⁻¹ * ‖g (s + t) - g s‖) + |t|⁻¹ * ‖k (s + t) - k s‖ := by ring

section Int

variable {G : ℝ → E → E} (hcd : ContDiff ℝ 1 fun p : ℝ × E => G p.1 p.2)
  (hmono : ∀ t x y, 0 ≤ ⟪G t x - G t y, x - y⟫) {w : ℝ → E} (hw : ∀ t, HasDerivAt w (-G t (w t)) t)

omit [CompleteSpace E] in
include hcd hmono hw in
/-- **The speed bound, integral form**: if `‖∂_tG(s, w(s))‖ ≤ m(s)` with `m` continuous, then
`‖G(t, w(t))‖ ≤ ‖G(0, w(0))‖ + ∫₀ᵗ m` for `t ≥ 0`. Only `C¹`, monotonicity and the flow equation are used. -/
theorem na_speed_int {m : ℝ → ℝ} (hm : Continuous m)
    (hDt : ∀ s, ‖fderiv ℝ (fun p : ℝ × E => G p.1 p.2) (s, w s) ((1 : ℝ), (0 : E))‖ ≤ m s) {t : ℝ}
    (ht : 0 ≤ t) : ‖G t (w t)‖ ≤ ‖G 0 (w 0)‖ + ∫ s in (0:ℝ)..t, m s := by
  set Ĝ : ℝ × E → E := fun p => G p.1 p.2
  set u : ℝ → E := fun t => G t (w t)
  set D : ℝ → ℝ × E →L[ℝ] E := fun t => fderiv ℝ Ĝ (t, w t)
  have hD : ∀ s, HasFDerivAt Ĝ (D s) (s, w s) := fun s =>
    ((hcd.differentiable (by norm_num)) (s, w s)).hasFDerivAt
  have hu : ∀ t, HasDerivAt u (D t ((1 : ℝ), -u t)) t := fun t => by
    have hc : HasDerivAt (fun t => ((t : ℝ), w t)) ((1 : ℝ), -G t (w t)) t := (hasDerivAt_id t).prodMk (hw t)
    have := (hD t).comp_hasDerivAt t hc; exact this
  have hDx : ∀ s (v : E), 0 ≤ ⟪D s ((0 : ℝ), v), v⟫ := fun s v => by
    have hc : HasDerivAt (fun τ : ℝ => (s, w s + τ • v)) ((0 : ℝ), v) 0 := by
      refine (hasDerivAt_const 0 s).prodMk ?_
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add (w s)
    have hc' : HasFDerivAt Ĝ (D s) (s, w s + (0 : ℝ) • v) := by simpa using hD s
    have hd : HasDerivAt (fun τ : ℝ => ⟪G s (w s + τ • v), v⟫) ⟪D s ((0 : ℝ), v), v⟫ 0 := by
      have h1 : HasDerivAt (fun τ : ℝ => G s (w s + τ • v)) (D s ((0 : ℝ), v)) 0 := by
        have := hc'.comp_hasDerivAt (0 : ℝ) hc; exact this
      have := h1.inner ℝ (hasDerivAt_const (0 : ℝ) v)
      simpa using this
    have hm : Monotone fun τ : ℝ => ⟪G s (w s + τ • v), v⟫ := fun a b hab => by
      have := hmono s (w s + b • v) (w s + a • v)
      rw [show w s + b • v - (w s + a • v) = (b - a) • v by rw [sub_smul]; abel, real_inner_smul_right,
        inner_sub_left] at this
      have hba : 0 ≤ b - a := sub_nonneg.2 hab
      rcases hba.eq_or_lt with h0 | h0
      · have : a = b := by linarith
        subst this; exact le_rfl
      · show ⟪G s (w s + a • v), v⟫ ≤ ⟪G s (w s + b • v), v⟫
        by_contra hn
        push_neg at hn
        nlinarith [mul_pos h0 (sub_pos.2 hn)]
    have := hm.deriv_nonneg (x := 0)
    rwa [hd.deriv] at this
  have hm0 : ∀ s, 0 ≤ m s := fun s => (norm_nonneg _).trans (hDt s)
  have hip : ∀ s, ⟪u s, D s ((1 : ℝ), -u s)⟫ ≤ m s * ‖u s‖ := fun s => by
    have e : ((1 : ℝ), -u s) = ((1 : ℝ), (0 : E)) - ((0 : ℝ), u s) := by simp
    rw [e, map_sub, inner_sub_right]
    have h1 : 0 ≤ ⟪u s, D s ((0 : ℝ), u s)⟫ := by rw [real_inner_comm]; exact hDx s (u s)
    have h2 := (real_inner_le_norm (u s) (D s ((1 : ℝ), (0 : E)))).trans
      (mul_le_mul_of_nonneg_left (hDt s) (norm_nonneg _))
    linarith [mul_comm (‖u s‖) (m s)]
  refine le_of_forall_pos_le_add fun ε hε => ?_
  set η := ε ^ 2
  have hη : 0 < η := by positivity
  set f : ℝ → ℝ := fun s => √(⟪u s, u s⟫ + η)
  have hpos : ∀ s, 0 < ⟪u s, u s⟫ + η := fun s => by
    have := real_inner_self_nonneg (x := u s); linarith
  have hf : ∀ s, HasDerivAt f ((⟪u s, D s ((1 : ℝ), -u s)⟫ + ⟪D s ((1 : ℝ), -u s), u s⟫) / (2 * f s)) s :=
    fun s => (((hu s).inner ℝ (hu s)).add_const η).sqrt (hpos s).ne'
  have hfp : ∀ s, 0 < f s := fun s => Real.sqrt_pos.2 (hpos s)
  have hnu : ∀ s, ‖u s‖ ≤ f s := fun s => by
    rw [← Real.sqrt_sq (norm_nonneg (u s))]
    exact Real.sqrt_le_sqrt (by rw [real_inner_self_eq_norm_sq]; linarith)
  have hk : ∀ s, HasDerivAt (fun s => f s - ∫ τ in (0:ℝ)..s, m τ)
      ((⟪u s, D s ((1 : ℝ), -u s)⟫ + ⟪D s ((1 : ℝ), -u s), u s⟫) / (2 * f s) - m s) s := fun s =>
    (hf s).sub (hm.integral_hasStrictDerivAt 0 s).hasDerivAt
  have hkn : ∀ s, (⟪u s, D s ((1 : ℝ), -u s)⟫ + ⟪D s ((1 : ℝ), -u s), u s⟫) / (2 * f s) - m s ≤ 0 := fun s => by
    have ec : ⟪D s ((1 : ℝ), -u s), u s⟫ = ⟪u s, D s ((1 : ℝ), -u s)⟫ := real_inner_comm _ _
    rw [ec, sub_nonpos, div_le_iff₀ (by linarith [hfp s])]
    have := hip s
    have := mul_le_mul_of_nonneg_left (hnu s) (hm0 s)
    nlinarith [hnu s, hfp s, hm0 s]
  have hanti : Antitone fun s => f s - ∫ τ in (0:ℝ)..s, m τ :=
    antitone_of_deriv_nonpos (fun s => (hk s).differentiableAt) fun s => by rw [(hk s).deriv]; exact hkn s
  have h1 := hanti ht
  simp only [intervalIntegral.integral_same, sub_zero] at h1
  have h2 : f 0 ≤ ‖u 0‖ + ε := by
    rw [show f 0 = √(⟪u 0, u 0⟫ + η) from rfl, real_inner_self_eq_norm_sq]
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    have := norm_nonneg (u 0)
    nlinarith
  have := hnu t
  show ‖u t‖ ≤ ‖u 0‖ + (∫ s in (0:ℝ)..t, m s) + ε
  linarith

end Int

variable {G : ℝ → E → E} {Lw Mt : ℝ} (hG : NAField G Lw Mt)
include hG

/-- **Existence of the non-autonomous flow.** -/
theorem na_flow_exists (w₀ : E) : ∃ w : ℝ → E, w 0 = w₀ ∧ ∀ t, HasDerivAt w (-G t (w t)) t := by
  set V : ℝ × E → ℝ × E := fun p => (1, -G p.1 p.2)
  have hV : LipschitzWith (Mt + Lw).toNNReal V := by
    refine LipschitzWith.of_dist_le_mul fun p q => ?_
    rw [Real.coe_toNNReal _ (add_nonneg hG.hMt hG.hLw), dist_eq_norm, dist_eq_norm]
    have e : V p - V q = (0, -(G p.1 p.2 - G q.1 q.2)) := by
      simp only [V, Prod.mk_sub_mk, sub_self, neg_sub_neg, neg_sub]
    rw [e, Prod.norm_def, norm_zero, norm_neg]
    have h1 := hG.lipt p.1 q.1 p.2
    have h2 := hG.lipx q.1 p.2 q.2
    have n1 : |p.1 - q.1| ≤ ‖p - q‖ := by
      have := norm_fst_le (p - q); simpa [Real.norm_eq_abs] using this
    have n2 : ‖p.2 - q.2‖ ≤ ‖p - q‖ := by
      have := norm_snd_le (p - q); simpa using this
    have t1 : ‖G p.1 p.2 - G q.1 q.2‖ ≤ ‖G p.1 p.2 - G q.1 p.2‖ + ‖G q.1 p.2 - G q.1 q.2‖ := by
      have := norm_add_le (G p.1 p.2 - G q.1 p.2) (G q.1 p.2 - G q.1 q.2)
      rwa [sub_add_sub_cancel] at this
    refine max_le (mul_nonneg (add_nonneg hG.hMt hG.hLw) (norm_nonneg _)) ?_
    nlinarith [hG.hMt, hG.hLw, mul_le_mul_of_nonneg_left n1 hG.hMt, mul_le_mul_of_nonneg_left n2 hG.hLw]
  have hVc : ContDiff ℝ 1 V := contDiff_const.prodMk hG.cd.neg
  obtain ⟨γ, h0, hγ⟩ := flow_exists hV hVc ((0 : ℝ), w₀)
  have h1 : ∀ t, HasDerivAt (fun t => (γ t).1) 1 t := fun t => (hγ t).fst
  have hfst : ∀ t, (γ t).1 = t := by
    have hd : ∀ t, HasDerivAt (fun t => (γ t).1 - t) 0 t := fun t => by
      have h := (h1 t).sub (hasDerivAt_id' t)
      rwa [sub_self] at h
    intro t
    have := is_const_of_deriv_eq_zero (f := fun t => (γ t).1 - t) (fun t => (hd t).differentiableAt)
      (fun t => (hd t).deriv) t 0
    simp only [h0, sub_zero] at this
    linarith
  refine ⟨fun t => (γ t).2, by simp [h0], fun t => ?_⟩
  have := (hasFDerivAt_snd (𝕜 := ℝ) (p := γ t)).comp_hasDerivAt t (hγ t)
  refine this.congr_deriv ?_
  simp [V, hfst t]

variable {w : ℝ → E} (hw : ∀ t, HasDerivAt w (-G t (w t)) t)
include hw

/-- `u(t) = G(t, w(t))` is differentiable. -/
theorem na_hasDerivAt_u (t : ℝ) :
    HasDerivAt (fun t => G t (w t)) (fderiv ℝ (fun p : ℝ × E => G p.1 p.2) (t, w t) ((1 : ℝ), -G t (w t))) t := by
  have hc : HasDerivAt (fun t => ((t : ℝ), w t)) ((1 : ℝ), -G t (w t)) t := (hasDerivAt_id t).prodMk (hw t)
  exact ((hG.cd.differentiable (by norm_num)) (t, w t)).hasFDerivAt.comp_hasDerivAt t hc

/-- **The speed bound**: `‖G(t, w(t))‖ ≤ ‖G(0, w(0))‖ + M_t t` for `t ≥ 0`. -/
theorem na_speed {t : ℝ} (ht : 0 ≤ t) : ‖G t (w t)‖ ≤ ‖G 0 (w 0)‖ + Mt * t := by
  set Ĝ : ℝ × E → E := fun p => G p.1 p.2
  set u : ℝ → E := fun t => G t (w t)
  set D : ℝ → ℝ × E →L[ℝ] E := fun t => fderiv ℝ Ĝ (t, w t)
  have hu : ∀ t, HasDerivAt u (D t ((1 : ℝ), -u t)) t := na_hasDerivAt_u hG hw
  have hD : ∀ s, HasFDerivAt Ĝ (D s) (s, w s) := fun s =>
    ((hG.cd.differentiable (by norm_num)) (s, w s)).hasFDerivAt
  -- the time direction
  have hDt : ∀ s, ‖D s ((1 : ℝ), (0 : E))‖ ≤ Mt := fun s => by
    have hc : HasDerivAt (fun τ : ℝ => ((τ : ℝ), w s)) ((1 : ℝ), (0 : E)) s :=
      (hasDerivAt_id s).prodMk (hasDerivAt_const s (w s))
    have hd : HasDerivAt (fun τ => G τ (w s)) (D s ((1 : ℝ), (0 : E))) s := by
      have := (hD s).comp_hasDerivAt s hc; exact this
    have hl : LipschitzWith Mt.toNNReal fun τ => G τ (w s) := by
      refine LipschitzWith.of_dist_le_mul fun a b => ?_
      rw [Real.coe_toNNReal _ hG.hMt, dist_eq_norm, Real.dist_eq]
      exact hG.lipt a b (w s)
    have := norm_deriv_le_of_lipschitz (𝕜 := ℝ) (f := fun τ => G τ (w s)) (x₀ := s) hl
    rwa [hd.deriv, Real.coe_toNNReal _ hG.hMt] at this
  -- the space direction is monotone
  have hDx : ∀ s (v : E), 0 ≤ ⟪D s ((0 : ℝ), v), v⟫ := fun s v => by
    have hc : HasDerivAt (fun τ : ℝ => (s, w s + τ • v)) ((0 : ℝ), v) 0 := by
      refine (hasDerivAt_const 0 s).prodMk ?_
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add (w s)
    have hc' : HasFDerivAt Ĝ (D s) (s, w s + (0 : ℝ) • v) := by simpa using hD s
    have hd : HasDerivAt (fun τ : ℝ => ⟪G s (w s + τ • v), v⟫) ⟪D s ((0 : ℝ), v), v⟫ 0 := by
      have h1 : HasDerivAt (fun τ : ℝ => G s (w s + τ • v)) (D s ((0 : ℝ), v)) 0 := by
        have := hc'.comp_hasDerivAt (0 : ℝ) hc; exact this
      have := h1.inner ℝ (hasDerivAt_const (0 : ℝ) v)
      simpa using this
    have hm : Monotone fun τ : ℝ => ⟪G s (w s + τ • v), v⟫ := fun a b hab => by
      have := hG.mono s (w s + b • v) (w s + a • v)
      rw [show w s + b • v - (w s + a • v) = (b - a) • v by rw [sub_smul]; abel, real_inner_smul_right,
        inner_sub_left] at this
      have hba : 0 ≤ b - a := sub_nonneg.2 hab
      rcases hba.eq_or_lt with h0 | h0
      · have : a = b := by linarith
        subst this; exact le_rfl
      · show ⟪G s (w s + a • v), v⟫ ≤ ⟪G s (w s + b • v), v⟫
        by_contra hn
        push_neg at hn
        nlinarith [mul_pos h0 (sub_pos.2 hn)]
    have := hm.deriv_nonneg (x := 0)
    rwa [hd.deriv] at this
  -- `⟪u, u'⟫ ≤ M_t ‖u‖`
  have hip : ∀ s, ⟪u s, D s ((1 : ℝ), -u s)⟫ ≤ Mt * ‖u s‖ := fun s => by
    have e : ((1 : ℝ), -u s) = ((1 : ℝ), (0 : E)) - ((0 : ℝ), u s) := by simp
    rw [e, map_sub, inner_sub_right]
    have h1 : 0 ≤ ⟪u s, D s ((0 : ℝ), u s)⟫ := by rw [real_inner_comm]; exact hDx s (u s)
    have h2 := (real_inner_le_norm (u s) (D s ((1 : ℝ), (0 : E)))).trans
      (mul_le_mul_of_nonneg_left (hDt s) (norm_nonneg _))
    linarith [mul_comm (‖u s‖) Mt]
  refine le_of_forall_pos_le_add fun ε hε => ?_
  set η := ε ^ 2
  have hη : 0 < η := by positivity
  set f : ℝ → ℝ := fun s => √(⟪u s, u s⟫ + η)
  have hpos : ∀ s, 0 < ⟪u s, u s⟫ + η := fun s => by
    have := real_inner_self_nonneg (x := u s); linarith
  have hf : ∀ s, HasDerivAt f ((⟪u s, D s ((1 : ℝ), -u s)⟫ + ⟪D s ((1 : ℝ), -u s), u s⟫) / (2 * f s)) s :=
    fun s => (((hu s).inner ℝ (hu s)).add_const η).sqrt (hpos s).ne'
  have hfp : ∀ s, 0 < f s := fun s => Real.sqrt_pos.2 (hpos s)
  have hnu : ∀ s, ‖u s‖ ≤ f s := fun s => by
    rw [← Real.sqrt_sq (norm_nonneg (u s))]
    exact Real.sqrt_le_sqrt (by rw [real_inner_self_eq_norm_sq]; linarith)
  have hk : ∀ s, HasDerivAt (fun s => f s - Mt * s)
      ((⟪u s, D s ((1 : ℝ), -u s)⟫ + ⟪D s ((1 : ℝ), -u s), u s⟫) / (2 * f s) - Mt) s := fun s =>
    (hf s).sub ((hasDerivAt_id s).const_mul Mt |>.congr_deriv (by simp))
  have hkn : ∀ s, (⟪u s, D s ((1 : ℝ), -u s)⟫ + ⟪D s ((1 : ℝ), -u s), u s⟫) / (2 * f s) - Mt ≤ 0 := fun s => by
    have ec : ⟪D s ((1 : ℝ), -u s), u s⟫ = ⟪u s, D s ((1 : ℝ), -u s)⟫ := real_inner_comm _ _
    rw [ec, sub_nonpos, div_le_iff₀ (by linarith [hfp s])]
    have := hip s
    have := mul_le_mul_of_nonneg_left (hnu s) hG.hMt
    nlinarith [hnu s, hfp s, hG.hMt]
  have hanti : Antitone fun s => f s - Mt * s :=
    antitone_of_deriv_nonpos (fun s => (hk s).differentiableAt) fun s => by rw [(hk s).deriv]; exact hkn s
  have h1 := hanti ht
  simp only [mul_zero, sub_zero] at h1
  have h2 : f 0 ≤ ‖u 0‖ + ε := by
    rw [show f 0 = √(⟪u 0, u 0⟫ + η) from rfl, real_inner_self_eq_norm_sq]
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    have := norm_nonneg (u 0)
    nlinarith
  have := hnu t
  show ‖u t‖ ≤ ‖u 0‖ + Mt * t + ε
  linarith

end FrozenCGMT.BENP
