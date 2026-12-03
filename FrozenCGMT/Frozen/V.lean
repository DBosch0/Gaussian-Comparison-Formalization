/-
**`prop:V`**, the value identity, for the frozen path of `Frozen/Model`.

`Ω_θ(x) = a Σ_c g_c ½⟪M_c x, x⟫ + b Σ_c g_c ⟪n_c, x⟫ + f(x) + b² ½⟪𝒮₀x, x⟫` (so `∇Ω_θ = gradΩ θ`),
and `V(s) = Ω_{θ_s}(x_s)`. For `s ∈ (0,1)`,
`d/ds E V(s) = E[ Σ_c ( -½⟪M_c x, H⁻¹M_c x⟫ + ½⟪n_c, H⁻¹n_c⟫ ) - ½⟪𝒮₀x, x⟫ ]`.
This is `-½E tr(H⁻¹(W - 𝒢(Q))) - E 𝖲(x)`, because `Σ_c (M_c x)(M_c x)ᵀ = W(x)` and `Σ_c n_c n_cᵀ = 𝒢(Q)`.
-/
import FrozenCGMT.Frozen.O1

open RealInnerProductSpace FrozenCGMT.Gauss MeasureTheory

set_option linter.unusedSectionVars false

namespace FrozenCGMT.Frozen.Core

open Data

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {N : ℕ} (m : Core E N) (f : E → ℝ)

/-- The objective `Ω_θ(x)`. -/
noncomputable def Ω (θ : Par N) (x : E) : ℝ :=
  (∑ c, (θ.1 * θ.2.2 c) * (⟪m.M c x, x⟫ / 2)) + (∑ c, (θ.2.1 * θ.2.2 c) * ⟪m.nv c, x⟫) + f x +
    θ.2.1 ^ 2 * (⟪m.S0 x, x⟫ / 2)

/-- `∂_θ Ω · v`. -/
noncomputable def pΩ (θ : Par N) (x : E) (v : Par N) : ℝ :=
  (∑ c, (v.1 * θ.2.2 c + θ.1 * v.2.2 c) * (⟪m.M c x, x⟫ / 2)) +
    (∑ c, (v.2.1 * θ.2.2 c + θ.2.1 * v.2.2 c) * ⟪m.nv c, x⟫) + (2 * θ.2.1 * v.2.1) * (⟪m.S0 x, x⟫ / 2)

variable {f}

/-- Derivative of `Ω` along a curve: `∂_θΩ·γ' + ⟪∇Ω, y'⟫`. -/
lemma hasDerivAt_Ω_curve (hf : ∀ z, HasFDerivAt f (innerSL ℝ (m.gf z)) z)
    {γ : ℝ → Par N} {γ' : Par N} {t₀ : ℝ} (hγ : HasDerivAt γ γ' t₀) {y : ℝ → E} {y' : E}
    (hy : HasDerivAt y y' t₀) :
    HasDerivAt (fun t => m.Ω f (γ t) (y t))
      (m.pΩ (γ t₀) (y t₀) γ' + ⟪m.gradΩ (γ t₀) (y t₀), y'⟫) t₀ := by
  obtain ⟨ha, hb, hg⟩ := comps hγ
  have hq : ∀ (T : E →L[ℝ] E), HasDerivAt (fun t => ⟪T (y t), y t⟫ / 2)
      ((⟪T (y t₀), y'⟫ + ⟪T y', y t₀⟫) / 2) t₀ := fun T =>
    (((T.hasFDerivAt).comp_hasDerivAt t₀ hy).inner ℝ hy).div_const 2
  have h1 := HasDerivAt.fun_sum (u := Finset.univ) fun c _ => (ha.mul (hg c)).mul (hq (m.M c))
  have h2 := HasDerivAt.fun_sum (u := Finset.univ) fun c _ =>
    (hb.mul (hg c)).mul ((hasDerivAt_const t₀ (m.nv c)).inner ℝ hy)
  have h3 := (hf (y t₀)).comp_hasDerivAt t₀ hy
  have h4 := (hb.pow 2).mul (hq m.S0)
  unfold Ω
  convert ((h1.add h2).add h3).add h4 using 1
  · rfl
  · have sM : ∀ c, ⟪m.M c y', y t₀⟫ = ⟪m.M c (y t₀), y'⟫ := fun c => by
      rw [m.symM, real_inner_comm]
    have sS : ⟪m.S0 y', y t₀⟫ = ⟪m.S0 (y t₀), y'⟫ := by rw [m.symS, real_inner_comm]
    simp only [pΩ, gradΩ, sM, sS, inner_add_left, sum_inner, inner_smul_left, RCLike.conj_to_real,
      innerSL_apply_apply, inner_zero_left, add_zero, Pi.mul_apply, Pi.pow_apply,
      Function.comp_apply, add_self_div_two]
    norm_num
    simp only [Finset.sum_add_distrib, add_mul, mul_add]
    ring

variable (hf : ∀ z, HasFDerivAt f (innerSL ℝ (m.gf z)) z)
include hf

/-- **Envelope theorem**: `dV/ds = ∂_sΩ_s(x_s)`. -/
lemma hasDerivAt_V {s : ℝ} (h0 : 0 < s) (h1 : s < 1) (g : Fin (N + 1) → ℝ) :
    HasDerivAt (fun s => m.Ω f (thS s g) (m.X (thS s g))) (m.pΩ (thS s g) (m.X (thS s g)) (vS s)) s := by
  have hγ := hasDerivAt_thS (N := N) h0 h1 g
  have hx := (m.differentiable_X _).hasFDerivAt.comp_hasDerivAt s hγ
  have := m.hasDerivAt_Ω_curve hf hγ hx
  simpa [m.gradΩ_X _] using this

omit hf in
lemma pΩ_vS (s : ℝ) (θ : Par N) (x : E) :
    m.pΩ θ x (vS s) = (∑ c, ((1 / (2 * Real.sqrt s)) * θ.2.2 c) * (⟪m.M c x, x⟫ / 2)) +
      (∑ c, (-(1 / (2 * Real.sqrt (1 - s))) * θ.2.2 c) * ⟪m.nv c, x⟫) +
      (2 * θ.2.1 * -(1 / (2 * Real.sqrt (1 - s)))) * (⟪m.S0 x, x⟫ / 2) := by
  simp [pΩ, vS]

omit hf

variable (α β a b : ℝ)

/-- `G_c(g) = α ½⟪M_c x, x⟫ + β⟪n_c, x⟫`, so that `∂_sΩ = Σ_c g_c G_c - ½⟪𝒮₀x, x⟫`. -/
noncomputable def Gc (c : Fin (N + 1)) (g : Fin (N + 1) → ℝ) : ℝ :=
  α * (⟪m.M c (m.X (th a b g)), m.X (th a b g)⟫ / 2) + β * ⟪m.nv c, m.X (th a b g)⟫

/-- `∂_{g_c} G_c`. -/
noncomputable def Gd (c : Fin (N + 1)) (g : Fin (N + 1) → ℝ) : ℝ :=
  α * ⟪m.M c (m.X (th a b g)), m.xd (th a b g) c⟫ + β * ⟪m.nv c, m.xd (th a b g) c⟫

lemma contDiff_Gc (c : Fin (N + 1)) : ContDiff ℝ 1 (m.Gc α β a b c) := by
  have hX := (m.contDiff_X.of_le (by norm_num)).comp ((contDiff_th (N := N) a b).of_le
    (by norm_num : (1 : WithTop ℕ∞) ≤ 3))
  unfold Gc
  exact (contDiff_const.mul ((((m.M c).contDiff.comp hX).inner ℝ hX).div_const 2)).add
    (contDiff_const.mul (contDiff_const.inner ℝ hX))

lemma pd_Gc (c : Fin (N + 1)) (g : Fin (N + 1) → ℝ) :
    pd (m.Gc α β a b c) c g = m.Gd α β a b c g := by
  refine pd_eq_of_hasDerivAt (((m.contDiff_Gc α β a b c).differentiable (by norm_num)) g) c ?_
  have hγ := hasDerivAt_line' (th a b g) (ec c)
  have hx := (m.differentiable_X _).hasFDerivAt.comp_hasDerivAt (0:ℝ) hγ
  simp only [zero_smul, add_zero] at hx
  have h1 := ((((m.M c).hasFDerivAt).comp_hasDerivAt (0:ℝ) hx).inner ℝ hx).div_const 2
  have h2 := (hasDerivAt_const (0:ℝ) (m.nv c)).inner ℝ hx
  have := (h1.const_mul α).add (h2.const_mul β)
  convert this using 1
  · funext t; simp [Gc, th_line]
  · have sM : ⟪m.M c (m.xd (th a b g) c), m.X (th a b g)⟫ =
        ⟪m.M c (m.X (th a b g)), m.xd (th a b g) c⟫ := by rw [m.symM, real_inner_comm]
    simp only [Gd, Function.comp_apply, zero_smul, add_zero, inner_zero_left, zero_add,
      ContinuousLinearMap.coe_coe]
    rw [← xd, sM]
    ring

/-- The `c`-th term of `prop:V`: `-½⟪M_c x, H⁻¹M_c x⟫ + ½⟪n_c, H⁻¹n_c⟫`. -/
noncomputable def TV (θ : Par N) (c : Fin (N + 1)) : ℝ :=
  -(⟪m.M c (m.X θ), m.Hinv θ (m.X θ) (m.M c (m.X θ))⟫ / 2) +
    ⟪m.nv c, m.Hinv θ (m.X θ) (m.nv c)⟫ / 2

/-- The right-hand side of `prop:V`. -/
noncomputable def RHSV (θ : Par N) : ℝ := (∑ c, m.TV θ c) - ⟪m.S0 (m.X θ), m.X θ⟫ / 2

lemma Gd_eq (hα : α * a = 1 / 2) (hβ : β * b = -1 / 2) (c : Fin (N + 1)) (g : Fin (N + 1) → ℝ) :
    m.Gd α β a b c g = m.TV (th a b g) c := by
  simp only [Gd, TV]
  rw [m.xd_eq]
  have h1 : (th a b g).1 = a := rfl
  have h2 : (th a b g).2.1 = b := rfl
  rw [h1, h2]
  rcases m.split c with hM | hn
  · rw [hM]
    simp only [zero_apply, map_zero, smul_zero, zero_add, inner_zero_left, inner_neg_right,
      inner_smul_right, mul_zero, neg_zero, zero_div]
    linear_combination (-⟪m.nv c, m.Hinv (th a b g) (m.X (th a b g)) (m.nv c)⟫) * hβ
  · rw [hn]
    simp only [map_zero, smul_zero, add_zero, inner_zero_left, inner_neg_right, inner_smul_right,
      mul_zero, zero_div]
    linear_combination (-⟪m.M c (m.X (th a b g)),
      m.Hinv (th a b g) (m.X (th a b g)) (m.M c (m.X (th a b g)))⟫) * hα

lemma pg_Gc (c : Fin (N + 1)) : PolyGrowth (m.Gc α β a b c) := by
  refine ((((m.pg_X a b).mul (m.pg_X a b)).const_mul (|α| * ‖m.M c‖ / 2)).add
    ((m.pg_X a b).const_mul (|β| * ‖m.nv c‖))).of_le fun g => ?_
  simp only [Gc]
  set x := m.X (th a b g)
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_div, abs_two]
  have h1 := (abs_inner_le' (m.M c x) x).trans
    (mul_le_mul_of_nonneg_right ((m.M c).le_opNorm x) (norm_nonneg _))
  have h2 := abs_inner_le' (m.nv c) x
  have := abs_nonneg α; have := abs_nonneg β
  nlinarith [mul_le_mul_of_nonneg_left h1 (abs_nonneg α), mul_le_mul_of_nonneg_left h2 (abs_nonneg β)]

lemma pg_Gd (c : Fin (N + 1)) : PolyGrowth (m.Gd α β a b c) := by
  refine ((((m.pg_X a b).mul (m.pg_xd a b c)).const_mul (|α| * ‖m.M c‖)).add
    ((m.pg_xd a b c).const_mul (|β| * ‖m.nv c‖))).of_le fun g => ?_
  simp only [Gd]
  set x := m.X (th a b g)
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  have h1 := (abs_inner_le' (m.M c x) (m.xd (th a b g) c)).trans
    (mul_le_mul_of_nonneg_right ((m.M c).le_opNorm x) (norm_nonneg _))
  have h2 := abs_inner_le' (m.nv c) (m.xd (th a b g) c)
  have := abs_nonneg α; have := abs_nonneg β
  nlinarith [mul_le_mul_of_nonneg_left h1 (abs_nonneg α), mul_le_mul_of_nonneg_left h2 (abs_nonneg β)]

lemma continuous_Gd (c : Fin (N + 1)) : Continuous (m.Gd α β a b c) := by
  have := m.continuous_X_th a b; have := m.continuous_xd a b c
  unfold Gd; fun_prop

lemma ibp_Gc (c : Fin (N + 1)) :
    ∫ g, g c * m.Gc α β a b c g ∂(gaussPi (N + 1)) = ∫ g, m.Gd α β a b c g ∂(gaussPi (N + 1)) := by
  have hpd : pd (m.Gc α β a b c) c = m.Gd α β a b c := funext (m.pd_Gc α β a b c)
  have := gaussian_ibp c (m.contDiff_Gc α β a b c) (m.pg_Gc α β a b c)
    (by rw [hpd]; exact m.pg_Gd α β a b c)
  rwa [hpd] at this

lemma sumM_eq (k : ℝ) (g : Fin (N + 1) → ℝ) (x : E) :
    ∑ c, (k * g c) * (⟪m.M c x, x⟫ / 2) = ⟪∑ c, (k * g c) • m.M c x, x⟫ / 2 := by
  rw [sum_inner, Finset.sum_div]; simp [inner_smul_left, mul_div_assoc]

lemma sumn_eq (k : ℝ) (g : Fin (N + 1) → ℝ) (x : E) :
    ∑ c, (k * g c) * ⟪m.nv c, x⟫ = ⟪∑ c, (k * g c) • m.nv c, x⟫ := by
  rw [sum_inner]; simp [inner_smul_left]

lemma abs_sumM_le (k : ℝ) (g : Fin (N + 1) → ℝ) (x : E) :
    |∑ c, (k * g c) * (⟪m.M c x, x⟫ / 2)| ≤ |k| * ‖g‖ * (m.KM * ‖x‖) * ‖x‖ / 2 := by
  rw [sumM_eq, abs_div, abs_two]
  refine div_le_div_of_nonneg_right ((abs_real_inner_le_norm _ _).trans ?_) (by norm_num)
  refine mul_le_mul_of_nonneg_right ((norm_sum_smul_le k g (fun c => m.M c x)).trans ?_) (norm_nonneg _)
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [KM, Finset.sum_mul]; exact Finset.sum_le_sum fun c _ => (m.M c).le_opNorm x

lemma abs_sumn_le (k : ℝ) (g : Fin (N + 1) → ℝ) (x : E) :
    |∑ c, (k * g c) * ⟪m.nv c, x⟫| ≤ |k| * ‖g‖ * m.Kn * ‖x‖ := by
  rw [sumn_eq]
  exact (abs_real_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_right (norm_sum_smul_le k g m.nv) (norm_nonneg _))

/-- `∂_sΩ = Σ_c g_c G_c - ½⟪𝒮₀x, x⟫`. -/
lemma pΩ_vS_eq {s : ℝ} (h1 : s < 1) (g : Fin (N + 1) → ℝ) :
    m.pΩ (thS s g) (m.X (thS s g)) (vS s) = (∑ c, g c * m.Gc (1 / (2 * Real.sqrt s))
      (-(1 / (2 * Real.sqrt (1 - s)))) (Real.sqrt s) (Real.sqrt (1 - s)) c g) -
      ⟪m.S0 (m.X (thS s g)), m.X (thS s g)⟫ / 2 := by
  have hb : Real.sqrt (1 - s) ≠ 0 := (Real.sqrt_pos.2 (by linarith)).ne'
  rw [pΩ_vS]
  have e2 : (thS s g).2.1 = Real.sqrt (1 - s) := rfl
  have e3 : (thS s g).2.2 = g := rfl
  rw [e2, e3]
  have e4 : 2 * Real.sqrt (1 - s) * -(1 / (2 * Real.sqrt (1 - s))) = -1 := by field_simp
  rw [e4]
  simp only [Gc]
  rw [show thS s g = th (Real.sqrt s) (Real.sqrt (1 - s)) g from rfl]
  simp only [Finset.mul_sum, mul_add, Finset.sum_add_distrib]
  have : ∀ c, g c * (1 / (2 * Real.sqrt s) *
      (⟪m.M c (m.X (th (Real.sqrt s) (Real.sqrt (1 - s)) g)), m.X (th (Real.sqrt s)
        (Real.sqrt (1 - s)) g)⟫ / 2)) = 1 / (2 * Real.sqrt s) * g c * (⟪m.M c (m.X (th (Real.sqrt s)
          (Real.sqrt (1 - s)) g)), m.X (th (Real.sqrt s) (Real.sqrt (1 - s)) g)⟫ / 2) :=
    fun c => by ring
  have h' : ∀ c, g c * (-(1 / (2 * Real.sqrt (1 - s))) * ⟪m.nv c, m.X (th (Real.sqrt s)
      (Real.sqrt (1 - s)) g)⟫) = -(1 / (2 * Real.sqrt (1 - s))) * g c * ⟪m.nv c,
        m.X (th (Real.sqrt s) (Real.sqrt (1 - s)) g)⟫ := fun c => by ring
  simp only [this, h']
  ring

include hf in
/-- **`prop:V`** (value identity). For `s₀ ∈ (0,1)`,
`d/ds E V(s) = E[ Σ_c (-½⟪M_c x, H⁻¹M_c x⟫ + ½⟪n_c, H⁻¹n_c⟫) - ½⟪𝒮₀ x, x⟫ ]` at `s₀`. -/
theorem prop_V (pf : PolyGrowth f) {s₀ : ℝ} (h0 : 0 < s₀) (h1 : s₀ < 1) :
    HasDerivAt (fun s => ∫ g, m.Ω f (thS s g) (m.X (thS s g)) ∂(gaussPi (N + 1)))
      (∫ g, m.RHSV (thS s₀ g) ∂(gaussPi (N + 1))) s₀ := by
  set γ := gaussPi (N + 1)
  have hfc : Continuous f := continuous_iff_continuousAt.2 fun z => (hf z).continuousAt
  set S := Set.Ioo (s₀ / 2) ((1 + s₀) / 2)
  have hS : S ∈ nhds s₀ := Ioo_mem_nhds (by linarith) (by linarith)
  have hSpos : ∀ s ∈ S, 0 < s ∧ s < 1 := fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩
  set A0 := 1 / (2 * Real.sqrt (s₀ / 2))
  set B0 := 1 / (2 * Real.sqrt ((1 - s₀) / 2))
  have hA : ∀ s ∈ S, |1 / (2 * Real.sqrt s)| ≤ A0 := fun s hs => by
    have hp : 0 < Real.sqrt (s₀ / 2) := Real.sqrt_pos.2 (by linarith)
    rw [abs_of_nonneg (by positivity)]
    exact one_div_le_one_div_of_le (by positivity) (by gcongr; exact hs.1.le)
  have hB : ∀ s ∈ S, |-(1 / (2 * Real.sqrt (1 - s)))| ≤ B0 := fun s hs => by
    have hp : 0 < Real.sqrt ((1 - s₀) / 2) := Real.sqrt_pos.2 (by linarith)
    rw [abs_neg, abs_of_nonneg (by positivity)]
    exact one_div_le_one_div_of_le (by positivity) (by gcongr; linarith [hs.2])
  set R : (Fin (N + 1) → ℝ) → ℝ := m.Rb
  have hRn : ∀ g, 0 ≤ R g := m.Rb_nonneg
  have hR : ∀ s ∈ S, ∀ g, ‖m.X (thS s g)‖ ≤ R g := fun s hs g =>
    m.norm_X_le_Rb (norm_thS_le ⟨(hSpos s hs).1.le, (hSpos s hs).2.le⟩ g)
  set bd : (Fin (N + 1) → ℝ) → ℝ := fun g =>
    A0 * ‖g‖ * (m.KM * R g) * R g / 2 + B0 * ‖g‖ * m.Kn * R g + ‖m.S0‖ * R g * R g / 2
  have hbd : ∀ s ∈ S, ∀ g, ‖m.pΩ (thS s g) (m.X (thS s g)) (vS s)‖ ≤ bd g := by
    intro s hs g
    set x := m.X (thS s g)
    have hxR := hR s hs g
    have hx0 := norm_nonneg x
    rw [Real.norm_eq_abs, pΩ_vS]
    have e2 : (thS s g).2.1 = Real.sqrt (1 - s) := rfl
    have e3 : (thS s g).2.2 = g := rfl
    rw [e2, e3]
    have e4 : |2 * Real.sqrt (1 - s) * -(1 / (2 * Real.sqrt (1 - s)))| ≤ 1 := by
      have hp : 0 < Real.sqrt (1 - s) := Real.sqrt_pos.2 (by linarith [(hSpos s hs).2])
      rw [show 2 * Real.sqrt (1 - s) * -(1 / (2 * Real.sqrt (1 - s))) = -1 by field_simp]
      simp
    have t1 := m.abs_sumM_le (1 / (2 * Real.sqrt s)) g x
    have t2 := m.abs_sumn_le (-(1 / (2 * Real.sqrt (1 - s)))) g x
    have t3 : |2 * Real.sqrt (1 - s) * -(1 / (2 * Real.sqrt (1 - s))) * (⟪m.S0 x, x⟫ / 2)| ≤
        ‖m.S0‖ * ‖x‖ * ‖x‖ / 2 := by
      rw [abs_mul, abs_div, abs_two]
      have := (abs_real_inner_le_norm (m.S0 x) x).trans
        (mul_le_mul_of_nonneg_right (m.S0.le_opNorm x) hx0)
      calc _ ≤ 1 * (‖m.S0‖ * ‖x‖ * ‖x‖ / 2) := by gcongr
        _ = _ := one_mul _
    have := m.KM_nonneg; have := m.Kn_nonneg; have := norm_nonneg m.S0; have := norm_nonneg g
    have u1 : |1 / (2 * Real.sqrt s)| * ‖g‖ * (m.KM * ‖x‖) * ‖x‖ / 2 ≤
        A0 * ‖g‖ * (m.KM * R g) * R g / 2 := by
      have := hA s hs; have := hRn g
      gcongr
    have u2 : |-(1 / (2 * Real.sqrt (1 - s)))| * ‖g‖ * m.Kn * ‖x‖ ≤ B0 * ‖g‖ * m.Kn * R g := by
      have := hB s hs; gcongr
    have u3 : ‖m.S0‖ * ‖x‖ * ‖x‖ / 2 ≤ ‖m.S0‖ * R g * R g / 2 := by
      have := hRn g; gcongr
    have := abs_add_le (∑ c, (1 / (2 * Real.sqrt s) * g c) * (⟪m.M c x, x⟫ / 2))
      (∑ c, (-(1 / (2 * Real.sqrt (1 - s))) * g c) * ⟪m.nv c, x⟫)
    have := abs_add_le ((∑ c, (1 / (2 * Real.sqrt s) * g c) * (⟪m.M c x, x⟫ / 2)) +
      (∑ c, (-(1 / (2 * Real.sqrt (1 - s))) * g c) * ⟪m.nv c, x⟫))
      (2 * Real.sqrt (1 - s) * -(1 / (2 * Real.sqrt (1 - s))) * (⟪m.S0 x, x⟫ / 2))
    simp only [bd]
    linarith
  have pgR : PolyGrowth R := m.pgRb
  have ibd : Integrable bd γ := by
    have cR : Continuous R := m.continuous_Rb
    have cbd : Continuous bd := by simp only [bd]; fun_prop
    refine PolyGrowth.integrable ?_ cbd.aestronglyMeasurable
    exact ((((((polyGrowth_norm.const_mul A0).mul (pgR.const_mul m.KM)).mul pgR).const_mul (1/2)).of_le
      fun g => by rw [abs_of_nonneg (by have := m.KM_nonneg; have := hRn g; positivity)]; linarith).add
      (((polyGrowth_norm.const_mul B0).mul (polyGrowth_const m.Kn)).mul pgR)).add
      (((pgR.const_mul ‖m.S0‖).mul pgR).const_mul (1/2) |>.of_le fun g => by
        rw [abs_of_nonneg (by have := hRn g; positivity)]; linarith)
  have hcX : ∀ s, Continuous (fun g => m.X (thS s g)) := fun s =>
    m.continuous_X_th (Real.sqrt s) (Real.sqrt (1 - s))
  have hcΩ : ∀ s, Continuous (fun g => m.Ω f (thS s g) (m.X (thS s g))) := fun s => by
    have := hcX s
    simp only [Ω, thS, th]; fun_prop
  -- integrability of `V(s₀)`
  have iV : Integrable (fun g => m.Ω f (thS s₀ g) (m.X (thS s₀ g))) γ := by
    refine PolyGrowth.integrable ?_ (hcΩ s₀).aestronglyMeasurable
    set a := Real.sqrt s₀; set b := Real.sqrt (1 - s₀)
    have px := m.pg_X a b
    refine ((((((polyGrowth_norm.const_mul |a|).mul (px.const_mul m.KM)).mul px).const_mul (1/2)).add
      (((polyGrowth_norm.const_mul |b|).mul (polyGrowth_const m.Kn)).mul px)).add
      (m.pg_comp_X a b pf).abs).add (((px.const_mul ‖m.S0‖).mul px).const_mul (b ^ 2 / 2))
      |>.of_le fun g => ?_
    set x := m.X (th a b g)
    change |m.Ω f (th a b g) x| ≤ _
    simp only [Ω]
    have e1 : (th a b g).1 = a := rfl; have e2 : (th a b g).2.1 = b := rfl
    have e3 : (th a b g).2.2 = g := rfl
    rw [e1, e2, e3]
    have t1 := m.abs_sumM_le a g x
    have t2 := m.abs_sumn_le b g x
    have t3 : |b ^ 2 * (⟪m.S0 x, x⟫ / 2)| ≤ b ^ 2 / 2 * (‖m.S0‖ * ‖x‖ * ‖x‖) := by
      rw [abs_mul, abs_div, abs_two, abs_of_nonneg (sq_nonneg b)]
      have := (abs_real_inner_le_norm (m.S0 x) x).trans
        (mul_le_mul_of_nonneg_right (m.S0.le_opNorm x) (norm_nonneg _))
      nlinarith [sq_nonneg b]
    have := abs_add_le (∑ c, (a * g c) * (⟪m.M c x, x⟫ / 2)) (∑ c, (b * g c) * ⟪m.nv c, x⟫)
    have := abs_add_le ((∑ c, (a * g c) * (⟪m.M c x, x⟫ / 2)) + ∑ c, (b * g c) * ⟪m.nv c, x⟫) (f x)
    have := abs_add_le ((∑ c, (a * g c) * (⟪m.M c x, x⟫ / 2)) + (∑ c, (b * g c) * ⟪m.nv c, x⟫) + f x)
      (b ^ 2 * (⟪m.S0 x, x⟫ / 2))
    linarith
  have hdiff := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := γ) (bound := bd)
    (F := fun s g => m.Ω f (thS s g) (m.X (thS s g)))
    (F' := fun s g => m.pΩ (thS s g) (m.X (thS s g)) (vS s)) hS
    (Filter.Eventually.of_forall fun s => (hcΩ s).aestronglyMeasurable) iV
    (by
      have : Continuous (fun g => m.pΩ (thS s₀ g) (m.X (thS s₀ g)) (vS s₀)) := by
        have := hcX s₀
        simp only [pΩ, thS, th]; fun_prop
      exact this.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun g s hs => hbd s hs g) ibd
    (Filter.Eventually.of_forall fun g s hs => m.hasDerivAt_V hf (hSpos s hs).1 (hSpos s hs).2 g)
  refine hdiff.2.congr_deriv ?_
  set α := 1 / (2 * Real.sqrt s₀)
  set β := -(1 / (2 * Real.sqrt (1 - s₀)))
  set a := Real.sqrt s₀
  set b := Real.sqrt (1 - s₀)
  have ha : 0 < a := Real.sqrt_pos.2 h0
  have hb : 0 < b := Real.sqrt_pos.2 (by linarith)
  have hα : α * a = 1 / 2 := by simp only [α, a]; field_simp
  have hβ : β * b = -1 / 2 := by simp only [β, b]; field_simp
  have iGc : ∀ c, Integrable (fun g => g c * m.Gc α β a b c g) γ := fun c =>
    ((m.pg_Gc α β a b c).mul_coord c).integrable
      ((continuous_apply c).mul ((m.contDiff_Gc α β a b c).continuous)).aestronglyMeasurable
  have iGd : ∀ c, Integrable (m.Gd α β a b c) γ := fun c =>
    (m.pg_Gd α β a b c).integrable (m.continuous_Gd α β a b c).aestronglyMeasurable
  have iS : Integrable (fun g => ⟪m.S0 (m.X (th a b g)), m.X (th a b g)⟫ / 2) γ := by
    refine PolyGrowth.integrable ?_ (((m.S0.continuous.comp (m.continuous_X_th a b)).inner
      (m.continuous_X_th a b)).div_const 2).aestronglyMeasurable
    refine (((m.pg_X a b).mul (m.pg_X a b)).const_mul (‖m.S0‖ / 2)).of_le fun g => ?_
    rw [abs_div, abs_two]
    have := (abs_real_inner_le_norm (m.S0 (m.X (th a b g))) (m.X (th a b g))).trans
      (mul_le_mul_of_nonneg_right (m.S0.le_opNorm (m.X (th a b g))) (norm_nonneg _))
    linarith
  have hDs : ∀ g, m.pΩ (thS s₀ g) (m.X (thS s₀ g)) (vS s₀) =
      (∑ c, g c * m.Gc α β a b c g) - ⟪m.S0 (m.X (th a b g)), m.X (th a b g)⟫ / 2 :=
    fun g => m.pΩ_vS_eq h1 g
  have hR' : ∀ g, m.RHSV (thS s₀ g) = (∑ c, m.Gd α β a b c g) -
      ⟪m.S0 (m.X (th a b g)), m.X (th a b g)⟫ / 2 := fun g => by
    simp only [RHSV]; rw [show thS s₀ g = th a b g from rfl]
    simp only [m.Gd_eq α β a b hα hβ]
  calc ∫ g, m.pΩ (thS s₀ g) (m.X (thS s₀ g)) (vS s₀) ∂γ
      = ∫ g, ((∑ c, g c * m.Gc α β a b c g) - ⟪m.S0 (m.X (th a b g)), m.X (th a b g)⟫ / 2) ∂γ :=
        integral_congr_ae (Filter.Eventually.of_forall hDs)
    _ = ∫ g, ((∑ c, m.Gd α β a b c g) - ⟪m.S0 (m.X (th a b g)), m.X (th a b g)⟫ / 2) ∂γ := by
        have j1 : Integrable (fun g => ∑ c, g c * m.Gc α β a b c g) γ :=
          integrable_finsetSum _ fun c _ => iGc c
        have j2 : Integrable (fun g => ∑ c, m.Gd α β a b c g) γ :=
          integrable_finsetSum _ fun c _ => iGd c
        rw [integral_sub j1 iS, integral_sub j2 iS, integral_finsetSum _ fun c _ => iGc c,
          integral_finsetSum _ fun c _ => iGd c]
        congr 1
        exact Finset.sum_congr rfl fun c _ => m.ibp_Gc α β a b c
    _ = ∫ g, m.RHSV (thS s₀ g) ∂γ := (integral_congr_ae (Filter.Eventually.of_forall hR')).symm

end FrozenCGMT.Frozen.Core
