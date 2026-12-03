/-
**`lem:var` for the value**, `Var V(s) ≤ C n`, and the fluctuation part of `thm:main`'s second display.

By the envelope theorem `∂_{g_c} V = a ½⟪M_c x, x⟫ + b ⟪n_c, x⟫ = G_c` (`pd_FV`), so Gaussian Poincaré gives
`Var V ≤ Σ_c E G_c²` (`var_V`). In coordinates `Σ_c G_c² ≤ ‖x‖⁴/(2p) + G₀‖x‖² ≤ (α/2 + G₀) n Z⁴`, hence
`Var V(s) ≤ (α/2 + G₀) M₄ n` (`var_V_le`). With the value bound and Chebyshev,
`P(|V(1) − V(0) − n c⋆| ≥ C + 2t√n) ≤ 2(α/2 + G₀)M₄/t²` (`frozen_value_fluct`).
-/
import FrozenCGMT.Frozen.Value

open RealInnerProductSpace FrozenCGMT.Gauss MeasureTheory

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace FrozenCGMT.Frozen.Model

open FrozenCGMT.Frozen.Core FrozenCGMT.Frozen.Data

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {N : ℕ} (m : Model E N) {f : E → ℝ}

lemma contDiff_f (hf : ∀ z, HasFDerivAt f (innerSL ℝ (m.gf z)) z) : ContDiff ℝ 2 f := by
  have hd : fderiv ℝ f = fun z => innerSL ℝ (m.gf z) := funext fun z => (hf z).fderiv
  show ContDiff ℝ (1 + 1) f
  rw [contDiff_succ_iff_fderiv]
  refine ⟨fun z => (hf z).differentiableAt, by simp, ?_⟩
  rw [hd]
  exact (innerSL ℝ (E := E)).contDiff.comp (m.hgf.of_le (by norm_num))

variable (f) (a b : ℝ)

/-- `V` as a function of the Gaussian vector. -/
noncomputable def FV (g : Fin (N + 1) → ℝ) : ℝ := m.Ω f (th a b g) (m.X (th a b g))

variable {f}

lemma contDiff_FV (hf : ∀ z, HasFDerivAt f (innerSL ℝ (m.gf z)) z) : ContDiff ℝ 2 (m.FV f a b) := by
  have hX : ContDiff ℝ 2 (fun g : Fin (N + 1) → ℝ => m.X (th a b g)) :=
    (m.contDiff_X_th a b).of_le (by norm_num)
  have hF := (m.contDiff_f hf).comp hX
  have hS := ((m.S0.contDiff.comp hX).inner ℝ hX).div_const 2
  have h1 : ContDiff ℝ 2 (fun g : Fin (N + 1) → ℝ =>
      ∑ c, (a * g c) * (⟪m.M c (m.X (th a b g)), m.X (th a b g)⟫ / 2)) :=
    ContDiff.sum fun c _ => (contDiff_const.mul (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (N + 1) => ℝ) c).contDiff).mul
      ((((m.M c).contDiff.comp hX).inner ℝ hX).div_const 2)
  have h2 : ContDiff ℝ 2 (fun g : Fin (N + 1) → ℝ =>
      ∑ c, (b * g c) * ⟪m.nv c, m.X (th a b g)⟫) :=
    ContDiff.sum fun c _ => (contDiff_const.mul (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (N + 1) => ℝ) c).contDiff).mul
      (contDiff_const.inner ℝ hX)
  exact ((h1.add h2).add hF).add (contDiff_const.mul hS)

lemma pd_FV (hf : ∀ z, HasFDerivAt f (innerSL ℝ (m.gf z)) z) (c : Fin (N + 1)) :
    pd (m.FV f a b) c = m.Gc a b a b c := by
  funext g
  refine pd_eq_of_hasDerivAt (((m.contDiff_FV a b hf).differentiable (by norm_num)) g) c ?_
  have hγ := hasDerivAt_line' (th a b g) (ec c)
  have hx := (m.differentiable_X _).hasFDerivAt.comp_hasDerivAt (0:ℝ) hγ
  have h := m.hasDerivAt_Ω_curve hf hγ hx
  simp only [Function.comp_apply, zero_smul, add_zero] at h
  rw [(m.X_spec _).1, inner_zero_left, add_zero] at h
  convert h using 1
  · funext t; simp [FV, th_line, Function.comp_def]
  · simp [pΩ, ec, Gc, th, Pi.single_apply, Finset.sum_ite_eq', Finset.sum_ite_eq]

/-- `∂_{g_d} G_c`. -/
lemma pd_Gc_dir (α β : ℝ) (c d : Fin (N + 1)) (g : Fin (N + 1) → ℝ) :
    pd (m.Gc α β a b c) d g = α * ⟪m.M c (m.X (th a b g)), m.xd (th a b g) d⟫ +
      β * ⟪m.nv c, m.xd (th a b g) d⟫ := by
  refine pd_eq_of_hasDerivAt (((m.contDiff_Gc α β a b c).differentiable (by norm_num)) g) d ?_
  have hγ := hasDerivAt_line' (th a b g) (ec d)
  have hx := (m.differentiable_X _).hasFDerivAt.comp_hasDerivAt (0:ℝ) hγ
  simp only [zero_smul, add_zero] at hx
  have h1 := ((((m.M c).hasFDerivAt).comp_hasDerivAt (0:ℝ) hx).inner ℝ hx).div_const 2
  have h2 := (hasDerivAt_const (0:ℝ) (m.nv c)).inner ℝ hx
  have := (h1.const_mul α).add (h2.const_mul β)
  convert this using 1
  · funext t; simp [Gc, th_line]
  · have sM : ⟪m.M c (m.xd (th a b g) d), m.X (th a b g)⟫ =
        ⟪m.M c (m.X (th a b g)), m.xd (th a b g) d⟫ := by rw [m.symM, real_inner_comm]
    simp only [Function.comp_apply, zero_smul, add_zero, inner_zero_left, zero_add,
      ContinuousLinearMap.coe_coe]
    rw [← xd, sM]
    ring

lemma pg_Gc_dir (α β : ℝ) (c d : Fin (N + 1)) : PolyGrowth (pd (m.Gc α β a b c) d) := by
  have e : pd (m.Gc α β a b c) d = fun g => α * ⟪m.M c (m.X (th a b g)), m.xd (th a b g) d⟫ +
      β * ⟪m.nv c, m.xd (th a b g) d⟫ := funext (m.pd_Gc_dir a b α β c d)
  rw [e]
  refine ((((m.pg_X a b).mul (m.pg_xd a b d)).const_mul (|α| * ‖m.M c‖)).add
    ((m.pg_xd a b d).const_mul (|β| * ‖m.nv c‖))).of_le fun g => ?_
  set x := m.X (th a b g)
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  have h1 := (abs_inner_le' (m.M c x) (m.xd (th a b g) d)).trans
    (mul_le_mul_of_nonneg_right ((m.M c).le_opNorm x) (norm_nonneg _))
  have h2 := abs_inner_le' (m.nv c) (m.xd (th a b g) d)
  have := abs_nonneg α; have := abs_nonneg β
  nlinarith [mul_le_mul_of_nonneg_left h1 (abs_nonneg α), mul_le_mul_of_nonneg_left h2 (abs_nonneg β)]

lemma pg_FV (pf : PolyGrowth f) : PolyGrowth (m.FV f a b) := by
  have hq : ∀ T : E →L[ℝ] E, PolyGrowth (fun z : E => ⟪T z, z⟫ / 2) := fun T => by
    refine ((polyGrowth_norm.pow 2).const_mul (‖T‖ / 2)).of_le fun z => ?_
    rw [abs_div, abs_two]
    have := (abs_real_inner_le_norm (T z) z).trans
      (mul_le_mul_of_nonneg_right (T.le_opNorm z) (norm_nonneg z))
    have h0 := norm_nonneg T
    calc |⟪T z, z⟫| / 2 ≤ ‖T‖ * ‖z‖ * ‖z‖ / 2 := by gcongr
      _ = _ := by ring
  have hl : ∀ v : E, PolyGrowth (fun z : E => ⟪v, z⟫) := fun v =>
    (polyGrowth_norm.const_mul ‖v‖).of_le fun z => abs_real_inner_le_norm v z
  have hg : ∀ c : Fin (N + 1), PolyGrowth (fun g : Fin (N + 1) → ℝ => g c) := fun c =>
    polyGrowth_of_abs_le_norm fun g => by
      rw [← Real.norm_eq_abs]; exact norm_le_pi_norm g c
  have h1 := PolyGrowth.sum Finset.univ fun c =>
    ((hg c).const_mul a).mul (m.pg_comp_X a b (hq (m.M c)))
  have h2 := PolyGrowth.sum Finset.univ fun c =>
    ((hg c).const_mul b).mul (m.pg_comp_X a b (hl (m.nv c)))
  have h3 := m.pg_comp_X a b pf
  have h4 := (m.pg_comp_X a b (hq m.S0)).const_mul (b ^ 2)
  refine (((h1.add h2).add h3).add h4).of_norm_le fun g => le_of_eq (congrArg _ ?_)
  simp only [FV, Ω, th]

/-- **`lem:var` for the value** (abstract form): `Var V ≤ Σ_c E G_c²`. -/
theorem var_V (hf : ∀ z, HasFDerivAt f (innerSL ℝ (m.gf z)) z) (pf : PolyGrowth f) :
    ∫ g, m.FV f a b g ^ 2 ∂(gaussPi (N + 1)) - (∫ g, m.FV f a b g ∂(gaussPi (N + 1))) ^ 2 ≤
      ∑ c, ∫ g, m.Gc a b a b c g ^ 2 ∂(gaussPi (N + 1)) := by
  have h := gaussian_poincare (m.contDiff_FV a b hf) (m.pg_FV a b pf)
    (fun c => by rw [m.pd_FV a b hf c]; exact m.pg_Gc a b a b c)
    (fun c d => by rw [m.pd_FV a b hf c]; exact m.pg_Gc_dir a b a b c d)
  simpa [m.pd_FV a b hf] using h

end FrozenCGMT.Frozen.Model

namespace FrozenCGMT.Bridge

open Matrix Finset WithLp ProbabilityTheory
open FrozenCGMT.Est (Emat bd Wmat Rmat χL χR ΓL ΓR vn OpLe fro Consts)

set_option maxSynthPendingDepth 3

variable {ι κ K : Type*} [Fintype ι] [Fintype κ] [Fintype K]
  [DecidableEq ι] [DecidableEq κ] [DecidableEq K]

local notation "Ix" => (ι ⊕ κ) × K
local notation "Sp" => EuclideanSpace ℝ ((ι ⊕ κ) × K)
local notation "nR" => (Fintype.card ι : ℝ)
local notation "pR" => (Fintype.card κ : ℝ)
local notation "kR" => (Fintype.card K : ℝ)
local notation "𝔾[" m' "]" => Gm (ι := ι) (κ := κ) (K := K) m'

variable {N : ℕ} {Λ : Type*} [Fintype Λ]

local notation "γ" => gaussPi (N + 1)
local notation "θs" => Frozen.Core.thS

/-- `Σ_c (a ½⟪M_c x, x⟫ + b⟪n_c, x⟫)² ≤ ‖x‖⁴/(2p) + G₀‖x‖²`. -/
lemma gradV_sum {m : Frozen.Model Sp N} (C : Coords m Λ) (Q : Consts ι κ) {a b : ℝ}
    (ha : |a| ≤ 1) (hb : |b| ≤ 1) (x : Sp) :
    ∑ c, (a * (⟪m.M c x, x⟫ / 2) + b * ⟪m.nv c, x⟫) ^ 2 ≤
      pR⁻¹ / 2 * ‖x‖ ^ 4 + G0 C * ‖x‖ ^ 2 := by
  have s1 : a ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg a]
  have s2 : b ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg b]
  have hp := pR_pos Q
  have hpi : 0 ≤ pR⁻¹ := by positivity
  rw [sum_coords C]
  have hX : ∑ i, ∑ j, (a * (⟪m.M (C.e.symm (Sum.inl (i, j))) x, x⟫ / 2) +
      b * ⟪m.nv (C.e.symm (Sum.inl (i, j))), x⟫) ^ 2 ≤ pR⁻¹ / 2 * ‖x‖ ^ 4 := by
    have e : ∀ i j, (a * (⟪m.M (C.e.symm (Sum.inl (i, j))) x, x⟫ / 2) +
        b * ⟪m.nv (C.e.symm (Sum.inl (i, j))), x⟫) ^ 2 =
        a ^ 2 * pR⁻¹ / 4 * (ofLp x ⬝ᵥ (Emat (K := K) i j *ᵥ ofLp x)) ^ 2 := fun i j => by
      rw [C.hnX, inner_zero_left, mul_zero, add_zero, real_inner_comm, inner_MX C, ← sq_inv_sqrt Q]
      ring
    simp_rw [e]
    calc ∑ i, ∑ j, a ^ 2 * pR⁻¹ / 4 * (ofLp x ⬝ᵥ (Emat (K := K) i j *ᵥ ofLp x)) ^ 2 ≤
          ∑ i, ∑ j, pR⁻¹ / 4 * (ofLp x ⬝ᵥ (Emat (K := K) i j *ᵥ ofLp x)) ^ 2 :=
          sum_le_sum fun i _ => sum_le_sum fun j _ => by
            have := mul_nonneg hpi (sq_nonneg (ofLp x ⬝ᵥ (Emat (K := K) i j *ᵥ ofLp x)))
            nlinarith
      _ = pR⁻¹ / 4 * ∑ i, ∑ j, (ofLp x ⬝ᵥ (Emat (K := K) i j *ᵥ ofLp x)) ^ 2 := by
          simp only [Finset.mul_sum]
      _ ≤ pR⁻¹ / 4 * (2 * vn (ofLp x) ^ 2 * vn (ofLp x) ^ 2) :=
          mul_le_mul_of_nonneg_left (sum_dot_Emat_sq _ _) (by positivity)
      _ = _ := by rw [vn_ofLp]; ring
  have hψ : ∑ l, (a * (⟪m.M (C.e.symm (Sum.inr l)) x, x⟫ / 2) +
      b * ⟪m.nv (C.e.symm (Sum.inr l)), x⟫) ^ 2 ≤ G0 C * ‖x‖ ^ 2 := by
    refine le_trans ?_ (sum_w_le C x)
    refine sum_le_sum fun l _ => ?_
    simp only [C.hMψ, ContinuousLinearMap.zero_apply, inner_zero_left, inner_zero_right, zero_div,
      mul_zero, zero_add, mul_pow, real_inner_comm x]
    nlinarith [sq_nonneg ⟪x, m.nv (C.e.symm (Sum.inr l))⟫]
  linarith

/-- The constant of `Var V ≤ K_V n`. -/
noncomputable def KV {m : Frozen.Model Sp N} (C : Coords m Λ) (Q : Consts ι κ) (M : ℝ) : ℝ :=
  (Q.α / 2 + G0 C) * M

/-- **`lem:var` for the value**: `Var V(s) ≤ (α/2 + G₀) M₄ n` on `[0,1]`. -/
theorem var_V_le {m : Frozen.Model Sp N} {C : Coords m Λ} {Q : Consts ι κ} (H : MHyps C Q)
    {c₀ : ℝ} (hc₀ : 0 ≤ c₀) (hf0 : ‖m.gf 0‖ ≤ c₀ * Real.sqrt nR)
    {f : Sp → ℝ} (hf : ∀ z, HasFDerivAt f (innerSL ℝ (m.gf z)) z) (pf : PolyGrowth f)
    {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) :
    ∫ g, m.Ω f (θs s g) (m.X (θs s g)) ^ 2 ∂γ - (∫ g, m.Ω f (θs s g) (m.X (θs s g)) ∂γ) ^ 2 ≤
      KV C Q (Frozen.Model.M4 m.μ c₀ (trace C.QR + trace C.QL)) * nR := by
  have hn := nR_pos Q
  have hα := Q.hα
  have hG := G0_nonneg C
  obtain ⟨h1, h2⟩ := sqrt_s_le hs
  set a := Real.sqrt s
  set b := Real.sqrt (1 - s)
  have hT : Tv m.nv ≤ (trace C.QR + trace C.QL) * nR := by rw [Tv_eq C (Q := Q), mul_comm]
  have hM := m.apriori4 hn hc₀ hf0 hT hs
  have hZ := int_Z4 m s nR
  have hint : ∀ c, Integrable (fun g => m.Gc a b a b c g ^ 2) γ := fun c =>
    ((m.pg_Gc a b a b c).pow 2).integrable ((m.contDiff_Gc a b a b c).continuous.pow 2).aestronglyMeasurable
  have hpt : ∀ g, ∑ c, m.Gc a b a b c g ^ 2 ≤
      (Q.α / 2 + G0 C) * nR * (1 + ‖m.X (θs s g)‖ / Real.sqrt nR) ^ 4 := fun g => by
    have h := gradV_sum C Q h1 h2 (m.X (Frozen.Core.th a b g))
    obtain ⟨-, e2, hZ1⟩ := Z_facts Q ‖m.X (θs s g)‖ (norm_nonneg _)
    set Z := 1 + ‖m.X (θs s g)‖ / Real.sqrt nR
    set r := ‖m.X (θs s g)‖
    have hZ24 : Z ^ 2 ≤ Z ^ 4 := pow_le_pow_right₀ hZ1 (by norm_num)
    have hr4 : r ^ 4 ≤ nR ^ 2 * Z ^ 4 := by
      have : r ^ 4 = (r ^ 2) ^ 2 := by ring
      rw [this, show nR ^ 2 * Z ^ 4 = (nR * Z ^ 2) ^ 2 by ring]
      exact pow_le_pow_left₀ (sq_nonneg _) e2 2
    have hpinv : pR⁻¹ = Q.α / nR := pinv_eq Q
    refine h.trans ?_
    change pR⁻¹ / 2 * r ^ 4 + G0 C * r ^ 2 ≤ _
    rw [hpinv]
    have t1 : Q.α / nR / 2 * r ^ 4 ≤ Q.α / 2 * nR * Z ^ 4 := by
      calc Q.α / nR / 2 * r ^ 4 ≤ Q.α / nR / 2 * (nR ^ 2 * Z ^ 4) := by gcongr
        _ = Q.α / 2 * nR * Z ^ 4 := by field_simp
    have t2 : G0 C * r ^ 2 ≤ G0 C * nR * Z ^ 4 := by
      calc G0 C * r ^ 2 ≤ G0 C * (nR * Z ^ 2) := mul_le_mul_of_nonneg_left e2 hG
        _ ≤ G0 C * (nR * Z ^ 4) := by gcongr
        _ = _ := by ring
    nlinarith
  refine (m.var_V a b hf pf).trans ?_
  rw [← integral_finsetSum _ fun c _ => hint c]
  have hK : 0 ≤ (Q.α / 2 + G0 C) * nR := by positivity
  calc ∫ g, ∑ c, m.Gc a b a b c g ^ 2 ∂γ ≤
        ∫ g, (Q.α / 2 + G0 C) * nR * (1 + ‖m.X (θs s g)‖ / Real.sqrt nR) ^ 4 ∂γ :=
        integral_mono (integrable_finsetSum _ fun c _ => hint c) (hZ.const_mul _) hpt
    _ = (Q.α / 2 + G0 C) * nR * ∫ g, (1 + ‖m.X (θs s g)‖ / Real.sqrt nR) ^ 4 ∂γ :=
        integral_const_mul _ _
    _ ≤ (Q.α / 2 + G0 C) * nR * Frozen.Model.M4 m.μ c₀ (trace C.QR + trace C.QL) :=
        mul_le_mul_of_nonneg_left hM hK
    _ = _ := by unfold KV; ring

lemma memLp_V (m : Frozen.Model Sp N) {f : Sp → ℝ}
    (hf : ∀ z, HasFDerivAt f (innerSL ℝ (m.gf z)) z) (pf : PolyGrowth f) (s : ℝ) :
    MemLp (fun g => m.Ω f (θs s g) (m.X (θs s g))) 2 γ :=
  memLp_of_pg (m.contDiff_FV (Real.sqrt s) (Real.sqrt (1 - s)) hf).continuous
    (m.pg_FV (Real.sqrt s) (Real.sqrt (1 - s)) pf)

/-- **`thm:main`, second display, fluctuation part**: with `C` the constant of `frozen_value` and
`K_V = (α/2 + G₀)M₄`, for every `t > 0`,
`P(|V(1) − V(0) − n c⋆| ≥ C + 2t√n) ≤ 2K_V/t²`. Dividing by `n`, this is
`V(1)/n = V(0)/n + c⋆ + O_P(n^{-1/2})` with explicit constants. -/
theorem frozen_value_fluct [Nonempty K] {m : Frozen.Model Sp N} {C : Coords m Λ}
    {Q : Consts ι κ} (H : MHyps C Q) {c₀ : ℝ} (hc₀ : 0 ≤ c₀) (hf0 : ‖m.gf 0‖ ≤ c₀ * Real.sqrt nR)
    (h0 : βv C 0 = 0) {f : Sp → ℝ} (hf : ∀ z, HasFDerivAt f (innerSL ℝ (m.gf z)) z)
    (pf : PolyGrowth f) {t : ℝ} (ht : 0 < t) :
    let M := Frozen.Model.M4 m.μ c₀ (trace C.QR + trace C.QL)
    let V := (KΦ C Q + KΨ C Q) * M
    let Kb := Kc Q K M M (Cvar Q K V)
    let Cval := Cvar Q K V ^ 2 * Real.exp Kb ^ 2 / Q.α + Q.μ⁻¹ * kR * Q.α * M
    γ {g | Cval + 2 * t * Real.sqrt nR ≤
        |m.Ω f (θs 1 g) (m.X (θs 1 g)) - m.Ω f (θs 0 g) (m.X (θs 0 g)) - nR * cstar C|} ≤
      ENNReal.ofReal (2 * KV C Q M / t ^ 2) := by
  intro M V Kb Cval
  have hn := nR_pos Q
  have hα := Q.hα
  have hM0 : 0 ≤ M := by
    have := m.hμ
    simp only [M, Frozen.Model.M4]
    have : 0 ≤ (1 + c₀ / m.μ) := by positivity
    positivity
  have hKV : 0 ≤ KV C Q M := by unfold KV; have := G0_nonneg C; positivity
  have hval : |∫ g, m.Ω f (θs 1 g) (m.X (θs 1 g)) ∂γ - ∫ g, m.Ω f (θs 0 g) (m.X (θs 0 g)) ∂γ -
      nR * cstar C| ≤ Cval := frozen_value H hc₀ hf0 h0 hf pf
  set V1 := fun g => m.Ω f (θs 1 g) (m.X (θs 1 g))
  set V0 := fun g => m.Ω f (θs 0 g) (m.X (θs 0 g))
  have hsn : 0 < t * Real.sqrt nR := mul_pos ht (Real.sqrt_pos.2 hn)
  have cheb : ∀ s ∈ Set.Icc (0:ℝ) 1,
      γ {g | t * Real.sqrt nR ≤ |m.Ω f (θs s g) (m.X (θs s g)) -
        ∫ g, m.Ω f (θs s g) (m.X (θs s g)) ∂γ|} ≤ ENNReal.ofReal (KV C Q M / t ^ 2) := by
    intro s hs
    have hL := memLp_V m hf pf s
    refine (meas_ge_le_variance_div_sq hL hsn).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [variance_eq_sub hL]
    have hv := var_V_le H hc₀ hf0 hf pf hs
    simp only [Pi.pow_apply]
    rw [mul_pow, Real.sq_sqrt hn.le, div_le_div_iff₀ (by positivity) (by positivity)]
    calc (∫ g, m.Ω f (θs s g) (m.X (θs s g)) ^ 2 ∂γ - (∫ g, m.Ω f (θs s g) (m.X (θs s g)) ∂γ) ^ 2) *
          t ^ 2 ≤ KV C Q M * nR * t ^ 2 := mul_le_mul_of_nonneg_right hv (sq_nonneg _)
      _ = _ := by ring
  have hsub : {g | Cval + 2 * t * Real.sqrt nR ≤ |V1 g - V0 g - nR * cstar C|} ⊆
      {g | t * Real.sqrt nR ≤ |V1 g - ∫ g, V1 g ∂γ|} ∪ {g | t * Real.sqrt nR ≤ |V0 g - ∫ g, V0 g ∂γ|} := by
    intro g hg
    by_contra hc
    simp only [Set.mem_union, Set.mem_setOf_eq, not_or, not_le] at hc hg
    obtain ⟨c1, c2⟩ := hc
    rw [abs_lt] at c1 c2
    rw [abs_le] at hval
    rcases le_abs'.1 hg with h | h <;> linarith [c1.1, c1.2, c2.1, c2.2, hval.1, hval.2]
  calc _ ≤ γ ({g | t * Real.sqrt nR ≤ |V1 g - ∫ g, V1 g ∂γ|} ∪
        {g | t * Real.sqrt nR ≤ |V0 g - ∫ g, V0 g ∂γ|}) := measure_mono hsub
    _ ≤ _ := measure_union_le _ _
    _ ≤ ENNReal.ofReal (KV C Q M / t ^ 2) + ENNReal.ofReal (KV C Q M / t ^ 2) :=
        add_le_add (cheb 1 ⟨zero_le_one, le_rfl⟩) (cheb 0 ⟨le_rfl, zero_le_one⟩)
    _ = _ := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1; ring

/-- `frozen_value_fluct` with the first display as a hypothesis. -/
theorem frozen_value_fluctE [Nonempty K] {m : Frozen.Model Sp N} {C : Coords m Λ}
    {Q : Consts ι κ} (H : MHyps C Q) {c₀ : ℝ} (hc₀ : 0 ≤ c₀) (hf0 : ‖m.gf 0‖ ≤ c₀ * Real.sqrt nR)
    {Eb : ℝ} (hB : ∀ s ∈ Set.Icc (0:ℝ) 1, ‖βv C s‖ + Q.s⁻¹ ≤ Eb * Q.s⁻¹) {f : Sp → ℝ} (hf : ∀ z, HasFDerivAt f (innerSL ℝ (m.gf z)) z)
    (pf : PolyGrowth f) {t : ℝ} (ht : 0 < t) :
    let M := Frozen.Model.M4 m.μ c₀ (trace C.QR + trace C.QL)
    let V := (KΦ C Q + KΨ C Q) * M
    let Cval := Cvar Q K V ^ 2 * Eb ^ 2 / Q.α + Q.μ⁻¹ * kR * Q.α * M
    γ {g | Cval + 2 * t * Real.sqrt nR ≤
        |m.Ω f (θs 1 g) (m.X (θs 1 g)) - m.Ω f (θs 0 g) (m.X (θs 0 g)) - nR * cstar C|} ≤
      ENNReal.ofReal (2 * KV C Q M / t ^ 2) := by
  intro M V Cval
  have hn := nR_pos Q
  have hα := Q.hα
  have hM0 : 0 ≤ M := by
    have := m.hμ
    simp only [M, Frozen.Model.M4]
    have : 0 ≤ (1 + c₀ / m.μ) := by positivity
    positivity
  have hKV : 0 ≤ KV C Q M := by unfold KV; have := G0_nonneg C; positivity
  have hval : |∫ g, m.Ω f (θs 1 g) (m.X (θs 1 g)) ∂γ - ∫ g, m.Ω f (θs 0 g) (m.X (θs 0 g)) ∂γ -
      nR * cstar C| ≤ Cval := frozen_valueE H hc₀ hf0 hB hf pf
  set V1 := fun g => m.Ω f (θs 1 g) (m.X (θs 1 g))
  set V0 := fun g => m.Ω f (θs 0 g) (m.X (θs 0 g))
  have hsn : 0 < t * Real.sqrt nR := mul_pos ht (Real.sqrt_pos.2 hn)
  have cheb : ∀ s ∈ Set.Icc (0:ℝ) 1,
      γ {g | t * Real.sqrt nR ≤ |m.Ω f (θs s g) (m.X (θs s g)) -
        ∫ g, m.Ω f (θs s g) (m.X (θs s g)) ∂γ|} ≤ ENNReal.ofReal (KV C Q M / t ^ 2) := by
    intro s hs
    have hL := memLp_V m hf pf s
    refine (meas_ge_le_variance_div_sq hL hsn).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [variance_eq_sub hL]
    have hv := var_V_le H hc₀ hf0 hf pf hs
    simp only [Pi.pow_apply]
    rw [mul_pow, Real.sq_sqrt hn.le, div_le_div_iff₀ (by positivity) (by positivity)]
    calc (∫ g, m.Ω f (θs s g) (m.X (θs s g)) ^ 2 ∂γ - (∫ g, m.Ω f (θs s g) (m.X (θs s g)) ∂γ) ^ 2) *
          t ^ 2 ≤ KV C Q M * nR * t ^ 2 := mul_le_mul_of_nonneg_right hv (sq_nonneg _)
      _ = _ := by ring
  have hsub : {g | Cval + 2 * t * Real.sqrt nR ≤ |V1 g - V0 g - nR * cstar C|} ⊆
      {g | t * Real.sqrt nR ≤ |V1 g - ∫ g, V1 g ∂γ|} ∪ {g | t * Real.sqrt nR ≤ |V0 g - ∫ g, V0 g ∂γ|} := by
    intro g hg
    by_contra hc
    simp only [Set.mem_union, Set.mem_setOf_eq, not_or, not_le] at hc hg
    obtain ⟨c1, c2⟩ := hc
    rw [abs_lt] at c1 c2
    rw [abs_le] at hval
    rcases le_abs'.1 hg with h | h <;> linarith [c1.1, c1.2, c2.1, c2.2, hval.1, hval.2]
  calc _ ≤ γ ({g | t * Real.sqrt nR ≤ |V1 g - ∫ g, V1 g ∂γ|} ∪
        {g | t * Real.sqrt nR ≤ |V0 g - ∫ g, V0 g ∂γ|}) := measure_mono hsub
    _ ≤ _ := measure_union_le _ _
    _ ≤ ENNReal.ofReal (KV C Q M / t ^ 2) + ENNReal.ofReal (KV C Q M / t ^ 2) :=
        add_le_add (cheb 1 ⟨zero_le_one, le_rfl⟩) (cheb 0 ⟨le_rfl, zero_le_one⟩)
    _ = _ := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1; ring

end FrozenCGMT.Bridge
