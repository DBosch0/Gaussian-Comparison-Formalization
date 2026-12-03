/-
**`prop:O1`**, the observable identity, for the frozen path of `Frozen/Model`.

For `s ∈ (0,1)`, with `x = x_s`, `u = H⁻¹∇Φ(x)`, `q_c = H⁻¹M_c x`, `r_c = H⁻¹n_c`,
`d/ds E Φ(x_s) = E[ Σ_c ( ⟪u, M_c q_c⟫ - ½∇³f[q_c,u,q_c] + ½⟪∇²Φ q_c, q_c⟫
                        + ½∇³f[r_c,u,r_c] - ½⟪∇²Φ r_c, r_c⟫ ) + ⟪u, 𝒮₀ x⟫ ]`.
In Paper I's notation: `Σ_c ⟪u, M_c q_c⟫ + ⟪u, 𝒮₀x⟫ = uᵀΔ𝒮 x`, and `Σ_c q_c q_cᵀ = Ξ`,
`Σ_c r_c r_cᵀ = Ξ_Q`, which gives `E[uᵀΔ𝒮x] + ½E tr(∇²Φ(Ξ-Ξ_Q)) - ½E∇³f[u, Ξ-Ξ_Q]`.
-/
import FrozenCGMT.Frozen.Bounds

open RealInnerProductSpace FrozenCGMT.Gauss MeasureTheory

set_option linter.unusedSectionVars false

namespace FrozenCGMT.Frozen.Core

open Data

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {N : ℕ} (m : Core E N) (o : Obs E)

/-! ### Directional derivatives -/

lemma hasDerivAt_line' (θ v : Par N) : HasDerivAt (fun t : ℝ => θ + t • v) v 0 := by
  simpa using ((hasDerivAt_id (0:ℝ)).smul_const v).const_add θ

lemma Hop_DX_dir (θ v : Par N) :
    m.Hop θ (m.X θ) (fderiv ℝ m.X θ v) = -m.dPar θ (m.X θ) v := by
  simpa using m.Hop_DX (hasDerivAt_line' θ v)

lemma Hop_DU_dir (θ v : Par N) :
    m.dHop θ (m.X θ) v (fderiv ℝ m.X θ v) (m.U o θ) + m.HX θ (fderiv ℝ (m.U o) θ v) =
      fderiv ℝ o.gΦ (m.X θ) (fderiv ℝ m.X θ v) := by
  simpa using m.Hop_DU o (hasDerivAt_line' θ v)

/-- The direction of the Gaussian coordinate `g_c`. -/
def ec (c : Fin (N + 1)) : Par N := (0, 0, Pi.single c 1)

lemma dPar_ec (θ : Par N) (x : E) (c : Fin (N + 1)) :
    m.dPar θ x (ec c) = θ.1 • m.M c x + θ.2.1 • m.nv c := by
  simp [dPar, ec, Pi.single_apply]

lemma dHop_ec (θ : Par N) (x : E) (c : Fin (N + 1)) (w : E) :
    m.dHop θ x (ec c) w = θ.1 • m.M c + fderiv ℝ (fderiv ℝ m.gf) x w := by
  simp [dHop, ec, Pi.single_apply]

/-- `∂_{g_c} x` and `∂_{g_c} u`. -/
noncomputable def xd (θ : Par N) (c : Fin (N + 1)) : E := fderiv ℝ m.X θ (ec c)
noncomputable def ud (θ : Par N) (c : Fin (N + 1)) : E := fderiv ℝ (m.U o) θ (ec c)

lemma Hop_xd (θ : Par N) (c : Fin (N + 1)) :
    m.Hop θ (m.X θ) (m.xd θ c) = -(θ.1 • m.M c (m.X θ) + θ.2.1 • m.nv c) := by
  rw [xd, m.Hop_DX_dir, dPar_ec]

lemma Hop_ud (θ : Par N) (c : Fin (N + 1)) :
    m.Hop θ (m.X θ) (m.ud o θ c) = fderiv ℝ o.gΦ (m.X θ) (m.xd θ c) -
      (θ.1 • m.M c (m.U o θ) + fderiv ℝ (fderiv ℝ m.gf) (m.X θ) (m.xd θ c) (m.U o θ)) := by
  have := m.Hop_DU_dir o θ (ec c)
  rw [dHop_ec] at this
  rw [ud, xd, ← this]
  simp [HX]

/-! ### The functions `F_c` -/

/-- Parameters at fixed `(a, b)`. -/
def th (a b : ℝ) (g : Fin (N + 1) → ℝ) : Par N := (a, b, g)

lemma th_line (a b : ℝ) (g : Fin (N + 1) → ℝ) (c : Fin (N + 1)) (t : ℝ) :
    th a b (g + t • Pi.single c 1) = th a b g + t • ec c := by
  simp [th, ec]

lemma continuous_th (a b : ℝ) : Continuous (th (N := N) a b) := by unfold th; fun_prop

lemma contDiff_th (a b : ℝ) : ContDiff ℝ 3 (th (N := N) a b) := by
  unfold th; exact contDiff_const.prodMk (contDiff_const.prodMk contDiff_id)

variable (α β a b : ℝ)

/-- `F_c(g) = α⟪u, M_c x⟫ + β⟪u, n_c⟫`, so that `-d/ds Φ = Σ_c g_c F_c - ⟪u, 𝒮₀x⟫`. -/
noncomputable def Fc (c : Fin (N + 1)) (g : Fin (N + 1) → ℝ) : ℝ :=
  α * ⟪m.U o (th a b g), m.M c (m.X (th a b g))⟫ + β * ⟪m.U o (th a b g), m.nv c⟫

/-- `∂_{g_c} F_c`. -/
noncomputable def Fd (c : Fin (N + 1)) (g : Fin (N + 1) → ℝ) : ℝ :=
  α * (⟪m.ud o (th a b g) c, m.M c (m.X (th a b g))⟫ + ⟪m.U o (th a b g), m.M c (m.xd (th a b g) c)⟫)
    + β * ⟪m.ud o (th a b g) c, m.nv c⟫

lemma contDiff_Fc (c : Fin (N + 1)) : ContDiff ℝ 1 (m.Fc o α β a b c) := by
  have hU := (m.contDiff_U o).comp ((contDiff_th (N := N) a b).of_le (by norm_num))
  have hX := (m.contDiff_X.of_le (by norm_num)).comp ((contDiff_th (N := N) a b).of_le
    (by norm_num : (1 : WithTop ℕ∞) ≤ 3))
  unfold Fc
  exact (contDiff_const.mul (hU.inner ℝ ((m.M c).contDiff.comp hX))).add
    (contDiff_const.mul (hU.inner ℝ contDiff_const))

lemma pd_Fc (c : Fin (N + 1)) (g : Fin (N + 1) → ℝ) :
    pd (m.Fc o α β a b c) c g = m.Fd o α β a b c g := by
  refine pd_eq_of_hasDerivAt (((m.contDiff_Fc o α β a b c).differentiable (by norm_num)) g) c ?_
  have hγ := hasDerivAt_line' (th a b g) (ec c)
  have hx := (m.differentiable_X _).hasFDerivAt.comp_hasDerivAt (0:ℝ) hγ
  have hu := ((m.differentiable_U o) _).hasFDerivAt.comp_hasDerivAt (0:ℝ) hγ
  simp only [zero_smul, add_zero] at hx hu
  have h1 := hu.inner ℝ (((m.M c).hasFDerivAt).comp_hasDerivAt (0:ℝ) hx)
  have h2 := hu.inner ℝ (hasDerivAt_const (0:ℝ) (m.nv c))
  have := (h1.const_mul α).add (h2.const_mul β)
  convert this using 1
  · funext t; simp [Fc, th_line]
  · simp only [Fd, xd, ud, Function.comp_apply, zero_smul, add_zero, inner_zero_right, zero_add]
    ring

/-! ### The integrand of `prop:O1` -/

/-- The `c`-th term of the right-hand side of `prop:O1`. -/
noncomputable def Tc (θ : Par N) (c : Fin (N + 1)) : ℝ :=
  ⟪m.U o θ, m.M c (m.Hinv θ (m.X θ) (m.M c (m.X θ)))⟫
    - ⟪fderiv ℝ (fderiv ℝ m.gf) (m.X θ) (m.Hinv θ (m.X θ) (m.M c (m.X θ))) (m.U o θ),
        m.Hinv θ (m.X θ) (m.M c (m.X θ))⟫ / 2
    + ⟪fderiv ℝ o.gΦ (m.X θ) (m.Hinv θ (m.X θ) (m.M c (m.X θ))),
        m.Hinv θ (m.X θ) (m.M c (m.X θ))⟫ / 2
    + ⟪fderiv ℝ (fderiv ℝ m.gf) (m.X θ) (m.Hinv θ (m.X θ) (m.nv c)) (m.U o θ),
        m.Hinv θ (m.X θ) (m.nv c)⟫ / 2
    - ⟪fderiv ℝ o.gΦ (m.X θ) (m.Hinv θ (m.X θ) (m.nv c)), m.Hinv θ (m.X θ) (m.nv c)⟫ / 2

/-- The full right-hand side of `prop:O1`. -/
noncomputable def RHS (θ : Par N) : ℝ := (∑ c, m.Tc o θ c) + ⟪m.U o θ, m.S0 (m.X θ)⟫

lemma xd_eq (θ : Par N) (c : Fin (N + 1)) :
    m.xd θ c = -(θ.1 • m.Hinv θ (m.X θ) (m.M c (m.X θ)) + θ.2.1 • m.Hinv θ (m.X θ) (m.nv c)) := by
  apply m.HopX_injective θ
  rw [m.Hop_xd, map_neg, map_add, map_smul, map_smul, m.Hop_HinvX, m.Hop_HinvX]

lemma inner_ud (θ : Par N) (c : Fin (N + 1)) (y : E) :
    ⟪m.ud o θ c, y⟫ = ⟪m.Hop θ (m.X θ) (m.ud o θ c), m.Hinv θ (m.X θ) y⟫ := by
  conv_lhs => rw [← m.Hop_HinvX θ y]
  rw [m.Hop_sym]

/-- **The pointwise identity** `∂_{g_c} F_c = -T_c`, for `αa = 1/2`, `βb = -1/2`. -/
lemma Fd_eq (hα : α * a = 1 / 2) (hβ : β * b = -1 / 2) (c : Fin (N + 1))
    (g : Fin (N + 1) → ℝ) : m.Fd o α β a b c g = -m.Tc o (th a b g) c := by
  set θ := th a b g with hθ
  have h1 : θ.1 = a := rfl
  have h2 : θ.2.1 = b := rfl
  have hHu := m.Hop_ud o θ c
  have hxd := m.xd_eq θ c
  rw [h1] at hHu
  rw [h1, h2] at hxd
  simp only [Fd, Tc]
  rw [← hθ, m.inner_ud o θ c, m.inner_ud o θ c, hHu, hxd]
  set x := m.X θ
  set u := m.U o θ
  set D3 := fderiv ℝ (fderiv ℝ m.gf) x
  set DΦ := fderiv ℝ o.gΦ x
  rcases m.split c with hM | hn
  · rw [hM]
    simp only [zero_apply, map_zero, smul_zero, zero_add, inner_zero_right,
      inner_zero_left, add_zero, mul_zero, map_neg, map_smul, neg_apply, neg_zero,
      smul_apply, inner_sub_left, inner_add_left, inner_neg_left, inner_smul_left,
      RCLike.conj_to_real, sub_neg_eq_add, zero_sub, zero_div]
    linear_combination (⟪D3 (m.Hinv θ x (m.nv c)) u, m.Hinv θ x (m.nv c)⟫ -
      ⟪DΦ (m.Hinv θ x (m.nv c)), m.Hinv θ x (m.nv c)⟫) * hβ
  · rw [hn]
    simp only [map_zero, smul_zero, add_zero, inner_zero_right, mul_zero, map_neg, map_smul,
      neg_apply, smul_apply, zero_apply,
      inner_sub_left, inner_add_left, inner_neg_left, inner_neg_right, inner_smul_left,
      inner_smul_right, RCLike.conj_to_real, zero_div, sub_zero]
    rw [m.symM c u]
    linear_combination (-⟪DΦ (m.Hinv θ x (m.M c x)), m.Hinv θ x (m.M c x)⟫ -
      2 * ⟪u, m.M c (m.Hinv θ x (m.M c x))⟫ +
      ⟪D3 (m.Hinv θ x (m.M c x)) u, m.Hinv θ x (m.M c x)⟫) * hα

/-! ### Growth in `g` at fixed `(a, b)` -/

lemma norm_th_le (a b : ℝ) (g : Fin (N + 1) → ℝ) :
    ‖th a b g‖ ≤ (1 + |a| + |b|) * (1 + ‖g‖) := by
  have := norm_nonneg g; have := abs_nonneg a; have := abs_nonneg b
  rw [norm_prod_le_iff, norm_prod_le_iff]
  simp only [th, Real.norm_eq_abs]
  refine ⟨by nlinarith, by nlinarith, by nlinarith⟩

lemma pg_comp_X {F : E → ℝ} (hF : PolyGrowth F) :
    PolyGrowth (fun g : Fin (N + 1) → ℝ => F (m.X (th a b g))) :=
  (m.pgP_comp_X hF).comp (norm_th_le a b)

lemma pg_X : PolyGrowth (fun g : Fin (N + 1) → ℝ => ‖m.X (th a b g)‖) :=
  m.pg_comp_X a b polyGrowth_norm

lemma pg_κ : PolyGrowth (fun g : Fin (N + 1) → ℝ => m.κb (th a b g)) :=
  m.pgκ.comp (norm_th_le a b)

lemma pg_U : PolyGrowth (fun g : Fin (N + 1) → ℝ => ‖m.U o (th a b g)‖) :=
  ((m.pg_κ a b).mul (m.pg_comp_X a b o.p1)).of_le fun g => by
    rw [abs_norm]; exact m.norm_U_le_κ o _

lemma norm_xd_le (θ : Par N) (c : Fin (N + 1)) :
    ‖m.xd θ c‖ ≤ m.κb θ * (|θ.1| * ‖m.M c‖ * ‖m.X θ‖ + |θ.2.1| * ‖m.nv c‖) := by
  refine (m.norm_le_κ θ (m.Hop_xd θ c)).trans (mul_le_mul_of_nonneg_left ?_ (m.κb_nonneg θ))
  rw [norm_neg]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, mul_assoc]
  have := (m.M c).le_opNorm (m.X θ)
  gcongr

lemma norm_ud_le (θ : Par N) (c : Fin (N + 1)) :
    ‖m.ud o θ c‖ ≤ m.κb θ * (‖fderiv ℝ o.gΦ (m.X θ)‖ * ‖m.xd θ c‖ + |θ.1| * ‖m.M c‖ * ‖m.U o θ‖
      + ‖fderiv ℝ (fderiv ℝ m.gf) (m.X θ)‖ * ‖m.xd θ c‖ * ‖m.U o θ‖) := by
  refine (m.norm_le_κ θ (m.Hop_ud o θ c)).trans (mul_le_mul_of_nonneg_left ?_ (m.κb_nonneg θ))
  refine (norm_sub_le _ _).trans ?_
  have e1 := (fderiv ℝ o.gΦ (m.X θ)).le_opNorm (m.xd θ c)
  have e2 : ‖θ.1 • m.M c (m.U o θ)‖ ≤ |θ.1| * ‖m.M c‖ * ‖m.U o θ‖ := by
    rw [norm_smul, Real.norm_eq_abs, mul_assoc]; gcongr; exact (m.M c).le_opNorm _
  have e3 : ‖fderiv ℝ (fderiv ℝ m.gf) (m.X θ) (m.xd θ c) (m.U o θ)‖ ≤
      ‖fderiv ℝ (fderiv ℝ m.gf) (m.X θ)‖ * ‖m.xd θ c‖ * ‖m.U o θ‖ :=
    ((fderiv ℝ (fderiv ℝ m.gf) (m.X θ) (m.xd θ c)).le_opNorm _).trans
      (by gcongr; exact (fderiv ℝ (fderiv ℝ m.gf) (m.X θ)).le_opNorm _)
  linarith [norm_add_le (θ.1 • m.M c (m.U o θ))
    (fderiv ℝ (fderiv ℝ m.gf) (m.X θ) (m.xd θ c) (m.U o θ))]

lemma pg_xd (c : Fin (N + 1)) :
    PolyGrowth (fun g : Fin (N + 1) → ℝ => ‖m.xd (th a b g) c‖) :=
  ((m.pg_κ a b).mul (((m.pg_X a b).const_mul (|a| * ‖m.M c‖)).add
    (polyGrowth_const (|b| * ‖m.nv c‖)))).of_le fun g => by rw [abs_norm]; exact m.norm_xd_le _ c

lemma pg_ud (c : Fin (N + 1)) :
    PolyGrowth (fun g : Fin (N + 1) → ℝ => ‖m.ud o (th a b g) c‖) := by
  have hD := m.pg_comp_X a b o.p2
  have h3 := m.pg_comp_X a b m.g3
  refine ((m.pg_κ a b).mul (((hD.mul (m.pg_xd a b c)).add ((m.pg_U o a b).const_mul (|a| * ‖m.M c‖))).add
    ((h3.mul (m.pg_xd a b c)).mul (m.pg_U o a b)))).of_le fun g => ?_
  rw [abs_norm]; exact m.norm_ud_le o _ c

lemma abs_inner_le' (v w : E) : |⟪v, w⟫| ≤ ‖v‖ * ‖w‖ := abs_real_inner_le_norm v w

lemma pg_Fc (c : Fin (N + 1)) : PolyGrowth (m.Fc o α β a b c) := by
  refine ((((m.pg_U o a b).mul (m.pg_X a b)).const_mul (|α| * ‖m.M c‖)).add
    ((m.pg_U o a b).const_mul (|β| * ‖m.nv c‖))).of_le fun g => ?_
  simp only [Fc]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  have h1 := (abs_inner_le' (m.U o (th a b g)) (m.M c (m.X (th a b g)))).trans
    (mul_le_mul_of_nonneg_left ((m.M c).le_opNorm _) (norm_nonneg _))
  have h2 := abs_inner_le' (m.U o (th a b g)) (m.nv c)
  have := abs_nonneg α; have := abs_nonneg β
  nlinarith [mul_le_mul_of_nonneg_left h1 (abs_nonneg α), mul_le_mul_of_nonneg_left h2 (abs_nonneg β)]

lemma pg_Fd (c : Fin (N + 1)) : PolyGrowth (m.Fd o α β a b c) := by
  refine (((((m.pg_ud o a b c).mul (m.pg_X a b)).add ((m.pg_U o a b).mul (m.pg_xd a b c))).const_mul
    (|α| * ‖m.M c‖)).add ((m.pg_ud o a b c).const_mul (|β| * ‖m.nv c‖))).of_le fun g => ?_
  simp only [Fd]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  set θ := th a b g
  have h1 := (abs_inner_le' (m.ud o θ c) (m.M c (m.X θ))).trans
    (mul_le_mul_of_nonneg_left ((m.M c).le_opNorm _) (norm_nonneg _))
  have h2 := (abs_inner_le' (m.U o θ) (m.M c (m.xd θ c))).trans
    (mul_le_mul_of_nonneg_left ((m.M c).le_opNorm _) (norm_nonneg _))
  have h3 := abs_inner_le' (m.ud o θ c) (m.nv c)
  have h12 := (abs_add_le _ _).trans (add_le_add h1 h2)
  have := abs_nonneg α; have := abs_nonneg β
  nlinarith [mul_le_mul_of_nonneg_left h12 (abs_nonneg α),
    mul_le_mul_of_nonneg_left h3 (abs_nonneg β), norm_nonneg (m.M c)]

lemma continuous_X_th : Continuous (fun g : Fin (N + 1) → ℝ => m.X (th a b g)) :=
  m.contDiff_X.continuous.comp (continuous_th a b)

lemma continuous_U_th : Continuous (fun g : Fin (N + 1) → ℝ => m.U o (th a b g)) :=
  (m.contDiff_U o).continuous.comp (continuous_th a b)

lemma continuous_xd (c : Fin (N + 1)) : Continuous (fun g : Fin (N + 1) → ℝ => m.xd (th a b g) c) :=
  ((m.contDiff_X.continuous_fderiv (by norm_num)).comp (continuous_th a b)).clm_apply
    continuous_const

lemma continuous_ud (c : Fin (N + 1)) :
    Continuous (fun g : Fin (N + 1) → ℝ => m.ud o (th a b g) c) :=
  (((m.contDiff_U o).continuous_fderiv (by norm_num)).comp (continuous_th a b)).clm_apply
    continuous_const

lemma continuous_Fd (c : Fin (N + 1)) : Continuous (m.Fd o α β a b c) := by
  have := m.continuous_X_th a b; have := m.continuous_U_th o a b
  have := m.continuous_xd a b c; have := m.continuous_ud o a b c
  unfold Fd; fun_prop

/-- **The integration by parts in `g_c`**: `E[g_c F_c] = E[∂_{g_c}F_c]`. -/
lemma ibp_Fc (c : Fin (N + 1)) :
    ∫ g, g c * m.Fc o α β a b c g ∂(gaussPi (N + 1)) = ∫ g, m.Fd o α β a b c g ∂(gaussPi (N + 1)) := by
  have hpd : pd (m.Fc o α β a b c) c = m.Fd o α β a b c := funext (m.pd_Fc o α β a b c)
  have := gaussian_ibp c (m.contDiff_Fc o α β a b c) (m.pg_Fc o α β a b c)
    (by rw [hpd]; exact m.pg_Fd o α β a b c)
  rwa [hpd] at this

/-! ### The `s`-derivative -/

/-- `θ_s = (√s, √(1-s), g)`. -/
noncomputable def thS (s : ℝ) (g : Fin (N + 1) → ℝ) : Par N := th (Real.sqrt s) (Real.sqrt (1 - s)) g

lemma norm_thS_le {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) (g : Fin (N + 1) → ℝ) : ‖thS s g‖ ≤ 1 + ‖g‖ := by
  have := norm_nonneg g
  rw [norm_prod_le_iff, norm_prod_le_iff]
  simp only [thS, th, Real.norm_eq_abs]
  refine ⟨?_, ?_, by linarith⟩
  · rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    linarith [Real.sqrt_le_one.mpr hs.2]
  · rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    linarith [Real.sqrt_le_one.mpr (by linarith [hs.1] : 1 - s ≤ 1)]

/-- `dθ_s/ds`. -/
noncomputable def vS (s : ℝ) : Par N := (1 / (2 * Real.sqrt s), -(1 / (2 * Real.sqrt (1 - s))), 0)

lemma hasDerivAt_thS {s : ℝ} (h0 : 0 < s) (h1 : s < 1) (g : Fin (N + 1) → ℝ) :
    HasDerivAt (fun s => thS s g) (vS s) s := by
  have ha := Real.hasDerivAt_sqrt h0.ne'
  have hb := (Real.hasDerivAt_sqrt (by linarith : (1 - s) ≠ 0)).comp s
    ((hasDerivAt_id s).const_sub 1)
  simp only [mul_neg, mul_one] at hb
  exact ha.prodMk (hb.prodMk (hasDerivAt_const s g))

/-- The pointwise `s`-derivative `⟪∇Φ(x), ∂_s x⟫`. -/
noncomputable def Ds (s : ℝ) (g : Fin (N + 1) → ℝ) : ℝ :=
  ⟪o.gΦ (m.X (thS s g)), fderiv ℝ m.X (thS s g) (vS s)⟫

lemma hasDerivAt_Φ {s : ℝ} (h0 : 0 < s) (h1 : s < 1) (g : Fin (N + 1) → ℝ) :
    HasDerivAt (fun s => o.Φ (m.X (thS s g))) (m.Ds o s g) s := by
  have := (o.hΦ _).comp_hasDerivAt s
    ((m.differentiable_X _).hasFDerivAt.comp_hasDerivAt s (hasDerivAt_thS h0 h1 g))
  simpa [Ds, Function.comp_def] using this

lemma dPar_vS (s : ℝ) (θ : Par N) (x : E) :
    m.dPar θ x (vS s) = (∑ c, ((1 / (2 * Real.sqrt s)) * θ.2.2 c) • m.M c x) +
      (∑ c, (-(1 / (2 * Real.sqrt (1 - s))) * θ.2.2 c) • m.nv c) +
      (2 * θ.2.1 * -(1 / (2 * Real.sqrt (1 - s)))) • m.S0 x := by
  simp [dPar, vS]

/-- `-d/ds Φ(x_s) = Σ_c g_c F_c - ⟪u, 𝒮₀ x⟫`. -/
lemma Ds_eq {s : ℝ} (h1 : s < 1) (g : Fin (N + 1) → ℝ) :
    m.Ds o s g = -(∑ c, g c * m.Fc o (1 / (2 * Real.sqrt s)) (-(1 / (2 * Real.sqrt (1 - s))))
      (Real.sqrt s) (Real.sqrt (1 - s)) c g) + ⟪m.U o (thS s g), m.S0 (m.X (thS s g))⟫ := by
  have hb : Real.sqrt (1 - s) ≠ 0 := (Real.sqrt_pos.2 (by linarith)).ne'
  set θ := thS s g with hθ
  have e1 : o.gΦ (m.X θ) = m.Hop θ (m.X θ) (m.U o θ) := (m.U_spec o θ).symm
  rw [Ds, ← hθ, e1, m.Hop_sym, m.Hop_DX_dir, dPar_vS]
  have e2 : θ.2.1 = Real.sqrt (1 - s) := rfl
  have e3 : θ.2.2 = g := rfl
  rw [e2, e3]
  have e4 : 2 * Real.sqrt (1 - s) * -(1 / (2 * Real.sqrt (1 - s))) = -1 := by field_simp
  rw [e4]
  simp only [inner_neg_right, inner_add_right, inner_sum, inner_smul_right, Fc, ← hθ]
  have : thS s g = th (Real.sqrt s) (Real.sqrt (1 - s)) g := rfl
  rw [← this, ← hθ]
  simp only [Finset.sum_add_distrib.symm]
  rw [neg_one_mul]
  have : ∀ c, (1 / (2 * Real.sqrt s) * g c) * ⟪m.U o θ, m.M c (m.X θ)⟫ +
      (-(1 / (2 * Real.sqrt (1 - s))) * g c) * ⟪m.U o θ, m.nv c⟫ =
      g c * ((1 / (2 * Real.sqrt s)) * ⟪m.U o θ, m.M c (m.X θ)⟫ +
        (-(1 / (2 * Real.sqrt (1 - s)))) * ⟪m.U o θ, m.nv c⟫) := fun c => by ring
  simp only [this]
  ring

/-! ### Domination of the `s`-derivative -/

lemma norm_dPar_vS_le (s : ℝ) (θ : Par N) (x : E) (hb : |θ.2.1 * (1 / (2 * Real.sqrt (1 - s)))| ≤ 1 / 2) :
    ‖m.dPar θ x (vS s)‖ ≤ |1 / (2 * Real.sqrt s)| * ‖θ.2.2‖ * (m.KM * ‖x‖) +
      |1 / (2 * Real.sqrt (1 - s))| * ‖θ.2.2‖ * m.Kn + ‖m.S0‖ * ‖x‖ := by
  rw [dPar_vS]
  have h1 := norm_sum_smul_le (1 / (2 * Real.sqrt s)) θ.2.2 (fun c => m.M c x)
  have h1' : ∑ c, ‖m.M c x‖ ≤ m.KM * ‖x‖ := by
    rw [KM, Finset.sum_mul]; exact Finset.sum_le_sum fun c _ => (m.M c).le_opNorm x
  have h2 := norm_sum_smul_le (-(1 / (2 * Real.sqrt (1 - s)))) θ.2.2 m.nv
  rw [abs_neg] at h2
  have h3 : ‖(2 * θ.2.1 * -(1 / (2 * Real.sqrt (1 - s)))) • m.S0 x‖ ≤ ‖m.S0‖ * ‖x‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    have : |2 * θ.2.1 * -(1 / (2 * Real.sqrt (1 - s)))| ≤ 1 := by
      rw [show 2 * θ.2.1 * -(1 / (2 * Real.sqrt (1 - s))) =
        -(2 * (θ.2.1 * (1 / (2 * Real.sqrt (1 - s))))) by ring, abs_neg, abs_mul, abs_two]
      linarith
    calc _ ≤ 1 * ‖m.S0 x‖ := by gcongr
      _ ≤ ‖m.S0‖ * ‖x‖ := by rw [one_mul]; exact m.S0.le_opNorm x
  have := norm_add_le (∑ c, (1 / (2 * Real.sqrt s) * θ.2.2 c) • m.M c x)
    (∑ c, (-(1 / (2 * Real.sqrt (1 - s))) * θ.2.2 c) • m.nv c)
  have := norm_add_le ((∑ c, (1 / (2 * Real.sqrt s) * θ.2.2 c) • m.M c x) +
    (∑ c, (-(1 / (2 * Real.sqrt (1 - s))) * θ.2.2 c) • m.nv c))
    ((2 * θ.2.1 * -(1 / (2 * Real.sqrt (1 - s)))) • m.S0 x)
  have := mul_le_mul_of_nonneg_left h1' (mul_nonneg (abs_nonneg (1 / (2 * Real.sqrt s)))
    (norm_nonneg θ.2.2))
  simp only [Kn] at *
  linarith

/-- **`prop:O1`** (observable identity). For `s₀ ∈ (0,1)`,
`d/ds E Φ(x_s) = E[ Σ_c T_c + ⟪u, 𝒮₀ x⟫ ]` at `s₀`. -/
theorem prop_O1 {s₀ : ℝ} (h0 : 0 < s₀) (h1 : s₀ < 1) :
    HasDerivAt (fun s => ∫ g, o.Φ (m.X (thS s g)) ∂(gaussPi (N + 1)))
      (∫ g, m.RHS o (thS s₀ g) ∂(gaussPi (N + 1))) s₀ := by
  set γ := gaussPi (N + 1)
  have hΦc : Continuous o.Φ := continuous_iff_continuousAt.2 fun z => (o.hΦ z).continuousAt
  have hgΦc : Continuous o.gΦ := o.hgΦ.continuous
  -- the neighbourhood
  set S := Set.Ioo (s₀ / 2) ((1 + s₀) / 2)
  have hS : S ∈ nhds s₀ := Ioo_mem_nhds (by linarith) (by linarith)
  have hSpos : ∀ s ∈ S, 0 < s ∧ s < 1 := fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩
  set A0 := 1 / (2 * Real.sqrt (s₀ / 2))
  set B0 := 1 / (2 * Real.sqrt ((1 - s₀) / 2))
  have hA : ∀ s ∈ S, |1 / (2 * Real.sqrt s)| ≤ A0 := fun s hs => by
    have hp : 0 < Real.sqrt (s₀ / 2) := Real.sqrt_pos.2 (by linarith)
    rw [abs_of_nonneg (by positivity)]
    exact one_div_le_one_div_of_le (by positivity) (by gcongr; exact hs.1.le)
  have hB : ∀ s ∈ S, |1 / (2 * Real.sqrt (1 - s))| ≤ B0 := fun s hs => by
    have hp : 0 < Real.sqrt ((1 - s₀) / 2) := Real.sqrt_pos.2 (by linarith)
    rw [abs_of_nonneg (by positivity)]
    exact one_div_le_one_div_of_le (by positivity) (by gcongr; linarith [hs.2])
  -- uniform bound on `x_s`
  set R : (Fin (N + 1) → ℝ) → ℝ := m.Rb
  have hRn : ∀ g, 0 ≤ R g := m.Rb_nonneg
  have hR : ∀ s ∈ S, ∀ g, ‖m.X (thS s g)‖ ≤ R g := fun s hs g =>
    m.norm_X_le_Rb (norm_thS_le ⟨(hSpos s hs).1.le, (hSpos s hs).2.le⟩ g)
  obtain ⟨C1, m1, hC1⟩ := o.p1
  have hC1n : 0 ≤ C1 := PolyGrowth.C_nonneg hC1
  set bd : (Fin (N + 1) → ℝ) → ℝ := fun g =>
    C1 * (1 + R g) ^ m1 * (m.Kb g * (A0 * ‖g‖ * (m.KM * R g) + B0 * ‖g‖ * m.Kn + ‖m.S0‖ * R g))
  have hbd : ∀ s ∈ S, ∀ g, ‖m.Ds o s g‖ ≤ bd g := by
    intro s hs g
    set θ := thS s g
    have hxd : ‖fderiv ℝ m.X θ (vS s)‖ ≤ m.Kb g * ‖m.dPar θ (m.X θ) (vS s)‖ := by
      have := m.norm_le_κ θ (m.Hop_DX_dir θ (vS s))
      rw [norm_neg] at this
      exact this.trans (mul_le_mul_of_nonneg_right
        (m.κb_le_Kb (norm_thS_le ⟨(hSpos s hs).1.le, (hSpos s hs).2.le⟩ g)) (norm_nonneg _))
    have hbS : |θ.2.1 * (1 / (2 * Real.sqrt (1 - s)))| ≤ 1 / 2 := by
      have hp : 0 < Real.sqrt (1 - s) := Real.sqrt_pos.2 (by linarith [(hSpos s hs).2])
      have : θ.2.1 = Real.sqrt (1 - s) := rfl
      rw [this, abs_of_nonneg (by positivity)]
      field_simp; norm_num
    have hdP := m.norm_dPar_vS_le s θ (m.X θ) hbS
    have hxR := hR s hs g
    have hg : θ.2.2 = g := rfl
    rw [hg] at hdP
    have hdP' : ‖m.dPar θ (m.X θ) (vS s)‖ ≤
        A0 * ‖g‖ * (m.KM * R g) + B0 * ‖g‖ * m.Kn + ‖m.S0‖ * R g := by
      have := m.KM_nonneg; have := m.Kn_nonneg; have := norm_nonneg g
      have := norm_nonneg m.S0
      have e1 := mul_le_mul (hA s hs) (le_refl ‖g‖) (norm_nonneg _) (by positivity)
      have e2 := mul_le_mul (hB s hs) (le_refl ‖g‖) (norm_nonneg _) (by positivity)
      have e3 := mul_le_mul_of_nonneg_left hxR m.KM_nonneg
      calc _ ≤ _ := hdP
        _ ≤ _ := by gcongr
    have hgΦb : ‖o.gΦ (m.X θ)‖ ≤ C1 * (1 + R g) ^ m1 := by
      have := hC1 (m.X θ)
      rw [abs_norm] at this
      exact this.trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) (by linarith) m1) hC1n)
    rw [Real.norm_eq_abs, Ds]
    refine (abs_real_inner_le_norm _ _).trans ?_
    refine mul_le_mul hgΦb (hxd.trans ?_) (norm_nonneg _)
      (mul_nonneg hC1n (pow_nonneg (by linarith [hRn g]) _))
    exact mul_le_mul_of_nonneg_left hdP' (m.Kb_nonneg g)
  have pgR : PolyGrowth R := m.pgRb
  have ibd : Integrable bd γ := by
    have cR : Continuous R := m.continuous_Rb
    have cK := m.continuous_Kb
    have cbd : Continuous bd := by simp only [bd]; fun_prop
    refine PolyGrowth.integrable ?_ cbd.aestronglyMeasurable
    refine ((((polyGrowth_const 1).add pgR).pow m1).const_mul C1).mul ?_
    exact m.pgKb.mul ((((polyGrowth_norm.const_mul A0).mul (pgR.const_mul m.KM)).add
      (polyGrowth_norm.const_mul B0 |>.mul (polyGrowth_const m.Kn))).add
      (pgR.const_mul ‖m.S0‖))
  -- differentiation under the integral
  have hcX : ∀ s, Continuous (fun g => m.X (thS s g)) := fun s =>
    m.continuous_X_th (Real.sqrt s) (Real.sqrt (1 - s))
  have hdiff := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := γ) (bound := bd)
    (F := fun s g => o.Φ (m.X (thS s g))) (F' := fun s g => m.Ds o s g) hS
    (Filter.Eventually.of_forall fun s => (hΦc.comp (hcX s)).aestronglyMeasurable)
    ((m.pg_comp_X _ _ o.p0).integrable (hΦc.comp (hcX s₀)).aestronglyMeasurable)
    (by
      have : Continuous (fun g => m.Ds o s₀ g) := by
        have h2 : Continuous (fun g => fderiv ℝ m.X (thS s₀ g) (vS s₀)) :=
          ((m.contDiff_X.continuous_fderiv (by norm_num)).comp
            (continuous_th (Real.sqrt s₀) (Real.sqrt (1 - s₀)))).clm_apply continuous_const
        exact (hgΦc.comp (hcX s₀)).inner h2
      exact this.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun g s hs => hbd s hs g) ibd
    (Filter.Eventually.of_forall fun g s hs => m.hasDerivAt_Φ o (hSpos s hs).1 (hSpos s hs).2 g)
  refine hdiff.2.congr_deriv ?_
  -- identify the derivative
  set α := 1 / (2 * Real.sqrt s₀)
  set β := -(1 / (2 * Real.sqrt (1 - s₀)))
  set a := Real.sqrt s₀
  set b := Real.sqrt (1 - s₀)
  have ha : 0 < a := Real.sqrt_pos.2 h0
  have hb : 0 < b := Real.sqrt_pos.2 (by linarith)
  have hα : α * a = 1 / 2 := by simp only [α, a]; field_simp
  have hβ : β * b = -1 / 2 := by simp only [β, b]; field_simp
  have iFc : ∀ c, Integrable (fun g => g c * m.Fc o α β a b c g) γ := fun c =>
    ((m.pg_Fc o α β a b c).mul_coord c).integrable
      ((continuous_apply c).mul ((m.contDiff_Fc o α β a b c).continuous)).aestronglyMeasurable
  have iFd : ∀ c, Integrable (m.Fd o α β a b c) γ := fun c =>
    (m.pg_Fd o α β a b c).integrable (m.continuous_Fd o α β a b c).aestronglyMeasurable
  have iS : Integrable (fun g => ⟪m.U o (th a b g), m.S0 (m.X (th a b g))⟫) γ := by
    refine PolyGrowth.integrable ?_ ((m.continuous_U_th o a b).inner
      (m.S0.continuous.comp (m.continuous_X_th a b))).aestronglyMeasurable
    refine (((m.pg_U o a b).mul (m.pg_X a b)).const_mul ‖m.S0‖).of_le fun g => ?_
    refine (abs_real_inner_le_norm _ _).trans ?_
    have := m.S0.le_opNorm (m.X (th a b g))
    nlinarith [norm_nonneg (m.U o (th a b g))]
  have hTc : ∀ c g, m.Tc o (th a b g) c = -m.Fd o α β a b c g := fun c g => by
    rw [m.Fd_eq o α β a b hα hβ c g, neg_neg]
  have hDs : ∀ g, m.Ds o s₀ g = -(∑ c, g c * m.Fc o α β a b c g) + ⟪m.U o (th a b g),
      m.S0 (m.X (th a b g))⟫ := fun g => m.Ds_eq o h1 g
  have hR' : ∀ g, m.RHS o (thS s₀ g) = (∑ c, -m.Fd o α β a b c g) +
      ⟪m.U o (th a b g), m.S0 (m.X (th a b g))⟫ := fun g => by
    simp only [RHS]; rw [show thS s₀ g = th a b g from rfl]; simp only [hTc]
  calc ∫ g, m.Ds o s₀ g ∂γ
      = ∫ g, (-(∑ c, g c * m.Fc o α β a b c g) + ⟪m.U o (th a b g),
          m.S0 (m.X (th a b g))⟫) ∂γ := integral_congr_ae (Filter.Eventually.of_forall hDs)
    _ = ∫ g, ((∑ c, -m.Fd o α β a b c g) + ⟪m.U o (th a b g), m.S0 (m.X (th a b g))⟫) ∂γ := by
        have j1 : Integrable (fun g => -(∑ c, g c * m.Fc o α β a b c g)) γ :=
          (integrable_finsetSum _ fun c _ => iFc c).neg
        have j2 : Integrable (fun g => ∑ c, -m.Fd o α β a b c g) γ :=
          integrable_finsetSum _ fun c _ => (iFd c).neg
        rw [integral_add j1 iS, integral_add j2 iS,
          integral_neg, integral_finsetSum _ fun c _ => iFc c,
          integral_finsetSum (f := fun c g => -m.Fd o α β a b c g) _ fun c _ => (iFd c).neg]
        simp only [integral_neg, Finset.sum_neg_distrib]
        congr 2
        exact Finset.sum_congr rfl fun c _ => m.ibp_Fc o α β a b c
    _ = ∫ g, m.RHS o (thS s₀ g) ∂γ := (integral_congr_ae (Filter.Eventually.of_forall hR')).symm

end FrozenCGMT.Frozen.Core
