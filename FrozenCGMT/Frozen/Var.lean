/-
**`lem:var`**, model part: the Gaussian Poincaré inequality applies to `g ↦ Φ(x_θ)` and `g ↦ tr(ΠH_θ⁻¹)`.

`gaussian_poincare` needs `F ∈ C²` with `F`, `∂_aF`, `∂_b∂_aF` of polynomial growth. The mixed second
derivatives are
* `xd2 θ a b = ∂_{g_b}∂_{g_a} x`, with `H xd2 = -(a M_a ẋ_b + Ḣ_b ẋ_a)` (`HX_xd2`);
* `∂_{g_b}Ḣ_a = ∇⁴f[ẋ_b, ẋ_a] + ∇³f[xd2]` (`hasDerivAt_line_Hd2`);
* `Ψd2 = ∂_{g_b}∂_{g_a} tr(ΠH⁻¹)` (`hasDerivAt_line_Ψd2`).

Results: `var_Φ`, `var_Ψ`: `Var F ≤ Σ_c E(∂_{g_c}F)²`, with `∂_{g_c}Φ(x) = ⟪∇Φ(x), ẋ_c⟫` and
`∂_{g_c}tr(ΠH⁻¹) = Ψd c`.
-/
import FrozenCGMT.Frozen.O2
import FrozenCGMT.Gaussian.Correlated

open RealInnerProductSpace FrozenCGMT.Gauss MeasureTheory

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxSynthPendingDepth 3

namespace FrozenCGMT.Frozen.Core

open Data

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {N : ℕ} (m : Core E N)

/-! ### Mixed second derivatives of `x` -/

/-- `∂_{g_b}∂_{g_a} x`. -/
noncomputable def xd2 (θ : Par N) (a b : Fin (N + 1)) : E :=
  fderiv ℝ (fun θ => m.xd θ a) θ (ec b)

lemma hasDerivAt_line_xd2 (θ : Par N) (a b : Fin (N + 1)) :
    HasDerivAt (fun t : ℝ => m.xd (θ + t • ec b) a) (m.xd2 θ a b) 0 := by
  have h := (((m.contDiff_xd a).differentiable (by norm_num)) _).hasFDerivAt.comp_hasDerivAt (0:ℝ)
    (hasDerivAt_line' θ (ec b))
  simp only [zero_smul, add_zero] at h
  exact h

lemma HX_xd2 (θ : Par N) (a b : Fin (N + 1)) :
    m.HX θ (m.xd2 θ a b) = -(θ.1 • m.M a (m.xd θ b) + m.Hd θ b (m.xd θ a)) := by
  have h1 := (m.hasDerivAt_line_HX θ b).clm_apply (m.hasDerivAt_line_xd2 θ a b)
  have hx := (m.differentiable_X _).hasFDerivAt.comp_hasDerivAt (0:ℝ) (hasDerivAt_line' θ (ec b))
  have h2 : HasDerivAt (fun t : ℝ => m.HX (θ + t • ec b) (m.xd (θ + t • ec b) a))
      (-(θ.1 • m.M a (m.xd θ b))) 0 := by
    have e : (fun t : ℝ => m.HX (θ + t • ec b) (m.xd (θ + t • ec b) a)) =
        fun t => -((θ.1 • m.M a (m.X (θ + t • ec b))) + θ.2.1 • m.nv a) := by
      funext t
      have := m.Hop_xd (θ + t • ec b) a
      simp only [ec, Prod.fst_add, Prod.smul_fst, smul_zero, add_zero, Prod.snd_add,
        Prod.smul_snd] at this
      exact this
    rw [e]
    simp only [zero_smul, add_zero] at hx
    exact ((((m.M a).hasFDerivAt.comp_hasDerivAt (0:ℝ) hx).const_smul θ.1).add_const
      (θ.2.1 • m.nv a)).neg
  have := h1.unique h2
  simp only [zero_smul, add_zero] at this
  calc m.HX θ (m.xd2 θ a b) = (m.Hd θ b (m.xd θ a) + m.HX θ (m.xd2 θ a b)) - m.Hd θ b (m.xd θ a) := by
        abel
    _ = _ := by rw [this]; abel

lemma norm_xd2_le (θ : Par N) (a b : Fin (N + 1)) :
    ‖m.xd2 θ a b‖ ≤ m.κb θ * (|θ.1| * ‖m.M a‖ * ‖m.xd θ b‖ + ‖m.Hd θ b‖ * ‖m.xd θ a‖) := by
  refine (m.norm_le_κ θ (m.HX_xd2 θ a b)).trans (mul_le_mul_of_nonneg_left ?_ (m.κb_nonneg θ))
  rw [norm_neg]
  refine (norm_add_le _ _).trans (add_le_add ?_ ((m.Hd θ b).le_opNorm _))
  rw [norm_smul, Real.norm_eq_abs, mul_assoc]
  gcongr; exact (m.M a).le_opNorm _

lemma pgP_xd2 (a b : Fin (N + 1)) : PolyGrowth (fun θ : Par N => ‖m.xd2 θ a b‖) :=
  (m.pgκ.mul ((((pgP_fst (N := N)).const_mul ‖m.M a‖).mul (m.pgP_xd b)).add
    ((m.pgP_Hd b).mul (m.pgP_xd a)))).of_le fun θ => by
      rw [abs_norm]; refine (m.norm_xd2_le θ a b).trans (le_of_eq ?_); ring

lemma hasDerivAt_line_Hd2 (θ : Par N) (a b : Fin (N + 1)) :
    HasDerivAt (fun t : ℝ => m.Hd (θ + t • ec b) a)
      (m.D4 (m.X θ) (m.xd θ b) (m.xd θ a) + m.D3 (m.X θ) (m.xd2 θ a b)) 0 := by
  have hx : HasDerivAt (fun t : ℝ => m.X (θ + t • ec b)) (m.xd θ b) 0 := by
    have := (m.differentiable_X _).hasFDerivAt.comp_hasDerivAt (0:ℝ) (hasDerivAt_line' θ (ec b))
    simp only [zero_smul, add_zero] at this
    exact this
  have hD : HasDerivAt (fun t : ℝ => m.D3 (m.X (θ + t • ec b))) (m.D4 (m.X θ) (m.xd θ b)) 0 := by
    have h1 : HasFDerivAt (𝕜 := ℝ) (F := E →L[ℝ] E →L[ℝ] E) m.D3 (m.D4 (m.X θ)) (m.X θ) :=
      (m.differentiable_D3 (m.X θ)).hasFDerivAt
    exact HasFDerivAt.comp_hasDerivAt_of_eq (l := m.D3) (0:ℝ) h1 hx (by simp)
  have h3 : HasDerivAt (fun t : ℝ => m.D3 (m.X (θ + t • ec b)) (m.xd (θ + t • ec b) a))
      (m.D4 (m.X θ) (m.xd θ b) (m.xd (θ + (0:ℝ) • ec b) a) +
        m.D3 (m.X (θ + (0:ℝ) • ec b)) (m.xd2 θ a b)) 0 :=
    hD.clm_apply (m.hasDerivAt_line_xd2 θ a b)
  simp only [zero_smul, add_zero] at h3
  have e : (fun t : ℝ => m.Hd (θ + t • ec b) a) = fun t =>
      θ.1 • m.M a + m.D3 (m.X (θ + t • ec b)) (m.xd (θ + t • ec b) a) := by
    funext t; rw [Hd_eq, fst_line]; rfl
  rw [e]
  exact ((hasDerivAt_const (0:ℝ) (θ.1 • m.M a)).add h3).congr_deriv (zero_add _)

/-! ### Mixed second derivative of `tr(ΠH⁻¹)` -/

variable (P : E →L[ℝ] E)

/-- `∂_{g_b} N = -(H⁻¹Ḣ_bH⁻¹)ΠH⁻¹ - H⁻¹Π(H⁻¹Ḣ_bH⁻¹)`. -/
noncomputable def Nd (θ : Par N) (b : Fin (N + 1)) : E →L[ℝ] E :=
  (-(m.HiX θ ∘L m.Hd θ b ∘L m.HiX θ)).comp (P.comp (m.HiX θ)) +
    (m.HiX θ).comp ((0 : E →L[ℝ] E).comp (m.HiX θ) + P.comp (-(m.HiX θ ∘L m.Hd θ b ∘L m.HiX θ)))

/-- `∂_{g_b}∂_{g_a} tr(ΠH⁻¹)`. -/
noncomputable def Ψd2 (θ : Par N) (a b : Fin (N + 1)) : ℝ :=
  -trL ((m.Nd P θ b).comp (m.Hd θ a) +
    (m.Nop P θ).comp (m.D4 (m.X θ) (m.xd θ b) (m.xd θ a) + m.D3 (m.X θ) (m.xd2 θ a b)))

lemma hasDerivAt_line_Ψd2 (θ : Par N) (a b : Fin (N + 1)) :
    HasDerivAt (fun t : ℝ => m.Ψd P (θ + t • ec b) a) (m.Ψd2 P θ a b) 0 := by
  have hHi := m.hasDerivAt_line_HiX θ b
  have hN := hHi.clm_comp ((hasDerivAt_const (0:ℝ) P).clm_comp hHi)
  have h := (trL (E := E)).hasFDerivAt.comp_hasDerivAt (0:ℝ) (hN.clm_comp (m.hasDerivAt_line_Hd2 θ a b))
  have h' := h.neg
  simp only [zero_smul, add_zero] at h'
  exact h'

lemma norm_Nd_le (θ : Par N) (b : Fin (N + 1)) :
    ‖m.Nd P θ b‖ ≤ 2 * (m.κb θ * ‖m.Hd θ b‖ * m.κb θ) * ‖P‖ * m.κb θ := by
  have hH := m.norm_HiX_le_κ θ
  have hi : 0 ≤ m.κb θ := m.κb_nonneg θ
  have hA : ‖m.HiX θ ∘L m.Hd θ b ∘L m.HiX θ‖ ≤ m.κb θ * ‖m.Hd θ b‖ * m.κb θ := by
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    rw [mul_assoc]
    exact mul_le_mul hH ((ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_left hH (norm_nonneg _))) (norm_nonneg _) hi
  have hPH : ‖P.comp (m.HiX θ)‖ ≤ ‖P‖ * m.κb θ :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_left hH (norm_nonneg _))
  unfold Nd
  refine (norm_add_le _ _).trans ?_
  have t1 : ‖(-(m.HiX θ ∘L m.Hd θ b ∘L m.HiX θ)).comp (P.comp (m.HiX θ))‖ ≤
      (m.κb θ * ‖m.Hd θ b‖ * m.κb θ) * (‖P‖ * m.κb θ) := by
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    rw [norm_neg]
    exact mul_le_mul hA hPH (norm_nonneg _) (by positivity)
  have t2 : ‖(m.HiX θ).comp ((0 : E →L[ℝ] E).comp (m.HiX θ) +
      P.comp (-(m.HiX θ ∘L m.Hd θ b ∘L m.HiX θ)))‖ ≤
      m.κb θ * (‖P‖ * (m.κb θ * ‖m.Hd θ b‖ * m.κb θ)) := by
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    refine mul_le_mul hH ?_ (norm_nonneg _) hi
    rw [ContinuousLinearMap.zero_comp, zero_add]
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    rw [norm_neg]
    exact mul_le_mul_of_nonneg_left hA (norm_nonneg _)
  linarith

lemma pgP_Nd (b : Fin (N + 1)) : PolyGrowth (fun θ : Par N => ‖m.Nd P θ b‖) :=
  ((((m.pgκ.mul m.pgκ).mul m.pgκ).mul (m.pgP_Hd b)).const_mul (2 * ‖P‖)).of_le fun θ => by
    rw [abs_norm]; refine (m.norm_Nd_le P θ b).trans (le_of_eq ?_); ring

variable (g4 : PolyGrowth (fun z : E => ‖m.D4 z‖))
include g4 in
lemma pgP_Ψd2 (a b : Fin (N + 1)) : PolyGrowth (fun θ : Par N => m.Ψd2 P θ a b) := by
  have hD4 : PolyGrowth (fun θ : Par N => ‖m.D4 (m.X θ)‖) := m.pgP_comp_X g4
  have hB : PolyGrowth (fun θ : Par N => Tn (E := E) * (‖m.Nd P θ b‖ * ‖m.Hd θ a‖ +
      m.cN P θ * (‖m.D4 (m.X θ)‖ * ‖m.xd θ b‖ * ‖m.xd θ a‖ + ‖m.D3 (m.X θ)‖ * ‖m.xd2 θ a b‖))) :=
    ((((m.pgP_Nd P b).mul (m.pgP_Hd a)).add
      ((m.pgP_cN P).mul (((hD4.mul (m.pgP_xd b)).mul (m.pgP_xd a)).add
        (m.pgP_D3.mul (m.pgP_xd2 a b))))).const_mul (Tn (E := E)))
  refine hB.of_le fun θ => ?_
  unfold Ψd2
  rw [abs_neg]
  refine (abs_trL_le _).trans (mul_le_mul_of_nonneg_left ?_ Tn_nonneg)
  refine (norm_add_le _ _).trans (add_le_add (ContinuousLinearMap.opNorm_comp_le _ _) ?_)
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  refine mul_le_mul (m.norm_Nop_le P θ) ?_ (norm_nonneg _) (m.cN_nonneg P θ)
  refine (norm_add_le _ _).trans (add_le_add ?_ ((m.D3 (m.X θ)).le_opNorm _))
  exact (m.D4 (m.X θ)).le_opNorm₂ _ _

/-! ### `g ↦ Φ(x_θ)` -/

variable (o : Obs E) (α β : ℝ)

lemma contDiff_Φ : ContDiff ℝ 2 o.Φ := by
  have h1 : ContDiff ℝ 1 (fun z => innerSL ℝ (o.gΦ z)) := (innerSL ℝ).contDiff.comp o.hgΦ
  have := (contDiff_succ_iff_hasFDerivAt (𝕜 := ℝ) (n := 1) (f := o.Φ)).2 ⟨_, by simpa using h1, o.hΦ⟩
  simpa [one_add_one_eq_two] using this

/-- `F(g) = Φ(x(α, β, g))`. -/
noncomputable def FΦ (g : Fin (N + 1) → ℝ) : ℝ := o.Φ (m.X (th α β g))

/-- `∂_{g_c} F = ⟪∇Φ(x), ẋ_c⟫`. -/
noncomputable def FΦd (c : Fin (N + 1)) (g : Fin (N + 1) → ℝ) : ℝ :=
  ⟪o.gΦ (m.X (th α β g)), m.xd (th α β g) c⟫

lemma contDiff_X_th : ContDiff ℝ 3 (fun g : Fin (N + 1) → ℝ => m.X (th α β g)) :=
  m.contDiff_X.comp (contDiff_th α β)

lemma contDiff_FΦ : ContDiff ℝ 2 (m.FΦ o α β) :=
  (contDiff_Φ o).comp ((m.contDiff_X_th α β).of_le (by norm_num))

lemma contDiff_FΦd (c : Fin (N + 1)) : ContDiff ℝ 1 (m.FΦd o α β c) :=
  (o.hgΦ.comp ((m.contDiff_X_th α β).of_le (by norm_num))).inner ℝ
    (((m.contDiff_xd c).of_le (by norm_num)).comp ((contDiff_th α β).of_le (by norm_num)))

lemma pd_FΦ (c : Fin (N + 1)) : pd (m.FΦ o α β) c = m.FΦd o α β c := by
  funext g
  refine pd_eq_of_hasDerivAt (((m.contDiff_FΦ o α β).differentiable (by norm_num)) g) c ?_
  have hx := (m.differentiable_X _).hasFDerivAt.comp_hasDerivAt (0:ℝ) (hasDerivAt_line' (th α β g) (ec c))
  simp only [zero_smul, add_zero] at hx
  have := (o.hΦ _).comp_hasDerivAt (0:ℝ) hx
  convert this using 1
  · funext t; simp [FΦ, th_line, Function.comp_def]
  · simp [FΦd, xd]

/-- `∂_{g_b}∂_{g_a} F = ⟪∇²Φ ẋ_b, ẋ_a⟫ + ⟪∇Φ, xd2⟫`. -/
lemma pd_FΦd (a b : Fin (N + 1)) (g : Fin (N + 1) → ℝ) :
    pd (m.FΦd o α β a) b g = ⟪fderiv ℝ o.gΦ (m.X (th α β g)) (m.xd (th α β g) b), m.xd (th α β g) a⟫ +
      ⟪o.gΦ (m.X (th α β g)), m.xd2 (th α β g) a b⟫ := by
  refine pd_eq_of_hasDerivAt (((m.contDiff_FΦd o α β a).differentiable (by norm_num)) g) b ?_
  have hx := (m.differentiable_X _).hasFDerivAt.comp_hasDerivAt (0:ℝ) (hasDerivAt_line' (th α β g) (ec b))
  simp only [zero_smul, add_zero] at hx
  have hg := ((o.hgΦ.differentiable (by norm_num)) _).hasFDerivAt.comp_hasDerivAt (0:ℝ) hx
  have := hg.inner ℝ (m.hasDerivAt_line_xd2 (th α β g) a b)
  convert this using 1
  · funext t; simp [FΦd, th_line, Function.comp_def]
  · simp only [Function.comp_def, zero_smul, add_zero]; rw [add_comm]; rfl

lemma pg_FΦ : PolyGrowth (m.FΦ o α β) := m.pg_comp_X α β o.p0

lemma pg_FΦd (c : Fin (N + 1)) : PolyGrowth (m.FΦd o α β c) :=
  ((m.pg_comp_X α β o.p1).mul (m.pg_xd α β c)).of_le fun g => by
    unfold FΦd; exact abs_real_inner_le_norm _ _

lemma pg_FΦdd (a b : Fin (N + 1)) : PolyGrowth (pd (m.FΦd o α β a) b) := by
  have h1 := m.pg_comp_X α β o.p2
  have h2 := (m.pgP_xd2 a b).comp (norm_th_le (N := N) α β)
  refine ((((h1.mul (m.pg_xd α β b)).mul (m.pg_xd α β a))).add
    ((m.pg_comp_X α β o.p1).mul h2)).of_le fun g => ?_
  rw [m.pd_FΦd o α β a b g]
  refine (abs_add_le _ _).trans (add_le_add ?_ (abs_real_inner_le_norm _ _))
  refine (abs_real_inner_le_norm _ _).trans ?_
  exact mul_le_mul_of_nonneg_right ((fderiv ℝ o.gΦ _).le_opNorm _) (norm_nonneg _)

/-- **`lem:var` for observables**: `Var Φ(x) ≤ Σ_c E⟪∇Φ(x), ẋ_c⟫²`. -/
theorem var_Φ :
    ∫ g, m.FΦ o α β g ^ 2 ∂(gaussPi (N + 1)) - (∫ g, m.FΦ o α β g ∂(gaussPi (N + 1))) ^ 2 ≤
      ∑ c, ∫ g, m.FΦd o α β c g ^ 2 ∂(gaussPi (N + 1)) := by
  have h := gaussian_poincare (m.contDiff_FΦ o α β) (m.pg_FΦ o α β)
    (fun a => by rw [m.pd_FΦ o α β a]; exact m.pg_FΦd o α β a)
    (fun a b => by rw [m.pd_FΦ o α β a]; exact m.pg_FΦdd o α β a b)
  simpa [m.pd_FΦ o α β] using h

/-! ### `g ↦ tr(ΠH_θ⁻¹)` -/

lemma contDiff_Ψ : ContDiff ℝ 2 (m.Ψ P) :=
  (trL (E := E)).contDiff.comp (contDiff_const.clm_comp m.contDiff_HiX)

lemma pd_FΨ (c : Fin (N + 1)) : pd (fun g => m.Ψ P (th α β g)) c = fun g => m.Ψd P (th α β g) c := by
  funext g
  refine pd_eq_of_hasDerivAt ((((m.contDiff_Ψ P).comp ((contDiff_th α β).of_le (by norm_num))).differentiable
    (by norm_num)) g) c ?_
  have := m.hasDerivAt_line_Ψ P (th α β g) c
  simp only [← th_line] at this
  exact this

lemma pd_FΨd (a b : Fin (N + 1)) :
    pd (fun g => m.Ψd P (th α β g) a) b = fun g => m.Ψd2 P (th α β g) a b := by
  funext g
  refine pd_eq_of_hasDerivAt ((((m.contDiff_Ψd P a).comp ((contDiff_th α β).of_le (by norm_num))).differentiable
    (by norm_num)) g) b ?_
  have := m.hasDerivAt_line_Ψd2 P (th α β g) a b
  simp only [← th_line] at this
  exact this

include g4 in
/-- **`lem:var` for responses**: `Var tr(ΠH⁻¹) ≤ Σ_c E(∂_{g_c}tr(ΠH⁻¹))²`. -/
theorem var_Ψ :
    ∫ g, m.Ψ P (th α β g) ^ 2 ∂(gaussPi (N + 1)) - (∫ g, m.Ψ P (th α β g) ∂(gaussPi (N + 1))) ^ 2 ≤
      ∑ c, ∫ g, m.Ψd P (th α β g) c ^ 2 ∂(gaussPi (N + 1)) := by
  have hb : PolyGrowth (fun g : Fin (N + 1) → ℝ => m.Ψ P (th α β g)) :=
    (m.pgP_Ψ P).comp (norm_th_le α β)
  have h := gaussian_poincare (F := fun g => m.Ψ P (th α β g)) ((m.contDiff_Ψ P).comp ((contDiff_th α β).of_le (by norm_num))) hb
    (fun a => by rw [m.pd_FΨ P α β a]; exact (m.pgP_Ψd P a).comp (norm_th_le α β))
    (fun a b => by
      rw [m.pd_FΨ P α β a, m.pd_FΨd P α β a b]; exact (m.pgP_Ψd2 P g4 a b).comp (norm_th_le α β))
  simpa [m.pd_FΨ P α β] using h

/-! ### The gradients in closed form -/

lemma xd_eq' (θ : Par N) (c : Fin (N + 1)) :
    m.xd θ c = -(m.HiX θ (θ.1 • m.M c (m.X θ) + θ.2.1 • m.nv c)) := by
  rw [xd_eq, map_add, map_smul, map_smul, HiX_eq]

/-- `∂_{g_c}Φ(x) = -(a⟪u, M_c x⟫ + b⟪u, n_c⟫)`, `u = H⁻¹∇Φ(x)`. -/
lemma FΦd_eq (c : Fin (N + 1)) (g : Fin (N + 1) → ℝ) :
    m.FΦd o α β c g = -(α * ⟪m.U o (th α β g), m.M c (m.X (th α β g))⟫ +
      β * ⟪m.U o (th α β g), m.nv c⟫) := by
  unfold FΦd
  rw [xd_eq', inner_neg_right, HiX_eq, ← m.HinvX_sym, m.HinvX_eq_of _ (m.U_spec o _),
    inner_add_right, real_inner_smul_right, real_inner_smul_right]
  rfl

/-- `∂_{g_c}tr(ΠH⁻¹) = -a tr(N M_c) + a⟪v, M_c x⟫ + b⟪v, n_c⟫`. -/
lemma Ψd_eq (θ : Par N) (c : Fin (N + 1)) :
    m.Ψd P θ c = -(θ.1 * trL (m.Nop P θ ∘L m.M c)) +
      (θ.1 * ⟪m.vv P θ, m.M c (m.X θ)⟫ + θ.2.1 * ⟪m.vv P θ, m.nv c⟫) := by
  unfold Ψd
  rw [Hd_eq, xd_eq', map_neg, ContinuousLinearMap.comp_add, ContinuousLinearMap.comp_neg,
    ContinuousLinearMap.comp_smul, map_add, map_neg, map_smul, ← D3, trL_D3_Hi, inner_add_right,
    real_inner_smul_right, real_inner_smul_right, smul_eq_mul]
  ring

end FrozenCGMT.Frozen.Core
