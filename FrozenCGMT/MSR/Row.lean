/-
**MSR row functions** (Step 2 of the proof of `thm:nonconvex`).

* `el φ φ' p d C₁ C₂ y = φ(p y)C₁ + (d y)φ'(p y)C₂`. Its derivative has the same form, with `φ'`, `φ''` in place of
  `φ`, `φ'` (`hasFDerivAt_el`).
* `RowN K τ`: a row function in MSR form, with `φ_t ∈ C³`. The MSR row function is
  `½⟨By, y⟩ + ⟨c, y⟩ + Σ_t y_{d t}φ_t(y_{p t})`; it is only `C³` when `φ_t ∈ C³` (that is, `ℓ, r ∈ C⁴`), because of the
  terms `y_d φ_t'''' (y_p)` in its fourth derivative. **We use instead the symmetrised row function**
  `f(y) = ½⟨By, y⟩ + ⟨c, y⟩ + Σ_t ½[Φ_t(y_p + y_d) − Φ_t(y_p − y_d)]`, `Φ_t' = φ_t`, whose gradient is `RowN.gr`.
  It is `C⁴` as soon as `φ_t ∈ C³`, and it agrees with the MSR row function **to second order wherever the duals
  vanish**: same gradient (`gr_primal`) and same Hessian (`fderiv_gr_primal`). Since the stationary points of the
  frozen path have vanishing duals identically in `θ` (`lem:causal`), the stationary point, the Hessian and `H⁻¹`
  along the path, hence every conclusion, are those of the MSR action. This is Step 2 of the proof of `thm:nonconvex`
  (only entries of `∇³f`, `∇⁴f` with one dual index matter there; here they are replaced by entries that are bounded
  by the same constants).
* `RowN.Bd`: `|φ'| ≤ c₁`, `|φ''| ≤ c₂`, `|φ'''| ≤ c₃`. With `φ = ηℓ'` or `ηr'` these are the second to fourth
  derivatives of `ℓ` and `r`.
* `RowN.bound1` (at primal points), `bound2`, `bound3` (everywhere, when `p t ≠ d t`): `‖∇²f‖ ≤ ‖B‖ + 2|τ|c₁`,
  `‖∇³f‖ ≤ 3|τ|c₂`, `‖∇⁴f‖ ≤ 4|τ|c₃`.
* `RowN.Ok`: at primal points the row gradient has no primal components and the row Hessian swaps primal and dual
  vectors (`Ok.gp`, `Ok.sw`), and the update map is causal, for a layout `Y` of the columns.
-/
import FrozenCGMT.MSR.Causal
import FrozenCGMT.Frozen.Construct

open RealInnerProductSpace Finset FrozenCGMT.Gauss

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000

namespace FrozenCGMT.MSR

/-! ### The elementary term -/

section El

variable {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- `φ(p y)C₁ + (d y)φ'(p y)C₂`. -/
noncomputable def el (φ φ' : ℝ → ℝ) (p d : F →L[ℝ] ℝ) (C₁ C₂ : G) (y : F) : G :=
  φ (p y) • C₁ + (d y * φ' (p y)) • C₂

/-- `C₁ ↦ p ⊗ C₁ + d ⊗ C₂`. -/
noncomputable def up1 (p d : F →L[ℝ] ℝ) (C₁ C₂ : G) : F →L[ℝ] G := p.smulRight C₁ + d.smulRight C₂

/-- **The derivative of an elementary term is an elementary term.** -/
lemma hasFDerivAt_el {φ φ' φ'' : ℝ → ℝ} (h1 : ∀ x, HasDerivAt φ (φ' x) x) (h2 : ∀ x, HasDerivAt φ' (φ'' x) x)
    (p d : F →L[ℝ] ℝ) (C₁ C₂ : G) (y : F) :
    HasFDerivAt (el φ φ' p d C₁ C₂) (el φ' φ'' p d (up1 p d C₁ C₂) (p.smulRight C₂) y) y := by
  have a1 := ((h1 (p y)).comp_hasFDerivAt y p.hasFDerivAt).smul_const C₁
  have a2 := ((d.hasFDerivAt (x := y)).mul ((h2 (p y)).comp_hasFDerivAt y p.hasFDerivAt)).smul_const C₂
  refine HasFDerivAt.congr_fderiv (f := el φ φ' p d C₁ C₂) (a1.add a2) ?_
  ext v
  simp only [el, up1, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.smulRight_apply, smul_eq_mul, Function.comp_apply]
  module

lemma norm_el_le (φ φ' : ℝ → ℝ) (p d : F →L[ℝ] ℝ) (C₁ C₂ : G) (y : F) :
    ‖el φ φ' p d C₁ C₂ y‖ ≤ |φ (p y)| * ‖C₁‖ + |d y| * |φ' (p y)| * ‖C₂‖ := by
  refine (norm_add_le _ _).trans (le_of_eq ?_)
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]

lemma norm_smulRight_le {p : F →L[ℝ] ℝ} (hp : ‖p‖ ≤ 1) (C : G) : ‖p.smulRight C‖ ≤ ‖C‖ := by
  rw [ContinuousLinearMap.norm_smulRight_apply]
  exact mul_le_of_le_one_left (norm_nonneg _) hp

lemma norm_up1_le {p d : F →L[ℝ] ℝ} (hp : ‖p‖ ≤ 1) (hd : ‖d‖ ≤ 1) (C₁ C₂ : G) :
    ‖up1 p d C₁ C₂‖ ≤ ‖C₁‖ + ‖C₂‖ :=
  (norm_add_le _ _).trans (add_le_add (norm_smulRight_le hp _) (norm_smulRight_le hd _))

end El

/-! ### Row functions -/

variable {K τ : Type*} [Fintype K] [DecidableEq K] [Fintype τ]

local notation "EK" => EuclideanSpace ℝ K

/-- The coordinate functional. -/
noncomputable def co (a : K) : EuclideanSpace ℝ K →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) a

lemma co_apply (a : K) (y : EK) : co a y = y a := rfl

lemma norm_co_le (a : K) : ‖co a‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y => by
    rw [one_mul]; exact PiLp.norm_apply_le y a

/-- The basis vector. -/
noncomputable def ev (a : K) : EuclideanSpace ℝ K := EuclideanSpace.single a 1

lemma norm_ev (a : K) : ‖ev a‖ = 1 := by simp [ev]

lemma ev_apply (a b : K) : ev a b = if b = a then 1 else 0 := by simp [ev, Pi.single_apply]

lemma inner_ev (a : K) (y : EK) : ⟪ev a, y⟫ = y a := by simp [ev, EuclideanSpace.inner_single_left]

/-- A row function in MSR form (see the module docstring). -/
structure RowN (K τ : Type*) [Fintype K] where
  B : EuclideanSpace ℝ K →L[ℝ] EuclideanSpace ℝ K
  c : EuclideanSpace ℝ K
  φ : τ → ℝ → ℝ
  p : τ → K
  d : τ → K
  symB : ∀ v w, ⟪B v, w⟫ = ⟪v, B w⟫
  hφ : ∀ t, ContDiff ℝ 3 (φ t)

namespace RowN

variable (R : RowN K τ)

/-- The `k`-th derivative of `φ_t`. -/
noncomputable def D (k : ℕ) (t : τ) : ℝ → ℝ := iteratedDeriv k (R.φ t)

lemma hD {k : ℕ} (hk : k < 3) (t : τ) (x : ℝ) : HasDerivAt (R.D k t) (R.D (k + 1) t x) x := by
  have h := ((R.hφ t).differentiable_iteratedDeriv k (by exact_mod_cast hk)) x
  unfold D
  rw [iteratedDeriv_succ]
  exact h.hasDerivAt

lemma D_zero (t : τ) : R.D 0 t = R.φ t := iteratedDeriv_zero

/-- `y ↦ y_p + y_d`. -/
noncomputable def up (t : τ) : EK →L[ℝ] ℝ := co (R.p t) + co (R.d t)
/-- `y ↦ y_p − y_d`. -/
noncomputable def um (t : τ) : EK →L[ℝ] ℝ := co (R.p t) - co (R.d t)
/-- `e_p + e_d`. -/
noncomputable def vp (t : τ) : EK := ev (R.p t) + ev (R.d t)
/-- `e_p − e_d`. -/
noncomputable def vm (t : τ) : EK := ev (R.p t) - ev (R.d t)

lemma up_apply (t : τ) (y : EK) : R.up t y = y (R.p t) + y (R.d t) := rfl
lemma um_apply (t : τ) (y : EK) : R.um t y = y (R.p t) - y (R.d t) := rfl

lemma inner_vp (t : τ) (w : EK) : ⟪R.vp t, w⟫ = R.up t w := by
  rw [vp, inner_add_left, inner_ev, inner_ev, up_apply]
lemma inner_vm (t : τ) (w : EK) : ⟪R.vm t, w⟫ = R.um t w := by
  rw [vm, inner_sub_left, inner_ev, inner_ev, um_apply]

/-- The symmetrised term `½[ψ(y_p + y_d)C₊ − ψ(y_p − y_d)C₋]`. -/
noncomputable def sy {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] (ψ : ℝ → ℝ) (t : τ) (Cp Cm : G)
    (y : EK) : G :=
  (1 / 2 : ℝ) • (ψ (R.up t y) • Cp - ψ (R.um t y) • Cm)

/-- **The derivative of a symmetrised term is a symmetrised term.** -/
lemma hasFDerivAt_sy {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {ψ ψ' : ℝ → ℝ}
    (h : ∀ x, HasDerivAt ψ (ψ' x) x) (t : τ) (Cp Cm : G) (y : EK) :
    HasFDerivAt (R.sy ψ t Cp Cm) (R.sy ψ' t ((R.up t).smulRight Cp) ((R.um t).smulRight Cm) y) y := by
  have a1 := ((h (R.up t y)).comp_hasFDerivAt y (R.up t).hasFDerivAt).smul_const Cp
  have a2 := ((h (R.um t y)).comp_hasFDerivAt y (R.um t).hasFDerivAt).smul_const Cm
  refine HasFDerivAt.congr_fderiv ((a1.sub a2).const_smul (1 / 2 : ℝ)) ?_
  ext v
  simp only [sy, ContinuousLinearMap.smul_apply, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.smulRight_apply, Function.comp_apply]
  module

lemma sy_primal {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] (ψ : ℝ → ℝ) (t : τ) (Cp Cm : G) {y : EK}
    (hy : y (R.d t) = 0) : R.sy ψ t Cp Cm y = ψ (y (R.p t)) • ((1 / 2 : ℝ) • (Cp - Cm)) := by
  rw [sy, up_apply, um_apply, hy, add_zero, sub_zero, smul_sub, smul_sub, smul_sub, smul_comm (1 / 2 : ℝ)]
  rw [smul_comm (1 / 2 : ℝ) (ψ (y (R.p t))) Cm]

/-- The constant tensors of the derivatives. -/
noncomputable def P2 (t : τ) : EK →L[ℝ] EK := (R.up t).smulRight (R.vp t)
noncomputable def M2 (t : τ) : EK →L[ℝ] EK := (R.um t).smulRight (R.vm t)
noncomputable def P3 (t : τ) : EK →L[ℝ] EK →L[ℝ] EK := (R.up t).smulRight (R.P2 t)
noncomputable def M3 (t : τ) : EK →L[ℝ] EK →L[ℝ] EK := (R.um t).smulRight (R.M2 t)
noncomputable def P4 (t : τ) : EK →L[ℝ] EK →L[ℝ] EK →L[ℝ] EK := (R.up t).smulRight (R.P3 t)
noncomputable def M4 (t : τ) : EK →L[ℝ] EK →L[ℝ] EK →L[ℝ] EK := (R.um t).smulRight (R.M3 t)

/-- `∇f(y)`. -/
noncomputable def gr (y : EK) : EK :=
  R.B y + R.c + ∑ t, R.sy (R.D 0 t) t (R.vp t) (R.vm t) y

/-- `p ⊗ e_d + d ⊗ e_p`: the Hessian of `y_d φ(y_p)` where the duals vanish, divided by `φ'`. -/
noncomputable def A1 (t : τ) : EK →L[ℝ] EK := up1 (co (R.p t)) (co (R.d t)) (ev (R.d t)) (ev (R.p t))

lemma hasFDerivAt_gr (y : EK) : HasFDerivAt R.gr
    (R.B + ∑ t, R.sy (R.D 1 t) t (R.P2 t) (R.M2 t) y) y := by
  have h := HasFDerivAt.fun_sum (u := univ) fun t _ =>
    R.hasFDerivAt_sy (R.hD (k := 0) (by norm_num) t) t (R.vp t) (R.vm t) y
  exact ((R.B.hasFDerivAt (x := y)).add_const R.c).add h

lemma fderiv_gr : fderiv ℝ R.gr = fun y => R.B + ∑ t, R.sy (R.D 1 t) t (R.P2 t) (R.M2 t) y :=
  funext fun y => (R.hasFDerivAt_gr y).fderiv

lemma fderiv2_gr : fderiv ℝ (fderiv ℝ R.gr) = fun y => ∑ t, R.sy (R.D 2 t) t (R.P3 t) (R.M3 t) y := by
  funext y
  rw [fderiv_gr]
  have h := HasFDerivAt.fun_sum (u := univ) fun t _ =>
    R.hasFDerivAt_sy (R.hD (k := 1) (by norm_num) t) t (R.P2 t) (R.M2 t) y
  exact (h.const_add R.B).fderiv

lemma fderiv3_gr : fderiv ℝ (fderiv ℝ (fderiv ℝ R.gr)) = fun y =>
    ∑ t, R.sy (R.D 3 t) t (R.P4 t) (R.M4 t) y := by
  funext y
  rw [fderiv2_gr]
  have h := HasFDerivAt.fun_sum (u := univ) fun t _ =>
    R.hasFDerivAt_sy (R.hD (k := 2) (by norm_num) t) t (R.P3 t) (R.M3 t) y
  exact h.fderiv

lemma contDiff_gr : ContDiff ℝ 3 R.gr := by
  have h0 : ∀ t, ContDiff ℝ 3 (R.D 0 t) := fun t => by rw [D_zero]; exact R.hφ t
  have hs : ∀ t, ContDiff ℝ 3 (R.sy (R.D 0 t) t (R.vp t) (R.vm t)) := fun t => by
    have a : ContDiff ℝ 3 (fun y => R.D 0 t (R.up t y) • R.vp t) :=
      ((h0 t).comp (R.up t).contDiff).smul contDiff_const
    have b : ContDiff ℝ 3 (fun y => R.D 0 t (R.um t y) • R.vm t) :=
      ((h0 t).comp (R.um t).contDiff).smul contDiff_const
    exact (a.sub b).const_smul (1 / 2 : ℝ)
  unfold gr
  exact (R.B.contDiff.add contDiff_const).add (ContDiff.sum fun t _ => hs t)

lemma sym_gr (y v w : EK) : ⟪fderiv ℝ R.gr y v, w⟫ = ⟪v, fderiv ℝ R.gr y w⟫ := by
  rw [fderiv_gr]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.sum_apply, inner_add_left, inner_add_right,
    sum_inner, inner_sum, R.symB]
  congr 1
  refine sum_congr rfl fun t _ => ?_
  simp only [sy, P2, M2, ContinuousLinearMap.smul_apply, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.smulRight_apply, inner_smul_left, inner_smul_right, inner_sub_left, inner_sub_right,
    R.inner_vp, R.inner_vm, real_inner_comm _ v, RCLike.conj_to_real]
  ring

/-! ### Where the duals vanish -/

variable {R}

/-- **At a primal point the gradient is that of the MSR row function.** -/
lemma gr_primal {y : EK} (hy : ∀ t, y (R.d t) = 0) :
    R.gr y = R.B y + R.c + ∑ t, R.φ t (y (R.p t)) • ev (R.d t) := by
  rw [gr]
  congr 1
  refine sum_congr rfl fun t _ => ?_
  rw [R.sy_primal _ t _ _ (hy t), D_zero]
  congr 1
  rw [vp, vm]
  module

lemma half_P2_M2 (t : τ) : (1 / 2 : ℝ) • (R.P2 t - R.M2 t) = R.A1 t := by
  ext1 v
  simp only [P2, M2, A1, up1, ContinuousLinearMap.smul_apply, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.add_apply, ContinuousLinearMap.smulRight_apply]
  rw [up_apply, um_apply, vp, vm, co_apply, co_apply]
  module

/-- **At a primal point the Hessian is that of the MSR row function.** -/
lemma fderiv_gr_primal {y : EK} (hy : ∀ t, y (R.d t) = 0) :
    fderiv ℝ R.gr y = R.B + ∑ t, R.D 1 t (y (R.p t)) • R.A1 t := by
  rw [(R.hasFDerivAt_gr y).fderiv]
  refine congrArg (R.B + ·) (sum_congr rfl fun t _ => ?_)
  rw [R.sy_primal _ t _ _ (hy t), half_P2_M2]

variable (R)

/-! ### Bounds -/

/-- Bounds on the derivatives of `φ_t`. -/
structure Bd (R : RowN K τ) (c₁ c₂ c₃ : ℝ) : Prop where
  h1 : ∀ t x, |R.D 1 t x| ≤ c₁
  h2 : ∀ t x, |R.D 2 t x| ≤ c₂
  h3 : ∀ t x, |R.D 3 t x| ≤ c₃

lemma norm_A (t : τ) : ‖R.A1 t‖ ≤ 2 := by
  have h1 := norm_up1_le (norm_co_le (R.p t)) (norm_co_le (R.d t)) (ev (R.d t)) (ev (R.p t))
  rw [norm_ev, norm_ev] at h1
  exact h1.trans (by norm_num)

lemma norm_up_le2 (t : τ) : ‖R.up t‖ ≤ 2 :=
  (norm_add_le _ _).trans (by linarith [norm_co_le (R.p t), norm_co_le (R.d t)])
lemma norm_um_le2 (t : τ) : ‖R.um t‖ ≤ 2 :=
  (norm_sub_le _ _).trans (by linarith [norm_co_le (R.p t), norm_co_le (R.d t)])
lemma norm_vp_le2 (t : τ) : ‖R.vp t‖ ≤ 2 :=
  (norm_add_le _ _).trans (by rw [norm_ev, norm_ev]; norm_num)
lemma norm_vm_le2 (t : τ) : ‖R.vm t‖ ≤ 2 :=
  (norm_sub_le _ _).trans (by rw [norm_ev, norm_ev]; norm_num)

lemma sq_le_two_norm {t : τ} (hpd : R.p t ≠ R.d t) (y : EK) : y (R.p t) ^ 2 + y (R.d t) ^ 2 ≤ ‖y‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  have h := Finset.sum_le_sum_of_subset_of_nonneg (f := fun a => ‖y a‖ ^ 2)
    (Finset.subset_univ {R.p t, R.d t}) (fun a _ _ => sq_nonneg _)
  rw [Finset.sum_pair hpd] at h
  simpa [Real.norm_eq_abs, sq_abs] using h

lemma abs_pm_le {t : τ} (hpd : R.p t ≠ R.d t) (y : EK) (σ : ℝ) (hσ : σ ^ 2 = 1) :
    |y (R.p t) + σ * y (R.d t)| ≤ Real.sqrt 2 * ‖y‖ := by
  have h := R.sq_le_two_norm hpd y
  have h2 : (y (R.p t) + σ * y (R.d t)) ^ 2 ≤ 2 * ‖y‖ ^ 2 := by
    nlinarith [sq_nonneg (y (R.p t) - σ * y (R.d t))]
  rw [← Real.sqrt_sq (norm_nonneg y), ← Real.sqrt_mul (by norm_num)]
  exact Real.abs_le_sqrt h2

lemma norm_up_le {t : τ} (hpd : R.p t ≠ R.d t) : ‖R.up t‖ ≤ Real.sqrt 2 :=
  ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg 2) fun y => by
    rw [Real.norm_eq_abs, up_apply]
    simpa using R.abs_pm_le hpd y 1 (by norm_num)

lemma norm_um_le {t : τ} (hpd : R.p t ≠ R.d t) : ‖R.um t‖ ≤ Real.sqrt 2 :=
  ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg 2) fun y => by
    rw [Real.norm_eq_abs, um_apply]
    simpa [sub_eq_add_neg] using R.abs_pm_le hpd y (-1) (by norm_num)

lemma norm_vp_le {t : τ} (hpd : R.p t ≠ R.d t) : ‖R.vp t‖ ≤ Real.sqrt 2 := by
  have h : ‖R.vp t‖ ^ 2 = 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_vp, up_apply, vp]
    simp [ev_apply, hpd, hpd.symm]; norm_num
  rw [← h, Real.sqrt_sq (norm_nonneg _)]

lemma norm_vm_le {t : τ} (hpd : R.p t ≠ R.d t) : ‖R.vm t‖ ≤ Real.sqrt 2 := by
  have h : ‖R.vm t‖ ^ 2 = 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_vm, um_apply, vm]
    simp [ev_apply, hpd, hpd.symm]; norm_num
  rw [← h, Real.sqrt_sq (norm_nonneg _)]

lemma sqrt2_bounds : Real.sqrt 2 * (Real.sqrt 2 * Real.sqrt 2) ≤ 3 ∧
    Real.sqrt 2 * (Real.sqrt 2 * (Real.sqrt 2 * Real.sqrt 2)) ≤ 4 := by
  have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have h0 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  have h1 : Real.sqrt 2 ≤ 3 / 2 := by nlinarith
  rw [h2]
  constructor <;> nlinarith

/-- A sum of symmetrised terms. -/
lemma sum_sy_le {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {ψ : τ → ℝ → ℝ} {Cp Cm : τ → G}
    {c k : ℝ} (hψ : ∀ t x, |ψ t x| ≤ c) (hp : ∀ t, ‖Cp t‖ ≤ k) (hm : ∀ t, ‖Cm t‖ ≤ k) (y : EK) :
    ‖∑ t, R.sy (ψ t) t (Cp t) (Cm t) y‖ ≤ Fintype.card τ * (c * k) := by
  refine (norm_sum_le _ _).trans ((sum_le_sum (g := fun _ => c * k) fun t _ => ?_).trans (by simp))
  have hc : 0 ≤ c := (abs_nonneg _).trans (hψ t 0)
  rw [sy, norm_smul]
  have h1 : ‖ψ t (R.up t y) • Cp t‖ ≤ c * k := by
    rw [norm_smul, Real.norm_eq_abs]; exact mul_le_mul (hψ t _) (hp t) (norm_nonneg _) hc
  have h2 : ‖ψ t (R.um t y) • Cm t‖ ≤ c * k := by
    rw [norm_smul, Real.norm_eq_abs]; exact mul_le_mul (hψ t _) (hm t) (norm_nonneg _) hc
  have h3 := norm_sub_le (ψ t (R.up t y) • Cp t) (ψ t (R.um t y) • Cm t)
  rw [Real.norm_eq_abs, abs_of_pos (by norm_num : (0:ℝ) < 1 / 2)]
  linarith

variable {R} {c₁ c₂ c₃ : ℝ}

/-- **`‖∇²f‖ ≤ ‖B‖ + 2|τ|c₁`** where the duals vanish. -/
lemma bound1 (h : R.Bd c₁ c₂ c₃) {y : EK} (hy : ∀ t, y (R.d t) = 0) :
    ‖fderiv ℝ R.gr y‖ ≤ ‖R.B‖ + Fintype.card τ * (c₁ * 2) := by
  rw [fderiv_gr_primal hy]
  refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
  refine (norm_sum_le _ _).trans ((sum_le_sum (g := fun _ => c₁ * 2) fun t _ => ?_).trans (by simp))
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_mul (h.h1 t _) (R.norm_A t) (norm_nonneg _) ((abs_nonneg _).trans (h.h1 t 0))

/-- **`‖∇³f‖ ≤ 3|τ|c₂`** everywhere. -/
lemma bound2 (h : R.Bd c₁ c₂ c₃) (hpd : ∀ t, R.p t ≠ R.d t) (y : EK) :
    ‖fderiv ℝ (fderiv ℝ R.gr) y‖ ≤ Fintype.card τ * (c₂ * 3) := by
  rw [fderiv2_gr]
  have h0 := Real.sqrt_nonneg 2
  refine R.sum_sy_le h.h2 (fun t => ?_) (fun t => ?_) y
  · rw [P3, ContinuousLinearMap.norm_smulRight_apply, P2, ContinuousLinearMap.norm_smulRight_apply]
    refine le_trans ?_ sqrt2_bounds.1
    have := R.norm_up_le (hpd t); have := R.norm_vp_le (hpd t)
    gcongr
  · rw [M3, ContinuousLinearMap.norm_smulRight_apply, M2, ContinuousLinearMap.norm_smulRight_apply]
    refine le_trans ?_ sqrt2_bounds.1
    have := R.norm_um_le (hpd t); have := R.norm_vm_le (hpd t)
    gcongr

/-- **`‖∇⁴f‖ ≤ 4|τ|c₃`** everywhere. -/
lemma bound3 (h : R.Bd c₁ c₂ c₃) (hpd : ∀ t, R.p t ≠ R.d t) (y : EK) :
    ‖fderiv ℝ (fderiv ℝ (fderiv ℝ R.gr)) y‖ ≤ Fintype.card τ * (c₃ * 4) := by
  rw [fderiv3_gr]
  have h0 := Real.sqrt_nonneg 2
  refine R.sum_sy_le h.h3 (fun t => ?_) (fun t => ?_) y
  · rw [P4, ContinuousLinearMap.norm_smulRight_apply, P3, ContinuousLinearMap.norm_smulRight_apply, P2,
      ContinuousLinearMap.norm_smulRight_apply]
    refine le_trans ?_ sqrt2_bounds.2
    have := R.norm_up_le (hpd t); have := R.norm_vp_le (hpd t)
    gcongr
  · rw [M4, ContinuousLinearMap.norm_smulRight_apply, M3, ContinuousLinearMap.norm_smulRight_apply, M2,
      ContinuousLinearMap.norm_smulRight_apply]
    refine le_trans ?_ sqrt2_bounds.2
    have := R.norm_um_le (hpd t); have := R.norm_vm_le (hpd t)
    gcongr

lemma pg_of_bd {f : ℝ → ℝ} {c : ℝ} (h : ∀ x, |f x| ≤ c) : PolyGrowth f :=
  (polyGrowth_const c).of_le h

lemma pg2 (h : R.Bd c₁ c₂ c₃) : PolyGrowth fun y : EK => ‖fderiv ℝ (fderiv ℝ R.gr) y‖ := by
  refine (polyGrowth_const (Fintype.card τ * (c₂ * 8))).of_le fun y => ?_
  rw [abs_of_nonneg (norm_nonneg _), fderiv2_gr]
  refine R.sum_sy_le h.h2 (fun t => ?_) (fun t => ?_) y
  · rw [P3, ContinuousLinearMap.norm_smulRight_apply, P2, ContinuousLinearMap.norm_smulRight_apply]
    have := R.norm_up_le2 t; have := R.norm_vp_le2 t
    calc _ ≤ (2:ℝ) * (2 * 2) := by gcongr
      _ = 8 := by norm_num
  · rw [M3, ContinuousLinearMap.norm_smulRight_apply, M2, ContinuousLinearMap.norm_smulRight_apply]
    have := R.norm_um_le2 t; have := R.norm_vm_le2 t
    calc _ ≤ (2:ℝ) * (2 * 2) := by gcongr
      _ = 8 := by norm_num

lemma pg3 (h : R.Bd c₁ c₂ c₃) : PolyGrowth fun y : EK => ‖fderiv ℝ (fderiv ℝ (fderiv ℝ R.gr)) y‖ := by
  refine (polyGrowth_const (Fintype.card τ * (c₃ * 16))).of_le fun y => ?_
  rw [abs_of_nonneg (norm_nonneg _), fderiv3_gr]
  refine R.sum_sy_le h.h3 (fun t => ?_) (fun t => ?_) y
  · rw [P4, ContinuousLinearMap.norm_smulRight_apply, P3, ContinuousLinearMap.norm_smulRight_apply, P2,
      ContinuousLinearMap.norm_smulRight_apply]
    have := R.norm_up_le2 t; have := R.norm_vp_le2 t
    calc _ ≤ (2:ℝ) * (2 * (2 * 2)) := by gcongr
      _ = 16 := by norm_num
  · rw [M4, ContinuousLinearMap.norm_smulRight_apply, M3, ContinuousLinearMap.norm_smulRight_apply, M2,
      ContinuousLinearMap.norm_smulRight_apply]
    have := R.norm_um_le2 t; have := R.norm_vm_le2 t
    calc _ ≤ (2:ℝ) * (2 * (2 * 2)) := by gcongr
      _ = 16 := by norm_num

/-! ### Compatibility with a layout of the columns -/

/-- The row is compatible with the layout `Y`, and its update map is causal. -/
structure Ok (R : RowN K τ) (Y : Lay K) : Prop where
  hp : ∀ t, Y.prim (R.p t) = true
  hd : ∀ t, Y.prim (R.d t) = false
  hB : ∀ x, Y.Pr (R.B x) + R.B (Y.Pr x) = R.B x
  hc : Y.Pr R.c = 0
  caus : Y.Caus fun x => Y.Pr x - Y.Js (R.gr (Y.Pr x))

variable {Y : Lay K}

lemma Pr_ev (Y : Lay K) (a : K) : Y.Pr (ev a) = if Y.prim a then ev a else 0 := by
  ext b
  rw [Lay.Pr_apply, ev_apply]
  by_cases h : b = a
  · subst h; by_cases h' : Y.prim b <;> simp [h', ev_apply]
  · by_cases h' : Y.prim a <;> simp [h, h', ev_apply]

lemma Ok.d_zero (h : R.Ok Y) (y : EK) (t : τ) : Y.Pr y (R.d t) = 0 := by
  rw [Lay.Pr_apply, h.hd t]; simp

lemma Ok.p_eq (h : R.Ok Y) (y : EK) (t : τ) : Y.Pr y (R.p t) = y (R.p t) := by
  rw [Lay.Pr_apply, h.hp t]; simp

lemma Ok.pd (h : R.Ok Y) (t : τ) : R.p t ≠ R.d t := fun e => by
  have h1 := h.hp t
  rw [e, h.hd t] at h1
  exact Bool.false_ne_true h1

/-- **At primal points the row gradient has no primal components.** -/
lemma Ok.gp (h : R.Ok Y) (y : EK) : Y.Pr (R.gr (Y.Pr y)) = 0 := by
  have hB : Y.Pr (R.B (Y.Pr y)) = 0 := by
    have := h.hB (Y.Pr y)
    rw [Y.Pr_Pr] at this
    exact add_eq_right.1 this
  rw [gr_primal (h.d_zero y)]
  simp only [map_add, map_sum, map_smul, hB, h.hc, Pr_ev, h.hd, Bool.false_eq_true, if_false, smul_zero,
    sum_const_zero, add_zero]

/-- **At primal points the row Hessian swaps primal and dual vectors.** -/
lemma Ok.sw (h : R.Ok Y) (y v : EK) :
    fderiv ℝ R.gr (Y.Pr y) v - Y.Pr (fderiv ℝ R.gr (Y.Pr y) v) = fderiv ℝ R.gr (Y.Pr y) (Y.Pr v) := by
  have hB : R.B v - Y.Pr (R.B v) = R.B (Y.Pr v) := sub_eq_of_eq_add' (h.hB v).symm
  rw [fderiv_gr_primal (h.d_zero y)]
  simp only [A1, up1, ContinuousLinearMap.add_apply, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.smulRight_apply, map_add, map_sum, map_smul, Pr_ev, h.hp, h.hd, co_apply, h.d_zero,
    h.p_eq, if_true, if_false, Bool.false_eq_true, smul_zero, zero_smul, add_zero, zero_add, ← hB]
  simp only [smul_add, sum_add_distrib]
  abel

end RowN

end FrozenCGMT.MSR
