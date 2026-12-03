/-
**MSR row functions** (Step 2 of the proof of `thm:nonconvex`).

* `el φ φ' p d C₁ C₂ y = φ(p y)C₁ + (d y)φ'(p y)C₂`. Its derivative has the same form, with `φ'`, `φ''` in place of
  `φ`, `φ'` (`hasFDerivAt_el`).
* `RowN K τ`: a row function `f(y) = ½⟨By, y⟩ + ⟨c, y⟩ + Σ_t y_{d t}φ_t(y_{p t})`, with gradient `RowN.gr`. The MSR
  actions of gradient descent and of masked SGD have this form.
* `RowN.Bd`: `|φ'| ≤ c₁`, `|φ''| ≤ c₂`, `|φ'''| ≤ c₃`, and `φ''''` has polynomial growth.
* `RowN.bound1`, `bound2`, `bound3`: **at points where the duals vanish**, the bounds on `∇²f`, `∇³f` and `∇⁴f` use
  only `φ'`, `φ''` and `φ'''`. With `φ = ηℓ'` or `ηr'` these are the second to fourth derivatives of `ℓ` and `r`.
* `RowN.Ok`: the row function is linear in the duals and its update map is causal, for a layout `Y` of the columns.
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
  hφ : ∀ t, ContDiff ℝ 4 (φ t)

namespace RowN

variable (R : RowN K τ)

/-- The `k`-th derivative of `φ_t`. -/
noncomputable def D (k : ℕ) (t : τ) : ℝ → ℝ := iteratedDeriv k (R.φ t)

lemma hD {k : ℕ} (hk : k < 4) (t : τ) (x : ℝ) : HasDerivAt (R.D k t) (R.D (k + 1) t x) x := by
  have h := ((R.hφ t).differentiable_iteratedDeriv k (by exact_mod_cast hk)) x
  unfold D
  rw [iteratedDeriv_succ]
  exact h.hasDerivAt

/-- `∇f(y)`. -/
noncomputable def gr (y : EK) : EK :=
  R.B y + R.c + ∑ t, el (R.D 0 t) (R.D 1 t) (co (R.p t)) (co (R.d t)) (ev (R.d t)) (ev (R.p t)) y

/-- `p ⊗ e_d + d ⊗ e_p`, and so on: the constant tensors of the derivatives. -/
noncomputable def A1 (t : τ) : EK →L[ℝ] EK := up1 (co (R.p t)) (co (R.d t)) (ev (R.d t)) (ev (R.p t))
noncomputable def A2 (t : τ) : EK →L[ℝ] EK := (co (R.p t)).smulRight (ev (R.p t))
noncomputable def B1 (t : τ) : EK →L[ℝ] EK →L[ℝ] EK := up1 (co (R.p t)) (co (R.d t)) (R.A1 t) (R.A2 t)
noncomputable def B2 (t : τ) : EK →L[ℝ] EK →L[ℝ] EK := (co (R.p t)).smulRight (R.A2 t)
noncomputable def C1 (t : τ) : EK →L[ℝ] EK →L[ℝ] EK →L[ℝ] EK := up1 (co (R.p t)) (co (R.d t)) (R.B1 t) (R.B2 t)
noncomputable def C2 (t : τ) : EK →L[ℝ] EK →L[ℝ] EK →L[ℝ] EK := (co (R.p t)).smulRight (R.B2 t)

lemma hasFDerivAt_gr (y : EK) : HasFDerivAt R.gr
    (R.B + ∑ t, el (R.D 1 t) (R.D 2 t) (co (R.p t)) (co (R.d t)) (R.A1 t) (R.A2 t) y) y := by
  have h := HasFDerivAt.fun_sum (u := univ) fun t _ =>
    hasFDerivAt_el (R.hD (k := 0) (by norm_num) t) (R.hD (k := 1) (by norm_num) t) (co (R.p t)) (co (R.d t))
      (ev (R.d t)) (ev (R.p t)) y
  exact ((R.B.hasFDerivAt (x := y)).add_const R.c).add h

lemma fderiv_gr : fderiv ℝ R.gr = fun y =>
    R.B + ∑ t, el (R.D 1 t) (R.D 2 t) (co (R.p t)) (co (R.d t)) (R.A1 t) (R.A2 t) y :=
  funext fun y => (R.hasFDerivAt_gr y).fderiv

lemma fderiv2_gr : fderiv ℝ (fderiv ℝ R.gr) = fun y =>
    ∑ t, el (R.D 2 t) (R.D 3 t) (co (R.p t)) (co (R.d t)) (R.B1 t) (R.B2 t) y := by
  funext y
  rw [fderiv_gr]
  have h := HasFDerivAt.fun_sum (u := univ) fun t _ =>
    hasFDerivAt_el (R.hD (k := 1) (by norm_num) t) (R.hD (k := 2) (by norm_num) t) (co (R.p t)) (co (R.d t))
      (R.A1 t) (R.A2 t) y
  exact (h.const_add R.B).fderiv

lemma fderiv3_gr : fderiv ℝ (fderiv ℝ (fderiv ℝ R.gr)) = fun y =>
    ∑ t, el (R.D 3 t) (R.D 4 t) (co (R.p t)) (co (R.d t)) (R.C1 t) (R.C2 t) y := by
  funext y
  rw [fderiv2_gr]
  have h := HasFDerivAt.fun_sum (u := univ) fun t _ =>
    hasFDerivAt_el (R.hD (k := 2) (by norm_num) t) (R.hD (k := 3) (by norm_num) t) (co (R.p t)) (co (R.d t))
      (R.B1 t) (R.B2 t) y
  exact h.fderiv

lemma contDiff_gr : ContDiff ℝ 3 R.gr := by
  have h0 : ∀ t, ContDiff ℝ 3 (R.D 0 t) := fun t => by
    unfold D; rw [iteratedDeriv_zero]; exact (R.hφ t).of_le (by norm_num)
  have h1 : ∀ t, ContDiff ℝ 3 (R.D 1 t) := fun t => by
    unfold D; rw [iteratedDeriv_one]
    have h4 : ContDiff ℝ (3 + 1) (R.φ t) := by
      have e : ((3:WithTop ℕ∞) + 1) = 4 := by norm_num
      rw [e]; exact R.hφ t
    exact (contDiff_succ_iff_deriv.1 h4).2.2
  unfold gr el
  exact (R.B.contDiff.add contDiff_const).add (ContDiff.sum fun t _ =>
    (((h0 t).comp (co (R.p t)).contDiff).smul contDiff_const).add
      (((co (R.d t)).contDiff.mul ((h1 t).comp (co (R.p t)).contDiff)).smul contDiff_const))

lemma sym_gr (y v w : EK) : ⟪fderiv ℝ R.gr y v, w⟫ = ⟪v, fderiv ℝ R.gr y w⟫ := by
  rw [fderiv_gr]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.sum_apply, inner_add_left, inner_add_right,
    sum_inner, inner_sum, R.symB]
  congr 1
  refine sum_congr rfl fun t _ => ?_
  simp only [el, A1, A2, up1, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.smulRight_apply, inner_add_left, inner_add_right, real_inner_smul_left,
    real_inner_smul_right, inner_ev, real_inner_comm _ v, co_apply, smul_add]
  ring

/-! ### Bounds -/

/-- Bounds on the derivatives of `φ_t`. -/
structure Bd (R : RowN K τ) (c₁ c₂ c₃ : ℝ) : Prop where
  h1 : ∀ t x, |R.D 1 t x| ≤ c₁
  h2 : ∀ t x, |R.D 2 t x| ≤ c₂
  h3 : ∀ t x, |R.D 3 t x| ≤ c₃
  h4 : ∀ t, PolyGrowth (R.D 4 t)

lemma norm_A (t : τ) : ‖R.A1 t‖ ≤ 2 ∧ ‖R.A2 t‖ ≤ 1 := by
  have h1 := norm_up1_le (norm_co_le (R.p t)) (norm_co_le (R.d t)) (ev (R.d t)) (ev (R.p t))
  have h2 := norm_smulRight_le (norm_co_le (R.p t)) (ev (R.p t))
  rw [norm_ev] at h1 h2
  rw [norm_ev] at h1
  exact ⟨h1.trans (by norm_num), h2⟩

lemma norm_B (t : τ) : ‖R.B1 t‖ ≤ 3 ∧ ‖R.B2 t‖ ≤ 1 := by
  obtain ⟨a1, a2⟩ := R.norm_A t
  have h1 := norm_up1_le (norm_co_le (R.p t)) (norm_co_le (R.d t)) (R.A1 t) (R.A2 t)
  have h2 := norm_smulRight_le (norm_co_le (R.p t)) (R.A2 t)
  exact ⟨h1.trans (by linarith), h2.trans a2⟩

lemma norm_C (t : τ) : ‖R.C1 t‖ ≤ 4 ∧ ‖R.C2 t‖ ≤ 1 := by
  obtain ⟨a1, a2⟩ := R.norm_B t
  have h1 := norm_up1_le (norm_co_le (R.p t)) (norm_co_le (R.d t)) (R.B1 t) (R.B2 t)
  have h2 := norm_smulRight_le (norm_co_le (R.p t)) (R.B2 t)
  exact ⟨h1.trans (by linarith), h2.trans a2⟩

/-- A sum of elementary terms at a point where the duals vanish. -/
lemma sum_el_le {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {φ φ' : τ → ℝ → ℝ} {C₁ C₂ : τ → G}
    {c k : ℝ} (hφ : ∀ t x, |φ t x| ≤ c) (hC : ∀ t, ‖C₁ t‖ ≤ k) {y : EK} (hy : ∀ t, y (R.d t) = 0) :
    ‖∑ t, el (φ t) (φ' t) (co (R.p t)) (co (R.d t)) (C₁ t) (C₂ t) y‖ ≤ Fintype.card τ * (c * k) := by
  refine (norm_sum_le _ _).trans ((sum_le_sum (g := fun _ => c * k) fun t _ => ?_).trans (by simp))
  refine (norm_el_le _ _ _ _ _ _ _).trans ?_
  rw [co_apply (R.d t), hy t, abs_zero, zero_mul, zero_mul, add_zero]
  exact mul_le_mul (hφ t _) (hC t) (norm_nonneg _) ((abs_nonneg _).trans (hφ t 0))

variable {R} {c₁ c₂ c₃ : ℝ}

/-- **`‖∇²f‖ ≤ ‖B‖ + 2|τ|c₁`** where the duals vanish. -/
lemma bound1 (h : R.Bd c₁ c₂ c₃) {y : EK} (hy : ∀ t, y (R.d t) = 0) :
    ‖fderiv ℝ R.gr y‖ ≤ ‖R.B‖ + Fintype.card τ * (c₁ * 2) := by
  rw [fderiv_gr]
  have := R.sum_el_le (φ' := R.D 2) (C₂ := R.A2) h.h1 (fun t => (R.norm_A t).1) hy
  exact (norm_add_le _ _).trans (by linarith)

/-- **`‖∇³f‖ ≤ 3|τ|c₂`** where the duals vanish. -/
lemma bound2 (h : R.Bd c₁ c₂ c₃) {y : EK} (hy : ∀ t, y (R.d t) = 0) :
    ‖fderiv ℝ (fderiv ℝ R.gr) y‖ ≤ Fintype.card τ * (c₂ * 3) := by
  rw [fderiv2_gr]
  exact R.sum_el_le (φ' := R.D 3) (C₂ := R.B2) h.h2 (fun t => (R.norm_B t).1) hy

/-- **`‖∇⁴f‖ ≤ 4|τ|c₃`** where the duals vanish. -/
lemma bound3 (h : R.Bd c₁ c₂ c₃) {y : EK} (hy : ∀ t, y (R.d t) = 0) :
    ‖fderiv ℝ (fderiv ℝ (fderiv ℝ R.gr)) y‖ ≤ Fintype.card τ * (c₃ * 4) := by
  rw [fderiv3_gr]
  exact R.sum_el_le (φ' := R.D 4) (C₂ := R.C2) h.h3 (fun t => (R.norm_C t).1) hy

/-- Polynomial growth of a sum of elementary terms. -/
lemma pg_sum_el (R : RowN K τ) {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {φ φ' : τ → ℝ → ℝ}
    {C₁ C₂ : τ → G} (h1 : ∀ t, PolyGrowth (φ t)) (h2 : ∀ t, PolyGrowth (φ' t)) :
    PolyGrowth fun y : EK => ‖∑ t, el (φ t) (φ' t) (co (R.p t)) (co (R.d t)) (C₁ t) (C₂ t) y‖ := by
  have hco : ∀ a (y : EK), ‖co a y‖ ≤ 1 * (1 + ‖y‖) := fun a y => by
    have := PiLp.norm_apply_le y a
    rw [co_apply]; linarith
  have hd : ∀ a, PolyGrowth fun y : EK => |co a y| := fun a =>
    polyGrowth_of_abs_le_norm fun y => by rw [abs_abs]; exact PiLp.norm_apply_le y a
  refine (PolyGrowth.sum univ fun t => ((((h1 t).abs.comp (hco (R.p t))).mul (polyGrowth_const ‖C₁ t‖))).add
    (((hd (R.d t)).mul ((h2 t).abs.comp (hco (R.p t)))).mul (polyGrowth_const ‖C₂ t‖))).of_le fun y => ?_
  rw [abs_of_nonneg (norm_nonneg _)]
  exact (norm_sum_le _ _).trans (sum_le_sum fun t _ => norm_el_le _ _ _ _ _ _ _)

lemma pg_of_bd {f : ℝ → ℝ} {c : ℝ} (h : ∀ x, |f x| ≤ c) : PolyGrowth f :=
  (polyGrowth_const c).of_le h

lemma pg2 (h : R.Bd c₁ c₂ c₃) : PolyGrowth fun y : EK => ‖fderiv ℝ (fderiv ℝ R.gr) y‖ := by
  rw [fderiv2_gr]
  exact R.pg_sum_el (fun t => pg_of_bd (h.h2 t)) fun t => pg_of_bd (h.h3 t)

lemma pg3 (h : R.Bd c₁ c₂ c₃) : PolyGrowth fun y : EK => ‖fderiv ℝ (fderiv ℝ (fderiv ℝ R.gr)) y‖ := by
  rw [fderiv3_gr]
  exact R.pg_sum_el (fun t => pg_of_bd (h.h3 t)) h.h4

/-! ### Compatibility with a layout of the columns -/

/-- The row function is linear in the duals, with a causal update map, for the layout `Y`. -/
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

/-- `∂_dual f` depends only on the primal variables. -/
lemma Ok.gl (h : R.Ok Y) (y : EK) : R.gr y - Y.Pr (R.gr y) = R.gr (Y.Pr y) := by
  have hB : R.B y - Y.Pr (R.B y) = R.B (Y.Pr y) := sub_eq_of_eq_add' (h.hB y).symm
  simp only [gr, map_add, map_sum, h.hc, ← hB, el, map_smul, Pr_ev, h.hp, h.hd, co_apply, h.d_zero, h.p_eq,
    if_true, if_false, Bool.false_eq_true, smul_zero, zero_mul, zero_smul, add_zero, zero_add,
    sum_add_distrib, sum_const_zero]
  abel

/-- `f` is linear in the duals. -/
lemma Ok.lin (h : R.Ok Y) (x y : EK) (hy : Y.Pr y = 0) :
    R.gr (Y.Pr x + y) = R.gr (Y.Pr x) + fderiv ℝ R.gr (Y.Pr x) y := by
  have hp : ∀ t, y (R.p t) = 0 := fun t => by rw [← h.p_eq y t, hy]; rfl
  rw [fderiv_gr]
  simp only [gr, map_add, el, A1, A2, up1, co_apply, hp, h.d_zero, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.smulRight_apply,
    zero_mul, zero_smul, add_zero, zero_add, smul_zero, sum_add_distrib, PiLp.add_apply, mul_comm (y _),
    mul_smul]
  abel

end RowN

end FrozenCGMT.MSR
