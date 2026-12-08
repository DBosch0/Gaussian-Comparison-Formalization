/-
**`lem:causal`, abstract form**: a causal primal–dual problem is a `Frozen.Core`.

The coordinates `i ∈ I` are split into primal and dual ones (`Lay`). Every dual coordinate `pr i` is paired with the
primal coordinate it defines, and both have the same time level `lev i < m`. `Pr` is the projection on the primal
coordinates and `Js` the signed pairing.

* `Caus T`: `T(x)` at level `r` depends only on `x` at levels `< r`. Then `T^[m] 0` is the unique fixed point of `T`
  (`Caus.fix`, `Caus.fix_unique`), and a linear causal map has `N^[m] = 0`.
* `CData`: at primal points `∇f` has no primal components and `∇²f` swaps primal and dual vectors; there are no
  primal sources, and the update map `T_θ(x) = Πx − J∇Ω_θ(Πx)` is causal. Only `∇f` *at primal points* enters, so
  `f` need not be linear in the duals (this is what allows the symmetrised MSR rows of `MSR/Row`, which are `C⁴` for
  `ℓ, r ∈ C⁴`).
* `CData.stat_iff`: **`Ω_θ` has exactly one stationary point with vanishing duals**, `x_θ = T_θ^[m] 0`
  (`CData.X_dual`), and it is the forward recursion `x_θ = T_θ(x_θ)` (`CData.T_X`). `CData.stat_iff_lin`: if `f` is
  moreover linear in the duals, it is the only stationary point.
* `CData.hess_swap`: at `x_θ` the Hessian maps primal to dual and dual to primal vectors, `H = [[0, B], [Bᵀ, 0]]`.
* `CData.norm_le_Hop`: **`‖y‖ ≤ (1 + β_θ)^{m-1}‖H y‖`**, with `β_θ = 1 + c₂ + |a|‖𝒳(g)‖ + b²‖𝒮₀‖`.
* `CData.norm_X_le`: `‖x_θ‖ ≤ (1 + β_θ)^{m-1}‖∇Ω_θ(0)‖`.
* `CData.core`: the `Frozen.Core`.
-/
import FrozenCGMT.Causal
import FrozenCGMT.Frozen.Bounds

open RealInnerProductSpace Finset FrozenCGMT.Gauss

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace FrozenCGMT.MSR

/-- A layout of the coordinates (see the module docstring). -/
structure Lay (I : Type*) where
  prim : I → Bool
  pr : I → I
  ε : I → ℝ
  lev : I → ℕ
  m : ℕ
  pr_pr : ∀ i, pr (pr i) = i
  prim_pr : ∀ i, prim (pr i) = !prim i
  hε : ∀ i, ε i * ε i = 1
  ε_pr : ∀ i, ε (pr i) = ε i
  lev_pr : ∀ i, lev (pr i) = lev i
  lev_lt : ∀ i, lev i < m

variable {I : Type*} [Fintype I]

local notation "E" => EuclideanSpace ℝ I

namespace Lay

variable (Y : Lay I)

/-- The projection on the primal coordinates. -/
noncomputable def Pr : E →L[ℝ] E :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => WithLp.toLp 2 fun i => if Y.prim i then x i else 0
      map_add' := fun x y => by ext i; by_cases h : Y.prim i <;> simp [h]
      map_smul' := fun c x => by ext i; by_cases h : Y.prim i <;> simp [h] }

lemma Pr_apply (x : E) (i : I) : Y.Pr x i = if Y.prim i then x i else 0 := rfl

/-- The signed pairing. -/
noncomputable def Js : E →L[ℝ] E :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => WithLp.toLp 2 fun i => Y.ε i * x (Y.pr i)
      map_add' := fun x y => by ext i; simp [mul_add]
      map_smul' := fun c x => by ext i; simp; ring }

lemma Js_apply (x : E) (i : I) : Y.Js x i = Y.ε i * x (Y.pr i) := rfl

lemma Pr_Pr (x : E) : Y.Pr (Y.Pr x) = Y.Pr x := by
  ext i; by_cases h : Y.prim i <;> simp [Pr_apply, h]

lemma Js_Js (x : E) : Y.Js (Y.Js x) = x := by
  ext i; rw [Js_apply, Js_apply, Y.pr_pr, Y.ε_pr, ← mul_assoc, Y.hε, one_mul]

lemma Pr_Js (x : E) : Y.Pr (Y.Js x) = Y.Js (x - Y.Pr x) := by
  ext i
  have h := Y.prim_pr i
  by_cases hi : Y.prim i <;> simp [hi] at h <;> simp [Pr_apply, Js_apply, hi, h]

lemma norm_Js (x : E) : ‖Y.Js x‖ = ‖x‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  congr 1
  have e : ∀ i, ‖Y.Js x i‖ ^ 2 = ‖x (Y.pr i)‖ ^ 2 := fun i => by
    rw [Js_apply, norm_mul, mul_pow, Real.norm_eq_abs, sq_abs, sq, Y.hε, one_mul]
  simp_rw [e]
  exact Equiv.sum_comp (⟨Y.pr, Y.pr, Y.pr_pr, Y.pr_pr⟩ : I ≃ I) fun i => ‖x i‖ ^ 2

lemma inner_Pr (x y : E) : ⟪Y.Pr x, y⟫ = ⟪x, Y.Pr y⟫ := by
  simp only [PiLp.inner_apply, Pr_apply]
  refine sum_congr rfl fun i _ => ?_
  by_cases h : Y.prim i <;> simp [h]

/-- Primal and dual vectors are orthogonal. -/
lemma inner_pd {x y : E} (hx : Y.Pr x = x) (hy : Y.Pr y = 0) : ⟪x, y⟫ = 0 := by
  rw [← hx, inner_Pr, hy, inner_zero_right]

lemma pyth (x : E) : ‖x‖ ^ 2 = ‖Y.Pr x‖ ^ 2 + ‖x - Y.Pr x‖ ^ 2 := by
  have h : ⟪Y.Pr x, x - Y.Pr x⟫ = 0 :=
    Y.inner_pd (Y.Pr_Pr x) (by rw [map_sub, Pr_Pr, sub_self])
  have := norm_add_sq_real (Y.Pr x) (x - Y.Pr x)
  rw [add_sub_cancel, h] at this
  linarith

lemma norm_Pr_le (x : E) : ‖Y.Pr x‖ ≤ ‖x‖ := by
  have := Y.pyth x
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1
    (by nlinarith [sq_nonneg ‖x - Y.Pr x‖])

/-! ### Causal maps -/

/-- `T(x)` at level `r` depends only on `x` at levels `< r`. -/
def Caus (T : E → E) : Prop :=
  ∀ (r : ℕ) (x y : E), (∀ i, Y.lev i < r → x i = y i) → ∀ i, Y.lev i ≤ r → T x i = T y i

variable {Y}
variable {T : EuclideanSpace ℝ I → EuclideanSpace ℝ I}

lemma Caus.iter (h : Y.Caus T) (x y : E) (r : ℕ) : ∀ i, Y.lev i < r → T^[r] x i = T^[r] y i := by
  induction r with
  | zero => intro i hi; omega
  | succ r ih =>
    intro i hi
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact h r _ _ ih i (by omega)

lemma Caus.iter_eq (h : Y.Caus T) (x y : E) : T^[Y.m] x = T^[Y.m] y := by
  ext i; exact h.iter x y Y.m i (Y.lev_lt i)

/-- **Existence**: `T^[m] 0` is a fixed point. -/
lemma Caus.fix (h : Y.Caus T) : T (T^[Y.m] 0) = T^[Y.m] 0 := by
  have e1 : T (T^[Y.m] 0) = T^[Y.m] (T 0) := by
    rw [← Function.iterate_succ_apply' T, Function.iterate_succ_apply]
  rw [e1]
  exact h.iter_eq _ _

/-- **Uniqueness** of the fixed point. -/
lemma Caus.fix_unique (h : Y.Caus T) {x : E} (hx : T x = x) : x = T^[Y.m] 0 := by
  rw [← h.iter_eq x 0, Function.iterate_fixed hx]

/-- The derivative of a causal map is causal. -/
lemma Caus.deriv_caus (h : Y.Caus T) {x : E} (hd : DifferentiableAt ℝ T x) : Y.Caus (fderiv ℝ T x) := by
  intro r v w hvw i hi
  rw [← sub_eq_zero]
  have e : fderiv ℝ T x v i - fderiv ℝ T x w i = fderiv ℝ T x (v - w) i := by rw [map_sub]; rfl
  rw [e]
  have hl : HasDerivAt (fun t : ℝ => x + t • (v - w)) (v - w) 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).smul_const (v - w)).const_add x
  have hd' : HasFDerivAt T (fderiv ℝ T x) (x + (0:ℝ) • (v - w)) := by
    simpa using hd.hasFDerivAt
  have h1 := hd'.comp_hasDerivAt 0 hl
  have h2 := (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt 0 h1
  have h3 : (fun t : ℝ => T (x + t • (v - w)) i) = fun _ => T x i := by
    funext t
    refine h r _ _ (fun j hj => ?_) i hi
    simp [hvw j hj]
  have h4 : HasDerivAt (fun t : ℝ => T (x + t • (v - w)) i) (fderiv ℝ T x (v - w) i) 0 := h2
  rw [h3] at h4
  exact h4.unique (hasDerivAt_const _ _)

end Lay

/-! ### The Neumann series -/

section Neumann

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

lemma norm_iter_le (A : F →L[ℝ] F) {β : ℝ} (hβ : 0 ≤ β) (hA : ‖A‖ ≤ β) (k : ℕ) (v : F) :
    ‖A^[k] v‖ ≤ β ^ k * ‖v‖ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', pow_succ']
    calc ‖A (A^[k] v)‖ ≤ ‖A‖ * ‖A^[k] v‖ := A.le_opNorm _
      _ ≤ β * (β ^ k * ‖v‖) := mul_le_mul hA ih (norm_nonneg _) hβ
      _ = _ := by ring

lemma neumann_sum_le (A : F →L[ℝ] F) {β : ℝ} (hβ : 0 ≤ β) (hA : ‖A‖ ≤ β) (v : F) (k : ℕ) :
    ‖v‖ ≤ ‖A^[k] v‖ + (∑ r ∈ range k, β ^ r) * ‖v - A v‖ := by
  induction k with
  | zero => simp
  | succ k ih =>
    have e : ‖A^[k] v‖ ≤ ‖A^[k + 1] v‖ + β ^ k * ‖v - A v‖ := by
      have h1 : A^[k] v = A^[k + 1] v + A^[k] (v - A v) := by
        rw [Function.iterate_succ_apply, iterate_map_sub]; abel
      calc ‖A^[k] v‖ = ‖A^[k + 1] v + A^[k] (v - A v)‖ := by rw [← h1]
        _ ≤ ‖A^[k + 1] v‖ + ‖A^[k] (v - A v)‖ := norm_add_le _ _
        _ ≤ _ := by linarith [norm_iter_le A hβ hA k (v - A v)]
    rw [sum_range_succ, add_mul]
    linarith

/-- If `A^m v = 0` then `‖v‖ ≤ (1+β)^{m-1}‖v − Av‖`. -/
lemma neumann_le (A : F →L[ℝ] F) {β : ℝ} (hβ : 0 ≤ β) (hA : ‖A‖ ≤ β) {v : F} {m : ℕ} (h : A^[m] v = 0) :
    ‖v‖ ≤ (1 + β) ^ (m - 1) * ‖v - A v‖ := by
  have h1 := neumann_sum_le A hβ hA v m
  rw [h, norm_zero, zero_add] at h1
  exact h1.trans (mul_le_mul_of_nonneg_right (geom_sum_le_one_add_pow hβ m) (norm_nonneg _))

end Neumann

section Smooth

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] {N : ℕ}

lemma contDiff_step (D : Frozen.Data F N) (A B : F →L[ℝ] F) :
    ContDiff ℝ 3 (fun q : Frozen.Par N × F => A q.2 - B (D.gradΩ q.1 (A q.2))) := by
  have h1 : ContDiff ℝ 3 (fun q : Frozen.Par N × F => A q.2) := A.contDiff.comp contDiff_snd
  exact h1.sub (B.contDiff.comp (D.contDiff_gradΩ.comp (contDiff_fst.prodMk h1)))

/-- Iterates of the update map are `C³` in `θ`. -/
lemma contDiff_iter (D : Frozen.Data F N) (A B : F →L[ℝ] F) (k : ℕ) :
    ContDiff ℝ 3 (fun θ : Frozen.Par N => (fun x => A x - B (D.gradΩ θ (A x)))^[k] 0) := by
  induction k with
  | zero => exact contDiff_const
  | succ k ih =>
    simp_rw [Function.iterate_succ_apply']
    exact (contDiff_step D A B).comp (contDiff_id.prodMk ih)

end Smooth

/-! ### Causal primal–dual data -/

variable {N : ℕ}

/-- The update map `T_θ(x) = Πx − J∇Ω_θ(Πx)`. -/
noncomputable def Tm (Y : Lay I) (D : Frozen.Data (EuclideanSpace ℝ I) N) (θ : Frozen.Par N) (x : E) : E :=
  Y.Pr x - Y.Js (D.gradΩ θ (Y.Pr x))

/-- Causal primal–dual data (see the module docstring). -/
structure CData (Y : Lay I) (D : Frozen.Data (EuclideanSpace ℝ I) N) : Prop where
  /-- The couplings pair primal with dual variables. -/
  sM : ∀ c x, Y.Pr (D.M c x) + D.M c (Y.Pr x) = D.M c x
  sS : ∀ x, Y.Pr (D.S0 x) + D.S0 (Y.Pr x) = D.S0 x
  /-- The sources act on dual variables. -/
  nd : ∀ c, Y.Pr (D.nv c) = 0
  /-- At primal points `∇f` has no primal components. -/
  gp : ∀ x, Y.Pr (D.gf (Y.Pr x)) = 0
  /-- At primal points `∇²f` maps primal to dual and dual to primal vectors. -/
  sw : ∀ x v, fderiv ℝ D.gf (Y.Pr x) v - Y.Pr (fderiv ℝ D.gf (Y.Pr x) v) = fderiv ℝ D.gf (Y.Pr x) (Y.Pr v)
  caus : ∀ θ, Y.Caus (Tm Y D θ)

namespace CData

variable {Y : Lay I} {D : Frozen.Data (EuclideanSpace ℝ I) N} (C : CData Y D)

include C

lemma grad_primal (θ : Frozen.Par N) (x : E) : Y.Pr (D.gradΩ θ (Y.Pr x)) = 0 := by
  have hM : ∀ c, Y.Pr (D.M c (Y.Pr x)) = 0 := fun c => by
    have h := C.sM c (Y.Pr x)
    rw [Y.Pr_Pr] at h
    exact add_eq_right.1 h
  have hS : Y.Pr (D.S0 (Y.Pr x)) = 0 := by
    have h := C.sS (Y.Pr x)
    rw [Y.Pr_Pr] at h
    exact add_eq_right.1 h
  simp only [Frozen.Data.gradΩ, map_add, map_sum, map_smul, hM, C.nd, C.gp x, smul_zero, sum_const_zero, hS,
    add_zero]

lemma Pr_T (θ : Frozen.Par N) (x : E) : Y.Pr (Tm Y D θ x) = Tm Y D θ x := by
  rw [Tm, map_sub, Y.Pr_Pr, Y.Pr_Js, C.grad_primal, sub_zero]

/-- The stationary point. -/
noncomputable def X (_ : CData Y D) (θ : Frozen.Par N) : E := (Tm Y D θ)^[Y.m] 0

/-- **`lem:causal`, the forward recursion.** -/
lemma T_X (θ : Frozen.Par N) : Tm Y D θ (C.X θ) = C.X θ := (C.caus θ).fix

/-- **`lem:causal`: the dual components vanish.** -/
lemma X_dual (θ : Frozen.Par N) : Y.Pr (C.X θ) = C.X θ := by
  rw [← C.T_X θ, C.Pr_T]

lemma gradΩ_X (θ : Frozen.Par N) : D.gradΩ θ (C.X θ) = 0 := by
  have h := C.T_X θ
  rw [Tm, C.X_dual, sub_eq_self] at h
  rw [← Y.Js_Js (D.gradΩ θ (C.X θ)), h, map_zero]

/-! ### The Hessian -/

lemma fderiv_swap (x v : E) :
    fderiv ℝ D.gf (Y.Pr x) v - Y.Pr (fderiv ℝ D.gf (Y.Pr x) v) = fderiv ℝ D.gf (Y.Pr x) (Y.Pr v) :=
  C.sw x v

/-- **`lem:causal`, block form of the Hessian** at primal points: `H = [[0, B], [Bᵀ, 0]]`. -/
lemma Hop_swap (θ : Frozen.Par N) (x v : E) :
    D.Hop θ (Y.Pr x) v - Y.Pr (D.Hop θ (Y.Pr x) v) = D.Hop θ (Y.Pr x) (Y.Pr v) := by
  have hM : ∀ c, D.M c v - Y.Pr (D.M c v) = D.M c (Y.Pr v) := fun c =>
    sub_eq_of_eq_add' (C.sM c v).symm
  have hS : D.S0 v - Y.Pr (D.S0 v) = D.S0 (Y.Pr v) := sub_eq_of_eq_add' (C.sS v).symm
  simp only [Frozen.Data.Hop_apply, map_add, map_sum, map_smul, ← hM, ← hS, ← C.fderiv_swap x v,
    smul_sub, sum_sub_distrib]
  abel

lemma hess_swap (θ : Frozen.Par N) (v : E) :
    D.Hop θ (C.X θ) v - Y.Pr (D.Hop θ (C.X θ) v) = D.Hop θ (C.X θ) (Y.Pr v) := by
  have := C.Hop_swap θ (C.X θ) v
  rwa [C.X_dual] at this

omit C in
lemma hasFDerivAt_T (θ : Frozen.Par N) (x : E) :
    HasFDerivAt (Tm Y D θ) (Y.Pr - Y.Js.comp ((D.Hop θ (Y.Pr x)).comp Y.Pr)) x :=
  Y.Pr.hasFDerivAt.sub (Y.Js.hasFDerivAt.comp x ((D.hasFDerivAt_gradΩ θ (Y.Pr x)).comp x Y.Pr.hasFDerivAt))

omit C in
/-- `N = DT_θ`. -/
noncomputable def Nd (Y : Lay I) (D : Frozen.Data (EuclideanSpace ℝ I) N) (θ : Frozen.Par N) (x : E) : E →L[ℝ] E :=
  Y.Pr - Y.Js.comp ((D.Hop θ (Y.Pr x)).comp Y.Pr)

omit C in
lemma Nd_apply (θ : Frozen.Par N) (x v : E) :
    Nd Y D θ x v = Y.Pr v - Y.Js (D.Hop θ (Y.Pr x) (Y.Pr v)) := rfl

lemma caus_N (θ : Frozen.Par N) (x : E) : Y.Caus (Nd Y D θ x) := by
  have h := (C.caus θ).deriv_caus (hasFDerivAt_T (Y := Y) (D := D) θ x).differentiableAt
  rwa [(hasFDerivAt_T (Y := Y) (D := D) θ x).fderiv] at h

/-- **`N` is nilpotent.** -/
lemma N_nil (θ : Frozen.Par N) (x v : E) : (Nd Y D θ x)^[Y.m] v = 0 := by
  rw [(C.caus_N θ x).iter_eq v 0]
  exact Function.iterate_fixed (map_zero _) _

omit C in
/-- `β_θ = 1 + c₂ + |a|‖𝒳(g)‖ + b²‖𝒮₀‖`. -/
noncomputable def βb (D : Frozen.Data (EuclideanSpace ℝ I) N) (c₂ : ℝ) (θ : Frozen.Par N) : ℝ :=
  1 + c₂ + |θ.1| * ‖∑ c, θ.2.2 c • D.M c‖ + θ.2.1 ^ 2 * ‖D.S0‖

omit C in
lemma Hop_le {c₂ : ℝ} (hc : ∀ x, ‖fderiv ℝ D.gf (Y.Pr x)‖ ≤ c₂) (θ : Frozen.Par N) (x : E) :
    ‖D.Hop θ (Y.Pr x)‖ ≤ βb D c₂ θ - 1 := by
  have e : ∑ c, (θ.1 * θ.2.2 c) • D.M c = θ.1 • ∑ c, θ.2.2 c • D.M c := by
    rw [smul_sum]; simp_rw [mul_smul]
  unfold Frozen.Data.Hop βb
  rw [e]
  refine (norm_add_le _ _).trans ((add_le_add_left (norm_add_le _ _) _).trans ?_)
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg θ.2.1)]
  linarith [hc x]

omit C in
lemma one_le_βb {c₂ : ℝ} (h0 : 0 ≤ c₂) (θ : Frozen.Par N) : 1 ≤ βb D c₂ θ := by
  unfold βb
  have : 0 ≤ |θ.1| * ‖∑ c, θ.2.2 c • D.M c‖ := by positivity
  have : 0 ≤ θ.2.1 ^ 2 * ‖D.S0‖ := by positivity
  linarith

omit C in
lemma norm_N_le {c₂ : ℝ} (hc : ∀ x, ‖fderiv ℝ D.gf (Y.Pr x)‖ ≤ c₂) (θ : Frozen.Par N) (x : E) :
    ‖Nd Y D θ x‖ ≤ βb D c₂ θ := by
  have hH := Hop_le hc θ x
  have h0 : 0 ≤ βb D c₂ θ := by linarith [norm_nonneg (D.Hop θ (Y.Pr x))]
  refine ContinuousLinearMap.opNorm_le_bound _ h0 fun v => ?_
  rw [Nd_apply]
  have h1 := Y.norm_Pr_le v
  have h2 := (D.Hop θ (Y.Pr x)).le_opNorm (Y.Pr v)
  have h3 : ‖D.Hop θ (Y.Pr x)‖ * ‖Y.Pr v‖ ≤ (βb D c₂ θ - 1) * ‖v‖ :=
    mul_le_mul hH h1 (norm_nonneg _) ((norm_nonneg _).trans hH)
  calc _ ≤ ‖Y.Pr v‖ + ‖Y.Js (D.Hop θ (Y.Pr x) (Y.Pr v))‖ := norm_sub_le _ _
    _ ≤ ‖v‖ + (βb D c₂ θ - 1) * ‖v‖ := by rw [Y.norm_Js]; linarith
    _ = _ := by ring

/-- `κ_θ = (1 + β_θ)^{m-1}`. -/
noncomputable def κb (Y : Lay I) (D : Frozen.Data (EuclideanSpace ℝ I) N) (c₂ : ℝ) (θ : Frozen.Par N) : ℝ :=
  (1 + βb D c₂ θ) ^ (Y.m - 1)

/-- **`lem:causal`: `‖H⁻¹‖ ≤ (1 + β)^{m-1}`.** -/
theorem norm_le_Hop {c₂ : ℝ} (h0 : 0 ≤ c₂) (hc : ∀ x, ‖fderiv ℝ D.gf (Y.Pr x)‖ ≤ c₂) (θ : Frozen.Par N)
    (y : E) : ‖y‖ ≤ κb Y D c₂ θ * ‖D.Hop θ (C.X θ) y‖ := by
  set k := κb Y D c₂ θ with hk
  set H := D.Hop θ (C.X θ) with hH
  set A := Nd Y D θ (C.X θ) with hA
  have hβ0 : 0 ≤ βb D c₂ θ := zero_le_one.trans (one_le_βb h0 θ)
  have hk0 : 0 ≤ k := by rw [hk, κb]; positivity
  have hAn : ‖A‖ ≤ βb D c₂ θ := norm_N_le hc θ _
  have hAv : ∀ v, A v = Y.Pr v - Y.Js (H (Y.Pr v)) := fun v => by
    rw [hA, Nd_apply, C.X_dual]
  have hB : ∀ v, ‖v‖ ≤ k * ‖v - A v‖ := fun v => neumann_le A hβ0 hAn (C.N_nil θ _ v)
  -- primal part
  have hp : ∀ v, Y.Pr v = v → ‖v‖ ≤ k * ‖H v‖ := fun v hv => by
    have h := hB v
    rwa [hAv, hv, sub_sub_cancel, Y.norm_Js] at h
  -- dual part
  have hinj : Function.Injective ((ContinuousLinearMap.id ℝ E - A : E →L[ℝ] E) : E →ₗ[ℝ] E) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv
    have h := hB v
    have hv' : v - A v = 0 := hv
    rw [hv', norm_zero, mul_zero] at h
    exact norm_le_zero_iff.1 h
  have hd : ∀ v, Y.Pr v = 0 → ‖v‖ ≤ k * ‖H v‖ := fun v hv => by
    obtain ⟨z, hz⟩ := (LinearMap.injective_iff_surjective.1 hinj) (Y.Js v)
    have hz' : z - A z = Y.Js v := hz
    have hJ : Y.Pr (Y.Js v) = Y.Js v := by rw [Y.Pr_Js, hv, sub_zero]
    have hAp : Y.Pr (A z) = A z := by
      have h0 : Y.Pr (H (Y.Pr z)) = 0 := by
        have h := C.hess_swap θ z
        rw [hH, ← h, map_sub, Y.Pr_Pr, sub_self]
      rw [hAv, map_sub, Y.Pr_Pr, Y.Pr_Js, h0, sub_zero]
    have hzp : Y.Pr z = z := by
      have e : z = Y.Js v + A z := by rw [← hz']; abel
      rw [e, map_add, hJ, hAp]
    have hHz : H z = v := by
      rw [hAv, hzp, sub_sub_cancel] at hz'
      rw [← Y.Js_Js (H z), hz', Y.Js_Js]
    have hzn := hp z hzp
    rw [hHz] at hzn
    have e : ‖v‖ ^ 2 = ⟪H v, z⟫ := by
      rw [D.Hop_sym, hHz, real_inner_self_eq_norm_sq]
    have h1 := real_inner_le_norm (H v) z
    rcases (norm_nonneg v).lt_or_eq with hv0 | hv0
    · have h2 : ‖v‖ * ‖v‖ ≤ (k * ‖H v‖) * ‖v‖ := by
        nlinarith [mul_le_mul_of_nonneg_left hzn (norm_nonneg (H v))]
      exact le_of_mul_le_mul_right h2 hv0
    · rw [← hv0]; positivity
  -- both parts
  have hpy := hp (Y.Pr y) (Y.Pr_Pr y)
  have hdy := hd (y - Y.Pr y) (by rw [map_sub, Y.Pr_Pr, sub_self])
  have e1 : H (Y.Pr y) = H y - Y.Pr (H y) := (C.hess_swap θ y).symm
  have e2 : H (y - Y.Pr y) = Y.Pr (H y) := by rw [map_sub, e1]; abel
  rw [e1] at hpy
  rw [e2] at hdy
  have q1 := Y.pyth y
  have q2 := Y.pyth (H y)
  have s1 := pow_le_pow_left₀ (norm_nonneg _) hpy 2
  have s2 := pow_le_pow_left₀ (norm_nonneg _) hdy 2
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_
  rw [mul_pow] at s1 s2 ⊢
  rw [q1, q2]
  nlinarith

/-- **`lem:causal`: `Ω_θ` has exactly one stationary point with vanishing duals.** -/
theorem stat_iff (θ : Frozen.Par N) {x : E} (hx : Y.Pr x = x) : D.gradΩ θ x = 0 ↔ x = C.X θ := by
  refine ⟨fun h => ?_, fun h => h ▸ C.gradΩ_X θ⟩
  have h1 : D.gradΩ θ (Y.Pr x) = 0 := by rw [hx, h]
  have h2 : Y.Pr x = C.X θ := (C.caus θ).fix_unique (by
    show Y.Pr (Y.Pr x) - Y.Js (D.gradΩ θ (Y.Pr (Y.Pr x))) = Y.Pr x
    rw [Y.Pr_Pr, h1, map_zero, sub_zero])
  rw [← hx, h2]

include C in
/-- **`lem:causal`: if `f` is linear in the duals, `Ω_θ` has exactly one stationary point.** -/
theorem stat_iff_lin {c₂ : ℝ} (h0 : 0 ≤ c₂) (hc : ∀ x, ‖fderiv ℝ D.gf (Y.Pr x)‖ ≤ c₂) (θ : Frozen.Par N)
    (hgl : ∀ x, D.gf x - Y.Pr (D.gf x) = D.gf (Y.Pr x))
    (hlin : ∀ x y, Y.Pr y = 0 → D.gf (Y.Pr x + y) = D.gf (Y.Pr x) + fderiv ℝ D.gf (Y.Pr x) y) (x : E) :
    D.gradΩ θ x = 0 ↔ x = C.X θ := by
  refine ⟨fun h => ?_, fun h => h ▸ C.gradΩ_X θ⟩
  have hgd : D.gradΩ θ x - Y.Pr (D.gradΩ θ x) = D.gradΩ θ (Y.Pr x) := by
    have hM : ∀ c, D.M c x - Y.Pr (D.M c x) = D.M c (Y.Pr x) := fun c =>
      sub_eq_of_eq_add' (C.sM c x).symm
    have hS : D.S0 x - Y.Pr (D.S0 x) = D.S0 (Y.Pr x) := sub_eq_of_eq_add' (C.sS x).symm
    simp only [Frozen.Data.gradΩ, map_add, map_sum, map_smul, C.nd, smul_zero, sum_const_zero,
      ← hM, ← hS, ← hgl x, smul_sub, sum_sub_distrib]
    abel
  have h1 : D.gradΩ θ (Y.Pr x) = 0 := by rw [← hgd, h, map_zero, sub_zero]
  have h2 : Y.Pr x = C.X θ := (C.stat_iff θ (Y.Pr_Pr x)).1 h1
  set y := x - Y.Pr x
  have hy : Y.Pr y = 0 := by simp only [y]; rw [map_sub, Y.Pr_Pr, sub_self]
  have hx : x = Y.Pr x + y := by simp only [y]; abel
  have h3 : D.gradΩ θ (Y.Pr x + y) = D.gradΩ θ (Y.Pr x) + D.Hop θ (Y.Pr x) y := by
    simp only [Frozen.Data.gradΩ, Frozen.Data.Hop_apply, hlin x y hy, map_add, smul_add, sum_add_distrib]
    abel
  rw [← hx, h, h1, zero_add, h2] at h3
  have h4 := C.norm_le_Hop h0 hc θ y
  rw [← h3, norm_zero, mul_zero] at h4
  rw [hx, norm_le_zero_iff.1 h4, add_zero, h2]

/-! ### Growth and regularity -/

omit C in
lemma T_lip {c₂ : ℝ} (hc : ∀ x, ‖fderiv ℝ D.gf (Y.Pr x)‖ ≤ c₂) (θ : Frozen.Par N) (x y : E) :
    ‖Tm Y D θ x - Tm Y D θ y‖ ≤ βb D c₂ θ * ‖x - y‖ :=
  convex_univ.norm_image_sub_le_of_norm_hasFDerivWithin_le
    (f' := fun x => Nd Y D θ x) (fun z _ => (hasFDerivAt_T θ z).hasFDerivWithinAt)
    (fun z _ => norm_N_le hc θ z) (Set.mem_univ y) (Set.mem_univ x)

/-- **`‖x_θ‖ ≤ (1 + β_θ)^{m-1}‖∇Ω_θ(0)‖`.** -/
theorem norm_X_le {c₂ : ℝ} (h0 : 0 ≤ c₂) (hc : ∀ x, ‖fderiv ℝ D.gf (Y.Pr x)‖ ≤ c₂) (θ : Frozen.Par N) :
    ‖C.X θ‖ ≤ κb Y D c₂ θ * ‖D.gradΩ θ 0‖ := by
  have hβ0 : 0 ≤ βb D c₂ θ := zero_le_one.trans (one_le_βb h0 θ)
  have hT0 : ‖Tm Y D θ 0‖ = ‖D.gradΩ θ 0‖ := by
    rw [Tm, map_zero, zero_sub, norm_neg, Y.norm_Js]
  have h : ∀ k, ‖(Tm Y D θ)^[k] 0‖ ≤ (∑ r ∈ range k, βb D c₂ θ ^ r) * ‖D.gradΩ θ 0‖ := fun k => by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply', sum_range_succ', pow_zero]
      have h1 := T_lip hc θ ((Tm Y D θ)^[k] 0) 0
      rw [sub_zero] at h1
      have h2 := norm_le_norm_add_norm_sub' (Tm Y D θ ((Tm Y D θ)^[k] 0)) (Tm Y D θ 0)
      have h3 := mul_le_mul_of_nonneg_left ih hβ0
      have e : ∑ r ∈ range k, βb D c₂ θ ^ (r + 1) = βb D c₂ θ * ∑ r ∈ range k, βb D c₂ θ ^ r := by
        rw [mul_sum]; exact sum_congr rfl fun r _ => by ring
      rw [e, add_mul, one_mul, mul_assoc]
      linarith
  exact (h Y.m).trans (mul_le_mul_of_nonneg_right (geom_sum_le_one_add_pow hβ0 _) (norm_nonneg _))

/-- **`x_θ` is `C³` in `θ`.** -/
lemma contDiff_X : ContDiff ℝ 3 C.X := contDiff_iter D Y.Pr Y.Js Y.m

omit C in
lemma abs_g_le (c : Fin (N + 1)) (θ : Frozen.Par N) : |θ.2.2 c| ≤ ‖θ‖ :=
  (norm_le_pi_norm θ.2.2 c).trans ((norm_snd_le θ.2).trans (norm_snd_le θ))

omit C in
lemma pg_g (c : Fin (N + 1)) : PolyGrowth (fun θ : Frozen.Par N => |θ.2.2 c|) :=
  polyGrowth_of_abs_le_norm fun θ => by rw [abs_abs]; exact abs_g_le c θ

omit C in
lemma pg_a : PolyGrowth (fun θ : Frozen.Par N => |θ.1|) :=
  polyGrowth_of_abs_le_norm fun θ => by rw [abs_abs]; exact norm_fst_le θ

omit C in
lemma pg_b : PolyGrowth (fun θ : Frozen.Par N => |θ.2.1|) :=
  polyGrowth_of_abs_le_norm fun θ => by rw [abs_abs]; exact (norm_fst_le θ.2).trans (norm_snd_le θ)

omit C in
lemma cont_βb (c₂ : ℝ) : Continuous (βb D c₂) := by
  unfold βb
  have h : Continuous fun θ : Frozen.Par N => ∑ c, θ.2.2 c • D.M c :=
    continuous_finsetSum _ fun c _ => ((continuous_apply c).comp continuous_snd.snd).smul continuous_const
  exact ((continuous_const.add (continuous_fst.abs.mul h.norm))).add
    ((continuous_snd.fst.pow 2).mul continuous_const)

omit C in
lemma pg_βb (c₂ : ℝ) : PolyGrowth (βb D c₂) := by
  have hX : PolyGrowth (fun θ : Frozen.Par N => ‖∑ c, θ.2.2 c • D.M c‖) := by
    refine (PolyGrowth.sum univ fun c => (pg_g c).mul (polyGrowth_const ‖D.M c‖)).of_le fun θ => ?_
    rw [abs_of_nonneg (norm_nonneg _)]
    refine (norm_sum_le _ _).trans (sum_le_sum fun c _ => ?_)
    rw [norm_smul, Real.norm_eq_abs]
  have hb : PolyGrowth (fun θ : Frozen.Par N => θ.2.1 ^ 2) := by
    simpa [sq_abs] using (pg_b (N := N)).pow 2
  exact (((polyGrowth_const (1 + c₂))).add (pg_a.mul hX)).add (hb.mul (polyGrowth_const _))

omit C in
lemma cont_κb (c₂ : ℝ) : Continuous (κb Y D c₂) := (continuous_const.add (cont_βb c₂)).pow _

omit C in
lemma pg_κb (c₂ : ℝ) : PolyGrowth (κb Y D c₂) := ((polyGrowth_const 1).add (pg_βb c₂)).pow _

omit C in
/-- `∇Ω_θ(0) = b ψ(g) + ∇f(0)`. -/
lemma gradΩ_zero (θ : Frozen.Par N) :
    D.gradΩ θ 0 = θ.2.1 • (∑ c, θ.2.2 c • D.nv c) + D.gf 0 := by
  simp only [Frozen.Data.gradΩ, map_zero, smul_zero, sum_const_zero, zero_add, add_zero, smul_sum, mul_smul]

omit C in
lemma pg_grad0 : PolyGrowth (fun θ : Frozen.Par N => ‖D.gradΩ θ 0‖) := by
  have hX : PolyGrowth (fun θ : Frozen.Par N => ∑ c, |θ.2.2 c| * ‖D.nv c‖) :=
    PolyGrowth.sum univ fun c => (pg_g c).mul (polyGrowth_const _)
  refine ((pg_b.mul hX).add (polyGrowth_const ‖D.gf 0‖)).of_le fun θ => ?_
  rw [abs_of_nonneg (norm_nonneg _), gradΩ_zero]
  refine (norm_add_le _ _).trans (add_le_add_left ?_ _)
  rw [norm_smul, Real.norm_eq_abs]
  refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (sum_le_sum fun c _ => ?_)) (abs_nonneg _)
  rw [norm_smul, Real.norm_eq_abs]

/-- **Causal primal–dual data are a `Frozen.Core`.** -/
noncomputable def core {c₂ : ℝ} (h0 : 0 ≤ c₂) (hc : ∀ x, ‖fderiv ℝ D.gf (Y.Pr x)‖ ≤ c₂) :
    Frozen.Core E N where
  toData := D
  X := C.X
  contDiff_X := C.contDiff_X
  gradΩ_X := C.gradΩ_X
  pgX := ((pg_κb c₂).mul pg_grad0).of_le fun θ => by
    rw [abs_of_nonneg (norm_nonneg _)]; exact C.norm_X_le h0 hc θ
  κb := κb Y D c₂
  κb_nonneg θ := by
    have := one_le_βb (D := D) h0 θ
    unfold κb; positivity
  κb_cont := cont_κb c₂
  pgκ := pg_κb c₂
  norm_le_Hop := C.norm_le_Hop h0 hc

end CData

end FrozenCGMT.MSR
