/-
**Gradient descent as an MSR action** (`sec:msr`, `def:causal`, `lem:causal`).

* `Lay.row`: a row function `Σ (dual)·(primal) + ⟨c, ·⟩ + Σ_t y_{d t} φ_t(y_{p t})`. If `p t` comes strictly before `d t`,
  the row is causal (`Lay.row_ok`).
* `gdCols M`: the columns `(t, U), (t, Z), (t, Zh), (t, V)` for `t ≤ M`.
  On an `L`-row they are `ũ_t, z_t, ẑ_t, û_t` (the ones with `t = M` are padding).
  On an `R`-row, `(t, Zh)` is `w_t`, and `(t, U)` is `ŵ_{t+1}` (`ŵ_0` for `t = M`). `Z` and `V` are padding.
  The coupled columns are `(t, U)` and `(t, Zh)` with `t < M`, so `k = 2M` as in the paper, and there are `3M + 1` levels.
* `GD`: the data of gradient descent. `GD.prob`: the MSR problem.
* `GD.dual_zero`, `GD.rec_z`, `GD.rec_u`, `GD.rec_w0`, `GD.rec_w`: **the recursion of `lem:causal`**, for every `θ`.
* `GD.traj`: gradient descent. `GD.X_one`: **at `s = 1` the stationary point is the gradient descent trajectory.**
-/
import FrozenCGMT.MSR.Moments

open Matrix Finset RealInnerProductSpace FrozenCGMT.Gauss MeasureTheory WithLp

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000

namespace FrozenCGMT.MSR

open FrozenCGMT.Bridge

/-! ### Rows with bilinear part `Js` -/

section Row

variable {K τ : Type*} [Fintype K] [Fintype τ] [DecidableEq K]

lemma Lay.Js_symm (Y : Lay K) (v w : EuclideanSpace ℝ K) : ⟪Y.Js v, w⟫ = ⟪v, Y.Js w⟫ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Lay.Js_apply]
  let e : Equiv.Perm K := ⟨Y.pr, Y.pr, Y.pr_pr, Y.pr_pr⟩
  rw [← Equiv.sum_comp e]
  refine sum_congr rfl fun i _ => ?_
  show w (Y.pr i) * (Y.ε (Y.pr i) * v (Y.pr (Y.pr i))) = _
  rw [Y.pr_pr, Y.ε_pr]; ring

/-- The row function (see the module docstring). -/
noncomputable def Lay.row (Y : Lay K) (c : EuclideanSpace ℝ K) (φ : τ → ℝ → ℝ) (p d : τ → K)
    (hφ : ∀ t, ContDiff ℝ 4 (φ t)) : RowN K τ where
  B := Y.Js
  c := c
  φ := φ
  p := p
  d := d
  symB := Y.Js_symm
  hφ := hφ

/-- The coordinates of a row gradient. -/
lemma RowN.gr_apply (R : RowN K τ) (y : EuclideanSpace ℝ K) (a : K) :
    R.gr y a = R.B y a + R.c a + ∑ t, ((if a = R.d t then R.φ t (y (R.p t)) else 0) +
      y (R.d t) * R.D 1 t (y (R.p t)) * (if a = R.p t then 1 else 0)) := by
  have h0 : ∀ t, R.D 0 t = R.φ t := fun t => iteratedDeriv_zero
  simp only [RowN.gr, PiLp.add_apply, WithLp.ofLp_sum, Finset.sum_apply, el, PiLp.smul_apply, smul_eq_mul, ev_apply,
    co_apply, h0]
  congr 1
  refine sum_congr rfl fun t _ => ?_
  split_ifs <;> ring

/-- At a primal point, only the dual coordinates `d t` see `φ`. -/
lemma RowN.gr_apply' (R : RowN K τ) {y : EuclideanSpace ℝ K} (hy : ∀ t, y (R.d t) = 0) (a : K) :
    R.gr y a = R.B y a + R.c a + ∑ t, if a = R.d t then R.φ t (y (R.p t)) else 0 := by
  rw [R.gr_apply]
  congr 1
  exact sum_congr rfl fun t _ => by rw [hy t]; ring

/-- **A row is causal if every `φ_t` maps a primal column to a strictly later equation.** -/
theorem Lay.row_ok (Y : Lay K) {c : EuclideanSpace ℝ K} {φ : τ → ℝ → ℝ} {p d : τ → K}
    (hφ : ∀ t, ContDiff ℝ 4 (φ t)) (hp : ∀ t, Y.prim (p t) = true) (hd : ∀ t, Y.prim (d t) = false)
    (hc : Y.Pr c = 0) (hl : ∀ t, Y.lev (p t) < Y.lev (d t)) : (Y.row c φ p d hφ).Ok Y where
  hp := hp
  hd := hd
  hc := hc
  hB x := by
    show Y.Pr (Y.Js x) + Y.Js (Y.Pr x) = Y.Js x
    rw [Y.Pr_Js, map_sub]; abel
  caus := by
    intro q x y hxy i hi
    have h0 : ∀ (z : EuclideanSpace ℝ K) t, Y.Pr z (d t) = 0 := fun z t => by simp [Lay.Pr_apply, hd t]
    have e : ∀ z : EuclideanSpace ℝ K, (Y.Pr z - Y.Js ((Y.row c φ p d hφ).gr (Y.Pr z))) i =
        -(Y.ε i * (c (Y.pr i) + ∑ t, if Y.pr i = d t then φ t (Y.Pr z (p t)) else 0)) := fun z => by
      rw [PiLp.sub_apply, Lay.Js_apply, RowN.gr_apply' _ (h0 z)]
      have h1 : Y.ε i * Y.Js (Y.Pr z) (Y.pr i) = Y.Pr z i := by
        rw [← Lay.Js_apply, Y.Js_Js]
      show _ - Y.ε i * (Y.Js (Y.Pr z) (Y.pr i) + c (Y.pr i) +
        ∑ t, if Y.pr i = d t then φ t (Y.Pr z (p t)) else 0) = _
      linear_combination -h1
    show (Y.Pr x - Y.Js ((Y.row c φ p d hφ).gr (Y.Pr x))) i = (Y.Pr y - Y.Js ((Y.row c φ p d hφ).gr (Y.Pr y))) i
    rw [e, e]
    congr 3
    refine sum_congr rfl fun t _ => ?_
    split_ifs with h
    · have hlt : Y.lev (p t) < q := by
        have h1 := hl t
        rw [← h, Y.lev_pr] at h1
        omega
      rw [Lay.Pr_apply, Lay.Pr_apply, hxy _ hlt]
    · rfl

lemma Lay.norm_Js_le (Y : Lay K) : ‖Y.Js‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by rw [Y.norm_Js, one_mul]

end Row

/-! ### The gradient of `Ω_θ` in coordinates -/

namespace MProb

variable {ι κ K τ : Type*} [Fintype ι] [Fintype κ] [Fintype K] [Fintype τ]
  [DecidableEq ι] [DecidableEq κ] [DecidableEq K]

/-- The data matrix `X = p^{-1/2}G`. -/
noncomputable def Xm (g : Fin (NC ι κ K + 1) → ℝ) (i : ι) (j : κ) : ℝ :=
  (Real.sqrt (Fintype.card κ))⁻¹ * gX g (i, j)

variable (P : MProb ι κ K τ)

lemma sumM_apply (g : Fin (NC ι κ K + 1) → ℝ) (z : EuclideanSpace ℝ ((ι ⊕ κ) × K)) (r : ι ⊕ κ) (a : K) :
    (∑ c, g c • P.Mc c) z (r, a) = ∑ i, ∑ j, gX g (i, j) *
      (if a ∈ P.S.A then (Real.sqrt (Fintype.card κ))⁻¹ * (if r = Sum.inl i then z (Sum.inr j, a) else
        if r = Sum.inr j then z (Sum.inl i, a) else 0) else 0) := by
  rw [ContinuousLinearMap.sum_apply, WithLp.ofLp_sum, Finset.sum_apply, ← eC.symm.sum_comp,
    Fintype.sum_sum_type, Fintype.sum_prod_type]
  have h0 : ∀ l, ((g (eC.symm (Sum.inr l)) • P.Mc (eC.symm (Sum.inr l))) z) (r, a) = 0 := fun l => by
    simp [Mc]
  simp only [h0, sum_const_zero, add_zero]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [ContinuousLinearMap.smul_apply, PiLp.smul_apply, smul_eq_mul]
  congr 1
  simp only [Mc, Equiv.apply_symm_apply, Sum.elim_inl]
  exact EP_apply _ _ _ _ _ _ _

lemma sumM_L (g : Fin (NC ι κ K + 1) → ℝ) (z : EuclideanSpace ℝ ((ι ⊕ κ) × K)) (i : ι) (a : K) :
    (∑ c, g c • P.Mc c) z (Sum.inl i, a) = if a ∈ P.S.A then ∑ j, Xm g i j * z (Sum.inr j, a) else 0 := by
  rw [sumM_apply]
  by_cases ha : a ∈ P.S.A
  · simp only [ha, if_true, Sum.inl.injEq, reduceCtorEq, if_false]
    rw [sum_eq_single i (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
    exact sum_congr rfl fun j _ => by simp [Xm]; ring
  · simp [ha]

lemma sumM_R (g : Fin (NC ι κ K + 1) → ℝ) (z : EuclideanSpace ℝ ((ι ⊕ κ) × K)) (j : κ) (a : K) :
    (∑ c, g c • P.Mc c) z (Sum.inr j, a) = if a ∈ P.S.A then ∑ i, Xm g i j * z (Sum.inl i, a) else 0 := by
  rw [sumM_apply]
  by_cases ha : a ∈ P.S.A
  · simp only [ha, if_true, Sum.inr.injEq, reduceCtorEq, if_false]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_eq_single j (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
    simp [Xm]; ring
  · simp [ha]

/-- The frozen Gaussian field `ψ`. -/
noncomputable def psi (g : Fin (NC ι κ K + 1) → ℝ) (r : ι ⊕ κ) (a : K) : ℝ := (∑ c, g c • P.nc c) (r, a)

/-- **`∇Ω_θ` in coordinates**, for `θ = (σ, ρ, g)`. -/
lemma grad_apply (σ ρ : ℝ) (g : Fin (NC ι κ K + 1) → ℝ) (z : EuclideanSpace ℝ ((ι ⊕ κ) × K)) (r : ι ⊕ κ) (a : K) :
    P.data.gradΩ (σ, ρ, g) z (r, a) = σ * (∑ c, g c • P.Mc c) z (r, a) + ρ * P.psi g r a +
      (P.rw r).gr (rowL r z) a - ρ ^ 2 * ∑ b, P.Ab r a b * z (r, b) := by
  have h1 : ∑ c, (σ * g c) • P.Mc c z = σ • (∑ c, g c • P.Mc c) z := by
    simp only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply, smul_sum, smul_smul]
  have h2 : ∑ c, (ρ * g c) • P.nc c = ρ • ∑ c, g c • P.nc c := by
    simp only [smul_sum, smul_smul]
  have h3 : P.base.gf z (r, a) = (P.rw r).gr (rowL r z) a := by
    rw [← rowL_apply, P.base.rowL_gf]; rfl
  show ((∑ c, (σ * g c) • P.Mc c z) + (∑ c, (ρ * g c) • P.nc c) + P.base.gf z + ρ ^ 2 • clm P.S0m z) (r, a) = _
  rw [h1, h2]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, h3, S0_apply, psi]
  ring

/-- The sources vanish off the coupled columns. -/
lemma wS_off (l : Option ((ι ⊕ κ) × K)) (r : ι ⊕ κ) {a : K} (ha : a ∉ P.S.A) : P.wS l (r, a) = 0 := by
  have h := congrFun (congrFun P.hw (r, a)) (r, a)
  have hL : P.V.QL a a = 0 := by
    by_contra hne; exact ha (P.V.sL a a hne).1
  have hR : P.V.QR a a = 0 := by
    by_contra hne; exact ha (P.V.sR a a hne).1
  have h0 : Est.bd (ι := ι) (κ := κ) P.V.QR
      (((Fintype.card ι : ℝ) / (Fintype.card κ : ℝ)) • P.V.QL) (r, a) (r, a) = 0 := by
    rcases r with i | j <;> simp [Est.bd, hL, hR]
  rw [h0, Matrix.sum_apply] at h
  simp only [vecMulVec_apply] at h
  exact mul_self_eq_zero.1
    ((sum_eq_zero_iff_of_nonneg fun l _ => mul_self_nonneg (P.wS l (r, a))).1 h l (mem_univ l))

lemma psi_off (g : Fin (NC ι κ K + 1) → ℝ) (r : ι ⊕ κ) {a : K} (ha : a ∉ P.S.A) : P.psi g r a = 0 := by
  unfold psi
  rw [WithLp.ofLp_sum, Finset.sum_apply]
  refine sum_eq_zero fun c _ => ?_
  rw [PiLp.smul_apply, smul_eq_mul]
  unfold nc
  rcases eC c with ij | l
  · simp
  · simp [P.wS_off l r ha]

lemma Ab_off (r : ι ⊕ κ) {a : K} (ha : a ∉ P.S.A) (b : K) : P.Ab r a b = 0 := by
  rcases r with i | j
  · by_contra hne; exact ha (P.V.cR a b hne).1
  · have : P.V.χL a b = 0 := by by_contra hne; exact ha (P.V.cL a b hne).1
    simp [Ab, this]

end MProb

/-! ### The columns -/

/-- The four fields of a time step. -/
inductive Fld | U | Z | Zh | V
  deriving DecidableEq, Fintype

open Fld

/-- The columns. -/
abbrev GK (M : ℕ) := Fin (M + 1) × Fld

/-- The `L`-rows: `ũ ↔ û` and `z ↔ ẑ`. -/
def gdL (M : ℕ) : Lay (GK M) where
  prim a := match a.2 with | U => true | Z => true | Zh => false | V => false
  pr a := (a.1, match a.2 with | U => V | Z => Zh | Zh => Z | V => U)
  ε _ := -1
  lev a := if a.1.val = M then 0 else match a.2 with
    | U => 3 * a.1.val + 2 | Z => 3 * a.1.val + 1 | Zh => 3 * a.1.val + 1 | V => 3 * a.1.val + 2
  m := 3 * M + 1
  pr_pr := by rintro ⟨t, f⟩; cases f <;> rfl
  prim_pr := by rintro ⟨t, f⟩; cases f <;> rfl
  hε _ := by norm_num
  ε_pr _ := rfl
  lev_pr := by rintro ⟨t, f⟩; cases f <;> rfl
  lev_lt := by
    rintro ⟨t, f⟩
    have := t.2
    cases f <;> dsimp only <;> split_ifs <;> omega

/-- The `R`-rows: `w_t ↔ ŵ_t`, where `ŵ_t` is the column `(t - 1, U)` (cyclically). -/
def gdR (M : ℕ) : Lay (GK M) where
  prim a := match a.2 with | U => false | Z => true | Zh => true | V => false
  pr a := match a.2 with | U => (a.1 + 1, Zh) | Z => (a.1, V) | Zh => (a.1 - 1, U) | V => (a.1, Z)
  ε _ := 1
  lev a := match a.2 with | U => 3 * (a.1 + 1).val | Z => 0 | Zh => 3 * a.1.val | V => 0
  m := 3 * M + 1
  pr_pr := by rintro ⟨t, f⟩; cases f <;> simp
  prim_pr := by rintro ⟨t, f⟩; cases f <;> rfl
  hε _ := by norm_num
  ε_pr _ := rfl
  lev_pr := by rintro ⟨t, f⟩; cases f <;> simp
  lev_lt := by
    rintro ⟨t, f⟩
    have := t.2
    have := (t + 1).2
    cases f <;> dsimp only <;> omega

/-- **The columns of gradient descent.** -/
def gdCols (M : ℕ) : Cols (GK M) where
  YL := gdL M
  YR := gdR M
  A := univ.filter fun a => a.1.val ≠ M ∧ (a.2 = U ∨ a.2 = Zh)
  hm := rfl
  opp := by
    rintro ⟨t, f⟩ h
    cases f <;> simp [gdL, gdR] at h ⊢
  caL := by
    rintro ⟨t, f⟩ h hp
    simp only [mem_filter, mem_univ, true_and] at h
    have ht := t.2
    have hs : t.val ≠ M → (t + 1).val = t.val + 1 := fun hne =>
      Fin.val_add_one_of_lt (Fin.lt_def.2 (by simp [Fin.val_last]; omega))
    have h1 := h.1
    cases f <;> simp [gdL, gdR, h1] at h hp ⊢
    rw [hs h1]; omega
  caR := by
    rintro ⟨t, f⟩ h hp
    simp only [mem_filter, mem_univ, true_and] at h
    cases f <;> simp [gdL, gdR, h.1] at h hp ⊢

lemma mem_U {M : ℕ} (t : Fin M) : ((t.castSucc, U) : GK M) ∈ (gdCols M).A := by
  have := t.2; simp [gdCols]; omega

lemma mem_Zh {M : ℕ} (t : Fin M) : ((t.castSucc, Zh) : GK M) ∈ (gdCols M).A := by
  have := t.2; simp [gdCols]; omega

/-! ### Gradient descent -/

/-- The data of gradient descent: `lp i = ℓ'(·; y_i)`, `rp = r'`, the step size `η` and the start `w₀`.
The hypotheses are bounds on the second to fourth derivatives of `ℓ` and `r`, and polynomial growth of the fifth. -/
structure GD (ι κ : Type*) where
  η : ℝ
  lp : ι → ℝ → ℝ
  rp : ℝ → ℝ
  w0 : κ → ℝ
  C : ℝ
  hlp : ∀ i, ContDiff ℝ 4 (lp i)
  hrp : ContDiff ℝ 4 rp
  bl : ∀ i, ∀ k ∈ ({1, 2, 3} : Finset ℕ), ∀ x, |iteratedDeriv k (lp i) x| ≤ C
  br : ∀ k ∈ ({1, 2, 3} : Finset ℕ), ∀ x, |iteratedDeriv k rp x| ≤ C
  gl : ∀ i, PolyGrowth (iteratedDeriv 4 (lp i))
  gr : PolyGrowth (iteratedDeriv 4 rp)

/-- The derivatives of `ηf(x) - bx`. -/
lemma iter_aff {f : ℝ → ℝ} (hf : ContDiff ℝ 4 f) (η b : ℝ) :
    (∀ x, iteratedDeriv 1 (fun x => η * f x - b * x) x = η * iteratedDeriv 1 f x - b) ∧
    ∀ k, k ≤ 2 → ∀ x, iteratedDeriv (k + 2) (fun x => η * f x - b * x) x = η * iteratedDeriv (k + 2) f x := by
  have hd : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hf' : ContDiff ℝ (3 + 1) f := hf
  have h3 : ContDiff ℝ 3 (deriv f) := (contDiff_succ_iff_deriv.1 hf').2.2
  have h3' : ContDiff ℝ (2 + 1) (deriv f) := h3
  have h2 : ContDiff ℝ 2 (deriv (deriv f)) := (contDiff_succ_iff_deriv.1 h3').2.2
  have e1 : deriv (fun x => η * f x - b * x) = fun x => η * deriv f x - b := by
    funext x
    have h := ((hd x).hasDerivAt.const_mul η).sub ((hasDerivAt_id x).const_mul b)
    rw [mul_one] at h
    exact h.deriv
  have e2 : deriv (fun x => η * deriv f x - b) = fun x => η * deriv (deriv f) x := by
    funext x
    exact ((((h3.differentiable (by norm_num)) x).hasDerivAt.const_mul η).sub_const b).deriv
  refine ⟨fun x => by rw [iteratedDeriv_one, iteratedDeriv_one, e1], fun k hk x => ?_⟩
  rw [iteratedDeriv_succ', iteratedDeriv_succ', e1, e2, iteratedDeriv_succ', iteratedDeriv_succ']
  exact iteratedDeriv_const_mul_field η _

namespace GD

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] {M : ℕ}

variable (G : GD ι κ)

/-- The row functions. On `L`: `φ = ηℓ'(·; y_i)`. On `R`: `φ = ηr' - id`, and the source is `-w₀` at `ŵ₀`. -/
noncomputable def rows (M : ℕ) (r : ι ⊕ κ) : RowN (GK M) (Fin M) :=
  Sum.elim
    (fun i => (gdL M).row 0 (fun _ x => G.η * G.lp i x - 0 * x) (fun t => (t.castSucc, Z)) (fun t => (t.castSucc, V))
      fun _ => ((contDiff_const.mul (G.hlp i)).sub (contDiff_const.mul contDiff_id)))
    (fun j => (gdR M).row (-(G.w0 j) • ev (Fin.last M, U)) (fun _ x => G.η * G.rp x - 1 * x)
      (fun t => (t.castSucc, Zh)) (fun t => (t.castSucc, U))
      fun _ => ((contDiff_const.mul G.hrp).sub (contDiff_const.mul contDiff_id))) r

omit [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] in
lemma rows_ok (r : ι ⊕ κ) : (G.rows M r).Ok ((gdCols M).side r) := by
  rcases r with i | j
  · refine Lay.row_ok _ _ (fun t => rfl) (fun t => rfl) (map_zero _) fun t => ?_
    have := t.2
    simp [gdL]
    split_ifs <;> omega
  · refine Lay.row_ok _ _ (fun t => rfl) (fun t => rfl) ?_ fun t => ?_
    · rw [map_smul, RowN.Pr_ev]; simp [gdCols, Cols.side, gdR]
    · simp [gdR]

omit [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] in
lemma bd_aff {f : ℝ → ℝ} (hf : ContDiff ℝ 4 f) {C : ℝ} (hb : ∀ k ∈ ({1, 2, 3} : Finset ℕ), ∀ x,
    |iteratedDeriv k f x| ≤ C) (hg : PolyGrowth (iteratedDeriv 4 f)) (η b : ℝ) (hb1 : |b| ≤ 1) :
    (∀ x, |iteratedDeriv 1 (fun x => η * f x - b * x) x| ≤ |η| * C + 1) ∧
    (∀ x, |iteratedDeriv 2 (fun x => η * f x - b * x) x| ≤ |η| * C) ∧
    (∀ x, |iteratedDeriv 3 (fun x => η * f x - b * x) x| ≤ |η| * C) ∧
    PolyGrowth (iteratedDeriv 4 fun x => η * f x - b * x) := by
  obtain ⟨h1, h2⟩ := iter_aff hf η b
  refine ⟨fun x => ?_, fun x => ?_, fun x => ?_, ?_⟩
  · rw [h1]
    refine (abs_sub _ _).trans (add_le_add ?_ hb1)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hb 1 (by simp) x) (abs_nonneg _)
  · rw [h2 0 (by norm_num), abs_mul]
    exact mul_le_mul_of_nonneg_left (hb 2 (by simp) x) (abs_nonneg _)
  · rw [h2 1 (by norm_num), abs_mul]
    exact mul_le_mul_of_nonneg_left (hb 3 (by simp) x) (abs_nonneg _)
  · have e : iteratedDeriv 4 (fun x => η * f x - b * x) = fun x => η * iteratedDeriv 4 f x :=
      funext fun x => h2 2 le_rfl x
    rw [e]
    exact hg.const_mul η

omit [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] in
lemma C_nonneg : 0 ≤ G.C := (abs_nonneg _).trans (G.br 1 (by simp) 0)

/-- **The MSR problem of gradient descent**, with order parameters `V ∈ 𝒦`. -/
noncomputable def prob (V : KP (gdCols M)) : MProb ι κ (GK M) (Fin M) where
  S := gdCols M
  V := V
  rw := G.rows M
  ok := G.rows_ok
  cB := 1
  c₁ := |G.η| * G.C + 1
  c₂ := |G.η| * G.C
  c₃ := |G.η| * G.C
  hcB := zero_le_one
  hc₁ := by have := G.C_nonneg; positivity
  hB r := by
    rcases r with i | j
    · exact (gdL M).norm_Js_le
    · exact (gdR M).norm_Js_le
  hbd r := by
    rcases r with i | j
    · obtain ⟨h1, h2, h3, h4⟩ := bd_aff (G.hlp i) (G.bl i) (G.gl i) G.η 0 (by simp)
      exact ⟨fun _ => h1, fun _ => h2, fun _ => h3, fun _ => h4⟩
    · obtain ⟨h1, h2, h3, h4⟩ := bd_aff G.hrp G.br G.gr G.η 1 (by simp)
      exact ⟨fun _ => h1, fun _ => h2, fun _ => h3, fun _ => h4⟩

/-! ### The recursion -/

section Rec

variable (V : KP (gdCols M)) (σ ρ : ℝ) (g : Fin (NC ι κ (GK M) + 1) → ℝ)

/-- The stationary point `x_θ`, `θ = (σ, ρ, g)`. -/
noncomputable def xs : EuclideanSpace ℝ ((ι ⊕ κ) × GK M) := (G.prob V).cdata.X (σ, ρ, g)

/-- `(z_t)_i`. -/
noncomputable def z (i : ι) (t : Fin M) : ℝ := G.xs V σ ρ g (Sum.inl i, (t.castSucc, Z))
/-- `(ũ_t)_i`. -/
noncomputable def u (i : ι) (t : Fin M) : ℝ := G.xs V σ ρ g (Sum.inl i, (t.castSucc, U))
/-- `(w_t)_j`. -/
noncomputable def w (j : κ) (t : Fin (M + 1)) : ℝ := G.xs V σ ρ g (Sum.inr j, (t, Zh))

/-- **The dual components vanish.** -/
theorem dual_zero (r : ι ⊕ κ) (a : GK M) (h : ((gdCols M).side r).prim a = false) : G.xs V σ ρ g (r, a) = 0 := by
  have hX : ((gdCols M).glay ι κ).Pr (G.xs V σ ρ g) = G.xs V σ ρ g := (G.prob V).cdata.X_dual (σ, ρ, g)
  rw [← hX, Lay.Pr_apply]
  have : ((gdCols M).glay ι κ).prim (r, a) = false := h
  simp [this]

lemma stat (r : ι ⊕ κ) (a : GK M) :
    σ * (∑ c, g c • (G.prob V).Mc c) (G.xs V σ ρ g) (r, a) + ρ * (G.prob V).psi g r a +
      (G.rows M r).gr (rowL r (G.xs V σ ρ g)) a - ρ ^ 2 * ∑ b, (G.prob V).Ab r a b * G.xs V σ ρ g (r, b) = 0 := by
  have h : (G.prob V).data.gradΩ (σ, ρ, g) (G.xs V σ ρ g) = 0 := ((G.prob V).stat_iff _ _).2 rfl
  have h' := (G.prob V).grad_apply σ ρ g (G.xs V σ ρ g) r a
  rw [h] at h'
  exact h'.symm

lemma row_gr (r : ι ⊕ κ) (a : GK M) : (G.rows M r).gr (rowL r (G.xs V σ ρ g)) a =
    (G.rows M r).B (rowL r (G.xs V σ ρ g)) a + (G.rows M r).c a +
      ∑ t, if a = (G.rows M r).d t then (G.rows M r).φ t (rowL r (G.xs V σ ρ g) ((G.rows M r).p t)) else 0 :=
  RowN.gr_apply' _ (fun t => G.dual_zero V σ ρ g r _ ((G.rows_ok r).hd t)) a

/-- A sum over the columns that is supported on `(t', f)`, `t' < M`. -/
lemma sum_cols (F : GK M → ℝ) (f : Fld) (p : Fin M → Prop) [DecidablePred p]
    (h : ∀ b, F b ≠ 0 → ∃ t : Fin M, b = (t.castSucc, f) ∧ p t) :
    ∑ b, F b = ∑ t ∈ univ.filter p, F (t.castSucc, f) := by
  rw [Fintype.sum_prod_type, sum_filter]
  have h1 : ∀ t : Fin (M + 1), ∑ f', F (t, f') = F (t, f) := fun t =>
    sum_eq_single f (fun f' _ hne => by
      by_contra h0
      obtain ⟨t', e, -⟩ := h _ h0
      exact hne (Prod.ext_iff.1 e).2) (by simp)
  simp_rw [h1]
  rw [Fin.sum_univ_castSucc]
  have h2 : F (Fin.last M, f) = 0 := by
    by_contra h0
    obtain ⟨t', e, -⟩ := h _ h0
    exact absurd (Prod.ext_iff.1 e).1.symm (Fin.castSucc_lt_last t').ne
  rw [h2, add_zero]
  refine sum_congr rfl fun t _ => ?_
  split_ifs with hp
  · rfl
  · by_contra h0
    obtain ⟨t', e, hp'⟩ := h _ h0
    have := Fin.castSucc_injective _ (Prod.ext_iff.1 e).1
    exact hp (this ▸ hp')

/-- The support of `χ_R` in the row of `ẑ_t ↔ w_t`: **`w_t` responds to the update `t' → t' + 1` only if `t' < t`.** -/
lemma suppR (t : Fin M) (b : GK M) (h : V.χR (t.castSucc, Zh) b ≠ 0) :
    ∃ t' : Fin M, b = (t'.castSucc, U) ∧ t' < t := by
  obtain ⟨-, hb, hp, hl⟩ := V.cR _ _ h
  obtain ⟨t', f⟩ := b
  have hb' := hb
  simp only [gdCols, mem_filter, mem_univ, true_and] at hb'
  have hlt := t'.2
  have hM : t'.val < M := by have := hb'.1; omega
  have hf : f = U := by
    rcases hb'.2 with h | h
    · exact h
    · subst h; exact absurd hp (by simp [gdCols, gdR])
  subst hf
  refine ⟨⟨t'.val, hM⟩, rfl, ?_⟩
  have hl' : 3 * (t' + 1).val ≤ 3 * t.val := hl rfl
  have hs : (t' + 1).val = t'.val + 1 := Fin.val_add_one_of_lt (Fin.lt_def.2 (by simpa [Fin.val_last] using hM))
  rw [Fin.lt_def]
  show t'.val < t.val
  omega

/-- The support of `χ_L` in the row of `ũ_t ↔ ŵ_{t+1}`: **`ũ_t` responds to `z_{t'}` only if `t' ≤ t`.** -/
lemma suppL (t : Fin M) (b : GK M) (h : V.χL (t.castSucc, U) b ≠ 0) :
    ∃ t' : Fin M, b = (t'.castSucc, Zh) ∧ t' ≤ t := by
  obtain ⟨-, hb, hp, hl⟩ := V.cL _ _ h
  obtain ⟨t', f⟩ := b
  have hb' := hb
  simp only [gdCols, mem_filter, mem_univ, true_and] at hb'
  have hlt := t'.2
  have ht := t.2
  have hM : t'.val < M := by have := hb'.1; omega
  have hf : f = Zh := by
    rcases hb'.2 with h | h
    · subst h; exact absurd hp (by simp [gdCols, gdL])
    · exact h
  subst hf
  refine ⟨⟨t'.val, hM⟩, rfl, ?_⟩
  have hl' := hl rfl
  have n1 : t'.val ≠ M := hM.ne
  have n2 : t.val ≠ M := ht.ne
  simp [gdCols, gdL, n1, n2] at hl'
  rw [Fin.le_def]
  show t'.val ≤ t.val
  omega

/-- **The recursion of `lem:causal` for `z`** (with `2S_L = -χ⁰_R`). -/
theorem rec_z (i : ι) (t : Fin M) :
    G.z V σ ρ g i t = σ * ∑ j, MProb.Xm g i j * G.w V σ ρ g j t.castSucc +
      ρ * (G.prob V).psi g (Sum.inl i) (t.castSucc, Zh) -
      ρ ^ 2 * ∑ t' ∈ univ.filter (· < t), V.χR (t.castSucc, Zh) (t'.castSucc, U) * G.u V σ ρ g i t' := by
  have h := G.stat V σ ρ g (Sum.inl i) (t.castSucc, Zh)
  rw [G.row_gr, MProb.sumM_L, if_pos (show _ ∈ (G.prob (ι := ι) (κ := κ) V).S.A from mem_Zh t)] at h
  have hB : (G.rows M (Sum.inl i)).B (rowL (Sum.inl i) (G.xs V σ ρ g)) (t.castSucc, Zh) = -G.z V σ ρ g i t := by
    show (-1 : ℝ) * _ = _
    rw [neg_one_mul]; rfl
  have hc : (G.rows M (Sum.inl i)).c (t.castSucc, Zh) = 0 := rfl
  have hs : (∑ t' : Fin M, if ((t.castSucc, Zh) : GK M) = (G.rows M (Sum.inl i)).d t' then
      (G.rows M (Sum.inl i)).φ t' (rowL (Sum.inl i) (G.xs V σ ρ g) ((G.rows M (Sum.inl i)).p t')) else 0) = 0 :=
    sum_eq_zero fun t' _ => if_neg fun e => by
      have : Zh = Fld.V := (Prod.ext_iff.1 e).2
      exact absurd this (by decide)
  have hA : ∑ b, (G.prob V).Ab (Sum.inl i) (t.castSucc, Zh) b * G.xs V σ ρ g (Sum.inl i, b) =
      ∑ t' ∈ univ.filter (· < t), V.χR (t.castSucc, Zh) (t'.castSucc, U) * G.u V σ ρ g i t' :=
    sum_cols _ U (· < t) fun b hb => suppR V t b (left_ne_zero_of_mul hb)
  rw [hB, hc, hs, hA] at h
  have hw : ∑ j, MProb.Xm g i j * G.xs V σ ρ g (Sum.inr j, (t.castSucc, Zh)) =
    ∑ j, MProb.Xm g i j * G.w V σ ρ g j t.castSucc := rfl
  rw [hw] at h
  linarith

/-- **The recursion of `lem:causal` for `ũ`.** -/
theorem rec_u (i : ι) (t : Fin M) : G.u V σ ρ g i t = G.η * G.lp i (G.z V σ ρ g i t) := by
  have h := G.stat V σ ρ g (Sum.inl i) (t.castSucc, Fld.V)
  have hnA : ((t.castSucc, Fld.V) : GK M) ∉ (gdCols M).A := by simp [gdCols]
  rw [G.row_gr, MProb.sumM_L, if_neg (show _ ∉ (G.prob (ι := ι) (κ := κ) V).S.A from hnA)] at h
  have hψ : ρ * (G.prob V).psi g (Sum.inl i) (t.castSucc, Fld.V) -
      ρ ^ 2 * ∑ b, (G.prob V).Ab (Sum.inl i) (t.castSucc, Fld.V) b * G.xs V σ ρ g (Sum.inl i, b) = 0 := by
    rw [(G.prob V).psi_off g _ hnA, sum_eq_zero fun b _ => by rw [(G.prob V).Ab_off _ hnA, zero_mul]]
    ring
  have hB : (G.rows M (Sum.inl i)).B (rowL (Sum.inl i) (G.xs V σ ρ g)) (t.castSucc, Fld.V) = -G.u V σ ρ g i t := by
    show (-1 : ℝ) * _ = _
    rw [neg_one_mul]; rfl
  have hc : (G.rows M (Sum.inl i)).c (t.castSucc, Fld.V) = 0 := rfl
  have hs : (∑ t' : Fin M, if ((t.castSucc, Fld.V) : GK M) = (G.rows M (Sum.inl i)).d t' then
      (G.rows M (Sum.inl i)).φ t' (rowL (Sum.inl i) (G.xs V σ ρ g) ((G.rows M (Sum.inl i)).p t')) else 0) =
      G.η * G.lp i (G.z V σ ρ g i t) := by
    rw [sum_eq_single t (fun t' _ hne => if_neg fun e =>
      hne (Fin.castSucc_injective _ (Prod.ext_iff.1 e).1).symm) (by simp)]
    refine (if_pos rfl).trans ?_
    show G.η * G.lp i _ - 0 * _ = _
    rw [zero_mul, sub_zero]; rfl
  rw [hB, hc, hs] at h
  linarith

lemma R_c (j : κ) (a : GK M) : (G.rows M (Sum.inr j)).c a = if a = (Fin.last M, U) then -G.w0 j else 0 := by
  show (-(G.w0 j) • ev (Fin.last M, U) : EuclideanSpace ℝ (GK M)) a = _
  rw [PiLp.smul_apply, ev_apply, smul_eq_mul]
  split_ifs <;> ring

/-- **The start of the recursion: `w_0 = w_0^{in}`.** -/
theorem rec_w0 (j : κ) : G.w V σ ρ g j 0 = G.w0 j := by
  have h := G.stat V σ ρ g (Sum.inr j) (Fin.last M, U)
  have hnA : ((Fin.last M, U) : GK M) ∉ (gdCols M).A := by simp [gdCols]
  rw [G.row_gr, MProb.sumM_R, if_neg (show _ ∉ (G.prob (ι := ι) (κ := κ) V).S.A from hnA), R_c, if_pos rfl,
    (G.prob V).psi_off g _ hnA,
    sum_eq_zero (f := fun b => (G.prob V).Ab (Sum.inr j) (Fin.last M, U) b * G.xs V σ ρ g (Sum.inr j, b))
      fun b _ => by rw [(G.prob V).Ab_off _ hnA, zero_mul]] at h
  have hB : (G.rows M (Sum.inr j)).B (rowL (Sum.inr j) (G.xs V σ ρ g)) (Fin.last M, U) = G.w V σ ρ g j 0 := by
    show (1 : ℝ) * G.xs V σ ρ g (Sum.inr j, (Fin.last M + 1, Zh)) = _
    rw [one_mul, Fin.last_add_one]; rfl
  have hs : (∑ t' : Fin M, if ((Fin.last M, U) : GK M) = (G.rows M (Sum.inr j)).d t' then
      (G.rows M (Sum.inr j)).φ t' (rowL (Sum.inr j) (G.xs V σ ρ g) ((G.rows M (Sum.inr j)).p t')) else 0) = 0 :=
    sum_eq_zero fun t' _ => if_neg fun e =>
      absurd (Prod.ext_iff.1 e).1.symm (Fin.castSucc_lt_last t').ne
  rw [hB, hs] at h
  linarith

/-- **The recursion of `lem:causal` for `w`** (with `2S_R = -αχ⁰_L`, `α = n/p`). -/
theorem rec_w (j : κ) (t : Fin M) :
    G.w V σ ρ g j t.succ = G.w V σ ρ g j t.castSucc - G.η * G.rp (G.w V σ ρ g j t.castSucc) -
      σ * ∑ i, MProb.Xm g i j * G.u V σ ρ g i t - ρ * (G.prob V).psi g (Sum.inr j) (t.castSucc, U) +
      ρ ^ 2 * ∑ t' ∈ univ.filter (· ≤ t), (Fintype.card ι : ℝ) / Fintype.card κ *
        V.χL (t.castSucc, U) (t'.castSucc, Zh) * G.w V σ ρ g j t'.castSucc := by
  have h := G.stat V σ ρ g (Sum.inr j) (t.castSucc, U)
  have hne : ((t.castSucc, U) : GK M) ≠ (Fin.last M, U) := fun e =>
    absurd (Prod.ext_iff.1 e).1 (Fin.castSucc_lt_last t).ne
  rw [G.row_gr, MProb.sumM_R, if_pos (show _ ∈ (G.prob (ι := ι) (κ := κ) V).S.A from mem_U t), R_c, if_neg hne] at h
  have hB : (G.rows M (Sum.inr j)).B (rowL (Sum.inr j) (G.xs V σ ρ g)) (t.castSucc, U) = G.w V σ ρ g j t.succ := by
    show (1 : ℝ) * G.xs V σ ρ g (Sum.inr j, (t.castSucc + 1, Zh)) = _
    rw [one_mul, Fin.coeSucc_eq_succ]; rfl
  have hs : (∑ t' : Fin M, if ((t.castSucc, U) : GK M) = (G.rows M (Sum.inr j)).d t' then
      (G.rows M (Sum.inr j)).φ t' (rowL (Sum.inr j) (G.xs V σ ρ g) ((G.rows M (Sum.inr j)).p t')) else 0) =
      G.η * G.rp (G.w V σ ρ g j t.castSucc) - G.w V σ ρ g j t.castSucc := by
    rw [sum_eq_single t (fun t' _ hne => if_neg fun e =>
      hne (Fin.castSucc_injective _ (Prod.ext_iff.1 e).1).symm) (by simp)]
    refine (if_pos rfl).trans ?_
    show G.η * G.rp _ - 1 * _ = _
    rw [one_mul]; rfl
  have hA : ∑ b, (G.prob V).Ab (Sum.inr j) (t.castSucc, U) b * G.xs V σ ρ g (Sum.inr j, b) =
      ∑ t' ∈ univ.filter (· ≤ t), (Fintype.card ι : ℝ) / Fintype.card κ *
        V.χL (t.castSucc, U) (t'.castSucc, Zh) * G.w V σ ρ g j t'.castSucc :=
    sum_cols (fun b => (G.prob V).Ab (Sum.inr j) (t.castSucc, U) b * G.xs V σ ρ g (Sum.inr j, b)) Zh (· ≤ t)
      fun b hb => suppL V t b (right_ne_zero_of_mul (left_ne_zero_of_mul hb))
  have hu : ∑ i, MProb.Xm g i j * G.xs V σ ρ g (Sum.inl i, (t.castSucc, U)) =
    ∑ i, MProb.Xm g i j * G.u V σ ρ g i t := rfl
  rw [hB, hs, hA, hu] at h
  linarith

end Rec

/-! ### The gradient descent trajectory -/

/-- **Gradient descent**: `w_{t+1} = w_t - ηr'(w_t) - ηXᵀℓ'(Xw_t; y)`. -/
noncomputable def traj (X : ι → κ → ℝ) : ℕ → κ → ℝ
  | 0 => G.w0
  | t + 1 => fun j => traj X t j - G.η * G.rp (traj X t j) -
      G.η * ∑ i, X i j * G.lp i (∑ k, X i k * traj X t k)

/-- **At `s = 1` (`σ = 1`, `ρ = 0`) the stationary point is the gradient descent trajectory**, for any `V ∈ 𝒦`. -/
theorem X_one (V : KP (gdCols M)) (g : Fin (NC ι κ (GK M) + 1) → ℝ) (t : Fin (M + 1)) (j : κ) :
    G.w V 1 0 g j t = G.traj (MProb.Xm g) t.val j := by
  induction t using Fin.induction generalizing j with
  | zero => rw [rec_w0]; rfl
  | succ t ih =>
    have hz : ∀ i, G.z V 1 0 g i t = ∑ k, MProb.Xm g i k * G.traj (MProb.Xm g) t.val k := fun i => by
      rw [rec_z]
      simp only [ih, Fin.val_castSucc]
      ring
    rw [rec_w]
    simp only [rec_u, hz, ih, Fin.val_castSucc, Fin.val_succ, traj, mul_sum]
    have e : ∀ i, MProb.Xm g i j * (G.η * G.lp i (∑ k, MProb.Xm g i k * G.traj (MProb.Xm g) t.val k)) =
      G.η * (MProb.Xm g i j * G.lp i (∑ k, MProb.Xm g i k * G.traj (MProb.Xm g) t.val k)) := fun i => by ring
    simp only [e, one_mul, zero_mul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero, add_zero, sum_const_zero]

end GD

end FrozenCGMT.MSR
