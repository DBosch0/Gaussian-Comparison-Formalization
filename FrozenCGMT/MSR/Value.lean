/-
**The MSR value vanishes identically** (`thm:nonconvex`, Step 6: `V ≡ 0`, `c_⋆ = 0`).

For every MSR action (`MProb`: gradient descent, and SGD with rank-one masks) and every order parameters in the causal
class `𝒦`:
* `MProb.fv` is the action `f`, with `∇f = gf` (`MProb.hasFDerivAt_fv`);
* `MProb.value_zero`: `Ω_θ(x(θ)) = 0` for every `θ`, so `V(s) = 0` for every `s` and every realisation;
* `KP.cstar_zero`: `c_⋆ = ½[tr(χ⁰_R Q_L) + tr(χ⁰_L Q_R)] = 0`.
-/
import FrozenCGMT.MSR.NonConvex
import FrozenCGMT.MSR.SGD
import FrozenCGMT.Frozen.V

open Matrix Finset RealInnerProductSpace FrozenCGMT.Gauss MeasureTheory WithLp FrozenCGMT.Bridge

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 400000

namespace FrozenCGMT.MSR

section Row

variable {K τ : Type*} [Fintype K] [Fintype τ] [DecidableEq K]

/-- The row function `½⟨By, y⟩ + ⟨c, y⟩ + Σ_t y_{d(t)} φ_t(y_{p(t)})`. -/
noncomputable def RowN.fn (R : RowN K τ) (y : EuclideanSpace ℝ K) : ℝ :=
  1 / 2 * ⟪R.B y, y⟫ + ⟪R.c, y⟫ + ∑ t, y (R.d t) * R.φ t (y (R.p t))

/-- Its gradient is `RowN.gr`. -/
lemma RowN.hasFDerivAt_fn (R : RowN K τ) (y : EuclideanSpace ℝ K) :
    HasFDerivAt R.fn (innerSL ℝ (R.gr y)) y := by
  have hB : HasFDerivAt (fun y => ⟪R.B y, y⟫) _ y := (R.B.hasFDerivAt (x := y)).inner ℝ (hasFDerivAt_id y)
  have hc : HasFDerivAt (fun y => ⟪R.c, y⟫) (innerSL ℝ R.c) y := (innerSL ℝ R.c).hasFDerivAt
  have hs : HasFDerivAt (fun y : EuclideanSpace ℝ K => ∑ t, y (R.d t) * R.φ t (y (R.p t)))
      (∑ t, (y (R.d t) • (R.D 1 t (y (R.p t)) • co (R.p t)) + R.φ t (y (R.p t)) • co (R.d t))) y := by
    refine HasFDerivAt.fun_sum fun t _ => ?_
    have h0 : HasDerivAt (R.φ t) (R.D 1 t (y (R.p t))) (y (R.p t)) := by
      have h := R.hD (k := 0) (by norm_num) t (y (R.p t))
      have e : R.D 0 t = R.φ t := iteratedDeriv_zero
      rwa [e] at h
    have hp : HasFDerivAt (fun y : EuclideanSpace ℝ K => y (R.p t)) (co (R.p t)) y := (co (R.p t)).hasFDerivAt
    have hd : HasFDerivAt (fun y : EuclideanSpace ℝ K => y (R.d t)) (co (R.d t)) y := (co (R.d t)).hasFDerivAt
    exact hd.mul (h0.comp_hasFDerivAt y hp)
  have h := ((hB.const_mul (1 / 2)).add hc).add hs
  refine h.congr_fderiv ?_
  ext v
  have hev : ∀ a : K, ⟪(ev a : EuclideanSpace ℝ K), v⟫ = v a := fun a => by
    simp [ev, EuclideanSpace.inner_single_left]
  have e0 : ∀ t, R.D 0 t = R.φ t := fun t => iteratedDeriv_zero
  have e1 : ⟪R.B v, y⟫ = ⟪R.B y, v⟫ := by rw [R.symB, real_inner_comm]
  simp only [RowN.gr, el, innerSL_apply_apply, inner_add_left, sum_inner, inner_smul_left, hev, co_apply, e0,
    _root_.add_apply, _root_.smul_apply, _root_.sum_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    fderivInnerCLM_apply, ContinuousLinearMap.id_apply, smul_eq_mul, RCLike.conj_to_real, e1]
  congr 1
  · ring_nf
  · exact sum_congr rfl fun t _ => by ring

/-- **The row function vanishes at primal points.** -/
lemma RowN.fn_zero {R : RowN K τ} {Y : Lay K} (h : R.Ok Y) {y : EuclideanSpace ℝ K} (hy : Y.Pr y = y) :
    R.fn y = 0 := by
  have hB : Y.Pr (R.B y) = 0 := by
    have := h.hB y
    rw [hy] at this
    exact add_eq_right.1 this
  have hd : ∀ t, y (R.d t) = 0 := fun t => by rw [← hy]; exact h.d_zero _ t
  have h1 : ⟪R.B y, y⟫ = 0 := by rw [real_inner_comm]; exact Y.inner_pd hy hB
  have h2 : ⟪R.c, y⟫ = 0 := by rw [real_inner_comm]; exact Y.inner_pd hy h.hc
  simp [RowN.fn, h1, h2, hd]

end Row

namespace MProb

variable {ι κ K τ : Type*} [Fintype ι] [Fintype κ] [Fintype K] [Fintype τ]
  [DecidableEq ι] [DecidableEq κ] [DecidableEq K] (P : MProb ι κ K τ)

/-- **The MSR action** (without the coupling `tr(LᵀXR)`). -/
noncomputable def fv (z : EuclideanSpace ℝ ((ι ⊕ κ) × K)) : ℝ := ∑ r, (P.rw r).fn (rowL r z)

/-- `∇f = gf`, as in the frozen path. -/
theorem hasFDerivAt_fv (z : EuclideanSpace ℝ ((ι ⊕ κ) × K)) :
    HasFDerivAt P.fv (innerSL ℝ (P.core.gf z)) z := by
  have h : HasFDerivAt P.fv (∑ r, (innerSL ℝ ((P.rw r).gr (rowL r z))).comp (rowL r)) z :=
    HasFDerivAt.fun_sum fun r _ => ((P.rw r).hasFDerivAt_fn (rowL r z)).comp z (rowL r).hasFDerivAt
  refine h.congr_fderiv ?_
  ext v
  have e : ⟪P.core.gf z, v⟫ = ∑ r, ⟪(P.rw r).gr (rowL r z), rowL r v⟫ := by
    rw [inner_rows]
    refine sum_congr rfl fun r _ => ?_
    have e' : rowL r (P.core.gf z) = (P.rw r).gr (rowL r z) := P.base.rowL_gf r z
    rw [e']
  rw [innerSL_apply_apply, e]
  simp

/-- **`V ≡ 0`**: the value of the frozen path vanishes at the stationary point, for every `θ`, so for every `s` and
every realisation of the row inputs, `X` and `ψ`. -/
theorem value_zero (θ : Frozen.Par (NC ι κ K)) : P.core.Ω P.fv θ (P.core.X θ) = 0 := by
  set Y := P.S.glay ι κ
  set x := P.core.X θ
  have hx : Y.Pr x = x := P.cdata.X_dual θ
  have hM : ∀ c, ⟪P.core.M c x, x⟫ = 0 := fun c => by
    have h := P.cdata.sM c x
    rw [hx] at h
    rw [real_inner_comm]
    exact Y.inner_pd hx (add_eq_right.1 h)
  have hS : ⟪P.core.S0 x, x⟫ = 0 := by
    have h := P.cdata.sS x
    rw [hx] at h
    rw [real_inner_comm]
    exact Y.inner_pd hx (add_eq_right.1 h)
  have hn : ∀ c, ⟪P.core.nv c, x⟫ = 0 := fun c => by
    rw [real_inner_comm]
    exact Y.inner_pd hx (P.cdata.nd c)
  have hf : P.fv x = 0 := sum_eq_zero fun r _ => RowN.fn_zero (P.ok r) (by rw [← P.S.rowL_Pr]; exact congrArg _ hx)
  simp [Frozen.Core.Ω, hM, hS, hn, hf]

end MProb

/-- **`c_⋆ = 0`**: `χ⁰` is supported on primal-dual pairs and `Q` on primal-primal ones. -/
theorem KP.cstar_zero {K : Type*} [Fintype K] {S : Cols K} (V : KP S) :
    1 / 2 * ((V.χR * V.QL).trace + (V.χL * V.QR).trace) = 0 := by
  have hL : ∀ a b, V.QL b a = V.QL a b := fun a b => by
    have := congrFun (congrFun V.psdL.isHermitian a) b
    simpa [conjTranspose_apply] using this
  have hR : ∀ a b, V.QR b a = V.QR a b := fun a b => by
    have := congrFun (congrFun V.psdR.isHermitian a) b
    simpa [conjTranspose_apply] using this
  have h1 : (V.χR * V.QL).trace = 0 := by
    simp only [trace, diag_apply]
    refine sum_eq_zero fun a _ => sum_eq_zero fun b _ => ?_
    by_contra hne
    obtain ⟨h1, h2⟩ := mul_ne_zero_iff.1 hne
    obtain ⟨ha, hb, hp, -⟩ := V.cR a b h1
    have pb := (V.sL b a h2).2
    have pa := (V.sL a b (by rwa [← hL])).2
    rw [S.opp a ha, S.opp b hb, pa, pb] at hp
    simp at hp
  have h2 : (V.χL * V.QR).trace = 0 := by
    simp only [trace, diag_apply]
    refine sum_eq_zero fun a _ => sum_eq_zero fun b _ => ?_
    by_contra hne
    obtain ⟨h1, h2⟩ := mul_ne_zero_iff.1 hne
    obtain ⟨ha, hb, hp, -⟩ := V.cL a b h1
    have pb := (V.sR b a h2).2
    have pa := (V.sR a b (by rwa [← hR])).2
    rw [S.opp a ha] at pa
    rw [S.opp b hb] at pb
    simp only [Bool.not_eq_true'] at pa pb
    rw [pa, pb] at hp
    simp at hp
  rw [h1, h2]; ring

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

/-- **`thm:nonconvex`, the value**: `V(s) = 0` along the frozen path of gradient descent. -/
theorem GDPop.value_zero (D : GDPop) (M : ℕ) (ξ : ι → ℝ) (ς : κ → ℝ) (s : ℝ)
    (g : Fin (NC ι κ (GK M) + 1) → ℝ) : (D.path M ξ ς).core.Ω (D.path M ξ ς).fv (Frozen.Core.thS s g)
      ((D.path M ξ ς).core.X (Frozen.Core.thS s g)) = 0 := (D.path M ξ ς).value_zero _

/-- **`thm:sgd`, the value**: `V(s) = 0` along the frozen path of SGD with rank-one masks. -/
theorem SGDPop.value_zero {M : ℕ} (D : SGDPop M) (Q : KP (sgdCols M)) (ξ : ι → Inp M) (ς : κ → Inp M) (s : ℝ)
    (g : Fin (NC ι κ (SK M) + 1) → ℝ) : (D.path Q ξ ς).core.Ω (D.path Q ξ ς).fv (Frozen.Core.thS s g)
      ((D.path Q ξ ς).core.X (Frozen.Core.thS s g)) = 0 := (D.path Q ξ ς).value_zero _

end FrozenCGMT.MSR
