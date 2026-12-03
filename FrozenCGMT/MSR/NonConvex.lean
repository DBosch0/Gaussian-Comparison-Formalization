/-
**Non-convex gradient descent: the order parameters** (`thm:nonconvex`, `lem:causal-fp`).

* `GDPop`: gradient descent with random row inputs. `lp y = ℓ'(·; y)`, `rp = r'`, the laws `PL` of `y_i` and `PR` of
  `w_{0,j}` have finite fourth moments (of `ℓ'(0; y)` and `w₀`), and `ℓ'`, `ℓ''` are jointly continuous in `(y, z)`.
  Nothing is assumed about convexity. The laws need not be Gaussian.
* `GDPop.pop`: its population problem. `GDPop.fp`: the DMFT fixed point. **`fp_exists_unique` is `lem:causal-fp`.**
* `GDPop.good_probL`, `good_probR`: the good events have probability at least `1 - v/d²`.
* **`GDPop.nonconvex_order`**: on the good events, all correlation and response entries of the frozen path are within
  `((1+d)e^K - 1) n^{-1/2}` of `(Q, χ⁰)`, for all `s ∈ [0,1]`.
* **`GDPop.nonconvex_corr`**: at `s = 1`, `|E p⁻¹Σ_j w_{t,j}w_{t',j} - Q_R[w_t, w_{t'}]| ≤ ((1+d)e^K - 1) n^{-1/2}` for
  `t, t' < M`, where `w` is the gradient descent trajectory (`GD.traj`).

`GD` asks for polynomial growth of the fifth derivatives of `ℓ` and `r`. The paper only asks for `ℓ, r ∈ C⁴`.
-/
import FrozenCGMT.MSR.Start

open Matrix Finset RealInnerProductSpace FrozenCGMT.Gauss MeasureTheory WithLp ProbabilityTheory

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000

namespace FrozenCGMT.MSR

open FrozenCGMT.Bridge
open FrozenCGMT.Est (Consts)
open Fld

/-! ### Joint continuity -/

section Cont

variable {K τ Ξ : Type*} [Fintype K] [Fintype τ] [DecidableEq K] [TopologicalSpace Ξ]

/-- At a primal point, `∇f` is continuous in `(ξ, y)` if `φ` is. -/
lemma cont_gr_of {Y : Lay K} (R : Ξ → RowN K τ) (hok : ∀ ξ, (R ξ).Ok Y)
    {B : EuclideanSpace ℝ K →L[ℝ] EuclideanSpace ℝ K} (hB : ∀ ξ, (R ξ).B = B) {p d : τ → K}
    (hp : ∀ ξ, (R ξ).p = p) (hd : ∀ ξ, (R ξ).d = d) (hc : Continuous fun ξ => (R ξ).c)
    (h0 : ∀ t, Continuous fun q : Ξ × ℝ => (R q.1).D 0 t q.2) :
    Continuous fun q : Ξ × EuclideanSpace ℝ K => (R q.1).gr (Y.Pr q.2) := by
  have e : ∀ q : Ξ × EuclideanSpace ℝ K, (R q.1).gr (Y.Pr q.2) =
      B (Y.Pr q.2) + (R q.1).c + ∑ t, (R q.1).D 0 t (Y.Pr q.2 (p t)) • ev (d t) := fun q => by
    have hz : ∀ t, Y.Pr q.2 (d t) = 0 := fun t => by
      have := (hok q.1).d_zero q.2 t
      rwa [hd] at this
    simp only [RowN.gr, el, co_apply, hB, hp, hd, hz, zero_mul, zero_smul, add_zero]
  simp_rw [e]
  have hP : Continuous fun q : Ξ × EuclideanSpace ℝ K => Y.Pr q.2 := Y.Pr.continuous.comp continuous_snd
  have h1 : ∀ t, Continuous fun q : Ξ × EuclideanSpace ℝ K => (R q.1).D 0 t (Y.Pr q.2 (p t)) := fun t =>
    Continuous.comp (g := fun q : Ξ × ℝ => (R q.1).D 0 t q.2)
      (f := fun q : Ξ × EuclideanSpace ℝ K => (q.1, Y.Pr q.2 (p t))) (h0 t)
      (continuous_fst.prodMk ((co (p t)).continuous.comp hP))
  exact ((B.continuous.comp hP).add (hc.comp continuous_fst)).add
    (continuous_finsetSum _ fun t _ => (h1 t).smul continuous_const)

/-- At a primal point, `∇²f` is continuous in `(ξ, y)` if `φ'` is. -/
lemma cont_d_of {Y : Lay K} (R : Ξ → RowN K τ) (hok : ∀ ξ, (R ξ).Ok Y)
    {B : EuclideanSpace ℝ K →L[ℝ] EuclideanSpace ℝ K} (hB : ∀ ξ, (R ξ).B = B) {p d : τ → K}
    (hp : ∀ ξ, (R ξ).p = p) (hd : ∀ ξ, (R ξ).d = d)
    (h1 : ∀ t, Continuous fun q : Ξ × ℝ => (R q.1).D 1 t q.2) :
    Continuous fun q : Ξ × EuclideanSpace ℝ K => fderiv ℝ (R q.1).gr (Y.Pr q.2) := by
  have e : ∀ q : Ξ × EuclideanSpace ℝ K, fderiv ℝ (R q.1).gr (Y.Pr q.2) =
      B + ∑ t, (R q.1).D 1 t (Y.Pr q.2 (p t)) • up1 (co (p t)) (co (d t)) (ev (d t)) (ev (p t)) := fun q => by
    have hz : ∀ t, Y.Pr q.2 (d t) = 0 := fun t => by
      have := (hok q.1).d_zero q.2 t
      rwa [hd] at this
    rw [RowN.fderiv_gr]
    simp only [el, RowN.A1, co_apply, hB, hp, hd, hz, zero_mul, zero_smul, add_zero]
  simp_rw [e]
  have hP : Continuous fun q : Ξ × EuclideanSpace ℝ K => Y.Pr q.2 := Y.Pr.continuous.comp continuous_snd
  have h2 : ∀ t, Continuous fun q : Ξ × EuclideanSpace ℝ K => (R q.1).D 1 t (Y.Pr q.2 (p t)) := fun t =>
    Continuous.comp (g := fun q : Ξ × ℝ => (R q.1).D 1 t q.2)
      (f := fun q : Ξ × EuclideanSpace ℝ K => (q.1, Y.Pr q.2 (p t))) (h1 t)
      (continuous_fst.prodMk ((co (p t)).continuous.comp hP))
  exact continuous_const.add (continuous_finsetSum _ fun t _ => (h2 t).smul continuous_const)

/-- `‖∇f(0)‖ ≤ ‖c‖ + Σ_t |φ_t(0)|`. -/
lemma norm_gr0_le (R : RowN K τ) : ‖R.gr 0‖ ≤ ‖R.c‖ + ∑ t, |R.φ t 0| := by
  have e : R.gr 0 = R.c + ∑ t, R.φ t 0 • ev (R.d t) := by
    have h0 : ∀ t, R.D 0 t = R.φ t := fun t => iteratedDeriv_zero
    simp [RowN.gr, el, h0]
  rw [e]
  refine (norm_add_le _ _).trans (add_le_add_right ((norm_sum_le _ _).trans (sum_le_sum fun t _ => ?_)) _)
  rw [norm_smul, norm_ev, mul_one, Real.norm_eq_abs]

end Cont

/-! ### Gradient descent with random row inputs -/

/-- The data (see the module docstring). Row `y` of `G` has loss derivative `ℓ'(·; y)`. Row `w` starts at `w`. -/
structure GDPop where
  G : GD ℝ ℝ
  hw0 : G.w0 = id
  hl0 : Continuous fun q : ℝ × ℝ => G.lp q.1 q.2
  hl1 : Continuous fun q : ℝ × ℝ => iteratedDeriv 1 (G.lp q.1) q.2
  PL : Measure ℝ
  PR : Measure ℝ
  pL : IsProbabilityMeasure PL
  pR : IsProbabilityMeasure PR
  mL : Integrable (fun y => |G.lp y 0| ^ 4) PL
  mR : Integrable (fun w => |w| ^ 4) PR
  α : ℝ
  hα : 0 ≤ α

namespace GDPop

variable (D : GDPop) (M : ℕ)

/-- The `L`-rows. -/
noncomputable def famL : RowFam ℝ (gdCols M).YL (Fin M) where
  R y := D.G.rows M (Sum.inl y)
  ok y := D.G.rows_ok (Sum.inl y)
  cB := 1
  c₁ := |D.G.η| * D.G.C + 1
  c₂ := |D.G.η| * D.G.C
  c₃ := |D.G.η| * D.G.C
  hcB := zero_le_one
  hc₁ := by have := D.G.C_nonneg; positivity
  hB _ := (gdL M).norm_Js_le
  hbd y := by
    obtain ⟨h1, h2, h3, h4⟩ := GD.bd_aff (D.G.hlp y) (D.G.bl y) (D.G.gl y) D.G.η 0 (by simp)
    exact ⟨fun _ => h1, fun _ => h2, fun _ => h3, fun _ => h4⟩
  cont_gr := cont_gr_of (fun y => D.G.rows M (Sum.inl y)) (fun y => D.G.rows_ok (Sum.inl y))
    (B := (gdL M).Js) (p := fun t => (t.castSucc, Z)) (d := fun t => (t.castSucc, Fld.V))
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) continuous_const fun t => by
      have e : ∀ q : ℝ × ℝ, (D.G.rows M (Sum.inl q.1)).D 0 t q.2 = D.G.η * D.G.lp q.1 q.2 - 0 * q.2 := fun q => by
        unfold RowN.D; rw [iteratedDeriv_zero]; rfl
      simp_rw [e]
      exact (continuous_const.mul D.hl0).sub (continuous_const.mul continuous_snd)
  cont_d := cont_d_of (fun y => D.G.rows M (Sum.inl y)) (fun y => D.G.rows_ok (Sum.inl y))
    (B := (gdL M).Js) (p := fun t => (t.castSucc, Z)) (d := fun t => (t.castSucc, Fld.V))
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) fun t => by
      have e : ∀ q : ℝ × ℝ, (D.G.rows M (Sum.inl q.1)).D 1 t q.2 =
          D.G.η * iteratedDeriv 1 (D.G.lp q.1) q.2 - 0 := fun q => (iter_aff (D.G.hlp q.1) D.G.η 0).1 q.2
      simp_rw [e]
      exact (continuous_const.mul D.hl1).sub continuous_const

/-- The `R`-rows. -/
noncomputable def famR : RowFam ℝ (gdCols M).YR (Fin M) where
  R w := D.G.rows M (Sum.inr w)
  ok w := D.G.rows_ok (Sum.inr w)
  cB := 1
  c₁ := |D.G.η| * D.G.C + 1
  c₂ := |D.G.η| * D.G.C
  c₃ := |D.G.η| * D.G.C
  hcB := zero_le_one
  hc₁ := by have := D.G.C_nonneg; positivity
  hB _ := (gdR M).norm_Js_le
  hbd _ := by
    obtain ⟨h1, h2, h3, h4⟩ := GD.bd_aff D.G.hrp D.G.br D.G.gr D.G.η 1 (by simp)
    exact ⟨fun _ => h1, fun _ => h2, fun _ => h3, fun _ => h4⟩
  cont_gr := cont_gr_of (fun w => D.G.rows M (Sum.inr w)) (fun w => D.G.rows_ok (Sum.inr w))
    (B := (gdR M).Js) (p := fun t => (t.castSucc, Zh)) (d := fun t => (t.castSucc, U))
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (by
      have e : ∀ w : ℝ, (D.G.rows M (Sum.inr w)).c = (-w) • ev ((Fin.last M, U) : GK M) := fun w => by
        show (-(D.G.w0 w)) • ev ((Fin.last M, U) : GK M) = _
        rw [D.hw0]; rfl
      simp_rw [e]
      exact continuous_neg.smul continuous_const) fun t => by
      have e : ∀ q : ℝ × ℝ, (D.G.rows M (Sum.inr q.1)).D 0 t q.2 = D.G.η * D.G.rp q.2 - 1 * q.2 := fun q => by
        unfold RowN.D; rw [iteratedDeriv_zero]; rfl
      simp_rw [e]
      exact (continuous_const.mul (D.G.hrp.continuous.comp continuous_snd)).sub
        (continuous_const.mul continuous_snd)
  cont_d := cont_d_of (fun w => D.G.rows M (Sum.inr w)) (fun w => D.G.rows_ok (Sum.inr w))
    (B := (gdR M).Js) (p := fun t => (t.castSucc, Zh)) (d := fun t => (t.castSucc, U))
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) fun t => by
      have e : ∀ q : ℝ × ℝ, (D.G.rows M (Sum.inr q.1)).D 1 t q.2 =
          D.G.η * iteratedDeriv 1 D.G.rp q.2 - 1 := fun q => (iter_aff D.G.hrp D.G.η 1).1 q.2
      simp_rw [e]
      exact (continuous_const.mul ((D.G.hrp.continuous_iteratedDeriv 1 (by norm_num)).comp continuous_snd)).sub
        continuous_const

/-- `‖∇f_ξ(0)‖² ∈ L²` if `‖∇f_ξ(0)‖ ≤ a|h(ξ)| + b` with `h ∈ L⁴`. -/
lemma memLp_g0 {Y : Lay (GK M)} (F : RowFam ℝ Y (Fin M)) (P : Measure ℝ) [IsProbabilityMeasure P] {h : ℝ → ℝ}
    (hh : Integrable (fun x => |h x| ^ 4) P) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hle : ∀ x, ‖(F.R x).gr 0‖ ≤ a * |h x| + b) : MemLp (g0sq F) 2 P := by
  have hc : Continuous (g0sq F) := by
    have h1 := Continuous.comp (g := fun q : ℝ × EuclideanSpace ℝ (GK M) => (F.R q.1).gr (Y.Pr q.2))
      (f := fun x : ℝ => (x, (0 : EuclideanSpace ℝ (GK M)))) F.cont_gr (continuous_id.prodMk continuous_const)
    have h2 : Continuous fun x : ℝ => (F.R x).gr 0 := by
      have e : ∀ x : ℝ, (F.R x).gr 0 = (F.R x).gr (Y.Pr 0) := fun x => by rw [map_zero]
      simp_rw [e]
      exact h1
    exact h2.norm.pow 2
  refine (memLp_two_iff_integrable_sq hc.aestronglyMeasurable).2 ?_
  refine ((hh.const_mul (2 ^ 4 * a ^ 4)).add (integrable_const (2 ^ 4 * b ^ 4))).mono'
    (hc.pow 2).aestronglyMeasurable (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  have h1 := pow_le_pow_left₀ (norm_nonneg _) (hle x) 4
  have h2 := add_pow_le' (q := 4) hb ha (abs_nonneg (h x))
  have e : g0sq F x ^ 2 = ‖(F.R x).gr 0‖ ^ 4 := by unfold g0sq; ring
  rw [e]
  rw [add_comm (a * |h x|) b] at h1
  refine (h1.trans h2).trans (le_of_eq ?_)
  simp only [Pi.add_apply]
  ring

lemma memL : MemLp (g0sq (D.famL M)) 2 D.PL := by
  have := D.pL
  refine memLp_g0 M (D.famL M) D.PL D.mL (a := (M : ℝ) * |D.G.η|) (b := 0) (by positivity) le_rfl fun y => ?_
  refine (norm_gr0_le (D.G.rows M (Sum.inl y))).trans (le_of_eq ?_)
  have hc : (D.G.rows M (Sum.inl y)).c = 0 := rfl
  have hφ : ∀ t : Fin M, |(D.G.rows M (Sum.inl y)).φ t 0| = |D.G.η| * |D.G.lp y 0| := fun t => by
    show |D.G.η * D.G.lp y 0 - 0 * 0| = _
    rw [mul_zero, sub_zero, abs_mul]
  rw [hc, norm_zero, sum_congr rfl fun t _ => hφ t, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

lemma memR : MemLp (g0sq (D.famR M)) 2 D.PR := by
  have := D.pR
  refine memLp_g0 M (D.famR M) D.PR D.mR (h := fun w => w) (a := 1) (b := (M : ℝ) * |D.G.η * D.G.rp 0|)
    zero_le_one (by positivity) fun w => ?_
  refine (norm_gr0_le (D.G.rows M (Sum.inr w))).trans (le_of_eq ?_)
  have hc : ‖(D.G.rows M (Sum.inr w)).c‖ = |w| := by
    show ‖(-(D.G.w0 w)) • ev ((Fin.last M, U) : GK M)‖ = _
    rw [norm_smul, norm_ev, mul_one, norm_neg, D.hw0]; rfl
  have hφ : ∀ t : Fin M, |(D.G.rows M (Sum.inr w)).φ t 0| = |D.G.η * D.G.rp 0| := fun t => by
    show |D.G.η * D.G.rp 0 - 1 * 0| = _
    rw [mul_zero, sub_zero]
  rw [hc, sum_congr rfl fun t _ => hφ t, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, one_mul]

/-- **The population problem of gradient descent.** -/
noncomputable def pop : PopProb (gdCols M) (Fin M) ℝ ℝ where
  FL := D.famL M
  FR := D.famR M
  PL := D.PL
  PR := D.PR
  pL := D.pL
  pR := D.pR
  α := D.α
  hα := D.hα
  iL := by have := D.pL; exact (D.memL M).integrable one_le_two
  iR := by have := D.pR; exact (D.memR M).integrable one_le_two

/-- **`lem:causal-fp`: the fixed-point map has exactly one fixed point in `𝒦`.** -/
theorem fp_exists_unique : ∃! V : KP (gdCols M), (D.pop M).Φ V = V :=
  ⟨(D.pop M).fp, (D.pop M).fp_spec, fun _ h => (D.pop M).fp_unique h⟩

/-- The DMFT fixed point. -/
noncomputable def fp : KP (gdCols M) := (D.pop M).fp

/-! ### Finite size -/

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

/-- Gradient descent with inputs `y = ξ` and start `w₀ = ς`. -/
noncomputable def at_ (ξ : ι → ℝ) (ς : κ → ℝ) : GD ι κ where
  η := D.G.η
  lp i := D.G.lp (ξ i)
  rp := D.G.rp
  w0 := ς
  C := D.G.C
  hlp i := D.G.hlp (ξ i)
  hrp := D.G.hrp
  bl i := D.G.bl (ξ i)
  br := D.G.br
  gl i := D.G.gl (ξ i)
  gr := D.G.gr

/-- The good event for the `L`-inputs. -/
def GoodL (Q : Consts ι κ) (d : ℝ) (ξ : ι → ℝ) : Prop :=
  Good (D.famL M) D.PL (D.fp M).QR (-(D.fp M).χR) (d * Q.s⁻¹) ξ

/-- The good event for the `R`-inputs. -/
def GoodR (Q : Consts ι κ) (d : ℝ) (ς : κ → ℝ) : Prop :=
  Good (D.famR M) D.PR (D.α • (D.fp M).QL) (-(D.α • (D.fp M).χL)) (d * Q.s⁻¹) ς

/-- **`P(not GoodL) ≤ v_L/d²`.** -/
theorem good_probL [Nonempty ι] (Q : Consts ι κ) {d : ℝ} (hd : 0 < d) :
    (Measure.pi fun _ : ι => D.PL) {ξ | ¬ D.GoodL M Q d ξ} ≤
      ENNReal.ofReal (vG (D.famL M) D.PL (D.fp M).QR (-(D.fp M).χR) / d ^ 2) := by
  have := D.pL
  have hn := nR_pos Q
  have h := good_prob (σ := ι) (D.famL M) D.PL (D.fp M).QR (D.fp M).sokL (D.memL M)
    (mul_pos hd (inv_pos.2 Q.s_pos))
  have e : (Fintype.card ι : ℝ) * (d * Q.s⁻¹) ^ 2 = d ^ 2 := by
    rw [mul_pow, sq_s_inv]; field_simp
  rwa [e] at h

/-- **`P(not GoodR) ≤ αv_R/d²`.** -/
theorem good_probR [Nonempty κ] (Q : Consts ι κ) (hα : Q.α = D.α) {d : ℝ} (hd : 0 < d) :
    (Measure.pi fun _ : κ => D.PR) {ς | ¬ D.GoodR M Q d ς} ≤
      ENNReal.ofReal (D.α * vG (D.famR M) D.PR (D.α • (D.fp M).QL) (-(D.α • (D.fp M).χL)) / d ^ 2) := by
  have := D.pR
  have hn := nR_pos Q
  have hp := pR_pos Q
  have hQα := Q.hα
  have h := good_prob (σ := κ) (D.famR M) D.PR (D.α • (D.fp M).QL) ((D.fp M).sokR D.α) (D.memR M)
    (mul_pos hd (inv_pos.2 Q.s_pos))
  have e : (Fintype.card κ : ℝ) * (d * Q.s⁻¹) ^ 2 = d ^ 2 / D.α := by
    rw [mul_pow, sq_s_inv, ← hα, ← np_ratio Q]; field_simp
  rw [e] at h
  refine h.trans (le_of_eq ?_)
  congr 1
  rw [← hα]
  field_simp

/-- The frozen path of gradient descent with order parameters at the DMFT fixed point. -/
noncomputable def path (ξ : ι → ℝ) (ς : κ → ℝ) : MProb ι κ (GK M) (Fin M) := (D.pop M).inst (D.fp M) ξ ς

/-- **`thm:nonconvex`, order parameters.** `βC` collects the deviations of all entries of `(Γ_L, Γ_R, χ_L, χ_R)` on the
coupled columns from `(Q, χ⁰)`. -/
theorem nonconvex_order (hM : 0 < M) {Q : Consts ι κ} (hα : Q.α = D.α)
    (h3 : (M : ℝ) * (|D.G.η| * D.G.C * 3) ≤ Q.c₃) (h4 : (M : ℝ) * (|D.G.η| * D.G.C * 4) ≤ Q.c₄)
    (hQ : RowData.QOk Q) {ξ : ι → ℝ} {ς : κ → ℝ} {d : ℝ} (hd : 0 ≤ d)
    (hL : D.GoodL M Q d ξ) (hR : D.GoodR M Q d ς) :
    ∀ s ∈ Set.Icc (0:ℝ) 1, ‖Mask.βC (D.path M ξ ς).coords s‖ ≤
      Q.s⁻¹ * ((1 + d) * Real.exp ((D.pop M).Ko (D.fp M) Q d) - 1) := by
  have e2 : (D.pop M).C2 = |D.G.η| * D.G.C := max_self _
  have e3 : (D.pop M).C3 = |D.G.η| * D.G.C := max_self _
  exact (D.pop M).order (D.fp M) hα (by rwa [e2, Fintype.card_fin]) (by rwa [e3, Fintype.card_fin]) hQ
    ⟨_, mem_U ⟨0, hM⟩⟩ (D.pop M).fp_spec hd hL hR

/-- The stationary point of the path is that of the MSR action of `GD`. -/
lemma X_path (ξ : ι → ℝ) (ς : κ → ℝ) (σ ρ : ℝ) (g : Fin (NC ι κ (GK M) + 1) → ℝ) :
    (D.path M ξ ς).core.X (σ, ρ, g) = (D.at_ ξ ς).xs (D.fp M) σ ρ g := by
  refine (((D.path M ξ ς).stat_iff (σ, ρ, g) _).1 ?_).symm
  have h := ((D.at_ ξ ς).prob (D.fp M)).cdata.gradΩ_X (σ, ρ, g)
  rw [← h]
  ext ⟨r, a⟩
  rw [MProb.grad_apply, MProb.grad_apply]
  have hr : (D.path M ξ ς).rw r = ((D.at_ ξ ς).prob (D.fp M)).rw r := by
    rcases r with i | j
    · rfl
    · show (gdR M).row (-(D.G.w0 (ς j)) • ev ((Fin.last M, U) : GK M)) _ _ _ _ =
        (gdR M).row (-(ς j) • ev ((Fin.last M, U) : GK M)) _ _ _ _
      have e : D.G.w0 (ς j) = ς j := congrFun D.hw0 (ς j)
      rw [e]
      rfl
  rw [hr]
  rfl

/-- **At `s = 1` the path is the gradient descent trajectory.** -/
theorem w_path (ξ : ι → ℝ) (ς : κ → ℝ) (g : Fin (NC ι κ (GK M) + 1) → ℝ) (t : Fin (M + 1)) (j : κ) :
    rowL (Sum.inr j) ((D.path M ξ ς).core.X (Frozen.Core.thS 1 g)) (t, Zh) =
      (D.at_ ξ ς).traj (MProb.Xm g) t.val j := by
  have e : (Frozen.Core.thS 1 g : Frozen.Par (NC ι κ (GK M))) = (1, 0, g) := by
    simp [Frozen.Core.thS, Frozen.Core.th]
  rw [e, X_path]
  exact (D.at_ ξ ς).X_one (D.fp M) g t j

/-- **`thm:nonconvex`: the correlation function of gradient descent converges to that of DMFT at rate `n^{-1/2}`.** -/
theorem nonconvex_corr (hM : 0 < M) {Q : Consts ι κ} (hα : Q.α = D.α)
    (h3 : (M : ℝ) * (|D.G.η| * D.G.C * 3) ≤ Q.c₃) (h4 : (M : ℝ) * (|D.G.η| * D.G.C * 4) ≤ Q.c₄)
    (hQ : RowData.QOk Q) {ξ : ι → ℝ} {ς : κ → ℝ} {d : ℝ} (hd : 0 ≤ d)
    (hL : D.GoodL M Q d ξ) (hR : D.GoodR M Q d ς) (t t' : Fin M) :
    |(∫ g : Fin (NC ι κ (GK M) + 1) → ℝ, (Fintype.card κ : ℝ)⁻¹ * ∑ j,
      (D.at_ ξ ς).traj (MProb.Xm g) t.val j * (D.at_ ξ ς).traj (MProb.Xm g) t'.val j
      ∂(gaussPi (NC ι κ (GK M) + 1))) - (D.fp M).QR (t.castSucc, Zh) (t'.castSucc, Zh)| ≤
      Q.s⁻¹ * ((1 + d) * Real.exp ((D.pop M).Ko (D.fp M) Q d) - 1) := by
  have h := D.nonconvex_order M hM hα h3 h4 hQ hd hL hR 1 (by simp)
  have h1 := (norm_le_pi_norm (Mask.βC (D.path M ξ ς).coords 1)
    ((1 : Fin 4), (t.castSucc, Zh), (t'.castSucc, Zh))).trans h
  rw [Real.norm_eq_abs] at h1
  refine le_trans (le_of_eq ?_) h1
  have e : ∀ g, Mask.entC (D.path M ξ ς).core (gdCols M).A ((1 : Fin 4), (t.castSucc, Zh), (t'.castSucc, Zh))
      (Frozen.Core.thS 1 g) = (Fintype.card κ : ℝ)⁻¹ * ∑ j,
      (D.at_ ξ ς).traj (MProb.Xm g) t.val j * (D.at_ ξ ς).traj (MProb.Xm g) t'.val j := fun g => by
    show (Fintype.card κ : ℝ)⁻¹ * ∑ j,
      Mask.xcp (D.path M ξ ς).core (gdCols M).A (Frozen.Core.thS 1 g) (Sum.inr j, (t.castSucc, Zh)) *
      Mask.xcp (D.path M ξ ς).core (gdCols M).A (Frozen.Core.thS 1 g) (Sum.inr j, (t'.castSucc, Zh)) = _
    congr 1
    refine sum_congr rfl fun j _ => ?_
    rw [PopProb.xcp_entry, PopProb.xcp_entry, if_pos (mem_Zh t), if_pos (mem_Zh t'), w_path, w_path]
    rfl
  rw [← integral_congr_ae (ae_of_all _ e)]
  rfl

end GDPop

end FrozenCGMT.MSR
