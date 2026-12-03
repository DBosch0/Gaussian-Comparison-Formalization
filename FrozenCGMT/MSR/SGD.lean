/-
**Stochastic gradient descent as an MSR action** (`sec:sgd`, `thm:sgd`(i)).

The masks have rank one, `B_t = s_t c_tᵀ`. The patterns `s_i, c_j ∈ {0,1}^M` are row inputs.

* `sgdCols M`: the columns `(t, f)`, `t ≤ M`. The pairs are `U ↔ V`, `Z ↔ Zh`, `W ↔ Wh`, `P ↔ Ph`.
  On an `L`-row: `ũ_t = U`, `û_t = V`, `z_t = Z`, `ẑ_t = Zh`.
  On an `R`-row: `ĝ_t = U`, `g_t = V`, `v̂_t = Z`, `v_t = Zh`, `w_t = W`, `ŵ_t = Wh`.
  On both, `P` carries the pattern, so that the limit laws are joint laws with the patterns. The rest is padding.
  The coupled columns are `(t, U)` and `(t, Zh)` with `t < M`, so `k = 2M`, and there are `5M + 1` levels.
* `SGDPop`: the data, with laws of `(y_i, s_i)` and `(w_{0,j}, c_j)`. `SGDPop.pop`: the population problem.
  **`fp_exists_unique`: the fixed point exists and is unique.**
* `SGDPop.rec_z`, `rec_u`, `rec_g`, `rec_v`, `rec_w0`, `rec_w`, `rec_PL`, `rec_PR`: **the masked recursion at every `θ`**.
  `dual_zero`: the duals vanish.
* `sgdStep`, `traj`: algorithm `eq:sgd`. **`X_one`: at `s = 1` the stationary point is the trajectory of SGD.**
* `hop_le`: `‖H⁻¹‖ ≤ (1 + β)^{5M}`. `sgd_order`, `sgd_corr`: order parameters, if the row averages of the inputs are within
  `δ ≤ 1` of their means (`MSR/SGDLimit` bounds `δ`).
-/
import FrozenCGMT.MSR.NonConvex
import FrozenCGMT.MSR.Quenched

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

/-! ### The stationary point in coordinates -/

namespace MProb

variable {ι κ K τ : Type*} [Fintype ι] [Fintype κ] [Fintype K] [Fintype τ]
  [DecidableEq ι] [DecidableEq κ] [DecidableEq K] (P : MProb ι κ K τ)
variable (σ ρ : ℝ) (g : Fin (NC ι κ K + 1) → ℝ)

/-- **The dual components vanish.** -/
theorem dual0 (r : ι ⊕ κ) (a : K) (h : (P.S.side r).prim a = false) : P.core.X (σ, ρ, g) (r, a) = 0 := by
  have hX : (P.S.glay ι κ).Pr (P.core.X (σ, ρ, g)) = P.core.X (σ, ρ, g) := P.cdata.X_dual (σ, ρ, g)
  rw [← hX, Lay.Pr_apply]
  have : (P.S.glay ι κ).prim (r, a) = false := h
  simp [this]

/-- The stationarity equation at a column. -/
theorem eqn (r : ι ⊕ κ) (a : K) :
    σ * (∑ c, g c • P.Mc c) (P.core.X (σ, ρ, g)) (r, a) + ρ * P.psi g r a +
      ((P.rw r).B (rowL r (P.core.X (σ, ρ, g))) a + (P.rw r).c a +
        ∑ t, if a = (P.rw r).d t then (P.rw r).φ t (rowL r (P.core.X (σ, ρ, g)) ((P.rw r).p t)) else 0) -
      ρ ^ 2 * ∑ b, P.Ab r a b * P.core.X (σ, ρ, g) (r, b) = 0 := by
  have h : P.data.gradΩ (σ, ρ, g) (P.core.X (σ, ρ, g)) = 0 := (P.stat_iff _ _).2 rfl
  have h' := P.grad_apply σ ρ g (P.core.X (σ, ρ, g)) r a
  rw [h, RowN.gr_apply' _ fun t => P.dual0 σ ρ g r _ ((P.ok r).hd t)] at h'
  exact h'.symm

end MProb

/-! ### The columns -/

/-- The fields of a time step. -/
inductive Fs | U | V | Z | Zh | W | Wh | P | Ph
  deriving DecidableEq, Fintype

open Fs

/-- The columns. -/
abbrev SK (M : ℕ) := Fin (M + 1) × Fs

/-- The pairing. -/
def Fs.pr : Fs → Fs
  | U => V | V => U | Z => Zh | Zh => Z | W => Wh | Wh => W | P => Ph | Ph => P

/-- The `L`-rows. -/
def sgdL (M : ℕ) : Lay (SK M) where
  prim a := match a.2 with | U => true | V => false | Z => true | Zh => false | W => true | Wh => false
                           | P => true | Ph => false
  pr a := (a.1, a.2.pr)
  ε _ := -1
  lev a := if a.1.val = M then 0 else match a.2 with
    | U => 5 * a.1.val + 3 | V => 5 * a.1.val + 3 | Z => 5 * a.1.val + 2 | Zh => 5 * a.1.val + 2
    | W => 0 | Wh => 0 | P => 0 | Ph => 0
  m := 5 * M + 1
  pr_pr := by rintro ⟨t, f⟩; cases f <;> rfl
  prim_pr := by rintro ⟨t, f⟩; cases f <;> rfl
  hε _ := by norm_num
  ε_pr _ := rfl
  lev_pr := by rintro ⟨t, f⟩; cases f <;> rfl
  lev_lt := by
    rintro ⟨t, f⟩
    have := t.2
    cases f <;> dsimp only <;> split_ifs <;> omega

/-- The `R`-rows. -/
def sgdR (M : ℕ) : Lay (SK M) where
  prim a := match a.2 with | U => false | V => true | Z => false | Zh => true | W => true | Wh => false
                           | P => true | Ph => false
  pr a := (a.1, a.2.pr)
  ε a := match a.2 with | U => -1 | V => -1 | _ => 1
  lev a := match a.2 with
    | W => 5 * a.1.val | Wh => 5 * a.1.val
    | Z => if a.1.val = M then 0 else 5 * a.1.val + 1 | Zh => if a.1.val = M then 0 else 5 * a.1.val + 1
    | U => if a.1.val = M then 0 else 5 * a.1.val + 4 | V => if a.1.val = M then 0 else 5 * a.1.val + 4
    | P => 0 | Ph => 0
  m := 5 * M + 1
  pr_pr := by rintro ⟨t, f⟩; cases f <;> rfl
  prim_pr := by rintro ⟨t, f⟩; cases f <;> rfl
  hε := by rintro ⟨t, f⟩; cases f <;> norm_num
  ε_pr := by rintro ⟨t, f⟩; cases f <;> rfl
  lev_pr := by rintro ⟨t, f⟩; cases f <;> rfl
  lev_lt := by
    rintro ⟨t, f⟩
    have := t.2
    cases f <;> dsimp only <;> (try split_ifs) <;> omega

/-- **The columns of SGD.** -/
def sgdCols (M : ℕ) : Cols (SK M) where
  YL := sgdL M
  YR := sgdR M
  A := univ.filter fun a => a.1.val ≠ M ∧ (a.2 = U ∨ a.2 = Zh)
  hm := rfl
  opp := by
    rintro ⟨t, f⟩ h
    cases f <;> simp [sgdL, sgdR] at h ⊢
  caL := by
    rintro ⟨t, f⟩ h hp
    simp only [mem_filter, mem_univ, true_and] at h
    cases f <;> simp [sgdL, sgdR, h.1] at h hp ⊢
  caR := by
    rintro ⟨t, f⟩ h hp
    simp only [mem_filter, mem_univ, true_and] at h
    cases f <;> simp [sgdL, sgdR, h.1] at h hp ⊢

lemma memS_U {M : ℕ} (t : Fin M) : ((t.castSucc, U) : SK M) ∈ (sgdCols M).A := by
  have := t.2; simp [sgdCols]; omega

lemma memS_Zh {M : ℕ} (t : Fin M) : ((t.castSucc, Zh) : SK M) ∈ (sgdCols M).A := by
  have := t.2; simp [sgdCols]; omega

lemma not_mem_A {M : ℕ} (t : Fin (M + 1)) {f : Fs} (h1 : f ≠ U) (h2 : f ≠ Zh) : ((t, f) : SK M) ∉ (sgdCols M).A := by
  simp [sgdCols, h1, h2]

lemma neF {M : ℕ} {t t' : Fin (M + 1)} {f f' : Fs} (h : f ≠ f') : ¬ ((t, f) : SK M) = (t', f') :=
  fun e => h (Prod.ext_iff.1 e).2

/-- A sum over the columns that is supported on `(t', f)`, `t' < M`. -/
lemma sum_colsS {M : ℕ} (F : SK M → ℝ) (f : Fs) (p : Fin M → Prop) [DecidablePred p]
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

/-- **`v_t` responds to a source of `g_{t'}` only if `t' < t`.** -/
lemma suppRS {M : ℕ} (V' : KP (sgdCols M)) (t : Fin M) (b : SK M) (h : V'.χR (t.castSucc, Zh) b ≠ 0) :
    ∃ t' : Fin M, b = (t'.castSucc, U) ∧ t' < t := by
  obtain ⟨-, hb, hp, hl⟩ := V'.cR _ _ h
  obtain ⟨t', f⟩ := b
  have hb' := hb
  simp only [sgdCols, mem_filter, mem_univ, true_and] at hb'
  have hlt := t'.2
  have ht := t.2
  have hM : t'.val < M := by have := hb'.1; omega
  have hf : f = U := by
    rcases hb'.2 with h | h
    · exact h
    · subst h; exact absurd hp (by simp [sgdCols, sgdR])
  subst hf
  refine ⟨⟨t'.val, hM⟩, rfl, ?_⟩
  have hl' := hl rfl
  have n1 : t'.val ≠ M := hM.ne
  have n2 : t.val ≠ M := ht.ne
  simp [sgdCols, sgdR, n1, n2] at hl'
  rw [Fin.lt_def]
  show t'.val < t.val
  omega

/-- **`ũ_t` responds to a source of `z_{t'}` only if `t' ≤ t`.** -/
lemma suppLS {M : ℕ} (V' : KP (sgdCols M)) (t : Fin M) (b : SK M) (h : V'.χL (t.castSucc, U) b ≠ 0) :
    ∃ t' : Fin M, b = (t'.castSucc, Zh) ∧ t' ≤ t := by
  obtain ⟨-, hb, hp, hl⟩ := V'.cL _ _ h
  obtain ⟨t', f⟩ := b
  have hb' := hb
  simp only [sgdCols, mem_filter, mem_univ, true_and] at hb'
  have hlt := t'.2
  have ht := t.2
  have hM : t'.val < M := by have := hb'.1; omega
  have hf : f = Zh := by
    rcases hb'.2 with h | h
    · subst h; exact absurd hp (by simp [sgdCols, sgdL])
    · exact h
  subst hf
  refine ⟨⟨t'.val, hM⟩, rfl, ?_⟩
  have hl' := hl rfl
  have n1 : t'.val ≠ M := hM.ne
  have n2 : t.val ≠ M := ht.ne
  simp [sgdCols, sgdL, n1, n2] at hl'
  rw [Fin.le_def]
  show t'.val ≤ t.val
  omega

/-! ### The data -/

/-- A mask entry as a number. -/
def bv (b : Bool) : ℝ := if b then 1 else 0

lemma abs_bv (b : Bool) : |bv b| ≤ 1 := by cases b <;> simp [bv]

lemma bv_sq (b : Bool) : bv b * bv b = bv b := by cases b <;> simp [bv]

lemma continuous_bv : Continuous bv := continuous_of_discreteTopology

/-- The row inputs: a label or a start, and a pattern. -/
abbrev Inp (M : ℕ) := ℝ × (Fin M → Bool)

/-- **The data of SGD**: `lp y = ℓ'(·; y)` and `rp = r'` as in `GDPop`, the step size `η`, the batch fraction `b`, and the
laws of `(y, s)` and `(w₀, c)`. The fields `w0` of `G` are not used. -/
structure SGDPop (M : ℕ) where
  G : GD ℝ ℝ
  b : ℝ
  hl0 : Continuous fun q : ℝ × ℝ => G.lp q.1 q.2
  hl1 : Continuous fun q : ℝ × ℝ => iteratedDeriv 1 (G.lp q.1) q.2
  PL : Measure (Inp M)
  PR : Measure (Inp M)
  pL : IsProbabilityMeasure PL
  pR : IsProbabilityMeasure PR
  mL : Integrable (fun x => |G.lp x.1 0| ^ 4) PL
  mR : Integrable (fun x => |x.1| ^ 4) PR
  α : ℝ
  hα : 0 ≤ α

namespace SGDPop

variable {M : ℕ} (D : SGDPop M)

/-- The coefficient of `ℓ'` on an `L`-row. -/
noncomputable def cfL (s : Fin M → Bool) (tk : Fin M × Fin 3) : ℝ :=
  if tk.2 = 0 then D.G.η / D.b * bv (s tk.1) else 0

/-- The coefficient of `r'` on an `R`-row. -/
noncomputable def cfR (tk : Fin M × Fin 3) : ℝ := if tk.2 = 0 then D.G.η else 0

/-- Minus the linear coefficient on an `R`-row. -/
def lnR (c : Fin M → Bool) (tk : Fin M × Fin 3) : ℝ :=
  if tk.2 = 0 then 1 else if tk.2 = 1 then -bv (c tk.1) else bv (c tk.1)

/-- The primal columns of the `R`-row functions: `w_t`, `g_t`, `w_t`. -/
def pR' (tk : Fin M × Fin 3) : SK M := if tk.2 = 1 then (tk.1.castSucc, V) else (tk.1.castSucc, W)

/-- The dual columns of the `R`-row functions: `ŵ_{t+1}`, `ŵ_{t+1}`, `v̂_t`. -/
def dR' (tk : Fin M × Fin 3) : SK M := if tk.2 = 2 then (tk.1.castSucc, Z) else (tk.1.succ, Wh)

/-- The pattern as a source. -/
noncomputable def pat (s : Fin M → Bool) : EuclideanSpace ℝ (SK M) := ∑ t, bv (s t) • ev (t.castSucc, Ph)

/-- The `L`-rows: `(η/b) s_t ℓ'(z_t; y)` at `û_t`, and the pattern. -/
noncomputable def rowsL (x : Inp M) : RowN (SK M) (Fin M × Fin 3) :=
  (sgdL M).row (pat x.2) (fun tk u => D.cfL x.2 tk * D.G.lp x.1 u - 0 * u) (fun tk => (tk.1.castSucc, Z))
    (fun tk => (tk.1.castSucc, V))
    fun _ => (contDiff_const.mul (D.G.hlp x.1)).sub (contDiff_const.mul contDiff_id)

/-- The `R`-rows: `-w₀` at `ŵ_0`; `ηr'(w_t) - w_t + c_t g_t` at `ŵ_{t+1}`; `-c_t w_t` at `v̂_t`; the pattern. -/
noncomputable def rowsR (x : Inp M) : RowN (SK M) (Fin M × Fin 3) :=
  (sgdR M).row (-x.1 • ev (0, Wh) - pat x.2) (fun tk u => D.cfR tk * D.G.rp u - lnR x.2 tk * u) pR' dR'
    fun _ => (contDiff_const.mul D.G.hrp).sub (contDiff_const.mul contDiff_id)

lemma rowsL_ok (x : Inp M) : (D.rowsL x).Ok (sgdL M) := by
  refine Lay.row_ok _ _ (fun t => rfl) (fun t => rfl) ?_ fun t => ?_
  · simp only [pat, map_sum, map_smul, RowN.Pr_ev]
    exact sum_eq_zero fun t _ => by simp [sgdL]
  · have := t.1.2
    simp [sgdL]
    split_ifs <;> omega

lemma rowsR_ok (x : Inp M) : (D.rowsR x).Ok (sgdR M) := by
  refine Lay.row_ok _ _ (fun t => ?_) (fun t => ?_) ?_ fun t => ?_
  · unfold pR'; split_ifs <;> rfl
  · unfold dR'; split_ifs <;> rfl
  · have h : (sgdR M).Pr (pat x.2) = 0 := by
      simp only [pat, map_sum, map_smul, RowN.Pr_ev]
      exact sum_eq_zero fun t _ => by simp [sgdR]
    rw [map_sub, h, map_smul, RowN.Pr_ev]
    simp [sgdR]
  · obtain ⟨t, k⟩ := t
    have := t.2
    fin_cases k <;> simp [pR', dR', sgdR] <;> (try split_ifs) <;> omega

/-- The bound on the coefficients. -/
noncomputable def cm : ℝ := |D.G.η| + |D.G.η / D.b|

lemma cm_nonneg : 0 ≤ D.cm := by unfold cm; positivity

lemma abs_cfL (s : Fin M → Bool) (tk : Fin M × Fin 3) : |D.cfL s tk| ≤ D.cm := by
  unfold cfL cm
  split_ifs
  · rw [abs_mul]
    have h := mul_le_mul_of_nonneg_left (abs_bv (s tk.1)) (abs_nonneg (D.G.η / D.b))
    have := abs_nonneg D.G.η
    linarith
  · rw [abs_zero]; positivity

lemma abs_cfR (tk : Fin M × Fin 3) : |D.cfR tk| ≤ D.cm := by
  unfold cfR cm
  have := abs_nonneg (D.G.η / D.b)
  split_ifs
  · linarith
  · rw [abs_zero]; positivity

lemma abs_lnR (c : Fin M → Bool) (tk : Fin M × Fin 3) : |lnR c tk| ≤ 1 := by
  unfold lnR
  split_ifs
  · simp
  · rw [abs_neg]; exact abs_bv _
  · exact abs_bv _

lemma bd_row {f : ℝ → ℝ} (hf : ContDiff ℝ 4 f) (hb : ∀ k ∈ ({1, 2, 3} : Finset ℕ), ∀ x,
    |iteratedDeriv k f x| ≤ D.G.C) (hg : PolyGrowth (iteratedDeriv 4 f)) {a l : ℝ} (ha : |a| ≤ D.cm) (hl : |l| ≤ 1) :
    (∀ x, |iteratedDeriv 1 (fun x => a * f x - l * x) x| ≤ D.cm * D.G.C + 1) ∧
    (∀ x, |iteratedDeriv 2 (fun x => a * f x - l * x) x| ≤ D.cm * D.G.C) ∧
    (∀ x, |iteratedDeriv 3 (fun x => a * f x - l * x) x| ≤ D.cm * D.G.C) ∧
    PolyGrowth (iteratedDeriv 4 fun x => a * f x - l * x) := by
  obtain ⟨h1, h2, h3, h4⟩ := GD.bd_aff hf hb hg a l hl
  have h := mul_le_mul_of_nonneg_right ha D.G.C_nonneg
  exact ⟨fun x => (h1 x).trans (by linarith), fun x => (h2 x).trans h, fun x => (h3 x).trans h, h4⟩

lemma continuous_bv_snd (t : Fin M) : Continuous fun x : Inp M => bv (x.2 t) :=
  continuous_bv.comp ((continuous_apply t).comp continuous_snd)

lemma continuous_pat : Continuous fun x : Inp M => pat x.2 :=
  continuous_finsetSum _ fun t _ => (continuous_bv_snd t).smul continuous_const

lemma continuous_cfL (tk : Fin M × Fin 3) : Continuous fun x : Inp M => D.cfL x.2 tk := by
  unfold cfL
  split_ifs
  · exact continuous_const.mul (continuous_bv_snd _)
  · exact continuous_const

lemma continuous_lnR (tk : Fin M × Fin 3) : Continuous fun x : Inp M => lnR x.2 tk := by
  unfold lnR
  split_ifs
  · exact continuous_const
  · exact (continuous_bv_snd _).neg
  · exact continuous_bv_snd _

/-- The `L`-rows as a family. -/
noncomputable def famL : RowFam (Inp M) (sgdCols M).YL (Fin M × Fin 3) where
  R := D.rowsL
  ok := D.rowsL_ok
  cB := 1
  c₁ := D.cm * D.G.C + 1
  c₂ := D.cm * D.G.C
  c₃ := D.cm * D.G.C
  hcB := zero_le_one
  hc₁ := by have := D.G.C_nonneg; have := D.cm_nonneg; positivity
  hB _ := (sgdL M).norm_Js_le
  hbd x := by
    have h := fun tk => D.bd_row (D.G.hlp x.1) (D.G.bl x.1) (D.G.gl x.1) (D.abs_cfL x.2 tk) (l := 0) (by simp)
    exact ⟨fun tk => (h tk).1, fun tk => (h tk).2.1, fun tk => (h tk).2.2.1, fun tk => (h tk).2.2.2⟩
  cont_gr := cont_gr_of D.rowsL D.rowsL_ok
    (B := (sgdL M).Js) (p := fun tk => (tk.1.castSucc, Z)) (d := fun tk => (tk.1.castSucc, Fs.V))
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) continuous_pat fun tk => by
      have e : ∀ q : Inp M × ℝ, (D.rowsL q.1).D 0 tk q.2 =
          D.cfL q.1.2 tk * D.G.lp q.1.1 q.2 - 0 * q.2 := fun q => by
        unfold RowN.D; rw [iteratedDeriv_zero]; rfl
      simp_rw [e]
      exact (((D.continuous_cfL tk).comp continuous_fst).mul (Continuous.comp (g := fun q : ℝ × ℝ => D.G.lp q.1 q.2)
        (f := fun q : Inp M × ℝ => (q.1.1, q.2)) D.hl0
        ((continuous_fst.comp continuous_fst).prodMk continuous_snd))).sub (continuous_const.mul continuous_snd)
  cont_d := cont_d_of D.rowsL D.rowsL_ok
    (B := (sgdL M).Js) (p := fun tk => (tk.1.castSucc, Z)) (d := fun tk => (tk.1.castSucc, Fs.V))
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) fun tk => by
      have e : ∀ q : Inp M × ℝ, (D.rowsL q.1).D 1 tk q.2 =
          D.cfL q.1.2 tk * iteratedDeriv 1 (D.G.lp q.1.1) q.2 - 0 := fun q =>
        (iter_aff (D.G.hlp q.1.1) (D.cfL q.1.2 tk) 0).1 q.2
      simp_rw [e]
      exact (((D.continuous_cfL tk).comp continuous_fst).mul
        (Continuous.comp (g := fun q : ℝ × ℝ => iteratedDeriv 1 (D.G.lp q.1) q.2)
        (f := fun q : Inp M × ℝ => (q.1.1, q.2)) D.hl1
        ((continuous_fst.comp continuous_fst).prodMk continuous_snd))).sub continuous_const

/-- The `R`-rows as a family. -/
noncomputable def famR : RowFam (Inp M) (sgdCols M).YR (Fin M × Fin 3) where
  R := D.rowsR
  ok := D.rowsR_ok
  cB := 1
  c₁ := D.cm * D.G.C + 1
  c₂ := D.cm * D.G.C
  c₃ := D.cm * D.G.C
  hcB := zero_le_one
  hc₁ := by have := D.G.C_nonneg; have := D.cm_nonneg; positivity
  hB _ := (sgdR M).norm_Js_le
  hbd x := by
    have h := fun tk => D.bd_row D.G.hrp D.G.br D.G.gr (D.abs_cfR tk) (abs_lnR x.2 tk)
    exact ⟨fun tk => (h tk).1, fun tk => (h tk).2.1, fun tk => (h tk).2.2.1, fun tk => (h tk).2.2.2⟩
  cont_gr := cont_gr_of D.rowsR D.rowsR_ok
    (B := (sgdR M).Js) (p := pR') (d := dR')
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    ((continuous_fst.neg.smul continuous_const).sub continuous_pat) fun tk => by
      have e : ∀ q : Inp M × ℝ, (D.rowsR q.1).D 0 tk q.2 =
          D.cfR tk * D.G.rp q.2 - lnR q.1.2 tk * q.2 := fun q => by
        unfold RowN.D; rw [iteratedDeriv_zero]; rfl
      simp_rw [e]
      exact (continuous_const.mul (D.G.hrp.continuous.comp continuous_snd)).sub
        (((continuous_lnR tk).comp continuous_fst).mul continuous_snd)
  cont_d := cont_d_of D.rowsR D.rowsR_ok
    (B := (sgdR M).Js) (p := pR') (d := dR')
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) fun tk => by
      have e : ∀ q : Inp M × ℝ, (D.rowsR q.1).D 1 tk q.2 =
          D.cfR tk * iteratedDeriv 1 D.G.rp q.2 - lnR q.1.2 tk := fun q =>
        (iter_aff D.G.hrp (D.cfR tk) (lnR q.1.2 tk)).1 q.2
      simp_rw [e]
      exact (continuous_const.mul ((D.G.hrp.continuous_iteratedDeriv 1 (by norm_num)).comp continuous_snd)).sub
        ((continuous_lnR tk).comp continuous_fst)

/-! ### Moments -/

lemma norm_pat (s : Fin M → Bool) : ‖pat s‖ ≤ M := by
  refine (norm_sum_le _ _).trans ?_
  refine (sum_le_sum (g := fun _ => (1:ℝ)) fun t _ => ?_).trans (by simp)
  rw [norm_smul, norm_ev, mul_one]
  exact abs_bv _

lemma norm_grL (x : Inp M) : ‖(D.rowsL x).gr 0‖ ≤ (3 * M * D.cm) * |D.G.lp x.1 0| + M := by
  refine (norm_gr0_le (D.rowsL x)).trans ?_
  have h1 : ‖(D.rowsL x).c‖ ≤ M := norm_pat x.2
  have h2 : ∑ tk : Fin M × Fin 3, |(D.rowsL x).φ tk 0| ≤ ∑ tk : Fin M × Fin 3, D.cm * |D.G.lp x.1 0| :=
    sum_le_sum fun tk _ => by
      show |D.cfL x.2 tk * D.G.lp x.1 0 - 0 * 0| ≤ _
      rw [mul_zero, sub_zero, abs_mul]
      exact mul_le_mul_of_nonneg_right (D.abs_cfL _ _) (abs_nonneg _)
  rw [sum_const, card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul] at h2
  push_cast at h2
  linarith

lemma norm_grR (x : Inp M) : ‖(D.rowsR x).gr 0‖ ≤ 1 * |x.1| + (M + 3 * M * (D.cm * |D.G.rp 0|)) := by
  refine (norm_gr0_le (D.rowsR x)).trans ?_
  have h1 : ‖(D.rowsR x).c‖ ≤ |x.1| + M := by
    refine (norm_sub_le _ _).trans (add_le_add ?_ (norm_pat x.2))
    rw [norm_smul, norm_ev, mul_one, norm_neg, Real.norm_eq_abs]
  have h2 : ∑ tk : Fin M × Fin 3, |(D.rowsR x).φ tk 0| ≤ ∑ tk : Fin M × Fin 3, D.cm * |D.G.rp 0| :=
    sum_le_sum fun tk _ => by
      show |D.cfR tk * D.G.rp 0 - lnR x.2 tk * 0| ≤ _
      rw [mul_zero, sub_zero, abs_mul]
      exact mul_le_mul_of_nonneg_right (D.abs_cfR _) (abs_nonneg _)
  rw [sum_const, card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul] at h2
  push_cast at h2
  linarith

/-- `‖∇f_x(0)‖² ∈ L²` if `‖∇f_x(0)‖ ≤ a|h(x)| + b` with `h ∈ L⁴`. -/
lemma memLp_g0' {K τ Ξ : Type*} [Fintype K] [Fintype τ] [DecidableEq K] [TopologicalSpace Ξ] [MeasurableSpace Ξ]
    [OpensMeasurableSpace Ξ] [SecondCountableTopology Ξ] {Y : Lay K} (F : RowFam Ξ Y τ) (P : Measure Ξ)
    [IsProbabilityMeasure P] {h : Ξ → ℝ} (hh : Integrable (fun x => |h x| ^ 4) P) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hle : ∀ x, ‖(F.R x).gr 0‖ ≤ a * |h x| + b) : MemLp (g0sq F) 2 P := by
  have hc := continuous_g0sq F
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

lemma memL : MemLp (g0sq D.famL) 2 D.PL := by
  have := D.pL
  have := D.cm_nonneg
  exact memLp_g0' D.famL D.PL D.mL (a := 3 * M * D.cm) (b := M) (by positivity) (by positivity) D.norm_grL

lemma memR : MemLp (g0sq D.famR) 2 D.PR := by
  have := D.pR
  have := D.cm_nonneg
  exact memLp_g0' D.famR D.PR D.mR (h := fun x => x.1) (a := 1) (b := M + 3 * M * (D.cm * |D.G.rp 0|))
    zero_le_one (by positivity) D.norm_grR

/-- **The population problem of SGD.** The expectations include the patterns. -/
noncomputable def pop : PopProb (sgdCols M) (Fin M × Fin 3) (Inp M) (Inp M) where
  FL := D.famL
  FR := D.famR
  PL := D.PL
  PR := D.PR
  pL := D.pL
  pR := D.pR
  α := D.α
  hα := D.hα
  iL := by have := D.pL; exact D.memL.integrable one_le_two
  iR := by have := D.pR; exact D.memR.integrable one_le_two

/-- **`thm:sgd`(i), the fixed point**: the fixed-point map has exactly one fixed point in `𝒦`. -/
theorem fp_exists_unique : ∃! V : KP (sgdCols M), D.pop.Φ V = V :=
  ⟨D.pop.fp, D.pop.fp_spec, fun _ h => D.pop.fp_unique h⟩

/-! ### The masked recursion -/

section Rec

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable (Q : KP (sgdCols M)) (ξ : ι → Inp M) (ς : κ → Inp M) (σ ρ : ℝ) (g : Fin (NC ι κ (SK M) + 1) → ℝ)

/-- The path with row inputs `ξ_i = (y_i, s_i)` and `ς_j = (w_{0,j}, c_j)`, and any order parameters in `𝒦`. -/
noncomputable def path : MProb ι κ (SK M) (Fin M × Fin 3) := D.pop.inst Q ξ ς

/-- The stationary point at `θ = (σ, ρ, g)`. -/
noncomputable def xs : EuclideanSpace ℝ ((ι ⊕ κ) × SK M) := (D.path Q ξ ς).core.X (σ, ρ, g)

/-- **The dual components vanish.** -/
theorem dual_zero (r : ι ⊕ κ) (a : SK M) (h : ((sgdCols M).side r).prim a = false) :
    D.xs Q ξ ς σ ρ g (r, a) = 0 := (D.path Q ξ ς).dual0 σ ρ g r a h

lemma pat_apply (s : Fin M → Bool) (t : Fin (M + 1)) (f : Fs) : pat s (t, f) =
    ∑ t' : Fin M, if ((t, f) : SK M) = (t'.castSucc, Ph) then bv (s t') else 0 := by
  unfold pat
  rw [WithLp.ofLp_sum, Finset.sum_apply]
  refine sum_congr rfl fun t' _ => ?_
  rw [PiLp.smul_apply, ev_apply, smul_eq_mul]
  split_ifs <;> simp

lemma pat_Ph (s : Fin M → Bool) (t : Fin M) : pat s (t.castSucc, Ph) = bv (s t) := by
  rw [pat_apply, sum_eq_single t (fun t' _ hne => if_neg fun e =>
    hne (Fin.castSucc_injective _ (Prod.ext_iff.1 e).1).symm) (by simp), if_pos rfl]

lemma pat_ne (s : Fin M → Bool) (t : Fin (M + 1)) {f : Fs} (hf : f ≠ Ph) : pat s (t, f) = 0 := by
  rw [pat_apply]
  exact sum_eq_zero fun t' _ => if_neg fun e => hf (Prod.ext_iff.1 e).2

/-- **`thm:sgd`(i): `‖H⁻¹‖ ≤ (1 + β)^{5M}`** at the stationary point, for every `θ`. -/
theorem hop_le (θ : Frozen.Par (NC ι κ (SK M))) (y : EuclideanSpace ℝ ((ι ⊕ κ) × SK M)) :
    ‖y‖ ≤ (1 + CData.βb (D.path Q ξ ς).data (D.path Q ξ ς).cH θ) ^ (5 * M) *
      ‖(D.path Q ξ ς).core.Hop θ ((D.path Q ξ ς).core.X θ) y‖ := (D.path Q ξ ς).core.norm_le_Hop θ y

/-- The terms of an uncoupled equation that come from the couplings vanish. -/
lemma off {r : ι ⊕ κ} {a : SK M} (ha : a ∉ (sgdCols M).A) :
    σ * (∑ c, g c • (D.path Q ξ ς).Mc c) (D.xs Q ξ ς σ ρ g) (r, a) + ρ * (D.path Q ξ ς).psi g r a = 0 ∧
    ρ ^ 2 * ∑ b, (D.path Q ξ ς).Ab r a b * D.xs Q ξ ς σ ρ g (r, b) = 0 := by
  have ha' : a ∉ (D.path Q ξ ς).S.A := ha
  refine ⟨?_, ?_⟩
  · rw [(D.path Q ξ ς).psi_off g r ha']
    rcases r with i | j
    · rw [MProb.sumM_L, if_neg ha']; ring
    · rw [MProb.sumM_R, if_neg ha']; ring
  · rw [sum_eq_zero fun b _ => by rw [(D.path Q ξ ς).Ab_off r ha' b, zero_mul], mul_zero]

/-- The row-local part of an `L`-equation. -/
lemma rowL_eq (x : Inp M) (y : EuclideanSpace ℝ (SK M)) (a : SK M) :
    (D.rowsL x).B y a + (D.rowsL x).c a +
      (∑ tk, if a = (D.rowsL x).d tk then (D.rowsL x).φ tk (y ((D.rowsL x).p tk)) else 0) =
    -y (a.1, a.2.pr) + pat x.2 a + ∑ t : Fin M, if a = (t.castSucc, V) then
      D.G.η / D.b * bv (x.2 t) * D.G.lp x.1 (y (t.castSucc, Z)) else 0 := by
  congr 1
  · congr 1
    show (-1 : ℝ) * y (a.1, a.2.pr) = _
    rw [neg_one_mul]
  · rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun t _ => ?_
    rw [Fin.sum_univ_three]
    show (if a = (t.castSucc, V) then D.cfL x.2 (t, 0) * D.G.lp x.1 (y (t.castSucc, Z)) - 0 * _ else 0) +
      (if a = (t.castSucc, V) then D.cfL x.2 (t, 1) * D.G.lp x.1 (y (t.castSucc, Z)) - 0 * _ else 0) +
      (if a = (t.castSucc, V) then D.cfL x.2 (t, 2) * D.G.lp x.1 (y (t.castSucc, Z)) - 0 * _ else 0) = _
    simp [cfL]

/-- The row-local part of an `R`-equation. -/
lemma rowR_eq (x : Inp M) (y : EuclideanSpace ℝ (SK M)) (a : SK M) :
    (D.rowsR x).B y a + (D.rowsR x).c a +
      (∑ tk, if a = (D.rowsR x).d tk then (D.rowsR x).φ tk (y ((D.rowsR x).p tk)) else 0) =
    (sgdR M).ε a * y (a.1, a.2.pr) + ((if a = (0, Wh) then -x.1 else 0) - pat x.2 a) + ∑ t : Fin M,
      ((if a = (t.succ, Wh) then D.G.η * D.G.rp (y (t.castSucc, W)) - y (t.castSucc, W) +
        bv (x.2 t) * y (t.castSucc, V) else 0) +
        if a = (t.castSucc, Z) then -(bv (x.2 t) * y (t.castSucc, W)) else 0) := by
  congr 1
  · congr 1
    show (-x.1 • ev ((0, Wh) : SK M) - pat x.2 : EuclideanSpace ℝ (SK M)) a = _
    rw [PiLp.sub_apply, PiLp.smul_apply, ev_apply, smul_eq_mul]
    congr 1
    split_ifs <;> ring
  · rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun t _ => ?_
    rw [Fin.sum_univ_three]
    show (if a = (t.succ, Wh) then D.cfR (t, 0) * D.G.rp (y (t.castSucc, W)) - lnR x.2 (t, 0) * y (t.castSucc, W)
        else 0) +
      (if a = (t.succ, Wh) then D.cfR (t, 1) * D.G.rp (y (t.castSucc, V)) - lnR x.2 (t, 1) * y (t.castSucc, V)
        else 0) +
      (if a = (t.castSucc, Z) then D.cfR (t, 2) * D.G.rp (y (t.castSucc, W)) - lnR x.2 (t, 2) * y (t.castSucc, W)
        else 0) = _
    simp only [cfR, lnR]
    simp only [if_true, Fin.isValue, one_ne_zero, if_false, zero_mul, one_mul,
      show (2 : Fin 3) ≠ 0 from by decide, show (2 : Fin 3) ≠ 1 from by decide]
    split_ifs <;> ring

lemma eqL (i : ι) (a : SK M) :
    σ * (∑ c, g c • (D.path Q ξ ς).Mc c) (D.xs Q ξ ς σ ρ g) (Sum.inl i, a) +
      ρ * (D.path Q ξ ς).psi g (Sum.inl i) a +
      (-D.xs Q ξ ς σ ρ g (Sum.inl i, (a.1, a.2.pr)) + pat (ξ i).2 a + ∑ t : Fin M, if a = (t.castSucc, V) then
        D.G.η / D.b * bv ((ξ i).2 t) * D.G.lp (ξ i).1 (D.xs Q ξ ς σ ρ g (Sum.inl i, (t.castSucc, Z))) else 0) -
      ρ ^ 2 * ∑ b, (D.path Q ξ ς).Ab (Sum.inl i) a b * D.xs Q ξ ς σ ρ g (Sum.inl i, b) = 0 := by
  have h := (D.path Q ξ ς).eqn σ ρ g (Sum.inl i) a
  have h' := D.rowL_eq (ξ i) (rowL (Sum.inl i) (D.xs Q ξ ς σ ρ g)) a
  refine Eq.trans ?_ h
  congr 2
  exact h'.symm

lemma eqR (j : κ) (a : SK M) :
    σ * (∑ c, g c • (D.path Q ξ ς).Mc c) (D.xs Q ξ ς σ ρ g) (Sum.inr j, a) +
      ρ * (D.path Q ξ ς).psi g (Sum.inr j) a +
      ((sgdR M).ε a * D.xs Q ξ ς σ ρ g (Sum.inr j, (a.1, a.2.pr)) +
        ((if a = (0, Wh) then -(ς j).1 else 0) - pat (ς j).2 a) + ∑ t : Fin M,
      ((if a = (t.succ, Wh) then D.G.η * D.G.rp (D.xs Q ξ ς σ ρ g (Sum.inr j, (t.castSucc, W))) -
          D.xs Q ξ ς σ ρ g (Sum.inr j, (t.castSucc, W)) +
        bv ((ς j).2 t) * D.xs Q ξ ς σ ρ g (Sum.inr j, (t.castSucc, V)) else 0) +
        if a = (t.castSucc, Z) then -(bv ((ς j).2 t) * D.xs Q ξ ς σ ρ g (Sum.inr j, (t.castSucc, W))) else 0)) -
      ρ ^ 2 * ∑ b, (D.path Q ξ ς).Ab (Sum.inr j) a b * D.xs Q ξ ς σ ρ g (Sum.inr j, b) = 0 := by
  have h := (D.path Q ξ ς).eqn σ ρ g (Sum.inr j) a
  have h' := D.rowR_eq (ς j) (rowL (Sum.inr j) (D.xs Q ξ ς σ ρ g)) a
  refine Eq.trans ?_ h
  congr 2
  exact h'.symm

/-- `z_t = √s (Xv_t) + √(1-s) γ + (1-s) · memory`, where `σ = √s`, `ρ = √(1-s)`. -/
theorem rec_z (i : ι) (t : Fin M) : D.xs Q ξ ς σ ρ g (Sum.inl i, (t.castSucc, Z)) =
    σ * ∑ j, MProb.Xm g i j * D.xs Q ξ ς σ ρ g (Sum.inr j, (t.castSucc, Zh)) +
      ρ * (D.path Q ξ ς).psi g (Sum.inl i) (t.castSucc, Zh) -
      ρ ^ 2 * ∑ t' ∈ univ.filter (· < t), Q.χR (t.castSucc, Zh) (t'.castSucc, U) *
        D.xs Q ξ ς σ ρ g (Sum.inl i, (t'.castSucc, U)) := by
  have h := D.eqL Q ξ ς σ ρ g i (t.castSucc, Zh)
  have hA : ∑ b, (D.path Q ξ ς).Ab (Sum.inl i) (t.castSucc, Zh) b * D.xs Q ξ ς σ ρ g (Sum.inl i, b) =
      ∑ t' ∈ univ.filter (· < t), Q.χR (t.castSucc, Zh) (t'.castSucc, U) *
        D.xs Q ξ ς σ ρ g (Sum.inl i, (t'.castSucc, U)) :=
    sum_colsS (fun b => (D.path Q ξ ς).Ab (Sum.inl i) (t.castSucc, Zh) b * D.xs Q ξ ς σ ρ g (Sum.inl i, b)) U
      (· < t) fun b hb => suppRS Q t b (left_ne_zero_of_mul hb)
  rw [MProb.sumM_L, if_pos (show _ ∈ (D.path Q ξ ς).S.A from memS_Zh t), hA, pat_ne _ _ (by decide),
    sum_eq_zero (s := (univ : Finset (Fin M)))
      (fun t' _ => if_neg (neF (by decide)))] at h
  simp only [Fs.pr] at h
  linarith

/-- `ũ_t = (η/b) s_t ℓ'(z_t; y)`. -/
theorem rec_u (i : ι) (t : Fin M) : D.xs Q ξ ς σ ρ g (Sum.inl i, (t.castSucc, U)) =
    D.G.η / D.b * bv ((ξ i).2 t) * D.G.lp (ξ i).1 (D.xs Q ξ ς σ ρ g (Sum.inl i, (t.castSucc, Z))) := by
  have h := D.eqL Q ξ ς σ ρ g i (t.castSucc, V)
  obtain ⟨h1, h2⟩ := D.off Q ξ ς σ ρ g (r := Sum.inl i) (not_mem_A t.castSucc (f := V) (by decide) (by decide))
  rw [h1, h2, pat_ne _ _ (by decide), sum_eq_single t (fun t' _ hne => if_neg fun e =>
    hne (Fin.castSucc_injective _ (Prod.ext_iff.1 e).1).symm) (by simp), if_pos rfl] at h
  simp only [Fs.pr] at h
  linarith

/-- The pattern of an `L`-row. -/
theorem rec_PL (i : ι) (t : Fin M) : D.xs Q ξ ς σ ρ g (Sum.inl i, (t.castSucc, P)) = bv ((ξ i).2 t) := by
  have h := D.eqL Q ξ ς σ ρ g i (t.castSucc, Ph)
  obtain ⟨h1, h2⟩ := D.off Q ξ ς σ ρ g (r := Sum.inl i) (not_mem_A t.castSucc (f := Ph) (by decide) (by decide))
  rw [h1, h2, pat_Ph, sum_eq_zero (s := (univ : Finset (Fin M))) (fun t' _ => if_neg (neF (by decide)))] at h
  simp only [Fs.pr] at h
  linarith

/-- `g_t = √s (Xᵀũ_t) + √(1-s) γ + (1-s) · memory`. -/
theorem rec_g (j : κ) (t : Fin M) : D.xs Q ξ ς σ ρ g (Sum.inr j, (t.castSucc, V)) =
    σ * ∑ i, MProb.Xm g i j * D.xs Q ξ ς σ ρ g (Sum.inl i, (t.castSucc, U)) +
      ρ * (D.path Q ξ ς).psi g (Sum.inr j) (t.castSucc, U) -
      ρ ^ 2 * ∑ t' ∈ univ.filter (· ≤ t), (Fintype.card ι : ℝ) / Fintype.card κ *
        Q.χL (t.castSucc, U) (t'.castSucc, Zh) * D.xs Q ξ ς σ ρ g (Sum.inr j, (t'.castSucc, Zh)) := by
  have h := D.eqR Q ξ ς σ ρ g j (t.castSucc, U)
  have hA : ∑ b, (D.path Q ξ ς).Ab (Sum.inr j) (t.castSucc, U) b * D.xs Q ξ ς σ ρ g (Sum.inr j, b) =
      ∑ t' ∈ univ.filter (· ≤ t), (Fintype.card ι : ℝ) / Fintype.card κ *
        Q.χL (t.castSucc, U) (t'.castSucc, Zh) * D.xs Q ξ ς σ ρ g (Sum.inr j, (t'.castSucc, Zh)) :=
    sum_colsS (fun b => (D.path Q ξ ς).Ab (Sum.inr j) (t.castSucc, U) b * D.xs Q ξ ς σ ρ g (Sum.inr j, b)) Zh
      (· ≤ t) fun b hb => suppLS Q t b (right_ne_zero_of_mul (left_ne_zero_of_mul hb))
  rw [MProb.sumM_R, if_pos (show _ ∈ (D.path Q ξ ς).S.A from memS_U t), hA, pat_ne _ _ (by decide),
    if_neg (show ((t.castSucc, U) : SK M) ≠ (0, Wh) from neF (by decide)),
    sum_eq_zero (s := (univ : Finset (Fin M))) (fun t' _ => by
      rw [if_neg (neF (by decide)),
        if_neg (neF (by decide)), add_zero])] at h
  have hε : (sgdR M).ε (t.castSucc, U) = -1 := rfl
  rw [hε] at h
  simp only [Fs.pr] at h
  linarith

/-- `v_t = c_t w_t`. -/
theorem rec_v (j : κ) (t : Fin M) : D.xs Q ξ ς σ ρ g (Sum.inr j, (t.castSucc, Zh)) =
    bv ((ς j).2 t) * D.xs Q ξ ς σ ρ g (Sum.inr j, (t.castSucc, W)) := by
  have h := D.eqR Q ξ ς σ ρ g j (t.castSucc, Z)
  obtain ⟨h1, h2⟩ := D.off Q ξ ς σ ρ g (r := Sum.inr j) (not_mem_A t.castSucc (f := Z) (by decide) (by decide))
  rw [h1, h2, pat_ne _ _ (by decide),
    if_neg (show ((t.castSucc, Z) : SK M) ≠ (0, Wh) from neF (by decide)),
    sum_eq_single t (fun t' _ hne => by
      rw [if_neg (neF (by decide)),
        if_neg (fun e => hne (Fin.castSucc_injective _ (Prod.ext_iff.1 e).1).symm), add_zero]) (by simp),
    if_neg (neF (by decide)), if_pos rfl] at h
  have hε : (sgdR M).ε (t.castSucc, Z) = 1 := rfl
  rw [hε] at h
  simp only [Fs.pr] at h
  linarith

/-- The pattern of an `R`-row. -/
theorem rec_PR (j : κ) (t : Fin M) : D.xs Q ξ ς σ ρ g (Sum.inr j, (t.castSucc, P)) = bv ((ς j).2 t) := by
  have h := D.eqR Q ξ ς σ ρ g j (t.castSucc, Ph)
  obtain ⟨h1, h2⟩ := D.off Q ξ ς σ ρ g (r := Sum.inr j) (not_mem_A t.castSucc (f := Ph) (by decide) (by decide))
  rw [h1, h2, pat_Ph,
    if_neg (show ((t.castSucc, Ph) : SK M) ≠ (0, Wh) from neF (by decide)),
    sum_eq_zero (s := (univ : Finset (Fin M))) (fun t' _ => by
      rw [if_neg (neF (by decide)),
        if_neg (neF (by decide)), add_zero])] at h
  have hε : (sgdR M).ε (t.castSucc, Ph) = 1 := rfl
  rw [hε] at h
  simp only [Fs.pr] at h
  linarith

/-- The start, `w_0 = w_0^{in}`. -/
theorem rec_w0 (j : κ) : D.xs Q ξ ς σ ρ g (Sum.inr j, (0, W)) = (ς j).1 := by
  have h := D.eqR Q ξ ς σ ρ g j (0, Wh)
  obtain ⟨h1, h2⟩ := D.off Q ξ ς σ ρ g (r := Sum.inr j) (not_mem_A (0 : Fin (M + 1)) (f := Wh) (by decide) (by decide))
  rw [h1, h2, pat_ne _ _ (by decide), if_pos rfl,
    sum_eq_zero (s := (univ : Finset (Fin M))) (fun t' _ => by
      rw [if_neg (fun e => absurd (Prod.ext_iff.1 e).1 (Fin.succ_ne_zero t').symm),
        if_neg (neF (by decide)), add_zero])] at h
  have hε : (sgdR M).ε (0, Wh) = 1 := rfl
  rw [hε] at h
  simp only [Fs.pr] at h
  linarith

/-- `w_{t+1} = w_t - ηr'(w_t) - c_t g_t`. -/
theorem rec_w (j : κ) (t : Fin M) : D.xs Q ξ ς σ ρ g (Sum.inr j, (t.succ, W)) =
    D.xs Q ξ ς σ ρ g (Sum.inr j, (t.castSucc, W)) - D.G.η * D.G.rp (D.xs Q ξ ς σ ρ g (Sum.inr j, (t.castSucc, W))) -
      bv ((ς j).2 t) * D.xs Q ξ ς σ ρ g (Sum.inr j, (t.castSucc, V)) := by
  have h := D.eqR Q ξ ς σ ρ g j (t.succ, Wh)
  obtain ⟨h1, h2⟩ := D.off Q ξ ς σ ρ g (r := Sum.inr j) (not_mem_A t.succ (f := Wh) (by decide) (by decide))
  rw [h1, h2, pat_ne _ _ (by decide),
    if_neg (show ((t.succ, Wh) : SK M) ≠ (0, Wh) from fun e => Fin.succ_ne_zero t (Prod.ext_iff.1 e).1),
    sum_eq_single t (fun t' _ hne => by
      rw [if_neg (fun e => hne (Fin.succ_injective _ (Prod.ext_iff.1 e).1).symm),
        if_neg (neF (by decide)), add_zero]) (by simp),
    if_pos rfl, if_neg (neF (by decide))] at h
  have hε : (sgdR M).ε (t.succ, Wh) = 1 := rfl
  rw [hε] at h
  simp only [Fs.pr] at h
  linarith

end Rec

/-! ### The trajectory of SGD -/

section Traj

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

/-- **A step of `eq:sgd`** with the mask `B`:
`w ↦ w - ηr'(w) - (η/b)(B ⊙ X)ᵀℓ'((B ⊙ X)w; y)`. -/
noncomputable def sgdStep (y : ι → ℝ) (B X : ι → κ → ℝ) (w : κ → ℝ) (j : κ) : ℝ :=
  w j - D.G.η * D.G.rp (w j) - D.G.η / D.b * ∑ i, B i j * X i j * D.G.lp (y i) (∑ k, B i k * X i k * w k)

/-- The rank-one mask `s_t c_tᵀ`. -/
noncomputable def mask (ξ : ι → Inp M) (ς : κ → Inp M) (t : Fin M) (i : ι) (j : κ) : ℝ :=
  bv ((ξ i).2 t) * bv ((ς j).2 t)

/-- **The trajectory of SGD** for `t ≤ M`. It is constant afterwards. -/
noncomputable def traj (ξ : ι → Inp M) (ς : κ → Inp M) (X : ι → κ → ℝ) : ℕ → κ → ℝ
  | 0 => fun j => (ς j).1
  | t + 1 => if h : t < M then
      D.sgdStep (fun i => (ξ i).1) (mask ξ ς ⟨t, h⟩) X (traj ξ ς X t) else traj ξ ς X t

lemma traj_zero (ξ : ι → Inp M) (ς : κ → Inp M) (X : ι → κ → ℝ) (j : κ) : D.traj ξ ς X 0 j = (ς j).1 := rfl

lemma traj_succ (ξ : ι → Inp M) (ς : κ → Inp M) (X : ι → κ → ℝ) (t : Fin M) :
    D.traj ξ ς X (t.val + 1) = D.sgdStep (fun i => (ξ i).1) (mask ξ ς t) X (D.traj ξ ς X t.val) := by
  rw [traj, dif_pos t.2]

/-- For a rank-one mask, the step only uses `v = c ⊙ w`, `z = Xv` and `ũ = (η/b) s ⊙ ℓ'(z; y)`. -/
lemma sgdStep_mask (ξ : ι → Inp M) (ς : κ → Inp M) (X : ι → κ → ℝ) (t : Fin M) (w : κ → ℝ) (j : κ) :
    D.sgdStep (fun i => (ξ i).1) (mask ξ ς t) X w j = w j - D.G.η * D.G.rp (w j) -
      bv ((ς j).2 t) * ∑ i, X i j * (D.G.η / D.b * bv ((ξ i).2 t) *
        D.G.lp (ξ i).1 (∑ k, X i k * (bv ((ς k).2 t) * w k))) := by
  unfold sgdStep mask
  congr 1
  rw [mul_sum, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rcases hs : (ξ i).2 t with _ | _
  · simp [bv]
  · have e : ∑ k, bv true * bv ((ς k).2 t) * X i k * w k = ∑ k, X i k * (bv ((ς k).2 t) * w k) :=
      sum_congr rfl fun k _ => by simp only [bv, if_true]; ring
    rw [e]
    simp only [bv, if_true]
    ring

/-- **At `s = 1` the stationary point is the trajectory of SGD**, for any order parameters in `𝒦`. -/
theorem X_one (Q : KP (sgdCols M)) (ξ : ι → Inp M) (ς : κ → Inp M) (g : Fin (NC ι κ (SK M) + 1) → ℝ)
    (t : Fin (M + 1)) (j : κ) :
    D.xs Q ξ ς 1 0 g (Sum.inr j, (t, W)) = D.traj ξ ς (MProb.Xm g) t.val j := by
  induction t using Fin.induction generalizing j with
  | zero => rw [rec_w0]; rfl
  | succ t ih =>
    have hz : ∀ i, D.xs Q ξ ς 1 0 g (Sum.inl i, (t.castSucc, Z)) =
        ∑ k, MProb.Xm g i k * (bv ((ς k).2 t) * D.traj ξ ς (MProb.Xm g) t.val k) := fun i => by
      rw [rec_z]
      simp only [rec_v, ih, Fin.val_castSucc]
      ring
    rw [rec_w, rec_g, Fin.val_succ, traj_succ, sgdStep_mask]
    simp only [rec_u, hz, ih, Fin.val_castSucc]
    ring

/-- The same for the rows at `θ = (√s, √(1-s), g)`, `s = 1`. -/
theorem w_path (Q : KP (sgdCols M)) (ξ : ι → Inp M) (ς : κ → Inp M) (g : Fin (NC ι κ (SK M) + 1) → ℝ)
    (t : Fin (M + 1)) (j : κ) :
    rowL (Sum.inr j) ((D.path Q ξ ς).core.X (Frozen.Core.thS 1 g)) (t, W) = D.traj ξ ς (MProb.Xm g) t.val j := by
  have e : (Frozen.Core.thS 1 g : Frozen.Par (NC ι κ (SK M))) = (1, 0, g) := by
    simp [Frozen.Core.thS, Frozen.Core.th]
  rw [e]
  exact D.X_one Q ξ ς g t j

theorem p_path (Q : KP (sgdCols M)) (ξ : ι → Inp M) (ς : κ → Inp M) (g : Fin (NC ι κ (SK M) + 1) → ℝ)
    (t : Fin M) (j : κ) :
    rowL (Sum.inr j) ((D.path Q ξ ς).core.X (Frozen.Core.thS 1 g)) (t.castSucc, P) = bv ((ς j).2 t) :=
  D.rec_PR Q ξ ς _ _ g j t

/-- **`thm:sgd`(ii), order parameters**: if the row averages of the inputs are within `δ ≤ 1` of their means, then all
entries of the coupled Gram matrices and responses are within `(δ + n^{-1/2})e^K - n^{-1/2}` of the fixed point. -/
theorem sgd_order {Q : Est.Consts ι κ} (H : D.pop.QHyps Q) (hM : 0 < M) {ξ : ι → Inp M} {ς : κ → Inp M} {δ : ℝ}
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hL : Good D.famL D.PL D.pop.fp.QR (-D.pop.fp.χR) δ ξ)
    (hR : Good D.famR D.PR (D.α • D.pop.fp.QL) (-(D.α • D.pop.fp.χL)) δ ς) :
    ∀ s ∈ Set.Icc (0:ℝ) 1, ‖Mask.βC (D.path D.pop.fp ξ ς).coords s‖ ≤
      (δ + Q.s⁻¹) * Real.exp (D.pop.Ko D.pop.fp Q 1) - Q.s⁻¹ := fun s hs => by
  have h := D.pop.orderδ D.pop.fp H ⟨_, memS_U ⟨0, hM⟩⟩ D.pop.fp_spec hδ0 hδ1 hL hR s hs
  have h' : ‖Mask.βC (D.path D.pop.fp ξ ς).coords s‖ + Q.s⁻¹ ≤
    (δ + Q.s⁻¹) * Real.exp (D.pop.Ko D.pop.fp Q 1) := h
  linarith

/-- **The correlations of `v_t = c_t ⊙ w_t`** for the SGD trajectory. -/
theorem sgd_corr {Q : Est.Consts ι κ} (H : D.pop.QHyps Q) (hM : 0 < M) {ξ : ι → Inp M} {ς : κ → Inp M} {δ : ℝ}
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hL : Good D.famL D.PL D.pop.fp.QR (-D.pop.fp.χR) δ ξ)
    (hR : Good D.famR D.PR (D.α • D.pop.fp.QL) (-(D.α • D.pop.fp.χL)) δ ς) (t t' : Fin M) :
    |(∫ g : Fin (NC ι κ (SK M) + 1) → ℝ, (Fintype.card κ : ℝ)⁻¹ * ∑ j,
      (bv ((ς j).2 t) * D.traj ξ ς (MProb.Xm g) t.val j) * (bv ((ς j).2 t') * D.traj ξ ς (MProb.Xm g) t'.val j)
      ∂(gaussPi (NC ι κ (SK M) + 1))) - D.pop.fp.QR (t.castSucc, Zh) (t'.castSucc, Zh)| ≤
      (δ + Q.s⁻¹) * Real.exp (D.pop.Ko D.pop.fp Q 1) - Q.s⁻¹ := by
  have h := D.sgd_order H hM hδ0 hδ1 hL hR 1 (by simp)
  have h1 := (norm_le_pi_norm (Mask.βC (D.path D.pop.fp ξ ς).coords 1)
    ((1 : Fin 4), (t.castSucc, Zh), (t'.castSucc, Zh))).trans h
  rw [Real.norm_eq_abs] at h1
  refine le_trans (le_of_eq ?_) h1
  have hv : ∀ (g : Fin (NC ι κ (SK M) + 1) → ℝ) (t : Fin M) (j : κ),
      rowL (Sum.inr j) ((D.path D.pop.fp ξ ς).core.X (Frozen.Core.thS 1 g)) (t.castSucc, Zh) =
      bv ((ς j).2 t) * D.traj ξ ς (MProb.Xm g) t.val j := fun g t j => by
    have e1 := D.rec_v D.pop.fp ξ ς (Frozen.Core.thS 1 g).1 (Frozen.Core.thS 1 g).2.1 g j t
    have e2 := D.w_path D.pop.fp ξ ς g t.castSucc j
    rw [Fin.val_castSucc] at e2
    rw [← e2]
    exact e1
  have e : ∀ g, Mask.entC (D.path D.pop.fp ξ ς).core (sgdCols M).A
      ((1 : Fin 4), (t.castSucc, Zh), (t'.castSucc, Zh)) (Frozen.Core.thS 1 g) = (Fintype.card κ : ℝ)⁻¹ * ∑ j,
      (bv ((ς j).2 t) * D.traj ξ ς (MProb.Xm g) t.val j) *
        (bv ((ς j).2 t') * D.traj ξ ς (MProb.Xm g) t'.val j) := fun g => by
    show (Fintype.card κ : ℝ)⁻¹ * ∑ j,
      Mask.xcp (D.path D.pop.fp ξ ς).core (sgdCols M).A (Frozen.Core.thS 1 g) (Sum.inr j, (t.castSucc, Zh)) *
      Mask.xcp (D.path D.pop.fp ξ ς).core (sgdCols M).A (Frozen.Core.thS 1 g) (Sum.inr j, (t'.castSucc, Zh)) = _
    congr 1
    refine sum_congr rfl fun j _ => ?_
    rw [PopProb.xcp_entry, PopProb.xcp_entry, if_pos (memS_Zh t), if_pos (memS_Zh t'), hv, hv]
  rw [← integral_congr_ae (ae_of_all _ e)]
  rfl

end Traj

end SGDPop

end FrozenCGMT.MSR
