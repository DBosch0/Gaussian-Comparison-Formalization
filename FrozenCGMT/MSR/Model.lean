/-
**The frozen path of an MSR action** (`def:causal`, `lem:causal`, Steps 1, 2 of the proof of `thm:nonconvex`).

* `Cols K`: the columns. `YL`, `YR` are the layouts of the `L`- and the `R`-rows, and `A` is the set of coupled columns.
  A coupled column is primal on one side and dual on the other, and the primal field comes strictly before the equation
  it enters.
* `KP S`: **the causal class `𝒦`** (`def:causal`), with symmetric responses and `Q ⪰ 0`.
* `MProb`: row functions (`RowN`), one for each row, with uniform bounds on the derivatives of `φ`.
* `MProb.data`: the coefficients of the frozen path. `MProb.cdata`: **they are causal**, so `lem:causal` holds:
  there is exactly one stationary point with vanishing duals (`MProb.stat_iff`), and `MProb.core` is a
  `Frozen.Core`.
* `MProb.coords`, `MProb.bhyps`, `MProb.g4`: the hypotheses of `mask_comparison`, except for the moment bound.
-/
import FrozenCGMT.MSR.Row
import FrozenCGMT.Mask.Comparison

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
open FrozenCGMT.Est (Emat Pm bd Consts TriB QuadB)

/-! ### Columns and the causal class -/

/-- The columns (see the module docstring). -/
structure Cols (K : Type*) where
  YL : Lay K
  YR : Lay K
  A : Finset K
  hm : YL.m = YR.m
  opp : ∀ a ∈ A, YR.prim a = !YL.prim a
  caL : ∀ a ∈ A, YL.prim a = true → YL.lev a < YR.lev a
  caR : ∀ a ∈ A, YL.prim a = false → YR.lev a < YL.lev a

/-- **The causal class `𝒦`.** `Q` is supported on coupled primal columns. `χ⁰` is supported on coupled primal–dual pairs,
and a primal field responds only to sources at its own or an earlier level. -/
structure KP {K : Type*} [Fintype K] (S : Cols K) where
  QL : Matrix K K ℝ
  QR : Matrix K K ℝ
  χL : Matrix K K ℝ
  χR : Matrix K K ℝ
  psdL : QL.PosSemidef
  psdR : QR.PosSemidef
  sL : ∀ a b, QL a b ≠ 0 → a ∈ S.A ∧ S.YL.prim a = true
  sR : ∀ a b, QR a b ≠ 0 → a ∈ S.A ∧ S.YR.prim a = true
  symL : χLᵀ = χL
  symR : χRᵀ = χR
  cL : ∀ a b, χL a b ≠ 0 → a ∈ S.A ∧ b ∈ S.A ∧ S.YL.prim a = !S.YL.prim b ∧
    (S.YL.prim a = true → S.YL.lev b ≤ S.YL.lev a)
  cR : ∀ a b, χR a b ≠ 0 → a ∈ S.A ∧ b ∈ S.A ∧ S.YR.prim a = !S.YR.prim b ∧
    (S.YR.prim a = true → S.YR.lev b ≤ S.YR.lev a)

variable {ι κ K τ : Type*} [Fintype ι] [Fintype κ] [Fintype K] [Fintype τ]
  [DecidableEq ι] [DecidableEq κ] [DecidableEq K]

local notation "Ix" => (ι ⊕ κ) × K
local notation "Sp" => EuclideanSpace ℝ ((ι ⊕ κ) × K)
local notation "EK" => EuclideanSpace ℝ K
local notation "nR" => (Fintype.card ι : ℝ)
local notation "pR" => (Fintype.card κ : ℝ)

namespace Cols

variable (S : Cols K)

/-- The layout of a row. -/
def side : ι ⊕ κ → Lay K := Sum.elim (fun _ => S.YL) (fun _ => S.YR)

lemma side_m (r : ι ⊕ κ) : (S.side r).m = S.YL.m := by
  rcases r with i | j
  · rfl
  · exact S.hm.symm

/-- The layout of all coordinates. -/
def glay (ι κ : Type*) (S : Cols K) : Lay ((ι ⊕ κ) × K) where
  prim x := (S.side x.1).prim x.2
  pr x := (x.1, (S.side x.1).pr x.2)
  ε x := (S.side x.1).ε x.2
  lev x := (S.side x.1).lev x.2
  m := S.YL.m
  pr_pr x := by simp [Lay.pr_pr]
  prim_pr x := (S.side x.1).prim_pr x.2
  hε x := (S.side x.1).hε x.2
  ε_pr x := (S.side x.1).ε_pr x.2
  lev_pr x := (S.side x.1).lev_pr x.2
  lev_lt x := by
    obtain ⟨r, a⟩ := x
    rcases r with i | j
    · exact S.YL.lev_lt a
    · rw [S.hm]; exact S.YR.lev_lt a

lemma rowL_Pr (r : ι ⊕ κ) (z : Sp) : rowL r ((S.glay ι κ).Pr z) = (S.side r).Pr (rowL r z) := rfl

lemma rowL_Js (r : ι ⊕ κ) (z : Sp) : rowL r ((S.glay ι κ).Js z) = (S.side r).Js (rowL r z) := rfl

end Cols

/-- `E_ijΠ` in coordinates. -/
lemma EP_apply (A : Finset K) (s : ℝ) (i : ι) (j : κ) (z : Sp) (r : ι ⊕ κ) (a : K) :
    clm (s • (Emat i j * Pm A)) z (r, a) = if a ∈ A then
      s * (if r = Sum.inl i then z (Sum.inr j, a) else if r = Sum.inr j then z (Sum.inl i, a) else 0) else 0 := by
  have h := congrFun (ofLp_apply (clm (s • (Emat i j * Pm A))) z) (r, a)
  have hE : (Emat (K := K) i j *ᵥ ofLp z) (r, a) = rowL r (clm (Emat (K := K) i j) z) a := by
    have h' := congrFun (ofLp_apply (clm (Emat (K := K) i j)) z) (r, a)
    rw [mat_clm] at h'
    exact h'.symm
  refine h.trans ?_
  rw [mat_clm, Est.Emat_Pm, smul_mulVec, Pi.smul_apply, ← Matrix.mulVec_mulVec, Est.Pm_mulVec, hE, rowL_clm_E,
    smul_eq_mul]
  by_cases ha : a ∈ A
  · simp only [ha, if_true]
    congr 1
    split_ifs <;> simp [rowL_apply]
  · simp [ha]

/-! ### The problem -/

/-- Row functions with uniform bounds. -/
structure MProb (ι κ K τ : Type*) [Fintype ι] [Fintype κ] [Fintype K] [Fintype τ] [DecidableEq ι] [DecidableEq κ]
    [DecidableEq K] where
  S : Cols K
  V : KP S
  rw : ι ⊕ κ → RowN K τ
  ok : ∀ r, (rw r).Ok (S.side r)
  cB : ℝ
  c₁ : ℝ
  c₂ : ℝ
  c₃ : ℝ
  hcB : 0 ≤ cB
  hc₁ : 0 ≤ c₁
  hB : ∀ r, ‖(rw r).B‖ ≤ cB
  hbd : ∀ r, (rw r).Bd c₁ c₂ c₃

namespace MProb

variable (P : MProb ι κ K τ)

/-- The row gradients. -/
noncomputable def base : RowBase ι κ K where
  gr r := (P.rw r).gr
  hc r := (P.rw r).contDiff_gr
  hsym r := (P.rw r).sym_gr

/-- `𝒢(Q) = I ⊗ Q_R ⊕ I ⊗ (n/p)Q_L`. -/
noncomputable def Gq : Matrix Ix Ix ℝ := bd P.V.QR ((nR / pR) • P.V.QL)

lemma Gq_psd : P.Gq.PosSemidef := bd_posSemidef P.V.psdR (P.V.psdL.smul (by positivity))

/-- The source vectors: the columns of `𝒢^{1/2}`. -/
noncomputable def wS (l : Option Ix) : Ix → ℝ := Option.elim l 0 (Classical.choose (exists_cols P.Gq_psd))

lemma hw : ∑ l, vecMulVec (P.wS l) (P.wS l) = bd P.V.QR ((nR / pR) • P.V.QL) := by
  rw [Fintype.sum_option]
  simp only [wS, Option.elim_none, Option.elim_some, vecMulVec_zero, zero_add]
  exact Classical.choose_spec (exists_cols P.Gq_psd)

/-- `𝒮₀ = -(I ⊗ χ⁰_R ⊕ I ⊗ (n/p)χ⁰_L)`. -/
noncomputable def S0m : Matrix Ix Ix ℝ := -Est.bd P.V.χR ((nR / pR) • P.V.χL)

lemma S0m_symm : P.S0mᵀ = P.S0m := by
  rw [S0m, transpose_neg, bd_transpose, transpose_smul, P.V.symL, P.V.symR]

/-- The couplings. -/
noncomputable def Mc (c : Fin (NC ι κ K + 1)) : Sp →L[ℝ] Sp :=
  Sum.elim (fun ij : ι × κ => clm ((Real.sqrt pR)⁻¹ • (Emat ij.1 ij.2 * Pm P.S.A))) (fun _ => 0) (eC c)

/-- The sources. -/
noncomputable def nc (c : Fin (NC ι κ K + 1)) : Sp :=
  Sum.elim (fun _ => 0) (fun l => toLp 2 (P.wS l)) (eC c)

lemma Mc_symm (c : Fin (NC ι κ K + 1)) (v w : Sp) : ⟪P.Mc c v, w⟫ = ⟪v, P.Mc c w⟫ := by
  unfold Mc
  rcases eC c with ⟨i, j⟩ | l
  · simp only [Sum.elim_inl]
    refine clm_symm ?_ v w
    rw [transpose_smul, transpose_mul, Est.Emat_transpose, Est.Pm_T, Est.Emat_Pm]
  · simp

/-! ### Derivatives of `f` -/

/-- An operator norm bound from row bounds. -/
lemma norm_le_of_rows {B : Sp →L[ℝ] Sp} {b : ℝ} (hb : 0 ≤ b) (h : ∀ r v, ‖rowL r (B v)‖ ≤ b * ‖rowL r v‖) :
    ‖B‖ ≤ b := by
  refine ContinuousLinearMap.opNorm_le_bound _ hb fun v => ?_
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_
  rw [mul_pow, ← sum_norm_rowL_sq (B v), ← sum_norm_rowL_sq v, mul_sum]
  refine sum_le_sum fun r _ => ?_
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (h r v) 2

/-- The bound `c_B + 2|τ|c₁` on `∇²f` at primal points. -/
noncomputable def cH : ℝ := P.cB + Fintype.card τ * (P.c₁ * 2)

lemma cH_nonneg : 0 ≤ P.cH := by
  unfold cH; have := P.hcB; have := P.hc₁; positivity

lemma fderiv_le (z : Sp) : ‖fderiv ℝ P.base.gf ((P.S.glay ι κ).Pr z)‖ ≤ P.cH := by
  refine norm_le_of_rows P.cH_nonneg fun r v => ?_
  rw [P.base.rowL_D1, P.S.rowL_Pr]
  refine (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  have h := RowN.bound1 (P.hbd r) (y := (P.S.side r).Pr (rowL r z)) fun t => (P.ok r).d_zero _ t
  exact h.trans (add_le_add_left (P.hB r) _)

lemma norm_le_sum_rows (x : Sp) : ‖x‖ ≤ ∑ r, ‖rowL r x‖ := by
  conv_lhs => rw [← sum_embL_rowL x]
  exact (norm_sum_le _ _).trans (le_of_eq (sum_congr rfl fun r _ => norm_embL r _))

lemma pg_rows {f : ι ⊕ κ → EK → ℝ} (h : ∀ r, PolyGrowth (f r)) : PolyGrowth fun z : Sp => ∑ r, f r (rowL r z) :=
  PolyGrowth.sum univ fun r => (h r).comp (K := 1) fun z => by have := norm_rowL_le r z; linarith

lemma g3 : PolyGrowth fun z : Sp => ‖fderiv ℝ (fderiv ℝ P.base.gf) z‖ := by
  refine (pg_rows fun r => RowN.pg2 (P.hbd r)).of_le fun z => ?_
  rw [abs_of_nonneg (norm_nonneg _)]
  refine ContinuousLinearMap.opNorm_le_bound₂ _ (sum_nonneg fun r _ => norm_nonneg _) fun u v => ?_
  refine (norm_le_sum_rows _).trans ?_
  rw [sum_mul, sum_mul]
  refine sum_le_sum fun r _ => ?_
  rw [P.base.rowL_D2]
  refine (ContinuousLinearMap.le_opNorm₂ _ _ _).trans ?_
  have h1 := norm_rowL_le r u
  have h2 := norm_rowL_le r v
  show ‖fderiv ℝ (fderiv ℝ (P.rw r).gr) (rowL r z)‖ * _ * _ ≤ _
  gcongr

lemma g4' : PolyGrowth fun z : Sp => ‖fderiv ℝ (fderiv ℝ (fderiv ℝ P.base.gf)) z‖ := by
  refine (pg_rows fun r => RowN.pg3 (P.hbd r)).of_le fun z => ?_
  rw [abs_of_nonneg (norm_nonneg _)]
  have h0 : 0 ≤ ∑ r, ‖fderiv ℝ (fderiv ℝ (fderiv ℝ (P.rw r).gr)) (rowL r z)‖ :=
    sum_nonneg fun r _ => norm_nonneg _
  refine ContinuousLinearMap.opNorm_le_bound _ h0 fun a => ?_
  refine ContinuousLinearMap.opNorm_le_bound₂ _ (mul_nonneg h0 (norm_nonneg _)) fun u v => ?_
  refine (norm_le_sum_rows _).trans ?_
  rw [sum_mul, sum_mul, sum_mul]
  refine sum_le_sum fun r _ => ?_
  rw [P.base.rowL_D3]
  refine (ContinuousLinearMap.le_opNorm₂ _ _ _).trans ?_
  have h1 := norm_rowL_le r u
  have h2 := norm_rowL_le r v
  have h3 := norm_rowL_le r a
  have h4 := (fderiv ℝ (fderiv ℝ (fderiv ℝ (P.rw r).gr)) (rowL r z)).le_opNorm (rowL r a)
  have h5 : ‖fderiv ℝ (fderiv ℝ (fderiv ℝ (P.rw r).gr)) (rowL r z) (rowL r a)‖ ≤
      ‖fderiv ℝ (fderiv ℝ (fderiv ℝ (P.rw r).gr)) (rowL r z)‖ * ‖a‖ :=
    h4.trans (mul_le_mul_of_nonneg_left h3 (norm_nonneg _))
  show ‖fderiv ℝ (fderiv ℝ (fderiv ℝ (P.rw r).gr)) (rowL r z) (rowL r a)‖ * _ * _ ≤ _
  gcongr

/-! ### The frozen path -/

/-- **The coefficients of the frozen path.** -/
noncomputable def data : Frozen.Data (EuclideanSpace ℝ ((ι ⊕ κ) × K)) (NC ι κ K) where
  M := P.Mc
  nv := P.nc
  S0 := clm P.S0m
  gf := P.base.gf
  hgf := P.base.contDiff_gf
  symM := P.Mc_symm
  symS := clm_symm P.S0m_symm
  symf := P.base.gf_symm
  split c := by
    unfold Mc nc
    rcases eC c with ij | l
    · exact Or.inr rfl
    · exact Or.inl rfl
  g3 := P.g3

/-- The Onsager block of a row. -/
noncomputable def Ab (r : ι ⊕ κ) : Matrix K K ℝ := Sum.elim (fun _ => P.V.χR) (fun _ => (nR / pR) • P.V.χL) r

lemma S0_apply (z : Sp) (r : ι ⊕ κ) (a : K) : clm P.S0m z (r, a) = -∑ b, P.Ab r a b * z (r, b) := by
  rw [← rowL_apply, S0m, RowData.rowL_clm_neg_bd, mclm_apply]
  simp only [Matrix.neg_apply, neg_mul, sum_neg_distrib, rowL_apply]
  rfl

/-- **The memory kernels are strictly causal**: in the Onsager block of a row, an equation `a` couples only to primal
columns `b` at a strictly earlier level, and a primal column only to dual columns. -/
lemma Ab_ne {r : ι ⊕ κ} {a b : K} (h : P.Ab r a b ≠ 0) :
    (P.S.side r).prim a = !(P.S.side r).prim b ∧
      ((P.S.side r).prim a = false → (P.S.side r).lev b < (P.S.side r).lev a) := by
  rcases r with i | j
  · obtain ⟨ha, hb, hp, hl⟩ := P.V.cR a b h
    have oa := P.S.opp a ha
    have ob := P.S.opp b hb
    show P.S.YL.prim a = !P.S.YL.prim b ∧ (P.S.YL.prim a = false → P.S.YL.lev b < P.S.YL.lev a)
    rw [oa, ob] at hp
    have hp' : P.S.YL.prim a = !P.S.YL.prim b := by simpa using hp
    refine ⟨hp', fun h0 => ?_⟩
    have h1 : P.S.YL.prim b = true := by rw [h0] at hp'; simpa using hp'
    have q1 := P.S.caR a ha h0
    have q2 := P.S.caL b hb h1
    have q3 := hl (by rw [oa, h0]; rfl)
    omega
  · have h' : P.V.χL a b ≠ 0 := fun h0 => h (by simp [Ab, h0])
    obtain ⟨ha, hb, hp, hl⟩ := P.V.cL a b h'
    have oa := P.S.opp a ha
    have ob := P.S.opp b hb
    show P.S.YR.prim a = !P.S.YR.prim b ∧ (P.S.YR.prim a = false → P.S.YR.lev b < P.S.YR.lev a)
    refine ⟨by rw [oa, ob, hp], fun h0 => ?_⟩
    have h1 : P.S.YL.prim a = true := by rw [oa] at h0; simpa using h0
    have h2 : P.S.YL.prim b = false := by rw [h1] at hp; simpa using hp.symm
    have q1 := P.S.caL a ha h1
    have q2 := P.S.caR b hb h2
    have q3 := hl h1
    omega

/-- The sources vanish on primal coordinates. -/
lemma wS_primal (l : Option Ix) (x : Ix) (hx : (P.S.glay ι κ).prim x = true) : P.wS l x = 0 := by
  have h := congrFun (congrFun P.hw x) x
  have h0 : bd (ι := ι) (κ := κ) P.V.QR ((nR / pR) • P.V.QL) x x = 0 := by
    obtain ⟨r, a⟩ := x
    rcases r with i | j
    · have hx' : P.S.YL.prim a = true := hx
      have : P.V.QR a a = 0 := by
        by_contra hne
        obtain ⟨ha, hp⟩ := P.V.sR a a hne
        rw [P.S.opp a ha, hx'] at hp
        simp at hp
      simp [Est.bd, this]
    · have hx' : P.S.YR.prim a = true := hx
      have : P.V.QL a a = 0 := by
        by_contra hne
        obtain ⟨ha, hp⟩ := P.V.sL a a hne
        rw [P.S.opp a ha, hp] at hx'
        simp at hx'
      simp [Est.bd, this]
  rw [h0, Matrix.sum_apply] at h
  simp only [vecMulVec_apply] at h
  have := (sum_eq_zero_iff_of_nonneg fun l _ => mul_self_nonneg (P.wS l x)).1 h l (mem_univ l)
  exact mul_self_eq_zero.1 this

lemma sM (c : Fin (NC ι κ K + 1)) (z : Sp) :
    (P.S.glay ι κ).Pr (P.Mc c z) + P.Mc c ((P.S.glay ι κ).Pr z) = P.Mc c z := by
  unfold Mc
  rcases eC c with ⟨i, j⟩ | l
  · simp only [Sum.elim_inl]
    ext ⟨r, a⟩
    rw [PiLp.add_apply, Lay.Pr_apply, EP_apply, EP_apply]
    by_cases ha : a ∈ P.S.A
    · have o := P.S.opp a ha
      simp only [ha, if_true, Lay.Pr_apply]
      rcases r with i' | j'
      · by_cases hi : i' = i
        · cases hp : P.S.YL.prim a <;> simp [hi, Cols.glay, Cols.side, o, hp]
        · simp [hi]
      · by_cases hj : j' = j
        · cases hp : P.S.YL.prim a <;> simp [hj, Cols.glay, Cols.side, o, hp]
        · simp [hj]
    · simp [ha]
  · simp

lemma sS (z : Sp) :
    (P.S.glay ι κ).Pr (clm P.S0m z) + clm P.S0m ((P.S.glay ι κ).Pr z) = clm P.S0m z := by
  ext ⟨r, a⟩
  rw [PiLp.add_apply, Lay.Pr_apply, S0_apply, S0_apply]
  show (if (P.S.side r).prim a = true then _ else (0:ℝ)) + _ = _
  have key : ∀ b, P.Ab r a b * (P.S.glay ι κ).Pr z (r, b) =
      if (P.S.side r).prim a = true then 0 else P.Ab r a b * z (r, b) := fun b => by
    rw [Lay.Pr_apply]
    show P.Ab r a b * (if (P.S.side r).prim b = true then z (r, b) else 0) = _
    by_cases h : P.Ab r a b = 0
    · simp [h]
    · have hp := (P.Ab_ne h).1
      cases hb : (P.S.side r).prim b <;> simp [hp, hb]
  simp_rw [key]
  by_cases h : (P.S.side r).prim a = true <;> simp [h]

lemma nd (c : Fin (NC ι κ K + 1)) : (P.S.glay ι κ).Pr (P.nc c) = 0 := by
  unfold nc
  rcases eC c with ij | l
  · simp
  · ext x
    rw [Lay.Pr_apply]
    by_cases h : (P.S.glay ι κ).prim x = true
    · simp [h, P.wS_primal l x h]
    · simp [h]

/-- **The update map of the coupled system is causal.** -/
lemma caus (θ : Frozen.Par (NC ι κ K)) : (P.S.glay ι κ).Caus (Tm (P.S.glay ι κ) P.data θ) := by
  intro q x y hxy w hw
  obtain ⟨r, a⟩ := w
  set Y := P.S.glay ι κ with hY
  set b := (P.S.side r).pr a with hb
  have hla : (P.S.side r).lev a ≤ q := hw
  have hlb : (P.S.side r).lev b ≤ q := by rw [hb, Lay.lev_pr]; exact hla
  -- the row part
  have h1 : (rowL r (Y.Pr x) - rowL r (Y.Js (P.base.gf (Y.Pr x)))) a =
      (rowL r (Y.Pr y) - rowL r (Y.Js (P.base.gf (Y.Pr y)))) a := by
    rw [hY, P.S.rowL_Js, P.S.rowL_Js, P.base.rowL_gf, P.base.rowL_gf, P.S.rowL_Pr, P.S.rowL_Pr]
    exact (P.ok r).caus q (rowL r x) (rowL r y) (fun i hi => hxy (r, i) hi) a hla
  -- the couplings
  have h2 : ∀ c, P.Mc c (Y.Pr x) (r, b) = P.Mc c (Y.Pr y) (r, b) := fun c => by
    unfold Mc
    rcases eC c with ⟨i, j⟩ | l
    · simp only [Sum.elim_inl]
      rw [EP_apply, EP_apply]
      by_cases hA : b ∈ P.S.A
      · have o := P.S.opp b hA
        simp only [hA, if_true]
        congr 1
        rcases r with i' | j'
        · by_cases hi : i' = i
          · simp only [hi, if_true, Lay.Pr_apply]
            cases hp : P.S.YL.prim b
            · have hl := P.S.caR b hA hp
              rw [hxy (Sum.inr j, b) (lt_of_lt_of_le hl hlb)]
            · have : Y.prim (Sum.inr j, b) = false := by
                show P.S.YR.prim b = false
                rw [o, hp]; rfl
              simp [this]
          · simp [hi]
        · by_cases hj : j' = j
          · simp only [hj, if_true, reduceCtorEq, if_false, Lay.Pr_apply]
            cases hp : P.S.YL.prim b
            · have : Y.prim (Sum.inl i, b) = false := hp
              simp [this]
            · have hl := P.S.caL b hA hp
              rw [hxy (Sum.inl i, b) (lt_of_lt_of_le hl hlb)]
          · simp [hj]
      · simp [hA]
    · simp
  -- the Onsager term
  have h3 : clm P.S0m (Y.Pr x) (r, b) = clm P.S0m (Y.Pr y) (r, b) := by
    rw [S0_apply, S0_apply]
    congr 1
    refine sum_congr rfl fun d _ => ?_
    by_cases h : P.Ab r b d = 0
    · simp [h]
    · congr 1
      rw [Lay.Pr_apply, Lay.Pr_apply]
      obtain ⟨hp, hl⟩ := P.Ab_ne h
      by_cases hd : Y.prim (r, d) = true
      · have hd' : (P.S.side r).prim d = true := hd
        rw [hd'] at hp
        rw [hxy (r, d) (lt_of_lt_of_le (hl (by simpa using hp)) hlb)]
      · simp [hd]
  have e : ∀ z, Tm Y P.data θ z (r, a) =
      (rowL r (Y.Pr z) - rowL r (Y.Js (P.base.gf (Y.Pr z)))) a - (P.S.side r).ε a *
        ((∑ c, (θ.1 * θ.2.2 c) * P.Mc c (Y.Pr z) (r, b)) + (∑ c, (θ.2.1 * θ.2.2 c) • P.nc c) (r, b) +
          θ.2.1 ^ 2 * clm P.S0m (Y.Pr z) (r, b)) := fun z => by
    have hJ : ∀ u : Sp, Y.Js u (r, a) = (P.S.side r).ε a * u (r, b) := fun u => rfl
    simp only [Tm, Frozen.Data.gradΩ, PiLp.sub_apply, rowL_apply, hJ]
    show _ - (P.S.side r).ε a * ((∑ c, (θ.1 * θ.2.2 c) • P.Mc c (Y.Pr z)) +
      (∑ c, (θ.2.1 * θ.2.2 c) • P.nc c) + P.base.gf (Y.Pr z) + θ.2.1 ^ 2 • clm P.S0m (Y.Pr z)) (r, b) = _
    simp only [PiLp.add_apply, PiLp.smul_apply, WithLp.ofLp_sum, Finset.sum_apply, smul_eq_mul]
    ring
  rw [e, e, h1, h3]
  simp_rw [h2]

/-- **The frozen path of an MSR action is causal.** -/
theorem cdata : CData (P.S.glay ι κ) P.data where
  sM := P.sM
  sS := P.sS
  nd := P.nd
  gp z := eq_of_rows fun r => by
    show rowL r ((P.S.glay ι κ).Pr (P.base.gf ((P.S.glay ι κ).Pr z))) = rowL r 0
    rw [P.S.rowL_Pr, P.base.rowL_gf, P.S.rowL_Pr, map_zero]
    exact (P.ok r).gp _
  sw z v := eq_of_rows fun r => by
    show rowL r (fderiv ℝ P.base.gf ((P.S.glay ι κ).Pr z) v -
      (P.S.glay ι κ).Pr (fderiv ℝ P.base.gf ((P.S.glay ι κ).Pr z) v)) =
      rowL r (fderiv ℝ P.base.gf ((P.S.glay ι κ).Pr z) ((P.S.glay ι κ).Pr v))
    rw [map_sub, P.S.rowL_Pr, P.base.rowL_D1, P.base.rowL_D1, P.S.rowL_Pr, P.S.rowL_Pr]
    exact (P.ok r).sw _ _
  caus := P.caus

/-- **`lem:causal`: `Ω_θ` has exactly one stationary point with vanishing duals**, for every `θ`. -/
theorem stat_iff (θ : Frozen.Par (NC ι κ K)) {x : Sp} (hx : (P.S.glay ι κ).Pr x = x) :
    P.data.gradΩ θ x = 0 ↔ x = P.cdata.X θ :=
  P.cdata.stat_iff θ hx

/-- **The `Frozen.Core` of an MSR action.** -/
noncomputable def core : Frozen.Core (EuclideanSpace ℝ ((ι ⊕ κ) × K)) (NC ι κ K) :=
  P.cdata.core P.cH_nonneg P.fderiv_le

/-- The frozen path in coordinates. -/
noncomputable def coords : Mask.MCoords P.core P.S.A (Option ((ι ⊕ κ) × K)) where
  e := eC
  w := P.wS
  QL := P.V.QL
  QR := P.V.QR
  χ0L := P.V.χL
  χ0R := P.V.χR
  T := P.base.Tz
  F := P.base.Fz
  hMX i j := by
    show P.Mc (eC.symm (Sum.inl (i, j))) = _
    simp [Mc]
  hnX i j := by
    show P.nc (eC.symm (Sum.inl (i, j))) = _
    simp [nc]
  hMψ l := by
    show P.Mc (eC.symm (Sum.inr l)) = _
    simp [Mc]
  hnψ l := by
    show P.nc (eC.symm (Sum.inr l)) = _
    simp [nc]
  hw := P.hw
  hS0 := rfl
  hD3 z u := P.base.hD3 z u
  hD4 z a b := P.base.hD4 z a b
  hT := P.base.hT

/-- `κ(θ)` depends only on the columns, the order parameters and the constants `c_B`, `c₁`, not on the rows. -/
lemma κb_congr (P' : MProb ι κ K τ) (hA : P.S.A = P'.S.A) (hm : P.S.YL.m = P'.S.YL.m)
    (hR : P.V.χR = P'.V.χR) (hL : P.V.χL = P'.V.χL) (hcB : P.cB = P'.cB) (hc₁ : P.c₁ = P'.c₁)
    (θ : Frozen.Par (NC ι κ K)) : P.core.κb θ = P'.core.κb θ := by
  show CData.κb (P.S.glay ι κ) P.data P.cH θ = CData.κb (P'.S.glay ι κ) P'.data P'.cH θ
  have hM : P.data.M = P'.data.M := by
    show P.Mc = P'.Mc
    funext c
    unfold Mc
    rw [hA]
  have hS0 : P.data.S0 = P'.data.S0 := by
    show clm P.S0m = clm P'.S0m
    unfold S0m
    rw [hR, hL]
  have hH : P.cH = P'.cH := by unfold cH; rw [hcB, hc₁]
  unfold CData.κb CData.βb
  rw [hM, hS0, hH]
  exact congrArg (fun m => _ ^ (m - 1)) hm

/-- The rows of the stationary point have vanishing duals. -/
lemma X_rowPr (θ : Frozen.Par (NC ι κ K)) (r : ι ⊕ κ) :
    (P.S.side r).Pr (rowL r (P.core.X θ)) = rowL r (P.core.X θ) := by
  rw [← P.S.rowL_Pr]
  exact congrArg _ (P.cdata.X_dual θ)

lemma X_dual (θ : Frozen.Par (NC ι κ K)) (r : ι ⊕ κ) (t : τ) : rowL r (P.core.X θ) ((P.rw r).d t) = 0 := by
  have h : (P.S.glay ι κ).Pr (P.core.X θ) = P.core.X θ := P.cdata.X_dual θ
  rw [← h, P.S.rowL_Pr]
  exact (P.ok r).d_zero _ t

/-- **The hypotheses of `mask_comparison`**, except for the moment bound. The constants involve `φ'`, `φ''` and `φ'''`
only. -/
theorem bhyps {Q : Consts ι κ} (h3 : Fintype.card τ * (P.c₂ * 3) ≤ Q.c₃) (h4 : Fintype.card τ * (P.c₃ * 4) ≤ Q.c₄)
    (hQ : RowData.QOk Q) : Mask.BHyps P.coords Q where
  hκ θ := one_le_pow₀ (by linarith [CData.one_le_βb (D := P.data) P.cH_nonneg θ])
  hT θ r := triB_t3_at ((RowN.bound2 (P.hbd r) (P.ok r).pd _).trans h3)
  hF θ r := quadB_t4_at ((RowN.bound3 (P.hbd r) (P.ok r).pd _).trans h4)
  hφ₁ := hQ.hφ₁
  hφ₂ := hQ.hφ₂
  hπ₀ := hQ.hπ₀

theorem g4 : PolyGrowth fun z : Sp => ‖P.core.D4 z‖ := P.g4'

end MProb

end FrozenCGMT.MSR
