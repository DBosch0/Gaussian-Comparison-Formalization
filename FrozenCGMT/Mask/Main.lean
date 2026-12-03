/-
**The derivative bounds of `prop:O1` and `prop:O2` with row-local variables and a random `‖H⁻¹‖`.**

`m` is a `Frozen.Core`: no block-definiteness, only `‖H(x(θ))⁻¹‖ ≤ κ(θ)` with `κ` continuous and of
polynomial growth. `X` couples only the columns in `A ⊆ K`, and the other columns are local to the rows.

* `MCoords m A Λ`: the model in coordinates, `M_ij = p^{-1/2}E_ijΠ`.
* `RHS_mask`, `RHS2_mask`: the integrands of `prop:O1`, `prop:O2` in matrix form, with `𝒮[ΠH⁻¹Π]`, `W(Πx)`
  and `C₁(H⁻¹, NΠ, Πx)`.
* `CHyps`: the bounds on `∇³f`, `∇⁴f`, `∇Φ`, `∇²Φ`, needed **only at the critical points `x(θ)`**, and `κ ≥ 1`.
* `recC`: one realisation, as a record of the estimates with `μ⁻¹ = κ(θ)`.
* `boundC_O1`, `boundC_O2`: the derivative bounds, in terms of the third and fourth moments of
  `W = κ⁵(1 + ‖x‖/√n)`.

The order parameters are `Γ_{L,R}(Πx)` and `χ_{L,R}(ΠH⁻¹Π)`.
-/
import FrozenCGMT.Frozen.Main
import FrozenCGMT.Mask.Sums
import FrozenCGMT.Mask.Scale

open Matrix Finset RealInnerProductSpace FrozenCGMT.Gauss MeasureTheory WithLp

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxSynthPendingDepth 3

namespace FrozenCGMT.Mask

open FrozenCGMT.Bridge
open FrozenCGMT.Est (Emat Pm bd Smat Wmat Somat Rmat χL χR ΓL ΓR D4m Sym3 wv vn OpLe TriB QuadB fro Consts)

variable {ι κ K : Type*} [Fintype ι] [Fintype κ] [Fintype K]
  [DecidableEq ι] [DecidableEq κ] [DecidableEq K]

local notation "Ix" => (ι ⊕ κ) × K
local notation "Sp" => EuclideanSpace ℝ ((ι ⊕ κ) × K)
local notation "nR" => (Fintype.card ι : ℝ)
local notation "pR" => (Fintype.card κ : ℝ)

variable {N : ℕ}

/-- A `Core` in coordinates, with `X` coupling the columns in `A` (see the module docstring). -/
structure MCoords (m : Frozen.Core Sp N) (A : Finset K) (Λ : Type*) [Fintype Λ] where
  e : Fin (N + 1) ≃ (ι × κ) ⊕ Λ
  w : Λ → Ix → ℝ
  QL : Matrix K K ℝ
  QR : Matrix K K ℝ
  χ0L : Matrix K K ℝ
  χ0R : Matrix K K ℝ
  T : Sp → (ι ⊕ κ) → K → K → K → ℝ
  F : Sp → (ι ⊕ κ) → K → K → K → K → ℝ
  hMX : ∀ i j, m.M (e.symm (Sum.inl (i, j))) = clm ((Real.sqrt pR)⁻¹ • (Emat i j * Pm A))
  hnX : ∀ i j, m.nv (e.symm (Sum.inl (i, j))) = 0
  hMψ : ∀ l, m.M (e.symm (Sum.inr l)) = 0
  hnψ : ∀ l, m.nv (e.symm (Sum.inr l)) = toLp 2 (w l)
  hw : ∑ l, vecMulVec (w l) (w l) = bd QR ((nR / pR) • QL)
  hS0 : m.S0 = clm (-bd χ0R ((nR / pR) • χ0L))
  hD3 : ∀ z u, mat (m.D3 z u) = Est.D3 (T z) (ofLp u)
  hD4 : ∀ z a b, mat (m.D4 z a b) = D4m (F z) (ofLp a) (ofLp b)
  hT : ∀ z, Sym3 (T z)

variable {Λ : Type*} [Fintype Λ] {A : Finset K}

/-- `H⁻¹` as a matrix. -/
noncomputable def GC (m : Frozen.Core Sp N) (θ : Frozen.Par N) : Matrix Ix Ix ℝ :=
  mat (m.HiX θ : Sp →L[ℝ] Sp)

/-- `ΠH⁻¹Π`. -/
noncomputable def Gcp (m : Frozen.Core Sp N) (A : Finset K) (θ : Frozen.Par N) : Matrix Ix Ix ℝ :=
  Pm A * GC m θ * Pm A

/-- `Πx`. -/
noncomputable def xcp (m : Frozen.Core Sp N) (A : Finset K) (θ : Frozen.Par N) : Ix → ℝ :=
  Pm A *ᵥ ofLp (m.X θ)

variable {m : Frozen.Core (EuclideanSpace ℝ ((ι ⊕ κ) × K)) N}

lemma ofLp_HiX (θ : Frozen.Par N) (y : Sp) : ofLp (m.HiX θ y) = GC m θ *ᵥ ofLp y := ofLp_apply _ _

lemma mat_Nop (P : Sp →L[ℝ] Sp) (θ : Frozen.Par N) : mat (m.Nop P θ) = GC m θ * mat P * GC m θ := by
  simp only [Frozen.Core.Nop, mat_comp, Matrix.mul_assoc, GC]

lemma GC_symm (m : Frozen.Core Sp N) (θ : Frozen.Par N) : (GC m θ)ᵀ = GC m θ :=
  mat_symm fun v w => by rw [Frozen.Core.HiX_eq, m.HinvX_sym]

lemma Nm_symm {P : Sp →L[ℝ] Sp} (hP : ∀ u w, ⟪P u, w⟫ = ⟪u, P w⟫) (θ : Frozen.Par N) :
    (mat (m.Nop P θ))ᵀ = mat (m.Nop P θ) := mat_symm (m.Nop_symm hP θ)

/-- `v = H⁻¹ w`. -/
lemma ofLp_vv (C : MCoords m A Λ) {P : Sp →L[ℝ] Sp} (θ : Frozen.Par N) :
    ofLp (m.vv P θ) = GC m θ *ᵥ wv (C.T (m.X θ)) (mat (m.Nop P θ)) := by
  funext a
  have h := m.trL_D3_Hi P θ (EuclideanSpace.single a 1)
  rw [inner_eq, trL_eq, mat_comp, C.hD3, ofLp_HiX, trace_N_D3 (C.hT _),
    Matrix.dotProduct_mulVec, ← mulVec_transpose, GC_symm m] at h
  simpa [dotProduct, Pi.single_apply] using h.symm

/-- `u = H⁻¹∇Φ(x)`. -/
lemma ofLp_U (o : Frozen.Obs Sp) (θ : Frozen.Par N) :
    ofLp (m.U o θ) = GC m θ *ᵥ ofLp (o.gΦ (m.X θ)) := by
  rw [← ofLp_HiX]; rfl

/-- `𝒮₀` as a matrix. -/
noncomputable def S0C (C : MCoords m A Λ) : Matrix Ix Ix ℝ :=
  -bd (ι := ι) (κ := κ) C.χ0R ((nR / pR) • C.χ0L)

/-- `Ξ - Ξ_Q = H⁻¹(W(Πx) - 𝒢(Q))H⁻¹`. -/
noncomputable def dXi (C : MCoords m A Λ) (θ : Frozen.Par N) : Matrix Ix Ix ℝ :=
  GC m θ * Wmat (xcp m A θ) * GC m θ - GC m θ * (∑ l, vecMulVec (C.w l) (C.w l)) * GC m θ

lemma M_ne (C : MCoords m A Λ) (hA : A.Nonempty) (i : ι) (j : κ) :
    m.M (C.e.symm (Sum.inl (i, j))) ≠ 0 := by
  intro h
  have h' := congrArg mat h
  rw [C.hMX, mat_clm, mat_zero] at h'
  obtain ⟨a, ha⟩ := hA
  have := congrFun (congrFun h' (Sum.inl i, a)) (Sum.inr j, a)
  have hp : 0 < pR := Nat.cast_pos.2 (Fintype.card_pos_iff.2 ⟨j⟩)
  simp [Emat, Pm, Matrix.mul_diagonal, ha] at this
  exact hp.ne' (by exact_mod_cast this)

/-- **`prop:O2`, integrand in matrix form, coupled columns `A`.** -/
theorem RHS2_mask (C : MCoords m A Λ) (hA : A.Nonempty) {P : Sp →L[ℝ] Sp}
    (hP : ∀ u w, ⟪P u, w⟫ = ⟪u, P w⟫) {s : ℝ} (h0 : 0 < s) (h1 : s < 1) (g : Fin (N + 1) → ℝ)
    {θ : Frozen.Par N} (hθ : θ = Frozen.Core.thS s g) :
    m.RHS2 P s θ =
      trace (mat (m.Nop P θ) * (Smat (Gcp m A θ) + S0C C)) -
      ofLp (m.vv P θ) ⬝ᵥ ((Smat (Gcp m A θ) + S0C C) *ᵥ ofLp (m.X θ)) +
      Est.nabla3 (C.T (m.X θ)) (ofLp (m.vv P θ)) (dXi C θ) / 2 -
      Est.nabla4 (C.F (m.X θ)) (mat (m.Nop P θ)) (dXi C θ) / 2 +
      Est.calT (C.T (m.X θ)) (GC m θ) (mat (m.Nop P θ)) (dXi C θ) -
      2 * Est.C1 pR (C.T (m.X θ)) (GC m θ) (mat (m.Nop P θ) * Pm A) (xcp m A θ) := by
  refine Eq.trans ?_ (Est.sum_O2_mask A hc_sqrt (C.hT _) (C.F _) (GC_symm m _) (Nm_symm hP _) (S0C C) C.w
    (ofLp (m.vv P θ)) (ofLp (m.X θ)))
  unfold Frozen.Core.RHS2
  rw [m.Sterm_eq, ← C.e.symm.sum_comp, Fintype.sum_sum_type, Fintype.sum_prod_type]
  congr 1; congr 1
  · refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [hθ, m.κΨdd_X' hP h0 g _ (M_ne C hA i j)]
    simp only [trL_eq, mat_comp, inner_eq, ofLp_apply, C.hD3, C.hD4, C.hMX, mat_clm, GC,
      Matrix.mul_assoc]
  · refine sum_congr rfl fun l _ => ?_
    rw [hθ, m.κΨdd_ψ P h1 g _ (C.hMψ l)]
    simp only [trL_eq, mat_comp, inner_eq, ofLp_apply, C.hD3, C.hD4, C.hnψ, mat_clm, GC,
      Matrix.mul_assoc, ofLp_toLp]
  · simp only [trL_eq, mat_comp, inner_eq, ofLp_apply, C.hS0, mat_clm, S0C]

/-- **`prop:O1`, integrand in matrix form, coupled columns `A`.** -/
theorem RHS_mask (C : MCoords m A Λ) (o : Frozen.Obs Sp) (θ : Frozen.Par N) :
    m.RHS o θ =
      ofLp (m.U o θ) ⬝ᵥ ((Smat (Gcp m A θ) + S0C C) *ᵥ ofLp (m.X θ)) +
      trace (mat (fderiv ℝ o.gΦ (m.X θ)) * dXi C θ) / 2 -
      Est.nabla3 (C.T (m.X θ)) (ofLp (m.U o θ)) (dXi C θ) / 2 := by
  have hD : ∀ z, fderiv ℝ (fderiv ℝ m.gf) z = m.D3 z := fun _ => rfl
  have hH : m.Hinv θ (m.X θ) = m.HiX θ := rfl
  refine Eq.trans ?_ (Est.sum_O1_mask A hc_sqrt (C.hT _) (GC_symm m _) (mat (fderiv ℝ o.gΦ (m.X θ)))
    (S0C C) C.w (ofLp (m.U o θ)) (ofLp (m.X θ)))
  unfold Frozen.Core.RHS
  rw [← C.e.symm.sum_comp, Fintype.sum_sum_type, Fintype.sum_prod_type]
  congr 1; congr 1
  · refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    simp only [Frozen.Core.Tc, hD, hH, C.hnX, map_zero, ContinuousLinearMap.zero_apply,
      inner_zero_left, zero_div, add_zero, sub_zero]
    simp only [inner_eq, ofLp_apply, C.hD3, C.hMX, mat_clm, GC]
  · refine sum_congr rfl fun l _ => ?_
    simp only [Frozen.Core.Tc, hD, hH, C.hMψ, map_zero, ContinuousLinearMap.zero_apply,
      inner_zero_left, inner_zero_right, zero_div, add_zero, sub_zero, zero_sub, zero_add]
    simp only [inner_eq, ofLp_apply, C.hD3, C.hnψ, mat_clm, GC, ofLp_toLp]
  · simp only [inner_eq, ofLp_apply, C.hS0, mat_clm, S0C]

/-! ### The record of one realisation -/

/-- The hypotheses for the model and one observable pair. The bounds on the derivatives are needed only at
the critical points `x(θ)`. `Q.μ` plays no role. -/
structure CHyps (C : MCoords m A Λ) (Q : Consts ι κ) (P : Sp →L[ℝ] Sp) (o : Frozen.Obs Sp) : Prop where
  hκ : ∀ θ, 1 ≤ m.κb θ
  hT : ∀ θ r, TriB (C.T (m.X θ) r) Q.c₃
  hF : ∀ θ r, QuadB (C.F (m.X θ) r) Q.c₄
  hPs : ∀ u w, ⟪P u, w⟫ = ⟪u, P w⟫
  hP : OpLe (mat P) (Q.π₀ / nR)
  hg : ∀ θ, vn (ofLp (o.gΦ (m.X θ))) ≤ Q.φ₁ * (Real.sqrt nR + vn (ofLp (m.X θ))) / nR
  hM : ∀ θ, Est.MBound Q (mat (fderiv ℝ o.gΦ (m.X θ))) (ofLp (m.X θ))

/-- `‖δχ‖` and `‖Δ‖`, as bounds on `‖D_χ‖` and `‖D_Δ‖`. -/
noncomputable def eχC (C : MCoords m A Λ) (G : Matrix Ix Ix ℝ) : ℝ :=
  fro (χR G - C.χ0R) + nR / pR * fro (χL G - C.χ0L)
noncomputable def eΔC (C : MCoords m A Λ) (x : Ix → ℝ) : ℝ :=
  fro (ΓR x - C.QR) + nR / pR * fro (ΓL x - C.QL)

lemma eχC_nonneg (C : MCoords m A Λ) (G : Matrix Ix Ix ℝ) : 0 ≤ eχC C G :=
  add_nonneg (Est.fro_nonneg _) (mul_nonneg (by positivity) (Est.fro_nonneg _))

lemma eΔC_nonneg (C : MCoords m A Λ) (x : Ix → ℝ) : 0 ≤ eΔC C x :=
  add_nonneg (Est.fro_nonneg _) (mul_nonneg (by positivity) (Est.fro_nonneg _))

lemma opLe_GC (m : Frozen.Core Sp N) (θ : Frozen.Par N) : OpLe (GC m θ) (m.κb θ) :=
  opLe_mat (m.norm_HiX_le_κ θ)

lemma opLe_Gcp (m : Frozen.Core Sp N) (A : Finset K) (θ : Frozen.Par N) :
    OpLe (Gcp m A θ) (m.κb θ) := by
  have h := ((Est.opLe_Pm A).mul (opLe_GC m θ) zero_le_one).mul (Est.opLe_Pm A)
    (mul_nonneg zero_le_one (m.κb_nonneg θ))
  simpa [Gcp] using h

lemma vn_xcp_le (m : Frozen.Core Sp N) (A : Finset K) (θ : Frozen.Par N) :
    vn (xcp m A θ) ≤ vn (ofLp (m.X θ)) := by
  simpa [xcp] using Est.opLe_Pm A (ofLp (m.X θ))

variable {C : MCoords m A Λ} {Q : Consts ι κ} {P : EuclideanSpace ℝ ((ι ⊕ κ) × K) →L[ℝ]
  EuclideanSpace ℝ ((ι ⊕ κ) × K)} {o : Frozen.Obs (EuclideanSpace ℝ ((ι ⊕ κ) × K))}

lemma CHyps.κpos (H : CHyps C Q P o) (θ : Frozen.Par N) : 0 < m.κb θ := zero_lt_one.trans_le (H.hκ θ)

/-- One realisation at `θ`, as a record of the estimates with `μ⁻¹ = κ(θ)`. -/
noncomputable def recC (H : CHyps C Q P o) (θ : Frozen.Par N) :
    Est.Frozen (Q.atK (m.κb θ) (H.κpos θ)) K where
  x := ofLp (m.X θ)
  G := GC m θ
  P := mat P
  M := mat (fderiv ℝ o.gΦ (m.X θ))
  g := ofLp (o.gΦ (m.X θ))
  T := C.T (m.X θ)
  F := C.F (m.X θ)
  Dχ := bd (χR (Gcp m A θ) - C.χ0R) ((nR / pR) • (χL (Gcp m A θ) - C.χ0L))
  DΔ := bd (ΓR (xcp m A θ) - C.QR) ((nR / pR) • (ΓL (xcp m A θ) - C.QL))
  δχ := eχC C (Gcp m A θ)
  δΔ := eΔC C (xcp m A θ)
  hG := by rw [Consts.atK_μ]; exact opLe_GC m θ
  hGs := GC_symm m θ
  hP := H.hP
  hPs := mat_symm H.hPs
  hg := H.hg θ
  hM := ⟨(H.hM θ).op, (H.hM θ).tr⟩
  hT := H.hT θ
  hF := H.hF θ
  hδχ := eχC_nonneg C _
  hδΔ := eΔC_nonneg C _
  hDχ := Est.opLe_bd_smul _ _
  hDΔ := Est.opLe_bd_smul _ _
  xc := xcp m A θ
  Gc := Gcp m A θ
  Nc := mat (m.Nop P θ) * Pm A
  hxc := vn_xcp_le m A θ
  hGc := by rw [Consts.atK_μ]; exact opLe_Gcp m A θ
  hNc := by
    rw [Consts.atK_μ, mat_Nop]
    have hk := m.κb_nonneg θ
    have hz : 0 ≤ Q.π₀ / nR := div_nonneg Q.hπ₀ (Nat.cast_nonneg _)
    have h := (((opLe_GC m θ).mul H.hP hk).mul (opLe_GC m θ) (mul_nonneg hk hz)).mul
      (Est.opLe_Pm A) (mul_nonneg (mul_nonneg hk hz) hk)
    rw [mul_one] at h
    exact h

lemma recC_dS (H : CHyps C Q P o) (θ : Frozen.Par N) :
    (recC H θ).dS = Smat (Gcp m A θ) + S0C C := by
  have hn : nR ≠ 0 := (lt_of_lt_of_le one_pos Q.hn).ne'
  rw [S0C, Est.decomp_S hn]; rfl

lemma recC_dΞ (H : CHyps C Q P o) (θ : Frozen.Par N) : (recC H θ).dΞ = dXi C θ := by
  have hn : nR ≠ 0 := (lt_of_lt_of_le one_pos Q.hn).ne'
  have h := Est.decomp_W hn (xcp m A θ) C.QL C.QR
  rw [← C.hw] at h
  rw [dXi, ← Matrix.sub_mul, ← Matrix.mul_sub, h]
  simp only [Est.Frozen.dΞ, Est.Frozen.AΔ, Est.Frozen.AR, Matrix.mul_add, Matrix.add_mul]
  rfl

lemma recC_N (H : CHyps C Q P o) (θ : Frozen.Par N) : (recC H θ).N = mat (m.Nop P θ) :=
  (mat_Nop P θ).symm

lemma recC_v (H : CHyps C Q P o) (θ : Frozen.Par N) : (recC H θ).v = ofLp (m.vv P θ) := by
  rw [ofLp_vv C, Est.Frozen.v, recC_N]; rfl

lemma recC_u (H : CHyps C Q P o) (θ : Frozen.Par N) : (recC H θ).u = ofLp (m.U o θ) := by
  rw [ofLp_U]; rfl

/-- **The integrand of `prop:O1` is `rhs1`.** -/
theorem RHS_recC (H : CHyps C Q P o) (θ : Frozen.Par N) : m.RHS o θ = (recC H θ).rhs1 := by
  rw [RHS_mask C o θ, Est.Frozen.rhs1, recC_dΞ, recC_dS, recC_u]; rfl

/-- **The integrand of `prop:O2` is `rhs2`.** -/
theorem RHS2_recC (H : CHyps C Q P o) (hA : A.Nonempty) {s : ℝ} (h0 : 0 < s) (h1 : s < 1)
    (g : Fin (N + 1) → ℝ) :
    m.RHS2 P s (Frozen.Core.thS s g) = (recC H (Frozen.Core.thS s g)).rhs2 := by
  rw [RHS2_mask C hA H.hPs h0 h1 g rfl, Est.Frozen.rhs2, recC_dΞ, recC_dS, recC_v, recC_N]
  rfl

/-! ### Integrability -/

local notation "γ" => gaussPi (N + 1)
local notation "θs" => Frozen.Core.thS

/-- The weight `W = κ⁵(1 + ‖x‖/√n)`. -/
noncomputable def Wt (m : Frozen.Core Sp N) (θ : Frozen.Par N) : ℝ :=
  m.κb θ ^ 5 * (1 + ‖m.X θ‖ / Real.sqrt nR)

lemma recC_W (H : CHyps C Q P o) (θ : Frozen.Par N) :
    m.κb θ ^ 5 * (recC H θ).Z = Wt m θ := by
  simp only [Wt, Est.Frozen.Z, recC, vn_ofLp]; rfl

lemma continuous_Wt (m : Frozen.Core Sp N) : Continuous (Wt (ι := ι) (κ := κ) (K := K) m) := by
  have h1 := m.κb_cont
  have h2 := m.contDiff_X.continuous
  unfold Wt; fun_prop

lemma pgP_Wt (m : Frozen.Core Sp N) : PolyGrowth (Wt (ι := ι) (κ := κ) (K := K) m) := by
  have h := ((polyGrowth_const (E := Frozen.Par N) 1).add (m.pgX.const_mul (Real.sqrt nR)⁻¹))
  have h' := (m.pgκ.pow 5).mul h
  refine h'.of_le fun θ => le_of_eq ?_
  have h0 : 0 ≤ Wt (ι := ι) (κ := κ) (K := K) m θ :=
    mul_nonneg (pow_nonneg (m.κb_nonneg θ) 5)
      (add_nonneg zero_le_one (div_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)))
  rw [abs_of_nonneg h0, Wt, div_eq_inv_mul]

lemma continuous_Wt_s (m : Frozen.Core Sp N) (s : ℝ) (k : ℕ) :
    Continuous (fun g => Wt (ι := ι) (κ := κ) (K := K) m (θs s g) ^ k) :=
  ((continuous_Wt m).comp (Frozen.Core.continuous_th _ _)).pow k

lemma pg_Wt_s (m : Frozen.Core Sp N) (s : ℝ) (k : ℕ) :
    PolyGrowth (fun g => Wt (ι := ι) (κ := κ) (K := K) m (θs s g) ^ k) :=
  ((pgP_Wt m).comp (Frozen.Core.norm_th_le (Real.sqrt s) (Real.sqrt (1 - s)))).pow k

lemma continuous_GC (m : Frozen.Core Sp N) : Continuous (GC (ι := ι) (κ := κ) (K := K) m) :=
  continuous_mat.comp m.contDiff_HiX.continuous

lemma continuous_Gcp (m : Frozen.Core Sp N) (A : Finset K) :
    Continuous (Gcp (ι := ι) (κ := κ) m A) :=
  (continuous_const.matrix_mul (continuous_GC m)).matrix_mul continuous_const

lemma continuous_xcp (m : Frozen.Core Sp N) (A : Finset K) :
    Continuous (xcp (ι := ι) (κ := κ) m A) :=
  continuous_const.matrix_mulVec ((PiLp.continuous_ofLp 2 _).comp m.contDiff_X.continuous)

lemma continuous_χR : Continuous (χR (ι := ι) (κ := κ) (K := K)) := by
  refine continuous_pi fun a => continuous_pi fun b => ?_
  show Continuous fun G : Matrix Ix Ix ℝ => pR⁻¹ * ∑ j, G (Sum.inr j, a) (Sum.inr j, b)
  fun_prop

lemma continuous_χL : Continuous (χL (ι := ι) (κ := κ) (K := K)) := by
  refine continuous_pi fun a => continuous_pi fun b => ?_
  show Continuous fun G : Matrix Ix Ix ℝ => nR⁻¹ * ∑ j, G (Sum.inl j, a) (Sum.inl j, b)
  fun_prop

lemma continuous_ΓR : Continuous (ΓR (ι := ι) (κ := κ) (K := K)) := by
  refine continuous_pi fun a => continuous_pi fun b => ?_
  show Continuous fun x : Ix → ℝ => pR⁻¹ * ∑ j, x (Sum.inr j, a) * x (Sum.inr j, b)
  fun_prop

lemma continuous_ΓL : Continuous (ΓL (ι := ι) (κ := κ) (K := K)) := by
  refine continuous_pi fun a => continuous_pi fun b => ?_
  show Continuous fun x : Ix → ℝ => nR⁻¹ * ∑ j, x (Sum.inl j, a) * x (Sum.inl j, b)
  fun_prop

lemma continuous_eχC (C : MCoords m A Λ) : Continuous fun θ => eχC C (Gcp m A θ) := by
  have hG := continuous_Gcp m A
  unfold eχC
  exact (continuous_fro.comp ((continuous_χR.comp hG).sub continuous_const)).add
    (continuous_const.mul (continuous_fro.comp ((continuous_χL.comp hG).sub continuous_const)))

lemma continuous_eΔC (C : MCoords m A Λ) : Continuous fun θ => eΔC C (xcp m A θ) := by
  have hx := continuous_xcp m A
  unfold eΔC
  exact (continuous_fro.comp ((continuous_ΓR.comp hx).sub continuous_const)).add
    (continuous_const.mul (continuous_fro.comp ((continuous_ΓL.comp hx).sub continuous_const)))

lemma pgP_eχC (C : MCoords m A Λ) : PolyGrowth fun θ => eχC C (Gcp m A θ) := by
  refine PolyGrowth.of_le (h := fun θ => Fintype.card K * (m.κb θ + l1 C.χ0R) +
    nR / pR * (Fintype.card K * (m.κb θ + l1 C.χ0L))) ?_ fun θ => ?_
  · exact ((m.pgκ.add (polyGrowth_const _)).const_mul _).add
      (((m.pgκ.add (polyGrowth_const _)).const_mul _).const_mul _)
  · rw [abs_of_nonneg (eχC_nonneg C _)]
    have hk := m.κb_nonneg θ
    exact add_le_add (fro_sub_le hk (abs_χR_le hk (opLe_Gcp m A θ)))
      (mul_le_mul_of_nonneg_left (fro_sub_le hk (abs_χL_le hk (opLe_Gcp m A θ))) (by positivity))

lemma vn_xcp_sq_le (m : Frozen.Core Sp N) (A : Finset K) (θ : Frozen.Par N) :
    vn (xcp m A θ) ^ 2 ≤ ‖m.X θ‖ ^ 2 := by
  have h := vn_xcp_le m A θ
  rw [vn_ofLp (m.X θ)] at h
  exact pow_le_pow_left₀ (Est.vn_nonneg _) h 2

lemma pgP_eΔC (C : MCoords m A Λ) : PolyGrowth fun θ => eΔC C (xcp m A θ) := by
  refine PolyGrowth.of_le (h := fun θ => Fintype.card K * (‖m.X θ‖ ^ 2 + l1 C.QR) +
    nR / pR * (Fintype.card K * (‖m.X θ‖ ^ 2 + l1 C.QL))) ?_ fun θ => ?_
  · exact (((m.pgX.pow 2).add (polyGrowth_const _)).const_mul _).add
      ((((m.pgX.pow 2).add (polyGrowth_const _)).const_mul _).const_mul _)
  · rw [abs_of_nonneg (eΔC_nonneg C _)]
    have hx := vn_xcp_sq_le m A θ
    exact add_le_add (fro_sub_le (sq_nonneg _) fun a b => (abs_ΓR_le _ a b).trans hx)
      (mul_le_mul_of_nonneg_left (fro_sub_le (sq_nonneg _) fun a b => (abs_ΓL_le _ a b).trans hx)
        (by positivity))

lemma memLp_s {f : Frozen.Par N → ℝ} (hc : Continuous f) (hf : PolyGrowth f) (s : ℝ) :
    MemLp (fun g => f (θs s g)) 2 γ :=
  memLp_of_pg (hc.comp (Frozen.Core.continuous_th _ _))
    (hf.comp (Frozen.Core.norm_th_le (Real.sqrt s) (Real.sqrt (1 - s))))

/-! ### Derivative bounds -/

lemma close_le {a b c r r' x y : ℝ} (_ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (h : r ≤ r')
    (hx : 0 ≤ x) (hy : 0 ≤ y) : b * (r * x) + c * (r * y) ≤ r' * (b * x + c * y) := by
  have e : r' * (b * x + c * y) = b * (r' * x) + c * (r' * y) := by ring
  rw [e]
  exact add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h hx) hb)
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h hy) hc)

/-- **Derivative bound for `prop:O1`** with row-local variables and random `‖H⁻¹‖ ≤ κ`: if `E W³ ≤ M₃` and
`E W⁴ ≤ M₄` for `W = κ⁵(1 + ‖x‖/√n)`, then `|E RHS(s)| ≤ A₁M₃/√n + √M₄ (B₁ 𝓔_χ + C₁ 𝓔_Δ)`. -/
theorem boundC_O1 (H : CHyps C Q P o) (s : ℝ) {M₃ M₄ : ℝ}
    (hM3 : ∫ g, Wt m (θs s g) ^ 3 ∂γ ≤ M₃) (hM4 : ∫ g, Wt m (θs s g) ^ 4 ∂γ ≤ M₄) :
    |∫ g, m.RHS o (θs s g) ∂γ| ≤ Est.Frozen.A1 (K := K) (Q := Q.base) * M₃ / Q.s +
      Real.sqrt M₄ * (Est.Frozen.B1 (Q := Q.base) *
          Real.sqrt (∫ g, eχC C (Gcp m A (θs s g)) ^ 2 ∂γ) +
        Est.Frozen.C1' (K := K) (Q := Q.base) * Real.sqrt (∫ g, eΔC C (xcp m A (θs s g)) ^ 2 ∂γ)) := by
  obtain ⟨a1, b1, c1, -, -, -⟩ := Est.Frozen.consts_nonneg (K := K) (Q := Q.base)
  have hE := Est.Frozen.E_rhs1_le_pow (P := γ) (Q := Q) (k := fun g => m.κb (θs s g))
    (fun g => H.κpos _) (fun g => H.hκ _) (fun g => recC H (θs s g)) (M₃ := M₃)
    (by simp only [recC_W]; exact (pg_Wt_s m s 3).integrable (continuous_Wt_s m s 3).aestronglyMeasurable)
    (by simp only [recC_W]; exact hM3)
    (by simp only [recC_W]; exact memLp_of_pg (continuous_Wt_s m s 2) (pg_Wt_s m s 2))
    (memLp_s (continuous_eχC C) (pgP_eχC C) s) (memLp_s (continuous_eΔC C) (pgP_eΔC C) s)
  simp only [recC_W] at hE
  have h4 := Real.sqrt_le_sqrt hM4
  have hχ := Real.sqrt_nonneg (∫ g, eχC C (Gcp m A (θs s g)) ^ 2 ∂γ)
  have hΔ := Real.sqrt_nonneg (∫ g, eΔC C (xcp m A (θs s g)) ^ 2 ∂γ)
  calc |∫ g, m.RHS o (θs s g) ∂γ| ≤ ∫ g, |m.RHS o (θs s g)| ∂γ := abs_integral_le_integral_abs
    _ = ∫ g, |(recC H (θs s g)).rhs1| ∂γ := by simp_rw [RHS_recC H]
    _ ≤ _ := hE
    _ ≤ _ := by
        exact add_le_add le_rfl (close_le a1 b1 c1 h4 hχ hΔ)

/-- **Derivative bound for `prop:O2`** with row-local variables and random `‖H⁻¹‖ ≤ κ`. -/
theorem boundC_O2 (H : CHyps C Q P o) (hA : A.Nonempty) {s : ℝ} (h0 : 0 < s) (h1 : s < 1) {M₃ M₄ : ℝ}
    (hM3 : ∫ g, Wt m (θs s g) ^ 3 ∂γ ≤ M₃) (hM4 : ∫ g, Wt m (θs s g) ^ 4 ∂γ ≤ M₄) :
    |∫ g, m.RHS2 P s (θs s g) ∂γ| ≤ Est.Frozen.A2 (K := K) (Q := Q.base) * M₃ / Q.s +
      Real.sqrt M₄ * (Est.Frozen.B2 (K := K) (Q := Q.base) *
          Real.sqrt (∫ g, eχC C (Gcp m A (θs s g)) ^ 2 ∂γ) +
        Est.Frozen.C2 (K := K) (Q := Q.base) * Real.sqrt (∫ g, eΔC C (xcp m A (θs s g)) ^ 2 ∂γ)) := by
  obtain ⟨-, -, -, a1, b1, c1⟩ := Est.Frozen.consts_nonneg (K := K) (Q := Q.base)
  have hE := Est.Frozen.E_rhs2_le_pow (P := γ) (Q := Q) (k := fun g => m.κb (θs s g))
    (fun g => H.κpos _) (fun g => H.hκ _) (fun g => recC H (θs s g)) (M₃ := M₃)
    (by simp only [recC_W]; exact (pg_Wt_s m s 3).integrable (continuous_Wt_s m s 3).aestronglyMeasurable)
    (by simp only [recC_W]; exact hM3)
    (by simp only [recC_W]; exact memLp_of_pg (continuous_Wt_s m s 2) (pg_Wt_s m s 2))
    (memLp_s (continuous_eχC C) (pgP_eχC C) s) (memLp_s (continuous_eΔC C) (pgP_eΔC C) s)
  simp only [recC_W] at hE
  have h4 := Real.sqrt_le_sqrt hM4
  have hχ := Real.sqrt_nonneg (∫ g, eχC C (Gcp m A (θs s g)) ^ 2 ∂γ)
  have hΔ := Real.sqrt_nonneg (∫ g, eΔC C (xcp m A (θs s g)) ^ 2 ∂γ)
  calc |∫ g, m.RHS2 P s (θs s g) ∂γ| ≤ ∫ g, |m.RHS2 P s (θs s g)| ∂γ := abs_integral_le_integral_abs
    _ = ∫ g, |(recC H (θs s g)).rhs2| ∂γ := by simp_rw [RHS2_recC H hA h0 h1]
    _ ≤ _ := hE
    _ ≤ _ := by
        exact add_le_add le_rfl (close_le a1 b1 c1 h4 hχ hΔ)

end FrozenCGMT.Mask
