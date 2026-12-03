/-
**`lem:var` with row-local variables and a random `‖H⁻¹‖`.**

* `entC`: the entries of the order parameters `Γ_{L,R}(Πx)`, `χ_{L,R}(ΠH⁻¹Π)` over the coupled columns; they
  are the observable pairs `obsOC`, `obsPC` (`entC_eq`).
* `BHyps`: the hypotheses on the model alone. They give `CHyps` for each of the pairs (`BHyps.obs`).
* `varC_ent`: every entry has variance `≤ (K_Φ + K_Ψ) M₄/n` if `E W⁴ ≤ M₄`, `W = κ⁵(1 + ‖x‖/√n)`.
-/
import FrozenCGMT.Frozen.VarBound
import FrozenCGMT.Mask.Main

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
local notation "kR" => (Fintype.card K : ℝ)

variable {N : ℕ} {Λ : Type*} [Fintype Λ] {A : Finset K}
variable {m : Frozen.Core (EuclideanSpace ℝ ((ι ⊕ κ) × K)) N}

/-! ### The order parameters as observable pairs -/

/-- `ΠBΠ`. -/
def cp (A : Finset K) (B : Matrix Ix Ix ℝ) : Matrix Ix Ix ℝ := Pm A * B * Pm A

lemma cp_T (A : Finset K) {B : Matrix Ix Ix ℝ} (hB : Bᵀ = B) : (cp A B)ᵀ = cp A B := by
  rw [cp, transpose_mul, transpose_mul, hB, Est.Pm_T, Matrix.mul_assoc]

lemma opLe_cp (A : Finset K) {B : Matrix Ix Ix ℝ} {c : ℝ} (hc : 0 ≤ c) (hB : OpLe B c) :
    OpLe (cp A B) c := by
  have h := ((Est.opLe_Pm A).mul hB zero_le_one).mul (Est.opLe_Pm A) (mul_nonneg zero_le_one hc)
  simpa [cp] using h

lemma quad_cp (A : Finset K) (B : Matrix Ix Ix ℝ) (x : Ix → ℝ) :
    x ⬝ᵥ (cp A B *ᵥ x) = (Pm A *ᵥ x) ⬝ᵥ (B *ᵥ (Pm A *ᵥ x)) := by
  rw [cp, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    ← Matrix.mulVec_transpose, Est.Pm_T]

lemma trace_cp (A : Finset K) (B G : Matrix Ix Ix ℝ) :
    trace (cp A B * G) = trace (B * (Pm A * G * Pm A)) := by
  rw [cp, Matrix.mul_assoc, Matrix.mul_assoc, trace_mul_comm]
  simp only [Matrix.mul_assoc]

/-- The entries of the order parameters. -/
noncomputable def entC (m : Frozen.Core Sp N) (A : Finset K) (i : Fin 4 × K × K) (θ : Frozen.Par N) : ℝ :=
  ![ΓL (xcp m A θ) i.2.1 i.2.2, ΓR (xcp m A θ) i.2.1 i.2.2, χL (Gcp m A θ) i.2.1 i.2.2,
    χR (Gcp m A θ) i.2.1 i.2.2] i.1

noncomputable def obsOC (A : Finset K) (a b : K) : Fin 4 → Frozen.Obs Sp :=
  ![quadObs (cp A (nR⁻¹ • bd (Esym a b) 0)) (cp_T A (bdL_T _ a b)),
    quadObs (cp A (pR⁻¹ • bd 0 (Esym a b))) (cp_T A (bdR_T _ a b)), zeroObs, zeroObs]

noncomputable def obsPC (A : Finset K) (a b : K) : Fin 4 → (Sp →L[ℝ] Sp) :=
  ![0, 0, clm (cp A ((2 * nR)⁻¹ • bd (Esym a b) 0)), clm (cp A ((2 * pR)⁻¹ • bd 0 (Esym a b)))]

lemma obsΦC_L (a b : K) (θ : Frozen.Par N) :
    (obsOC (ι := ι) (κ := κ) A a b 0).Φ (m.X θ) = ΓL (xcp m A θ) a b := by
  have h := obsΦ_L (ι := ι) (κ := κ) a b (toLp 2 (xcp m A θ))
  simp only [obsO, obsOC, Matrix.cons_val_zero, quadObs_Φ, ofLp_toLp] at h ⊢
  rw [quad_cp]; exact h

lemma obsΦC_R (a b : K) (θ : Frozen.Par N) :
    (obsOC (ι := ι) (κ := κ) A a b 1).Φ (m.X θ) = ΓR (xcp m A θ) a b := by
  have h := obsΦ_R (ι := ι) (κ := κ) a b (toLp 2 (xcp m A θ))
  simp only [obsO, obsOC, Matrix.cons_val_one, Matrix.cons_val_zero, quadObs_Φ, ofLp_toLp] at h ⊢
  rw [quad_cp]; exact h

lemma Gcp_symm (m : Frozen.Core Sp N) (A : Finset K) (θ : Frozen.Par N) :
    (Gcp m A θ)ᵀ = Gcp m A θ := cp_T A (GC_symm m θ)

lemma trace_χL {G : Matrix Ix Ix ℝ} (hG : Gᵀ = G) (a b : K) :
    trace (((2 * nR)⁻¹ • bd (ι := ι) (κ := κ) (Esym a b) 0) * G) = χL G a b := by
  rw [Matrix.smul_mul, trace_smul, trace_bd]
  have : ∀ i, ∑ c, ∑ d, Esym a b c d * G (Sum.inl i, d) (Sum.inl i, c) =
      2 * G (Sum.inl i, a) (Sum.inl i, b) := fun i => by
    rw [sum_Esym a b (fun c d => G (Sum.inl i, d) (Sum.inl i, c))]
    have := congrFun (congrFun hG (Sum.inl i, a)) (Sum.inl i, b)
    rw [transpose_apply] at this
    rw [this]; ring
  simp only [this, Matrix.zero_apply, zero_mul, Finset.sum_const_zero, add_zero, smul_eq_mul, χL,
    ← Finset.mul_sum]
  rw [mul_inv]; ring

lemma trace_χR {G : Matrix Ix Ix ℝ} (hG : Gᵀ = G) (a b : K) :
    trace (((2 * pR)⁻¹ • bd (ι := ι) (κ := κ) 0 (Esym a b)) * G) = χR G a b := by
  rw [Matrix.smul_mul, trace_smul, trace_bd]
  have : ∀ j, ∑ c, ∑ d, Esym a b c d * G (Sum.inr j, d) (Sum.inr j, c) =
      2 * G (Sum.inr j, a) (Sum.inr j, b) := fun j => by
    rw [sum_Esym a b (fun c d => G (Sum.inr j, d) (Sum.inr j, c))]
    have := congrFun (congrFun hG (Sum.inr j, a)) (Sum.inr j, b)
    rw [transpose_apply] at this
    rw [this]; ring
  simp only [this, Matrix.zero_apply, zero_mul, Finset.sum_const_zero, zero_add, smul_eq_mul, χR,
    ← Finset.mul_sum]
  rw [mul_inv]; ring

lemma ΨC_L (a b : K) (θ : Frozen.Par N) : m.Ψ (obsPC A a b 2) θ = χL (Gcp m A θ) a b := by
  rw [← trace_χL (Gcp_symm m A θ)]
  unfold Frozen.Core.Ψ
  rw [trL_eq, mat_comp]
  show trace (mat (clm (cp A ((2 * nR)⁻¹ • bd (Esym a b) 0))) * GC m θ) = _
  rw [mat_clm, trace_cp]; rfl

lemma ΨC_R (a b : K) (θ : Frozen.Par N) : m.Ψ (obsPC A a b 3) θ = χR (Gcp m A θ) a b := by
  rw [← trace_χR (Gcp_symm m A θ)]
  unfold Frozen.Core.Ψ
  rw [trL_eq, mat_comp]
  show trace (mat (clm (cp A ((2 * pR)⁻¹ • bd 0 (Esym a b)))) * GC m θ) = _
  rw [mat_clm, trace_cp]; rfl

lemma ΨC_zero (θ : Frozen.Par N) : m.Ψ (0 : Sp →L[ℝ] Sp) θ = 0 := by
  unfold Frozen.Core.Ψ; simp

/-! ### Hypotheses -/

/-- The hypotheses on the model. The bounds are needed only at the critical points. -/
structure BHyps (C : MCoords m A Λ) (Q : Consts ι κ) : Prop where
  hκ : ∀ θ, 1 ≤ m.κb θ
  hT : ∀ θ r, TriB (C.T (m.X θ) r) Q.c₃
  hF : ∀ θ r, QuadB (C.F (m.X θ) r) Q.c₄
  hφ₁ : 2 ≤ Q.φ₁ ∧ 2 * Q.α ≤ Q.φ₁
  hφ₂ : 2 ≤ Q.φ₂ ∧ 2 * Q.α ≤ Q.φ₂
  hπ₀ : 1 ≤ Q.π₀ ∧ Q.α ≤ Q.π₀

variable {C : MCoords m A Λ} {Q : Consts ι κ}

/-- The four observable pairs satisfy `CHyps`. -/
theorem BHyps.obs (H : BHyps C Q) (a b : K) (j : Fin 4) :
    CHyps C Q (obsPC A a b j) (obsOC A a b j) := by
  have hn := nR_pos Q
  have hp := pR_pos Q
  have hα := Q.hα
  have e1 : |nR⁻¹| * 2 = 2 / nR := by rw [abs_of_pos (inv_pos.2 hn)]; ring
  have e2 : |pR⁻¹| * 2 = 2 * Q.α / nR := by rw [abs_of_pos (inv_pos.2 hp), pinv_eq Q]; ring
  have e3 : |(2 * nR)⁻¹| * 2 = 1 / nR := by
    rw [abs_of_pos (by positivity)]; field_simp
  have e4 : |(2 * pR)⁻¹| * 2 = Q.α / nR := by
    rw [abs_of_pos (by positivity), mul_inv, pinv_eq Q]; field_simp
  have dle : ∀ {u v : ℝ}, u ≤ v → u / nR ≤ v / nR := fun h => div_le_div_of_nonneg_right h hn.le
  have hz : 0 ≤ Q.π₀ / nR := div_nonneg Q.hπ₀ hn.le
  have hz2 : 0 ≤ Q.φ₂ / nR := div_nonneg Q.hφ₂ hn.le
  have oL : ∀ c : ℝ, OpLe (cp A (c • bd (ι := ι) (κ := κ) (Esym a b) 0)) (|c| * 2) := fun c =>
    opLe_cp A (by positivity) (opLe_L Q c a b)
  have oR : ∀ c : ℝ, OpLe (cp A (c • bd (ι := ι) (κ := κ) 0 (Esym a b))) (|c| * 2) := fun c =>
    opLe_cp A (by positivity) (opLe_R Q c a b)
  fin_cases j
  · exact ⟨H.hκ, H.hT, H.hF, by simp [obsPC], by simpa [obsPC] using zero_hP hz,
      fun θ => quad_hg (cp_T A (bdL_T _ a b)) ((oL _).mono e1.le) (dle H.hφ₁.1) hn Q.hφ₁ _,
      fun θ => Est.MBound.of_opLe ((quad_hM (cp_T A (bdL_T _ a b)) (oL _) _).mono
        (by rw [e1]; exact dle H.hφ₂.1))⟩
  · exact ⟨H.hκ, H.hT, H.hF, by simp [obsPC], by simpa [obsPC] using zero_hP hz,
      fun θ => quad_hg (cp_T A (bdR_T _ a b)) ((oR _).mono e2.le) (dle H.hφ₁.2) hn Q.hφ₁ _,
      fun θ => Est.MBound.of_opLe ((quad_hM (cp_T A (bdR_T _ a b)) (oR _) _).mono
        (by rw [e2]; exact dle H.hφ₂.2))⟩
  · refine ⟨H.hκ, H.hT, H.hF, clm_symm (cp_T A (bdL_T _ a b)), ?_, fun θ => zero_hg Q _,
      fun θ => Est.MBound.of_opLe (zero_hM hz2 _)⟩
    show OpLe (mat (clm _)) _
    rw [mat_clm]; exact (oL _).mono (by rw [e3]; exact dle H.hπ₀.1)
  · refine ⟨H.hκ, H.hT, H.hF, clm_symm (cp_T A (bdR_T _ a b)), ?_, fun θ => zero_hg Q _,
      fun θ => Est.MBound.of_opLe (zero_hM hz2 _)⟩
    show OpLe (mat (clm _)) _
    rw [mat_clm]; exact (oR _).mono (by rw [e4]; exact dle H.hπ₀.2)

/-! ### Gradient sums -/

lemma inner_MXC (C : MCoords m A Λ) (i : ι) (j : κ) (y z : Sp) :
    ⟪y, m.M (C.e.symm (Sum.inl (i, j))) z⟫ =
      (Real.sqrt pR)⁻¹ * (ofLp y ⬝ᵥ (Emat i j *ᵥ (Pm A *ᵥ ofLp z))) := by
  rw [C.hMX, inner_eq, ofLp_apply, mat_clm, smul_mulVec, dotProduct_smul, smul_eq_mul,
    Matrix.mulVec_mulVec]

lemma trL_MXC (C : MCoords m A Λ) (B : Sp →L[ℝ] Sp) (i : ι) (j : κ) :
    Frozen.Core.trL (B ∘L m.M (C.e.symm (Sum.inl (i, j)))) =
      (Real.sqrt pR)⁻¹ * trace ((mat B * Pm A) * Emat i j) := by
  rw [C.hMX, trL_eq, mat_comp, mat_clm, Matrix.mul_smul, trace_smul, smul_eq_mul, Est.Emat_Pm,
    Matrix.mul_assoc]

/-- `‖𝒢(Q)‖ ≤ ‖Q_R‖_F + α‖Q_L‖_F`. -/
noncomputable def G0C (C : MCoords m A Λ) : ℝ := fro C.QR + nR / pR * fro C.QL

lemma G0C_nonneg (C : MCoords m A Λ) : 0 ≤ G0C C :=
  add_nonneg (Est.fro_nonneg _) (mul_nonneg (by positivity) (Est.fro_nonneg _))

lemma sum_wC_le (C : MCoords m A Λ) (y : Sp) :
    ∑ l, ⟪y, m.nv (C.e.symm (Sum.inr l))⟫ ^ 2 ≤ G0C C * ‖y‖ ^ 2 := by
  have e : ∀ l, ⟪y, m.nv (C.e.symm (Sum.inr l))⟫ = ofLp y ⬝ᵥ C.w l := fun l => by
    rw [C.hnψ, inner_eq, ofLp_toLp]
  simp_rw [e]
  rw [sum_dot_w_sq, C.hw]
  have := (Est.opLe_bd_smul (ι := ι) (κ := κ) C.QR C.QL).bilin (ofLp y) (ofLp y)
  rw [vn_ofLp] at this
  refine (le_abs_self _).trans (this.trans (le_of_eq ?_))
  unfold G0C; ring

/-- `Σ_c (-a t tr(BM_c) + a⟪y, M_cx⟫ + b⟪y, n_c⟫)² ≤ 8k t²‖BΠ‖_F²/p + (4‖x‖²/p + G₀)‖y‖²`. -/
lemma grad_sumC (C : MCoords m A Λ) (Q : Consts ι κ) (B : Sp →L[ℝ] Sp)
    (θ : Frozen.Par N) (y : Sp) (h1 : |θ.1| ≤ 1) (h2 : |θ.2.1| ≤ 1) :
    ∑ c, (-(θ.1 * Frozen.Core.trL (B ∘L m.M c)) +
      (θ.1 * ⟪y, m.M c (m.X θ)⟫ + θ.2.1 * ⟪y, m.nv c⟫)) ^ 2 ≤
      8 * kR * pR⁻¹ * Est.froSq (mat B * Pm A) + (4 * pR⁻¹ * ‖m.X θ‖ ^ 2 + G0C C) * ‖y‖ ^ 2 := by
  have s1 : θ.1 ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg θ.1]
  have s2 : θ.2.1 ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg θ.2.1]
  have hp := pR_pos Q
  have hpi : 0 ≤ pR⁻¹ := by positivity
  rw [← C.e.symm.sum_comp, Fintype.sum_sum_type, Fintype.sum_prod_type]
  set t : ι → κ → ℝ := fun i j => trace ((mat B * Pm A) * Emat (K := K) i j)
  set d : ι → κ → ℝ := fun i j => ofLp y ⬝ᵥ (Emat (K := K) i j *ᵥ xcp m A θ)
  have hX : ∑ i, ∑ j, (-(θ.1 * Frozen.Core.trL (B ∘L m.M (C.e.symm (Sum.inl (i, j))))) +
      (θ.1 * ⟪y, m.M (C.e.symm (Sum.inl (i, j))) (m.X θ)⟫ +
        θ.2.1 * ⟪y, m.nv (C.e.symm (Sum.inl (i, j)))⟫)) ^ 2 ≤
      8 * kR * pR⁻¹ * Est.froSq (mat B * Pm A) + 4 * pR⁻¹ * ‖m.X θ‖ ^ 2 * ‖y‖ ^ 2 := by
    have e : ∀ i j, (-(θ.1 * Frozen.Core.trL (B ∘L m.M (C.e.symm (Sum.inl (i, j))))) +
        (θ.1 * ⟪y, m.M (C.e.symm (Sum.inl (i, j))) (m.X θ)⟫ +
          θ.2.1 * ⟪y, m.nv (C.e.symm (Sum.inl (i, j)))⟫)) ^ 2 =
        θ.1 ^ 2 * pR⁻¹ * (d i j - t i j) ^ 2 := fun i j => by
      rw [C.hnX, inner_zero_right, mul_zero, add_zero, inner_MXC C, trL_MXC C]
      simp only [d, t, xcp]
      rw [← sq_inv_sqrt Q]; ring
    simp_rw [e]
    have hb : ∀ i j, θ.1 ^ 2 * pR⁻¹ * (d i j - t i j) ^ 2 ≤
        2 * pR⁻¹ * t i j ^ 2 + 2 * pR⁻¹ * d i j ^ 2 := fun i j => by
      have h0 : 0 ≤ pR⁻¹ * (d i j - t i j) ^ 2 := by positivity
      nlinarith [sq_nonneg (d i j + t i j), mul_nonneg hpi (sq_nonneg (d i j + t i j))]
    calc _ ≤ ∑ i, ∑ j, (2 * pR⁻¹ * t i j ^ 2 + 2 * pR⁻¹ * d i j ^ 2) :=
          sum_le_sum fun i _ => sum_le_sum fun j _ => hb i j
      _ = 2 * pR⁻¹ * (∑ i, ∑ j, t i j ^ 2) + 2 * pR⁻¹ * ∑ i, ∑ j, d i j ^ 2 := by
          simp only [Finset.sum_add_distrib, Finset.mul_sum]
      _ ≤ 2 * pR⁻¹ * (4 * kR * Est.froSq (mat B * Pm A)) +
          2 * pR⁻¹ * (2 * vn (ofLp y) ^ 2 * ‖m.X θ‖ ^ 2) := by
          refine add_le_add (mul_le_mul_of_nonneg_left (sum_trace_Emat_sq _) (by positivity))
            (mul_le_mul_of_nonneg_left ((sum_dot_Emat_sq _ _).trans ?_) (by positivity))
          exact mul_le_mul_of_nonneg_left (vn_xcp_sq_le m A θ) (by positivity)
      _ = _ := by rw [vn_ofLp]; ring
  have hψ : ∑ l, (-(θ.1 * Frozen.Core.trL (B ∘L m.M (C.e.symm (Sum.inr l)))) +
      (θ.1 * ⟪y, m.M (C.e.symm (Sum.inr l)) (m.X θ)⟫ +
        θ.2.1 * ⟪y, m.nv (C.e.symm (Sum.inr l))⟫)) ^ 2 ≤ G0C C * ‖y‖ ^ 2 := by
    refine le_trans ?_ (sum_wC_le C y)
    refine sum_le_sum fun l _ => ?_
    simp only [C.hMψ, ContinuousLinearMap.zero_apply, inner_zero_right, ContinuousLinearMap.comp_zero,
      map_zero, mul_zero, neg_zero, zero_add, mul_pow]
    nlinarith [sq_nonneg ⟪y, m.nv (C.e.symm (Sum.inr l))⟫]
  nlinarith

/-! ### Pointwise bounds in terms of `W` -/

/-- The variance constants. -/
noncomputable def KΦC (C : MCoords m A Λ) (Q : Consts ι κ) : ℝ := (4 * Q.α + G0C C) * Q.φ₁ ^ 2

noncomputable def KΨC (C : MCoords m A Λ) (Q : Consts ι κ) : ℝ :=
  8 * kR ^ 2 * (1 + Q.α) * Q.π₀ ^ 2 +
    (4 * Q.α + G0C C) * (Q.c₃ ^ 2 * kR ^ 2 * Q.π₀ ^ 2 * (1 + Q.α⁻¹))

lemma KΦC_nonneg (C : MCoords m A Λ) (Q : Consts ι κ) : 0 ≤ KΦC C Q := by
  unfold KΦC; have := G0C_nonneg C; have := Q.hα; positivity

lemma KΨC_nonneg (C : MCoords m A Λ) (Q : Consts ι κ) : 0 ≤ KΨC C Q := by
  unfold KΨC; have := G0C_nonneg C; have := Q.hα; positivity

/-- `4‖x‖²/p + G₀ ≤ (4α + G₀)Z²`. -/
lemma coef_le (C : MCoords m A Λ) (Q : Consts ι κ) (r : ℝ) (hr : 0 ≤ r) :
    4 * pR⁻¹ * r ^ 2 + G0C C ≤ (4 * Q.α + G0C C) * (1 + r / Real.sqrt nR) ^ 2 := by
  have hn := nR_pos Q
  obtain ⟨-, e2, hZ⟩ := Z_facts Q r hr
  set Z := 1 + r / Real.sqrt nR
  have hG := G0C_nonneg C
  have hα := Q.hα
  have hZ2 : 1 ≤ Z ^ 2 := one_le_pow₀ hZ
  have h : 4 * pR⁻¹ * r ^ 2 ≤ 4 * Q.α * Z ^ 2 := by
    rw [pinv_eq Q]
    calc 4 * (Q.α / nR) * r ^ 2 ≤ 4 * (Q.α / nR) * (nR * Z ^ 2) := by gcongr
      _ = 4 * Q.α * Z ^ 2 := by field_simp
  have h' : G0C C * 1 ≤ G0C C * Z ^ 2 := mul_le_mul_of_nonneg_left hZ2 hG
  linarith

/-- `k^d Z⁴ ≤ (k⁵Z)⁴` for `d ≤ 20`. -/
lemma pow_weight {k Z : ℝ} (hk : 1 ≤ k) {d : ℕ} (hd : d ≤ 20) :
    k ^ d * Z ^ 4 ≤ (k ^ 5 * Z) ^ 4 := by
  rw [mul_pow, ← pow_mul]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hk hd) (by positivity)

variable {P : EuclideanSpace ℝ ((ι ⊕ κ) × K) →L[ℝ] EuclideanSpace ℝ ((ι ⊕ κ) × K)}
  {o : Frozen.Obs (EuclideanSpace ℝ ((ι ⊕ κ) × K))}

/-- `Σ_c (∂_{g_c}Φ)² ≤ K_Φ W⁴/n`. -/
lemma gradΦ_W (H : CHyps C Q P o) (θ : Frozen.Par N) (h1 : |θ.1| ≤ 1) (h2 : |θ.2.1| ≤ 1) :
    ∑ c, (θ.1 * ⟪m.U o θ, m.M c (m.X θ)⟫ + θ.2.1 * ⟪m.U o θ, m.nv c⟫) ^ 2 ≤
      KΦC C Q * Wt m θ ^ 4 / nR := by
  have hn := nR_pos Q
  have hs : 0 < Real.sqrt nR := Real.sqrt_pos.2 hn
  have hk := H.hκ θ
  have hk0 := m.κb_nonneg θ
  have hφ := Q.hφ₁
  have hG := G0C_nonneg C
  have hα := Q.hα
  set k := m.κb θ with hkd
  set r := ‖m.X θ‖ with hr
  obtain ⟨e1, -, hZ⟩ := Z_facts Q r (norm_nonneg _)
  have hW : Wt m θ = k ^ 5 * (1 + r / Real.sqrt nR) := rfl
  rw [hW]
  set Z := 1 + r / Real.sqrt nR
  have hU2 : ‖m.U o θ‖ ^ 2 ≤ Q.φ₁ ^ 2 * (k ^ 2 * Z ^ 2) / nR := by
    have hU : ‖m.U o θ‖ ≤ k * (Q.φ₁ * (Real.sqrt nR * Z) / nR) := by
      refine (m.norm_U_le_κ o θ).trans (mul_le_mul_of_nonneg_left ?_ hk0)
      have := H.hg θ
      rwa [vn_ofLp, vn_ofLp, e1] at this
    calc ‖m.U o θ‖ ^ 2 ≤ (k * (Q.φ₁ * (Real.sqrt nR * Z) / nR)) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hU 2
      _ = Q.φ₁ ^ 2 * (k ^ 2 * Z ^ 2) * (Real.sqrt nR ^ 2) / nR ^ 2 := by ring
      _ = _ := by rw [Real.sq_sqrt hn.le]; field_simp
  have hsum := grad_sumC C Q 0 θ (m.U o θ) h1 h2
  have hz : Est.froSq (mat (0 : Sp →L[ℝ] Sp) * Pm A) = 0 := by
    rw [mat_zero, Matrix.zero_mul]; simp [Est.froSq]
  simp only [ContinuousLinearMap.zero_comp, map_zero, mul_zero, neg_zero, zero_add, hz] at hsum
  refine hsum.trans ?_
  calc _ ≤ ((4 * Q.α + G0C C) * Z ^ 2) * (Q.φ₁ ^ 2 * (k ^ 2 * Z ^ 2) / nR) :=
        mul_le_mul (coef_le C Q r (norm_nonneg _)) hU2 (sq_nonneg _) (by positivity)
    _ = KΦC C Q * (k ^ 2 * Z ^ 4) / nR := by unfold KΦC; ring
    _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_weight hk (by norm_num))
        (KΦC_nonneg C Q)) hn.le

/-- `Σ_c (∂_{g_c}tr(ΠH⁻¹))² ≤ K_Ψ W⁴/n`. -/
lemma gradΨ_W (H : CHyps C Q P o) (θ : Frozen.Par N) (h1 : |θ.1| ≤ 1) (h2 : |θ.2.1| ≤ 1) :
    ∑ c, (-(θ.1 * Frozen.Core.trL (m.Nop P θ ∘L m.M c)) +
      (θ.1 * ⟪m.vv P θ, m.M c (m.X θ)⟫ + θ.2.1 * ⟪m.vv P θ, m.nv c⟫)) ^ 2 ≤
      KΨC C Q * Wt m θ ^ 4 / nR := by
  have hn := nR_pos Q
  have hp := pR_pos Q
  have hk := H.hκ θ
  have hk0 := m.κb_nonneg θ
  have hG0 := G0C_nonneg C
  have hα := Q.hα
  have hπ := Q.hπ₀
  have hc := Q.hc₃
  have hNP := (recC H θ).hNc
  rw [Consts.atK_μ] at hNP
  have hN : OpLe (mat (m.Nop P θ)) (m.κb θ * (Q.π₀ / nR) * m.κb θ) := by
    rw [mat_Nop]
    exact ((opLe_GC m θ).mul H.hP hk0).mul (opLe_GC m θ) (by positivity)
  have hNP' : OpLe (mat (m.Nop P θ) * Pm A) (m.κb θ * (Q.π₀ / nR) * m.κb θ) := hNP
  have hGC := opLe_GC m θ
  have hW : Wt m θ = m.κb θ ^ 5 * (1 + ‖m.X θ‖ / Real.sqrt nR) := rfl
  rw [hW]
  set k := m.κb θ
  set r := ‖m.X θ‖
  set ν := k * (Q.π₀ / nR) * k with hνd
  obtain ⟨-, -, hZ⟩ := Z_facts Q r (norm_nonneg _)
  have hco := coef_le C Q r (norm_nonneg _)
  set Z := 1 + r / Real.sqrt nR
  have hZ0 : 0 ≤ Z := zero_le_one.trans hZ
  have hν : 0 ≤ ν := by positivity
  have hF := froSq_le hNP'
  rw [card_Ix] at hF
  have hw := Est.vn_wv_le hc hν (H.hT θ) hN (Nm_symm H.hPs θ)
  rw [card_sum] at hw
  have hv : ‖m.vv P θ‖ ≤ k * (Q.c₃ * kR * ν * Real.sqrt (nR + pR)) := by
    rw [← vn_ofLp, ofLp_vv C]
    exact (hGC _).trans (mul_le_mul_of_nonneg_left hw hk0)
  have hv2 : ‖m.vv P θ‖ ^ 2 ≤ Q.c₃ ^ 2 * kR ^ 2 * Q.π₀ ^ 2 * (1 + Q.α⁻¹) * k ^ 6 / nR := by
    calc ‖m.vv P θ‖ ^ 2 ≤ (k * (Q.c₃ * kR * ν * Real.sqrt (nR + pR))) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hv 2
      _ = k ^ 2 * (Q.c₃ * kR * ν) ^ 2 * Real.sqrt (nR + pR) ^ 2 := by ring
      _ = _ := by
          rw [Real.sq_sqrt (by positivity), np_sum Q, hνd]; field_simp
  have ht : 8 * kR * pR⁻¹ * Est.froSq (mat (m.Nop P θ) * Pm A) ≤
      8 * kR ^ 2 * (1 + Q.α) * Q.π₀ ^ 2 * k ^ 4 / nR := by
    calc _ ≤ 8 * kR * pR⁻¹ * ((nR + pR) * kR * ν ^ 2) :=
          mul_le_mul_of_nonneg_left hF (by positivity)
      _ = 8 * kR ^ 2 * (1 + Q.α) * Q.π₀ ^ 2 * k ^ 4 / nR / nR := by
          rw [pinv_eq Q, np_sum Q, hνd]; field_simp; ring
      _ ≤ _ := div_le_self (by positivity) Q.hn
  refine (grad_sumC C Q (m.Nop P θ) θ (m.vv P θ) h1 h2).trans ?_
  have h3 : (4 * pR⁻¹ * r ^ 2 + G0C C) * ‖m.vv P θ‖ ^ 2 ≤ ((4 * Q.α + G0C C) * Z ^ 2) *
      (Q.c₃ ^ 2 * kR ^ 2 * Q.π₀ ^ 2 * (1 + Q.α⁻¹) * k ^ 6 / nR) :=
    mul_le_mul hco hv2 (sq_nonneg _) (by positivity)
  have w4 : k ^ 4 ≤ (k ^ 5 * Z) ^ 4 := by
    have h := pow_weight (Z := Z) hk (d := 4) (by norm_num)
    have : k ^ 4 * 1 ≤ k ^ 4 * Z ^ 4 := mul_le_mul_of_nonneg_left (one_le_pow₀ hZ) (by positivity)
    linarith
  have w6 : k ^ 6 * Z ^ 2 ≤ (k ^ 5 * Z) ^ 4 := by
    have h := pow_weight (Z := Z) hk (d := 6) (by norm_num)
    have : k ^ 6 * Z ^ 2 ≤ k ^ 6 * Z ^ 4 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hZ (by norm_num)) (by positivity)
    linarith
  set W4 := (k ^ 5 * Z) ^ 4
  have c1 : 0 ≤ 8 * kR ^ 2 * (1 + Q.α) * Q.π₀ ^ 2 / nR := by positivity
  have c2 : 0 ≤ (4 * Q.α + G0C C) * (Q.c₃ ^ 2 * kR ^ 2 * Q.π₀ ^ 2 * (1 + Q.α⁻¹)) / nR := by positivity
  have g1 := mul_le_mul_of_nonneg_left w4 c1
  have g2 := mul_le_mul_of_nonneg_left w6 c2
  calc _ ≤ 8 * kR ^ 2 * (1 + Q.α) * Q.π₀ ^ 2 * k ^ 4 / nR + ((4 * Q.α + G0C C) * Z ^ 2) *
        (Q.c₃ ^ 2 * kR ^ 2 * Q.π₀ ^ 2 * (1 + Q.α⁻¹) * k ^ 6 / nR) := add_le_add ht h3
    _ = 8 * kR ^ 2 * (1 + Q.α) * Q.π₀ ^ 2 / nR * k ^ 4 + (4 * Q.α + G0C C) *
        (Q.c₃ ^ 2 * kR ^ 2 * Q.π₀ ^ 2 * (1 + Q.α⁻¹)) / nR * (k ^ 6 * Z ^ 2) := by ring
    _ ≤ _ := add_le_add g1 g2
    _ = KΨC C Q * W4 / nR := by unfold KΨC; ring

/-! ### The variance of the order parameters -/

local notation "γ" => gaussPi (N + 1)
local notation "θs" => Frozen.Core.thS

lemma int_gradC (m : Frozen.Core Sp N) (s : ℝ) {f : Fin (N + 1) → (Fin (N + 1) → ℝ) → ℝ}
    (hf : ∀ c, Integrable (fun g => f c g ^ 2) γ) {B M nn : ℝ} (hB : 0 ≤ B) (hn : 0 < nn)
    (hpt : ∀ g, ∑ c, f c g ^ 2 ≤ B * Wt m (θs s g) ^ 4 / nn)
    (hM : ∫ g, Wt m (θs s g) ^ 4 ∂γ ≤ M) :
    ∑ c, ∫ g, f c g ^ 2 ∂γ ≤ B * M / nn := by
  rw [← integral_finsetSum _ fun c _ => hf c]
  have hW := (pg_Wt_s m s 4).integrable (continuous_Wt_s m s 4).aestronglyMeasurable
  calc ∫ g, ∑ c, f c g ^ 2 ∂γ ≤ ∫ g, B * Wt m (θs s g) ^ 4 / nn ∂γ :=
        integral_mono (integrable_finsetSum _ fun c _ => hf c) ((hW.const_mul B).div_const nn) hpt
    _ = B * (∫ g, Wt m (θs s g) ^ 4 ∂γ) / nn := by rw [integral_div, integral_const_mul]
    _ ≤ B * M / nn := by gcongr

/-- **`lem:var` with row-local variables and random `‖H⁻¹‖`.** -/
theorem varC_ent (H : BHyps C Q) (g4 : PolyGrowth (fun z : Sp => ‖m.D4 z‖)) {s M : ℝ}
    (hs : s ∈ Set.Icc (0:ℝ) 1) (hM : ∫ g, Wt m (θs s g) ^ 4 ∂γ ≤ M) (i : Fin 4 × K × K) :
    ∫ g, entC m A i (θs s g) ^ 2 ∂γ - (∫ g, entC m A i (θs s g) ∂γ) ^ 2 ≤
      (KΦC C Q + KΨC C Q) * M / nR := by
  have hn := nR_pos Q
  have hΦ0 := KΦC_nonneg C Q
  have hΨ0 := KΨC_nonneg C Q
  have hM0 : 0 ≤ M := (integral_nonneg fun g => by positivity).trans hM
  obtain ⟨h1, h2⟩ := sqrt_s_le hs
  set α := Real.sqrt s with hαd
  set β := Real.sqrt (1 - s) with hβd
  obtain ⟨j, a, b⟩ := i
  have Hj := H.obs a b j
  have caseΦ : ∀ (o : Frozen.Obs Sp) (P' : Sp →L[ℝ] Sp), CHyps C Q P' o →
      (∀ g, entC m A (j, a, b) (θs s g) = m.FΦ o α β g) →
      ∫ g, entC m A (j, a, b) (θs s g) ^ 2 ∂γ - (∫ g, entC m A (j, a, b) (θs s g) ∂γ) ^ 2 ≤
        (KΦC C Q + KΨC C Q) * M / nR := fun o P' Ho he => by
    simp_rw [he]
    refine (m.var_Φ o α β).trans ?_
    refine (int_gradC m s (f := fun c g => m.FΦd o α β c g)
      (fun c => ((m.pg_FΦd o α β c).pow 2).integrable
        (((m.contDiff_FΦd o α β c).continuous.pow 2).aestronglyMeasurable)) hΦ0 hn
      (fun g => ?_) hM).trans ?_
    · simp_rw [m.FΦd_eq o α β, neg_sq]
      exact gradΦ_W Ho (Frozen.Core.th α β g) h1 h2
    · gcongr; linarith
  have caseΨ : ∀ (P' : Sp →L[ℝ] Sp) (o : Frozen.Obs Sp), CHyps C Q P' o →
      (∀ g, entC m A (j, a, b) (θs s g) = m.Ψ P' (Frozen.Core.th α β g)) →
      ∫ g, entC m A (j, a, b) (θs s g) ^ 2 ∂γ - (∫ g, entC m A (j, a, b) (θs s g) ∂γ) ^ 2 ≤
        (KΦC C Q + KΨC C Q) * M / nR := fun P' o Ho he => by
    simp_rw [he]
    refine (m.var_Ψ P' g4 α β).trans ?_
    refine (int_gradC m s (f := fun c g => m.Ψd P' (Frozen.Core.th α β g) c)
      (fun c => (((m.pgP_Ψd P' c).comp (Frozen.Core.norm_th_le α β)).pow 2).integrable
        ((((m.contDiff_Ψd P' c).continuous.comp
          (Frozen.Core.continuous_th α β)).pow 2).aestronglyMeasurable))
      hΨ0 hn (fun g => ?_) hM).trans ?_
    · simp_rw [m.Ψd_eq P']
      exact gradΨ_W Ho (Frozen.Core.th α β g) h1 h2
    · gcongr; linarith
  fin_cases j
  · exact caseΦ _ _ Hj fun g => (obsΦC_L a b _).symm
  · exact caseΦ _ _ Hj fun g => (obsΦC_R a b _).symm
  · exact caseΨ _ _ Hj fun g => (ΨC_L a b _).symm
  · exact caseΨ _ _ Hj fun g => (ΨC_R a b _).symm

end FrozenCGMT.Mask
