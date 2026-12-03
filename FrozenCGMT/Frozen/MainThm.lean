/-
**`thm:main` of Paper I, first display**: under (A1)–(A3), `lem:apriori` and `lem:var` (taken as
hypotheses), and `β(0) = 0` (the defining property of the fixed point `(Q, χ⁰)`),
`‖E Γ_{L,R}(x_s) - Q_{L,R}‖ + ‖E χ_{L,R}(H_s⁻¹) - χ⁰_{L,R}‖ ≤ C n^{-1/2}` for all `s ∈ [0,1]`
(`frozen_comparison`).

Proof as in `sec:proof-main`: the entries of `Γ_L`, `Γ_R` are quadratic observables (`prop:O1`) and those
of `χ_L`, `χ_R` are `tr(Π H⁻¹)` (`prop:O2`); `bound_O1`, `bound_O2` and `lem:var` bound the derivative of
the vector `β(s)` of mean deviations by `C(‖β(s)‖ + n^{-1/2})`; `frozen_gronwall` concludes.
-/
import FrozenCGMT.Frozen.Main

open Matrix Finset RealInnerProductSpace FrozenCGMT.Gauss MeasureTheory WithLp

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxSynthPendingDepth 3

namespace FrozenCGMT.Bridge

open FrozenCGMT.Est (Emat bd Smat Wmat Somat Rmat χL χR ΓL ΓR D4m Sym3 wv vn OpLe TriB QuadB fro Consts)

variable {ι κ K : Type*} [Fintype ι] [Fintype κ] [Fintype K]
  [DecidableEq ι] [DecidableEq κ] [DecidableEq K]

local notation "Ix" => (ι ⊕ κ) × K
local notation "Sp" => EuclideanSpace ℝ ((ι ⊕ κ) × K)
local notation "nR" => (Fintype.card ι : ℝ)
local notation "pR" => (Fintype.card κ : ℝ)
local notation "𝔾[" m' "]" => Gm (ι := ι) (κ := κ) (K := K) m'

/-! ### Observables -/

lemma clm_symm {B : Matrix Ix Ix ℝ} (hB : Bᵀ = B) (u w : Sp) : ⟪clm B u, w⟫ = ⟪u, clm B w⟫ := by
  rw [inner_eq, inner_eq, ofLp_apply, ofLp_apply, mat_clm, dotProduct_comm, Matrix.dotProduct_mulVec,
    ← mulVec_transpose, hB, dotProduct_comm]

/-- The quadratic observable `Φ(x) = ½ xᵀBx`, `B` symmetric. -/
noncomputable def quadObs (B : Matrix Ix Ix ℝ) (hB : Bᵀ = B) : Frozen.Obs Sp where
  Φ z := (1 / 2 : ℝ) * ⟪z, clm B z⟫
  gΦ z := clm B z
  hΦ z := by
    have h := ((hasFDerivAt_id z).inner ℝ (clm B).hasFDerivAt).const_mul (1 / 2 : ℝ)
    refine HasFDerivAt.congr_fderiv h ?_
    ext h'
    simp only [innerSL_apply_apply, ContinuousLinearMap.smul_apply, fderivInnerCLM_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, id_eq,
      ContinuousLinearMap.coe_id', smul_eq_mul]
    have e : ⟪z, clm B h'⟫ = ⟪h', clm B z⟫ := by rw [← clm_symm hB, real_inner_comm]
    rw [e, real_inner_comm h' (clm B z)]
    ring
  hgΦ := (clm B).contDiff
  p0 := by
    refine PolyGrowth.of_le ((polyGrowth_norm.pow 2).const_mul (‖clm B‖ / 2)) fun z => ?_
    rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 1 / 2)]
    have := (abs_real_inner_le_norm z (clm B z)).trans
      (mul_le_mul_of_nonneg_left ((clm B).le_opNorm z) (norm_nonneg z))
    nlinarith [norm_nonneg z, norm_nonneg (clm B)]
  p1 := (polyGrowth_norm.const_mul ‖clm B‖).of_le fun z => by
    rw [abs_norm]; exact (clm B).le_opNorm z
  p2 := (polyGrowth_const ‖clm B‖).of_le fun z => by
    rw [(clm B).fderiv, abs_norm]

/-- The zero observable. -/
noncomputable def zeroObs : Frozen.Obs Sp where
  Φ _ := 0
  gΦ _ := 0
  hΦ z := by simpa using hasFDerivAt_const (0 : ℝ) z
  hgΦ := contDiff_const
  p0 := polyGrowth_const 0
  p1 := by simpa using polyGrowth_const (E := Sp) 0
  p2 := by simpa using polyGrowth_const (E := Sp) 0

/-! ### The observables of `Γ_{L,R}` and `χ_{L,R}` -/

/-- `E_ab + E_ba`. -/
def Esym (a b : K) : Matrix K K ℝ := Matrix.single a b 1 + Matrix.single b a 1

lemma Esym_T (a b : K) : (Esym a b)ᵀ = Esym a b := by
  simp [Esym, Matrix.transpose_add, Matrix.transpose_single, add_comm]

lemma sum_ite_eq2 {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] (i : α) (f : α → β → ℝ) :
    ∑ x, ∑ y, (if i = x then f x y else 0) = ∑ y, f i y := by
  rw [Finset.sum_comm]; simp [Finset.sum_ite_eq]

lemma quad_bd (A B : Matrix K K ℝ) (x : Ix → ℝ) :
    x ⬝ᵥ (bd (ι := ι) (κ := κ) A B *ᵥ x) =
      (∑ i, ∑ c, ∑ d, A c d * x (Sum.inl i, c) * x (Sum.inl i, d)) +
      ∑ j, ∑ c, ∑ d, B c d * x (Sum.inr j, c) * x (Sum.inr j, d) := by
  simp only [dotProduct, mulVec, Fintype.sum_prod_type, Fintype.sum_sum_type, bd, mul_sum]
  simp only [ite_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
    Finset.sum_const_zero, add_zero, zero_add, sum_ite_eq2, Finset.mul_sum]
  congr 1 <;> exact sum_congr rfl fun i _ => sum_congr rfl fun c _ => sum_congr rfl fun d _ => by ring

lemma trace_bd (A B : Matrix K K ℝ) (G : Matrix Ix Ix ℝ) :
    trace (bd (ι := ι) (κ := κ) A B * G) =
      (∑ i, ∑ c, ∑ d, A c d * G (Sum.inl i, d) (Sum.inl i, c)) +
      ∑ j, ∑ c, ∑ d, B c d * G (Sum.inr j, d) (Sum.inr j, c) := by
  simp only [trace, diag_apply, Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_sum_type, bd]
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
    Finset.sum_const_zero, add_zero, zero_add, sum_ite_eq2]

lemma sum_Esym (a b : K) (f : K → K → ℝ) :
    ∑ c, ∑ d, Esym a b c d * f c d = f a b + f b a := by
  simp [Esym, Matrix.single_apply, add_mul, Finset.sum_add_distrib, ite_and, Finset.sum_ite_eq,
    Finset.sum_ite_eq']

lemma fro_Esym_le (a b : K) : fro (Esym a b) ≤ 2 := by
  have h1 : ∀ x y : K, (Matrix.single x y (1 : ℝ) : Matrix K K ℝ) = Matrix.single x y 1 := fun _ _ => rfl
  have hs : ∀ x y : K, Est.froSq (Matrix.single x y (1 : ℝ)) = 1 := fun x y => by
    simp [Est.froSq, Matrix.single_apply, ite_and, Finset.sum_ite_eq, Finset.sum_ite_eq']
  have : Est.froSq (Esym a b) ≤ 4 := by
    calc Est.froSq (Esym a b) ≤ ∑ c, ∑ d, (2 * Matrix.single a b (1 : ℝ) c d ^ 2 +
          2 * Matrix.single b a (1 : ℝ) c d ^ 2) :=
          sum_le_sum fun c _ => sum_le_sum fun d _ => by
            simp only [Esym, Matrix.add_apply]
            nlinarith [sq_nonneg (Matrix.single a b (1 : ℝ) c d - Matrix.single b a (1 : ℝ) c d)]
      _ = 2 * Est.froSq (Matrix.single a b (1 : ℝ)) + 2 * Est.froSq (Matrix.single b a (1 : ℝ)) := by
          simp only [Est.froSq, Finset.sum_add_distrib, Finset.mul_sum]
      _ = 4 := by rw [hs, hs]; norm_num
  unfold fro
  calc Real.sqrt _ ≤ Real.sqrt 4 := Real.sqrt_le_sqrt this
    _ = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

lemma opLe_smul' {M : Matrix Ix Ix ℝ} {b : ℝ} (h : OpLe M b) (c : ℝ) : OpLe (c • M) (|c| * b) := by
  intro v
  rw [smul_mulVec, Est.vn_smul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (h v) (abs_nonneg c)

lemma opLe_zero' {c : ℝ} (hc : 0 ≤ c) : OpLe (0 : Matrix Ix Ix ℝ) c := by
  intro v
  rw [zero_mulVec]
  have : vn (0 : Ix → ℝ) = 0 := by simp [Est.vn]
  rw [this]; exact mul_nonneg hc (Est.vn_nonneg v)

lemma opLe_bdL (a b : K) : OpLe (bd (ι := ι) (κ := κ) (Esym a b) 0) 2 :=
  (Est.opLe_bd _ _).mono (by
    have : fro (0 : Matrix K K ℝ) = 0 := by simp [fro, Est.froSq]
    rw [this, add_zero]; exact fro_Esym_le a b)

lemma opLe_bdR (a b : K) : OpLe (bd (ι := ι) (κ := κ) 0 (Esym a b)) 2 :=
  (Est.opLe_bd _ _).mono (by
    have : fro (0 : Matrix K K ℝ) = 0 := by simp [fro, Est.froSq]
    rw [this, zero_add]; exact fro_Esym_le a b)

lemma bdL_T (c : ℝ) (a b : K) : (c • bd (ι := ι) (κ := κ) (Esym a b) 0)ᵀ = c • bd (Esym a b) 0 := by
  rw [transpose_smul, Est.bd_transpose, Esym_T, transpose_zero]

lemma bdR_T (c : ℝ) (a b : K) : (c • bd (ι := ι) (κ := κ) 0 (Esym a b))ᵀ = c • bd 0 (Esym a b) := by
  rw [transpose_smul, Est.bd_transpose, Esym_T, transpose_zero]

/-- The observable pairs `(Π, Φ)` for the entries `(a, b)` of `Γ_L`, `Γ_R`, `χ_L`, `χ_R`. -/
noncomputable def obsO (a b : K) : Fin 4 → Frozen.Obs Sp :=
  ![quadObs (nR⁻¹ • bd (Esym a b) 0) (bdL_T _ a b), quadObs (pR⁻¹ • bd 0 (Esym a b)) (bdR_T _ a b),
    zeroObs, zeroObs]

noncomputable def obsP (a b : K) : Fin 4 → (Sp →L[ℝ] Sp) :=
  ![0, 0, clm ((2 * nR)⁻¹ • bd (Esym a b) 0), clm ((2 * pR)⁻¹ • bd 0 (Esym a b))]

lemma quadObs_Φ (B : Matrix Ix Ix ℝ) (hB : Bᵀ = B) (z : Sp) :
    (quadObs B hB).Φ z = (1 / 2 : ℝ) * (ofLp z ⬝ᵥ (B *ᵥ ofLp z)) := by
  show (1 / 2 : ℝ) * ⟪z, clm B z⟫ = _
  rw [inner_eq, ofLp_apply, mat_clm]

lemma obsΦ_L (a b : K) (z : Sp) : (obsO a b 0).Φ z = ΓL (ofLp z) a b := by
  simp only [obsO, Matrix.cons_val_zero, quadObs_Φ, smul_mulVec, dotProduct_smul, smul_eq_mul,
    quad_bd, Matrix.zero_apply, zero_mul, Finset.sum_const_zero, add_zero]
  have : ∀ i, ∑ c, ∑ d, Esym a b c d * ofLp z (Sum.inl i, c) * ofLp z (Sum.inl i, d) =
      2 * (ofLp z (Sum.inl i, a) * ofLp z (Sum.inl i, b)) := fun i => by
    simp_rw [mul_assoc]; rw [sum_Esym a b (fun c d => ofLp z (Sum.inl i, c) * ofLp z (Sum.inl i, d))]
    ring
  simp only [this, ΓL, ← Finset.mul_sum]; ring

lemma obsΦ_R (a b : K) (z : Sp) : (obsO a b 1).Φ z = ΓR (ofLp z) a b := by
  simp only [obsO, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_zero, quadObs_Φ, smul_mulVec, dotProduct_smul,
    smul_eq_mul, quad_bd, Matrix.zero_apply, zero_mul, Finset.sum_const_zero, zero_add]
  have : ∀ j, ∑ c, ∑ d, Esym a b c d * ofLp z (Sum.inr j, c) * ofLp z (Sum.inr j, d) =
      2 * (ofLp z (Sum.inr j, a) * ofLp z (Sum.inr j, b)) := fun j => by
    simp_rw [mul_assoc]; rw [sum_Esym a b (fun c d => ofLp z (Sum.inr j, c) * ofLp z (Sum.inr j, d))]
    ring
  simp only [this, ΓR, ← Finset.mul_sum]; ring

/-! ### The hypotheses for each observable pair -/

variable {N : ℕ} {Λ : Type*} [Fintype Λ]

/-- Model-level hypotheses (`eq:rowbounds`, `eq:detbounds`) and the size of the constants of
`eq:Phiass` needed by the four observable pairs. -/
structure MHyps {m : Frozen.Model Sp N} (C : Coords m Λ) (Q : Consts ι κ) : Prop where
  hμ : Q.μ = m.μ
  hT : ∀ z r, TriB (C.T z r) Q.c₃
  hF : ∀ z r, QuadB (C.F z r) Q.c₄
  hφ₁ : 2 ≤ Q.φ₁ ∧ 2 * Q.α ≤ Q.φ₁
  hφ₂ : 2 ≤ Q.φ₂ ∧ 2 * Q.α ≤ Q.φ₂
  hπ₀ : 1 ≤ Q.π₀ ∧ Q.α ≤ Q.π₀

lemma pR_pos (Q : Consts ι κ) : 0 < pR := by
  have h := Q.hnp; have := Q.hn; have := Q.hα
  by_contra hp; push_neg at hp
  nlinarith [mul_le_mul_of_nonneg_left hp Q.hα.le]

lemma nR_pos (Q : Consts ι κ) : 0 < nR := lt_of_lt_of_le one_pos Q.hn

lemma pinv_eq (Q : Consts ι κ) : pR⁻¹ = Q.α / nR := by
  have := pR_pos Q; have := nR_pos Q; have := Q.hα.ne'
  rw [Q.hnp]; field_simp

lemma opLe_L (Q : Consts ι κ) (c : ℝ) (a b : K) :
    OpLe (c • bd (ι := ι) (κ := κ) (Esym a b) 0) (|c| * 2) := opLe_smul' (opLe_bdL a b) c

lemma opLe_R (Q : Consts ι κ) (c : ℝ) (a b : K) :
    OpLe (c • bd (ι := ι) (κ := κ) 0 (Esym a b)) (|c| * 2) := opLe_smul' (opLe_bdR a b) c

lemma quad_hg {B : Matrix Ix Ix ℝ} (hB : Bᵀ = B) {c φ : ℝ} (hc : OpLe B c) (hcφ : c ≤ φ / nR)
    (hn : 0 < nR) (hφ : 0 ≤ φ) (z : Sp) :
    vn (ofLp ((quadObs B hB).gΦ z)) ≤ φ * (Real.sqrt nR + vn (ofLp z)) / nR := by
  show vn (ofLp (clm B z)) ≤ _
  rw [ofLp_apply, mat_clm]
  refine (hc _).trans ?_
  have h1 := Est.vn_nonneg (ofLp z)
  have h2 := Real.sqrt_nonneg nR
  calc c * vn (ofLp z) ≤ φ / nR * vn (ofLp z) := mul_le_mul_of_nonneg_right hcφ h1
    _ ≤ φ / nR * (Real.sqrt nR + vn (ofLp z)) :=
        mul_le_mul_of_nonneg_left (by linarith) (div_nonneg hφ hn.le)
    _ = _ := by ring

lemma quad_hM {B : Matrix Ix Ix ℝ} (hB : Bᵀ = B) {c : ℝ} (hc : OpLe B c) (z : Sp) :
    OpLe (mat (fderiv ℝ (quadObs B hB).gΦ z)) c := by
  show OpLe (mat (fderiv ℝ (clm B) z)) c
  rw [(clm B).fderiv, mat_clm]; exact hc

lemma zero_hP {c : ℝ} (hc : 0 ≤ c) : OpLe (mat (0 : Sp →L[ℝ] Sp)) c := by
  rw [mat_zero]; exact opLe_zero' hc

lemma zero_hg (Q : Consts ι κ) (z : Sp) :
    vn (ofLp ((zeroObs (ι := ι) (κ := κ) (K := K)).gΦ z)) ≤
      Q.φ₁ * (Real.sqrt nR + vn (ofLp z)) / nR := by
  show vn (ofLp (0 : Sp)) ≤ _
  have : vn (ofLp (0 : Sp)) = 0 := by simp [Est.vn]
  rw [this]
  exact div_nonneg (mul_nonneg Q.hφ₁ (add_nonneg (Real.sqrt_nonneg _) (Est.vn_nonneg _)))
    (nR_pos Q).le

lemma zero_hM {c : ℝ} (hc : 0 ≤ c) (z : Sp) :
    OpLe (mat (fderiv ℝ (zeroObs (ι := ι) (κ := κ) (K := K)).gΦ z)) c := by
  show OpLe (mat (fderiv ℝ (fun _ : Sp => (0 : Sp)) z)) c
  rw [fderiv_const_apply, mat_zero]; exact opLe_zero' hc

/-- The four observable pairs satisfy `Hyps`. -/
theorem hyps_obs {m : Frozen.Model Sp N} {C : Coords m Λ} {Q : Consts ι κ} (H : MHyps C Q)
    (a b : K) (j : Fin 4) : Hyps C Q (obsP a b j) (obsO a b j) := by
  have hn := nR_pos Q
  have hp := pR_pos Q
  have hα := Q.hα
  have hπ := Q.hπ₀
  have e1 : |nR⁻¹| * 2 = 2 / nR := by rw [abs_of_pos (inv_pos.2 hn)]; ring
  have e2 : |pR⁻¹| * 2 = 2 * Q.α / nR := by rw [abs_of_pos (inv_pos.2 hp), pinv_eq Q]; ring
  have e3 : |(2 * nR)⁻¹| * 2 = 1 / nR := by
    rw [abs_of_pos (by positivity)]; field_simp
  have e4 : |(2 * pR)⁻¹| * 2 = Q.α / nR := by
    rw [abs_of_pos (by positivity), mul_inv, pinv_eq Q]; field_simp
  have dle : ∀ {u v : ℝ}, u ≤ v → u / nR ≤ v / nR := fun h => div_le_div_of_nonneg_right h hn.le
  have hz : 0 ≤ Q.π₀ / nR := div_nonneg Q.hπ₀ hn.le
  have hz2 : 0 ≤ Q.φ₂ / nR := div_nonneg Q.hφ₂ hn.le
  fin_cases j
  · exact ⟨H.hμ, H.hT, H.hF, by simp [obsP], by simpa [obsP] using zero_hP hz,
      quad_hg (bdL_T _ a b) ((opLe_L Q _ a b).mono e1.le) (dle H.hφ₁.1) hn Q.hφ₁,
      fun z => Est.MBound.of_opLe ((quad_hM (bdL_T _ a b) (opLe_L Q _ a b) z).mono (by rw [e1]; exact dle H.hφ₂.1))⟩
  · exact ⟨H.hμ, H.hT, H.hF, by simp [obsP], by simpa [obsP] using zero_hP hz,
      quad_hg (bdR_T _ a b) ((opLe_R Q _ a b).mono e2.le) (dle H.hφ₁.2) hn Q.hφ₁,
      fun z => Est.MBound.of_opLe ((quad_hM (bdR_T _ a b) (opLe_R Q _ a b) z).mono (by rw [e2]; exact dle H.hφ₂.2))⟩
  · refine ⟨H.hμ, H.hT, H.hF, clm_symm (bdL_T _ a b), ?_, zero_hg Q, fun z => Est.MBound.of_opLe (zero_hM hz2 z)⟩
    show OpLe (mat (clm _)) _
    rw [mat_clm]; exact (opLe_L Q _ a b).mono (by rw [e3]; exact dle H.hπ₀.1)
  · refine ⟨H.hμ, H.hT, H.hF, clm_symm (bdR_T _ a b), ?_, zero_hg Q, fun z => Est.MBound.of_opLe (zero_hM hz2 z)⟩
    show OpLe (mat (clm _)) _
    rw [mat_clm]; exact (opLe_R Q _ a b).mono (by rw [e4]; exact dle H.hπ₀.2)

/-! ### The response observables -/

lemma Ψ_χL {m : Frozen.Model Sp N} (a b : K) (θ : Frozen.Par N) :
    m.Ψ (obsP a b 2) θ = χL (𝔾[m] θ) a b := by
  unfold Frozen.Core.Ψ
  rw [trL_eq, mat_comp]
  show trace (mat (clm ((2 * nR)⁻¹ • bd (Esym a b) 0)) * 𝔾[m] θ) = _
  rw [mat_clm, Matrix.smul_mul, trace_smul, trace_bd]
  have hG := G_symm m θ
  have : ∀ i, ∑ c, ∑ d, Esym a b c d * 𝔾[m] θ (Sum.inl i, d) (Sum.inl i, c) =
      2 * 𝔾[m] θ (Sum.inl i, a) (Sum.inl i, b) := fun i => by
    rw [sum_Esym a b (fun c d => 𝔾[m] θ (Sum.inl i, d) (Sum.inl i, c))]
    have := congrFun (congrFun hG (Sum.inl i, a)) (Sum.inl i, b)
    rw [transpose_apply] at this
    rw [this]; ring
  simp only [this, Matrix.zero_apply, zero_mul, Finset.sum_const_zero, add_zero, smul_eq_mul, χL,
    ← Finset.mul_sum]
  rw [mul_inv]; ring

lemma Ψ_χR {m : Frozen.Model Sp N} (a b : K) (θ : Frozen.Par N) :
    m.Ψ (obsP a b 3) θ = χR (𝔾[m] θ) a b := by
  unfold Frozen.Core.Ψ
  rw [trL_eq, mat_comp]
  show trace (mat (clm ((2 * pR)⁻¹ • bd 0 (Esym a b))) * 𝔾[m] θ) = _
  rw [mat_clm, Matrix.smul_mul, trace_smul, trace_bd]
  have hG := G_symm m θ
  have : ∀ j, ∑ c, ∑ d, Esym a b c d * 𝔾[m] θ (Sum.inr j, d) (Sum.inr j, c) =
      2 * 𝔾[m] θ (Sum.inr j, a) (Sum.inr j, b) := fun j => by
    rw [sum_Esym a b (fun c d => 𝔾[m] θ (Sum.inr j, d) (Sum.inr j, c))]
    have := congrFun (congrFun hG (Sum.inr j, a)) (Sum.inr j, b)
    rw [transpose_apply] at this
    rw [this]; ring
  simp only [this, Matrix.zero_apply, zero_mul, Finset.sum_const_zero, zero_add, smul_eq_mul, χR,
    ← Finset.mul_sum]
  rw [mul_inv]; ring

lemma Ψ_zero {m : Frozen.Model Sp N} (θ : Frozen.Par N) : m.Ψ (0 : Sp →L[ℝ] Sp) θ = 0 := by
  unfold Frozen.Core.Ψ; simp

/-! ### Grönwall closure -/

local notation "γ" => gaussPi (N + 1)
local notation "θs" => Frozen.Core.thS

/-- The targets `Q_L, Q_R, χ⁰_L, χ⁰_R`. -/
noncomputable def tgt {m : Frozen.Model Sp N} (C : Coords m Λ) (i : Fin 4 × K × K) : ℝ :=
  ![C.QL i.2.1 i.2.2, C.QR i.2.1 i.2.2, C.χ0L i.2.1 i.2.2, C.χ0R i.2.1 i.2.2] i.1

/-- `β(s)`: the deviations of the means `E Γ_{L,R}(x_s)`, `E χ_{L,R}(H_s⁻¹)` from their targets. -/
noncomputable def βv {m : Frozen.Model Sp N} (C : Coords m Λ) (s : ℝ) : Fin 4 × K × K → ℝ := fun i =>
  (∫ g, (obsO i.2.1 i.2.2 i.1).Φ (m.X (θs s g)) ∂γ) +
    (∫ g, m.Ψ (obsP i.2.1 i.2.2 i.1) (θs s g) ∂γ) - tgt C i

lemma βv_0 {m : Frozen.Model Sp N} (C : Coords m Λ) (s : ℝ) (a b : K) :
    βv C s (0, a, b) = (∫ g, ΓL (ofLp (m.X (θs s g))) a b ∂γ) - C.QL a b := by
  simp only [βv, tgt, obsΦ_L]
  simp [obsP, Ψ_zero]

lemma βv_1 {m : Frozen.Model Sp N} (C : Coords m Λ) (s : ℝ) (a b : K) :
    βv C s (1, a, b) = (∫ g, ΓR (ofLp (m.X (θs s g))) a b ∂γ) - C.QR a b := by
  simp only [βv, tgt, obsΦ_R]
  simp [obsP, Ψ_zero]

lemma βv_2 {m : Frozen.Model Sp N} (C : Coords m Λ) (s : ℝ) (a b : K) :
    βv C s (2, a, b) = (∫ g, χL (𝔾[m] (θs s g)) a b ∂γ) - C.χ0L a b := by
  simp only [βv, tgt, Ψ_χL]
  simp [obsO, zeroObs]

lemma βv_3 {m : Frozen.Model Sp N} (C : Coords m Λ) (s : ℝ) (a b : K) :
    βv C s (3, a, b) = (∫ g, χR (𝔾[m] (θs s g)) a b ∂γ) - C.χ0R a b := by
  simp only [βv, tgt, Ψ_χR]
  simp [obsO, zeroObs]

lemma contOn_Φ (m : Frozen.Model Sp N) (o : Frozen.Obs Sp) :
    ContinuousOn (fun s => ∫ g, o.Φ (m.X (θs s g)) ∂γ) (Set.Icc 0 1) := by
  have hΦc : Continuous o.Φ := continuous_iff_continuousAt.2 fun z => (o.hΦ z).continuousAt
  obtain ⟨C, k, hC⟩ := o.p0
  exact m.continuousOn_E (F := fun _ _ x => o.Φ x) (k := k) (hΦc.comp continuous_snd.snd)
    (fun _ _ g x => (hC x).trans (by
      have : 1 ≤ (1 + ‖g‖) ^ k := one_le_pow₀ (by linarith [norm_nonneg g])
      have hC0 : 0 ≤ C := by have := (abs_nonneg _).trans (hC 0); simpa using this
      calc C * (1 + ‖x‖) ^ k = C * 1 * (1 + ‖x‖) ^ k := by ring
        _ ≤ C * (1 + ‖g‖) ^ k * (1 + ‖x‖) ^ k := by gcongr))

lemma cont_Ψ (m : Frozen.Model Sp N) (P : Sp →L[ℝ] Sp) :
    Continuous (fun s => ∫ g, m.Ψ P (θs s g) ∂γ) := by
  have hg : ∀ s, Continuous (fun g : Fin (N + 1) → ℝ => m.Ψ P (θs s g)) := fun s =>
    (m.continuous_Ψ P).comp (Frozen.Core.continuous_th _ _)
  have hs : ∀ g : Fin (N + 1) → ℝ, Continuous (fun s => m.Ψ P (θs s g)) := fun g =>
    (m.continuous_Ψ P).comp (Frozen.Core.continuous_thS_g g)
  exact continuous_of_dominated (bound := fun _ => Frozen.Core.Tn (E := Sp) * (‖P‖ * m.μ⁻¹))
    (fun s => (hg s).aestronglyMeasurable)
    (fun s => Filter.Eventually.of_forall fun g => by
      rw [Real.norm_eq_abs]; exact m.abs_Ψ_le P _)
    ((polyGrowth_const _).integrable continuous_const.aestronglyMeasurable)
    (Filter.Eventually.of_forall hs)

/-- The Grönwall constant. -/
noncomputable def Kc (Q : Consts ι κ) (K : Type*) [Fintype K] [DecidableEq K] (M₃ M₄ Cv : ℝ) : ℝ :=
  (Est.Frozen.A1 (K := K) (Q := Q) + Est.Frozen.A2 (K := K) (Q := Q)) * M₃ +
    Real.sqrt M₄ * (Est.Frozen.B1 (Q := Q) + Est.Frozen.B2 (K := K) (Q := Q) +
      Est.Frozen.C1' (K := K) (Q := Q) + Est.Frozen.C2 (K := K) (Q := Q)) * Cv + 1

/-- **`thm:main`, first display, in the frozen model.** Assume the model bounds `MHyps`
(`eq:rowbounds`, `eq:detbounds`), polynomial growth of `∇⁴f`, `lem:apriori` in the form
`E Z_s³ ≤ M₃`, `E Z_s⁴ ≤ M₄` with `Z = 1 + ‖x‖/√n`, `lem:var` in the form
`(E‖δχ_s‖²)^{1/2}, (E‖Δ_s‖²)^{1/2} ≤ C_v (‖β(s)‖ + n^{-1/2})`, and `β(0) = 0`. Then
`‖β(s)‖ ≤ n^{-1/2}(e^{K s} - 1)` on `[0,1]`, with `K = Kc` depending only on the constants. -/
theorem frozen_comparison [Nonempty K] {m : Frozen.Model Sp N} {C : Coords m Λ} {Q : Consts ι κ}
    (H : MHyps C Q) (g4 : PolyGrowth (fun z : Sp => ‖m.D4 z‖))
    {M₃ M₄ Cv : ℝ} (hM₃ : 0 ≤ M₃) (hCv : 0 ≤ Cv)
    (hap3 : ∀ s ∈ Set.Ioo (0:ℝ) 1, ∫ g, (1 + ‖m.X (θs s g)‖ / Q.s) ^ 3 ∂γ ≤ M₃)
    (hap4 : ∀ s ∈ Set.Ioo (0:ℝ) 1, ∫ g, (1 + ‖m.X (θs s g)‖ / Q.s) ^ 4 ∂γ ≤ M₄)
    (hvχ : ∀ s ∈ Set.Ioo (0:ℝ) 1,
      Real.sqrt (∫ g, eχ C (𝔾[m] (θs s g)) ^ 2 ∂γ) ≤ Cv * (‖βv C s‖ + Q.s⁻¹))
    (hvΔ : ∀ s ∈ Set.Ioo (0:ℝ) 1,
      Real.sqrt (∫ g, eΔ C (ofLp (m.X (θs s g))) ^ 2 ∂γ) ≤ Cv * (‖βv C s‖ + Q.s⁻¹))
    (h0 : βv C 0 = 0) :
    ∀ s ∈ Set.Icc (0:ℝ) 1, ‖βv C s‖ ≤ Q.s⁻¹ * (Real.exp (Kc Q K M₃ M₄ Cv * s) - 1) := by
  obtain ⟨a1, b1, c1, a2, b2, c2⟩ := Est.Frozen.consts_nonneg (K := K) (Q := Q)
  have hK : 0 < Kc Q K M₃ M₄ Cv := by
    unfold Kc; have := Real.sqrt_nonneg M₄; positivity
  have hε : 0 ≤ Q.s⁻¹ := inv_nonneg.2 (Real.sqrt_nonneg _)
  refine frozen_gronwall (m' := fun s i =>
      (∫ g, m.RHS (obsO i.2.1 i.2.2 i.1) (θs s g) ∂γ) +
        ∫ g, m.RHS2 (obsP i.2.1 i.2.2 i.1) s (θs s g) ∂γ) hK ?_ ?_ h0 ?_
  · refine continuousOn_pi.2 fun i => ?_
    exact ((contOn_Φ m _).add (cont_Ψ m _).continuousOn).sub continuousOn_const
  · intro s hs
    refine hasDerivAt_pi.2 fun i => ?_
    exact ((m.prop_O1 _ hs.1 hs.2).add (m.prop_O2 _ g4 hs.1 hs.2)).sub_const _
  · intro s hs
    have hb := norm_nonneg (βv C s)
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
    obtain ⟨j, a, b⟩ := i
    have Hj := hyps_obs H a b j
    have h3 : ∫ g, (rec Hj (θs s g)).Z ^ 3 ∂γ ≤ M₃ := by simp only [rec_Z]; exact hap3 s hs
    have h4 : ∫ g, (rec Hj (θs s g)).Z ^ 4 ∂γ ≤ M₄ := by simp only [rec_Z]; exact hap4 s hs
    have e1 := bound_O1 Hj s h3 h4
    have e2 := bound_O2 Hj hs.1 hs.2 h3 h4
    have hX : Real.sqrt (∫ g, (rec Hj (θs s g)).δχ ^ 2 ∂γ) ≤ Cv * (‖βv C s‖ + Q.s⁻¹) := hvχ s hs
    have hY : Real.sqrt (∫ g, (rec Hj (θs s g)).δΔ ^ 2 ∂γ) ≤ Cv * (‖βv C s‖ + Q.s⁻¹) := hvΔ s hs
    set X := Real.sqrt (∫ g, (rec Hj (θs s g)).δχ ^ 2 ∂γ)
    set Y := Real.sqrt (∫ g, (rec Hj (θs s g)).δΔ ^ 2 ∂γ)
    set u := ‖βv C s‖ + Q.s⁻¹
    have hu : 0 ≤ u := by positivity
    have s4 := Real.sqrt_nonneg M₄
    rw [Real.norm_eq_abs]
    refine (abs_add_le _ _).trans ?_
    rw [div_eq_mul_inv] at e1 e2
    have k1 : Q.s⁻¹ ≤ u := by simp only [u]; linarith
    have q1 := mul_le_mul_of_nonneg_left hX (mul_nonneg s4 b1)
    have q2 := mul_le_mul_of_nonneg_left hY (mul_nonneg s4 c1)
    have q3 := mul_le_mul_of_nonneg_left hX (mul_nonneg s4 b2)
    have q4 := mul_le_mul_of_nonneg_left hY (mul_nonneg s4 c2)
    have q5 := mul_le_mul_of_nonneg_left k1 (mul_nonneg (add_nonneg a1 a2) hM₃)
    unfold Kc
    nlinarith

/-- **`thm:main`, first display, from a nonzero start**: without `β(0) = 0`,
`‖β(s)‖ + n^{-1/2} ≤ (‖β(0)‖ + n^{-1/2}) e^{Ks}`. -/
theorem frozen_comparison_start [Nonempty K] {m : Frozen.Model Sp N} {C : Coords m Λ} {Q : Consts ι κ}
    (H : MHyps C Q) (g4 : PolyGrowth (fun z : Sp => ‖m.D4 z‖))
    {M₃ M₄ Cv : ℝ} (hM₃ : 0 ≤ M₃) (hCv : 0 ≤ Cv)
    (hap3 : ∀ s ∈ Set.Ioo (0:ℝ) 1, ∫ g, (1 + ‖m.X (θs s g)‖ / Q.s) ^ 3 ∂γ ≤ M₃)
    (hap4 : ∀ s ∈ Set.Ioo (0:ℝ) 1, ∫ g, (1 + ‖m.X (θs s g)‖ / Q.s) ^ 4 ∂γ ≤ M₄)
    (hvχ : ∀ s ∈ Set.Ioo (0:ℝ) 1,
      Real.sqrt (∫ g, eχ C (𝔾[m] (θs s g)) ^ 2 ∂γ) ≤ Cv * (‖βv C s‖ + Q.s⁻¹))
    (hvΔ : ∀ s ∈ Set.Ioo (0:ℝ) 1,
      Real.sqrt (∫ g, eΔ C (ofLp (m.X (θs s g))) ^ 2 ∂γ) ≤ Cv * (‖βv C s‖ + Q.s⁻¹))
    :
    ∀ s ∈ Set.Icc (0:ℝ) 1, ‖βv C s‖ + Q.s⁻¹ ≤ (‖βv C 0‖ + Q.s⁻¹) * Real.exp (Kc Q K M₃ M₄ Cv * s) := by
  obtain ⟨a1, b1, c1, a2, b2, c2⟩ := Est.Frozen.consts_nonneg (K := K) (Q := Q)
  have hK : 0 < Kc Q K M₃ M₄ Cv := by
    unfold Kc; have := Real.sqrt_nonneg M₄; positivity
  have hε : 0 ≤ Q.s⁻¹ := inv_nonneg.2 (Real.sqrt_nonneg _)
  refine frozen_gronwall_start (m' := fun s i =>
      (∫ g, m.RHS (obsO i.2.1 i.2.2 i.1) (θs s g) ∂γ) +
        ∫ g, m.RHS2 (obsP i.2.1 i.2.2 i.1) s (θs s g) ∂γ) hK ?_ ?_ ?_
  · refine continuousOn_pi.2 fun i => ?_
    exact ((contOn_Φ m _).add (cont_Ψ m _).continuousOn).sub continuousOn_const
  · intro s hs
    refine hasDerivAt_pi.2 fun i => ?_
    exact ((m.prop_O1 _ hs.1 hs.2).add (m.prop_O2 _ g4 hs.1 hs.2)).sub_const _
  · intro s hs
    have hb := norm_nonneg (βv C s)
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
    obtain ⟨j, a, b⟩ := i
    have Hj := hyps_obs H a b j
    have h3 : ∫ g, (rec Hj (θs s g)).Z ^ 3 ∂γ ≤ M₃ := by simp only [rec_Z]; exact hap3 s hs
    have h4 : ∫ g, (rec Hj (θs s g)).Z ^ 4 ∂γ ≤ M₄ := by simp only [rec_Z]; exact hap4 s hs
    have e1 := bound_O1 Hj s h3 h4
    have e2 := bound_O2 Hj hs.1 hs.2 h3 h4
    have hX : Real.sqrt (∫ g, (rec Hj (θs s g)).δχ ^ 2 ∂γ) ≤ Cv * (‖βv C s‖ + Q.s⁻¹) := hvχ s hs
    have hY : Real.sqrt (∫ g, (rec Hj (θs s g)).δΔ ^ 2 ∂γ) ≤ Cv * (‖βv C s‖ + Q.s⁻¹) := hvΔ s hs
    set X := Real.sqrt (∫ g, (rec Hj (θs s g)).δχ ^ 2 ∂γ)
    set Y := Real.sqrt (∫ g, (rec Hj (θs s g)).δΔ ^ 2 ∂γ)
    set u := ‖βv C s‖ + Q.s⁻¹
    have hu : 0 ≤ u := by positivity
    have s4 := Real.sqrt_nonneg M₄
    rw [Real.norm_eq_abs]
    refine (abs_add_le _ _).trans ?_
    rw [div_eq_mul_inv] at e1 e2
    have k1 : Q.s⁻¹ ≤ u := by simp only [u]; linarith
    have q1 := mul_le_mul_of_nonneg_left hX (mul_nonneg s4 b1)
    have q2 := mul_le_mul_of_nonneg_left hY (mul_nonneg s4 c1)
    have q3 := mul_le_mul_of_nonneg_left hX (mul_nonneg s4 b2)
    have q4 := mul_le_mul_of_nonneg_left hY (mul_nonneg s4 c2)
    have q5 := mul_le_mul_of_nonneg_left k1 (mul_nonneg (add_nonneg a1 a2) hM₃)
    unfold Kc
    nlinarith

/-- **Entrywise form**: each of `|E Γ_L - Q_L|_ab`, `|E Γ_R - Q_R|_ab`, `|E χ_L - χ⁰_L|_ab`,
`|E χ_R - χ⁰_R|_ab` is at most `n^{-1/2}(e^{K s} - 1)`. -/
theorem frozen_comparison_entries [Nonempty K] {m : Frozen.Model Sp N} {C : Coords m Λ}
    {Q : Consts ι κ} (H : MHyps C Q) (g4 : PolyGrowth (fun z : Sp => ‖m.D4 z‖))
    {M₃ M₄ Cv : ℝ} (hM₃ : 0 ≤ M₃) (hCv : 0 ≤ Cv)
    (hap3 : ∀ s ∈ Set.Ioo (0:ℝ) 1, ∫ g, (1 + ‖m.X (θs s g)‖ / Q.s) ^ 3 ∂γ ≤ M₃)
    (hap4 : ∀ s ∈ Set.Ioo (0:ℝ) 1, ∫ g, (1 + ‖m.X (θs s g)‖ / Q.s) ^ 4 ∂γ ≤ M₄)
    (hvχ : ∀ s ∈ Set.Ioo (0:ℝ) 1,
      Real.sqrt (∫ g, eχ C (𝔾[m] (θs s g)) ^ 2 ∂γ) ≤ Cv * (‖βv C s‖ + Q.s⁻¹))
    (hvΔ : ∀ s ∈ Set.Ioo (0:ℝ) 1,
      Real.sqrt (∫ g, eΔ C (ofLp (m.X (θs s g))) ^ 2 ∂γ) ≤ Cv * (‖βv C s‖ + Q.s⁻¹))
    (h0 : βv C 0 = 0) (s : ℝ) (hs : s ∈ Set.Icc (0:ℝ) 1) (a b : K) :
    let ε := Q.s⁻¹ * (Real.exp (Kc Q K M₃ M₄ Cv * s) - 1)
    |(∫ g, ΓL (ofLp (m.X (θs s g))) a b ∂γ) - C.QL a b| ≤ ε ∧
    |(∫ g, ΓR (ofLp (m.X (θs s g))) a b ∂γ) - C.QR a b| ≤ ε ∧
    |(∫ g, χL (𝔾[m] (θs s g)) a b ∂γ) - C.χ0L a b| ≤ ε ∧
    |(∫ g, χR (𝔾[m] (θs s g)) a b ∂γ) - C.χ0R a b| ≤ ε := by
  have hB := frozen_comparison H g4 hM₃ hCv hap3 hap4 hvχ hvΔ h0 s hs
  have e : ∀ i, |βv C s i| ≤ Q.s⁻¹ * (Real.exp (Kc Q K M₃ M₄ Cv * s) - 1) := fun i => by
    rw [← Real.norm_eq_abs]; exact (norm_le_pi_norm (βv C s) i).trans hB
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← βv_0]; exact e _
  · rw [← βv_1]; exact e _
  · rw [← βv_2]; exact e _
  · rw [← βv_3]; exact e _

end FrozenCGMT.Bridge
