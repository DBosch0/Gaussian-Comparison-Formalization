/-
**`thm:reg`: BEN with a strongly convex separable regulariser `r`** (`ass:reg`, `prop:reg-bd`).

The `R`-row objective is `∫₀ᵀ [r(w) − r(−ρ)] + ρ·a + w(T)²/2`. In the rescaled time and the coordinates of
`BEN/RowR`, `w(Ts) = ⟪Ψ(s), y⟫` with `Ψ(s) = √T Σ_l (Σ_m Γ_{ml} P_m(s)) e_{W,l}`, `−ρ(Ts) = ⟪Φn(s), y⟫` with
`Φn = −Φ_ρ`, and the remaining quadratic part is `½⟪𝕄₀ y, y⟫`, `𝕄₀ = Mbig 0 T`. So
`f^R = f2 r T Ψ Φn + ½⟪𝕄₀ ·, ·⟫`; `hposReg` proves `⟪J_R D g w, w⟫ ≥ m_r ‖w‖²` (`m_r = 1/A_r ≤ r''`).
-/
import FrozenCGMT.BEN.Pair
import FrozenCGMT.BEN.Instance

open MeasureTheory intervalIntegral RealInnerProductSpace Polynomial Matrix FrozenCGMT.Bridge

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000

namespace FrozenCGMT.BENRow

open FrozenCGMT.Legendre

variable {Kg : ℕ}

local notation "Ib" => Fin Kg ⊕ Fin Kg
local notation "EB" => EuclideanSpace ℝ (Fin Kg ⊕ Fin Kg)

/-- The path of `w`: `⟪Ψ(s), y⟫ = √T ŵ_{ΓW}(s)`. -/
noncomputable def Psi (T : ℝ) (s : ℝ) : EB :=
  √T • ∑ l : Fin Kg, (∑ m : Fin Kg, Gam T m l * (Pm m).eval s) • EuclideanSpace.single (Sum.inl l) (1:ℝ)

/-- The path of `−ρ`. -/
noncomputable def Phin (T : ℝ) (s : ℝ) : EB := -Phi T (Sum.inr : Fin Kg → Ib) s

lemma contDiff_Psi (T : ℝ) {n : WithTop ℕ∞} : ContDiff ℝ n (Psi (Kg := Kg) T) := by
  unfold Psi
  refine (ContDiff.sum fun (l : Fin Kg) _ => ?_).const_smul _
  exact (ContDiff.sum fun (m : Fin Kg) _ => contDiff_const.mul (cd_eval (Pm m))).smul contDiff_const

lemma contDiff_Phin (T : ℝ) {n : WithTop ℕ∞} : ContDiff ℝ n (Phin (Kg := Kg) T) := (contDiff_Phi T _).neg

/-- `W(y)`. -/
def Wc (w : EB) : Fin Kg → ℝ := fun l => w (Sum.inl l)

lemma inner_Psi (T s : ℝ) (w : EB) : ⟪Psi T s, w⟫ = √T * (what (Gam T *ᵥ Wc w)).eval s := by
  simp only [Psi, inner_smul_left, sum_inner, EuclideanSpace.inner_single_left, eval_what, Wc, mulVec,
    dotProduct, conj_trivial, map_one, one_mul, RCLike.conj_to_real]
  congr 1
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun l _ => by ring

lemma Wc_Jd (w : EB) : Wc (Jd sR w) = Wc w := by funext l; simp [Wc, sR, sL]

lemma inner_Psi_Jd (T s : ℝ) (w : EB) : ⟪Psi T s, Jd sR w⟫ = ⟪Psi T s, w⟫ := by
  rw [inner_Psi, inner_Psi, Wc_Jd]

lemma inner_Phin_Jd (T s : ℝ) (w : EB) : ⟪Phin T s, Jd sR w⟫ = -⟪Phin T s, w⟫ := by
  rw [Phin, inner_neg_left, inner_neg_left, inner_Phi_Jd T sR _ (-1) (fun l => by simp [sR, sL])]; ring

/-! ### The row functions -/

/-- The regularised `R`-row gradient. -/
noncomputable def gReg (r : ℝ → ℝ) (T : ℝ) (y : EB) : EB :=
  P2 r T (Psi T) (Phin T) 0 (Psi T) (Phin T) y + Mop (Mbig 0 T) y

/-- The regularised `R`-row objective. -/
noncomputable def fReg (r : ℝ → ℝ) (T : ℝ) (y : EB) : ℝ :=
  f2 r T (Psi T) (Phin T) y + 1 / 2 * ⟪Mop (Mbig 0 T) y, y⟫

/-- The third-derivative constant of the regularised `R`-rows. -/
noncomputable def c3R (T B₃ : ℝ) : ℝ :=
  T * (B₃ * (∫ t in (0:ℝ)..1, ‖up (Psi (Kg := Kg) T) (up (Psi (Kg := Kg) T) (Psi (Kg := Kg) T)) t‖) +
    B₃ * ∫ t in (0:ℝ)..1, ‖up (Phin (Kg := Kg) T) (up (Phin (Kg := Kg) T) (Phin (Kg := Kg) T)) t‖)

/-- The fourth-derivative constant of the regularised `R`-rows. -/
noncomputable def c4R (T B₄ : ℝ) : ℝ :=
  T * (B₄ * (∫ t in (0:ℝ)..1, ‖up (Psi (Kg := Kg) T) (up (Psi (Kg := Kg) T) (up (Psi (Kg := Kg) T) (Psi (Kg := Kg) T))) t‖) +
    B₄ * ∫ t in (0:ℝ)..1, ‖up (Phin (Kg := Kg) T) (up (Phin (Kg := Kg) T) (up (Phin (Kg := Kg) T) (Phin (Kg := Kg) T))) t‖)

variable {r : ℝ → ℝ} {Ar Mr B₃ B₄ : ℝ} (Hr : PsiHyp r Ar Mr B₃ B₄) (T : ℝ)

local notation "Ψ" => Psi (Kg := Kg) T
local notation "Φn" => Phin (Kg := Kg) T

lemma cPsi : Continuous Ψ := (contDiff_Psi T (n := 0)).continuous
lemma cPhin : Continuous Φn := (contDiff_Phin T (n := 0)).continuous

namespace PsiHyp

include Hr

lemma fderiv_gReg : fderiv ℝ (gReg r T : EB → EB) = fun y =>
    P2 r T Ψ Φn 1 (up Ψ Ψ) (up Φn Φn) y + Mop (Mbig 0 T) := by
  funext y
  exact ((Hr.hasFDerivAt_P2 T 0 (by norm_num) Hr.b2 (cPsi T) (cPhin T) (cPsi T) (cPhin T) y).add
    (Mop (Mbig 0 T)).hasFDerivAt).fderiv

lemma fderiv2_gReg : fderiv ℝ (fderiv ℝ (gReg r T : EB → EB)) =
    P2 r T Ψ Φn 2 (up Ψ (up Ψ Ψ)) (up Φn (up Φn Φn)) := by
  rw [Hr.fderiv_gReg T]
  funext y
  have hu1 := continuous_up (cPsi (Kg := Kg) T) (cPsi (Kg := Kg) T)
  have hu2 := continuous_up (cPhin (Kg := Kg) T) (cPhin (Kg := Kg) T)
  exact ((Hr.hasFDerivAt_P2 T 1 (by norm_num) Hr.b3 (cPsi T) (cPhin T) hu1 hu2 y).add_const _).fderiv

lemma fderiv3_gReg : fderiv ℝ (fderiv ℝ (fderiv ℝ (gReg r T : EB → EB))) =
    P2 r T Ψ Φn 3 (up Ψ (up Ψ (up Ψ Ψ))) (up Φn (up Φn (up Φn Φn))) := by
  rw [Hr.fderiv2_gReg T]
  exact Hr.fderiv_P2 T 2 (by norm_num) Hr.b4 (cPsi T) (cPhin T)
    (continuous_up (cPsi T) (continuous_up (cPsi T) (cPsi T)))
    (continuous_up (cPhin T) (continuous_up (cPhin T) (cPhin T)))

lemma integral_neg_sq (f g : ℝ → ℝ) :
    ∫ t in (0:ℝ)..1, f t * (g t * -g t) = -∫ t in (0:ℝ)..1, f t * (g t * g t) := by
  rw [← intervalIntegral.integral_neg]; exact integral_congr fun t _ => by ring

/-- **(A3) for the regularised `R`-rows**: `⟪J_R Dg w, w⟫ ≥ m_r‖w‖²`, `m_r = 1/A_r`. -/
theorem hposReg (hT : 0 < T) (y w : EB) :
    1 / Ar * ‖w‖ ^ 2 ≤ ⟪Jd sR (fderiv ℝ (gReg r T) y w), w⟫ := by
  have hA0 : 0 < 1 / Ar := one_div_pos.2 Hr.hA
  rw [Hr.fderiv_gReg T, ContinuousLinearMap.add_apply, inner_Jd, inner_add_left,
    Hr.inner_P2 T (cPsi T) (cPhin T)]
  simp_rw [inner_Psi_Jd, inner_Phin_Jd]
  rw [Hr.integral_neg_sq]
  -- the quadratic part
  set W : Fin Kg → ℝ := Wc w
  set ρ : Fin Kg → ℝ := fun l => w (Sum.inr l)
  set a := Gam T *ᵥ W
  have hv : (fun i => w i) = Sum.elim W ρ := by funext i; rcases i with i | i <;> rfl
  have hJ : (fun i => Jd sR w i) = Sum.elim W (-ρ) := by
    funext i; rcases i with i | i <;> simp [sR, sL, W, ρ, Wc]
  have hM : ⟪Mop (Mbig 0 T) w, Jd sR w⟫ = a ⬝ᵥ (Hq 0 T *ᵥ a) := by
    rw [inner_dot]
    have : (fun i => Mop (Mbig 0 T) w i) = Mbig 0 T *ᵥ Sum.elim W ρ := by rw [← hv]; rfl
    rw [this, hJ, key]; ring
  rw [hM, quad]
  simp only [zero_mul, zero_add]
  -- the `w`-integral
  have hΨ : ∀ t, ⟪Ψ t, w⟫ * ⟪Ψ t, w⟫ = T * ((what a).eval t * (what a).eval t) := fun t => by
    rw [inner_Psi]; nlinarith [Real.mul_self_sqrt hT.le]
  have hcw : Continuous fun t => ⟪Ψ t, w⟫ * ⟪Ψ t, w⟫ :=
    ((cPsi T).inner continuous_const).mul ((cPsi T).inner continuous_const)
  have hI1 : 1 / Ar * (T * ∫ t in (0:ℝ)..1, (what a).eval t * (what a).eval t) ≤
      ∫ t in (0:ℝ)..1, iteratedDeriv 2 r ⟪Ψ t, y⟫ * (⟪Ψ t, w⟫ * ⟪Ψ t, w⟫) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on zero_le_one ?_ ?_ fun t _ => ?_
    · exact (continuous_const.mul (continuous_const.mul ((what a).continuous.mul (what a).continuous))).intervalIntegrable _ _
    · exact (((Hr.cont 2 (by norm_num)).comp ((cPsi T).inner continuous_const)).mul hcw).intervalIntegrable _ _
    · rw [hΨ t]
      exact mul_le_mul_of_nonneg_right (Hr.lo _) (mul_nonneg hT.le (mul_self_nonneg _))
  -- the `ρ`-integral
  have hρ : ∫ t in (0:ℝ)..1, iteratedDeriv 2 r ⟪Φn t, y⟫ * (⟪Φn t, w⟫ * ⟪Φn t, w⟫) =
      ∫ t in (0:ℝ)..1, iteratedDeriv 2 r ⟪Phi T (Sum.inr : Fin Kg → Ib) t, -y⟫ *
        (⟪Phi T (Sum.inr : Fin Kg → Ib) t, w⟫ * ⟪Phi T Sum.inr t, w⟫) :=
    integral_congr fun t _ => by simp [Phin, inner_neg_left, inner_neg_right]
  have hb := Hr.block T hT Sum.inr (-y) w
  have hWb := Wblock (Kg := Kg) hA0.le hT W
  rw [quad] at hWb
  have hn : ‖w‖ ^ 2 = ∑ l, W l ^ 2 + ∑ l, ρ l ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type]; simp [Real.norm_eq_abs, sq_abs, W, ρ, Wc]
  rw [hn, hρ]
  have hT2 := mul_le_mul_of_nonneg_left hI1 hT.le
  nlinarith

lemma hsymReg (y v w : EB) : ⟪fderiv ℝ (gReg r T) y v, w⟫ = ⟪v, fderiv ℝ (gReg r T) y w⟫ := by
  rw [Hr.fderiv_gReg T, ContinuousLinearMap.add_apply, ContinuousLinearMap.add_apply, inner_add_left,
    inner_add_right, Hr.inner_P2_symm T (cPsi T) (cPhin T), Mop_symm (Mbig_symm 0 T)]

lemma hgradReg (y : EB) : HasFDerivAt (fReg r T) (innerSL ℝ (gReg r T y)) y := by
  have h1 := Hr.hasFDerivAt_f2 T (cPsi T) (cPhin T) y
  have h := ((Mop (Kg := Kg) (Mbig 0 T)).hasFDerivAt (x := y)).inner ℝ (hasFDerivAt_id y)
  refine (h1.add (h.const_mul (1 / 2 : ℝ))).congr_fderiv ?_
  ext v
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.prod_apply, fderivInnerCLM_apply, id_eq, ContinuousLinearMap.id_apply,
    innerSL_apply_apply, smul_eq_mul, gReg, inner_add_left]
  have e1 := Mop_symm (Mbig_symm 0 T) v y
  have e2 := real_inner_comm (Mop (Kg := Kg) (Mbig 0 T) y) v
  have e3 := real_inner_comm (P2 r T Ψ Φn 0 Ψ Φn y) v
  linarith

lemma pfReg : FrozenCGMT.Gauss.PolyGrowth (fReg r T : EB → ℝ) := by
  obtain ⟨C, hC⟩ := Hr.f2_growth T (cPsi T) (cPhin T)
  refine ⟨C + ‖Mop (Kg := Kg) (Mbig 0 T)‖, 2, fun y => ?_⟩
  have hy := norm_nonneg y
  have h0 := norm_nonneg (Mop (Kg := Kg) (Mbig 0 T))
  have hq : |1 / 2 * ⟪Mop (Mbig 0 T) y, y⟫| ≤ ‖Mop (Kg := Kg) (Mbig 0 T)‖ * (1 + ‖y‖) ^ 2 := by
    rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 1 / 2)]
    have := (abs_real_inner_le_norm (Mop (Mbig 0 T) y) y).trans
      (mul_le_mul_of_nonneg_right ((Mop (Mbig 0 T)).le_opNorm y) hy)
    have : ‖Mop (Kg := Kg) (Mbig 0 T)‖ * ‖y‖ * ‖y‖ ≤ ‖Mop (Kg := Kg) (Mbig 0 T)‖ * (1 + ‖y‖) ^ 2 := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (by nlinarith) h0
    nlinarith [abs_nonneg ⟪Mop (Kg := Kg) (Mbig 0 T) y, y⟫]
  calc |fReg r T y| ≤ |f2 r T Ψ Φn y| + |1 / 2 * ⟪Mop (Mbig 0 T) y, y⟫| := abs_add_le _ _
    _ ≤ C * (1 + ‖y‖) ^ 2 + ‖Mop (Kg := Kg) (Mbig 0 T)‖ * (1 + ‖y‖) ^ 2 := add_le_add (hC y) hq
    _ = _ := by ring

lemma contDiff_gReg : ContDiff ℝ 3 (gReg r T : EB → EB) :=
  (Hr.contDiff_P2 T (contDiff_Psi T) (contDiff_Phin T)).add (Mop (Mbig 0 T)).contDiff

lemma continuous_D1Reg : Continuous (P2 r T Ψ Φn 1 (up Ψ Ψ) (up Φn Φn) : EB → EB →L[ℝ] EB) :=
  continuous_iff_continuousAt.2 fun y => (Hr.hasFDerivAt_P2 T 1 (by norm_num) Hr.b3 (cPsi T) (cPhin T)
    (continuous_up (cPsi T) (cPsi T)) (continuous_up (cPhin T) (cPhin T)) y).continuousAt

end PsiHyp

/-- **The regularised `R`-row side.** -/
noncomputable def sideRreg {A : ℝ} (hA : 0 < A) (hT : 0 < T) : RowSide Unit Ib where
  μ := min (1 / Ar) (1 / A)
  hμ := lt_min (one_div_pos.2 Hr.hA) (one_div_pos.2 hA)
  J := Jd sR
  hJ v := (norm_Jd sR_sq v).le
  hJJ := Jd_Jd sR_sq
  S := 0
  g _ := gReg r T
  hdiff _ := (Hr.contDiff_gReg T).differentiable (by norm_num)
  hcont := (Hr.contDiff_gReg T).continuous.comp continuous_snd
  hdcont := by
    show Continuous fun p : Unit × EB => fderiv ℝ (gReg r T) p.2
    rw [Hr.fderiv_gReg T]
    exact (Hr.continuous_D1Reg T).comp continuous_snd |>.add continuous_const
  hpos _ y w := by
    simp only [ContinuousLinearMap.zero_apply, add_zero]
    exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)).trans (Hr.hposReg T hT y w)
  f _ := fReg r T
  hfcont := by
    unfold fReg
    exact ((Hr.continuous_f2 T (cPsi T) (cPhin T)).comp continuous_snd).add
      (continuous_const.mul (((Mop (Mbig 0 T)).continuous.comp continuous_snd).inner continuous_snd))

/-- **(A1) for the regularised `R`-rows.** -/
theorem regRreg {A : ℝ} (hA : 0 < A) (hT : 0 < T) {c₃ c₄ : ℝ} (h3 : c3R (Kg := Kg) T B₃ ≤ c₃)
    (h4 : c4R (Kg := Kg) T B₄ ≤ c₄) : Bridge.RowReg (sideRreg Hr T hA hT (Kg := Kg)) c₃ c₄ where
  hS := rfl
  hc _ := Hr.contDiff_gReg T
  hsym _ y v w := Hr.hsymReg T y v w
  hgrad _ y := Hr.hgradReg T y
  hpf _ := Hr.pfReg T
  h3 _ y := by
    show ‖fderiv ℝ (fderiv ℝ (gReg r T)) y‖ ≤ c₃
    rw [Hr.fderiv2_gReg T]
    exact (Hr.norm_P2_le T 2 (by norm_num) hT.le Hr.b3 (cPsi T) (cPhin T)
      (continuous_up (cPsi T) (continuous_up (cPsi T) (cPsi T)))
      (continuous_up (cPhin T) (continuous_up (cPhin T) (cPhin T))) y).trans h3
  h4 _ y := by
    show ‖fderiv ℝ (fderiv ℝ (fderiv ℝ (gReg r T))) y‖ ≤ c₄
    rw [Hr.fderiv3_gReg T]
    exact (Hr.norm_P2_le T 3 (by norm_num) hT.le Hr.b4 (cPsi T) (cPhin T)
      (continuous_up (cPsi T) (continuous_up (cPsi T) (continuous_up (cPsi T) (cPsi T))))
      (continuous_up (cPhin T) (continuous_up (cPhin T) (continuous_up (cPhin T) (cPhin T)))) y).trans h4

/-! ### `thm:reg` -/

lemma PsiHyp.inv_pos (Hr : PsiHyp r Ar Mr B₃ B₄) : 0 < 1 / Ar := one_div_pos.2 Hr.hA

section Pop

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  {ψ : ℝ → ℝ} {A κ' B₃' B₄' : ℝ} (H : PsiHyp ψ A κ' B₃' B₄') (hT : 0 < T)

local notation "nR" => (Fintype.card ι : ℝ)

/-- **The hypotheses of the population problem** for BEN with a strongly convex regulariser
(`μ = min(m_r, 1/A)`, `m_r = 1/A_r`). -/
theorem popHypReg (Q : Est.Consts ι κ) (hμ : Q.μ = min (1 / Ar) (1 / A))
    (h3L : c3L T B₃' (Kg := Kg) ≤ Q.c₃) (h4L : c4L T B₄' (Kg := Kg) ≤ Q.c₄)
    (h3R : c3R (Kg := Kg) T B₃ ≤ Q.c₃) (h4R : c4R (Kg := Kg) T B₄ ≤ Q.c₄) (hQ : RowData.QOk Q)
    (PL : Measure ℝ) [IsProbabilityMeasure PL] (h2 : Integrable (fun ξ : ℝ => ξ ^ 2) PL) :
    PopHyp Q (sideL H hT (one_div_pos.2 Hr.hA) (Kg := Kg)) (sideRreg Hr T H.hA hT (Kg := Kg)) PL (Measure.dirac ()) where
  regL := regL H hT (one_div_pos.2 Hr.hA) h3L h4L
  regR := regRreg Hr T H.hA hT h3R h4R
  hμL := hμ.symm
  hμR := hμ.symm
  hJ := Jd_sR
  probL := inferInstance
  probR := inferInstance
  hgL := (popHyp H hT (one_div_pos.2 Hr.hA) Q hμ h3L h4L hQ PL h2).hgL
  hgR := integrable_const (‖gReg (Kg := Kg) r T 0‖ ^ 2)
  hQ := hQ

/-- **`thm:reg`, existence of the fixed point.** -/
theorem reg_exists (Q : Est.Consts ι κ) (hμ : Q.μ = min (1 / Ar) (1 / A))
    (h3L : c3L T B₃' (Kg := Kg) ≤ Q.c₃) (h4L : c4L T B₄' (Kg := Kg) ≤ Q.c₄)
    (h3R : c3R (Kg := Kg) T B₃ ≤ Q.c₃) (h4R : c4R (Kg := Kg) T B₄ ≤ Q.c₄) (hQ : RowData.QOk Q)
    (PL : Measure ℝ) [IsProbabilityMeasure PL] (h2 : Integrable (fun ξ : ℝ => ξ ^ 2) PL) :
    Nonempty (PopSol Q (sideL H hT (one_div_pos.2 Hr.hA) (Kg := Kg)) (sideRreg Hr T H.hA hT (Kg := Kg)) PL (Measure.dirac ())) :=
  popSol_exists (popHypReg Hr T H hT Q hμ h3L h4L h3R h4R hQ PL h2)

/-- **`thm:reg`, `thm:main` (first display)** for BEN with a strongly convex regulariser. -/
theorem reg_first [Nonempty Ib] (Q : Est.Consts ι κ) (hμ : Q.μ = min (1 / Ar) (1 / A))
    (h3L : c3L T B₃' (Kg := Kg) ≤ Q.c₃) (h4L : c4L T B₄' (Kg := Kg) ≤ Q.c₄)
    (h3R : c3R (Kg := Kg) T B₃ ≤ Q.c₃) (h4R : c4R (Kg := Kg) T B₄ ≤ Q.c₄) (hQ : RowData.QOk Q)
    (PL : Measure ℝ) [IsProbabilityMeasure PL] (h2 : Integrable (fun ξ : ℝ => ξ ^ 2) PL)
    (S : PopSol Q (sideL H hT (one_div_pos.2 Hr.hA) (Kg := Kg)) (sideRreg Hr T H.hA hT (Kg := Kg)) PL (Measure.dirac ()))
    {ξ : ι → ℝ} {ς : κ → Unit} {c₀ : ℝ} (hc₀ : 0 ≤ c₀)
    (hg0 : ∑ i, ‖(sideL H hT (one_div_pos.2 Hr.hA) (Kg := Kg)).g (ξ i) 0‖ ^ 2 +
      ∑ j, ‖(sideRreg Hr T H.hA hT (Kg := Kg)).g (ς j) 0‖ ^ 2 ≤ c₀ ^ 2 * nR) {d : ℝ} (hd : 0 ≤ d)
    (hL : GoodL (S.crd (popHypReg Hr T H hT Q hμ h3L h4L h3R h4R hQ PL h2) ξ ς) Q
      ((sideL H hT (one_div_pos.2 Hr.hA) (Kg := Kg)).withT S.tL) PL d ξ)
    (hR : GoodR (S.crd (popHypReg Hr T H hT Q hμ h3L h4L h3R h4R hQ PL h2) ξ ς) Q
      ((sideRreg Hr T H.hA hT (Kg := Kg)).withT S.tR) (Measure.dirac ()) d ς) :
    ∀ s ∈ Set.Icc (0:ℝ) 1, ‖βv (S.crd (popHypReg Hr T H hT Q hμ h3L h4L h3R h4R hQ PL h2) ξ ς) s‖ ≤
      Q.s⁻¹ * ((1 + d) * Real.exp (Kbc (S.crd (popHypReg Hr T H hT Q hμ h3L h4L h3R h4R hQ PL h2) ξ ς)
        Q Ib c₀) - 1) :=
  S.first (popHypReg Hr T H hT Q hμ h3L h4L h3R h4R hQ PL h2) hc₀ hg0 hd hL hR

/-- **`thm:reg`, `thm:main` (order parameters, joint law of labels and Gaussians).** -/
theorem reg_joint [Nonempty Ib] [Nonempty ι] [Nonempty κ] (Q : Est.Consts ι κ)
    (hμ : Q.μ = min (1 / Ar) (1 / A))
    (h3L : c3L T B₃' (Kg := Kg) ≤ Q.c₃) (h4L : c4L T B₄' (Kg := Kg) ≤ Q.c₄)
    (h3R : c3R (Kg := Kg) T B₃ ≤ Q.c₃) (h4R : c4R (Kg := Kg) T B₄ ≤ Q.c₄) (hQ : RowData.QOk Q)
    (PL : Measure ℝ) [IsProbabilityMeasure PL] (h2 : Integrable (fun ξ : ℝ => ξ ^ 2) PL)
    (hm4 : Integrable (fun ξ : ℝ => ξ ^ 4) PL)
    (S : PopSol Q (sideL H hT Hr.inv_pos (Kg := Kg)) (sideRreg Hr T H.hA hT (Kg := Kg)) PL (Measure.dirac ()))
    (w₀ : (ι → ℝ) × (κ → Unit)) {d cL cR : ℝ} (hd : 0 < d) (hcL : 0 < cL) (hcR : 0 < cR)
    (i : Fin 4 × Ib × Ib) {t : ℝ} (ht : 0 < t) :
    let HP := popHypReg Hr T H hT Q hμ h3L h4L h3R h4R hQ PL h2
    let FL := sideL H hT Hr.inv_pos (Kg := Kg)
    let FR := sideRreg Hr T H.hA hT (Kg := Kg)
    (((Measure.pi fun _ : ι => PL).prod (Measure.pi fun _ : κ => Measure.dirac ())).prod
        (FrozenCGMT.Gauss.gaussPi (NC ι κ Ib + 1)))
      {p | ((1 + d) * Real.exp (Kbc (S.family HP w₀).C₀ Q Ib (Real.sqrt (cL ^ 2 + cR ^ 2 / Q.α))) - 1 + t) /
          Q.s ≤ |ent ((S.family HP w₀).m p.1) i (Frozen.Core.thS 1 p.2) - tgt (S.family HP w₀).C₀ i|} ≤
      ((ENNReal.ofReal (∑ a, ∑ b, (ProbabilityTheory.variance (YQ (FL.withT S.tL) S.QR a b) PL +
          ProbabilityTheory.variance (Yχ (FL.withT S.tL) S.QR a b) PL) / d ^ 2) +
          ENNReal.ofReal ((∫ x, ‖FL.g x 0‖ ^ 2 ∂PL) / cL ^ 2)) +
      (ENNReal.ofReal (∑ a, ∑ b, Q.α * (ProbabilityTheory.variance (YQ (FR.withT S.tR) (Q.α • S.QL) a b)
          (Measure.dirac ()) + ProbabilityTheory.variance (Yχ (FR.withT S.tR) (Q.α • S.QL) a b)
          (Measure.dirac ())) / d ^ 2) +
        ENNReal.ofReal ((∫ x, ‖FR.g x 0‖ ^ 2 ∂(Measure.dirac ())) / cR ^ 2))) +
      ENNReal.ofReal (Vc (S.family HP w₀).C₀ Q (Real.sqrt (cL ^ 2 + cR ^ 2 / Q.α)) / t ^ 2) :=
  S.joint_order (popHypReg Hr T H hT Q hμ h3L h4L h3R h4R hQ PL h2) w₀
    (hg4L H hT Hr.inv_pos PL hm4) (integrable_const (‖gReg (Kg := Kg) r T 0‖ ^ 4)) hd hcL hcR i ht

end Pop

end FrozenCGMT.BENRow
