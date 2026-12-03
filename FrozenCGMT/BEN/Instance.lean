/-
**`thm:ben-K`: the Galerkin BEN action is an instance of the frozen-path model.**

`sideL`/`sideR` are the `L`- and `R`-row sides of the Galerkin BEN action (`BEN/RowL`, `BEN/RowR`) with
`μ = min(λ, 1/A)`, `J_L = diag(−1, +1)` on `(v₁, v₂)` and `J_R = −J_L` on `(W, ρ)`; the label `ξ` is the `L`-row input,
the `R`-rows have no input (`Unit`). `regL`/`regR` verify the row hypotheses (A1)–(A3) (`prop:ben-bd`), and
`popHyp` the hypotheses of the population problem; then `popSol_exists`, `PopSol.first` and `PopSol.joint_order`
give `thm:ben-K` (`ben_K_exists`, `ben_K_first`, `ben_K_joint`).
-/
import FrozenCGMT.BEN.RowR

open MeasureTheory intervalIntegral RealInnerProductSpace Polynomial Matrix FrozenCGMT.Bridge

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000

namespace FrozenCGMT.BENRow

variable {Kg : ℕ}

local notation "Ib" => Fin Kg ⊕ Fin Kg
local notation "EB" => EuclideanSpace ℝ (Fin Kg ⊕ Fin Kg)

variable {ψ : ℝ → ℝ} {A κ B₃ B₄ : ℝ} (H : PsiHyp ψ A κ B₃ B₄) {T lam : ℝ} (hT : 0 < T) (hlam : 0 < lam)

local notation "Φr" => Phi T (Sum.inr : Fin Kg → Ib)
local notation "Φl" => Phi T (Sum.inl : Fin Kg → Ib)

namespace PsiHyp

include H

lemma continuous_D0 : Continuous (Dk (Kg := Kg) ψ T 0 (Φr) (Φl)) :=
  (((H.contDiff_G1 T Sum.inr).sub (H.contDiff_G1 T Sum.inl)).const_smul T).continuous

lemma continuous_D1 : Continuous (Dk (Kg := Kg) ψ T 1 (up (Φr) (Φr))
    (up (Φl) (Φl))) :=
  continuous_iff_continuousAt.2 fun y => (H.hasFDerivAt_Dk T 1 (by norm_num) H.b3 (cr T) (cl T) y).continuousAt

lemma continuous_Gψ (ι : Fin Kg → Ib) : Continuous (G ψ (Phi T ι) (fun _ => (1:ℝ)) : EB → ℝ) :=
  continuous_iff_continuousAt.2 fun y =>
    (hasFDerivAt_G_scalar H.hd0 (H.cont 1 (by norm_num)) (continuous_Phi T ι) y).continuousAt

lemma B3_nonneg : 0 ≤ B₃ := (abs_nonneg _).trans (H.b3 0)
lemma B4_nonneg : 0 ≤ B₄ := (abs_nonneg _).trans (H.b4 0)

lemma c3L_nonneg (hT : 0 ≤ T) : 0 ≤ c3L T B₃ (Kg := Kg) := by
  unfold c3L
  have := H.B3_nonneg
  have i1 := intervalIntegral.integral_nonneg (μ := volume) zero_le_one
    (fun t _ => norm_nonneg (up (Φr) (up (Φr) (Φr)) t))
  have i2 := intervalIntegral.integral_nonneg (μ := volume) zero_le_one
    (fun t _ => norm_nonneg (up (Φl) (up (Φl) (Φl)) t))
  positivity

lemma c4L_nonneg (hT : 0 ≤ T) : 0 ≤ c4L T B₄ (Kg := Kg) := by
  unfold c4L
  have := H.B4_nonneg
  have i1 := intervalIntegral.integral_nonneg (μ := volume) zero_le_one (fun t _ => norm_nonneg
    (up (Φr) (up (Φr) (up (Φr) (Φr))) t))
  have i2 := intervalIntegral.integral_nonneg (μ := volume) zero_le_one (fun t _ => norm_nonneg
    (up (Φl) (up (Φl) (up (Φl) (Φl))) t))
  positivity

end PsiHyp

/-- **The `L`-row side** of the Galerkin BEN action. -/
noncomputable def sideL : RowSide ℝ Ib where
  μ := min lam (1 / A)
  hμ := lt_min hlam (one_div_pos.2 H.hA)
  J := Jd sL
  hJ v := (norm_Jd sL_sq v).le
  hJJ := Jd_Jd sL_sq
  S := 0
  g := gL ψ T
  hdiff ξ := (H.contDiff_gL T ξ).differentiable (by norm_num)
  hcont := (H.continuous_D0.comp continuous_snd).add (continuous_fst.smul continuous_const)
  hdcont := by
    have : (fun p : ℝ × EB => fderiv ℝ (gL ψ T p.1) p.2) = fun p =>
        Dk (Kg := Kg) ψ T 1 (up (Φr) (Φr)) (up (Φl) (Φl)) p.2 := by
      funext p; rw [H.fderiv_gL T p.1]
    rw [this]; exact H.continuous_D1.comp continuous_snd
  hpos ξ y w := by
    simp only [ContinuousLinearMap.zero_apply, add_zero]
    exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)).trans (H.hposL T hT ξ y w)
  f := fL ψ T
  hfcont := by
    unfold fL
    exact (continuous_const.mul (((H.continuous_Gψ Sum.inr).comp continuous_snd).sub
      ((H.continuous_Gψ Sum.inl).comp continuous_snd))).add
      (continuous_fst.mul (continuous_const.inner continuous_snd))

/-- The `R`-row operator `𝕄`. -/
noncomputable abbrev QR (lam T : ℝ) : EB →L[ℝ] EB := Mop (Mbig lam T)

/-- **The `R`-row side** of the Galerkin BEN action. -/
noncomputable def sideR : RowSide Unit Ib where
  μ := min lam (1 / A)
  hμ := lt_min hlam (one_div_pos.2 H.hA)
  J := Jd sR
  hJ v := (norm_Jd sR_sq v).le
  hJJ := Jd_Jd sR_sq
  S := 0
  g _ := QR (Kg := Kg) lam T
  hdiff _ := (QR lam T).differentiable
  hcont := (QR lam T).continuous.comp continuous_snd
  hdcont := by
    simp only [ContinuousLinearMap.fderiv]; exact continuous_const
  hpos _ y w := by
    simp only [ContinuousLinearMap.fderiv, ContinuousLinearMap.zero_apply, add_zero]
    exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)).trans (hposR hlam.le hT w)
  f _ y := 1 / 2 * ⟪QR lam T y, y⟫
  hfcont := continuous_const.mul (((QR lam T).continuous.comp continuous_snd).inner continuous_snd)

lemma QR_symm (v w : EB) : ⟪QR lam T v, w⟫ = ⟪v, QR lam T w⟫ := Mop_symm (Mbig_symm lam T) v w

/-- **(A1) for the `L`-rows.** -/
theorem regL {c₃ c₄ : ℝ} (h3 : c3L T B₃ (Kg := Kg) ≤ c₃) (h4 : c4L T B₄ (Kg := Kg) ≤ c₄) :
    Bridge.RowReg (sideL H hT hlam (Kg := Kg)) c₃ c₄ where
  hS := rfl
  hc ξ := H.contDiff_gL T ξ
  hsym ξ y v w := H.hsym T ξ y v w
  hgrad ξ y := H.hgrad T ξ y
  hpf ξ := H.pfL T ξ
  h3 ξ y := (H.h3 T hT.le ξ y).trans h3
  h4 ξ y := (H.h4 T hT.le ξ y).trans h4

/-- **(A1) for the `R`-rows** (quadratic: all higher derivatives vanish). -/
theorem regR {c₃ c₄ : ℝ} (h3 : 0 ≤ c₃) (h4 : 0 ≤ c₄) : Bridge.RowReg (sideR H hT hlam (Kg := Kg)) c₃ c₄ where
  hS := rfl
  hc _ := (QR lam T).contDiff
  hsym _ y v w := by
    show ⟪fderiv ℝ (QR lam T) y v, w⟫ = ⟪v, fderiv ℝ (QR lam T) y w⟫
    rw [ContinuousLinearMap.fderiv]; exact QR_symm v w
  hgrad _ y := by
    show HasFDerivAt (fun y => 1 / 2 * ⟪QR lam T y, y⟫) (innerSL ℝ (QR lam T y)) y
    have h := ((QR (Kg := Kg) lam T).hasFDerivAt (x := y)).inner ℝ (hasFDerivAt_id y)
    refine (h.const_mul (1 / 2 : ℝ)).congr_fderiv ?_
    ext v
    simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      fderivInnerCLM_apply, id_eq, ContinuousLinearMap.id_apply, innerSL_apply_apply, smul_eq_mul]
    rw [QR_symm v y, real_inner_comm v]; ring
  hpf _ := by
    refine ⟨‖QR (Kg := Kg) lam T‖, 2, fun y => ?_⟩
    have hy := norm_nonneg y
    show |1 / 2 * ⟪QR lam T y, y⟫| ≤ _
    rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 1 / 2)]
    have := (abs_real_inner_le_norm (QR lam T y) y).trans
      (mul_le_mul_of_nonneg_right ((QR lam T).le_opNorm y) hy)
    have h0 := norm_nonneg (QR (Kg := Kg) lam T)
    have : ‖QR (Kg := Kg) lam T‖ * ‖y‖ * ‖y‖ ≤ ‖QR (Kg := Kg) lam T‖ * (1 + ‖y‖) ^ 2 := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (by nlinarith) h0
    nlinarith [abs_nonneg ⟪QR (Kg := Kg) lam T y, y⟫]
  h3 _ y := by
    show ‖fderiv ℝ (fderiv ℝ (QR (Kg := Kg) lam T)) y‖ ≤ c₃
    have : fderiv ℝ (QR (Kg := Kg) lam T) = fun _ => QR lam T := funext fun _ => ContinuousLinearMap.fderiv _
    rw [this, fderiv_const_apply, norm_zero]; exact h3
  h4 _ y := by
    show ‖fderiv ℝ (fderiv ℝ (fderiv ℝ (QR (Kg := Kg) lam T))) y‖ ≤ c₄
    have : fderiv ℝ (QR (Kg := Kg) lam T) = fun _ => QR lam T := funext fun _ => ContinuousLinearMap.fderiv _
    have h0 : fderiv ℝ (fun _ : EB => QR (Kg := Kg) lam T) = fun _ => 0 := funext fun _ => fderiv_const_apply _
    rw [this, h0, fderiv_const_apply, norm_zero]; exact h4

/-! ### The population problem and `thm:ben-K` -/

section Pop

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

local notation "nR" => (Fintype.card ι : ℝ)

lemma gL_zero (ξ : ℝ) : gL ψ T ξ (0 : EB) = Dk (Kg := Kg) ψ T 0 Φr Φl 0 + ξ • cL T := rfl

/-- **The hypotheses of the population problem** for the Galerkin BEN action: a probability law `P_L` of the
labels with finite second moment, and constants `Q` with `μ = min(λ, 1/A)`, `c₃ ≥ c3L`, `c₄ ≥ c4L` and the
conditions `QOk` on `φ₁, φ₂, π₀`. -/
theorem popHyp (Q : Est.Consts ι κ) (hμ : Q.μ = min lam (1 / A)) (h3 : c3L T B₃ (Kg := Kg) ≤ Q.c₃)
    (h4 : c4L T B₄ (Kg := Kg) ≤ Q.c₄) (hQ : RowData.QOk Q) (PL : Measure ℝ) [IsProbabilityMeasure PL]
    (h2 : Integrable (fun ξ : ℝ => ξ ^ 2) PL) :
    PopHyp Q (sideL H hT hlam (Kg := Kg)) (sideR H hT hlam (Kg := Kg)) PL (Measure.dirac ()) where
  regL := regL H hT hlam h3 h4
  regR := regR H hT hlam Q.hc₃ Q.hc₄
  hμL := hμ.symm
  hμR := hμ.symm
  hJ := Jd_sR
  probL := inferInstance
  probR := inferInstance
  hgL := by
    set a : EB := Dk (Kg := Kg) ψ T 0 Φr Φl 0
    set c : EB := cL T
    show Integrable (fun ξ : ℝ => ‖a + ξ • c‖ ^ 2) PL
    refine Integrable.mono' ((integrable_const (2 * ‖a‖ ^ 2)).add (h2.const_mul (2 * ‖c‖ ^ 2))) ?_ ?_
    · exact ((continuous_const.add (continuous_id.smul continuous_const)).norm.pow 2).aestronglyMeasurable
    · refine Filter.Eventually.of_forall fun ξ => ?_
      rw [norm_pow, norm_norm]
      have h := norm_add_le a (ξ • c)
      rw [norm_smul, Real.norm_eq_abs] at h
      have h0 : 0 ≤ ‖a + ξ • c‖ := norm_nonneg _
      have : ‖a + ξ • c‖ ^ 2 ≤ (‖a‖ + |ξ| * ‖c‖) ^ 2 := pow_le_pow_left₀ h0 h 2
      show _ ≤ 2 * ‖a‖ ^ 2 + 2 * ‖c‖ ^ 2 * ξ ^ 2
      have e : (|ξ| * ‖c‖) ^ 2 = ‖c‖ ^ 2 * ξ ^ 2 := by rw [mul_pow, sq_abs, mul_comm]
      nlinarith [sq_nonneg (‖a‖ - |ξ| * ‖c‖)]
  hgR := integrable_const (‖QR (Kg := Kg) lam T 0‖ ^ 2)
  hQ := hQ

/-- Fourth moments of the row gradients at `0`. -/
lemma hg4L (PL : Measure ℝ) [IsProbabilityMeasure PL] (h4 : Integrable (fun ξ : ℝ => ξ ^ 4) PL) :
    Integrable (fun ξ => ‖(sideL H hT hlam (Kg := Kg)).g ξ 0‖ ^ 4) PL := by
  set a : EB := Dk (Kg := Kg) ψ T 0 Φr Φl 0
  set c : EB := cL T
  show Integrable (fun ξ : ℝ => ‖a + ξ • c‖ ^ 4) PL
  refine Integrable.mono' ((integrable_const (8 * ‖a‖ ^ 4)).add (h4.const_mul (8 * ‖c‖ ^ 4))) ?_ ?_
  · exact ((continuous_const.add (continuous_id.smul continuous_const)).norm.pow 4).aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun ξ => ?_
    rw [norm_pow, norm_norm]
    have h := norm_add_le a (ξ • c)
    rw [norm_smul, Real.norm_eq_abs] at h
    have h0 : 0 ≤ ‖a + ξ • c‖ := norm_nonneg _
    have : ‖a + ξ • c‖ ^ 4 ≤ (‖a‖ + |ξ| * ‖c‖) ^ 4 := pow_le_pow_left₀ h0 h 4
    have hx := norm_nonneg a
    have hy : 0 ≤ |ξ| * ‖c‖ := by positivity
    have key : (‖a‖ + |ξ| * ‖c‖) ^ 4 ≤ 8 * ‖a‖ ^ 4 + 8 * (|ξ| * ‖c‖) ^ 4 := by
      set x := ‖a‖; set z := |ξ| * ‖c‖
      have s1 : (x + z) ^ 2 ≤ 2 * (x ^ 2 + z ^ 2) := by nlinarith [sq_nonneg (x - z)]
      have s2 : (x ^ 2 + z ^ 2) ^ 2 ≤ 2 * (x ^ 4 + z ^ 4) := by nlinarith [sq_nonneg (x ^ 2 - z ^ 2)]
      have s3 : ((x + z) ^ 2) ^ 2 ≤ (2 * (x ^ 2 + z ^ 2)) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) s1 2
      calc (x + z) ^ 4 = ((x + z) ^ 2) ^ 2 := by ring
        _ ≤ (2 * (x ^ 2 + z ^ 2)) ^ 2 := s3
        _ = 4 * (x ^ 2 + z ^ 2) ^ 2 := by ring
        _ ≤ _ := by linarith
    have e : (|ξ| * ‖c‖) ^ 4 = ‖c‖ ^ 4 * ξ ^ 4 := by
      rw [mul_pow, mul_comm]; congr 1; rw [show (4:ℕ) = 2 * 2 from rfl, pow_mul, sq_abs, ← pow_mul]
    rw [e] at key
    show _ ≤ 8 * ‖a‖ ^ 4 + 8 * ‖c‖ ^ 4 * ξ ^ 4
    linarith

lemma hg4R : Integrable (fun ς : Unit => ‖(sideR H hT hlam (Kg := Kg)).g ς 0‖ ^ 4) (Measure.dirac ()) :=
  integrable_const (‖QR (Kg := Kg) lam T 0‖ ^ 4)

/-- **`thm:ben-K` (existence of the fixed point)**: for each Galerkin order `K` the population fixed point of the
Galerkin BEN action exists (`prop:fp-exist`). -/
theorem ben_K_exists (Q : Est.Consts ι κ) (hμ : Q.μ = min lam (1 / A)) (h3 : c3L T B₃ (Kg := Kg) ≤ Q.c₃)
    (h4 : c4L T B₄ (Kg := Kg) ≤ Q.c₄) (hQ : RowData.QOk Q) (PL : Measure ℝ) [IsProbabilityMeasure PL]
    (h2 : Integrable (fun ξ : ℝ => ξ ^ 2) PL) :
    Nonempty (PopSol Q (sideL H hT hlam (Kg := Kg)) (sideR H hT hlam (Kg := Kg)) PL (Measure.dirac ())) :=
  popSol_exists (popHyp H hT hlam Q hμ h3 h4 hQ PL h2)

variable (Q : Est.Consts ι κ) (hμ : Q.μ = min lam (1 / A)) (h3 : c3L T B₃ (Kg := Kg) ≤ Q.c₃)
  (h4 : c4L T B₄ (Kg := Kg) ≤ Q.c₄) (hQ : RowData.QOk Q) (PL : Measure ℝ) [IsProbabilityMeasure PL]
  (h2 : Integrable (fun ξ : ℝ => ξ ^ 2) PL)
  (S : PopSol Q (sideL H hT hlam (Kg := Kg)) (sideR H hT hlam (Kg := Kg)) PL (Measure.dirac ()))

/-- **`thm:ben-K`, `thm:main` (first display)** for the Galerkin BEN action, at its population fixed point. -/
theorem ben_K_first [Nonempty Ib] {ξ : ι → ℝ} {ς : κ → Unit} {c₀ : ℝ} (hc₀ : 0 ≤ c₀)
    (hg0 : ∑ i, ‖(sideL H hT hlam (Kg := Kg)).g (ξ i) 0‖ ^ 2 +
      ∑ j, ‖(sideR H hT hlam (Kg := Kg)).g (ς j) 0‖ ^ 2 ≤ c₀ ^ 2 * nR) {d : ℝ} (hd : 0 ≤ d)
    (hL : GoodL (S.crd (popHyp H hT hlam Q hμ h3 h4 hQ PL h2) ξ ς) Q
      ((sideL H hT hlam (Kg := Kg)).withT S.tL) PL d ξ)
    (hR : GoodR (S.crd (popHyp H hT hlam Q hμ h3 h4 hQ PL h2) ξ ς) Q
      ((sideR H hT hlam (Kg := Kg)).withT S.tR) (Measure.dirac ()) d ς) :
    ∀ s ∈ Set.Icc (0:ℝ) 1, ‖βv (S.crd (popHyp H hT hlam Q hμ h3 h4 hQ PL h2) ξ ς) s‖ ≤
      Q.s⁻¹ * ((1 + d) * Real.exp (Kbc (S.crd (popHyp H hT hlam Q hμ h3 h4 hQ PL h2) ξ ς) Q Ib c₀) - 1) :=
  S.first (popHyp H hT hlam Q hμ h3 h4 hQ PL h2) hc₀ hg0 hd hL hR

local notation "HP" => popHyp H hT hlam Q hμ h3 h4 hQ PL h2
local notation "FLb" => sideL H hT hlam (Kg := Kg)
local notation "FRb" => sideR H hT hlam (Kg := Kg)

/-- **`thm:ben-K`, `thm:main` (order parameters, joint law of labels and Gaussians)** for the Galerkin BEN action:
with `E ξ⁴ < ∞`, the probability that an order parameter of the frozen path deviates from its target by more than
`((1+d)e^K − 1 + t)/√n` is at most the label bound plus `V/t²`. -/
theorem ben_K_joint [Nonempty Ib] [Nonempty ι] [Nonempty κ] (w₀ : (ι → ℝ) × (κ → Unit))
    (hm4 : Integrable (fun ξ : ℝ => ξ ^ 4) PL) {d cL cR : ℝ} (hd : 0 < d) (hcL : 0 < cL) (hcR : 0 < cR)
    (i : Fin 4 × Ib × Ib) {t : ℝ} (ht : 0 < t) :
    (((Measure.pi fun _ : ι => PL).prod (Measure.pi fun _ : κ => Measure.dirac ())).prod
        (FrozenCGMT.Gauss.gaussPi (NC ι κ Ib + 1)))
      {p | ((1 + d) * Real.exp (Kbc (S.family HP w₀).C₀ Q Ib (Real.sqrt (cL ^ 2 + cR ^ 2 / Q.α))) - 1 + t) /
          Q.s ≤ |ent ((S.family HP w₀).m p.1) i (Frozen.Core.thS 1 p.2) - tgt (S.family HP w₀).C₀ i|} ≤
      ((ENNReal.ofReal (∑ a, ∑ b, (ProbabilityTheory.variance (YQ ((FLb).withT S.tL) S.QR a b) PL +
          ProbabilityTheory.variance (Yχ ((FLb).withT S.tL) S.QR a b) PL) / d ^ 2) +
          ENNReal.ofReal ((∫ x, ‖(FLb).g x 0‖ ^ 2 ∂PL) / cL ^ 2)) +
      (ENNReal.ofReal (∑ a, ∑ b, Q.α * (ProbabilityTheory.variance (YQ ((FRb).withT S.tR) (Q.α • S.QL) a b)
          (Measure.dirac ()) + ProbabilityTheory.variance (Yχ ((FRb).withT S.tR) (Q.α • S.QL) a b)
          (Measure.dirac ())) / d ^ 2) +
        ENNReal.ofReal ((∫ x, ‖(FRb).g x 0‖ ^ 2 ∂(Measure.dirac ())) / cR ^ 2))) +
      ENNReal.ofReal (Vc (S.family HP w₀).C₀ Q (Real.sqrt (cL ^ 2 + cR ^ 2 / Q.α)) / t ^ 2) :=
  S.joint_order HP w₀ (hg4L H hT hlam PL hm4) (hg4R H hT hlam) hd hcL hcR i ht

end Pop

end FrozenCGMT.BENRow
