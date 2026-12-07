/-
**`thm:ben-K` and `thm:reg` at fixed `K` with sources and the teacher shift: all conclusions.**

`BEN/Shift` and `BEN/RegShift` prove the population hypotheses (`PopHyp`) and the existence of the fixed point for the row
problems with sources and shifts. Here the moment and growth hypotheses of `PopSol.concl` are checked for them
(`W2/AffineConcl`), so at every fixed point:
* `ben_src_concl`, `ben_src_unique`: BEN (`f^R = λ/2`) with `L`-row sources (any joint law of label and source with fourth
  moments) and `R`-row initial values and sources `ς = (u₀, β_w, β_ρ)` (fourth moments);
* `reg_teach_src_concl`, `reg_teach_src_unique`: `thm:reg` with `L`-row sources and the teacher shift with `R`-row sources
  `ς = (w*_j, b_j)` (fourth moments).
`Concl` contains `thm:main` (order parameters and value), `cor:rowlaw`, `thm:obs` and `cor:obs-smooth`; `*_unique` is
`cor:fp-unique`. Sources on one side only are the case of a zero source.
-/
import FrozenCGMT.BEN.Full
import FrozenCGMT.BEN.RegShift
import FrozenCGMT.W2.AffineConcl

open MeasureTheory RealInnerProductSpace FrozenCGMT.Bridge

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000

namespace FrozenCGMT.BENRow

variable {Kg : ℕ}

local notation "Ib" => Fin Kg ⊕ Fin Kg
local notation "EB" => EuclideanSpace ℝ (Fin Kg ⊕ Fin Kg)

lemma int4_of_lin {Ω E : Type*} [NormedAddCommGroup Ω] [MeasurableSpace Ω] [OpensMeasurableSpace Ω]
    [NormedAddCommGroup E] {P : Measure Ω} {u : Ω → E} (hu : Continuous u) {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ x, ‖u x‖ ≤ C * ‖x‖) (h4 : Integrable (fun x => ‖x‖ ^ 4) P) :
    Integrable (fun x => ‖u x‖ ^ 4) P := by
  refine Integrable.mono' (h4.const_mul (C ^ 4)) (hu.norm.pow 4).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => ?_)
  rw [norm_pow, norm_norm, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (hb x) 4

lemma memLp_sq_of_int4 {Ω E : Type*} [TopologicalSpace Ω] [MeasurableSpace Ω] [OpensMeasurableSpace Ω]
    [NormedAddCommGroup E] {P : Measure Ω} {u : Ω → E} (hu : Continuous u)
    (h : Integrable (fun x => ‖u x‖ ^ 4) P) : MemLp (fun x => ‖u x‖ ^ 2) 2 P :=
  (memLp_two_iff_integrable_sq (hu.norm.pow 2).aestronglyMeasurable).2
    (h.congr (Filter.Eventually.of_forall fun x => by simp only [Pi.pow_apply]; ring))

lemma memLp_zero_sq {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] {P : Measure Ω}
    [IsProbabilityMeasure P] : MemLp (fun _ : Ω => ‖(0 : E)‖ ^ 2) 2 P := by
  simp

lemma int_zero4 {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] {P : Measure Ω}
    [IsProbabilityMeasure P] : Integrable (fun _ : Ω => ‖(0 : E)‖ ^ 4) P := integrable_const _

/-! ### The `L`-rows with sources -/

section L

variable {ψ : ℝ → ℝ} {A κ' B₃' B₄' : ℝ} (H : PsiHyp ψ A κ' B₃' B₄') {T lam : ℝ} (hT : 0 < T) (hlam : 0 < lam)
  (PL : Measure (ℝ × EuclideanSpace ℝ (Fin Kg ⊕ Fin Kg))) [IsProbabilityMeasure PL]
  (h4 : Integrable (fun x : ℝ × EuclideanSpace ℝ (Fin Kg ⊕ Fin Kg) => x.1 ^ 4) PL)
  (hb4 : Integrable (fun x : ℝ × EuclideanSpace ℝ (Fin Kg ⊕ Fin Kg) => ‖x.2‖ ^ 4) PL)

include h4 in
lemma h4map : Integrable (fun ξ : ℝ => ξ ^ 4) (PL.map Prod.fst) := by
  rw [integrable_map_measure (by fun_prop) (by fun_prop)]; exact h4

include h4 hb4 in
lemma hg4Lsrc : Integrable (fun x => ‖(sideLsrc H hT hlam (Kg := Kg)).g x 0‖ ^ 4) PL := by
  have hg := hg4L (Kg := Kg) H hT hlam (PL.map Prod.fst) (h4map PL h4)
  have hc : Continuous fun ξ : ℝ => ‖(sideL H hT hlam (Kg := Kg)).g ξ 0‖ ^ 4 :=
    (sideL H hT hlam (Kg := Kg)).continuous_gz.norm.pow 4
  have hg' := (integrable_map_measure hc.aestronglyMeasurable (by fun_prop)).1 hg
  unfold sideLsrc
  exact affine_g4 _ continuous_fst continuous_const continuous_snd le_rfl (fun p => by simp) hg' int_zero4 hb4

include h4 hb4 in
lemma growthLsrc : FGrowth (sideLsrc H hT hlam (Kg := Kg)) PL := by
  unfold sideLsrc
  exact FGrowth.affine _ continuous_fst continuous_const continuous_snd measurable_fst
    (growthL H hT hlam (PL.map Prod.fst) (h4map PL h4)) memLp_zero_sq (memLp_sq_of_int4 continuous_snd hb4)

end L

/-! ### The `R`-rows -/

lemma map_unit {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] :
    P.map (fun _ => ()) = Measure.dirac () := by
  rw [Measure.map_const, measure_univ, one_smul]

section R

variable {ψ : ℝ → ℝ} {A κ' B₃' B₄' : ℝ} (H : PsiHyp ψ A κ' B₃' B₄') {T lam : ℝ} (hT : 0 < T) (hlam : 0 < lam)
  (h : 0 < Kg)

lemma bShift_le (ς : ℝ × ℝ × ℝ) : ‖bShift (Kg := Kg) hT lam ς‖ ≤
    ((|lam| + 1) * ‖riesz (lwL (Kg := Kg) hT)‖ + ‖riesz (leL (Kg := Kg) T)‖ + ‖riesz (lrL (Kg := Kg) T)‖) * ‖ς‖ := by
  have n1 : |ς.1| ≤ ‖ς‖ := by simpa [Real.norm_eq_abs] using norm_fst_le ς
  have n2 : |ς.2.1| ≤ ‖ς‖ := by
    have := (norm_fst_le ς.2).trans (norm_snd_le ς); simpa [Real.norm_eq_abs] using this
  have n3 : |ς.2.2| ≤ ‖ς‖ := by
    have := (norm_snd_le ς.2).trans (norm_snd_le ς); simpa [Real.norm_eq_abs] using this
  unfold bShift
  refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
  rw [norm_smul, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs]
  have hI := norm_nonneg (riesz (lwL (Kg := Kg) hT))
  have hE := norm_nonneg (riesz (leL (Kg := Kg) T))
  have hR := norm_nonneg (riesz (lrL (Kg := Kg) T))
  have a1 : |lam * ς.1 + ς.2.1| ≤ (|lam| + 1) * ‖ς‖ := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul]
    nlinarith [abs_nonneg lam]
  nlinarith [mul_le_mul_of_nonneg_right a1 hI, mul_le_mul_of_nonneg_right n1 hE, mul_le_mul_of_nonneg_right n3 hR]

variable (PR : Measure (ℝ × ℝ × ℝ)) [IsProbabilityMeasure PR]
  (hR4 : Integrable (fun ς : ℝ × ℝ × ℝ => ‖ς‖ ^ 4) PR)

include hR4 in
lemma hg4Rshift : Integrable (fun ς => ‖(sideRshift H hT hlam h).g ς 0‖ ^ 4) PR := by
  unfold sideRshift
  refine affine_g4 _ continuous_const (continuous_aShift T h) (continuous_bShift hT lam)
    (norm_nonneg (QR (Kg := Kg) lam T)) (fun p => ?_) (integrable_const _) ?_ ?_
  · show ‖QR (Kg := Kg) lam T (-(p.1 • cW T h)) - QR lam T 0‖ ≤ _
    rw [map_zero, sub_zero, map_neg, norm_neg]
    exact (QR (Kg := Kg) lam T).le_opNorm _
  · refine int4_of_lin (continuous_aShift T h) (norm_nonneg (cW (Kg := Kg) T h)) (fun ς => ?_) hR4
    rw [norm_smul, mul_comm]
    exact mul_le_mul_of_nonneg_left (by simpa using norm_fst_le ς) (norm_nonneg _)
  · exact int4_of_lin (continuous_bShift hT lam) (by positivity) (bShift_le hT) hR4

include hR4 in
lemma growthRshift : FGrowth (sideRshift H hT hlam h) PR := by
  unfold sideRshift
  refine FGrowth.affine _ continuous_const (continuous_aShift T h) (continuous_bShift hT lam) measurable_const
    (by rw [map_unit]; exact growthR H hT hlam) ?_ ?_
  · refine memLp_sq_of_int4 (continuous_aShift T h)
      (int4_of_lin (continuous_aShift T h) (norm_nonneg (cW (Kg := Kg) T h)) (fun ς => ?_) hR4)
    rw [norm_smul, mul_comm]
    exact mul_le_mul_of_nonneg_left (by simpa using norm_fst_le ς) (norm_nonneg _)
  · exact memLp_sq_of_int4 (continuous_bShift hT lam)
      (int4_of_lin (continuous_bShift hT lam) (by positivity) (bShift_le hT) hR4)

end R

section RReg

variable {r : ℝ → ℝ} {Ar Mr B₃ B₄ : ℝ} (Hr : PsiHyp r Ar Mr B₃ B₄) {ψ : ℝ → ℝ} {A κ' B₃' B₄' : ℝ}
  (H : PsiHyp ψ A κ' B₃' B₄') {T : ℝ} (hT : 0 < T) (h : 0 < Kg)
  (PR : Measure (ℝ × EuclideanSpace ℝ (Fin Kg ⊕ Fin Kg))) [IsProbabilityMeasure PR]
  (hR4 : Integrable (fun ς : ℝ × EuclideanSpace ℝ (Fin Kg ⊕ Fin Kg) => ‖ς‖ ^ 4) PR)

lemma aTeach_le (ς : ℝ × EB) : ‖ς.1 • (cR (Kg := Kg) T h - cW T h)‖ ≤ ‖cR (Kg := Kg) T h - cW T h‖ * ‖ς‖ := by
  rw [norm_smul, mul_comm]
  exact mul_le_mul_of_nonneg_left (by simpa using norm_fst_le ς) (norm_nonneg _)

include hR4 in
lemma hg4RregT : Integrable (fun ς => ‖(sideRregT Hr hT h H.hA).g ς 0‖ ^ 4) PR := by
  unfold sideRregT
  refine affine_g4 _ continuous_const (continuous_aTeach h) continuous_snd (LReg_nonneg (Kg := Kg) Hr hT) (fun p => ?_)
    (integrable_const _) ?_ ?_
  · show ‖gReg (Kg := Kg) r T (-(p.1 • (cR T h - cW T h))) - gReg r T 0‖ ≤ _
    have := gReg_lip Hr hT (-(p.1 • (cR (Kg := Kg) T h - cW T h))) 0
    simpa using this
  · exact int4_of_lin (continuous_aTeach h) (norm_nonneg _) (aTeach_le h) hR4
  · exact int4_of_lin continuous_snd zero_le_one (fun ς => by simpa using norm_snd_le ς) hR4

include hR4 in
lemma growthRregT : FGrowth (sideRregT Hr hT h H.hA) PR := by
  unfold sideRregT
  refine FGrowth.affine _ continuous_const (continuous_aTeach h) continuous_snd measurable_const
    (by rw [map_unit]; exact growthReg H hT Hr) ?_ ?_
  · exact memLp_sq_of_int4 (continuous_aTeach h)
      (int4_of_lin (continuous_aTeach h) (norm_nonneg _) (aTeach_le h) hR4)
  · exact memLp_sq_of_int4 continuous_snd
      (int4_of_lin continuous_snd zero_le_one (fun ς => by simpa using norm_snd_le ς) hR4)

end RReg

/-! ### The conclusions -/

section Concl

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] [Nonempty ι] [Nonempty κ]
  [NeZero Kg] {ψ : ℝ → ℝ} {A κ' B₃' B₄' : ℝ} (H : PsiHyp ψ A κ' B₃' B₄') {T : ℝ} (hT : 0 < T) (h : 0 < Kg)
  (Q : Est.Consts ι κ) (PL : Measure (ℝ × EuclideanSpace ℝ (Fin Kg ⊕ Fin Kg))) [IsProbabilityMeasure PL]
  (h4 : Integrable (fun x : ℝ × EuclideanSpace ℝ (Fin Kg ⊕ Fin Kg) => x.1 ^ 4) PL)
  (hb4 : Integrable (fun x : ℝ × EuclideanSpace ℝ (Fin Kg ⊕ Fin Kg) => ‖x.2‖ ^ 4) PL)

include h4 hb4 in
/-- **`thm:ben-K` with sources on both sides and initial values: all conclusions** at every fixed point. -/
theorem ben_src_concl {lam : ℝ} (hlam : 0 < lam) (PR : Measure (ℝ × ℝ × ℝ)) [IsProbabilityMeasure PR]
    (hR4 : Integrable (fun ς : ℝ × ℝ × ℝ => ‖ς‖ ^ 4) PR)
    (HP : PopHyp Q (sideLsrc H hT hlam (Kg := Kg)) (sideRshift H hT hlam h) PL PR)
    (S : PopSol Q (sideLsrc H hT hlam (Kg := Kg)) (sideRshift H hT hlam h) PL PR)
    (w₀ : (ι → ℝ × EB) × (κ → ℝ × ℝ × ℝ)) : Concl (S.family HP w₀) PL PR :=
  S.concl HP (hg4Lsrc H hT hlam PL h4 hb4) (hg4Rshift H hT hlam h PR hR4) (growthLsrc H hT hlam PL h4 hb4)
    (growthRshift H hT hlam h PR hR4) w₀

include h4 hb4 in
/-- **Its fixed point is unique** (`cor:fp-unique`). -/
theorem ben_src_unique {lam : ℝ} (hlam : 0 < lam) (PR : Measure (ℝ × ℝ × ℝ)) [IsProbabilityMeasure PR]
    (hR4 : Integrable (fun ς : ℝ × ℝ × ℝ => ‖ς‖ ^ 4) PR)
    (HP : PopHyp Q (sideLsrc H hT hlam (Kg := Kg)) (sideRshift H hT hlam h) PL PR)
    (S S' : PopSol Q (sideLsrc H hT hlam (Kg := Kg)) (sideRshift H hT hlam h) PL PR) :
    S.QL = S'.QL ∧ S.QR = S'.QR ∧ S.tL = S'.tL ∧ S.tR = S'.tR :=
  S.unique S' HP (hg4Lsrc H hT hlam PL h4 hb4) (hg4Rshift H hT hlam h PR hR4)

variable {r : ℝ → ℝ} {Ar Mr B₃ B₄ : ℝ} (Hr : PsiHyp r Ar Mr B₃ B₄)
  (PR : Measure (ℝ × EuclideanSpace ℝ (Fin Kg ⊕ Fin Kg))) [IsProbabilityMeasure PR]
  (hR4 : Integrable (fun ς : ℝ × EuclideanSpace ℝ (Fin Kg ⊕ Fin Kg) => ‖ς‖ ^ 4) PR)

include h4 hb4 hR4 in
/-- **`thm:reg` at fixed `K` with sources on both sides and the teacher shift: all conclusions** at every fixed
point. -/
theorem reg_teach_src_concl
    (HP : PopHyp Q (sideLsrc H hT (one_div_pos.2 Hr.hA) (Kg := Kg)) (sideRregT Hr hT h H.hA) PL PR)
    (S : PopSol Q (sideLsrc H hT (one_div_pos.2 Hr.hA) (Kg := Kg)) (sideRregT Hr hT h H.hA) PL PR)
    (w₀ : (ι → ℝ × EB) × (κ → ℝ × EB)) : Concl (S.family HP w₀) PL PR :=
  S.concl HP (hg4Lsrc H hT _ PL h4 hb4) (hg4RregT Hr H hT h PR hR4) (growthLsrc H hT _ PL h4 hb4)
    (growthRregT Hr H hT h PR hR4) w₀

include h4 hb4 hR4 in
/-- **Its fixed point is unique** (`cor:fp-unique`). -/
theorem reg_teach_src_unique
    (HP : PopHyp Q (sideLsrc H hT (one_div_pos.2 Hr.hA) (Kg := Kg)) (sideRregT Hr hT h H.hA) PL PR)
    (S S' : PopSol Q (sideLsrc H hT (one_div_pos.2 Hr.hA) (Kg := Kg)) (sideRregT Hr hT h H.hA) PL PR) :
    S.QL = S'.QL ∧ S.QR = S'.QR ∧ S.tL = S'.tL ∧ S.tR = S'.tR :=
  S.unique S' HP (hg4Lsrc H hT _ PL h4 hb4) (hg4RregT Hr H hT h PR hR4)

end Concl

end FrozenCGMT.BENRow
