/-
**`thm:ben-K` and the fixed-`K` part of `thm:reg`, all conclusions.**

* `ben_K_concl`, `reg_concl`: `Concl` (order parameters, row laws, value, `thm:obs`, `cor:obs-smooth`) at the population
  fixed point of the Galerkin BEN action, for `f^R = λ/2` and for a strongly convex `r`.
* `ben_K_unique`, `reg_unique`: the fixed point is unique (`cor:fp-unique`).
* `reg_seqHyp`, `ben_K_seqHyp`: sequences of sizes satisfy `SeqHyp`, so every theorem of `W2/` applies;
  `reg_w2` (`thm:obs-w2`(i)), `reg_w2_test`, `reg_w2_testR` (`thm:obs-w2`(ii)), `ben_K_rates`, `reg_rates`
  (`thm:obs-w2`(iii)), `reg_chaos`, `reg_chaos_aecont` (`cor:chaos`).
-/
import FrozenCGMT.BEN.Reg
import FrozenCGMT.W2.PopConcl
import FrozenCGMT.W2.PopRates

open MeasureTheory intervalIntegral RealInnerProductSpace Polynomial Matrix FrozenCGMT.Bridge Filter Topology WithLp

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

/-! ### Quadratic growth of the row functions -/

lemma one_add_sq_le (x : ℝ) : (1 + x) ^ 2 ≤ 2 * (x ^ 2 + 1) := by nlinarith [sq_nonneg (x - 1)]

lemma norm4 {P : Measure ℝ} (h : Integrable (fun ξ : ℝ => ξ ^ 4) P) : Integrable (fun ξ : ℝ => ‖ξ‖ ^ 4) P :=
  h.congr (Filter.Eventually.of_forall fun ξ => by
    simp only [Real.norm_eq_abs]; exact ((by decide : Even 4).pow_abs ξ).symm)

section Growth

variable {ψ : ℝ → ℝ} {A κ' B₃' B₄' : ℝ} (H : PsiHyp ψ A κ' B₃' B₄') {T lam : ℝ} (hT : 0 < T) (hlam : 0 < lam)

/-- The `L`-rows: `|f^L(y; ξ)| ≤ c(‖y‖² + 1 + ξ²)`. -/
theorem growthL (PL : Measure ℝ) [IsProbabilityMeasure PL] (h4 : Integrable (fun ξ : ℝ => ξ ^ 4) PL) :
    FGrowth (sideL H hT hlam (Kg := Kg)) PL := by
  obtain ⟨C1, h1⟩ := H.G_growth T (Sum.inr : Fin Kg → Ib)
  obtain ⟨C2, h2⟩ := H.G_growth T (Sum.inl : Fin Kg → Ib)
  set c : ℝ := ‖(cL T : EB)‖
  set D := |T| * (|C1| + |C2|)
  have hD : 0 ≤ D := by positivity
  have hc : 0 ≤ c := norm_nonneg _
  refine ⟨2 * D + c, by positivity, fun ξ => 1 + ξ ^ 2, ?_, fun ξ y => ?_⟩
  · refine (memLp_const 1).add ?_
    refine (memLp_two_iff_integrable_sq (continuous_id.pow 2).aestronglyMeasurable).2 ?_
    exact h4.congr (Filter.Eventually.of_forall fun ξ => by simp [← pow_mul])
  · have hy := norm_nonneg y
    have hb : ∀ C : ℝ, C * (1 + ‖y‖) ^ 2 ≤ |C| * (1 + ‖y‖) ^ 2 := fun C =>
      mul_le_mul_of_nonneg_right (le_abs_self C) (sq_nonneg _)
    have hG : |T * (G ψ (Phi T Sum.inr) (fun _ => (1:ℝ)) y - G ψ (Phi T Sum.inl) (fun _ => (1:ℝ)) y)| ≤
        D * (1 + ‖y‖) ^ 2 := by
      rw [abs_mul]
      have := (abs_sub (G ψ (Phi T Sum.inr) (fun _ => (1:ℝ)) y) (G ψ (Phi T Sum.inl) (fun _ => (1:ℝ)) y)).trans
        (add_le_add ((h1 y).trans (hb C1)) ((h2 y).trans (hb C2)))
      calc _ ≤ |T| * (|C1| * (1 + ‖y‖) ^ 2 + |C2| * (1 + ‖y‖) ^ 2) :=
            mul_le_mul_of_nonneg_left this (abs_nonneg _)
        _ = _ := by ring
    have hl : |ξ * ⟪(cL T : EB), y⟫| ≤ c * (‖y‖ ^ 2 + ξ ^ 2) := by
      rw [abs_mul]
      have hi := abs_real_inner_le_norm (cL T : EB) y
      calc |ξ| * |⟪(cL T : EB), y⟫| ≤ |ξ| * (c * ‖y‖) := mul_le_mul_of_nonneg_left hi (abs_nonneg _)
        _ = c * (|ξ| * ‖y‖) := by ring
        _ ≤ c * (‖y‖ ^ 2 + ξ ^ 2) := by
            refine mul_le_mul_of_nonneg_left ?_ hc
            nlinarith [sq_nonneg (|ξ| - ‖y‖), sq_abs ξ, abs_nonneg ξ, mul_nonneg (abs_nonneg ξ) hy]
    have hs := mul_le_mul_of_nonneg_left (one_add_sq_le ‖y‖) hD
    calc |(sideL H hT hlam (Kg := Kg)).f ξ y| ≤ _ := abs_add_le _ _
      _ ≤ D * (1 + ‖y‖) ^ 2 + c * (‖y‖ ^ 2 + ξ ^ 2) := add_le_add hG hl
      _ ≤ _ := by nlinarith [mul_nonneg hD (sq_nonneg ξ), mul_nonneg hc (sq_nonneg ξ)]

/-- A row function without input and of quadratic growth. -/
lemma growth_unit (F : RowSide Unit Ib) {C : ℝ} (h : ∀ y, |F.f () y| ≤ C * (1 + ‖y‖) ^ 2) :
    FGrowth F (Measure.dirac ()) := by
  refine ⟨2 * |C|, by positivity, fun _ => 1, memLp_const 1, fun ξ y => ?_⟩
  refine (h y).trans ?_
  have := mul_le_mul_of_nonneg_left (one_add_sq_le ‖y‖) (abs_nonneg C)
  have h2 := mul_le_mul_of_nonneg_right (le_abs_self C) (sq_nonneg (1 + ‖y‖))
  linarith

theorem growthR : FGrowth (sideR H hT hlam (Kg := Kg)) (Measure.dirac ()) := by
  refine growth_unit _ (C := ‖QR (Kg := Kg) lam T‖) fun y => ?_
  have hy := norm_nonneg y
  have h0 := norm_nonneg (QR (Kg := Kg) lam T)
  show |1 / 2 * ⟪QR lam T y, y⟫| ≤ _
  rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 1 / 2)]
  have h1 := (abs_real_inner_le_norm (QR lam T y) y).trans
    (mul_le_mul_of_nonneg_right ((QR lam T).le_opNorm y) hy)
  have h2 : ‖QR (Kg := Kg) lam T‖ * ‖y‖ * ‖y‖ ≤ ‖QR (Kg := Kg) lam T‖ * (1 + ‖y‖) ^ 2 := by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (by nlinarith) h0
  nlinarith [abs_nonneg ⟪QR (Kg := Kg) lam T y, y⟫]

theorem growthReg {r : ℝ → ℝ} {Ar Mr B₃ B₄ : ℝ} (Hr : PsiHyp r Ar Mr B₃ B₄) :
    FGrowth (sideRreg Hr T H.hA hT (Kg := Kg)) (Measure.dirac ()) := by
  obtain ⟨C, hC⟩ := Hr.f2_growth T (cPsi (Kg := Kg) T) (cPhin T)
  refine growth_unit _ (C := C + ‖Mop (Kg := Kg) (Mbig 0 T)‖) fun y => ?_
  have hy := norm_nonneg y
  have h0 := norm_nonneg (Mop (Kg := Kg) (Mbig 0 T))
  have hq : |1 / 2 * ⟪Mop (Mbig 0 T) y, y⟫| ≤ ‖Mop (Kg := Kg) (Mbig 0 T)‖ * (1 + ‖y‖) ^ 2 := by
    rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 1 / 2)]
    have h1 := (abs_real_inner_le_norm (Mop (Mbig 0 T) y) y).trans
      (mul_le_mul_of_nonneg_right ((Mop (Mbig 0 T)).le_opNorm y) hy)
    have h2 : ‖Mop (Kg := Kg) (Mbig 0 T)‖ * ‖y‖ * ‖y‖ ≤ ‖Mop (Kg := Kg) (Mbig 0 T)‖ * (1 + ‖y‖) ^ 2 := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (by nlinarith) h0
    nlinarith [abs_nonneg ⟪Mop (Kg := Kg) (Mbig 0 T) y, y⟫]
  calc |(sideRreg Hr T H.hA hT (Kg := Kg)).f () y| ≤ _ := abs_add_le _ _
    _ ≤ C * (1 + ‖y‖) ^ 2 + ‖Mop (Kg := Kg) (Mbig 0 T)‖ * (1 + ‖y‖) ^ 2 := add_le_add (hC y) hq
    _ = _ := by ring

end Growth

/-! ### `thm:ben-K` -/

section BenK

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] [Nonempty ι] [Nonempty κ]
  [NeZero Kg] {ψ : ℝ → ℝ} {A κ' B₃' B₄' : ℝ} (H : PsiHyp ψ A κ' B₃' B₄') {T lam : ℝ} (hT : 0 < T)
  (hlam : 0 < lam) (Q : Est.Consts ι κ) (hμ : Q.μ = min lam (1 / A)) (h3 : c3L T B₃' (Kg := Kg) ≤ Q.c₃)
  (h4 : c4L T B₄' (Kg := Kg) ≤ Q.c₄) (hQ : RowData.QOk Q) (PL : Measure ℝ) [IsProbabilityMeasure PL]
  (h2 : Integrable (fun ξ : ℝ => ξ ^ 2) PL) (hm4 : Integrable (fun ξ : ℝ => ξ ^ 4) PL)

include hm4

/-- **`thm:ben-K`**: the order parameters, the row laws and the value (and `thm:obs`, `cor:obs-smooth`) at every
population fixed point of the Galerkin BEN action. -/
theorem ben_K_concl
    (S : PopSol Q (sideL H hT hlam (Kg := Kg)) (sideR H hT hlam (Kg := Kg)) PL (Measure.dirac ()))
    (w₀ : (ι → ℝ) × (κ → Unit)) :
    Concl (S.family (popHyp H hT hlam Q hμ h3 h4 hQ PL h2) w₀) PL (Measure.dirac ()) :=
  S.concl _ (hg4L H hT hlam PL hm4) (hg4R H hT hlam) (growthL H hT hlam PL hm4) (growthR H hT hlam) w₀

include hμ h3 h4 hQ h2

/-- **The fixed point of the Galerkin BEN action is unique** (`cor:fp-unique`). -/
theorem ben_K_unique
    (S S' : PopSol Q (sideL H hT hlam (Kg := Kg)) (sideR H hT hlam (Kg := Kg)) PL (Measure.dirac ())) :
    S.QL = S'.QL ∧ S.QR = S'.QR ∧ S.tL = S'.tL ∧ S.tR = S'.tR :=
  S.unique S' (popHyp H hT hlam Q hμ h3 h4 hQ PL h2) (hg4L H hT hlam PL hm4) (hg4R H hT hlam)

omit hμ h3 h4 hQ h2 in
/-- **`thm:obs-w2`(iii) for the Galerkin BEN action.** -/
theorem ben_K_rates
    (S : PopSol Q (sideL H hT hlam (Kg := Kg)) (sideR H hT hlam (Kg := Kg)) PL (Measure.dirac ()))
    (HP : PopHyp Q (sideL H hT hlam (Kg := Kg)) (sideR H hT hlam (Kg := Kg)) PL (Measure.dirac ()))
    (w₀ : (ι → ℝ) × (κ → Unit)) : Rates (S.family HP w₀) PL (Measure.dirac ()) :=
  (S.family HP w₀).rates PL (Measure.dirac ()) (S.popFP HP w₀.1 w₀.2) (hg4L H hT hlam PL hm4) (hg4R H hT hlam)
    (norm4 hm4) (integrable_const (‖(():Unit)‖ ^ 4))

omit hμ h3 h4 hQ h2 in
/-- **Every sequence of sizes satisfies `SeqHyp`**, so all the theorems of `W2/` apply to the Galerkin BEN action. -/
theorem ben_K_seqHyp {a b : ℕ → Type} [∀ n, Fintype (a n)] [∀ n, Fintype (b n)] [∀ n, DecidableEq (a n)]
    [∀ n, DecidableEq (b n)] [∀ n, Nonempty (a n)] [∀ n, Nonempty (b n)]
    (S : PopSol Q (sideL H hT hlam (Kg := Kg)) (sideR H hT hlam (Kg := Kg)) PL (Measure.dirac ()))
    (HP : PopHyp Q (sideL H hT hlam (Kg := Kg)) (sideR H hT hlam (Kg := Kg)) PL (Measure.dirac ()))
    (Qn : ∀ n, Est.Consts (a n) (b n)) (hs : ∀ n, SameScalars (Qn n) Q)
    (hn : Tendsto (fun n => (Fintype.card (a n) : ℝ)) atTop atTop) :
    SeqHyp (S.seqFam HP Qn hs (0:ℝ) ()) PL (Measure.dirac ()) :=
  S.seqHyp HP (hg4L H hT hlam PL hm4) (hg4R H hT hlam) Qn hs 0 () hn

end BenK

/-! ### `thm:reg` at fixed `K` -/

section Reg

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] [Nonempty ι] [Nonempty κ]
  [NeZero Kg] {r : ℝ → ℝ} {Ar Mr B₃ B₄ : ℝ} (Hr : PsiHyp r Ar Mr B₃ B₄) (T : ℝ)
  {ψ : ℝ → ℝ} {A κ' B₃' B₄' : ℝ} (H : PsiHyp ψ A κ' B₃' B₄') (hT : 0 < T)

/-- The conditions on the constants in `thm:reg`. -/
structure RegConsts (Hr : PsiHyp r Ar Mr B₃ B₄) (H : PsiHyp ψ A κ' B₃' B₄') (T : ℝ) (Kg : ℕ)
    (Q : Est.Consts ι κ) : Prop where
  hμ : Q.μ = min (1 / Ar) (1 / A)
  h3L : c3L T B₃' (Kg := Kg) ≤ Q.c₃
  h4L : c4L T B₄' (Kg := Kg) ≤ Q.c₄
  h3R : c3R (Kg := Kg) T B₃ ≤ Q.c₃
  h4R : c4R (Kg := Kg) T B₄ ≤ Q.c₄
  hQ : RowData.QOk Q

/-- The fixed points of `thm:reg`. -/
abbrev RegSol (Q : Est.Consts ι κ) (PL : Measure ℝ) : Type _ :=
  PopSol Q (sideL H hT Hr.inv_pos (Kg := Kg)) (sideRreg Hr T H.hA hT (Kg := Kg)) PL (Measure.dirac ())

variable {T}

theorem RegConsts.pop {Q : Est.Consts ι κ} (hC : RegConsts Hr H T Kg Q) (PL : Measure ℝ)
    [IsProbabilityMeasure PL] (h2 : Integrable (fun ξ : ℝ => ξ ^ 2) PL) :
    PopHyp Q (sideL H hT Hr.inv_pos (Kg := Kg)) (sideRreg Hr T H.hA hT (Kg := Kg)) PL (Measure.dirac ()) :=
  popHypReg Hr T H hT Q hC.hμ hC.h3L hC.h4L hC.h3R hC.h4R hC.hQ PL h2

lemma hg4Rreg : Integrable (fun ς : Unit => ‖(sideRreg Hr T H.hA hT (Kg := Kg)).g ς 0‖ ^ 4)
    (Measure.dirac ()) := integrable_const (‖gReg (Kg := Kg) r T 0‖ ^ 4)

variable {Q : Est.Consts ι κ} (hC : RegConsts Hr H T Kg Q) (PL : Measure ℝ) [IsProbabilityMeasure PL]
  (h2 : Integrable (fun ξ : ℝ => ξ ^ 2) PL) (hm4 : Integrable (fun ξ : ℝ => ξ ^ 4) PL)

/-- **`thm:reg` at fixed `K`**: `thm:main` (values), `cor:rowlaw`, `thm:obs`, `cor:obs-smooth`. -/
theorem reg_concl (S : RegSol (Kg := Kg) Hr T H hT Q PL) (hm4 : Integrable (fun ξ : ℝ => ξ ^ 4) PL)
    (w₀ : (ι → ℝ) × (κ → Unit)) : Concl (S.family (hC.pop Hr H hT PL h2) w₀) PL (Measure.dirac ()) :=
  S.concl _ (hg4L H hT Hr.inv_pos PL hm4) (hg4Rreg Hr H hT) (growthL H hT Hr.inv_pos PL hm4)
    (growthReg H hT Hr) w₀

/-- **`thm:reg`, `thm:obs-w2`(iii)**: the rates. -/
theorem reg_rates (S : RegSol (Kg := Kg) Hr T H hT Q PL) (hm4 : Integrable (fun ξ : ℝ => ξ ^ 4) PL)
    (w₀ : (ι → ℝ) × (κ → Unit)) : Rates (S.family (hC.pop Hr H hT PL h2) w₀) PL (Measure.dirac ()) :=
  (S.family (hC.pop Hr H hT PL h2) w₀).rates PL (Measure.dirac ()) (S.popFP _ w₀.1 w₀.2)
    (hg4L H hT Hr.inv_pos PL hm4) (hg4Rreg Hr H hT) (norm4 hm4) (integrable_const (‖(():Unit)‖ ^ 4))

include hC h2 in
/-- **The fixed point of `thm:reg` is unique.** -/
theorem reg_unique (S S' : RegSol (Kg := Kg) Hr T H hT Q PL) (hm4 : Integrable (fun ξ : ℝ => ξ ^ 4) PL) :
    S.QL = S'.QL ∧ S.QR = S'.QR ∧ S.tL = S'.tL ∧ S.tR = S'.tR :=
  S.unique S' (hC.pop Hr H hT PL h2) (hg4L H hT Hr.inv_pos PL hm4) (hg4Rreg Hr H hT)

variable {a b : ℕ → Type} [∀ n, Fintype (a n)] [∀ n, Fintype (b n)] [∀ n, DecidableEq (a n)]
  [∀ n, DecidableEq (b n)] [∀ n, Nonempty (a n)] [∀ n, Nonempty (b n)]
  (S : RegSol (Kg := Kg) Hr T H hT Q PL) (Qn : ∀ n, Est.Consts (a n) (b n)) (hs : ∀ n, SameScalars (Qn n) Q)
  (hn : Tendsto (fun n => (Fintype.card (a n) : ℝ)) atTop atTop)

/-- The models of `thm:reg` along a sequence of sizes, at one fixed point. -/
noncomputable abbrev regF (n : ℕ) := S.seqFam (hC.pop Hr H hT PL h2) Qn hs (0:ℝ) () n

include hm4 hn in
/-- **`thm:reg`: every sequence of sizes satisfies `SeqHyp`**, so all the theorems of `W2/` apply. -/
theorem reg_seqHyp : SeqHyp (regF Hr H hT hC PL h2 S Qn hs) PL (Measure.dirac ()) :=
  S.seqHyp (hC.pop Hr H hT PL h2) (hg4L H hT Hr.inv_pos PL hm4) (hg4Rreg Hr H hT) Qn hs 0 () hn

include hm4 hn in
/-- **`thm:reg`, `thm:obs-w2`(i)**: the empirical laws of (input, row) converge in `W₂`, in probability. -/
theorem reg_w2 (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n => Pn (ι := a) (κ := b) (N := fun n => NC (a n) (b n) Ib) PL (Measure.dirac ()) n
      {ω | ENNReal.ofReal ε ≤ W2.W2sq
      (empJ (regF Hr H hT hC PL h2 S Qn hs) n ω)
      (jointLaw ((sideL H hT Hr.inv_pos (Kg := Kg)).withT S.tL) S.QR PL)}) atTop (𝓝 0) ∧
    Tendsto (fun n => Pn (ι := a) (κ := b) (N := fun n => NC (a n) (b n) Ib) PL (Measure.dirac ()) n
      {ω | ENNReal.ofReal ε ≤ W2.W2sq
      (empJR (regF Hr H hT hC PL h2 S Qn hs) n ω)
      (jointLaw ((sideRreg Hr T H.hA hT (Kg := Kg)).withT S.tR) ((Qn 0).α • S.QL) (Measure.dirac ()))})
      atTop (𝓝 0) :=
  have hS := reg_seqHyp Hr H hT hC PL h2 hm4 S Qn hs hn
  ⟨seq_joint_w2 hS (norm4 hm4) ε hε,
    seqR_joint_w2 hS (integrable_const (‖(():Unit)‖ ^ 4)) ε hε⟩

include hm4 hn in
/-- **`thm:reg`, `thm:obs-w2`(ii)** for the `L`-rows: convergence in probability for bounded a.e.-continuous and for
continuous quadratically growing test functions of (label, row). -/
theorem reg_w2_test :
    (∀ (f : ℝ × EB → ℝ) (M : ℝ), Measurable f → (∀ q, |f q| ≤ M) →
      (∀ᵐ q ∂(jointLaw ((sideL H hT Hr.inv_pos (Kg := Kg)).withT S.tL) S.QR PL), ContinuousAt f q) →
      W2.ConvP (Pn PL (Measure.dirac ())) (empJ (regF Hr H hT hC PL h2 S Qn hs))
        (jointLaw ((sideL H hT Hr.inv_pos (Kg := Kg)).withT S.tL) S.QR PL) f) ∧
    (∀ (f : ℝ × EB → ℝ) (C : ℝ), Continuous f → 0 ≤ C →
      (∀ q, |f q| ≤ C * (1 + ‖q.1‖ ^ 2 + ‖q.2‖ ^ 2)) →
      W2.ConvP (Pn PL (Measure.dirac ())) (empJ (regF Hr H hT hC PL h2 S Qn hs))
        (jointLaw ((sideL H hT Hr.inv_pos (Kg := Kg)).withT S.tL) S.QR PL) f) :=
  have h := seq_joint_weak (reg_seqHyp Hr H hT hC PL h2 hm4 S Qn hs hn)
  ⟨h.1, h.2 (norm4 hm4)⟩

include hm4 hn in
/-- **`thm:reg`, `cor:chaos`**: finitely many (input, row) pairs of both sides are asymptotically independent with
the laws of the decoupled problem, weakly and against continuous `Φ = o(‖x‖²)`. -/
theorem reg_chaos {m m' : ℕ} (e : ∀ n, Fin m → a n) (he : ∀ n, Function.Injective (e n))
    (e' : ∀ n, Fin m' → b n) (he' : ∀ n, Function.Injective (e' n))
    (Φ : WithLp 2 ((PiLp 2 fun _ : Fin m => WithLp 2 (ℝ × EB)) ×
      (PiLp 2 fun _ : Fin m' => WithLp 2 (Unit × EB))) → ℝ)
    (hΦ : Continuous Φ) (hsq : ∀ ε > 0, ∃ C, ∀ x, |Φ x| ≤ C + ε * ‖x‖ ^ 2) :
    Tendsto (fun n => ∫ ω, Φ (toLp 2 (toLp 2 fun j => pairv (regF Hr H hT hC PL h2 S Qn hs) n ω (e n j),
        toLp 2 fun k => pairvR (regF Hr H hT hC PL h2 S Qn hs) n ω (e' n k)))
        ∂(Pn (ι := a) (κ := b) (N := fun n => NC (a n) (b n) Ib) PL (Measure.dirac ()) n))
      atTop (𝓝 (∫ x, Φ x ∂(W2.pi2Law (jlawE ((sideL H hT Hr.inv_pos (Kg := Kg)).withT S.tL) S.QR PL)
        (jlawER ((sideRreg Hr T H.hA hT (Kg := Kg)).withT S.tR) ((Qn 0).α • S.QL) (Measure.dirac ())) m m'))) :=
  seq_chaosJLR_subquad (reg_seqHyp Hr H hT hC PL h2 hm4 S Qn hs hn)
    (by simpa [Real.norm_eq_abs, sq_abs] using h2) (integrable_const (‖(():Unit)‖ ^ 2)) e he e' he' Φ hΦ hsq

include hm4 hn in
/-- **`thm:reg`, `thm:obs-w2`(ii)** for the `R`-rows. -/
theorem reg_w2_testR :
    (∀ (f : Unit × EB → ℝ) (M : ℝ), Measurable f → (∀ q, |f q| ≤ M) →
      (∀ᵐ q ∂(jointLaw ((sideRreg Hr T H.hA hT (Kg := Kg)).withT S.tR) ((Qn 0).α • S.QL) (Measure.dirac ())),
        ContinuousAt f q) →
      W2.ConvP (Pn PL (Measure.dirac ())) (empJR (regF Hr H hT hC PL h2 S Qn hs))
        (jointLaw ((sideRreg Hr T H.hA hT (Kg := Kg)).withT S.tR) ((Qn 0).α • S.QL) (Measure.dirac ())) f) ∧
    (∀ (f : Unit × EB → ℝ) (C : ℝ), Continuous f → 0 ≤ C →
      (∀ q, |f q| ≤ C * (1 + ‖q.1‖ ^ 2 + ‖q.2‖ ^ 2)) →
      W2.ConvP (Pn PL (Measure.dirac ())) (empJR (regF Hr H hT hC PL h2 S Qn hs))
        (jointLaw ((sideRreg Hr T H.hA hT (Kg := Kg)).withT S.tR) ((Qn 0).α • S.QL) (Measure.dirac ())) f) :=
  have h := seqR_joint_weak (reg_seqHyp Hr H hT hC PL h2 hm4 S Qn hs hn)
  ⟨h.1, h.2 (integrable_const (‖(():Unit)‖ ^ 4))⟩

include hm4 hn in
/-- **`thm:reg`, `cor:chaos`** against bounded almost everywhere continuous `Φ`. -/
theorem reg_chaos_aecont {m m' : ℕ} (e : ∀ n, Fin m → a n) (he : ∀ n, Function.Injective (e n))
    (e' : ∀ n, Fin m' → b n) (he' : ∀ n, Function.Injective (e' n))
    (Φ : WithLp 2 ((PiLp 2 fun _ : Fin m => WithLp 2 (ℝ × EB)) ×
      (PiLp 2 fun _ : Fin m' => WithLp 2 (Unit × EB))) → ℝ)
    (hΦm : Measurable Φ) {M : ℝ} (hM : ∀ x, |Φ x| ≤ M)
    (hc : ∀ᵐ x ∂(W2.pi2Law (jlawE ((sideL H hT Hr.inv_pos (Kg := Kg)).withT S.tL) S.QR PL)
      (jlawER ((sideRreg Hr T H.hA hT (Kg := Kg)).withT S.tR) ((Qn 0).α • S.QL) (Measure.dirac ())) m m'),
      ContinuousAt Φ x) :
    Tendsto (fun n => ∫ ω, Φ (toLp 2 (toLp 2 fun j => pairv (regF Hr H hT hC PL h2 S Qn hs) n ω (e n j),
        toLp 2 fun k => pairvR (regF Hr H hT hC PL h2 S Qn hs) n ω (e' n k)))
        ∂(Pn (ι := a) (κ := b) (N := fun n => NC (a n) (b n) Ib) PL (Measure.dirac ()) n))
      atTop (𝓝 (∫ x, Φ x ∂(W2.pi2Law (jlawE ((sideL H hT Hr.inv_pos (Kg := Kg)).withT S.tL) S.QR PL)
        (jlawER ((sideRreg Hr T H.hA hT (Kg := Kg)).withT S.tR) ((Qn 0).α • S.QL) (Measure.dirac ())) m m'))) :=
  seq_chaosJLR_aecont (reg_seqHyp Hr H hT hC PL h2 hm4 S Qn hs hn) e he e' he' Φ hΦm hM hc

end Reg

end FrozenCGMT.BENRow
