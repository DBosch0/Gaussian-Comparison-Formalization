/-
**`thm:obs-w2` and `cor:chaos` for BEN and `thm:reg` at fixed `K` with sources and the teacher shift.**

With the fourth moments of `BEN/SrcConcl`, every sequence of sizes satisfies `SeqHyp` for the row problems with sources
(`ben_src_seqHyp`, `reg_teach_src_seqHyp`), so every theorem of `W2/` applies. Stated explicitly:
* `ben_src_w2`, `reg_teach_src_w2`: `thm:obs-w2`(i), `W₂` convergence in probability of the empirical laws of
  (input, row) on both sides;
* `ben_src_rates`, `reg_teach_src_rates`: `thm:obs-w2`(iii);
`cor:chaos` (`W2/ChaosJoint`) is stated for row inputs in an inner product space; `ℝ × EB` is not one, so it is not
restated here.
The row inputs are `(ξ_i, b_i)` (label, `L`-source) and `(u₀, β_w, β_ρ)` or `(w*_j, b_j)`.
-/
import FrozenCGMT.BEN.SrcConcl

open MeasureTheory RealInnerProductSpace FrozenCGMT.Bridge Filter Topology WithLp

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

/-- Fourth moments of a pair from those of its components. -/
lemma prod_norm4 {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F] [MeasurableSpace E]
    [MeasurableSpace F] [OpensMeasurableSpace (E × F)] {P : Measure (E × F)} (hc : Continuous fun x : E × F => ‖x‖ ^ 4)
    (h1 : Integrable (fun x : E × F => ‖x.1‖ ^ 4) P) (h2 : Integrable (fun x : E × F => ‖x.2‖ ^ 4) P) :
    Integrable (fun x : E × F => ‖x‖ ^ 4) P := by
  refine Integrable.mono' (h1.add h2) hc.aestronglyMeasurable (Eventually.of_forall fun x => ?_)
  rw [norm_pow, norm_norm, Prod.norm_def]
  rcases le_total ‖x.1‖ ‖x.2‖ with h | h
  · rw [max_eq_right h]; have := pow_nonneg (norm_nonneg x.1) 4; simp only [Pi.add_apply]; linarith
  · rw [max_eq_left h]; have := pow_nonneg (norm_nonneg x.2) 4; simp only [Pi.add_apply]; linarith

/-- Second moments from fourth moments, for a probability measure. -/
lemma norm2_of_norm4 {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [OpensMeasurableSpace E] {P : Measure E}
    [IsProbabilityMeasure P] (hc : Continuous fun x : E => ‖x‖ ^ 2) (h : Integrable (fun x : E => ‖x‖ ^ 4) P) :
    Integrable (fun x : E => ‖x‖ ^ 2) P := by
  refine Integrable.mono' ((integrable_const 1).add h) hc.aestronglyMeasurable (Eventually.of_forall fun x => ?_)
  rw [norm_pow, norm_norm]
  simp only [Pi.add_apply]
  nlinarith [sq_nonneg (‖x‖ ^ 2 - 1), sq_nonneg ‖x‖]

section Seq

variable {a b : ℕ → Type} [∀ n, Fintype (a n)] [∀ n, Fintype (b n)] [∀ n, DecidableEq (a n)]
  [∀ n, DecidableEq (b n)] [∀ n, Nonempty (a n)] [∀ n, Nonempty (b n)] [NeZero Kg]
  {ψ : ℝ → ℝ} {A κ' B₃' B₄' : ℝ} (H : PsiHyp ψ A κ' B₃' B₄') {T : ℝ} (hT : 0 < T) (h : 0 < Kg)
  (PL : Measure (ℝ × EuclideanSpace ℝ (Fin Kg ⊕ Fin Kg))) [IsProbabilityMeasure PL]
  (h4 : Integrable (fun x : ℝ × EuclideanSpace ℝ (Fin Kg ⊕ Fin Kg) => x.1 ^ 4) PL)
  (hb4 : Integrable (fun x : ℝ × EuclideanSpace ℝ (Fin Kg ⊕ Fin Kg) => ‖x.2‖ ^ 4) PL)
  (hn : Tendsto (fun n => (Fintype.card (a n) : ℝ)) atTop atTop)

include h4 hb4 in
lemma inL4 : Integrable (fun x : ℝ × EB => ‖x‖ ^ 4) PL :=
  prod_norm4 (by fun_prop) (h4.congr (Eventually.of_forall fun x => by
    simp only [Real.norm_eq_abs]; exact ((by decide : Even 4).pow_abs x.1).symm)) hb4

section Ben

variable {lam : ℝ} (hlam : 0 < lam) {Q : Est.Consts (a 0) (b 0)} (PR : Measure (ℝ × ℝ × ℝ)) [IsProbabilityMeasure PR]
  (hR4 : Integrable (fun ς : ℝ × ℝ × ℝ => ‖ς‖ ^ 4) PR)
  (HP : PopHyp Q (sideLsrc H hT hlam (Kg := Kg)) (sideRshift H hT hlam h) PL PR)
  (S : PopSol Q (sideLsrc H hT hlam (Kg := Kg)) (sideRshift H hT hlam h) PL PR)
  (Qn : ∀ n, Est.Consts (a n) (b n)) (hs : ∀ n, SameScalars (Qn n) Q)

/-- The models of BEN with sources along a sequence of sizes. -/
noncomputable abbrev benSrcF (n : ℕ) := S.seqFam HP Qn hs ((0 : ℝ), (0 : EB)) ((0 : ℝ), (0 : ℝ), (0 : ℝ)) n

include h4 hb4 hR4 hn in
/-- **BEN with sources: every sequence of sizes satisfies `SeqHyp`**, so every theorem of `W2/` applies. -/
theorem ben_src_seqHyp : SeqHyp (benSrcF H hT h PL hlam PR HP S Qn hs) PL PR :=
  S.seqHyp HP (hg4Lsrc H hT hlam PL h4 hb4) (hg4Rshift H hT hlam h PR hR4) Qn hs _ _ hn

include h4 hb4 hR4 hn in
/-- **BEN with sources, `thm:obs-w2`(i)** on both sides. -/
theorem ben_src_w2 (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n => Pn (ι := a) (κ := b) (N := fun n => NC (a n) (b n) Ib) PL PR n {ω | ENNReal.ofReal ε ≤ W2.W2sq (empJ (benSrcF H hT h PL hlam PR HP S Qn hs) n ω)
      (jointLaw ((sideLsrc H hT hlam (Kg := Kg)).withT S.tL) S.QR PL)}) atTop (𝓝 0) ∧
    Tendsto (fun n => Pn (ι := a) (κ := b) (N := fun n => NC (a n) (b n) Ib) PL PR n {ω | ENNReal.ofReal ε ≤ W2.W2sq (empJR (benSrcF H hT h PL hlam PR HP S Qn hs) n ω)
      (jointLaw ((sideRshift H hT hlam h).withT S.tR) ((Qn 0).α • S.QL) PR)}) atTop (𝓝 0) :=
  have hS := ben_src_seqHyp H hT h PL h4 hb4 hn hlam PR hR4 HP S Qn hs
  ⟨seq_joint_w2 hS (inL4 PL h4 hb4) ε hε, seqR_joint_w2 hS hR4 ε hε⟩

include h4 hb4 hR4 in
/-- **BEN with sources, `thm:obs-w2`(iii)**: the rates, at every fixed point. -/
theorem ben_src_rates [Nonempty (a 0)] [Nonempty (b 0)] (w₀ : (a 0 → ℝ × EB) × (b 0 → ℝ × ℝ × ℝ)) :
    Rates (S.family HP w₀) PL PR :=
  (S.family HP w₀).rates PL PR (S.popFP HP w₀.1 w₀.2) (hg4Lsrc H hT hlam PL h4 hb4) (hg4Rshift H hT hlam h PR hR4)
    (inL4 PL h4 hb4) hR4

end Ben

section Reg

variable {r : ℝ → ℝ} {Ar Mr B₃ B₄ : ℝ} (Hr : PsiHyp r Ar Mr B₃ B₄) {Q : Est.Consts (a 0) (b 0)}
  (PR : Measure (ℝ × EuclideanSpace ℝ (Fin Kg ⊕ Fin Kg))) [IsProbabilityMeasure PR]
  (hR4 : Integrable (fun ς : ℝ × EuclideanSpace ℝ (Fin Kg ⊕ Fin Kg) => ‖ς‖ ^ 4) PR)
  (HP : PopHyp Q (sideLsrc H hT (one_div_pos.2 Hr.hA) (Kg := Kg)) (sideRregT Hr hT h H.hA) PL PR)
  (S : PopSol Q (sideLsrc H hT (one_div_pos.2 Hr.hA) (Kg := Kg)) (sideRregT Hr hT h H.hA) PL PR)
  (Qn : ∀ n, Est.Consts (a n) (b n)) (hs : ∀ n, SameScalars (Qn n) Q)

/-- The models of `thm:reg` with sources and the teacher shift along a sequence of sizes. -/
noncomputable abbrev regSrcF (n : ℕ) := S.seqFam HP Qn hs ((0 : ℝ), (0 : EB)) ((0 : ℝ), (0 : EB)) n

include h4 hb4 hR4 hn in
/-- **`thm:reg` with sources and the teacher shift: every sequence of sizes satisfies `SeqHyp`.** -/
theorem reg_teach_src_seqHyp : SeqHyp (regSrcF H hT h PL Hr PR HP S Qn hs) PL PR :=
  S.seqHyp HP (hg4Lsrc H hT _ PL h4 hb4) (hg4RregT Hr H hT h PR hR4) Qn hs _ _ hn

include h4 hb4 hR4 hn in
/-- **`thm:reg` with sources and the teacher shift, `thm:obs-w2`(i)** on both sides. -/
theorem reg_teach_src_w2 (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n => Pn (ι := a) (κ := b) (N := fun n => NC (a n) (b n) Ib) PL PR n {ω | ENNReal.ofReal ε ≤ W2.W2sq (empJ (regSrcF H hT h PL Hr PR HP S Qn hs) n ω)
      (jointLaw ((sideLsrc H hT (one_div_pos.2 Hr.hA) (Kg := Kg)).withT S.tL) S.QR PL)}) atTop (𝓝 0) ∧
    Tendsto (fun n => Pn (ι := a) (κ := b) (N := fun n => NC (a n) (b n) Ib) PL PR n {ω | ENNReal.ofReal ε ≤ W2.W2sq (empJR (regSrcF H hT h PL Hr PR HP S Qn hs) n ω)
      (jointLaw ((sideRregT Hr hT h H.hA).withT S.tR) ((Qn 0).α • S.QL) PR)}) atTop (𝓝 0) :=
  have hS := reg_teach_src_seqHyp H hT h PL h4 hb4 hn Hr PR hR4 HP S Qn hs
  ⟨seq_joint_w2 hS (inL4 PL h4 hb4) ε hε, seqR_joint_w2 hS hR4 ε hε⟩

include h4 hb4 hR4 in
/-- **`thm:reg` with sources and the teacher shift, `thm:obs-w2`(iii).** -/
theorem reg_teach_src_rates [Nonempty (a 0)] [Nonempty (b 0)] (w₀ : (a 0 → ℝ × EB) × (b 0 → ℝ × EB)) :
    Rates (S.family HP w₀) PL PR :=
  (S.family HP w₀).rates PL PR (S.popFP HP w₀.1 w₀.2) (hg4Lsrc H hT _ PL h4 hb4) (hg4RregT Hr H hT h PR hR4)
    (inL4 PL h4 hb4) hR4

end Reg

end Seq

end FrozenCGMT.BENRow
