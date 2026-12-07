/-
**`cor:chaos` for BEN and `thm:reg` at fixed `K` with sources and the teacher shift.**

`W2/ChaosJoint` needs row inputs in a Euclidean space. The inputs `(ξ, b) ∈ ℝ × ℝ^{2K}`, `(u₀, β_w, β_ρ) ∈ ℝ³` and
`(w*, b) ∈ ℝ × ℝ^{2K}` of `BEN/Shift`, `BEN/RegShift` carry the sup norm on products. Here the same row problems are
written with Euclidean inputs (`W2/Reindex`): `sideLsrcE`, `sideRshiftE`, `sideRregTE`. For them:
* `ben_srcE_popHyp`, `reg_teach_srcE_popHyp`: the population hypotheses, from `ben_src_popHyp`, `reg_teach_src_popHyp`;
* `ben_srcE_concl`, `reg_teach_srcE_concl`: `thm:main`, `cor:rowlaw`, `thm:obs`, `cor:obs-smooth` at every fixed point;
* `ben_srcE_seqHyp`, `reg_teach_srcE_seqHyp`: `SeqHyp` along every sequence of sizes;
* `ben_srcE_chaos`, `reg_teach_srcE_chaos` (`Φ = o(‖x‖²)` continuous) and `*_chaos_aecont` (bounded, continuous a.e.):
  `cor:chaos` jointly for `L`- and `R`-rows, with the row inputs.
Fourth moments of the row inputs are assumed.
-/
import FrozenCGMT.BEN.SrcW2
import FrozenCGMT.W2.Reindex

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
local notation "WB" => WithLp 2 (ℝ × EuclideanSpace ℝ (Fin Kg ⊕ Fin Kg))
local notation "E3" => EuclideanSpace ℝ (Fin 3)

/-! ### Euclidean inputs -/

lemma continuous_ofLpB : Continuous (ofLp : WB → ℝ × EB) := WithLp.prod_continuous_ofLp 2 _ _

/-- `ℝ³` with the Euclidean norm, read as `(u₀, β_w, β_ρ)`. -/
def e3 (x : E3) : ℝ × ℝ × ℝ := (x.ofLp 0, x.ofLp 1, x.ofLp 2)

lemma continuous_e3 : Continuous e3 := by
  unfold e3
  have := PiLp.continuous_ofLp 2 (fun _ : Fin 3 => ℝ)
  fun_prop

lemma norm_e3_le (x : E3) : ‖e3 x‖ ≤ ‖x‖ := by
  unfold e3
  refine norm_prod_le_iff.2 ⟨PiLp.norm_apply_le x 0, norm_prod_le_iff.2 ⟨PiLp.norm_apply_le x 1,
    PiLp.norm_apply_le x 2⟩⟩

lemma norm_fstB_le (x : WB) : ‖(ofLp x).1‖ ≤ ‖x‖ := by
  have h := WithLp.prod_norm_sq_eq_of_L2 x
  have : ‖(ofLp x).1‖ ^ 2 ≤ ‖x‖ ^ 2 := by rw [h]; exact le_add_of_nonneg_right (sq_nonneg _)
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 this

lemma norm_sndB_le (x : WB) : ‖(ofLp x).2‖ ≤ ‖x‖ := by
  have h := WithLp.prod_norm_sq_eq_of_L2 x
  have : ‖(ofLp x).2‖ ^ 2 ≤ ‖x‖ ^ 2 := by rw [h]; exact le_add_of_nonneg_left (sq_nonneg _)
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 this

lemma norm_ofLpB_le (x : WB) : ‖ofLp x‖ ≤ ‖x‖ := norm_prod_le_iff.2 ⟨norm_fstB_le x, norm_sndB_le x⟩

/-- Moments of `u` under `P.map e` from moments of `‖x‖` under `P`, when `‖u(e x)‖ ≤ ‖x‖`. -/
lemma int_map_le {Ω Ω' E : Type*} [NormedAddCommGroup Ω] [MeasurableSpace Ω] [OpensMeasurableSpace Ω]
    [TopologicalSpace Ω'] [MeasurableSpace Ω'] [BorelSpace Ω'] [NormedAddCommGroup E]
    {P : Measure Ω} {e : Ω → Ω'} (he : Continuous e) {u : Ω' → E} (hu : Continuous u)
    (hb : ∀ x, ‖u (e x)‖ ≤ ‖x‖) (k : ℕ) (h : Integrable (fun x => ‖x‖ ^ k) P) :
    Integrable (fun y => ‖u y‖ ^ k) (P.map e) := by
  refine (integrable_map_measure (hu.norm.pow k).aestronglyMeasurable he.measurable.aemeasurable).2 ?_
  refine Integrable.mono' h ((hu.comp he).norm.pow k).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
  simp only [Function.comp, Pi.pow_apply, norm_pow, norm_norm]
  exact pow_le_pow_left₀ (norm_nonneg _) (hb x) k

lemma real_pow_even (x : ℝ) (k : ℕ) (hk : Even k) : ‖x‖ ^ k = x ^ k := by
  rw [Real.norm_eq_abs, hk.pow_abs]

section Sides

variable {ψ : ℝ → ℝ} {A κ' B₃' B₄' : ℝ} (H : PsiHyp ψ A κ' B₃' B₄') {T lam : ℝ} (hT : 0 < T) (hlam : 0 < lam)
  (h : 0 < Kg)

/-- **The `L`-row side with sources, Euclidean input** `(ξ, b) ∈ ℝ ×₂ ℝ^{2K}`. -/
noncomputable def sideLsrcE : RowSide WB Ib := (sideLsrc H hT hlam (Kg := Kg)).reindex ofLp continuous_ofLpB

/-- **The BEN `R`-row side with initial value and sources, Euclidean input** `(u₀, β_w, β_ρ) ∈ ℝ³`. -/
noncomputable def sideRshiftE : RowSide E3 Ib := (sideRshift H hT hlam h).reindex e3 continuous_e3

variable {r : ℝ → ℝ} {Ar Mr B₃ B₄ : ℝ} (Hr : PsiHyp r Ar Mr B₃ B₄)

/-- **The `thm:reg` `R`-row side with the teacher shift and sources, Euclidean input** `(w*, b) ∈ ℝ ×₂ ℝ^{2K}`. -/
noncomputable def sideRregTE (hA : 0 < A) : RowSide WB Ib :=
  (sideRregT Hr hT h hA).reindex ofLp continuous_ofLpB

end Sides

/-! ### Population hypotheses, moments, growth -/

section Hyp

variable {ψ : ℝ → ℝ} {A κ' B₃' B₄' : ℝ} (H : PsiHyp ψ A κ' B₃' B₄') {T : ℝ} (hT : 0 < T) (h : 0 < Kg)
  (PL : Measure (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin Kg ⊕ Fin Kg)))) [IsProbabilityMeasure PL]

lemma mapL_fst (k : ℕ) (hk : Even k) (hL : Integrable (fun x => ‖x‖ ^ k) PL) :
    Integrable (fun x : ℝ × EB => x.1 ^ k) (PL.map ofLp) :=
  (int_map_le continuous_ofLpB continuous_fst (fun x => norm_fstB_le x) k hL).congr
    (Eventually.of_forall fun x => real_pow_even _ k hk)

lemma mapL_snd (k : ℕ) (hL : Integrable (fun x => ‖x‖ ^ k) PL) :
    Integrable (fun x : ℝ × EB => ‖x.2‖ ^ k) (PL.map ofLp) :=
  int_map_le continuous_ofLpB continuous_snd (fun x => norm_sndB_le x) k hL

lemma mapB (PR : Measure (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin Kg ⊕ Fin Kg)))) (k : ℕ)
    (hR : Integrable (fun x => ‖x‖ ^ k) PR) : Integrable (fun x : ℝ × EB => ‖x‖ ^ k) (PR.map ofLp) :=
  int_map_le continuous_ofLpB continuous_id (fun x => norm_ofLpB_le x) k hR

lemma map3 (PR : Measure E3) (k : ℕ) (hR : Integrable (fun x => ‖x‖ ^ k) PR) :
    Integrable (fun x : ℝ × ℝ × ℝ => ‖x‖ ^ k) (PR.map e3) :=
  int_map_le continuous_e3 continuous_id norm_e3_le k hR

variable {lam : ℝ} (hlam : 0 < lam) (PR : Measure E3) [IsProbabilityMeasure PR]

/-- **The population hypotheses for BEN with sources, Euclidean inputs** (`prop:ben-bd`). -/
theorem ben_srcE_popHyp {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {B₃ B₄ : ℝ} (H' : PsiHyp ψ A κ' B₃ B₄) (Q : Est.Consts ι κ) (hμ : Q.μ = min lam (1 / A))
    (h3 : c3L T B₃ (Kg := Kg) ≤ Q.c₃) (h4 : c4L T B₄ (Kg := Kg) ≤ Q.c₄) (hQ : RowData.QOk Q)
    (hL2 : Integrable (fun x => ‖x‖ ^ 2) PL) (hR2 : Integrable (fun x => ‖x‖ ^ 2) PR) :
    PopHyp Q (sideLsrcE H' hT hlam (Kg := Kg)) (sideRshiftE H' hT hlam h) PL PR :=
  (ben_src_popHyp H' hT hlam h Q hμ h3 h4 hQ (PL.map ofLp) (mapL_fst PL 2 even_two hL2) (mapL_snd PL 2 hL2)
    (PR.map e3) (map3 PR 2 hR2)).reindex continuous_ofLpB continuous_e3

variable (hL4 : Integrable (fun x => ‖x‖ ^ 4) PL) (hR4 : Integrable (fun x => ‖x‖ ^ 4) PR)

include hL4 in
lemma hg4LsrcE : Integrable (fun x => ‖(sideLsrcE H hT hlam (Kg := Kg)).g x 0‖ ^ 4) PL :=
  reindex_int continuous_ofLpB 4
    (hg4Lsrc H hT hlam (PL.map ofLp) (mapL_fst PL 4 (by decide) hL4) (mapL_snd PL 4 hL4))

include hL4 in
lemma growthLsrcE : FGrowth (sideLsrcE H hT hlam (Kg := Kg)) PL :=
  FGrowth.reindex continuous_ofLpB
    (growthLsrc H hT hlam (PL.map ofLp) (mapL_fst PL 4 (by decide) hL4) (mapL_snd PL 4 hL4))

include hR4 in
lemma hg4RshiftE : Integrable (fun x => ‖(sideRshiftE H hT hlam h).g x 0‖ ^ 4) PR :=
  reindex_int continuous_e3 4 (hg4Rshift H hT hlam h (PR.map e3) (map3 PR 4 hR4))

include hR4 in
lemma growthRshiftE : FGrowth (sideRshiftE H hT hlam h) PR :=
  FGrowth.reindex continuous_e3 (growthRshift H hT hlam h (PR.map e3) (map3 PR 4 hR4))

end Hyp

section HypReg

variable {ψ : ℝ → ℝ} {A κ' B₃' B₄' : ℝ} (H : PsiHyp ψ A κ' B₃' B₄') {T : ℝ} (hT : 0 < T) (h : 0 < Kg)
  {r : ℝ → ℝ} {Ar Mr B₃ B₄ : ℝ} (Hr : PsiHyp r Ar Mr B₃ B₄)
  (PL : Measure (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin Kg ⊕ Fin Kg)))) [IsProbabilityMeasure PL]
  (PR : Measure (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin Kg ⊕ Fin Kg)))) [IsProbabilityMeasure PR]

/-- **The population hypotheses for `thm:reg` with sources and the teacher shift, Euclidean inputs**
(`prop:reg-bd`). -/
theorem reg_teach_srcE_popHyp {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (Q : Est.Consts ι κ) (hμ : Q.μ = min (1 / Ar) (1 / A))
    (h3L : c3L T B₃' (Kg := Kg) ≤ Q.c₃) (h4L : c4L T B₄' (Kg := Kg) ≤ Q.c₄)
    (h3R : c3R (Kg := Kg) T B₃ ≤ Q.c₃) (h4R : c4R (Kg := Kg) T B₄ ≤ Q.c₄) (hQ : RowData.QOk Q)
    (hL2 : Integrable (fun x => ‖x‖ ^ 2) PL) (hR2 : Integrable (fun x => ‖x‖ ^ 2) PR) :
    PopHyp Q (sideLsrcE H hT (one_div_pos.2 Hr.hA) (Kg := Kg)) (sideRregTE hT h Hr H.hA) PL PR :=
  (reg_teach_src_popHyp Hr hT h H Q hμ h3L h4L h3R h4R hQ (PL.map ofLp) (mapL_fst PL 2 even_two hL2)
    (mapL_snd PL 2 hL2) (PR.map ofLp) (mapB PR 2 hR2)).reindex continuous_ofLpB continuous_ofLpB

variable (hR4 : Integrable (fun x => ‖x‖ ^ 4) PR)

include hR4 in
lemma hg4RregTE : Integrable (fun x => ‖(sideRregTE hT h Hr H.hA).g x 0‖ ^ 4) PR :=
  reindex_int continuous_ofLpB 4 (hg4RregT Hr H hT h (PR.map ofLp) (mapB PR 4 hR4))

include hR4 in
lemma growthRregTE : FGrowth (sideRregTE hT h Hr H.hA) PR :=
  FGrowth.reindex continuous_ofLpB (growthRregT Hr H hT h (PR.map ofLp) (mapB PR 4 hR4))

end HypReg

/-! ### Conclusions at a fixed size -/

section Concl

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] [Nonempty ι] [Nonempty κ]
  [NeZero Kg] {ψ : ℝ → ℝ} {A κ' B₃' B₄' : ℝ} (H : PsiHyp ψ A κ' B₃' B₄') {T : ℝ} (hT : 0 < T) (h : 0 < Kg)
  (Q : Est.Consts ι κ) (PL : Measure (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin Kg ⊕ Fin Kg)))) [IsProbabilityMeasure PL]
  (hL4 : Integrable (fun x => ‖x‖ ^ 4) PL)

include hL4 in
/-- **BEN with sources, Euclidean inputs: `thm:main`, `cor:rowlaw`, `thm:obs`, `cor:obs-smooth`** at every fixed
point. -/
theorem ben_srcE_concl {lam : ℝ} (hlam : 0 < lam) (PR : Measure E3) [IsProbabilityMeasure PR]
    (hR4 : Integrable (fun x => ‖x‖ ^ 4) PR)
    (HP : PopHyp Q (sideLsrcE H hT hlam (Kg := Kg)) (sideRshiftE H hT hlam h) PL PR)
    (S : PopSol Q (sideLsrcE H hT hlam (Kg := Kg)) (sideRshiftE H hT hlam h) PL PR)
    (w₀ : (ι → WB) × (κ → E3)) : Concl (S.family HP w₀) PL PR :=
  S.concl HP (hg4LsrcE H hT PL hlam hL4) (hg4RshiftE H hT h hlam PR hR4) (growthLsrcE H hT PL hlam hL4)
    (growthRshiftE H hT h hlam PR hR4) w₀

variable {r : ℝ → ℝ} {Ar Mr B₃ B₄ : ℝ} (Hr : PsiHyp r Ar Mr B₃ B₄)
  (PR : Measure (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin Kg ⊕ Fin Kg)))) [IsProbabilityMeasure PR]
  (hR4 : Integrable (fun x => ‖x‖ ^ 4) PR)

include hL4 hR4 in
/-- **`thm:reg` with sources and the teacher shift, Euclidean inputs: `thm:main`, `cor:rowlaw`, `thm:obs`,
`cor:obs-smooth`** at every fixed point. -/
theorem reg_teach_srcE_concl
    (HP : PopHyp Q (sideLsrcE H hT (one_div_pos.2 Hr.hA) (Kg := Kg)) (sideRregTE hT h Hr H.hA) PL PR)
    (S : PopSol Q (sideLsrcE H hT (one_div_pos.2 Hr.hA) (Kg := Kg)) (sideRregTE hT h Hr H.hA) PL PR)
    (w₀ : (ι → WB) × (κ → WB)) : Concl (S.family HP w₀) PL PR :=
  S.concl HP (hg4LsrcE H hT PL _ hL4) (hg4RregTE H hT h Hr PR hR4) (growthLsrcE H hT PL _ hL4)
    (growthRregTE H hT h Hr PR hR4) w₀

end Concl

/-! ### Sequences of sizes and `cor:chaos` -/

section Seq

variable {a b : ℕ → Type} [∀ n, Fintype (a n)] [∀ n, Fintype (b n)] [∀ n, DecidableEq (a n)]
  [∀ n, DecidableEq (b n)] [∀ n, Nonempty (a n)] [∀ n, Nonempty (b n)] [NeZero Kg]
  {ψ : ℝ → ℝ} {A κ' B₃' B₄' : ℝ} (H : PsiHyp ψ A κ' B₃' B₄') {T : ℝ} (hT : 0 < T) (h : 0 < Kg)
  (PL : Measure (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin Kg ⊕ Fin Kg)))) [IsProbabilityMeasure PL]
  (hL4 : Integrable (fun x => ‖x‖ ^ 4) PL)
  (hn : Tendsto (fun n => (Fintype.card (a n) : ℝ)) atTop atTop)

section Ben

variable {lam : ℝ} (hlam : 0 < lam) {Q : Est.Consts (a 0) (b 0)} (PR : Measure E3) [IsProbabilityMeasure PR]
  (hR4 : Integrable (fun x => ‖x‖ ^ 4) PR)
  (HP : PopHyp Q (sideLsrcE H hT hlam (Kg := Kg)) (sideRshiftE H hT hlam h) PL PR)
  (S : PopSol Q (sideLsrcE H hT hlam (Kg := Kg)) (sideRshiftE H hT hlam h) PL PR)
  (Qn : ∀ n, Est.Consts (a n) (b n)) (hs : ∀ n, SameScalars (Qn n) Q)

/-- The models of BEN with sources, Euclidean inputs, along a sequence of sizes. -/
noncomputable abbrev benSrcEF (n : ℕ) := S.seqFam HP Qn hs (0 : WB) (0 : E3) n

include hL4 hR4 hn in
/-- **BEN with sources, Euclidean inputs: every sequence of sizes satisfies `SeqHyp`.** -/
theorem ben_srcE_seqHyp : SeqHyp (benSrcEF H hT h PL hlam PR HP S Qn hs) PL PR :=
  S.seqHyp HP (hg4LsrcE H hT PL hlam hL4) (hg4RshiftE H hT h hlam PR hR4) Qn hs _ _ hn

include hL4 hR4 hn in
/-- **BEN with sources on both sides and initial values, `cor:chaos`**: finitely many (input, row) pairs of both
sides are asymptotically independent with the laws of the decoupled problem, against continuous `Φ = o(‖x‖²)`. -/
theorem ben_srcE_chaos {m m' : ℕ} (e : ∀ n, Fin m → a n) (he : ∀ n, Function.Injective (e n))
    (e' : ∀ n, Fin m' → b n) (he' : ∀ n, Function.Injective (e' n))
    (Φ : WithLp 2 ((PiLp 2 fun _ : Fin m => WithLp 2 (WB × EB)) ×
      (PiLp 2 fun _ : Fin m' => WithLp 2 (E3 × EB))) → ℝ)
    (hΦ : Continuous Φ) (hsq : ∀ ε > 0, ∃ C, ∀ x, |Φ x| ≤ C + ε * ‖x‖ ^ 2) :
    Tendsto (fun n => ∫ ω, Φ (toLp 2 (toLp 2 fun j => pairv (benSrcEF H hT h PL hlam PR HP S Qn hs) n ω (e n j),
        toLp 2 fun k => pairvR (benSrcEF H hT h PL hlam PR HP S Qn hs) n ω (e' n k)))
        ∂(Pn (ι := a) (κ := b) (N := fun n => NC (a n) (b n) Ib) PL PR n))
      atTop (𝓝 (∫ x, Φ x ∂(W2.pi2Law (jlawE ((sideLsrcE H hT hlam (Kg := Kg)).withT S.tL) S.QR PL)
        (jlawER ((sideRshiftE H hT hlam h).withT S.tR) ((Qn 0).α • S.QL) PR) m m'))) :=
  seq_chaosJLR_subquad (ben_srcE_seqHyp H hT h PL hL4 hn hlam PR hR4 HP S Qn hs)
    (norm2_of_norm4 (by fun_prop) hL4) (norm2_of_norm4 (by fun_prop) hR4) e he e' he' Φ hΦ hsq

include hL4 hR4 hn in
/-- **BEN with sources, `cor:chaos`** against bounded `Φ` continuous almost everywhere. -/
theorem ben_srcE_chaos_aecont {m m' : ℕ} (e : ∀ n, Fin m → a n) (he : ∀ n, Function.Injective (e n))
    (e' : ∀ n, Fin m' → b n) (he' : ∀ n, Function.Injective (e' n))
    (Φ : WithLp 2 ((PiLp 2 fun _ : Fin m => WithLp 2 (WB × EB)) ×
      (PiLp 2 fun _ : Fin m' => WithLp 2 (E3 × EB))) → ℝ)
    (hΦm : Measurable Φ) {M : ℝ} (hM : ∀ x, |Φ x| ≤ M)
    (hc : ∀ᵐ x ∂(W2.pi2Law (jlawE ((sideLsrcE H hT hlam (Kg := Kg)).withT S.tL) S.QR PL)
      (jlawER ((sideRshiftE H hT hlam h).withT S.tR) ((Qn 0).α • S.QL) PR) m m'), ContinuousAt Φ x) :
    Tendsto (fun n => ∫ ω, Φ (toLp 2 (toLp 2 fun j => pairv (benSrcEF H hT h PL hlam PR HP S Qn hs) n ω (e n j),
        toLp 2 fun k => pairvR (benSrcEF H hT h PL hlam PR HP S Qn hs) n ω (e' n k)))
        ∂(Pn (ι := a) (κ := b) (N := fun n => NC (a n) (b n) Ib) PL PR n))
      atTop (𝓝 (∫ x, Φ x ∂(W2.pi2Law (jlawE ((sideLsrcE H hT hlam (Kg := Kg)).withT S.tL) S.QR PL)
        (jlawER ((sideRshiftE H hT hlam h).withT S.tR) ((Qn 0).α • S.QL) PR) m m'))) :=
  seq_chaosJLR_aecont (ben_srcE_seqHyp H hT h PL hL4 hn hlam PR hR4 HP S Qn hs) e he e' he' Φ hΦm hM hc

end Ben

section Reg

variable {r : ℝ → ℝ} {Ar Mr B₃ B₄ : ℝ} (Hr : PsiHyp r Ar Mr B₃ B₄) {Q : Est.Consts (a 0) (b 0)}
  (PR : Measure (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin Kg ⊕ Fin Kg)))) [IsProbabilityMeasure PR]
  (hR4 : Integrable (fun x => ‖x‖ ^ 4) PR)
  (HP : PopHyp Q (sideLsrcE H hT (one_div_pos.2 Hr.hA) (Kg := Kg)) (sideRregTE hT h Hr H.hA) PL PR)
  (S : PopSol Q (sideLsrcE H hT (one_div_pos.2 Hr.hA) (Kg := Kg)) (sideRregTE hT h Hr H.hA) PL PR)
  (Qn : ∀ n, Est.Consts (a n) (b n)) (hs : ∀ n, SameScalars (Qn n) Q)

/-- The models of `thm:reg` with sources and the teacher shift, Euclidean inputs, along a sequence of sizes. -/
noncomputable abbrev regSrcEF (n : ℕ) := S.seqFam HP Qn hs (0 : WB) (0 : WB) n

include hL4 hR4 hn in
/-- **`thm:reg` with sources and the teacher shift, Euclidean inputs: every sequence of sizes satisfies
`SeqHyp`.** -/
theorem reg_teach_srcE_seqHyp : SeqHyp (regSrcEF H hT h PL Hr PR HP S Qn hs) PL PR :=
  S.seqHyp HP (hg4LsrcE H hT PL _ hL4) (hg4RregTE H hT h Hr PR hR4) Qn hs _ _ hn

include hL4 hR4 hn in
/-- **`thm:reg` with sources and the teacher shift, `cor:chaos`** against continuous `Φ = o(‖x‖²)`. -/
theorem reg_teach_srcE_chaos {m m' : ℕ} (e : ∀ n, Fin m → a n) (he : ∀ n, Function.Injective (e n))
    (e' : ∀ n, Fin m' → b n) (he' : ∀ n, Function.Injective (e' n))
    (Φ : WithLp 2 ((PiLp 2 fun _ : Fin m => WithLp 2 (WB × EB)) ×
      (PiLp 2 fun _ : Fin m' => WithLp 2 (WB × EB))) → ℝ)
    (hΦ : Continuous Φ) (hsq : ∀ ε > 0, ∃ C, ∀ x, |Φ x| ≤ C + ε * ‖x‖ ^ 2) :
    Tendsto (fun n => ∫ ω, Φ (toLp 2 (toLp 2 fun j => pairv (regSrcEF H hT h PL Hr PR HP S Qn hs) n ω (e n j),
        toLp 2 fun k => pairvR (regSrcEF H hT h PL Hr PR HP S Qn hs) n ω (e' n k)))
        ∂(Pn (ι := a) (κ := b) (N := fun n => NC (a n) (b n) Ib) PL PR n))
      atTop (𝓝 (∫ x, Φ x ∂(W2.pi2Law (jlawE ((sideLsrcE H hT (one_div_pos.2 Hr.hA) (Kg := Kg)).withT S.tL) S.QR PL)
        (jlawER ((sideRregTE hT h Hr H.hA).withT S.tR) ((Qn 0).α • S.QL) PR) m m'))) :=
  seq_chaosJLR_subquad (reg_teach_srcE_seqHyp H hT h PL hL4 hn Hr PR hR4 HP S Qn hs)
    (norm2_of_norm4 (by fun_prop) hL4) (norm2_of_norm4 (by fun_prop) hR4) e he e' he' Φ hΦ hsq

include hL4 hR4 hn in
/-- **`thm:reg` with sources and the teacher shift, `cor:chaos`** against bounded `Φ` continuous almost
everywhere. -/
theorem reg_teach_srcE_chaos_aecont {m m' : ℕ} (e : ∀ n, Fin m → a n) (he : ∀ n, Function.Injective (e n))
    (e' : ∀ n, Fin m' → b n) (he' : ∀ n, Function.Injective (e' n))
    (Φ : WithLp 2 ((PiLp 2 fun _ : Fin m => WithLp 2 (WB × EB)) ×
      (PiLp 2 fun _ : Fin m' => WithLp 2 (WB × EB))) → ℝ)
    (hΦm : Measurable Φ) {M : ℝ} (hM : ∀ x, |Φ x| ≤ M)
    (hc : ∀ᵐ x ∂(W2.pi2Law (jlawE ((sideLsrcE H hT (one_div_pos.2 Hr.hA) (Kg := Kg)).withT S.tL) S.QR PL)
      (jlawER ((sideRregTE hT h Hr H.hA).withT S.tR) ((Qn 0).α • S.QL) PR) m m'), ContinuousAt Φ x) :
    Tendsto (fun n => ∫ ω, Φ (toLp 2 (toLp 2 fun j => pairv (regSrcEF H hT h PL Hr PR HP S Qn hs) n ω (e n j),
        toLp 2 fun k => pairvR (regSrcEF H hT h PL Hr PR HP S Qn hs) n ω (e' n k)))
        ∂(Pn (ι := a) (κ := b) (N := fun n => NC (a n) (b n) Ib) PL PR n))
      atTop (𝓝 (∫ x, Φ x ∂(W2.pi2Law (jlawE ((sideLsrcE H hT (one_div_pos.2 Hr.hA) (Kg := Kg)).withT S.tL) S.QR PL)
        (jlawER ((sideRregTE hT h Hr H.hA).withT S.tR) ((Qn 0).α • S.QL) PR) m m'))) :=
  seq_chaosJLR_aecont (reg_teach_srcE_seqHyp H hT h PL hL4 hn Hr PR hR4 HP S Qn hs) e he e' he' Φ hΦm hM hc

end Reg

end Seq

end FrozenCGMT.BENRow
