/-
**Reindexing the row inputs.**

`F.reindex e` is the row side with input `p` and objective `f(e p; y)`: the same row problem, with inputs written in
another space (for example a Euclidean one, for `cor:chaos`). If the population hypotheses hold for the laws
`PL.map e_L`, `PR.map e_R`, they hold for the reindexed sides and `PL`, `PR` (`PopHyp.reindex`); the moment and growth
hypotheses of `PopSol.concl` pass the same way (`reindex_g4`, `FGrowth.reindex`).
-/
import FrozenCGMT.W2.AffineConcl

open MeasureTheory

set_option linter.unusedSectionVars false

namespace FrozenCGMT.Bridge

open FrozenCGMT.Est (Consts)

variable {K : Type*} [Fintype K] [DecidableEq K]

variable {Ξ Ξ' : Type*} [TopologicalSpace Ξ] [TopologicalSpace Ξ'] [MeasurableSpace Ξ] [MeasurableSpace Ξ']
  [BorelSpace Ξ] [OpensMeasurableSpace Ξ']

/-- The row side read through `e`: objective `f(e p; y)`. -/
noncomputable def RowSide.reindex (F : RowSide Ξ K) (e : Ξ' → Ξ) (he : Continuous e) : RowSide Ξ' K :=
  F.affine e (fun _ => 0) (fun _ => 0) he continuous_const continuous_const

lemma RowSide.reindex_g (F : RowSide Ξ K) {e : Ξ' → Ξ} (he : Continuous e) (p : Ξ') (y : EuclideanSpace ℝ K) :
    (F.reindex e he).g p y = F.g (e p) y := by
  simp [RowSide.reindex, RowSide.affine_g]

lemma RowSide.reindex_f (F : RowSide Ξ K) {e : Ξ' → Ξ} (he : Continuous e) (p : Ξ') (y : EuclideanSpace ℝ K) :
    (F.reindex e he).f p y = F.f (e p) y := by
  simp [RowSide.reindex, RowSide.affine_f]

lemma reindex_int {F : RowSide Ξ K} {e : Ξ' → Ξ} (he : Continuous e) {P : Measure Ξ'} (k : ℕ)
    (h : Integrable (fun ξ => ‖F.g ξ 0‖ ^ k) (P.map e)) : Integrable (fun p => ‖(F.reindex e he).g p 0‖ ^ k) P := by
  have hc : Continuous fun ξ => ‖F.g ξ 0‖ ^ k := F.continuous_gz.norm.pow k
  have := (integrable_map_measure hc.aestronglyMeasurable he.measurable.aemeasurable).1 h
  refine this.congr (Filter.Eventually.of_forall fun p => ?_)
  simp [Function.comp, RowSide.reindex_g]

/-- **The population hypotheses pass to the reindexed sides.** -/
theorem PopHyp.reindex {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {ΞR ΞR' : Type*} [TopologicalSpace ΞR] [TopologicalSpace ΞR'] [MeasurableSpace ΞR] [MeasurableSpace ΞR']
    [BorelSpace ΞR] [OpensMeasurableSpace ΞR']
    {Q : Consts ι κ} {FL : RowSide Ξ K} {FR : RowSide ΞR K} {eL : Ξ' → Ξ} {eR : ΞR' → ΞR}
    (heL : Continuous eL) (heR : Continuous eR) {PL : Measure Ξ'} {PR : Measure ΞR'} [IsProbabilityMeasure PL]
    [IsProbabilityMeasure PR] (H : PopHyp Q FL FR (PL.map eL) (PR.map eR)) :
    PopHyp Q (FL.reindex eL heL) (FR.reindex eR heR) PL PR where
  regL := H.regL.affine _ _ _ heL continuous_const continuous_const
  regR := H.regR.affine _ _ _ heR continuous_const continuous_const
  hμL := H.hμL
  hμR := H.hμR
  hJ := H.hJ
  probL := inferInstance
  probR := inferInstance
  hgL := reindex_int heL 2 H.hgL
  hgR := reindex_int heR 2 H.hgR
  hQ := H.hQ

/-- **A fixed point exists for the reindexed sides.** -/
theorem popSol_reindex_exists [SecondCountableTopology Ξ'] {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {ΞR ΞR' : Type*} [TopologicalSpace ΞR] [TopologicalSpace ΞR'] [MeasurableSpace ΞR] [MeasurableSpace ΞR']
    [BorelSpace ΞR] [OpensMeasurableSpace ΞR'] [SecondCountableTopology ΞR']
    {Q : Consts ι κ} {FL : RowSide Ξ K} {FR : RowSide ΞR K} {eL : Ξ' → Ξ} {eR : ΞR' → ΞR}
    (heL : Continuous eL) (heR : Continuous eR) {PL : Measure Ξ'} {PR : Measure ΞR'} [IsProbabilityMeasure PL]
    [IsProbabilityMeasure PR] (H : PopHyp Q FL FR (PL.map eL) (PR.map eR)) :
    Nonempty (PopSol Q (FL.reindex eL heL) (FR.reindex eR heR) PL PR) :=
  popSol_exists (H.reindex heL heR)

/-- **Quadratic growth passes to the reindexed side.** -/
theorem FGrowth.reindex {F : RowSide Ξ K} {e : Ξ' → Ξ} (he : Continuous e) {P : Measure Ξ'} [IsProbabilityMeasure P]
    (hF : FGrowth F (P.map e)) : FGrowth (F.reindex e he) P := by
  unfold RowSide.reindex
  exact FGrowth.affine F he continuous_const continuous_const he.measurable hF
    (by simp) (by simp)

end FrozenCGMT.Bridge
