/-
**The common probability space with `R`-row inputs** (for `thm:ben-ct` with the teacher shift).

As `BEN/Common`, with `R`-row inputs `θ_j` (i.i.d. with law `PR`) added to the common space:
`Ωt = ℝ^ι × ℝ^κ × ℝ^{ι×κ}` of labels, `R`-row inputs and Gaussian matrices.
* `mp_TT`: `T(w, g) = (ξ, θ, G)` is measure preserving; `transferT`: events transfer to `Ωt`;
* `crit_modelT`: the saddle at `s = 1` solves the row equations (`CritT`, with row-dependent `R`-gradients).
-/
import FrozenCGMT.BEN.Common

open MeasureTheory RealInnerProductSpace Filter Topology ProbabilityTheory FrozenCGMT.Bridge FrozenCGMT.Gauss

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxSynthPendingDepth 3

namespace FrozenCGMT.BENRow

variable (ι κ : Type*) [Fintype ι] [Fintype κ]

/-- Labels, `R`-row inputs and Gaussian matrix. -/
abbrev Ωt := ((ι → ℝ) × (κ → ℝ)) × (ι × κ → ℝ)

/-- Their law. -/
noncomputable abbrev Pt (PL PR : Measure ℝ) : Measure (Ωt ι κ) :=
  ((Measure.pi fun _ : ι => PL).prod (Measure.pi fun _ : κ => PR)).prod (Measure.pi fun _ : ι × κ => gaussianReal 0 1)

variable {ι κ}

/-- Forget the `R`-row inputs. -/
def prC (ω : Ωt ι κ) : Ωc ι κ := (ω.1.1, ω.2)

lemma mp_prC (PL PR : Measure ℝ) [IsProbabilityMeasure PL] [IsProbabilityMeasure PR] :
    MeasurePreserving (prC (ι := ι) (κ := κ)) (Pt ι κ PL PR) (Pc ι κ PL) :=
  (measurePreserving_fst (μ := Measure.pi fun _ : ι => PL) (ν := Measure.pi fun _ : κ => PR)).prod
    (MeasurePreserving.id _)

/-- The `R`-row inputs. -/
lemma mp_thC (PL PR : Measure ℝ) [IsProbabilityMeasure PL] [IsProbabilityMeasure PR] :
    MeasurePreserving (fun ω : Ωt ι κ => ω.1.2) (Pt ι κ PL PR) (Measure.pi fun _ : κ => PR) :=
  (measurePreserving_snd (μ := Measure.pi fun _ : ι => PL) (ν := Measure.pi fun _ : κ => PR)).comp
    measurePreserving_fst

section Space

variable {K : Type*} [Fintype K] [DecidableEq K] [DecidableEq ι] [DecidableEq κ]

/-- The labels, `R`-row inputs and matrix of a point of the Gaussian space of the model. -/
noncomputable def TmT (ω : ((ι → ℝ) × (κ → ℝ)) × (Fin (NC ι κ K + 1) → ℝ)) : Ωc ι κ :=
  (ω.1.1, fun ij => ω.2 (eC.symm (Sum.inl ij)))

/-- The full map to `Ωt`. -/
noncomputable def TT (ω : ((ι → ℝ) × (κ → ℝ)) × (Fin (NC ι κ K + 1) → ℝ)) : Ωt ι κ :=
  (ω.1, fun ij => ω.2 (eC.symm (Sum.inl ij)))

/-- A section of `TT`: the source coordinates are `0`. -/
noncomputable def SmT (ω : Ωt ι κ) : ((ι → ℝ) × (κ → ℝ)) × (Fin (NC ι κ K + 1) → ℝ) :=
  (ω.1, fun c => Sum.elim ω.2 (fun _ => 0) (eC c))

lemma TmT_eq (ω : ((ι → ℝ) × (κ → ℝ)) × (Fin (NC ι κ K + 1) → ℝ)) : TmT ω = prC (TT ω) := rfl

lemma TT_SmT (ω : Ωt ι κ) : TT (K := K) (SmT ω) = ω := by
  refine Prod.ext rfl (funext fun ij => ?_)
  simp [TT, SmT]

lemma continuous_SmT : Continuous (SmT (ι := ι) (κ := κ) (K := K)) := by
  refine continuous_fst.prodMk (continuous_pi fun c => ?_)
  rcases h : (eC (ι := ι) (κ := κ) (K := K) c) with ij | l
  · simp only [Sum.elim_inl]; exact (continuous_apply ij).comp continuous_snd
  · simp only [Sum.elim_inr]; exact continuous_const

theorem mp_TT (PL PR : Measure ℝ) [IsProbabilityMeasure PL] [IsProbabilityMeasure PR] :
    MeasurePreserving (TT (ι := ι) (κ := κ) (K := K))
      (((Measure.pi fun _ : ι => PL).prod (Measure.pi fun _ : κ => PR)).prod (gaussPi (NC ι κ K + 1)))
      (Pt ι κ PL PR) := by
  have h2 := mp_comp (e := fun ij : ι × κ => (eC (ι := ι) (κ := κ) (K := K)).symm (Sum.inl ij))
    (fun a b h => Sum.inl_injective ((eC (ι := ι) (κ := κ) (K := K)).symm.injective h))
  exact (MeasurePreserving.id _).prod h2

/-- **Transfer of events**: for a continuous `Z` that only depends on the labels, `R`-row inputs and the matrix. -/
theorem transferT (PL PR : Measure ℝ) [IsProbabilityMeasure PL] [IsProbabilityMeasure PR]
    {Z : ((ι → ℝ) × (κ → ℝ)) × (Fin (NC ι κ K + 1) → ℝ) → ℝ} (hZ : Continuous Z)
    (hinv : ∀ ω, Z (SmT (TT ω)) = Z ω) (c t : ℝ) :
    Pt ι κ PL PR {ω | t ≤ |Z (SmT ω) - c|} =
      (((Measure.pi fun _ : ι => PL).prod (Measure.pi fun _ : κ => PR)).prod
        (gaussPi (NC ι κ K + 1))) {ω | t ≤ |Z ω - c|} := by
  have hm : MeasurableSet {ω : Ωt ι κ | t ≤ |Z (SmT ω) - c|} :=
    (isClosed_le continuous_const ((hZ.comp continuous_SmT).sub continuous_const).abs).measurableSet
  rw [← (mp_TT (K := K) PL PR).measure_preimage hm.nullMeasurableSet]
  congr 1
  ext ω
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, hinv]

end Space

/-- The row equations with row-dependent gradients. -/
structure CritT {Kg : ℕ} (X : ι → κ → ℝ) (gLr : ι → EuclideanSpace ℝ (Fin Kg ⊕ Fin Kg) → EuclideanSpace ℝ (Fin Kg ⊕ Fin Kg))
    (gRr : κ → EuclideanSpace ℝ (Fin Kg ⊕ Fin Kg) → EuclideanSpace ℝ (Fin Kg ⊕ Fin Kg))
    (yL : ι → EuclideanSpace ℝ (Fin Kg ⊕ Fin Kg)) (yR : κ → EuclideanSpace ℝ (Fin Kg ⊕ Fin Kg)) : Prop where
  l : ∀ i, ∑ j, X i j • yR j + gLr i (yL i) = 0
  r : ∀ j, ∑ i, X i j • yL i + gRr j (yR j) = 0

section Model

variable [DecidableEq ι] [DecidableEq κ] {Kg : ℕ}

local notation "Ib" => Fin Kg ⊕ Fin Kg
local notation "EB" => EuclideanSpace ℝ (Fin Kg ⊕ Fin Kg)

variable {Q : Est.Consts ι κ} {FL : RowSide ℝ (Fin Kg ⊕ Fin Kg)} {FR : RowSide ℝ (Fin Kg ⊕ Fin Kg)}
  {PL PR : Measure ℝ} (S : PopSol Q FL FR PL PR) (H : PopHyp Q FL FR PL PR)

/-- The saddle of the model at `s = 1`. -/
noncomputable def sadT (ω : ((ι → ℝ) × (κ → ℝ)) × (Fin (NC ι κ (Fin Kg ⊕ Fin Kg) + 1) → ℝ)) :
    EuclideanSpace ℝ ((ι ⊕ κ) × (Fin Kg ⊕ Fin Kg)) :=
  (S.mdl H ω.1.1 ω.1.2).X (Frozen.Core.thS 1 ω.2)

lemma sadT_inv (ω : ((ι → ℝ) × (κ → ℝ)) × (Fin (NC ι κ (Fin Kg ⊕ Fin Kg) + 1) → ℝ)) :
    sadT S H (SmT (TT ω)) = sadT S H ω := by
  unfold sadT
  refine X_block (S.mdl H ω.1.1 ω.1.2) _ _ fun c => ?_
  rcases h : (eC (ι := ι) (κ := κ) (K := Fin Kg ⊕ Fin Kg) c) with ij | l
  · right
    have : eC.symm (Sum.inl ij) = c := by rw [← h, Equiv.symm_apply_apply]
    simp only [SmT, TT, h, Sum.elim_inl, this]
  · left
    show RowData.Mc c = 0
    simp [RowData.Mc, h]

lemma continuous_sadT : Continuous (sadT S H) := by
  have h := (S.family H (fun _ => (0:ℝ), fun _ => (0:ℝ))).continuous_X
  have h2 := h.comp (continuous_fst.prodMk ((continuous_thS 1).comp continuous_snd))
  exact h2

/-- **The saddle at `s = 1` solves the row equations of the Galerkin problem.** -/
theorem crit_modelT (ω : ((ι → ℝ) × (κ → ℝ)) × (Fin (NC ι κ (Fin Kg ⊕ Fin Kg) + 1) → ℝ)) :
    CritT (Xm (TmT ω)) (fun i => FL.g (ω.1.1 i)) (fun j => FR.g (ω.1.2 j)) (fun i => rowL (Sum.inl i) (sadT S H ω))
      (fun j => rowL (Sum.inr j) (sadT S H ω)) := by
  set z := sadT S H ω
  have h := ((S.mdl H ω.1.1 ω.1.2).X_spec (Frozen.Core.thS 1 ω.2)).1
  have h' : (∑ c, ω.2 c • RowData.Mc c z) + (H.rowData ω.1.1 ω.1.2).gf z = 0 := by
    have : (S.mdl H ω.1.1 ω.1.2).gradΩ (Frozen.Core.thS 1 ω.2) z =
        (∑ c, ω.2 c • RowData.Mc c z) + (H.rowData ω.1.1 ω.1.2).gf z := by
      simp only [Frozen.Data.gradΩ, th1]
      simp only [one_mul, zero_mul, zero_smul, Finset.sum_const_zero, add_zero]
      norm_num
      rfl
    rw [← this]; exact h
  have hsum : ∑ c, ω.2 c • RowData.Mc c z =
      ∑ ij : ι × κ, (Xm (TmT ω) ij.1 ij.2) • clm (Est.Emat (K := Fin Kg ⊕ Fin Kg) ij.1 ij.2) z := by
    rw [← (eC (ι := ι) (κ := κ) (K := Fin Kg ⊕ Fin Kg)).symm.sum_comp, Fintype.sum_sum_type]
    have z2 : ∀ l, ω.2 (eC.symm (Sum.inr l)) • RowData.Mc (eC.symm (Sum.inr l)) z = 0 := fun l => by
      simp [RowData.Mc]
    rw [Finset.sum_eq_zero fun l _ => z2 l, add_zero]
    refine Finset.sum_congr rfl fun ij _ => ?_
    simp only [RowData.Mc, Equiv.apply_symm_apply, Sum.elim_inl, RowData.clm_smul',
      ContinuousLinearMap.smul_apply, smul_smul, Xm, TmT]
    congr 1
    ring
  rw [hsum] at h'
  constructor
  · intro i
    have hr := congrArg (rowL (Sum.inl i)) h'
    rw [map_add, map_sum, map_zero, RowBase.rowL_gf, Fintype.sum_prod_type] at hr
    simp only [map_smul, rowL_clm_E] at hr
    rw [Finset.sum_eq_single i (fun i' _ hi => by
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [if_neg (by simpa using Ne.symm hi), if_neg Sum.inl_ne_inr, smul_zero]) (by simp)] at hr
    simp at hr
    exact hr
  · intro j
    have hr := congrArg (rowL (Sum.inr j)) h'
    rw [map_add, map_sum, map_zero, RowBase.rowL_gf, Fintype.sum_prod_type] at hr
    simp only [map_smul, rowL_clm_E] at hr
    have e : ∀ i : ι, (∑ j' : κ, Xm (TmT ω) i j' • (if (Sum.inr j : ι ⊕ κ) = Sum.inl i then rowL (Sum.inr j') z
        else if (Sum.inr j : ι ⊕ κ) = Sum.inr j' then rowL (Sum.inl i) z else 0)) =
        Xm (TmT ω) i j • rowL (Sum.inl i) z := fun i => by
      rw [Finset.sum_eq_single j (fun j' _ hj => by
        rw [if_neg Sum.inr_ne_inl, if_neg (by simpa using Ne.symm hj), smul_zero]) (by simp)]
      simp
    simp only [e] at hr
    exact hr

end Model

end FrozenCGMT.BENRow
