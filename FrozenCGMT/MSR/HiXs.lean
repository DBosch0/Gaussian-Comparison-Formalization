/-
**Joint continuity of `H_s⁻¹` and of the order parameters, for every `s ∈ [0, 1]`.**

`continuous_HiXs`: `H_s⁻¹` at the stationary point is jointly continuous in the row inputs and the Gaussian variables,
for every `s` (at `s = 1` this is `continuous_HiX`). Hence `continuous_order_s`, which lets the annealed bounds of
`MSR/OrderAnn` (mean) and `MSR/OrderL2` (`L²`, `L¹`) hold for every `s ∈ [0, 1]`.
-/
import FrozenCGMT.MSR.ObsRate
import FrozenCGMT.MSR.JointLawS

open Matrix Finset RealInnerProductSpace FrozenCGMT.Gauss MeasureTheory WithLp ProbabilityTheory

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000

namespace FrozenCGMT.MSR

open FrozenCGMT.Bridge
open FrozenCGMT.Est (fro Consts)

variable {ι κ K τ : Type*} [Fintype ι] [Fintype κ] [Fintype K] [Fintype τ]
  [DecidableEq ι] [DecidableEq κ] [DecidableEq K]

local notation "nR" => (Fintype.card ι : ℝ)
local notation "θs" => Frozen.Core.thS

variable {ΞL ΞR : Type*} [TopologicalSpace ΞL] [MeasurableSpace ΞL] [OpensMeasurableSpace ΞL]
  [SecondCountableTopology ΞL] [TopologicalSpace ΞR] [MeasurableSpace ΞR] [OpensMeasurableSpace ΞR]
  [SecondCountableTopology ΞR]

namespace PopProb

variable {S : Cols K} (P : PopProb S τ ΞL ΞR) (V : KP S)

/-- **`H_s⁻¹` is jointly continuous in the row inputs and the Gaussian variables, for every `s`.** -/
theorem continuous_HiXs (s : ℝ) : Continuous fun q : ((ι → ΞL) × (κ → ΞR)) × (Fin (NC ι κ K + 1) → ℝ) =>
    (P.inst V q.1.1 q.1.2).core.HiX (θs s q.2) := by
  rcases isEmpty_or_nonempty ((ι → ΞL) × (κ → ΞR)) with h | ⟨⟨w⟩⟩
  · exact continuous_of_const fun x => (h.false x.1).elim
  set m₀ := (P.inst V w.1 w.2).core with hm₀
  have hX := P.continuous_Xs V (ι := ι) (κ := κ) s
  have e : ∀ q : ((ι → ΞL) × (κ → ΞR)) × (Fin (NC ι κ K + 1) → ℝ),
      (P.inst V q.1.1 q.1.2).core.Hop (θs s q.2) ((P.inst V q.1.1 q.1.2).core.X (θs s q.2)) =
      (∑ c, (Real.sqrt s * q.2 c) • m₀.M c) + ∑ r : ι ⊕ κ, embL r ∘L (fderiv ℝ ((P.inst V q.1.1 q.1.2).rw r).gr
        ((S.side r).Pr (rowL r ((P.inst V q.1.1 q.1.2).core.X (θs s q.2)))) ∘L rowL r) +
      Real.sqrt (1 - s) ^ 2 • m₀.S0 := fun q => by
    have hp : (S.glay ι κ).Pr ((P.inst V q.1.1 q.1.2).core.X (θs s q.2)) =
        (P.inst V q.1.1 q.1.2).core.X (θs s q.2) := (P.inst V q.1.1 q.1.2).cdata.X_dual _
    ext1 v
    rw [Frozen.Data.Hop_apply]
    have e2 : fderiv ℝ (P.inst V q.1.1 q.1.2).core.gf ((P.inst V q.1.1 q.1.2).core.X (θs s q.2)) v =
        ∑ r : ι ⊕ κ, embL r (fderiv ℝ ((P.inst V q.1.1 q.1.2).rw r).gr
        ((S.side r).Pr (rowL r ((P.inst V q.1.1 q.1.2).core.X (θs s q.2)))) (rowL r v)) := by
      rw [← sum_embL_rowL (fderiv ℝ (P.inst V q.1.1 q.1.2).core.gf
        ((P.inst V q.1.1 q.1.2).core.X (θs s q.2)) v)]
      refine sum_congr rfl fun r _ => ?_
      have h1 := (P.inst V q.1.1 q.1.2).base.rowL_D1 r ((P.inst V q.1.1 q.1.2).core.X (θs s q.2)) v
      rw [← S.rowL_Pr, hp]
      exact congrArg _ h1
    rw [e2]
    simp only [_root_.add_apply, _root_.sum_apply, _root_.smul_apply, ContinuousLinearMap.comp_apply]
    rfl
  have hH : Continuous fun q : ((ι → ΞL) × (κ → ΞR)) × (Fin (NC ι κ K + 1) → ℝ) =>
      (P.inst V q.1.1 q.1.2).core.Hop (θs s q.2) ((P.inst V q.1.1 q.1.2).core.X (θs s q.2)) := by
    simp_rw [e]
    refine ((continuous_finsetSum _ fun c _ =>
      (continuous_const.mul ((continuous_apply c).comp continuous_snd)).smul continuous_const).add
      (continuous_finsetSum _ fun r _ => continuous_const.clm_comp (Continuous.clm_comp ?_ continuous_const))).add
      continuous_const
    have hr := (rowL (K := K) r).continuous.comp hX
    rcases r with i | j
    · exact Continuous.comp (g := fun p : ΞL × EuclideanSpace ℝ K => fderiv ℝ (P.FL.R p.1).gr (S.YL.Pr p.2))
        (f := fun q : ((ι → ΞL) × (κ → ΞR)) × (Fin (NC ι κ K + 1) → ℝ) =>
          (q.1.1 i, rowL (Sum.inl i) ((P.inst V q.1.1 q.1.2).core.X (θs s q.2)))) P.FL.cont_d
        (((continuous_apply i).comp (continuous_fst.comp continuous_fst)).prodMk hr)
    · exact Continuous.comp (g := fun p : ΞR × EuclideanSpace ℝ K => fderiv ℝ (P.FR.R p.1).gr (S.YR.Pr p.2))
        (f := fun q : ((ι → ΞL) × (κ → ΞR)) × (Fin (NC ι κ K + 1) → ℝ) =>
          (q.1.2 j, rowL (Sum.inr j) ((P.inst V q.1.1 q.1.2).core.X (θs s q.2)))) P.FR.cont_d
        (((continuous_apply j).comp (continuous_snd.comp continuous_fst)).prodMk hr)
  exact continuous_inv_of hH fun q => (P.inst V q.1.1 q.1.2).core.HopX_invertible _

/-- The order parameters are jointly continuous in the row inputs and the Gaussian variables, for every `s`. -/
theorem continuous_order_s (s : ℝ) (i : Fin 4 × K × K) :
    Continuous fun q : ((ι → ΞL) × (κ → ΞR)) × (Fin (NC ι κ K + 1) → ℝ) =>
      Mask.entC (P.inst V q.1.1 q.1.2).core S.A i (θs s q.2) := by
  have hx : Continuous fun q : ((ι → ΞL) × (κ → ΞR)) × (Fin (NC ι κ K + 1) → ℝ) =>
      Mask.xcp (P.inst V q.1.1 q.1.2).core S.A (θs s q.2) :=
    continuous_const.matrix_mulVec ((PiLp.continuous_ofLp 2 _).comp (P.continuous_Xs V s))
  have hG : Continuous fun q : ((ι → ΞL) × (κ → ΞR)) × (Fin (NC ι κ K + 1) → ℝ) =>
      Mask.Gcp (P.inst V q.1.1 q.1.2).core S.A (θs s q.2) :=
    (continuous_const.matrix_mul (continuous_mat.comp (P.continuous_HiXs V s))).matrix_mul continuous_const
  obtain ⟨j, a, b⟩ := i
  have ev : ∀ {f : ((ι → ΞL) × (κ → ΞR)) × (Fin (NC ι κ K + 1) → ℝ) → Matrix K K ℝ}, Continuous f →
      Continuous fun q => f q a b := fun hf => hf.matrix_elem a b
  fin_cases j
  · exact ev (Mask.continuous_ΓL.comp hx)
  · exact ev (Mask.continuous_ΓR.comp hx)
  · exact ev (Mask.continuous_χL.comp hG)
  · exact ev (Mask.continuous_χR.comp hG)

end PopProb

end FrozenCGMT.MSR
