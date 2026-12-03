import FrozenCGMT.Annealed.VarC1
open FrozenCGMT.Bridge
variable {ι κ K : Type*} [Fintype ι] [Fintype κ] [Fintype K] [DecidableEq ι] [DecidableEq κ] [DecidableEq K]
example (φ : EuclideanSpace ℝ K → ℝ) (hφ : ContDiff ℝ 1 φ) (r : ι ⊕ κ) :
    ContDiff ℝ 1 (fun z : EuclideanSpace ℝ ((ι ⊕ κ) × K) => φ (rowL r z)) := by
  exact hφ.comp (rowL r).contDiff
