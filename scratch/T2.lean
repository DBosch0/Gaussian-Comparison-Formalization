import FrozenCGMT.Annealed.VarW
namespace FrozenCGMT.Annealed
variable {ι κ K : Type*} [Fintype ι] [Fintype κ] [Fintype K] [DecidableEq ι] [DecidableEq κ] [DecidableEq K] {N : ℕ}
local notation "Sp" => EuclideanSpace ℝ ((ι ⊕ κ) × K)
variable (m : Frozen.Model (EuclideanSpace ℝ ((ι ⊕ κ) × K)) N)
example (θ : Frozen.Par N) : Sp := m.X θ
#check m
end FrozenCGMT.Annealed
