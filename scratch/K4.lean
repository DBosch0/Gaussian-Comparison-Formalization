import FrozenCGMT.Gaussian.Correlated
open MeasureTheory Real Matrix
namespace FrozenCGMT.Gauss
variable {n m : ℕ}
local notation "Em" => Fin m → ℝ
section S
variable {F : Em → ℝ} (hF : ContDiff ℝ 2 F)
include hF in
theorem foo1 (θ : ℝ) : HasDerivAt (fun θ : ℝ => θ) 1 θ := by
  sorry
#check @foo1
theorem foo2 (θ : ℝ) : HasDerivAt (fun θ : ℝ => θ) 1 θ := by
  sorry
#check @foo2
end S
end FrozenCGMT.Gauss
