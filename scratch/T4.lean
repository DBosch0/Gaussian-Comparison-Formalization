import Mathlib
open MeasureTheory Set
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
example (f : ℕ → E) : StronglyMeasurable f := by exact?
#check @Ioo_mem_nhdsGT
#check @HasDerivWithinAt.congr_of_eventuallyEq
#check @Real.exp_nat_mul
#check @IntegrableOn.intervalIntegrable
#check @intervalIntegral.integral_const
