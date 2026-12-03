import FrozenCGMT.W2.Chaos2
open MeasureTheory
variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
  [MeasurableSpace X] [MeasurableSpace Y] [BorelSpace X] [BorelSpace Y] {K : Type*} [Fintype K] {m m' : ℕ}
set_option synthInstance.maxSize 512 in
#synth TopologicalSpace (ProbabilityMeasure (WithLp 2 ((PiLp 2 fun _ : Fin m => WithLp 2 (X × EuclideanSpace ℝ K)) × (PiLp 2 fun _ : Fin m' => WithLp 2 (Y × EuclideanSpace ℝ K)))))
