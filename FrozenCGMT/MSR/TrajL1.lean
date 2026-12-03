/-
**`thm:obs-w2`(i)–(ii) at every `s` for GD and SGD, and `L¹` convergence for the GD trajectories.**

* `GDPop.rowConvL/R`, `SGDPop.rowConvL/R`: `RowConv` for the two MSR actions (SGD with i.i.d. masks).
* **`GDPop.traj_L1`**: for GD, `p⁻¹Σ_j f(w_{0,j}, …, w_{M,j}) → E f` in `L¹`, for continuous `f` of quadratic growth.
* **`GDPop.traj_L1_bdd`**: the same for bounded a.e. continuous `f`.
-/
import FrozenCGMT.MSR.JointLawS
import FrozenCGMT.MSR.GDLimit
import FrozenCGMT.MSR.SGDLimit

open Matrix Finset RealInnerProductSpace FrozenCGMT.Gauss MeasureTheory WithLp ProbabilityTheory Filter Topology

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000

namespace FrozenCGMT.MSR

open FrozenCGMT.Bridge

variable {ι κ : ℕ → Type*} [∀ n, Fintype (ι n)] [∀ n, Fintype (κ n)]
  [∀ n, DecidableEq (ι n)] [∀ n, DecidableEq (κ n)] [∀ n, Nonempty (ι n)] [∀ n, Nonempty (κ n)]

namespace GDPop

variable {D : GDPop} {M : ℕ}

/-- **GD, `L`-rows, at every `s`**, jointly with the labels. -/
theorem rowConvL (Z : D.Grow ι κ) (hM : 0 < M) {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) :
    RowConv (fun n => (D.pop M).PJ (ι n) (κ n)) (fun n q => (D.pop M).pairLs s q) (D.pop M).limJL (D.pop M).PL
      (1 * (D.pop M).H4 (D.pop M).fp) := PopProb.rowConvL (Z.sizes hM) hs

/-- **GD, `R`-rows, at every `s`**, jointly with the initial conditions. -/
theorem rowConvR (Z : D.Grow ι κ) (hM : 0 < M) {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) :
    RowConv (fun n => (D.pop M).PJ (ι n) (κ n)) (fun n q => (D.pop M).pairRs s q) (D.pop M).limJR (D.pop M).PR
      ((D.pop M).α ^ 2 * (D.pop M).H4 (D.pop M).fp) := PopProb.rowConvR (Z.sizes hM) hs

/-- Transfer of an `L¹` statement from the `R`-rows to the trajectories. -/
lemma L1_transfer (f : EuclideanSpace ℝ (Fin (M + 1)) → ℝ) (hf : Measurable f)
    (h : Tendsto (fun n => ∫ q, |∫ a, f (πw M a) ∂(empM fun j : κ n => ((D.pop M).pairRs 1 q j).2) -
      ∫ a, f (πw M a) ∂((D.pop M).limJR.map Prod.snd)| ∂((D.pop M).PJ (ι n) (κ n))) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ ω, |∫ x, f x ∂(empM fun j : κ n => D.tv M ω j) - ∫ x, f x ∂(D.dmft M)|
      ∂(D.Pg (ι n) (κ n))) atTop (𝓝 0) := by
  have hfπ : Measurable fun a => f (πw M a) := hf.comp (πw M).continuous.measurable
  have e1 : (D.pop M).limJR.map Prod.snd = (D.pop M).limR := lawJ_snd _ _ _ _
  have e2 : ∫ x, f x ∂(D.dmft M) = ∫ a, f (πw M a) ∂((D.pop M).limJR.map Prod.snd) := by
    rw [e1, dmft, integral_map (πw M).continuous.measurable.aemeasurable hf.aestronglyMeasurable]
  refine h.congr fun n => ?_
  have hmp := D.mp_Tg (ι := ι n) (κ := κ n) M
  have hmeas : Measurable fun ω : Ωg (ι n) (κ n) =>
      |∫ x, f x ∂(empM fun j : κ n => D.tv M ω j) - ∫ x, f x ∂(D.dmft M)| := by
    simp only [integral_empM' _ hf]
    exact (((Finset.measurable_sum _ fun j _ => hf.comp (D.continuous_tv M j).measurable).const_mul _).sub_const
      _).abs
  rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable hmeas.aestronglyMeasurable]
  refine integral_congr_ae (ae_of_all _ fun q => ?_)
  simp only [integral_empM' _ hf, integral_empM' _ hfπ, e2, tv_Tg]
  rfl

/-- **GD trajectories, continuous test functions of quadratic growth, in `L¹`.** -/
theorem traj_L1 (Z : D.Grow ι κ) (hM : 0 < M) {f : EuclideanSpace ℝ (Fin (M + 1)) → ℝ} {C : ℝ}
    (hf : Continuous f) (hC : 0 ≤ C) (hb : ∀ x, |f x| ≤ C * (1 + ‖x‖ ^ 2)) :
    Tendsto (fun n => ∫ ω, |∫ x, f x ∂(empM fun j : κ n => D.tv M ω j) - ∫ x, f x ∂(D.dmft M)|
      ∂(D.Pg (ι n) (κ n))) atTop (𝓝 0) :=
  L1_transfer f hf.measurable ((rowConvR Z hM ⟨zero_le_one, le_rfl⟩).rows.2.1 (fun a => f (πw M a)) C
    (hf.comp (πw M).continuous) hC fun a => (hb _).trans (mul_le_mul_of_nonneg_left
      (by linarith [pow_le_pow_left₀ (norm_nonneg _) (norm_πw_le M a) 2]) hC)).2

/-- **GD trajectories, bounded a.e. continuous test functions, in `L¹`.** -/
theorem traj_L1_bdd (Z : D.Grow ι κ) (hM : 0 < M) {f : EuclideanSpace ℝ (Fin (M + 1)) → ℝ} {B : ℝ}
    (hf : Measurable f) (hb : ∀ x, |f x| ≤ B) (hc : ∀ᵐ x ∂(D.dmft M), ContinuousAt f x) :
    Tendsto (fun n => ∫ ω, |∫ x, f x ∂(empM fun j : κ n => D.tv M ω j) - ∫ x, f x ∂(D.dmft M)|
      ∂(D.Pg (ι n) (κ n))) atTop (𝓝 0) := by
  refine L1_transfer f hf ((rowConvR Z hM ⟨zero_le_one, le_rfl⟩).rows.1 (fun a => f (πw M a)) B
    (hf.comp (πw M).continuous.measurable) (fun a => hb _) ?_).2
  have e1 : (D.pop M).limJR.map Prod.snd = (D.pop M).limR := lawJ_snd _ _ _ _
  rw [e1]
  filter_upwards [ae_of_ae_map (πw M).continuous.measurable.aemeasurable hc] with x hx
  exact ContinuousAt.comp hx (πw M).continuous.continuousAt

end GDPop

namespace SGDPop

variable {M : ℕ} {D : SGDPop M}

/-- **SGD with i.i.d. masks, `L`-rows, at every `s`.** -/
theorem rowConvL (Z : Grow D.α ι κ) (hM : 0 < M) {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) :
    RowConv (fun n => D.pop.PJ (ι n) (κ n)) (fun n q => D.pop.pairLs s q) D.pop.limJL D.pop.PL
      (1 * D.pop.H4 D.pop.fp) := PopProb.rowConvL (Z.sizes hM) hs

/-- **SGD with i.i.d. masks, `R`-rows, at every `s`.** -/
theorem rowConvR (Z : Grow D.α ι κ) (hM : 0 < M) {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) :
    RowConv (fun n => D.pop.PJ (ι n) (κ n)) (fun n q => D.pop.pairRs s q) D.pop.limJR D.pop.PR
      (D.pop.α ^ 2 * D.pop.H4 D.pop.fp) := PopProb.rowConvR (Z.sizes hM) hs

end SGDPop

end FrozenCGMT.MSR
