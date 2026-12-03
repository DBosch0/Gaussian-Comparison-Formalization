/-
**`cor:chaos` for the trajectories of non-convex GD and SGD, for more test functions.**

* **`GDPop.traj_chaos_aecont`**: for GD, bounded test functions that are continuous almost everywhere.
* `GDPop.tv_sq`: `E‖(w_{0,j}, …, w_{M,j})‖² ≤ αC` uniformly in `n`.
* **`GDPop.traj_chaos_subquad`**: for GD, continuous test functions of subquadratic growth.
* **`SGDPop.traj_chaos_aecont`**: for SGD with inputs exchangeable over `j`, bounded a.e. continuous test functions.

The subquadratic statement uses i.i.d. inputs (`PopProb.rowR_sq`), so it is proved for GD only.
-/
import FrozenCGMT.MSR.ChaosJoint
import FrozenCGMT.MSR.GDLimit
import FrozenCGMT.MSR.SGDLimit

open Matrix Finset RealInnerProductSpace FrozenCGMT.Gauss MeasureTheory WithLp ProbabilityTheory Filter Topology

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000

namespace FrozenCGMT.MSR

open FrozenCGMT.Bridge

namespace GDPop

variable {D : GDPop} {M : ℕ}
variable {ι κ : ℕ → Type*} [∀ n, Fintype (ι n)] [∀ n, Fintype (κ n)]
  [∀ n, DecidableEq (ι n)] [∀ n, DecidableEq (κ n)] [∀ n, Nonempty (ι n)] [∀ n, Nonempty (κ n)]

/-- **`thm:nonconvex`: propagation of chaos for bounded test functions, continuous a.e.** -/
theorem traj_chaos_aecont (Z : D.Grow ι κ) (hM : 0 < M) {m : ℕ} (e : ∀ n, Fin m → κ n)
    (he : ∀ n, Function.Injective (e n)) (Φ : (PiLp 2 fun _ : Fin m => EuclideanSpace ℝ (Fin (M + 1))) → ℝ)
    (hΦm : Measurable Φ) {B : ℝ} (hB : ∀ x, |Φ x| ≤ B)
    (hc : ∀ᵐ x ∂(W2.piLaw (D.dmft M) m), ContinuousAt Φ x) :
    Tendsto (fun n => ∫ ω, Φ (toLp 2 fun i => D.tv M ω (e n i)) ∂(D.Pg (ι n) (κ n))) atTop
      (𝓝 (∫ x, Φ x ∂(W2.piLaw (D.dmft M) m))) := by
  have hP : ∀ n, IsProbabilityMeasure (D.Pg (ι n) (κ n)) := fun n => D.Pg_prob (ι n) (κ n)
  have hm : ∀ n (j : κ n), Measurable fun ω : Ωg (ι n) (κ n) => D.tv M ω j := fun n j =>
    (D.continuous_tv M j).measurable
  have hex : ∀ n, W2.Exch (D.Pg (ι n) (κ n)) fun ω (j : κ n) => D.tv M ω j := fun n => D.exch_tv M
  have hw : ∀ (g : EuclideanSpace ℝ (Fin (M + 1)) → ℝ) (B : ℝ), Continuous g → (∀ x, |g x| ≤ B) →
      W2.ConvP (fun n => D.Pg (ι n) (κ n)) (fun n ω => empM fun j : κ n => D.tv M ω j) (D.dmft M) g :=
    fun g B hg hB => (traj_weak Z hM).1 g B hg.measurable hB (ae_of_all _ fun x => hg.continuousAt)
  exact W2.chaos_aecont hP _ hm hex (Z.sizes hM).hp hw e he Φ hΦm hB hc

/-- **The second moment of the trajectory of one coordinate is bounded uniformly in `n`.** -/
theorem tv_sq (Z : D.Grow ι κ) (hM : 0 < M) (n : ℕ) (j : κ n) :
    Integrable (fun ω : Ωg (ι n) (κ n) => ‖D.tv M ω j‖ ^ 2) (D.Pg (ι n) (κ n)) ∧
      ∫ ω : Ωg (ι n) (κ n), ‖D.tv M ω j‖ ^ 2 ∂(D.Pg (ι n) (κ n)) ≤
        (D.pop M).α * (D.pop M).HS (D.pop M).fp := by
  have Y := Z.sizes hM
  have := (D.pop M).pL
  have := (D.pop M).pR
  obtain ⟨h1, h2⟩ := (D.pop M).rowR_sq (Q := (D.pop M).cst Y.hα 0 (Y.hnp n) (PopProb.one_le_card (ι n))) rfl
    (Y.mL.integrable one_le_two) (Y.mR.integrable one_le_two) j
  have hc : Continuous fun ω : Ωg (ι n) (κ n) => ‖D.tv M ω j‖ ^ 2 := (D.continuous_tv M j).norm.pow 2
  have hle : ∀ q, ‖D.tv M (Tg M q) j‖ ^ 2 ≤ ‖(D.pop M).rows q (Sum.inr j : ι n ⊕ κ n)‖ ^ 2 := fun q => by
    rw [tv_Tg]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_πw_le M _) 2
  have hi : Integrable (fun q => ‖D.tv M (Tg M q) j‖ ^ 2) ((D.pop M).PJ (ι n) (κ n)) :=
    h1.mono' (hc.measurable.comp (D.mp_Tg M).measurable).aestronglyMeasurable (ae_of_all _ fun q => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hle q)
  have hmp := D.mp_Tg (ι := ι n) (κ := κ n) M
  have hI : Integrable (fun ω : Ωg (ι n) (κ n) => ‖D.tv M ω j‖ ^ 2) (D.Pg (ι n) (κ n)) := by
    rw [← hmp.map_eq]
    exact (integrable_map_measure hc.measurable.aestronglyMeasurable hmp.measurable.aemeasurable).2 hi
  refine ⟨hI, ?_⟩
  rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable hc.measurable.aestronglyMeasurable]
  exact (integral_mono hi h1 hle).trans h2

/-- **`thm:nonconvex`: propagation of chaos for continuous test functions of subquadratic growth**,
`|Φ| ≤ C_ε + ε‖x‖²` for every `ε > 0`. -/
theorem traj_chaos_subquad (Z : D.Grow ι κ) (hM : 0 < M) {m : ℕ} (e : ∀ n, Fin m → κ n)
    (he : ∀ n, Function.Injective (e n)) (Φ : (PiLp 2 fun _ : Fin m => EuclideanSpace ℝ (Fin (M + 1))) → ℝ)
    (hΦ : Continuous Φ) (hsq : ∀ ε > 0, ∃ C, ∀ x, |Φ x| ≤ C + ε * ‖x‖ ^ 2) :
    Tendsto (fun n => ∫ ω, Φ (toLp 2 fun i => D.tv M ω (e n i)) ∂(D.Pg (ι n) (κ n))) atTop
      (𝓝 (∫ x, Φ x ∂(W2.piLaw (D.dmft M) m))) := by
  have hy : ∀ n, Measurable fun (ω : Ωg (ι n) (κ n)) i => D.tv M ω (e n i) := fun n =>
    measurable_pi_iff.2 fun i => (D.continuous_tv M (e n i)).measurable
  have hsqc : Continuous fun x : PiLp 2 (fun _ : Fin m => EuclideanSpace ℝ (Fin (M + 1))) => ‖x‖ ^ 2 := by
    fun_prop
  have hmom := fun n => tup_sq (P := D.Pg (ι n) (κ n)) (y := fun ω i => D.tv M ω (e n i))
    fun i => (tv_sq Z hM n (e n i)).1
  have h := W2.tendsto_integral_subquad (traj_chaos Z hM e he)
    (H := m * ((D.pop M).α * (D.pop M).HS (D.pop M).fp))
    (fun n => (integrable_tupPM (hy n) hsqc).2 (hmom n).1)
    (fun n => by
      rw [integral_tupPM (hy n) hsqc, (hmom n).2]
      calc _ ≤ ∑ _i : Fin m, (D.pop M).α * (D.pop M).HS (D.pop M).fp :=
            sum_le_sum fun i _ => (tv_sq Z hM n (e n i)).2
        _ = _ := by simp)
    (integrable_sq_piLaw _ (D.integrable_sq_dmft M) m) hΦ hsq
  simp_rw [integral_tupPM (hy _) hΦ] at h
  exact h

end GDPop

namespace SGDPop

variable {M : ℕ} {D : SGDPop M}
variable {ι κ : ℕ → Type*} [∀ n, Fintype (ι n)] [∀ n, Fintype (κ n)]
  [∀ n, DecidableEq (ι n)] [∀ n, DecidableEq (κ n)] [∀ n, Nonempty (ι n)] [∀ n, Nonempty (κ n)]
variable {R : ∀ n, Measure ((ι n → Inp M) × (κ n → Inp M))} [∀ n, IsProbabilityMeasure (R n)]

/-- **`thm:sgd`: propagation of chaos for bounded test functions, continuous a.e.**, if the inputs are exchangeable
over `j`. -/
theorem traj_chaos_aecont (Z : Grow D.α ι κ) (hM : 0 < M) (I : D.pop.Inputs R) (hR : PopProb.InvR R) {m : ℕ}
    (e : ∀ n, Fin m → κ n) (he : ∀ n, Function.Injective (e n))
    (Φ : (PiLp 2 fun _ : Fin m => EuclideanSpace ℝ (TI M)) → ℝ) (hΦm : Measurable Φ) {B : ℝ}
    (hB : ∀ x, |Φ x| ≤ B) (hc : ∀ᵐ x ∂(W2.piLaw D.dmft m), ContinuousAt Φ x) :
    Tendsto (fun n => ∫ ω, Φ (toLp 2 fun i => D.trv ω (e n i)) ∂(Ps (ι n) (κ n) (R n))) atTop
      (𝓝 (∫ x, Φ x ∂(W2.piLaw D.dmft m))) := by
  have hP : ∀ n, IsProbabilityMeasure (Ps (ι n) (κ n) (R n)) := fun n => inferInstance
  have hm : ∀ n (j : κ n), Measurable fun ω : Ωs (ι n) (κ n) M => D.trv ω j := fun n j =>
    (D.continuous_trv j).measurable
  have hex : ∀ n, W2.Exch (Ps (ι n) (κ n) (R n)) fun ω (j : κ n) => D.trv ω j := fun n => exch_trv I hR n
  have hw : ∀ (g : EuclideanSpace ℝ (TI M) → ℝ) (B : ℝ), Continuous g → (∀ x, |g x| ≤ B) →
      W2.ConvP (fun n => Ps (ι n) (κ n) (R n)) (fun n ω => empM fun j : κ n => D.trv ω j) D.dmft g :=
    fun g B hg hB => (traj_weak Z hM I).1 g B hg.measurable hB (ae_of_all _ fun x => hg.continuousAt)
  exact W2.chaos_aecont hP _ hm hex (Z.sizes hM).hp hw e he Φ hΦm hB hc

end SGDPop

end FrozenCGMT.MSR
