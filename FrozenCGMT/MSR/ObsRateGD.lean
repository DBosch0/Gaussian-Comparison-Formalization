/-
**`thm:obs`, `cor:obs-smooth` and the joint bounds on the order parameters, for gradient descent and SGD.**

These are the statements of `MSR/ObsRate` for `GDPop` (`thm:nonconvex`) and `SGDPop` (`thm:sgd`, i.i.d. inputs):

* `GDPop.obs_gd`, `SGDPop.obs_sgd` (`thm:obs`);
* `GDPop.obs_smooth_gd`, `SGDPop.obs_smooth_sgd` (`cor:obs-smooth`);
* **`GDPop.order_joint_gd`**, **`SGDPop.order_joint_sgd`**: all the order parameters are `O_P(n^{-1/2})`-close to the DMFT
  fixed point, jointly over `X` and the row inputs.
-/
import FrozenCGMT.MSR.ObsRate
import FrozenCGMT.MSR.SGDLimit

open Matrix Finset RealInnerProductSpace FrozenCGMT.Gauss MeasureTheory WithLp ProbabilityTheory

set_option linter.unusedSectionVars false
set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000

namespace FrozenCGMT.MSR

open FrozenCGMT.Bridge
open FrozenCGMT.Est (Consts)

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

local notation "θs" => Frozen.Core.thS

/-- The conclusion of `thm:obs` for one frozen path: `|E ζ(x₁) − E ζ(x₀)| ≤ C (M₁ + √n M₂)`. -/
def ObsConcl {K τ : Type*} [Fintype K] [DecidableEq K] [Fintype τ] (P : MProb ι κ K τ) (Q : Consts ι κ)
    (C : ℝ) : Prop :=
  ∀ (o : Frozen.Obs (EuclideanSpace ℝ ((ι ⊕ κ) × K))) (M₁ M₂ : ℝ), 0 ≤ M₁ → 0 ≤ M₂ →
    (∀ s ∈ Set.Ioo (0:ℝ) 1, ∫ g, ‖o.gΦ (P.core.X (θs s g))‖ ^ 4 ∂(gaussPi (NC ι κ K + 1)) ≤ M₁ ^ 4) →
    (∀ s ∈ Set.Ioo (0:ℝ) 1, ∫ g, ‖fderiv ℝ o.gΦ (P.core.X (θs s g))‖ ^ 2
      ∂(gaussPi (NC ι κ K + 1)) ≤ M₂ ^ 2) →
    |∫ g, o.Φ (P.core.X (θs 1 g)) ∂(gaussPi (NC ι κ K + 1)) -
      ∫ g, o.Φ (P.core.X (θs 0 g)) ∂(gaussPi (NC ι κ K + 1))| ≤ C * (M₁ + Q.s * M₂)

/-- The conclusion of `cor:obs-smooth` for one frozen path. `R q` bounds a power `q` of `1 + ‖x‖/√n` in `L⁴`. -/
def SmoothConcl {K τ : Type*} [Fintype K] [DecidableEq K] [Fintype τ] (P : MProb ι κ K τ) (Q : Consts ι κ)
    (C Cv : ℝ) (R : ℕ → ℝ) : Prop :=
  ∀ (o : Frozen.Obs (EuclideanSpace ℝ ((ι ⊕ κ) × K))) (Cζ : ℝ) (q : ℕ), 0 ≤ Cζ →
    (∀ z, ‖o.gΦ z‖ ≤ Cζ / Q.s * (1 + ‖z‖ / Q.s) ^ q) →
    (∀ z, ‖fderiv ℝ o.gΦ z‖ ≤ Cζ / (Fintype.card ι : ℝ) * (1 + ‖z‖ / Q.s) ^ q) →
    |∫ g, o.Φ (P.core.X (θs 1 g)) ∂(gaussPi (NC ι κ K + 1)) -
      ∫ g, o.Φ (P.core.X (θs 0 g)) ∂(gaussPi (NC ι κ K + 1))| ≤ C * (2 * (Cζ * R q)) / Q.s ∧
    (∀ s ∈ Set.Icc (0:ℝ) 1, ∫ g, o.Φ (P.core.X (θs s g)) ^ 2 ∂(gaussPi (NC ι κ K + 1)) -
      (∫ g, o.Φ (P.core.X (θs s g)) ∂(gaussPi (NC ι κ K + 1))) ^ 2 ≤
        Cv * (Cζ * R q) ^ 2 / (Fintype.card ι : ℝ)) ∧
    ∀ t : ℝ, 0 < t → gaussPi (NC ι κ K + 1) {g | (C * (2 * (Cζ * R q)) + t) / Q.s ≤
      |o.Φ (P.core.X (θs 1 g)) - ∫ g, o.Φ (P.core.X (θs 0 g)) ∂(gaussPi (NC ι κ K + 1))|} ≤
      ENNReal.ofReal (Cv * (Cζ * R q) ^ 2 / t ^ 2)

namespace GDPop

variable (D : GDPop) {M : ℕ} {Q : Consts ι κ} {d : ℝ}

/-- **`thm:obs` for gradient descent**, on the good row inputs. -/
theorem obs_gd (hM : 0 < M) (H : (D.pop M).QHyps Q) (hd : 0 ≤ d) {ξ : ι → ℝ} {ς : κ → ℝ}
    (hL : D.GoodL M Q d ξ) (hR : D.GoodR M Q d ς) :
    ObsConcl (D.path M ξ ς) Q ((D.pop M).KObs (D.fp M) Q d) := fun o _ _ m1 m2 h1 h2 =>
  (D.pop M).obs_msr H ⟨_, mem_U ⟨0, hM⟩⟩ (D.pop M).fp_spec hd ⟨hL, hR⟩ o m1 m2 h1 h2

/-- **`cor:obs-smooth` for gradient descent**, on the good row inputs. -/
theorem obs_smooth_gd (hM : 0 < M) (H : (D.pop M).QHyps Q) (hd : 0 ≤ d) {ξ : ι → ℝ} {ς : κ → ℝ}
    (hL : D.GoodL M Q d ξ) (hR : D.GoodR M Q d ς) :
    SmoothConcl (D.path M ξ ς) Q ((D.pop M).KObs (D.fp M) Q d) ((D.pop M).KVar (D.fp M) Q d)
      (fun q => Real.sqrt (Real.sqrt ((D.pop M).MoR (D.fp M) d (q + 1)))) := fun o _ q hC h1 h2 =>
  (D.pop M).obs_smooth_msr H ⟨_, mem_U ⟨0, hM⟩⟩ (D.pop M).fp_spec hd ⟨hL, hR⟩ o hC q h1 h2

/-- **The order parameters of gradient descent are `O_P(n^{-1/2})`-close to those of DMFT**, jointly over `X` and the row
inputs. `errG d = O(1/d²)`, and no constant depends on `n`. -/
theorem order_joint_gd [Nonempty ι] [Nonempty κ] (hM : 0 < M) (H : (D.pop M).QHyps Q) (hd : 0 < d)
    (i : Fin 4 × GK M × GK M) {t : ℝ} (ht : 0 < t) :
    (D.pop M).PJ ι κ {q | ((D.pop M).Ebd (D.fp M) Q d + t) / Q.s ≤
      |Mask.entC (D.path M q.1.1 q.1.2).core (gdCols M).A i (θs 1 q.2) -
        ![(D.fp M).QL i.2.1 i.2.2, (D.fp M).QR i.2.1 i.2.2, (D.fp M).χL i.2.1 i.2.2,
          (D.fp M).χR i.2.1 i.2.2] i.1|} ≤
      (D.pop M).errG (D.fp M) d + ENNReal.ofReal ((D.pop M).Vb (D.fp M) Q d / t ^ 2) :=
  (D.pop M).order_joint (D.fp M) H ⟨_, mem_U ⟨0, hM⟩⟩ (D.pop M).fp_spec (D.memL M) (D.memR M) hd i ht

end GDPop

namespace SGDPop

variable {M : ℕ} (D : SGDPop M) {Q : Consts ι κ} {d : ℝ}

/-- **`thm:obs` for SGD**, on the good row inputs. -/
theorem obs_sgd (hM : 0 < M) (H : D.pop.QHyps Q) (hd : 0 ≤ d) {ξ : ι → Inp M} {ς : κ → Inp M}
    (G : D.pop.GoodS D.pop.fp Q d (ξ, ς)) :
    ObsConcl (D.path D.pop.fp ξ ς) Q (D.pop.KObs D.pop.fp Q d) := fun o _ _ m1 m2 h1 h2 =>
  D.pop.obs_msr H ⟨_, memS_U ⟨0, hM⟩⟩ D.pop.fp_spec hd G o m1 m2 h1 h2

/-- **`cor:obs-smooth` for SGD**, on the good row inputs. -/
theorem obs_smooth_sgd (hM : 0 < M) (H : D.pop.QHyps Q) (hd : 0 ≤ d) {ξ : ι → Inp M} {ς : κ → Inp M}
    (G : D.pop.GoodS D.pop.fp Q d (ξ, ς)) :
    SmoothConcl (D.path D.pop.fp ξ ς) Q (D.pop.KObs D.pop.fp Q d) (D.pop.KVar D.pop.fp Q d)
      (fun q => Real.sqrt (Real.sqrt (D.pop.MoR D.pop.fp d (q + 1)))) := fun o _ q hC h1 h2 =>
  D.pop.obs_smooth_msr H ⟨_, memS_U ⟨0, hM⟩⟩ D.pop.fp_spec hd G o hC q h1 h2

/-- **The order parameters of SGD are `O_P(n^{-1/2})`-close to those of DMFT**, jointly over `X` and the i.i.d. row
inputs, which contain the masks. -/
theorem order_joint_sgd [Nonempty ι] [Nonempty κ] (hM : 0 < M) (H : D.pop.QHyps Q) (hd : 0 < d)
    (i : Fin 4 × SK M × SK M) {t : ℝ} (ht : 0 < t) :
    D.pop.PJ ι κ {q | (D.pop.Ebd D.pop.fp Q d + t) / Q.s ≤
      |Mask.entC (D.path D.pop.fp q.1.1 q.1.2).core (sgdCols M).A i (θs 1 q.2) -
        ![D.pop.fp.QL i.2.1 i.2.2, D.pop.fp.QR i.2.1 i.2.2, D.pop.fp.χL i.2.1 i.2.2,
          D.pop.fp.χR i.2.1 i.2.2] i.1|} ≤
      D.pop.errG D.pop.fp d + ENNReal.ofReal (D.pop.Vb D.pop.fp Q d / t ^ 2) :=
  D.pop.order_joint D.pop.fp H ⟨_, memS_U ⟨0, hM⟩⟩ D.pop.fp_spec D.memL D.memR hd i ht

end SGDPop

end FrozenCGMT.MSR
