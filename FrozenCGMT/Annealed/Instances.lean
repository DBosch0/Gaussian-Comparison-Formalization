/-
**`thm:obs` and `cor:obs-smooth` (annealed) for the BEN, regularised and ridge actions**, with Gaussian row inputs.

`ObsAnn` and `ObsSmoothAnn` are the conclusions of `PopSol.obs_paper` and `PopSol.obs_smooth_paper`. The only extra
hypothesis of those theorems is the smoothness in the row input (`RowC1`), which is checked here:
* Galerkin BEN, without and with a strongly convex regulariser (`thm:ben-K`, `thm:reg`): the labels enter linearly, and
  the `R`-rows have no input;
* ridge (`thm:ridge`): the inputs of both sides enter linearly.
-/
import FrozenCGMT.Annealed.Paper
import FrozenCGMT.Convex.ClassB
import FrozenCGMT.BEN.Full
import FrozenCGMT.Ridge.Action

open MeasureTheory ProbabilityTheory RealInnerProductSpace FrozenCGMT.Bridge FrozenCGMT.Est

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 400000

namespace FrozenCGMT.Annealed

section Def

variable {K : Type*} [Fintype K] [DecidableEq K] [Nonempty K]
  {EL ER : Type*} [NormedAddCommGroup EL] [NormedSpace ℝ EL] [FiniteDimensional ℝ EL] [MeasurableSpace EL]
  [BorelSpace EL] [SecondCountableTopology EL] [CompleteSpace EL]
  [NormedAddCommGroup ER] [NormedSpace ℝ ER] [FiniteDimensional ℝ ER] [MeasurableSpace ER]
  [BorelSpace ER] [SecondCountableTopology ER] [CompleteSpace ER]
  {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  {FL : RowSide EL K} {FR : RowSide ER K} {PL : Measure EL} {PR : Measure ER} [IsGaussian PL] [IsGaussian PR]
  {Q : Consts ι κ} {a b : ℕ → Type} [∀ n, Fintype (a n)] [∀ n, Fintype (b n)] [∀ n, DecidableEq (a n)]
  [∀ n, DecidableEq (b n)] [∀ n, Nonempty (a n)] [∀ n, Nonempty (b n)]

/-- The conclusion of `thm:obs` along the models `S.seqFam`. -/
def ObsAnn (S : PopSol Q FL FR PL PR) (H : PopHyp Q FL FR PL PR)
    (Qn : ∀ n, Consts (a n) (b n)) (hs : ∀ n, SameScalars (Qn n) Q) (x : EL) (y : ER) : Prop :=
    ∃ C : ℝ, ∀ n (o : (a n → EL) × (b n → ER) → Frozen.Obs (EuclideanSpace ℝ ((a n ⊕ b n) × K))), MeasObs o →
      ∀ M₁ M₂ : ℝ, 0 ≤ M₁ → 0 ≤ M₂ →
      (∃ (c : ℝ) (m : ℕ), 0 ≤ c ∧ ∀ w z, |(o w).Φ z| ≤ c * (1 + ‖z‖ + ‖w‖) ^ m ∧
        ‖(o w).gΦ z‖ ≤ c * (1 + ‖z‖ + ‖w‖) ^ m ∧ ‖fderiv ℝ (o w).gΦ z‖ ≤ c * (1 + ‖z‖ + ‖w‖) ^ m) →
      (∀ s ∈ Set.Ioo (0:ℝ) 1, ∫ p, ‖(o p.1).gΦ (((S.seqFam H Qn hs x y n).m p.1).X (Frozen.Core.thS s p.2))‖ ^ 4
        ∂(PA (a n) (b n) PL PR _) ≤ M₁ ^ 4) →
      (∀ s ∈ Set.Ioo (0:ℝ) 1, ∫ p, ‖fderiv ℝ (o p.1).gΦ
        (((S.seqFam H Qn hs x y n).m p.1).X (Frozen.Core.thS s p.2))‖ ^ 2 ∂(PA (a n) (b n) PL PR _) ≤ M₂ ^ 2) →
      ∀ s ∈ Set.Icc (0:ℝ) 1,
        |∫ p, (o p.1).Φ (((S.seqFam H Qn hs x y n).m p.1).X (Frozen.Core.thS s p.2)) ∂(PA (a n) (b n) PL PR _) -
          ∫ p, (o p.1).Φ (((S.seqFam H Qn hs x y n).m p.1).X (Frozen.Core.thS 0 p.2))
            ∂(PA (a n) (b n) PL PR _)| ≤
          C * (M₁ + Real.sqrt (Fintype.card (a n)) * M₂)

/-- The conclusion of `cor:obs-smooth` along the models `S.seqFam`. -/
def ObsSmoothAnn (S : PopSol Q FL FR PL PR) (H : PopHyp Q FL FR PL PR)
    (Qn : ∀ n, Consts (a n) (b n)) (hs : ∀ n, SameScalars (Qn n) Q) (x : EL) (y : ER)
    (cζ : ℝ) (q : ℕ) : Prop :=
    ∃ C : ℝ, ∀ n (o : (a n → EL) × (b n → ER) → Frozen.Obs (EuclideanSpace ℝ ((a n ⊕ b n) × K))), MeasObs o →
      ObsNormA o (Qn n) (fun ξ => ‖ξ‖ ^ 2) (fun ς => ‖ς‖ ^ 2) cζ q →
      (∃ (c : ℝ) (m : ℕ), ∀ w, |(o w).Φ 0| ≤ c * (1 + ‖w‖) ^ m) →
      ∀ s ∈ Set.Icc (0:ℝ) 1,
        |∫ p, (o p.1).Φ (((S.seqFam H Qn hs x y n).m p.1).X (Frozen.Core.thS s p.2)) ∂(PA (a n) (b n) PL PR _) -
          ∫ p, (o p.1).Φ (((S.seqFam H Qn hs x y n).m p.1).X (Frozen.Core.thS 0 p.2))
            ∂(PA (a n) (b n) PL PR _)| ≤ C / Real.sqrt (Fintype.card (a n)) ∧
        (ObsW o (Qn n) (fun ξ => ‖ξ‖ ^ 2) (fun ς => ‖ς‖ ^ 2) cζ q →
          MemLp (fun p : ((a n → EL) × (b n → ER)) × (Fin (NC (a n) (b n) K + 1) → ℝ) =>
            (o p.1).Φ (((S.seqFam H Qn hs x y n).m p.1).X (Frozen.Core.thS s p.2))) 2 (PA (a n) (b n) PL PR _) ∧
          variance (fun p : ((a n → EL) × (b n → ER)) × (Fin (NC (a n) (b n) K + 1) → ℝ) =>
            (o p.1).Φ (((S.seqFam H Qn hs x y n).m p.1).X (Frozen.Core.thS s p.2))) (PA (a n) (b n) PL PR _) ≤
              C / Fintype.card (a n) ∧
          ∀ t : ℝ, 0 < t → (PA (a n) (b n) PL PR _) {p | (C + t) / Real.sqrt (Fintype.card (a n)) ≤
            |(o p.1).Φ (((S.seqFam H Qn hs x y n).m p.1).X (Frozen.Core.thS s p.2)) -
              ∫ p, (o p.1).Φ (((S.seqFam H Qn hs x y n).m p.1).X (Frozen.Core.thS 0 p.2))
                ∂(PA (a n) (b n) PL PR _)|} ≤ ENNReal.ofReal (C / t ^ 2))

/-- Both conclusions hold when the row gradients are smooth in the (Gaussian) row inputs. -/
theorem obs_both (S : PopSol Q FL FR PL PR) (H : PopHyp Q FL FR PL PR) {Cξ : ℝ}
    (hL : RowC1 FL Cξ) (hR : RowC1 FR Cξ) (Qn : ∀ n, Consts (a n) (b n))
    (hs : ∀ n, SameScalars (Qn n) Q) (x : EL) (y : ER) :
    ObsAnn S H Qn hs x y ∧ ∀ cζ : ℝ, 0 ≤ cζ → ∀ q : ℕ, ObsSmoothAnn S H Qn hs x y cζ q :=
  ⟨PopSol.obs_paper S H hL hR Qn hs x y, fun _ h q => PopSol.obs_smooth_paper S H hL hR Qn hs x y h q⟩

lemma RowC1.mono {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {G : RowSide E K} {C C' : ℝ}
    (h : RowC1 G C) (hC : C ≤ C') : RowC1 G C' := ⟨h.hC1, fun ξ y => (h.hξ ξ y).trans hC⟩

/-- Quadratic rows with a linear input. -/
lemma rowC1_quad {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (F : Ridge.QuadSide E K) :
    RowC1 F.toSide ‖F.b‖ where
  hC1 := by
    show ContDiff ℝ 1 fun p : E × EuclideanSpace ℝ K => F.A p.2 + F.b p.1
    fun_prop
  hξ ξ y := by
    have h : HasFDerivAt (fun ξ => F.toSide.g ξ y) F.b ξ := F.b.hasFDerivAt.const_add (F.A y)
    rw [h.fderiv]

end Def

section Inst

open FrozenCGMT.BENRow FrozenCGMT.BENP

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] {Kg : ℕ} [NeZero Kg]
  {Q : Consts ι κ} {a b : ℕ → Type} [∀ n, Fintype (a n)] [∀ n, Fintype (b n)] [∀ n, DecidableEq (a n)]
  [∀ n, DecidableEq (b n)] [∀ n, Nonempty (a n)] [∀ n, Nonempty (b n)]
  (Qn : ∀ n, Consts (a n) (b n)) (hs : ∀ n, SameScalars (Qn n) Q)

section BEN

variable {ψ : ℝ → ℝ} {A κ' B₃' B₄' : ℝ} (H : PsiHyp ψ A κ' B₃' B₄') {T : ℝ} (hT : 0 < T)
  (PL : Measure ℝ) [IsGaussian PL]

/-- **`thm:obs` and `cor:obs-smooth` for the Galerkin BEN action** (`thm:ben-K`), with Gaussian labels. -/
theorem ben_K_obs {lam : ℝ} (hlam : 0 < lam)
    (S : PopSol Q (sideL H hT hlam (Kg := Kg)) (sideR H hT hlam (Kg := Kg)) PL (Measure.dirac ()))
    (HP : PopHyp Q (sideL H hT hlam (Kg := Kg)) (sideR H hT hlam (Kg := Kg)) PL (Measure.dirac ())) :
    ObsAnn S HP Qn hs (0:ℝ) () ∧ ∀ cζ : ℝ, 0 ≤ cζ → ∀ q : ℕ, ObsSmoothAnn S HP Qn hs (0:ℝ) () cζ q :=
  obs_both S HP (rowC1_L (T := T) (ψ := ψ) rfl (HP.regL.hc 0)) (rowC1_unit (HP.regR.hc ()) (norm_nonneg _))
    Qn hs 0 ()

/-- **`thm:obs` and `cor:obs-smooth` for a strongly convex regulariser** (`thm:reg` at fixed `K`), with Gaussian
labels. -/
theorem reg_obs {r : ℝ → ℝ} {Ar Mr B₃ B₄ : ℝ} (Hr : PsiHyp r Ar Mr B₃ B₄)
    (S : RegSol (Kg := Kg) Hr T H hT Q PL)
    (HP : PopHyp Q (sideL H hT Hr.inv_pos (Kg := Kg)) (sideRreg Hr T H.hA hT (Kg := Kg)) PL (Measure.dirac ())) :
    ObsAnn S HP Qn hs (0:ℝ) () ∧ ∀ cζ : ℝ, 0 ≤ cζ → ∀ q : ℕ, ObsSmoothAnn S HP Qn hs (0:ℝ) () cζ q :=
  obs_both S HP (rowC1_L (T := T) (ψ := ψ) rfl (HP.regL.hc 0)) (rowC1_unit (HP.regR.hc ()) (norm_nonneg _))
    Qn hs 0 ()

end BEN

/-- **`thm:obs` and `cor:obs-smooth` for the ridge action** (`thm:ridge`), with Gaussian row inputs. -/
theorem ridge_obs (P : Ridge.Par) {PL PR : Measure (ℝ × EuclideanSpace ℝ (Fin Kg))} [IsGaussian PL] [IsGaussian PR]
    (S : PopSol Q (Ridge.ridgeL (Kg := Kg) P).toSide (Ridge.ridgeR P).toSide PL PR)
    (HP : PopHyp Q (Ridge.ridgeL (Kg := Kg) P).toSide (Ridge.ridgeR P).toSide PL PR) :
    ObsAnn S HP Qn hs 0 0 ∧ ∀ cζ : ℝ, 0 ≤ cζ → ∀ q : ℕ, ObsSmoothAnn S HP Qn hs 0 0 cζ q :=
  obs_both S HP ((rowC1_quad _).mono (le_max_left _ _)) ((rowC1_quad _).mono (le_max_right _ _)) Qn hs 0 0

end Inst

end FrozenCGMT.Annealed
