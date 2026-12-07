/-
**`thm:obs-w2`(i)–(iii) and `cor:chaos` at fixed `K` for general parametric losses `ℓ(z; y)`**
(extending `BEN/RowLGen` and `Convex/GenLoss`).

* `regGen_seqHyp`: every sequence of sizes satisfies `SeqHyp` for parametric `L`-rows `PsiFamHyp` and
  strongly convex `r`.
* `regGen_w2`, `regGen_w2_test`, `regGen_w2_testR`: `thm:obs-w2`(i)–(ii) (convergence in `W₂` and against
  bounded a.e.-continuous / quadratically growing test functions of `(ξ_i, ℓ_i)` and `((), ρ_j)`).
* `regGen_rates`: `thm:obs-w2`(iii) (`O(n^{-1/2})` and `O(n^{-1/4})` rates).
* `regGen_chaos`, `regGen_chaos_aecont`: `cor:chaos` (joint propagation of chaos for `(ξ_i, ℓ_i)` and
  `((), ρ_j)` against subquadratic and bounded a.e.-continuous test functions).
* `genLoss_fixedK_seqHyp`, `genLoss_fixedK_w2`, `genLoss_fixedK_rates`, `genLoss_fixedK_chaos`: the same
  conclusions for any merely convex parametric loss `GenLossHyp ℓ A B₃ B₄` and merely convex regulariser
  `LossHyp r L C₃ C₄` at every regularisation `(ε, δ, K)`.
-/
import FrozenCGMT.Convex.GenLoss

open MeasureTheory RealInnerProductSpace Matrix FrozenCGMT.Bridge Filter Topology WithLp

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000

namespace FrozenCGMT.BENRow

variable {Kg : ℕ} [NeZero Kg]

local notation "Ib" => Fin Kg ⊕ Fin Kg
local notation "EB" => EuclideanSpace ℝ (Fin Kg ⊕ Fin Kg)

section RegGenSeq

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  [Nonempty ι] [Nonempty κ]
  {Ξ : Type*} [TopologicalSpace Ξ] [MeasurableSpace Ξ] [OpensMeasurableSpace Ξ] [SecondCountableTopology Ξ]
  {r : ℝ → ℝ} {Ar Mr B₃ B₄ : ℝ} (Hr : PsiHyp r Ar Mr B₃ B₄) (T : ℝ)
  {ψ : Ξ → ℝ → ℝ} {A κ' B₃' B₄' : ℝ} (H : PsiFamHyp ψ A κ' B₃' B₄') (hT : 0 < T)
  {Q : Est.Consts ι κ} (hμ : Q.μ = min (1 / Ar) (1 / A))
  (h3L : c3L T B₃' (Kg := Kg) ≤ Q.c₃) (h4L : c4L T B₄' (Kg := Kg) ≤ Q.c₄)
  (h3R : c3R (Kg := Kg) T B₃ ≤ Q.c₃) (h4R : c4R (Kg := Kg) T B₄ ≤ Q.c₄) (hQ : RowData.QOk Q)
  (PL : Measure Ξ) [IsProbabilityMeasure PL]
  (h2 : Integrable (fun ξ => |iteratedDeriv 1 (ψ ξ) 0| ^ 2) PL)
  (h4 : Integrable (fun ξ => |iteratedDeriv 1 (ψ ξ) 0| ^ 4) PL)
  (S : PopSol Q (sideLGen H hT Hr.inv_pos (Kg := Kg))
    (sideRreg Hr T H.hA hT (Kg := Kg)) PL (Measure.dirac ()))
  {a b : ℕ → Type} [∀ n, Fintype (a n)] [∀ n, Fintype (b n)] [∀ n, DecidableEq (a n)]
  [∀ n, DecidableEq (b n)] [∀ n, Nonempty (a n)] [∀ n, Nonempty (b n)]
  (Qn : ∀ n, Est.Consts (a n) (b n)) (hs : ∀ n, SameScalars (Qn n) Q)
  (x₀ : Ξ)
  (hn : Tendsto (fun n => (Fintype.card (a n) : ℝ)) atTop atTop)

/-- The models of parametric `thm:reg` along a sequence of sizes, at one fixed point. -/
noncomputable abbrev regGenF (n : ℕ) :=
  S.seqFam (popHypRegGen Hr T H hT Q hμ h3L h4L h3R h4R hQ PL h2) Qn hs x₀ () n

include h4 hn in
/-- **Every sequence of sizes satisfies `SeqHyp`** for parametric `L`-rows `PsiFamHyp` and strongly convex `r`. -/
theorem regGen_seqHyp :
    SeqHyp (regGenF Hr T H hT hμ h3L h4L h3R h4R hQ PL h2 S Qn hs x₀) PL (Measure.dirac ()) :=
  S.seqHyp (popHypRegGen Hr T H hT Q hμ h3L h4L h3R h4R hQ PL h2)
    (integrable_gLGen_zero_pow H hT Hr.inv_pos 4 h4)
    (integrable_const (‖gReg (Kg := Kg) r T 0‖ ^ 4)) Qn hs x₀ () hn

end RegGenSeq

section RegGenNormed

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  [Nonempty ι] [Nonempty κ]
  {Ξ : Type*} [NormedAddCommGroup Ξ] [NormedSpace ℝ Ξ] [ProperSpace Ξ]
  [MeasurableSpace Ξ] [BorelSpace Ξ] [SecondCountableTopology Ξ]
  {r : ℝ → ℝ} {Ar Mr B₃ B₄ : ℝ} (Hr : PsiHyp r Ar Mr B₃ B₄) (T : ℝ)
  {ψ : Ξ → ℝ → ℝ} {A κ' B₃' B₄' : ℝ} (H : PsiFamHyp ψ A κ' B₃' B₄') (hT : 0 < T)
  {Q : Est.Consts ι κ} (hμ : Q.μ = min (1 / Ar) (1 / A))
  (h3L : c3L T B₃' (Kg := Kg) ≤ Q.c₃) (h4L : c4L T B₄' (Kg := Kg) ≤ Q.c₄)
  (h3R : c3R (Kg := Kg) T B₃ ≤ Q.c₃) (h4R : c4R (Kg := Kg) T B₄ ≤ Q.c₄) (hQ : RowData.QOk Q)
  (PL : Measure Ξ) [IsProbabilityMeasure PL]
  (h2 : Integrable (fun ξ => |iteratedDeriv 1 (ψ ξ) 0| ^ 2) PL)
  (h4 : Integrable (fun ξ => |iteratedDeriv 1 (ψ ξ) 0| ^ 4) PL)
  (hξ4 : Integrable (fun ξ : Ξ => ‖ξ‖ ^ 4) PL)
  (S : PopSol Q (sideLGen H hT Hr.inv_pos (Kg := Kg))
    (sideRreg Hr T H.hA hT (Kg := Kg)) PL (Measure.dirac ()))
  {a b : ℕ → Type} [∀ n, Fintype (a n)] [∀ n, Fintype (b n)] [∀ n, DecidableEq (a n)]
  [∀ n, DecidableEq (b n)] [∀ n, Nonempty (a n)] [∀ n, Nonempty (b n)]
  (Qn : ∀ n, Est.Consts (a n) (b n)) (hs : ∀ n, SameScalars (Qn n) Q)
  (hn : Tendsto (fun n => (Fintype.card (a n) : ℝ)) atTop atTop)

include h4 hξ4 hn in
/-- **`thm:obs-w2`(i) for parametric `L`-rows**: `W₂` convergence in probability of the empirical laws of
`(ξ_i, ℓ_i)` and `((), ρ_j)`. -/
theorem regGen_w2 (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n => Pn (ι := a) (κ := b) (N := fun n => NC (a n) (b n) Ib) PL (Measure.dirac ()) n
      {ω | ENNReal.ofReal ε ≤ W2.W2sq
        (empJ (regGenF Hr T H hT hμ h3L h4L h3R h4R hQ PL h2 S Qn hs 0) n ω)
        (jointLaw ((sideLGen H hT Hr.inv_pos (Kg := Kg)).withT S.tL) S.QR PL)}) atTop (𝓝 0) ∧
    Tendsto (fun n => Pn (ι := a) (κ := b) (N := fun n => NC (a n) (b n) Ib) PL (Measure.dirac ()) n
      {ω | ENNReal.ofReal ε ≤ W2.W2sq
        (empJR (regGenF Hr T H hT hμ h3L h4L h3R h4R hQ PL h2 S Qn hs 0) n ω)
        (jointLaw ((sideRreg Hr T H.hA hT (Kg := Kg)).withT S.tR) ((Qn 0).α • S.QL) (Measure.dirac ()))})
      atTop (𝓝 0) :=
  have hS := regGen_seqHyp Hr T H hT hμ h3L h4L h3R h4R hQ PL h2 h4 S Qn hs 0 hn
  ⟨seq_joint_w2 hS hξ4 ε hε,
    seqR_joint_w2 hS (integrable_const (‖(() : Unit)‖ ^ 4)) ε hε⟩

include h4 hξ4 in
/-- **`thm:obs-w2`(iii) for parametric `L`-rows**: `O(n^{-1/2})` (`C²` families) and `O(n^{-1/4})`
(pseudo-Lipschitz families) rates. -/
theorem regGen_rates (w₀ : (ι → Ξ) × (κ → Unit)) :
    Rates (S.family (popHypRegGen Hr T H hT Q hμ h3L h4L h3R h4R hQ PL h2) w₀) PL (Measure.dirac ()) :=
  (S.family (popHypRegGen Hr T H hT Q hμ h3L h4L h3R h4R hQ PL h2) w₀).rates PL (Measure.dirac ())
    (S.popFP _ w₀.1 w₀.2)
    (integrable_gLGen_zero_pow H hT Hr.inv_pos 4 h4)
    (integrable_const (‖gReg (Kg := Kg) r T 0‖ ^ 4))
    hξ4 (integrable_const (‖(() : Unit)‖ ^ 4))

end RegGenNormed

section RegGenChaos

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  [Nonempty ι] [Nonempty κ]
  {Ξ : Type*} [NormedAddCommGroup Ξ] [InnerProductSpace ℝ Ξ] [FiniteDimensional ℝ Ξ]
  [MeasurableSpace Ξ] [BorelSpace Ξ] [SecondCountableTopology Ξ]
  {r : ℝ → ℝ} {Ar Mr B₃ B₄ : ℝ} (Hr : PsiHyp r Ar Mr B₃ B₄) (T : ℝ)
  {ψ : Ξ → ℝ → ℝ} {A κ' B₃' B₄' : ℝ} (H : PsiFamHyp ψ A κ' B₃' B₄') (hT : 0 < T)
  {Q : Est.Consts ι κ} (hμ : Q.μ = min (1 / Ar) (1 / A))
  (h3L : c3L T B₃' (Kg := Kg) ≤ Q.c₃) (h4L : c4L T B₄' (Kg := Kg) ≤ Q.c₄)
  (h3R : c3R (Kg := Kg) T B₃ ≤ Q.c₃) (h4R : c4R (Kg := Kg) T B₄ ≤ Q.c₄) (hQ : RowData.QOk Q)
  (PL : Measure Ξ) [IsProbabilityMeasure PL]
  (h2 : Integrable (fun ξ => |iteratedDeriv 1 (ψ ξ) 0| ^ 2) PL)
  (h4 : Integrable (fun ξ => |iteratedDeriv 1 (ψ ξ) 0| ^ 4) PL)
  (hξ2 : Integrable (fun ξ : Ξ => ‖ξ‖ ^ 2) PL)
  (S : PopSol Q (sideLGen H hT Hr.inv_pos (Kg := Kg))
    (sideRreg Hr T H.hA hT (Kg := Kg)) PL (Measure.dirac ()))
  {a b : ℕ → Type} [∀ n, Fintype (a n)] [∀ n, Fintype (b n)] [∀ n, DecidableEq (a n)]
  [∀ n, DecidableEq (b n)] [∀ n, Nonempty (a n)] [∀ n, Nonempty (b n)]
  (Qn : ∀ n, Est.Consts (a n) (b n)) (hs : ∀ n, SameScalars (Qn n) Q)
  (hn : Tendsto (fun n => (Fintype.card (a n) : ℝ)) atTop atTop)

include h4 hξ2 hn in
/-- **`cor:chaos` for parametric `L`-rows**: finitely many `(ξ_i, ℓ_i)` and `((), ρ_j)` pairs are
asymptotically independent with the decoupled laws against continuous `Φ = o(‖x‖²)`. -/
theorem regGen_chaos {m m' : ℕ} (e : ∀ n, Fin m → a n) (he : ∀ n, Function.Injective (e n))
    (e' : ∀ n, Fin m' → b n) (he' : ∀ n, Function.Injective (e' n))
    (Φ : WithLp 2 ((PiLp 2 fun _ : Fin m => WithLp 2 (Ξ × EB)) ×
      (PiLp 2 fun _ : Fin m' => WithLp 2 (Unit × EB))) → ℝ)
    (hΦ : Continuous Φ) (hsq : ∀ ε > 0, ∃ C, ∀ x, |Φ x| ≤ C + ε * ‖x‖ ^ 2) :
    Tendsto (fun n => ∫ ω, Φ (toLp 2 (toLp 2 fun j =>
          pairv (regGenF Hr T H hT hμ h3L h4L h3R h4R hQ PL h2 S Qn hs 0) n ω (e n j),
        toLp 2 fun k =>
          pairvR (regGenF Hr T H hT hμ h3L h4L h3R h4R hQ PL h2 S Qn hs 0) n ω (e' n k)))
        ∂(Pn (ι := a) (κ := b) (N := fun n => NC (a n) (b n) Ib) PL (Measure.dirac ()) n))
      atTop (𝓝 (∫ x, Φ x ∂(W2.pi2Law (jlawE ((sideLGen H hT Hr.inv_pos (Kg := Kg)).withT S.tL) S.QR PL)
        (jlawER ((sideRreg Hr T H.hA hT (Kg := Kg)).withT S.tR) ((Qn 0).α • S.QL) (Measure.dirac ())) m m'))) :=
  seq_chaosJLR_subquad (regGen_seqHyp Hr T H hT hμ h3L h4L h3R h4R hQ PL h2 h4 S Qn hs 0 hn)
    hξ2 (integrable_const (‖(() : Unit)‖ ^ 2)) e he e' he' Φ hΦ hsq

end RegGenChaos

/-! ### Instantiation for merely convex parametric losses `GenLossHyp` at fixed `(ε, δ, K)` -/

section GenLossW2

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  [Nonempty ι] [Nonempty κ]
  {Ξ : Type*} [NormedAddCommGroup Ξ] [InnerProductSpace ℝ Ξ] [FiniteDimensional ℝ Ξ]
  [MeasurableSpace Ξ] [BorelSpace Ξ] [SecondCountableTopology Ξ]
  {ℓ : Ξ → ℝ → ℝ} {A B₃ B₄ : ℝ} (Hl : GenLossHyp ℓ A B₃ B₄)
  {r : ℝ → ℝ} {L C₃ C₄ : ℝ} (Hr : LossHyp r L C₃ C₄)
  {T : ℝ} (hT : 0 < T) (PL : Measure Ξ) [IsProbabilityMeasure PL]
  {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
  {Q : Est.Consts ι κ} (hμ : Q.μ = min (1 / (1 / ε)) (1 / (A + δ)))
  (h3L : c3L T (B₃ * (1 / δ) ^ 3) (Kg := Kg) ≤ Q.c₃)
  (h4L : c4L T (B₄ * (1 / δ) ^ 4 + 3 * B₃ ^ 2 * (1 / δ) ^ 5) (Kg := Kg) ≤ Q.c₄)
  (h3R : c3R (Kg := Kg) T C₃ ≤ Q.c₃) (h4R : c4R (Kg := Kg) T C₄ ≤ Q.c₄) (hQ : RowData.QOk Q)
  (h2 : Integrable (fun y => |iteratedDeriv 1 (ℓ y) 0| ^ 2) PL)
  (h4 : Integrable (fun y => |iteratedDeriv 1 (ℓ y) 0| ^ 4) PL)
  (hξ4 : Integrable (fun y : Ξ => ‖y‖ ^ 4) PL)
  (S : PopSol Q
    (sideLGen (psiGenD_famHyp Hl hδ) hT (Hr.reg hε).inv_pos (Kg := Kg))
    (sideRreg (Hr.reg hε) T (psiGenD_famHyp Hl hδ).hA hT (Kg := Kg)) PL (Measure.dirac ()))
  {a b : ℕ → Type} [∀ n, Fintype (a n)] [∀ n, Fintype (b n)] [∀ n, DecidableEq (a n)]
  [∀ n, DecidableEq (b n)] [∀ n, Nonempty (a n)] [∀ n, Nonempty (b n)]
  (Qn : ∀ n, Est.Consts (a n) (b n)) (hs : ∀ n, SameScalars (Qn n) Q)
  (hn : Tendsto (fun n => (Fintype.card (a n) : ℝ)) atTop atTop)

include h4 hξ4 hn in
/-- **`thm:obs-w2`(i) at fixed `(ε, δ, K)`** for any merely convex parametric loss `ℓ(y, z)` and merely
convex regulariser `r`. -/
theorem genLoss_fixedK_w2 (t : ℝ) (ht : 0 < t) :
    Tendsto (fun n => Pn (ι := a) (κ := b) (N := fun n => NC (a n) (b n) Ib) PL (Measure.dirac ()) n
      {ω | ENNReal.ofReal t ≤ W2.W2sq
        (empJ (regGenF (Hr.reg hε) T (psiGenD_famHyp Hl hδ) hT hμ h3L h4L h3R h4R hQ PL
          (integrable_psiGenD_deriv1_pow Hl PL hδ 2 h2) S Qn hs 0) n ω)
        (jointLaw ((sideLGen (psiGenD_famHyp Hl hδ) hT (Hr.reg hε).inv_pos (Kg := Kg)).withT S.tL) S.QR PL)})
      atTop (𝓝 0) ∧
    Tendsto (fun n => Pn (ι := a) (κ := b) (N := fun n => NC (a n) (b n) Ib) PL (Measure.dirac ()) n
      {ω | ENNReal.ofReal t ≤ W2.W2sq
        (empJR (regGenF (Hr.reg hε) T (psiGenD_famHyp Hl hδ) hT hμ h3L h4L h3R h4R hQ PL
          (integrable_psiGenD_deriv1_pow Hl PL hδ 2 h2) S Qn hs 0) n ω)
        (jointLaw ((sideRreg (Hr.reg hε) T (psiGenD_famHyp Hl hδ).hA hT (Kg := Kg)).withT S.tR)
          ((Qn 0).α • S.QL) (Measure.dirac ()))}) atTop (𝓝 0) :=
  regGen_w2 (Hr.reg hε) T (psiGenD_famHyp Hl hδ) hT hμ h3L h4L h3R h4R hQ PL
    (integrable_psiGenD_deriv1_pow Hl PL hδ 2 h2)
    (integrable_psiGenD_deriv1_pow Hl PL hδ 4 h4) hξ4 S Qn hs hn t ht

include h4 hξ4 in
/-- **`thm:obs-w2`(iii) at fixed `(ε, δ, K)`** for any merely convex parametric loss `ℓ(y, z)` and merely
convex regulariser `r`. -/
theorem genLoss_fixedK_rates (w₀ : (ι → Ξ) × (κ → Unit)) :
    Rates (S.family (popHypRegGen (Hr.reg hε) T (psiGenD_famHyp Hl hδ) hT Q hμ h3L h4L h3R h4R hQ PL
      (integrable_psiGenD_deriv1_pow Hl PL hδ 2 h2)) w₀) PL (Measure.dirac ()) :=
  regGen_rates (Hr.reg hε) T (psiGenD_famHyp Hl hδ) hT hμ h3L h4L h3R h4R hQ PL
    (integrable_psiGenD_deriv1_pow Hl PL hδ 2 h2)
    (integrable_psiGenD_deriv1_pow Hl PL hδ 4 h4) hξ4 S w₀

include h4 hn in
/-- **`cor:chaos` at fixed `(ε, δ, K)`** for any merely convex parametric loss `ℓ(y, z)` and merely
convex regulariser `r`. -/
theorem genLoss_fixedK_chaos (hξ2 : Integrable (fun y : Ξ => ‖y‖ ^ 2) PL)
    {m m' : ℕ} (e : ∀ n, Fin m → a n) (he : ∀ n, Function.Injective (e n))
    (e' : ∀ n, Fin m' → b n) (he' : ∀ n, Function.Injective (e' n))
    (Φ : WithLp 2 ((PiLp 2 fun _ : Fin m => WithLp 2 (Ξ × EB)) ×
      (PiLp 2 fun _ : Fin m' => WithLp 2 (Unit × EB))) → ℝ)
    (hΦ : Continuous Φ) (hsq : ∀ t > 0, ∃ C, ∀ x, |Φ x| ≤ C + t * ‖x‖ ^ 2) :
    Tendsto (fun n => ∫ ω, Φ (toLp 2 (toLp 2 fun j =>
          pairv (regGenF (Hr.reg hε) T (psiGenD_famHyp Hl hδ) hT hμ h3L h4L h3R h4R hQ PL
            (integrable_psiGenD_deriv1_pow Hl PL hδ 2 h2) S Qn hs 0) n ω (e n j),
        toLp 2 fun k =>
          pairvR (regGenF (Hr.reg hε) T (psiGenD_famHyp Hl hδ) hT hμ h3L h4L h3R h4R hQ PL
            (integrable_psiGenD_deriv1_pow Hl PL hδ 2 h2) S Qn hs 0) n ω (e' n k)))
        ∂(Pn (ι := a) (κ := b) (N := fun n => NC (a n) (b n) Ib) PL (Measure.dirac ()) n))
      atTop (𝓝 (∫ x, Φ x ∂(W2.pi2Law
        (jlawE ((sideLGen (psiGenD_famHyp Hl hδ) hT (Hr.reg hε).inv_pos (Kg := Kg)).withT S.tL) S.QR PL)
        (jlawER ((sideRreg (Hr.reg hε) T (psiGenD_famHyp Hl hδ).hA hT (Kg := Kg)).withT S.tR)
          ((Qn 0).α • S.QL) (Measure.dirac ())) m m'))) :=
  regGen_chaos (Hr.reg hε) T (psiGenD_famHyp Hl hδ) hT hμ h3L h4L h3R h4R hQ PL
    (integrable_psiGenD_deriv1_pow Hl PL hδ 2 h2)
    (integrable_psiGenD_deriv1_pow Hl PL hδ 4 h4) hξ2 S Qn hs hn e he e' he' Φ hΦ hsq

end GenLossW2

end FrozenCGMT.BENRow
