/-
**The conclusions of Paper I at the population fixed point**, as propositions on a family `F` of models indexed by the
row inputs, each proved once for every `PopSol` (no fixed-point hypothesis):

* `OrderParams` (`cor:rowlaw`, order parameters), `RowlawL`, `RowlawR` (`cor:rowlaw`, row laws),
* `ValueMean`, `ValueFluct` (the value statement of `thm:main`; need `|f| ≤ c(‖y‖² + h(ξ))`),
* `ObsGeneral` (`thm:obs`, for row inputs in the event `good0`), `ObsSmooth` (`cor:obs-smooth`).
-/
import FrozenCGMT.W2.PopSeq
import FrozenCGMT.Frozen.ObsSmooth

open Matrix Finset RealInnerProductSpace FrozenCGMT.Gauss MeasureTheory WithLp ProbabilityTheory Filter Topology

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxSynthPendingDepth 3

namespace FrozenCGMT.Bridge

open FrozenCGMT.Est (Consts)

variable {ι κ K : Type*} [Fintype ι] [Fintype κ] [Fintype K]
  [DecidableEq ι] [DecidableEq κ] [DecidableEq K]
  {ΞL ΞR : Type*} [TopologicalSpace ΞL] [TopologicalSpace ΞR] [MeasurableSpace ΞL] [MeasurableSpace ΞR]
  {Q : Consts ι κ} {FL : RowSide ΞL K} {FR : RowSide ΞR K} {Λ : Type*} [Fintype Λ] {N : ℕ}

local notation "Sp" => EuclideanSpace ℝ ((ι ⊕ κ) × K)
local notation "nR" => (Fintype.card ι : ℝ)
local notation "pR" => (Fintype.card κ : ℝ)
local notation "W" => (ι → ΞL) × (κ → ΞR)
local notation "θs" => Frozen.Core.thS

/-- `c₀ = √(c_L² + c_R²/α)`. -/
noncomputable def c0of (Q : Consts ι κ) (cL cR : ℝ) : ℝ := Real.sqrt (cL ^ 2 + cR ^ 2 / Q.α)

/-- `E_d = (1 + d) e^K`. -/
noncomputable def Ebof (F : IIDFam Q FL FR Λ N) (d cL cR : ℝ) : ℝ :=
  (1 + d) * Real.exp (Kbc F.C₀ Q K (c0of Q cL cR))

/-- The joint law of the row inputs and the Gaussian variables. -/
noncomputable def PJ (F : IIDFam Q FL FR Λ N) (PL : Measure ΞL) (PR : Measure ΞR) :
    Measure (W × (Fin (N + 1) → ℝ)) :=
  ((Measure.pi fun _ : ι => PL).prod (Measure.pi fun _ : κ => PR)).prod (gaussPi (N + 1))

/-- **`cor:rowlaw`, order parameters.** -/
def OrderParams (F : IIDFam Q FL FR Λ N) (PL : Measure ΞL) (PR : Measure ΞR) : Prop :=
  ∀ d cL cR t : ℝ, 0 < d → 0 < cL → 0 < cR → 0 < t → ∀ i : Fin 4 × K × K,
    PJ F PL PR {p | (Ebof F d cL cR - 1 + t) / Q.s ≤ |ent (F.m p.1) i (θs 1 p.2) - tgt F.C₀ i|} ≤
      err0 F PL PR d cL cR + ENNReal.ofReal (Vc F.C₀ Q (c0of Q cL cR) / t ^ 2)

/-- **`cor:rowlaw`, `L`-rows.** -/
def RowlawL (F : IIDFam Q FL FR Λ N) (PL : Measure ΞL) (PR : Measure ΞR) : Prop :=
  ∀ φ : RowFn K, Real.sqrt 2 * φ.h₁ ≤ Q.φ₁ → Real.sqrt 2 * φ.h₂ ≤ Q.φ₁ → φ.h₂ ≤ Q.φ₂ →
  ∀ d cL cR d' t : ℝ, 0 < d → 0 < cL → 0 < cR → 0 < d' → 0 < t →
    PJ F PL PR {p | (KOE F.C₀ Q K (c0of Q cL cR) (Ebof F d cL cR) + t + d') / Q.s ≤
        |nR⁻¹ * ∑ i, φ.φ (rowL (Sum.inl i) ((F.m p.1).X (θs 1 p.2))) - ∫ x, Φbar FL F.C₀.QR φ x ∂PL|} ≤
      (err0 F PL PR d cL cR + ENNReal.ofReal (variance (Φbar FL F.C₀.QR φ) PL / d' ^ 2)) +
      ENNReal.ofReal (KΦ F.C₀ Q * M4c F.C₀ (c0of Q cL cR) / t ^ 2)

/-- **`cor:rowlaw`, `R`-rows.** -/
def RowlawR (F : IIDFam Q FL FR Λ N) (PL : Measure ΞL) (PR : Measure ΞR) : Prop :=
  ∀ φ : RowFn K, Real.sqrt 2 * Real.sqrt Q.α * φ.h₁ ≤ Q.φ₁ → Real.sqrt 2 * Q.α * φ.h₂ ≤ Q.φ₁ →
  Q.α * φ.h₂ ≤ Q.φ₂ →
  ∀ d cL cR d' t : ℝ, 0 < d → 0 < cL → 0 < cR → 0 < d' → 0 < t →
    PJ F PL PR {p | (KOE F.C₀ Q K (c0of Q cL cR) (Ebof F d cL cR) + t + d') / Q.s ≤
        |pR⁻¹ * ∑ j, φ.φ (rowL (Sum.inr j) ((F.m p.1).X (θs 1 p.2))) -
          ∫ x, Φbar FR (Q.α • F.C₀.QL) φ x ∂PR|} ≤
      (err0 F PL PR d cL cR + ENNReal.ofReal (Q.α * variance (Φbar FR (Q.α • F.C₀.QL) φ) PR / d' ^ 2)) +
      ENNReal.ofReal (KΦ F.C₀ Q * M4c F.C₀ (c0of Q cL cR) / t ^ 2)

/-- **`thm:main`, value (mean)**, for row inputs in the events `good0` and the two averages of the row values:
`|E V(1)/n − v₀ − c⋆| ≤ C/n + (1+α⁻¹)d'/√n`. -/
def ValueMean (F : IIDFam Q FL FR Λ N) (PL : Measure ΞL) (PR : Measure ΞR) : Prop :=
  ∀ d cL cR d' : ℝ, 0 < d → ∀ w ∈ good0 F PL PR d cL cR,
    |nR⁻¹ * ∑ i, ωL FL F.C₀.QR (w.1 i) - ∫ x, ωL FL F.C₀.QR x ∂PL| ≤ d' * Q.s⁻¹ →
    |pR⁻¹ * ∑ j, ωL FR (Q.α • F.C₀.QL) (w.2 j) - ∫ x, ωL FR (Q.α • F.C₀.QL) x ∂PR| ≤ d' * Q.s⁻¹ →
    |nR⁻¹ * ∫ g, (F.m w).Ω (fsum (F.R w)) (θs 1 g) ((F.m w).X (θs 1 g)) ∂(gaussPi (N + 1)) -
        (v0 F.C₀ Q FL FR PL PR + cstar F.C₀)| ≤
      CvE F.C₀ Q K (c0of Q cL cR) (Ebof F d cL cR) / nR + (1 + Q.α⁻¹) * (d' * Q.s⁻¹)

/-- **`thm:main`, value (fluctuations).** -/
def ValueFluct (F : IIDFam Q FL FR Λ N) (PL : Measure ΞL) (PR : Measure ΞR) : Prop :=
  ∀ d cL cR d' t : ℝ, 0 < d → 0 < cL → 0 < cR → 0 < d' → 0 < t →
    PJ F PL PR {p | (CvE F.C₀ Q K (c0of Q cL cR) (Ebof F d cL cR) / Q.s + (1 + Q.α⁻¹) * d' + t) / Q.s ≤
        |(F.m p.1).Ω (fsum (F.R p.1)) (θs 1 p.2) ((F.m p.1).X (θs 1 p.2)) / nR -
          (v0 F.C₀ Q FL FR PL PR + cstar F.C₀)|} ≤
      ((err0 F PL PR d cL cR + ENNReal.ofReal (variance (ωL FL F.C₀.QR) PL / d' ^ 2)) +
        ENNReal.ofReal (Q.α * variance (ωL FR (Q.α • F.C₀.QL)) PR / d' ^ 2)) +
      ENNReal.ofReal (KV F.C₀ Q (Frozen.Model.M4 F.m₀.μ (c0of Q cL cR)
        (trace F.C₀.QR + trace F.C₀.QL)) / t ^ 2)

/-- **`thm:obs`** for row inputs in the event `good0`: `|E ζ(x₁) − E ζ(x₀)| ≤ C (M₁ + √n M₂)`, with the expectations
over the Gaussian variables and one constant `C` for all `w ∈ good0` and all `ζ`. -/
def ObsGeneral (F : IIDFam Q FL FR Λ N) (PL : Measure ΞL) (PR : Measure ΞR) : Prop :=
  ∀ d cL cR : ℝ, 0 < d → ∀ w ∈ good0 F PL PR d cL cR, ∀ (o : Frozen.Obs Sp) (M₁ M₂ : ℝ), 0 ≤ M₁ → 0 ≤ M₂ →
    (∀ s ∈ Set.Ioo (0:ℝ) 1, ∫ g, ‖o.gΦ ((F.m w).X (θs s g))‖ ^ 4 ∂(gaussPi (N + 1)) ≤ M₁ ^ 4) →
    (∀ s ∈ Set.Ioo (0:ℝ) 1, ∫ g, ‖fderiv ℝ o.gΦ ((F.m w).X (θs s g))‖ ^ 2 ∂(gaussPi (N + 1)) ≤ M₂ ^ 2) →
    |∫ g, o.Φ ((F.m w).X (θs 1 g)) ∂(gaussPi (N + 1)) - ∫ g, o.Φ ((F.m w).X (θs 0 g)) ∂(gaussPi (N + 1))| ≤
      cObs F.C₀ Q K (Real.sqrt (Real.sqrt (M4c F.C₀ (c0of Q cL cR))))
        (Cvar Q K (Vc F.C₀ Q (c0of Q cL cR)) * Ebof F d cL cR) * (M₁ + Q.s * M₂)

/-- **`cor:obs-smooth`**: `ζ_w(x₁) = E[ζ_w(x₀) | w] + O_P(n^{-1/2})` for observables normalised on an event `G` of
row inputs. -/
def ObsSmooth (F : IIDFam Q FL FR Λ N) (PL : Measure ΞL) (PR : Measure ΞR) : Prop :=
  ∀ (o : W → Frozen.Obs Sp), Continuous (fun p : W × Sp => (o p.1).Φ p.2) → ∀ (cζ : ℝ), 0 ≤ cζ →
  ∀ (q : ℕ) (G : Set W), (∀ w ∈ G, ObsNorm (o w) Q cζ q) →
  ∀ d cL cR t : ℝ, 0 < d → 0 < cL → 0 < cR → 0 < t →
    PJ F PL PR {p | (KS F.C₀ Q K (c0of Q cL cR) (Ebof F d cL cR) cζ q + t) / Q.s ≤
        |(o p.1).Φ ((F.m p.1).X (θs 1 p.2)) - ∫ g, (o p.1).Φ ((F.m p.1).X (θs 0 g)) ∂(gaussPi (N + 1))|} ≤
      (err0 F PL PR d cL cR + ((Measure.pi fun _ : ι => PL).prod (Measure.pi fun _ : κ => PR)) Gᶜ) +
      ENNReal.ofReal (KSv F.C₀ Q (c0of Q cL cR) cζ q / t ^ 2)

section General

variable [Nonempty K] [Nonempty ι] [Nonempty κ] [OpensMeasurableSpace ΞL] [OpensMeasurableSpace ΞR]
  [SecondCountableTopology ΞL] [SecondCountableTopology ΞR] {PL : Measure ΞL} {PR : Measure ΞR}

/-- **All of `thm:main` (values), `cor:rowlaw`, `thm:obs`, `cor:obs-smooth`** at a population fixed point. -/
structure Concl (F : IIDFam Q FL FR Λ N) (PL : Measure ΞL) (PR : Measure ΞR) : Prop where
  order : OrderParams F PL PR
  rowL : RowlawL F PL PR
  rowR : RowlawR F PL PR
  valueMean : ValueMean F PL PR
  valueFluct : ValueFluct F PL PR
  obs : ObsGeneral F PL PR
  obsSmooth : ObsSmooth F PL PR

/-- The quadratic bound on the row functions used by the value fluctuations. -/
structure FGrowth {Ξ : Type*} [TopologicalSpace Ξ] [MeasurableSpace Ξ] (G : RowSide Ξ K) (P : Measure Ξ) : Prop where
  ex : ∃ c : ℝ, 0 ≤ c ∧ ∃ h : Ξ → ℝ, MemLp h 2 P ∧ ∀ ξ y, |G.f ξ y| ≤ c * (‖y‖ ^ 2 + h ξ)

set_option maxHeartbeats 1000000 in
theorem IIDFam.concl (F : IIDFam Q FL FR Λ N) [IsProbabilityMeasure PL] [IsProbabilityMeasure PR]
    (fp : PopFP F.C₀ Q FL FR PL PR)
    (hg4L : Integrable (fun ξ => ‖FL.g ξ 0‖ ^ 4) PL) (hg4R : Integrable (fun ς => ‖FR.g ς 0‖ ^ 4) PR)
    (hfL : FGrowth FL PL) (hfR : FGrowth FR PR) : Concl F PL PR where
  order d cL cR t hd hcL hcR ht i := joint_order F PL PR fp hg4L hg4R hd hcL hcR i ht
  rowL φ h1 h2 h3 d cL cR d' t hd hcL hcR hd' ht :=
    joint_rowlaw_L F PL PR fp hg4L hg4R hd hcL hcR hd' φ h1 h2 h3 ht
  rowR φ h1 h2 h3 d cL cR d' t hd hcL hcR hd' ht :=
    joint_rowlaw_R F PL PR fp hg4L hg4R hd hcL hcR hd' φ h1 h2 h3 ht
  valueMean d cL cR d' hd w hw hωL hωR := by
    obtain ⟨⟨hL, hgL⟩, hR, hgR⟩ := hw
    have h := iid_value (F.H w) (F.RI w) (F.popFP w fp) (Real.sqrt_nonneg _) (hg0_of (Q := Q) hgL hgR) hd.le
      (goodL_of w hL) (goodR_of w hR) (d' := d') (by rw [F.hQR w]; exact hωL) (by rw [F.hQL w]; exact hωR)
    rw [F.CvE_eq, F.Kbc_eq, F.v0_eq, F.cstar_eq] at h
    exact h
  valueFluct d cL cR d' t hd hcL hcR hd' ht := by
    obtain ⟨c, hc, h, hh, hb⟩ := hfL.ex
    obtain ⟨c', hc', h', hh', hb'⟩ := hfR.ex
    exact joint_value_fluct F PL PR fp hg4L hg4R hc hc' hh hh' hb hb' hd hcL hcR hd' ht
  obs d cL cR hd w hw o M₁ M₂ hM1 hM2 h1 h2 := by
    obtain ⟨⟨hL, hgL⟩, hR, hgR⟩ := hw
    have hc₀ : 0 ≤ c0of Q cL cR := Real.sqrt_nonneg _
    have hf0 := gf0_of_rows Q (F.RI w) hc₀ (hg0_of (Q := Q) hgL hgR)
    have hB := hB_of_start (F.H w) hc₀ hf0 hd.le
      (beta0_le (F.RI w) (F.popFP w fp) hd.le (goodL_of w hL) (goodR_of w hR))
    have h := obs_general (F.H w) hc₀ hf0 (by positivity) hB o hM1 hM2 h1 h2
    have e : cObs (F.C w) Q K (Real.sqrt (Real.sqrt (M4c (F.C w) (c0of Q cL cR))))
        (Cvar Q K (Vc (F.C w) Q (c0of Q cL cR)) * ((1 + d) * Real.exp (Kbc (F.C w) Q K (c0of Q cL cR)))) =
        cObs F.C₀ Q K (Real.sqrt (Real.sqrt (M4c F.C₀ (c0of Q cL cR))))
        (Cvar Q K (Vc F.C₀ Q (c0of Q cL cR)) * Ebof F d cL cR) := by
      simp only [cObs, F.M4c_eq, F.Vc_eq, F.Kbc_eq, Ebof]
    rw [e] at h
    exact h
  obsSmooth o ho cζ hcζ q G hG d cL cR t hd hcL hcR ht :=
    joint_obs_smooth F PL PR fp hg4L hg4R hd hcL hcR o ho hcζ G hG ht

/-- **All conclusions hold at every population fixed point.** -/
theorem PopSol.concl {Q : Consts ι κ} (S : PopSol Q FL FR PL PR) (H : PopHyp Q FL FR PL PR)
    (hg4L : Integrable (fun ξ => ‖FL.g ξ 0‖ ^ 4) PL) (hg4R : Integrable (fun ς => ‖FR.g ς 0‖ ^ 4) PR)
    (hfL : FGrowth FL PL) (hfR : FGrowth FR PR) (w₀ : W) : Concl (S.family H w₀) PL PR :=
  haveI := H.probL
  haveI := H.probR
  (S.family H w₀).concl (S.popFP H w₀.1 w₀.2) hg4L hg4R ⟨hfL.ex⟩ ⟨hfR.ex⟩

end General

end FrozenCGMT.Bridge
