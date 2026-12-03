/-
**`thm:obs-w2`(iii) as one statement** (`Rates`): the annealed finite-`n` bounds of `W2/RatesPaper` for smooth and for
pseudo-Lipschitz test functions of (input, row), on both sides. They hold for every family at a population
fixed point (`IIDFam.rates`).
-/
import FrozenCGMT.W2.RatesPaper
import FrozenCGMT.W2.PopConcl

open Matrix Finset RealInnerProductSpace FrozenCGMT.Gauss MeasureTheory WithLp ProbabilityTheory

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxSynthPendingDepth 3

namespace FrozenCGMT.Bridge

open FrozenCGMT.Est (bd vn OpLe Consts)

variable {ι κ K : Type*} [Fintype ι] [Fintype κ] [Fintype K]
  [DecidableEq ι] [DecidableEq κ] [DecidableEq K]

local notation "Sp" => EuclideanSpace ℝ ((ι ⊕ κ) × K)
local notation "EK" => EuclideanSpace ℝ K
local notation "nR" => (Fintype.card ι : ℝ)
local notation "pR" => (Fintype.card κ : ℝ)

variable {N : ℕ} {Λ : Type*} [Fintype Λ]

local notation "γ" => gaussPi (N + 1)
local notation "θs" => Frozen.Core.thS

variable {ΞL ΞR : Type*} [NormedAddCommGroup ΞL] [NormedAddCommGroup ΞR]
  [MeasurableSpace ΞL] [MeasurableSpace ΞR] [BorelSpace ΞL] [BorelSpace ΞR]
  [SecondCountableTopology ΞL] [SecondCountableTopology ΞR]

variable {Q : Consts ι κ} {FL : RowSide ΞL K} {FR : RowSide ΞR K}

/-- **`thm:obs-w2`(iii)**: the rates, for test functions of (input, row). -/
structure Rates (F : IIDFam Q FL FR Λ N) (PL : Measure ΞL) (PR : Measure ΞR) : Prop where
  famL : ∀ (G : ΞL → RowFn2 K) (hGm : ∀ a, Measurable fun ξ => (G ξ).φ a) (C : ℝ) (hC : 0 ≤ C)
    (hg1 : ∀ ξ, (G ξ).g₁ ≤ C * (1 + ‖ξ‖)) (hg2 : ∀ ξ, (G ξ).g₂ ≤ C) (hk1 : ∀ ξ, (G ξ).k₁ ≤ C)
    (hk2 : ∀ ξ, (G ξ).k₂ ≤ C) (hφ0 : ∀ ξ, |(G ξ).φ 0| ≤ C * (1 + ‖ξ‖ ^ 2)),
    |∫ p, nR⁻¹ * ∑ i, (G (p.1.1 i)).φ (rowL (Sum.inl i) ((F.m p.1).X (θs 1 p.2)))
        ∂(((Measure.pi fun _ : ι => PL).prod (Measure.pi fun _ : κ => PR)).prod γ) -
        ∫ x, PhiL F (fun ξ a => (G ξ).φ a) x ∂PL| ≤
      (EFam F.C₀ Q K (cG Q FL FR PL PR) (Real.exp (Kbc F.C₀ Q K (cG Q FL FR PL PR)) * (1 + Vβ F PL PR))
          (A := Real.sqrt 2 * (Real.sqrt (∫ x, (C * (1 + ‖x‖)) ^ 2 ∂PL + 1) + C)) (B := C + C)
          (by positivity) (by positivity) +
        variance (fun x => ‖FL.g x 0‖ ^ 2) PL + Q.α * variance (fun x => ‖FR.g x 0‖ ^ 2) PR +
        variance (fun x => (C * (1 + ‖x‖)) ^ 2) PL +
        2 * ∫ x, (|(G x).φ 0| + (C * (1 + ‖x‖)) ^ 2 / 2) ^ 2 ∂PL + 2 * (1 / 2 + C) ^ 2 * MG F PL PR) / Q.s
  famR : ∀ (G : ΞR → RowFn2 K) (hGm : ∀ a, Measurable fun ξ => (G ξ).φ a) (C : ℝ) (hC : 0 ≤ C)
    (hg1 : ∀ ξ, (G ξ).g₁ ≤ C * (1 + ‖ξ‖)) (hg2 : ∀ ξ, (G ξ).g₂ ≤ C) (hk1 : ∀ ξ, (G ξ).k₁ ≤ C)
    (hk2 : ∀ ξ, (G ξ).k₂ ≤ C) (hφ0 : ∀ ξ, |(G ξ).φ 0| ≤ C * (1 + ‖ξ‖ ^ 2)),
    |∫ p, pR⁻¹ * ∑ j, (G (p.1.2 j)).φ (rowL (Sum.inr j) ((F.m p.1).X (θs 1 p.2)))
        ∂(((Measure.pi fun _ : ι => PL).prod (Measure.pi fun _ : κ => PR)).prod γ) -
        ∫ x, PhiR F (fun ξ a => (G ξ).φ a) x ∂PR| ≤
      (EFam F.C₀ Q K (cG Q FL FR PL PR) (Real.exp (Kbc F.C₀ Q K (cG Q FL FR PL PR)) * (1 + Vβ F PL PR))
          (A := Real.sqrt 2 * (Real.sqrt Q.α * Real.sqrt (∫ x, (C * (1 + ‖x‖)) ^ 2 ∂PR + 1) + Q.α * C))
          (B := (1 + Q.α) * (C + C)) (by have := Q.hα; positivity) (by have := Q.hα; positivity) +
        variance (fun x => ‖FL.g x 0‖ ^ 2) PL + Q.α * variance (fun x => ‖FR.g x 0‖ ^ 2) PR +
        Q.α * variance (fun x => (C * (1 + ‖x‖)) ^ 2) PR +
        2 * ∫ x, (|(G x).φ 0| + (C * (1 + ‖x‖)) ^ 2 / 2) ^ 2 ∂PR +
        2 * (Q.α * (1 / 2 + C)) ^ 2 * MG F PL PR) / Q.s
  plipL : ∀ (Φ : ΞL → EK → ℝ) (hΦm : ∀ a, Measurable fun ξ => Φ ξ a) (C : ℝ) (hC : 0 ≤ C)
    (hPL : ∀ ξ, IsPLip (Φ ξ) C (1 + ‖ξ‖)) (hφ0 : ∀ ξ, |Φ ξ 0| ≤ C * (1 + ‖ξ‖ ^ 2)),
    |∫ p, nR⁻¹ * ∑ i, Φ (p.1.1 i) (rowL (Sum.inl i) ((F.m p.1).X (θs 1 p.2)))
        ∂(((Measure.pi fun _ : ι => PL).prod (Measure.pi fun _ : κ => PR)).prod γ) -
        ∫ x, PhiL F Φ x ∂PL| ≤
      (2 * (C * (Real.sqrt (∫ x, (1 + ‖x‖ + 3) ^ 2 ∂PL + 1) + 2) * M4c F.C₀ (cG Q FL FR PL PR)) +
        EPLS F.C₀ Q K (cG Q FL FR PL PR) (Real.exp (Kbc F.C₀ Q K (cG Q FL FR PL PR)) * (1 + Vβ F PL PR))
          (Real.sqrt_nonneg (∫ x, (1 + ‖x‖ + 3) ^ 2 ∂PL + 1)) hC) / Real.sqrt Q.s +
      (variance (fun x => ‖FL.g x 0‖ ^ 2) PL + Q.α * variance (fun x => ‖FR.g x 0‖ ^ 2) PR +
        variance (fun x => (1 + ‖x‖ + 3) ^ 2) PL +
        2 * ∫ x, (|Φ x 0| + C / 2 * (1 + ‖x‖) ^ 2) ^ 2 ∂PL + 2 * (3 * C / 2) ^ 2 * MG F PL PR) / Q.s
  plipR : ∀ (Φ : ΞR → EK → ℝ) (hΦm : ∀ a, Measurable fun ξ => Φ ξ a) (C : ℝ) (hC : 0 ≤ C)
    (hPL : ∀ ξ, IsPLip (Φ ξ) C (1 + ‖ξ‖)) (hφ0 : ∀ ξ, |Φ ξ 0| ≤ C * (1 + ‖ξ‖ ^ 2)),
    |∫ p, pR⁻¹ * ∑ j, Φ (p.1.2 j) (rowL (Sum.inr j) ((F.m p.1).X (θs 1 p.2)))
        ∂(((Measure.pi fun _ : ι => PL).prod (Measure.pi fun _ : κ => PR)).prod γ) -
        ∫ x, PhiR F Φ x ∂PR| ≤
      (2 * (C * (Real.sqrt (∫ x, (1 + ‖x‖ + 3) ^ 2 ∂PR + 1) + 2 * Real.sqrt Q.α) * M4c F.C₀ (cG Q FL FR PL PR)) +
        EPLRS F.C₀ Q K (cG Q FL FR PL PR) (Real.exp (Kbc F.C₀ Q K (cG Q FL FR PL PR)) * (1 + Vβ F PL PR))
          (Real.sqrt_nonneg (∫ x, (1 + ‖x‖ + 3) ^ 2 ∂PR + 1)) hC) / Real.sqrt Q.s +
      (variance (fun x => ‖FL.g x 0‖ ^ 2) PL + Q.α * variance (fun x => ‖FR.g x 0‖ ^ 2) PR +
        Q.α * variance (fun x => (1 + ‖x‖ + 3) ^ 2) PR +
        2 * ∫ x, (|Φ x 0| + C / 2 * (1 + ‖x‖) ^ 2) ^ 2 ∂PR + 2 * (Q.α * (3 * C / 2)) ^ 2 * MG F PL PR) / Q.s

theorem IIDFam.rates [Nonempty K] [Nonempty ι] [Nonempty κ] (F : IIDFam Q FL FR Λ N)
    (PL : Measure ΞL) (PR : Measure ΞR) [IsProbabilityMeasure PL] [IsProbabilityMeasure PR]
    (fp : PopFP F.C₀ Q FL FR PL PR)
    (hg4L : Integrable (fun ξ => ‖FL.g ξ 0‖ ^ 4) PL) (hg4R : Integrable (fun ς => ‖FR.g ς 0‖ ^ 4) PR)
    (hξ : Integrable (fun ξ : ΞL => ‖ξ‖ ^ 4) PL) (hς : Integrable (fun ς : ΞR => ‖ς‖ ^ 4) PR) :
    Rates F PL PR where
  famL G hGm C hC hg1 hg2 hk1 hk2 h0 := fam_paper_L F PL PR fp hg4L hg4R hξ G hGm hC hg1 hg2 hk1 hk2 h0
  famR G hGm C hC hg1 hg2 hk1 hk2 h0 := fam_paper_R F PL PR fp hg4L hg4R hς G hGm hC hg1 hg2 hk1 hk2 h0
  plipL Φ hΦm C hC hPL h0 := plip_paper_L F PL PR fp hg4L hg4R hξ Φ hΦm hC hPL h0
  plipR Φ hΦm C hC hPL h0 := plip_paper_R F PL PR fp hg4L hg4R hς Φ hΦm hC hPL h0

end FrozenCGMT.Bridge
