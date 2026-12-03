/-
**`thm:obs-w2`(iii) for MSR actions, gradient descent and SGD: both rates, conditional on the row inputs.**

On the good row inputs, `E|avg_r φ_r(x₁) − E avg_r φ_r(x₀)|` is bounded, where both expectations are over `X` at fixed
row inputs, and the average is over the `L`- or the `R`-rows. The family `φ_r` is arbitrary, so `φ_r = φ(·, ξ_r)` is
included.

* `RateConcl`: the four bounds. `famL`, `famR` are `O(n^{-1/2})`, for `C²` row functions. `plipL`, `plipR` are
  `O(n^{-1/4})`, for pseudo-Lipschitz row functions (`√(√n) = n^{1/4}`).
* `PopProb.rateE`: the constant. It uses only the population problem and the scalars of `Q` (`rateE_congr`), so it does
  not depend on `n`.
* `PopProb.rates_msr`, `GDPop.rates_gd`, `SGDPop.rates_sgd`.

The comparison is with the mean at `s = 0` **for the same row inputs**. The annealed mean error, against the law of the
decoupled problem, is not proved here.
-/
import FrozenCGMT.MSR.ObsRateGD
import FrozenCGMT.Mask.RatesW2

open Matrix Finset RealInnerProductSpace FrozenCGMT.Gauss MeasureTheory WithLp ProbabilityTheory

set_option linter.unusedSectionVars false
set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000

namespace FrozenCGMT.MSR

open FrozenCGMT.Bridge
open FrozenCGMT.Est (fro Consts)

variable {ι κ K τ : Type*} [Fintype ι] [Fintype κ] [Fintype K] [Fintype τ]
  [DecidableEq ι] [DecidableEq κ] [DecidableEq K]

local notation "nR" => (Fintype.card ι : ℝ)
local notation "pR" => (Fintype.card κ : ℝ)
local notation "θs" => Frozen.Core.thS

lemma plA_L {L T : ℝ} (hL : 0 ≤ L) (hT : 0 ≤ T) : 0 ≤ Real.sqrt 2 * L * (T + 2) := by positivity
lemma plB_L {L T : ℝ} (hL : 0 ≤ L) (hT : 0 ≤ T) : 0 ≤ cK K * L * (T + 2) := by
  have := cK_nonneg (K := K); positivity
lemma plA_R {α L T : ℝ} (hα : 0 ≤ α) (hL : 0 ≤ L) (hT : 0 ≤ T) :
    0 ≤ Real.sqrt 2 * L * ((Real.sqrt α + α) * (T + 2)) := by positivity
lemma plB_R {α L T : ℝ} (hα : 0 ≤ α) (hL : 0 ≤ L) (hT : 0 ≤ T) :
    0 ≤ cK K * L * ((1 + Real.sqrt α + α) * (T + 2)) := by
  have := cK_nonneg (K := K); positivity

/-- **The rates of `thm:obs-w2`(iii) for one frozen path** (fixed row inputs). `E a b` is the constant of the first case,
and `M` bounds `E W⁴`. -/
structure RateConcl (P : MProb ι κ K τ) (Q : Consts ι κ) (M : ℝ) (E : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → ℝ) : Prop where
  famL : ∀ s ∈ Set.Icc (0:ℝ) 1, ∀ (G : ι → RowFn2 K) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b),
    Real.sqrt 2 * Real.sqrt (∑ i, (G i).g₁ ^ 2 / nR) ≤ a → (∀ i, Real.sqrt 2 * (G i).g₂ ≤ a) →
    (∀ i, (G i).k₁ ≤ b * Q.s) → (∀ i, (G i).k₂ ≤ b) →
    ∑ i, (G i).k₁ / nR ≤ b → Real.sqrt (∑ i, (G i).k₂ ^ 2 / nR) ≤ b →
    ∫ g, |nR⁻¹ * ∑ i, (G i).φ (rowL (Sum.inl i) (P.core.X (θs s g))) -
      ∫ g, nR⁻¹ * ∑ i, (G i).φ (rowL (Sum.inl i) (P.core.X (θs 0 g))) ∂(gaussPi (NC ι κ K + 1))|
      ∂(gaussPi (NC ι κ K + 1)) ≤ E a b ha hb / Q.s
  famR : ∀ s ∈ Set.Icc (0:ℝ) 1, ∀ (G : κ → RowFn2 K) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b),
    Real.sqrt 2 * Real.sqrt Q.α * Real.sqrt (∑ j, (G j).g₁ ^ 2 / pR) ≤ a →
    (∀ j, Real.sqrt 2 * (Q.α * (G j).g₂) ≤ a) → (∀ j, Q.α * (G j).k₁ ≤ b * Q.s) → (∀ j, Q.α * (G j).k₂ ≤ b) →
    ∑ j, (G j).k₁ / pR ≤ b → Real.sqrt Q.α * Real.sqrt (∑ j, (G j).k₂ ^ 2 / pR) ≤ b →
    ∫ g, |pR⁻¹ * ∑ j, (G j).φ (rowL (Sum.inr j) (P.core.X (θs s g))) -
      ∫ g, pR⁻¹ * ∑ j, (G j).φ (rowL (Sum.inr j) (P.core.X (θs 0 g))) ∂(gaussPi (NC ι κ K + 1))|
      ∂(gaussPi (NC ι κ K + 1)) ≤ E a b ha hb / Q.s
  plipL : ∀ s ∈ Set.Icc (0:ℝ) 1, ∀ (φ : ι → EuclideanSpace ℝ K → ℝ) (β : ι → ℝ) (L T : ℝ) (hL : 0 ≤ L) (hT : 0 ≤ T),
    (∀ i, 0 ≤ β i) → (∀ i, IsPLip (φ i) L (β i)) → Bβ β ≤ T →
    ∫ g, |nR⁻¹ * ∑ i, φ i (rowL (Sum.inl i) (P.core.X (θs s g))) -
      ∫ g, nR⁻¹ * ∑ i, φ i (rowL (Sum.inl i) (P.core.X (θs 0 g))) ∂(gaussPi (NC ι κ K + 1))|
      ∂(gaussPi (NC ι κ K + 1)) ≤ (2 * (L * (T + 2) * M) + E _ _ (plA_L hL hT) (plB_L (K := K) hL hT)) / Real.sqrt Q.s
  plipR : ∀ s ∈ Set.Icc (0:ℝ) 1, ∀ (φ : κ → EuclideanSpace ℝ K → ℝ) (β : κ → ℝ) (L T : ℝ) (hL : 0 ≤ L) (hT : 0 ≤ T),
    (∀ j, 0 ≤ β j) → (∀ j, IsPLip (φ j) L (β j)) → BβR β ≤ T →
    ∫ g, |pR⁻¹ * ∑ j, φ j (rowL (Sum.inr j) (P.core.X (θs s g))) -
      ∫ g, pR⁻¹ * ∑ j, φ j (rowL (Sum.inr j) (P.core.X (θs 0 g))) ∂(gaussPi (NC ι κ K + 1))|
      ∂(gaussPi (NC ι κ K + 1)) ≤ (2 * (L * (T + 2 * Real.sqrt Q.α) * M) + E _ _ (plA_R Q.hα.le hL hT) (plB_R (K := K) Q.hα.le hL hT)) / Real.sqrt Q.s

variable {ΞL ΞR : Type*} [TopologicalSpace ΞL] [MeasurableSpace ΞL] [OpensMeasurableSpace ΞL]
  [SecondCountableTopology ΞL] [TopologicalSpace ΞR] [MeasurableSpace ΞR] [OpensMeasurableSpace ΞR]
  [SecondCountableTopology ΞR]

/-- `δ = n^{-1/4}`. -/
lemma delta_opt (Q : Consts ι κ) : 0 < (Real.sqrt Q.s)⁻¹ ∧ (Real.sqrt Q.s)⁻¹ ≤ 1 ∧
    ∀ a b c E' : ℝ, 2 * (a * (Real.sqrt Q.s)⁻¹ * b * c) + E' / ((Real.sqrt Q.s)⁻¹ * Q.s) =
      (2 * (a * b * c) + E') / Real.sqrt Q.s := by
  have hs := Q.s_pos
  have hq : 0 < Real.sqrt Q.s := Real.sqrt_pos.2 hs
  have hq1 : 1 ≤ Real.sqrt Q.s := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt Q.s_one
  refine ⟨inv_pos.2 hq, inv_le_one_of_one_le₀ hq1, fun a b c E' => ?_⟩
  have e : (Real.sqrt Q.s)⁻¹ * Q.s = Real.sqrt Q.s := by
    nth_rewrite 2 [← Real.mul_self_sqrt hs.le]; field_simp
  rw [e]; field_simp

namespace PopProb

variable {S : Cols K} (P : PopProb S τ ΞL ΞR) (V : KP S)

/-- The constant of the first rate. -/
noncomputable def rateE (Q : Consts ι κ) (d : ℝ) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : ℝ :=
  Mask.EFam2 Q K (P.G0 V) (P.Vb V Q d) (P.Mo V d) (P.Ebd V Q d) ha hb

/-- **The constant does not depend on `n`.** -/
lemma rateE_congr {ι' κ' : Type*} [Fintype ι'] [Fintype κ'] [DecidableEq ι'] [DecidableEq κ'] {Q : Consts ι κ}
    {Q' : Consts ι' κ'} (h : SameScalars Q Q') (d : ℝ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    P.rateE V Q d a b ha hb = P.rateE V Q' d a b ha hb := by
  simp only [rateE, Mask.EFam2, Mask.KM2, Mask.KT2, (P.KObs_congr V h d).2.2, P.Vb_congr V h, Cvar_congr h,
    Est.Frozen.A1, Est.Frozen.B1, Est.Frozen.C1', Est.Frozen.K1, Est.Frozen.K2, Est.Frozen.K3,
    Est.Frozen.K11, Est.Frozen.K12, Est.Frozen.K13, wObs, Est.Consts.β, Est.Consts.base, Est.Consts.atK,
    h.hα, h.hc₃, h.hφ₁, h.hφ₂, h.hπ₀]

variable {V} {Q : Consts ι κ} {ξ : ι → ΞL} {ς : κ → ΞR} {d : ℝ}

/-- **`thm:obs-w2`(iii) for MSR actions**, on the good row inputs. -/
theorem rates_msr [Nonempty K] (H : P.QHyps Q) (hA : S.A.Nonempty) (hV : P.Φ V = V) (hd : 0 ≤ d)
    (G : P.GoodS V Q d (ξ, ς)) : RateConcl (P.inst V ξ ς) Q (P.Mo V d) (P.rateE V Q d) := by
  have hb := (P.inst V ξ ς).bhyps H.h3 H.h4 H.hQ
  have hg := (P.inst V ξ ς).g4
  have h4 : ∀ s ∈ Set.Icc (0:ℝ) 1, ∫ g, Mask.Wt (P.inst V ξ ς).core (θs s g) ^ 4
      ∂(gaussPi (NC ι κ K + 1)) ≤ P.Mo V d := fun s hs => P.moment4_good H.hα hd G hs
  have hB : ∀ s ∈ Set.Ioo (0:ℝ) 1, ‖Mask.βC (P.inst V ξ ς).coords s‖ + Q.s⁻¹ ≤ P.Ebd V Q d * Q.s⁻¹ :=
    fun s hs => P.beta_good H hA hV hd G (Set.Ioo_subset_Icc_self hs)
  have eE : ∀ (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b),
      Mask.EFamC (P.inst V ξ ς).coords Q (P.Mo V d) (P.Ebd V Q d) ha hb = P.rateE V Q d a b ha hb :=
    fun a b ha hb => by
      unfold Mask.EFamC Mask.VC rateE
      rw [P.G0C_inst H.hα, P.Vb_inst H.hα]
  obtain ⟨hδ, hδ1, hopt⟩ := delta_opt Q
  refine ⟨fun s hs F a b ha hb' h1 h2 h3 h4' h5 h6 => ?_, fun s hs F a b ha hb' h1 h2 h3 h4' h5 h6 => ?_,
    fun s hs φ β L T hL hT hβ hφ hTβ => ?_, fun s hs φ β L T hL hT hβ hφ hTβ => ?_⟩
  · rw [← eE a b ha hb']
    exact Mask.rate_famC_L hs hb hg h4 hB F ha hb' h1 h2 h3 h4' h5 h6
  · rw [← eE a b ha hb']
    exact Mask.rate_famC_R hs hb hg h4 hB F ha hb' h1 h2 h3 h4' h5 h6
  · rw [← eE, ← hopt]
    exact Mask.rate_plipC_L hs hb hg h4 hB hL hβ hφ hT hTβ hδ hδ1
  · rw [← eE, ← hopt]
    exact Mask.rate_plipC_R hs hb hg h4 hB hL hβ hφ hT hTβ hδ hδ1

end PopProb

/-- **`thm:obs-w2`(iii) for gradient descent** (`thm:nonconvex`), on the good row inputs. -/
theorem GDPop.rates_gd {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] (D : GDPop) {M : ℕ}
    {Q : Consts ι κ} {d : ℝ} (hM : 0 < M) (H : (D.pop M).QHyps Q) (hd : 0 ≤ d) {ξ : ι → ℝ} {ς : κ → ℝ}
    (hL : D.GoodL M Q d ξ) (hR : D.GoodR M Q d ς) :
    RateConcl (D.path M ξ ς) Q ((D.pop M).Mo (D.fp M) d) ((D.pop M).rateE (D.fp M) Q d) :=
  haveI : Nonempty (GK M) := (show (gdCols M).A.Nonempty from ⟨_, mem_U ⟨0, hM⟩⟩).to_type
  (D.pop M).rates_msr H ⟨_, mem_U ⟨0, hM⟩⟩ (D.pop M).fp_spec hd ⟨hL, hR⟩

/-- **`thm:obs-w2`(iii) for SGD** (`thm:sgd`), on the good row inputs, which contain the masks. -/
theorem SGDPop.rates_sgd {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] {M : ℕ}
    (D : SGDPop M) {Q : Consts ι κ} {d : ℝ} (hM : 0 < M) (H : D.pop.QHyps Q) (hd : 0 ≤ d) {ξ : ι → Inp M}
    {ς : κ → Inp M} (G : D.pop.GoodS D.pop.fp Q d (ξ, ς)) :
    RateConcl (D.path D.pop.fp ξ ς) Q (D.pop.Mo D.pop.fp d) (D.pop.rateE D.pop.fp Q d) :=
  haveI : Nonempty (SK M) := (show (sgdCols M).A.Nonempty from ⟨_, memS_U ⟨0, hM⟩⟩).to_type
  D.pop.rates_msr H ⟨_, memS_U ⟨0, hM⟩⟩ D.pop.fp_spec hd G

end FrozenCGMT.MSR
