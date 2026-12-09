/-
**Annealed `L²` transfer of `E_g ζ_w(x_s) − E_g ζ_w(x_0)` for general block-definite objectives**
with arbitrary row-input laws (no Poincaré inequality and no `RowC1` regularity in the row inputs).

1. Fourth-moment bounds on the i.i.d. row-average deviations (`dev_four_RS`, `Sβ_pow4`) using `Frozen.dev_four_le`.
2. Squared quenched deviation bounds (`dev_quenched_sq`, `eχ_sq_ann_sq`, `eΔ_sq_ann_sq`):
   `E_w[(E_g[‖δχ_s‖²])²] ≤ CD4 / n²` and `E_w[(E_g[‖Δ_s‖²])²] ≤ CD4 / n²`.
3. Annealed `L²` transfer (`obs_L2_transfer_ann`):
   `E_w[(E_g ζ_w(x_s) − E_g ζ_w(x_0))²] ≤ KL2 / n` for every `s ∈ [0, 1]`, with `KL2` independent of `n`
   (`KL2_congr`).
-/
import FrozenCGMT.Annealed.PoincareGen
import FrozenCGMT.Frozen.Sum4

open Matrix Finset RealInnerProductSpace FrozenCGMT.Gauss MeasureTheory WithLp ProbabilityTheory
open FrozenCGMT.Bridge
open FrozenCGMT.Est (Consts fro)
open scoped ENNReal

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 2000000

namespace FrozenCGMT.Annealed

section Helpers

/-- Central fourth moment `∫ (f − ∫ f)⁴ dP`. -/
noncomputable def cm4 {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (f : Ω → ℝ) : ℝ :=
  ∫ x, (f x - ∫ y, f y ∂P) ^ 4 ∂P

lemma cm4_nonneg {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (f : Ω → ℝ) : 0 ≤ cm4 P f :=
  integral_nonneg fun _ => by positivity

lemma pow_four_add_le' (x y : ℝ) : (x + y) ^ 4 ≤ 8 * x ^ 4 + 8 * y ^ 4 := by
  have h1 : (x + y) ^ 2 ≤ 2 * (x ^ 2 + y ^ 2) := by nlinarith [sq_nonneg (x - y)]
  have h2 : (x + y) ^ 4 ≤ (2 * (x ^ 2 + y ^ 2)) ^ 2 := by
    have := pow_le_pow_left₀ (sq_nonneg (x + y)) h1 2
    linarith [show ((x + y) ^ 2) ^ 2 = (x + y) ^ 4 by ring]
  nlinarith [sq_nonneg (x ^ 2 - y ^ 2)]

lemma sq_add3_le (a b c : ℝ) : (a + b + c) ^ 2 ≤ 3 * a ^ 2 + 3 * b ^ 2 + 3 * c ^ 2 := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (a - c)]

lemma sum_pow4_le' {α : Type*} {s : Finset α} {u : α → ℝ} (hu : ∀ a ∈ s, 0 ≤ u a) :
    (∑ a ∈ s, u a) ^ 4 ≤ (s.card : ℝ) ^ 3 * ∑ a ∈ s, u a ^ 4 := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  have h := pow_sum_div_card_le_sum_pow hu 3
  have hc : (0 : ℝ) < s.card := by exact_mod_cast hs.card_pos
  rw [div_le_iff₀ (by positivity), show (3 : ℕ) + 1 = 4 from rfl] at h
  linarith [h, mul_comm (∑ a ∈ s, u a ^ 4) ((s.card : ℝ) ^ 3)]

lemma memLp_four_of_int {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f : Ω → ℝ} (hm : AEStronglyMeasurable f P) (h : Integrable (fun x => f x ^ 4) P) : MemLp f 4 P := by
  rw [← memLp_norm_rpow_iff hm (q := 4) (by norm_num) (by norm_num),
    ENNReal.div_self (by norm_num) (by norm_num), memLp_one_iff_integrable]
  refine h.congr (Filter.Eventually.of_forall fun x => ?_)
  simp only [ENNReal.toReal_ofNat, Real.norm_eq_abs]
  rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  exact ((even_two_mul 2).pow_abs (f x)).symm

lemma integrable_avg_dev_pow4 {τ Ξ : Type*} [Fintype τ] [Nonempty τ] [MeasurableSpace Ξ] (P : Measure Ξ)
    [IsProbabilityMeasure P] {Y : Ξ → ℝ} (hY : MemLp Y 4 P) :
    Integrable (fun ξ : τ → Ξ => ((Fintype.card τ : ℝ)⁻¹ * ∑ i, Y (ξ i) - ∫ x, Y x ∂P) ^ 4)
      (Measure.pi fun _ : τ => P) := by
  set μ := Measure.pi fun _ : τ => P
  have mp : ∀ i, MeasurePreserving (Function.eval i) μ P := fun i => measurePreserving_eval _ i
  have hX : ∀ i, MemLp (fun ξ : τ → Ξ => Y (ξ i)) 4 μ := fun i => hY.comp_measurePreserving (mp i)
  have hS : MemLp (fun ξ : τ → Ξ => ∑ i : τ, Y (ξ i)) 4 μ := by
    have := memLp_finsetSum' (Finset.univ : Finset τ) fun i _ => hX i
    convert this using 1; ext ξ; simp [Finset.sum_apply]
  exact Frozen.integrable_pow4 ((hS.const_mul _).sub (memLp_const _))

/-- `memLp_rE` for arbitrary `p : ℝ≥0∞`. -/
lemma memLp_rE_p {K Ξ : Type*} [Fintype K] [DecidableEq K] [TopologicalSpace Ξ] [MeasurableSpace Ξ]
    [OpensMeasurableSpace Ξ] [SecondCountableTopology Ξ]
    (Sg : Matrix K K ℝ) (P : Measure Ξ) [IsProbabilityMeasure P] {Φ : Ξ → EuclideanSpace ℝ K → ℝ}
    (hΦ : Continuous (fun p : Ξ × EuclideanSpace ℝ K => Φ p.1 p.2)) {h : Ξ → ℝ} {p : ℝ≥0∞}
    (hh : MemLp h p P) {c₁ c₂ : ℝ} (hc₂ : 0 ≤ c₂)
    (hb : ∀ ξ z, |Φ ξ z| ≤ c₁ + c₂ * ‖z‖ ^ 2 + h ξ) : MemLp (rE Sg Φ) p P := by
  set G := multivariateGaussian (0 : EuclideanSpace ℝ K) Sg
  set m2 := ∫ z, ‖z‖ ^ 2 ∂G
  have hmeas : StronglyMeasurable (rE Sg Φ) := RowSide.stronglyMeasurable_rowE Sg hΦ
  have hbd : ∀ ξ, ‖rE Sg Φ ξ‖ ≤ (c₁ + c₂ * m2) + h ξ := fun ξ => by
    have hq : Integrable (fun z : EuclideanSpace ℝ K => c₂ * ‖z‖ ^ 2) G := (integrable_normSq_gauss Sg).const_mul _
    have hi : Integrable (fun z : EuclideanSpace ℝ K => (c₁ + c₂ * ‖z‖ ^ 2) + h ξ) G :=
      ((integrable_const _).add hq).add (integrable_const _)
    refine (norm_integral_le_of_norm_le hi (Filter.Eventually.of_forall fun z => ?_)).trans (le_of_eq ?_)
    · rw [Real.norm_eq_abs]; exact hb ξ z
    · have hi1 : Integrable (fun z : EuclideanSpace ℝ K => c₁ + c₂ * ‖z‖ ^ 2) G := (integrable_const c₁).add hq
      rw [integral_add (f := fun z : EuclideanSpace ℝ K => c₁ + c₂ * ‖z‖ ^ 2) (g := fun _ => h ξ) hi1
        (integrable_const (h ξ)), integral_add (f := fun _ => c₁) (g := fun z : EuclideanSpace ℝ K => c₂ * ‖z‖ ^ 2)
        (integrable_const c₁) hq, integral_const_mul]
      simp [m2, G]
  have hg : MemLp (fun ξ => (c₁ + c₂ * m2) + h ξ) p P := (memLp_const _).add hh
  refine hg.mono hmeas.aestronglyMeasurable (Filter.Eventually.of_forall fun ξ => ?_)
  exact (hbd ξ).trans (Real.le_norm_self _)

lemma memLp_YQ4 {K Ξ : Type*} [Fintype K] [DecidableEq K] [TopologicalSpace Ξ] [MeasurableSpace Ξ]
    [OpensMeasurableSpace Ξ] [SecondCountableTopology Ξ]
    (G : RowSide Ξ K) (Sg : Matrix K K ℝ) (P : Measure Ξ) [IsProbabilityMeasure P]
    (hg8 : Integrable (fun ξ => g0sq G ξ ^ 4) P) (a b : K) : MemLp (YQ G Sg a b) 4 P := by
  have hμ := G.hμ
  have hgsq4 : MemLp (g0sq G) 4 P := memLp_four_of_int (continuous_g0sq G).aestronglyMeasurable hg8
  refine memLp_rE_p Sg P (cont_solmul G a b) (hgsq4.const_mul (2 / G.μ ^ 2)) (c₁ := 0)
    (c₂ := 2 / G.μ ^ 2) (by positivity) fun ξ z => ?_
  have ha := PiLp.norm_apply_le (G.sol ξ z) a
  have hb := PiLp.norm_apply_le (G.sol ξ z) b
  rw [Real.norm_eq_abs] at ha hb
  rw [abs_mul, zero_add]
  have := sol_sq_le G ξ z
  calc |G.sol ξ z a| * |G.sol ξ z b| ≤ ‖G.sol ξ z‖ * ‖G.sol ξ z‖ :=
        mul_le_mul ha hb (abs_nonneg _) (norm_nonneg _)
    _ ≤ _ := by unfold g0sq; nlinarith

lemma memLp_Yχ4 {K Ξ : Type*} [Fintype K] [DecidableEq K] [TopologicalSpace Ξ] [MeasurableSpace Ξ]
    [OpensMeasurableSpace Ξ] [SecondCountableTopology Ξ]
    (G : RowSide Ξ K) (Sg : Matrix K K ℝ) (P : Measure Ξ) [IsProbabilityMeasure P]
    (a b : K) : MemLp (Yχ G Sg a b) 4 P :=
  memLp_rE_p Sg P (G.continuous_respEnt a b) (memLp_const (0 : ℝ)) (c₁ := G.μ⁻¹) (c₂ := 0) le_rfl
    fun ξ z => by simpa using G.abs_respEnt_le ξ z a b

end Helpers

section DevFour

variable {ι κ K : Type*} [Fintype ι] [Fintype κ] [Fintype K]
  [DecidableEq ι] [DecidableEq κ] [DecidableEq K]
  {N : ℕ} {Λ : Type*} [Fintype Λ]
  {ΞL ΞR : Type*} [TopologicalSpace ΞL] [TopologicalSpace ΞR] [MeasurableSpace ΞL] [MeasurableSpace ΞR]
  [OpensMeasurableSpace ΞL] [OpensMeasurableSpace ΞR]
  [SecondCountableTopology ΞL] [SecondCountableTopology ΞR]
  {Q : Consts ι κ} {FL : RowSide ΞL K} {FR : RowSide ΞR K}
  (PL : Measure ΞL) (PR : Measure ΞR) [IsProbabilityMeasure PL] [IsProbabilityMeasure PR]

local notation "Sp" => EuclideanSpace ℝ ((ι ⊕ κ) × K)
local notation "nR" => (Fintype.card ι : ℝ)
local notation "pR" => (Fintype.card κ : ℝ)
local notation "W" => (ι → ΞL) × (κ → ΞR)
local notation "θs" => Frozen.Core.thS

/-- Fourth moment of the row-sum deviation `RS fL fR w − (E fL + α⁻¹ E fR)`. -/
lemma RS_dev_pow4 [Nonempty ι] [Nonempty κ] {fL : ΞL → ℝ} {fR : ΞR → ℝ}
    (hfLm : Measurable fL) (hfRm : Measurable fR) (hfL : MemLp fL 4 PL) (hfR : MemLp fR 4 PR) :
    Integrable (fun w : W => (RS (ι := ι) (κ := κ) fL fR w -
      ((∫ x, fL x ∂PL) + Q.α⁻¹ * ∫ y, fR y ∂PR)) ^ 4) (PW ι κ PL PR) ∧
    ∫ w : W, (RS (ι := ι) (κ := κ) fL fR w -
      ((∫ x, fL x ∂PL) + Q.α⁻¹ * ∫ y, fR y ∂PR)) ^ 4 ∂(PW ι κ PL PR) ≤
      24 * (cm4 PL fL + Q.α⁻¹ ^ 2 * cm4 PR fR) / nR ^ 2 := by
  have hn := nR_pos Q
  have hp := pR_pos Q
  have hα := Q.hα
  have hL := Frozen.dev_four_le (τ := ι) PL hfLm hfL
  have hR := Frozen.dev_four_le (τ := κ) PR hfRm hfR
  have iL : Integrable (fun w : W => ((nR⁻¹ * ∑ i : ι, fL (w.1 i)) - ∫ x, fL x ∂PL) ^ 4) (PW ι κ PL PR) :=
    (integrable_avg_dev_pow4 (τ := ι) PL hfL).comp_fst _
  have iR : Integrable (fun w : W => ((pR⁻¹ * ∑ j : κ, fR (w.2 j)) - ∫ y, fR y ∂PR) ^ 4) (PW ι κ PL PR) :=
    (integrable_avg_dev_pow4 (τ := κ) PR hfR).comp_snd _
  have eRS : ∀ w : W, RS (ι := ι) (κ := κ) fL fR w - ((∫ x, fL x ∂PL) + Q.α⁻¹ * ∫ y, fR y ∂PR) =
      (nR⁻¹ * ∑ i : ι, fL (w.1 i) - ∫ x, fL x ∂PL) +
        Q.α⁻¹ * (pR⁻¹ * ∑ j : κ, fR (w.2 j) - ∫ y, fR y ∂PR) := fun w => by
    unfold RS
    have hnp : nR⁻¹ = Q.α⁻¹ * pR⁻¹ := by rw [Q.hnp]; field_simp
    rw [mul_add, hnp]; ring
  have hm : Measurable fun w : W =>
      (RS (ι := ι) (κ := κ) fL fR w - ((∫ x, fL x ∂PL) + Q.α⁻¹ * ∫ y, fR y ∂PR)) ^ 4 := by
    have m1 : Measurable fun w : W => nR⁻¹ * ∑ i : ι, fL (w.1 i) :=
      (Finset.measurable_sum _ fun i _ => hfLm.comp ((measurable_pi_apply i).comp measurable_fst)).const_mul _
    have m2 : Measurable fun w : W => pR⁻¹ * ∑ j : κ, fR (w.2 j) :=
      (Finset.measurable_sum _ fun j _ => hfRm.comp ((measurable_pi_apply j).comp measurable_snd)).const_mul _
    have e' : (fun w : W => RS (ι := ι) (κ := κ) fL fR w - ((∫ x, fL x ∂PL) + Q.α⁻¹ * ∫ y, fR y ∂PR)) =
        fun w => (nR⁻¹ * ∑ i : ι, fL (w.1 i) - ∫ x, fL x ∂PL) +
          Q.α⁻¹ * (pR⁻¹ * ∑ j : κ, fR (w.2 j) - ∫ y, fR y ∂PR) := funext eRS
    have e4 : (fun w : W => (RS (ι := ι) (κ := κ) fL fR w - ((∫ x, fL x ∂PL) + Q.α⁻¹ * ∫ y, fR y ∂PR)) ^ 4) =
        fun w => ((nR⁻¹ * ∑ i : ι, fL (w.1 i) - ∫ x, fL x ∂PL) +
          Q.α⁻¹ * (pR⁻¹ * ∑ j : κ, fR (w.2 j) - ∫ y, fR y ∂PR)) ^ 4 := funext fun w => by rw [eRS w]
    rw [e4]
    exact ((m1.sub measurable_const).add ((m2.sub measurable_const).const_mul _)).pow_const 4
  have hpt : ∀ w : W, (RS (ι := ι) (κ := κ) fL fR w - ((∫ x, fL x ∂PL) + Q.α⁻¹ * ∫ y, fR y ∂PR)) ^ 4 ≤
      8 * (nR⁻¹ * ∑ i : ι, fL (w.1 i) - ∫ x, fL x ∂PL) ^ 4 +
        8 * Q.α⁻¹ ^ 4 * (pR⁻¹ * ∑ j : κ, fR (w.2 j) - ∫ y, fR y ∂PR) ^ 4 := fun w => by
    rw [eRS w]
    refine (pow_four_add_le' _ _).trans (le_of_eq ?_)
    rw [mul_pow]; ring
  have hdom : Integrable (fun w : W => 8 * (nR⁻¹ * ∑ i : ι, fL (w.1 i) - ∫ x, fL x ∂PL) ^ 4 +
      8 * Q.α⁻¹ ^ 4 * (pR⁻¹ * ∑ j : κ, fR (w.2 j) - ∫ y, fR y ∂PR) ^ 4) (PW ι κ PL PR) :=
    (iL.const_mul _).add (iR.const_mul _)
  have hi : Integrable (fun w : W => (RS (ι := ι) (κ := κ) fL fR w -
      ((∫ x, fL x ∂PL) + Q.α⁻¹ * ∫ y, fR y ∂PR)) ^ 4) (PW ι κ PL PR) :=
    hdom.mono' hm.aestronglyMeasurable (Filter.Eventually.of_forall fun w => by
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]; exact hpt w)
  refine ⟨hi, (integral_mono hi hdom hpt).trans ?_⟩
  rw [integral_add (iL.const_mul _) (iR.const_mul _), integral_const_mul, integral_const_mul,
    integral_fun_fst (f := fun ξ : ι → ΞL => (nR⁻¹ * ∑ i, fL (ξ i) - ∫ x, fL x ∂PL) ^ 4),
    integral_fun_snd (f := fun ς : κ → ΞR => (pR⁻¹ * ∑ j, fR (ς j) - ∫ y, fR y ∂PR) ^ 4)]
  simp only [probReal_univ, one_smul]
  have eL : ∫ ξ, (nR⁻¹ * ∑ i, fL (ξ i) - ∫ x, fL x ∂PL) ^ 4 ∂(Measure.pi fun _ : ι => PL) ≤
      3 * cm4 PL fL / nR ^ 2 := by simpa [cm4] using hL
  have eR : ∫ ς, (pR⁻¹ * ∑ j, fR (ς j) - ∫ y, fR y ∂PR) ^ 4 ∂(Measure.pi fun _ : κ => PR) ≤
      3 * cm4 PR fR / pR ^ 2 := by simpa [cm4] using hR
  have h1 := mul_le_mul_of_nonneg_left eL (by positivity : (0 : ℝ) ≤ 8)
  have h2 := mul_le_mul_of_nonneg_left eR (by positivity : (0 : ℝ) ≤ 8 * Q.α⁻¹ ^ 4)
  have eα : 8 * Q.α⁻¹ ^ 4 * (3 * cm4 PR fR / pR ^ 2) = 24 * (Q.α⁻¹ ^ 2 * cm4 PR fR) / nR ^ 2 := by
    rw [Q.hnp]; field_simp [hp.ne', hα.ne', hn.ne']; ring
  have eL' : 8 * (3 * cm4 PL fL / nR ^ 2) = 24 * cm4 PL fL / nR ^ 2 := by ring
  rw [eα] at h2; rw [eL'] at h1
  have hsum : 24 * cm4 PL fL / nR ^ 2 + 24 * (Q.α⁻¹ ^ 2 * cm4 PR fR) / nR ^ 2 =
      24 * (cm4 PL fL + Q.α⁻¹ ^ 2 * cm4 PR fR) / nR ^ 2 := by ring
  linarith

/-- Constant for `Sβ_pow4`: `E S_β⁴ ≤ VB4 / n²`. -/
noncomputable def VB4 (F : IIDFam Q FL FR Λ N) : ℝ :=
  (Fintype.card K : ℝ) ^ 6 * ∑ a, ∑ b, 192 * (cm4 PL (YQ FL F.C₀.QR a b) + cm4 PL (Yχ FL F.C₀.QR a b) +
    (Q.α ^ 2 * cm4 PR (YQ FR (Q.α • F.C₀.QL) a b) + Q.α ^ 2 * cm4 PR (Yχ FR (Q.α • F.C₀.QL) a b)))

lemma VB4_nonneg (F : IIDFam Q FL FR Λ N) : 0 ≤ VB4 PL PR F := by
  unfold VB4
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => ?_)
  have := cm4_nonneg PL (YQ FL F.C₀.QR a b)
  have := cm4_nonneg PL (Yχ FL F.C₀.QR a b)
  have := cm4_nonneg PR (YQ FR (Q.α • F.C₀.QL) a b)
  have := cm4_nonneg PR (Yχ FR (Q.α • F.C₀.QL) a b)
  positivity

/-- Fourth moment of `Sβ`: `E S_β⁴ ≤ VB4 / n²`. -/
theorem Sβ_pow4 [Nonempty ι] [Nonempty κ] (F : IIDFam Q FL FR Λ N)
    (hg8L : Integrable (fun ξ => g0sq FL ξ ^ 4) PL) (hg8R : Integrable (fun ς => g0sq FR ς ^ 4) PR) :
    Integrable (fun w => Sβ F PL PR w ^ 4) (PW ι κ PL PR) ∧
      ∫ w, Sβ F PL PR w ^ 4 ∂(PW ι κ PL PR) ≤ VB4 PL PR F / nR ^ 2 := by
  have hn := nR_pos Q
  have hp := pR_pos Q
  have hα := Q.hα
  have hL : ∀ {Y : ΞL → ℝ}, Measurable Y → MemLp Y 4 PL →
      Integrable (fun w : W => devLi PL Y w.1 ^ 4) (PW ι κ PL PR) ∧
      ∫ w : W, devLi PL Y w.1 ^ 4 ∂(PW ι κ PL PR) ≤ 3 * cm4 PL Y / nR ^ 2 := fun {Y} hm hY => by
    have e := Frozen.dev_four_le (τ := ι) PL hm hY
    have e4 : ∀ w : W, devLi PL Y w.1 ^ 4 = (nR⁻¹ * ∑ i : ι, Y (w.1 i) - ∫ x, Y x ∂PL) ^ 4 := fun w => by
      simp only [devLi]; exact (even_two_mul 2).pow_abs _
    simp_rw [e4]
    refine ⟨(integrable_avg_dev_pow4 (τ := ι) PL hY).comp_fst _, ?_⟩
    rw [integral_fun_fst (f := fun ξ : ι → ΞL => (nR⁻¹ * ∑ i, Y (ξ i) - ∫ x, Y x ∂PL) ^ 4)]
    simpa [cm4] using e
  have hR : ∀ {Y : ΞR → ℝ}, Measurable Y → MemLp Y 4 PR →
      Integrable (fun w : W => devRi PR Y w.2 ^ 4) (PW ι κ PL PR) ∧
      ∫ w : W, devRi PR Y w.2 ^ 4 ∂(PW ι κ PL PR) ≤ 3 * Q.α ^ 2 * cm4 PR Y / nR ^ 2 := fun {Y} hm hY => by
    have e := Frozen.dev_four_le (τ := κ) PR hm hY
    have e4 : ∀ w : W, devRi PR Y w.2 ^ 4 = (pR⁻¹ * ∑ j : κ, Y (w.2 j) - ∫ y, Y y ∂PR) ^ 4 := fun w => by
      simp only [devRi]; exact (even_two_mul 2).pow_abs _
    simp_rw [e4]
    refine ⟨(integrable_avg_dev_pow4 (τ := κ) PR hY).comp_snd _, ?_⟩
    rw [integral_fun_snd (f := fun ς : κ → ΞR => (pR⁻¹ * ∑ j, Y (ς j) - ∫ y, Y y ∂PR) ^ 4)]
    have e2 : 3 * cm4 PR Y / pR ^ 2 = 3 * Q.α ^ 2 * cm4 PR Y / nR ^ 2 := by rw [Q.hnp]; field_simp
    rw [← e2]; simpa [cm4] using e
  have mQL : ∀ a b, Measurable (YQ FL F.C₀.QR a b) := fun a b =>
    (RowSide.stronglyMeasurable_rowE F.C₀.QR (cont_solmul FL a b)).measurable
  have mχL : ∀ a b, Measurable (Yχ FL F.C₀.QR a b) := fun a b =>
    (RowSide.stronglyMeasurable_rowE F.C₀.QR (FL.continuous_respEnt a b)).measurable
  have mQR : ∀ a b, Measurable (YQ FR (Q.α • F.C₀.QL) a b) := fun a b =>
    (RowSide.stronglyMeasurable_rowE (Q.α • F.C₀.QL) (cont_solmul FR a b)).measurable
  have mχR : ∀ a b, Measurable (Yχ FR (Q.α • F.C₀.QL) a b) := fun a b =>
    (RowSide.stronglyMeasurable_rowE (Q.α • F.C₀.QL) (FR.continuous_respEnt a b)).measurable
  have q1 := fun a b => hL (mQL a b) (memLp_YQ4 FL F.C₀.QR PL hg8L a b)
  have q2 := fun a b => hL (mχL a b) (memLp_Yχ4 FL F.C₀.QR PL a b)
  have q3 := fun a b => hR (mQR a b) (memLp_YQ4 FR (Q.α • F.C₀.QL) PR hg8R a b)
  have q4 := fun a b => hR (mχR a b) (memLp_Yχ4 FR (Q.α • F.C₀.QL) PR a b)
  set T : K → K → W → ℝ := fun a b w => 64 * (devLi PL (YQ FL F.C₀.QR a b) w.1 ^ 4 +
    devLi PL (Yχ FL F.C₀.QR a b) w.1 ^ 4 + (devRi PR (YQ FR (Q.α • F.C₀.QL) a b) w.2 ^ 4 +
      devRi PR (Yχ FR (Q.α • F.C₀.QL) a b) w.2 ^ 4)) with hT
  have hTi : ∀ a b, Integrable (T a b) (PW ι κ PL PR) := fun a b =>
    (((q1 a b).1.add (q2 a b).1).add ((q3 a b).1.add (q4 a b).1)).const_mul 64
  have hTe : ∀ a b, ∫ w, T a b w ∂(PW ι κ PL PR) ≤
      192 * (cm4 PL (YQ FL F.C₀.QR a b) + cm4 PL (Yχ FL F.C₀.QR a b) +
        (Q.α ^ 2 * cm4 PR (YQ FR (Q.α • F.C₀.QL) a b) + Q.α ^ 2 * cm4 PR (Yχ FR (Q.α • F.C₀.QL) a b))) / nR ^ 2 := by
    intro a b
    have j1 : Integrable (fun w : W => devLi PL (YQ FL F.C₀.QR a b) w.1 ^ 4 +
        devLi PL (Yχ FL F.C₀.QR a b) w.1 ^ 4) (PW ι κ PL PR) := (q1 a b).1.add (q2 a b).1
    have j2 : Integrable (fun w : W => devRi PR (YQ FR (Q.α • F.C₀.QL) a b) w.2 ^ 4 +
        devRi PR (Yχ FR (Q.α • F.C₀.QL) a b) w.2 ^ 4) (PW ι κ PL PR) := (q3 a b).1.add (q4 a b).1
    simp only [hT]
    rw [integral_const_mul, integral_add j1 j2, integral_add (q1 a b).1 (q2 a b).1,
      integral_add (q3 a b).1 (q4 a b).1]
    have h1 := (q1 a b).2; have h2 := (q2 a b).2; have h3 := (q3 a b).2; have h4 := (q4 a b).2
    have hsum : 64 * (3 * cm4 PL (YQ FL F.C₀.QR a b) / nR ^ 2 + 3 * cm4 PL (Yχ FL F.C₀.QR a b) / nR ^ 2 +
        (3 * Q.α ^ 2 * cm4 PR (YQ FR (Q.α • F.C₀.QL) a b) / nR ^ 2 +
          3 * Q.α ^ 2 * cm4 PR (Yχ FR (Q.α • F.C₀.QL) a b) / nR ^ 2)) =
        192 * (cm4 PL (YQ FL F.C₀.QR a b) + cm4 PL (Yχ FL F.C₀.QR a b) +
          (Q.α ^ 2 * cm4 PR (YQ FR (Q.α • F.C₀.QL) a b) + Q.α ^ 2 * cm4 PR (Yχ FR (Q.α • F.C₀.QL) a b))) / nR ^ 2 := by
      ring
    linarith
  have hpt : ∀ w, Sβ F PL PR w ^ 4 ≤ (Fintype.card K : ℝ) ^ 6 * ∑ a, ∑ b, T a b w := fun w => by
    have h1 : Sβ F PL PR w ^ 4 ≤ (Fintype.card K : ℝ) ^ 3 * ∑ a, (∑ b, tβ F PL PR w a b) ^ 4 :=
      sum_pow4_le' fun a _ => Finset.sum_nonneg fun b _ => by
        unfold tβ devLi devRi; positivity
    have h2 : ∀ a, (∑ b, tβ F PL PR w a b) ^ 4 ≤ (Fintype.card K : ℝ) ^ 3 * ∑ b, T a b w := fun a => by
      refine (sum_pow4_le' fun b _ => by unfold tβ devLi devRi; positivity).trans
        (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun b _ => ?_) (by positivity))
      simp only [tβ, hT]
      set x := devLi PL (YQ FL F.C₀.QR a b) w.1
      set y := devLi PL (Yχ FL F.C₀.QR a b) w.1
      set z := devRi PR (YQ FR (Q.α • F.C₀.QL) a b) w.2
      set u := devRi PR (Yχ FR (Q.α • F.C₀.QL) a b) w.2
      have hxy := pow_four_add_le' x y
      have hzu := pow_four_add_le' z u
      have htot := pow_four_add_le' (x + y) (z + u)
      linarith
    calc _ ≤ (Fintype.card K : ℝ) ^ 3 * ∑ a, (∑ b, tβ F PL PR w a b) ^ 4 := h1
      _ ≤ (Fintype.card K : ℝ) ^ 3 * ∑ a, ((Fintype.card K : ℝ) ^ 3 * ∑ b, T a b w) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ => h2 a) (by positivity)
      _ = _ := by rw [← Finset.mul_sum]; ring
  have hsum : Integrable (fun w => ∑ a, ∑ b, T a b w) (PW ι κ PL PR) :=
    integrable_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => hTi a b
  have hSm : Measurable (Sβ F PL PR) := by
    unfold Sβ tβ
    refine Finset.measurable_sum _ fun a _ => Finset.measurable_sum _ fun b _ => ?_
    have dL : ∀ {Y : ΞL → ℝ}, Measurable Y → Measurable fun w : W => devLi PL Y w.1 := fun {Y} hY =>
      (((Finset.measurable_sum _ fun i _ => hY.comp ((measurable_pi_apply i).comp measurable_fst)).const_mul _).sub
        measurable_const).abs
    have dR : ∀ {Y : ΞR → ℝ}, Measurable Y → Measurable fun w : W => devRi PR Y w.2 := fun {Y} hY =>
      (((Finset.measurable_sum _ fun j _ => hY.comp ((measurable_pi_apply j).comp measurable_snd)).const_mul _).sub
        measurable_const).abs
    exact ((dL (mQL a b)).add (dL (mχL a b))).add ((dR (mQR a b)).add (dR (mχR a b)))
  have hi : Integrable (fun w => Sβ F PL PR w ^ 4) (PW ι κ PL PR) :=
    (hsum.const_mul _).mono' (hSm.pow_const 4).aestronglyMeasurable (Filter.Eventually.of_forall fun w => by
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]; exact hpt w)
  refine ⟨hi, (integral_mono hi (hsum.const_mul _) hpt).trans ?_⟩
  rw [integral_const_mul, integral_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => hTi a b,
    VB4, mul_div_assoc, Finset.sum_div]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ => ?_) (by positivity)
  rw [integral_finsetSum _ fun b _ => hTi a b, Finset.sum_div]
  exact Finset.sum_le_sum fun b _ => hTe a b

/-- Constant for `dev_sq_ann_sq`: `E_w[(E_g (ent − tgt)²)²] ≤ CE4 / n²`. -/
noncomputable def CE4 (F : IIDFam Q FL FR Λ N) (i : Fin 4 × K × K) : ℝ :=
  3 * Vc F.C₀ Q (cT PL PR Q FL FR) ^ 2 +
    24 * Real.exp (Kbc F.C₀ Q K (cT PL PR Q FL FR)) ^ 4 * (VB4 PL PR F + 1) +
    48 * cD F i ^ 2 * (24 * (cm4 PL (g0sq FL) + Q.α⁻¹ ^ 2 * cm4 PR (g0sq FR)))

lemma CE4_nonneg (F : IIDFam Q FL FR Λ N) (i : Fin 4 × K × K) : 0 ≤ CE4 PL PR F i := by
  have := VB4_nonneg PL PR F
  have := cm4_nonneg PL (g0sq FL)
  have := cm4_nonneg PR (g0sq FR)
  unfold CE4; positivity

/-- **Squared quenched entry deviation**: `E_w[(E_g (ent − tgt)²)²] ≤ CE4 / n²`. -/
theorem dev_sq_ann_sq [Nonempty K] [Nonempty ι] [Nonempty κ] (F : IIDFam Q FL FR Λ N)
    (fp : PopFP F.C₀ Q FL FR PL PR)
    (hg8L : Integrable (fun ξ => g0sq FL ξ ^ 4) PL) (hg8R : Integrable (fun ς => g0sq FR ς ^ 4) PR)
    (i : Fin 4 × K × K) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    Integrable (fun w : W => (∫ g, (ent (F.m w) i (θs s g) - tgt F.C₀ i) ^ 2 ∂(gaussPi (N + 1))) ^ 2)
      (PW ι κ PL PR) ∧
    ∫ w : W, (∫ g, (ent (F.m w) i (θs s g) - tgt F.C₀ i) ^ 2 ∂(gaussPi (N + 1))) ^ 2 ∂(PW ι κ PL PR) ≤
      CE4 PL PR F i / nR ^ 2 := by
  have hn := nR_pos Q
  have h1 := Sβ_pow4 PL PR F hg8L hg8R
  have h2 := RS_dev_pow4 (Q := Q) PL PR (continuous_g0sq FL).measurable (continuous_g0sq FR).measurable
    (memLp_four_of_int (continuous_g0sq FL).aestronglyMeasurable hg8L)
    (memLp_four_of_int (continuous_g0sq FR).aestronglyMeasurable hg8R)
  set e := Real.exp (Kbc F.C₀ Q K (cT PL PR Q FL FR))
  set a : ℝ := Vc F.C₀ Q (cT PL PR Q FL FR) / nR
  have hpt : ∀ w : W, (∫ g, (ent (F.m w) i (θs s g) - tgt F.C₀ i) ^ 2 ∂(gaussPi (N + 1))) ^ 2 ≤
      3 * a ^ 2 + 24 * e ^ 4 * (Sβ F PL PR w ^ 4 + (nR ^ 2)⁻¹) +
        48 * cD F i ^ 2 * (Sg FL FR w - mS PL PR Q FL FR) ^ 4 := fun w => by
    have hq := dev_quenched PL PR F fp i w hs
    have hnn : 0 ≤ ∫ g, (ent (F.m w) i (θs s g) - tgt F.C₀ i) ^ 2 ∂(gaussPi (N + 1)) :=
      integral_nonneg fun _ => sq_nonneg _
    have hsq := pow_le_pow_left₀ hnn hq 2
    have h3 := sq_add3_le a (2 * e ^ 2 * (Sβ F PL PR w ^ 2 + nR⁻¹))
      (4 * cD F i * (Sg FL FR w - mS PL PR Q FL FR) ^ 2)
    have hb : (2 * e ^ 2 * (Sβ F PL PR w ^ 2 + nR⁻¹)) ^ 2 ≤ 8 * e ^ 4 * (Sβ F PL PR w ^ 4 + (nR ^ 2)⁻¹) := by
      have hss : (Sβ F PL PR w ^ 2 + nR⁻¹) ^ 2 ≤ 2 * (Sβ F PL PR w ^ 4 + (nR ^ 2)⁻¹) := by
        nlinarith [sq_nonneg (Sβ F PL PR w ^ 2 - nR⁻¹), show (nR⁻¹) ^ 2 = (nR ^ 2)⁻¹ by ring]
      calc (2 * e ^ 2 * (Sβ F PL PR w ^ 2 + nR⁻¹)) ^ 2
          = 4 * e ^ 4 * (Sβ F PL PR w ^ 2 + nR⁻¹) ^ 2 := by ring
        _ ≤ 4 * e ^ 4 * (2 * (Sβ F PL PR w ^ 4 + (nR ^ 2)⁻¹)) :=
            mul_le_mul_of_nonneg_left hss (by positivity)
        _ = 8 * e ^ 4 * (Sβ F PL PR w ^ 4 + (nR ^ 2)⁻¹) := by ring
    have hc : (4 * cD F i * (Sg FL FR w - mS PL PR Q FL FR) ^ 2) ^ 2 =
        16 * cD F i ^ 2 * (Sg FL FR w - mS PL PR Q FL FR) ^ 4 := by ring
    linarith
  have hm : Measurable fun w : W => (∫ g, (ent (F.m w) i (θs s g) - tgt F.C₀ i) ^ 2 ∂(gaussPi (N + 1))) ^ 2 :=
    ((((cont_entS F i s).sub continuous_const).pow 2).stronglyMeasurable.integral_prod_right').measurable.pow_const 2
  have j1 : Integrable (fun w : W => 24 * e ^ 4 * (Sβ F PL PR w ^ 4 + (nR ^ 2)⁻¹)) (PW ι κ PL PR) :=
    (h1.1.add (integrable_const _)).const_mul _
  have j2 : Integrable (fun w : W => 48 * cD F i ^ 2 * (Sg FL FR w - mS PL PR Q FL FR) ^ 4) (PW ι κ PL PR) :=
    h2.1.const_mul _
  have j0 : Integrable (fun w : W => 3 * a ^ 2 + 24 * e ^ 4 * (Sβ F PL PR w ^ 4 + (nR ^ 2)⁻¹)) (PW ι κ PL PR) :=
    (integrable_const _).add j1
  have hi : Integrable (fun w : W => (∫ g, (ent (F.m w) i (θs s g) - tgt F.C₀ i) ^ 2 ∂(gaussPi (N + 1))) ^ 2)
      (PW ι κ PL PR) :=
    (j0.add j2).mono' hm.aestronglyMeasurable (Filter.Eventually.of_forall fun w => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hpt w)
  refine ⟨hi, (integral_mono hi (j0.add j2) hpt).trans ?_⟩
  simp only [Pi.add_apply]
  rw [integral_add j0 j2, integral_add (integrable_const _) j1, integral_const_mul, integral_const_mul,
    integral_add h1.1 (integrable_const _)]
  simp only [integral_const, probReal_univ, one_smul]
  have k1 := mul_le_mul_of_nonneg_left h1.2 (by positivity : (0 : ℝ) ≤ 24 * e ^ 4)
  have k2 := mul_le_mul_of_nonneg_left h2.2 (by positivity : (0 : ℝ) ≤ 48 * cD F i ^ 2)
  have ha2 : 3 * a ^ 2 = 3 * Vc F.C₀ Q (cT PL PR Q FL FR) ^ 2 / nR ^ 2 := by simp only [a]; ring
  have hfin : CE4 PL PR F i / nR ^ 2 = 3 * Vc F.C₀ Q (cT PL PR Q FL FR) ^ 2 / nR ^ 2 +
      24 * e ^ 4 * (VB4 PL PR F / nR ^ 2 + (nR ^ 2)⁻¹) +
      48 * cD F i ^ 2 * (24 * (cm4 PL (g0sq FL) + Q.α⁻¹ ^ 2 * cm4 PR (g0sq FR)) / nR ^ 2) := by
    unfold CE4; ring
  have k2' : ∫ w, 48 * cD F i ^ 2 * (Sg FL FR w - mS PL PR Q FL FR) ^ 4 ∂(PW ι κ PL PR) ≤
      48 * cD F i ^ 2 * (24 * (cm4 PL (g0sq FL) + Q.α⁻¹ ^ 2 * cm4 PR (g0sq FR)) / nR ^ 2) := by
    rw [integral_const_mul]; exact k2
  rw [hfin]
  linarith

/-- Constant for `eχ_sq_ann_sq` and `eΔ_sq_ann_sq`. -/
noncomputable def CD4 (F : IIDFam Q FL FR Λ N) : ℝ :=
  4 * (1 + Q.α ^ 2) ^ 2 * (Fintype.card (Fin 4 × K × K) : ℝ) * ∑ i, CE4 PL PR F i

lemma CD4_nonneg (F : IIDFam Q FL FR Λ N) : 0 ≤ CD4 PL PR F := by
  unfold CD4
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => CE4_nonneg PL PR F i)

lemma dev_D_sq [Nonempty K] [Nonempty ι] [Nonempty κ] (F : IIDFam Q FL FR Λ N)
    (fp : PopFP F.C₀ Q FL FR PL PR)
    (hg8L : Integrable (fun ξ => g0sq FL ξ ^ 4) PL) (hg8R : Integrable (fun ς => g0sq FR ς ^ 4) PR)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) (j₁ j₂ : Fin 4) {D : W × (Fin (N + 1) → ℝ) → ℝ}
    (hD : ∀ p, D p = fro (fun a b => ent (F.m p.1) (j₁, a, b) (θs s p.2) - tgt F.C₀ (j₁, a, b)) +
      nR / pR * fro (fun a b => ent (F.m p.1) (j₂, a, b) (θs s p.2) - tgt F.C₀ (j₂, a, b)))
    (hDc : Continuous D) :
    Integrable (fun w : W => (∫ g, D (w, g) ^ 2 ∂(gaussPi (N + 1))) ^ 2) (PW ι κ PL PR) ∧
    ∫ w : W, (∫ g, D (w, g) ^ 2 ∂(gaussPi (N + 1))) ^ 2 ∂(PW ι κ PL PR) ≤ CD4 PL PR F / nR ^ 2 := by
  set dv : Fin 4 × K × K → W × (Fin (N + 1) → ℝ) → ℝ := fun i p =>
    (ent (F.m p.1) i (θs s p.2) - tgt F.C₀ i) ^ 2
  have hi := fun i => dev_sq_ann_sq PL PR F fp hg8L hg8R i hs
  have hptD : ∀ p, D p ^ 2 ≤ 2 * (1 + Q.α ^ 2) * ∑ i, dv i p := fun p => by
    rw [hD, np_eq Q]
    set A := fro (fun a b => ent (F.m p.1) (j₁, a, b) (θs s p.2) - tgt F.C₀ (j₁, a, b))
    set B := fro (fun a b => ent (F.m p.1) (j₂, a, b) (θs s p.2) - tgt F.C₀ (j₂, a, b))
    have hsum : ∀ j : Fin 4, ∑ a, ∑ b, dv (j, a, b) p ≤ ∑ i, dv i p := fun j => by
      rw [Fintype.sum_prod_type (f := fun i => dv i p)]
      simp only [Fintype.sum_prod_type]
      exact Finset.single_le_sum (f := fun j => ∑ a, ∑ b, dv (j, a, b) p)
        (fun j _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (mem_univ j)
    have hA : A ^ 2 ≤ ∑ i, dv i p := by
      refine le_trans (le_of_eq ?_) (hsum j₁)
      simp only [A, fro, Est.froSq, dv]; exact Real.sq_sqrt (by positivity)
    have hB : B ^ 2 ≤ ∑ i, dv i p := by
      refine le_trans (le_of_eq ?_) (hsum j₂)
      simp only [B, fro, Est.froSq, dv]; exact Real.sq_sqrt (by positivity)
    nlinarith [sq_nonneg (A - Q.α * B), mul_le_mul_of_nonneg_left hB (sq_nonneg Q.α)]
  have hint_g : ∀ w, Integrable (fun g => D (w, g) ^ 2) (gaussPi (N + 1)) := fun w => by
    have hsum_g : Integrable (fun g => 2 * (1 + Q.α ^ 2) * ∑ i, dv i (w, g)) (gaussPi (N + 1)) :=
      (integrable_finsetSum _ fun i _ => int_ent_sq (m := F.m w) s i _).const_mul _
    exact hsum_g.mono' ((hDc.comp (continuous_const.prodMk continuous_id)).pow 2).aestronglyMeasurable
      (Filter.Eventually.of_forall fun g => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hptD (w, g))
  have hptW : ∀ w : W, (∫ g, D (w, g) ^ 2 ∂(gaussPi (N + 1))) ^ 2 ≤
      4 * (1 + Q.α ^ 2) ^ 2 * (Fintype.card (Fin 4 × K × K) : ℝ) *
        ∑ i, (∫ g, dv i (w, g) ∂(gaussPi (N + 1))) ^ 2 := fun w => by
    have h1 : ∫ g, D (w, g) ^ 2 ∂(gaussPi (N + 1)) ≤
        2 * (1 + Q.α ^ 2) * ∑ i, ∫ g, dv i (w, g) ∂(gaussPi (N + 1)) := by
      have hsum_g := integrable_finsetSum (Finset.univ : Finset (Fin 4 × K × K)) fun i _ =>
        int_ent_sq (m := F.m w) s i (tgt F.C₀ i)
      refine (integral_mono (hint_g w) (hsum_g.const_mul _) fun g => hptD (w, g)).trans (le_of_eq ?_)
      rw [integral_const_mul, integral_finsetSum _ fun i _ => int_ent_sq (m := F.m w) s i _]
    have h2 := pow_le_pow_left₀ (integral_nonneg fun _ => sq_nonneg _) h1 2
    have h3 : (∑ i : Fin 4 × K × K, ∫ g, dv i (w, g) ∂(gaussPi (N + 1))) ^ 2 ≤
        (Fintype.card (Fin 4 × K × K) : ℝ) * ∑ i, (∫ g, dv i (w, g) ∂(gaussPi (N + 1))) ^ 2 :=
      sq_sum_le_card fun i => ∫ g, dv i (w, g) ∂(gaussPi (N + 1))
    calc (∫ g, D (w, g) ^ 2 ∂(gaussPi (N + 1))) ^ 2
        ≤ (2 * (1 + Q.α ^ 2) * ∑ i, ∫ g, dv i (w, g) ∂(gaussPi (N + 1))) ^ 2 := h2
      _ = 4 * (1 + Q.α ^ 2) ^ 2 * (∑ i, ∫ g, dv i (w, g) ∂(gaussPi (N + 1))) ^ 2 := by ring
      _ ≤ 4 * (1 + Q.α ^ 2) ^ 2 * ((Fintype.card (Fin 4 × K × K) : ℝ) *
            ∑ i, (∫ g, dv i (w, g) ∂(gaussPi (N + 1))) ^ 2) :=
          mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = _ := by ring
  have hm : Measurable fun w : W => (∫ g, D (w, g) ^ 2 ∂(gaussPi (N + 1))) ^ 2 :=
    ((hDc.pow 2).stronglyMeasurable.integral_prod_right').measurable.pow_const 2
  have hsum : Integrable (fun w : W => ∑ i, (∫ g, dv i (w, g) ∂(gaussPi (N + 1))) ^ 2) (PW ι κ PL PR) :=
    integrable_finsetSum _ fun i _ => (hi i).1
  have hdom := hsum.const_mul (4 * (1 + Q.α ^ 2) ^ 2 * (Fintype.card (Fin 4 × K × K) : ℝ))
  have hDi : Integrable (fun w : W => (∫ g, D (w, g) ^ 2 ∂(gaussPi (N + 1))) ^ 2) (PW ι κ PL PR) :=
    hdom.mono' hm.aestronglyMeasurable (Filter.Eventually.of_forall fun w => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hptW w)
  refine ⟨hDi, (integral_mono hDi hdom hptW).trans ?_⟩
  rw [integral_const_mul, integral_finsetSum _ fun i _ => (hi i).1, CD4, mul_div_assoc, Finset.sum_div]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => (hi i).2) (by positivity)

theorem eχ_sq_ann_sq [Nonempty K] [Nonempty ι] [Nonempty κ] (F : IIDFam Q FL FR Λ N)
    (fp : PopFP F.C₀ Q FL FR PL PR)
    (hg8L : Integrable (fun ξ => g0sq FL ξ ^ 4) PL) (hg8R : Integrable (fun ς => g0sq FR ς ^ 4) PR)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    Integrable (fun w : W => (∫ g, eχ F.C₀ (Gm (F.m w) (θs s g)) ^ 2 ∂(gaussPi (N + 1))) ^ 2)
      (PW ι κ PL PR) ∧
    ∫ w : W, (∫ g, eχ F.C₀ (Gm (F.m w) (θs s g)) ^ 2 ∂(gaussPi (N + 1))) ^ 2 ∂(PW ι κ PL PR) ≤
      CD4 PL PR F / nR ^ 2 :=
  dev_D_sq PL PR F fp hg8L hg8R hs 3 2 (D := fun p => eχ F.C₀ (Gm (F.m p.1) (θs s p.2)))
    (fun _ => rfl) ((continuous_eχ F.C₀).comp (cont_GS F s))

theorem eΔ_sq_ann_sq [Nonempty K] [Nonempty ι] [Nonempty κ] (F : IIDFam Q FL FR Λ N)
    (fp : PopFP F.C₀ Q FL FR PL PR)
    (hg8L : Integrable (fun ξ => g0sq FL ξ ^ 4) PL) (hg8R : Integrable (fun ς => g0sq FR ς ^ 4) PR)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    Integrable (fun w : W => (∫ g, eΔ F.C₀ (ofLp ((F.m w).X (θs s g))) ^ 2 ∂(gaussPi (N + 1))) ^ 2)
      (PW ι κ PL PR) ∧
    ∫ w : W, (∫ g, eΔ F.C₀ (ofLp ((F.m w).X (θs s g))) ^ 2 ∂(gaussPi (N + 1))) ^ 2 ∂(PW ι κ PL PR) ≤
      CD4 PL PR F / nR ^ 2 :=
  dev_D_sq PL PR F fp hg8L hg8R hs 1 0 (D := fun p => eΔ F.C₀ (ofLp ((F.m p.1).X (θs s p.2))))
    (fun _ => rfl) ((continuous_eΔ F.C₀).comp ((PiLp.continuous_ofLp 2 _).comp (cont_XS F s)))

end DevFour

section Transfer

variable {ι κ K : Type*} [Fintype ι] [Fintype κ] [Fintype K]
  [DecidableEq ι] [DecidableEq κ] [DecidableEq K]
  {N : ℕ} {Λ : Type*} [Fintype Λ]
  {ΞL ΞR : Type*} [TopologicalSpace ΞL] [TopologicalSpace ΞR] [MeasurableSpace ΞL] [MeasurableSpace ΞR]
  [OpensMeasurableSpace ΞL] [OpensMeasurableSpace ΞR]
  [SecondCountableTopology ΞL] [SecondCountableTopology ΞR]
  {Q : Consts ι κ} {FL : RowSide ΞL K} {FR : RowSide ΞR K}
  (PL : Measure ΞL) (PR : Measure ΞR) [IsProbabilityMeasure PL] [IsProbabilityMeasure PR]

local notation "Sp" => EuclideanSpace ℝ ((ι ⊕ κ) × K)
local notation "nR" => (Fintype.card ι : ℝ)
local notation "W" => (ι → ΞL) × (κ → ΞR)
local notation "θs" => Frozen.Core.thS

/-- Constant for `obs_L2_transfer_ann`: `E_w[(E_g ζ_w(x_s) − E_g ζ_w(x_0))²] ≤ KL2 / n`. -/
noncomputable def KL2 (F : IIDFam Q FL FR Λ N) (aL : ΞL → ℝ) (aR : ΞR → ℝ) (cζ : ℝ) (q : ℕ) : ℝ :=
  3 * cζ ^ 2 * ((2 * cO1 Q K) ^ 2 * MV PL PR F aL aR (q + 2) +
    5 * cO2 Q K ^ 2 * Real.sqrt (MV PL PR F aL aR (2 * q + 2)) * Real.sqrt (CD4 PL PR F))

lemma MV_nonneg' (F : IIDFam Q FL FR Λ N) {aL : ΞL → ℝ} {aR : ΞR → ℝ} (h : RowMom FL FR PL PR aL aR)
    (k : ℕ) : 0 ≤ MV PL PR F aL aR k := by
  have h1 := (V_ann PL PR F h k ⟨le_rfl, zero_le_one⟩).2
  have h0 : 0 ≤ ∫ p, Vw Q aL aR p.1 ((F.m p.1).X (θs 0 p.2)) ^ (2 * k) ∂(PA ι κ PL PR N) :=
    integral_nonneg fun p => pow_nonneg (zero_le_one.trans (one_le_Vw aL aR p.1 ((F.m p.1).X (θs 0 p.2)))) _
  exact h0.trans h1

lemma KL2_nonneg (F : IIDFam Q FL FR Λ N) {aL : ΞL → ℝ} {aR : ΞR → ℝ} (h : RowMom FL FR PL PR aL aR)
    (cζ : ℝ) (q : ℕ) : 0 ≤ KL2 PL PR F aL aR cζ q := by
  have hM1 : 0 ≤ MV PL PR F aL aR (q + 2) := MV_nonneg' PL PR F h (q + 2)
  unfold KL2
  positivity

/-- For `0 ≤ s ≤ 1`, `(∫⁻ t in Ioo 0 s, f t)² ≤ ∫⁻ t in Ioo 0 s, (f t)²`. -/
lemma sq_setLIntegral_Ioo_le {f : ℝ → ℝ≥0∞} (hf : AEMeasurable f (volume.restrict (Set.Ioo (0 : ℝ) 1)))
    {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    (∫⁻ t in Set.Ioo 0 s, f t) ^ 2 ≤ ∫⁻ t in Set.Ioo 0 s, f t ^ 2 := by
  have hsub : Set.Ioo (0 : ℝ) s ⊆ Set.Ioo 0 1 := Set.Ioo_subset_Ioo_right hs1
  have hfm : AEMeasurable f (volume.restrict (Set.Ioo (0 : ℝ) s)) := hf.mono_measure (Measure.restrict_mono hsub le_rfl)
  have h1 := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict (Set.Ioo (0 : ℝ) s))
    Real.HolderConjugate.two_two hfm (aemeasurable_const (b := (1 : ℝ≥0∞)))
  simp only [Pi.mul_apply, mul_one, ENNReal.one_rpow, lintegral_const, Measure.restrict_apply_univ,
    Real.volume_Ioo, sub_zero, ENNReal.rpow_two, one_pow, one_mul] at h1
  have hle : ENNReal.ofReal s ^ ((1 : ℝ) / 2) ≤ 1 := by
    refine (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hs1) (by positivity)).trans ?_
    simp
  have h2 : (∫⁻ t in Set.Ioo 0 s, f t) ≤ (∫⁻ t in Set.Ioo 0 s, f t ^ 2) ^ ((1 : ℝ) / 2) :=
    h1.trans (mul_le_of_le_one_right' hle)
  refine (pow_le_pow_left' h2 2).trans (le_of_eq ?_)
  rw [← ENNReal.rpow_two, ← ENNReal.rpow_mul]
  norm_num

/-- Pointwise integrand bound for `obs_L2_transfer_ann`. -/
noncomputable def bL2 (F : IIDFam Q FL FR Λ N) (aL : ΞL → ℝ) (aR : ΞR → ℝ) (cζ : ℝ) (q : ℕ)
    (t : ℝ) (p : W × (Fin (N + 1) → ℝ)) : ℝ :=
  2 * cO1 Q K * cζ * Q.s⁻¹ * Vw Q aL aR p.1 ((F.m p.1).X (θs t p.2)) ^ (q + 2) +
    cO2 Q K * cζ * (Vw Q aL aR p.1 ((F.m p.1).X (θs t p.2)) ^ (q + 1) * eχ F.C₀ (Gm (F.m p.1) (θs t p.2))) +
    2 * cO2 Q K * cζ * (Vw Q aL aR p.1 ((F.m p.1).X (θs t p.2)) ^ q * eΔ F.C₀ (ofLp ((F.m p.1).X (θs t p.2))))

lemma Vw_int_g (F : IIDFam Q FL FR Λ N) {aL : ΞL → ℝ} {aR : ΞR → ℝ} (h : RowMom FL FR PL PR aL aR)
    (t : ℝ) (m : ℕ) (w : W) :
    Integrable (fun g => Vw Q aL aR w ((F.m w).X (θs t g)) ^ (2 * m)) (gaussPi (N + 1)) := by
  have hs0 := Q.s_pos
  have hZc : Integrable (fun g => (1 + ‖(F.m w).X (θs t g)‖ / Q.s) ^ (2 * m)) (gaussPi (N + 1)) := by
    have hc : Continuous fun g => (1 + ‖(F.m w).X (θs t g)‖ / Q.s) ^ (2 * m) :=
      ((continuous_const.add (((F.m w).contDiff_X.continuous.comp (continuous_thS t)).norm.div_const _))).pow _
    have hx := (F.m w).pg_X (Real.sqrt t) (Real.sqrt (1 - t))
    have h1 : @PolyGrowth (Fin (N + 1) → ℝ) Pi.seminormedAddCommGroup.toNorm
        (fun g => 1 + ‖(F.m w).X (θs t g)‖ / Q.s) := by
      simpa [div_eq_mul_inv, mul_comm _ Q.s⁻¹, Frozen.Core.thS] using (polyGrowth_const (1 : ℝ)).add (hx.const_mul Q.s⁻¹)
    exact (h1.pow (2 * m)).integrable hc.aestronglyMeasurable
  have hdom : Integrable (fun g => 2 ^ (2 * m) * ((1 + ‖(F.m w).X (θs t g)‖ / Q.s) ^ (2 * m) +
      RS aL aR w ^ m)) (gaussPi (N + 1)) := (hZc.add (integrable_const _)).const_mul _
  have hVc : Continuous fun g => Vw Q aL aR w ((F.m w).X (θs t g)) :=
    (continuous_const.add (((F.m w).contDiff_X.continuous.comp (continuous_thS t)).norm.div_const _)).add
      continuous_const
  refine hdom.mono' (hVc.pow _).aestronglyMeasurable (Filter.Eventually.of_forall fun g => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (zero_le_one.trans (one_le_Vw aL aR w _)) _)]
  refine (add_pow_even_le (by positivity) (Real.sqrt_nonneg _) (2 * m)).trans (le_of_eq ?_)
  rw [pow_mul (Real.sqrt _), Real.sq_sqrt (RS_nonneg h.posL h.posR _)]

private lemma eχ_int_g (F : IIDFam Q FL FR Λ N) (t : ℝ) (w : W) :
    Integrable (fun g => eχ F.C₀ (Gm (F.m w) (θs t g)) ^ 2) (gaussPi (N + 1)) := by
  have hc : Continuous fun g => eχ F.C₀ (Gm (F.m w) (θs t g)) ^ 2 :=
    ((continuous_eχ F.C₀).comp ((cont_GS F t).comp (continuous_const.prodMk continuous_id))).pow 2
  have hbd : ∀ g, eχ F.C₀ (Gm (F.m w) (θs t g)) ^ 2 ≤ 2 * (1 + Q.α ^ 2) * ∑ i : Fin 4 × K × K,
      (ent (F.m w) i (θs t g) - tgt F.C₀ i) ^ 2 := fun g => by
    set A := fro (fun a b => ent (F.m w) (3, a, b) (θs t g) - tgt F.C₀ (3, a, b))
    set B := fro (fun a b => ent (F.m w) (2, a, b) (θs t g) - tgt F.C₀ (2, a, b))
    have eea : eχ F.C₀ (Gm (F.m w) (θs t g)) = A + Q.α * B := by simp only [eχ, A, B, np_eq Q]; rfl
    rw [eea]
    have hsum : ∀ j : Fin 4, ∑ a, ∑ b, (ent (F.m w) (j, a, b) (θs t g) - tgt F.C₀ (j, a, b)) ^ 2 ≤
        ∑ i, (ent (F.m w) i (θs t g) - tgt F.C₀ i) ^ 2 := fun j => by
      rw [Fintype.sum_prod_type (f := fun i => (ent (F.m w) i (θs t g) - tgt F.C₀ i) ^ 2)]
      simp only [Fintype.sum_prod_type]
      exact Finset.single_le_sum (f := fun j => ∑ a, ∑ b, (ent (F.m w) (j, a, b) (θs t g) - tgt F.C₀ (j, a, b)) ^ 2)
        (fun j _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (mem_univ j)
    have hA : A ^ 2 ≤ ∑ i, (ent (F.m w) i (θs t g) - tgt F.C₀ i) ^ 2 := by
      refine le_trans (le_of_eq ?_) (hsum 3); simp only [A, fro, Est.froSq]; exact Real.sq_sqrt (by positivity)
    have hB : B ^ 2 ≤ ∑ i, (ent (F.m w) i (θs t g) - tgt F.C₀ i) ^ 2 := by
      refine le_trans (le_of_eq ?_) (hsum 2); simp only [B, fro, Est.froSq]; exact Real.sq_sqrt (by positivity)
    nlinarith [sq_nonneg (A - Q.α * B), mul_le_mul_of_nonneg_left hB (sq_nonneg Q.α)]
  exact ((integrable_finsetSum _ fun i _ => int_ent_sq (m := F.m w) t i _).const_mul _).mono'
    hc.aestronglyMeasurable (Filter.Eventually.of_forall fun g => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hbd g)

private lemma eΔ_int_g (F : IIDFam Q FL FR Λ N) (t : ℝ) (w : W) :
    Integrable (fun g => eΔ F.C₀ (ofLp ((F.m w).X (θs t g))) ^ 2) (gaussPi (N + 1)) := by
  have hc : Continuous fun g => eΔ F.C₀ (ofLp ((F.m w).X (θs t g))) ^ 2 :=
    ((continuous_eΔ F.C₀).comp ((PiLp.continuous_ofLp 2 (fun _ : (ι ⊕ κ) × K => ℝ)).comp
      ((cont_XS F t).comp (continuous_const.prodMk continuous_id)))).pow 2
  have hbd : ∀ g, eΔ F.C₀ (ofLp ((F.m w).X (θs t g))) ^ 2 ≤ 2 * (1 + Q.α ^ 2) * ∑ i : Fin 4 × K × K,
      (ent (F.m w) i (θs t g) - tgt F.C₀ i) ^ 2 := fun g => by
    set A := fro (fun a b => ent (F.m w) (1, a, b) (θs t g) - tgt F.C₀ (1, a, b))
    set B := fro (fun a b => ent (F.m w) (0, a, b) (θs t g) - tgt F.C₀ (0, a, b))
    have eeb : eΔ F.C₀ (ofLp ((F.m w).X (θs t g))) = A + Q.α * B := by simp only [eΔ, A, B, np_eq Q]; rfl
    rw [eeb]
    have hsum : ∀ j : Fin 4, ∑ a, ∑ b, (ent (F.m w) (j, a, b) (θs t g) - tgt F.C₀ (j, a, b)) ^ 2 ≤
        ∑ i, (ent (F.m w) i (θs t g) - tgt F.C₀ i) ^ 2 := fun j => by
      rw [Fintype.sum_prod_type (f := fun i => (ent (F.m w) i (θs t g) - tgt F.C₀ i) ^ 2)]
      simp only [Fintype.sum_prod_type]
      exact Finset.single_le_sum (f := fun j => ∑ a, ∑ b, (ent (F.m w) (j, a, b) (θs t g) - tgt F.C₀ (j, a, b)) ^ 2)
        (fun j _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (mem_univ j)
    have hA : A ^ 2 ≤ ∑ i, (ent (F.m w) i (θs t g) - tgt F.C₀ i) ^ 2 := by
      refine le_trans (le_of_eq ?_) (hsum 1); simp only [A, fro, Est.froSq]; exact Real.sq_sqrt (by positivity)
    have hB : B ^ 2 ≤ ∑ i, (ent (F.m w) i (θs t g) - tgt F.C₀ i) ^ 2 := by
      refine le_trans (le_of_eq ?_) (hsum 0); simp only [B, fro, Est.froSq]; exact Real.sq_sqrt (by positivity)
    nlinarith [sq_nonneg (A - Q.α * B), mul_le_mul_of_nonneg_left hB (sq_nonneg Q.α)]
  exact ((integrable_finsetSum _ fun i _ => int_ent_sq (m := F.m w) t i _).const_mul _).mono'
    hc.aestronglyMeasurable (Filter.Eventually.of_forall fun g => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hbd g)

/-- Abstract per-`w` Cauchy–Schwarz + squaring step for `bL2_slice_pt`. -/
private lemma bL2_quad_bound {Ω : Type*} [MeasurableSpace Ω] {γ : Measure Ω} [IsProbabilityMeasure γ]
    {V a b : Ω → ℝ} (hVc : AEStronglyMeasurable V γ) (hac : AEStronglyMeasurable a γ)
    (hbc : AEStronglyMeasurable b γ) (hV1 : ∀ g, 1 ≤ V g) (ha0 : ∀ g, 0 ≤ a g) (hb0 : ∀ g, 0 ≤ b g)
    {k1 k2 k3 : ℝ} (hk1 : 0 ≤ k1) (hk2 : 0 ≤ k2) (hk3 : 0 ≤ k3) (q : ℕ)
    (hV1_i : Integrable (fun g => V g ^ (2 * (q + 2))) γ)
    (hV2_i : Integrable (fun g => V g ^ (2 * (q + 1))) γ)
    (ha_i : Integrable (fun g => a g ^ 2) γ) (hb_i : Integrable (fun g => b g ^ 2) γ) :
    (∫⁻ g, ENNReal.ofReal (k1 * V g ^ (q + 2) + k2 * (V g ^ (q + 1) * a g) + k3 * (V g ^ q * b g)) ∂γ) ^ 2 ≤
      ENNReal.ofReal (3 * (k1 ^ 2 * (∫ g, V g ^ (2 * (q + 2)) ∂γ) +
        k2 ^ 2 * ((∫ g, V g ^ (2 * (q + 1)) ∂γ) * (∫ g, a g ^ 2 ∂γ)) +
        k3 ^ 2 * ((∫ g, V g ^ (2 * (q + 1)) ∂γ) * (∫ g, b g ^ 2 ∂γ)))) := by
  have hV0 : ∀ g, 0 ≤ V g := fun g => zero_le_one.trans (hV1 g)
  set f1 := ∫ g, V g ^ (2 * (q + 2)) ∂γ
  set f2 := ∫ g, V g ^ (2 * (q + 1)) ∂γ
  set f3 := ∫ g, a g ^ 2 ∂γ
  set f4 := ∫ g, b g ^ 2 ∂γ
  have hf1 : 0 ≤ f1 := integral_nonneg fun g => pow_nonneg (hV0 g) _
  have hf2 : 0 ≤ f2 := integral_nonneg fun g => pow_nonneg (hV0 g) _
  have hf3 : 0 ≤ f3 := integral_nonneg fun g => sq_nonneg _
  have hf4 : 0 ≤ f4 := integral_nonneg fun g => sq_nonneg _
  have hI1 : Integrable (fun g => (V g ^ (q + 2)) ^ 2) γ :=
    hV1_i.congr (Filter.Eventually.of_forall fun g => by simp only [← pow_mul, mul_comm (q + 2) 2])
  have hI2 : Integrable (fun g => (V g ^ (q + 1)) ^ 2) γ :=
    hV2_i.congr (Filter.Eventually.of_forall fun g => by simp only [← pow_mul, mul_comm (q + 1) 2])
  have hIq : Integrable (fun g => (V g ^ q) ^ 2) γ :=
    hV2_i.mono' ((hVc.pow q).pow 2) (Filter.Eventually.of_forall fun g => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← pow_mul]
      exact pow_le_pow_right₀ (hV1 g) (by omega))
  have hIq_le : ∫ g, (V g ^ q) ^ 2 ∂γ ≤ f2 :=
    integral_mono hIq hV2_i fun g => by rw [← pow_mul]; exact pow_le_pow_right₀ (hV1 g) (by omega)
  have hcs1 := cs_int (A := Real.sqrt f1) (B := 1) (f := fun g => V g ^ (q + 2)) (g := fun _ => (1 : ℝ))
    (hVc.pow _) aestronglyMeasurable_const
    (fun g => pow_nonneg (hV0 g) _) (fun _ => zero_le_one) hI1 (integrable_const _) (Real.sqrt_nonneg _) zero_le_one
    (by rw [Real.sq_sqrt hf1]; exact le_of_eq (integral_congr_ae (Filter.Eventually.of_forall fun g => by
      simp only [← pow_mul, mul_comm (q + 2) 2]))) (by simp)
  have hcs2 := cs_int (A := Real.sqrt f2) (B := Real.sqrt f3) (f := fun g => V g ^ (q + 1)) (g := a)
    (hVc.pow _) hac (fun g => pow_nonneg (hV0 g) _) ha0 hI2 ha_i (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    (by rw [Real.sq_sqrt hf2]; exact le_of_eq (integral_congr_ae (Filter.Eventually.of_forall fun g => by
      simp only [← pow_mul, mul_comm (q + 1) 2]))) (by rw [Real.sq_sqrt hf3])
  have hcs3 := cs_int (A := Real.sqrt f2) (B := Real.sqrt f4) (f := fun g => V g ^ q) (g := b)
    (hVc.pow _) hbc (fun g => pow_nonneg (hV0 g) _) hb0 hIq hb_i (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    (by rw [Real.sq_sqrt hf2]; exact hIq_le) (by rw [Real.sq_sqrt hf4])
  have i1 : Integrable (fun g => V g ^ (q + 2)) γ := by simpa only [mul_one] using hcs1.1
  have j1 : Integrable (fun g => k1 * V g ^ (q + 2)) γ := i1.const_mul _
  have j2 : Integrable (fun g => k2 * (V g ^ (q + 1) * a g)) γ := hcs2.1.const_mul _
  have j3 : Integrable (fun g => k3 * (V g ^ q * b g)) γ := hcs3.1.const_mul _
  have j12 : Integrable (fun g => k1 * V g ^ (q + 2) + k2 * (V g ^ (q + 1) * a g)) γ := j1.add j2
  have j123 : Integrable (fun g => k1 * V g ^ (q + 2) + k2 * (V g ^ (q + 1) * a g) + k3 * (V g ^ q * b g)) γ :=
    j12.add j3
  have hnn : ∀ g, 0 ≤ k1 * V g ^ (q + 2) + k2 * (V g ^ (q + 1) * a g) + k3 * (V g ^ q * b g) := fun g => by
    have := hV0 g; have := ha0 g; have := hb0 g; positivity
  rw [← ofReal_integral_eq_lintegral_ofReal j123 (Filter.Eventually.of_forall hnn),
    ← ENNReal.ofReal_pow (integral_nonneg hnn)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hbi : ∫ g, (k1 * V g ^ (q + 2) + k2 * (V g ^ (q + 1) * a g) + k3 * (V g ^ q * b g)) ∂γ ≤
      k1 * Real.sqrt f1 + k2 * (Real.sqrt f2 * Real.sqrt f3) + k3 * (Real.sqrt f2 * Real.sqrt f4) := by
    rw [integral_add j12 j3, integral_add j1 j2, integral_const_mul, integral_const_mul, integral_const_mul]
    have hcs1' : ∫ g, V g ^ (q + 2) ∂γ ≤ Real.sqrt f1 := by simpa only [mul_one] using hcs1.2
    exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left hcs1' hk1)
      (mul_le_mul_of_nonneg_left hcs2.2 hk2)) (mul_le_mul_of_nonneg_left hcs3.2 hk3)
  have hsq := (pow_le_pow_left₀ (integral_nonneg hnn) hbi 2).trans (sq_add3_le _ _ _)
  refine hsq.trans (le_of_eq ?_)
  rw [mul_pow, mul_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt hf1, Real.sq_sqrt hf2,
    Real.sq_sqrt hf3, Real.sq_sqrt hf4]
  ring

private lemma bL2_slice_pt (F : IIDFam Q FL FR Λ N) {aL : ΞL → ℝ} {aR : ΞR → ℝ} (h : RowMom FL FR PL PR aL aR)
    {cζ : ℝ} (hcζ : 0 ≤ cζ) (q : ℕ) (t : ℝ) (w : W) :
    (∫⁻ g, ENNReal.ofReal (bL2 F aL aR cζ q t (w, g)) ∂(gaussPi (N + 1))) ^ 2 ≤
      ENNReal.ofReal (3 * cζ ^ 2 * ((2 * cO1 Q K) ^ 2 / nR *
          (∫ g, Vw Q aL aR w ((F.m w).X (θs t g)) ^ (2 * (q + 2)) ∂(gaussPi (N + 1))) +
        cO2 Q K ^ 2 * ((∫ g, Vw Q aL aR w ((F.m w).X (θs t g)) ^ (2 * (q + 1)) ∂(gaussPi (N + 1))) *
          (∫ g, eχ F.C₀ (Gm (F.m w) (θs t g)) ^ 2 ∂(gaussPi (N + 1)))) +
        (2 * cO2 Q K) ^ 2 * ((∫ g, Vw Q aL aR w ((F.m w).X (θs t g)) ^ (2 * (q + 1)) ∂(gaussPi (N + 1))) *
          (∫ g, eΔ F.C₀ (ofLp ((F.m w).X (θs t g))) ^ 2 ∂(gaussPi (N + 1)))))) := by
  have hwg : Continuous fun g : Fin (N + 1) → ℝ => (w, g) := continuous_const.prodMk continuous_id
  have hVc := (cont_VS F h.cL h.cR t).comp hwg
  have hac := ((continuous_eχ F.C₀).comp (cont_GS F t)).comp hwg
  have hbc := ((continuous_eΔ F.C₀).comp
    ((PiLp.continuous_ofLp 2 (fun _ : (ι ⊕ κ) × K => ℝ)).comp (cont_XS F t))).comp hwg
  have hc1 := cO1_nonneg (K := K) Q
  have hc2 := cO2_nonneg (K := K) Q
  have hs0 := Q.s_pos
  have hqb := bL2_quad_bound
    (V := fun g => Vw Q aL aR w ((F.m w).X (θs t g)))
    (a := fun g => eχ F.C₀ (Gm (F.m w) (θs t g)))
    (b := fun g => eΔ F.C₀ (ofLp ((F.m w).X (θs t g))))
    hVc.aestronglyMeasurable hac.aestronglyMeasurable hbc.aestronglyMeasurable
    (fun g => one_le_Vw aL aR w _)
    (fun g => add_nonneg (Est.fro_nonneg _) (mul_nonneg (by positivity) (Est.fro_nonneg _)))
    (fun g => add_nonneg (Est.fro_nonneg _) (mul_nonneg (by positivity) (Est.fro_nonneg _)))
    (k1 := 2 * cO1 Q K * cζ * Q.s⁻¹) (k2 := cO2 Q K * cζ) (k3 := 2 * cO2 Q K * cζ)
    (by positivity) (by positivity) (by positivity) q
    (Vw_int_g PL PR F h t (q + 2) w) (Vw_int_g PL PR F h t (q + 1) w) (eχ_int_g F t w) (eΔ_int_g F t w)
  refine hqb.trans (le_of_eq (congrArg ENNReal.ofReal ?_))
  rw [mul_pow, mul_pow, mul_pow, mul_pow, mul_pow, inv_pow, Q.s_sq]
  ring

private lemma obs_L2_slice [Nonempty K] [Nonempty ι] [Nonempty κ]
    (F : IIDFam Q FL FR Λ N) (fp : PopFP F.C₀ Q FL FR PL PR)
    {aL : ΞL → ℝ} {aR : ΞR → ℝ} (h : RowMom FL FR PL PR aL aR)
    {cζ : ℝ} (hcζ : 0 ≤ cζ) (q : ℕ) {t : ℝ} (htI : t ∈ Set.Icc (0 : ℝ) 1) :
    ∫⁻ w : W, (∫⁻ g, ENNReal.ofReal (bL2 F aL aR cζ q t (w, g)) ∂(gaussPi (N + 1))) ^ 2 ∂(PW ι κ PL PR) ≤
      ENNReal.ofReal (KL2 PL PR F aL aR cζ q / nR) := by
  set γ := gaussPi (N + 1)
  set μW := PW ι κ PL PR
  have hn := nR_pos Q
  have hV1_ann := V_ann PL PR F h (q + 2) htI
  have hV2_ann := V_ann PL PR F h (2 * q + 2) htI
  have hea4 := eχ_sq_ann_sq PL PR F fp (h.gL 4) (h.gR 4) htI
  have heb4 := eΔ_sq_ann_sq PL PR F fp (h.gL 4) (h.gR 4) htI
  set f1 : W → ℝ := fun w => ∫ g, Vw Q aL aR w ((F.m w).X (θs t g)) ^ (2 * (q + 2)) ∂γ
  set f2 : W → ℝ := fun w => ∫ g, Vw Q aL aR w ((F.m w).X (θs t g)) ^ (2 * (q + 1)) ∂γ
  set f3 : W → ℝ := fun w => ∫ g, eχ F.C₀ (Gm (F.m w) (θs t g)) ^ 2 ∂γ
  set f4 : W → ℝ := fun w => ∫ g, eΔ F.C₀ (ofLp ((F.m w).X (θs t g))) ^ 2 ∂γ
  have hVc : Continuous fun p : W × (Fin (N + 1) → ℝ) => Vw Q aL aR p.1 ((F.m p.1).X (θs t p.2)) :=
    cont_VS F h.cL h.cR t
  have hf1_int : Integrable f1 μW ∧ ∫ w, f1 w ∂μW ≤ MV PL PR F aL aR (q + 2) := by
    refine ⟨hV1_ann.1.integral_prod_left, ?_⟩
    rw [← integral_prod _ hV1_ann.1]; exact hV1_ann.2
  have hm2 : Measurable f2 := (hVc.pow _).stronglyMeasurable.integral_prod_right'.measurable
  have hm3 : Measurable f3 :=
    (((continuous_eχ F.C₀).comp (cont_GS F t)).pow 2).stronglyMeasurable.integral_prod_right'.measurable
  have hm4 : Measurable f4 :=
    (((continuous_eΔ F.C₀).comp ((PiLp.continuous_ofLp 2 _).comp (cont_XS F t))).pow 2).stronglyMeasurable.integral_prod_right'.measurable
  have hf2_sq : Integrable (fun w => f2 w ^ 2) μW ∧ ∫ w, f2 w ^ 2 ∂μW ≤ MV PL PR F aL aR (2 * q + 2) := by
    have hpt2 : ∀ w, f2 w ^ 2 ≤ ∫ g, Vw Q aL aR w ((F.m w).X (θs t g)) ^ (2 * (2 * q + 2)) ∂γ := fun w => by
      have hL2 : MemLp (fun g => Vw Q aL aR w ((F.m w).X (θs t g)) ^ (2 * (q + 1))) 2 γ := by
        refine (memLp_two_iff_integrable_sq ((hVc.comp (continuous_const.prodMk continuous_id)).pow _).aestronglyMeasurable).2 ?_
        simpa [← pow_mul, show 2 * (q + 1) * 2 = 2 * (2 * q + 2) by ring] using Vw_int_g PL PR F h t (2 * q + 2) w
      refine (ES.sq_integral_le hL2).trans (le_of_eq (integral_congr_ae (Filter.Eventually.of_forall fun g => ?_)))
      simp only [← pow_mul]; congr 1; ring
    have hdom2 := hV2_ann.1.integral_prod_left
    have hi2 : Integrable (fun w => f2 w ^ 2) μW :=
      hdom2.mono' (hm2.pow_const 2).aestronglyMeasurable (Filter.Eventually.of_forall fun w => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hpt2 w)
    refine ⟨hi2, (integral_mono hi2 hdom2 hpt2).trans ?_⟩
    rw [← integral_prod _ hV2_ann.1]; exact hV2_ann.2
  have hM2 : 0 ≤ MV PL PR F aL aR (2 * q + 2) := MV_nonneg' PL PR F h (2 * q + 2)
  have hCD : 0 ≤ CD4 PL PR F := CD4_nonneg PL PR F
  have h23 := cs_int (A := Real.sqrt (MV PL PR F aL aR (2 * q + 2))) (B := Real.sqrt (CD4 PL PR F) / nR)
    hm2.aestronglyMeasurable hm3.aestronglyMeasurable
    (fun w => integral_nonneg fun g => pow_nonneg (zero_le_one.trans (one_le_Vw aL aR w ((F.m w).X (θs t g)))) _)
    (fun _ => integral_nonneg fun _ => sq_nonneg _)
    hf2_sq.1 hea4.1 (Real.sqrt_nonneg _) (by positivity)
    (by rw [Real.sq_sqrt hM2]; exact hf2_sq.2) (by rw [div_pow, Real.sq_sqrt hCD]; exact hea4.2)
  have h24 := cs_int (A := Real.sqrt (MV PL PR F aL aR (2 * q + 2))) (B := Real.sqrt (CD4 PL PR F) / nR)
    hm2.aestronglyMeasurable hm4.aestronglyMeasurable
    (fun w => integral_nonneg fun g => pow_nonneg (zero_le_one.trans (one_le_Vw aL aR w ((F.m w).X (θs t g)))) _)
    (fun _ => integral_nonneg fun _ => sq_nonneg _)
    hf2_sq.1 heb4.1 (Real.sqrt_nonneg _) (by positivity)
    (by rw [Real.sq_sqrt hM2]; exact hf2_sq.2) (by rw [div_pow, Real.sq_sqrt hCD]; exact heb4.2)
  set RHS : W → ℝ := fun w => 3 * cζ ^ 2 * ((2 * cO1 Q K) ^ 2 / nR * f1 w +
    cO2 Q K ^ 2 * (f2 w * f3 w) + (2 * cO2 Q K) ^ 2 * (f2 w * f4 w))
  have h1_i : Integrable (fun w => (2 * cO1 Q K) ^ 2 / nR * f1 w) μW := hf1_int.1.const_mul _
  have h2_i : Integrable (fun w => cO2 Q K ^ 2 * (f2 w * f3 w)) μW := h23.1.const_mul _
  have h3_i : Integrable (fun w => (2 * cO2 Q K) ^ 2 * (f2 w * f4 w)) μW := h24.1.const_mul _
  have h12_i : Integrable (fun w => (2 * cO1 Q K) ^ 2 / nR * f1 w + cO2 Q K ^ 2 * (f2 w * f3 w)) μW :=
    h1_i.add h2_i
  have hRHS_int : Integrable RHS μW := (h12_i.add h3_i).const_mul _
  have hRHS_nn : ∀ w, 0 ≤ RHS w := fun w => by
    have : 0 ≤ f1 w := integral_nonneg fun g => pow_nonneg (zero_le_one.trans (one_le_Vw aL aR w ((F.m w).X (θs t g)))) _
    have : 0 ≤ f2 w := integral_nonneg fun g => pow_nonneg (zero_le_one.trans (one_le_Vw aL aR w ((F.m w).X (θs t g)))) _
    have : 0 ≤ f3 w := integral_nonneg fun _ => sq_nonneg _
    have : 0 ≤ f4 w := integral_nonneg fun _ => sq_nonneg _
    unfold RHS; positivity
  refine (lintegral_mono fun w => bL2_slice_pt PL PR F h hcζ q t w).trans ?_
  rw [← ofReal_integral_eq_lintegral_ofReal hRHS_int (Filter.Eventually.of_forall hRHS_nn)]
  refine ENNReal.ofReal_le_ofReal ?_
  simp only [RHS]
  rw [integral_const_mul, integral_add h12_i h3_i, integral_add h1_i h2_i,
    integral_const_mul, integral_const_mul, integral_const_mul]
  have i1 := mul_le_mul_of_nonneg_left hf1_int.2 (by positivity : (0 : ℝ) ≤ (2 * cO1 Q K) ^ 2 / nR)
  have i2 := mul_le_mul_of_nonneg_left h23.2 (sq_nonneg (cO2 Q K))
  have i3 := mul_le_mul_of_nonneg_left h24.2 (sq_nonneg (2 * cO2 Q K))
  have hsum : (2 * cO1 Q K) ^ 2 / nR * ∫ w, f1 w ∂μW + cO2 Q K ^ 2 * ∫ w, f2 w * f3 w ∂μW +
      (2 * cO2 Q K) ^ 2 * ∫ w, f2 w * f4 w ∂μW ≤
      ((2 * cO1 Q K) ^ 2 * MV PL PR F aL aR (q + 2) +
        5 * cO2 Q K ^ 2 * Real.sqrt (MV PL PR F aL aR (2 * q + 2)) * Real.sqrt (CD4 PL PR F)) / nR := by
    have : (2 * cO1 Q K) ^ 2 / nR * MV PL PR F aL aR (q + 2) +
        cO2 Q K ^ 2 * (Real.sqrt (MV PL PR F aL aR (2 * q + 2)) * (Real.sqrt (CD4 PL PR F) / nR)) +
        (2 * cO2 Q K) ^ 2 * (Real.sqrt (MV PL PR F aL aR (2 * q + 2)) * (Real.sqrt (CD4 PL PR F) / nR)) =
        ((2 * cO1 Q K) ^ 2 * MV PL PR F aL aR (q + 2) +
          5 * cO2 Q K ^ 2 * Real.sqrt (MV PL PR F aL aR (2 * q + 2)) * Real.sqrt (CD4 PL PR F)) / nR := by
      ring
    linarith
  have hmul := mul_le_mul_of_nonneg_left hsum (by positivity : (0 : ℝ) ≤ 3 * cζ ^ 2)
  refine hmul.trans (le_of_eq ?_)
  unfold KL2; ring

private lemma bL2_rhs_le [Nonempty ι] (F : IIDFam Q FL FR Λ N) {aL : ΞL → ℝ} {aR : ΞR → ℝ}
    {o : W → Frozen.Obs Sp} {cζ : ℝ} (hcζ : 0 ≤ cζ) {q : ℕ} (hN : ObsNormA o Q aL aR cζ q)
    (t : ℝ) (w : W) (g : Fin (N + 1) → ℝ) :
    |(F.m w).RHS (o w) (θs t g)| ≤ bL2 F aL aR cζ q t (w, g) := by
  have hn := nR_pos Q
  have hs0 := Q.s_pos
  have hs1 : 1 ≤ Q.s := by
    have : (1 : ℝ) ≤ nR := by exact_mod_cast Fintype.card_pos (α := ι)
    simpa [Consts.s] using Real.one_le_sqrt.2 this
  have hloc := abs_rhs_loc (F.H w) (o w) (θs t g)
  rw [eχ_eq F w, eΔ_eq F w] at hloc
  set x := (F.m w).X (θs t g)
  set V := Vw Q aL aR w x
  have hV0 : 0 ≤ V := zero_le_one.trans (one_le_Vw aL aR w x)
  have hZV : 1 + ‖x‖ / Q.s ≤ V := by simp only [V, Vw]; linarith [Real.sqrt_nonneg (RS aL aR w)]
  have hea0 : 0 ≤ eχ F.C₀ (Gm (F.m w) (θs t g)) :=
    add_nonneg (Est.fro_nonneg _) (mul_nonneg (by positivity) (Est.fro_nonneg _))
  have heb0 : 0 ≤ eΔ F.C₀ (ofLp x) :=
    add_nonneg (Est.fro_nonneg _) (mul_nonneg (by positivity) (Est.fro_nonneg _))
  have hgg := hN.hg w x
  have hhh := hN.hH w x
  have h1 : ‖(o w).gΦ x‖ + ‖fderiv ℝ (o w).gΦ x‖ ≤ 2 * cζ * Q.s⁻¹ * V ^ q := by
    have hns : nR⁻¹ ≤ Q.s⁻¹ := by rw [inv_le_inv₀ hn hs0, ← Q.s_sq]; nlinarith [hs1]
    have hhh' := hhh.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hns hcζ) (pow_nonneg hV0 _))
    linarith
  have ht1 : (‖(o w).gΦ x‖ + ‖fderiv ℝ (o w).gΦ x‖) * (1 + ‖x‖ / Q.s) ^ 2 ≤ 2 * cζ * Q.s⁻¹ * V ^ (q + 2) := by
    calc _ ≤ (2 * cζ * Q.s⁻¹ * V ^ q) * V ^ 2 :=
          mul_le_mul h1 (pow_le_pow_left₀ (by positivity) hZV 2) (by positivity) (by positivity)
      _ = 2 * cζ * Q.s⁻¹ * V ^ (q + 2) := by rw [pow_add]; ring
  have ht2 : Q.s * (‖(o w).gΦ x‖ * (1 + ‖x‖ / Q.s) * eχ F.C₀ (Gm (F.m w) (θs t g))) ≤
      cζ * (V ^ (q + 1) * eχ F.C₀ (Gm (F.m w) (θs t g))) := by
    have hss : Q.s * (cζ * Q.s⁻¹ * V ^ q) = cζ * V ^ q := by field_simp [hs0.ne']
    have h0 := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (mul_le_mul hgg hZV (by positivity) (by positivity)) hea0) hs0.le
    refine h0.trans (le_of_eq ?_)
    calc Q.s * (cζ * Q.s⁻¹ * V ^ q * V * eχ F.C₀ (Gm (F.m w) (θs t g)))
        = (Q.s * (cζ * Q.s⁻¹ * V ^ q)) * V * eχ F.C₀ (Gm (F.m w) (θs t g)) := by ring
      _ = cζ * (V ^ (q + 1) * eχ F.C₀ (Gm (F.m w) (θs t g))) := by rw [hss, pow_succ]; ring
  have ht3 : Q.s ^ 2 * (‖fderiv ℝ (o w).gΦ x‖ * eΔ F.C₀ (ofLp x)) ≤ cζ * (V ^ q * eΔ F.C₀ (ofLp x)) := by
    have hss : Q.s ^ 2 * (cζ * nR⁻¹ * V ^ q) = cζ * V ^ q := by rw [Q.s_sq]; field_simp [hn.ne']
    have h0 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hhh heb0) (sq_nonneg Q.s)
    refine h0.trans (le_of_eq ?_)
    calc Q.s ^ 2 * (cζ * nR⁻¹ * V ^ q * eΔ F.C₀ (ofLp x))
        = (Q.s ^ 2 * (cζ * nR⁻¹ * V ^ q)) * eΔ F.C₀ (ofLp x) := by ring
      _ = cζ * (V ^ q * eΔ F.C₀ (ofLp x)) := by rw [hss]; ring
  have ht4 : Q.s * (‖(o w).gΦ x‖ * eΔ F.C₀ (ofLp x)) ≤ cζ * (V ^ q * eΔ F.C₀ (ofLp x)) := by
    have hss : Q.s * (cζ * Q.s⁻¹ * V ^ q) = cζ * V ^ q := by field_simp [hs0.ne']
    have h0 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hgg heb0) hs0.le
    refine h0.trans (le_of_eq ?_)
    calc Q.s * (cζ * Q.s⁻¹ * V ^ q * eΔ F.C₀ (ofLp x))
        = (Q.s * (cζ * Q.s⁻¹ * V ^ q)) * eΔ F.C₀ (ofLp x) := by ring
      _ = cζ * (V ^ q * eΔ F.C₀ (ofLp x)) := by rw [hss]; ring
  have hc1 := cO1_nonneg (K := K) Q
  have hc2 := cO2_nonneg (K := K) Q
  refine hloc.trans ?_
  unfold bL2
  nlinarith

private lemma continuous_bL2 (F : IIDFam Q FL FR Λ N) {aL : ΞL → ℝ} {aR : ΞR → ℝ}
    (haL : Continuous aL) (haR : Continuous aR) (cζ : ℝ) (q : ℕ) :
    Continuous fun r : ℝ × (W × (Fin (N + 1) → ℝ)) => bL2 F aL aR cζ q r.1 r.2 := by
  have hthc : Continuous fun r : ℝ × (W × (Fin (N + 1) → ℝ)) => θs r.1 r.2.2 := by
    unfold Frozen.Core.thS
    exact (Real.continuous_sqrt.comp continuous_fst).prodMk
      ((Real.continuous_sqrt.comp (continuous_const.sub continuous_fst)).prodMk (continuous_snd.comp continuous_snd))
  have hpar : Continuous fun r : ℝ × (W × (Fin (N + 1) → ℝ)) => (r.2.1, (θs r.1 r.2.2 : Frozen.Par N)) :=
    (continuous_fst.comp continuous_snd).prodMk hthc
  have hXc := F.continuous_X.comp hpar
  have hGc := continuous_mat.comp (F.continuous_HiX.comp hpar)
  have hVc : Continuous fun r : ℝ × (W × (Fin (N + 1) → ℝ)) => Vw Q aL aR r.2.1 ((F.m r.2.1).X (θs r.1 r.2.2)) := by
    unfold Vw
    exact (continuous_const.add (hXc.norm.div_const _)).add
      (((cont_RS haL haR).comp (continuous_fst.comp continuous_snd)).sqrt)
  have heac := (continuous_eχ F.C₀).comp hGc
  have hebc := (continuous_eΔ F.C₀).comp ((PiLp.continuous_ofLp 2 (fun _ : (ι ⊕ κ) × K => ℝ)).comp hXc)
  exact ((continuous_const.mul (hVc.pow _)).add (continuous_const.mul ((hVc.pow _).mul heac))).add
    (continuous_const.mul ((hVc.pow _).mul hebc))

/-- Abstract `L²` Tonelli step (analogue of `tonelli_step`): if `‖d w‖ₑ ≤ ∫⁻ t in Ioo 0 s, ∫⁻ g, b t (w, g) ∂ν`
and `∫⁻ w, (∫⁻ g, b t (w, g) ∂ν)² ∂P ≤ C` for every `t ∈ (0, 1)`, then `∫⁻ w, ‖d w‖ₑ² ∂P ≤ C`. -/
private lemma tonelli_sq_step {Ω G : Type*} [MeasurableSpace Ω] [MeasurableSpace G]
    (P : Measure Ω) (ν : Measure G) [SFinite P] [SFinite ν]
    {d : Ω → ℝ} {b : ℝ → Ω × G → ℝ≥0∞} (hb : Measurable fun q : ℝ × (Ω × G) => b q.1 q.2)
    {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) {C : ℝ≥0∞}
    (hd : ∀ w, ‖d w‖ₑ ≤ ∫⁻ t in Set.Ioo 0 s, ∫⁻ g, b t (w, g) ∂ν)
    (hB : ∀ t ∈ Set.Ioo (0 : ℝ) 1, ∫⁻ w, (∫⁻ g, b t (w, g) ∂ν) ^ 2 ∂P ≤ C) :
    ∫⁻ w, ‖d w‖ₑ ^ 2 ∂P ≤ C := by
  have h1 : Measurable fun r : (Ω × ℝ) × G => (r.1.2, (r.1.1, r.2)) :=
    (measurable_snd.comp measurable_fst).prodMk ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
  have hswap : Measurable fun q : Ω × ℝ => ∫⁻ g, b q.2 (q.1, g) ∂ν := (hb.comp h1).lintegral_prod_right'
  calc ∫⁻ w, ‖d w‖ₑ ^ 2 ∂P
      ≤ ∫⁻ w, (∫⁻ t in Set.Ioo 0 s, ∫⁻ g, b t (w, g) ∂ν) ^ 2 ∂P :=
        lintegral_mono fun w => pow_le_pow_left' (hd w) 2
    _ ≤ ∫⁻ w, (∫⁻ t in Set.Ioo 0 s, (∫⁻ g, b t (w, g) ∂ν) ^ 2) ∂P :=
        lintegral_mono fun w => sq_setLIntegral_Ioo_le
          (hswap.comp (measurable_const.prodMk measurable_id)).aemeasurable hs0 hs1
    _ = ∫⁻ t in Set.Ioo 0 s, ∫⁻ w, (∫⁻ g, b t (w, g) ∂ν) ^ 2 ∂P :=
        lintegral_lintegral_swap (hswap.pow_const 2).aemeasurable
    _ ≤ ∫⁻ _ in Set.Ioo 0 s, C :=
        setLIntegral_mono measurable_const fun t ht => hB t ⟨ht.1, ht.2.trans_le hs1⟩
    _ = C * ENNReal.ofReal s := by rw [setLIntegral_const, Real.volume_Ioo, sub_zero]
    _ ≤ C := mul_le_of_le_one_right' (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hs1)

/-- **Annealed `L²` transfer of conditional expectations**: for any observable satisfying `ObsNormA` and any
row-input laws satisfying `RowMom`,
`E_w[(E_g ζ_w(x_s) − E_g ζ_w(x_0))²] ≤ KL2 / n`, for every `s ∈ [0, 1]`. -/
theorem obs_L2_transfer_ann [Nonempty K] [Nonempty ι] [Nonempty κ]
    (F : IIDFam Q FL FR Λ N) (fp : PopFP F.C₀ Q FL FR PL PR)
    {aL : ΞL → ℝ} {aR : ΞR → ℝ} (h : RowMom FL FR PL PR aL aR)
    {o : W → Frozen.Obs Sp} (ho : MeasObs o) {cζ : ℝ} (hcζ : 0 ≤ cζ) {q : ℕ}
    (hN : ObsNormA o Q aL aR cζ q) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    ∫⁻ w : W, ‖(∫ g, (o w).Φ ((F.m w).X (θs s g)) ∂(gaussPi (N + 1))) -
        ∫ g, (o w).Φ ((F.m w).X (θs 0 g)) ∂(gaussPi (N + 1))‖ₑ ^ 2 ∂(PW ι κ PL PR) ≤
      ENNReal.ofReal (KL2 PL PR F aL aR cζ q / nR) := by
  have hmb : Measurable fun r : ℝ × (W × (Fin (N + 1) → ℝ)) => ENNReal.ofReal (bL2 F aL aR cζ q r.1 r.2) :=
    (continuous_bL2 F h.cL h.cR cζ q).measurable.ennreal_ofReal
  refine tonelli_sq_step (PW ι κ PL PR) (gaussPi (N + 1))
    (d := fun w => (∫ g, (o w).Φ ((F.m w).X (θs s g)) ∂(gaussPi (N + 1))) -
      ∫ g, (o w).Φ ((F.m w).X (θs 0 g)) ∂(gaussPi (N + 1)))
    (b := fun t p => ENNReal.ofReal (bL2 F aL aR cζ q t p))
    hmb hs.1 hs.2 (fun w => ?_)
    (fun t ht => obs_L2_slice PL PR F fp h hcζ q ⟨ht.1.le, ht.2.le⟩)
  have hcont : ContinuousOn (fun t => ∫ g, (o w).Φ ((F.m w).X (θs t g)) ∂(gaussPi (N + 1))) (Set.Icc 0 s) :=
    (contOn_Φ (F.m w) (o w)).mono (Set.Icc_subset_Icc_right hs.2)
  have hftc := ftc_lint hs.1 hcont fun t ht => (F.m w).prop_O1 (o w) ht.1 (ht.2.trans_le hs.2)
  refine hftc.trans (lintegral_mono fun t => ?_)
  refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun g => ?_)
  rw [Real.eNorm_eq_ofReal_abs]
  exact ENNReal.ofReal_le_ofReal (bL2_rhs_le F hcζ hN t w g)

end Transfer

section Congr

variable {ι κ ι' κ' K : Type*} [Fintype ι] [Fintype κ] [Fintype ι'] [Fintype κ'] [Fintype K]
  [DecidableEq ι] [DecidableEq κ] [DecidableEq ι'] [DecidableEq κ'] [DecidableEq K]
  {N N' : ℕ} {Λ Λ' : Type*} [Fintype Λ] [Fintype Λ']
  {ΞL ΞR : Type*} [TopologicalSpace ΞL] [TopologicalSpace ΞR] [MeasurableSpace ΞL] [MeasurableSpace ΞR]
  [OpensMeasurableSpace ΞL] [OpensMeasurableSpace ΞR]
  [SecondCountableTopology ΞL] [SecondCountableTopology ΞR]
  {FL : RowSide ΞL K} {FR : RowSide ΞR K} {Q : Consts ι κ} {Q' : Consts ι' κ'}

lemma VB4_congr {F : IIDFam Q FL FR Λ N} {F' : IIDFam Q' FL FR Λ' N'} (h : SameData F F')
    (PL : Measure ΞL) (PR : Measure ΞR) : VB4 PL PR F = VB4 PL PR F' := by
  simp only [VB4, h.hL, h.hR, h.hQ.hα]

lemma CE4_congr {F : IIDFam Q FL FR Λ N} {F' : IIDFam Q' FL FR Λ' N'} (h : SameData F F')
    (PL : Measure ΞL) (PR : Measure ΞR) (i : Fin 4 × K × K) : CE4 PL PR F i = CE4 PL PR F' i := by
  have hc : cT PL PR Q FL FR = cT PL PR Q' FL FR := by simp only [cT, mS, h.hQ.hα]
  have ht : tgt F.C₀ i = tgt F'.C₀ i := by simp only [tgt, h.hL, h.hR, h.hχL, h.hχR]
  simp only [CE4, hc, Vc_congr F.C₀ F'.C₀ h.hQ h.hL h.hR h.hm, Kbc_congr F.C₀ F'.C₀ h.hQ h.hL h.hR h.hm,
    VB4_congr h, cD, ht, h.hm, h.hQ.hα, cZ_congr h]

lemma CD4_congr {F : IIDFam Q FL FR Λ N} {F' : IIDFam Q' FL FR Λ' N'} (h : SameData F F')
    (PL : Measure ΞL) (PR : Measure ΞR) : CD4 PL PR F = CD4 PL PR F' := by
  simp only [CD4, CE4_congr h, h.hQ.hα]

theorem KL2_congr {F : IIDFam Q FL FR Λ N} {F' : IIDFam Q' FL FR Λ' N'} (h : SameData F F')
    (PL : Measure ΞL) (PR : Measure ΞR) [IsProbabilityMeasure PL] [IsProbabilityMeasure PR]
    (aL : ΞL → ℝ) (aR : ΞR → ℝ) (cζ : ℝ) (q : ℕ) :
    KL2 PL PR F aL aR cζ q = KL2 PL PR F' aL aR cζ q := by
  simp only [KL2, cO1, cO2, Est.Consts.β, MV_congr h, CD4_congr h, h.hQ.hα, h.hQ.hμ, h.hQ.hc₃]

end Congr

end FrozenCGMT.Annealed
