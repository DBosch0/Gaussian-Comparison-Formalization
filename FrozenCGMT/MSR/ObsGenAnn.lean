/-
**`thm:nonconvex` and `thm:sgd`, `thm:obs` with general `M₁, M₂` in expectation over the row inputs and `X` jointly**
(annealed, for every `s₁ ∈ [0, 1]`).

For any observable `o : ((ι → ΞL) × (κ → ΞR)) → Frozen.Obs Sp` (which may depend on the row inputs, jointly measurable
with its first two derivatives, `Annealed.MeasObs o`) with `E_{w, g}‖∇ζ_w(x_t)‖⁴ ≤ M₁⁴` and `E_{w, g}‖∇²ζ_w(x_t)‖² ≤ M₂²`
for `t ∈ (0, 1)`,

  `|E ζ(x_{s₁}) − E ζ(x₀)| ≤ C (M₁ + √n M₂)`   (`PopProb.obs_gen_ann`),

with `E` over the i.i.d. row inputs and the Gaussian variables, and `C = CObsGenAnn` independent of `n` and of `o`.
No good event for the row inputs is assumed.

The proof combines Tonelli (`Annealed.tonelli_step` + `Annealed.ftc_lint`) with the causal pointwise RHS bound
`Mask.abs_rhs_locC` and joint Hölder (`holder_causal_ann`) using:
* `Wt_L4_ann`: `E_{w,g} W⁴ ≤ MW4` (independent of `n` and `s`);
* `eχC_L2_ann`, `eΔC_L2_ann`: `E_{w,g} eχC² ≤ C_χ / n` and `E_{w,g} eΔC² ≤ C_Δ / n` (from `order_L2_ann`);
* `WeΔC_L2_ann`: `E_{w,g} (W · eΔC)² ≤ C_WB / n` (on `E₁`: Cauchy–Schwarz in `g` with `Mask.eΔC_four` and `int_devSum_sq`;
  off `E₁`: Cauchy–Schwarz in `w` with `P(E₁ᶜ) = O(n⁻²)` from `dev_four_le` and `E_w M_w(1)² < ∞`).

Instantiated for gradient descent (`GDPop.obs_gen_ann_gd`) and SGD (`SGDPop.obs_gen_ann_sgd`).
-/
import FrozenCGMT.MSR.OrderL2
import FrozenCGMT.MSR.ObsAnnGD
import FrozenCGMT.Annealed.Obs

open Matrix Finset RealInnerProductSpace FrozenCGMT.Gauss MeasureTheory WithLp ProbabilityTheory
open scoped ENNReal

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1200000

namespace FrozenCGMT.MSR

open FrozenCGMT.Bridge
open FrozenCGMT.Est (fro Consts)

/-! ### Joint Hölder bound for the causal `prop:O1` integrand (`abs_rhs_locC`) -/

section CausalHolder

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- **Joint Hölder for the five terms of `Mask.abs_rhs_locC`**:
using `W ∈ L⁴`, `a = eχC ∈ L²`, `b = eΔC ∈ L²`, and `W · b ∈ L²` at rate `n^{-1/2}`. -/
theorem holder_causal_ann [IsProbabilityMeasure μ] {gg hh W a b : Ω → ℝ}
    (mg : AEStronglyMeasurable gg μ) (mh : AEStronglyMeasurable hh μ) (mW : AEStronglyMeasurable W μ)
    (ma : AEStronglyMeasurable a μ) (mb : AEStronglyMeasurable b μ)
    (g0 : ∀ x, 0 ≤ gg x) (h0 : ∀ x, 0 ≤ hh x) (W0 : ∀ x, 0 ≤ W x) (a0 : ∀ x, 0 ≤ a x) (b0 : ∀ x, 0 ≤ b x)
    {M₁ M₂ MW Da Db Dwb c₁ c₂ r : ℝ} (hM1 : 0 ≤ M₁) (hM2 : 0 ≤ M₂) (hMW : 0 ≤ MW)
    (hDa : 0 ≤ Da) (hDb : 0 ≤ Db) (hDwb : 0 ≤ Dwb) (k1 : 0 ≤ c₁) (k2 : 0 ≤ c₂) (hr : 1 ≤ r)
    (ig : Integrable (fun x => gg x ^ 4) μ) (eg : ∫ x, gg x ^ 4 ∂μ ≤ M₁ ^ 4)
    (ih : Integrable (fun x => hh x ^ 2) μ) (eh : ∫ x, hh x ^ 2 ∂μ ≤ M₂ ^ 2)
    (iW : Integrable (fun x => W x ^ 4) μ) (eW : ∫ x, W x ^ 4 ∂μ ≤ MW ^ 4)
    (ia : Integrable (fun x => a x ^ 2) μ) (ea : ∫ x, a x ^ 2 ∂μ ≤ (Da * r⁻¹) ^ 2)
    (ib : Integrable (fun x => b x ^ 2) μ) (eb : ∫ x, b x ^ 2 ∂μ ≤ (Db * r⁻¹) ^ 2)
    (iwb : Integrable (fun x => (W x * b x) ^ 2) μ) (ewb : ∫ x, (W x * b x) ^ 2 ∂μ ≤ (Dwb * r⁻¹) ^ 2) :
    Integrable (fun x => c₁ * ((gg x + hh x) * W x ^ 2) +
        c₂ * (r * (gg x * W x * a x) + r ^ 2 * (hh x * W x * b x) + r * (gg x * W x * b x))) μ ∧
      ∫ x, (c₁ * ((gg x + hh x) * W x ^ 2) +
        c₂ * (r * (gg x * W x * a x) + r ^ 2 * (hh x * W x * b x) + r * (gg x * W x * b x))) ∂μ ≤
        (c₁ * MW ^ 2 + c₂ * (MW * Da + Dwb + MW * Db)) * (M₁ + r * M₂) := by
  have hr0 : 0 < r := one_pos.trans_le hr
  have hDas : 0 ≤ Da * r⁻¹ := by positivity
  have hDbs : 0 ≤ Db * r⁻¹ := by positivity
  have hDwbs : 0 ≤ Dwb * r⁻¹ := by positivity
  have p4 : ∀ t : ℝ, (t ^ 2) ^ 2 = t ^ 4 := fun t => by ring
  have ig4 : Integrable (fun x => (gg x ^ 2) ^ 2) μ := by simpa only [p4] using ig
  have iW4 : Integrable (fun x => (W x ^ 2) ^ 2) μ := by simpa only [p4] using iW
  have eg4 : ∫ x, (gg x ^ 2) ^ 2 ∂μ ≤ (M₁ ^ 2) ^ 2 := by simpa only [p4] using eg
  have eW4 : ∫ x, (W x ^ 2) ^ 2 ∂μ ≤ (MW ^ 2) ^ 2 := by simpa only [p4] using eW
  obtain ⟨ig2, eg2⟩ := Annealed.cs_int (mg.pow 2) (aestronglyMeasurable_const (b := (1:ℝ)))
    (fun _ => sq_nonneg _) (fun _ => zero_le_one) ig4 (by simp) (sq_nonneg M₁) zero_le_one eg4 (by simp)
  simp only [mul_one] at ig2 eg2
  obtain ⟨igW, egW⟩ := Annealed.cs_int (mg.pow 2) (mW.pow 2) (fun _ => sq_nonneg _) (fun _ => sq_nonneg _)
    ig4 iW4 (sq_nonneg M₁) (sq_nonneg MW) eg4 eW4
  have igW' : Integrable (fun x => (gg x * W x) ^ 2) μ := by simpa only [mul_pow, Pi.pow_apply] using igW
  have egW' : ∫ x, (gg x * W x) ^ 2 ∂μ ≤ (M₁ * MW) ^ 2 := by simpa only [mul_pow, Pi.pow_apply] using egW
  obtain ⟨n1, i1⟩ := Annealed.cs_int mg (mW.pow 2) g0 (fun _ => sq_nonneg _) ig2 iW4 hM1 (sq_nonneg MW) eg2 eW4
  obtain ⟨n2, i2⟩ := Annealed.cs_int mh (mW.pow 2) h0 (fun _ => sq_nonneg _) ih iW4 hM2 (sq_nonneg MW) eh eW4
  obtain ⟨n3, i3⟩ := Annealed.cs_int (mg.mul mW) ma (fun x => mul_nonneg (g0 x) (W0 x)) a0 igW' ia
    (mul_nonneg hM1 hMW) hDas egW' ea
  obtain ⟨n4, i4⟩ := Annealed.cs_int mh (mW.mul mb) h0 (fun x => mul_nonneg (W0 x) (b0 x)) ih iwb
    hM2 hDwbs eh ewb
  obtain ⟨n5, i5⟩ := Annealed.cs_int (mg.mul mW) mb (fun x => mul_nonneg (g0 x) (W0 x)) b0 igW' ib
    (mul_nonneg hM1 hMW) hDbs egW' eb
  simp only [Pi.mul_apply, Pi.pow_apply] at n1 n2 n3 n4 n5 i1 i2 i3 i4 i5
  have e0 : ∀ x, c₁ * ((gg x + hh x) * W x ^ 2) = c₁ * (gg x * W x ^ 2 + hh x * W x ^ 2) := fun x => by ring
  have e4 : ∀ x, r ^ 2 * (hh x * W x * b x) = r ^ 2 * (hh x * (W x * b x)) := fun x => by ring
  simp only [e0, e4]
  have hA : Integrable (fun x => c₁ * (gg x * W x ^ 2 + hh x * W x ^ 2)) μ := (n1.add n2).const_mul _
  have hB1 : Integrable (fun x => r * (gg x * W x * a x)) μ := n3.const_mul _
  have hB2 : Integrable (fun x => r ^ 2 * (hh x * (W x * b x))) μ := n4.const_mul _
  have hB3 : Integrable (fun x => r * (gg x * W x * b x)) μ := n5.const_mul _
  have hB12 : Integrable (fun x => r * (gg x * W x * a x) + r ^ 2 * (hh x * (W x * b x))) μ := hB1.add hB2
  have hBB : Integrable (fun x => c₂ * (r * (gg x * W x * a x) + r ^ 2 * (hh x * (W x * b x)) +
      r * (gg x * W x * b x))) μ := (hB12.add hB3).const_mul _
  refine ⟨hA.add hBB, ?_⟩
  rw [integral_add hA hBB, integral_const_mul, integral_const_mul, integral_add n1 n2, integral_add hB12 hB3,
    integral_add hB1 hB2, integral_const_mul, integral_const_mul, integral_const_mul]
  calc _ ≤ c₁ * (M₁ * MW ^ 2 + M₂ * MW ^ 2) + c₂ * (r * (M₁ * MW * (Da * r⁻¹)) + r ^ 2 * (M₂ * (Dwb * r⁻¹)) +
        r * (M₁ * MW * (Db * r⁻¹))) := by gcongr
    _ = c₁ * MW ^ 2 * (M₁ + M₂) + c₂ * (M₁ * (MW * Da + MW * Db) + r * M₂ * Dwb) := by field_simp; ring
    _ ≤ _ := by
        have q1 : M₂ ≤ r * M₂ := le_mul_of_one_le_left hM2 hr
        have q2 : 0 ≤ c₁ * MW ^ 2 := by positivity
        have q3 : 0 ≤ c₂ * (MW * Da) := by positivity
        have q4 : 0 ≤ c₂ * (MW * Db) := by positivity
        have q5 : 0 ≤ c₂ * Dwb := by positivity
        have q6 : 0 ≤ r * M₂ := by positivity
        nlinarith [mul_le_mul_of_nonneg_left q1 q2, mul_nonneg q3 q6, mul_nonneg q4 q6, mul_nonneg q5 hM1]

end CausalHolder

variable {ι κ K τ : Type*} [Fintype ι] [Fintype κ] [Fintype K] [Fintype τ]
  [DecidableEq ι] [DecidableEq κ] [DecidableEq K]

local notation "nR" => (Fintype.card ι : ℝ)
local notation "pR" => (Fintype.card κ : ℝ)
local notation "kR" => (Fintype.card K : ℝ)
local notation "θs" => Frozen.Core.thS
local notation "Sp" => EuclideanSpace ℝ ((ι ⊕ κ) × K)

variable {ΞL ΞR : Type*} [TopologicalSpace ΞL] [MeasurableSpace ΞL] [OpensMeasurableSpace ΞL]
  [SecondCountableTopology ΞL] [TopologicalSpace ΞR] [MeasurableSpace ΞR] [OpensMeasurableSpace ΞR]
  [SecondCountableTopology ΞR]

namespace PopProb

variable {S : Cols K} (P : PopProb S τ ΞL ΞR) (V : KP S)

/-! ### Joint continuity in `(t, (w, g))` -/

/-- Joint continuity of `x_t` in `(t, (w, g))`. -/
theorem continuous_XJ : Continuous fun q : ℝ × (((ι → ΞL) × (κ → ΞR)) × (Fin (NC ι κ K + 1) → ℝ)) =>
    (P.inst V q.2.1.1 q.2.1.2).core.X (θs q.1 q.2.2) := by
  rcases isEmpty_or_nonempty ((ι → ΞL) × (κ → ΞR)) with h | ⟨⟨w⟩⟩
  · exact continuous_of_const fun x => (h.false x.2.1).elim
  set D := (P.inst V w.1 w.2).data with hD
  have hgf : Continuous fun q : ((ι → ΞL) × (κ → ΞR)) × Sp =>
      (P.inst V q.1.1 q.1.2).base.gf ((S.glay ι κ).Pr q.2) := by
    have e : ∀ q : ((ι → ΞL) × (κ → ΞR)) × Sp,
        (P.inst V q.1.1 q.1.2).base.gf ((S.glay ι κ).Pr q.2) =
          ∑ r, embL r (((P.inst V q.1.1 q.1.2).rw r).gr ((S.side r).Pr (rowL r q.2))) := fun q => by
      rw [← sum_embL_rowL ((P.inst V q.1.1 q.1.2).base.gf ((S.glay ι κ).Pr q.2))]
      refine sum_congr rfl fun r _ => ?_
      rw [RowBase.rowL_gf, S.rowL_Pr]; rfl
    simp_rw [e]
    refine continuous_finsetSum _ fun r _ => (embL r).continuous.comp ?_
    rcases r with i | j
    · exact Continuous.comp (g := fun p : ΞL × EuclideanSpace ℝ K => (P.FL.R p.1).gr (S.YL.Pr p.2))
        (f := fun q : ((ι → ΞL) × (κ → ΞR)) × Sp => (q.1.1 i, rowL (Sum.inl i) q.2)) P.FL.cont_gr
        (((continuous_apply i).comp (continuous_fst.comp continuous_fst)).prodMk
          ((rowL (Sum.inl i)).continuous.comp continuous_snd))
    · exact Continuous.comp (g := fun p : ΞR × EuclideanSpace ℝ K => (P.FR.R p.1).gr (S.YR.Pr p.2))
        (f := fun q : ((ι → ΞL) × (κ → ΞR)) × Sp => (q.1.2 j, rowL (Sum.inr j) q.2)) P.FR.cont_gr
        (((continuous_apply j).comp (continuous_snd.comp continuous_fst)).prodMk
          ((rowL (Sum.inr j)).continuous.comp continuous_snd))
  have hT : Continuous fun q : (ℝ × (((ι → ΞL) × (κ → ΞR)) × (Fin (NC ι κ K + 1) → ℝ))) × Sp =>
      Tm (S.glay ι κ) (P.inst V q.1.2.1.1 q.1.2.1.2).data (θs q.1.1 q.1.2.2) q.2 := by
    have e : ∀ q : (ℝ × (((ι → ΞL) × (κ → ΞR)) × (Fin (NC ι κ K + 1) → ℝ))) × Sp,
        Tm (S.glay ι κ) (P.inst V q.1.2.1.1 q.1.2.1.2).data (θs q.1.1 q.1.2.2) q.2 =
        (S.glay ι κ).Pr q.2 - (S.glay ι κ).Js (
          (∑ c, (Real.sqrt q.1.1 * q.1.2.2 c) • D.M c ((S.glay ι κ).Pr q.2)) +
          (∑ c, (Real.sqrt (1 - q.1.1) * q.1.2.2 c) • D.nv c) +
          (P.inst V q.1.2.1.1 q.1.2.1.2).base.gf ((S.glay ι κ).Pr q.2) +
          Real.sqrt (1 - q.1.1) ^ 2 • D.S0 ((S.glay ι κ).Pr q.2)) := fun q => rfl
    simp_rw [e]
    have hx : Continuous fun q : (ℝ × (((ι → ΞL) × (κ → ΞR)) × (Fin (NC ι κ K + 1) → ℝ))) × Sp =>
        (S.glay ι κ).Pr q.2 := (S.glay ι κ).Pr.continuous.comp continuous_snd
    have ht : Continuous fun q : (ℝ × (((ι → ΞL) × (κ → ΞR)) × (Fin (NC ι κ K + 1) → ℝ))) × Sp => q.1.1 :=
      continuous_fst.comp continuous_fst
    have hg : Continuous fun q : (ℝ × (((ι → ΞL) × (κ → ΞR)) × (Fin (NC ι κ K + 1) → ℝ))) × Sp => q.1.2.2 :=
      continuous_snd.comp (continuous_snd.comp continuous_fst)
    have hb : Continuous fun q : (ℝ × (((ι → ΞL) × (κ → ΞR)) × (Fin (NC ι κ K + 1) → ℝ))) × Sp =>
        (P.inst V q.1.2.1.1 q.1.2.1.2).base.gf ((S.glay ι κ).Pr q.2) :=
      Continuous.comp (g := fun q : ((ι → ΞL) × (κ → ΞR)) × Sp =>
        (P.inst V q.1.1 q.1.2).base.gf ((S.glay ι κ).Pr q.2))
        (f := fun q : (ℝ × (((ι → ΞL) × (κ → ΞR)) × (Fin (NC ι κ K + 1) → ℝ))) × Sp => (q.1.2.1, q.2)) hgf
        ((continuous_fst.comp (continuous_snd.comp continuous_fst)).prodMk continuous_snd)
    have hs : Continuous fun q : (ℝ × (((ι → ΞL) × (κ → ΞR)) × (Fin (NC ι κ K + 1) → ℝ))) × Sp =>
        ∑ c, (Real.sqrt q.1.1 * q.1.2.2 c) • D.M c ((S.glay ι κ).Pr q.2) :=
      continuous_finsetSum _ fun c _ =>
        ((Real.continuous_sqrt.comp ht).mul ((continuous_apply c).comp hg)).smul ((D.M c).continuous.comp hx)
    have hn : Continuous fun q : (ℝ × (((ι → ΞL) × (κ → ΞR)) × (Fin (NC ι κ K + 1) → ℝ))) × Sp =>
        ∑ c, (Real.sqrt (1 - q.1.1) * q.1.2.2 c) • D.nv c :=
      continuous_finsetSum _ fun c _ =>
        ((Real.continuous_sqrt.comp (continuous_const.sub ht)).mul ((continuous_apply c).comp hg)).smul
          continuous_const
    have hS : Continuous fun q : (ℝ × (((ι → ΞL) × (κ → ΞR)) × (Fin (NC ι κ K + 1) → ℝ))) × Sp =>
        Real.sqrt (1 - q.1.1) ^ 2 • D.S0 ((S.glay ι κ).Pr q.2) :=
      ((Real.continuous_sqrt.comp (continuous_const.sub ht)).pow 2).smul (D.S0.continuous.comp hx)
    exact hx.sub ((S.glay ι κ).Js.continuous.comp (((hs.add hn).add hb).add hS))
  exact continuous_iter_of (T := fun q : ℝ × (((ι → ΞL) × (κ → ΞR)) × (Fin (NC ι κ K + 1) → ℝ)) =>
    Tm (S.glay ι κ) (P.inst V q.2.1.1 q.2.1.2).data (θs q.1 q.2.2)) hT (S.glay ι κ).m

/-- Joint continuity of `H_t⁻¹` in `(t, (w, g))`. -/
theorem continuous_HiXJ : Continuous fun q : ℝ × (((ι → ΞL) × (κ → ΞR)) × (Fin (NC ι κ K + 1) → ℝ)) =>
    (P.inst V q.2.1.1 q.2.1.2).core.HiX (θs q.1 q.2.2) := by
  rcases isEmpty_or_nonempty ((ι → ΞL) × (κ → ΞR)) with h | ⟨⟨w⟩⟩
  · exact continuous_of_const fun x => (h.false x.2.1).elim
  set m₀ := (P.inst V w.1 w.2).core with hm₀
  have hX := P.continuous_XJ V (ι := ι) (κ := κ)
  have e : ∀ q : ℝ × (((ι → ΞL) × (κ → ΞR)) × (Fin (NC ι κ K + 1) → ℝ)),
      (P.inst V q.2.1.1 q.2.1.2).core.Hop (θs q.1 q.2.2) ((P.inst V q.2.1.1 q.2.1.2).core.X (θs q.1 q.2.2)) =
      (∑ c, (Real.sqrt q.1 * q.2.2 c) • m₀.M c) +
        ∑ r : ι ⊕ κ, embL r ∘L (fderiv ℝ ((P.inst V q.2.1.1 q.2.1.2).rw r).gr
          ((S.side r).Pr (rowL r ((P.inst V q.2.1.1 q.2.1.2).core.X (θs q.1 q.2.2)))) ∘L rowL r) +
        Real.sqrt (1 - q.1) ^ 2 • m₀.S0 := fun q => by
    have hp : (S.glay ι κ).Pr ((P.inst V q.2.1.1 q.2.1.2).core.X (θs q.1 q.2.2)) =
        (P.inst V q.2.1.1 q.2.1.2).core.X (θs q.1 q.2.2) := (P.inst V q.2.1.1 q.2.1.2).cdata.X_dual _
    ext1 v
    rw [Frozen.Data.Hop_apply]
    have e2 : fderiv ℝ (P.inst V q.2.1.1 q.2.1.2).core.gf ((P.inst V q.2.1.1 q.2.1.2).core.X (θs q.1 q.2.2)) v =
        ∑ r : ι ⊕ κ, embL r (fderiv ℝ ((P.inst V q.2.1.1 q.2.1.2).rw r).gr
          ((S.side r).Pr (rowL r ((P.inst V q.2.1.1 q.2.1.2).core.X (θs q.1 q.2.2)))) (rowL r v)) := by
      rw [← sum_embL_rowL (fderiv ℝ (P.inst V q.2.1.1 q.2.1.2).core.gf
        ((P.inst V q.2.1.1 q.2.1.2).core.X (θs q.1 q.2.2)) v)]
      refine sum_congr rfl fun r _ => ?_
      have h1 := (P.inst V q.2.1.1 q.2.1.2).base.rowL_D1 r ((P.inst V q.2.1.1 q.2.1.2).core.X (θs q.1 q.2.2)) v
      rw [← S.rowL_Pr, hp]
      exact congrArg _ h1
    rw [e2]
    simp only [_root_.add_apply, _root_.sum_apply, _root_.smul_apply, ContinuousLinearMap.comp_apply]
    rfl
  have hH : Continuous fun q : ℝ × (((ι → ΞL) × (κ → ΞR)) × (Fin (NC ι κ K + 1) → ℝ)) =>
      (P.inst V q.2.1.1 q.2.1.2).core.Hop (θs q.1 q.2.2) ((P.inst V q.2.1.1 q.2.1.2).core.X (θs q.1 q.2.2)) := by
    simp_rw [e]
    have hg : Continuous fun q : ℝ × (((ι → ΞL) × (κ → ΞR)) × (Fin (NC ι κ K + 1) → ℝ)) => q.2.2 :=
      continuous_snd.comp continuous_snd
    refine ((continuous_finsetSum _ fun c _ =>
      ((Real.continuous_sqrt.comp continuous_fst).mul ((continuous_apply c).comp hg)).smul continuous_const).add
      (continuous_finsetSum _ fun r _ => continuous_const.clm_comp (Continuous.clm_comp ?_ continuous_const))).add
      (((Real.continuous_sqrt.comp (continuous_const.sub continuous_fst)).pow 2).smul continuous_const)
    have hr := (rowL (K := K) r).continuous.comp hX
    rcases r with i | j
    · exact Continuous.comp (g := fun p : ΞL × EuclideanSpace ℝ K => fderiv ℝ (P.FL.R p.1).gr (S.YL.Pr p.2))
        (f := fun q : ℝ × (((ι → ΞL) × (κ → ΞR)) × (Fin (NC ι κ K + 1) → ℝ)) =>
          (q.2.1.1 i, rowL (Sum.inl i) ((P.inst V q.2.1.1 q.2.1.2).core.X (θs q.1 q.2.2)))) P.FL.cont_d
        (((continuous_apply i).comp (continuous_fst.comp (continuous_fst.comp continuous_snd))).prodMk hr)
    · exact Continuous.comp (g := fun p : ΞR × EuclideanSpace ℝ K => fderiv ℝ (P.FR.R p.1).gr (S.YR.Pr p.2))
        (f := fun q : ℝ × (((ι → ΞL) × (κ → ΞR)) × (Fin (NC ι κ K + 1) → ℝ)) =>
          (q.2.1.2 j, rowL (Sum.inr j) ((P.inst V q.2.1.1 q.2.1.2).core.X (θs q.1 q.2.2)))) P.FR.cont_d
        (((continuous_apply j).comp (continuous_snd.comp (continuous_fst.comp continuous_snd))).prodMk hr)
  exact continuous_inv_of hH fun q => (P.inst V q.2.1.1 q.2.1.2).core.HopX_invertible _

/-- Joint continuity of `κ` in `(t, (w, g))`: it does not depend on the row inputs. -/
lemma continuous_κbJ : Continuous fun q : ℝ × (((ι → ΞL) × (κ → ΞR)) × (Fin (NC ι κ K + 1) → ℝ)) =>
    (P.inst V q.2.1.1 q.2.1.2).core.κb (θs q.1 q.2.2) := by
  rcases isEmpty_or_nonempty ((ι → ΞL) × (κ → ΞR)) with h | ⟨⟨w⟩⟩
  · exact continuous_of_const fun x => (h.false x.2.1).elim
  have hth : Continuous fun q : ℝ × (((ι → ΞL) × (κ → ΞR)) × (Fin (NC ι κ K + 1) → ℝ)) =>
      (θs q.1 q.2.2 : Frozen.Par (NC ι κ K)) :=
    (Annealed.cont_thJ (N := NC ι κ K)).comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd))
  have e : ∀ q : ℝ × (((ι → ΞL) × (κ → ΞR)) × (Fin (NC ι κ K + 1) → ℝ)),
      (P.inst V q.2.1.1 q.2.1.2).core.κb (θs q.1 q.2.2) =
        (P.inst V w.1 w.2).core.κb (θs q.1 q.2.2) := fun q =>
    P.inst_κb V _ _ _ _ _
  simp_rw [e]
  exact (P.inst V w.1 w.2).core.κb_cont.comp hth

/-- Joint continuity of the causal weight `W = κ⁵(1 + ‖x‖/√n)` in `(t, (w, g))`. -/
theorem continuous_WtJ : Continuous fun q : ℝ × (((ι → ΞL) × (κ → ΞR)) × (Fin (NC ι κ K + 1) → ℝ)) =>
    Mask.Wt (P.inst V q.2.1.1 q.2.1.2).core (θs q.1 q.2.2) := by
  have hX : Continuous fun q : ℝ × (((ι → ΞL) × (κ → ΞR)) × (Fin (NC ι κ K + 1) → ℝ)) =>
      1 + ‖(P.inst V q.2.1.1 q.2.1.2).core.X (θs q.1 q.2.2)‖ / Real.sqrt nR :=
    (continuous_const (y := (1 : ℝ))).add (((P.continuous_XJ V).norm).div_const (Real.sqrt nR))
  exact ((P.continuous_κbJ V).pow 5).mul hX

private lemma continuous_fro_comp {X : Type*} [TopologicalSpace X] {f : X → Matrix K K ℝ} (hf : Continuous f) :
    Continuous fun x => fro (f x) :=
  (continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun b _ => (hf.matrix_elem a b).pow 2).sqrt

/-- Joint continuity of `eχC` in `(t, (w, g))`. -/
lemma continuous_eχCJ : Continuous fun q : ℝ × (((ι → ΞL) × (κ → ΞR)) × (Fin (NC ι κ K + 1) → ℝ)) =>
    Mask.eχC (P.inst V q.2.1.1 q.2.1.2).coords (Mask.Gcp (P.inst V q.2.1.1 q.2.1.2).core S.A (θs q.1 q.2.2)) := by
  have hG : Continuous fun q : ℝ × (((ι → ΞL) × (κ → ΞR)) × (Fin (NC ι κ K + 1) → ℝ)) =>
      Mask.Gcp (P.inst V q.2.1.1 q.2.1.2).core S.A (θs q.1 q.2.2) :=
    (continuous_const.matrix_mul (continuous_mat.comp (P.continuous_HiXJ V))).matrix_mul continuous_const
  have hR : Continuous fun q : ℝ × (((ι → ΞL) × (κ → ΞR)) × (Fin (NC ι κ K + 1) → ℝ)) =>
      Est.χR (Mask.Gcp (P.inst V q.2.1.1 q.2.1.2).core S.A (θs q.1 q.2.2)) - V.χR :=
    (Mask.continuous_χR.comp hG).sub continuous_const
  have hL : Continuous fun q : ℝ × (((ι → ΞL) × (κ → ΞR)) × (Fin (NC ι κ K + 1) → ℝ)) =>
      Est.χL (Mask.Gcp (P.inst V q.2.1.1 q.2.1.2).core S.A (θs q.1 q.2.2)) - V.χL :=
    (Mask.continuous_χL.comp hG).sub continuous_const
  have e : ∀ q : ℝ × (((ι → ΞL) × (κ → ΞR)) × (Fin (NC ι κ K + 1) → ℝ)),
      Mask.eχC (P.inst V q.2.1.1 q.2.1.2).coords (Mask.Gcp (P.inst V q.2.1.1 q.2.1.2).core S.A (θs q.1 q.2.2)) =
        fro (Est.χR (Mask.Gcp (P.inst V q.2.1.1 q.2.1.2).core S.A (θs q.1 q.2.2)) - V.χR) +
        (nR / pR) * fro (Est.χL (Mask.Gcp (P.inst V q.2.1.1 q.2.1.2).core S.A (θs q.1 q.2.2)) - V.χL) := fun _ => rfl
  simp_rw [e]
  exact (continuous_fro_comp hR).add (continuous_const.mul (continuous_fro_comp hL))

/-- Joint continuity of `eΔC` in `(t, (w, g))`. -/
lemma continuous_eΔCJ : Continuous fun q : ℝ × (((ι → ΞL) × (κ → ΞR)) × (Fin (NC ι κ K + 1) → ℝ)) =>
    Mask.eΔC (P.inst V q.2.1.1 q.2.1.2).coords (Mask.xcp (P.inst V q.2.1.1 q.2.1.2).core S.A (θs q.1 q.2.2)) := by
  have hx : Continuous fun q : ℝ × (((ι → ΞL) × (κ → ΞR)) × (Fin (NC ι κ K + 1) → ℝ)) =>
      Mask.xcp (P.inst V q.2.1.1 q.2.1.2).core S.A (θs q.1 q.2.2) :=
    continuous_const.matrix_mulVec ((PiLp.continuous_ofLp 2 _).comp (P.continuous_XJ V))
  have hR : Continuous fun q : ℝ × (((ι → ΞL) × (κ → ΞR)) × (Fin (NC ι κ K + 1) → ℝ)) =>
      Est.ΓR (Mask.xcp (P.inst V q.2.1.1 q.2.1.2).core S.A (θs q.1 q.2.2)) - V.QR :=
    (Mask.continuous_ΓR.comp hx).sub continuous_const
  have hL : Continuous fun q : ℝ × (((ι → ΞL) × (κ → ΞR)) × (Fin (NC ι κ K + 1) → ℝ)) =>
      Est.ΓL (Mask.xcp (P.inst V q.2.1.1 q.2.1.2).core S.A (θs q.1 q.2.2)) - V.QL :=
    (Mask.continuous_ΓL.comp hx).sub continuous_const
  have e : ∀ q : ℝ × (((ι → ΞL) × (κ → ΞR)) × (Fin (NC ι κ K + 1) → ℝ)),
      Mask.eΔC (P.inst V q.2.1.1 q.2.1.2).coords (Mask.xcp (P.inst V q.2.1.1 q.2.1.2).core S.A (θs q.1 q.2.2)) =
        fro (Est.ΓR (Mask.xcp (P.inst V q.2.1.1 q.2.1.2).core S.A (θs q.1 q.2.2)) - V.QR) +
        (nR / pR) * fro (Est.ΓL (Mask.xcp (P.inst V q.2.1.1 q.2.1.2).core S.A (θs q.1 q.2.2)) - V.QL) := fun _ => rfl
  simp_rw [e]
  exact (continuous_fro_comp hR).add (continuous_const.mul (continuous_fro_comp hL))

/-- Algebraic combination of `(g, h, W, a, b)` in `Mask.abs_rhs_locC`. -/
noncomputable def bndM_val (c₁ c₂ s g h W a b : ℝ) : ℝ :=
  c₁ * ((g + h) * W ^ 2) + c₂ * (s * (g * W * a) + s ^ 2 * (h * W * b) + s * (g * W * b))

/-- The causal RHS bound of `Mask.abs_rhs_locC`, as a function of `(t, (w, g))`. -/
noncomputable def bndM (Q : Consts ι κ) (o : ((ι → ΞL) × (κ → ΞR)) → Frozen.Obs Sp) (t : ℝ)
    (p : ((ι → ΞL) × (κ → ΞR)) × (Fin (NC ι κ K + 1) → ℝ)) : ℝ :=
  bndM_val (cO1 Q.base K) (cO2 Q.base K) Q.s
    ‖(o p.1).gΦ ((P.inst V p.1.1 p.1.2).core.X (θs t p.2))‖
    ‖fderiv ℝ (o p.1).gΦ ((P.inst V p.1.1 p.1.2).core.X (θs t p.2))‖
    (Mask.Wt (P.inst V p.1.1 p.1.2).core (θs t p.2))
    (Mask.eχC (P.inst V p.1.1 p.1.2).coords (Mask.Gcp (P.inst V p.1.1 p.1.2).core S.A (θs t p.2)))
    (Mask.eΔC (P.inst V p.1.1 p.1.2).coords (Mask.xcp (P.inst V p.1.1 p.1.2).core S.A (θs t p.2)))

lemma bndM_nonneg (Q : Consts ι κ) (o : ((ι → ΞL) × (κ → ΞR)) → Frozen.Obs Sp) (t : ℝ)
    (p : ((ι → ΞL) × (κ → ΞR)) × (Fin (NC ι κ K + 1) → ℝ)) : 0 ≤ P.bndM V Q o t p := by
  have h1 := cO1_nonneg (K := K) Q.base
  have h2 := cO2_nonneg (K := K) Q.base
  have hs := Q.s_pos
  have ha := Mask.eχC_nonneg (P.inst V p.1.1 p.1.2).coords (Mask.Gcp (P.inst V p.1.1 p.1.2).core S.A (θs t p.2))
  have hb := Mask.eΔC_nonneg (P.inst V p.1.1 p.1.2).coords (Mask.xcp (P.inst V p.1.1 p.1.2).core S.A (θs t p.2))
  have hW : 0 ≤ Mask.Wt (P.inst V p.1.1 p.1.2).core (θs t p.2) := by
    unfold Mask.Wt
    have hκ := (P.inst V p.1.1 p.1.2).core.κb_nonneg (θs t p.2)
    positivity
  unfold bndM bndM_val
  positivity

private lemma measurable_bndM_val {α : Type*} [MeasurableSpace α] {c₁ c₂ s : ℝ}
    {g h W a b : α → ℝ} (hg : Measurable g) (hh : Measurable h) (hW : Measurable W)
    (ha : Measurable a) (hb : Measurable b) :
    Measurable fun q => bndM_val c₁ c₂ s (g q) (h q) (W q) (a q) (b q) := by
  unfold bndM_val
  exact (((hg.add hh).mul (hW.pow_const 2)).const_mul c₁).add
    ((((((hg.mul hW).mul ha).const_mul s).add (((hh.mul hW).mul hb).const_mul (s ^ 2))).add
      (((hg.mul hW).mul hb).const_mul s)).const_mul c₂)

private lemma measurable_of_cont {N' : ℕ} {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {f : ℝ × (((ι → ΞL) × (κ → ΞR)) × (Fin (N' + 1) → ℝ)) → Y} (hf : Continuous f) : Measurable f :=
  hf.measurable

lemma meas_bndM (Q : Consts ι κ) {o : ((ι → ΞL) × (κ → ΞR)) → Frozen.Obs Sp} (ho : Annealed.MeasObs o) :
    Measurable fun q : ℝ × (((ι → ΞL) × (κ → ΞR)) × (Fin (NC ι κ K + 1) → ℝ)) => P.bndM V Q o q.1 q.2 := by
  have mwx : Measurable fun q : ℝ × (((ι → ΞL) × (κ → ΞR)) × (Fin (NC ι κ K + 1) → ℝ)) =>
      (q.2.1, (P.inst V q.2.1.1 q.2.1.2).core.X (θs q.1 q.2.2)) :=
    (measurable_fst.comp measurable_snd).prodMk (measurable_of_cont (P.continuous_XJ V))
  have mg : Measurable fun q : ℝ × (((ι → ΞL) × (κ → ΞR)) × (Fin (NC ι κ K + 1) → ℝ)) =>
      ‖(o q.2.1).gΦ ((P.inst V q.2.1.1 q.2.1.2).core.X (θs q.1 q.2.2))‖ := by
    have h := ho.mg.comp mwx; exact h
  have mh : Measurable fun q : ℝ × (((ι → ΞL) × (κ → ΞR)) × (Fin (NC ι κ K + 1) → ℝ)) =>
      ‖fderiv ℝ (o q.2.1).gΦ ((P.inst V q.2.1.1 q.2.1.2).core.X (θs q.1 q.2.2))‖ := by
    have h := ho.mH.comp mwx; exact h
  have mW := measurable_of_cont (P.continuous_WtJ V (ι := ι) (κ := κ))
  have ma := measurable_of_cont (P.continuous_eχCJ V (ι := ι) (κ := κ))
  have mb := measurable_of_cont (P.continuous_eΔCJ V (ι := ι) (κ := κ))
  have hres := measurable_bndM_val (c₁ := cO1 Q.base K) (c₂ := cO2 Q.base K) (s := Q.s) mg mh mW ma mb
  exact hres

/-! ### Annealed `L⁴` bound on `W = Wt` -/

/-- Constant for `E_{w,g} W⁴ ≤ MW4` (independent of `n` and `s`). -/
noncomputable def MW4 (Q : Consts ι κ) : ℝ :=
  momC (P.A0 V) (P.G0 V) 0 P.α kR S.YL.m + 2 ^ 16 +
    2 ^ 16 * 8 * ((∫ ξ, g0sq P.FL ξ ^ 4 ∂P.PL) + Q.α⁻¹ ^ 4 * ∫ ς, g0sq P.FR ς ^ 4 ∂P.PR)

lemma MW4_nonneg {Q : Consts ι κ} (H : P.QHyps Q) : 0 ≤ P.MW4 V Q := by
  have hα : 0 ≤ P.α := by rw [← H.hα]; exact Q.hα.le
  have h1 := momC_nonneg' (P.A0 V) (P.G0 V) P.α kR S.YL.m 0 le_rfl hα (Nat.cast_nonneg _)
  have h2 : 0 ≤ ∫ ξ, g0sq P.FL ξ ^ 4 ∂P.PL := integral_nonneg fun _ => pow_nonneg (sq_nonneg _) _
  have h3 : 0 ≤ ∫ ς, g0sq P.FR ς ^ 4 ∂P.PR := integral_nonneg fun _ => pow_nonneg (sq_nonneg _) _
  have h4 := Q.hα.le
  unfold MW4; positivity

/-- **Annealed `L⁴` bound on `W`**: `E_{w,g} Wt⁴ ≤ MW4` for every `s ∈ [0, 1]`. -/
theorem Wt_L4_ann [Nonempty ι] [Nonempty κ] {Q : Consts ι κ} (H : P.QHyps Q)
    (m4L : Integrable (fun ξ => g0sq P.FL ξ ^ 4) P.PL)
    (m4R : Integrable (fun ς => g0sq P.FR ς ^ 4) P.PR) {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) :
    Integrable (fun q => Mask.Wt (P.inst V q.1.1 q.1.2).core (θs s q.2) ^ 4) (P.PJ ι κ) ∧
      ∫ q, Mask.Wt (P.inst V q.1.1 q.1.2).core (θs s q.2) ^ 4 ∂(P.PJ ι κ) ≤ P.MW4 V Q := by
  have := P.pL; have := P.pR
  set μL := Measure.pi fun _ : ι => P.PL
  set μR := Measure.pi fun _ : κ => P.PR
  set μW := μL.prod μR
  set γ := gaussPi (NC ι κ K + 1)
  have hWc : Continuous fun q : ((ι → ΞL) × (κ → ΞR)) × (Fin (NC ι κ K + 1) → ℝ) =>
      Mask.Wt (P.inst V q.1.1 q.1.2).core (θs s q.2) ^ 4 :=
    ((P.continuous_WtJ V).comp (continuous_const.prodMk continuous_id)).pow 4
  have iDL : Integrable (fun ξ : ι → ΞL => nR⁻¹ * ∑ i, g0sq P.FL (ξ i) ^ 4) μL := by
    have mp : ∀ i, MeasurePreserving (Function.eval i) μL P.PL := fun i => measurePreserving_eval _ i
    exact (integrable_finsetSum _ fun i _ => ((mp i).integrable_comp m4L.aestronglyMeasurable).2 m4L).const_mul _
  have iDR : Integrable (fun ς : κ → ΞR => pR⁻¹ * ∑ j, g0sq P.FR (ς j) ^ 4) μR := by
    have mp : ∀ j, MeasurePreserving (Function.eval j) μR P.PR := fun j => measurePreserving_eval _ j
    exact (integrable_finsetSum _ fun j _ => ((mp j).integrable_comp m4R.aestronglyMeasurable).2 m4R).const_mul _
  obtain ⟨jL, eL⟩ := int_comp_eval_fst μL μR iDL
  obtain ⟨jR, eR⟩ := int_comp_eval_snd μL μR iDR
  set fL : (ι → ΞL) × (κ → ΞR) → ℝ := fun w => nR⁻¹ * ∑ i, g0sq P.FL (w.1 i) ^ 4
  set fR : (ι → ΞL) × (κ → ΞR) → ℝ := fun w => pR⁻¹ * ∑ j, g0sq P.FR (w.2 j) ^ 4
  set a0 := momC (P.A0 V) (P.G0 V) 0 P.α kR S.YL.m + 2 ^ 16
  set b0 := (2 : ℝ) ^ 16 * 8
  set D : (ι → ΞL) × (κ → ΞR) → ℝ := fun w => a0 + b0 * (fL w + Q.α⁻¹ ^ 4 * fR w)
  have i1 : Integrable (fun w => fL w + Q.α⁻¹ ^ 4 * fR w) μW := jL.add (jR.const_mul _)
  have i2 : Integrable (fun w => b0 * (fL w + Q.α⁻¹ ^ 4 * fR w)) μW := i1.const_mul b0
  have iD : Integrable D μW := (integrable_const a0).add i2
  have eD : ∫ w, D w ∂μW = P.MW4 V Q := by
    simp only [D]
    rw [integral_add (integrable_const a0) i2, integral_const_mul b0,
      integral_add jL (jR.const_mul _), integral_const_mul (Q.α⁻¹ ^ 4)]
    simp only [fL, fR]
    rw [eL, eR, int_avg (τ := ι) P.PL m4L, int_avg (τ := κ) P.PR m4R]
    simp only [MW4, a0, b0, probReal_univ, integral_const, smul_eq_mul, one_mul]
  have hpt : ∀ w, ∫ g, Mask.Wt (P.inst V w.1 w.2).core (θs s g) ^ 4 ∂γ ≤ D w := fun w => by
    have h1 := P.moment_w V H.hα w hs
    have hc0 : 0 ≤ P.c0w V w := by unfold c0w; positivity
    have h2 := momC_le (P.A0 V) (P.G0 V) (P.c0w V w) P.α kR S.YL.m hc0
    have h3 := P.c0w_pow8_le V (Q := Q) w
    simp only [D, a0, b0]; linarith
  have hi : Integrable (fun q => Mask.Wt (P.inst V q.1.1 q.1.2).core (θs s q.2) ^ 4) (P.PJ ι κ) := by
    refine (integrable_prod_iff hWc.aestronglyMeasurable).2 ⟨Filter.Eventually.of_forall fun w =>
      (Mask.pg_Wt_s (P.inst V w.1 w.2).core s 4).integrable
        (Mask.continuous_Wt_s (P.inst V w.1 w.2).core s 4).aestronglyMeasurable, ?_⟩
    refine iD.mono' hWc.norm.aestronglyMeasurable.integral_prod_right' (Filter.Eventually.of_forall fun w => ?_)
    have hnn : ∀ g, 0 ≤ Mask.Wt (P.inst V w.1 w.2).core (θs s g) ^ 4 := fun _ => by positivity
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun g => norm_nonneg _)]
    have e1 : ∀ g, ‖Mask.Wt (P.inst V w.1 w.2).core (θs s g) ^ 4‖ =
        Mask.Wt (P.inst V w.1 w.2).core (θs s g) ^ 4 := fun g => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hnn g)]
    simp_rw [e1]
    exact hpt w
  refine ⟨hi, ?_⟩
  rw [show P.PJ ι κ = μW.prod γ from rfl, integral_prod _ hi, ← eD]
  exact integral_mono hi.integral_prod_left iD hpt

/-! ### Annealed `L²` bounds on `eχC` and `eΔC` (from `order_L2_ann`) -/

/-- Constant for `E_{w,g} eχC² ≤ Cχ2 / n`. -/
noncomputable def Cχ2 (Q : Consts ι κ) : ℝ :=
  2 * (∑ a : K, ∑ b : K, P.CL2 V Q (3, a, b)) + 2 * Q.α ^ 2 * (∑ a : K, ∑ b : K, P.CL2 V Q (2, a, b))

/-- Constant for `E_{w,g} eΔC² ≤ CΔ2 / n`. -/
noncomputable def CΔ2 (Q : Consts ι κ) : ℝ :=
  2 * (∑ a : K, ∑ b : K, P.CL2 V Q (1, a, b)) + 2 * Q.α ^ 2 * (∑ a : K, ∑ b : K, P.CL2 V Q (0, a, b))

lemma eχC_sq_le (Q : Consts ι κ) (H : P.QHyps Q) (w : (ι → ΞL) × (κ → ΞR)) (θ : Frozen.Par (NC ι κ K)) :
    Mask.eχC (P.inst V w.1 w.2).coords (Mask.Gcp (P.inst V w.1 w.2).core S.A θ) ^ 2 ≤
      2 * (∑ a : K, ∑ b : K, (Mask.entC (P.inst V w.1 w.2).core S.A (3, a, b) θ - tgtV V (3, a, b)) ^ 2) +
      2 * Q.α ^ 2 * (∑ a : K, ∑ b : K, (Mask.entC (P.inst V w.1 w.2).core S.A (2, a, b) θ - tgtV V (2, a, b)) ^ 2) := by
  have h1 : Mask.eχC (P.inst V w.1 w.2).coords (Mask.Gcp (P.inst V w.1 w.2).core S.A θ) =
      fro (Est.χR (Mask.Gcp (P.inst V w.1 w.2).core S.A θ) - V.χR) +
      Q.α * fro (Est.χL (Mask.Gcp (P.inst V w.1 w.2).core S.A θ) - V.χL) := by
    unfold Mask.eχC
    rw [Q.hnp, mul_div_cancel_right₀ _ (pR_pos Q).ne']
    rfl
  rw [h1]
  have hfR : fro (Est.χR (Mask.Gcp (P.inst V w.1 w.2).core S.A θ) - V.χR) ^ 2 =
      ∑ a : K, ∑ b : K, (Mask.entC (P.inst V w.1 w.2).core S.A (3, a, b) θ - tgtV V (3, a, b)) ^ 2 := by
    unfold fro
    rw [Real.sq_sqrt (by unfold Est.froSq; exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _)]
    rfl
  have hfL : fro (Est.χL (Mask.Gcp (P.inst V w.1 w.2).core S.A θ) - V.χL) ^ 2 =
      ∑ a : K, ∑ b : K, (Mask.entC (P.inst V w.1 w.2).core S.A (2, a, b) θ - tgtV V (2, a, b)) ^ 2 := by
    unfold fro
    rw [Real.sq_sqrt (by unfold Est.froSq; exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _)]
    rfl
  set u := fro (Est.χR (Mask.Gcp (P.inst V w.1 w.2).core S.A θ) - V.χR)
  set v := fro (Est.χL (Mask.Gcp (P.inst V w.1 w.2).core S.A θ) - V.χL)
  rw [← hfR, ← hfL]
  nlinarith [sq_nonneg (u - Q.α * v)]

lemma eΔC_sq_le (Q : Consts ι κ) (H : P.QHyps Q) (w : (ι → ΞL) × (κ → ΞR)) (θ : Frozen.Par (NC ι κ K)) :
    Mask.eΔC (P.inst V w.1 w.2).coords (Mask.xcp (P.inst V w.1 w.2).core S.A θ) ^ 2 ≤
      2 * (∑ a : K, ∑ b : K, (Mask.entC (P.inst V w.1 w.2).core S.A (1, a, b) θ - tgtV V (1, a, b)) ^ 2) +
      2 * Q.α ^ 2 * (∑ a : K, ∑ b : K, (Mask.entC (P.inst V w.1 w.2).core S.A (0, a, b) θ - tgtV V (0, a, b)) ^ 2) := by
  have h1 : Mask.eΔC (P.inst V w.1 w.2).coords (Mask.xcp (P.inst V w.1 w.2).core S.A θ) =
      fro (Est.ΓR (Mask.xcp (P.inst V w.1 w.2).core S.A θ) - V.QR) +
      Q.α * fro (Est.ΓL (Mask.xcp (P.inst V w.1 w.2).core S.A θ) - V.QL) := by
    unfold Mask.eΔC
    rw [Q.hnp, mul_div_cancel_right₀ _ (pR_pos Q).ne']
    rfl
  rw [h1]
  have hfR : fro (Est.ΓR (Mask.xcp (P.inst V w.1 w.2).core S.A θ) - V.QR) ^ 2 =
      ∑ a : K, ∑ b : K, (Mask.entC (P.inst V w.1 w.2).core S.A (1, a, b) θ - tgtV V (1, a, b)) ^ 2 := by
    unfold fro
    rw [Real.sq_sqrt (by unfold Est.froSq; exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _)]
    rfl
  have hfL : fro (Est.ΓL (Mask.xcp (P.inst V w.1 w.2).core S.A θ) - V.QL) ^ 2 =
      ∑ a : K, ∑ b : K, (Mask.entC (P.inst V w.1 w.2).core S.A (0, a, b) θ - tgtV V (0, a, b)) ^ 2 := by
    unfold fro
    rw [Real.sq_sqrt (by unfold Est.froSq; exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _)]
    rfl
  set u := fro (Est.ΓR (Mask.xcp (P.inst V w.1 w.2).core S.A θ) - V.QR)
  set v := fro (Est.ΓL (Mask.xcp (P.inst V w.1 w.2).core S.A θ) - V.QL)
  rw [← hfR, ← hfL]
  nlinarith [sq_nonneg (u - Q.α * v)]

/-- **Annealed `L²` bound on `eχC`**: `E_{w,g} eχC² ≤ Cχ2 / n`. -/
theorem eχC_L2_ann [Nonempty ι] [Nonempty κ] {Q : Consts ι κ} (H : P.QHyps Q) (hA : S.A.Nonempty)
    (hV : P.Φ V = V) (m8L : Integrable (fun ξ => g0sq P.FL ξ ^ 8) P.PL)
    (m8R : Integrable (fun ς => g0sq P.FR ς ^ 8) P.PR) {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) :
    Integrable (fun q => Mask.eχC (P.inst V q.1.1 q.1.2).coords
        (Mask.Gcp (P.inst V q.1.1 q.1.2).core S.A (θs s q.2)) ^ 2) (P.PJ ι κ) ∧
      ∫ q, Mask.eχC (P.inst V q.1.1 q.1.2).coords
        (Mask.Gcp (P.inst V q.1.1 q.1.2).core S.A (θs s q.2)) ^ 2 ∂(P.PJ ι κ) ≤ P.Cχ2 V Q / nR := by
  have hL2 := fun i => P.order_L2_ann V H hA hV m8L m8R i hs
  have i3 : Integrable (fun q => ∑ a : K, ∑ b : K,
      (Mask.entC (P.inst V q.1.1 q.1.2).core S.A (3, a, b) (θs s q.2) - tgtV V (3, a, b)) ^ 2) (P.PJ ι κ) :=
    integrable_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => (hL2 (3, a, b)).1
  have i2 : Integrable (fun q => ∑ a : K, ∑ b : K,
      (Mask.entC (P.inst V q.1.1 q.1.2).core S.A (2, a, b) (θs s q.2) - tgtV V (2, a, b)) ^ 2) (P.PJ ι κ) :=
    integrable_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => (hL2 (2, a, b)).1
  have idom := (i3.const_mul 2).add (i2.const_mul (2 * Q.α ^ 2))
  have hc : Continuous fun q : ((ι → ΞL) × (κ → ΞR)) × (Fin (NC ι κ K + 1) → ℝ) =>
      Mask.eχC (P.inst V q.1.1 q.1.2).coords (Mask.Gcp (P.inst V q.1.1 q.1.2).core S.A (θs s q.2)) ^ 2 :=
    ((P.continuous_eχCJ V).comp (continuous_const.prodMk continuous_id)).pow 2
  have hi : Integrable (fun q => Mask.eχC (P.inst V q.1.1 q.1.2).coords
      (Mask.Gcp (P.inst V q.1.1 q.1.2).core S.A (θs s q.2)) ^ 2) (P.PJ ι κ) :=
    idom.mono' hc.aestronglyMeasurable (Filter.Eventually.of_forall fun q => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact P.eχC_sq_le V Q H q.1 (θs s q.2))
  refine ⟨hi, (integral_mono hi idom fun q => P.eχC_sq_le V Q H q.1 (θs s q.2)).trans ?_⟩
  change ∫ q, (2 * ∑ a : K, ∑ b : K,
        (Mask.entC (P.inst V q.1.1 q.1.2).core S.A (3, a, b) (θs s q.2) - tgtV V (3, a, b)) ^ 2 +
      2 * Q.α ^ 2 * ∑ a : K, ∑ b : K,
        (Mask.entC (P.inst V q.1.1 q.1.2).core S.A (2, a, b) (θs s q.2) - tgtV V (2, a, b)) ^ 2) ∂(P.PJ ι κ) ≤ _
  have eadd : ∫ q, (2 * ∑ a : K, ∑ b : K,
        (Mask.entC (P.inst V q.1.1 q.1.2).core S.A (3, a, b) (θs s q.2) - tgtV V (3, a, b)) ^ 2 +
      2 * Q.α ^ 2 * ∑ a : K, ∑ b : K,
        (Mask.entC (P.inst V q.1.1 q.1.2).core S.A (2, a, b) (θs s q.2) - tgtV V (2, a, b)) ^ 2) ∂(P.PJ ι κ) =
      2 * (∑ a : K, ∫ q, ∑ b : K,
        (Mask.entC (P.inst V q.1.1 q.1.2).core S.A (3, a, b) (θs s q.2) - tgtV V (3, a, b)) ^ 2 ∂(P.PJ ι κ)) +
      2 * Q.α ^ 2 * (∑ a : K, ∫ q, ∑ b : K,
        (Mask.entC (P.inst V q.1.1 q.1.2).core S.A (2, a, b) (θs s q.2) - tgtV V (2, a, b)) ^ 2 ∂(P.PJ ι κ)) := by
    rw [integral_add (i3.const_mul 2) (i2.const_mul _), integral_const_mul, integral_const_mul,
      integral_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => (hL2 (3, a, b)).1,
      integral_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => (hL2 (2, a, b)).1]
  rw [eadd]
  have s3 : ∑ a : K, ∫ q, ∑ b : K,
      (Mask.entC (P.inst V q.1.1 q.1.2).core S.A (3, a, b) (θs s q.2) - tgtV V (3, a, b)) ^ 2 ∂(P.PJ ι κ) ≤
      (∑ a : K, ∑ b : K, P.CL2 V Q (3, a, b)) / nR := by
    rw [Finset.sum_div]
    refine sum_le_sum fun a _ => ?_
    rw [integral_finsetSum _ fun b _ => (hL2 (3, a, b)).1, Finset.sum_div]
    exact sum_le_sum fun b _ => (hL2 (3, a, b)).2
  have s2 : ∑ a : K, ∫ q, ∑ b : K,
      (Mask.entC (P.inst V q.1.1 q.1.2).core S.A (2, a, b) (θs s q.2) - tgtV V (2, a, b)) ^ 2 ∂(P.PJ ι κ) ≤
      (∑ a : K, ∑ b : K, P.CL2 V Q (2, a, b)) / nR := by
    rw [Finset.sum_div]
    refine sum_le_sum fun a _ => ?_
    rw [integral_finsetSum _ fun b _ => (hL2 (2, a, b)).1, Finset.sum_div]
    exact sum_le_sum fun b _ => (hL2 (2, a, b)).2
  unfold Cχ2
  have hq : 0 ≤ 2 * Q.α ^ 2 := by positivity
  have := mul_le_mul_of_nonneg_left s2 hq
  linarith [show (2 * ∑ a : K, ∑ b : K, P.CL2 V Q (3, a, b) +
      2 * Q.α ^ 2 * ∑ a : K, ∑ b : K, P.CL2 V Q (2, a, b)) / nR =
      2 * ((∑ a : K, ∑ b : K, P.CL2 V Q (3, a, b)) / nR) +
      2 * Q.α ^ 2 * ((∑ a : K, ∑ b : K, P.CL2 V Q (2, a, b)) / nR) by ring]

/-- **Annealed `L²` bound on `eΔC`**: `E_{w,g} eΔC² ≤ CΔ2 / n`. -/
theorem eΔC_L2_ann [Nonempty ι] [Nonempty κ] {Q : Consts ι κ} (H : P.QHyps Q) (hA : S.A.Nonempty)
    (hV : P.Φ V = V) (m8L : Integrable (fun ξ => g0sq P.FL ξ ^ 8) P.PL)
    (m8R : Integrable (fun ς => g0sq P.FR ς ^ 8) P.PR) {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) :
    Integrable (fun q => Mask.eΔC (P.inst V q.1.1 q.1.2).coords
        (Mask.xcp (P.inst V q.1.1 q.1.2).core S.A (θs s q.2)) ^ 2) (P.PJ ι κ) ∧
      ∫ q, Mask.eΔC (P.inst V q.1.1 q.1.2).coords
        (Mask.xcp (P.inst V q.1.1 q.1.2).core S.A (θs s q.2)) ^ 2 ∂(P.PJ ι κ) ≤ P.CΔ2 V Q / nR := by
  have hL2 := fun i => P.order_L2_ann V H hA hV m8L m8R i hs
  have i1 : Integrable (fun q => ∑ a : K, ∑ b : K,
      (Mask.entC (P.inst V q.1.1 q.1.2).core S.A (1, a, b) (θs s q.2) - tgtV V (1, a, b)) ^ 2) (P.PJ ι κ) :=
    integrable_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => (hL2 (1, a, b)).1
  have i0 : Integrable (fun q => ∑ a : K, ∑ b : K,
      (Mask.entC (P.inst V q.1.1 q.1.2).core S.A (0, a, b) (θs s q.2) - tgtV V (0, a, b)) ^ 2) (P.PJ ι κ) :=
    integrable_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => (hL2 (0, a, b)).1
  have idom := (i1.const_mul 2).add (i0.const_mul (2 * Q.α ^ 2))
  have hc : Continuous fun q : ((ι → ΞL) × (κ → ΞR)) × (Fin (NC ι κ K + 1) → ℝ) =>
      Mask.eΔC (P.inst V q.1.1 q.1.2).coords (Mask.xcp (P.inst V q.1.1 q.1.2).core S.A (θs s q.2)) ^ 2 :=
    ((P.continuous_eΔCJ V).comp (continuous_const.prodMk continuous_id)).pow 2
  have hi : Integrable (fun q => Mask.eΔC (P.inst V q.1.1 q.1.2).coords
      (Mask.xcp (P.inst V q.1.1 q.1.2).core S.A (θs s q.2)) ^ 2) (P.PJ ι κ) :=
    idom.mono' hc.aestronglyMeasurable (Filter.Eventually.of_forall fun q => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact P.eΔC_sq_le V Q H q.1 (θs s q.2))
  refine ⟨hi, (integral_mono hi idom fun q => P.eΔC_sq_le V Q H q.1 (θs s q.2)).trans ?_⟩
  change ∫ q, (2 * ∑ a : K, ∑ b : K,
        (Mask.entC (P.inst V q.1.1 q.1.2).core S.A (1, a, b) (θs s q.2) - tgtV V (1, a, b)) ^ 2 +
      2 * Q.α ^ 2 * ∑ a : K, ∑ b : K,
        (Mask.entC (P.inst V q.1.1 q.1.2).core S.A (0, a, b) (θs s q.2) - tgtV V (0, a, b)) ^ 2) ∂(P.PJ ι κ) ≤ _
  have eadd : ∫ q, (2 * ∑ a : K, ∑ b : K,
        (Mask.entC (P.inst V q.1.1 q.1.2).core S.A (1, a, b) (θs s q.2) - tgtV V (1, a, b)) ^ 2 +
      2 * Q.α ^ 2 * ∑ a : K, ∑ b : K,
        (Mask.entC (P.inst V q.1.1 q.1.2).core S.A (0, a, b) (θs s q.2) - tgtV V (0, a, b)) ^ 2) ∂(P.PJ ι κ) =
      2 * (∑ a : K, ∫ q, ∑ b : K,
        (Mask.entC (P.inst V q.1.1 q.1.2).core S.A (1, a, b) (θs s q.2) - tgtV V (1, a, b)) ^ 2 ∂(P.PJ ι κ)) +
      2 * Q.α ^ 2 * (∑ a : K, ∫ q, ∑ b : K,
        (Mask.entC (P.inst V q.1.1 q.1.2).core S.A (0, a, b) (θs s q.2) - tgtV V (0, a, b)) ^ 2 ∂(P.PJ ι κ)) := by
    rw [integral_add (i1.const_mul 2) (i0.const_mul _), integral_const_mul, integral_const_mul,
      integral_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => (hL2 (1, a, b)).1,
      integral_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => (hL2 (0, a, b)).1]
  rw [eadd]
  have s1 : ∑ a : K, ∫ q, ∑ b : K,
      (Mask.entC (P.inst V q.1.1 q.1.2).core S.A (1, a, b) (θs s q.2) - tgtV V (1, a, b)) ^ 2 ∂(P.PJ ι κ) ≤
      (∑ a : K, ∑ b : K, P.CL2 V Q (1, a, b)) / nR := by
    rw [Finset.sum_div]
    refine sum_le_sum fun a _ => ?_
    rw [integral_finsetSum _ fun b _ => (hL2 (1, a, b)).1, Finset.sum_div]
    exact sum_le_sum fun b _ => (hL2 (1, a, b)).2
  have s0 : ∑ a : K, ∫ q, ∑ b : K,
      (Mask.entC (P.inst V q.1.1 q.1.2).core S.A (0, a, b) (θs s q.2) - tgtV V (0, a, b)) ^ 2 ∂(P.PJ ι κ) ≤
      (∑ a : K, ∑ b : K, P.CL2 V Q (0, a, b)) / nR := by
    rw [Finset.sum_div]
    refine sum_le_sum fun a _ => ?_
    rw [integral_finsetSum _ fun b _ => (hL2 (0, a, b)).1, Finset.sum_div]
    exact sum_le_sum fun b _ => (hL2 (0, a, b)).2
  unfold CΔ2
  have hq : 0 ≤ 2 * Q.α ^ 2 := by positivity
  have := mul_le_mul_of_nonneg_left s0 hq
  linarith [show (2 * ∑ a : K, ∑ b : K, P.CL2 V Q (1, a, b) +
      2 * Q.α ^ 2 * ∑ a : K, ∑ b : K, P.CL2 V Q (0, a, b)) / nR =
      2 * ((∑ a : K, ∑ b : K, P.CL2 V Q (1, a, b)) / nR) +
      2 * Q.α ^ 2 * ((∑ a : K, ∑ b : K, P.CL2 V Q (0, a, b)) / nR) by ring]

/-! ### Annealed `L²` bound on `W · eΔC` (`E_{w,g}[(W · eΔC)²] ≤ C_WB / n`) -/

/-- Crude constant `A_WB` such that `(W · eΔC)² ≤ A_WB · W⁸` pointwise. -/
noncomputable def AWB (Q : Consts ι κ) : ℝ :=
  16 * (1 + Q.α) ^ 4 * kR ^ 2 +
    4 * (∑ a : K, ∑ b : K, tgtV V (1, a, b) ^ 2 + Q.α ^ 2 * ∑ a : K, ∑ b : K, tgtV V (0, a, b) ^ 2)

lemma AWB_nonneg (Q : Consts ι κ) : 0 ≤ AWB (K := K) V Q := by
  have h1 : 0 ≤ ∑ a : K, ∑ b : K, tgtV V (1, a, b) ^ 2 :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  have h2 : 0 ≤ ∑ a : K, ∑ b : K, tgtV V (0, a, b) ^ 2 :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  unfold AWB; positivity

/-- Pointwise bound `(W · eΔC)² ≤ A_WB · W⁸`. -/
lemma WeΔC_sq_le {Q : Consts ι κ} (H : P.QHyps Q) (w : (ι → ΞL) × (κ → ΞR)) (θ : Frozen.Par (NC ι κ K)) :
    (Mask.Wt (P.inst V w.1 w.2).core θ *
        Mask.eΔC (P.inst V w.1 w.2).coords (Mask.xcp (P.inst V w.1 w.2).core S.A θ)) ^ 2 ≤
      AWB (K := K) V Q * Mask.Wt (P.inst V w.1 w.2).core θ ^ 8 := by
  set m := (P.inst V w.1 w.2).core
  set W := Mask.Wt m θ
  have hB := (P.inst V w.1 w.2).bhyps H.h3 H.h4 H.hQ
  have hW1 : 1 ≤ W := Mask.one_le_Wt hB θ
  have hW0 : 0 ≤ W := zero_le_one.trans hW1
  have hα := Q.hα
  have hent : ∀ i, (Mask.entC m S.A i θ - tgtV V i) ^ 2 ≤ 8 * (1 + Q.α) ^ 2 * W ^ 4 + 2 * tgtV V i ^ 2 := fun i => by
    have h : |Mask.entC m S.A i θ| ≤ 2 * (1 + Q.α) * W ^ 2 := (P.inst V w.1 w.2).abs_entC_le Q i θ
    have h2 : Mask.entC m S.A i θ ^ 2 ≤ 4 * (1 + Q.α) ^ 2 * W ^ 4 := by
      have := sq_abs (Mask.entC m S.A i θ)
      have h0 := abs_nonneg (Mask.entC m S.A i θ)
      nlinarith [mul_le_mul h h h0 (h0.trans h)]
    nlinarith [sq_nonneg (Mask.entC m S.A i θ + tgtV V i)]
  have hs1 : ∑ a : K, ∑ b : K, (Mask.entC m S.A (1, a, b) θ - tgtV V (1, a, b)) ^ 2 ≤
      kR ^ 2 * (8 * (1 + Q.α) ^ 2 * W ^ 4) + 2 * ∑ a : K, ∑ b : K, tgtV V (1, a, b) ^ 2 := by
    calc _ ≤ ∑ a : K, ∑ b : K, (8 * (1 + Q.α) ^ 2 * W ^ 4 + 2 * tgtV V (1, a, b) ^ 2) :=
          sum_le_sum fun a _ => sum_le_sum fun b _ => hent (1, a, b)
      _ = _ := by
          simp only [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, ← mul_sum]; ring
  have hs0 : ∑ a : K, ∑ b : K, (Mask.entC m S.A (0, a, b) θ - tgtV V (0, a, b)) ^ 2 ≤
      kR ^ 2 * (8 * (1 + Q.α) ^ 2 * W ^ 4) + 2 * ∑ a : K, ∑ b : K, tgtV V (0, a, b) ^ 2 := by
    calc _ ≤ ∑ a : K, ∑ b : K, (8 * (1 + Q.α) ^ 2 * W ^ 4 + 2 * tgtV V (0, a, b) ^ 2) :=
          sum_le_sum fun a _ => sum_le_sum fun b _ => hent (0, a, b)
      _ = _ := by
          simp only [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, ← mul_sum]; ring
  have heΔ : Mask.eΔC (P.inst V w.1 w.2).coords (Mask.xcp m S.A θ) ^ 2 ≤
      16 * (1 + Q.α) ^ 4 * kR ^ 2 * W ^ 4 +
        4 * (∑ a : K, ∑ b : K, tgtV V (1, a, b) ^ 2 + Q.α ^ 2 * ∑ a : K, ∑ b : K, tgtV V (0, a, b) ^ 2) := by
    have h0 := P.eΔC_sq_le V Q H w θ
    have hα2 : 1 + Q.α ^ 2 ≤ (1 + Q.α) ^ 2 := by nlinarith
    have hnn : 0 ≤ 16 * (1 + Q.α) ^ 2 * kR ^ 2 * W ^ 4 := by positivity
    have hmul := mul_le_mul_of_nonneg_right hα2 hnn
    have hs0' := mul_le_mul_of_nonneg_left hs0 (by positivity : (0:ℝ) ≤ 2 * Q.α ^ 2)
    nlinarith
  have hW6 : W ^ 2 * W ^ 4 ≤ W ^ 8 := by
    rw [show W ^ 2 * W ^ 4 = W ^ 6 by ring]
    exact pow_le_pow_right₀ hW1 (by norm_num)
  have hW2 : W ^ 2 ≤ W ^ 8 := pow_le_pow_right₀ hW1 (by norm_num)
  have hT1 : 0 ≤ 16 * (1 + Q.α) ^ 4 * kR ^ 2 := by positivity
  have hT2 : 0 ≤ 4 * (∑ a : K, ∑ b : K, tgtV V (1, a, b) ^ 2 +
      Q.α ^ 2 * ∑ a : K, ∑ b : K, tgtV V (0, a, b) ^ 2) := by
    have : 0 ≤ ∑ a : K, ∑ b : K, tgtV V (1, a, b) ^ 2 := sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
    have : 0 ≤ ∑ a : K, ∑ b : K, tgtV V (0, a, b) ^ 2 := sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
    positivity
  rw [mul_pow]
  have hmul := mul_le_mul_of_nonneg_left heΔ (sq_nonneg W)
  have hmul' : W ^ 2 * Mask.eΔC (P.inst V w.1 w.2).coords (Mask.xcp m S.A θ) ^ 2 ≤
      (16 * (1 + Q.α) ^ 4 * kR ^ 2) * (W ^ 2 * W ^ 4) +
        (4 * (∑ a : K, ∑ b : K, tgtV V (1, a, b) ^ 2 + Q.α ^ 2 * ∑ a : K, ∑ b : K, tgtV V (0, a, b) ^ 2)) * W ^ 2 := by
    linarith [show W ^ 2 * (16 * (1 + Q.α) ^ 4 * kR ^ 2 * W ^ 4 +
        4 * (∑ a : K, ∑ b : K, tgtV V (1, a, b) ^ 2 + Q.α ^ 2 * ∑ a : K, ∑ b : K, tgtV V (0, a, b) ^ 2)) =
        (16 * (1 + Q.α) ^ 4 * kR ^ 2) * (W ^ 2 * W ^ 4) +
        (4 * (∑ a : K, ∑ b : K, tgtV V (1, a, b) ^ 2 + Q.α ^ 2 * ∑ a : K, ∑ b : K, tgtV V (0, a, b) ^ 2)) * W ^ 2 by ring]
  unfold AWB
  nlinarith [mul_le_mul_of_nonneg_left hW6 hT1, mul_le_mul_of_nonneg_left hW2 hT2]

/-- Crude bound `E_g[(W · eΔC)²] ≤ A_WB · M_w(1)` for every row input `w`. -/
lemma WeΔC_crude {Q : Consts ι κ} (H : P.QHyps Q) (w : (ι → ΞL) × (κ → ΞR)) {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) :
    ∫ g, (Mask.Wt (P.inst V w.1 w.2).core (θs s g) *
        Mask.eΔC (P.inst V w.1 w.2).coords (Mask.xcp (P.inst V w.1 w.2).core S.A (θs s g))) ^ 2
        ∂(gaussPi (NC ι κ K + 1)) ≤ AWB (K := K) V Q * P.Mw V 1 w := by
  set m := (P.inst V w.1 w.2).core
  set γ := gaussPi (NC ι κ K + 1)
  have iW8 : Integrable (fun g => Mask.Wt m (θs s g) ^ 8) γ :=
    (Mask.pg_Wt_s m s 8).integrable (Mask.continuous_Wt_s m s 8).aestronglyMeasurable
  have hc : Continuous fun g => (Mask.Wt m (θs s g) *
      Mask.eΔC (P.inst V w.1 w.2).coords (Mask.xcp m S.A (θs s g))) ^ 2 :=
    (((Mask.continuous_Wt m).comp (Frozen.Core.continuous_th _ _)).mul
      ((Mask.continuous_eΔC (P.inst V w.1 w.2).coords).comp (Frozen.Core.continuous_th _ _))).pow 2
  have hi : Integrable (fun g => (Mask.Wt m (θs s g) *
      Mask.eΔC (P.inst V w.1 w.2).coords (Mask.xcp m S.A (θs s g))) ^ 2) γ :=
    (iW8.const_mul (AWB (K := K) V Q)).mono' hc.aestronglyMeasurable (Filter.Eventually.of_forall fun g => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact P.WeΔC_sq_le V H w (θs s g))
  refine (integral_mono hi (iW8.const_mul (AWB (K := K) V Q)) fun g => P.WeΔC_sq_le V H w (θs s g)).trans ?_
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left (P.moments_w V H.hα w 1 hs) (AWB_nonneg (K := K) V Q)

/-- On `E₁`: `E_g[(W · eΔC)²] ≤ √(Mo 1) · √a · (√c + 2(e^{K₁}+1)² (n δ² + 1)) / n`. -/
lemma WeΔC_good {Q : Consts ι κ} (H : P.QHyps Q) (hA : S.A.Nonempty) (hV : P.Φ V = V)
    {w : (ι → ΞL) × (κ → ΞR)} (hw : P.E1 w) {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) :
    ∫ g, (Mask.Wt (P.inst V w.1 w.2).core (θs s g) *
        Mask.eΔC (P.inst V w.1 w.2).coords (Mask.xcp (P.inst V w.1 w.2).core S.A (θs s g))) ^ 2
        ∂(gaussPi (NC ι κ K + 1)) ≤
      Real.sqrt (P.Mo V 1) * Real.sqrt (64 * kR ^ 4 * (1 + Q.α ^ 4)) *
        (Real.sqrt (18 * (((4 * Q.α + P.G0 V) * Q.φ₁ ^ 2) ^ 2 * P.MoR V 1 2)) / nR +
          2 * (Real.exp (P.Ko V Q 1) + 1) ^ 2 * (P.δw V w ^ 2 + nR⁻¹)) := by
  set m := (P.inst V w.1 w.2).core
  set C := (P.inst V w.1 w.2).coords
  set γ := gaussPi (NC ι κ K + 1)
  have hn := nR_pos Q
  have hs0 := Q.s_pos
  have hB := (P.inst V w.1 w.2).bhyps H.h3 H.h4 H.hQ
  have hW4 := P.moment4_E1 V H.hα hw hs
  have hW8 := P.moments_E1 V H.hα hw (r := 2) (by norm_num) hs
  have hβ : ‖Mask.βC C s‖ ≤ P.Ebw V Q w * Q.s⁻¹ := by
    have h := P.beta_E1 V H hA hV hw hs
    have : (0 : ℝ) ≤ Q.s⁻¹ := inv_nonneg.2 hs0.le
    linarith
  have he4 := Mask.eΔC_four hB hs hW8 hβ
  have hK : Mask.KΦC C Q = (4 * Q.α + P.G0 V) * Q.φ₁ ^ 2 := by
    unfold Mask.KΦC; rw [P.G0C_inst H.hα]
  rw [hK] at he4
  have hMo0 : 0 ≤ P.Mo V 1 :=
    (integral_nonneg fun g => pow_nonneg (zero_le_one.trans (Mask.one_le_Wt hB _)) 4).trans hW4
  have hM80 : 0 ≤ P.MoR V 1 2 :=
    (integral_nonneg fun g => pow_nonneg (zero_le_one.trans (Mask.one_le_Wt hB _)) 8).trans hW8
  set a := 64 * kR ^ 4 * (1 + Q.α ^ 4)
  set c := 18 * (((4 * Q.α + P.G0 V) * Q.φ₁ ^ 2) ^ 2 * P.MoR V 1 2)
  have ha0 : 0 ≤ a := by positivity
  have hc0 : 0 ≤ c := by positivity
  have hEb0 := P.Ebw_nonneg V Q w
  have hcΔ0 : 0 ≤ Mask.cΔ4 Q K ((4 * Q.α + P.G0 V) * Q.φ₁ ^ 2) (P.MoR V 1 2) (P.Ebw V Q w) / nR ^ 2 := by
    unfold Mask.cΔ4; positivity
  -- Cauchy–Schwarz in `g`
  have cW2 : Continuous fun g => Mask.Wt m (θs s g) ^ 2 := Mask.continuous_Wt_s m s 2
  have ce2 : Continuous fun g => Mask.eΔC C (Mask.xcp m S.A (θs s g)) ^ 2 :=
    ((Mask.continuous_eΔC C).comp (Frozen.Core.continuous_th _ _)).pow 2
  have iW4 : Integrable (fun g => (Mask.Wt m (θs s g) ^ 2) ^ 2) γ := by
    have h := (Mask.pg_Wt_s m s 4).integrable (Mask.continuous_Wt_s m s 4).aestronglyMeasurable
    exact h.congr (Filter.Eventually.of_forall fun g => by ring)
  have ie4 : Integrable (fun g => (Mask.eΔC C (Mask.xcp m S.A (θs s g)) ^ 2) ^ 2) γ := by
    have pg : PolyGrowth fun g => Mask.eΔC C (Mask.xcp m S.A (θs s g)) ^ 4 :=
      ((Mask.pgP_eΔC C).comp (Frozen.Core.norm_th_le _ _)).pow 4
    have c4 : Continuous fun g => Mask.eΔC C (Mask.xcp m S.A (θs s g)) ^ 4 :=
      ((Mask.continuous_eΔC C).comp (Frozen.Core.continuous_th _ _)).pow 4
    exact (pg.integrable c4.aestronglyMeasurable).congr (Filter.Eventually.of_forall fun g => by ring)
  have hcs := Annealed.cs_int cW2.aestronglyMeasurable ce2.aestronglyMeasurable
    (fun _ => sq_nonneg _) (fun _ => sq_nonneg _) iW4 ie4 (Real.sqrt_nonneg (P.Mo V 1))
    (Real.sqrt_nonneg _)
    (by
      have e : ∀ g, (Mask.Wt m (θs s g) ^ 2) ^ 2 = Mask.Wt m (θs s g) ^ 4 := fun _ => by ring
      rw [integral_congr_ae (Filter.Eventually.of_forall e), Real.sq_sqrt hMo0]; exact hW4)
    (by
      have e : ∀ g, (Mask.eΔC C (Mask.xcp m S.A (θs s g)) ^ 2) ^ 2 =
          Mask.eΔC C (Mask.xcp m S.A (θs s g)) ^ 4 := fun _ => by ring
      rw [integral_congr_ae (Filter.Eventually.of_forall e), Real.sq_sqrt hcΔ0]; exact he4)
  have hmul : ∀ g, (Mask.Wt m (θs s g) * Mask.eΔC C (Mask.xcp m S.A (θs s g))) ^ 2 =
      Mask.Wt m (θs s g) ^ 2 * Mask.eΔC C (Mask.xcp m S.A (θs s g)) ^ 2 := fun g => mul_pow _ _ 2
  refine (le_of_eq (integral_congr_ae (Filter.Eventually.of_forall hmul))).trans (hcs.2.trans ?_)
  have hsqrt_le : Real.sqrt (Mask.cΔ4 Q K ((4 * Q.α + P.G0 V) * Q.φ₁ ^ 2) (P.MoR V 1 2) (P.Ebw V Q w) / nR ^ 2) ≤
      Real.sqrt a * (Real.sqrt c / nR + P.Ebw V Q w ^ 2 / nR) := by
    have e1 : Mask.cΔ4 Q K ((4 * Q.α + P.G0 V) * Q.φ₁ ^ 2) (P.MoR V 1 2) (P.Ebw V Q w) / nR ^ 2 =
        a * (c + P.Ebw V Q w ^ 4) / nR ^ 2 := rfl
    rw [e1, Real.sqrt_div (by positivity), Real.sqrt_sq hn.le, Real.sqrt_mul ha0]
    have hsub : Real.sqrt (c + P.Ebw V Q w ^ 4) ≤ Real.sqrt c + P.Ebw V Q w ^ 2 := by
      rw [← Real.sqrt_sq (by positivity : (0:ℝ) ≤ Real.sqrt c + P.Ebw V Q w ^ 2)]
      refine Real.sqrt_le_sqrt ?_
      have h1 : (Real.sqrt c + P.Ebw V Q w ^ 2) ^ 2 =
          Real.sqrt c ^ 2 + 2 * Real.sqrt c * P.Ebw V Q w ^ 2 + P.Ebw V Q w ^ 4 := by ring
      rw [h1, Real.sq_sqrt hc0]
      nlinarith [mul_nonneg (Real.sqrt_nonneg c) (sq_nonneg (P.Ebw V Q w))]
    have hdiv := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsub (Real.sqrt_nonneg a)) hn.le
    refine hdiv.trans (le_of_eq ?_); ring
  have hEb2 : P.Ebw V Q w ^ 2 / nR ≤ 2 * (Real.exp (P.Ko V Q 1) + 1) ^ 2 * (P.δw V w ^ 2 + nR⁻¹) := by
    unfold Ebw
    have hsq : (Q.s * P.δw V w + 1) ^ 2 ≤ 2 * (Q.s ^ 2 * P.δw V w ^ 2 + 1) := by
      nlinarith [sq_nonneg (Q.s * P.δw V w - 1)]
    rw [Q.s_sq] at hsq
    rw [mul_pow]
    have h1 := mul_le_mul_of_nonneg_right hsq (sq_nonneg (Real.exp (P.Ko V Q 1) + 1))
    have h2 := div_le_div_of_nonneg_right h1 hn.le
    refine h2.trans (le_of_eq ?_); field_simp
  have hstep : Real.sqrt (Mask.cΔ4 Q K ((4 * Q.α + P.G0 V) * Q.φ₁ ^ 2) (P.MoR V 1 2) (P.Ebw V Q w) / nR ^ 2) ≤
      Real.sqrt a * (Real.sqrt c / nR + 2 * (Real.exp (P.Ko V Q 1) + 1) ^ 2 * (P.δw V w ^ 2 + nR⁻¹)) :=
    hsqrt_le.trans (mul_le_mul_of_nonneg_left (by linarith) (Real.sqrt_nonneg a))
  have hfin := mul_le_mul_of_nonneg_left hstep (Real.sqrt_nonneg (P.Mo V 1))
  refine hfin.trans (le_of_eq ?_); ring

/-- `∫ (A_WB · M_w(1))²` bound. -/
noncomputable def DWB (Q : Consts ι κ) : ℝ :=
  AWB (K := K) V Q ^ 2 * (2 * P.aM V 1 ^ 2 + 2 * bM 1 ^ 2 * 2 ^ 16 *
    ((∫ ξ, g0sq P.FL ξ ^ 16 ∂P.PL) + Q.α⁻¹ ^ 16 * ∫ ς, g0sq P.FR ς ^ 16 ∂P.PR))

/-- **The constant of `WeΔC_L2_ann`.** Independent of `n` and `s`. -/
noncomputable def CWB (Q : Consts ι κ) : ℝ :=
  Real.sqrt (P.Mo V 1) * Real.sqrt (64 * kR ^ 4 * (1 + Q.α ^ 4)) *
    (Real.sqrt (18 * (((4 * Q.α + P.G0 V) * Q.φ₁ ^ 2) ^ 2 * P.MoR V 1 2)) +
      2 * (Real.exp (P.Ko V Q 1) + 1) ^ 2 * (2 * (vS2 P.FL P.PL V.QR (-V.χR) +
        Q.α * vS2 P.FR P.PR (P.α • V.QL) (-(P.α • V.χL))) + 1)) +
    Real.sqrt (3 * ((∫ x, (g0sq P.FL x - ∫ y, g0sq P.FL y ∂P.PL) ^ 4 ∂P.PL) +
      Q.α ^ 2 * ∫ x, (g0sq P.FR x - ∫ y, g0sq P.FR y ∂P.PR) ^ 4 ∂P.PR)) * Real.sqrt (P.DWB V Q)

/-- **Annealed `L²` bound on `W · eΔC`**: `E_{w,g}[(W · eΔC)²] ≤ CWB / n`, for every `s ∈ [0, 1]`. -/
theorem WeΔC_L2_ann [Nonempty ι] [Nonempty κ] {Q : Consts ι κ} (H : P.QHyps Q) (hA : S.A.Nonempty)
    (hV : P.Φ V = V) (m16L : Integrable (fun ξ => g0sq P.FL ξ ^ 16) P.PL)
    (m16R : Integrable (fun ς => g0sq P.FR ς ^ 16) P.PR) {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) :
    Integrable (fun q => (Mask.Wt (P.inst V q.1.1 q.1.2).core (θs s q.2) *
        Mask.eΔC (P.inst V q.1.1 q.1.2).coords (Mask.xcp (P.inst V q.1.1 q.1.2).core S.A (θs s q.2))) ^ 2)
        (P.PJ ι κ) ∧
      ∫ q, (Mask.Wt (P.inst V q.1.1 q.1.2).core (θs s q.2) *
        Mask.eΔC (P.inst V q.1.1 q.1.2).coords (Mask.xcp (P.inst V q.1.1 q.1.2).core S.A (θs s q.2))) ^ 2
        ∂(P.PJ ι κ) ≤ P.CWB V Q / nR := by
  have := P.pL; have := P.pR
  have hn := nR_pos Q; have hp := pR_pos Q; have hα := Q.hα
  have hpn : pR = nR / Q.α := by rw [← np_ratio Q]; field_simp
  set μL := Measure.pi fun _ : ι => P.PL
  set μR := Measure.pi fun _ : κ => P.PR
  set μW := μL.prod μR
  set γ := gaussPi (NC ι κ K + 1)
  set f : ((ι → ΞL) × (κ → ΞR)) × (Fin (NC ι κ K + 1) → ℝ) → ℝ := fun q =>
    (Mask.Wt (P.inst V q.1.1 q.1.2).core (θs s q.2) *
      Mask.eΔC (P.inst V q.1.1 q.1.2).coords (Mask.xcp (P.inst V q.1.1 q.1.2).core S.A (θs s q.2))) ^ 2
  have hfc : Continuous f := (((P.continuous_WtJ V).comp (continuous_const.prodMk continuous_id)).mul
    ((P.continuous_eΔCJ V).comp (continuous_const.prodMk continuous_id))).pow 2
  -- row moments
  have g0L : ∀ ξ, 0 ≤ g0sq P.FL ξ := fun _ => sq_nonneg _
  have g0R : ∀ ς, 0 ≤ g0sq P.FR ς := fun _ => sq_nonneg _
  have cL := (continuous_g0sq P.FL).aestronglyMeasurable (μ := P.PL)
  have cR := (continuous_g0sq P.FR).aestronglyMeasurable (μ := P.PR)
  have mL : MemLp (g0sq P.FL) 2 P.PL := memLp_two_of_pow cL g0L (by norm_num) m16L
  have mR : MemLp (g0sq P.FR) 2 P.PR := memLp_two_of_pow cR g0R (by norm_num) m16R
  have mL4 : MemLp (g0sq P.FL) 4 P.PL := memLp_four_of cL (integrable_pow_of_le cL g0L (by norm_num) m16L)
  have mR4 : MemLp (g0sq P.FR) 4 P.PR := memLp_four_of cR (integrable_pow_of_le cR g0R (by norm_num) m16R)
  -- crude bound `B(w) = AWB * Mw 1 w` in `L²`
  set B : (ι → ΞL) × (κ → ΞR) → ℝ := fun w => AWB (K := K) V Q * P.Mw V 1 w
  have hBc : Continuous B := continuous_const.mul (P.continuous_Mw V 1)
  have hB0 : ∀ w, 0 ≤ B w := fun w => mul_nonneg (AWB_nonneg (K := K) V Q) (P.Mw_nonneg V H 1 w)
  have iDL : Integrable (fun ξ : ι → ΞL => nR⁻¹ * ∑ i, g0sq P.FL (ξ i) ^ 16) μL := by
    have mp : ∀ i, MeasurePreserving (Function.eval i) μL P.PL := fun i => measurePreserving_eval _ i
    exact (integrable_finsetSum _ fun i _ => ((mp i).integrable_comp m16L.aestronglyMeasurable).2 m16L).const_mul _
  have iDR : Integrable (fun ς : κ → ΞR => pR⁻¹ * ∑ j, g0sq P.FR (ς j) ^ 16) μR := by
    have mp : ∀ j, MeasurePreserving (Function.eval j) μR P.PR := fun j => measurePreserving_eval _ j
    exact (integrable_finsetSum _ fun j _ => ((mp j).integrable_comp m16R.aestronglyMeasurable).2 m16R).const_mul _
  obtain ⟨jL, eL⟩ := int_comp_eval_fst μL μR iDL
  obtain ⟨jR, eR⟩ := int_comp_eval_snd μL μR iDR
  set fL16 : (ι → ΞL) × (κ → ΞR) → ℝ := fun w => nR⁻¹ * ∑ i, g0sq P.FL (w.1 i) ^ 16
  set fR16 : (ι → ΞL) × (κ → ΞR) → ℝ := fun w => pR⁻¹ * ∑ j, g0sq P.FR (w.2 j) ^ 16
  set D : (ι → ΞL) × (κ → ΞR) → ℝ := fun w =>
    AWB (K := K) V Q ^ 2 * (2 * P.aM V 1 ^ 2 + 2 * bM 1 ^ 2 * 2 ^ 16 * (fL16 w + Q.α⁻¹ ^ 16 * fR16 w))
  have iD1 : Integrable (fun w => fL16 w + Q.α⁻¹ ^ 16 * fR16 w) μW := jL.add (jR.const_mul _)
  have iD2 : Integrable (fun w => 2 * bM 1 ^ 2 * 2 ^ 16 * (fL16 w + Q.α⁻¹ ^ 16 * fR16 w)) μW := iD1.const_mul _
  have iD3 : Integrable (fun w => 2 * P.aM V 1 ^ 2 + 2 * bM 1 ^ 2 * 2 ^ 16 * (fL16 w + Q.α⁻¹ ^ 16 * fR16 w)) μW :=
    (integrable_const _).add iD2
  have iD : Integrable D μW := iD3.const_mul _
  have eD : ∫ w, D w ∂μW = P.DWB V Q := by
    simp only [D]
    rw [integral_const_mul (AWB (K := K) V Q ^ 2), integral_add (integrable_const _) iD2,
      integral_const_mul (2 * bM 1 ^ 2 * 2 ^ 16), integral_add jL (jR.const_mul _),
      integral_const_mul (Q.α⁻¹ ^ 16)]
    simp only [fL16, fR16]
    rw [eL, eR, int_avg (τ := ι) P.PL m16L, int_avg (τ := κ) P.PR m16R]
    simp only [DWB, probReal_univ, integral_const, smul_eq_mul, one_mul]
  have hBsq : ∀ w, B w ^ 2 ≤ D w := fun w => by
    have hM0 := P.Mw_nonneg V H 1 w
    have hM := P.Mw_le V (Q := Q) 1 w
    have hc := P.c0w_pow_le V (Q := Q) 16 w
    have e16 : (P.c0w V w ^ 16) ^ 2 = P.c0w V w ^ (2 * 16) := by ring
    have hM2 : P.Mw V 1 w ^ 2 ≤ 2 * P.aM V 1 ^ 2 + 2 * bM 1 ^ 2 * (P.c0w V w ^ 16) ^ 2 := by
      have h := pow_le_pow_left₀ hM0 hM 2
      have hsq : (P.aM V 1 + bM 1 * P.c0w V w ^ (8 * (1 + 1))) ^ 2 ≤
          2 * P.aM V 1 ^ 2 + 2 * (bM 1 * P.c0w V w ^ (8 * (1 + 1))) ^ 2 := by
        nlinarith [sq_nonneg (P.aM V 1 - bM 1 * P.c0w V w ^ (8 * (1 + 1)))]
      have h2 := h.trans hsq
      rw [show (8 * (1 + 1) : ℕ) = 16 from rfl, mul_pow] at h2
      linarith
    have hc2 : (P.c0w V w ^ 16) ^ 2 ≤ 2 ^ 16 * (fL16 w + Q.α⁻¹ ^ 16 * fR16 w) := by
      rw [e16]; exact hc
    have h3 : P.Mw V 1 w ^ 2 ≤ 2 * P.aM V 1 ^ 2 + 2 * bM 1 ^ 2 * 2 ^ 16 * (fL16 w + Q.α⁻¹ ^ 16 * fR16 w) := by
      have := mul_le_mul_of_nonneg_left hc2 (by positivity : (0:ℝ) ≤ 2 * bM 1 ^ 2)
      linarith
    simp only [B, D, mul_pow]
    exact mul_le_mul_of_nonneg_left h3 (sq_nonneg _)
  have hB2 : MemLp B 2 μW :=
    (memLp_two_iff_integrable_sq hBc.aestronglyMeasurable).2 (iD.mono' (hBc.pow 2).aestronglyMeasurable
      (Filter.Eventually.of_forall fun w => by rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hBsq w))
  have hBi : Integrable B μW := hB2.integrable (by norm_num)
  have hBB : ∫ w, B w ^ 2 ∂μW ≤ P.DWB V Q := by
    rw [← eD]
    exact integral_mono ((memLp_two_iff_integrable_sq hBc.aestronglyMeasurable).1 hB2) iD hBsq
  -- integrability of `f` on the product space
  have hfi : Integrable f (P.PJ ι κ) := by
    refine (integrable_prod_iff hfc.aestronglyMeasurable).2 ⟨Filter.Eventually.of_forall fun w => ?_, ?_⟩
    · have iW8 : Integrable (fun g => Mask.Wt (P.inst V w.1 w.2).core (θs s g) ^ 8) γ :=
        (Mask.pg_Wt_s (P.inst V w.1 w.2).core s 8).integrable
          (Mask.continuous_Wt_s (P.inst V w.1 w.2).core s 8).aestronglyMeasurable
      exact (iW8.const_mul (AWB (K := K) V Q)).mono'
        (hfc.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
        (Filter.Eventually.of_forall fun g => by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
          exact P.WeΔC_sq_le V H w (θs s g))
    · refine hBi.mono' hfc.norm.aestronglyMeasurable.integral_prod_right' (Filter.Eventually.of_forall fun w => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun g => norm_nonneg _)]
      have e1 : ∀ g, ‖f (w, g)‖ = f (w, g) := fun g => by rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      simp_rw [e1]
      exact P.WeΔC_crude V H w hs
  refine ⟨hfi, ?_⟩
  -- `E δ² ≤ 2 (vS2_L + α vS2_R) / n`
  obtain ⟨dL, dL'⟩ := int_devSum_sq (σ := ι) P.FL P.PL V.QR (-V.χR) V.sokL mL
  obtain ⟨dR, dR'⟩ := int_devSum_sq (σ := κ) P.FR P.PR (P.α • V.QL) (-(P.α • V.χL)) (V.sokR P.α) mR
  obtain ⟨k1, k1'⟩ := int_comp_eval_fst μL μR dL
  obtain ⟨k2, k2'⟩ := int_comp_eval_snd μL μR dR
  have hδm : AEStronglyMeasurable (P.δw V) μW := by
    have aL := (int_devSum (σ := ι) P.FL P.PL V.QR (-V.χR) V.sokL mL).1
    have aR := (int_devSum (σ := κ) P.FR P.PR (P.α • V.QL) (-(P.α • V.χL)) (V.sokR P.α) mR).1
    exact (int_comp_eval_fst μL μR aL).1.aestronglyMeasurable.add (int_comp_eval_snd μL μR aR).1.aestronglyMeasurable
  have hδ2i : Integrable (fun w => P.δw V w ^ 2) μW := by
    have h2 : Integrable (fun w => 2 * devSum P.FL P.PL V.QR (-V.χR) w.1 ^ 2 +
        2 * devSum P.FR P.PR (P.α • V.QL) (-(P.α • V.χL)) w.2 ^ 2) μW := (k1.const_mul 2).add (k2.const_mul 2)
    exact h2.mono' (hδm.pow 2) (Filter.Eventually.of_forall fun w => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      unfold δw
      nlinarith [sq_nonneg (devSum P.FL P.PL V.QR (-V.χR) w.1 - devSum P.FR P.PR (P.α • V.QL) (-(P.α • V.χL)) w.2)])
  have hδ2 : ∫ w, P.δw V w ^ 2 ∂μW ≤
      2 * (vS2 P.FL P.PL V.QR (-V.χR) + Q.α * vS2 P.FR P.PR (P.α • V.QL) (-(P.α • V.χL))) / nR := by
    have h2 : Integrable (fun w => 2 * devSum P.FL P.PL V.QR (-V.χR) w.1 ^ 2 +
        2 * devSum P.FR P.PR (P.α • V.QL) (-(P.α • V.χL)) w.2 ^ 2) μW := (k1.const_mul 2).add (k2.const_mul 2)
    refine (integral_mono hδ2i h2 fun w => by
      unfold δw
      nlinarith [sq_nonneg (devSum P.FL P.PL V.QR (-V.χR) w.1 -
        devSum P.FR P.PR (P.α • V.QL) (-(P.α • V.χL)) w.2)]).trans ?_
    rw [integral_add (k1.const_mul 2) (k2.const_mul 2), integral_const_mul, integral_const_mul, k1', k2']
    have a2 : vS2 P.FR P.PR (P.α • V.QL) (-(P.α • V.χL)) / pR =
        Q.α * vS2 P.FR P.PR (P.α • V.QL) (-(P.α • V.χL)) / nR := by rw [hpn]; field_simp
    have hR' := dR'.trans_eq a2
    have e : 2 * (vS2 P.FL P.PL V.QR (-V.χR) / nR) +
        2 * (Q.α * vS2 P.FR P.PR (P.α • V.QL) (-(P.α • V.χL)) / nR) =
        2 * (vS2 P.FL P.PL V.QR (-V.χR) + Q.α * vS2 P.FR P.PR (P.α • V.QL) (-(P.α • V.χL))) / nR := by ring
    linarith
  -- bad event `E` with `μW.real E ≤ C_4 / n²`
  set E : Set ((ι → ΞL) × (κ → ΞR)) := {w | 1 ≤ |dev P.PL (g0sq P.FL) w.1|} ∪ {w | 1 ≤ |dev P.PR (g0sq P.FR) w.2|}
  have hEm : MeasurableSet E := by
    have c1 : Continuous fun w : (ι → ΞL) × (κ → ΞR) => |dev P.PL (g0sq P.FL) w.1| := by
      unfold dev
      exact ((continuous_const.mul (continuous_finsetSum _ fun i _ => (continuous_g0sq P.FL).comp
        ((continuous_apply i).comp continuous_fst))).sub continuous_const).abs
    have c2 : Continuous fun w : (ι → ΞL) × (κ → ΞR) => |dev P.PR (g0sq P.FR) w.2| := by
      unfold dev
      exact ((continuous_const.mul (continuous_finsetSum _ fun i _ => (continuous_g0sq P.FR).comp
        ((continuous_apply i).comp continuous_snd))).sub continuous_const).abs
    exact (measurableSet_le measurable_const c1.measurable).union (measurableSet_le measurable_const c2.measurable)
  set m4L := ∫ x, (g0sq P.FL x - ∫ y, g0sq P.FL y ∂P.PL) ^ 4 ∂P.PL
  set m4R := ∫ x, (g0sq P.FR x - ∫ y, g0sq P.FR y ∂P.PR) ^ 4 ∂P.PR
  set μ4 := 3 * (m4L + Q.α ^ 2 * m4R)
  have hμ4 : 0 ≤ μ4 := by
    have h1 : 0 ≤ m4L := integral_nonneg fun _ => (even_two_mul 2).pow_nonneg _
    have h2 : 0 ≤ m4R := integral_nonneg fun _ => (even_two_mul 2).pow_nonneg _
    simp only [μ4]; positivity
  have f4L : ∫ ξ, dev P.PL (g0sq P.FL) ξ ^ 4 ∂μL ≤ 3 * m4L / nR ^ 2 :=
    Frozen.dev_four_le P.PL (continuous_g0sq P.FL).measurable mL4
  have f4R : ∫ ς, dev P.PR (g0sq P.FR) ς ^ 4 ∂μR ≤ 3 * m4R / pR ^ 2 :=
    Frozen.dev_four_le P.PR (continuous_g0sq P.FR).measurable mR4
  have iL4 : Integrable (fun ξ => dev P.PL (g0sq P.FL) ξ ^ 4) μL :=
    Frozen.integrable_pow4 (memLp_dev4 (σ := ι) P.PL mL4)
  have iR4 : Integrable (fun ς => dev P.PR (g0sq P.FR) ς ^ 4) μR :=
    Frozen.integrable_pow4 (memLp_dev4 (σ := κ) P.PR mR4)
  obtain ⟨n1, n1'⟩ := int_comp_eval_fst μL μR iL4
  obtain ⟨n2, n2'⟩ := int_comp_eval_snd μL μR iR4
  have hE : μW.real E ≤ μ4 / nR ^ 2 := by
    rw [← integral_indicator_one hEm]
    have hptE : ∀ w, E.indicator (fun _ => (1:ℝ)) w ≤
        dev P.PL (g0sq P.FL) w.1 ^ 4 + dev P.PR (g0sq P.FR) w.2 ^ 4 := fun w => by
      have a : 0 ≤ dev P.PL (g0sq P.FL) w.1 ^ 4 := (even_two_mul 2).pow_nonneg _
      have b : 0 ≤ dev P.PR (g0sq P.FR) w.2 ^ 4 := (even_two_mul 2).pow_nonneg _
      have aa : |dev P.PL (g0sq P.FL) w.1| ^ 4 = dev P.PL (g0sq P.FL) w.1 ^ 4 := (even_two_mul 2).pow_abs _
      have bb : |dev P.PR (g0sq P.FR) w.2| ^ 4 = dev P.PR (g0sq P.FR) w.2 ^ 4 := (even_two_mul 2).pow_abs _
      by_cases hw : w ∈ E
      · rw [Set.indicator_of_mem hw]
        rcases hw with h | h
        · have h' : (1:ℝ) ≤ |dev P.PL (g0sq P.FL) w.1| ^ 4 := one_le_pow₀ h; linarith
        · have h' : (1:ℝ) ≤ |dev P.PR (g0sq P.FR) w.2| ^ 4 := one_le_pow₀ h; linarith
      · rw [Set.indicator_of_notMem hw]; linarith
    refine (integral_mono ((integrable_const (1:ℝ)).indicator hEm) (n1.add n2) hptE).trans ?_
    change ∫ w, (dev P.PL (g0sq P.FL) w.1 ^ 4 + dev P.PR (g0sq P.FR) w.2 ^ 4) ∂μW ≤ μ4 / nR ^ 2
    rw [integral_add n1 n2, n1', n2']
    have eR4 : 3 * m4R / pR ^ 2 = 3 * Q.α ^ 2 * m4R / nR ^ 2 := by rw [hpn]; field_simp
    have eS : 3 * m4L / nR ^ 2 + 3 * Q.α ^ 2 * m4R / nR ^ 2 = μ4 / nR ^ 2 := by simp only [μ4]; ring
    linarith [f4R.trans_eq eR4]
  -- assemble good + bad
  set A0 := Real.sqrt (P.Mo V 1) * Real.sqrt (64 * kR ^ 4 * (1 + Q.α ^ 4))
  set C0 := Real.sqrt (18 * (((4 * Q.α + P.G0 V) * Q.φ₁ ^ 2) ^ 2 * P.MoR V 1 2))
  set K1 := P.Ko V Q 1
  have hA0 : 0 ≤ A0 := by simp only [A0]; positivity
  set G : (ι → ΞL) × (κ → ΞR) → ℝ := fun w =>
    A0 * (C0 / nR + 2 * (Real.exp K1 + 1) ^ 2 * (P.δw V w ^ 2 + nR⁻¹))
  have hG0 : ∀ w, 0 ≤ G w := fun w => by simp only [G]; positivity
  have hGi : Integrable G μW :=
    ((integrable_const _).add ((hδ2i.add (integrable_const _)).const_mul _)).const_mul _
  have hind : Integrable (E.indicator B) μW := hBi.indicator hEm
  have hpt : ∀ w, (∫ g, f (w, g) ∂γ) ≤ G w + E.indicator B w := fun w => by
    by_cases hw : w ∈ E
    · rw [Set.indicator_of_mem hw]
      linarith [hG0 w, P.WeΔC_crude V H w hs]
    · rw [Set.indicator_of_notMem hw, add_zero]
      simp only [E, Set.mem_union, Set.mem_setOf_eq, not_or, not_le] at hw
      exact P.WeΔC_good V H hA hV ⟨hw.1.le, hw.2.le⟩ hs
  rw [show P.PJ ι κ = μW.prod γ from rfl, integral_prod _ hfi]
  refine (integral_mono hfi.integral_prod_left (hGi.add hind) hpt).trans ?_
  change ∫ w, (G w + E.indicator B w) ∂μW ≤ P.CWB V Q / nR
  rw [integral_add hGi hind]
  have iG2 : Integrable (fun w => 2 * (Real.exp K1 + 1) ^ 2 * (P.δw V w ^ 2 + nR⁻¹)) μW :=
    (hδ2i.add (integrable_const _)).const_mul _
  have hGint : ∫ w, G w ∂μW ≤ A0 * (C0 + 2 * (Real.exp K1 + 1) ^ 2 *
      (2 * (vS2 P.FL P.PL V.QR (-V.χR) + Q.α * vS2 P.FR P.PR (P.α • V.QL) (-(P.α • V.χL))) + 1)) / nR := by
    simp only [G]
    rw [integral_const_mul A0, integral_add (integrable_const _) iG2,
      integral_const_mul (2 * (Real.exp K1 + 1) ^ 2), integral_add hδ2i (integrable_const _)]
    simp only [probReal_univ, integral_const, smul_eq_mul, one_mul]
    have h1 := mul_le_mul_of_nonneg_left (add_le_add hδ2 (le_refl nR⁻¹)) (by positivity : 0 ≤ 2 * (Real.exp K1 + 1) ^ 2)
    have h2 := mul_le_mul_of_nonneg_left (add_le_add (le_refl (C0 / nR)) h1) hA0
    refine h2.trans (le_of_eq ?_); field_simp
  have hCS := integral_indicator_le_sqrt μW hEm hB0 hB2
  have hE' : Real.sqrt (μW.real E) ≤ Real.sqrt μ4 / nR := by
    rw [← Real.sqrt_sq hn.le, ← Real.sqrt_div hμ4]
    exact Real.sqrt_le_sqrt hE
  have hB' : Real.sqrt (∫ w, B w ^ 2 ∂μW) ≤ Real.sqrt (P.DWB V Q) := Real.sqrt_le_sqrt hBB
  have t2 := mul_le_mul hE' hB' (Real.sqrt_nonneg _) (by positivity)
  unfold CWB
  have eC : A0 * (C0 + 2 * (Real.exp K1 + 1) ^ 2 *
      (2 * (vS2 P.FL P.PL V.QR (-V.χR) + Q.α * vS2 P.FR P.PR (P.α • V.QL) (-(P.α • V.χL))) + 1)) / nR +
      Real.sqrt μ4 / nR * Real.sqrt (P.DWB V Q) =
      (A0 * (C0 + 2 * (Real.exp K1 + 1) ^ 2 *
        (2 * (vS2 P.FL P.PL V.QR (-V.χR) + Q.α * vS2 P.FR P.PR (P.α • V.QL) (-(P.α • V.χL))) + 1)) +
        Real.sqrt μ4 * Real.sqrt (P.DWB V Q)) / nR := by ring
  linarith

/-! ### Main theorem: `thm:obs` annealed with general `M₁, M₂` -/

/-- **The constant of `obs_gen_ann`.** Independent of `n`, `s₁`, and the observable `o`. -/
noncomputable def CObsGenAnn (Q : Consts ι κ) : ℝ :=
  let MW := Real.sqrt (Real.sqrt (P.MW4 V Q))
  cO1 Q.base K * MW ^ 2 +
    cO2 Q.base K * (MW * Real.sqrt (P.Cχ2 V Q) + Real.sqrt (P.CWB V Q) + MW * Real.sqrt (P.CΔ2 V Q))

lemma CObsGenAnn_nonneg (Q : Consts ι κ) : 0 ≤ P.CObsGenAnn V Q := by
  have h1 := cO1_nonneg (K := K) Q.base
  have h2 := cO2_nonneg (K := K) Q.base
  unfold CObsGenAnn; positivity

/-- **`thm:nonconvex`, `thm:obs` with general `M₁, M₂` in expectation over the row inputs and `X` jointly**,
for every `s₁ ∈ [0, 1]`: for any observable `o` (possibly depending on the row inputs, jointly measurable with its
first two derivatives, `Annealed.MeasObs o`) with `E_{w,g}‖∇ζ_w(x_t)‖⁴ ≤ M₁⁴` and `E_{w,g}‖∇²ζ_w(x_t)‖² ≤ M₂²` for
every `t ∈ (0, 1)`,

  `|E ζ(x_{s₁}) − E ζ(x₀)| ≤ C (M₁ + √n M₂)`,

with `C = CObsGenAnn` independent of `n`, `s₁`, and `o`. No good event for the row inputs is assumed. -/
theorem obs_gen_ann [Nonempty ι] [Nonempty κ] {Q : Consts ι κ} (H : P.QHyps Q) (hA : S.A.Nonempty)
    (hV : P.Φ V = V)
    (m16L : Integrable (fun ξ => g0sq P.FL ξ ^ 16) P.PL)
    (m16R : Integrable (fun ς => g0sq P.FR ς ^ 16) P.PR)
    {o : ((ι → ΞL) × (κ → ΞR)) → Frozen.Obs Sp} (ho : Annealed.MeasObs o)
    {s₁ : ℝ} (hs₁ : s₁ ∈ Set.Icc (0:ℝ) 1) {M₁ M₂ : ℝ} (hM1 : 0 ≤ M₁) (hM2 : 0 ≤ M₂)
    (iΦs : Integrable (fun q => (o q.1).Φ ((P.inst V q.1.1 q.1.2).core.X (θs s₁ q.2))) (P.PJ ι κ))
    (iΦ0 : Integrable (fun q => (o q.1).Φ ((P.inst V q.1.1 q.1.2).core.X (θs 0 q.2))) (P.PJ ι κ))
    (ig : ∀ t ∈ Set.Ioo (0:ℝ) 1,
      Integrable (fun q => ‖(o q.1).gΦ ((P.inst V q.1.1 q.1.2).core.X (θs t q.2))‖ ^ 4) (P.PJ ι κ))
    (ih : ∀ t ∈ Set.Ioo (0:ℝ) 1,
      Integrable (fun q => ‖fderiv ℝ (o q.1).gΦ ((P.inst V q.1.1 q.1.2).core.X (θs t q.2))‖ ^ 2) (P.PJ ι κ))
    (h1 : ∀ t ∈ Set.Ioo (0:ℝ) 1,
      ∫ q, ‖(o q.1).gΦ ((P.inst V q.1.1 q.1.2).core.X (θs t q.2))‖ ^ 4 ∂(P.PJ ι κ) ≤ M₁ ^ 4)
    (h2 : ∀ t ∈ Set.Ioo (0:ℝ) 1,
      ∫ q, ‖fderiv ℝ (o q.1).gΦ ((P.inst V q.1.1 q.1.2).core.X (θs t q.2))‖ ^ 2 ∂(P.PJ ι κ) ≤ M₂ ^ 2) :
    |∫ q, (o q.1).Φ ((P.inst V q.1.1 q.1.2).core.X (θs s₁ q.2)) ∂(P.PJ ι κ) -
      ∫ q, (o q.1).Φ ((P.inst V q.1.1 q.1.2).core.X (θs 0 q.2)) ∂(P.PJ ι κ)| ≤
      P.CObsGenAnn V Q * (M₁ + Q.s * M₂) := by
  have := P.pL; have := P.pR
  have hn := nR_pos Q; have hs0 := Q.s_pos; have hs1 := Q.s_one
  set μL := Measure.pi fun _ : ι => P.PL
  set μR := Measure.pi fun _ : κ => P.PR
  set μW := μL.prod μR
  set γ := gaussPi (NC ι κ K + 1)
  -- lower-order row moments from `m16L, m16R`
  have cL := (continuous_g0sq P.FL).aestronglyMeasurable (μ := P.PL)
  have cR := (continuous_g0sq P.FR).aestronglyMeasurable (μ := P.PR)
  have m8L : Integrable (fun ξ => g0sq P.FL ξ ^ 8) P.PL :=
    integrable_pow_of_le cL (fun _ => sq_nonneg _) (by norm_num) m16L
  have m8R : Integrable (fun ς => g0sq P.FR ς ^ 8) P.PR :=
    integrable_pow_of_le cR (fun _ => sq_nonneg _) (by norm_num) m16R
  have m4L : Integrable (fun ξ => g0sq P.FL ξ ^ 4) P.PL :=
    integrable_pow_of_le cL (fun _ => sq_nonneg _) (by norm_num) m16L
  have m4R : Integrable (fun ς => g0sq P.FR ς ^ 4) P.PR :=
    integrable_pow_of_le cR (fun _ => sq_nonneg _) (by norm_num) m16R
  -- Fubini on the LHS
  set d : (ι → ΞL) × (κ → ΞR) → ℝ := fun w =>
    (∫ g, (o w).Φ ((P.inst V w.1 w.2).core.X (θs s₁ g)) ∂γ) -
      (∫ g, (o w).Φ ((P.inst V w.1 w.2).core.X (θs 0 g)) ∂γ)
  have e0 : ∫ q, (o q.1).Φ ((P.inst V q.1.1 q.1.2).core.X (θs s₁ q.2)) ∂(P.PJ ι κ) -
      ∫ q, (o q.1).Φ ((P.inst V q.1.1 q.1.2).core.X (θs 0 q.2)) ∂(P.PJ ι κ) = ∫ w, d w ∂μW := by
    rw [show P.PJ ι κ = μW.prod γ from rfl, integral_prod _ iΦs, integral_prod _ iΦ0,
      integral_sub iΦs.integral_prod_left iΦ0.integral_prod_left]
  rw [e0]
  -- Tonelli + FTC + `abs_rhs_locC`
  refine Annealed.tonelli_step μW γ (b := fun t p => ENNReal.ofReal (P.bndM V Q o t p))
    (ENNReal.measurable_ofReal.comp (P.meas_bndM V Q ho)) hs₁.2
    (mul_nonneg (P.CObsGenAnn_nonneg V Q) (by positivity)) ?_ ?_
  · intro w
    set m := (P.inst V w.1 w.2).core
    have hB := (P.inst V w.1 w.2).bhyps H.h3 H.h4 H.hQ
    set f : ℝ → ℝ := fun t => ∫ g, (o w).Φ (m.X (θs t g)) ∂γ
    set f' : ℝ → ℝ := fun t => ∫ g, m.RHS (o w) (θs t g) ∂γ
    have hΦc : Continuous (o w).Φ := continuous_iff_continuousAt.2 fun z => ((o w).hΦ z).continuousAt
    obtain ⟨C, k, hC⟩ := (o w).p0
    have hC0 : 0 ≤ C := by have := (abs_nonneg _).trans (hC 0); simpa using this
    have hc : ContinuousOn f (Set.Icc 0 s₁) :=
      (m.continuousOn_E (F := fun _ _ x => (o w).Φ x) (k := k) (hΦc.comp continuous_snd.snd)
        (fun _ _ g x => (hC x).trans (by
          have : 1 ≤ (1 + ‖g‖) ^ k := one_le_pow₀ (by linarith [norm_nonneg g])
          calc C * (1 + ‖x‖) ^ k = C * 1 * (1 + ‖x‖) ^ k := by ring
            _ ≤ C * (1 + ‖g‖) ^ k * (1 + ‖x‖) ^ k := by gcongr))).mono (Set.Icc_subset_Icc_right hs₁.2)
    have hd : ∀ t ∈ Set.Ioo 0 s₁, HasDerivAt f (f' t) t := fun t ht =>
      m.prop_O1 (o w) ht.1 (ht.2.trans_le hs₁.2)
    refine (Annealed.ftc_lint hs₁.1 hc hd).trans (setLIntegral_mono' measurableSet_Ioo fun t _ => ?_)
    calc ‖f' t‖ₑ ≤ ∫⁻ g, ‖m.RHS (o w) (θs t g)‖ₑ ∂γ := eNorm_integral_le_lintegral_eNorm _
      _ ≤ ∫⁻ g, ENNReal.ofReal (P.bndM V Q o t (w, g)) ∂γ := lintegral_mono fun g => by
          rw [Real.eNorm_eq_ofReal_abs]
          exact ENNReal.ofReal_le_ofReal (Mask.abs_rhs_locC hB (o w) (θs t g))
  · intro t ht
    have htI : t ∈ Set.Icc (0:ℝ) 1 := Set.Ioo_subset_Icc_self ht
    obtain ⟨iW, eW⟩ := P.Wt_L4_ann V H m4L m4R htI
    obtain ⟨ia, ea⟩ := P.eχC_L2_ann V H hA hV m8L m8R htI
    obtain ⟨ib, eb⟩ := P.eΔC_L2_ann V H hA hV m8L m8R htI
    obtain ⟨iwb, ewb⟩ := P.WeΔC_L2_ann V H hA hV m16L m16R htI
    have hMW4 : 0 ≤ P.MW4 V Q := P.MW4_nonneg V H
    have hCχ0 : 0 ≤ P.Cχ2 V Q := by
      have : 0 ≤ P.Cχ2 V Q / nR := (integral_nonneg fun _ => sq_nonneg _).trans ea
      exact (div_nonneg_iff.1 this).elim (fun h => h.1) (fun h => absurd h.2 (not_le.2 hn))
    have hCΔ0 : 0 ≤ P.CΔ2 V Q := by
      have : 0 ≤ P.CΔ2 V Q / nR := (integral_nonneg fun _ => sq_nonneg _).trans eb
      exact (div_nonneg_iff.1 this).elim (fun h => h.1) (fun h => absurd h.2 (not_le.2 hn))
    have hCWB0 : 0 ≤ P.CWB V Q := by
      have : 0 ≤ P.CWB V Q / nR := (integral_nonneg fun _ => sq_nonneg _).trans ewb
      exact (div_nonneg_iff.1 this).elim (fun h => h.1) (fun h => absurd h.2 (not_le.2 hn))
    set MW := Real.sqrt (Real.sqrt (P.MW4 V Q))
    have hMW4_eq : MW ^ 4 = P.MW4 V Q := by
      rw [show (4:ℕ) = 2 * 2 from rfl, pow_mul, Real.sq_sqrt (Real.sqrt_nonneg _), Real.sq_sqrt hMW4]
    have hDa_eq : (Real.sqrt (P.Cχ2 V Q) * Q.s⁻¹) ^ 2 = P.Cχ2 V Q / nR := by
      rw [mul_pow, Real.sq_sqrt hCχ0, sq_s_inv Q, div_eq_mul_inv]
    have hDb_eq : (Real.sqrt (P.CΔ2 V Q) * Q.s⁻¹) ^ 2 = P.CΔ2 V Q / nR := by
      rw [mul_pow, Real.sq_sqrt hCΔ0, sq_s_inv Q, div_eq_mul_inv]
    have hDwb_eq : (Real.sqrt (P.CWB V Q) * Q.s⁻¹) ^ 2 = P.CWB V Q / nR := by
      rw [mul_pow, Real.sq_sqrt hCWB0, sq_s_inv Q, div_eq_mul_inv]
    have mwx : Measurable fun p : ((ι → ΞL) × (κ → ΞR)) × (Fin (NC ι κ K + 1) → ℝ) =>
        (p.1, (P.inst V p.1.1 p.1.2).core.X (θs t p.2)) :=
      measurable_fst.prodMk ((P.continuous_XJ V).comp (continuous_const.prodMk continuous_id)).measurable
    have mg : AEStronglyMeasurable (fun p : ((ι → ΞL) × (κ → ΞR)) × (Fin (NC ι κ K + 1) → ℝ) =>
        ‖(o p.1).gΦ ((P.inst V p.1.1 p.1.2).core.X (θs t p.2))‖) (P.PJ ι κ) :=
      (ho.mg.comp mwx).aestronglyMeasurable
    have mh : AEStronglyMeasurable (fun p : ((ι → ΞL) × (κ → ΞR)) × (Fin (NC ι κ K + 1) → ℝ) =>
        ‖fderiv ℝ (o p.1).gΦ ((P.inst V p.1.1 p.1.2).core.X (θs t p.2))‖) (P.PJ ι κ) :=
      (ho.mH.comp mwx).aestronglyMeasurable
    have mW : AEStronglyMeasurable (fun p : ((ι → ΞL) × (κ → ΞR)) × (Fin (NC ι κ K + 1) → ℝ) =>
        Mask.Wt (P.inst V p.1.1 p.1.2).core (θs t p.2)) (P.PJ ι κ) :=
      ((P.continuous_WtJ V).comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    have ma : AEStronglyMeasurable (fun p : ((ι → ΞL) × (κ → ΞR)) × (Fin (NC ι κ K + 1) → ℝ) =>
        Mask.eχC (P.inst V p.1.1 p.1.2).coords (Mask.Gcp (P.inst V p.1.1 p.1.2).core S.A (θs t p.2))) (P.PJ ι κ) :=
      ((P.continuous_eχCJ V).comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    have mb : AEStronglyMeasurable (fun p : ((ι → ΞL) × (κ → ΞR)) × (Fin (NC ι κ K + 1) → ℝ) =>
        Mask.eΔC (P.inst V p.1.1 p.1.2).coords (Mask.xcp (P.inst V p.1.1 p.1.2).core S.A (θs t p.2))) (P.PJ ι κ) :=
      ((P.continuous_eΔCJ V).comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    have hW0 : ∀ p : ((ι → ΞL) × (κ → ΞR)) × (Fin (NC ι κ K + 1) → ℝ),
        0 ≤ Mask.Wt (P.inst V p.1.1 p.1.2).core (θs t p.2) := fun p =>
      zero_le_one.trans (Mask.one_le_Wt ((P.inst V p.1.1 p.1.2).bhyps H.h3 H.h4 H.hQ) _)
    obtain ⟨ibnd, ebnd⟩ := holder_causal_ann (μ := P.PJ ι κ) mg mh mW ma mb
      (fun _ => norm_nonneg _) (fun _ => norm_nonneg _) hW0
      (fun p => Mask.eχC_nonneg _ _) (fun p => Mask.eΔC_nonneg _ _)
      hM1 hM2 (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      (cO1_nonneg (K := K) Q.base) (cO2_nonneg (K := K) Q.base) hs1
      (ig t ht) (h1 t ht) (ih t ht) (h2 t ht) iW (by rwa [hMW4_eq])
      ia (by rwa [hDa_eq]) ib (by rwa [hDb_eq]) iwb (by rwa [hDwb_eq])
    change Integrable (fun p => P.bndM V Q o t p) (P.PJ ι κ) at ibnd
    change ∫ p, P.bndM V Q o t p ∂(P.PJ ι κ) ≤ P.CObsGenAnn V Q * (M₁ + Q.s * M₂) at ebnd
    rw [show μW.prod γ = P.PJ ι κ from rfl,
      ← ofReal_integral_eq_lintegral_ofReal ibnd (Filter.Eventually.of_forall fun p => P.bndM_nonneg V Q o t p)]
    exact ENNReal.ofReal_le_ofReal ebnd

end PopProb

/-! ### Instantiations for Gradient Descent (`thm:nonconvex`) and SGD (`thm:sgd`) -/

section GDSGD

open Fld PopProb

namespace GDPop

variable (D : GDPop) (M : ℕ)

/-- **`thm:nonconvex`, `thm:obs` with general `M₁, M₂` for gradient descent**, in expectation over `X` and the i.i.d.
row inputs jointly, for every `s₁ ∈ [0, 1]`. -/
theorem obs_gen_ann_gd [Nonempty ι] [Nonempty κ] (hM : 0 < M) {Q : Consts ι κ} (H : (D.pop M).QHyps Q)
    (mL : Integrable (fun y => |D.G.lp y 0| ^ 32) D.PL)
    (mR : Integrable (fun w => |w| ^ 32) D.PR)
    {o : ((ι → ℝ) × (κ → ℝ)) → Frozen.Obs (EuclideanSpace ℝ ((ι ⊕ κ) × GK M))} (ho : Annealed.MeasObs o)
    {s₁ : ℝ} (hs₁ : s₁ ∈ Set.Icc (0:ℝ) 1) {M₁ M₂ : ℝ} (hM1 : 0 ≤ M₁) (hM2 : 0 ≤ M₂)
    (iΦs : Integrable (fun q => (o q.1).Φ ((D.path M q.1.1 q.1.2).core.X (θs s₁ q.2))) ((D.pop M).PJ ι κ))
    (iΦ0 : Integrable (fun q => (o q.1).Φ ((D.path M q.1.1 q.1.2).core.X (θs 0 q.2))) ((D.pop M).PJ ι κ))
    (ig : ∀ t ∈ Set.Ioo (0:ℝ) 1,
      Integrable (fun q => ‖(o q.1).gΦ ((D.path M q.1.1 q.1.2).core.X (θs t q.2))‖ ^ 4) ((D.pop M).PJ ι κ))
    (ih : ∀ t ∈ Set.Ioo (0:ℝ) 1,
      Integrable (fun q => ‖fderiv ℝ (o q.1).gΦ ((D.path M q.1.1 q.1.2).core.X (θs t q.2))‖ ^ 2) ((D.pop M).PJ ι κ))
    (h1 : ∀ t ∈ Set.Ioo (0:ℝ) 1,
      ∫ q, ‖(o q.1).gΦ ((D.path M q.1.1 q.1.2).core.X (θs t q.2))‖ ^ 4 ∂((D.pop M).PJ ι κ) ≤ M₁ ^ 4)
    (h2 : ∀ t ∈ Set.Ioo (0:ℝ) 1,
      ∫ q, ‖fderiv ℝ (o q.1).gΦ ((D.path M q.1.1 q.1.2).core.X (θs t q.2))‖ ^ 2 ∂((D.pop M).PJ ι κ) ≤ M₂ ^ 2) :
    |∫ q, (o q.1).Φ ((D.path M q.1.1 q.1.2).core.X (θs s₁ q.2)) ∂((D.pop M).PJ ι κ) -
      ∫ q, (o q.1).Φ ((D.path M q.1.1 q.1.2).core.X (θs 0 q.2)) ∂((D.pop M).PJ ι κ)| ≤
      (D.pop M).CObsGenAnn (D.fp M) Q * (M₁ + Q.s * M₂) := by
  have := D.pL; have := D.pR
  exact (D.pop M).obs_gen_ann (D.fp M) H ⟨_, mem_U ⟨0, hM⟩⟩ (D.pop M).fp_spec
    (int_g0sqN (D.famL M) D.PL (N := 16) mL (by positivity) le_rfl (D.norm_grL M))
    (int_g0sqN (D.famR M) D.PR (h := fun w => w) (N := 16) mR zero_le_one (by positivity) (D.norm_grR M))
    ho hs₁ hM1 hM2 iΦs iΦ0 ig ih h1 h2

end GDPop

namespace SGDPop

variable {M : ℕ} (D : SGDPop M)

/-- **`thm:sgd`, `thm:obs` with general `M₁, M₂` for SGD**, in expectation over `X` and the i.i.d. row inputs
(including the masks) jointly, for every `s₁ ∈ [0, 1]`. -/
theorem obs_gen_ann_sgd [Nonempty ι] [Nonempty κ] (hM : 0 < M) {Q : Consts ι κ} (H : D.pop.QHyps Q)
    (mL : Integrable (fun x => |D.G.lp x.1 0| ^ 32) D.PL)
    (mR : Integrable (fun x => |x.1| ^ 32) D.PR)
    {o : ((ι → Inp M) × (κ → Inp M)) →
      Frozen.Obs (EuclideanSpace ℝ ((ι ⊕ κ) × SK M))} (ho : Annealed.MeasObs o)
    {s₁ : ℝ} (hs₁ : s₁ ∈ Set.Icc (0:ℝ) 1) {M₁ M₂ : ℝ} (hM1 : 0 ≤ M₁) (hM2 : 0 ≤ M₂)
    (iΦs : Integrable (fun q => (o q.1).Φ ((D.path D.pop.fp q.1.1 q.1.2).core.X (θs s₁ q.2))) (D.pop.PJ ι κ))
    (iΦ0 : Integrable (fun q => (o q.1).Φ ((D.path D.pop.fp q.1.1 q.1.2).core.X (θs 0 q.2))) (D.pop.PJ ι κ))
    (ig : ∀ t ∈ Set.Ioo (0:ℝ) 1,
      Integrable (fun q => ‖(o q.1).gΦ ((D.path D.pop.fp q.1.1 q.1.2).core.X (θs t q.2))‖ ^ 4) (D.pop.PJ ι κ))
    (ih : ∀ t ∈ Set.Ioo (0:ℝ) 1,
      Integrable (fun q => ‖fderiv ℝ (o q.1).gΦ ((D.path D.pop.fp q.1.1 q.1.2).core.X (θs t q.2))‖ ^ 2) (D.pop.PJ ι κ))
    (h1 : ∀ t ∈ Set.Ioo (0:ℝ) 1,
      ∫ q, ‖(o q.1).gΦ ((D.path D.pop.fp q.1.1 q.1.2).core.X (θs t q.2))‖ ^ 4 ∂(D.pop.PJ ι κ) ≤ M₁ ^ 4)
    (h2 : ∀ t ∈ Set.Ioo (0:ℝ) 1,
      ∫ q, ‖fderiv ℝ (o q.1).gΦ ((D.path D.pop.fp q.1.1 q.1.2).core.X (θs t q.2))‖ ^ 2 ∂(D.pop.PJ ι κ) ≤ M₂ ^ 2) :
    |∫ q, (o q.1).Φ ((D.path D.pop.fp q.1.1 q.1.2).core.X (θs s₁ q.2)) ∂(D.pop.PJ ι κ) -
      ∫ q, (o q.1).Φ ((D.path D.pop.fp q.1.1 q.1.2).core.X (θs 0 q.2)) ∂(D.pop.PJ ι κ)| ≤
      D.pop.CObsGenAnn D.pop.fp Q * (M₁ + Q.s * M₂) := by
  have := D.pL; have := D.pR; have := D.cm_nonneg
  exact D.pop.obs_gen_ann D.pop.fp H ⟨_, memS_U ⟨0, hM⟩⟩ D.pop.fp_spec
    (int_g0sqN D.famL D.PL (N := 16) mL (by positivity) (by positivity) D.norm_grL)
    (int_g0sqN D.famR D.PR (h := fun x => x.1) (N := 16) mR zero_le_one (by positivity) D.norm_grR)
    ho hs₁ hM1 hM2 iΦs iΦ0 ig ih h1 h2

end SGDPop

end GDSGD

end FrozenCGMT.MSR
