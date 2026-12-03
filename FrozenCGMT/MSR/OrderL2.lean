/-
**`thm:nonconvex`, `lem:var`: the order parameters in `L²` over the row inputs and `X` jointly** (annealed).

For every entry `i` of `(Γ_L, Γ_R, χ_L, χ_R)` at every `s ∈ [0, 1]`,

  `E(ent_i − target_i)² ≤ C/n`   (`order_L2_ann`),

with `E` over the i.i.d. row inputs and the Gaussian variables, and `C` independent of `n`. Hence
`E|ent_i − target_i| ≤ √C/√n` and `Var ent_i ≤ C/n` (`order_L1_ann`, `order_var_ann`). For each row input `w`,
`E_g(ent − target)² = Var_g ent + β_w²`, and:
* on `E₁ = {|dev g0sq| ≤ 1}`: `Var_g ent ≤ V_b/n` (`varC_ent`) and `|β_w| ≤ (δ(w) + n^{-1/2})e^{K₁}` (`beta_start`),
  with `E δ² = O(1/n)` (`int_devSum_sq`);
* for every `w`: `E_g(ent − target)² ≤ C_B(w) = 8(1+α)² momC(c₀(w)) + 2 target²`;
* `P(E₁ᶜ) ≤ E dev_L⁴ + E dev_R⁴ = O(1/n²)` (`dev_four_le`), and `E C_B² < ∞` if `E‖∇f(0;ξ)‖¹⁶ < ∞`, so
  `E[1_{E₁ᶜ} C_B] = O(1/n)` by Cauchy–Schwarz.
-/
import FrozenCGMT.MSR.ObsAnn
import FrozenCGMT.Frozen.Sum4

open Matrix Finset RealInnerProductSpace FrozenCGMT.Gauss MeasureTheory WithLp ProbabilityTheory

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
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
local notation "kR" => (Fintype.card K : ℝ)
local notation "θs" => Frozen.Core.thS

/-! ### `E δ² = O(1/n)` -/

section Dev

variable {Ξ : Type*} [TopologicalSpace Ξ] [MeasurableSpace Ξ] [OpensMeasurableSpace Ξ] [SecondCountableTopology Ξ]
variable {Y : Lay K} (F : RowFam Ξ Y τ) (P : Measure Ξ) (Sg T : Matrix K K ℝ)

/-- `4k² Σ_ab (Var y_Q + Var y_χ) + 2 Var g0sq`. -/
noncomputable def vS2 : ℝ :=
  4 * kR ^ 2 * (∑ ab : K × K, (variance (F.yQ Sg T ab.1 ab.2) P + variance (F.yχ Sg T ab.1 ab.2) P)) +
    2 * variance (g0sq F) P

lemma devSum_sq_le {σ : Type*} [Fintype σ] (ξ : σ → Ξ) :
    devSum F P Sg T ξ ^ 2 ≤ 4 * kR ^ 2 * (∑ ab : K × K, (dev P (F.yQ Sg T ab.1 ab.2) ξ ^ 2 +
      dev P (F.yχ Sg T ab.1 ab.2) ξ ^ 2)) + 2 * dev P (g0sq F) ξ ^ 2 := by
  unfold devSum
  set A := ∑ ab : K × K, (|dev P (F.yQ Sg T ab.1 ab.2) ξ| + |dev P (F.yχ Sg T ab.1 ab.2) ξ|)
  have hA : A ^ 2 ≤ kR ^ 2 * ∑ ab : K × K, (|dev P (F.yQ Sg T ab.1 ab.2) ξ| + |dev P (F.yχ Sg T ab.1 ab.2) ξ|) ^ 2 := by
    have h := sq_sum_le_card_mul_sum_sq (s := (univ : Finset (K × K)))
      (f := fun ab => |dev P (F.yQ Sg T ab.1 ab.2) ξ| + |dev P (F.yχ Sg T ab.1 ab.2) ξ|)
    simpa [card_univ, Fintype.card_prod, sq] using h
  have hB : ∑ ab : K × K, (|dev P (F.yQ Sg T ab.1 ab.2) ξ| + |dev P (F.yχ Sg T ab.1 ab.2) ξ|) ^ 2 ≤
      2 * ∑ ab : K × K, (dev P (F.yQ Sg T ab.1 ab.2) ξ ^ 2 + dev P (F.yχ Sg T ab.1 ab.2) ξ ^ 2) := by
    rw [mul_sum]
    refine sum_le_sum fun ab _ => ?_
    have := sq_abs (dev P (F.yQ Sg T ab.1 ab.2) ξ)
    have := sq_abs (dev P (F.yχ Sg T ab.1 ab.2) ξ)
    nlinarith [sq_nonneg (|dev P (F.yQ Sg T ab.1 ab.2) ξ| - |dev P (F.yχ Sg T ab.1 ab.2) ξ|)]
  have hz := sq_abs (dev P (g0sq F) ξ)
  have h2 : (A + |dev P (g0sq F) ξ|) ^ 2 ≤ 2 * A ^ 2 + 2 * |dev P (g0sq F) ξ| ^ 2 := by
    nlinarith [sq_nonneg (A - |dev P (g0sq F) ξ|)]
  have hk : 0 ≤ kR ^ 2 := sq_nonneg _
  have := mul_le_mul_of_nonneg_left hB hk
  nlinarith

/-- **`E δ² ≤ v_{S,2}/|σ|`.** -/
theorem int_devSum_sq {σ : Type*} [Fintype σ] [Nonempty σ] [IsProbabilityMeasure P] (hT : SOk Y T)
    (h4 : MemLp (g0sq F) 2 P) :
    Integrable (fun ξ => devSum F P Sg T ξ ^ 2) (Measure.pi fun _ : σ => P) ∧
      ∫ ξ, devSum F P Sg T ξ ^ 2 ∂(Measure.pi fun _ : σ => P) ≤ vS2 F P Sg T / Fintype.card σ := by
  obtain ⟨hQ, hχ⟩ := memLp_rows F P Sg hT h4
  set μ := Measure.pi fun _ : σ => P
  have dQ : ∀ ab : K × K, Integrable (fun ξ => dev P (F.yQ Sg T ab.1 ab.2) ξ ^ 2) μ ∧
      ∫ ξ, dev P (F.yQ Sg T ab.1 ab.2) ξ ^ 2 ∂μ = variance (F.yQ Sg T ab.1 ab.2) P / Fintype.card σ :=
    fun ab => Frozen.avg_dev_sq (τ := σ) P (hQ ab.1 ab.2)
  have dχ : ∀ ab : K × K, Integrable (fun ξ => dev P (F.yχ Sg T ab.1 ab.2) ξ ^ 2) μ ∧
      ∫ ξ, dev P (F.yχ Sg T ab.1 ab.2) ξ ^ 2 ∂μ = variance (F.yχ Sg T ab.1 ab.2) P / Fintype.card σ :=
    fun ab => Frozen.avg_dev_sq (τ := σ) P (hχ ab.1 ab.2)
  have d0 : Integrable (fun ξ => dev P (g0sq F) ξ ^ 2) μ ∧
      ∫ ξ, dev P (g0sq F) ξ ^ 2 ∂μ = variance (g0sq F) P / Fintype.card σ := Frozen.avg_dev_sq (τ := σ) P h4
  have iab : ∀ ab ∈ (univ : Finset (K × K)), Integrable (fun ξ : σ → Ξ =>
      dev P (F.yQ Sg T ab.1 ab.2) ξ ^ 2 + dev P (F.yχ Sg T ab.1 ab.2) ξ ^ 2) μ := fun ab _ =>
    (dQ ab).1.add (dχ ab).1
  have i1 : Integrable (fun ξ : σ → Ξ => ∑ ab : K × K,
      (dev P (F.yQ Sg T ab.1 ab.2) ξ ^ 2 + dev P (F.yχ Sg T ab.1 ab.2) ξ ^ 2)) μ := integrable_finsetSum _ iab
  have i2 : Integrable (fun ξ : σ → Ξ => 4 * kR ^ 2 * (∑ ab : K × K,
      (dev P (F.yQ Sg T ab.1 ab.2) ξ ^ 2 + dev P (F.yχ Sg T ab.1 ab.2) ξ ^ 2)) + 2 * dev P (g0sq F) ξ ^ 2) μ :=
    (i1.const_mul _).add (d0.1.const_mul 2)
  obtain ⟨a, _⟩ := int_devSum (σ := σ) F P Sg T hT h4
  have isq : Integrable (fun ξ => devSum F P Sg T ξ ^ 2) μ :=
    i2.mono' (a.aestronglyMeasurable.pow 2) (Filter.Eventually.of_forall fun ξ => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact devSum_sq_le F P Sg T ξ)
  refine ⟨isq, (integral_mono isq i2 fun ξ => devSum_sq_le F P Sg T ξ).trans (le_of_eq ?_)⟩
  rw [integral_add (i1.const_mul _) (d0.1.const_mul 2), integral_const_mul, integral_const_mul,
    integral_finsetSum _ iab]
  rw [d0.2]
  rw [sum_congr rfl fun ab _ => integral_add (dQ ab).1 (dχ ab).1]
  simp_rw [fun ab : K × K => (dQ ab).2, fun ab : K × K => (dχ ab).2]
  unfold vS2
  simp_rw [← add_div]
  rw [← sum_div]
  ring

end Dev

lemma memLp_four_of {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f : Ω → ℝ} (hf : AEStronglyMeasurable f μ)
    (h : Integrable (fun x => f x ^ 4) μ) : MemLp f 4 μ := by
  rw [← memLp_norm_rpow_iff hf (q := 4) (by norm_num) (by norm_num),
    ENNReal.div_self (by norm_num) (by norm_num), memLp_one_iff_integrable]
  refine h.congr (ae_of_all _ fun x => ?_)
  simp only [ENNReal.toReal_ofNat, Real.norm_eq_abs]
  rw [show (4:ℝ) = ((4:ℕ):ℝ) by norm_num, Real.rpow_natCast]
  exact ((even_two_mul 2).pow_abs (f x)).symm

variable {ΞL ΞR : Type*} [TopologicalSpace ΞL] [MeasurableSpace ΞL] [OpensMeasurableSpace ΞL]
  [SecondCountableTopology ΞL] [TopologicalSpace ΞR] [MeasurableSpace ΞR] [OpensMeasurableSpace ΞR]
  [SecondCountableTopology ΞR]

namespace PopProb

variable {S : Cols K} (P : PopProb S τ ΞL ΞR) (V : KP S)

/-- The crude bound `C_B(w)` on `E_g(ent − target)²`. -/
noncomputable def CB (Q : Consts ι κ) (i : Fin 4 × K × K) (w : (ι → ΞL) × (κ → ΞR)) : ℝ :=
  8 * (1 + Q.α) ^ 2 * momC (P.A0 V) (P.G0 V) (P.c0w V w) P.α kR S.YL.m + 2 * tgtV V i ^ 2

lemma integrable_entsq_w {Q : Consts ι κ} (w : (ι → ΞL) × (κ → ΞR)) (i : Fin 4 × K × K) (c : ℝ) (s : ℝ) :
    Integrable (fun g => (Mask.entC (P.inst V w.1 w.2).core S.A i (θs s g) - c) ^ 2) (gaussPi (NC ι κ K + 1)) := by
  set m := (P.inst V w.1 w.2).core
  have hW4 : Integrable (fun g => Mask.Wt m (θs s g) ^ 4) (gaussPi (NC ι κ K + 1)) :=
    (Mask.pg_Wt_s m s 4).integrable (Mask.continuous_Wt_s m s 4).aestronglyMeasurable
  have hc : Continuous fun g => Mask.entC m S.A i (θs s g) :=
    (Mask.continuous_entC (m := m) (A := S.A) i).comp (Frozen.Core.continuous_th _ _)
  refine ((hW4.const_mul (8 * (1 + Q.α) ^ 2)).add (integrable_const (2 * c ^ 2))).mono'
    ((hc.sub continuous_const).pow 2).aestronglyMeasurable (Filter.Eventually.of_forall fun g => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  have h : |Mask.entC m S.A i (θs s g)| ≤ 2 * (1 + Q.α) * Mask.Wt m (θs s g) ^ 2 :=
    (P.inst V w.1 w.2).abs_entC_le Q i (θs s g)
  have hα := Q.hα
  have h2 : Mask.entC m S.A i (θs s g) ^ 2 ≤ 4 * (1 + Q.α) ^ 2 * Mask.Wt m (θs s g) ^ 4 := by
    have := sq_abs (Mask.entC m S.A i (θs s g))
    have h0 := abs_nonneg (Mask.entC m S.A i (θs s g))
    nlinarith [mul_le_mul h h h0 (h0.trans h)]
  simp only [Pi.add_apply]
  nlinarith [sq_nonneg (Mask.entC m S.A i (θs s g) + c)]

/-- **Crude bound** for every row input. -/
lemma L_crude {Q : Consts ι κ} (H : P.QHyps Q) (w : (ι → ΞL) × (κ → ΞR)) (i : Fin 4 × K × K) {s : ℝ}
    (hs : s ∈ Set.Icc (0:ℝ) 1) :
    ∫ g, (Mask.entC (P.inst V w.1 w.2).core S.A i (θs s g) - tgtV V i) ^ 2 ∂(gaussPi (NC ι κ K + 1)) ≤
      P.CB V Q i w := by
  set m := (P.inst V w.1 w.2).core
  have hW4 : Integrable (fun g => Mask.Wt m (θs s g) ^ 4) (gaussPi (NC ι κ K + 1)) :=
    (Mask.pg_Wt_s m s 4).integrable (Mask.continuous_Wt_s m s 4).aestronglyMeasurable
  have hα := Q.hα
  have j1 : Integrable (fun g => 8 * (1 + Q.α) ^ 2 * Mask.Wt m (θs s g) ^ 4) (gaussPi (NC ι κ K + 1)) :=
    hW4.const_mul _
  have j2 : Integrable (fun g => 8 * (1 + Q.α) ^ 2 * Mask.Wt m (θs s g) ^ 4 + 2 * tgtV V i ^ 2)
    (gaussPi (NC ι κ K + 1)) := j1.add (integrable_const _)
  refine (integral_mono (P.integrable_entsq_w V (Q := Q) w i _ s) j2 fun g => ?_).trans ?_
  · have h : |Mask.entC m S.A i (θs s g)| ≤ 2 * (1 + Q.α) * Mask.Wt m (θs s g) ^ 2 :=
      (P.inst V w.1 w.2).abs_entC_le Q i (θs s g)
    have h2 : Mask.entC m S.A i (θs s g) ^ 2 ≤ 4 * (1 + Q.α) ^ 2 * Mask.Wt m (θs s g) ^ 4 := by
      have := sq_abs (Mask.entC m S.A i (θs s g))
      have h0 := abs_nonneg (Mask.entC m S.A i (θs s g))
      nlinarith [mul_le_mul h h h0 (h0.trans h)]
    simp only [Pi.add_apply]
    nlinarith [sq_nonneg (Mask.entC m S.A i (θs s g) + tgtV V i)]
  · rw [integral_add j1 (integrable_const _), integral_const_mul, integral_const]
    simp only [probReal_univ, one_smul]
    have := P.moment_w V H.hα w hs
    unfold CB
    have := mul_le_mul_of_nonneg_left this (by positivity : (0:ℝ) ≤ 8 * (1 + Q.α) ^ 2)
    linarith

/-- **On `E₁`**: `E_g(ent − target)² ≤ V_b/n + 2e^{2K₁}(δ² + 1/n)`. -/
lemma L_good {Q : Consts ι κ} (H : P.QHyps Q) (hA : S.A.Nonempty) (hV : P.Φ V = V)
    {w : (ι → ΞL) × (κ → ΞR)} (hw : P.E1 w) (i : Fin 4 × K × K) {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) :
    ∫ g, (Mask.entC (P.inst V w.1 w.2).core S.A i (θs s g) - tgtV V i) ^ 2 ∂(gaussPi (NC ι κ K + 1)) ≤
      P.Vb V Q 1 / nR + 2 * Real.exp (P.Ko V Q 1) ^ 2 * (P.δw V w ^ 2 + Q.s⁻¹ ^ 2) := by
  set m := (P.inst V w.1 w.2).core
  set γ := gaussPi (NC ι κ K + 1)
  set e := fun g => Mask.entC m S.A i (θs s g)
  have ie : Integrable e γ := P.integrable_ent_w V (Q := Q) w i s
  have ie2 : Integrable (fun g => e g ^ 2) γ := by
    simpa using P.integrable_entsq_w V (Q := Q) w i 0 s
  have hvar := Mask.varC_ent ((P.inst V w.1 w.2).bhyps H.h3 H.h4 H.hQ) (P.inst V w.1 w.2).g4 hs
    (P.moment4_E1 V H.hα hw hs) i
  rw [P.Vb_inst H.hα] at hvar
  have hb := P.beta_start V H hA hV w hw.1 hw.2 hs
  have hβ : |∫ g, e g ∂γ - tgtV V i| ≤ (P.δw V w + Q.s⁻¹) * Real.exp (P.Ko V Q 1) :=
    (norm_le_pi_norm (Mask.βC (P.inst V w.1 w.2).coords s) i).trans hb
  have eL : ∫ g, (e g - tgtV V i) ^ 2 ∂γ = (∫ g, e g ^ 2 ∂γ - (∫ g, e g ∂γ) ^ 2) + (∫ g, e g ∂γ - tgtV V i) ^ 2 := by
    have ex : ∀ g, (e g - tgtV V i) ^ 2 = e g ^ 2 + (-2 * tgtV V i) * e g + tgtV V i ^ 2 := fun g => by ring
    simp_rw [ex]
    have j1 : Integrable (fun g => (-2 * tgtV V i) * e g) γ := ie.const_mul _
    have j2 : Integrable (fun g => e g ^ 2 + (-2 * tgtV V i) * e g) γ := ie2.add j1
    rw [integral_add j2 (integrable_const _), integral_add ie2 j1, integral_const_mul, integral_const]
    simp only [probReal_univ, one_smul]
    ring
  show ∫ g, (e g - tgtV V i) ^ 2 ∂γ ≤ _
  rw [eL]
  have hsq : (∫ g, e g ∂γ - tgtV V i) ^ 2 ≤ ((P.δw V w + Q.s⁻¹) * Real.exp (P.Ko V Q 1)) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hβ 2
  have hK := Real.exp_pos (P.Ko V Q 1)
  have h2 : ((P.δw V w + Q.s⁻¹) * Real.exp (P.Ko V Q 1)) ^ 2 ≤
      2 * Real.exp (P.Ko V Q 1) ^ 2 * (P.δw V w ^ 2 + Q.s⁻¹ ^ 2) := by
    rw [mul_pow]
    have : (P.δw V w + Q.s⁻¹) ^ 2 ≤ 2 * (P.δw V w ^ 2 + Q.s⁻¹ ^ 2) := by
      nlinarith [sq_nonneg (P.δw V w - Q.s⁻¹)]
    nlinarith [sq_nonneg (Real.exp (P.Ko V Q 1))]
  have hv : ∫ g, e g ^ 2 ∂γ - (∫ g, e g ∂γ) ^ 2 ≤ P.Vb V Q 1 / nR := hvar
  linarith

end PopProb

/-! ### `E C_B² < ∞` -/

lemma integrable_pow_of_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ] {f : Ω → ℝ}
    (hc : AEStronglyMeasurable f μ) (hf0 : ∀ x, 0 ≤ f x) {M N : ℕ} (hMN : M ≤ N)
    (h : Integrable (fun x => f x ^ N) μ) : Integrable (fun x => f x ^ M) μ := by
  refine ((integrable_const (1:ℝ)).add h).mono' (hc.pow M) (Filter.Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (hf0 x) _)]
  simp only [Pi.add_apply]
  rcases le_total (f x) 1 with h1 | h1
  · have : f x ^ M ≤ 1 := pow_le_one₀ (hf0 x) h1
    have := pow_nonneg (hf0 x) N; linarith
  · have : f x ^ M ≤ f x ^ N := pow_le_pow_right₀ h1 hMN
    linarith

namespace PopProb

variable {S : Cols K} (P : PopProb S τ ΞL ΞR) (V : KP S)

noncomputable def a1 (Q : Consts ι κ) (i : Fin 4 × K × K) : ℝ :=
  8 * (1 + Q.α) ^ 2 * (momC (P.A0 V) (P.G0 V) 0 P.α kR S.YL.m + 2 ^ 16) + 2 * tgtV V i ^ 2

noncomputable def b1 (Q : Consts ι κ) : ℝ := 8 * (1 + Q.α) ^ 2 * 2 ^ 16 * 8

/-- The pointwise bound on `C_B(w)²`. -/
noncomputable def DB (Q : Consts ι κ) (i : Fin 4 × K × K) (w : (ι → ΞL) × (κ → ΞR)) : ℝ :=
  2 * P.a1 V Q i ^ 2 + 4 * b1 Q ^ 2 * (nR⁻¹ * ∑ i, g0sq P.FL (w.1 i) ^ 8 +
    Q.α⁻¹ ^ 8 * (pR⁻¹ * ∑ j, g0sq P.FR (w.2 j) ^ 8))

/-- `∫ D_B`. -/
noncomputable def DCB (Q : Consts ι κ) (i : Fin 4 × K × K) : ℝ :=
  2 * P.a1 V Q i ^ 2 + 4 * b1 Q ^ 2 * ((∫ ξ, g0sq P.FL ξ ^ 8 ∂P.PL) + Q.α⁻¹ ^ 8 * ∫ ς, g0sq P.FR ς ^ 8 ∂P.PR)

lemma CB_nonneg {Q : Consts ι κ} (H : P.QHyps Q) (i : Fin 4 × K × K) (w : (ι → ΞL) × (κ → ΞR)) :
    0 ≤ P.CB V Q i w :=
  (integral_nonneg fun g => sq_nonneg _).trans (P.L_crude V H w i (s := 1) ⟨zero_le_one, le_rfl⟩)

lemma CB_sq_le {Q : Consts ι κ} (H : P.QHyps Q) (i : Fin 4 × K × K) (w : (ι → ΞL) × (κ → ΞR)) :
    P.CB V Q i w ^ 2 ≤ P.DB V Q i w := by
  have hα := Q.hα
  have hn := nR_pos Q
  have hp := pR_pos Q
  have hc0 : 0 ≤ P.c0w V w := by unfold c0w; positivity
  have hm := momC_le (P.A0 V) (P.G0 V) (P.c0w V w) P.α kR S.YL.m hc0
  have h8 := P.c0w_pow8_le V (Q := Q) w
  set fL := nR⁻¹ * ∑ i, g0sq P.FL (w.1 i) ^ 4
  set fR := pR⁻¹ * ∑ j, g0sq P.FR (w.2 j) ^ 4
  have hfL : 0 ≤ fL := mul_nonneg (inv_nonneg.2 hn.le) (sum_nonneg fun _ _ => pow_nonneg (sq_nonneg _) _)
  have hfR : 0 ≤ fR := mul_nonneg (inv_nonneg.2 hp.le) (sum_nonneg fun _ _ => pow_nonneg (sq_nonneg _) _)
  have jL : fL ^ 2 ≤ nR⁻¹ * ∑ i, g0sq P.FL (w.1 i) ^ 8 := by
    have h := Real.pow_arith_mean_le_arith_mean_pow univ (fun _ : ι => nR⁻¹) (fun i => g0sq P.FL (w.1 i) ^ 4)
      (fun _ _ => inv_nonneg.2 (Nat.cast_nonneg _)) (by simp [card_univ]; field_simp)
      (fun i _ => pow_nonneg (sq_nonneg _) _) 2
    simp only [← pow_mul] at h
    simpa [fL, mul_sum] using h
  have jR : fR ^ 2 ≤ pR⁻¹ * ∑ j, g0sq P.FR (w.2 j) ^ 8 := by
    have h := Real.pow_arith_mean_le_arith_mean_pow univ (fun _ : κ => pR⁻¹) (fun j => g0sq P.FR (w.2 j) ^ 4)
      (fun _ _ => inv_nonneg.2 (Nat.cast_nonneg _)) (by simp [card_univ]; field_simp)
      (fun i _ => pow_nonneg (sq_nonneg _) _) 2
    simp only [← pow_mul] at h
    simpa [fR, mul_sum] using h
  set F := fL + Q.α⁻¹ ^ 4 * fR
  have hF0 : 0 ≤ F := by positivity
  have hCB : P.CB V Q i w ≤ P.a1 V Q i + b1 Q * F := by
    unfold CB a1 b1
    have h1 : momC (P.A0 V) (P.G0 V) (P.c0w V w) P.α kR S.YL.m ≤
        momC (P.A0 V) (P.G0 V) 0 P.α kR S.YL.m + 2 ^ 16 + 2 ^ 16 * 8 * F := by
      nlinarith
    have := mul_le_mul_of_nonneg_left h1 (by positivity : (0:ℝ) ≤ 8 * (1 + Q.α) ^ 2)
    nlinarith
  have hC0 := P.CB_nonneg V H i w
  have hb : 0 ≤ b1 Q := by unfold b1; positivity
  have hF2 : F ^ 2 ≤ 2 * (nR⁻¹ * ∑ i, g0sq P.FL (w.1 i) ^ 8 + Q.α⁻¹ ^ 8 * (pR⁻¹ * ∑ j, g0sq P.FR (w.2 j) ^ 8)) := by
    have hq : 0 ≤ Q.α⁻¹ ^ 8 := by positivity
    have e : (Q.α⁻¹ ^ 4 * fR) ^ 2 = Q.α⁻¹ ^ 8 * fR ^ 2 := by ring
    have := mul_le_mul_of_nonneg_left jR hq
    nlinarith [sq_nonneg (fL - Q.α⁻¹ ^ 4 * fR)]
  have h2 : P.CB V Q i w ^ 2 ≤ 2 * P.a1 V Q i ^ 2 + 2 * b1 Q ^ 2 * F ^ 2 := by
    have := pow_le_pow_left₀ hC0 hCB 2
    nlinarith [sq_nonneg (P.a1 V Q i - b1 Q * F)]
  unfold DB
  have := mul_le_mul_of_nonneg_left hF2 (by positivity : (0:ℝ) ≤ 2 * b1 Q ^ 2)
  nlinarith

lemma continuous_CB (Q : Consts ι κ) (i : Fin 4 × K × K) : Continuous (P.CB (ι := ι) (κ := κ) V Q i) := by
  unfold CB
  exact (continuous_const.mul ((continuous_momC _ _ _ _ _).comp (P.continuous_c0w V))).add continuous_const

lemma momC_nonneg' (A G α k : ℝ) (m : ℕ) (c : ℝ) (hc : 0 ≤ c) (hα : 0 ≤ α) (hk : 0 ≤ k) :
    0 ≤ momC A G c α k m := by
  unfold momC
  have a1 := (even_two_mul (qe m)).pow_nonneg A
  have a2 := (even_two_mul (qe m)).pow_nonneg (2 * k)
  have g1 := Gauss.gm_nonneg (qe m)
  have g2 := Gauss.gm_nonneg 4
  positivity

lemma Vb_nonneg {Q : Consts ι κ} (H : P.QHyps Q) : 0 ≤ P.Vb V Q 1 := by
  have hα := Q.hα
  have hPα : 0 ≤ P.α := by rw [← H.hα]; exact hα.le
  have hG : 0 ≤ P.G0 V := by
    unfold G0; have := Est.fro_nonneg V.QR; have := Est.fro_nonneg V.QL; positivity
  have hM : 0 ≤ P.Mo V 1 := momC_nonneg' _ _ _ _ _ _ (Real.sqrt_nonneg _) hPα (Nat.cast_nonneg _)
  unfold Vb; positivity

end PopProb

/-! ### The annealed `L²` bound -/

namespace PopProb

variable {S : Cols K} (P : PopProb S τ ΞL ΞR) (V : KP S)

/-- **The constant of `order_L2_ann`.** It does not depend on `n`. -/
noncomputable def CL2 (Q : Consts ι κ) (i : Fin 4 × K × K) : ℝ :=
  P.Vb V Q 1 + 2 * Real.exp (P.Ko V Q 1) ^ 2 * (2 * (vS2 P.FL P.PL V.QR (-V.χR) +
      Q.α * vS2 P.FR P.PR (P.α • V.QL) (-(P.α • V.χL))) + 1) +
    Real.sqrt (3 * ((∫ x, (g0sq P.FL x - ∫ y, g0sq P.FL y ∂P.PL) ^ 4 ∂P.PL) +
      Q.α ^ 2 * ∫ x, (g0sq P.FR x - ∫ y, g0sq P.FR y ∂P.PR) ^ 4 ∂P.PR)) * Real.sqrt (P.DCB V Q i)

lemma memLp_dev4 {σ Ξ : Type*} [Fintype σ] [MeasurableSpace Ξ] (Pm : Measure Ξ) [IsProbabilityMeasure Pm]
    {f : Ξ → ℝ} (hf : MemLp f 4 Pm) : MemLp (fun ξ : σ → Ξ => dev Pm f ξ) 4 (Measure.pi fun _ : σ => Pm) := by
  have mp : ∀ i, MeasurePreserving (Function.eval i) (Measure.pi fun _ : σ => Pm) Pm := fun i =>
    measurePreserving_eval _ i
  exact ((memLp_finsetSum univ fun i _ => hf.comp_measurePreserving (mp i)).const_mul _).sub (memLp_const _)

/-- **`thm:nonconvex`, `lem:var` for the order parameters, annealed**: for i.i.d. row inputs with
`E‖∇f(0;ξ)‖¹⁶ < ∞` on both sides, every entry `i` of `(Γ_L, Γ_R, χ_L, χ_R)` of the MSR action at every `s ∈ [0, 1]` satisfies
`E(ent_i − target_i)² ≤ C/n`, with `E` over the row inputs and the Gaussian variables and `C = CL2` independent of
`n`. No good event for the row inputs is assumed. -/
theorem order_L2_ann [Nonempty ι] [Nonempty κ] {Q : Consts ι κ} (H : P.QHyps Q) (hA : S.A.Nonempty)
    (hV : P.Φ V = V) (m8L : Integrable (fun ξ => g0sq P.FL ξ ^ 8) P.PL)
    (m8R : Integrable (fun ς => g0sq P.FR ς ^ 8) P.PR) (i : Fin 4 × K × K) {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) :
    Integrable (fun q => (Mask.entC (P.inst V q.1.1 q.1.2).core S.A i (θs s q.2) - tgtV V i) ^ 2) (P.PJ ι κ) ∧
    ∫ q, (Mask.entC (P.inst V q.1.1 q.1.2).core S.A i (θs s q.2) - tgtV V i) ^ 2 ∂(P.PJ ι κ) ≤
      P.CL2 V Q i / nR := by
  have := P.pL
  have := P.pR
  have hn := nR_pos Q
  have hp := pR_pos Q
  have hα := Q.hα
  have hsi : 0 ≤ Q.s⁻¹ := inv_nonneg.2 Q.s_pos.le
  have hs2 : Q.s⁻¹ ^ 2 = nR⁻¹ := sq_s_inv Q
  have hpn : pR = nR / Q.α := by rw [← np_ratio Q]; field_simp
  set μL := Measure.pi fun _ : ι => P.PL
  set μR := Measure.pi fun _ : κ => P.PR
  set μW := μL.prod μR
  set γ := gaussPi (NC ι κ K + 1)
  set f : ((ι → ΞL) × (κ → ΞR)) × (Fin (NC ι κ K + 1) → ℝ) → ℝ :=
    fun q => (Mask.entC (P.inst V q.1.1 q.1.2).core S.A i (θs s q.2) - tgtV V i) ^ 2
  have hfc : Continuous f := ((P.continuous_order_s V s i).sub continuous_const).pow 2
  set K1 := P.Ko V Q 1
  -- row moments
  have g0L : ∀ ξ, 0 ≤ g0sq P.FL ξ := fun ξ => sq_nonneg _
  have g0R : ∀ ς, 0 ≤ g0sq P.FR ς := fun ς => sq_nonneg _
  have cL := (continuous_g0sq P.FL).aestronglyMeasurable (μ := P.PL)
  have cR := (continuous_g0sq P.FR).aestronglyMeasurable (μ := P.PR)
  have mL : MemLp (g0sq P.FL) 2 P.PL := memLp_two_of_pow cL g0L (by norm_num) m8L
  have mR : MemLp (g0sq P.FR) 2 P.PR := memLp_two_of_pow cR g0R (by norm_num) m8R
  have mL4 : MemLp (g0sq P.FL) 4 P.PL := memLp_four_of cL (integrable_pow_of_le cL g0L (by norm_num) m8L)
  have mR4 : MemLp (g0sq P.FR) 4 P.PR := memLp_four_of cR (integrable_pow_of_le cR g0R (by norm_num) m8R)
  -- `D_B`
  have iDL : Integrable (fun ξ : ι → ΞL => nR⁻¹ * ∑ i, g0sq P.FL (ξ i) ^ 8) μL := by
    have mp : ∀ i, MeasurePreserving (Function.eval i) μL P.PL := fun i => measurePreserving_eval _ i
    exact (integrable_finsetSum _ fun i _ => ((mp i).integrable_comp m8L.aestronglyMeasurable).2 m8L).const_mul _
  have iDR : Integrable (fun ς : κ → ΞR => pR⁻¹ * ∑ j, g0sq P.FR (ς j) ^ 8) μR := by
    have mp : ∀ j, MeasurePreserving (Function.eval j) μR P.PR := fun j => measurePreserving_eval _ j
    exact (integrable_finsetSum _ fun j _ => ((mp j).integrable_comp m8R.aestronglyMeasurable).2 m8R).const_mul _
  obtain ⟨jL, eL⟩ := int_comp_eval_fst μL μR iDL
  obtain ⟨jR, eR⟩ := int_comp_eval_snd μL μR iDR
  have eL' : ∫ ξ, nR⁻¹ * ∑ i, g0sq P.FL (ξ i) ^ 8 ∂μL = ∫ ξ, g0sq P.FL ξ ^ 8 ∂P.PL :=
    int_avg (τ := ι) P.PL (Y := fun ξ => g0sq P.FL ξ ^ 8) m8L
  have eR' : ∫ ς, pR⁻¹ * ∑ j, g0sq P.FR (ς j) ^ 8 ∂μR = ∫ ς, g0sq P.FR ς ^ 8 ∂P.PR :=
    int_avg (τ := κ) P.PR (Y := fun ς => g0sq P.FR ς ^ 8) m8R
  set fL : (ι → ΞL) × (κ → ΞR) → ℝ := fun w => nR⁻¹ * ∑ i, g0sq P.FL (w.1 i) ^ 8
  set fR : (ι → ΞL) × (κ → ΞR) → ℝ := fun w => pR⁻¹ * ∑ j, g0sq P.FR (w.2 j) ^ 8
  set a0 := 2 * P.a1 V Q i ^ 2
  set b0 := 4 * b1 Q ^ 2
  have eDw : ∀ w, P.DB V Q i w = a0 + b0 * (fL w + Q.α⁻¹ ^ 8 * fR w) := fun w => rfl
  have i1 : Integrable (fun w => fL w + Q.α⁻¹ ^ 8 * fR w) μW := jL.add (jR.const_mul _)
  have i2 : Integrable (fun w => b0 * (fL w + Q.α⁻¹ ^ 8 * fR w)) μW := i1.const_mul b0
  have i3 : Integrable (fun w => a0 + b0 * (fL w + Q.α⁻¹ ^ 8 * fR w)) μW := (integrable_const a0).add i2
  have iD : Integrable (P.DB V Q i) μW := i3.congr (Filter.Eventually.of_forall fun w => (eDw w).symm)
  have eD : ∫ w, P.DB V Q i w ∂μW = P.DCB V Q i := by
    rw [integral_congr_ae (Filter.Eventually.of_forall eDw), integral_add (integrable_const _) i2,
      integral_const_mul b0, integral_add jL (jR.const_mul _), integral_const_mul (Q.α⁻¹ ^ 8)]
    simp only [fL, fR]
    rw [eL, eR, eL', eR']
    simp only [DCB, a0, b0, probReal_univ, integral_const, smul_eq_mul, one_mul]
  have hBc := P.continuous_CB V Q i
  have hB2 : MemLp (P.CB V Q i) 2 μW :=
    (memLp_two_iff_integrable_sq hBc.aestronglyMeasurable).2 (iD.mono' (hBc.pow 2).aestronglyMeasurable
      (Filter.Eventually.of_forall fun w => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact P.CB_sq_le V H i w))
  have hBi : Integrable (P.CB V Q i) μW := hB2.integrable (by norm_num)
  have hBB : ∫ w, P.CB V Q i w ^ 2 ∂μW ≤ P.DCB V Q i := by
    rw [← eD]
    exact integral_mono ((memLp_two_iff_integrable_sq hBc.aestronglyMeasurable).1 hB2) iD
      fun w => P.CB_sq_le V H i w
  -- Fubini
  have hint : Integrable f (P.PJ ι κ) := by
    refine (integrable_prod_iff hfc.aestronglyMeasurable).2 ⟨Filter.Eventually.of_forall fun w =>
      P.integrable_entsq_w V (Q := Q) w i _ s, ?_⟩
    refine hBi.mono' (hfc.norm.aestronglyMeasurable.integral_prod_right')
      (Filter.Eventually.of_forall fun w => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun g => norm_nonneg _)]
    have e : ∫ g, ‖f (w, g)‖ ∂γ = ∫ g, f (w, g) ∂γ :=
      integral_congr_ae (Filter.Eventually.of_forall fun g => by
        show ‖f (w, g)‖ = f (w, g)
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)])
    rw [e]
    exact P.L_crude V H w i hs
  set L : (ι → ΞL) × (κ → ΞR) → ℝ := fun w => ∫ g, f (w, g) ∂γ
  have hLi : Integrable L μW := hint.integral_prod_left
  have e0 : ∫ q, f q ∂(P.PJ ι κ) = ∫ w, L w ∂μW := integral_prod _ hint
  -- `δ²`
  obtain ⟨dL, _⟩ := int_devSum (σ := ι) P.FL P.PL V.QR (-V.χR) V.sokL mL
  obtain ⟨dR, _⟩ := int_devSum (σ := κ) P.FR P.PR (P.α • V.QL) (-(P.α • V.χL)) (V.sokR P.α) mR
  obtain ⟨k1, _⟩ := int_comp_eval_fst μL μR dL
  obtain ⟨k2, _⟩ := int_comp_eval_snd μL μR dR
  have hδi : Integrable (P.δw V) μW := k1.add k2
  obtain ⟨sL, sL'⟩ := int_devSum_sq (σ := ι) P.FL P.PL V.QR (-V.χR) V.sokL mL
  obtain ⟨sR, sR'⟩ := int_devSum_sq (σ := κ) P.FR P.PR (P.α • V.QL) (-(P.α • V.χL)) (V.sokR P.α) mR
  obtain ⟨l1, l1'⟩ := int_comp_eval_fst μL μR sL
  obtain ⟨l2, l2'⟩ := int_comp_eval_snd μL μR sR
  set vL := vS2 P.FL P.PL V.QR (-V.χR)
  set vR := vS2 P.FR P.PR (P.α • V.QL) (-(P.α • V.χL))
  have key : ∀ a b : ℝ, (a + b) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := fun a b => by nlinarith [sq_nonneg (a - b)]
  set DL : (ι → ΞL) × (κ → ΞR) → ℝ := fun w => devSum P.FL P.PL V.QR (-V.χR) w.1
  set DR : (ι → ΞL) × (κ → ΞR) → ℝ := fun w => devSum P.FR P.PR (P.α • V.QL) (-(P.α • V.χL)) w.2
  have hδ2b : ∀ w, P.δw V w ^ 2 ≤ 2 * DL w ^ 2 + 2 * DR w ^ 2 := fun w => key _ _
  have l1c : Integrable (fun w => 2 * DL w ^ 2) μW := l1.const_mul 2
  have l2c : Integrable (fun w => 2 * DR w ^ 2) μW := l2.const_mul 2
  have j12 : Integrable (fun w => 2 * DL w ^ 2 + 2 * DR w ^ 2) μW := l1c.add l2c
  have am : AEStronglyMeasurable (fun w => P.δw V w ^ 2) μW := hδi.aestronglyMeasurable.pow 2
  have hδ2i : Integrable (fun w => P.δw V w ^ 2) μW :=
    j12.mono' am (Filter.Eventually.of_forall fun w => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hδ2b w)
  have hδ2 : ∫ w, P.δw V w ^ 2 ∂μW ≤ 2 * (vL + Q.α * vR) * nR⁻¹ := by
    have e1 : ∫ w, DL w ^ 2 ∂μW ≤ vL / nR := l1'.trans_le sL'
    have e2 : ∫ w, DR w ^ 2 ∂μW ≤ vR / pR := l2'.trans_le sR'
    calc ∫ w, P.δw V w ^ 2 ∂μW ≤ ∫ w, (2 * DL w ^ 2 + 2 * DR w ^ 2) ∂μW := integral_mono hδ2i j12 hδ2b
      _ = 2 * ∫ w, DL w ^ 2 ∂μW + 2 * ∫ w, DR w ^ 2 ∂μW := by
          rw [integral_add l1c l2c, integral_const_mul, integral_const_mul]
      _ ≤ 2 * (vL / nR) + 2 * (vR / pR) := by linarith
      _ = 2 * (vL + Q.α * vR) * nR⁻¹ := by rw [hpn]; field_simp
  -- the bad event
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
  have hm4L : 0 ≤ m4L := integral_nonneg fun x => (even_two_mul 2).pow_nonneg _
  have hm4R : 0 ≤ m4R := integral_nonneg fun x => (even_two_mul 2).pow_nonneg _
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
  have hE : μW.real E ≤ 3 * (m4L + Q.α ^ 2 * m4R) * nR⁻¹ ^ 2 := by
    rw [← integral_indicator_one hEm]
    have hpt : ∀ w, E.indicator (fun _ => (1:ℝ)) w ≤
        dev P.PL (g0sq P.FL) w.1 ^ 4 + dev P.PR (g0sq P.FR) w.2 ^ 4 := fun w => by
      have a : 0 ≤ dev P.PL (g0sq P.FL) w.1 ^ 4 := (even_two_mul 2).pow_nonneg _
      have b : 0 ≤ dev P.PR (g0sq P.FR) w.2 ^ 4 := (even_two_mul 2).pow_nonneg _
      have aa : |dev P.PL (g0sq P.FL) w.1| ^ 4 = dev P.PL (g0sq P.FL) w.1 ^ 4 := (even_two_mul 2).pow_abs _
      have bb : |dev P.PR (g0sq P.FR) w.2| ^ 4 = dev P.PR (g0sq P.FR) w.2 ^ 4 := (even_two_mul 2).pow_abs _
      by_cases hw : w ∈ E
      · rw [Set.indicator_of_mem hw]
        rcases hw with h | h
        · have h' : (1:ℝ) ≤ |dev P.PL (g0sq P.FL) w.1| ^ 4 := one_le_pow₀ h
          linarith
        · have h' : (1:ℝ) ≤ |dev P.PR (g0sq P.FR) w.2| ^ 4 := one_le_pow₀ h
          linarith
      · rw [Set.indicator_of_notMem hw]; linarith
    have n12 : Integrable (fun w : (ι → ΞL) × (κ → ΞR) =>
      dev P.PL (g0sq P.FL) w.1 ^ 4 + dev P.PR (g0sq P.FR) w.2 ^ 4) μW := n1.add n2
    refine (integral_mono ((integrable_const (1:ℝ)).indicator hEm) n12 hpt).trans ?_
    rw [integral_add n1 n2, n1', n2']
    have : 3 * m4R / pR ^ 2 = 3 * Q.α ^ 2 * m4R * nR⁻¹ ^ 2 := by rw [hpn]; field_simp
    rw [this] at f4R
    have : 3 * m4L / nR ^ 2 = 3 * m4L * nR⁻¹ ^ 2 := by field_simp
    linarith
  -- pointwise
  have hVb := P.Vb_nonneg V H
  set G : (ι → ΞL) × (κ → ΞR) → ℝ := fun w =>
    P.Vb V Q 1 / nR + 2 * Real.exp K1 ^ 2 * (P.δw V w ^ 2 + Q.s⁻¹ ^ 2)
  have hG0 : ∀ w, 0 ≤ G w := fun w => by simp only [G]; positivity
  have hpt : ∀ w, L w ≤ G w + E.indicator (P.CB V Q i) w := fun w => by
    by_cases hw : w ∈ E
    · rw [Set.indicator_of_mem hw]
      have := hG0 w
      have := P.L_crude V H w i hs
      simp only [L, f]
      linarith
    · rw [Set.indicator_of_notMem hw, add_zero]
      simp only [E, Set.mem_union, Set.mem_setOf_eq, not_or, not_le] at hw
      exact P.L_good V H hA hV ⟨hw.1.le, hw.2.le⟩ i hs
  have hGi : Integrable G μW := (integrable_const _).add ((hδ2i.add (integrable_const _)).const_mul _)
  have hind : Integrable (E.indicator (P.CB V Q i)) μW := hBi.indicator hEm
  have hCS := integral_indicator_le_sqrt μW hEm (P.CB_nonneg V H i) hB2
  have hrhs : Integrable (fun w => G w + E.indicator (P.CB V Q i) w) μW := hGi.add hind
  refine ⟨hint, ?_⟩
  rw [e0]
  refine (integral_mono hLi hrhs hpt).trans ?_
  rw [integral_add hGi hind]
  have eG : ∫ w, G w ∂μW = P.Vb V Q 1 / nR + 2 * Real.exp K1 ^ 2 * (∫ w, P.δw V w ^ 2 ∂μW + Q.s⁻¹ ^ 2) := by
    have q1 : Integrable (fun w => P.δw V w ^ 2 + Q.s⁻¹ ^ 2) μW := hδ2i.add (integrable_const _)
    have q2 : Integrable (fun w => 2 * Real.exp K1 ^ 2 * (P.δw V w ^ 2 + Q.s⁻¹ ^ 2)) μW := q1.const_mul _
    simp only [G]
    rw [integral_add (integrable_const _) q2, integral_const_mul,
      integral_add hδ2i (integrable_const _), integral_const, integral_const]
    simp only [probReal_univ, one_smul]
  rw [eG]
  have hE' : Real.sqrt (μW.real E) ≤ Real.sqrt (3 * (m4L + Q.α ^ 2 * m4R)) * nR⁻¹ := by
    have hv : 0 ≤ 3 * (m4L + Q.α ^ 2 * m4R) := by positivity
    rw [← Real.sqrt_sq (inv_nonneg.2 hn.le), ← Real.sqrt_mul hv]
    exact Real.sqrt_le_sqrt hE
  have hD' : Real.sqrt (∫ w, P.CB V Q i w ^ 2 ∂μW) ≤ Real.sqrt (P.DCB V Q i) := Real.sqrt_le_sqrt hBB
  have t2 := mul_le_mul hE' hD' (Real.sqrt_nonneg _) (by positivity)
  have hK := Real.exp_pos K1
  have t1 := mul_le_mul_of_nonneg_left (add_le_add_right hδ2 (Q.s⁻¹ ^ 2)) (by positivity :
    (0:ℝ) ≤ 2 * Real.exp K1 ^ 2)
  have eC : P.Vb V Q 1 / nR + 2 * Real.exp K1 ^ 2 * (2 * (vL + Q.α * vR) * nR⁻¹ + Q.s⁻¹ ^ 2) +
      Real.sqrt (3 * (m4L + Q.α ^ 2 * m4R)) * nR⁻¹ * Real.sqrt (P.DCB V Q i) = P.CL2 V Q i / nR := by
    rw [hs2]
    simp only [CL2, K1, vL, vR, m4L, m4R]
    field_simp
  linarith

/-- **`E|ent_i − target_i| ≤ √C/√n`**, jointly over the row inputs and `X`. -/
theorem order_L1_ann [Nonempty ι] [Nonempty κ] {Q : Consts ι κ} (H : P.QHyps Q) (hA : S.A.Nonempty)
    (hV : P.Φ V = V) (m8L : Integrable (fun ξ => g0sq P.FL ξ ^ 8) P.PL)
    (m8R : Integrable (fun ς => g0sq P.FR ς ^ 8) P.PR) (i : Fin 4 × K × K) {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) :
    ∫ q, |Mask.entC (P.inst V q.1.1 q.1.2).core S.A i (θs s q.2) - tgtV V i| ∂(P.PJ ι κ) ≤
      Real.sqrt (P.CL2 V Q i) * Q.s⁻¹ := by
  have := P.pL
  have := P.pR
  obtain ⟨hi, hb⟩ := P.order_L2_ann V H hA hV m8L m8R i hs
  set h := fun q : ((ι → ΞL) × (κ → ΞR)) × (Fin (NC ι κ K + 1) → ℝ) =>
    Mask.entC (P.inst V q.1.1 q.1.2).core S.A i (θs s q.2) - tgtV V i
  have hc : Continuous h := (P.continuous_order_s V s i).sub continuous_const
  have hm : MemLp (fun q => |h q|) 2 (P.PJ ι κ) :=
    (memLp_two_iff_integrable_sq hc.abs.aestronglyMeasurable).2
      (hi.congr (Filter.Eventually.of_forall fun q => (sq_abs (h q)).symm))
  have hv := variance_nonneg (fun q => |h q|) (P.PJ ι κ)
  rw [variance_eq_sub hm] at hv
  have e : ∫ q, ((fun q => |h q|) ^ 2) q ∂(P.PJ ι κ) = ∫ q, h q ^ 2 ∂(P.PJ ι κ) := by
    congr 1; ext q; simp only [Pi.pow_apply, sq_abs]
  rw [e] at hv
  have h1 : (∫ q, |h q| ∂(P.PJ ι κ)) ^ 2 ≤ P.CL2 V Q i / nR := by linarith
  have h0 : 0 ≤ ∫ q, |h q| ∂(P.PJ ι κ) := integral_nonneg fun q => abs_nonneg _
  calc ∫ q, |h q| ∂(P.PJ ι κ) = Real.sqrt ((∫ q, |h q| ∂(P.PJ ι κ)) ^ 2) := (Real.sqrt_sq h0).symm
    _ ≤ Real.sqrt (P.CL2 V Q i / nR) := Real.sqrt_le_sqrt h1
    _ = Real.sqrt (P.CL2 V Q i) * Q.s⁻¹ := by
        rw [Real.sqrt_div' _ (Nat.cast_nonneg _), div_eq_mul_inv]; rfl

end PopProb

end FrozenCGMT.MSR
