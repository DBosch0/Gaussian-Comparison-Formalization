/-
**`thm:nonconvex`: annealed `lem:var` and `cor:obs-smooth` (variance & tail parts)**, jointly over the i.i.d. row
inputs and `X`, for every `s ∈ [0, 1]`.

1. **General smooth observables** (`o : Frozen.Obs Sp` with `‖∇ζ(z)‖ ≤ C_ζ n^{-1/2}(1 + ‖z‖/√n)^q` and
   `‖∇²ζ(z)‖ ≤ C_ζ n⁻¹(1 + ‖z‖/√n)^q`, independent of row inputs, under `E‖∇f(0;ξ)‖^{16(q+1)} < ∞`):
   - `obs_L2_transfer_ann`: `E_{w,g}[(ζ(x_s) − E_g ζ(x_0))²] ≤ C / n`, with `C` independent of `n`;
   - `obs_L2_var_tail_ann`: if `Var_w(E_g ζ(x_0)) ≤ V₀ / n`, then
     `E_{w,g}[(ζ(x_s) − E_{w,g} ζ(x_0))²] ≤ (2C + 2V₀)/n`, `Var_{w,g}(ζ(x_s)) ≤ (2C + 2V₀)/n`, and
     `P_{w,g}(|ζ(x_s) − E_{w,g} ζ(x_0)| ≥ t/√n) ≤ (2C + 2V₀)/t²`.
2. **Row averages (`lem:var` for `n⁻¹Σ_i φ(ℓ_i(x_s))` and `p⁻¹Σ_j φ(ρ_j(x_s))`)**:
   for every `φ : RowFn K` (`‖∇φ(0)‖ ≤ h₁`, `‖∇²φ‖ ≤ h₂`) and `E‖∇f(0;ξ)‖^{32} < ∞`, at `s = 0` the row average is
   an i.i.d. average (`mean_L`, `mean_R`), so `Var_w(E_g Φ(x_0)) = O(1/n)` holds automatically (`avg_dev_sq`).
   Hence unconditionally (`rowAvgL_L2_var_tail_ann`, `rowAvgR_L2_var_tail_ann`) for every `s ∈ [0, 1]`, with
   constants independent of `n`.
3. **Value (`lem:var` for `V(s)`)**: `Var_{w,g}(V(s)) = 0` (`value_var_ann_zero`), since `V(s) ≡ 0` for MSR actions.
4. **GD & SGD specializations**: `GDPop.obs_L2_transfer_ann_gd`, `GDPop.rowAvgL_var_ann_gd`, `GDPop.rowAvgR_var_ann_gd`,
   `SGDPop.obs_L2_transfer_ann_sgd`, `SGDPop.rowAvgL_var_ann_sgd`, `SGDPop.rowAvgR_var_ann_sgd`.
-/
import FrozenCGMT.MSR.OrderL2
import FrozenCGMT.MSR.ObsAnnGD
import FrozenCGMT.MSR.Value
import FrozenCGMT.Frozen.RowObs

open Matrix Finset RealInnerProductSpace FrozenCGMT.Gauss MeasureTheory WithLp ProbabilityTheory

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000

namespace FrozenCGMT.MSR

open FrozenCGMT.Bridge
open FrozenCGMT.Est (Consts)

variable {ι κ K τ : Type*} [Fintype ι] [Fintype κ] [Fintype K] [Fintype τ]
  [DecidableEq ι] [DecidableEq κ] [DecidableEq K]
variable {ΞL ΞR : Type*} [TopologicalSpace ΞL] [MeasurableSpace ΞL] [OpensMeasurableSpace ΞL]
  [SecondCountableTopology ΞL] [TopologicalSpace ΞR] [MeasurableSpace ΞR] [OpensMeasurableSpace ΞR]
  [SecondCountableTopology ΞR]

local notation "nR" => (Fintype.card ι : ℝ)
local notation "pR" => (Fintype.card κ : ℝ)
local notation "θs" => Frozen.Core.thS
local notation "Sp" => EuclideanSpace ℝ ((ι ⊕ κ) × K)

namespace PopProb

variable {S : Cols K} (P : PopProb S τ ΞL ΞR) (V : KP S)

/-! ### 1. Quenched variance and `L²` transfer on `E₁` -/

/-- Quenched variance on `E₁`: `Var_g(ζ(x_s)) ≤ KVar(1) · R² / n`. -/
lemma obs_var_E1 {Q : Consts ι κ} (H : P.QHyps Q) {w : (ι → ΞL) × (κ → ΞR)} (hw : P.E1 w)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) (o : Frozen.Obs Sp) {Cζ : ℝ} (hC : 0 ≤ Cζ) (q : ℕ)
    (h1 : ∀ z, ‖o.gΦ z‖ ≤ Cζ / Q.s * (1 + ‖z‖ / Q.s) ^ q) :
    ∫ g, o.Φ ((P.inst V w.1 w.2).core.X (θs s g)) ^ 2 ∂(gaussPi (NC ι κ K + 1)) -
      (∫ g, o.Φ ((P.inst V w.1 w.2).core.X (θs s g)) ∂(gaussPi (NC ι κ K + 1))) ^ 2 ≤
      P.KVar V Q 1 * (Cζ * Real.sqrt (Real.sqrt (P.MoR V 1 (q + 1)))) ^ 2 / nR := by
  set R := Cζ * Real.sqrt (Real.sqrt (P.MoR V 1 (q + 1)))
  have hs0 := Q.s_pos
  have hR : 0 ≤ R := mul_nonneg hC (Real.sqrt_nonneg _)
  have m1 : ∫ g, ‖o.gΦ ((P.inst V w.1 w.2).core.X (θs s g))‖ ^ 4 ∂(gaussPi (NC ι κ K + 1)) ≤
      (R / Q.s) ^ 4 := by
    refine (P.growth_E1 V H hw q (F := fun z => ‖o.gΦ z‖) (div_nonneg hC hs0.le)
      (fun z => norm_nonneg _) h1 hs).trans (le_of_eq ?_)
    simp only [R]; ring
  have h := Mask.obsC_var_general ((P.inst V w.1 w.2).bhyps H.h3 H.h4 H.hQ) hs
    (P.moment4_E1 V H.hα hw hs) o (div_nonneg hR hs0.le) m1
  rw [P.G0C_inst H.hα] at h
  refine h.trans (le_of_eq ?_)
  unfold KVar
  rw [div_pow, Q.s_sq]
  ring

/-- Quenched `L²` transfer on `E₁`: `E_g[(ζ(x_s) − E_g ζ(x₀))²] ≤ (KVar(1) R² + 2 A²) / n + 2 B² δ(w)²`. -/
lemma obs_L2_E1 {Q : Consts ι κ} (H : P.QHyps Q) (hA : S.A.Nonempty) (hV : P.Φ V = V)
    {w : (ι → ΞL) × (κ → ΞR)} (hw : P.E1 w) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1)
    (o : Frozen.Obs Sp) {Cζ : ℝ} (hC : 0 ≤ Cζ) (q : ℕ)
    (h1 : ∀ z, ‖o.gΦ z‖ ≤ Cζ / Q.s * (1 + ‖z‖ / Q.s) ^ q)
    (h2 : ∀ z, ‖fderiv ℝ o.gΦ z‖ ≤ Cζ / nR * (1 + ‖z‖ / Q.s) ^ q) :
    let γ := gaussPi (NC ι κ K + 1)
    let R := Cζ * Real.sqrt (Real.sqrt (P.MoR V 1 (q + 1)))
    let K1 := P.Ko V Q 1
    let a1 := (P.L0E V Q + P.L1E V Q * (Real.exp K1 + 1)) * (2 * R)
    let a2 := P.L1E V Q * (Real.exp K1 + 1) * (2 * R)
    ∫ g, (o.Φ ((P.inst V w.1 w.2).core.X (θs s g)) -
        ∫ g', o.Φ ((P.inst V w.1 w.2).core.X (θs 0 g')) ∂γ) ^ 2 ∂γ ≤
      (P.KVar V Q 1 * R ^ 2 + 2 * a1 ^ 2) / nR + 2 * a2 ^ 2 * P.δw V w ^ 2 := by
  intro γ R K1 a1 a2
  set m := (P.inst V w.1 w.2).core
  set f : (Fin (NC ι κ K + 1) → ℝ) → ℝ := fun g => o.Φ (m.X (θs s g))
  set μs := ∫ g, f g ∂γ
  set μ0 := ∫ g, o.Φ (m.X (θs 0 g)) ∂γ
  have hfc : Continuous f := (continuous_iff_continuousAt.2 fun z => (o.hΦ z).continuousAt).comp
    (m.contDiff_X.continuous.comp (Frozen.Core.continuous_th _ _))
  have hfpg : PolyGrowth f := m.pg_comp_X (Real.sqrt s) (Real.sqrt (1 - s)) o.p0
  have hf1 : Integrable f γ := hfpg.integrable hfc.aestronglyMeasurable
  have hf2 : Integrable (fun g => f g ^ 2) γ := (hfpg.pow 2).integrable (hfc.pow 2).aestronglyMeasurable
  have hbias_var : ∫ g, (f g - μ0) ^ 2 ∂γ =
      (∫ g, f g ^ 2 ∂γ - μs ^ 2) + (μs - μ0) ^ 2 := by
    have heq : (fun g => (f g - μ0) ^ 2) = fun g => (f g ^ 2 - (2 * μ0) * f g) + μ0 ^ 2 := by
      ext g; ring
    have hsub : Integrable (fun g => f g ^ 2 - (2 * μ0) * f g) γ := hf2.sub (hf1.const_mul (2 * μ0))
    rw [heq, integral_add hsub (integrable_const (μ0 ^ 2)),
      integral_sub hf2 (hf1.const_mul (2 * μ0)), integral_const_mul, integral_const]
    simp only [probReal_univ, one_smul]
    show (∫ g, f g ^ 2 ∂γ) - 2 * μ0 * μs + μ0 ^ 2 = (∫ g, f g ^ 2 ∂γ - μs ^ 2) + (μs - μ0) ^ 2
    ring
  change ∫ g, (f g - μ0) ^ 2 ∂γ ≤ _
  rw [hbias_var]
  have hv := P.obs_var_E1 V H hw hs o hC q h1
  have hb := P.obs_E1 V H hA hV hw hs o hC q h1 h2
  have hs0 := Q.s_pos
  have hsplit : (P.L0E V Q + P.L1E V Q * P.Ebw V Q w) * (2 * R) / Q.s = a1 / Q.s + a2 * P.δw V w := by
    simp only [a1, a2, Ebw, K1]
    field_simp [hs0.ne']
    ring
  have hb2 : (μs - μ0) ^ 2 ≤ 2 * a1 ^ 2 / nR + 2 * a2 ^ 2 * P.δw V w ^ 2 := by
    have hsq : (μs - μ0) ^ 2 ≤ (a1 / Q.s + a2 * P.δw V w) ^ 2 := by
      rw [← sq_abs (μs - μ0), ← hsplit]
      exact pow_le_pow_left₀ (abs_nonneg _) hb 2
    have h2ab : (a1 / Q.s + a2 * P.δw V w) ^ 2 ≤ 2 * (a1 / Q.s) ^ 2 + 2 * (a2 * P.δw V w) ^ 2 := by
      nlinarith [sq_nonneg (a1 / Q.s - a2 * P.δw V w)]
    refine (hsq.trans h2ab).trans (le_of_eq ?_)
    rw [div_pow, mul_pow, Q.s_sq]
    ring
  have hadd : P.KVar V Q 1 * R ^ 2 / nR + (2 * a1 ^ 2 / nR + 2 * a2 ^ 2 * P.δw V w ^ 2) =
      (P.KVar V Q 1 * R ^ 2 + 2 * a1 ^ 2) / nR + 2 * a2 ^ 2 * P.δw V w ^ 2 := by ring
  linarith

/-! ### 2. Crude `L²` bound and integrability helpers -/

/-- Crude `L²` bound for every row input: `8(|ζ(0)|² + C_ζ² M_w)`. -/
noncomputable def BO2 (o : Frozen.Obs Sp) (Cζ : ℝ) (q : ℕ) (w : (ι → ΞL) × (κ → ΞR)) : ℝ :=
  8 * (|o.Φ 0| ^ 2 + Cζ ^ 2 * P.Mw V q w)

/-- Dominator for `BO2²`. -/
noncomputable def DO2 (Q : Consts ι κ) (o : Frozen.Obs Sp) (Cζ : ℝ) (q : ℕ) (w : (ι → ΞL) × (κ → ΞR)) : ℝ :=
  128 * |o.Φ 0| ^ 4 + 256 * Cζ ^ 4 * P.aM V q ^ 2 +
    256 * Cζ ^ 4 * bM q ^ 2 * 2 ^ (8 * (q + 1)) *
      (nR⁻¹ * ∑ i, g0sq P.FL (w.1 i) ^ (8 * (q + 1)) +
        Q.α⁻¹ ^ (8 * (q + 1)) * (pR⁻¹ * ∑ j, g0sq P.FR (w.2 j) ^ (8 * (q + 1))))

/-- `∫ DO2` (independent of `n`). -/
noncomputable def DCO2 (Q : Consts ι κ) (o : Frozen.Obs Sp) (Cζ : ℝ) (q : ℕ) : ℝ :=
  128 * |o.Φ 0| ^ 4 + 256 * Cζ ^ 4 * P.aM V q ^ 2 +
    256 * Cζ ^ 4 * bM q ^ 2 * 2 ^ (8 * (q + 1)) *
      ((∫ ξ, g0sq P.FL ξ ^ (8 * (q + 1)) ∂P.PL) +
        Q.α⁻¹ ^ (8 * (q + 1)) * ∫ ς, g0sq P.FR ς ^ (8 * (q + 1)) ∂P.PR)

lemma BO2_nonneg {Q : Consts ι κ} (H : P.QHyps Q) (o : Frozen.Obs Sp) (Cζ : ℝ) (q : ℕ)
    (w : (ι → ΞL) × (κ → ΞR)) : 0 ≤ P.BO2 V o Cζ q w := by
  have := P.Mw_nonneg V H q w
  unfold BO2; positivity

lemma BO2_sq_le {Q : Consts ι κ} (H : P.QHyps Q) (o : Frozen.Obs Sp) (Cζ : ℝ) (q : ℕ)
    (w : (ι → ΞL) × (κ → ΞR)) : P.BO2 V o Cζ q w ^ 2 ≤ P.DO2 V Q o Cζ q w := by
  set N := 8 * (q + 1)
  have hM := P.Mw_le V (Q := Q) q w
  have hM0 := P.Mw_nonneg V H q w
  have hc := P.c0w_pow_le V (Q := Q) N w
  have e : 2 * N = N * 2 := mul_comm 2 N
  set b := bM q
  set c := P.c0w V w ^ N
  set F := nR⁻¹ * ∑ i, g0sq P.FL (w.1 i) ^ N + Q.α⁻¹ ^ N * (pR⁻¹ * ∑ j, g0sq P.FR (w.2 j) ^ N)
  have hM2 : P.Mw V q w ^ 2 ≤ 2 * P.aM V q ^ 2 + 2 * b ^ 2 * c ^ 2 := by
    have h := pow_le_pow_left₀ hM0 hM 2
    nlinarith [sq_nonneg (P.aM V q - b * c)]
  have hc2 : c ^ 2 ≤ 2 ^ N * F := by
    calc c ^ 2 = P.c0w V w ^ (N * 2) := (pow_mul _ _ _).symm
      _ = P.c0w V w ^ (2 * N) := by rw [e]
      _ ≤ 2 ^ N * F := hc
  unfold BO2 DO2
  have h1 : (8 * (|o.Φ 0| ^ 2 + Cζ ^ 2 * P.Mw V q w)) ^ 2 ≤
      128 * |o.Φ 0| ^ 4 + 128 * Cζ ^ 4 * P.Mw V q w ^ 2 := by
    nlinarith [sq_nonneg (|o.Φ 0| ^ 2 - Cζ ^ 2 * P.Mw V q w)]
  have h2 := mul_le_mul_of_nonneg_left hM2 (by positivity : (0 : ℝ) ≤ 128 * Cζ ^ 4)
  have h3 := mul_le_mul_of_nonneg_left hc2 (by positivity : (0 : ℝ) ≤ 256 * Cζ ^ 4 * b ^ 2)
  nlinarith

lemma int_sq_obs_w {Q : Consts ι κ} (H : P.QHyps Q) (w : (ι → ΞL) × (κ → ΞR)) (o : Frozen.Obs Sp)
    {Cζ : ℝ} (hC : 0 ≤ Cζ) (q : ℕ) (h1 : ∀ z, ‖o.gΦ z‖ ≤ Cζ / Q.s * (1 + ‖z‖ / Q.s) ^ q)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    ∫ g, o.Φ ((P.inst V w.1 w.2).core.X (θs s g)) ^ 2 ∂(gaussPi (NC ι κ K + 1)) ≤
      2 * (|o.Φ 0| ^ 2 + Cζ ^ 2 * P.Mw V q w) := by
  set m := (P.inst V w.1 w.2).core
  set γ := gaussPi (NC ι κ K + 1)
  have hB := (P.inst V w.1 w.2).bhyps H.h3 H.h4 H.hQ
  have hfc : Continuous fun g => o.Φ (m.X (θs s g)) :=
    (continuous_iff_continuousAt.2 fun z => (o.hΦ z).continuousAt).comp
      (m.contDiff_X.continuous.comp (Frozen.Core.continuous_th _ _))
  have hf2 : Integrable (fun g => o.Φ (m.X (θs s g)) ^ 2) γ :=
    ((m.pg_comp_X (Real.sqrt s) (Real.sqrt (1 - s)) o.p0).pow 2).integrable (hfc.pow 2).aestronglyMeasurable
  have hi := (Mask.pg_Wt_s m s (4 * (q + 1))).integrable
    (Mask.continuous_Wt_s m s (4 * (q + 1))).aestronglyMeasurable
  have hrhs : Integrable (fun g => 2 * |o.Φ 0| ^ 2 + 2 * Cζ ^ 2 * Mask.Wt m (θs s g) ^ (4 * (q + 1))) γ :=
    (integrable_const _).add (hi.const_mul _)
  refine (integral_mono hf2 hrhs fun g => ?_).trans ?_
  · show o.Φ (m.X (θs s g)) ^ 2 ≤ 2 * |o.Φ 0| ^ 2 + 2 * Cζ ^ 2 * Mask.Wt m (θs s g) ^ (4 * (q + 1))
    have hW1 := Mask.one_le_Wt hB (θs s g)
    have hk : 1 ≤ m.κb (θs s g) ^ 5 := one_le_pow₀ (hB.hκ _)
    have hZ0 : 0 ≤ 1 + ‖m.X (θs s g)‖ / Q.s := by have := Q.s_pos; positivity
    have hZ : 1 + ‖m.X (θs s g)‖ / Q.s ≤ Mask.Wt m (θs s g) := le_mul_of_one_le_left hZ0 hk
    have ha := abs_obs_le o hC q h1 (m.X (θs s g))
    have ha2 : o.Φ (m.X (θs s g)) ^ 2 ≤ 2 * |o.Φ 0| ^ 2 + 2 * Cζ ^ 2 * ((1 + ‖m.X (θs s g)‖ / Q.s) ^ (q + 1)) ^ 2 := by
      have hsq : o.Φ (m.X (θs s g)) ^ 2 ≤ (|o.Φ 0| + Cζ * (1 + ‖m.X (θs s g)‖ / Q.s) ^ (q + 1)) ^ 2 := by
        rw [← sq_abs (o.Φ _)]
        exact pow_le_pow_left₀ (abs_nonneg _) ha 2
      nlinarith [sq_nonneg (|o.Φ 0| - Cζ * (1 + ‖m.X (θs s g)‖ / Q.s) ^ (q + 1))]
    have hb : ((1 + ‖m.X (θs s g)‖ / Q.s) ^ (q + 1)) ^ 2 ≤ Mask.Wt m (θs s g) ^ (4 * (q + 1)) := by
      rw [← pow_mul]
      exact (pow_le_pow_left₀ hZ0 hZ _).trans (pow_le_pow_right₀ hW1 (by omega))
    have := mul_le_mul_of_nonneg_left hb (by positivity : (0 : ℝ) ≤ 2 * Cζ ^ 2)
    linarith
  · rw [integral_add (integrable_const (2 * |o.Φ 0| ^ 2)) (hi.const_mul (2 * Cζ ^ 2)),
      integral_const_mul (2 * Cζ ^ 2), integral_const]
    simp only [probReal_univ, one_smul]
    have hmw : ∫ g, Mask.Wt m (θs s g) ^ (4 * (q + 1)) ∂γ ≤ P.Mw V q w := P.moments_w V H.hα w q hs
    have hmul := mul_le_mul_of_nonneg_left hmw (by positivity : (0 : ℝ) ≤ 2 * Cζ ^ 2)
    calc 2 * |o.Φ 0| ^ 2 + 2 * Cζ ^ 2 * ∫ g, Mask.Wt m (θs s g) ^ (4 * (q + 1)) ∂γ
        ≤ 2 * |o.Φ 0| ^ 2 + 2 * Cζ ^ 2 * P.Mw V q w := by linarith
      _ = 2 * (|o.Φ 0| ^ 2 + Cζ ^ 2 * P.Mw V q w) := by ring

lemma obs_L2_crude {Q : Consts ι κ} (H : P.QHyps Q) (w : (ι → ΞL) × (κ → ΞR))
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) (o : Frozen.Obs Sp) {Cζ : ℝ} (hC : 0 ≤ Cζ) (q : ℕ)
    (h1 : ∀ z, ‖o.gΦ z‖ ≤ Cζ / Q.s * (1 + ‖z‖ / Q.s) ^ q) :
    let γ := gaussPi (NC ι κ K + 1)
    ∫ g, (o.Φ ((P.inst V w.1 w.2).core.X (θs s g)) -
        ∫ g', o.Φ ((P.inst V w.1 w.2).core.X (θs 0 g')) ∂γ) ^ 2 ∂γ ≤ P.BO2 V o Cζ q w := by
  intro γ
  set m := (P.inst V w.1 w.2).core
  set μ0 := ∫ g, o.Φ (m.X (θs 0 g)) ∂γ
  have hfc : ∀ t, Continuous fun g => o.Φ (m.X (θs t g)) := fun t =>
    (continuous_iff_continuousAt.2 fun z => (o.hΦ z).continuousAt).comp
      (m.contDiff_X.continuous.comp (Frozen.Core.continuous_th _ _))
  have hf2 : ∀ t, Integrable (fun g => o.Φ (m.X (θs t g)) ^ 2) γ := fun t =>
    ((m.pg_comp_X (Real.sqrt t) (Real.sqrt (1 - t)) o.p0).pow 2).integrable
      ((hfc t).pow 2).aestronglyMeasurable
  have hdiff2 : Integrable (fun g => (o.Φ (m.X (θs s g)) - μ0) ^ 2) γ := by
    have h1' := P.integrable_obs_w V w o s
    have : (fun g => (o.Φ (m.X (θs s g)) - μ0) ^ 2) =
        fun g => o.Φ (m.X (θs s g)) ^ 2 - 2 * μ0 * o.Φ (m.X (θs s g)) + μ0 ^ 2 := by
      ext g; ring
    rw [this]
    exact ((hf2 s).sub (h1'.const_mul _)).add (integrable_const _)
  have hμ0sq : μ0 ^ 2 ≤ ∫ g, o.Φ (m.X (θs 0 g)) ^ 2 ∂γ := by
    have hm : MemLp (fun g => o.Φ (m.X (θs 0 g))) 2 γ :=
      (memLp_two_iff_integrable_sq (hfc 0).aestronglyMeasurable).2 (hf2 0)
    have hv := variance_nonneg (fun g => o.Φ (m.X (θs 0 g))) γ
    rw [variance_eq_sub hm] at hv
    have heq : ∫ g, ((fun g => o.Φ (m.X (θs 0 g))) ^ 2) g ∂γ = ∫ g, o.Φ (m.X (θs 0 g)) ^ 2 ∂γ := rfl
    rw [heq] at hv
    linarith
  have hpt : ∀ g, (o.Φ (m.X (θs s g)) - μ0) ^ 2 ≤ 2 * o.Φ (m.X (θs s g)) ^ 2 + 2 * μ0 ^ 2 := fun g => by
    nlinarith [sq_nonneg (o.Φ (m.X (θs s g)) + μ0)]
  have hrhs : Integrable (fun g => 2 * o.Φ (m.X (θs s g)) ^ 2 + 2 * μ0 ^ 2) γ :=
    ((hf2 s).const_mul 2).add (integrable_const _)
  refine (integral_mono hdiff2 hrhs hpt).trans ?_
  rw [integral_add ((hf2 s).const_mul 2) (integrable_const _), integral_const_mul, integral_const]
  simp only [probReal_univ, one_smul]
  have hs1 : ∫ g, o.Φ (m.X (θs s g)) ^ 2 ∂γ ≤ 2 * (|o.Φ 0| ^ 2 + Cζ ^ 2 * P.Mw V q w) :=
    P.int_sq_obs_w V H w o hC q h1 hs
  have hs0 : ∫ g, o.Φ (m.X (θs 0 g)) ^ 2 ∂γ ≤ 2 * (|o.Φ 0| ^ 2 + Cζ ^ 2 * P.Mw V q w) :=
    P.int_sq_obs_w V H w o hC q h1 ⟨le_rfl, zero_le_one⟩
  unfold BO2
  linarith

/-- Helper: `BO2 ∈ L²(μW)` with `∫ BO2² ≤ DCO2`. -/
private lemma obs_BO2_integrable [Nonempty ι] [Nonempty κ] {Q : Consts ι κ} (H : P.QHyps Q)
    (o : Frozen.Obs Sp) (Cζ : ℝ) (q : ℕ)
    (mNL : Integrable (fun ξ => g0sq P.FL ξ ^ (8 * (q + 1))) P.PL)
    (mNR : Integrable (fun ς => g0sq P.FR ς ^ (8 * (q + 1))) P.PR) :
    let μW := (Measure.pi fun _ : ι => P.PL).prod (Measure.pi fun _ : κ => P.PR)
    Integrable (P.BO2 V o Cζ q) μW ∧
    MemLp (P.BO2 V o Cζ q) 2 μW ∧
    ∫ w, P.BO2 V o Cζ q w ^ 2 ∂μW ≤ P.DCO2 V Q o Cζ q := by
  intro μW
  have := P.pL
  have := P.pR
  set N := 8 * (q + 1) with hN
  set μL := Measure.pi fun _ : ι => P.PL
  set μR := Measure.pi fun _ : κ => P.PR
  have iDL : Integrable (fun ξ : ι → ΞL => nR⁻¹ * ∑ i, g0sq P.FL (ξ i) ^ N) μL := by
    have mp : ∀ i, MeasurePreserving (Function.eval i) μL P.PL := fun i => measurePreserving_eval _ i
    exact (integrable_finsetSum _ fun i _ => ((mp i).integrable_comp mNL.aestronglyMeasurable).2 mNL).const_mul _
  have iDR : Integrable (fun ς : κ → ΞR => pR⁻¹ * ∑ j, g0sq P.FR (ς j) ^ N) μR := by
    have mp : ∀ j, MeasurePreserving (Function.eval j) μR P.PR := fun j => measurePreserving_eval _ j
    exact (integrable_finsetSum _ fun j _ => ((mp j).integrable_comp mNR.aestronglyMeasurable).2 mNR).const_mul _
  obtain ⟨jL, eL⟩ := int_comp_eval_fst μL μR iDL
  obtain ⟨jR, eR⟩ := int_comp_eval_snd μL μR iDR
  have eL' : ∫ ξ, nR⁻¹ * ∑ i, g0sq P.FL (ξ i) ^ N ∂μL = ∫ ξ, g0sq P.FL ξ ^ N ∂P.PL :=
    int_avg (τ := ι) P.PL (Y := fun ξ => g0sq P.FL ξ ^ N) mNL
  have eR' : ∫ ς, pR⁻¹ * ∑ j, g0sq P.FR (ς j) ^ N ∂μR = ∫ ς, g0sq P.FR ς ^ N ∂P.PR :=
    int_avg (τ := κ) P.PR (Y := fun ς => g0sq P.FR ς ^ N) mNR
  set a0 := 128 * |o.Φ 0| ^ 4 + 256 * Cζ ^ 4 * P.aM V q ^ 2
  set b0 := 256 * Cζ ^ 4 * bM q ^ 2 * 2 ^ N
  set fL : (ι → ΞL) × (κ → ΞR) → ℝ := fun w => nR⁻¹ * ∑ i, g0sq P.FL (w.1 i) ^ N
  set fR : (ι → ΞL) × (κ → ΞR) → ℝ := fun w => pR⁻¹ * ∑ j, g0sq P.FR (w.2 j) ^ N
  have eDw : ∀ w, P.DO2 V Q o Cζ q w = a0 + b0 * (fL w + Q.α⁻¹ ^ N * fR w) := fun _ => rfl
  have i2 : Integrable (fun w => b0 * (fL w + Q.α⁻¹ ^ N * fR w)) μW := (jL.add (jR.const_mul _)).const_mul b0
  have iD : Integrable (P.DO2 V Q o Cζ q) μW :=
    ((integrable_const a0).add i2).congr (ae_of_all _ fun w => (eDw w).symm)
  have eD : ∫ w, P.DO2 V Q o Cζ q w ∂μW = P.DCO2 V Q o Cζ q := by
    rw [integral_congr_ae (ae_of_all _ eDw), integral_add (integrable_const _) i2,
      integral_const_mul b0, integral_add jL (jR.const_mul _), integral_const_mul (Q.α⁻¹ ^ N)]
    simp only [fL, fR]
    rw [eL, eR, eL', eR']
    simp only [DCO2, a0, b0, probReal_univ, integral_const, smul_eq_mul, one_mul, hN]
  have hBc : Continuous (P.BO2 (ι := ι) (κ := κ) V o Cζ q) := by
    unfold BO2
    exact continuous_const.mul (continuous_const.add (continuous_const.mul (P.continuous_Mw V q)))
  have hB2_int : Integrable (fun w => P.BO2 V o Cζ q w ^ 2) μW :=
    iD.mono' (hBc.pow 2).aestronglyMeasurable (ae_of_all _ fun w => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact P.BO2_sq_le V H o Cζ q w)
  have hB2 : MemLp (P.BO2 V o Cζ q) 2 μW :=
    (memLp_two_iff_integrable_sq hBc.aestronglyMeasurable).2 hB2_int
  refine ⟨hB2.integrable one_le_two, hB2, ?_⟩
  rw [← eD]
  exact integral_mono hB2_int iD (P.BO2_sq_le V H o Cζ q)

/-- Helper: joint `L²` integrability of `x ↦ o.Φ(X(θs t x.2))` for `t ∈ [0, 1]`. -/
private lemma integrable_F2_obs [Nonempty ι] [Nonempty κ] {Q : Consts ι κ} (H : P.QHyps Q)
    (o : Frozen.Obs Sp) {Cζ : ℝ} (hC : 0 ≤ Cζ) (q : ℕ)
    (h1 : ∀ z, ‖o.gΦ z‖ ≤ Cζ / Q.s * (1 + ‖z‖ / Q.s) ^ q)
    (mNL : Integrable (fun ξ => g0sq P.FL ξ ^ (8 * (q + 1))) P.PL)
    (mNR : Integrable (fun ς => g0sq P.FR ς ^ (8 * (q + 1))) P.PR)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    Integrable (fun x => o.Φ ((P.inst V x.1.1 x.1.2).core.X (θs t x.2)) ^ 2) (P.PJ ι κ) := by
  have := P.pL
  have := P.pR
  set γ := gaussPi (NC ι κ K + 1)
  have hΦc : Continuous o.Φ := continuous_iff_continuousAt.2 fun z => (o.hΦ z).continuousAt
  have hFc : Continuous fun x : ((ι → ΞL) × (κ → ΞR)) × (Fin (NC ι κ K + 1) → ℝ) =>
      o.Φ ((P.inst V x.1.1 x.1.2).core.X (θs t x.2)) := hΦc.comp (P.continuous_Xs V t)
  have hFc2 : Continuous fun x : ((ι → ΞL) × (κ → ΞR)) × (Fin (NC ι κ K + 1) → ℝ) =>
      o.Φ ((P.inst V x.1.1 x.1.2).core.X (θs t x.2)) ^ 2 := hFc.pow 2
  obtain ⟨hBi, -, -⟩ := P.obs_BO2_integrable V H o Cζ q mNL mNR
  refine (integrable_prod_iff hFc2.aestronglyMeasurable).2 ⟨ae_of_all _ fun w => ?_, ?_⟩
  · exact (((P.inst V w.1 w.2).core.pg_comp_X (Real.sqrt t) (Real.sqrt (1 - t)) o.p0).pow 2).integrable
      ((hFc2.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
  · refine hBi.mono' (hFc2.norm.aestronglyMeasurable.integral_prod_right') (ae_of_all _ fun w => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun g => norm_nonneg _)]
    have heq : (∫ g, ‖o.Φ ((P.inst V w.1 w.2).core.X (θs t g)) ^ 2‖ ∂γ) =
        ∫ g, o.Φ ((P.inst V w.1 w.2).core.X (θs t g)) ^ 2 ∂γ :=
      integral_congr_ae (ae_of_all _ fun g => by dsimp only; rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)])
    rw [heq]
    have := P.int_sq_obs_w V H w o hC q h1 ht
    have hM0 := P.Mw_nonneg V H q w
    unfold BO2
    linarith [sq_nonneg |o.Φ 0|, mul_nonneg (sq_nonneg Cζ) hM0]

/-! ### 3. Annealed `L²` transfer, variance, and tail for general smooth observables -/

/-- The constant of `obs_L2_transfer_ann` (independent of `n`). -/
noncomputable def CObsL2 (Q : Consts ι κ) (o : Frozen.Obs Sp) (Cζ : ℝ) (q : ℕ) : ℝ :=
  let R := Cζ * Real.sqrt (Real.sqrt (P.MoR V 1 (q + 1)))
  let K1 := P.Ko V Q 1
  let a1 := (P.L0E V Q + P.L1E V Q * (Real.exp K1 + 1)) * (2 * R)
  let a2 := P.L1E V Q * (Real.exp K1 + 1) * (2 * R)
  let vL := vS2 P.FL P.PL V.QR (-V.χR)
  let vR := vS2 P.FR P.PR (P.α • V.QL) (-(P.α • V.χL))
  let m4L := ∫ ξ, (g0sq P.FL ξ - ∫ x, g0sq P.FL x ∂P.PL) ^ 4 ∂P.PL
  let m4R := ∫ ς, (g0sq P.FR ς - ∫ x, g0sq P.FR x ∂P.PR) ^ 4 ∂P.PR
  P.KVar V Q 1 * R ^ 2 + 2 * a1 ^ 2 + 4 * a2 ^ 2 * (vL + Q.α * vR) +
    Real.sqrt (3 * (m4L + Q.α ^ 2 * m4R)) * Real.sqrt (P.DCO2 V Q o Cζ q)

/-- **Annealed `L²` transfer for smooth observables**:
`E_{w,g}[(ζ(x_s) − E_g ζ(x_0))²] ≤ CObsL2 / n`, for every `s ∈ [0, 1]`, with `CObsL2` independent of `n`.
No good event for the row inputs is assumed. -/
theorem obs_L2_transfer_ann [Nonempty ι] [Nonempty κ] {Q : Consts ι κ} (H : P.QHyps Q)
    (hA : S.A.Nonempty) (hV : P.Φ V = V) (o : Frozen.Obs Sp) {Cζ : ℝ} (hC : 0 ≤ Cζ) (q : ℕ)
    (h1 : ∀ z, ‖o.gΦ z‖ ≤ Cζ / Q.s * (1 + ‖z‖ / Q.s) ^ q)
    (h2 : ∀ z, ‖fderiv ℝ o.gΦ z‖ ≤ Cζ / nR * (1 + ‖z‖ / Q.s) ^ q)
    (mNL : Integrable (fun ξ => g0sq P.FL ξ ^ (8 * (q + 1))) P.PL)
    (mNR : Integrable (fun ς => g0sq P.FR ς ^ (8 * (q + 1))) P.PR)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    let γ := gaussPi (NC ι κ K + 1)
    let μ0 : (ι → ΞL) × (κ → ΞR) → ℝ := fun w => ∫ g, o.Φ ((P.inst V w.1 w.2).core.X (θs 0 g)) ∂γ
    Integrable (fun x => (o.Φ ((P.inst V x.1.1 x.1.2).core.X (θs s x.2)) - μ0 x.1) ^ 2) (P.PJ ι κ) ∧
    ∫ x, (o.Φ ((P.inst V x.1.1 x.1.2).core.X (θs s x.2)) - μ0 x.1) ^ 2 ∂(P.PJ ι κ) ≤
      P.CObsL2 V Q o Cζ q / nR := by
  intro γ μ0
  have := P.pL
  have := P.pR
  have hn := nR_pos Q
  have hp := pR_pos Q
  have hα := Q.hα
  have hpn : pR = nR / Q.α := by rw [← np_ratio Q]; field_simp
  set μL := Measure.pi fun _ : ι => P.PL
  set μR := Measure.pi fun _ : κ => P.PR
  set μW := μL.prod μR
  have hΦc : Continuous o.Φ := continuous_iff_continuousAt.2 fun z => (o.hΦ z).continuousAt
  set F : ℝ → ((ι → ΞL) × (κ → ΞR)) × (Fin (NC ι κ K + 1) → ℝ) → ℝ :=
    fun t x => o.Φ ((P.inst V x.1.1 x.1.2).core.X (θs t x.2))
  have hFc : ∀ t, Continuous (F t) := fun t => hΦc.comp (P.continuous_Xs V t)
  -- Moments of `g0sq`
  have g0L : ∀ ξ, 0 ≤ g0sq P.FL ξ := fun ξ => sq_nonneg _
  have g0R : ∀ ς, 0 ≤ g0sq P.FR ς := fun ς => sq_nonneg _
  have mL2 : MemLp (g0sq P.FL) 2 P.PL :=
    memLp_two_of_pow (continuous_g0sq P.FL).aestronglyMeasurable g0L (by omega) mNL
  have mR2 : MemLp (g0sq P.FR) 2 P.PR :=
    memLp_two_of_pow (continuous_g0sq P.FR).aestronglyMeasurable g0R (by omega) mNR
  have mL4 : MemLp (g0sq P.FL) 4 P.PL :=
    memLp_four_of (continuous_g0sq P.FL).aestronglyMeasurable
      (integrable_pow_of_le (continuous_g0sq P.FL).aestronglyMeasurable g0L (by omega) mNL)
  have mR4 : MemLp (g0sq P.FR) 4 P.PR :=
    memLp_four_of (continuous_g0sq P.FR).aestronglyMeasurable
      (integrable_pow_of_le (continuous_g0sq P.FR).aestronglyMeasurable g0R (by omega) mNR)
  -- `BO2` integrability and `F²` integrability
  obtain ⟨hBi, hB2, hBB⟩ := P.obs_BO2_integrable V H o Cζ q mNL mNR
  have hB0 : ∀ w, 0 ≤ P.BO2 V o Cζ q w := P.BO2_nonneg V H o Cζ q
  have hFs2 : Integrable (fun x => F s x ^ 2) (P.PJ ι κ) := P.integrable_F2_obs V H o hC q h1 mNL mNR hs
  have hF02 : Integrable (fun x => F 0 x ^ 2) (P.PJ ι κ) :=
    P.integrable_F2_obs V H o hC q h1 mNL mNR ⟨le_rfl, zero_le_one⟩
  have hμ0_meas : AEStronglyMeasurable μ0 μW := (hFc 0).aestronglyMeasurable.integral_prod_right'
  have hμ0_sq_int : Integrable (fun w => μ0 w ^ 2) μW := by
    refine hF02.integral_prod_left.mono' (hμ0_meas.pow 2) (ae_of_all _ fun w => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have hm : MemLp (fun g => F 0 (w, g)) 2 γ :=
      (memLp_two_iff_integrable_sq ((hFc 0).comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable).2
        ((((P.inst V w.1 w.2).core.pg_comp_X (Real.sqrt 0) (Real.sqrt (1 - 0)) o.p0).pow 2).integrable
          ((((hFc 0).comp (continuous_const.prodMk continuous_id)).pow 2).aestronglyMeasurable))
    have hv := variance_nonneg (fun g => F 0 (w, g)) γ
    rw [variance_eq_sub hm] at hv
    have heq : ∫ g, ((fun g => F 0 (w, g)) ^ 2) g ∂γ = ∫ g, F 0 (w, g) ^ 2 ∂γ := rfl
    rw [heq] at hv
    linarith
  have hμ0_prod : Integrable (fun x : ((ι → ΞL) × (κ → ΞR)) × (Fin (NC ι κ K + 1) → ℝ) => μ0 x.1 ^ 2) (P.PJ ι κ) :=
    hμ0_sq_int.comp_fst γ
  have hdiff_meas : AEStronglyMeasurable
      (fun x : ((ι → ΞL) × (κ → ΞR)) × (Fin (NC ι κ K + 1) → ℝ) => (F s x - μ0 x.1) ^ 2) (P.PJ ι κ) :=
    ((hFc s).aestronglyMeasurable.sub hμ0_meas.comp_fst).pow 2
  have hint : Integrable (fun x => (F s x - μ0 x.1) ^ 2) (P.PJ ι κ) :=
    ((hFs2.const_mul 2).add (hμ0_prod.const_mul 2)).mono' hdiff_meas (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      simp only [Pi.add_apply]
      nlinarith [sq_nonneg (F s x + μ0 x.1)])
  set L : (ι → ΞL) × (κ → ΞR) → ℝ := fun w => ∫ g, (F s (w, g) - μ0 w) ^ 2 ∂γ
  have e0 : ∫ x, (F s x - μ0 x.1) ^ 2 ∂(P.PJ ι κ) = ∫ w, L w ∂μW := integral_prod _ hint
  have hLi : Integrable L μW := hint.integral_prod_left
  -- `E δ² = O(1/n)`
  obtain ⟨dL, dL'⟩ := int_devSum_sq P.FL P.PL V.QR (-V.χR) (σ := ι) V.sokL mL2
  obtain ⟨dR, dR'⟩ := int_devSum_sq P.FR P.PR (P.α • V.QL) (-(P.α • V.χL)) (σ := κ) (V.sokR P.α) mR2
  obtain ⟨dL1, _⟩ := int_devSum P.FL P.PL V.QR (-V.χR) (σ := ι) V.sokL mL2
  obtain ⟨dR1, _⟩ := int_devSum P.FR P.PR (P.α • V.QL) (-(P.α • V.χL)) (σ := κ) (V.sokR P.α) mR2
  obtain ⟨k1, k1'⟩ := int_comp_eval_fst μL μR dL
  obtain ⟨k2, k2'⟩ := int_comp_eval_snd μL μR dR
  obtain ⟨k1L, _⟩ := int_comp_eval_fst μL μR dL1
  obtain ⟨k2R, _⟩ := int_comp_eval_snd μL μR dR1
  have hδ_am : AEStronglyMeasurable (fun w : (ι → ΞL) × (κ → ΞR) => P.δw V w ^ 2) μW :=
    (k1L.add k2R).aestronglyMeasurable.pow 2
  have h12 : Integrable (fun w : (ι → ΞL) × (κ → ΞR) => 2 * devSum P.FL P.PL V.QR (-V.χR) w.1 ^ 2 +
      2 * devSum P.FR P.PR (P.α • V.QL) (-(P.α • V.χL)) w.2 ^ 2) μW :=
    (k1.const_mul 2).add (k2.const_mul 2)
  have hδ2b : ∀ w : (ι → ΞL) × (κ → ΞR), P.δw V w ^ 2 ≤ 2 * devSum P.FL P.PL V.QR (-V.χR) w.1 ^ 2 +
      2 * devSum P.FR P.PR (P.α • V.QL) (-(P.α • V.χL)) w.2 ^ 2 := fun w => by
    unfold δw
    nlinarith [sq_nonneg (devSum P.FL P.PL V.QR (-V.χR) w.1 -
      devSum P.FR P.PR (P.α • V.QL) (-(P.α • V.χL)) w.2)]
  have hδ2i : Integrable (fun w : (ι → ΞL) × (κ → ΞR) => P.δw V w ^ 2) μW :=
    h12.mono' hδ_am (ae_of_all _ fun w => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hδ2b w)
  set vL := vS2 P.FL P.PL V.QR (-V.χR)
  set vR := vS2 P.FR P.PR (P.α • V.QL) (-(P.α • V.χL))
  have hδ2 : ∫ w, P.δw V w ^ 2 ∂μW ≤ 2 * (vL + Q.α * vR) / nR := by
    refine (integral_mono hδ2i h12 hδ2b).trans ?_
    rw [integral_add (k1.const_mul 2) (k2.const_mul 2), integral_const_mul, integral_const_mul, k1', k2']
    have hvR : vR / pR = Q.α * vR / nR := by rw [hpn]; field_simp
    rw [hvR] at dR'
    have : 2 * (vL / nR) + 2 * (Q.α * vR / nR) = 2 * (vL + Q.α * vR) / nR := by ring
    linarith
  -- Bad event `E = E₁ᶜ` has `P(E) = O(1/n²)`
  set E : Set ((ι → ΞL) × (κ → ΞR)) :=
    {w | 1 ≤ |dev P.PL (g0sq P.FL) w.1|} ∪ {w | 1 ≤ |dev P.PR (g0sq P.FR) w.2|}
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
  set m4L := ∫ ξ, (g0sq P.FL ξ - ∫ x, g0sq P.FL x ∂P.PL) ^ 4 ∂P.PL
  set m4R := ∫ ς, (g0sq P.FR ς - ∫ x, g0sq P.FR x ∂P.PR) ^ 4 ∂P.PR
  have hm4L : 0 ≤ m4L := integral_nonneg fun _ => (even_two_mul 2).pow_nonneg _
  have hm4R : 0 ≤ m4R := integral_nonneg fun _ => (even_two_mul 2).pow_nonneg _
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
  have hE : μW.real E ≤ 3 * (m4L + Q.α ^ 2 * m4R) / nR ^ 2 := by
    rw [← integral_indicator_one hEm]
    have hpt : ∀ w, E.indicator (fun _ => (1 : ℝ)) w ≤
        dev P.PL (g0sq P.FL) w.1 ^ 4 + dev P.PR (g0sq P.FR) w.2 ^ 4 := fun w => by
      have a : 0 ≤ dev P.PL (g0sq P.FL) w.1 ^ 4 := (even_two_mul 2).pow_nonneg _
      have b : 0 ≤ dev P.PR (g0sq P.FR) w.2 ^ 4 := (even_two_mul 2).pow_nonneg _
      have aa : |dev P.PL (g0sq P.FL) w.1| ^ 4 = dev P.PL (g0sq P.FL) w.1 ^ 4 := (even_two_mul 2).pow_abs _
      have bb : |dev P.PR (g0sq P.FR) w.2| ^ 4 = dev P.PR (g0sq P.FR) w.2 ^ 4 := (even_two_mul 2).pow_abs _
      by_cases hw : w ∈ E
      · rw [Set.indicator_of_mem hw]
        rcases hw with h | h
        · have h' : (1 : ℝ) ≤ |dev P.PL (g0sq P.FL) w.1| ^ 4 := one_le_pow₀ h; linarith
        · have h' : (1 : ℝ) ≤ |dev P.PR (g0sq P.FR) w.2| ^ 4 := one_le_pow₀ h; linarith
      · rw [Set.indicator_of_notMem hw]; linarith
    have n12 : Integrable (fun w : (ι → ΞL) × (κ → ΞR) =>
        dev P.PL (g0sq P.FL) w.1 ^ 4 + dev P.PR (g0sq P.FR) w.2 ^ 4) μW := n1.add n2
    refine (integral_mono ((integrable_const (1 : ℝ)).indicator hEm) n12 hpt).trans ?_
    rw [integral_add n1 n2, n1', n2']
    have : 3 * m4R / pR ^ 2 = 3 * Q.α ^ 2 * m4R / nR ^ 2 := by rw [hpn]; field_simp
    rw [this] at f4R
    have : 3 * m4L / nR ^ 2 + 3 * Q.α ^ 2 * m4R / nR ^ 2 = 3 * (m4L + Q.α ^ 2 * m4R) / nR ^ 2 := by ring
    linarith
  -- Pointwise assembly
  set R := Cζ * Real.sqrt (Real.sqrt (P.MoR V 1 (q + 1)))
  set K1 := P.Ko V Q 1
  set a1 := (P.L0E V Q + P.L1E V Q * (Real.exp K1 + 1)) * (2 * R)
  set a2 := P.L1E V Q * (Real.exp K1 + 1) * (2 * R)
  have hKV0 : 0 ≤ P.KVar V Q 1 := by
    have ⟨ξ₀⟩ : Nonempty ΞL := by
      by_contra h; rw [not_nonempty_iff] at h
      have := P.pL.measure_univ; simp [Set.univ_eq_empty_iff.2 h] at this
    have ⟨ς₀⟩ : Nonempty ΞR := by
      by_contra h; rw [not_nonempty_iff] at h
      have := P.pR.measure_univ; simp [Set.univ_eq_empty_iff.2 h] at this
    have : 0 ≤ P.G0 V := by
      rw [← P.G0C_inst (V := V) (ξ := fun _ => ξ₀) (ς := fun _ => ς₀) H.hα]
      exact Mask.G0C_nonneg _
    unfold KVar; positivity
  set G : (ι → ΞL) × (κ → ΞR) → ℝ := fun w =>
    (P.KVar V Q 1 * R ^ 2 + 2 * a1 ^ 2) / nR + 2 * a2 ^ 2 * P.δw V w ^ 2
  have hG0 : ∀ w, 0 ≤ G w := fun w => by simp only [G]; positivity
  have hpt : ∀ w, L w ≤ G w + E.indicator (P.BO2 V o Cζ q) w := fun w => by
    by_cases hw : w ∈ E
    · rw [Set.indicator_of_mem hw]
      have := hG0 w
      have := P.obs_L2_crude V H w hs o hC q h1
      simp only [L, F, μ0]
      linarith
    · rw [Set.indicator_of_notMem hw, add_zero]
      simp only [E, Set.mem_union, Set.mem_ofPred_eq, not_or, not_le] at hw
      exact P.obs_L2_E1 V H hA hV ⟨hw.1.le, hw.2.le⟩ hs o hC q h1 h2
  have hGi : Integrable G μW := (integrable_const _).add (hδ2i.const_mul _)
  have hind : Integrable (E.indicator (P.BO2 V o Cζ q)) μW := hBi.indicator hEm
  have hrhs : Integrable (fun w => G w + E.indicator (P.BO2 V o Cζ q) w) μW := hGi.add hind
  have hCS := integral_indicator_le_sqrt μW hEm hB0 hB2
  refine ⟨hint, ?_⟩
  rw [e0]
  refine (integral_mono hLi hrhs hpt).trans ?_
  rw [integral_add hGi hind]
  have eG : ∫ w, G w ∂μW = (P.KVar V Q 1 * R ^ 2 + 2 * a1 ^ 2) / nR + 2 * a2 ^ 2 * ∫ w, P.δw V w ^ 2 ∂μW := by
    simp only [G]
    rw [integral_add (integrable_const _) (hδ2i.const_mul _), integral_const_mul, integral_const]
    simp only [probReal_univ, one_smul]
  rw [eG]
  have hE' : Real.sqrt (μW.real E) ≤ Real.sqrt (3 * (m4L + Q.α ^ 2 * m4R)) / nR := by
    have hv : 0 ≤ 3 * (m4L + Q.α ^ 2 * m4R) := by positivity
    rw [← Real.sqrt_sq hn.le, ← Real.sqrt_div hv]
    exact Real.sqrt_le_sqrt hE
  have hD' : Real.sqrt (∫ w, P.BO2 V o Cζ q w ^ 2 ∂μW) ≤ Real.sqrt (P.DCO2 V Q o Cζ q) :=
    Real.sqrt_le_sqrt hBB
  have t1 := mul_le_mul_of_nonneg_left hδ2 (by positivity : (0 : ℝ) ≤ 2 * a2 ^ 2)
  have t2 := mul_le_mul hE' hD' (Real.sqrt_nonneg _) (by positivity)
  have eC : (P.KVar V Q 1 * R ^ 2 + 2 * a1 ^ 2) / nR + 2 * a2 ^ 2 * (2 * (vL + Q.α * vR) / nR) +
      Real.sqrt (3 * (m4L + Q.α ^ 2 * m4R)) / nR * Real.sqrt (P.DCO2 V Q o Cζ q) =
      P.CObsL2 V Q o Cζ q / nR := by
    simp only [CObsL2, R, K1, a1, a2, vL, vR, m4L, m4R]
    ring
  linarith

/-- **Annealed `L²`, variance, and Chebyshev tail for smooth observables**, given `Var_w(E_g ζ(x_0)) ≤ V₀ / n`. -/
theorem obs_L2_var_tail_ann [Nonempty ι] [Nonempty κ] {Q : Consts ι κ} (H : P.QHyps Q)
    (hA : S.A.Nonempty) (hV : P.Φ V = V) (o : Frozen.Obs Sp) {Cζ : ℝ} (hC : 0 ≤ Cζ) (q : ℕ)
    (h1 : ∀ z, ‖o.gΦ z‖ ≤ Cζ / Q.s * (1 + ‖z‖ / Q.s) ^ q)
    (h2 : ∀ z, ‖fderiv ℝ o.gΦ z‖ ≤ Cζ / nR * (1 + ‖z‖ / Q.s) ^ q)
    (mNL : Integrable (fun ξ => g0sq P.FL ξ ^ (8 * (q + 1))) P.PL)
    (mNR : Integrable (fun ς => g0sq P.FR ς ^ (8 * (q + 1))) P.PR)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) {V₀ : ℝ}
    (hvar0 : variance (fun w : (ι → ΞL) × (κ → ΞR) =>
        ∫ g, o.Φ ((P.inst V w.1 w.2).core.X (θs 0 g)) ∂(gaussPi (NC ι κ K + 1)))
      ((Measure.pi fun _ : ι => P.PL).prod (Measure.pi fun _ : κ => P.PR)) ≤ V₀ / nR) :
    let c0 := ∫ x, o.Φ ((P.inst V x.1.1 x.1.2).core.X (θs 0 x.2)) ∂(P.PJ ι κ)
    let C := 2 * P.CObsL2 V Q o Cζ q + 2 * V₀
    Integrable (fun x => (o.Φ ((P.inst V x.1.1 x.1.2).core.X (θs s x.2)) - c0) ^ 2) (P.PJ ι κ) ∧
    ∫ x, (o.Φ ((P.inst V x.1.1 x.1.2).core.X (θs s x.2)) - c0) ^ 2 ∂(P.PJ ι κ) ≤ C / nR ∧
    variance (fun x => o.Φ ((P.inst V x.1.1 x.1.2).core.X (θs s x.2))) (P.PJ ι κ) ≤ C / nR ∧
    ∀ t : ℝ, 0 < t →
      (P.PJ ι κ) {x | t / Q.s ≤ |o.Φ ((P.inst V x.1.1 x.1.2).core.X (θs s x.2)) - c0|} ≤
        ENNReal.ofReal (C / t ^ 2) := by
  intro c0 C
  have := P.pL
  have := P.pR
  have hn := nR_pos Q
  have hs0 := Q.s_pos
  set γ := gaussPi (NC ι κ K + 1)
  set μW := (Measure.pi fun _ : ι => P.PL).prod (Measure.pi fun _ : κ => P.PR)
  set F : ℝ → ((ι → ΞL) × (κ → ΞR)) × (Fin (NC ι κ K + 1) → ℝ) → ℝ :=
    fun t x => o.Φ ((P.inst V x.1.1 x.1.2).core.X (θs t x.2))
  set μ0 : (ι → ΞL) × (κ → ΞR) → ℝ := fun w => ∫ g, F 0 (w, g) ∂γ
  have hΦc : Continuous o.Φ := continuous_iff_continuousAt.2 fun z => (o.hΦ z).continuousAt
  have hFc : ∀ t, Continuous (F t) := fun t => hΦc.comp (P.continuous_Xs V t)
  obtain ⟨htr_int, htr_le⟩ := P.obs_L2_transfer_ann V H hA hV o hC q h1 h2 mNL mNR hs
  have hF02 : Integrable (fun x => F 0 x ^ 2) (P.PJ ι κ) :=
    P.integrable_F2_obs V H o hC q h1 mNL mNR ⟨le_rfl, zero_le_one⟩
  have hF0_int : Integrable (F 0) (P.PJ ι κ) :=
    ((memLp_two_iff_integrable_sq (hFc 0).aestronglyMeasurable).2 hF02).integrable one_le_two
  have hc0_eq : c0 = ∫ w, μ0 w ∂μW := integral_prod _ hF0_int
  have hμ0_meas : AEStronglyMeasurable μ0 μW := (hFc 0).aestronglyMeasurable.integral_prod_right'
  have hμ0_2 : Integrable (fun w => μ0 w ^ 2) μW := by
    refine hF02.integral_prod_left.mono' (hμ0_meas.pow 2) (ae_of_all _ fun w => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have hm : MemLp (fun g => F 0 (w, g)) 2 γ :=
      (memLp_two_iff_integrable_sq ((hFc 0).comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable).2
        ((((P.inst V w.1 w.2).core.pg_comp_X (Real.sqrt 0) (Real.sqrt (1 - 0)) o.p0).pow 2).integrable
          ((((hFc 0).comp (continuous_const.prodMk continuous_id)).pow 2).aestronglyMeasurable))
    have hv := variance_nonneg (fun g => F 0 (w, g)) γ
    rw [variance_eq_sub hm] at hv
    have heq : ∫ g, ((fun g => F 0 (w, g)) ^ 2) g ∂γ = ∫ g, F 0 (w, g) ^ 2 ∂γ := rfl
    rw [heq] at hv
    linarith
  have hμ0_sq : Integrable (fun w => (μ0 w - c0) ^ 2) μW := by
    have hμ0_1 : Integrable μ0 μW := ((memLp_two_iff_integrable_sq hμ0_meas).2 hμ0_2).integrable one_le_two
    have : (fun w => (μ0 w - c0) ^ 2) = fun w => μ0 w ^ 2 - 2 * c0 * μ0 w + c0 ^ 2 := by ext w; ring
    rw [this]
    exact (hμ0_2.sub (hμ0_1.const_mul _)).add (integrable_const _)
  have hμ0_var_eq : ∫ w, (μ0 w - c0) ^ 2 ∂μW = variance μ0 μW := by
    rw [variance_eq_integral hμ0_meas.aemeasurable, ← hc0_eq]
  have hμ0_prod : Integrable (fun x : ((ι → ΞL) × (κ → ΞR)) × (Fin (NC ι κ K + 1) → ℝ) =>
      (μ0 x.1 - c0) ^ 2) (P.PJ ι κ) := hμ0_sq.comp_fst γ
  have hμ0_prod_int : ∫ x, (μ0 x.1 - c0) ^ 2 ∂(P.PJ ι κ) = variance μ0 μW := by
    rw [integral_prod _ hμ0_prod]
    simp only [integral_const, probReal_univ, one_smul]
    exact hμ0_var_eq
  have hrhs_sq : Integrable (fun x => 2 * (F s x - μ0 x.1) ^ 2 + 2 * (μ0 x.1 - c0) ^ 2) (P.PJ ι κ) :=
    (htr_int.const_mul 2).add (hμ0_prod.const_mul 2)
  have hsq_int : Integrable (fun x => (F s x - c0) ^ 2) (P.PJ ι κ) :=
    hrhs_sq.mono'
      (((hFc s).sub continuous_const).pow 2).aestronglyMeasurable (ae_of_all _ fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        nlinarith [sq_nonneg ((F s x - μ0 x.1) - (μ0 x.1 - c0))])
  have hsq_le : ∫ x, (F s x - c0) ^ 2 ∂(P.PJ ι κ) ≤ C / nR := by
    refine (integral_mono hsq_int hrhs_sq fun x => by
      nlinarith [sq_nonneg ((F s x - μ0 x.1) - (μ0 x.1 - c0))]).trans ?_
    rw [integral_add (htr_int.const_mul 2) (hμ0_prod.const_mul 2), integral_const_mul,
      integral_const_mul, hμ0_prod_int]
    have : 2 * (P.CObsL2 V Q o Cζ q / nR) + 2 * (V₀ / nR) = C / nR := by simp only [C]; ring
    linarith
  have hvar_le : variance (F s) (P.PJ ι κ) ≤ C / nR := by
    have hFs2 : Integrable (fun x => F s x ^ 2) (P.PJ ι κ) :=
      P.integrable_F2_obs V H o hC q h1 mNL mNR hs
    have hm : MemLp (F s) 2 (P.PJ ι κ) :=
      (memLp_two_iff_integrable_sq (hFc s).aestronglyMeasurable).2 hFs2
    have hFi := hm.integrable one_le_two
    rw [variance_eq_sub hm]
    have hexp : ∫ x, (F s x - c0) ^ 2 ∂(P.PJ ι κ) =
        (∫ x, F s x ^ 2 ∂(P.PJ ι κ) - (∫ x, F s x ∂(P.PJ ι κ)) ^ 2) +
        (∫ x, F s x ∂(P.PJ ι κ) - c0) ^ 2 := by
      have : (fun x => (F s x - c0) ^ 2) = fun x => (F s x ^ 2 - (2 * c0) * F s x) + c0 ^ 2 := by ext x; ring
      have hsub : Integrable (fun x => F s x ^ 2 - (2 * c0) * F s x) (P.PJ ι κ) :=
        hFs2.sub (hFi.const_mul (2 * c0))
      rw [this, integral_add hsub (integrable_const (c0 ^ 2)),
        integral_sub hFs2 (hFi.const_mul (2 * c0)), integral_const_mul, integral_const]
      simp only [probReal_univ, one_smul]; ring
    have heq2 : ∫ x, (F s ^ 2) x ∂(P.PJ ι κ) = ∫ x, F s x ^ 2 ∂(P.PJ ι κ) := rfl
    rw [heq2]
    nlinarith [sq_nonneg (∫ x, F s x ∂(P.PJ ι κ) - c0)]
  refine ⟨hsq_int, hsq_le, hvar_le, fun t ht => ?_⟩
  have hsub : {x | t / Q.s ≤ |F s x - c0|} ⊆ {x | ENNReal.ofReal ((t / Q.s) ^ 2) ≤ ENNReal.ofReal ((F s x - c0) ^ 2)} := by
    intro x hx
    simp only [Set.mem_ofPred_eq] at hx ⊢
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← sq_abs (F s x - c0)]
    exact pow_le_pow_left₀ (by positivity) hx 2
  have hmk := mul_meas_ge_le_lintegral₀ (μ := P.PJ ι κ)
    (f := fun x => ENNReal.ofReal ((F s x - c0) ^ 2))
    (((((hFc s).sub continuous_const).pow 2).measurable.ennreal_ofReal).aemeasurable)
    (ENNReal.ofReal ((t / Q.s) ^ 2))
  have hlint : ∫⁻ x, ENNReal.ofReal ((F s x - c0) ^ 2) ∂(P.PJ ι κ) =
      ENNReal.ofReal (∫ x, (F s x - c0) ^ 2 ∂(P.PJ ι κ)) :=
    (ofReal_integral_eq_lintegral_ofReal hsq_int (ae_of_all _ fun _ => sq_nonneg _)).symm
  have hpos : (0 : ENNReal) < ENNReal.ofReal ((t / Q.s) ^ 2) :=
    ENNReal.ofReal_pos.2 (sq_pos_of_pos (div_pos ht hs0))
  have hne : ENNReal.ofReal ((t / Q.s) ^ 2) ≠ 0 := hpos.ne'
  have htop : ENNReal.ofReal ((t / Q.s) ^ 2) ≠ ⊤ := ENNReal.ofReal_ne_top
  calc (P.PJ ι κ) {x | t / Q.s ≤ |F s x - c0|}
      ≤ (P.PJ ι κ) {x | ENNReal.ofReal ((t / Q.s) ^ 2) ≤ ENNReal.ofReal ((F s x - c0) ^ 2)} :=
        measure_mono hsub
    _ ≤ (∫⁻ x, ENNReal.ofReal ((F s x - c0) ^ 2) ∂(P.PJ ι κ)) / ENNReal.ofReal ((t / Q.s) ^ 2) := by
        rwa [ENNReal.le_div_iff_mul_le (Or.inl hne) (Or.inl htop), mul_comm]
    _ = ENNReal.ofReal (∫ x, (F s x - c0) ^ 2 ∂(P.PJ ι κ)) / ENNReal.ofReal ((t / Q.s) ^ 2) := by rw [hlint]
    _ ≤ ENNReal.ofReal (C / nR) / ENNReal.ofReal ((t / Q.s) ^ 2) :=
        ENNReal.div_le_div_right (ENNReal.ofReal_le_ofReal hsq_le) _
    _ = ENNReal.ofReal ((C / nR) / (t / Q.s) ^ 2) := by
        rw [ENNReal.ofReal_div_of_pos (sq_pos_of_pos (div_pos ht hs0))]
    _ = ENNReal.ofReal (C / t ^ 2) := by
        congr 1; rw [div_pow, Q.s_sq]; field_simp

/-! ### 4. Row averages (`lem:var` for `n⁻¹Σ_i φ(ℓ_i(x_s))` and `p⁻¹Σ_j φ(ρ_j(x_s))`) -/

/-- `rowObs φ wL` satisfies the `q = 1` smooth observable bounds with `C_ζ = √2 (h₁ + h₂)`. -/
lemma rowObs_wL_bounds {Q : Consts ι κ} (φ : RowFn K) :
    let o := rowObs (ι := ι) (κ := κ) φ wL
    let Cζ := Real.sqrt 2 * (φ.h₁ + φ.h₂)
    (0 ≤ Cζ) ∧
    (∀ z, ‖o.gΦ z‖ ≤ Cζ / Q.s * (1 + ‖z‖ / Q.s) ^ 1) ∧
    (∀ z, ‖fderiv ℝ o.gΦ z‖ ≤ Cζ / nR * (1 + ‖z‖ / Q.s) ^ 1) := by
  intro o Cζ
  have hn := nR_pos Q
  have hs0 := Q.s_pos
  have h1 := φ.h₁_nonneg
  have h2 := φ.h₂_nonneg
  have hC : 0 ≤ Cζ := by simp only [Cζ]; positivity
  have hw : ∀ r, 0 ≤ wL (ι := ι) (κ := κ) r := fun r => by rcases r with i | j <;> simp [wL]
  have hwm : ∀ r, wL (ι := ι) (κ := κ) r ≤ nR⁻¹ := fun r => by rcases r with i | j <;> simp [wL]
  have hsum : ∑ r : ι ⊕ κ, wL (ι := ι) (κ := κ) r ^ 2 = nR⁻¹ := by
    simp only [Fintype.sum_sum_type, wL, Sum.elim_inl, Sum.elim_inr, zero_pow two_ne_zero, sum_const_zero,
      add_zero, sum_const, card_univ, nsmul_eq_mul]
    field_simp
  have hsqrt : Real.sqrt (∑ r : ι ⊕ κ, wL (ι := ι) (κ := κ) r ^ 2) = Q.s⁻¹ := by
    rw [hsum, Real.sqrt_inv]; rfl
  refine ⟨hC, fun z => ?_, fun z => ?_⟩
  · have hg := rowObs_hg (F := φ) (w := wL) hw (inv_nonneg.2 hn.le) hwm z
    rw [hsqrt] at hg
    refine hg.trans ?_
    rw [pow_one]
    have hsn : nR⁻¹ * ‖z‖ = Q.s⁻¹ * (‖z‖ / Q.s) := by rw [← Q.s_sq]; field_simp
    rw [show φ.h₂ * nR⁻¹ * ‖z‖ = φ.h₂ * (nR⁻¹ * ‖z‖) by ring, hsn]
    have h0 : 0 ≤ ‖z‖ / Q.s := div_nonneg (norm_nonneg _) hs0.le
    have : φ.h₁ * Q.s⁻¹ + φ.h₂ * (Q.s⁻¹ * (‖z‖ / Q.s)) ≤ (φ.h₁ + φ.h₂) / Q.s * (1 + ‖z‖ / Q.s) := by
      have : (φ.h₁ + φ.h₂) / Q.s * (1 + ‖z‖ / Q.s) - (φ.h₁ * Q.s⁻¹ + φ.h₂ * (Q.s⁻¹ * (‖z‖ / Q.s))) =
          Q.s⁻¹ * (φ.h₁ * (‖z‖ / Q.s) + φ.h₂) := by field_simp; ring
      have hpos : 0 ≤ Q.s⁻¹ * (φ.h₁ * (‖z‖ / Q.s) + φ.h₂) := by positivity
      linarith
    have := mul_le_mul_of_nonneg_left this (Real.sqrt_nonneg 2)
    refine this.trans (le_of_eq ?_)
    simp only [Cζ]; ring
  · have hm := rowObs_hM (F := φ) (w := wL) hw (inv_nonneg.2 hn.le) hwm z
    refine hm.trans ?_
    rw [pow_one]
    have h12 : (1 : ℝ) ≤ Real.sqrt 2 := Real.one_le_sqrt.2 (by norm_num)
    have hge1 : (1 : ℝ) ≤ 1 + ‖z‖ / Q.s := by linarith [div_nonneg (norm_nonneg z) hs0.le]
    calc nR⁻¹ * φ.h₂ = φ.h₂ / nR := by ring
      _ ≤ (Real.sqrt 2 * (φ.h₁ + φ.h₂)) / nR := by
          refine div_le_div_of_nonneg_right ?_ hn.le
          nlinarith
      _ ≤ Cζ / nR * (1 + ‖z‖ / Q.s) := le_mul_of_one_le_right (div_nonneg hC hn.le) hge1

/-- `rowObs φ wR` satisfies the `q = 1` smooth observable bounds with `C_ζ = √2 (√α h₁ + α h₂)`. -/
lemma rowObs_wR_bounds {Q : Consts ι κ} (φ : RowFn K) :
    let o := rowObs (ι := ι) (κ := κ) φ wR
    let Cζ := Real.sqrt 2 * (Real.sqrt Q.α * φ.h₁ + Q.α * φ.h₂)
    (0 ≤ Cζ) ∧
    (∀ z, ‖o.gΦ z‖ ≤ Cζ / Q.s * (1 + ‖z‖ / Q.s) ^ 1) ∧
    (∀ z, ‖fderiv ℝ o.gΦ z‖ ≤ Cζ / nR * (1 + ‖z‖ / Q.s) ^ 1) := by
  intro o Cζ
  have hn := nR_pos Q
  have hp := pR_pos Q
  have hs0 := Q.s_pos
  have hα := Q.hα
  have h1 := φ.h₁_nonneg
  have h2 := φ.h₂_nonneg
  have hC : 0 ≤ Cζ := by simp only [Cζ]; positivity
  have hpn : pR⁻¹ = Q.α / nR := by rw [← np_ratio Q]; field_simp
  have hw : ∀ r, 0 ≤ wR (ι := ι) (κ := κ) r := fun r => by rcases r with i | j <;> simp [wR]
  have hwm : ∀ r, wR (ι := ι) (κ := κ) r ≤ pR⁻¹ := fun r => by rcases r with i | j <;> simp [wR]
  have hsum : ∑ r : ι ⊕ κ, wR (ι := ι) (κ := κ) r ^ 2 = pR⁻¹ := by
    simp only [Fintype.sum_sum_type, wR, Sum.elim_inl, Sum.elim_inr, zero_pow two_ne_zero, sum_const_zero,
      zero_add, sum_const, card_univ, nsmul_eq_mul]
    field_simp
  have hsqrt : Real.sqrt (∑ r : ι ⊕ κ, wR (ι := ι) (κ := κ) r ^ 2) = Real.sqrt Q.α * Q.s⁻¹ := by
    rw [hsum, hpn, Real.sqrt_div hα.le, div_eq_mul_inv]; rfl
  refine ⟨hC, fun z => ?_, fun z => ?_⟩
  · have hg := rowObs_hg (F := φ) (w := wR) hw (inv_nonneg.2 hp.le) hwm z
    rw [hsqrt] at hg
    refine hg.trans ?_
    rw [pow_one]
    have hsn : pR⁻¹ * ‖z‖ = Q.α * Q.s⁻¹ * (‖z‖ / Q.s) := by rw [hpn, ← Q.s_sq]; field_simp
    rw [show φ.h₂ * pR⁻¹ * ‖z‖ = φ.h₂ * (pR⁻¹ * ‖z‖) by ring, hsn]
    have h0 : 0 ≤ ‖z‖ / Q.s := div_nonneg (norm_nonneg _) hs0.le
    have : φ.h₁ * (Real.sqrt Q.α * Q.s⁻¹) + φ.h₂ * (Q.α * Q.s⁻¹ * (‖z‖ / Q.s)) ≤
        (Real.sqrt Q.α * φ.h₁ + Q.α * φ.h₂) / Q.s * (1 + ‖z‖ / Q.s) := by
      have : (Real.sqrt Q.α * φ.h₁ + Q.α * φ.h₂) / Q.s * (1 + ‖z‖ / Q.s) -
          (φ.h₁ * (Real.sqrt Q.α * Q.s⁻¹) + φ.h₂ * (Q.α * Q.s⁻¹ * (‖z‖ / Q.s))) =
          Q.s⁻¹ * (Real.sqrt Q.α * φ.h₁ * (‖z‖ / Q.s) + Q.α * φ.h₂) := by field_simp; ring
      have hpos : 0 ≤ Q.s⁻¹ * (Real.sqrt Q.α * φ.h₁ * (‖z‖ / Q.s) + Q.α * φ.h₂) := by positivity
      linarith
    have := mul_le_mul_of_nonneg_left this (Real.sqrt_nonneg 2)
    refine this.trans (le_of_eq ?_)
    simp only [Cζ]; ring
  · have hm := rowObs_hM (F := φ) (w := wR) hw (inv_nonneg.2 hp.le) hwm z
    refine hm.trans ?_
    rw [pow_one]
    have h12 : (1 : ℝ) ≤ Real.sqrt 2 := Real.one_le_sqrt.2 (by norm_num)
    have hge1 : (1 : ℝ) ≤ 1 + ‖z‖ / Q.s := by linarith [div_nonneg (norm_nonneg z) hs0.le]
    calc pR⁻¹ * φ.h₂ = Q.α * φ.h₂ / nR := by rw [hpn]; ring
      _ ≤ (Real.sqrt 2 * (Real.sqrt Q.α * φ.h₁ + Q.α * φ.h₂)) / nR := by
          refine div_le_div_of_nonneg_right ?_ hn.le
          have : 0 ≤ Real.sqrt Q.α * φ.h₁ := by positivity
          have : 0 ≤ Q.α * φ.h₂ := by positivity
          nlinarith
      _ ≤ Cζ / nR * (1 + ‖z‖ / Q.s) := le_mul_of_one_le_right (div_nonneg hC hn.le) hge1

/-- **Annealed `lem:var` + `L²` + Chebyshev tail for `L`-row averages** (`n⁻¹Σ_i φ(ℓ_i(x_s))`),
for every `s ∈ [0, 1]`, with constant independent of `n`. -/
theorem rowAvgL_L2_var_tail_ann [Nonempty ι] [Nonempty κ] {Q : Consts ι κ} (H : P.QHyps Q)
    (hA : S.A.Nonempty) (hV : P.Φ V = V) (φ : RowFn K)
    (m16L : Integrable (fun ξ => g0sq P.FL ξ ^ 16) P.PL)
    (m16R : Integrable (fun ς => g0sq P.FR ς ^ 16) P.PR)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    let o := rowObs (ι := ι) (κ := κ) φ wL
    let Cζ := Real.sqrt 2 * (φ.h₁ + φ.h₂)
    let c := ∫ y, φ.φ y ∂(lawF P.FL V.QR (-V.χR) P.PL)
    let C := 2 * P.CObsL2 V Q o Cζ 1 + 2 * variance (barF P.FL V.QR (-V.χR) φ) P.PL
    Integrable (fun x => (nR⁻¹ * ∑ i, φ.φ (rowL (Sum.inl i) ((P.inst V x.1.1 x.1.2).core.X (θs s x.2))) - c) ^ 2)
      (P.PJ ι κ) ∧
    ∫ x, (nR⁻¹ * ∑ i, φ.φ (rowL (Sum.inl i) ((P.inst V x.1.1 x.1.2).core.X (θs s x.2))) - c) ^ 2 ∂(P.PJ ι κ) ≤
      C / nR ∧
    variance (fun x => nR⁻¹ * ∑ i, φ.φ (rowL (Sum.inl i) ((P.inst V x.1.1 x.1.2).core.X (θs s x.2))))
      (P.PJ ι κ) ≤ C / nR ∧
    ∀ t : ℝ, 0 < t →
      (P.PJ ι κ) {x | t / Q.s ≤
        |nR⁻¹ * ∑ i, φ.φ (rowL (Sum.inl i) ((P.inst V x.1.1 x.1.2).core.X (θs s x.2))) - c|} ≤
        ENNReal.ofReal (C / t ^ 2) := by
  intro o Cζ c C
  have := P.pL
  have := P.pR
  obtain ⟨hC, h1, h2⟩ := rowObs_wL_bounds (ι := ι) (κ := κ) (Q := Q) φ
  have mL2 : MemLp (g0sq P.FL) 2 P.PL :=
    memLp_two_of_pow (continuous_g0sq P.FL).aestronglyMeasurable (fun _ => sq_nonneg _) (by norm_num) m16L
  have hbar : MemLp (barF P.FL V.QR (-V.χR) φ) 2 P.PL :=
    memLp_barF P.FL V.QR P.PL V.sokL mL2 φ
  set μL := Measure.pi fun _ : ι => P.PL
  set μR := Measure.pi fun _ : κ => P.PR
  set μW := μL.prod μR
  set fL : (ι → ΞL) → ℝ := fun ξ => nR⁻¹ * ∑ i, barF P.FL V.QR (-V.χR) φ (ξ i)
  have hi := hbar.integrable one_le_two
  have hfLi : Integrable fL μL := by
    have mp : ∀ i, MeasurePreserving (Function.eval i) μL P.PL := fun i => measurePreserving_eval _ i
    exact (integrable_finsetSum _ fun i _ => ((mp i).integrable_comp hi.aestronglyMeasurable).2 hi).const_mul _
  have hmean : ∫ ξ, fL ξ ∂μL = ∫ ξ, barF P.FL V.QR (-V.χR) φ ξ ∂P.PL :=
    int_avg (τ := ι) P.PL hi
  have hvar0 : variance (fun w : (ι → ΞL) × (κ → ΞR) =>
      ∫ g, o.Φ ((P.inst V w.1 w.2).core.X (θs 0 g)) ∂(gaussPi (NC ι κ K + 1))) μW ≤
      variance (barF P.FL V.QR (-V.χR) φ) P.PL / nR := by
    have heq : (fun w : (ι → ΞL) × (κ → ΞR) =>
        ∫ g, o.Φ ((P.inst V w.1 w.2).core.X (θs 0 g)) ∂(gaussPi (NC ι κ K + 1))) =
        fun w => fL w.1 := funext fun w => P.mean_L V w.1 w.2 φ
    rw [heq]
    have havg := Frozen.avg_dev_sq (τ := ι) P.PL hbar
    have hvarL : variance (fun w : (ι → ΞL) × (κ → ΞR) => fL w.1) μW =
        variance (barF P.FL V.QR (-V.χR) φ) P.PL / nR := by
      rw [variance_eq_integral hfLi.aestronglyMeasurable.comp_fst.aemeasurable, (int_comp_eval_fst μL μR hfLi).2, hmean]
      exact (int_comp_eval_fst μL μR havg.1).2.trans havg.2
    exact le_of_eq hvarL
  have hmain := P.obs_L2_var_tail_ann V H hA hV o hC 1 h1 h2 m16L m16R hs hvar0
  have hc0 : ∫ x, o.Φ ((P.inst V x.1.1 x.1.2).core.X (θs 0 x.2)) ∂(P.PJ ι κ) = c := by
    have hF02 := P.integrable_F2_obs V H o hC 1 h1 m16L m16R ⟨le_rfl, zero_le_one⟩
    have hF0_int : Integrable (fun x : ((ι → ΞL) × (κ → ΞR)) × (Fin (NC ι κ K + 1) → ℝ) =>
        o.Φ ((P.inst V x.1.1 x.1.2).core.X (θs 0 x.2))) (P.PJ ι κ) :=
      ((memLp_two_iff_integrable_sq
        ((continuous_iff_continuousAt.2 fun z => (o.hΦ z).continuousAt).comp
          (P.continuous_Xs V 0)).aestronglyMeasurable).2 hF02).integrable one_le_two
    rw [integral_prod _ hF0_int]
    have heq : (fun w : (ι → ΞL) × (κ → ΞR) =>
        ∫ g, o.Φ ((P.inst V w.1 w.2).core.X (θs 0 g)) ∂(gaussPi (NC ι κ K + 1))) =
        fun w => fL w.1 := funext fun w => P.mean_L V w.1 w.2 φ
    rw [heq, (int_comp_eval_fst μL μR hfLi).2, hmean]
    exact (integral_lawF P.FL V.QR P.PL V.sokL mL2 φ).symm
  rw [hc0] at hmain
  have ho_eq : ∀ z, o.Φ z = nR⁻¹ * ∑ i, φ.φ (rowL (Sum.inl i) z) := fun z => rΦ_wL φ z
  simpa only [ho_eq] using hmain

/-- **Annealed `lem:var` + `L²` + Chebyshev tail for `R`-row averages** (`p⁻¹Σ_j φ(ρ_j(x_s))`),
for every `s ∈ [0, 1]`, with constant independent of `n`. -/
theorem rowAvgR_L2_var_tail_ann [Nonempty ι] [Nonempty κ] {Q : Consts ι κ} (H : P.QHyps Q)
    (hA : S.A.Nonempty) (hV : P.Φ V = V) (φ : RowFn K)
    (m16L : Integrable (fun ξ => g0sq P.FL ξ ^ 16) P.PL)
    (m16R : Integrable (fun ς => g0sq P.FR ς ^ 16) P.PR)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    let o := rowObs (ι := ι) (κ := κ) φ wR
    let Cζ := Real.sqrt 2 * (Real.sqrt Q.α * φ.h₁ + Q.α * φ.h₂)
    let c := ∫ y, φ.φ y ∂(lawF P.FR (P.α • V.QL) (-(P.α • V.χL)) P.PR)
    let C := 2 * P.CObsL2 V Q o Cζ 1 + 2 * (Q.α * variance (barF P.FR (P.α • V.QL) (-(P.α • V.χL)) φ) P.PR)
    Integrable (fun x => (pR⁻¹ * ∑ j, φ.φ (rowL (Sum.inr j) ((P.inst V x.1.1 x.1.2).core.X (θs s x.2))) - c) ^ 2)
      (P.PJ ι κ) ∧
    ∫ x, (pR⁻¹ * ∑ j, φ.φ (rowL (Sum.inr j) ((P.inst V x.1.1 x.1.2).core.X (θs s x.2))) - c) ^ 2 ∂(P.PJ ι κ) ≤
      C / nR ∧
    variance (fun x => pR⁻¹ * ∑ j, φ.φ (rowL (Sum.inr j) ((P.inst V x.1.1 x.1.2).core.X (θs s x.2))))
      (P.PJ ι κ) ≤ C / nR ∧
    ∀ t : ℝ, 0 < t →
      (P.PJ ι κ) {x | t / Q.s ≤
        |pR⁻¹ * ∑ j, φ.φ (rowL (Sum.inr j) ((P.inst V x.1.1 x.1.2).core.X (θs s x.2))) - c|} ≤
        ENNReal.ofReal (C / t ^ 2) := by
  intro o Cζ c C
  have := P.pL
  have := P.pR
  have hαeq : nR / pR = P.α := by rw [← H.hα, np_ratio Q]
  have hpn : pR = nR / Q.α := by rw [← np_ratio Q]; field_simp
  obtain ⟨hC, h1, h2⟩ := rowObs_wR_bounds (ι := ι) (κ := κ) (Q := Q) φ
  have mR2 : MemLp (g0sq P.FR) 2 P.PR :=
    memLp_two_of_pow (continuous_g0sq P.FR).aestronglyMeasurable (fun _ => sq_nonneg _) (by norm_num) m16R
  have hbar : MemLp (barF P.FR (P.α • V.QL) (-(P.α • V.χL)) φ) 2 P.PR :=
    memLp_barF P.FR (P.α • V.QL) P.PR (V.sokR P.α) mR2 φ
  set μL := Measure.pi fun _ : ι => P.PL
  set μR := Measure.pi fun _ : κ => P.PR
  set μW := μL.prod μR
  set fR : (κ → ΞR) → ℝ := fun ς => pR⁻¹ * ∑ j, barF P.FR (P.α • V.QL) (-(P.α • V.χL)) φ (ς j)
  have hi := hbar.integrable one_le_two
  have hfRi : Integrable fR μR := by
    have mp : ∀ j, MeasurePreserving (Function.eval j) μR P.PR := fun j => measurePreserving_eval _ j
    exact (integrable_finsetSum _ fun j _ => ((mp j).integrable_comp hi.aestronglyMeasurable).2 hi).const_mul _
  have hmean : ∫ ς, fR ς ∂μR = ∫ ς, barF P.FR (P.α • V.QL) (-(P.α • V.χL)) φ ς ∂P.PR :=
    int_avg (τ := κ) P.PR hi
  have hvar0 : variance (fun w : (ι → ΞL) × (κ → ΞR) =>
      ∫ g, o.Φ ((P.inst V w.1 w.2).core.X (θs 0 g)) ∂(gaussPi (NC ι κ K + 1))) μW ≤
      Q.α * variance (barF P.FR (P.α • V.QL) (-(P.α • V.χL)) φ) P.PR / nR := by
    have heq : (fun w : (ι → ΞL) × (κ → ΞR) =>
        ∫ g, o.Φ ((P.inst V w.1 w.2).core.X (θs 0 g)) ∂(gaussPi (NC ι κ K + 1))) =
        fun w => fR w.2 := funext fun w => P.mean_R V w.1 w.2 hαeq φ
    rw [heq]
    have havg := Frozen.avg_dev_sq (τ := κ) P.PR hbar
    have hvarR : variance (fun w : (ι → ΞL) × (κ → ΞR) => fR w.2) μW =
        Q.α * variance (barF P.FR (P.α • V.QL) (-(P.α • V.χL)) φ) P.PR / nR := by
      rw [variance_eq_integral hfRi.aestronglyMeasurable.comp_snd.aemeasurable, (int_comp_eval_snd μL μR hfRi).2, hmean]
      rw [(int_comp_eval_snd μL μR havg.1).2, havg.2, hpn]
      field_simp
    exact le_of_eq hvarR
  have hmain := P.obs_L2_var_tail_ann V H hA hV o hC 1 h1 h2 m16L m16R hs hvar0
  have hc0 : ∫ x, o.Φ ((P.inst V x.1.1 x.1.2).core.X (θs 0 x.2)) ∂(P.PJ ι κ) = c := by
    have hF02 := P.integrable_F2_obs V H o hC 1 h1 m16L m16R ⟨le_rfl, zero_le_one⟩
    have hF0_int : Integrable (fun x : ((ι → ΞL) × (κ → ΞR)) × (Fin (NC ι κ K + 1) → ℝ) =>
        o.Φ ((P.inst V x.1.1 x.1.2).core.X (θs 0 x.2))) (P.PJ ι κ) :=
      ((memLp_two_iff_integrable_sq
        ((continuous_iff_continuousAt.2 fun z => (o.hΦ z).continuousAt).comp
          (P.continuous_Xs V 0)).aestronglyMeasurable).2 hF02).integrable one_le_two
    rw [integral_prod _ hF0_int]
    have heq : (fun w : (ι → ΞL) × (κ → ΞR) =>
        ∫ g, o.Φ ((P.inst V w.1 w.2).core.X (θs 0 g)) ∂(gaussPi (NC ι κ K + 1))) =
        fun w => fR w.2 := funext fun w => P.mean_R V w.1 w.2 hαeq φ
    rw [heq, (int_comp_eval_snd μL μR hfRi).2, hmean]
    exact (integral_lawF P.FR (P.α • V.QL) P.PR (V.sokR P.α) mR2 φ).symm
  rw [hc0] at hmain
  have ho_eq : ∀ z, o.Φ z = pR⁻¹ * ∑ j, φ.φ (rowL (Sum.inr j) z) := fun z => rΦ_wR φ z
  simpa only [ho_eq] using hmain

/-- **`lem:var` for the value of an MSR action**: `Var_{w,g}(V(s)) = 0` identically for every `s`, since `V(s) ≡ 0`. -/
theorem value_var_ann_zero (s : ℝ) :
    variance (fun x : ((ι → ΞL) × (κ → ΞR)) × (Fin (NC ι κ K + 1) → ℝ) =>
      (P.inst V x.1.1 x.1.2).core.Ω (P.inst V x.1.1 x.1.2).fv (θs s x.2)
        ((P.inst V x.1.1 x.1.2).core.X (θs s x.2))) (P.PJ ι κ) = 0 := by
  have heq : (fun x : ((ι → ΞL) × (κ → ΞR)) × (Fin (NC ι κ K + 1) → ℝ) =>
      (P.inst V x.1.1 x.1.2).core.Ω (P.inst V x.1.1 x.1.2).fv (θs s x.2)
        ((P.inst V x.1.1 x.1.2).core.X (θs s x.2))) = fun _ => (0 : ℝ) :=
    funext fun x => (P.inst V x.1.1 x.1.2).value_zero (θs s x.2)
  rw [heq, variance_eq_integral aemeasurable_const]
  simp

end PopProb

/-! ### 5. Gradient descent and SGD specializations -/

namespace GDPop

variable (D : GDPop) (M : ℕ)

/-- Annealed `L²` transfer for smooth observables in gradient descent, for every `s ∈ [0, 1]`. -/
theorem obs_L2_transfer_ann_gd [Nonempty ι] [Nonempty κ] (hM : 0 < M) {Q : Consts ι κ} (H : (D.pop M).QHyps Q)
    (o : Frozen.Obs (EuclideanSpace ℝ ((ι ⊕ κ) × GK M))) {Cζ : ℝ} (hC : 0 ≤ Cζ) (q : ℕ)
    (h1 : ∀ z, ‖o.gΦ z‖ ≤ Cζ / Q.s * (1 + ‖z‖ / Q.s) ^ q)
    (h2 : ∀ z, ‖fderiv ℝ o.gΦ z‖ ≤ Cζ / nR * (1 + ‖z‖ / Q.s) ^ q)
    (mL : Integrable (fun y => |D.G.lp y 0| ^ (2 * (8 * (q + 1)))) D.PL)
    (mR : Integrable (fun w => |w| ^ (2 * (8 * (q + 1)))) D.PR)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    let γ := gaussPi (NC ι κ (GK M) + 1)
    let μ0 : (ι → ℝ) × (κ → ℝ) → ℝ := fun w => ∫ g, o.Φ ((D.path M w.1 w.2).core.X (θs 0 g)) ∂γ
    Integrable (fun x => (o.Φ ((D.path M x.1.1 x.1.2).core.X (θs s x.2)) - μ0 x.1) ^ 2) ((D.pop M).PJ ι κ) ∧
    ∫ x, (o.Φ ((D.path M x.1.1 x.1.2).core.X (θs s x.2)) - μ0 x.1) ^ 2 ∂((D.pop M).PJ ι κ) ≤
      (D.pop M).CObsL2 (D.fp M) Q o Cζ q / nR := by
  have := D.pL
  have := D.pR
  exact (D.pop M).obs_L2_transfer_ann (D.fp M) H ⟨_, mem_U ⟨0, hM⟩⟩ (D.pop M).fp_spec o hC q h1 h2
    (int_g0sqN (D.famL M) D.PL mL (by positivity) le_rfl (D.norm_grL M))
    (int_g0sqN (D.famR M) D.PR (h := fun w => w) mR zero_le_one (by positivity) (D.norm_grR M)) hs

/-- Annealed `lem:var` + `L²` + Chebyshev tail for `L`-row averages in gradient descent. -/
theorem rowAvgL_var_ann_gd [Nonempty ι] [Nonempty κ] (hM : 0 < M) {Q : Consts ι κ} (H : (D.pop M).QHyps Q)
    (φ : RowFn (GK M))
    (mL : Integrable (fun y => |D.G.lp y 0| ^ 32) D.PL)
    (mR : Integrable (fun w => |w| ^ 32) D.PR)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    let o := rowObs (ι := ι) (κ := κ) φ wL
    let Cζ := Real.sqrt 2 * (φ.h₁ + φ.h₂)
    let c := ∫ y, φ.φ y ∂(lawF (D.famL M) (D.fp M).QR (-(D.fp M).χR) D.PL)
    let C := 2 * (D.pop M).CObsL2 (D.fp M) Q o Cζ 1 +
      2 * variance (barF (D.famL M) (D.fp M).QR (-(D.fp M).χR) φ) D.PL
    Integrable (fun x => (nR⁻¹ * ∑ i, φ.φ (rowL (Sum.inl i) ((D.path M x.1.1 x.1.2).core.X (θs s x.2))) - c) ^ 2)
      ((D.pop M).PJ ι κ) ∧
    ∫ x, (nR⁻¹ * ∑ i, φ.φ (rowL (Sum.inl i) ((D.path M x.1.1 x.1.2).core.X (θs s x.2))) - c) ^ 2
        ∂((D.pop M).PJ ι κ) ≤ C / nR ∧
    variance (fun x => nR⁻¹ * ∑ i, φ.φ (rowL (Sum.inl i) ((D.path M x.1.1 x.1.2).core.X (θs s x.2))))
      ((D.pop M).PJ ι κ) ≤ C / nR ∧
    ∀ t : ℝ, 0 < t →
      ((D.pop M).PJ ι κ) {x | t / Q.s ≤
        |nR⁻¹ * ∑ i, φ.φ (rowL (Sum.inl i) ((D.path M x.1.1 x.1.2).core.X (θs s x.2))) - c|} ≤
        ENNReal.ofReal (C / t ^ 2) := by
  have := D.pL
  have := D.pR
  exact (D.pop M).rowAvgL_L2_var_tail_ann (D.fp M) H ⟨_, mem_U ⟨0, hM⟩⟩ (D.pop M).fp_spec φ
    (int_g0sqN (N := 16) (D.famL M) D.PL mL (by positivity) le_rfl (D.norm_grL M))
    (int_g0sqN (N := 16) (D.famR M) D.PR (h := fun w => w) mR zero_le_one (by positivity) (D.norm_grR M)) hs

/-- Annealed `lem:var` + `L²` + Chebyshev tail for `R`-row averages in gradient descent. -/
theorem rowAvgR_var_ann_gd [Nonempty ι] [Nonempty κ] (hM : 0 < M) {Q : Consts ι κ} (H : (D.pop M).QHyps Q)
    (φ : RowFn (GK M))
    (mL : Integrable (fun y => |D.G.lp y 0| ^ 32) D.PL)
    (mR : Integrable (fun w => |w| ^ 32) D.PR)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    let o := rowObs (ι := ι) (κ := κ) φ wR
    let Cζ := Real.sqrt 2 * (Real.sqrt Q.α * φ.h₁ + Q.α * φ.h₂)
    let c := ∫ y, φ.φ y ∂(lawF (D.famR M) (D.α • (D.fp M).QL) (-(D.α • (D.fp M).χL)) D.PR)
    let C := 2 * (D.pop M).CObsL2 (D.fp M) Q o Cζ 1 +
      2 * (Q.α * variance (barF (D.famR M) (D.α • (D.fp M).QL) (-(D.α • (D.fp M).χL)) φ) D.PR)
    Integrable (fun x => (pR⁻¹ * ∑ j, φ.φ (rowL (Sum.inr j) ((D.path M x.1.1 x.1.2).core.X (θs s x.2))) - c) ^ 2)
      ((D.pop M).PJ ι κ) ∧
    ∫ x, (pR⁻¹ * ∑ j, φ.φ (rowL (Sum.inr j) ((D.path M x.1.1 x.1.2).core.X (θs s x.2))) - c) ^ 2
        ∂((D.pop M).PJ ι κ) ≤ C / nR ∧
    variance (fun x => pR⁻¹ * ∑ j, φ.φ (rowL (Sum.inr j) ((D.path M x.1.1 x.1.2).core.X (θs s x.2))))
      ((D.pop M).PJ ι κ) ≤ C / nR ∧
    ∀ t : ℝ, 0 < t →
      ((D.pop M).PJ ι κ) {x | t / Q.s ≤
        |pR⁻¹ * ∑ j, φ.φ (rowL (Sum.inr j) ((D.path M x.1.1 x.1.2).core.X (θs s x.2))) - c|} ≤
        ENNReal.ofReal (C / t ^ 2) := by
  have := D.pL
  have := D.pR
  exact (D.pop M).rowAvgR_L2_var_tail_ann (D.fp M) H ⟨_, mem_U ⟨0, hM⟩⟩ (D.pop M).fp_spec φ
    (int_g0sqN (N := 16) (D.famL M) D.PL mL (by positivity) le_rfl (D.norm_grL M))
    (int_g0sqN (N := 16) (D.famR M) D.PR (h := fun w => w) mR zero_le_one (by positivity) (D.norm_grR M)) hs

end GDPop

namespace SGDPop

variable {M : ℕ} (D : SGDPop M)

/-- Annealed `L²` transfer for smooth observables in SGD, for every `s ∈ [0, 1]`. -/
theorem obs_L2_transfer_ann_sgd [Nonempty ι] [Nonempty κ] (hM : 0 < M) {Q : Consts ι κ} (H : D.pop.QHyps Q)
    (o : Frozen.Obs (EuclideanSpace ℝ ((ι ⊕ κ) × SK M))) {Cζ : ℝ} (hC : 0 ≤ Cζ) (q : ℕ)
    (h1 : ∀ z, ‖o.gΦ z‖ ≤ Cζ / Q.s * (1 + ‖z‖ / Q.s) ^ q)
    (h2 : ∀ z, ‖fderiv ℝ o.gΦ z‖ ≤ Cζ / nR * (1 + ‖z‖ / Q.s) ^ q)
    (mL : Integrable (fun x => |D.G.lp x.1 0| ^ (2 * (8 * (q + 1)))) D.PL)
    (mR : Integrable (fun x => |x.1| ^ (2 * (8 * (q + 1)))) D.PR)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    let γ := gaussPi (NC ι κ (SK M) + 1)
    let μ0 : (ι → Inp M) × (κ → Inp M) → ℝ := fun w => ∫ g, o.Φ ((D.path D.pop.fp w.1 w.2).core.X (θs 0 g)) ∂γ
    Integrable (fun x => (o.Φ ((D.path D.pop.fp x.1.1 x.1.2).core.X (θs s x.2)) - μ0 x.1) ^ 2) (D.pop.PJ ι κ) ∧
    ∫ x, (o.Φ ((D.path D.pop.fp x.1.1 x.1.2).core.X (θs s x.2)) - μ0 x.1) ^ 2 ∂(D.pop.PJ ι κ) ≤
      D.pop.CObsL2 D.pop.fp Q o Cζ q / nR := by
  have := D.pL
  have := D.pR
  have := D.cm_nonneg
  exact D.pop.obs_L2_transfer_ann D.pop.fp H ⟨_, memS_U ⟨0, hM⟩⟩ D.pop.fp_spec o hC q h1 h2
    (int_g0sqN D.famL D.PL mL (by positivity) (by positivity) D.norm_grL)
    (int_g0sqN D.famR D.PR (h := fun x => x.1) mR zero_le_one (by positivity) D.norm_grR) hs

/-- Annealed `lem:var` + `L²` + Chebyshev tail for `L`-row averages in SGD. -/
theorem rowAvgL_var_ann_sgd [Nonempty ι] [Nonempty κ] (hM : 0 < M) {Q : Consts ι κ} (H : D.pop.QHyps Q)
    (φ : RowFn (SK M))
    (mL : Integrable (fun x => |D.G.lp x.1 0| ^ 32) D.PL)
    (mR : Integrable (fun x => |x.1| ^ 32) D.PR)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    let o := rowObs (ι := ι) (κ := κ) φ wL
    let Cζ := Real.sqrt 2 * (φ.h₁ + φ.h₂)
    let c := ∫ y, φ.φ y ∂(lawF D.famL D.pop.fp.QR (-D.pop.fp.χR) D.PL)
    let C := 2 * D.pop.CObsL2 D.pop.fp Q o Cζ 1 +
      2 * variance (barF D.famL D.pop.fp.QR (-D.pop.fp.χR) φ) D.PL
    Integrable (fun x => (nR⁻¹ * ∑ i, φ.φ (rowL (Sum.inl i) ((D.path D.pop.fp x.1.1 x.1.2).core.X (θs s x.2))) - c) ^ 2)
      (D.pop.PJ ι κ) ∧
    ∫ x, (nR⁻¹ * ∑ i, φ.φ (rowL (Sum.inl i) ((D.path D.pop.fp x.1.1 x.1.2).core.X (θs s x.2))) - c) ^ 2
        ∂(D.pop.PJ ι κ) ≤ C / nR ∧
    variance (fun x => nR⁻¹ * ∑ i, φ.φ (rowL (Sum.inl i) ((D.path D.pop.fp x.1.1 x.1.2).core.X (θs s x.2))))
      (D.pop.PJ ι κ) ≤ C / nR ∧
    ∀ t : ℝ, 0 < t →
      (D.pop.PJ ι κ) {x | t / Q.s ≤
        |nR⁻¹ * ∑ i, φ.φ (rowL (Sum.inl i) ((D.path D.pop.fp x.1.1 x.1.2).core.X (θs s x.2))) - c|} ≤
        ENNReal.ofReal (C / t ^ 2) := by
  have := D.pL
  have := D.pR
  have := D.cm_nonneg
  exact D.pop.rowAvgL_L2_var_tail_ann D.pop.fp H ⟨_, memS_U ⟨0, hM⟩⟩ D.pop.fp_spec φ
    (int_g0sqN (N := 16) D.famL D.PL mL (by positivity) (by positivity) D.norm_grL)
    (int_g0sqN (N := 16) D.famR D.PR (h := fun x => x.1) mR zero_le_one (by positivity) D.norm_grR) hs

/-- Annealed `lem:var` + `L²` + Chebyshev tail for `R`-row averages in SGD. -/
theorem rowAvgR_var_ann_sgd [Nonempty ι] [Nonempty κ] (hM : 0 < M) {Q : Consts ι κ} (H : D.pop.QHyps Q)
    (φ : RowFn (SK M))
    (mL : Integrable (fun x => |D.G.lp x.1 0| ^ 32) D.PL)
    (mR : Integrable (fun x => |x.1| ^ 32) D.PR)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    let o := rowObs (ι := ι) (κ := κ) φ wR
    let Cζ := Real.sqrt 2 * (Real.sqrt Q.α * φ.h₁ + Q.α * φ.h₂)
    let c := ∫ y, φ.φ y ∂(lawF D.famR (D.α • D.pop.fp.QL) (-(D.α • D.pop.fp.χL)) D.PR)
    let C := 2 * D.pop.CObsL2 D.pop.fp Q o Cζ 1 +
      2 * (Q.α * variance (barF D.famR (D.α • D.pop.fp.QL) (-(D.α • D.pop.fp.χL)) φ) D.PR)
    Integrable (fun x => (pR⁻¹ * ∑ j, φ.φ (rowL (Sum.inr j) ((D.path D.pop.fp x.1.1 x.1.2).core.X (θs s x.2))) - c) ^ 2)
      (D.pop.PJ ι κ) ∧
    ∫ x, (pR⁻¹ * ∑ j, φ.φ (rowL (Sum.inr j) ((D.path D.pop.fp x.1.1 x.1.2).core.X (θs s x.2))) - c) ^ 2
        ∂(D.pop.PJ ι κ) ≤ C / nR ∧
    variance (fun x => pR⁻¹ * ∑ j, φ.φ (rowL (Sum.inr j) ((D.path D.pop.fp x.1.1 x.1.2).core.X (θs s x.2))))
      (D.pop.PJ ι κ) ≤ C / nR ∧
    ∀ t : ℝ, 0 < t →
      (D.pop.PJ ι κ) {x | t / Q.s ≤
        |pR⁻¹ * ∑ j, φ.φ (rowL (Sum.inr j) ((D.path D.pop.fp x.1.1 x.1.2).core.X (θs s x.2))) - c|} ≤
        ENNReal.ofReal (C / t ^ 2) := by
  have := D.pL
  have := D.pR
  have := D.cm_nonneg
  exact D.pop.rowAvgR_L2_var_tail_ann D.pop.fp H ⟨_, memS_U ⟨0, hM⟩⟩ D.pop.fp_spec φ
    (int_g0sqN (N := 16) D.famL D.PL mL (by positivity) (by positivity) D.norm_grL)
    (int_g0sqN (N := 16) D.famR D.PR (h := fun x => x.1) mR zero_le_one (by positivity) D.norm_grR) hs

end SGDPop

end FrozenCGMT.MSR
