/-
**Unconditional annealed `lem:var` and `cor:obs-smooth` for non-convex MSR actions and gradient descent
(`thm:nonconvex`) with Gaussian row inputs.**

In `MSR/ObsVarAnn`, `obs_L2_var_tail_ann` establishes `Var_{w,g}(ζ(x_s)) ≤ C/n` and the Chebyshev tail
`P_{w,g}(|ζ(x_s) - E ζ(x_0)| ≥ t/√n) ≤ C/t²` for general smooth observables `ζ`, conditional on
`Var_w(E_g ζ(x_0)) ≤ V₀/n`. Here we discharge that hypothesis for Gaussian row inputs via `row_poincare`:
* `RowFamC1`: joint `C¹` regularity of `(ξ, y) ↦ ∇f_ξ(P y)` with bounded `ξ`-derivative `‖∂_ξ ∇f_ξ(P y)‖ ≤ C`.
* `RowFam.contDiff_sol`, `RowFam.norm_fderiv_sol_le`: `ξ ↦ F.sol ξ S z` is `C¹` (finite causal iteration of `C¹` maps)
  with `‖∂_ξ sol(ξ, S, z)‖ ≤ F.κr S * C` (by `implicit_deriv` and `norm_le_hess`).
* `PopProb.var0_le_of_gauss`: for Gaussian row inputs `PL, PR` on Banach spaces `EL, ER`,
  `Var_w(E_g ζ(x_0)) ≤ V₀ / n` with `V₀` independent of `n`, using `row_poincare` for each fixed `g` and Jensen.
* **`PopProb.obs_var_tail_ann_gauss`**: unconditional annealed `L²`, variance, and Chebyshev tail for general smooth
  observables `ζ` at every `s ∈ [0, 1]`.
* **`GDPop.obs_var_tail_ann_gd_gauss`**: concrete instantiation for gradient descent with Gaussian labels `PL` and
  Gaussian initial weights `PR`, deriving all required moment bounds automatically from Gaussianity.
-/
import FrozenCGMT.MSR.ObsVarAnn
import FrozenCGMT.Annealed.VarW

open Matrix Finset RealInnerProductSpace FrozenCGMT.Gauss MeasureTheory WithLp ProbabilityTheory
open FrozenCGMT.Bridge FrozenCGMT.Annealed
open FrozenCGMT.Est (Consts)
open scoped ENNReal

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000

namespace FrozenCGMT.MSR

/-! ### 1. `C¹` regularity and derivative bound for causal row solutions -/

section RowSolC1

variable {K τ E : Type*} [Fintype K] [Fintype τ] [DecidableEq K]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

local notation "EK" => EuclideanSpace ℝ K

/-- Finite sum of `C¹` functions is `C¹`. -/
lemma contDiff_finsetSum {ι E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {s : Finset ι} {f : ι → E → F}
    (hf : ∀ i ∈ s, ContDiff ℝ 1 (f i)) : ContDiff ℝ 1 fun x => ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [contDiff_const]
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- Iterates of a jointly `C¹` map are `C¹` in the parameter. -/
lemma contDiff_iter_of {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [Zero G]
    {T : E → G → G} (h : ContDiff ℝ 1 fun q : E × G => T q.1 q.2) (k : ℕ) :
    ContDiff ℝ 1 fun x => (T x)^[k] 0 := by
  induction k with
  | zero => exact contDiff_const
  | succ k ih =>
    simp_rw [Function.iterate_succ_apply']
    exact h.comp (contDiff_id.prodMk ih)

/-- Joint `C¹` regularity and bounded `ξ`-derivative of a causal row family. -/
structure RowFamC1 {Y : Lay K} (F : RowFam E Y τ) (C : ℝ) : Prop where
  hC : 0 ≤ C
  hcd : ContDiff ℝ 1 fun q : E × EK => (F.R q.1).gr (Y.Pr q.2)
  hbd : ∀ ξ y, ‖fderiv ℝ (fun ξ' => (F.R ξ').gr (Y.Pr y)) ξ‖ ≤ C

/-- `ξ ↦ F.sol ξ S z` is `C¹` under `RowFamC1`. -/
lemma RowFam.contDiff_sol {Y : Lay K} {F : RowFam E Y τ} {C : ℝ} (hF : RowFamC1 F C)
    (S : Matrix K K ℝ) (z : EK) :
    ContDiff ℝ 1 fun ξ => F.sol ξ S z := by
  have hTr : ContDiff ℝ 1 fun q : E × EK => F.Tr q.1 S z q.2 := by
    unfold RowFam.Tr
    have hP : ContDiff ℝ 1 fun q : E × EK => Y.Pr q.2 := Y.Pr.contDiff.comp contDiff_snd
    have hS : ContDiff ℝ 1 fun q : E × EK => mclm S (Y.Pr q.2) := (mclm S).contDiff.comp hP
    exact hP.sub (Y.Js.contDiff.comp ((contDiff_const.add hF.hcd).add hS))
  exact contDiff_iter_of hTr Y.m

/-- `‖∂_ξ (F.sol ξ S z)‖ ≤ F.κr S * C` under `RowFamC1`. -/
lemma RowFam.norm_fderiv_sol_le {Y : Lay K} {F : RowFam E Y τ} {C : ℝ} (hF : RowFamC1 F C)
    {S : Matrix K K ℝ} (hS : SOk Y S) (z : EK) (ξ : E) :
    ‖fderiv ℝ (fun ξ' => F.sol ξ' S z) ξ‖ ≤ F.κr S * C := by
  have hsol_cd : ContDiff ℝ 1 fun ξ' => F.sol ξ' S z := F.contDiff_sol hF S z
  let Γ : E × EK → EK := fun q => (z - Y.Pr z) + (F.R q.1).gr (Y.Pr q.2) + mclm S (Y.Pr q.2)
  have hΓ_cd : ContDiff ℝ 1 Γ := by
    have hP : ContDiff ℝ 1 fun q : E × EK => Y.Pr q.2 := Y.Pr.contDiff.comp contDiff_snd
    exact (contDiff_const.add hF.hcd).add ((mclm S).contDiff.comp hP)
  have hΓ0 : ∀ ξ', Γ (ξ', F.sol ξ' S z) = 0 := fun ξ' => by
    have hspec := ((F.cdata ξ' hS z).stat_iff F.cH_nonneg (F.fderiv_le ξ') RowFam.θ1
      (fun x y hy => (F.ok ξ').lin x y hy) (F.sol ξ' S z)).2 (F.X_data hS ξ' z).symm
    rw [F.grad_data ξ' hS z] at hspec
    simp only [RowFam.θ1, zero_mul, zero_smul, sum_const_zero, zero_add, one_mul, one_pow, one_smul] at hspec
    have hPr := F.Pr_sol hS ξ' z
    show (z - Y.Pr z) + (F.R ξ').gr (Y.Pr (F.sol ξ' S z)) + mclm S (Y.Pr (F.sol ξ' S z)) = 0
    rw [hPr]
    convert hspec using 1
  set y₀ := F.sol ξ S z
  have hPr0 : Y.Pr y₀ = y₀ := F.Pr_sol hS ξ z
  have hHy : HasFDerivAt (fun y => Γ (ξ, y)) (F.hess ξ S z ∘L Y.Pr) y₀ := by
    have h1 : HasFDerivAt (fun y => (F.R ξ).gr (Y.Pr y)) (fderiv ℝ (F.R ξ).gr y₀ ∘L Y.Pr) y₀ := by
      have hcd_gr : ContDiff ℝ 1 (F.R ξ).gr := (F.data ξ hS z).hgf.of_le (by norm_num)
      have hd : HasFDerivAt (F.R ξ).gr (fderiv ℝ (F.R ξ).gr (Y.Pr y₀)) (Y.Pr y₀) :=
        (hcd_gr.differentiable one_ne_zero (Y.Pr y₀)).hasFDerivAt
      have hc := hd.comp y₀ (Y.Pr.hasFDerivAt (x := y₀))
      rw [hPr0] at hc
      exact hc
    have h2 : HasFDerivAt (fun y => mclm S (Y.Pr y)) (mclm S ∘L Y.Pr) y₀ :=
      (mclm S ∘L Y.Pr).hasFDerivAt
    have h3 := ((hasFDerivAt_const (z - Y.Pr z) y₀).add h1).add h2
    refine h3.congr_fderiv ?_
    ext v; simp [RowFam.hess, y₀]
  have hA : HasFDerivAt (fun ξ' => Γ (ξ', y₀)) (fderiv ℝ (fun ξ' => (F.R ξ').gr (Y.Pr y₀)) ξ) ξ := by
    have hd : DifferentiableAt ℝ (fun ξ' => (F.R ξ').gr (Y.Pr y₀)) ξ :=
      (hF.hcd.comp (contDiff_id.prodMk contDiff_const)).differentiable one_ne_zero ξ
    have h3 := ((hasFDerivAt_const (z - Y.Pr z) ξ).add hd.hasFDerivAt).add
      (hasFDerivAt_const (mclm S (Y.Pr y₀)) ξ)
    refine h3.congr_fderiv ?_
    ext v; simp
  have hPr_d : ∀ η : E, Y.Pr (fderiv ℝ (fun ξ' => F.sol ξ' S z) ξ η) =
      fderiv ℝ (fun ξ' => F.sol ξ' S z) ξ η := fun η => by
    have h1 : HasFDerivAt (fun ξ' => Y.Pr (F.sol ξ' S z))
        (Y.Pr ∘L fderiv ℝ (fun ξ' => F.sol ξ' S z) ξ) ξ :=
      Y.Pr.hasFDerivAt.comp ξ (hsol_cd.differentiable one_ne_zero ξ).hasFDerivAt
    have h2 : (fun ξ' => Y.Pr (F.sol ξ' S z)) = fun ξ' => F.sol ξ' S z :=
      funext fun ξ' => F.Pr_sol hS ξ' z
    rw [h2] at h1
    have hu := h1.unique (hsol_cd.differentiable one_ne_zero ξ).hasFDerivAt
    exact congrArg (fun L : E →L[ℝ] EK => L η) hu
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (F.κr_nonneg S) hF.hC) fun η => ?_
  have himp := implicit_deriv (hΓ_cd.differentiable one_ne_zero (ξ, y₀))
    (hsol_cd.differentiable one_ne_zero ξ).hasFDerivAt hΓ0 hHy hA η
  simp only [ContinuousLinearMap.comp_apply, hPr_d] at himp
  calc ‖fderiv ℝ (fun ξ' => F.sol ξ' S z) ξ η‖
      ≤ F.κr S * ‖F.hess ξ S z (fderiv ℝ (fun ξ' => F.sol ξ' S z) ξ η)‖ := F.norm_le_hess hS ξ z _
    _ = F.κr S * ‖fderiv ℝ (fun ξ' => (F.R ξ').gr (Y.Pr y₀)) ξ η‖ := by rw [himp, norm_neg]
    _ ≤ F.κr S * (‖fderiv ℝ (fun ξ' => (F.R ξ').gr (Y.Pr y₀)) ξ‖ * ‖η‖) :=
        mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ η) (F.κr_nonneg S)
    _ ≤ F.κr S * (C * ‖η‖) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hF.hbd ξ y₀) (norm_nonneg η)) (F.κr_nonneg S)
    _ = F.κr S * C * ‖η‖ := by ring

end RowSolC1

/-! ### 2. `Var_w(E_g ζ(x_0)) ≤ V₀ / n` via Gaussian Poincaré in `w` -/

section MwGen

variable {ι κ K τ EL ER : Type*} [Fintype ι] [Fintype κ] [Fintype K] [Fintype τ]
  [DecidableEq ι] [DecidableEq κ] [DecidableEq K]
  [TopologicalSpace EL] [MeasurableSpace EL] [OpensMeasurableSpace EL] [SecondCountableTopology EL]
  [TopologicalSpace ER] [MeasurableSpace ER] [OpensMeasurableSpace ER] [SecondCountableTopology ER]
  {S : Cols K} (P : PopProb S τ EL ER) (V : KP S)

local notation "nR" => (Fintype.card ι : ℝ)
local notation "pR" => (Fintype.card κ : ℝ)

/-- Dimension-free bound on `∫ w, P.Mw V q w ∂μW`. -/
noncomputable def PopProb.MwAnn (Q : Consts ι κ) (q : ℕ) : ℝ :=
  P.aM V q + bM q * 2 ^ (4 * (q + 1)) *
    ((∫ ξ, g0sq P.FL ξ ^ (4 * (q + 1)) ∂P.PL) +
      Q.α⁻¹ ^ (4 * (q + 1)) * ∫ ς, g0sq P.FR ς ^ (4 * (q + 1)) ∂P.PR)


/-- `∫ w, P.Mw V q w ∂μW ≤ P.MwAnn V Q q`. -/
lemma PopProb.integral_Mw_le [Nonempty ι] [Nonempty κ] {Q : Consts ι κ} (H : P.QHyps Q) (q : ℕ)
    (m4L : Integrable (fun ξ => g0sq P.FL ξ ^ (4 * (q + 1))) P.PL)
    (m4R : Integrable (fun ς => g0sq P.FR ς ^ (4 * (q + 1))) P.PR) :
    ∫ w : (ι → EL) × (κ → ER), P.Mw V q w ∂(PW ι κ P.PL P.PR) ≤ P.MwAnn V Q q := by
  have := P.pL
  have := P.pR
  set N := 4 * (q + 1)
  set μL := Measure.pi fun _ : ι => P.PL
  set μR := Measure.pi fun _ : κ => P.PR
  set μW := PW ι κ P.PL P.PR
  have h1 : Integrable (fun w : (ι → EL) × (κ → ER) => nR⁻¹ * ∑ i, g0sq P.FL (w.1 i) ^ N) μW := by
    have := (integrable_finsetSum Finset.univ fun i _ =>
      (MeasureTheory.measurePreserving_eval (fun _ : ι => P.PL) i).integrable_comp_of_integrable m4L).const_mul nR⁻¹
    exact (int_comp_eval_fst μL μR this).1
  have h2 : Integrable (fun w : (ι → EL) × (κ → ER) => pR⁻¹ * ∑ j, g0sq P.FR (w.2 j) ^ N) μW := by
    have := (integrable_finsetSum Finset.univ fun j _ =>
      (MeasureTheory.measurePreserving_eval (fun _ : κ => P.PR) j).integrable_comp_of_integrable m4R).const_mul pR⁻¹
    exact (int_comp_eval_snd μL μR this).1
  have i1 : ∫ w : (ι → EL) × (κ → ER), nR⁻¹ * ∑ i, g0sq P.FL (w.1 i) ^ N ∂μW =
      ∫ ξ, g0sq P.FL ξ ^ N ∂P.PL := by
    have hL : Integrable (fun ξ : ι → EL => nR⁻¹ * ∑ i, g0sq P.FL (ξ i) ^ N) μL :=
      (integrable_finsetSum Finset.univ fun i _ =>
        (MeasureTheory.measurePreserving_eval (fun _ : ι => P.PL) i).integrable_comp_of_integrable m4L).const_mul nR⁻¹
    have hfst := (int_comp_eval_fst μL μR hL).2
    show ∫ w : (ι → EL) × (κ → ER), nR⁻¹ * ∑ i, g0sq P.FL (w.1 i) ^ N ∂(μL.prod μR) = _
    rw [hfst, integral_const_mul,
      integral_finsetSum (f := fun i (a : ι → EL) => g0sq P.FL (a i) ^ N) Finset.univ fun i _ =>
        (MeasureTheory.measurePreserving_eval (fun _ : ι => P.PL) i).integrable_comp_of_integrable m4L]
    have e : ∀ i : ι, ∫ ξ : ι → EL, g0sq P.FL (ξ i) ^ N ∂(Measure.pi fun _ : ι => P.PL) = ∫ ξ, g0sq P.FL ξ ^ N ∂P.PL := fun i =>
      integral_comp_eval (μ := fun _ : ι => P.PL) (f := fun ξ => g0sq P.FL ξ ^ N) m4L.aestronglyMeasurable
    simp_rw [e, sum_const, card_univ, nsmul_eq_mul]
    have hn := nR_pos Q
    field_simp [hn.ne']
  have i2 : ∫ w : (ι → EL) × (κ → ER), pR⁻¹ * ∑ j, g0sq P.FR (w.2 j) ^ N ∂μW =
      ∫ ς, g0sq P.FR ς ^ N ∂P.PR := by
    have hR : Integrable (fun ς : κ → ER => pR⁻¹ * ∑ j, g0sq P.FR (ς j) ^ N) μR :=
      (integrable_finsetSum Finset.univ fun j _ =>
        (MeasureTheory.measurePreserving_eval (fun _ : κ => P.PR) j).integrable_comp_of_integrable m4R).const_mul pR⁻¹
    have hsnd := (int_comp_eval_snd μL μR hR).2
    show ∫ w : (ι → EL) × (κ → ER), pR⁻¹ * ∑ j, g0sq P.FR (w.2 j) ^ N ∂(μL.prod μR) = _
    rw [hsnd, integral_const_mul,
      integral_finsetSum (f := fun j (a : κ → ER) => g0sq P.FR (a j) ^ N) Finset.univ fun j _ =>
        (MeasureTheory.measurePreserving_eval (fun _ : κ => P.PR) j).integrable_comp_of_integrable m4R]
    have e : ∀ j : κ, ∫ ς : κ → ER, g0sq P.FR (ς j) ^ N ∂(Measure.pi fun _ : κ => P.PR) = ∫ ς, g0sq P.FR ς ^ N ∂P.PR := fun j =>
      integral_comp_eval (μ := fun _ : κ => P.PR) (f := fun ς => g0sq P.FR ς ^ N) m4R.aestronglyMeasurable
    simp_rw [e, sum_const, card_univ, nsmul_eq_mul]
    have hp := pR_pos Q
    field_simp [hp.ne']
  have hdom : Integrable (fun w : (ι → EL) × (κ → ER) =>
      P.aM V q + bM q * 2 ^ N * (nR⁻¹ * ∑ i, g0sq P.FL (w.1 i) ^ N +
        Q.α⁻¹ ^ N * (pR⁻¹ * ∑ j, g0sq P.FR (w.2 j) ^ N))) μW :=
    (integrable_const _).add ((h1.add (h2.const_mul _)).const_mul _)
  have hpt : ∀ w : (ι → EL) × (κ → ER), P.Mw V q w ≤
      P.aM V q + bM q * 2 ^ N * (nR⁻¹ * ∑ i, g0sq P.FL (w.1 i) ^ N +
        Q.α⁻¹ ^ N * (pR⁻¹ * ∑ j, g0sq P.FR (w.2 j) ^ N)) := fun w => by
    have hM := P.Mw_le V (Q := Q) q w
    have hc := P.c0w_pow_le V (Q := Q) N w
    have e2N : 2 * N = 8 * (q + 1) := by omega
    rw [e2N] at hc
    have hb0 : 0 ≤ bM q := by unfold bM; positivity
    have hmul := mul_le_mul_of_nonneg_left hc hb0
    linarith
  have hMwi : Integrable (fun w : (ι → EL) × (κ → ER) => P.Mw V q w) μW :=
    hdom.mono' (P.continuous_Mw V q).aestronglyMeasurable (ae_of_all _ fun w => by
      rw [Real.norm_eq_abs, abs_of_nonneg (P.Mw_nonneg V H q w)]; exact hpt w)
  refine (integral_mono hMwi hdom hpt).trans (le_of_eq ?_)
  have : IsProbabilityMeasure μW := by unfold μW PW; infer_instance
  have h12 : Integrable (fun w : (ι → EL) × (κ → ER) =>
      nR⁻¹ * ∑ i, g0sq P.FL (w.1 i) ^ N + Q.α⁻¹ ^ N * (pR⁻¹ * ∑ j, g0sq P.FR (w.2 j) ^ N)) μW :=
    h1.add (h2.const_mul (Q.α⁻¹ ^ N))
  rw [integral_add (integrable_const (P.aM V q)) (h12.const_mul (bM q * 2 ^ N)),
    integral_const, probReal_univ, one_smul, integral_const_mul,
    integral_add h1 (h2.const_mul (Q.α⁻¹ ^ N)), integral_const_mul (Q.α⁻¹ ^ N), i1, i2]
  rfl

end MwGen

section VarWGauss

variable {ι κ K τ EL ER : Type*} [Fintype ι] [Fintype κ] [Fintype K] [Fintype τ]
  [DecidableEq ι] [DecidableEq κ] [DecidableEq K]
  [NormedAddCommGroup EL] [NormedSpace ℝ EL] [MeasurableSpace EL] [BorelSpace EL]
  [SecondCountableTopology EL] [CompleteSpace EL]
  [NormedAddCommGroup ER] [NormedSpace ℝ ER] [MeasurableSpace ER] [BorelSpace ER]
  [SecondCountableTopology ER] [CompleteSpace ER]
  {S : Cols K} (P : PopProb S τ EL ER) (V : KP S)

local notation "Sp" => EuclideanSpace ℝ ((ι ⊕ κ) × K)
local notation "EK" => EuclideanSpace ℝ K
local notation "nR" => (Fintype.card ι : ℝ)
local notation "pR" => (Fintype.card κ : ℝ)
local notation "θs" => Frozen.Core.thS

/-- Dimension-free variance constant `V₀` for `Var_w(E_g ζ(x_0)) ≤ V₀ / n`. -/
noncomputable def PopProb.V0Gauss (Q : Consts ι κ) (CL CR Cζ : ℝ) (q : ℕ) : ℝ :=
  Real.pi ^ 2 / 4 * (rowVar P.PL + rowVar P.PR) *
    (max (P.FL.κr (-V.χR) * CL) (P.FR.κr (-(P.α • V.χL)) * CR)) ^ 2 * Cζ ^ 2 * P.MwAnn V Q q

/-- At `s = 0`, `w ↦ X_0(w, g)` is decoupled across rows and `C¹`, with `rowNormSq` bound on `o.Φ ∘ X_0(·, g)`. -/
lemma PopProb.rowNormSq_dF0 [Nonempty ι] [Nonempty κ] {Q : Consts ι κ} (H : P.QHyps Q)
    {CL CR : ℝ} (hCL : RowFamC1 P.FL CL) (hCR : RowFamC1 P.FR CR)
    (o : Frozen.Obs Sp) {Cζ : ℝ} (hC : 0 ≤ Cζ) (q : ℕ)
    (h1 : ∀ z, ‖o.gΦ z‖ ≤ Cζ / Q.s * (1 + ‖z‖ / Q.s) ^ q)
    (g : Fin (NC ι κ K + 1) → ℝ) :
    ContDiff ℝ 1 (fun w : (ι → EL) × (κ → ER) => o.Φ ((P.inst V w.1 w.2).core.X (θs 0 g))) ∧
    ∀ w : (ι → EL) × (κ → ER),
      rowNormSq (fderiv ℝ (fun w' : (ι → EL) × (κ → ER) => o.Φ ((P.inst V w'.1 w'.2).core.X (θs 0 g))) w) ≤
        (max (P.FL.κr (-V.χR) * CL) (P.FR.κr (-(P.α • V.χL)) * CR)) ^ 2 * Cζ ^ 2 / nR *
          Mask.Wt (P.inst V w.1 w.2).core (θs 0 g) ^ (4 * (q + 1)) := by
  have hα : (Fintype.card ι : ℝ) / (Fintype.card κ : ℝ) = P.α := by
    rw [np_ratio Q, H.hα]
  -- Noise vectors at `s = 0` depend only on `(V, g)`, NOT on `w`!
  let w₀ : (ι → EL) × (κ → ER) := (fun _ => 0, fun _ => 0)
  let zL : ι → EK := fun i => noiseMap ((P.inst V w₀.1 w₀.2).ur (Sum.inl i)) g
  let zR : κ → EK := fun j => noiseMap ((P.inst V w₀.1 w₀.2).ur (Sum.inr j)) g
  have hX0 : ∀ w : (ι → EL) × (κ → ER),
      (P.inst V w.1 w.2).core.X (θs 0 g) =
        (∑ i : ι, embL (Sum.inl i) (P.FL.sol (w.1 i) (-V.χR) (zL i))) +
        (∑ j : κ, embL (Sum.inr j) (P.FR.sol (w.2 j) (-(P.α • V.χL)) (zR j))) := fun w => by
    have hsum : ∀ x : Sp, x = (∑ i : ι, embL (Sum.inl i) (rowL (Sum.inl i) x)) +
        (∑ j : κ, embL (Sum.inr j) (rowL (Sum.inr j) x)) := fun x => by
      have h := sum_embL_rowL x
      rw [Fintype.sum_sum_type] at h
      exact h.symm
    rw [hsum ((P.inst V w.1 w.2).core.X (θs 0 g))]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [P.xL_eq V w.1 w.2 i g]; rfl
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [P.xR_eq V w.1 w.2 hα j g]; rfl
  -- `w ↦ X_0(w, g)` is `C¹`
  have hX0_cd : ContDiff ℝ 1 (fun w : (ι → EL) × (κ → ER) => (P.inst V w.1 w.2).core.X (θs 0 g)) := by
    simp_rw [hX0]
    have hL : ContDiff ℝ 1 fun w : (ι → EL) × (κ → ER) =>
        (∑ i : ι, embL (Sum.inl i) (P.FL.sol (w.1 i) (-V.χR) (zL i)) : Sp) := by
      refine contDiff_finsetSum fun i _ => ?_
      have ha : ContDiff ℝ 1 fun w : (ι → EL) × (κ → ER) => w.1 i :=
        (contDiff_apply ℝ (fun _ : ι => EL) i).comp contDiff_fst
      have hs := (P.FL.contDiff_sol hCL (-V.χR) (zL i)).comp ha
      exact (embL (K := K) (Sum.inl i : ι ⊕ κ)).contDiff.comp hs
    have hR : ContDiff ℝ 1 fun w : (ι → EL) × (κ → ER) =>
        (∑ j : κ, embL (Sum.inr j) (P.FR.sol (w.2 j) (-(P.α • V.χL)) (zR j)) : Sp) := by
      refine contDiff_finsetSum fun j _ => ?_
      have ha : ContDiff ℝ 1 fun w : (ι → EL) × (κ → ER) => w.2 j :=
        (contDiff_apply ℝ (fun _ : κ => ER) j).comp contDiff_snd
      have hs := (P.FR.contDiff_sol hCR (-(P.α • V.χL)) (zR j)).comp ha
      exact (embL (K := K) (Sum.inr j : ι ⊕ κ)).contDiff.comp hs
    exact hL.add hR
  -- `o.Φ` is `C¹`
  have hΦ_cd : ContDiff ℝ 1 o.Φ := by
    rw [contDiff_one_iff_fderiv]
    refine ⟨fun z => (o.hΦ z).differentiableAt, ?_⟩
    have e : fderiv ℝ o.Φ = fun z => innerSL ℝ (o.gΦ z) := funext fun z => (o.hΦ z).fderiv
    rw [e]
    exact (InnerProductSpace.toDual ℝ Sp).continuous.comp (o.hgΦ.continuous)
  refine ⟨hΦ_cd.comp hX0_cd, fun w => ?_⟩
  set x := (P.inst V w.1 w.2).core.X (θs 0 g)
  set KC : ℝ := max (P.FL.κr (-V.χR) * CL) (P.FR.κr (-(P.α • V.χL)) * CR)
  have hKC_L : P.FL.κr (-V.χR) * CL ≤ KC := le_max_left _ _
  have hKC_R : P.FR.κr (-(P.α • V.χL)) * CR ≤ KC := le_max_right _ _
  have hKC0 : 0 ≤ KC := (mul_nonneg (P.FL.κr_nonneg _) hCL.hC).trans hKC_L
  -- Bound each `L`-row partial derivative
  have hpartL : ∀ i : ι,
      ‖fderiv ℝ (fun w' : (ι → EL) × (κ → ER) => o.Φ ((P.inst V w'.1 w'.2).core.X (θs 0 g))) w ∘L
        incL κ ER i‖ ≤ KC * ‖rowL (Sum.inl i) (o.gΦ x)‖ := fun i => by
    refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hKC0 (norm_nonneg _)) fun η => ?_
    have hcomp : HasFDerivAt
        (fun ξ' : EL => o.Φ ((P.inst V (Function.update w.1 i ξ') w.2).core.X (θs 0 g)))
        ((fderiv ℝ (fun w' : (ι → EL) × (κ → ER) => o.Φ ((P.inst V w'.1 w'.2).core.X (θs 0 g))) w) ∘L
          incL κ ER i) (w.1 i) := by
      have hupd : HasFDerivAt (fun ξ' : EL => (Function.update w.1 i ξ', w.2)) (incL κ ER i) (w.1 i) := by
        have h1 : (fun ξ' : EL => (Function.update w.1 i ξ', w.2)) =
            fun ξ' => w + incL κ ER i (ξ' - w.1 i) := by
          funext ξ'; ext k
          · simp only [incL, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply,
              ContinuousLinearMap.single_apply, Prod.fst_add, Pi.add_apply]
            by_cases hk : k = i
            · subst hk; simp
            · simp [Function.update_of_ne hk, Pi.single_eq_of_ne hk]
          · simp [incL]
        rw [h1]
        have := ((hasFDerivAt_id (𝕜 := ℝ) (w.1 i)).sub_const (w.1 i))
        have h2 := (incL κ ER i).hasFDerivAt.comp (w.1 i) this |>.const_add w
        simpa using h2
      have hF : HasFDerivAt (fun w' : (ι → EL) × (κ → ER) => o.Φ ((P.inst V w'.1 w'.2).core.X (θs 0 g)))
          (fderiv ℝ (fun w' => o.Φ ((P.inst V w'.1 w'.2).core.X (θs 0 g))) w) (Function.update w.1 i (w.1 i), w.2) := by
        rw [Function.update_eq_self]
        exact ((hΦ_cd.comp hX0_cd).differentiable one_ne_zero w).hasFDerivAt
      exact hF.comp (w.1 i) hupd
    have hupd_eq : ∀ ξ' : EL,
        (P.inst V (Function.update w.1 i ξ') w.2).core.X (θs 0 g) =
          x + embL (Sum.inl i) (P.FL.sol ξ' (-V.χR) (zL i) - P.FL.sol (w.1 i) (-V.χR) (zL i)) := fun ξ' => by
      have h1' := hX0 (Function.update w.1 i ξ', w.2)
      dsimp only at h1'
      have h2' := hX0 w
      have hdiff : (∑ i' : ι, embL (Sum.inl i') (P.FL.sol (Function.update w.1 i ξ' i') (-V.χR) (zL i')) : Sp) -
          (∑ i' : ι, embL (Sum.inl i') (P.FL.sol (w.1 i') (-V.χR) (zL i'))) =
          embL (Sum.inl i) (P.FL.sol ξ' (-V.χR) (zL i) - P.FL.sol (w.1 i) (-V.χR) (zL i)) := by
        rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i (fun i' _ hi' => by
          rw [Function.update_of_ne hi', sub_self]) (by simp)]
        rw [Function.update_self, map_sub]
      rw [h1', show x = _ from h2', ← hdiff]
      abel
    have hcomp2 : HasFDerivAt
        (fun ξ' : EL => o.Φ ((P.inst V (Function.update w.1 i ξ') w.2).core.X (θs 0 g)))
        ((innerSL ℝ (o.gΦ x)) ∘L (embL (Sum.inl i) ∘L fderiv ℝ (fun ξ' => P.FL.sol ξ' (-V.χR) (zL i)) (w.1 i)))
        (w.1 i) := by
      simp_rw [hupd_eq]
      have hd_sol : HasFDerivAt (fun ξ' : EL => P.FL.sol ξ' (-V.χR) (zL i) - P.FL.sol (w.1 i) (-V.χR) (zL i))
          (fderiv ℝ (fun ξ' => P.FL.sol ξ' (-V.χR) (zL i)) (w.1 i)) (w.1 i) :=
        ((P.FL.contDiff_sol hCL (-V.χR) (zL i)).differentiable one_ne_zero (w.1 i)).hasFDerivAt.sub_const _
      have hd_x : HasFDerivAt
          (fun ξ' : EL => x + embL (Sum.inl i) (P.FL.sol ξ' (-V.χR) (zL i) - P.FL.sol (w.1 i) (-V.χR) (zL i)))
          (embL (Sum.inl i) ∘L fderiv ℝ (fun ξ' => P.FL.sol ξ' (-V.χR) (zL i)) (w.1 i)) (w.1 i) :=
        ((embL (Sum.inl i)).hasFDerivAt.comp (w.1 i) hd_sol).const_add x
      have hΦx : HasFDerivAt o.Φ (innerSL ℝ (o.gΦ x))
          (x + embL (Sum.inl i) (P.FL.sol (w.1 i) (-V.χR) (zL i) - P.FL.sol (w.1 i) (-V.χR) (zL i))) := by
        simpa using o.hΦ x
      exact hΦx.comp (w.1 i) hd_x
    have hu := hcomp.unique hcomp2
    rw [hu]
    simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply]
    rw [real_inner_comm, inner_embL, Real.norm_eq_abs]
    have h1' := abs_real_inner_le_norm (fderiv ℝ (fun ξ' => P.FL.sol ξ' (-V.χR) (zL i)) (w.1 i) η)
      (rowL (Sum.inl i) (o.gΦ x))
    have h2' := (ContinuousLinearMap.le_opNorm _ η).trans
      (mul_le_mul_of_nonneg_right ((P.FL.norm_fderiv_sol_le hCL V.sokL (zL i) (w.1 i)).trans hKC_L) (norm_nonneg η))
    calc |⟪fderiv ℝ (fun ξ' => P.FL.sol ξ' (-V.χR) (zL i)) (w.1 i) η, rowL (Sum.inl i) (o.gΦ x)⟫|
        ≤ ‖fderiv ℝ (fun ξ' => P.FL.sol ξ' (-V.χR) (zL i)) (w.1 i) η‖ * ‖rowL (Sum.inl i) (o.gΦ x)‖ := h1'
      _ ≤ (KC * ‖η‖) * ‖rowL (Sum.inl i) (o.gΦ x)‖ := mul_le_mul_of_nonneg_right h2' (norm_nonneg _)
      _ = KC * ‖rowL (Sum.inl i) (o.gΦ x)‖ * ‖η‖ := by ring
  -- Bound each `R`-row partial derivative
  have hpartR : ∀ j : κ,
      ‖fderiv ℝ (fun w' : (ι → EL) × (κ → ER) => o.Φ ((P.inst V w'.1 w'.2).core.X (θs 0 g))) w ∘L
        incR ι EL j‖ ≤ KC * ‖rowL (Sum.inr j) (o.gΦ x)‖ := fun j => by
    refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hKC0 (norm_nonneg _)) fun η => ?_
    have hcomp : HasFDerivAt
        (fun ς' : ER => o.Φ ((P.inst V w.1 (Function.update w.2 j ς')).core.X (θs 0 g)))
        ((fderiv ℝ (fun w' : (ι → EL) × (κ → ER) => o.Φ ((P.inst V w'.1 w'.2).core.X (θs 0 g))) w) ∘L
          incR ι EL j) (w.2 j) := by
      have hupd : HasFDerivAt (fun ς' : ER => (w.1, Function.update w.2 j ς')) (incR ι EL j) (w.2 j) := by
        have h1' : (fun ς' : ER => (w.1, Function.update w.2 j ς')) =
            fun ς' => w + incR ι EL j (ς' - w.2 j) := by
          funext ς'; ext k
          · simp [incR]
          · simp only [incR, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply,
              ContinuousLinearMap.single_apply, Prod.snd_add, Pi.add_apply]
            by_cases hk : k = j
            · subst hk; simp
            · simp [Function.update_of_ne hk, Pi.single_eq_of_ne hk]
        rw [h1']
        have := ((hasFDerivAt_id (𝕜 := ℝ) (w.2 j)).sub_const (w.2 j))
        have h2' := ((incR ι EL j).hasFDerivAt.comp (w.2 j) this).const_add w
        simpa using h2'
      have hF : HasFDerivAt (fun w' : (ι → EL) × (κ → ER) => o.Φ ((P.inst V w'.1 w'.2).core.X (θs 0 g)))
          (fderiv ℝ (fun w' => o.Φ ((P.inst V w'.1 w'.2).core.X (θs 0 g))) w) (w.1, Function.update w.2 j (w.2 j)) := by
        rw [Function.update_eq_self]
        exact ((hΦ_cd.comp hX0_cd).differentiable one_ne_zero w).hasFDerivAt
      exact hF.comp (w.2 j) hupd
    have hupd_eq : ∀ ς' : ER,
        (P.inst V w.1 (Function.update w.2 j ς')).core.X (θs 0 g) =
          x + embL (Sum.inr j) (P.FR.sol ς' (-(P.α • V.χL)) (zR j) - P.FR.sol (w.2 j) (-(P.α • V.χL)) (zR j)) := fun ς' => by
      have h1' := hX0 (w.1, Function.update w.2 j ς')
      dsimp only at h1'
      have h2' := hX0 w
      have hdiff : (∑ j' : κ, embL (Sum.inr j') (P.FR.sol (Function.update w.2 j ς' j') (-(P.α • V.χL)) (zR j')) : Sp) -
          (∑ j' : κ, embL (Sum.inr j') (P.FR.sol (w.2 j') (-(P.α • V.χL)) (zR j'))) =
          embL (Sum.inr j) (P.FR.sol ς' (-(P.α • V.χL)) (zR j) - P.FR.sol (w.2 j) (-(P.α • V.χL)) (zR j)) := by
        rw [← Finset.sum_sub_distrib, Finset.sum_eq_single j (fun j' _ hj' => by
          rw [Function.update_of_ne hj', sub_self]) (by simp)]
        rw [Function.update_self, map_sub]
      rw [h1', show x = _ from h2', ← hdiff]
      abel
    have hcomp2 : HasFDerivAt
        (fun ς' : ER => o.Φ ((P.inst V w.1 (Function.update w.2 j ς')).core.X (θs 0 g)))
        ((innerSL ℝ (o.gΦ x)) ∘L (embL (Sum.inr j) ∘L fderiv ℝ (fun ς' => P.FR.sol ς' (-(P.α • V.χL)) (zR j)) (w.2 j)))
        (w.2 j) := by
      simp_rw [hupd_eq]
      have hd_sol : HasFDerivAt
          (fun ς' : ER => P.FR.sol ς' (-(P.α • V.χL)) (zR j) - P.FR.sol (w.2 j) (-(P.α • V.χL)) (zR j))
          (fderiv ℝ (fun ς' => P.FR.sol ς' (-(P.α • V.χL)) (zR j)) (w.2 j)) (w.2 j) :=
        ((P.FR.contDiff_sol hCR (-(P.α • V.χL)) (zR j)).differentiable one_ne_zero (w.2 j)).hasFDerivAt.sub_const _
      have hd_x : HasFDerivAt
          (fun ς' : ER => x + embL (Sum.inr j) (P.FR.sol ς' (-(P.α • V.χL)) (zR j) - P.FR.sol (w.2 j) (-(P.α • V.χL)) (zR j)))
          (embL (Sum.inr j) ∘L fderiv ℝ (fun ς' => P.FR.sol ς' (-(P.α • V.χL)) (zR j)) (w.2 j)) (w.2 j) :=
        ((embL (Sum.inr j)).hasFDerivAt.comp (w.2 j) hd_sol).const_add x
      have hΦx : HasFDerivAt o.Φ (innerSL ℝ (o.gΦ x))
          (x + embL (Sum.inr j) (P.FR.sol (w.2 j) (-(P.α • V.χL)) (zR j) - P.FR.sol (w.2 j) (-(P.α • V.χL)) (zR j))) := by
        simpa using o.hΦ x
      exact hΦx.comp (w.2 j) hd_x
    have hu := hcomp.unique hcomp2
    rw [hu]
    simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply]
    rw [real_inner_comm, inner_embL, Real.norm_eq_abs]
    have h1' := abs_real_inner_le_norm (fderiv ℝ (fun ς' => P.FR.sol ς' (-(P.α • V.χL)) (zR j)) (w.2 j) η)
      (rowL (Sum.inr j) (o.gΦ x))
    have h2' := (ContinuousLinearMap.le_opNorm _ η).trans
      (mul_le_mul_of_nonneg_right ((P.FR.norm_fderiv_sol_le hCR (V.sokR P.α) (zR j) (w.2 j)).trans hKC_R) (norm_nonneg η))
    calc |⟪fderiv ℝ (fun ς' => P.FR.sol ς' (-(P.α • V.χL)) (zR j)) (w.2 j) η, rowL (Sum.inr j) (o.gΦ x)⟫|
        ≤ ‖fderiv ℝ (fun ς' => P.FR.sol ς' (-(P.α • V.χL)) (zR j)) (w.2 j) η‖ * ‖rowL (Sum.inr j) (o.gΦ x)‖ := h1'
      _ ≤ (KC * ‖η‖) * ‖rowL (Sum.inr j) (o.gΦ x)‖ := mul_le_mul_of_nonneg_right h2' (norm_nonneg _)
      _ = KC * ‖rowL (Sum.inr j) (o.gΦ x)‖ * ‖η‖ := by ring
  -- Sum squares over all rows
  have hsum_norm : (∑ i : ι, ‖rowL (Sum.inl i) (o.gΦ x)‖ ^ 2) + (∑ j : κ, ‖rowL (Sum.inr j) (o.gΦ x)‖ ^ 2) =
      ‖o.gΦ x‖ ^ 2 := by
    rw [← Fintype.sum_sum_type (f := fun r : ι ⊕ κ => ‖rowL r (o.gΦ x)‖ ^ 2)]
    have e : ∀ r : ι ⊕ κ, ‖rowL r (o.gΦ x)‖ ^ 2 = ∑ a : K, (o.gΦ x (r, a)) ^ 2 := fun r => by
      rw [EuclideanSpace.norm_sq_eq]; refine Finset.sum_congr rfl fun a _ => by rw [Real.norm_eq_abs, sq_abs]; rfl
    simp_rw [e]
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun a _ => by rw [Real.norm_eq_abs, sq_abs]
  have hrns : rowNormSq (fderiv ℝ (fun w' : (ι → EL) × (κ → ER) => o.Φ ((P.inst V w'.1 w'.2).core.X (θs 0 g))) w) ≤
      KC ^ 2 * ‖o.gΦ x‖ ^ 2 := by
    unfold rowNormSq
    have sL : ∑ i : ι, ‖fderiv ℝ (fun w' => o.Φ ((P.inst V w'.1 w'.2).core.X (θs 0 g))) w ∘L incL κ ER i‖ ^ 2 ≤
        ∑ i : ι, KC ^ 2 * ‖rowL (Sum.inl i) (o.gΦ x)‖ ^ 2 :=
      Finset.sum_le_sum fun i _ => by
        rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hpartL i) 2
    have sR : ∑ j : κ, ‖fderiv ℝ (fun w' => o.Φ ((P.inst V w'.1 w'.2).core.X (θs 0 g))) w ∘L incR ι EL j‖ ^ 2 ≤
        ∑ j : κ, KC ^ 2 * ‖rowL (Sum.inr j) (o.gΦ x)‖ ^ 2 :=
      Finset.sum_le_sum fun j _ => by
        rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hpartR j) 2
    rw [← Finset.mul_sum] at sL sR
    rw [← hsum_norm, mul_add]
    exact add_le_add sL sR
  -- Bound `‖o.gΦ x‖^2 ≤ Cζ^2 / nR * Wt^(4*(q+1))`
  have hB := (P.inst V w.1 w.2).bhyps H.h3 H.h4 H.hQ
  have hW1 := Mask.one_le_Wt hB (θs 0 g)
  have hk : 1 ≤ (P.inst V w.1 w.2).core.κb (θs 0 g) ^ 5 := one_le_pow₀ (hB.hκ _)
  have hZ0 : 0 ≤ 1 + ‖x‖ / Q.s := by have := Q.s_pos; positivity
  have hZ : 1 + ‖x‖ / Q.s ≤ Mask.Wt (P.inst V w.1 w.2).core (θs 0 g) := le_mul_of_one_le_left hZ0 hk
  have hg2 : ‖o.gΦ x‖ ^ 2 ≤ Cζ ^ 2 / nR * Mask.Wt (P.inst V w.1 w.2).core (θs 0 g) ^ (4 * (q + 1)) := by
    have h1sq : ‖o.gΦ x‖ ^ 2 ≤ (Cζ / Q.s) ^ 2 * ((1 + ‖x‖ / Q.s) ^ q) ^ 2 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (h1 x) 2
    rw [div_pow, Q.s_sq, ← pow_mul] at h1sq
    have hpow : (1 + ‖x‖ / Q.s) ^ (q * 2) ≤ Mask.Wt (P.inst V w.1 w.2).core (θs 0 g) ^ (4 * (q + 1)) :=
      (pow_le_pow_left₀ hZ0 hZ _).trans (pow_le_pow_right₀ hW1 (by omega))
    exact h1sq.trans (mul_le_mul_of_nonneg_left hpow (div_nonneg (sq_nonneg Cζ) (nR_pos Q).le))
  calc rowNormSq _ ≤ KC ^ 2 * ‖o.gΦ x‖ ^ 2 := hrns
    _ ≤ KC ^ 2 * (Cζ ^ 2 / nR * Mask.Wt (P.inst V w.1 w.2).core (θs 0 g) ^ (4 * (q + 1))) :=
        mul_le_mul_of_nonneg_left hg2 (sq_nonneg KC)
    _ = KC ^ 2 * Cζ ^ 2 / nR * Mask.Wt (P.inst V w.1 w.2).core (θs 0 g) ^ (4 * (q + 1)) := by ring

/-- **Gaussian Poincaré variance bound at `s = 0`**:
`Var_w(E_g ζ(x_0)) ≤ P.V0Gauss V Q CL CR Cζ q / nR`. -/
theorem PopProb.var0_le_of_gauss [Nonempty ι] [Nonempty κ]
    [IsGaussian P.PL] [IsGaussian P.PR]
    {Q : Consts ι κ} (H : P.QHyps Q)
    {CL CR : ℝ} (hCL : RowFamC1 P.FL CL) (hCR : RowFamC1 P.FR CR)
    (o : Frozen.Obs Sp) {Cζ : ℝ} (hC : 0 ≤ Cζ) (q : ℕ)
    (h1 : ∀ z, ‖o.gΦ z‖ ≤ Cζ / Q.s * (1 + ‖z‖ / Q.s) ^ q)
    (mNL : Integrable (fun ξ => g0sq P.FL ξ ^ (8 * (q + 1))) P.PL)
    (mNR : Integrable (fun ς => g0sq P.FR ς ^ (8 * (q + 1))) P.PR) :
    variance (fun w : (ι → EL) × (κ → ER) =>
        ∫ g, o.Φ ((P.inst V w.1 w.2).core.X (θs 0 g)) ∂(gaussPi (NC ι κ K + 1)))
      (PW ι κ P.PL P.PR) ≤ P.V0Gauss V Q CL CR Cζ q / nR := by
  have := P.pL
  have := P.pR
  set γ := gaussPi (NC ι κ K + 1)
  set μW := PW ι κ P.PL P.PR
  set F : ((ι → EL) × (κ → ER)) × (Fin (NC ι κ K + 1) → ℝ) → ℝ :=
    fun x => o.Φ ((P.inst V x.1.1 x.1.2).core.X (θs 0 x.2))
  set μ0 : (ι → EL) × (κ → ER) → ℝ := fun w => ∫ g, F (w, g) ∂γ
  have hΦc : Continuous o.Φ := continuous_iff_continuousAt.2 fun z => (o.hΦ z).continuousAt
  have hFc : Continuous F := hΦc.comp (P.continuous_Xs V 0)
  have hm4L : Integrable (fun ξ => g0sq P.FL ξ ^ (4 * (q + 1))) P.PL := by
    refine ((integrable_const (1 : ℝ)).add mNL).mono'
      ((continuous_g0sq P.FL).pow _).aestronglyMeasurable (ae_of_all _ fun ξ => ?_)
    have hg0 : 0 ≤ g0sq P.FL ξ := sq_nonneg _
    rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hg0 _)]
    have e : g0sq P.FL ξ ^ (8 * (q + 1)) = (g0sq P.FL ξ ^ (4 * (q + 1))) ^ 2 := by rw [← pow_mul]; ring_nf
    simp only [Pi.add_apply]
    nlinarith [sq_nonneg (g0sq P.FL ξ ^ (4 * (q + 1)) - 1)]
  have hm4R : Integrable (fun ς => g0sq P.FR ς ^ (4 * (q + 1))) P.PR := by
    refine ((integrable_const (1 : ℝ)).add mNR).mono'
      ((continuous_g0sq P.FR).pow _).aestronglyMeasurable (ae_of_all _ fun ς => ?_)
    have hg0 : 0 ≤ g0sq P.FR ς := sq_nonneg _
    rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hg0 _)]
    have e : g0sq P.FR ς ^ (8 * (q + 1)) = (g0sq P.FR ς ^ (4 * (q + 1))) ^ 2 := by rw [← pow_mul]; ring_nf
    simp only [Pi.add_apply]
    nlinarith [sq_nonneg (g0sq P.FR ς ^ (4 * (q + 1)) - 1)]
  have hMwi : Integrable (fun w : (ι → EL) × (κ → ER) => P.Mw V q w) μW := by
    set N := 4 * (q + 1)
    have h1' : Integrable (fun w : (ι → EL) × (κ → ER) => nR⁻¹ * ∑ i, g0sq P.FL (w.1 i) ^ N) μW :=
      (int_comp_eval_fst (Measure.pi fun _ : ι => P.PL) (Measure.pi fun _ : κ => P.PR)
        ((integrable_finsetSum Finset.univ fun i _ =>
          (MeasureTheory.measurePreserving_eval (fun _ : ι => P.PL) i).integrable_comp_of_integrable hm4L).const_mul nR⁻¹)).1
    have h2' : Integrable (fun w : (ι → EL) × (κ → ER) => pR⁻¹ * ∑ j, g0sq P.FR (w.2 j) ^ N) μW :=
      (int_comp_eval_snd (Measure.pi fun _ : ι => P.PL) (Measure.pi fun _ : κ => P.PR)
        ((integrable_finsetSum Finset.univ fun j _ =>
          (MeasureTheory.measurePreserving_eval (fun _ : κ => P.PR) j).integrable_comp_of_integrable hm4R).const_mul pR⁻¹)).1
    refine ((integrable_const (P.aM V q)).add ((h1'.add (h2'.const_mul (Q.α⁻¹ ^ N))).const_mul (bM q * 2 ^ N))).mono'
      (P.continuous_Mw V q).aestronglyMeasurable (ae_of_all _ fun w => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (P.Mw_nonneg V H q w)]
    have hM := P.Mw_le V (Q := Q) q w
    have hc := P.c0w_pow_le V (Q := Q) N w
    have e2N : 2 * N = 8 * (q + 1) := by omega
    rw [e2N] at hc
    have hb0 : 0 ≤ bM q := by unfold bM; positivity
    simp only [Pi.add_apply]
    linarith [mul_le_mul_of_nonneg_left hc hb0]
  have hF02 : Integrable (fun x => F x ^ 2) (P.PJ ι κ) := by
    have hF2c : Continuous fun x => F x ^ 2 := hFc.pow 2
    refine (integrable_prod_iff (f := fun x => F x ^ 2) hF2c.aestronglyMeasurable).2 ⟨ae_of_all _ fun w => ?_, ?_⟩
    · exact ((((P.inst V w.1 w.2).core.pg_comp_X (Real.sqrt 0) (Real.sqrt (1 - 0)) o.p0).pow 2).integrable
        (((hFc.comp (continuous_const.prodMk continuous_id)).pow 2).aestronglyMeasurable))
    · have hmeas : AEStronglyMeasurable (fun w => ∫ g, ‖F (w, g) ^ 2‖ ∂γ) μW :=
        (hF2c.norm).aestronglyMeasurable.integral_prod_right'
      refine ((integrable_const (2 * |o.Φ 0| ^ 2)).add (hMwi.const_mul (2 * Cζ ^ 2))).mono' hmeas (ae_of_all _ fun w => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
      have hsq := P.int_sq_obs_w V H w o hC q h1 ⟨le_rfl, zero_le_one⟩
      have e : ∫ g, ‖F (w, g) ^ 2‖ ∂γ = ∫ g, F (w, g) ^ 2 ∂γ :=
        integral_congr_ae (ae_of_all _ fun g => by dsimp only; rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)])
      show ∫ g, ‖F (w, g) ^ 2‖ ∂γ ≤ 2 * |o.Φ 0| ^ 2 + 2 * Cζ ^ 2 * P.Mw V q w
      rw [e]; linarith
  have hF0_int : Integrable F (P.PJ ι κ) :=
    ((memLp_two_iff_integrable_sq hFc.aestronglyMeasurable).2 hF02).integrable one_le_two
  have hμ0_int : Integrable μ0 μW := hF0_int.integral_prod_left
  -- Step 1: `evariance μ0 μW ≤ ∫⁻ g, (∫⁻ w, ∫⁻ w', ‖F(w', g) - F(w, g)‖ₑ^2 ∂μW ∂μW) ∂γ`
  have hevar1 : evariance μ0 μW ≤
      ∫⁻ g, (∫⁻ w, (∫⁻ w', ‖F (w', g) - F (w, g)‖ₑ ^ 2 ∂μW) ∂μW) ∂γ := by
    refine (evar_le_double μW hμ0_int).trans ?_
    have hstep : ∀ w : (ι → EL) × (κ → ER),
        ∫⁻ w', ‖μ0 w' - μ0 w‖ₑ ^ 2 ∂μW ≤ ∫⁻ w', (∫⁻ g, ‖F (w', g) - F (w, g)‖ₑ ^ 2 ∂γ) ∂μW := fun w =>
      lintegral_mono fun w' => by
        have hiw := P.integrable_obs_w V w o 0
        have hiw' := P.integrable_obs_w V w' o 0
        have e : μ0 w' - μ0 w = ∫ g, (F (w', g) - F (w, g)) ∂γ := (integral_sub hiw' hiw).symm
        rw [e]
        exact sq_int_le γ (hiw'.sub hiw).aestronglyMeasurable
    refine (lintegral_mono hstep).trans (le_of_eq ?_)
    have hm_all : Measurable fun p : (((ι → EL) × (κ → ER)) × ((ι → EL) × (κ → ER))) × (Fin (NC ι κ K + 1) → ℝ) =>
        ‖F (p.1.2, p.2) - F (p.1.1, p.2)‖ₑ ^ 2 := by
      have hc : Continuous fun p : (((ι → EL) × (κ → ER)) × ((ι → EL) × (κ → ER))) × (Fin (NC ι κ K + 1) → ℝ) =>
          F (p.1.2, p.2) - F (p.1.1, p.2) :=
        (hFc.comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd)).sub
          (hFc.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd))
      exact hc.measurable.eNorm.pow_const 2
    have hswap1 : ∫⁻ w, (∫⁻ w', (∫⁻ g, ‖F (w', g) - F (w, g)‖ₑ ^ 2 ∂γ) ∂μW) ∂μW =
        ∫⁻ p : ((ι → EL) × (κ → ER)) × ((ι → EL) × (κ → ER)),
          (∫⁻ g, ‖F (p.2, g) - F (p.1, g)‖ₑ ^ 2 ∂γ) ∂(μW.prod μW) := by
      rw [lintegral_prod _ (hm_all.lintegral_prod_right' (ν := γ)).aemeasurable]
    rw [hswap1, lintegral_lintegral_swap hm_all.aemeasurable]
    refine lintegral_congr fun g => ?_
    have hm_g : Measurable fun p : ((ι → EL) × (κ → ER)) × ((ι → EL) × (κ → ER)) =>
        ‖F (p.2, g) - F (p.1, g)‖ₑ ^ 2 :=
      ((hFc.comp (continuous_snd.prodMk continuous_const)).sub
        (hFc.comp (continuous_fst.prodMk continuous_const))).measurable.eNorm.pow_const 2
    rw [lintegral_prod _ hm_g.aemeasurable]
  -- Step 2: Apply `row_poincare` for each fixed `g`
  set KC : ℝ := max (P.FL.κr (-V.χR) * CL) (P.FR.κr (-(P.α • V.χL)) * CR)
  set Kfac : ℝ := KC ^ 2 * Cζ ^ 2 / nR
  have hKfac0 : 0 ≤ Kfac := div_nonneg (by positivity) (nR_pos Q).le
  set Kpoin : ℝ := Real.pi ^ 2 / 4 * (rowVar P.PL + rowVar P.PR)
  have hKpoin0 : 0 ≤ Kpoin := mul_nonneg (by positivity) (add_nonneg (rowVar_nonneg _) (rowVar_nonneg _))
  have hevar2 : ∫⁻ g, (∫⁻ w, (∫⁻ w', ‖F (w', g) - F (w, g)‖ₑ ^ 2 ∂μW) ∂μW) ∂γ ≤
      ENNReal.ofReal Kpoin * ENNReal.ofReal Kfac *
        ∫⁻ w, (∫⁻ g, ENNReal.ofReal (Mask.Wt (P.inst V w.1 w.2).core (θs 0 g) ^ (4 * (q + 1))) ∂γ) ∂μW := by
    have hpt_g : ∀ g, ∫⁻ w, (∫⁻ w', ‖F (w', g) - F (w, g)‖ₑ ^ 2 ∂μW) ∂μW ≤
        ENNReal.ofReal Kpoin * ∫⁻ w, ENNReal.ofReal (Kfac * Mask.Wt (P.inst V w.1 w.2).core (θs 0 g) ^ (4 * (q + 1))) ∂μW :=
      fun g => by
        obtain ⟨hcd, hbd⟩ := P.rowNormSq_dF0 V H hCL hCR o hC q h1 g
        exact row_poincare P.PL P.PR hcd hbd
    refine (lintegral_mono hpt_g).trans ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have hpull : ∀ g, ∫⁻ w, ENNReal.ofReal (Kfac * Mask.Wt (P.inst V w.1 w.2).core (θs 0 g) ^ (4 * (q + 1))) ∂μW =
        ENNReal.ofReal Kfac * ∫⁻ w, ENNReal.ofReal (Mask.Wt (P.inst V w.1 w.2).core (θs 0 g) ^ (4 * (q + 1))) ∂μW :=
      fun g => by
        simp_rw [ENNReal.ofReal_mul hKfac0]
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    simp_rw [hpull]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, mul_assoc]
    -- Swap `g` and `w` via Tonelli
    have hWt_meas : Measurable fun x : ((ι → EL) × (κ → ER)) × (Fin (NC ι κ K + 1) → ℝ) =>
        ENNReal.ofReal (Mask.Wt (P.inst V x.1.1 x.1.2).core (θs 0 x.2) ^ (4 * (q + 1))) := by
      -- `Wt` is continuous in `(w, g)` because `κb` and `X` are continuous in `(w, g)`
      have hX_c : Continuous fun x : ((ι → EL) × (κ → ER)) × (Fin (NC ι κ K + 1) → ℝ) =>
          (P.inst V x.1.1 x.1.2).core.X (θs 0 x.2) := P.continuous_Xs V 0
      have hκ_c : Continuous fun x : ((ι → EL) × (κ → ER)) × (Fin (NC ι κ K + 1) → ℝ) =>
          (P.inst V x.1.1 x.1.2).core.κb (θs 0 x.2) := by
        -- At `s = 0`, `κb` is constant in `(w, g)`!
        have e : ∀ x : ((ι → EL) × (κ → ER)) × (Fin (NC ι κ K + 1) → ℝ),
            (P.inst V x.1.1 x.1.2).core.κb (θs 0 x.2) =
              (1 + (1 + (P.inst V (fun _ : ι => (0 : EL)) (fun _ : κ => (0 : ER))).cH +
                ‖(P.inst V (fun _ : ι => (0 : EL)) (fun _ : κ => (0 : ER))).data.S0‖)) ^ ((Cols.glay ι κ S).m - 1) := fun x => by
          show CData.κb _ _ _ (θs 0 x.2) = _
          simp only [CData.κb, CData.βb, Frozen.Core.thS, Frozen.Core.th, Real.sqrt_zero, abs_zero, zero_mul,
            add_zero, sub_zero, Real.sqrt_one, one_pow, one_mul]
          rfl
        simp_rw [e]; exact continuous_const
      have hWt_c : Continuous fun x : ((ι → EL) × (κ → ER)) × (Fin (NC ι κ K + 1) → ℝ) =>
          Mask.Wt (P.inst V x.1.1 x.1.2).core (θs 0 x.2) ^ (4 * (q + 1)) := by
        unfold Mask.Wt
        exact ((hκ_c.pow 5).mul (continuous_const.add (hX_c.norm.div_const _))).pow _
      exact ENNReal.continuous_ofReal.comp hWt_c |>.measurable
    rw [← lintegral_lintegral_swap hWt_meas.aemeasurable]
  -- Step 3: Bound `∫⁻ w, ∫⁻ g, ofReal (Wt^(4*(q+1)))` by `ofReal (P.MwAnn V Q q)`
  have hMw_bound : ∫⁻ w, (∫⁻ g, ENNReal.ofReal (Mask.Wt (P.inst V w.1 w.2).core (θs 0 g) ^ (4 * (q + 1))) ∂γ) ∂μW ≤
      ENNReal.ofReal (P.MwAnn V Q q) := by
    have hinner : ∀ w : (ι → EL) × (κ → ER),
        ∫⁻ g, ENNReal.ofReal (Mask.Wt (P.inst V w.1 w.2).core (θs 0 g) ^ (4 * (q + 1))) ∂γ ≤
          ENNReal.ofReal (P.Mw V q w) := fun w => by
      have hi := (Mask.pg_Wt_s (P.inst V w.1 w.2).core 0 (4 * (q + 1))).integrable
        (Mask.continuous_Wt_s (P.inst V w.1 w.2).core 0 (4 * (q + 1))).aestronglyMeasurable
      have h0 : ∀ g, 0 ≤ Mask.Wt (P.inst V w.1 w.2).core (θs 0 g) ^ (4 * (q + 1)) := fun g =>
        pow_nonneg (by have := Mask.one_le_Wt ((P.inst V w.1 w.2).bhyps H.h3 H.h4 H.hQ) (θs 0 g); linarith) _
      rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ h0)]
      exact ENNReal.ofReal_le_ofReal (P.moments_w V H.hα w q ⟨le_rfl, zero_le_one⟩)
    refine (lintegral_mono hinner).trans ?_
    rw [← ofReal_integral_eq_lintegral_ofReal hMwi (ae_of_all _ fun w => P.Mw_nonneg V H q w)]
    exact ENNReal.ofReal_le_ofReal (P.integral_Mw_le V H q hm4L hm4R)
  -- Step 4: Combine and convert `evariance` to `variance`
  have hMwAnn0 : 0 ≤ P.MwAnn V Q q :=
    (integral_nonneg fun w => P.Mw_nonneg V H q w).trans (P.integral_Mw_le V H q hm4L hm4R)
  have hevar_all : evariance μ0 μW ≤ ENNReal.ofReal (P.V0Gauss V Q CL CR Cζ q / nR) := by
    refine (hevar1.trans hevar2).trans ?_
    refine (mul_le_mul_right hMw_bound _).trans (le_of_eq ?_)
    rw [← ENNReal.ofReal_mul hKpoin0, ← ENNReal.ofReal_mul (mul_nonneg hKpoin0 hKfac0)]
    congr 1
    simp only [PopProb.V0Gauss, Kpoin, Kfac, KC]
    ring
  rw [variance]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hevar_all).trans
    (le_of_eq (ENNReal.toReal_ofReal (div_nonneg (by
      unfold PopProb.V0Gauss; have := add_nonneg (rowVar_nonneg P.PL) (rowVar_nonneg P.PR); positivity) (nR_pos Q).le)))

/-- **Unconditional annealed `lem:var` and `cor:obs-smooth` (L², variance, and Chebyshev tail) for general smooth
observables `ζ` in non-convex MSR actions with Gaussian row inputs.** -/
theorem PopProb.obs_var_tail_ann_gauss [Nonempty ι] [Nonempty κ]
    [IsGaussian P.PL] [IsGaussian P.PR]
    {Q : Consts ι κ} (H : P.QHyps Q) (hA : S.A.Nonempty) (hV : P.Φ V = V)
    {CL CR : ℝ} (hCL : RowFamC1 P.FL CL) (hCR : RowFamC1 P.FR CR)
    (o : Frozen.Obs Sp) {Cζ : ℝ} (hC : 0 ≤ Cζ) (q : ℕ)
    (h1 : ∀ z, ‖o.gΦ z‖ ≤ Cζ / Q.s * (1 + ‖z‖ / Q.s) ^ q)
    (h2 : ∀ z, ‖fderiv ℝ o.gΦ z‖ ≤ Cζ / nR * (1 + ‖z‖ / Q.s) ^ q)
    (mNL : Integrable (fun ξ => g0sq P.FL ξ ^ (8 * (q + 1))) P.PL)
    (mNR : Integrable (fun ς => g0sq P.FR ς ^ (8 * (q + 1))) P.PR)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    let c0 := ∫ x, o.Φ ((P.inst V x.1.1 x.1.2).core.X (θs 0 x.2)) ∂(P.PJ ι κ)
    let C := 2 * P.CObsL2 V Q o Cζ q + 2 * P.V0Gauss V Q CL CR Cζ q
    Integrable (fun x => (o.Φ ((P.inst V x.1.1 x.1.2).core.X (θs s x.2)) - c0) ^ 2) (P.PJ ι κ) ∧
    ∫ x, (o.Φ ((P.inst V x.1.1 x.1.2).core.X (θs s x.2)) - c0) ^ 2 ∂(P.PJ ι κ) ≤ C / nR ∧
    variance (fun x => o.Φ ((P.inst V x.1.1 x.1.2).core.X (θs s x.2))) (P.PJ ι κ) ≤ C / nR ∧
    ∀ t : ℝ, 0 < t →
      (P.PJ ι κ) {x | t / Q.s ≤ |o.Φ ((P.inst V x.1.1 x.1.2).core.X (θs s x.2)) - c0|} ≤
        ENNReal.ofReal (C / t ^ 2) :=
  P.obs_L2_var_tail_ann V H hA hV o hC q h1 h2 mNL mNR hs
    (P.var0_le_of_gauss V H hCL hCR o hC q h1 mNL mNR)

end VarWGauss

/-! ### 3. Concrete instantiation for Gradient Descent (`thm:nonconvex`) with Gaussian `(y, w₀)` -/

section GDGauss

open Fld

/-- Every integer power `|x|^m` is integrable under any real Gaussian measure. -/
lemma integrable_abs_pow_of_gaussian {μ : Measure ℝ} [IsGaussian μ] (m : ℕ) :
    Integrable (fun x : ℝ => |x| ^ m) μ := by
  rcases m with _ | m
  · simp
  · have hm : MemLp (id : ℝ → ℝ) ((m + 1 : ℕ) : ℝ≥0∞) μ :=
      IsGaussian.memLp_id μ ((m + 1 : ℕ) : ℝ≥0∞) (ENNReal.natCast_ne_top (m + 1))
    have h := hm.integrable_norm_rpow (by positivity) (ENNReal.natCast_ne_top (m + 1))
    have htr : (((m + 1 : ℕ) : ℝ≥0∞)).toReal = ((m + 1 : ℕ) : ℝ) := ENNReal.toReal_natCast (m + 1)
    rw [htr] at h
    exact h.congr (ae_of_all _ fun x => by simp [Real.rpow_natCast]; norm_cast)

/-- `RowFamC1` for the `L`-rows of `GDPop` when `(y, z) ↦ ℓ'(z; y)` is jointly `C¹` with `|∂_y ℓ'(z; y)| ≤ Cy`. -/
lemma GDPop.rowFamC1_L (D : GDPop) (M : ℕ) {Cy : ℝ} (hCy : 0 ≤ Cy)
    (hcd : ContDiff ℝ 1 fun q : ℝ × ℝ => D.G.lp q.1 q.2)
    (hdy : ∀ y u, |deriv (fun y' => D.G.lp y' u) y| ≤ Cy) :
    RowFamC1 (D.famL M) ((M : ℝ) * |D.G.η| * Cy) where
  hC := by positivity
  hcd := by
    have e : ∀ q : ℝ × EuclideanSpace ℝ (GK M),
        ((D.famL M).R q.1).gr ((gdCols M).YL.Pr q.2) =
          (gdL M).Js ((gdCols M).YL.Pr q.2) +
          ∑ t : Fin M, (D.G.η * D.G.lp q.1 ((gdCols M).YL.Pr q.2 (t.castSucc, Z))) •
            ev ((t.castSucc, Fld.V) : GK M) := fun q => by
      have hz : ∀ t : Fin M, (gdCols M).YL.Pr q.2 (t.castSucc, Fld.V) = 0 := fun t =>
        (D.G.rows_ok (Sum.inl q.1)).d_zero q.2 t
      have hc : (D.G.rows M (Sum.inl q.1)).c = 0 := rfl
      show (D.G.rows M (Sum.inl q.1)).gr ((gdCols M).YL.Pr q.2) = _
      simp only [RowN.gr, el, co_apply, hc, add_zero]
      congr 1
      refine Finset.sum_congr rfl fun t _ => ?_
      have h0 : (D.G.rows M (Sum.inl q.1)).D 0 t ((gdCols M).YL.Pr q.2 (t.castSucc, Z)) =
          D.G.η * D.G.lp q.1 ((gdCols M).YL.Pr q.2 (t.castSucc, Z)) := by
        unfold RowN.D; rw [iteratedDeriv_zero]
        show D.G.η * D.G.lp q.1 _ - 0 * _ = _; ring
      have hz' : ((gdCols M).YL.Pr q.2) ((D.G.rows M (Sum.inl q.1)).d t) = 0 := hz t
      have hp' : (D.G.rows M (Sum.inl q.1)).p t = (t.castSucc, Z) := rfl
      have hd' : (D.G.rows M (Sum.inl q.1)).d t = (t.castSucc, Fld.V) := rfl
      rw [hz', hp', hd', zero_mul, zero_smul, add_zero, h0]
    simp_rw [e]
    have hP : ContDiff ℝ 1 fun q : ℝ × EuclideanSpace ℝ (GK M) => (gdCols M).YL.Pr q.2 :=
      (gdCols M).YL.Pr.contDiff.comp contDiff_snd
    refine ((gdL M).Js.contDiff.comp hP).add (contDiff_finsetSum fun t _ => ?_)
    have hu : ContDiff ℝ 1 fun q : ℝ × EuclideanSpace ℝ (GK M) =>
        D.G.η * D.G.lp q.1 ((gdCols M).YL.Pr q.2 (t.castSucc, Z)) :=
      contDiff_const.mul (hcd.comp (contDiff_fst.prodMk ((co (t.castSucc, Z)).contDiff.comp hP)))
    exact hu.smul contDiff_const
  hbd y v := by
    have e : (fun y' : ℝ => ((D.famL M).R y').gr ((gdCols M).YL.Pr v)) =
        fun y' => (gdL M).Js ((gdCols M).YL.Pr v) +
          ∑ t : Fin M, (D.G.η * D.G.lp y' ((gdCols M).YL.Pr v (t.castSucc, Z))) •
            ev ((t.castSucc, Fld.V) : GK M) := funext fun y' => by
      have hz : ∀ t : Fin M, (gdCols M).YL.Pr v (t.castSucc, Fld.V) = 0 := fun t =>
        (D.G.rows_ok (Sum.inl y')).d_zero v t
      have hc : (D.G.rows M (Sum.inl y')).c = 0 := rfl
      show (D.G.rows M (Sum.inl y')).gr ((gdCols M).YL.Pr v) = _
      simp only [RowN.gr, el, co_apply, hc, add_zero]
      congr 1
      refine Finset.sum_congr rfl fun t _ => ?_
      have h0 : (D.G.rows M (Sum.inl y')).D 0 t ((gdCols M).YL.Pr v (t.castSucc, Z)) =
          D.G.η * D.G.lp y' ((gdCols M).YL.Pr v (t.castSucc, Z)) := by
        unfold RowN.D; rw [iteratedDeriv_zero]
        show D.G.η * D.G.lp y' _ - 0 * _ = _; ring
      have hz' : ((gdCols M).YL.Pr v) ((D.G.rows M (Sum.inl y')).d t) = 0 := hz t
      have hp' : (D.G.rows M (Sum.inl y')).p t = (t.castSucc, Z) := rfl
      have hd' : (D.G.rows M (Sum.inl y')).d t = (t.castSucc, Fld.V) := rfl
      rw [hz', hp', hd', zero_mul, zero_smul, add_zero, h0]
    rw [e]
    have hd_sum : HasDerivAt
        (fun y' : ℝ => (gdL M).Js ((gdCols M).YL.Pr v) +
          ∑ t : Fin M, (D.G.η * D.G.lp y' ((gdCols M).YL.Pr v (t.castSucc, Z))) •
            ev ((t.castSucc, Fld.V) : GK M))
        (∑ t : Fin M, (D.G.η * deriv (fun y' => D.G.lp y' ((gdCols M).YL.Pr v (t.castSucc, Z))) y) •
          ev ((t.castSucc, Fld.V) : GK M)) y := by
      have ht : ∀ t : Fin M, HasDerivAt
          (fun y' : ℝ => (D.G.η * D.G.lp y' ((gdCols M).YL.Pr v (t.castSucc, Z))) •
            ev ((t.castSucc, Fld.V) : GK M))
          ((D.G.η * deriv (fun y' => D.G.lp y' ((gdCols M).YL.Pr v (t.castSucc, Z))) y) •
            ev ((t.castSucc, Fld.V) : GK M)) y := fun t => by
        have hdiff : DifferentiableAt ℝ (fun y' : ℝ => D.G.lp y' ((gdCols M).YL.Pr v (t.castSucc, Z))) y :=
          (hcd.comp (contDiff_id.prodMk contDiff_const)).differentiable one_ne_zero y
        exact (hdiff.hasDerivAt.const_mul D.G.η).smul_const _
      exact (HasDerivAt.fun_sum fun t _ => ht t).const_add ((gdL M).Js ((gdCols M).YL.Pr v))
    rw [hd_sum.hasFDerivAt.fderiv]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun h => ?_
    simp only [ContinuousLinearMap.toSpanSingleton_apply, norm_smul, Real.norm_eq_abs]
    have hnorm : ‖∑ t : Fin M, (D.G.η * deriv (fun y' => D.G.lp y' ((gdCols M).YL.Pr v (t.castSucc, Z))) y) •
        ev ((t.castSucc, Fld.V) : GK M)‖ ≤ (M : ℝ) * |D.G.η| * Cy := by
      refine (norm_sum_le _ _).trans ?_
      have hterm : ∀ t : Fin M, ‖(D.G.η * deriv (fun y' => D.G.lp y' ((gdCols M).YL.Pr v (t.castSucc, Z))) y) •
          ev ((t.castSucc, Fld.V) : GK M)‖ ≤ |D.G.η| * Cy := fun t => by
        rw [norm_smul, norm_ev, mul_one, Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_left (hdy y _) (abs_nonneg _)
      refine (Finset.sum_le_sum fun t _ => hterm t).trans ?_
      simp [mul_assoc]
    calc |h| * ‖∑ t : Fin M, _‖ ≤ |h| * ((M : ℝ) * |D.G.η| * Cy) :=
          mul_le_mul_of_nonneg_left hnorm (abs_nonneg h)
      _ = (M : ℝ) * |D.G.η| * Cy * |h| := by ring

/-- `RowFamC1` for the `R`-rows of `GDPop` (with constant `1`, unconditionally). -/
lemma GDPop.rowFamC1_R (D : GDPop) (M : ℕ) : RowFamC1 (D.famR M) 1 where
  hC := zero_le_one
  hcd := by
    have e : ∀ q : ℝ × EuclideanSpace ℝ (GK M),
        ((D.famR M).R q.1).gr ((gdCols M).YR.Pr q.2) =
          (gdR M).Js ((gdCols M).YR.Pr q.2) + (-q.1) • ev ((Fin.last M, U) : GK M) +
          ∑ t : Fin M, (D.G.η * D.G.rp ((gdCols M).YR.Pr q.2 (t.castSucc, Zh)) -
            (gdCols M).YR.Pr q.2 (t.castSucc, Zh)) • ev ((t.castSucc, U) : GK M) := fun q => by
      have hz : ∀ t : Fin M, (gdCols M).YR.Pr q.2 (t.castSucc, U) = 0 := fun t =>
        (D.G.rows_ok (Sum.inr q.1)).d_zero q.2 t
      have hc : (D.G.rows M (Sum.inr q.1)).c = (-q.1) • ev ((Fin.last M, U) : GK M) := by
        show (-(D.G.w0 q.1)) • ev ((Fin.last M, U) : GK M) = _; rw [D.hw0]; rfl
      show (D.G.rows M (Sum.inr q.1)).gr ((gdCols M).YR.Pr q.2) = _
      simp only [RowN.gr, el, co_apply, hc]
      congr 1
      refine Finset.sum_congr rfl fun t _ => ?_
      have h0 : (D.G.rows M (Sum.inr q.1)).D 0 t ((gdCols M).YR.Pr q.2 (t.castSucc, Zh)) =
          D.G.η * D.G.rp ((gdCols M).YR.Pr q.2 (t.castSucc, Zh)) - (gdCols M).YR.Pr q.2 (t.castSucc, Zh) := by
        unfold RowN.D; rw [iteratedDeriv_zero]
        show D.G.η * D.G.rp _ - 1 * _ = _; ring
      have hz' : ((gdCols M).YR.Pr q.2) ((D.G.rows M (Sum.inr q.1)).d t) = 0 := hz t
      have hp' : (D.G.rows M (Sum.inr q.1)).p t = (t.castSucc, Zh) := rfl
      have hd' : (D.G.rows M (Sum.inr q.1)).d t = (t.castSucc, U) := rfl
      rw [hz', hp', hd', zero_mul, zero_smul, add_zero, h0]
    simp_rw [e]
    have hP : ContDiff ℝ 1 fun q : ℝ × EuclideanSpace ℝ (GK M) => (gdCols M).YR.Pr q.2 :=
      (gdCols M).YR.Pr.contDiff.comp contDiff_snd
    have hrp1 : ContDiff ℝ 1 D.G.rp := D.G.hrp.of_le (by norm_num)
    refine (((gdR M).Js.contDiff.comp hP).add (contDiff_fst.neg.smul contDiff_const)).add
      (contDiff_finsetSum fun t _ => ?_)
    have hZh : ContDiff ℝ 1 fun q : ℝ × EuclideanSpace ℝ (GK M) => (gdCols M).YR.Pr q.2 (t.castSucc, Zh) :=
      ((co (t.castSucc, Zh)).comp (gdCols M).YR.Pr).contDiff.comp contDiff_snd
    have hu : ContDiff ℝ 1 fun q : ℝ × EuclideanSpace ℝ (GK M) =>
        D.G.η * D.G.rp ((gdCols M).YR.Pr q.2 (t.castSucc, Zh)) - (gdCols M).YR.Pr q.2 (t.castSucc, Zh) :=
      (contDiff_const.mul (hrp1.comp hZh)).sub hZh
    exact hu.smul contDiff_const
  hbd w v := by
    have e : (fun w' : ℝ => ((D.famR M).R w').gr ((gdCols M).YR.Pr v)) =
        fun w' => ((gdR M).Js ((gdCols M).YR.Pr v) +
          ∑ t : Fin M, (D.G.η * D.G.rp ((gdCols M).YR.Pr v (t.castSucc, Zh)) -
            (gdCols M).YR.Pr v (t.castSucc, Zh)) • ev ((t.castSucc, U) : GK M)) +
          (-w') • ev ((Fin.last M, U) : GK M) := funext fun w' => by
      have hz : ∀ t : Fin M, (gdCols M).YR.Pr v (t.castSucc, U) = 0 := fun t =>
        (D.G.rows_ok (Sum.inr w')).d_zero v t
      have hc : (D.G.rows M (Sum.inr w')).c = (-w') • ev ((Fin.last M, U) : GK M) := by
        show (-(D.G.w0 w')) • ev ((Fin.last M, U) : GK M) = _; rw [D.hw0]; rfl
      show (D.G.rows M (Sum.inr w')).gr ((gdCols M).YR.Pr v) = _
      simp only [RowN.gr, el, co_apply, hc]
      have hs : ∑ t : Fin M, (((D.G.rows M (Sum.inr w')).D 0 t ((gdCols M).YR.Pr v ((D.G.rows M (Sum.inr w')).p t)) •
          ev ((D.G.rows M (Sum.inr w')).d t) +
          ((gdCols M).YR.Pr v ((D.G.rows M (Sum.inr w')).d t) *
            (D.G.rows M (Sum.inr w')).D 1 t ((gdCols M).YR.Pr v ((D.G.rows M (Sum.inr w')).p t))) •
          ev ((D.G.rows M (Sum.inr w')).p t))) =
          ∑ t : Fin M, (D.G.η * D.G.rp ((gdCols M).YR.Pr v (t.castSucc, Zh)) -
            (gdCols M).YR.Pr v (t.castSucc, Zh)) • ev ((t.castSucc, U) : GK M) := by
        refine Finset.sum_congr rfl fun t _ => ?_
        have h0 : (D.G.rows M (Sum.inr w')).D 0 t ((gdCols M).YR.Pr v (t.castSucc, Zh)) =
            D.G.η * D.G.rp ((gdCols M).YR.Pr v (t.castSucc, Zh)) - (gdCols M).YR.Pr v (t.castSucc, Zh) := by
          unfold RowN.D; rw [iteratedDeriv_zero]
          show D.G.η * D.G.rp _ - 1 * _ = _; ring
        have hz' : ((gdCols M).YR.Pr v) ((D.G.rows M (Sum.inr w')).d t) = 0 := hz t
        have hp' : (D.G.rows M (Sum.inr w')).p t = (t.castSucc, Zh) := rfl
        have hd' : (D.G.rows M (Sum.inr w')).d t = (t.castSucc, U) := rfl
        rw [hz', hp', hd', zero_mul, zero_smul, add_zero, h0]
      have hB : (D.G.rows M (Sum.inr w')).B = (gdR M).Js := rfl
      rw [hB, hs]; abel
    rw [e]
    have hd : HasDerivAt
        (fun w' : ℝ => ((gdR M).Js ((gdCols M).YR.Pr v) +
          ∑ t : Fin M, (D.G.η * D.G.rp ((gdCols M).YR.Pr v (t.castSucc, Zh)) -
            (gdCols M).YR.Pr v (t.castSucc, Zh)) • ev ((t.castSucc, U) : GK M)) +
          (-w') • ev ((Fin.last M, U) : GK M))
        ((-1 : ℝ) • ev ((Fin.last M, U) : GK M)) w :=
      ((hasDerivAt_id w).neg.smul_const (ev ((Fin.last M, U) : GK M))).const_add _
    rw [hd.hasFDerivAt.fderiv]
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun h => ?_
    simp only [ContinuousLinearMap.toSpanSingleton_apply, norm_smul,
      norm_ev, Real.norm_eq_abs, abs_neg, abs_one, one_mul, mul_one, le_refl]

/-- **Unconditional annealed `lem:var` and `cor:obs-smooth` for non-convex gradient descent (`thm:nonconvex`)**
with Gaussian labels `PL` and Gaussian initial weights `PR`, when `(y, z) ↦ ℓ'(z; y)` is jointly `C¹` with
bounded `y`-derivative `|∂_y ℓ'(z; y)| ≤ Cy` (e.g. residual losses `ℓ(z - y)` with `Cy = C`).
All moment hypotheses on `ℓ'(0; y)` and `w₀` are derived automatically from Gaussianity. -/
theorem GDPop.obs_var_tail_ann_gd_gauss (D : GDPop) {M : ℕ} (hM : 0 < M)
    [IsGaussian D.PL] [IsGaussian D.PR]
    {Cy : ℝ} (hCy : 0 ≤ Cy)
    (hlp_cd : ContDiff ℝ 1 fun q : ℝ × ℝ => D.G.lp q.1 q.2)
    (hlp_dy : ∀ y u, |deriv (fun y' => D.G.lp y' u) y| ≤ Cy)
    {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] [Nonempty ι] [Nonempty κ]
    {Q : Consts ι κ} (H : (D.pop M).QHyps Q)
    (o : Frozen.Obs (EuclideanSpace ℝ ((ι ⊕ κ) × GK M))) {Cζ : ℝ} (hC : 0 ≤ Cζ) (q : ℕ)
    (h1 : ∀ z, ‖o.gΦ z‖ ≤ Cζ / Q.s * (1 + ‖z‖ / Q.s) ^ q)
    (h2 : ∀ z, ‖fderiv ℝ o.gΦ z‖ ≤ Cζ / (Fintype.card ι : ℝ) * (1 + ‖z‖ / Q.s) ^ q)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    let P := D.pop M
    let V := D.fp M
    let CL := (M : ℝ) * |D.G.η| * Cy
    let c0 := ∫ x, o.Φ ((P.inst V x.1.1 x.1.2).core.X (Frozen.Core.thS 0 x.2)) ∂(P.PJ ι κ)
    let C := 2 * P.CObsL2 V Q o Cζ q + 2 * P.V0Gauss V Q CL 1 Cζ q
    Integrable (fun x => (o.Φ ((P.inst V x.1.1 x.1.2).core.X (Frozen.Core.thS s x.2)) - c0) ^ 2) (P.PJ ι κ) ∧
    ∫ x, (o.Φ ((P.inst V x.1.1 x.1.2).core.X (Frozen.Core.thS s x.2)) - c0) ^ 2 ∂(P.PJ ι κ) ≤
      C / (Fintype.card ι : ℝ) ∧
    variance (fun x => o.Φ ((P.inst V x.1.1 x.1.2).core.X (Frozen.Core.thS s x.2))) (P.PJ ι κ) ≤
      C / (Fintype.card ι : ℝ) ∧
    ∀ t : ℝ, 0 < t →
      (P.PJ ι κ) {x | t / Q.s ≤ |o.Φ ((P.inst V x.1.1 x.1.2).core.X (Frozen.Core.thS s x.2)) - c0|} ≤
        ENNReal.ofReal (C / t ^ 2) := by
  have hmL : Integrable (fun y => |D.G.lp y 0| ^ (16 * (q + 1))) D.PL := by
    have hlip : ∀ y : ℝ, |D.G.lp y 0| ≤ |D.G.lp 0 0| + Cy * |y| := fun y => by
      have hdiff : ∀ x : ℝ, HasDerivAt (fun y' => D.G.lp y' 0) (deriv (fun y' => D.G.lp y' 0) x) x := fun x =>
        ((hlp_cd.comp (contDiff_id.prodMk contDiff_const)).differentiable one_ne_zero x).hasDerivAt
      have hsub : |D.G.lp y 0 - D.G.lp 0 0| ≤ Cy * |y| := by
        rcases lt_trichotomy 0 y with hy | rfl | hy
        · obtain ⟨c, _, hsl⟩ := exists_hasDerivAt_eq_slope (fun y' => D.G.lp y' 0)
            (fun x => deriv (fun y' => D.G.lp y' 0) x) hy
            (fun x _ => (hdiff x).continuousAt.continuousWithinAt) (fun x _ => hdiff x)
          have h1 : D.G.lp y 0 - D.G.lp 0 0 = deriv (fun y' => D.G.lp y' 0) c * y := by
            rw [sub_zero] at hsl; rw [hsl, div_mul_cancel₀ _ hy.ne']
          rw [h1, abs_mul]
          exact mul_le_mul_of_nonneg_right (hlp_dy c 0) (abs_nonneg y)
        · simp
        · obtain ⟨c, _, hsl⟩ := exists_hasDerivAt_eq_slope (fun y' => D.G.lp y' 0)
            (fun x => deriv (fun y' => D.G.lp y' 0) x) hy
            (fun x _ => (hdiff x).continuousAt.continuousWithinAt) (fun x _ => hdiff x)
          have h1 : D.G.lp 0 0 - D.G.lp y 0 = deriv (fun y' => D.G.lp y' 0) c * (-y) := by
            rw [zero_sub] at hsl; rw [hsl, div_mul_cancel₀ _ (neg_pos.2 hy).ne']
          rw [abs_sub_comm, h1, abs_mul, abs_neg]
          exact mul_le_mul_of_nonneg_right (hlp_dy c 0) (abs_nonneg y)
      have := abs_add_le (D.G.lp 0 0) (D.G.lp y 0 - D.G.lp 0 0)
      simp only [add_sub_cancel] at this; linarith
    have hc : Continuous fun y : ℝ => |D.G.lp y 0| ^ (16 * (q + 1)) :=
      ((D.hl0.comp (continuous_id.prodMk continuous_const)).abs).pow _
    have hdom : Integrable (fun y : ℝ =>
        2 ^ (16 * (q + 1)) * |D.G.lp 0 0| ^ (16 * (q + 1)) +
          2 ^ (16 * (q + 1)) * Cy ^ (16 * (q + 1)) * |y| ^ (16 * (q + 1))) D.PL :=
      (integrable_const _).add ((integrable_abs_pow_of_gaussian (μ := D.PL) (16 * (q + 1))).const_mul _)
    refine hdom.mono' hc.aestronglyMeasurable (ae_of_all _ fun y => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (abs_nonneg _) _)]
    have h1' := pow_le_pow_left₀ (abs_nonneg _) (hlip y) (16 * (q + 1))
    have h2' := add_pow_le' (q := 16 * (q + 1)) (abs_nonneg (D.G.lp 0 0)) hCy (abs_nonneg y)
    refine (h1'.trans h2').trans (le_of_eq ?_)
    ring
  have hmR : Integrable (fun w : ℝ => |w| ^ (16 * (q + 1))) D.PR :=
    integrable_abs_pow_of_gaussian (μ := D.PR) (16 * (q + 1))
  have := D.pL
  have := D.pR
  have hmNL := int_g0sqN (N := 8 * (q + 1)) (D.famL M) D.PL
    (by simpa [show 2 * (8 * (q + 1)) = 16 * (q + 1) by omega] using hmL) (by positivity) le_rfl (D.norm_grL M)
  have hmNR := int_g0sqN (N := 8 * (q + 1)) (D.famR M) D.PR (h := fun w => w)
    (by simpa [show 2 * (8 * (q + 1)) = 16 * (q + 1) by omega] using hmR) zero_le_one (by positivity) (D.norm_grR M)
  have : IsGaussian (D.pop M).PL := ‹IsGaussian D.PL›
  have : IsGaussian (D.pop M).PR := ‹IsGaussian D.PR›
  exact (D.pop M).obs_var_tail_ann_gauss (D.fp M) H ⟨_, mem_U ⟨0, hM⟩⟩ (D.pop M).fp_spec
    (D.rowFamC1_L M hCy hlp_cd hlp_dy) (D.rowFamC1_R M) o hC q h1 h2 hmNL hmNR hs

end GDGauss

end FrozenCGMT.MSR
