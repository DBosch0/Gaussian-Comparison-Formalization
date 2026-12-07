/-
**`thm:nonconvex`, order-parameter correlation rates including the final iterate `w_M`**,
stated directly on the gradient-descent probability space `(y, w₀, G)` (`GDPop.Pg`).

Running the MSR construction for `M + 1` steps makes `w_M` a coupled variable (`t = Fin.last M` in
`Fin (M + 1)`), yielding:
* `GDPop.QR_eq_dmft_corr`: `(D.fp (M + 1)).QR (t.castSucc, Zh) (t'.castSucc, Zh) = ∫ x, x t.castSucc * x t'.castSucc ∂(D.dmft (M + 1))`;
* **`GDPop.nonconvex_corr_full`**: quenched `O(n^{-1/2})` mean rate for `p⁻¹ ∑_j w_{t,j} w_{t',j}` for all `t, t' : Fin (M + 1)` (including `w_M`);
* **`GDPop.corr_L2_L1_gd`**: annealed `L²` (`O(n^{-1})`), `L¹` (`O(n^{-1/2})`), and Chebyshev tail rates directly on `D.Pg ι κ` for all `t, t' : Fin (M + 1)` (including `w_M`), under `E|ℓ'(0; y)|¹⁶ < ∞` and `E|w₀|¹⁶ < ∞`.
-/
import FrozenCGMT.MSR.OrderL2GD
import FrozenCGMT.MSR.GDLimit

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
open Fld PopProb

namespace GDPop

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

/-- The `R`-side fixed-point entry `Q_R[(t, Zh), (t', Zh)]` equals the DMFT correlation
`∫ x, x t * x t' ∂(D.dmft M)`. -/
theorem QR_eq_dmft_corr (D : GDPop) (M : ℕ) (t t' : Fin M) :
    (D.fp M).QR (t.castSucc, Zh) (t'.castSucc, Zh) =
      ∫ x, x t.castSucc * x t'.castSucc ∂(D.dmft M) := by
  have := D.pR
  have hfp := (D.pop M).fp_spec
  have hQR : (D.fp M).QR (t.castSucc, Zh) (t'.castSucc, Zh) =
      ∫ y, y (t.castSucc, Zh) * y (t'.castSucc, Zh) ∂(D.pop M).limR := by
    have h1 := congrArg (fun V : KP (gdCols M) => V.QR (t.castSucc, Zh) (t'.castSucc, Zh)) hfp.symm
    have hcont : Continuous (fun y : EuclideanSpace ℝ (GK M) => y (t.castSucc, Zh) * y (t'.castSucc, Zh)) :=
      ((EuclideanSpace.proj (t.castSucc, Zh)).continuous).mul
        ((EuclideanSpace.proj (t'.castSucc, Zh)).continuous)
    have hsq : Integrable (fun y : EuclideanSpace ℝ (GK M) => 1 + ‖y‖ ^ 2) (D.pop M).limR :=
      integrable_sq_lawF (D.famR M) (D.α • (D.fp M).QL) D.PR ((D.fp M).sokR D.α) (D.memR M)
    have hint_y : Integrable (fun y : EuclideanSpace ℝ (GK M) => y (t.castSucc, Zh) * y (t'.castSucc, Zh))
        (D.pop M).limR := by
      refine hsq.mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun y => ?_)
      rw [Real.norm_eq_abs, abs_mul]
      have hle1 : |y (t.castSucc, Zh)| ≤ ‖y‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le y (t.castSucc, Zh)
      have hle2 : |y (t'.castSucc, Zh)| ≤ ‖y‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le y (t'.castSucc, Zh)
      nlinarith [abs_nonneg (y (t.castSucc, Zh)), abs_nonneg (y (t'.castSucc, Zh)), norm_nonneg y]
    set S := -(D.α • (D.fp M).χL)
    set G := multivariateGaussian (0 : EuclideanSpace ℝ (GK M)) (D.α • (D.fp M).QL)
    have hmeas : Measurable (fun p : ℝ × EuclideanSpace ℝ (GK M) => (D.famR M).sol p.1 S p.2) :=
      ((D.famR M).continuous_sol S).measurable
    have hint_prod : Integrable (fun p : ℝ × EuclideanSpace ℝ (GK M) =>
        (D.famR M).sol p.1 S p.2 (t.castSucc, Zh) * (D.famR M).sol p.1 S p.2 (t'.castSucc, Zh))
        (D.PR.prod G) :=
      (integrable_map_measure hcont.aestronglyMeasurable hmeas.aemeasurable).1 hint_y
    have heval : ∫ y, y (t.castSucc, Zh) * y (t'.castSucc, Zh) ∂(D.pop M).limR =
        ∫ ξ, (D.famR M).yQ (D.α • (D.fp M).QL) S (t.castSucc, Zh) (t'.castSucc, Zh) ξ ∂D.PR := by
      unfold PopProb.limR lawF
      erw [integral_map hmeas.aemeasurable hcont.aestronglyMeasurable, integral_prod _ hint_prod]
      rfl
    have hmem : (t.castSucc, Zh) ∈ (gdCols M).A ∧ (t'.castSucc, Zh) ∈ (gdCols M).A :=
      ⟨mem_Zh t, mem_Zh t'⟩
    have hnewQ : ((D.pop M).Φ (D.pop M).fp).QR (t.castSucc, Zh) (t'.castSucc, Zh) =
        ∫ ξ, (D.famR M).yQ (D.α • (D.fp M).QL) S (t.castSucc, Zh) (t'.castSucc, Zh) ξ ∂D.PR := by
      simp only [PopProb.Φ, newQ, Matrix.of_apply]
      rw [ite_eq_left_iff.2 fun h => absurd hmem h]
      rfl
    exact h1.trans (hnewQ.trans heval.symm)
  rw [hQR]
  unfold dmft
  have hcont2 : Continuous (fun x : EuclideanSpace ℝ (Fin (M + 1)) => x t.castSucc * x t'.castSucc) :=
    ((EuclideanSpace.proj t.castSucc).continuous).mul ((EuclideanSpace.proj t'.castSucc).continuous)
  rw [integral_map (πw M).continuous.measurable.aemeasurable hcont2.aestronglyMeasurable]
  rfl

/-- **`thm:nonconvex`: quenched `O(n^{-1/2})` rate for all gradient-descent correlations `w_t · w_{t'}`
including the final iterate `w_M`** (`0 ≤ t, t' ≤ M`), obtained by running `M + 1` steps. -/
theorem nonconvex_corr_full (D : GDPop) (M : ℕ) {Q : Consts ι κ} (hα : Q.α = D.α)
    (h3 : ((M + 1 : ℕ) : ℝ) * (|D.G.η| * D.G.C * 3) ≤ Q.c₃)
    (h4 : ((M + 1 : ℕ) : ℝ) * (|D.G.η| * D.G.C * 4) ≤ Q.c₄)
    (hQ : RowData.QOk Q) {ξ : ι → ℝ} {ς : κ → ℝ} {d : ℝ} (hd : 0 ≤ d)
    (hL : D.GoodL (M + 1) Q d ξ) (hR : D.GoodR (M + 1) Q d ς) (t t' : Fin (M + 1)) :
    |(∫ g : Fin (NC ι κ (GK (M + 1)) + 1) → ℝ, (Fintype.card κ : ℝ)⁻¹ * ∑ j,
      (D.at_ ξ ς).traj (MProb.Xm g) t.val j * (D.at_ ξ ς).traj (MProb.Xm g) t'.val j
      ∂(gaussPi (NC ι κ (GK (M + 1)) + 1))) -
      ∫ x, x t.castSucc * x t'.castSucc ∂(D.dmft (M + 1))| ≤
      Q.s⁻¹ * ((1 + d) * Real.exp ((D.pop (M + 1)).Ko (D.fp (M + 1)) Q d) - 1) := by
  rw [← D.QR_eq_dmft_corr (M + 1) t t']
  exact D.nonconvex_corr (M + 1) (Nat.succ_pos M) hα h3 h4 hQ hd hL hR t t'

/-- **`thm:nonconvex`: annealed `L²`, `L¹`, and Chebyshev tail rates for all gradient-descent
correlations `p⁻¹ ∑_j w_{t,j} w_{t',j}` including the final iterate `w_M`** (`0 ≤ t, t' ≤ M`),
directly on the gradient-descent probability space `D.Pg ι κ` (`(y, w₀, G)`). -/
theorem corr_L2_L1_gd [Nonempty ι] [Nonempty κ] (D : GDPop) (M : ℕ)
    {Q : Consts ι κ} (H : (D.pop (M + 1)).QHyps Q)
    (mL : Integrable (fun y => |D.G.lp y 0| ^ 16) D.PL) (mR : Integrable (fun w => |w| ^ 16) D.PR)
    (t t' : Fin (M + 1)) :
    let idx : Fin 4 × GK (M + 1) × GK (M + 1) := ((1 : Fin 4), (t.castSucc, Zh), (t'.castSucc, Zh))
    let C : ℝ := (D.pop (M + 1)).CL2 (D.fp (M + 1)) Q idx
    let target : ℝ := ∫ x, x t.castSucc * x t'.castSucc ∂(D.dmft (M + 1))
    (∫ ω, ((Fintype.card κ : ℝ)⁻¹ * ∑ j, D.wt ω t.val j * D.wt ω t'.val j - target) ^ 2
        ∂(D.Pg ι κ) ≤ C / (Fintype.card ι : ℝ)) ∧
    (∫ ω, |(Fintype.card κ : ℝ)⁻¹ * ∑ j, D.wt ω t.val j * D.wt ω t'.val j - target|
        ∂(D.Pg ι κ) ≤ Real.sqrt C * Q.s⁻¹) ∧
    (∀ {ε : ℝ}, 0 < ε →
      (D.Pg ι κ).real {ω | ε ≤ |(Fintype.card κ : ℝ)⁻¹ * ∑ j, D.wt ω t.val j * D.wt ω t'.val j - target|} ≤
        C / ((Fintype.card ι : ℝ) * ε ^ 2)) := by
  intro idx C target
  have hord := D.order_L2_ann_gd (M + 1) (Nat.succ_pos M) H mL mR idx (s := 1) (by simp)
  have hmp := D.mp_Tg (ι := ι) (κ := κ) (M + 1)
  have htgt : tgtV (D.fp (M + 1)) idx = target := D.QR_eq_dmft_corr (M + 1) t t'
  have hent : ∀ q : ((ι → ℝ) × (κ → ℝ)) × (Fin (NC ι κ (GK (M + 1)) + 1) → ℝ),
      Mask.entC (D.path (M + 1) q.1.1 q.1.2).core (gdCols (M + 1)).A idx (Frozen.Core.thS 1 q.2) =
        (Fintype.card κ : ℝ)⁻¹ * ∑ j, D.wt (Tg (M + 1) q) t.val j * D.wt (Tg (M + 1) q) t'.val j := fun q => by
    show (Fintype.card κ : ℝ)⁻¹ * ∑ j,
      Mask.xcp (D.path (M + 1) q.1.1 q.1.2).core (gdCols (M + 1)).A (Frozen.Core.thS 1 q.2)
        (Sum.inr j, (t.castSucc, Zh)) *
      Mask.xcp (D.path (M + 1) q.1.1 q.1.2).core (gdCols (M + 1)).A (Frozen.Core.thS 1 q.2)
        (Sum.inr j, (t'.castSucc, Zh)) = _
    congr 1
    refine sum_congr rfl fun j _ => ?_
    rw [PopProb.xcp_entry, PopProb.xcp_entry, ite_eq_left_iff.2 fun h => absurd (mem_Zh t) h,
      ite_eq_left_iff.2 fun h => absurd (mem_Zh t') h, w_path, w_path]
    rfl
  set f : Ωg ι κ → ℝ := fun ω => (Fintype.card κ : ℝ)⁻¹ * ∑ j, D.wt ω t.val j * D.wt ω t'.val j - target
  have hfc : Continuous f :=
    (continuous_const.mul (continuous_finsetSum _ fun j _ =>
      (D.continuous_wt t.val j).mul (D.continuous_wt t'.val j))).sub continuous_const
  have hfc2 : Continuous (fun ω => (f ω) ^ 2) := hfc.pow 2
  have hL2 : ∫ ω, (f ω) ^ 2 ∂(D.Pg ι κ) ≤ C / (Fintype.card ι : ℝ) := by
    rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable hfc2.aestronglyMeasurable]
    refine le_of_eq_of_le ?_ hord.1
    refine integral_congr_ae (Filter.Eventually.of_forall fun q => ?_)
    simp only [Function.comp_def, f, hent q, htgt]
  have hL1 : ∫ ω, |f ω| ∂(D.Pg ι κ) ≤ Real.sqrt C * Q.s⁻¹ := by
    rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable hfc.abs.aestronglyMeasurable]
    refine le_of_eq_of_le ?_ hord.2
    refine integral_congr_ae (Filter.Eventually.of_forall fun q => ?_)
    simp only [Function.comp_def, f, hent q, htgt]
  refine ⟨hL2, hL1, fun {ε} hε => ?_⟩
  have hint_sq : Integrable (fun ω => (f ω) ^ 2) (D.Pg ι κ) := by
    have := D.pL; have := D.pR
    have m8L := int_g0sqN (N := 8) (D.famL (M + 1)) D.PL mL (by positivity) le_rfl (D.norm_grL (M + 1))
    have m8R := int_g0sqN (N := 8) (D.famR (M + 1)) D.PR (h := fun w => w) mR zero_le_one (by positivity)
      (D.norm_grR (M + 1))
    have hi := ((D.pop (M + 1)).order_L2_ann (D.fp (M + 1)) H ⟨_, mem_U ⟨0, Nat.succ_pos M⟩⟩
      (D.pop (M + 1)).fp_spec m8L m8R idx (s := 1) (by simp)).1
    rw [← hmp.map_eq, integrable_map_measure hfc2.aestronglyMeasurable hmp.measurable.aemeasurable]
    exact hi.congr (Filter.Eventually.of_forall fun q => by
      simp only [Function.comp_def, f, htgt]
      rw [← hent q]
      rfl)
  have hmarkov := mul_meas_ge_le_integral_of_nonneg (μ := D.Pg ι κ) (f := fun ω => (f ω) ^ 2)
    (Filter.Eventually.of_forall fun ω => sq_nonneg _) hint_sq (ε ^ 2)
  have hsub : {ω | ε ≤ |f ω|} ⊆ {ω | ε ^ 2 ≤ (f ω) ^ 2} := fun ω hω => by
    have h1 := pow_le_pow_left₀ hε.le hω 2
    rwa [sq_abs] at h1
  have hmeas_le : (D.Pg ι κ).real {ω | ε ≤ |f ω|} ≤ (D.Pg ι κ).real {ω | ε ^ 2 ≤ (f ω) ^ 2} :=
    measureReal_mono hsub
  have hε2 : 0 < ε ^ 2 := sq_pos_of_pos hε
  have h1 : (D.Pg ι κ).real {ω | ε ^ 2 ≤ (f ω) ^ 2} ≤ (∫ ω, (f ω) ^ 2 ∂(D.Pg ι κ)) / ε ^ 2 := by
    rw [le_div_iff₀' hε2]
    exact hmarkov
  calc (D.Pg ι κ).real {ω | ε ≤ |f ω|}
      ≤ (∫ ω, (f ω) ^ 2 ∂(D.Pg ι κ)) / ε ^ 2 := hmeas_le.trans h1
    _ ≤ (C / (Fintype.card ι : ℝ)) / ε ^ 2 := div_le_div_of_nonneg_right hL2 hε2.le
    _ = C / ((Fintype.card ι : ℝ) * ε ^ 2) := by rw [div_div]

end GDPop

end FrozenCGMT.MSR
