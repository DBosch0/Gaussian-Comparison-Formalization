/-
**`cor:obs-smooth`, variance part, for observables that depend on the row inputs** (`thm:nonconvex`, annealed).

The paper's `cor:obs-smooth` allows `ζ(x; ξ)` to depend on the row inputs; "if moreover `ζ` satisfies the same gradient
bound in `ξ`, then `Var ζ(x_s) ≤ C/n`". Here the observable is a family `o : W → Frozen.Obs Sp` indexed by the row inputs
`w = (ξ, ς)`, with the `x`-bounds of `cor:obs-smooth` uniform in `w` (the paper also allows a factor `‖ξ‖/√n` there; we do
not).

1. **Transfer in `s`** (`PopProb.obs_L2_transfer_ann_fam`): `E_{w,g}[(ζ_w(x_s) − E_g ζ_w(x_0))²] ≤ C/n` for every `s`, with
   no condition on `ζ_w(0)`: the left side does not change when `ζ_w` is shifted by a constant depending on `w`
   (`obsSh`), and for the shifted family the constant of `obs_L2_transfer_ann` is that of the zero observable.
2. **`L²`, variance and tail** (`PopProb.obs_L2_var_tail_ann_fam`), given `Var_w(E_g ζ_w(x_0)) ≤ V₀/n` and
   `E_w ζ_w(0)² < ∞`.
3. **Gaussian row inputs** (`PopProb.var0_le_fam_gauss`, `PopProb.obs_var_tail_ann_fam_gauss`): if `(w, y) ↦ ζ_w(y)` is
   jointly `C¹` and `rowNormSq(∂_w ζ_w(y)) ≤ C_ξ²/n · (1 + ‖y‖/√n)^{2q}` (the gradient bound in `ξ`), then
   `Var_w(E_g ζ_w(x_0)) ≤ V₀/n` by the Gaussian Poincaré inequality in the row inputs, so `Var ζ(x_s) ≤ C/n` and
   `ζ(x_s) = E ζ(x_0) + O_P(n^{-1/2})` for every `s`.
-/
import FrozenCGMT.MSR.GaussMom
import FrozenCGMT.MSR.ObsVarGauss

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
set_option maxHeartbeats 1600000

namespace FrozenCGMT.MSR

/-! ### 0. Shifting an observable by a constant -/

section Shift

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- `ζ − ζ(0)`: same gradient, value `0` at the origin. -/
noncomputable def obsSh (o : Frozen.Obs E) : Frozen.Obs E where
  Φ z := o.Φ z - o.Φ 0
  gΦ := o.gΦ
  hΦ z := (o.hΦ z).sub_const _
  hgΦ := o.hgΦ
  p0 := by
    have := o.p0.add (polyGrowth_const (E := E) (-o.Φ 0))
    simpa [sub_eq_add_neg] using this
  p1 := o.p1
  p2 := o.p2

@[simp] lemma obsSh_Φ (o : Frozen.Obs E) (z : E) : (obsSh o).Φ z = o.Φ z - o.Φ 0 := rfl
@[simp] lemma obsSh_gΦ (o : Frozen.Obs E) : (obsSh o).gΦ = o.gΦ := rfl

end Shift

/-! ### 1. Transfer in `s` for families of observables -/

section Transfer

variable {ι κ K τ : Type*} [Fintype ι] [Fintype κ] [Fintype K] [Fintype τ]
  [DecidableEq ι] [DecidableEq κ] [DecidableEq K]
variable {ΞL ΞR : Type*} [TopologicalSpace ΞL] [MeasurableSpace ΞL] [OpensMeasurableSpace ΞL]
  [SecondCountableTopology ΞL] [TopologicalSpace ΞR] [MeasurableSpace ΞR] [OpensMeasurableSpace ΞR]
  [SecondCountableTopology ΞR]

local notation "nR" => (Fintype.card ι : ℝ)
local notation "pR" => (Fintype.card κ : ℝ)
local notation "θs" => Frozen.Core.thS
local notation "Sp" => EuclideanSpace ℝ ((ι ⊕ κ) × K)
local notation "W" => (ι → ΞL) × (κ → ΞR)

namespace PopProb

variable {S : Cols K} (P : PopProb S τ ΞL ΞR) (V : KP S)

/-- The quenched `L²` transfer does not see a constant shift of the observable. -/
lemma L2_obsSh (w : W) (o : Frozen.Obs Sp) (s : ℝ) :
    ∫ g, ((obsSh o).Φ ((P.inst V w.1 w.2).core.X (θs s g)) -
        ∫ g', (obsSh o).Φ ((P.inst V w.1 w.2).core.X (θs 0 g')) ∂(gaussPi (NC ι κ K + 1))) ^ 2
          ∂(gaussPi (NC ι κ K + 1)) =
      ∫ g, (o.Φ ((P.inst V w.1 w.2).core.X (θs s g)) -
        ∫ g', o.Φ ((P.inst V w.1 w.2).core.X (θs 0 g')) ∂(gaussPi (NC ι κ K + 1))) ^ 2
          ∂(gaussPi (NC ι κ K + 1)) := by
  have hi := P.integrable_obs_w V w o 0
  have e : ∫ g', (obsSh o).Φ ((P.inst V w.1 w.2).core.X (θs 0 g')) ∂(gaussPi (NC ι κ K + 1)) =
      (∫ g', o.Φ ((P.inst V w.1 w.2).core.X (θs 0 g')) ∂(gaussPi (NC ι κ K + 1))) - o.Φ 0 := by
    simp only [obsSh_Φ]
    rw [integral_sub hi (integrable_const _), integral_const]
    simp
  rw [e]
  refine integral_congr_ae (ae_of_all _ fun g => ?_)
  simp only [obsSh_Φ]
  ring

lemma BO2_obsSh (o : Frozen.Obs Sp) (Cζ : ℝ) (q : ℕ) (w : W) :
    P.BO2 V (obsSh o) Cζ q w = P.BO2 V zeroObs Cζ q w := by
  simp [BO2, zeroObs]

/-- **Annealed `L²` transfer in `s` for observables depending on the row inputs**:
`E_{w,g}[(ζ_w(x_s) − E_g ζ_w(x_0))²] ≤ CObsL2(0)/n`, with the constant of the zero observable, for every `s ∈ [0, 1]`.
The bounds on `∇ζ_w`, `∇²ζ_w` are uniform in `w`; nothing is assumed on `ζ_w(0)`. -/
theorem obs_L2_transfer_ann_fam [Nonempty ι] [Nonempty κ] {Q : Consts ι κ} (H : P.QHyps Q)
    (hA : S.A.Nonempty) (hV : P.Φ V = V) (o : W → Frozen.Obs Sp)
    (hoc : Continuous fun p : W × Sp => (o p.1).Φ p.2) {Cζ : ℝ} (hC : 0 ≤ Cζ) (q : ℕ)
    (h1 : ∀ w z, ‖(o w).gΦ z‖ ≤ Cζ / Q.s * (1 + ‖z‖ / Q.s) ^ q)
    (h2 : ∀ w z, ‖fderiv ℝ (o w).gΦ z‖ ≤ Cζ / nR * (1 + ‖z‖ / Q.s) ^ q)
    (mNL : Integrable (fun ξ => g0sq P.FL ξ ^ (8 * (q + 1))) P.PL)
    (mNR : Integrable (fun ς => g0sq P.FR ς ^ (8 * (q + 1))) P.PR)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    let γ := gaussPi (NC ι κ K + 1)
    let μ0 : W → ℝ := fun w => ∫ g, (o w).Φ ((P.inst V w.1 w.2).core.X (θs 0 g)) ∂γ
    Integrable (fun x => ((o x.1).Φ ((P.inst V x.1.1 x.1.2).core.X (θs s x.2)) - μ0 x.1) ^ 2) (P.PJ ι κ) ∧
    ∫ x, ((o x.1).Φ ((P.inst V x.1.1 x.1.2).core.X (θs s x.2)) - μ0 x.1) ^ 2 ∂(P.PJ ι κ) ≤
      P.CObsL2 V Q zeroObs Cζ q / nR := by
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
  set F : ℝ → W × (Fin (NC ι κ K + 1) → ℝ) → ℝ :=
    fun t x => (o x.1).Φ ((P.inst V x.1.1 x.1.2).core.X (θs t x.2))
  have hFc : ∀ t, Continuous (F t) := fun t => hoc.comp (continuous_fst.prodMk (P.continuous_Xs V t))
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
  obtain ⟨hBi, hB2, hBB⟩ := P.obs_BO2_integrable V H zeroObs Cζ q mNL mNR
  have hB0 : ∀ w, 0 ≤ P.BO2 V zeroObs Cζ q w := P.BO2_nonneg V H zeroObs Cζ q
  have hμ0_meas : AEStronglyMeasurable μ0 μW := (hFc 0).aestronglyMeasurable.integral_prod_right'
  set L : W → ℝ := fun w => ∫ g, (F s (w, g) - μ0 w) ^ 2 ∂γ
  -- the crude bound, through the shift
  have hcrude : ∀ w, L w ≤ P.BO2 V zeroObs Cζ q w := fun w => by
    have h := P.obs_L2_crude V H w hs (obsSh (o w)) hC q (h1 w)
    dsimp only at h
    rw [P.L2_obsSh V w (o w) s, P.BO2_obsSh V (o w) Cζ q w] at h
    exact h
  have hdiff_meas : AEStronglyMeasurable
      (fun x : W × (Fin (NC ι κ K + 1) → ℝ) => (F s x - μ0 x.1) ^ 2) (P.PJ ι κ) :=
    ((hFc s).aestronglyMeasurable.sub hμ0_meas.comp_fst).pow 2
  have hint : Integrable (fun x => (F s x - μ0 x.1) ^ 2) (P.PJ ι κ) := by
    refine (integrable_prod_iff hdiff_meas).2 ⟨ae_of_all _ fun w => ?_, ?_⟩
    · have hi1 := P.integrable_obs_w V w (o w) s
      have hf2 : Integrable (fun g => F s (w, g) ^ 2) γ :=
        (((P.inst V w.1 w.2).core.pg_comp_X (Real.sqrt s) (Real.sqrt (1 - s)) (o w).p0).pow 2).integrable
          ((((hFc s).comp (continuous_const.prodMk continuous_id)).pow 2).aestronglyMeasurable)
      have : (fun g => (F s (w, g) - μ0 w) ^ 2) = fun g => F s (w, g) ^ 2 - 2 * μ0 w * F s (w, g) + μ0 w ^ 2 := by
        ext g; ring
      show Integrable (fun g => (F s (w, g) - μ0 w) ^ 2) γ
      rw [this]
      exact (hf2.sub (hi1.const_mul _)).add (integrable_const _)
    · refine hBi.mono' hdiff_meas.norm.integral_prod_right' (ae_of_all _ fun w => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun g => norm_nonneg _)]
      have heq : (∫ g, ‖(F s (w, g) - μ0 w) ^ 2‖ ∂γ) = L w :=
        integral_congr_ae (ae_of_all _ fun g => by dsimp only; rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)])
      rw [heq]; exact hcrude w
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
  have hδ_am : AEStronglyMeasurable (fun w : W => P.δw V w ^ 2) μW :=
    (k1L.add k2R).aestronglyMeasurable.pow 2
  have h12 : Integrable (fun w : W => 2 * devSum P.FL P.PL V.QR (-V.χR) w.1 ^ 2 +
      2 * devSum P.FR P.PR (P.α • V.QL) (-(P.α • V.χL)) w.2 ^ 2) μW :=
    (k1.const_mul 2).add (k2.const_mul 2)
  have hδ2b : ∀ w : W, P.δw V w ^ 2 ≤ 2 * devSum P.FL P.PL V.QR (-V.χR) w.1 ^ 2 +
      2 * devSum P.FR P.PR (P.α • V.QL) (-(P.α • V.χL)) w.2 ^ 2 := fun w => by
    unfold δw
    nlinarith [sq_nonneg (devSum P.FL P.PL V.QR (-V.χR) w.1 -
      devSum P.FR P.PR (P.α • V.QL) (-(P.α • V.χL)) w.2)]
  have hδ2i : Integrable (fun w : W => P.δw V w ^ 2) μW :=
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
  -- Bad event
  set E : Set W :=
    {w | 1 ≤ |dev P.PL (g0sq P.FL) w.1|} ∪ {w | 1 ≤ |dev P.PR (g0sq P.FR) w.2|}
  have hEm : MeasurableSet E := by
    have c1 : Continuous fun w : W => |dev P.PL (g0sq P.FL) w.1| := by
      unfold dev
      exact ((continuous_const.mul (continuous_finsetSum _ fun i _ => (continuous_g0sq P.FL).comp
        ((continuous_apply i).comp continuous_fst))).sub continuous_const).abs
    have c2 : Continuous fun w : W => |dev P.PR (g0sq P.FR) w.2| := by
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
    have n12 : Integrable (fun w : W =>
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
  set G : W → ℝ := fun w =>
    (P.KVar V Q 1 * R ^ 2 + 2 * a1 ^ 2) / nR + 2 * a2 ^ 2 * P.δw V w ^ 2
  have hG0 : ∀ w, 0 ≤ G w := fun w => by simp only [G]; positivity
  have hpt : ∀ w, L w ≤ G w + E.indicator (P.BO2 V zeroObs Cζ q) w := fun w => by
    by_cases hw : w ∈ E
    · rw [Set.indicator_of_mem hw]
      have := hG0 w
      have := hcrude w
      linarith
    · rw [Set.indicator_of_notMem hw, add_zero]
      simp only [E, Set.mem_union, Set.mem_ofPred_eq, not_or, not_le] at hw
      exact P.obs_L2_E1 V H hA hV ⟨hw.1.le, hw.2.le⟩ hs (o w) hC q (h1 w) (h2 w)
  have hGi : Integrable G μW := (integrable_const _).add (hδ2i.const_mul _)
  have hind : Integrable (E.indicator (P.BO2 V zeroObs Cζ q)) μW := hBi.indicator hEm
  have hrhs : Integrable (fun w => G w + E.indicator (P.BO2 V zeroObs Cζ q) w) μW := hGi.add hind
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
  have hD' : Real.sqrt (∫ w, P.BO2 V zeroObs Cζ q w ^ 2 ∂μW) ≤ Real.sqrt (P.DCO2 V Q zeroObs Cζ q) :=
    Real.sqrt_le_sqrt hBB
  have t1 := mul_le_mul_of_nonneg_left hδ2 (by positivity : (0 : ℝ) ≤ 2 * a2 ^ 2)
  have t2 := mul_le_mul hE' hD' (Real.sqrt_nonneg _) (by positivity)
  have eC : (P.KVar V Q 1 * R ^ 2 + 2 * a1 ^ 2) / nR + 2 * a2 ^ 2 * (2 * (vL + Q.α * vR) / nR) +
      Real.sqrt (3 * (m4L + Q.α ^ 2 * m4R)) / nR * Real.sqrt (P.DCO2 V Q zeroObs Cζ q) =
      P.CObsL2 V Q zeroObs Cζ q / nR := by
    simp only [CObsL2, R, K1, a1, a2, vL, vR, m4L, m4R]
    ring
  linarith

/-- `x ↦ ζ_w(x_t)²` is integrable, given `E_w ζ_w(0)² < ∞`. -/
lemma integrable_F2_fam [Nonempty ι] [Nonempty κ] {Q : Consts ι κ} (H : P.QHyps Q) (o : W → Frozen.Obs Sp)
    (hoc : Continuous fun p : W × Sp => (o p.1).Φ p.2) {Cζ : ℝ} (hC : 0 ≤ Cζ) (q : ℕ)
    (h1 : ∀ w z, ‖(o w).gΦ z‖ ≤ Cζ / Q.s * (1 + ‖z‖ / Q.s) ^ q)
    (h00 : Integrable (fun w => (o w).Φ 0 ^ 2) (PW ι κ P.PL P.PR))
    (mNL : Integrable (fun ξ => g0sq P.FL ξ ^ (8 * (q + 1))) P.PL)
    (mNR : Integrable (fun ς => g0sq P.FR ς ^ (8 * (q + 1))) P.PR)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    Integrable (fun x : W × (Fin (NC ι κ K + 1) → ℝ) =>
      (o x.1).Φ ((P.inst V x.1.1 x.1.2).core.X (θs t x.2)) ^ 2) (P.PJ ι κ) := by
  have := P.pL
  have := P.pR
  set γ := gaussPi (NC ι κ K + 1)
  have hFc : Continuous fun x : W × (Fin (NC ι κ K + 1) → ℝ) =>
      (o x.1).Φ ((P.inst V x.1.1 x.1.2).core.X (θs t x.2)) :=
    hoc.comp (continuous_fst.prodMk (P.continuous_Xs V t))
  have hFc2 : Continuous fun x : W × (Fin (NC ι κ K + 1) → ℝ) =>
      (o x.1).Φ ((P.inst V x.1.1 x.1.2).core.X (θs t x.2)) ^ 2 := hFc.pow 2
  have hm4L := PopProb.m4_of_m8 q (continuous_g0sq P.FL) (fun _ => sq_nonneg _) mNL
  have hm4R := PopProb.m4_of_m8 q (continuous_g0sq P.FR) (fun _ => sq_nonneg _) mNR
  have hMwi := P.integrable_Mw V H q hm4L hm4R
  refine (integrable_prod_iff hFc2.aestronglyMeasurable).2 ⟨ae_of_all _ fun w => ?_, ?_⟩
  · exact (((P.inst V w.1 w.2).core.pg_comp_X (Real.sqrt t) (Real.sqrt (1 - t)) (o w).p0).pow 2).integrable
      ((hFc2.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
  · have hdom : Integrable (fun w => 2 * (o w).Φ 0 ^ 2 + 2 * Cζ ^ 2 * P.Mw V q w) (PW ι κ P.PL P.PR) :=
      (h00.const_mul 2).add (hMwi.const_mul (2 * Cζ ^ 2))
    refine hdom.mono' (hFc2.norm.aestronglyMeasurable.integral_prod_right') (ae_of_all _ fun w => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun g => norm_nonneg _)]
    have heq : (∫ g, ‖(o w).Φ ((P.inst V w.1 w.2).core.X (θs t g)) ^ 2‖ ∂γ) =
        ∫ g, (o w).Φ ((P.inst V w.1 w.2).core.X (θs t g)) ^ 2 ∂γ :=
      integral_congr_ae (ae_of_all _ fun g => by dsimp only; rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)])
    rw [heq]
    have := P.int_sq_obs_w V H w (o w) hC q (h1 w) ht
    simp only [sq_abs] at this
    linarith

/-- **Annealed `L²`, variance and Chebyshev tail for observables depending on the row inputs**, given
`Var_w(E_g ζ_w(x_0)) ≤ V₀/n` and `E_w ζ_w(0)² < ∞`, for every `s ∈ [0, 1]`. -/
theorem obs_L2_var_tail_ann_fam [Nonempty ι] [Nonempty κ] {Q : Consts ι κ} (H : P.QHyps Q)
    (hA : S.A.Nonempty) (hV : P.Φ V = V) (o : W → Frozen.Obs Sp)
    (hoc : Continuous fun p : W × Sp => (o p.1).Φ p.2) {Cζ : ℝ} (hC : 0 ≤ Cζ) (q : ℕ)
    (h1 : ∀ w z, ‖(o w).gΦ z‖ ≤ Cζ / Q.s * (1 + ‖z‖ / Q.s) ^ q)
    (h2 : ∀ w z, ‖fderiv ℝ (o w).gΦ z‖ ≤ Cζ / nR * (1 + ‖z‖ / Q.s) ^ q)
    (h00 : Integrable (fun w => (o w).Φ 0 ^ 2) (PW ι κ P.PL P.PR))
    (mNL : Integrable (fun ξ => g0sq P.FL ξ ^ (8 * (q + 1))) P.PL)
    (mNR : Integrable (fun ς => g0sq P.FR ς ^ (8 * (q + 1))) P.PR)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) {V₀ : ℝ}
    (hvar0 : variance (fun w : W =>
        ∫ g, (o w).Φ ((P.inst V w.1 w.2).core.X (θs 0 g)) ∂(gaussPi (NC ι κ K + 1))) (PW ι κ P.PL P.PR) ≤ V₀ / nR) :
    let c0 := ∫ x, (o x.1).Φ ((P.inst V x.1.1 x.1.2).core.X (θs 0 x.2)) ∂(P.PJ ι κ)
    let C := 2 * P.CObsL2 V Q zeroObs Cζ q + 2 * V₀
    Integrable (fun x => ((o x.1).Φ ((P.inst V x.1.1 x.1.2).core.X (θs s x.2)) - c0) ^ 2) (P.PJ ι κ) ∧
    ∫ x, ((o x.1).Φ ((P.inst V x.1.1 x.1.2).core.X (θs s x.2)) - c0) ^ 2 ∂(P.PJ ι κ) ≤ C / nR ∧
    variance (fun x => (o x.1).Φ ((P.inst V x.1.1 x.1.2).core.X (θs s x.2))) (P.PJ ι κ) ≤ C / nR ∧
    ∀ t : ℝ, 0 < t →
      (P.PJ ι κ) {x | t / Q.s ≤ |(o x.1).Φ ((P.inst V x.1.1 x.1.2).core.X (θs s x.2)) - c0|} ≤
        ENNReal.ofReal (C / t ^ 2) := by
  intro c0 C
  have := P.pL
  have := P.pR
  have hn := nR_pos Q
  have hs0 := Q.s_pos
  set γ := gaussPi (NC ι κ K + 1)
  set μW := (Measure.pi fun _ : ι => P.PL).prod (Measure.pi fun _ : κ => P.PR)
  set F : ℝ → W × (Fin (NC ι κ K + 1) → ℝ) → ℝ :=
    fun t x => (o x.1).Φ ((P.inst V x.1.1 x.1.2).core.X (θs t x.2))
  set μ0 : W → ℝ := fun w => ∫ g, F 0 (w, g) ∂γ
  have hFc : ∀ t, Continuous (F t) := fun t => hoc.comp (continuous_fst.prodMk (P.continuous_Xs V t))
  obtain ⟨htr_int, htr_le⟩ := P.obs_L2_transfer_ann_fam V H hA hV o hoc hC q h1 h2 mNL mNR hs
  have hF02 : Integrable (fun x => F 0 x ^ 2) (P.PJ ι κ) :=
    P.integrable_F2_fam V H o hoc hC q h1 h00 mNL mNR ⟨le_rfl, zero_le_one⟩
  have hF0_int : Integrable (F 0) (P.PJ ι κ) :=
    ((memLp_two_iff_integrable_sq (hFc 0).aestronglyMeasurable).2 hF02).integrable one_le_two
  have hc0_eq : c0 = ∫ w, μ0 w ∂μW := integral_prod _ hF0_int
  have hμ0_meas : AEStronglyMeasurable μ0 μW := (hFc 0).aestronglyMeasurable.integral_prod_right'
  have hμ0_2 : Integrable (fun w => μ0 w ^ 2) μW := by
    refine hF02.integral_prod_left.mono' (hμ0_meas.pow 2) (ae_of_all _ fun w => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have hm : MemLp (fun g => F 0 (w, g)) 2 γ :=
      (memLp_two_iff_integrable_sq ((hFc 0).comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable).2
        ((((P.inst V w.1 w.2).core.pg_comp_X (Real.sqrt 0) (Real.sqrt (1 - 0)) (o w).p0).pow 2).integrable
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
  have hμ0_prod : Integrable (fun x : W × (Fin (NC ι κ K + 1) → ℝ) =>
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
    have : 2 * (P.CObsL2 V Q zeroObs Cζ q / nR) + 2 * (V₀ / nR) = C / nR := by simp only [C]; ring
    have hv : variance μ0 μW ≤ V₀ / nR := hvar0
    linarith
  have hvar_le : variance (F s) (P.PJ ι κ) ≤ C / nR := by
    have hFs2 : Integrable (fun x => F s x ^ 2) (P.PJ ι κ) :=
      P.integrable_F2_fam V H o hoc hC q h1 h00 mNL mNR hs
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

end PopProb

end Transfer

/-! ### 2. Gaussian row inputs: the Poincaré bound with a gradient in `ξ` -/

section Split

variable {W' E : Type*} [NormedAddCommGroup W'] [NormedSpace ℝ W'] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- `d/dw Ψ(w, X(w)) = ∂₁Ψ + ∂₂Ψ ∘ dX`. -/
lemma fderiv_pair_split {Ψ : W' × E → ℝ} {X : W' → E} (hΨ : Differentiable ℝ Ψ) (hX : Differentiable ℝ X)
    (w : W') :
    fderiv ℝ (fun w' => Ψ (w', X w')) w =
      fderiv ℝ (fun w' => Ψ (w', X w)) w + fderiv ℝ (fun w' => Ψ (w, X w')) w := by
  have h1 : HasFDerivAt (fun w' => (w', X w')) ((ContinuousLinearMap.id ℝ W').prod (fderiv ℝ X w)) w :=
    (hasFDerivAt_id w).prodMk (hX w).hasFDerivAt
  have h2 : HasFDerivAt (fun w' => (w', X w)) ((ContinuousLinearMap.id ℝ W').prod 0) w :=
    (hasFDerivAt_id w).prodMk (hasFDerivAt_const _ _)
  have h3 : HasFDerivAt (fun w' => (w, X w')) ((0 : W' →L[ℝ] W').prod (fderiv ℝ X w)) w :=
    (hasFDerivAt_const _ _).prodMk (hX w).hasFDerivAt
  have hD : HasFDerivAt Ψ (fderiv ℝ Ψ (w, X w)) (w, X w) := (hΨ _).hasFDerivAt
  have k1 : HasFDerivAt (fun w' => Ψ (w', X w'))
      ((fderiv ℝ Ψ (w, X w)).comp ((ContinuousLinearMap.id ℝ W').prod (fderiv ℝ X w))) w := hD.comp w h1
  have k2 : HasFDerivAt (fun w' => Ψ (w', X w))
      ((fderiv ℝ Ψ (w, X w)).comp ((ContinuousLinearMap.id ℝ W').prod 0)) w := hD.comp w h2
  have k3 : HasFDerivAt (fun w' => Ψ (w, X w'))
      ((fderiv ℝ Ψ (w, X w)).comp ((0 : W' →L[ℝ] W').prod (fderiv ℝ X w))) w := hD.comp w h3
  rw [k1.fderiv, k2.fderiv, k3.fderiv]
  refine ContinuousLinearMap.ext fun v => ?_
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.id_apply, ContinuousLinearMap.zero_apply]
  rw [← map_add, Prod.mk_add_mk, add_zero, zero_add]

end Split

section FamGauss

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
local notation "W" => (ι → EL) × (κ → ER)

lemma norm_add_sq_le' {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] (C D : E' →L[ℝ] ℝ) :
    ‖C + D‖ ^ 2 ≤ 2 * ‖C‖ ^ 2 + 2 * ‖D‖ ^ 2 := by
  have h := norm_add_le C D
  have h0 := norm_nonneg (C + D)
  nlinarith [sq_nonneg (‖C‖ - ‖D‖), norm_nonneg C, norm_nonneg D]

lemma rowNormSq_add_le (A B : W →L[ℝ] ℝ) : rowNormSq (A + B) ≤ 2 * rowNormSq A + 2 * rowNormSq B := by
  have sL : ∑ i : ι, ‖(A + B) ∘L incL κ ER i‖ ^ 2 ≤
      2 * ∑ i : ι, ‖A ∘L incL κ ER i‖ ^ 2 + 2 * ∑ i : ι, ‖B ∘L incL κ ER i‖ ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [ContinuousLinearMap.add_comp]
    exact norm_add_sq_le' _ _
  have sR : ∑ j : κ, ‖(A + B) ∘L incR ι EL j‖ ^ 2 ≤
      2 * ∑ j : κ, ‖A ∘L incR ι EL j‖ ^ 2 + 2 * ∑ j : κ, ‖B ∘L incR ι EL j‖ ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [ContinuousLinearMap.add_comp]
    exact norm_add_sq_le' _ _
  unfold rowNormSq
  linarith

/-- At `s = 0`, `w ↦ X_0(w, g)` is `C¹`. -/
lemma PopProb.contDiff_X0 [Nonempty ι] [Nonempty κ] {Q : Consts ι κ} (H : P.QHyps Q)
    {CL CR : ℝ} (hCL : RowFamC1 P.FL CL) (hCR : RowFamC1 P.FR CR) (g : Fin (NC ι κ K + 1) → ℝ) :
    ContDiff ℝ 1 (fun w : W => (P.inst V w.1 w.2).core.X (θs 0 g)) := by
  have hα : (Fintype.card ι : ℝ) / (Fintype.card κ : ℝ) = P.α := by
    rw [np_ratio Q, H.hα]
  let w₀ : W := (fun _ => 0, fun _ => 0)
  let zL : ι → EK := fun i => noiseMap ((P.inst V w₀.1 w₀.2).ur (Sum.inl i)) g
  let zR : κ → EK := fun j => noiseMap ((P.inst V w₀.1 w₀.2).ur (Sum.inr j)) g
  have hX0 : ∀ w : W,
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
  simp_rw [hX0]
  have hL : ContDiff ℝ 1 fun w : W =>
      (∑ i : ι, embL (Sum.inl i) (P.FL.sol (w.1 i) (-V.χR) (zL i)) : Sp) := by
    refine contDiff_finsetSum fun i _ => ?_
    have ha : ContDiff ℝ 1 fun w : W => w.1 i :=
      (contDiff_apply ℝ (fun _ : ι => EL) i).comp contDiff_fst
    have hs := (P.FL.contDiff_sol hCL (-V.χR) (zL i)).comp ha
    exact (embL (K := K) (Sum.inl i : ι ⊕ κ)).contDiff.comp hs
  have hR : ContDiff ℝ 1 fun w : W =>
      (∑ j : κ, embL (Sum.inr j) (P.FR.sol (w.2 j) (-(P.α • V.χL)) (zR j)) : Sp) := by
    refine contDiff_finsetSum fun j _ => ?_
    have ha : ContDiff ℝ 1 fun w : W => w.2 j :=
      (contDiff_apply ℝ (fun _ : κ => ER) j).comp contDiff_snd
    have hs := (P.FR.contDiff_sol hCR (-(P.α • V.χL)) (zR j)).comp ha
    exact (embL (K := K) (Sum.inr j : ι ⊕ κ)).contDiff.comp hs
  exact hL.add hR

/-- `rowNormSq` of `∂_w[ζ_w(X_0(w, g))]`: the `x`-part as in `rowNormSq_dF0`, plus the `ξ`-gradient. -/
lemma PopProb.rowNormSq_dF0_fam [Nonempty ι] [Nonempty κ] {Q : Consts ι κ} (H : P.QHyps Q)
    {CL CR : ℝ} (hCL : RowFamC1 P.FL CL) (hCR : RowFamC1 P.FR CR)
    (o : W → Frozen.Obs Sp) (hoC : ContDiff ℝ 1 fun p : W × Sp => (o p.1).Φ p.2)
    {Cζ Cξ : ℝ} (hC : 0 ≤ Cζ) (q : ℕ)
    (h1 : ∀ w z, ‖(o w).gΦ z‖ ≤ Cζ / Q.s * (1 + ‖z‖ / Q.s) ^ q)
    (hξ : ∀ w y, rowNormSq (fderiv ℝ (fun w' => (o w').Φ y) w) ≤ Cξ ^ 2 / nR * (1 + ‖y‖ / Q.s) ^ (2 * q))
    (g : Fin (NC ι κ K + 1) → ℝ) :
    ContDiff ℝ 1 (fun w : W => (o w).Φ ((P.inst V w.1 w.2).core.X (θs 0 g))) ∧
    ∀ w : W, rowNormSq (fderiv ℝ (fun w' : W => (o w').Φ ((P.inst V w'.1 w'.2).core.X (θs 0 g))) w) ≤
      (2 * (max (P.FL.κr (-V.χR) * CL) (P.FR.κr (-(P.α • V.χL)) * CR)) ^ 2 * Cζ ^ 2 + 2 * Cξ ^ 2) / nR *
        Mask.Wt (P.inst V w.1 w.2).core (θs 0 g) ^ (4 * (q + 1)) := by
  set X : W → Sp := fun w => (P.inst V w.1 w.2).core.X (θs 0 g)
  have hXcd : ContDiff ℝ 1 X := P.contDiff_X0 V H hCL hCR g
  set Ψ : W × Sp → ℝ := fun p => (o p.1).Φ p.2
  have hcomp : ContDiff ℝ 1 (fun w : W => Ψ (w, X w)) := hoC.comp (contDiff_id.prodMk hXcd)
  refine ⟨hcomp, fun w => ?_⟩
  have hsplit := fderiv_pair_split (hoC.differentiable one_ne_zero) (hXcd.differentiable one_ne_zero) w
  have e : (fun w' : W => (o w').Φ ((P.inst V w'.1 w'.2).core.X (θs 0 g))) = fun w' => Ψ (w', X w') := rfl
  rw [e, hsplit]
  refine (rowNormSq_add_le _ _).trans ?_
  set KC : ℝ := max (P.FL.κr (-V.χR) * CL) (P.FR.κr (-(P.α • V.χL)) * CR)
  set Wt := Mask.Wt (P.inst V w.1 w.2).core (θs 0 g)
  have hB := (P.inst V w.1 w.2).bhyps H.h3 H.h4 H.hQ
  have hW1 : 1 ≤ Wt := Mask.one_le_Wt hB (θs 0 g)
  have hn := nR_pos Q
  -- `x`-part
  have hb2 : rowNormSq (fderiv ℝ (fun w' => Ψ (w, X w')) w) ≤ KC ^ 2 * Cζ ^ 2 / nR * Wt ^ (4 * (q + 1)) :=
    (P.rowNormSq_dF0 V H hCL hCR (o w) hC q (h1 w) g).2 w
  -- `ξ`-part
  have hb1 : rowNormSq (fderiv ℝ (fun w' => Ψ (w', X w)) w) ≤ Cξ ^ 2 / nR * Wt ^ (4 * (q + 1)) := by
    refine (hξ w (X w)).trans (mul_le_mul_of_nonneg_left ?_ (div_nonneg (sq_nonneg _) hn.le))
    have hk : 1 ≤ (P.inst V w.1 w.2).core.κb (θs 0 g) ^ 5 := one_le_pow₀ (hB.hκ _)
    have hZ0 : 0 ≤ 1 + ‖X w‖ / Q.s := by have := Q.s_pos; positivity
    have hZ : 1 + ‖X w‖ / Q.s ≤ Wt := le_mul_of_one_le_left hZ0 hk
    exact (pow_le_pow_left₀ hZ0 hZ _).trans (pow_le_pow_right₀ hW1 (by omega))
  have hW0 : 0 ≤ Wt ^ (4 * (q + 1)) := pow_nonneg (by linarith) _
  have e2 : (2 * KC ^ 2 * Cζ ^ 2 + 2 * Cξ ^ 2) / nR * Wt ^ (4 * (q + 1)) =
      2 * (Cξ ^ 2 / nR * Wt ^ (4 * (q + 1))) + 2 * (KC ^ 2 * Cζ ^ 2 / nR * Wt ^ (4 * (q + 1))) := by ring
  rw [e2]
  linarith

/-- **Poincaré bound at `s = 0` for any `F(w, g)`** that is `C¹` in `w` with
`rowNormSq(∂_w F) ≤ K_f/n · W_t^{4(q+1)}`: `Var_w(E_g F) ≤ (π²/4)(v_L + v_R) K_f M_W / n`. -/
theorem PopProb.var0_le_abstract [Nonempty ι] [Nonempty κ] [IsGaussian P.PL] [IsGaussian P.PR]
    {Q : Consts ι κ} (H : P.QHyps Q) (q : ℕ) {F : W × (Fin (NC ι κ K + 1) → ℝ) → ℝ}
    (hFc : Continuous F) (hFi : ∀ w, Integrable (fun g => F (w, g)) (gaussPi (NC ι κ K + 1)))
    (hF2 : Integrable (fun x => F x ^ 2) (P.PJ ι κ))
    (hcd : ∀ g, ContDiff ℝ 1 fun w => F (w, g)) {Kf : ℝ} (hKf : 0 ≤ Kf)
    (hbd : ∀ g w, rowNormSq (fderiv ℝ (fun w' => F (w', g)) w) ≤
      Kf / nR * Mask.Wt (P.inst V w.1 w.2).core (θs 0 g) ^ (4 * (q + 1)))
    (mNL : Integrable (fun ξ => g0sq P.FL ξ ^ (8 * (q + 1))) P.PL)
    (mNR : Integrable (fun ς => g0sq P.FR ς ^ (8 * (q + 1))) P.PR) :
    variance (fun w : W => ∫ g, F (w, g) ∂(gaussPi (NC ι κ K + 1))) (PW ι κ P.PL P.PR) ≤
      Real.pi ^ 2 / 4 * (rowVar P.PL + rowVar P.PR) * Kf * P.MwAnn V Q q / nR := by
  have := P.pL
  have := P.pR
  set γ := gaussPi (NC ι κ K + 1)
  set μW := PW ι κ P.PL P.PR
  set μ0 : W → ℝ := fun w => ∫ g, F (w, g) ∂γ
  have hm4L := PopProb.m4_of_m8 q (continuous_g0sq P.FL) (fun _ => sq_nonneg _) mNL
  have hm4R := PopProb.m4_of_m8 q (continuous_g0sq P.FR) (fun _ => sq_nonneg _) mNR
  have hMwi := P.integrable_Mw V H q hm4L hm4R
  have hF0_int : Integrable F (P.PJ ι κ) :=
    ((memLp_two_iff_integrable_sq hFc.aestronglyMeasurable).2 hF2).integrable one_le_two
  have hμ0_int : Integrable μ0 μW := hF0_int.integral_prod_left
  -- Step 1
  have hevar1 : evariance μ0 μW ≤
      ∫⁻ g, (∫⁻ w, (∫⁻ w', ‖F (w', g) - F (w, g)‖ₑ ^ 2 ∂μW) ∂μW) ∂γ := by
    refine (evar_le_double μW hμ0_int).trans ?_
    have hstep : ∀ w : W,
        ∫⁻ w', ‖μ0 w' - μ0 w‖ₑ ^ 2 ∂μW ≤ ∫⁻ w', (∫⁻ g, ‖F (w', g) - F (w, g)‖ₑ ^ 2 ∂γ) ∂μW := fun w =>
      lintegral_mono fun w' => by
        have e : μ0 w' - μ0 w = ∫ g, (F (w', g) - F (w, g)) ∂γ := (integral_sub (hFi w') (hFi w)).symm
        rw [e]
        exact sq_int_le γ ((hFi w').sub (hFi w)).aestronglyMeasurable
    refine (lintegral_mono hstep).trans (le_of_eq ?_)
    have hm_all : Measurable fun p : (W × W) × (Fin (NC ι κ K + 1) → ℝ) =>
        ‖F (p.1.2, p.2) - F (p.1.1, p.2)‖ₑ ^ 2 := by
      have hc : Continuous fun p : (W × W) × (Fin (NC ι κ K + 1) → ℝ) =>
          F (p.1.2, p.2) - F (p.1.1, p.2) :=
        (hFc.comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd)).sub
          (hFc.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd))
      exact hc.measurable.eNorm.pow_const 2
    have hswap1 : ∫⁻ w, (∫⁻ w', (∫⁻ g, ‖F (w', g) - F (w, g)‖ₑ ^ 2 ∂γ) ∂μW) ∂μW =
        ∫⁻ p : W × W, (∫⁻ g, ‖F (p.2, g) - F (p.1, g)‖ₑ ^ 2 ∂γ) ∂(μW.prod μW) := by
      rw [lintegral_prod _ (hm_all.lintegral_prod_right' (ν := γ)).aemeasurable]
    rw [hswap1, lintegral_lintegral_swap hm_all.aemeasurable]
    refine lintegral_congr fun g => ?_
    have hm_g : Measurable fun p : W × W => ‖F (p.2, g) - F (p.1, g)‖ₑ ^ 2 :=
      ((hFc.comp (continuous_snd.prodMk continuous_const)).sub
        (hFc.comp (continuous_fst.prodMk continuous_const))).measurable.eNorm.pow_const 2
    rw [lintegral_prod _ hm_g.aemeasurable]
  -- Step 2
  set Kfac : ℝ := Kf / nR
  have hKfac0 : 0 ≤ Kfac := div_nonneg hKf (nR_pos Q).le
  set Kpoin : ℝ := Real.pi ^ 2 / 4 * (rowVar P.PL + rowVar P.PR)
  have hKpoin0 : 0 ≤ Kpoin := mul_nonneg (by positivity) (add_nonneg (rowVar_nonneg _) (rowVar_nonneg _))
  have hevar2 : ∫⁻ g, (∫⁻ w, (∫⁻ w', ‖F (w', g) - F (w, g)‖ₑ ^ 2 ∂μW) ∂μW) ∂γ ≤
      ENNReal.ofReal Kpoin * ENNReal.ofReal Kfac *
        ∫⁻ w, (∫⁻ g, ENNReal.ofReal (Mask.Wt (P.inst V w.1 w.2).core (θs 0 g) ^ (4 * (q + 1))) ∂γ) ∂μW := by
    have hpt_g : ∀ g, ∫⁻ w, (∫⁻ w', ‖F (w', g) - F (w, g)‖ₑ ^ 2 ∂μW) ∂μW ≤
        ENNReal.ofReal Kpoin * ∫⁻ w, ENNReal.ofReal (Kfac * Mask.Wt (P.inst V w.1 w.2).core (θs 0 g) ^ (4 * (q + 1))) ∂μW :=
      fun g => row_poincare P.PL P.PR (hcd g) (hbd g)
    refine (lintegral_mono hpt_g).trans ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have hpull : ∀ g, ∫⁻ w, ENNReal.ofReal (Kfac * Mask.Wt (P.inst V w.1 w.2).core (θs 0 g) ^ (4 * (q + 1))) ∂μW =
        ENNReal.ofReal Kfac * ∫⁻ w, ENNReal.ofReal (Mask.Wt (P.inst V w.1 w.2).core (θs 0 g) ^ (4 * (q + 1))) ∂μW :=
      fun g => by
        simp_rw [ENNReal.ofReal_mul hKfac0]
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    simp_rw [hpull]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, mul_assoc]
    have hWt_meas : Measurable fun x : W × (Fin (NC ι κ K + 1) → ℝ) =>
        ENNReal.ofReal (Mask.Wt (P.inst V x.1.1 x.1.2).core (θs 0 x.2) ^ (4 * (q + 1))) := by
      have hX_c : Continuous fun x : W × (Fin (NC ι κ K + 1) → ℝ) =>
          (P.inst V x.1.1 x.1.2).core.X (θs 0 x.2) := P.continuous_Xs V 0
      have hκ_c : Continuous fun x : W × (Fin (NC ι κ K + 1) → ℝ) =>
          (P.inst V x.1.1 x.1.2).core.κb (θs 0 x.2) := by
        have e : ∀ x : W × (Fin (NC ι κ K + 1) → ℝ),
            (P.inst V x.1.1 x.1.2).core.κb (θs 0 x.2) =
              (1 + (1 + (P.inst V (fun _ : ι => (0 : EL)) (fun _ : κ => (0 : ER))).cH +
                ‖(P.inst V (fun _ : ι => (0 : EL)) (fun _ : κ => (0 : ER))).data.S0‖)) ^ ((Cols.glay ι κ S).m - 1) := fun x => by
          show CData.κb _ _ _ (θs 0 x.2) = _
          simp only [CData.κb, CData.βb, Frozen.Core.thS, Frozen.Core.th, Real.sqrt_zero, abs_zero, zero_mul,
            add_zero, sub_zero, Real.sqrt_one, one_pow, one_mul]
          rfl
        simp_rw [e]; exact continuous_const
      have hWt_c : Continuous fun x : W × (Fin (NC ι κ K + 1) → ℝ) =>
          Mask.Wt (P.inst V x.1.1 x.1.2).core (θs 0 x.2) ^ (4 * (q + 1)) := by
        unfold Mask.Wt
        exact ((hκ_c.pow 5).mul (continuous_const.add (hX_c.norm.div_const _))).pow _
      exact ENNReal.continuous_ofReal.comp hWt_c |>.measurable
    rw [← lintegral_lintegral_swap hWt_meas.aemeasurable]
  -- Step 3
  have hMw_bound : ∫⁻ w, (∫⁻ g, ENNReal.ofReal (Mask.Wt (P.inst V w.1 w.2).core (θs 0 g) ^ (4 * (q + 1))) ∂γ) ∂μW ≤
      ENNReal.ofReal (P.MwAnn V Q q) := by
    have hinner : ∀ w : W,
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
  -- Step 4
  have hMwAnn0 : 0 ≤ P.MwAnn V Q q :=
    (integral_nonneg fun w => P.Mw_nonneg V H q w).trans (P.integral_Mw_le V H q hm4L hm4R)
  have hevar_all : evariance μ0 μW ≤
      ENNReal.ofReal (Real.pi ^ 2 / 4 * (rowVar P.PL + rowVar P.PR) * Kf * P.MwAnn V Q q / nR) := by
    refine (hevar1.trans hevar2).trans ?_
    refine (mul_le_mul_right hMw_bound _).trans (le_of_eq ?_)
    rw [← ENNReal.ofReal_mul hKpoin0, ← ENNReal.ofReal_mul (mul_nonneg hKpoin0 hKfac0)]
    congr 1
    simp only [Kpoin, Kfac]
    ring
  rw [variance]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hevar_all).trans
    (le_of_eq (ENNReal.toReal_ofReal (div_nonneg (by
      have := add_nonneg (rowVar_nonneg P.PL) (rowVar_nonneg P.PR); positivity) (nR_pos Q).le)))

/-- The constant `V₀` of `var0_le_fam_gauss`. -/
noncomputable def PopProb.V0Fam (Q : Consts ι κ) (CL CR Cζ Cξ : ℝ) (q : ℕ) : ℝ :=
  Real.pi ^ 2 / 4 * (rowVar P.PL + rowVar P.PR) *
    (2 * (max (P.FL.κr (-V.χR) * CL) (P.FR.κr (-(P.α • V.χL)) * CR)) ^ 2 * Cζ ^ 2 + 2 * Cξ ^ 2) * P.MwAnn V Q q

/-- **Gaussian Poincaré bound for observables depending on the row inputs**: under the gradient bound in `ξ`,
`Var_w(E_g ζ_w(x_0)) ≤ V₀/n`, with `V₀` independent of `n`. -/
theorem PopProb.var0_le_fam_gauss [Nonempty ι] [Nonempty κ] [IsGaussian P.PL] [IsGaussian P.PR]
    {Q : Consts ι κ} (H : P.QHyps Q) {CL CR : ℝ} (hCL : RowFamC1 P.FL CL) (hCR : RowFamC1 P.FR CR)
    (o : W → Frozen.Obs Sp) (hoC : ContDiff ℝ 1 fun p : W × Sp => (o p.1).Φ p.2)
    {Cζ Cξ : ℝ} (hC : 0 ≤ Cζ) (q : ℕ)
    (h1 : ∀ w z, ‖(o w).gΦ z‖ ≤ Cζ / Q.s * (1 + ‖z‖ / Q.s) ^ q)
    (hξ : ∀ w y, rowNormSq (fderiv ℝ (fun w' => (o w').Φ y) w) ≤ Cξ ^ 2 / nR * (1 + ‖y‖ / Q.s) ^ (2 * q))
    (h00 : Integrable (fun w => (o w).Φ 0 ^ 2) (PW ι κ P.PL P.PR))
    (mNL : Integrable (fun ξ => g0sq P.FL ξ ^ (8 * (q + 1))) P.PL)
    (mNR : Integrable (fun ς => g0sq P.FR ς ^ (8 * (q + 1))) P.PR) :
    variance (fun w : W => ∫ g, (o w).Φ ((P.inst V w.1 w.2).core.X (θs 0 g)) ∂(gaussPi (NC ι κ K + 1)))
      (PW ι κ P.PL P.PR) ≤ P.V0Fam V Q CL CR Cζ Cξ q / nR := by
  have hoc : Continuous fun p : W × Sp => (o p.1).Φ p.2 := hoC.continuous
  have hFc : Continuous fun x : W × (Fin (NC ι κ K + 1) → ℝ) =>
      (o x.1).Φ ((P.inst V x.1.1 x.1.2).core.X (θs 0 x.2)) :=
    hoc.comp (continuous_fst.prodMk (P.continuous_Xs V 0))
  have hF2 := P.integrable_F2_fam V H o hoc hC q h1 h00 mNL mNR ⟨le_rfl, zero_le_one⟩
  have hKf : 0 ≤ 2 * (max (P.FL.κr (-V.χR) * CL) (P.FR.κr (-(P.α • V.χL)) * CR)) ^ 2 * Cζ ^ 2 + 2 * Cξ ^ 2 := by
    positivity
  have h := P.var0_le_abstract V H q hFc (fun w => P.integrable_obs_w V w (o w) 0) hF2
    (fun g => (P.rowNormSq_dF0_fam V H hCL hCR o hoC hC q h1 hξ g).1) hKf
    (fun g w => (P.rowNormSq_dF0_fam V H hCL hCR o hoC hC q h1 hξ g).2 w) mNL mNR
  refine h.trans (le_of_eq ?_)
  simp only [PopProb.V0Fam]

/-- **Unconditional annealed `cor:obs-smooth` (`L²`, variance and tail) for observables depending on the row inputs,
with Gaussian row inputs**: if `ζ_w(y)` is jointly `C¹`, satisfies the bounds of `cor:obs-smooth` in `y` uniformly in `w`,
the gradient bound in the row inputs `rowNormSq(∂_w ζ_w(y)) ≤ C_ξ²/n (1 + ‖y‖/√n)^{2q}`, and `E_w ζ_w(0)² < ∞`, then for
every `s ∈ [0, 1]`, `Var ζ(x_s) ≤ C/n` and `P(|ζ(x_s) − E ζ(x_0)| ≥ t/√n) ≤ C/t²`, with `C` independent of `n`. -/
theorem PopProb.obs_var_tail_ann_fam_gauss [Nonempty ι] [Nonempty κ] [IsGaussian P.PL] [IsGaussian P.PR]
    {Q : Consts ι κ} (H : P.QHyps Q) (hA : S.A.Nonempty) (hV : P.Φ V = V)
    {CL CR : ℝ} (hCL : RowFamC1 P.FL CL) (hCR : RowFamC1 P.FR CR)
    (o : W → Frozen.Obs Sp) (hoC : ContDiff ℝ 1 fun p : W × Sp => (o p.1).Φ p.2)
    {Cζ Cξ : ℝ} (hC : 0 ≤ Cζ) (q : ℕ)
    (h1 : ∀ w z, ‖(o w).gΦ z‖ ≤ Cζ / Q.s * (1 + ‖z‖ / Q.s) ^ q)
    (h2 : ∀ w z, ‖fderiv ℝ (o w).gΦ z‖ ≤ Cζ / nR * (1 + ‖z‖ / Q.s) ^ q)
    (hξ : ∀ w y, rowNormSq (fderiv ℝ (fun w' => (o w').Φ y) w) ≤ Cξ ^ 2 / nR * (1 + ‖y‖ / Q.s) ^ (2 * q))
    (h00 : Integrable (fun w => (o w).Φ 0 ^ 2) (PW ι κ P.PL P.PR))
    (mNL : Integrable (fun ξ => g0sq P.FL ξ ^ (8 * (q + 1))) P.PL)
    (mNR : Integrable (fun ς => g0sq P.FR ς ^ (8 * (q + 1))) P.PR)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    let c0 := ∫ x, (o x.1).Φ ((P.inst V x.1.1 x.1.2).core.X (θs 0 x.2)) ∂(P.PJ ι κ)
    let C := 2 * P.CObsL2 V Q zeroObs Cζ q + 2 * P.V0Fam V Q CL CR Cζ Cξ q
    Integrable (fun x => ((o x.1).Φ ((P.inst V x.1.1 x.1.2).core.X (θs s x.2)) - c0) ^ 2) (P.PJ ι κ) ∧
    ∫ x, ((o x.1).Φ ((P.inst V x.1.1 x.1.2).core.X (θs s x.2)) - c0) ^ 2 ∂(P.PJ ι κ) ≤ C / nR ∧
    variance (fun x => (o x.1).Φ ((P.inst V x.1.1 x.1.2).core.X (θs s x.2))) (P.PJ ι κ) ≤ C / nR ∧
    ∀ t : ℝ, 0 < t →
      (P.PJ ι κ) {x | t / Q.s ≤ |(o x.1).Φ ((P.inst V x.1.1 x.1.2).core.X (θs s x.2)) - c0|} ≤
        ENNReal.ofReal (C / t ^ 2) :=
  P.obs_L2_var_tail_ann_fam V H hA hV o hoC.continuous hC q h1 h2 h00 mNL mNR hs
    (P.var0_le_fam_gauss V H hCL hCR o hoC hC q h1 hξ h00 mNL mNR)

end FamGauss

/-! ### 3. Gradient descent with Gaussian labels and initial weights -/

section GDFam

open Fld

/-- **`cor:obs-smooth`, variance part, for observables depending on the labels and initial weights, for non-convex
gradient descent** (`thm:nonconvex`) with Gaussian `y` and `w₀`, when `(y, z) ↦ ℓ'(z; y)` is jointly `C¹` with
`|∂_y ℓ'| ≤ C_y`. -/
theorem GDPop.obs_var_tail_ann_gd_fam (D : GDPop) {M : ℕ} (hM : 0 < M)
    [IsGaussian D.PL] [IsGaussian D.PR]
    {Cy : ℝ} (hCy : 0 ≤ Cy)
    (hlp_cd : ContDiff ℝ 1 fun q : ℝ × ℝ => D.G.lp q.1 q.2)
    (hlp_dy : ∀ y u, |deriv (fun y' => D.G.lp y' u) y| ≤ Cy)
    {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] [Nonempty ι] [Nonempty κ]
    {Q : Consts ι κ} (H : (D.pop M).QHyps Q)
    (o : (ι → ℝ) × (κ → ℝ) → Frozen.Obs (EuclideanSpace ℝ ((ι ⊕ κ) × GK M)))
    (hoC : ContDiff ℝ 1 fun p : ((ι → ℝ) × (κ → ℝ)) × EuclideanSpace ℝ ((ι ⊕ κ) × GK M) => (o p.1).Φ p.2)
    {Cζ Cξ : ℝ} (hC : 0 ≤ Cζ) (q : ℕ)
    (h1 : ∀ w z, ‖(o w).gΦ z‖ ≤ Cζ / Q.s * (1 + ‖z‖ / Q.s) ^ q)
    (h2 : ∀ w z, ‖fderiv ℝ (o w).gΦ z‖ ≤ Cζ / (Fintype.card ι : ℝ) * (1 + ‖z‖ / Q.s) ^ q)
    (hξ : ∀ w y, rowNormSq (fderiv ℝ (fun w' => (o w').Φ y) w) ≤
      Cξ ^ 2 / (Fintype.card ι : ℝ) * (1 + ‖y‖ / Q.s) ^ (2 * q))
    (h00 : Integrable (fun w => (o w).Φ 0 ^ 2) (PW ι κ D.PL D.PR))
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    let P := D.pop M
    let V := D.fp M
    let CL := (M : ℝ) * |D.G.η| * Cy
    let c0 := ∫ x, (o x.1).Φ ((P.inst V x.1.1 x.1.2).core.X (Frozen.Core.thS 0 x.2)) ∂(P.PJ ι κ)
    let C := 2 * P.CObsL2 V Q zeroObs Cζ q + 2 * P.V0Fam V Q CL 1 Cζ Cξ q
    Integrable (fun x => ((o x.1).Φ ((P.inst V x.1.1 x.1.2).core.X (Frozen.Core.thS s x.2)) - c0) ^ 2) (P.PJ ι κ) ∧
    ∫ x, ((o x.1).Φ ((P.inst V x.1.1 x.1.2).core.X (Frozen.Core.thS s x.2)) - c0) ^ 2 ∂(P.PJ ι κ) ≤
      C / (Fintype.card ι : ℝ) ∧
    variance (fun x => (o x.1).Φ ((P.inst V x.1.1 x.1.2).core.X (Frozen.Core.thS s x.2))) (P.PJ ι κ) ≤
      C / (Fintype.card ι : ℝ) ∧
    ∀ t : ℝ, 0 < t →
      (P.PJ ι κ) {x | t / Q.s ≤ |(o x.1).Φ ((P.inst V x.1.1 x.1.2).core.X (Frozen.Core.thS s x.2)) - c0|} ≤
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
  exact (D.pop M).obs_var_tail_ann_fam_gauss (D.fp M) H ⟨_, mem_U ⟨0, hM⟩⟩ (D.pop M).fp_spec
    (D.rowFamC1_L M hCy hlp_cd hlp_dy) (D.rowFamC1_R M) o hoC hC q h1 h2 hξ h00 hmNL hmNR hs

end GDFam

end FrozenCGMT.MSR
