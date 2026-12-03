/-
**The row laws of an MSR action** (`cor:rowlaw` in the setting of `thm:nonconvex`).

* `lawF F Σ T P`: the law of the solution `sol(ξ, z)` of the row problem with Onsager matrix `T`, for `ξ ∼ P` and
  `z ∼ N(0, Σ)` independent. `integral_lawF`, `integrable_sq_lawF`: its integrals of row functions, its second moment.
* `PopProb.fluct`: on the good events, `P(|Φ(x₁) - c| ≥ (K_O + d + t)/√n) ≤ K_Φ M₀/t²` for every observable `Φ` with the
  bounds `OHyps` and `|E Φ(x₀) - c| ≤ d n^{-1/2}`. The constants do not depend on `n` (`KOb_congr`, `KFb_congr`).
* `mean_L`, `mean_R`: at `s = 0` the means of the row averages, from the row problems.
* `continuous_X`: the stationary point is jointly continuous in the row inputs and the Gaussian variables.
* **`joint_L`, `joint_R`**: the bounds for random row inputs.
-/
import FrozenCGMT.MSR.Start
import FrozenCGMT.Mask.Obs
import FrozenCGMT.W2.Asymp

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
open FrozenCGMT.Est (Emat Pm Consts fro)

variable {ι κ K τ : Type*} [Fintype ι] [Fintype κ] [Fintype K] [Fintype τ]
  [DecidableEq ι] [DecidableEq κ] [DecidableEq K]

local notation "θs" => Frozen.Core.thS

/-! ### The limit law -/

section Law

variable {Ξ : Type*} [TopologicalSpace Ξ] [MeasurableSpace Ξ] [OpensMeasurableSpace Ξ] [SecondCountableTopology Ξ]
variable {Y : Lay K} (F : RowFam Ξ Y τ) (Sg T : Matrix K K ℝ) (P : Measure Ξ)

/-- The law of the solution of the row problem. -/
noncomputable def lawF : Measure (EuclideanSpace ℝ K) :=
  (P.prod (multivariateGaussian 0 Sg)).map (fun p => F.sol p.1 T p.2)

/-- `ξ ↦ E_z φ(sol(ξ, z))`. -/
noncomputable def barF (φ : RowFn K) : Ξ → ℝ := Bridge.rE Sg fun ξ z => φ.φ (F.sol ξ T z)

lemma aemeas_sol [IsProbabilityMeasure P] : AEMeasurable (fun p : Ξ × EuclideanSpace ℝ K => F.sol p.1 T p.2)
    (P.prod (multivariateGaussian 0 Sg)) :=
  (F.continuous_sol T).measurable.aemeasurable

instance lawF_prob [IsProbabilityMeasure P] : IsProbabilityMeasure (lawF F Sg T P) := by
  unfold lawF
  exact (Measure.isProbabilityMeasure_map_iff (aemeas_sol F Sg T P)).2 inferInstance

lemma cont_φsol (φ : RowFn K) : Continuous fun p : Ξ × EuclideanSpace ℝ K => φ.φ (F.sol p.1 T p.2) :=
  (continuous_rowFn φ).comp (F.continuous_sol T)

variable {T}
variable (hT : SOk Y T)

include hT

lemma sol_sq (ξ : Ξ) (z : EuclideanSpace ℝ K) :
    ‖F.sol ξ T z‖ ^ 2 ≤ 2 * F.κr T ^ 2 * (‖z‖ ^ 2 + g0sq F ξ) := by
  have h := pow_le_pow_left₀ (norm_nonneg _) (F.norm_sol_le hT ξ z) 2
  rw [mul_pow] at h
  unfold g0sq
  nlinarith [mul_nonneg (sq_nonneg (F.κr T)) (sq_nonneg (‖z‖ - ‖(F.R ξ).gr 0‖))]

lemma abs_φsol (φ : RowFn K) (ξ : Ξ) (z : EuclideanSpace ℝ K) : |φ.φ (F.sol ξ T z)| ≤
    (|φ.φ 0| + φ.h₁) + ((φ.h₁ + φ.h₂) * (2 * F.κr T ^ 2)) * ‖z‖ ^ 2 +
      ((φ.h₁ + φ.h₂) * (2 * F.κr T ^ 2)) * g0sq F ξ := by
  have h1 := φ.h₁_nonneg
  have h2 := φ.h₂_nonneg
  have h := mul_le_mul_of_nonneg_left (sol_sq F hT ξ z) (add_nonneg h1 h2)
  have h3 := φ.abs_le (F.sol ξ T z)
  nlinarith

lemma memLp_barF [IsProbabilityMeasure P] (h4 : MemLp (g0sq F) 2 P) (φ : RowFn K) : MemLp (barF F Sg T φ) 2 P := by
  have h1 := φ.h₁_nonneg
  have h2 := φ.h₂_nonneg
  exact memLp_rE Sg P (cont_φsol F T φ) (h4.const_mul ((φ.h₁ + φ.h₂) * (2 * F.κr T ^ 2))) (by positivity)
    fun ξ z => abs_φsol F hT φ ξ z

lemma int_bound [IsProbabilityMeasure P] (h4 : MemLp (g0sq F) 2 P) (a b : ℝ) :
    Integrable (fun p : Ξ × EuclideanSpace ℝ K => a + b * ‖p.2‖ ^ 2 + b * g0sq F p.1)
      (P.prod (multivariateGaussian 0 Sg)) := by
  have i1 : Integrable (fun p : Ξ × EuclideanSpace ℝ K => ‖p.2‖ ^ 2) (P.prod (multivariateGaussian 0 Sg)) :=
    (integrable_normSq_gauss Sg).comp_snd P
  have i2 : Integrable (fun p : Ξ × EuclideanSpace ℝ K => g0sq F p.1) (P.prod (multivariateGaussian 0 Sg)) :=
    (h4.integrable one_le_two).comp_fst _
  exact ((integrable_const a).add (i1.const_mul b)).add (i2.const_mul b)

/-- `∫ φ d(law) = E_ξ E_z φ(sol(ξ, z))`. -/
theorem integral_lawF [IsProbabilityMeasure P] (h4 : MemLp (g0sq F) 2 P) (φ : RowFn K) :
    ∫ y, φ.φ y ∂(lawF F Sg T P) = ∫ x, barF F Sg T φ x ∂P := by
  have hi : Integrable (fun p : Ξ × EuclideanSpace ℝ K => φ.φ (F.sol p.1 T p.2))
      (P.prod (multivariateGaussian 0 Sg)) :=
    (int_bound F Sg P hT h4 (|φ.φ 0| + φ.h₁) ((φ.h₁ + φ.h₂) * (2 * F.κr T ^ 2))).mono'
      (cont_φsol F T φ).aestronglyMeasurable (ae_of_all _ fun p => by
        rw [Real.norm_eq_abs]; exact abs_φsol F hT φ p.1 p.2)
  rw [lawF, integral_map (aemeas_sol F Sg T P) (continuous_rowFn φ).aestronglyMeasurable, integral_prod _ hi]
  rfl

/-- The limit law has a finite second moment. -/
theorem integrable_sq_lawF [IsProbabilityMeasure P] (h4 : MemLp (g0sq F) 2 P) :
    Integrable (fun y => 1 + ‖y‖ ^ 2) (lawF F Sg T P) := by
  rw [lawF, integrable_map_measure (by fun_prop) (aemeas_sol F Sg T P)]
  have hc : Continuous fun p : Ξ × EuclideanSpace ℝ K => 1 + ‖F.sol p.1 T p.2‖ ^ 2 :=
    continuous_const.add ((F.continuous_sol T).norm.pow 2)
  refine (int_bound F Sg P hT h4 1 (2 * F.κr T ^ 2)).mono' hc.aestronglyMeasurable (ae_of_all _ fun p => ?_)
  rw [Function.comp_apply, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  linarith [sol_sq F hT p.1 p.2]

end Law

variable {ΞL ΞR : Type*} [TopologicalSpace ΞL] [MeasurableSpace ΞL] [OpensMeasurableSpace ΞL]
  [SecondCountableTopology ΞL] [TopologicalSpace ΞR] [MeasurableSpace ΞR] [OpensMeasurableSpace ΞR]
  [SecondCountableTopology ΞR]

namespace PopProb

variable {S : Cols K} (P : PopProb S τ ΞL ΞR) (V : KP S)

/-- The fluctuation constant of observables. -/
noncomputable def KFb (Q : Consts ι κ) (d : ℝ) : ℝ := (4 * Q.α + P.G0 V) * Q.φ₁ ^ 2 * P.Mo V d

/-- The variance constant of the order parameters. -/
noncomputable def Vb (Q : Consts ι κ) (d : ℝ) : ℝ :=
  ((4 * Q.α + P.G0 V) * Q.φ₁ ^ 2 + (8 * (Fintype.card K : ℝ) ^ 2 * (1 + Q.α) * Q.π₀ ^ 2 +
      (4 * Q.α + P.G0 V) * (Q.c₃ ^ 2 * (Fintype.card K : ℝ) ^ 2 * Q.π₀ ^ 2 * (1 + Q.α⁻¹)))) * P.Mo V d

/-- The transfer constant of observables. -/
noncomputable def KOb (Q : Consts ι κ) (d : ℝ) : ℝ :=
  Est.Frozen.A1 (K := K) (Q := Q.base) * P.Mo V d + Real.sqrt (P.Mo V d) *
    ((Est.Frozen.B1 (Q := Q.base) + Est.Frozen.C1' (K := K) (Q := Q.base)) *
      (Cvar Q K (P.Vb V Q d) * ((1 + d) * Real.exp (P.Ko V Q d))))

section Congr

variable {ι' κ' : Type*} [Fintype ι'] [Fintype κ'] [DecidableEq ι'] [DecidableEq κ'] {Q : Consts ι κ}
  {Q' : Consts ι' κ'}

lemma base_congr (h : SameScalars Q Q') : SameScalars Q.base Q'.base :=
  ⟨rfl, h.hc₃, h.hc₄, h.hπ₀, h.hφ₁, h.hφ₂, h.hα⟩

lemma KFb_congr (h : SameScalars Q Q') (d : ℝ) : P.KFb V Q d = P.KFb V Q' d := by
  simp only [KFb, h.hα, h.hφ₁]

lemma Vb_congr (h : SameScalars Q Q') (d : ℝ) : P.Vb V Q d = P.Vb V Q' d := by
  simp only [Vb, h.hα, h.hφ₁, h.hπ₀, h.hc₃]

lemma Ko_eq (Q : Consts ι κ) (d : ℝ) :
    P.Ko V Q d = Kc Q.base K (P.Mo V d) (P.Mo V d) (Cvar Q K (P.Vb V Q d)) := rfl

/-- **The constants do not depend on `n`.** -/
lemma Ko_congr (h : SameScalars Q Q') (d : ℝ) : P.Ko V Q d = P.Ko V Q' d := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := consts_congr (K := K) (base_congr h)
  rw [Ko_eq, Ko_eq, P.Vb_congr V h, Cvar_congr h]
  simp only [Kc, h1, h2, h3, h4, h5, h6]

lemma KOb_congr (h : SameScalars Q Q') (d : ℝ) : P.KOb V Q d = P.KOb V Q' d := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := consts_congr (K := K) (base_congr h)
  simp only [KOb, h1, h3, h5, P.Vb_congr V h, Cvar_congr h, P.Ko_congr V h]

end Congr

/-- The side conditions on the constants. -/
structure QHyps (Q : Consts ι κ) : Prop where
  hα : Q.α = P.α
  h3 : Fintype.card τ * (P.C2 * 3) ≤ Q.c₃
  h4 : Fintype.card τ * (P.C3 * 4) ≤ Q.c₄
  hQ : RowData.QOk Q

/-- **Observables on the good events** (see the module docstring). -/
theorem fluct {Q : Consts ι κ} (H : P.QHyps Q) (hA : S.A.Nonempty) (hV : P.Φ V = V)
    {ξ : ι → ΞL} {ς : κ → ΞR} {d : ℝ} (hd : 0 ≤ d)
    (hL : Good P.FL P.PL V.QR (-V.χR) (d * Q.s⁻¹) ξ)
    (hR : Good P.FR P.PR (P.α • V.QL) (-(P.α • V.χL)) (d * Q.s⁻¹) ς)
    {o : Frozen.Obs (EuclideanSpace ℝ ((ι ⊕ κ) × K))} (O : Mask.OHyps Q o) {c : ℝ}
    (hc : |∫ g, o.Φ ((P.inst V ξ ς).core.X (θs 0 g)) ∂(gaussPi (NC ι κ K + 1)) - c| ≤ d * Q.s⁻¹)
    {t : ℝ} (ht : 0 < t) :
    gaussPi (NC ι κ K + 1) {g | (P.KOb V Q d + d + t) / Q.s ≤ |o.Φ ((P.inst V ξ ς).core.X (θs 1 g)) - c|} ≤
      ENNReal.ofReal (P.KFb V Q d / t ^ 2) := by
  have hr : (Fintype.card ι : ℝ) / (Fintype.card κ : ℝ) = P.α := by rw [← H.hα]; exact np_ratio Q
  have hsi : 0 ≤ Q.s⁻¹ := inv_nonneg.2 Q.s_pos.le
  have hs1 : Q.s⁻¹ ≤ 1 := inv_le_one_of_one_le₀ Q.s_one
  have hδd : d * Q.s⁻¹ ≤ d := mul_le_of_le_one_right hd hs1
  have hc0 : 0 ≤ P.c0 d := Real.sqrt_nonneg _
  have hf0 := P.gf0_le V H.hα ξ ς (hL.h0.trans hδd) (hR.h0.trans hδd)
  have hG : Mask.G0C (P.inst V ξ ς).coords = P.G0 V := by
    show fro V.QR + (Fintype.card ι : ℝ) / (Fintype.card κ : ℝ) * fro V.QL = _
    rw [hr]; rfl
  have hAc : (P.inst V ξ ς).Ac ≤ P.A0 V := by
    have h := (P.inst V ξ ς).norm_S0_le
    rw [hr] at h
    have h' : ‖(clm (P.inst V ξ ς).S0m : EuclideanSpace ℝ ((ι ⊕ κ) × K) →L[ℝ] _)‖ ≤
      ‖(mclm V.χR : EuclideanSpace ℝ K →L[ℝ] EuclideanSpace ℝ K)‖ +
      P.α * ‖(mclm V.χL : EuclideanSpace ℝ K →L[ℝ] EuclideanSpace ℝ K)‖ := h
    exact add_le_add_right h' _
  have hM : ∀ s ∈ Set.Icc (0:ℝ) 1, ∫ g, Mask.Wt (P.inst V ξ ς).core (θs s g) ^ 4
      ∂(gaussPi (NC ι κ K + 1)) ≤ P.Mo V d := fun s hs => by
    refine ((P.inst V ξ ς).moment Q hc0 hf0 hs).trans ?_
    rw [hG, H.hα]
    exact MProb.momC_mono (zero_le_one.trans (P.inst V ξ ς).one_le_Ac) hAc
  have hB := (P.inst V ξ ς).bhyps H.h3 H.h4 H.hQ
  have hO : ∀ s ∈ Set.Ioo (0:ℝ) 1, ‖Mask.βC (P.inst V ξ ς).coords s‖ + Q.s⁻¹ ≤
      ((1 + d) * Real.exp (P.Ko V Q d)) * Q.s⁻¹ := fun s hs => by
    have := P.order V H.hα H.h3 H.h4 H.hQ hA hV hd hL hR s (Set.Ioo_subset_Icc_self hs)
    linarith
  have e1 : Mask.KOC (P.inst V ξ ς).coords Q (P.Mo V d) ((1 + d) * Real.exp (P.Ko V Q d)) = P.KOb V Q d := by
    unfold Mask.KOC Mask.KΦC Mask.KΨC KOb Vb
    rw [hG]
  have e2 : Mask.KΦC (P.inst V ξ ς).coords Q * P.Mo V d = P.KFb V Q d := by
    unfold Mask.KΦC KFb
    rw [hG]
  have h := Mask.obsC_fluct hB (P.inst V ξ ς).g4 hM hO O ht
  rw [e1, e2] at h
  refine le_trans (measure_mono fun g hg => ?_) h
  simp only [Set.mem_setOf_eq] at hg ⊢
  have e3 : (P.KOb V Q d + d + t) / Q.s = (P.KOb V Q d + t) / Q.s + d * Q.s⁻¹ := by
    rw [div_eq_mul_inv, div_eq_mul_inv]; ring
  rw [e3] at hg
  have h3 := abs_sub_le (o.Φ ((P.inst V ξ ς).core.X (θs 1 g)))
    (∫ g, o.Φ ((P.inst V ξ ς).core.X (θs 0 g)) ∂(gaussPi (NC ι κ K + 1))) c
  linarith

/-! ### Row averages -/

section Mean

variable (ξ : ι → ΞL) (ς : κ → ΞR)

omit [OpensMeasurableSpace ΞL] [SecondCountableTopology ΞL] [OpensMeasurableSpace ΞR]
  [SecondCountableTopology ΞR] in
lemma mean_side {Ξ σ : Type*} [Fintype σ] [TopologicalSpace Ξ] [MeasurableSpace Ξ] [OpensMeasurableSpace Ξ]
    [SecondCountableTopology Ξ] {Y : Lay K} (F : RowFam Ξ Y τ) {Sg T : Matrix K K ℝ} (hT : SOk Y T)
    (x : σ → Ξ) (Q : MProb ι κ K τ) (e : σ → ι ⊕ κ) (hS : ∀ i, noiseCov (Q.ur (e i)) = Sg) (φ : RowFn K) :
    ∫ g, (Fintype.card σ : ℝ)⁻¹ * ∑ i, φ.φ (F.sol (x i) T (noiseMap (Q.ur (e i)) g))
      ∂(gaussPi (NC ι κ K + 1)) = (Fintype.card σ : ℝ)⁻¹ * ∑ i, barF F Sg T φ (x i) := by
  have hc : ∀ i, Continuous fun z => φ.φ (F.sol (x i) T z) := fun i =>
    cont_fix (f := fun x z => φ.φ (F.sol x T z)) (cont_φsol F T φ) (x i)
  have hi : ∀ i, Integrable (fun g => φ.φ (F.sol (x i) T (noiseMap (Q.ur (e i)) g)))
      (gaussPi (NC ι κ K + 1)) := fun i =>
    int_row Q (e i) (f := fun z => φ.φ (F.sol (x i) T z)) (hc i)
      (c₁ := (|φ.φ 0| + φ.h₁) + ((φ.h₁ + φ.h₂) * (2 * F.κr T ^ 2)) * g0sq F (x i))
      (c₂ := (φ.h₁ + φ.h₂) * (2 * F.κr T ^ 2)) fun z => by
        have := abs_φsol F hT φ (x i) z; linarith
  rw [integral_const_mul, integral_finsetSum _ fun i _ => hi i]
  congr 1
  exact sum_congr rfl fun i _ => law_row Q (e i) (hS i) (f := fun z => φ.φ (F.sol (x i) T z)) (hc i)

/-- The mean of an `L`-row average at `s = 0`. -/
lemma mean_L (φ : RowFn K) : ∫ g, (rowObs φ (wL (ι := ι) (κ := κ))).Φ ((P.inst V ξ ς).core.X (θs 0 g))
    ∂(gaussPi (NC ι κ K + 1)) = (Fintype.card ι : ℝ)⁻¹ * ∑ i, barF P.FL V.QR (-V.χR) φ (ξ i) := by
  have cL : ∀ i, noiseCov ((P.inst V ξ ς).ur (Sum.inl i)) = V.QR := fun i =>
    (P.inst V ξ ς).noiseCov_ur (Sum.inl i)
  rw [← mean_side P.FL V.sokL ξ (P.inst V ξ ς) Sum.inl cL φ]
  refine integral_congr_ae (ae_of_all _ fun g => ?_)
  show rΦ φ wL ((P.inst V ξ ς).core.X (θs 0 g)) = _
  rw [rΦ_wL]
  simp_rw [P.xL_eq V ξ ς]

/-- The mean of an `R`-row average at `s = 0`. -/
lemma mean_R (hα : (Fintype.card ι : ℝ) / (Fintype.card κ : ℝ) = P.α) (φ : RowFn K) :
    ∫ g, (rowObs φ (wR (ι := ι) (κ := κ))).Φ ((P.inst V ξ ς).core.X (θs 0 g))
      ∂(gaussPi (NC ι κ K + 1)) =
      (Fintype.card κ : ℝ)⁻¹ * ∑ j, barF P.FR (P.α • V.QL) (-(P.α • V.χL)) φ (ς j) := by
  have cR : ∀ j, noiseCov ((P.inst V ξ ς).ur (Sum.inr j)) = P.α • V.QL := fun j => by
    rw [← hα]; exact (P.inst V ξ ς).noiseCov_ur (Sum.inr j)
  rw [← mean_side P.FR (V.sokR P.α) ς (P.inst V ξ ς) Sum.inr cR φ]
  refine integral_congr_ae (ae_of_all _ fun g => ?_)
  show rΦ φ wR ((P.inst V ξ ς).core.X (θs 0 g)) = _
  rw [rΦ_wR]
  simp_rw [P.xR_eq V ξ ς hα]

end Mean

/-! ### Joint continuity -/

/-- **The stationary point is jointly continuous in the row inputs and the Gaussian variables.** -/
theorem continuous_X : Continuous fun q : ((ι → ΞL) × (κ → ΞR)) × (Fin (NC ι κ K + 1) → ℝ) =>
    (P.inst V q.1.1 q.1.2).core.X (θs 1 q.2) := by
  rcases isEmpty_or_nonempty ((ι → ΞL) × (κ → ΞR)) with h | ⟨⟨w⟩⟩
  · exact continuous_of_const fun x => (h.false x.1).elim
  set D := (P.inst V w.1 w.2).data with hD
  -- the gradient of `f` at a primal point
  have hgf : Continuous fun q : ((ι → ΞL) × (κ → ΞR)) × EuclideanSpace ℝ ((ι ⊕ κ) × K) =>
      (P.inst V q.1.1 q.1.2).base.gf ((S.glay ι κ).Pr q.2) := by
    have e : ∀ q : ((ι → ΞL) × (κ → ΞR)) × EuclideanSpace ℝ ((ι ⊕ κ) × K),
        (P.inst V q.1.1 q.1.2).base.gf ((S.glay ι κ).Pr q.2) =
          ∑ r, embL r (((P.inst V q.1.1 q.1.2).rw r).gr ((S.side r).Pr (rowL r q.2))) := fun q => by
      rw [← sum_embL_rowL ((P.inst V q.1.1 q.1.2).base.gf ((S.glay ι κ).Pr q.2))]
      refine sum_congr rfl fun r _ => ?_
      rw [RowBase.rowL_gf, S.rowL_Pr]; rfl
    simp_rw [e]
    refine continuous_finsetSum _ fun r _ => (embL r).continuous.comp ?_
    rcases r with i | j
    · exact Continuous.comp (g := fun p : ΞL × EuclideanSpace ℝ K => (P.FL.R p.1).gr (S.YL.Pr p.2))
        (f := fun q : ((ι → ΞL) × (κ → ΞR)) × EuclideanSpace ℝ ((ι ⊕ κ) × K) =>
          (q.1.1 i, rowL (Sum.inl i) q.2)) P.FL.cont_gr
        (((continuous_apply i).comp (continuous_fst.comp continuous_fst)).prodMk
          ((rowL (Sum.inl i)).continuous.comp continuous_snd))
    · exact Continuous.comp (g := fun p : ΞR × EuclideanSpace ℝ K => (P.FR.R p.1).gr (S.YR.Pr p.2))
        (f := fun q : ((ι → ΞL) × (κ → ΞR)) × EuclideanSpace ℝ ((ι ⊕ κ) × K) =>
          (q.1.2 j, rowL (Sum.inr j) q.2)) P.FR.cont_gr
        (((continuous_apply j).comp (continuous_snd.comp continuous_fst)).prodMk
          ((rowL (Sum.inr j)).continuous.comp continuous_snd))
  have hT : Continuous fun q : (((ι → ΞL) × (κ → ΞR)) × (Fin (NC ι κ K + 1) → ℝ)) ×
      EuclideanSpace ℝ ((ι ⊕ κ) × K) =>
      Tm (S.glay ι κ) (P.inst V q.1.1.1 q.1.1.2).data (θs 1 q.1.2) q.2 := by
    have e : ∀ q : (((ι → ΞL) × (κ → ΞR)) × (Fin (NC ι κ K + 1) → ℝ)) ×
        EuclideanSpace ℝ ((ι ⊕ κ) × K),
        Tm (S.glay ι κ) (P.inst V q.1.1.1 q.1.1.2).data (θs 1 q.1.2) q.2 =
        (S.glay ι κ).Pr q.2 - (S.glay ι κ).Js ((∑ c, q.1.2 c • D.M c ((S.glay ι κ).Pr q.2)) +
          (P.inst V q.1.1.1 q.1.1.2).base.gf ((S.glay ι κ).Pr q.2)) := fun q => by
      have e1 : (θs 1 q.1.2 : Frozen.Par (NC ι κ K)) = (1, 0, q.1.2) := by
        simp [Frozen.Core.thS, Frozen.Core.th]
      rw [Tm, e1]
      simp only [Frozen.Data.gradΩ, one_mul, zero_mul, zero_smul, sum_const_zero, add_zero, ne_eq,
        OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
      rfl
    simp_rw [e]
    have hx : Continuous fun q : (((ι → ΞL) × (κ → ΞR)) × (Fin (NC ι κ K + 1) → ℝ)) ×
        EuclideanSpace ℝ ((ι ⊕ κ) × K) => (S.glay ι κ).Pr q.2 := (S.glay ι κ).Pr.continuous.comp continuous_snd
    have hb : Continuous fun q : (((ι → ΞL) × (κ → ΞR)) × (Fin (NC ι κ K + 1) → ℝ)) ×
        EuclideanSpace ℝ ((ι ⊕ κ) × K) =>
        (P.inst V q.1.1.1 q.1.1.2).base.gf ((S.glay ι κ).Pr q.2) :=
      Continuous.comp (g := fun q : ((ι → ΞL) × (κ → ΞR)) × EuclideanSpace ℝ ((ι ⊕ κ) × K) =>
        (P.inst V q.1.1 q.1.2).base.gf ((S.glay ι κ).Pr q.2))
        (f := fun q : (((ι → ΞL) × (κ → ΞR)) × (Fin (NC ι κ K + 1) → ℝ)) ×
          EuclideanSpace ℝ ((ι ⊕ κ) × K) => (q.1.1, q.2)) hgf
        ((continuous_fst.comp continuous_fst).prodMk continuous_snd)
    have hs : Continuous fun q : (((ι → ΞL) × (κ → ΞR)) × (Fin (NC ι κ K + 1) → ℝ)) ×
        EuclideanSpace ℝ ((ι ⊕ κ) × K) => ∑ c, q.1.2 c • D.M c ((S.glay ι κ).Pr q.2) :=
      continuous_finsetSum _ fun c _ =>
        ((continuous_apply c).comp (continuous_snd.comp continuous_fst)).smul ((D.M c).continuous.comp hx)
    exact hx.sub ((S.glay ι κ).Js.continuous.comp (hs.add hb))
  exact continuous_iter_of (T := fun q : ((ι → ΞL) × (κ → ΞR)) × (Fin (NC ι κ K + 1) → ℝ) =>
    Tm (S.glay ι κ) (P.inst V q.1.1 q.1.2).data (θs 1 q.2)) hT (S.glay ι κ).m

/-! ### Random row inputs -/

/-- The joint law of the row inputs and the Gaussian variables. -/
noncomputable abbrev PJ (ι κ : Type*) [Fintype ι] [Fintype κ] :
    Measure (((ι → ΞL) × (κ → ΞR)) × (Fin (NC ι κ K + 1) → ℝ)) :=
  ((Measure.pi fun _ : ι => P.PL).prod (Measure.pi fun _ : κ => P.PR)).prod (gaussPi (NC ι κ K + 1))

instance PJ_prob : IsProbabilityMeasure (P.PJ ι κ) := by
  have := P.pL
  have := P.pR
  infer_instance

/-- The probability of the bad row inputs. -/
noncomputable def errG (d : ℝ) : ENNReal :=
  ENNReal.ofReal (vG P.FL P.PL V.QR (-V.χR) / d ^ 2) +
    ENNReal.ofReal (P.α * vG P.FR P.PR (P.α • V.QL) (-(P.α • V.χL)) / d ^ 2)

/-- The good row inputs. -/
def GoodS (Q : Consts ι κ) (d : ℝ) (w : (ι → ΞL) × (κ → ΞR)) : Prop :=
  Good P.FL P.PL V.QR (-V.χR) (d * Q.s⁻¹) w.1 ∧
    Good P.FR P.PR (P.α • V.QL) (-(P.α • V.χL)) (d * Q.s⁻¹) w.2

lemma prod_fst_le {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] (μ : Measure Ω₁) (ν : Measure Ω₂)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (A : Set Ω₁) : (μ.prod ν) {w | w.1 ∈ A} ≤ μ A := by
  have e : {w : Ω₁ × Ω₂ | w.1 ∈ A} = A ×ˢ Set.univ := by ext; simp
  rw [e, Measure.prod_prod, measure_univ, mul_one]

lemma prod_snd_le {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] (μ : Measure Ω₁) (ν : Measure Ω₂)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (A : Set Ω₂) : (μ.prod ν) {w | w.2 ∈ A} ≤ ν A := by
  have e : {w : Ω₁ × Ω₂ | w.2 ∈ A} = Set.univ ×ˢ A := by ext; simp
  rw [e, Measure.prod_prod, measure_univ, one_mul]

variable [Nonempty ι] [Nonempty κ]

/-- **The bad row inputs have probability at most `errG d = O(1/d²)`.** -/
theorem goodS_prob (Q : Consts ι κ) (hα : Q.α = P.α) (mL : MemLp (g0sq P.FL) 2 P.PL) (mR : MemLp (g0sq P.FR) 2 P.PR)
    {d : ℝ} (hd : 0 < d) :
    ((Measure.pi fun _ : ι => P.PL).prod (Measure.pi fun _ : κ => P.PR)) {w | ¬ P.GoodS V Q d w} ≤
      P.errG V d := by
  have := P.pL
  have := P.pR
  have hn := nR_pos Q
  have hp := pR_pos Q
  have hQα := Q.hα
  have hδ := mul_pos hd (inv_pos.2 Q.s_pos)
  have h1 := good_prob (σ := ι) P.FL P.PL V.QR V.sokL mL hδ
  have h2 := good_prob (σ := κ) P.FR P.PR (P.α • V.QL) (V.sokR P.α) mR hδ
  have e1 : (Fintype.card ι : ℝ) * (d * Q.s⁻¹) ^ 2 = d ^ 2 := by
    rw [mul_pow, sq_s_inv]; field_simp
  have e2 : (Fintype.card κ : ℝ) * (d * Q.s⁻¹) ^ 2 = d ^ 2 / P.α := by
    rw [mul_pow, sq_s_inv, ← hα, ← np_ratio Q]; field_simp
  rw [e1] at h1
  rw [e2] at h2
  have e3 : ∀ v : ℝ, v / (d ^ 2 / P.α) = P.α * v / d ^ 2 := fun v => by
    rw [← hα]; field_simp
  rw [e3] at h2
  have hsub : {w : (ι → ΞL) × (κ → ΞR) | ¬ P.GoodS V Q d w} ⊆
      {w | w.1 ∈ {ξ : ι → ΞL | ¬ Good P.FL P.PL V.QR (-V.χR) (d * Q.s⁻¹) ξ}} ∪
      {w | w.2 ∈ {ς : κ → ΞR | ¬ Good P.FR P.PR (P.α • V.QL) (-(P.α • V.χL)) (d * Q.s⁻¹) ς}} := by
    intro w hw
    by_contra h
    simp only [Set.mem_union, Set.mem_setOf_eq, not_or, not_not] at h
    exact hw h
  exact (measure_mono hsub).trans ((measure_union_le _ _).trans
    (add_le_add ((prod_fst_le _ _ _).trans h1) ((prod_snd_le _ _ _).trans h2)))

/-- The observable bound for random row inputs: `c` is close to the mean at `s = 0` for `w` outside of `B`. -/
theorem joint_obs {Q : Consts ι κ} (H : P.QHyps Q) (hA : S.A.Nonempty) (hV : P.Φ V = V)
    (mL : MemLp (g0sq P.FL) 2 P.PL) (mR : MemLp (g0sq P.FR) 2 P.PR) {d : ℝ} (hd : 0 < d)
    {o : Frozen.Obs (EuclideanSpace ℝ ((ι ⊕ κ) × K))} (ho : Continuous o.Φ) (O : Mask.OHyps Q o) {c : ℝ}
    (B : Set ((ι → ΞL) × (κ → ΞR))) {b : ENNReal}
    (hB : ((Measure.pi fun _ : ι => P.PL).prod (Measure.pi fun _ : κ => P.PR)) B ≤ b)
    (hc : ∀ w ∉ B, |∫ g, o.Φ ((P.inst V w.1 w.2).core.X (θs 0 g)) ∂(gaussPi (NC ι κ K + 1)) - c| ≤ d * Q.s⁻¹)
    {t : ℝ} (ht : 0 < t) :
    P.PJ ι κ {q | (P.KOb V Q d + d + t) / Q.s ≤ |o.Φ ((P.inst V q.1.1 q.1.2).core.X (θs 1 q.2)) - c|} ≤
      (P.errG V d + b) + ENNReal.ofReal (P.KFb V Q d / t ^ 2) := by
  have := P.pL
  have := P.pR
  have hm : MeasurableSet {q : ((ι → ΞL) × (κ → ΞR)) × (Fin (NC ι κ K + 1) → ℝ) |
      (P.KOb V Q d + d + t) / Q.s ≤ |o.Φ ((P.inst V q.1.1 q.1.2).core.X (θs 1 q.2)) - c|} :=
    measurableSet_le measurable_const (((ho.comp (P.continuous_X V)).sub continuous_const).abs).measurable
  refine (prod_le_of_sections _ (gaussPi (NC ι κ K + 1)) hm {w | P.GoodS V Q d w ∧ w ∉ B}
    (ε := ENNReal.ofReal (P.KFb V Q d / t ^ 2)) fun w hw => ?_).trans ?_
  · exact P.fluct V H hA hV hd.le hw.1.1 hw.1.2 O (hc w hw.2) ht
  · refine add_le_add ?_ le_rfl
    have hsub : {w : (ι → ΞL) × (κ → ΞR) | P.GoodS V Q d w ∧ w ∉ B}ᶜ ⊆ {w | ¬ P.GoodS V Q d w} ∪ B := by
      intro w hw
      by_contra h
      simp only [Set.mem_union, Set.mem_setOf_eq, not_or, not_not] at h
      exact hw h
    exact (measure_mono hsub).trans ((measure_union_le _ _).trans
      (add_le_add (P.goodS_prob V Q H.hα mL mR hd) hB))

/-- **`cor:rowlaw` for an MSR action, `L`-rows, with random row inputs.** -/
theorem joint_L {Q : Consts ι κ} (H : P.QHyps Q) (hA : S.A.Nonempty) (hV : P.Φ V = V)
    (mL : MemLp (g0sq P.FL) 2 P.PL) (mR : MemLp (g0sq P.FR) 2 P.PR) {d : ℝ} (hd : 0 < d)
    (φ : RowFn K) (hF1 : Real.sqrt 2 * φ.h₁ ≤ Q.φ₁) (hF2 : Real.sqrt 2 * φ.h₂ ≤ Q.φ₁) (hF3 : φ.h₂ ≤ Q.φ₂)
    {t : ℝ} (ht : 0 < t) :
    P.PJ ι κ {q | (P.KOb V Q d + d + t) / Q.s ≤ |(Fintype.card ι : ℝ)⁻¹ * ∑ i,
        φ.φ (rowL (Sum.inl i) ((P.inst V q.1.1 q.1.2).core.X (θs 1 q.2))) -
          ∫ y, φ.φ y ∂(lawF P.FL V.QR (-V.χR) P.PL)|} ≤
      (P.errG V d + ENNReal.ofReal (variance (barF P.FL V.QR (-V.χR) φ) P.PL / d ^ 2)) +
        ENNReal.ofReal (P.KFb V Q d / t ^ 2) := by
  have := P.pL
  have := P.pR
  have hn := nR_pos Q
  have hδ := mul_pos hd (inv_pos.2 Q.s_pos)
  rw [integral_lawF P.FL V.QR P.PL V.sokL mL φ]
  have hl := lln_cheb (τ := ι) P.PL (memLp_barF P.FL V.QR P.PL V.sokL mL φ) hδ
  have e1 : (Fintype.card ι : ℝ) * (d * Q.s⁻¹) ^ 2 = d ^ 2 := by
    rw [mul_pow, sq_s_inv]; field_simp
  rw [e1] at hl
  have h := P.joint_obs V H hA hV mL mR hd (o := rowObs φ (wL (ι := ι) (κ := κ)))
    (c := ∫ x, barF P.FL V.QR (-V.χR) φ x ∂P.PL)
    (continuous_iff_continuousAt.2 fun z => ((rowObs φ wL).hΦ z).continuousAt) (Mask.ohyps_L Q φ hF1 hF2 hF3)
    _ ((prod_fst_le (Measure.pi fun _ : ι => P.PL) (Measure.pi fun _ : κ => P.PR) _).trans hl)
    (fun w hw => by
      rw [P.mean_L V w.1 w.2 φ]
      exact (not_le.1 hw).le) ht
  simpa only [rowObs, rΦ_wL] using h

/-- **`cor:rowlaw` for an MSR action, `R`-rows, with random row inputs.** -/
theorem joint_R {Q : Consts ι κ} (H : P.QHyps Q) (hA : S.A.Nonempty) (hV : P.Φ V = V)
    (mL : MemLp (g0sq P.FL) 2 P.PL) (mR : MemLp (g0sq P.FR) 2 P.PR) {d : ℝ} (hd : 0 < d)
    (φ : RowFn K) (hF1 : Real.sqrt 2 * Real.sqrt Q.α * φ.h₁ ≤ Q.φ₁)
    (hF2 : Real.sqrt 2 * Q.α * φ.h₂ ≤ Q.φ₁) (hF3 : Q.α * φ.h₂ ≤ Q.φ₂) {t : ℝ} (ht : 0 < t) :
    P.PJ ι κ {q | (P.KOb V Q d + d + t) / Q.s ≤ |(Fintype.card κ : ℝ)⁻¹ * ∑ j,
        φ.φ (rowL (Sum.inr j) ((P.inst V q.1.1 q.1.2).core.X (θs 1 q.2))) -
          ∫ y, φ.φ y ∂(lawF P.FR (P.α • V.QL) (-(P.α • V.χL)) P.PR)|} ≤
      (P.errG V d + ENNReal.ofReal
        (P.α * variance (barF P.FR (P.α • V.QL) (-(P.α • V.χL)) φ) P.PR / d ^ 2)) +
        ENNReal.ofReal (P.KFb V Q d / t ^ 2) := by
  have := P.pL
  have := P.pR
  have hn := nR_pos Q
  have hp := pR_pos Q
  have hQα := Q.hα
  have hr : (Fintype.card ι : ℝ) / (Fintype.card κ : ℝ) = P.α := by rw [← H.hα]; exact np_ratio Q
  have hδ := mul_pos hd (inv_pos.2 Q.s_pos)
  rw [integral_lawF P.FR (P.α • V.QL) P.PR (V.sokR P.α) mR φ]
  have hl := lln_cheb (τ := κ) P.PR (memLp_barF P.FR (P.α • V.QL) P.PR (V.sokR P.α) mR φ) hδ
  have e2 : (Fintype.card κ : ℝ) * (d * Q.s⁻¹) ^ 2 = d ^ 2 / P.α := by
    rw [mul_pow, sq_s_inv, ← H.hα, ← np_ratio Q]; field_simp
  have e3 : ∀ v : ℝ, v / (d ^ 2 / P.α) = P.α * v / d ^ 2 := fun v => by
    rw [← H.hα]; field_simp
  rw [e2, e3] at hl
  have h := P.joint_obs V H hA hV mL mR hd (o := rowObs φ (wR (ι := ι) (κ := κ)))
    (c := ∫ x, barF P.FR (P.α • V.QL) (-(P.α • V.χL)) φ x ∂P.PR)
    (continuous_iff_continuousAt.2 fun z => ((rowObs φ wR).hΦ z).continuousAt) (Mask.ohyps_R Q φ hF1 hF2 hF3)
    _ ((prod_snd_le (Measure.pi fun _ : ι => P.PL) (Measure.pi fun _ : κ => P.PR) _).trans hl)
    (fun w hw => by
      rw [P.mean_R V w.1 w.2 hr φ]
      exact (not_le.1 hw).le) ht
  simpa only [rowObs, rΦ_wR] using h

end PopProb

end FrozenCGMT.MSR
