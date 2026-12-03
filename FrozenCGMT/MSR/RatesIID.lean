/-
**`thm:nonconvex` / `thm:sgd`, `thm:obs-w2`(iii): annealed rates for every `s ∈ [0, 1]`.**

Lifts the quenched rates on good row inputs (`MSR/RatesW2`, `Mask/RatesW2`) to the annealed mean
error over the i.i.d. row inputs and `X` jointly, against the decoupled limit law, at every
`s ∈ [0, 1]`, using the `E₁` good-event + `1_T |Δ| ≤ √n 1_T + |Δ|² / (4 √n)` reduction
(as in `W2/RatesIID2` and `MSR/ObsAnn`):

* `EFam2_eq`: `Mask.EFam2` is affine in `E_b`.
* `PopProb.joint_gen_L_s`, `PopProb.joint_gen_R_s`: general annealed reduction at any `s ∈ [0, 1]`
  for `Φ(ξ, a)` continuous in `a`, measurable in `ξ`, with `|Φ(ξ, a)| ≤ A(ξ) + B‖a‖²` (`A ∈ L²`).
* `PopProb.joint_fam_L_s`, `PopProb.joint_fam_R_s`: `O(n^{-1/2})` annealed rate for `C²` families
  `φ(ξ, ·)` at every `s ∈ [0, 1]`.
* `PopProb.joint_plip_L_s`, `PopProb.joint_plip_R_s`: `O(n^{-1/4})` annealed rate for
  pseudo-Lipschitz families `Φ(ξ, ·)` at every `s ∈ [0, 1]` (applying directly to
  `GDPop.pop` for `thm:nonconvex` and `SGDPop.pop` for `thm:sgd`).
-/
import FrozenCGMT.MSR.ObsAnn
import FrozenCGMT.MSR.RatesW2
import FrozenCGMT.W2.RatesIID2

open Matrix Finset RealInnerProductSpace FrozenCGMT.Gauss MeasureTheory WithLp ProbabilityTheory
open FrozenCGMT.Bridge
open FrozenCGMT.Est (fro Consts vn)

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000

namespace FrozenCGMT.MSR

variable {ι κ K τ : Type*} [Fintype ι] [Fintype κ] [Fintype K] [Fintype τ]
  [DecidableEq ι] [DecidableEq κ] [DecidableEq K]

local notation "nR" => (Fintype.card ι : ℝ)
local notation "pR" => (Fintype.card κ : ℝ)
local notation "kR" => (Fintype.card K : ℝ)
local notation "θs" => Frozen.Core.thS
local notation "EK" => EuclideanSpace ℝ K

/-! ### `Mask.EFam2` is affine in `E_b` -/

/-- The shifted observable record used inside `Mask.EFam2`. -/
private noncomputable def wObsShift (Q : Consts ι κ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : Consts ι κ :=
  wObs Q (Q.φ₁ + a) (Q.φ₂ + b) (add_nonneg Q.hφ₁ ha) (add_nonneg Q.hφ₂ hb)

/-- Constant part of `Mask.EFam2` in `E_b`. -/
noncomputable def EFam0 (Q : Consts ι κ) (K : Type*) [Fintype K] [DecidableEq K]
    (G M : ℝ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : ℝ :=
  Est.Frozen.A1 (K := K) (Q := (wObsShift Q ha hb).base) * M +
    2 * Real.sqrt ((4 * Q.α + G) * (wObsShift Q ha hb).φ₁ ^ 2 * M)

/-- Slope of `Mask.EFam2` in `E_b`. -/
noncomputable def EFam1 (Q : Consts ι κ) (K : Type*) [Fintype K] [DecidableEq K]
    (V M : ℝ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : ℝ :=
  Real.sqrt M * ((Est.Frozen.B1 (Q := (wObsShift Q ha hb).base) +
    Est.Frozen.C1' (K := K) (Q := (wObsShift Q ha hb).base)) * Cvar Q K V)

lemma EFam0_nonneg (Q : Consts ι κ) {G M a b : ℝ} (hM : 0 ≤ M) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    0 ≤ EFam0 Q K G M ha hb := by
  obtain ⟨a1, -, -, -, -, -⟩ := Est.Frozen.consts_nonneg (K := K) (Q := (wObsShift Q ha hb).base)
  unfold EFam0; positivity

lemma EFam1_nonneg (Q : Consts ι κ) {V M a b : ℝ} (hV : 0 ≤ V) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    0 ≤ EFam1 Q K V M ha hb := by
  obtain ⟨-, b1, c1, -, -, -⟩ := Est.Frozen.consts_nonneg (K := K) (Q := (wObsShift Q ha hb).base)
  have hCv : 0 ≤ Cvar Q K V := by unfold Cvar; positivity
  unfold EFam1; positivity

lemma EFam2_eq (Q : Consts ι κ) {G V M Eb a b : ℝ} (hV : 0 ≤ V) (hM : 0 ≤ M) (hEb : 0 ≤ Eb)
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Mask.EFam2 Q K G V M Eb ha hb = EFam0 Q K G M ha hb + EFam1 Q K V M ha hb * Eb := by
  obtain ⟨a1, b1, c1, -, -, -⟩ := Est.Frozen.consts_nonneg (K := K) (Q := (wObsShift Q ha hb).base)
  have hCv : 0 ≤ Cvar Q K V := by unfold Cvar; positivity
  have hKT : 0 ≤ Mask.KT2 Q (wObsShift Q ha hb) K V M Eb := by
    unfold Mask.KT2; positivity
  unfold Mask.EFam2 Mask.KM2
  change max (Mask.KT2 Q (wObsShift Q ha hb) K V M Eb) 0 +
      2 * Real.sqrt ((4 * Q.α + G) * (wObsShift Q ha hb).φ₁ ^ 2 * M) = _
  rw [max_eq_left hKT]
  unfold Mask.KT2 EFam0 EFam1
  ring

/-! ### Annealed reduction for `PopProb` at any `s ∈ [0, 1]` -/

section PopProbRates

variable {ΞL ΞR : Type*} [TopologicalSpace ΞL] [MeasurableSpace ΞL] [OpensMeasurableSpace ΞL]
  [SecondCountableTopology ΞL] [TopologicalSpace ΞR] [MeasurableSpace ΞR] [OpensMeasurableSpace ΞR]
  [SecondCountableTopology ΞR]

namespace PopProb

variable {S : Cols K} (P : PopProb S τ ΞL ΞR) (V : KP S)

/-- Decoupled `L`-row expectation `ξ ↦ E_z Φ(ξ, ℓ*(ξ, z))`. -/
noncomputable def PhiL_msr (Φ : ΞL → EK → ℝ) (ξ : ΞL) : ℝ :=
  ∫ z, Φ ξ (P.FL.sol ξ (-V.χR) z) ∂(multivariateGaussian 0 V.QR)

/-- Decoupled `R`-row expectation `ς ↦ E_z Φ(ς, ρ*(ς, z))`. -/
noncomputable def PhiR_msr (Φ : ΞR → EK → ℝ) (ς : ΞR) : ℝ :=
  ∫ z, Φ ς (P.FR.sol ς (-(P.α • V.χL)) z) ∂(multivariateGaussian 0 (P.α • V.QL))

/-- Bound on `∫ w, P.Mw V 0 w ∂μW` (independent of `n`, requiring only `g0sq^4` integrable). -/
noncomputable def MG_msr (Q : Consts ι κ) : ℝ :=
  P.aM V 0 + bM 0 * 2 ^ 4 * (∫ ξ, g0sq P.FL ξ ^ 4 ∂P.PL + Q.α⁻¹ ^ 4 * ∫ ς, g0sq P.FR ς ^ 4 ∂P.PR)

/-- Average of `Ebw` over `w`: `(vS_L + √α vS_R + 1) * (e^{Ko 1} + 1)`. -/
noncomputable def Eb_mean (Q : Consts ι κ) : ℝ :=
  (vS P.FL P.PL V.QR (-V.χR) + Real.sqrt Q.α * vS P.FR P.PR (P.α • V.QL) (-(P.α • V.χL)) + 1) *
    (Real.exp (P.Ko V Q 1) + 1)

lemma Eb_mean_nonneg (Q : Consts ι κ) : 0 ≤ P.Eb_mean V Q := by
  have h1 : 0 ≤ vS P.FL P.PL V.QR (-V.χR) := by
    unfold vS; exact add_nonneg (sum_nonneg fun _ _ => by positivity) (Real.sqrt_nonneg _)
  have h2 : 0 ≤ vS P.FR P.PR (P.α • V.QL) (-(P.α • V.χL)) := by
    unfold vS; exact add_nonneg (sum_nonneg fun _ _ => by positivity) (Real.sqrt_nonneg _)
  have h3 := Real.exp_pos (P.Ko V Q 1)
  unfold Eb_mean; positivity

private lemma Mo_nonneg [Nonempty ι] [Nonempty κ] {Q : Consts ι κ} (H : P.QHyps Q) (d : ℝ) :
    0 ≤ P.Mo V d := by
  have := P.pL; have := P.pR
  obtain ⟨x⟩ : Nonempty ΞL := P.PL.nonempty_of_neZero
  obtain ⟨y⟩ : Nonempty ΞR := P.PR.nonempty_of_neZero
  have hA : 0 ≤ P.A0 V := zero_le_one.trans ((P.inst (ι := ι) (κ := κ) V (fun _ => x) (fun _ => y)).one_le_Ac.trans
    (P.Ac_le V H.hα (fun _ => x) (fun _ => y)))
  have hα : 0 < P.α := H.hα ▸ Q.hα
  have hG : 0 ≤ P.G0 V := by
    unfold PopProb.G0
    have := Est.fro_nonneg V.QR; have := Est.fro_nonneg V.QL; positivity
  have hc : 0 ≤ P.c0 d := Real.sqrt_nonneg _
  unfold PopProb.Mo momC
  have hgm1 := Gauss.gm_nonneg (qe S.YL.m)
  have hgm4 := Gauss.gm_nonneg 4
  have hk : (0 : ℝ) ≤ (Fintype.card K : ℝ) := Nat.cast_nonneg _
  have h1 : (0 : ℝ) ≤ 1 + P.c0 d := by linarith
  have h2 : (0 : ℝ) ≤ Real.sqrt (P.G0 V) := Real.sqrt_nonneg _
  have h3 : (0 : ℝ) ≤ (1 + (1 + P.α⁻¹) * (Fintype.card K : ℝ)) ^ 4 * Gauss.gm 4 := by positivity
  have h4 : (0 : ℝ) ≤ P.α ^ qe S.YL.m + 1 := by positivity
  positivity

private lemma Vb_nonneg [Nonempty ι] [Nonempty κ] {Q : Consts ι κ} (H : P.QHyps Q) (d : ℝ) :
    0 ≤ P.Vb V Q d := by
  have hα : 0 < P.α := H.hα ▸ Q.hα
  have hG : 0 ≤ P.G0 V := by
    unfold PopProb.G0
    have := Est.fro_nonneg V.QR; have := Est.fro_nonneg V.QL; positivity
  have hM := P.Mo_nonneg V H d
  unfold PopProb.Vb
  have h1 : 0 ≤ Q.α := Q.hα.le
  have h2 : 0 ≤ Q.π₀ := Q.hπ₀
  have h3 : 0 ≤ Q.φ₁ := Q.hφ₁
  have h4 : 0 ≤ Q.c₃ := Q.hc₃
  positivity

/-- `∫ w, P.Ebw V Q w ∂μW ≤ P.Eb_mean V Q`. -/
lemma Ebw_integral_le [Nonempty ι] [Nonempty κ] {Q : Consts ι κ} (H : P.QHyps Q)
    (mL : MemLp (g0sq P.FL) 2 P.PL) (mR : MemLp (g0sq P.FR) 2 P.PR) :
    Integrable (P.Ebw V Q) ((Measure.pi fun _ : ι => P.PL).prod (Measure.pi fun _ : κ => P.PR)) ∧
    ∫ w, P.Ebw V Q w ∂((Measure.pi fun _ : ι => P.PL).prod (Measure.pi fun _ : κ => P.PR)) ≤
      P.Eb_mean V Q := by
  have := P.pL; have := P.pR
  have hn := nR_pos Q; have hp := pR_pos Q; have hα := Q.hα; have hs0 := Q.s_pos
  set μL := Measure.pi fun _ : ι => P.PL
  set μR := Measure.pi fun _ : κ => P.PR
  set μW := μL.prod μR
  obtain ⟨dL, dL'⟩ := int_devSum (σ := ι) P.FL P.PL V.QR (-V.χR) V.sokL mL
  obtain ⟨dR, dR'⟩ := int_devSum (σ := κ) P.FR P.PR (P.α • V.QL) (-(P.α • V.χL)) (V.sokR P.α) mR
  obtain ⟨k1, k1'⟩ := int_comp_eval_fst μL μR dL
  obtain ⟨k2, k2'⟩ := int_comp_eval_snd μL μR dR
  have hδi : Integrable (P.δw V) μW := k1.add k2
  set vsum := vS P.FL P.PL V.QR (-V.χR) + Real.sqrt Q.α * vS P.FR P.PR (P.α • V.QL) (-(P.α • V.χL))
  have hδ : ∫ w, P.δw V w ∂μW ≤ vsum * Q.s⁻¹ := by
    have e : ∫ w, P.δw V w ∂μW = ∫ w, devSum P.FL P.PL V.QR (-V.χR) w.1 ∂μW +
        ∫ w, devSum P.FR P.PR (P.α • V.QL) (-(P.α • V.χL)) w.2 ∂μW := integral_add k1 k2
    rw [e, k1', k2']
    have hsn : (Real.sqrt nR)⁻¹ = Q.s⁻¹ := rfl
    have hsp : (Real.sqrt pR)⁻¹ = Real.sqrt Q.α * Q.s⁻¹ := by
      have : pR = nR / Q.α := by rw [← np_ratio Q]; field_simp
      rw [this, Real.sqrt_div' _ hα.le, inv_div, div_eq_mul_inv]; rfl
    have a1 : vS P.FL P.PL V.QR (-V.χR) / Real.sqrt nR = vS P.FL P.PL V.QR (-V.χR) * Q.s⁻¹ := by
      rw [div_eq_mul_inv, hsn]
    have a2 : vS P.FR P.PR (P.α • V.QL) (-(P.α • V.χL)) / Real.sqrt pR =
        Real.sqrt Q.α * vS P.FR P.PR (P.α • V.QL) (-(P.α • V.χL)) * Q.s⁻¹ := by
      rw [div_eq_mul_inv, hsp]; ring
    have d1 := dL'.trans_eq a1
    have d2 := dR'.trans_eq a2
    simp only [vsum]; linarith
  have heq : P.Ebw V Q = fun w => (Real.exp (P.Ko V Q 1) + 1) * (Q.s * P.δw V w) +
      (Real.exp (P.Ko V Q 1) + 1) := by
    ext w; unfold Ebw; ring
  have hint : Integrable (P.Ebw V Q) μW := by
    rw [heq]; exact ((hδi.const_mul Q.s).const_mul _).add (integrable_const _)
  refine ⟨hint, ?_⟩
  rw [heq, integral_add ((hδi.const_mul Q.s).const_mul _) (integrable_const _),
    MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul, integral_const,
    probReal_univ, one_smul]
  have h1 : Q.s * ∫ w, P.δw V w ∂μW ≤ vsum := by
    calc Q.s * ∫ w, P.δw V w ∂μW ≤ Q.s * (vsum * Q.s⁻¹) := mul_le_mul_of_nonneg_left hδ hs0.le
      _ = vsum := by field_simp [hs0.ne']
  have hexp : 0 ≤ Real.exp (P.Ko V Q 1) + 1 := by linarith [Real.exp_pos (P.Ko V Q 1)]
  unfold Eb_mean
  have h2 := mul_le_mul_of_nonneg_left h1 hexp
  linarith

/-- Helper: `n⁻¹ ∑_i ‖ℓ_i(z)‖² ≤ Wt²` and `p⁻¹ ∑_j ‖ρ_j(z)‖² ≤ α Wt²`. -/
private lemma rowL_sq_le_Wt (Q : Consts ι κ) (w : (ι → ΞL) × (κ → ΞR)) (s : ℝ) (g : Fin (NC ι κ K + 1) → ℝ) :
    nR⁻¹ * ∑ i : ι, ‖rowL (Sum.inl i) ((P.inst V w.1 w.2).core.X (θs s g))‖ ^ 2 ≤
      Mask.Wt (P.inst V w.1 w.2).core (θs s g) ^ 2 := by
  have hs0 := Q.s_pos
  have h1 : nR⁻¹ * ∑ i : ι, ‖rowL (Sum.inl i) ((P.inst V w.1 w.2).core.X (θs s g))‖ ^ 2 ≤
      (1 + ‖(P.inst V w.1 w.2).core.X (θs s g)‖ / Q.s) ^ 2 :=
    rowsL_sq_le Q ((P.inst V w.1 w.2).core.X (θs s g))
  have h4 : 1 + ‖(P.inst V w.1 w.2).core.X (θs s g)‖ / Q.s ≤
      Mask.Wt (P.inst V w.1 w.2).core (θs s g) := by
    have hκ : 1 ≤ (P.inst V w.1 w.2).core.κb (θs s g) := (P.inst V w.1 w.2).one_le_κb _
    have hZ0 : 0 ≤ 1 + ‖(P.inst V w.1 w.2).core.X (θs s g)‖ / Q.s := by positivity
    show _ ≤ (P.inst V w.1 w.2).core.κb (θs s g) ^ 5 * (1 + ‖(P.inst V w.1 w.2).core.X (θs s g)‖ / Q.s)
    nlinarith [one_le_pow₀ (n := 5) hκ]
  exact h1.trans (pow_le_pow_left₀ (by positivity) h4 2)

private lemma rowR_sq_le_Wt (Q : Consts ι κ) (w : (ι → ΞL) × (κ → ΞR)) (s : ℝ) (g : Fin (NC ι κ K + 1) → ℝ) :
    pR⁻¹ * ∑ j : κ, ‖rowL (Sum.inr j) ((P.inst V w.1 w.2).core.X (θs s g))‖ ^ 2 ≤
      Q.α * Mask.Wt (P.inst V w.1 w.2).core (θs s g) ^ 2 := by
  have hs0 := Q.s_pos
  have h1 : pR⁻¹ * ∑ j : κ, ‖rowL (Sum.inr j) ((P.inst V w.1 w.2).core.X (θs s g))‖ ^ 2 ≤
      Q.α * (1 + ‖(P.inst V w.1 w.2).core.X (θs s g)‖ / Q.s) ^ 2 :=
    rowsR_sq_le Q ((P.inst V w.1 w.2).core.X (θs s g))
  have h4 : 1 + ‖(P.inst V w.1 w.2).core.X (θs s g)‖ / Q.s ≤
      Mask.Wt (P.inst V w.1 w.2).core (θs s g) := by
    have hκ : 1 ≤ (P.inst V w.1 w.2).core.κb (θs s g) := (P.inst V w.1 w.2).one_le_κb _
    have hZ0 : 0 ≤ 1 + ‖(P.inst V w.1 w.2).core.X (θs s g)‖ / Q.s := by positivity
    show _ ≤ (P.inst V w.1 w.2).core.κb (θs s g) ^ 5 * (1 + ‖(P.inst V w.1 w.2).core.X (θs s g)‖ / Q.s)
    nlinarith [one_le_pow₀ (n := 5) hκ]
  exact h1.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h4 2) Q.hα.le)

/-- `E_g[Wt²] ≤ √(P.Mw V 0 w)`. -/
private lemma Wt2_int_le {Q : Consts ι κ} (H : P.QHyps Q) (w : (ι → ΞL) × (κ → ΞR))
    {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) :
    ∫ g, Mask.Wt (P.inst V w.1 w.2).core (θs s g) ^ 2 ∂(gaussPi (NC ι κ K + 1)) ≤
      Real.sqrt (P.Mw V 0 w) := by
  set γ := gaussPi (NC ι κ K + 1)
  have hiW2 : Integrable (fun g => Mask.Wt (P.inst V w.1 w.2).core (θs s g) ^ 2) γ :=
    (Mask.pg_Wt_s _ s 2).integrable (Mask.continuous_Wt_s _ s 2).aestronglyMeasurable
  have hiW4 : Integrable (fun g => Mask.Wt (P.inst V w.1 w.2).core (θs s g) ^ 4) γ :=
    (Mask.pg_Wt_s _ s 4).integrable (Mask.continuous_Wt_s _ s 4).aestronglyMeasurable
  have hsq : (∫ g, Mask.Wt (P.inst V w.1 w.2).core (θs s g) ^ 2 ∂γ) ^ 2 ≤
      ∫ g, Mask.Wt (P.inst V w.1 w.2).core (θs s g) ^ 4 ∂γ := by
    have hnn : 0 ≤ ∫ g, (Mask.Wt (P.inst V w.1 w.2).core (θs s g) ^ 2 -
        ∫ g', Mask.Wt (P.inst V w.1 w.2).core (θs s g') ^ 2 ∂γ) ^ 2 ∂γ :=
      integral_nonneg fun _ => sq_nonneg _
    set m := ∫ g', Mask.Wt (P.inst V w.1 w.2).core (θs s g') ^ 2 ∂γ
    have hexp : (fun g => (Mask.Wt (P.inst V w.1 w.2).core (θs s g) ^ 2 - m) ^ 2) =
        fun g => (Mask.Wt (P.inst V w.1 w.2).core (θs s g) ^ 4 -
          2 * m * Mask.Wt (P.inst V w.1 w.2).core (θs s g) ^ 2) + m ^ 2 := by
      ext g; ring
    have hi1 : Integrable (fun g => Mask.Wt (P.inst V w.1 w.2).core (θs s g) ^ 4 -
        2 * m * Mask.Wt (P.inst V w.1 w.2).core (θs s g) ^ 2) γ :=
      hiW4.sub (hiW2.const_mul (2 * m))
    rw [hexp, integral_add hi1 (integrable_const (m ^ 2)), integral_sub hiW4 (hiW2.const_mul (2 * m)),
      MeasureTheory.integral_const_mul, integral_const, probReal_univ, one_smul] at hnn
    linarith
  calc ∫ g, Mask.Wt (P.inst V w.1 w.2).core (θs s g) ^ 2 ∂γ
      ≤ |∫ g, Mask.Wt (P.inst V w.1 w.2).core (θs s g) ^ 2 ∂γ| := le_abs_self _
    _ = Real.sqrt ((∫ g, Mask.Wt (P.inst V w.1 w.2).core (θs s g) ^ 2 ∂γ) ^ 2) :=
        (Real.sqrt_sq_eq_abs _).symm
    _ ≤ Real.sqrt (∫ g, Mask.Wt (P.inst V w.1 w.2).core (θs s g) ^ 4 ∂γ) := Real.sqrt_le_sqrt hsq
    _ ≤ Real.sqrt (P.Mw V 0 w) := Real.sqrt_le_sqrt (by simpa using P.moments_w V H.hα w 0 hs)

/-- `E_g[n⁻¹ ∑_i ‖ℓ_i(x_s)‖²] ≤ √(P.Mw V 0 w)`. -/
lemma rowsL_sq_int {Q : Consts ι κ} (H : P.QHyps Q) (w : (ι → ΞL) × (κ → ΞR))
    {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) :
    ∫ g, nR⁻¹ * ∑ i : ι, ‖rowL (Sum.inl i) ((P.inst V w.1 w.2).core.X (θs s g))‖ ^ 2
        ∂(gaussPi (NC ι κ K + 1)) ≤ Real.sqrt (P.Mw V 0 w) := by
  have hn := nR_pos Q
  set γ := gaussPi (NC ι κ K + 1)
  have hiW2 : Integrable (fun g => Mask.Wt (P.inst V w.1 w.2).core (θs s g) ^ 2) γ :=
    (Mask.pg_Wt_s _ s 2).integrable (Mask.continuous_Wt_s _ s 2).aestronglyMeasurable
  have hiL : Integrable (fun g => nR⁻¹ * ∑ i : ι, ‖rowL (Sum.inl i) ((P.inst V w.1 w.2).core.X (θs s g))‖ ^ 2) γ := by
    have hc : Continuous fun g => nR⁻¹ * ∑ i : ι, ‖rowL (Sum.inl i) ((P.inst V w.1 w.2).core.X (θs s g))‖ ^ 2 :=
      continuous_const.mul (continuous_finsetSum _ fun i _ =>
        ((rowL (Sum.inl i)).continuous.comp ((P.inst V w.1 w.2).core.contDiff_X.continuous.comp
          (continuous_thS s))).norm.pow 2)
    exact hiW2.mono' hc.aestronglyMeasurable (ae_of_all _ fun g => by
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]; exact P.rowL_sq_le_Wt V Q w s g)
  exact (integral_mono hiL hiW2 (P.rowL_sq_le_Wt V Q w s)).trans (P.Wt2_int_le V H w hs)

/-- `E_g[p⁻¹ ∑_j ‖ρ_j(x_s)‖²] ≤ α * √(P.Mw V 0 w)`. -/
lemma rowsR_sq_int {Q : Consts ι κ} (H : P.QHyps Q) (w : (ι → ΞL) × (κ → ΞR))
    {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) :
    ∫ g, pR⁻¹ * ∑ j : κ, ‖rowL (Sum.inr j) ((P.inst V w.1 w.2).core.X (θs s g))‖ ^ 2
        ∂(gaussPi (NC ι κ K + 1)) ≤ Q.α * Real.sqrt (P.Mw V 0 w) := by
  have hp := pR_pos Q
  set γ := gaussPi (NC ι κ K + 1)
  have hiW2 : Integrable (fun g => Mask.Wt (P.inst V w.1 w.2).core (θs s g) ^ 2) γ :=
    (Mask.pg_Wt_s _ s 2).integrable (Mask.continuous_Wt_s _ s 2).aestronglyMeasurable
  have hiR : Integrable (fun g => pR⁻¹ * ∑ j : κ, ‖rowL (Sum.inr j) ((P.inst V w.1 w.2).core.X (θs s g))‖ ^ 2) γ := by
    have hc : Continuous fun g => pR⁻¹ * ∑ j : κ, ‖rowL (Sum.inr j) ((P.inst V w.1 w.2).core.X (θs s g))‖ ^ 2 :=
      continuous_const.mul (continuous_finsetSum _ fun j _ =>
        ((rowL (Sum.inr j)).continuous.comp ((P.inst V w.1 w.2).core.contDiff_X.continuous.comp
          (continuous_thS s))).norm.pow 2)
    exact (hiW2.const_mul Q.α).mono' hc.aestronglyMeasurable (ae_of_all _ fun g => by
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]; exact P.rowR_sq_le_Wt V Q w s g)
  calc ∫ g, pR⁻¹ * ∑ j : κ, ‖rowL (Sum.inr j) ((P.inst V w.1 w.2).core.X (θs s g))‖ ^ 2 ∂γ
      ≤ ∫ g, Q.α * Mask.Wt (P.inst V w.1 w.2).core (θs s g) ^ 2 ∂γ :=
        integral_mono hiR (hiW2.const_mul _) (P.rowR_sq_le_Wt V Q w s)
    _ = Q.α * ∫ g, Mask.Wt (P.inst V w.1 w.2).core (θs s g) ^ 2 ∂γ := MeasureTheory.integral_const_mul _ _
    _ ≤ Q.α * Real.sqrt (P.Mw V 0 w) := mul_le_mul_of_nonneg_left (P.Wt2_int_le V H w hs) Q.hα.le

/-- `∫ w, P.Mw V 0 w ∂μW ≤ P.MG_msr V Q`, needing only `g0sq^4` integrable. -/
lemma Mw0_int [Nonempty ι] [Nonempty κ] {Q : Consts ι κ} (H : P.QHyps Q)
    (m4L : Integrable (fun ξ => g0sq P.FL ξ ^ 4) P.PL)
    (m4R : Integrable (fun ς => g0sq P.FR ς ^ 4) P.PR) :
    Integrable (P.Mw V 0) ((Measure.pi fun _ : ι => P.PL).prod (Measure.pi fun _ : κ => P.PR)) ∧
    ∫ w, P.Mw V 0 w ∂((Measure.pi fun _ : ι => P.PL).prod (Measure.pi fun _ : κ => P.PR)) ≤
      P.MG_msr V Q := by
  have := P.pL; have := P.pR
  have hn := nR_pos Q; have hp := pR_pos Q; have hα := Q.hα
  set μL := Measure.pi fun _ : ι => P.PL
  set μR := Measure.pi fun _ : κ => P.PR
  set μW := μL.prod μR
  have iDL : Integrable (fun ξ : ι → ΞL => nR⁻¹ * ∑ i, g0sq P.FL (ξ i) ^ 4) μL := by
    have mp : ∀ i, MeasurePreserving (Function.eval i) μL P.PL := fun i => measurePreserving_eval _ i
    exact (integrable_finsetSum _ fun i _ => ((mp i).integrable_comp m4L.aestronglyMeasurable).2 m4L).const_mul _
  have iDR : Integrable (fun ς : κ → ΞR => pR⁻¹ * ∑ j, g0sq P.FR (ς j) ^ 4) μR := by
    have mp : ∀ j, MeasurePreserving (Function.eval j) μR P.PR := fun j => measurePreserving_eval _ j
    exact (integrable_finsetSum _ fun j _ => ((mp j).integrable_comp m4R.aestronglyMeasurable).2 m4R).const_mul _
  obtain ⟨jL, eL⟩ := int_comp_eval_fst μL μR iDL
  obtain ⟨jR, eR⟩ := int_comp_eval_snd μL μR iDR
  have eL' : ∫ ξ, nR⁻¹ * ∑ i, g0sq P.FL (ξ i) ^ 4 ∂μL = ∫ ξ, g0sq P.FL ξ ^ 4 ∂P.PL :=
    int_avg (τ := ι) P.PL (Y := fun ξ => g0sq P.FL ξ ^ 4) m4L
  have eR' : ∫ ς, pR⁻¹ * ∑ j, g0sq P.FR (ς j) ^ 4 ∂μR = ∫ ς, g0sq P.FR ς ^ 4 ∂P.PR :=
    int_avg (τ := κ) P.PR (Y := fun ς => g0sq P.FR ς ^ 4) m4R
  set fL : (ι → ΞL) × (κ → ΞR) → ℝ := fun w => nR⁻¹ * ∑ i, g0sq P.FL (w.1 i) ^ 4
  set fR : (ι → ΞL) × (κ → ΞR) → ℝ := fun w => pR⁻¹ * ∑ j, g0sq P.FR (w.2 j) ^ 4
  set c := bM 0 * 2 ^ 4
  have hdom : ∀ w, P.Mw V 0 w ≤ P.aM V 0 + c * (fL w + Q.α⁻¹ ^ 4 * fR w) := fun w => by
    have h1 := P.Mw_le V (Q := Q) 0 w
    have hc4 : P.c0w (ι := ι) (κ := κ) V w ^ 8 ≤ 2 ^ 4 * (fL w + Q.α⁻¹ ^ 4 * fR w) := by
      have h2 := P.c0w_pow_le (Q := Q) V 4 w
      simpa [fL, fR] using h2
    have hb0 : 0 ≤ bM 0 := by unfold bM; positivity
    have h3 : bM 0 * P.c0w V w ^ (8 * (0 + 1)) ≤ c * (fL w + Q.α⁻¹ ^ 4 * fR w) := by
      have hmul := mul_le_mul_of_nonneg_left hc4 hb0
      simpa [c, mul_assoc] using hmul
    exact h1.trans (add_le_add_right h3 _)
  have i1 : Integrable (fun w => fL w + Q.α⁻¹ ^ 4 * fR w) μW := jL.add (jR.const_mul _)
  have i2 : Integrable (fun w => c * (fL w + Q.α⁻¹ ^ 4 * fR w)) μW := i1.const_mul c
  have iDom : Integrable (fun w => P.aM V 0 + c * (fL w + Q.α⁻¹ ^ 4 * fR w)) μW :=
    (integrable_const _).add i2
  have iMw : Integrable (P.Mw V 0) μW :=
    iDom.mono' (P.continuous_Mw V 0).aestronglyMeasurable (ae_of_all _ fun w => by
      rw [Real.norm_eq_abs, abs_of_nonneg (P.Mw_nonneg V H 0 w)]; exact hdom w)
  refine ⟨iMw, (integral_mono iMw iDom hdom).trans (le_of_eq ?_)⟩
  rw [integral_add (integrable_const _) i2, MeasureTheory.integral_const_mul c,
    integral_add jL (jR.const_mul _), MeasureTheory.integral_const_mul (Q.α⁻¹ ^ 4),
    integral_const, probReal_univ, one_smul]
  simp only [fL, fR, c]
  rw [eL, eR, eL', eR']
  rfl

private lemma cont_sol_fix {Ξ : Type*} [TopologicalSpace Ξ] {Y : Lay K} (F : RowFam Ξ Y τ)
    (T : Matrix K K ℝ) (ξ : Ξ) : Continuous fun z : EK => F.sol ξ T z :=
  Continuous.comp (g := fun p : Ξ × EK => F.sol p.1 T p.2) (f := fun z : EK => (ξ, z))
    (F.continuous_sol T) (continuous_const.prodMk continuous_id)

/-- At `s = 0`, the Gaussian expectation of the `L`-row average equals `n⁻¹ ∑_i PhiL_msr(ξ_i)`. -/
lemma E0_eq_L (w : (ι → ΞL) × (κ → ΞR)) {Φ : ΞL → EK → ℝ}
    (hc : ∀ ξ, Continuous (Φ ξ)) {A : ΞL → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hgr : ∀ ξ a, |Φ ξ a| ≤ A ξ + B * ‖a‖ ^ 2) :
    ∫ g, nR⁻¹ * ∑ i : ι, Φ (w.1 i) (rowL (Sum.inl i) ((P.inst V w.1 w.2).core.X (θs 0 g)))
        ∂(gaussPi (NC ι κ K + 1)) = nR⁻¹ * ∑ i : ι, P.PhiL_msr V Φ (w.1 i) := by
  set Q0 := P.inst V w.1 w.2
  have cL : ∀ i, noiseCov (Q0.ur (Sum.inl i)) = V.QR := fun i => Q0.noiseCov_ur (Sum.inl i)
  have heq : ∫ g, nR⁻¹ * ∑ i : ι, Φ (w.1 i) (rowL (Sum.inl i) (Q0.core.X (θs 0 g)))
        ∂(gaussPi (NC ι κ K + 1)) =
      ∫ g, nR⁻¹ * ∑ i : ι, Φ (w.1 i) (P.FL.sol (w.1 i) (-V.χR)
        (noiseMap (Q0.ur (Sum.inl i)) g)) ∂(gaussPi (NC ι κ K + 1)) :=
    integral_congr_ae (ae_of_all _ fun g =>
      congrArg (nR⁻¹ * ·) (sum_congr rfl fun i _ => congrArg (Φ (w.1 i)) (P.xL_eq V w.1 w.2 i g)))
  rw [heq]
  have hci : ∀ i : ι, Continuous fun z : EK => Φ (w.1 i) (P.FL.sol (w.1 i) (-V.χR) z) := fun i =>
    (hc (w.1 i)).comp (cont_sol_fix P.FL (-V.χR) (w.1 i))
  have hii : ∀ i : ι, Integrable (fun g => Φ (w.1 i) (P.FL.sol (w.1 i) (-V.χR)
      (noiseMap (Q0.ur (Sum.inl i)) g))) (gaussPi (NC ι κ K + 1)) := fun i =>
    int_row Q0 (Sum.inl i) (f := fun z => Φ (w.1 i) (P.FL.sol (w.1 i) (-V.χR) z)) (hci i)
      (c₁ := A (w.1 i) + B * (2 * P.FL.κr (-V.χR) ^ 2 * g0sq P.FL (w.1 i)))
      (c₂ := B * (2 * P.FL.κr (-V.χR) ^ 2)) fun z => by
        have h1 := hgr (w.1 i) (P.FL.sol (w.1 i) (-V.χR) z)
        have h2 := sol_sq P.FL V.sokL (w.1 i) z
        have h3 := mul_le_mul_of_nonneg_left h2 hB
        linarith
  rw [MeasureTheory.integral_const_mul, integral_finsetSum _ fun i _ => hii i]
  congr 1
  exact sum_congr rfl fun i _ =>
    law_row Q0 (Sum.inl i) (cL i) (f := fun z => Φ (w.1 i) (P.FL.sol (w.1 i) (-V.χR) z)) (hci i)

/-- At `s = 0`, the Gaussian expectation of the `R`-row average equals `p⁻¹ ∑_j PhiR_msr(ς_j)`. -/
lemma E0_eq_R {Q : Consts ι κ} (H : P.QHyps Q) (w : (ι → ΞL) × (κ → ΞR)) {Φ : ΞR → EK → ℝ}
    (hc : ∀ ς, Continuous (Φ ς)) {A : ΞR → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hgr : ∀ ς a, |Φ ς a| ≤ A ς + B * ‖a‖ ^ 2) :
    ∫ g, pR⁻¹ * ∑ j : κ, Φ (w.2 j) (rowL (Sum.inr j) ((P.inst V w.1 w.2).core.X (θs 0 g)))
        ∂(gaussPi (NC ι κ K + 1)) = pR⁻¹ * ∑ j : κ, P.PhiR_msr V Φ (w.2 j) := by
  set Q0 := P.inst V w.1 w.2
  have hα : (Fintype.card ι : ℝ) / (Fintype.card κ : ℝ) = P.α := by
    rw [np_ratio Q]; exact H.hα
  have cR : ∀ j, noiseCov (Q0.ur (Sum.inr j)) = P.α • V.QL := fun j => by
    rw [← hα]; exact Q0.noiseCov_ur (Sum.inr j)
  have heq : ∫ g, pR⁻¹ * ∑ j : κ, Φ (w.2 j) (rowL (Sum.inr j) (Q0.core.X (θs 0 g)))
        ∂(gaussPi (NC ι κ K + 1)) =
      ∫ g, pR⁻¹ * ∑ j : κ, Φ (w.2 j) (P.FR.sol (w.2 j) (-(P.α • V.χL))
        (noiseMap (Q0.ur (Sum.inr j)) g)) ∂(gaussPi (NC ι κ K + 1)) :=
    integral_congr_ae (ae_of_all _ fun g =>
      congrArg (pR⁻¹ * ·) (sum_congr rfl fun j _ => congrArg (Φ (w.2 j)) (P.xR_eq V w.1 w.2 hα j g)))
  rw [heq]
  have hcj : ∀ j : κ, Continuous fun z : EK => Φ (w.2 j) (P.FR.sol (w.2 j) (-(P.α • V.χL)) z) := fun j =>
    (hc (w.2 j)).comp (cont_sol_fix P.FR (-(P.α • V.χL)) (w.2 j))
  have hij : ∀ j : κ, Integrable (fun g => Φ (w.2 j) (P.FR.sol (w.2 j) (-(P.α • V.χL))
      (noiseMap (Q0.ur (Sum.inr j)) g))) (gaussPi (NC ι κ K + 1)) := fun j =>
    int_row Q0 (Sum.inr j) (f := fun z => Φ (w.2 j) (P.FR.sol (w.2 j) (-(P.α • V.χL)) z)) (hcj j)
      (c₁ := A (w.2 j) + B * (2 * P.FR.κr (-(P.α • V.χL)) ^ 2 * g0sq P.FR (w.2 j)))
      (c₂ := B * (2 * P.FR.κr (-(P.α • V.χL)) ^ 2)) fun z => by
        have h1 := hgr (w.2 j) (P.FR.sol (w.2 j) (-(P.α • V.χL)) z)
        have h2 := sol_sq P.FR (V.sokR P.α) (w.2 j) z
        have h3 := mul_le_mul_of_nonneg_left h2 hB
        linarith
  rw [MeasureTheory.integral_const_mul, integral_finsetSum _ fun j _ => hij j]
  congr 1
  exact sum_congr rfl fun j _ =>
    law_row Q0 (Sum.inr j) (cR j) (f := fun z => Φ (w.2 j) (P.FR.sol (w.2 j) (-(P.α • V.χL)) z)) (hcj j)

/-- **General annealed reduction for `L`-rows at any `s ∈ [0, 1]`**. -/
theorem joint_gen_L_s [Nonempty ι] [Nonempty κ] {Q : Consts ι κ} (H : P.QHyps Q)
    (m4L : Integrable (fun ξ => g0sq P.FL ξ ^ 4) P.PL)
    (m4R : Integrable (fun ς => g0sq P.FR ς ^ 4) P.PR)
    {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1)
    (Φ : ΞL → EK → ℝ) (hΦc : ∀ ξ, Continuous (Φ ξ)) (hΦm : ∀ a, Measurable fun ξ => Φ ξ a)
    {A : ΞL → ℝ} (hA0 : ∀ ξ, 0 ≤ A ξ) (hA2 : MemLp A 2 P.PL) {B : ℝ} (hB : 0 ≤ B)
    (hgr : ∀ ξ a, |Φ ξ a| ≤ A ξ + B * ‖a‖ ^ 2)
    {G : Set ((ι → ΞL) × (κ → ΞR))} (hGm : MeasurableSet G)
    {U : (ι → ΞL) × (κ → ΞR) → ℝ} (hU0 : ∀ w, 0 ≤ U w)
    (hUi : Integrable U ((Measure.pi fun _ : ι => P.PL).prod (Measure.pi fun _ : κ => P.PR)))
    (hqu : ∀ w ∈ G,
      |∫ g, nR⁻¹ * ∑ i : ι, Φ (w.1 i) (rowL (Sum.inl i) ((P.inst V w.1 w.2).core.X (θs s g)))
          ∂(gaussPi (NC ι κ K + 1)) -
        ∫ g, nR⁻¹ * ∑ i : ι, Φ (w.1 i) (rowL (Sum.inl i) ((P.inst V w.1 w.2).core.X (θs 0 g)))
          ∂(gaussPi (NC ι κ K + 1))| ≤ U w) :
    |∫ p, nR⁻¹ * ∑ i : ι, Φ (p.1.1 i) (rowL (Sum.inl i) ((P.inst V p.1.1 p.1.2).core.X (θs s p.2)))
        ∂(P.PJ ι κ) - ∫ ξ, P.PhiL_msr V Φ ξ ∂P.PL| ≤
      ∫ w, U w ∂((Measure.pi fun _ : ι => P.PL).prod (Measure.pi fun _ : κ => P.PR)) +
        Q.s * ((Measure.pi fun _ : ι => P.PL).prod (Measure.pi fun _ : κ => P.PR)).real Gᶜ +
        (2 * ∫ ξ, A ξ ^ 2 ∂P.PL + 2 * B ^ 2 * P.MG_msr V Q) / Q.s := by
  have := P.pL; have := P.pR
  have hn := nR_pos Q; have hs0 := Q.s_pos
  have hs00 : (0:ℝ) ∈ Set.Icc (0:ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  set μL := Measure.pi fun _ : ι => P.PL
  set μR := Measure.pi fun _ : κ => P.PR
  set μW := μL.prod μR
  set γ := gaussPi (NC ι κ K + 1)
  have hΦjm : Measurable (Function.uncurry Φ) := measurable_carath hΦc hΦm
  have hA2i : Integrable (fun ξ => A ξ ^ 2) P.PL := hA2.integrable_sq
  have hA1i : Integrable A P.PL := hA2.integrable one_le_two
  have iAL2 : Integrable (fun ξ : ι → ΞL => nR⁻¹ * ∑ i, A (ξ i) ^ 2) μL := by
    have mp : ∀ i, MeasurePreserving (Function.eval i) μL P.PL := fun i => measurePreserving_eval _ i
    exact (integrable_finsetSum _ fun i _ => ((mp i).integrable_comp hA2i.aestronglyMeasurable).2 hA2i).const_mul _
  obtain ⟨jAL2, eAL2⟩ := int_comp_eval_fst μL μR iAL2
  have eAL2' : ∫ ξ, nR⁻¹ * ∑ i, A (ξ i) ^ 2 ∂μL = ∫ ξ, A ξ ^ 2 ∂P.PL :=
    int_avg (τ := ι) P.PL (Y := fun ξ => A ξ ^ 2) hA2i
  obtain ⟨iMw0, hMw0⟩ := P.Mw0_int V H m4L m4R
  set Z : ℝ → ((ι → ΞL) × (κ → ΞR)) × (Fin (NC ι κ K + 1) → ℝ) → ℝ :=
    fun t p => nR⁻¹ * ∑ i : ι, Φ (p.1.1 i) (rowL (Sum.inl i) ((P.inst V p.1.1 p.1.2).core.X (θs t p.2)))
  have hZ_meas : ∀ t, Measurable (Z t) := fun t => by
    refine measurable_const.mul (Finset.measurable_sum _ fun i _ => ?_)
    have h1 : Measurable fun p : ((ι → ΞL) × (κ → ΞR)) × (Fin (NC ι κ K + 1) → ℝ) => p.1.1 i :=
      (measurable_pi_apply i).comp (measurable_fst.comp measurable_fst)
    have h2 : Measurable fun p : ((ι → ΞL) × (κ → ΞR)) × (Fin (NC ι κ K + 1) → ℝ) =>
        rowL (Sum.inl i) ((P.inst V p.1.1 p.1.2).core.X (θs t p.2)) :=
      ((rowL (Sum.inl i)).continuous.comp (P.continuous_Xs V t)).measurable
    exact hΦjm.comp (h1.prodMk h2)
  have hZ_int_g : ∀ t ∈ Set.Icc (0:ℝ) 1, ∀ w,
      Integrable (fun g => Z t (w, g)) γ ∧
      ∫ g, |Z t (w, g)| ∂γ ≤ nR⁻¹ * ∑ i, A (w.1 i) + B * Real.sqrt (P.Mw V 0 w) := fun t ht w => by
    have hpt : ∀ g, |Z t (w, g)| ≤ nR⁻¹ * ∑ i, A (w.1 i) +
        B * (nR⁻¹ * ∑ i, ‖rowL (Sum.inl i) ((P.inst V w.1 w.2).core.X (θs t g))‖ ^ 2) := fun g => by
      simp only [Z, abs_mul, abs_of_nonneg (inv_nonneg.2 hn.le)]
      calc nR⁻¹ * |∑ i : ι, Φ (w.1 i) (rowL (Sum.inl i) ((P.inst V w.1 w.2).core.X (θs t g)))|
          ≤ nR⁻¹ * ∑ i : ι, |Φ (w.1 i) (rowL (Sum.inl i) ((P.inst V w.1 w.2).core.X (θs t g)))| :=
            mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (by positivity)
        _ ≤ nR⁻¹ * ∑ i : ι, (A (w.1 i) + B * ‖rowL (Sum.inl i) ((P.inst V w.1 w.2).core.X (θs t g))‖ ^ 2) :=
            mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => hgr _ _) (by positivity)
        _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum]; ring
    have hiW2 : Integrable (fun g => Mask.Wt (P.inst V w.1 w.2).core (θs t g) ^ 2) γ :=
      (Mask.pg_Wt_s _ t 2).integrable (Mask.continuous_Wt_s _ t 2).aestronglyMeasurable
    have hiSq : Integrable (fun g => nR⁻¹ * ∑ i, ‖rowL (Sum.inl i) ((P.inst V w.1 w.2).core.X (θs t g))‖ ^ 2) γ := by
      have hc : Continuous fun g => nR⁻¹ * ∑ i, ‖rowL (Sum.inl i) ((P.inst V w.1 w.2).core.X (θs t g))‖ ^ 2 :=
        continuous_const.mul (continuous_finsetSum _ fun i _ =>
          ((rowL (Sum.inl i)).continuous.comp ((P.inst V w.1 w.2).core.contDiff_X.continuous.comp
            (continuous_thS t))).norm.pow 2)
      exact hiW2.mono' hc.aestronglyMeasurable (ae_of_all _ fun g => by
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]; exact P.rowL_sq_le_Wt V Q w t g)
    have hdom_i : Integrable (fun g => nR⁻¹ * ∑ i, A (w.1 i) +
        B * (nR⁻¹ * ∑ i, ‖rowL (Sum.inl i) ((P.inst V w.1 w.2).core.X (θs t g))‖ ^ 2)) γ :=
      (integrable_const _).add (hiSq.const_mul B)
    have hZm_g : Measurable (fun g => Z t (w, g)) := (hZ_meas t).comp (measurable_const.prodMk measurable_id)
    have hiZ : Integrable (fun g => Z t (w, g)) γ :=
      hdom_i.mono' hZm_g.aestronglyMeasurable (ae_of_all _ fun g => by rw [Real.norm_eq_abs]; exact hpt g)
    refine ⟨hiZ, ?_⟩
    calc ∫ g, |Z t (w, g)| ∂γ
        ≤ ∫ g, (nR⁻¹ * ∑ i, A (w.1 i) +
            B * (nR⁻¹ * ∑ i, ‖rowL (Sum.inl i) ((P.inst V w.1 w.2).core.X (θs t g))‖ ^ 2)) ∂γ :=
          integral_mono hiZ.abs hdom_i hpt
      _ = nR⁻¹ * ∑ i, A (w.1 i) +
            B * ∫ g, nR⁻¹ * ∑ i, ‖rowL (Sum.inl i) ((P.inst V w.1 w.2).core.X (θs t g))‖ ^ 2 ∂γ := by
          rw [integral_add (integrable_const _) (hiSq.const_mul B), integral_const, probReal_univ,
            one_smul, MeasureTheory.integral_const_mul]
      _ ≤ nR⁻¹ * ∑ i, A (w.1 i) + B * Real.sqrt (P.Mw V 0 w) := by
          gcongr; exact P.rowsL_sq_int V H w ht
  have iAL1 : Integrable (fun ξ : ι → ΞL => nR⁻¹ * ∑ i, A (ξ i)) μL := by
    have mp : ∀ i, MeasurePreserving (Function.eval i) μL P.PL := fun i => measurePreserving_eval _ i
    exact (integrable_finsetSum _ fun i _ => ((mp i).integrable_comp hA1i.aestronglyMeasurable).2 hA1i).const_mul _
  obtain ⟨jAL1, _⟩ := int_comp_eval_fst μL μR iAL1
  have iSqrtMw : Integrable (fun w => Real.sqrt (P.Mw V 0 w)) μW := by
    refine ((integrable_const (1:ℝ)).add iMw0).mono'
      (P.continuous_Mw V 0).sqrt.aestronglyMeasurable (ae_of_all _ fun w => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    show Real.sqrt (P.Mw V 0 w) ≤ 1 + P.Mw V 0 w
    have h0 := P.Mw_nonneg V H 0 w
    have hsq : Real.sqrt (P.Mw V 0 w) ^ 2 = P.Mw V 0 w := Real.sq_sqrt h0
    have hnn : 0 ≤ (Real.sqrt (P.Mw V 0 w) - 1) ^ 2 := sq_nonneg _
    nlinarith
  have hZ_int : ∀ t ∈ Set.Icc (0:ℝ) 1, Integrable (Z t) (P.PJ ι κ) := fun t ht => by
    refine (integrable_prod_iff (hZ_meas t).aestronglyMeasurable).2
      ⟨ae_of_all _ fun w => (hZ_int_g t ht w).1, ?_⟩
    refine (jAL1.add (iSqrtMw.const_mul B)).mono'
      (hZ_meas t).norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
      (ae_of_all _ fun w => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    show ∫ g, ‖Z t (w, g)‖ ∂γ ≤ nR⁻¹ * ∑ i, A (w.1 i) + B * Real.sqrt (P.Mw V 0 w)
    rw [show (fun g => ‖Z t (w, g)‖) = fun g => |Z t (w, g)| from funext fun _ => Real.norm_eq_abs _]
    exact (hZ_int_g t ht w).2
  have iZs := hZ_int s hs
  have iZ0 := hZ_int 0 hs00
  have hE0_all : ∫ p, Z 0 p ∂(P.PJ ι κ) = ∫ ξ, P.PhiL_msr V Φ ξ ∂P.PL := by
    rw [integral_prod _ iZ0]
    have h1 : ∀ w, ∫ g, Z 0 (w, g) ∂γ = nR⁻¹ * ∑ i, P.PhiL_msr V Φ (w.1 i) := fun w =>
      P.E0_eq_L V w hΦc hB hgr
    rw [integral_congr_ae (ae_of_all _ h1)]
    have hPhi_int : Integrable (P.PhiL_msr V Φ) P.PL := by
      have hPhi_m : Measurable (P.PhiL_msr V Φ) := by
        have hcomp : Measurable fun p : ΞL × EK => Φ p.1 (P.FL.sol p.1 (-V.χR) p.2) :=
          hΦjm.comp (measurable_fst.prodMk (P.FL.continuous_sol (-V.χR)).measurable)
        exact hcomp.stronglyMeasurable.integral_prod_right'.measurable
      have hgz_int : Integrable (fun z : EK => ‖z‖ ^ 2) (multivariateGaussian 0 V.QR) :=
        int_z V.QR (φ := fun z => ‖z‖ ^ 2) (continuous_norm.pow 2) (c₁ := 0) (c₂ := 1)
          fun z => by rw [abs_of_nonneg (sq_nonneg _)]; show ‖z‖ ^ 2 ≤ 0 + 1 * ‖z‖ ^ 2; linarith
      have hg0_int : Integrable (g0sq P.FL) P.PL := by
        refine ((integrable_const (1:ℝ)).add m4L).mono' (continuous_g0sq P.FL).aestronglyMeasurable
          (ae_of_all _ fun ξ => ?_)
        have h0 : 0 ≤ g0sq P.FL ξ := sq_nonneg _
        rw [Real.norm_eq_abs, abs_of_nonneg h0]
        show g0sq P.FL ξ ≤ 1 + g0sq P.FL ξ ^ 4
        by_cases h1 : g0sq P.FL ξ ≤ 1
        · linarith [pow_nonneg h0 4]
        · have hlt : 1 ≤ g0sq P.FL ξ := (not_le.1 h1).le
          have : g0sq P.FL ξ ≤ g0sq P.FL ξ ^ 4 := by
            calc g0sq P.FL ξ = g0sq P.FL ξ ^ 1 := (pow_one _).symm
              _ ≤ g0sq P.FL ξ ^ 4 := pow_le_pow_right₀ hlt (by norm_num)
          linarith
      refine (hA1i.add ((hg0_int.const_mul (B * (2 * P.FL.κr (-V.χR) ^ 2))).add
          (integrable_const (B * (2 * P.FL.κr (-V.χR) ^ 2) * ∫ z, ‖z‖ ^ 2 ∂(multivariateGaussian 0 V.QR))))).mono'
        hPhi_m.aestronglyMeasurable (ae_of_all _ fun ξ => ?_)
      rw [Real.norm_eq_abs]
      have hdomz : ∀ z, |Φ ξ (P.FL.sol ξ (-V.χR) z)| ≤
          A ξ + B * (2 * P.FL.κr (-V.χR) ^ 2 * g0sq P.FL ξ) + B * (2 * P.FL.κr (-V.χR) ^ 2) * ‖z‖ ^ 2 := fun z => by
        have h1 := hgr ξ (P.FL.sol ξ (-V.χR) z)
        have h2 := sol_sq P.FL V.sokL ξ z
        have h3 := mul_le_mul_of_nonneg_left h2 hB
        linarith
      have hci : Continuous fun z : EK => Φ ξ (P.FL.sol ξ (-V.χR) z) :=
        (hΦc ξ).comp (cont_sol_fix P.FL (-V.χR) ξ)
      have hii : Integrable (fun z => Φ ξ (P.FL.sol ξ (-V.χR) z)) (multivariateGaussian 0 V.QR) :=
        int_z V.QR hci hdomz
      calc |∫ z, Φ ξ (P.FL.sol ξ (-V.χR) z) ∂(multivariateGaussian 0 V.QR)|
          ≤ ∫ z, |Φ ξ (P.FL.sol ξ (-V.χR) z)| ∂(multivariateGaussian 0 V.QR) := abs_integral_le_integral_abs
        _ ≤ ∫ z, (A ξ + B * (2 * P.FL.κr (-V.χR) ^ 2 * g0sq P.FL ξ) +
              B * (2 * P.FL.κr (-V.χR) ^ 2) * ‖z‖ ^ 2) ∂(multivariateGaussian 0 V.QR) :=
            integral_mono hii.abs ((integrable_const _).add (hgz_int.const_mul _)) hdomz
        _ = A ξ + (B * (2 * P.FL.κr (-V.χR) ^ 2) * g0sq P.FL ξ +
              B * (2 * P.FL.κr (-V.χR) ^ 2) * ∫ z, ‖z‖ ^ 2 ∂(multivariateGaussian 0 V.QR)) := by
            rw [integral_add (integrable_const _) (hgz_int.const_mul _),
              integral_const, probReal_univ, one_smul, MeasureTheory.integral_const_mul]; ring
    have iAvg : Integrable (fun ξ : ι → ΞL => nR⁻¹ * ∑ i, P.PhiL_msr V Φ (ξ i)) μL := by
      have mp : ∀ i, MeasurePreserving (Function.eval i) μL P.PL := fun i => measurePreserving_eval _ i
      exact (integrable_finsetSum _ fun i _ => ((mp i).integrable_comp hPhi_int.aestronglyMeasurable).2 hPhi_int).const_mul _
    rw [(int_comp_eval_fst μL μR iAvg).2, int_avg (τ := ι) P.PL hPhi_int]
  set Δ : (ι → ΞL) × (κ → ΞR) → ℝ := fun w => ∫ g, Z s (w, g) ∂γ - ∫ g, Z 0 (w, g) ∂γ
  have hΔi : Integrable Δ μW := iZs.integral_prod_left.sub iZ0.integral_prod_left
  have hΔ_sq : ∀ w, Δ w ^ 2 ≤ 8 * (nR⁻¹ * ∑ i, A (w.1 i) ^ 2) + 8 * B ^ 2 * P.Mw V 0 w := fun w => by
    have h1 : |∫ g, Z s (w, g) ∂γ| ≤ nR⁻¹ * ∑ i, A (w.1 i) + B * Real.sqrt (P.Mw V 0 w) :=
      abs_integral_le_integral_abs.trans (hZ_int_g s hs w).2
    have h2 : |∫ g, Z 0 (w, g) ∂γ| ≤ nR⁻¹ * ∑ i, A (w.1 i) + B * Real.sqrt (P.Mw V 0 w) :=
      abs_integral_le_integral_abs.trans (hZ_int_g 0 hs00 w).2
    have h3 : |Δ w| ≤ 2 * (nR⁻¹ * ∑ i, A (w.1 i)) + 2 * (B * Real.sqrt (P.Mw V 0 w)) := by
      have := abs_sub (∫ g, Z s (w, g) ∂γ) (∫ g, Z 0 (w, g) ∂γ)
      linarith
    have h4 : (nR⁻¹ * ∑ i, A (w.1 i)) ^ 2 ≤ nR⁻¹ * ∑ i, A (w.1 i) ^ 2 := by
      have hcs : (∑ i : ι, A (w.1 i)) ^ 2 ≤ nR * ∑ i : ι, A (w.1 i) ^ 2 := by
        simpa [Finset.card_univ] using sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset ι)) (f := fun i => A (w.1 i))
      rw [mul_pow, inv_pow]
      calc (nR ^ 2)⁻¹ * (∑ i : ι, A (w.1 i)) ^ 2
          ≤ (nR ^ 2)⁻¹ * (nR * ∑ i : ι, A (w.1 i) ^ 2) := mul_le_mul_of_nonneg_left hcs (by positivity)
        _ = nR⁻¹ * ∑ i : ι, A (w.1 i) ^ 2 := by field_simp [hn.ne']
    have h5 : (B * Real.sqrt (P.Mw V 0 w)) ^ 2 = B ^ 2 * P.Mw V 0 w := by
      rw [mul_pow, Real.sq_sqrt (P.Mw_nonneg V H 0 w)]
    calc Δ w ^ 2 = |Δ w| ^ 2 := (sq_abs _).symm
      _ ≤ (2 * (nR⁻¹ * ∑ i, A (w.1 i)) + 2 * (B * Real.sqrt (P.Mw V 0 w))) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) h3 2
      _ ≤ 2 * ((2 * (nR⁻¹ * ∑ i, A (w.1 i))) ^ 2 + (2 * (B * Real.sqrt (P.Mw V 0 w))) ^ 2) := by
          nlinarith [sq_nonneg (2 * (nR⁻¹ * ∑ i, A (w.1 i)) - 2 * (B * Real.sqrt (P.Mw V 0 w)))]
      _ = 8 * (nR⁻¹ * ∑ i, A (w.1 i)) ^ 2 + 8 * (B * Real.sqrt (P.Mw V 0 w)) ^ 2 := by ring
      _ ≤ 8 * (nR⁻¹ * ∑ i, A (w.1 i) ^ 2) + 8 * B ^ 2 * P.Mw V 0 w := by rw [h5]; linarith
  have hpt : ∀ w, |Δ w| ≤ U w + Q.s * Gᶜ.indicator (fun _ => (1:ℝ)) w +
      (2 * (nR⁻¹ * ∑ i, A (w.1 i) ^ 2) + 2 * B ^ 2 * P.Mw V 0 w) / Q.s := fun w => by
    have hQ0 : 0 ≤ (2 * (nR⁻¹ * ∑ i, A (w.1 i) ^ 2) + 2 * B ^ 2 * P.Mw V 0 w) / Q.s := by
      have := P.Mw_nonneg V H 0 w
      have : 0 ≤ nR⁻¹ * ∑ i, A (w.1 i) ^ 2 := by positivity
      positivity
    by_cases hw : w ∈ G
    · have hnot : w ∉ Gᶜ := fun h => h hw
      rw [Set.indicator_of_notMem hnot, mul_zero, add_zero]
      exact (hqu w hw).trans (le_add_of_nonneg_right hQ0)
    · have hmem : w ∈ Gᶜ := hw
      rw [Set.indicator_of_mem hmem, mul_one]
      have hsq := hΔ_sq w
      have ham : |Δ w| ≤ Q.s + Δ w ^ 2 / (4 * Q.s) := by
        have hnn : 0 ≤ (2 * Q.s - |Δ w|) ^ 2 := sq_nonneg _
        have h1 : 4 * Q.s * |Δ w| ≤ 4 * Q.s ^ 2 + Δ w ^ 2 := by
          have : |Δ w| ^ 2 = Δ w ^ 2 := sq_abs _
          nlinarith
        have h4s : 0 < 4 * Q.s := by positivity
        calc |Δ w| = (4 * Q.s * |Δ w|) / (4 * Q.s) := by field_simp [hs0.ne']
          _ ≤ (4 * Q.s ^ 2 + Δ w ^ 2) / (4 * Q.s) := div_le_div_of_nonneg_right h1 h4s.le
          _ = Q.s + Δ w ^ 2 / (4 * Q.s) := by field_simp [hs0.ne']
      have hdiv : Δ w ^ 2 / (4 * Q.s) ≤
          (2 * (nR⁻¹ * ∑ i, A (w.1 i) ^ 2) + 2 * B ^ 2 * P.Mw V 0 w) / Q.s := by
        calc Δ w ^ 2 / (4 * Q.s)
            ≤ (8 * (nR⁻¹ * ∑ i, A (w.1 i) ^ 2) + 8 * B ^ 2 * P.Mw V 0 w) / (4 * Q.s) :=
              div_le_div_of_nonneg_right hsq (by positivity)
          _ = (2 * (nR⁻¹ * ∑ i, A (w.1 i) ^ 2) + 2 * B ^ 2 * P.Mw V 0 w) / Q.s := by ring
      linarith [hU0 w]
  have hind : Integrable (fun w => Q.s * Gᶜ.indicator (fun _ => (1:ℝ)) w) μW :=
    ((integrable_const (1:ℝ)).indicator hGm.compl).const_mul Q.s
  have hQint : Integrable (fun w => (2 * (nR⁻¹ * ∑ i, A (w.1 i) ^ 2) + 2 * B ^ 2 * P.Mw V 0 w) / Q.s) μW :=
    ((jAL2.const_mul 2).add (iMw0.const_mul (2 * B ^ 2))).div_const Q.s
  have hLHS : ∫ p, Z s p ∂(P.PJ ι κ) - ∫ ξ, P.PhiL_msr V Φ ξ ∂P.PL = ∫ w, Δ w ∂μW := by
    rw [← hE0_all, integral_prod _ iZs, integral_prod _ iZ0,
      ← integral_sub iZs.integral_prod_left iZ0.integral_prod_left]
  change |∫ p, Z s p ∂(P.PJ ι κ) - ∫ ξ, P.PhiL_msr V Φ ξ ∂P.PL| ≤ _
  rw [hLHS]
  calc |∫ w, Δ w ∂μW|
      ≤ ∫ w, |Δ w| ∂μW := abs_integral_le_integral_abs
    _ ≤ ∫ w, (U w + Q.s * Gᶜ.indicator (fun _ => (1:ℝ)) w +
          (2 * (nR⁻¹ * ∑ i, A (w.1 i) ^ 2) + 2 * B ^ 2 * P.Mw V 0 w) / Q.s) ∂μW :=
        integral_mono hΔi.abs ((hUi.add hind).add hQint) hpt
    _ = ∫ w, U w ∂μW + Q.s * μW.real Gᶜ +
          (2 * ∫ w, nR⁻¹ * ∑ i, A (w.1 i) ^ 2 ∂μW + 2 * B ^ 2 * ∫ w, P.Mw V 0 w ∂μW) / Q.s := by
        have h1 : ∫ w, (U w + Q.s * Gᶜ.indicator (fun _ => (1:ℝ)) w) ∂μW =
            ∫ w, U w ∂μW + Q.s * μW.real Gᶜ := by
          rw [integral_add hUi hind, MeasureTheory.integral_const_mul,
            MeasureTheory.integral_indicator hGm.compl, setIntegral_const, smul_eq_mul, mul_one]
        have h2 : ∫ w, (2 * (nR⁻¹ * ∑ i, A (w.1 i) ^ 2) + 2 * B ^ 2 * P.Mw V 0 w) / Q.s ∂μW =
            (2 * ∫ w, nR⁻¹ * ∑ i, A (w.1 i) ^ 2 ∂μW + 2 * B ^ 2 * ∫ w, P.Mw V 0 w ∂μW) / Q.s := by
          have h2a : ∫ w, (2 * (nR⁻¹ * ∑ i, A (w.1 i) ^ 2) + 2 * B ^ 2 * P.Mw V 0 w) ∂μW =
              2 * ∫ w, nR⁻¹ * ∑ i, A (w.1 i) ^ 2 ∂μW + 2 * B ^ 2 * ∫ w, P.Mw V 0 w ∂μW := by
            rw [integral_add (jAL2.const_mul 2) (iMw0.const_mul (2 * B ^ 2)),
              MeasureTheory.integral_const_mul (2 : ℝ), MeasureTheory.integral_const_mul (2 * B ^ 2)]
          rw [integral_div, h2a]
        have h12 : Integrable (fun w => U w + Q.s * Gᶜ.indicator (fun _ => (1:ℝ)) w) μW := hUi.add hind
        rw [integral_add h12 hQint, h1, h2]
    _ ≤ ∫ w, U w ∂μW + Q.s * μW.real Gᶜ +
          (2 * ∫ ξ, A ξ ^ 2 ∂P.PL + 2 * B ^ 2 * P.MG_msr V Q) / Q.s := by
        rw [eAL2, eAL2']
        gcongr

/-- **General annealed reduction for `R`-rows at any `s ∈ [0, 1]`**. -/
theorem joint_gen_R_s [Nonempty ι] [Nonempty κ] {Q : Consts ι κ} (H : P.QHyps Q)
    (m4L : Integrable (fun ξ => g0sq P.FL ξ ^ 4) P.PL)
    (m4R : Integrable (fun ς => g0sq P.FR ς ^ 4) P.PR)
    {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1)
    (Φ : ΞR → EK → ℝ) (hΦc : ∀ ς, Continuous (Φ ς)) (hΦm : ∀ a, Measurable fun ς => Φ ς a)
    {A : ΞR → ℝ} (hA0 : ∀ ς, 0 ≤ A ς) (hA2 : MemLp A 2 P.PR) {B : ℝ} (hB : 0 ≤ B)
    (hgr : ∀ ς a, |Φ ς a| ≤ A ς + B * ‖a‖ ^ 2)
    {G : Set ((ι → ΞL) × (κ → ΞR))} (hGm : MeasurableSet G)
    {U : (ι → ΞL) × (κ → ΞR) → ℝ} (hU0 : ∀ w, 0 ≤ U w)
    (hUi : Integrable U ((Measure.pi fun _ : ι => P.PL).prod (Measure.pi fun _ : κ => P.PR)))
    (hqu : ∀ w ∈ G,
      |∫ g, pR⁻¹ * ∑ j : κ, Φ (w.2 j) (rowL (Sum.inr j) ((P.inst V w.1 w.2).core.X (θs s g)))
          ∂(gaussPi (NC ι κ K + 1)) -
        ∫ g, pR⁻¹ * ∑ j : κ, Φ (w.2 j) (rowL (Sum.inr j) ((P.inst V w.1 w.2).core.X (θs 0 g)))
          ∂(gaussPi (NC ι κ K + 1))| ≤ U w) :
    |∫ p, pR⁻¹ * ∑ j : κ, Φ (p.1.2 j) (rowL (Sum.inr j) ((P.inst V p.1.1 p.1.2).core.X (θs s p.2)))
        ∂(P.PJ ι κ) - ∫ ς, P.PhiR_msr V Φ ς ∂P.PR| ≤
      ∫ w, U w ∂((Measure.pi fun _ : ι => P.PL).prod (Measure.pi fun _ : κ => P.PR)) +
        Q.s * ((Measure.pi fun _ : ι => P.PL).prod (Measure.pi fun _ : κ => P.PR)).real Gᶜ +
        (2 * ∫ ς, A ς ^ 2 ∂P.PR + 2 * (Q.α * B) ^ 2 * P.MG_msr V Q) / Q.s := by
  have := P.pL; have := P.pR
  have hn := nR_pos Q; have hp := pR_pos Q; have hα := Q.hα; have hs0 := Q.s_pos
  have hs00 : (0:ℝ) ∈ Set.Icc (0:ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  set μL := Measure.pi fun _ : ι => P.PL
  set μR := Measure.pi fun _ : κ => P.PR
  set μW := μL.prod μR
  set γ := gaussPi (NC ι κ K + 1)
  have hΦjm : Measurable (Function.uncurry Φ) := measurable_carath hΦc hΦm
  have hA2i : Integrable (fun ς => A ς ^ 2) P.PR := hA2.integrable_sq
  have hA1i : Integrable A P.PR := hA2.integrable one_le_two
  have iAR2 : Integrable (fun ς : κ → ΞR => pR⁻¹ * ∑ j, A (ς j) ^ 2) μR := by
    have mp : ∀ j, MeasurePreserving (Function.eval j) μR P.PR := fun j => measurePreserving_eval _ j
    exact (integrable_finsetSum _ fun j _ => ((mp j).integrable_comp hA2i.aestronglyMeasurable).2 hA2i).const_mul _
  obtain ⟨jAR2, eAR2⟩ := int_comp_eval_snd μL μR iAR2
  have eAR2' : ∫ ς, pR⁻¹ * ∑ j, A (ς j) ^ 2 ∂μR = ∫ ς, A ς ^ 2 ∂P.PR :=
    int_avg (τ := κ) P.PR (Y := fun ς => A ς ^ 2) hA2i
  obtain ⟨iMw0, hMw0⟩ := P.Mw0_int V H m4L m4R
  set Z : ℝ → ((ι → ΞL) × (κ → ΞR)) × (Fin (NC ι κ K + 1) → ℝ) → ℝ :=
    fun t p => pR⁻¹ * ∑ j : κ, Φ (p.1.2 j) (rowL (Sum.inr j) ((P.inst V p.1.1 p.1.2).core.X (θs t p.2)))
  have hZ_meas : ∀ t, Measurable (Z t) := fun t => by
    refine measurable_const.mul (Finset.measurable_sum _ fun j _ => ?_)
    have h1 : Measurable fun p : ((ι → ΞL) × (κ → ΞR)) × (Fin (NC ι κ K + 1) → ℝ) => p.1.2 j :=
      (measurable_pi_apply j).comp (measurable_snd.comp measurable_fst)
    have h2 : Measurable fun p : ((ι → ΞL) × (κ → ΞR)) × (Fin (NC ι κ K + 1) → ℝ) =>
        rowL (Sum.inr j) ((P.inst V p.1.1 p.1.2).core.X (θs t p.2)) :=
      ((rowL (Sum.inr j)).continuous.comp (P.continuous_Xs V t)).measurable
    exact hΦjm.comp (h1.prodMk h2)
  have hZ_int_g : ∀ t ∈ Set.Icc (0:ℝ) 1, ∀ w,
      Integrable (fun g => Z t (w, g)) γ ∧
      ∫ g, |Z t (w, g)| ∂γ ≤ pR⁻¹ * ∑ j, A (w.2 j) + Q.α * B * Real.sqrt (P.Mw V 0 w) := fun t ht w => by
    have hpt : ∀ g, |Z t (w, g)| ≤ pR⁻¹ * ∑ j, A (w.2 j) +
        B * (pR⁻¹ * ∑ j, ‖rowL (Sum.inr j) ((P.inst V w.1 w.2).core.X (θs t g))‖ ^ 2) := fun g => by
      simp only [Z, abs_mul, abs_of_nonneg (inv_nonneg.2 hp.le)]
      calc pR⁻¹ * |∑ j : κ, Φ (w.2 j) (rowL (Sum.inr j) ((P.inst V w.1 w.2).core.X (θs t g)))|
          ≤ pR⁻¹ * ∑ j : κ, |Φ (w.2 j) (rowL (Sum.inr j) ((P.inst V w.1 w.2).core.X (θs t g)))| :=
            mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (by positivity)
        _ ≤ pR⁻¹ * ∑ j : κ, (A (w.2 j) + B * ‖rowL (Sum.inr j) ((P.inst V w.1 w.2).core.X (θs t g))‖ ^ 2) :=
            mul_le_mul_of_nonneg_left (sum_le_sum fun j _ => hgr _ _) (by positivity)
        _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum]; ring
    have hiW2 : Integrable (fun g => Mask.Wt (P.inst V w.1 w.2).core (θs t g) ^ 2) γ :=
      (Mask.pg_Wt_s _ t 2).integrable (Mask.continuous_Wt_s _ t 2).aestronglyMeasurable
    have hiSq : Integrable (fun g => pR⁻¹ * ∑ j, ‖rowL (Sum.inr j) ((P.inst V w.1 w.2).core.X (θs t g))‖ ^ 2) γ := by
      have hc : Continuous fun g => pR⁻¹ * ∑ j, ‖rowL (Sum.inr j) ((P.inst V w.1 w.2).core.X (θs t g))‖ ^ 2 :=
        continuous_const.mul (continuous_finsetSum _ fun j _ =>
          ((rowL (Sum.inr j)).continuous.comp ((P.inst V w.1 w.2).core.contDiff_X.continuous.comp
            (continuous_thS t))).norm.pow 2)
      exact (hiW2.const_mul Q.α).mono' hc.aestronglyMeasurable (ae_of_all _ fun g => by
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]; exact P.rowR_sq_le_Wt V Q w t g)
    have hdom_i : Integrable (fun g => pR⁻¹ * ∑ j, A (w.2 j) +
        B * (pR⁻¹ * ∑ j, ‖rowL (Sum.inr j) ((P.inst V w.1 w.2).core.X (θs t g))‖ ^ 2)) γ :=
      (integrable_const _).add (hiSq.const_mul B)
    have hZm_g : Measurable (fun g => Z t (w, g)) := (hZ_meas t).comp (measurable_const.prodMk measurable_id)
    have hiZ : Integrable (fun g => Z t (w, g)) γ :=
      hdom_i.mono' hZm_g.aestronglyMeasurable (ae_of_all _ fun g => by rw [Real.norm_eq_abs]; exact hpt g)
    refine ⟨hiZ, ?_⟩
    calc ∫ g, |Z t (w, g)| ∂γ
        ≤ ∫ g, (pR⁻¹ * ∑ j, A (w.2 j) +
            B * (pR⁻¹ * ∑ j, ‖rowL (Sum.inr j) ((P.inst V w.1 w.2).core.X (θs t g))‖ ^ 2)) ∂γ :=
          integral_mono hiZ.abs hdom_i hpt
      _ = pR⁻¹ * ∑ j, A (w.2 j) +
            B * ∫ g, pR⁻¹ * ∑ j, ‖rowL (Sum.inr j) ((P.inst V w.1 w.2).core.X (θs t g))‖ ^ 2 ∂γ := by
          rw [integral_add (integrable_const _) (hiSq.const_mul B), integral_const, probReal_univ,
            one_smul, MeasureTheory.integral_const_mul]
      _ ≤ pR⁻¹ * ∑ j, A (w.2 j) + B * (Q.α * Real.sqrt (P.Mw V 0 w)) := by
          gcongr; exact P.rowsR_sq_int V H w ht
      _ = pR⁻¹ * ∑ j, A (w.2 j) + Q.α * B * Real.sqrt (P.Mw V 0 w) := by ring
  have iAR1 : Integrable (fun ς : κ → ΞR => pR⁻¹ * ∑ j, A (ς j)) μR := by
    have mp : ∀ j, MeasurePreserving (Function.eval j) μR P.PR := fun j => measurePreserving_eval _ j
    exact (integrable_finsetSum _ fun j _ => ((mp j).integrable_comp hA1i.aestronglyMeasurable).2 hA1i).const_mul _
  obtain ⟨jAR1, _⟩ := int_comp_eval_snd μL μR iAR1
  have iSqrtMw : Integrable (fun w => Real.sqrt (P.Mw V 0 w)) μW := by
    refine ((integrable_const (1:ℝ)).add iMw0).mono'
      (P.continuous_Mw V 0).sqrt.aestronglyMeasurable (ae_of_all _ fun w => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    show Real.sqrt (P.Mw V 0 w) ≤ 1 + P.Mw V 0 w
    have h0 := P.Mw_nonneg V H 0 w
    have hsq : Real.sqrt (P.Mw V 0 w) ^ 2 = P.Mw V 0 w := Real.sq_sqrt h0
    have hnn : 0 ≤ (Real.sqrt (P.Mw V 0 w) - 1) ^ 2 := sq_nonneg _
    nlinarith
  have hZ_int : ∀ t ∈ Set.Icc (0:ℝ) 1, Integrable (Z t) (P.PJ ι κ) := fun t ht => by
    refine (integrable_prod_iff (hZ_meas t).aestronglyMeasurable).2
      ⟨ae_of_all _ fun w => (hZ_int_g t ht w).1, ?_⟩
    refine (jAR1.add (iSqrtMw.const_mul (Q.α * B))).mono'
      (hZ_meas t).norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
      (ae_of_all _ fun w => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    show ∫ g, ‖Z t (w, g)‖ ∂γ ≤ pR⁻¹ * ∑ j, A (w.2 j) + Q.α * B * Real.sqrt (P.Mw V 0 w)
    rw [show (fun g => ‖Z t (w, g)‖) = fun g => |Z t (w, g)| from funext fun _ => Real.norm_eq_abs _]
    exact (hZ_int_g t ht w).2
  have iZs := hZ_int s hs
  have iZ0 := hZ_int 0 hs00
  have hE0_all : ∫ p, Z 0 p ∂(P.PJ ι κ) = ∫ ς, P.PhiR_msr V Φ ς ∂P.PR := by
    rw [integral_prod _ iZ0]
    have h1 : ∀ w, ∫ g, Z 0 (w, g) ∂γ = pR⁻¹ * ∑ j, P.PhiR_msr V Φ (w.2 j) := fun w =>
      P.E0_eq_R V H w hΦc hB hgr
    rw [integral_congr_ae (ae_of_all _ h1)]
    have hPhi_int : Integrable (P.PhiR_msr V Φ) P.PR := by
      have hPhi_m : Measurable (P.PhiR_msr V Φ) := by
        have hcomp : Measurable fun p : ΞR × EK => Φ p.1 (P.FR.sol p.1 (-(P.α • V.χL)) p.2) :=
          hΦjm.comp (measurable_fst.prodMk (P.FR.continuous_sol (-(P.α • V.χL))).measurable)
        exact hcomp.stronglyMeasurable.integral_prod_right'.measurable
      have hgz_int : Integrable (fun z : EK => ‖z‖ ^ 2) (multivariateGaussian 0 (P.α • V.QL)) :=
        int_z (P.α • V.QL) (φ := fun z => ‖z‖ ^ 2) (continuous_norm.pow 2) (c₁ := 0) (c₂ := 1)
          fun z => by rw [abs_of_nonneg (sq_nonneg _)]; show ‖z‖ ^ 2 ≤ 0 + 1 * ‖z‖ ^ 2; linarith
      have hg0_int : Integrable (g0sq P.FR) P.PR := by
        refine ((integrable_const (1:ℝ)).add m4R).mono' (continuous_g0sq P.FR).aestronglyMeasurable
          (ae_of_all _ fun ς => ?_)
        have h0 : 0 ≤ g0sq P.FR ς := sq_nonneg _
        rw [Real.norm_eq_abs, abs_of_nonneg h0]
        show g0sq P.FR ς ≤ 1 + g0sq P.FR ς ^ 4
        by_cases h1 : g0sq P.FR ς ≤ 1
        · linarith [pow_nonneg h0 4]
        · have hlt : 1 ≤ g0sq P.FR ς := (not_le.1 h1).le
          have : g0sq P.FR ς ≤ g0sq P.FR ς ^ 4 := by
            calc g0sq P.FR ς = g0sq P.FR ς ^ 1 := (pow_one _).symm
              _ ≤ g0sq P.FR ς ^ 4 := pow_le_pow_right₀ hlt (by norm_num)
          linarith
      refine (hA1i.add ((hg0_int.const_mul (B * (2 * P.FR.κr (-(P.α • V.χL)) ^ 2))).add
          (integrable_const (B * (2 * P.FR.κr (-(P.α • V.χL)) ^ 2) *
            ∫ z, ‖z‖ ^ 2 ∂(multivariateGaussian 0 (P.α • V.QL)))))).mono'
        hPhi_m.aestronglyMeasurable (ae_of_all _ fun ς => ?_)
      rw [Real.norm_eq_abs]
      have hdomz : ∀ z, |Φ ς (P.FR.sol ς (-(P.α • V.χL)) z)| ≤
          A ς + B * (2 * P.FR.κr (-(P.α • V.χL)) ^ 2 * g0sq P.FR ς) +
            B * (2 * P.FR.κr (-(P.α • V.χL)) ^ 2) * ‖z‖ ^ 2 := fun z => by
        have h1 := hgr ς (P.FR.sol ς (-(P.α • V.χL)) z)
        have h2 := sol_sq P.FR (V.sokR P.α) ς z
        have h3 := mul_le_mul_of_nonneg_left h2 hB
        linarith
      have hci : Continuous fun z : EK => Φ ς (P.FR.sol ς (-(P.α • V.χL)) z) :=
        (hΦc ς).comp (cont_sol_fix P.FR (-(P.α • V.χL)) ς)
      have hii : Integrable (fun z => Φ ς (P.FR.sol ς (-(P.α • V.χL)) z)) (multivariateGaussian 0 (P.α • V.QL)) :=
        int_z (P.α • V.QL) hci hdomz
      calc |∫ z, Φ ς (P.FR.sol ς (-(P.α • V.χL)) z) ∂(multivariateGaussian 0 (P.α • V.QL))|
          ≤ ∫ z, |Φ ς (P.FR.sol ς (-(P.α • V.χL)) z)| ∂(multivariateGaussian 0 (P.α • V.QL)) :=
            abs_integral_le_integral_abs
        _ ≤ ∫ z, (A ς + B * (2 * P.FR.κr (-(P.α • V.χL)) ^ 2 * g0sq P.FR ς) +
              B * (2 * P.FR.κr (-(P.α • V.χL)) ^ 2) * ‖z‖ ^ 2) ∂(multivariateGaussian 0 (P.α • V.QL)) :=
            integral_mono hii.abs ((integrable_const _).add (hgz_int.const_mul _)) hdomz
        _ = A ς + (B * (2 * P.FR.κr (-(P.α • V.χL)) ^ 2) * g0sq P.FR ς +
              B * (2 * P.FR.κr (-(P.α • V.χL)) ^ 2) *
                ∫ z, ‖z‖ ^ 2 ∂(multivariateGaussian 0 (P.α • V.QL))) := by
            rw [integral_add (integrable_const _) (hgz_int.const_mul _),
              integral_const, probReal_univ, one_smul, MeasureTheory.integral_const_mul]; ring
    have iAvg : Integrable (fun ς : κ → ΞR => pR⁻¹ * ∑ j, P.PhiR_msr V Φ (ς j)) μR := by
      have mp : ∀ j, MeasurePreserving (Function.eval j) μR P.PR := fun j => measurePreserving_eval _ j
      exact (integrable_finsetSum _ fun j _ => ((mp j).integrable_comp hPhi_int.aestronglyMeasurable).2 hPhi_int).const_mul _
    rw [(int_comp_eval_snd μL μR iAvg).2, int_avg (τ := κ) P.PR hPhi_int]
  set Δ : (ι → ΞL) × (κ → ΞR) → ℝ := fun w => ∫ g, Z s (w, g) ∂γ - ∫ g, Z 0 (w, g) ∂γ
  have hΔi : Integrable Δ μW := iZs.integral_prod_left.sub iZ0.integral_prod_left
  have hΔ_sq : ∀ w, Δ w ^ 2 ≤ 8 * (pR⁻¹ * ∑ j, A (w.2 j) ^ 2) + 8 * (Q.α * B) ^ 2 * P.Mw V 0 w := fun w => by
    have h1 : |∫ g, Z s (w, g) ∂γ| ≤ pR⁻¹ * ∑ j, A (w.2 j) + Q.α * B * Real.sqrt (P.Mw V 0 w) :=
      abs_integral_le_integral_abs.trans (hZ_int_g s hs w).2
    have h2 : |∫ g, Z 0 (w, g) ∂γ| ≤ pR⁻¹ * ∑ j, A (w.2 j) + Q.α * B * Real.sqrt (P.Mw V 0 w) :=
      abs_integral_le_integral_abs.trans (hZ_int_g 0 hs00 w).2
    have h3 : |Δ w| ≤ 2 * (pR⁻¹ * ∑ j, A (w.2 j)) + 2 * (Q.α * B * Real.sqrt (P.Mw V 0 w)) := by
      have := abs_sub (∫ g, Z s (w, g) ∂γ) (∫ g, Z 0 (w, g) ∂γ)
      linarith
    have h4 : (pR⁻¹ * ∑ j, A (w.2 j)) ^ 2 ≤ pR⁻¹ * ∑ j, A (w.2 j) ^ 2 := by
      have hcs : (∑ j : κ, A (w.2 j)) ^ 2 ≤ pR * ∑ j : κ, A (w.2 j) ^ 2 := by
        simpa [Finset.card_univ] using sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset κ)) (f := fun j => A (w.2 j))
      rw [mul_pow, inv_pow]
      calc (pR ^ 2)⁻¹ * (∑ j : κ, A (w.2 j)) ^ 2
          ≤ (pR ^ 2)⁻¹ * (pR * ∑ j : κ, A (w.2 j) ^ 2) := mul_le_mul_of_nonneg_left hcs (by positivity)
        _ = pR⁻¹ * ∑ j : κ, A (w.2 j) ^ 2 := by field_simp [hp.ne']
    have h5 : (Q.α * B * Real.sqrt (P.Mw V 0 w)) ^ 2 = (Q.α * B) ^ 2 * P.Mw V 0 w := by
      rw [mul_pow, Real.sq_sqrt (P.Mw_nonneg V H 0 w)]
    calc Δ w ^ 2 = |Δ w| ^ 2 := (sq_abs _).symm
      _ ≤ (2 * (pR⁻¹ * ∑ j, A (w.2 j)) + 2 * (Q.α * B * Real.sqrt (P.Mw V 0 w))) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) h3 2
      _ ≤ 2 * ((2 * (pR⁻¹ * ∑ j, A (w.2 j))) ^ 2 + (2 * (Q.α * B * Real.sqrt (P.Mw V 0 w))) ^ 2) := by
          nlinarith [sq_nonneg (2 * (pR⁻¹ * ∑ j, A (w.2 j)) - 2 * (Q.α * B * Real.sqrt (P.Mw V 0 w)))]
      _ = 8 * (pR⁻¹ * ∑ j, A (w.2 j)) ^ 2 + 8 * (Q.α * B * Real.sqrt (P.Mw V 0 w)) ^ 2 := by ring
      _ ≤ 8 * (pR⁻¹ * ∑ j, A (w.2 j) ^ 2) + 8 * (Q.α * B) ^ 2 * P.Mw V 0 w := by rw [h5]; linarith
  have hpt : ∀ w, |Δ w| ≤ U w + Q.s * Gᶜ.indicator (fun _ => (1:ℝ)) w +
      (2 * (pR⁻¹ * ∑ j, A (w.2 j) ^ 2) + 2 * (Q.α * B) ^ 2 * P.Mw V 0 w) / Q.s := fun w => by
    have hQ0 : 0 ≤ (2 * (pR⁻¹ * ∑ j, A (w.2 j) ^ 2) + 2 * (Q.α * B) ^ 2 * P.Mw V 0 w) / Q.s := by
      have := P.Mw_nonneg V H 0 w
      have : 0 ≤ pR⁻¹ * ∑ j, A (w.2 j) ^ 2 := by positivity
      positivity
    by_cases hw : w ∈ G
    · have hnot : w ∉ Gᶜ := fun h => h hw
      rw [Set.indicator_of_notMem hnot, mul_zero, add_zero]
      exact (hqu w hw).trans (le_add_of_nonneg_right hQ0)
    · have hmem : w ∈ Gᶜ := hw
      rw [Set.indicator_of_mem hmem, mul_one]
      have hsq := hΔ_sq w
      have ham : |Δ w| ≤ Q.s + Δ w ^ 2 / (4 * Q.s) := by
        have hnn : 0 ≤ (2 * Q.s - |Δ w|) ^ 2 := sq_nonneg _
        have h1 : 4 * Q.s * |Δ w| ≤ 4 * Q.s ^ 2 + Δ w ^ 2 := by
          have : |Δ w| ^ 2 = Δ w ^ 2 := sq_abs _
          nlinarith
        have h4s : 0 < 4 * Q.s := by positivity
        calc |Δ w| = (4 * Q.s * |Δ w|) / (4 * Q.s) := by field_simp [hs0.ne']
          _ ≤ (4 * Q.s ^ 2 + Δ w ^ 2) / (4 * Q.s) := div_le_div_of_nonneg_right h1 h4s.le
          _ = Q.s + Δ w ^ 2 / (4 * Q.s) := by field_simp [hs0.ne']
      have hdiv : Δ w ^ 2 / (4 * Q.s) ≤
          (2 * (pR⁻¹ * ∑ j, A (w.2 j) ^ 2) + 2 * (Q.α * B) ^ 2 * P.Mw V 0 w) / Q.s := by
        calc Δ w ^ 2 / (4 * Q.s)
            ≤ (8 * (pR⁻¹ * ∑ j, A (w.2 j) ^ 2) + 8 * (Q.α * B) ^ 2 * P.Mw V 0 w) / (4 * Q.s) :=
              div_le_div_of_nonneg_right hsq (by positivity)
          _ = (2 * (pR⁻¹ * ∑ j, A (w.2 j) ^ 2) + 2 * (Q.α * B) ^ 2 * P.Mw V 0 w) / Q.s := by ring
      linarith [hU0 w]
  have hind : Integrable (fun w => Q.s * Gᶜ.indicator (fun _ => (1:ℝ)) w) μW :=
    ((integrable_const (1:ℝ)).indicator hGm.compl).const_mul Q.s
  have hQint : Integrable (fun w => (2 * (pR⁻¹ * ∑ j, A (w.2 j) ^ 2) + 2 * (Q.α * B) ^ 2 * P.Mw V 0 w) / Q.s) μW :=
    ((jAR2.const_mul 2).add (iMw0.const_mul (2 * (Q.α * B) ^ 2))).div_const Q.s
  have hLHS : ∫ p, Z s p ∂(P.PJ ι κ) - ∫ ς, P.PhiR_msr V Φ ς ∂P.PR = ∫ w, Δ w ∂μW := by
    rw [← hE0_all, integral_prod _ iZs, integral_prod _ iZ0,
      ← integral_sub iZs.integral_prod_left iZ0.integral_prod_left]
  change |∫ p, Z s p ∂(P.PJ ι κ) - ∫ ς, P.PhiR_msr V Φ ς ∂P.PR| ≤ _
  rw [hLHS]
  calc |∫ w, Δ w ∂μW|
      ≤ ∫ w, |Δ w| ∂μW := abs_integral_le_integral_abs
    _ ≤ ∫ w, (U w + Q.s * Gᶜ.indicator (fun _ => (1:ℝ)) w +
          (2 * (pR⁻¹ * ∑ j, A (w.2 j) ^ 2) + 2 * (Q.α * B) ^ 2 * P.Mw V 0 w) / Q.s) ∂μW :=
        integral_mono hΔi.abs ((hUi.add hind).add hQint) hpt
    _ = ∫ w, U w ∂μW + Q.s * μW.real Gᶜ +
          (2 * ∫ w, pR⁻¹ * ∑ j, A (w.2 j) ^ 2 ∂μW + 2 * (Q.α * B) ^ 2 * ∫ w, P.Mw V 0 w ∂μW) / Q.s := by
        have h1 : ∫ w, (U w + Q.s * Gᶜ.indicator (fun _ => (1:ℝ)) w) ∂μW =
            ∫ w, U w ∂μW + Q.s * μW.real Gᶜ := by
          rw [integral_add hUi hind, MeasureTheory.integral_const_mul,
            MeasureTheory.integral_indicator hGm.compl, setIntegral_const, smul_eq_mul, mul_one]
        have h2 : ∫ w, (2 * (pR⁻¹ * ∑ j, A (w.2 j) ^ 2) + 2 * (Q.α * B) ^ 2 * P.Mw V 0 w) / Q.s ∂μW =
            (2 * ∫ w, pR⁻¹ * ∑ j, A (w.2 j) ^ 2 ∂μW + 2 * (Q.α * B) ^ 2 * ∫ w, P.Mw V 0 w ∂μW) / Q.s := by
          have h2a : ∫ w, (2 * (pR⁻¹ * ∑ j, A (w.2 j) ^ 2) + 2 * (Q.α * B) ^ 2 * P.Mw V 0 w) ∂μW =
              2 * ∫ w, pR⁻¹ * ∑ j, A (w.2 j) ^ 2 ∂μW + 2 * (Q.α * B) ^ 2 * ∫ w, P.Mw V 0 w ∂μW := by
            rw [integral_add (jAR2.const_mul 2) (iMw0.const_mul (2 * (Q.α * B) ^ 2)),
              MeasureTheory.integral_const_mul (2 : ℝ), MeasureTheory.integral_const_mul (2 * (Q.α * B) ^ 2)]
          rw [integral_div, h2a]
        have h12 : Integrable (fun w => U w + Q.s * Gᶜ.indicator (fun _ => (1:ℝ)) w) μW := hUi.add hind
        rw [integral_add h12 hQint, h1, h2]
    _ ≤ ∫ w, U w ∂μW + Q.s * μW.real Gᶜ +
          (2 * ∫ ς, A ς ^ 2 ∂P.PR + 2 * (Q.α * B) ^ 2 * P.MG_msr V Q) / Q.s := by
        rw [eAR2, eAR2']
        gcongr

/-! ### Helper: bad-event probability for `E₁` -/

private lemma E1_meas :
    MeasurableSet {w : (ι → ΞL) × (κ → ΞR) | P.E1 w} := by
  have c1 : Continuous fun w : (ι → ΞL) × (κ → ΞR) => |dev P.PL (g0sq P.FL) w.1| := by
    unfold dev
    exact ((continuous_const.mul (continuous_finsetSum _ fun i _ => (continuous_g0sq P.FL).comp
      ((continuous_apply i).comp continuous_fst))).sub continuous_const).abs
  have c2 : Continuous fun w : (ι → ΞL) × (κ → ΞR) => |dev P.PR (g0sq P.FR) w.2| := by
    unfold dev
    exact ((continuous_const.mul (continuous_finsetSum _ fun j _ => (continuous_g0sq P.FR).comp
      ((continuous_apply j).comp continuous_snd))).sub continuous_const).abs
  exact (measurableSet_le c1.measurable measurable_const).inter
    (measurableSet_le c2.measurable measurable_const)

private lemma E1_compl_le [Nonempty ι] [Nonempty κ] {Q : Consts ι κ}
    (mL : MemLp (g0sq P.FL) 2 P.PL) (mR : MemLp (g0sq P.FR) 2 P.PR) :
    ((Measure.pi fun _ : ι => P.PL).prod (Measure.pi fun _ : κ => P.PR)).real
        {w : (ι → ΞL) × (κ → ΞR) | P.E1 w}ᶜ ≤
      (variance (g0sq P.FL) P.PL + Q.α * variance (g0sq P.FR) P.PR) / nR := by
  have := P.pL; have := P.pR
  have hn := nR_pos Q; have hp := pR_pos Q; have hα := Q.hα
  set μL := Measure.pi fun _ : ι => P.PL
  set μR := Measure.pi fun _ : κ => P.PR
  set μW := μL.prod μR
  have hsub : {w : (ι → ΞL) × (κ → ΞR) | P.E1 w}ᶜ ⊆
      {w | 1 ≤ |dev P.PL (g0sq P.FL) w.1|} ∪ {w | 1 ≤ |dev P.PR (g0sq P.FR) w.2|} := by
    intro w hw
    simp only [Set.mem_compl_iff, Set.mem_setOf_eq, E1, not_and_or, not_le] at hw
    rcases hw with h1 | h2
    · exact Or.inl h1.le
    · exact Or.inr h2.le
  have h1 := (prod_fst_le μL μR {ξ | 1 ≤ |dev P.PL (g0sq P.FL) ξ|}).trans
    (lln_cheb (τ := ι) P.PL mL one_pos)
  have h2 := (prod_snd_le μL μR {ς | 1 ≤ |dev P.PR (g0sq P.FR) ς|}).trans
    (lln_cheb (τ := κ) P.PR mR one_pos)
  have hv1 := variance_nonneg (g0sq P.FL) P.PL
  have hv2 := variance_nonneg (g0sq P.FR) P.PR
  have h3 : μW {w : (ι → ΞL) × (κ → ΞR) | P.E1 w}ᶜ ≤
      ENNReal.ofReal ((variance (g0sq P.FL) P.PL + Q.α * variance (g0sq P.FR) P.PR) / nR) := by
    have heq : variance (g0sq P.FL) P.PL / (nR * 1 ^ 2) + variance (g0sq P.FR) P.PR / (pR * 1 ^ 2) =
        (variance (g0sq P.FL) P.PL + Q.α * variance (g0sq P.FR) P.PR) / nR := by
      have : pR = nR / Q.α := by rw [← np_ratio Q]; field_simp
      rw [this]; field_simp
    rw [← heq, ENNReal.ofReal_add (by positivity) (by positivity)]
    exact (measure_mono hsub).trans ((measure_union_le _ _).trans (add_le_add h1 h2))
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) h3

/-! ### `thm:obs-w2`(iii) annealed, first case (`O(n^{-1/2})`), every `s ∈ [0, 1]` -/

/-- **`thm:nonconvex` / `thm:sgd`, `thm:obs-w2`(iii), annealed first case, `L`-rows, every `s ∈ [0, 1]`**:
`|E n⁻¹ ∑_i φ(ξ_i, ℓ_i(x_s)) - E φ(ξ, ℓ*)| ≤ K / √n`, with `K` independent of `n`. -/
theorem joint_fam_L_s [Nonempty K] [Nonempty ι] [Nonempty κ] {Q : Consts ι κ} (H : P.QHyps Q)
    (hA : S.A.Nonempty) (hV : P.Φ V = V)
    (m4L : Integrable (fun ξ => g0sq P.FL ξ ^ 4) P.PL)
    (m4R : Integrable (fun ς => g0sq P.FR ς ^ 4) P.PR)
    {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1)
    (G : ΞL → RowFn2 K) (hGm : ∀ a, Measurable fun ξ => (G ξ).φ a)
    {b : ΞL → ℝ} (hbc : Measurable b) (hb : ∀ ξ, (G ξ).g₁ ≤ b ξ) (hb4 : Integrable (fun ξ => b ξ ^ 4) P.PL)
    {g2 k1 k2 : ℝ} (hg20 : 0 ≤ g2) (hk10 : 0 ≤ k1) (hk20 : 0 ≤ k2)
    (hg2 : ∀ ξ, (G ξ).g₂ ≤ g2) (hk1 : ∀ ξ, (G ξ).k₁ ≤ k1) (hk2 : ∀ ξ, (G ξ).k₂ ≤ k2)
    (hΦ0 : MemLp (fun ξ => (G ξ).φ 0) 2 P.PL) :
    |∫ p, nR⁻¹ * ∑ i : ι, (G (p.1.1 i)).φ (rowL (Sum.inl i) ((P.inst V p.1.1 p.1.2).core.X (θs s p.2)))
        ∂(P.PJ ι κ) - ∫ ξ, P.PhiL_msr V (fun ξ a => (G ξ).φ a) ξ ∂P.PL| ≤
      (Mask.EFam2 Q K (P.G0 V) (P.Vb V Q 1) (P.Mo V 1) (P.Eb_mean V Q)
          (a := Real.sqrt 2 * (Real.sqrt (∫ x, b x ^ 2 ∂P.PL + 1) + g2)) (b := k1 + k2)
          (by positivity) (by positivity) +
        variance (g0sq P.FL) P.PL + Q.α * variance (g0sq P.FR) P.PR +
        variance (fun x => b x ^ 2) P.PL +
        2 * ∫ x, (|(G x).φ 0| + b x ^ 2 / 2) ^ 2 ∂P.PL + 2 * (1 / 2 + g2) ^ 2 * P.MG_msr V Q) / Q.s := by
  have := P.pL; have := P.pR
  have hn := nR_pos Q; have hs0 := Q.s_pos
  have mL : MemLp (g0sq P.FL) 2 P.PL :=
    memLp_two_of_pow (continuous_g0sq P.FL).aestronglyMeasurable (fun _ => sq_nonneg _) (by norm_num) m4L
  have mR : MemLp (g0sq P.FR) 2 P.PR :=
    memLp_two_of_pow (continuous_g0sq P.FR).aestronglyMeasurable (fun _ => sq_nonneg _) (by norm_num) m4R
  set μL := Measure.pi fun _ : ι => P.PL
  set μR := Measure.pi fun _ : κ => P.PR
  set μW := μL.prod μR
  set Sb := Real.sqrt (∫ x, b x ^ 2 ∂P.PL + 1)
  have hA' : 0 ≤ Real.sqrt 2 * (Sb + g2) := by positivity
  have hB' : 0 ≤ k1 + k2 := by positivity
  have hMo : 0 ≤ P.Mo V 1 := P.Mo_nonneg V H 1
  have hVb : 0 ≤ P.Vb V Q 1 := P.Vb_nonneg V H 1
  set E0 := EFam0 Q K (P.G0 V) (P.Mo V 1) hA' hB'
  set E1s := EFam1 Q K (P.Vb V Q 1) (P.Mo V 1) hA' hB'
  have hE0 : 0 ≤ E0 := EFam0_nonneg Q hMo hA' hB'
  have hE1s : 0 ≤ E1s := EFam1_nonneg Q hVb hA' hB'
  set A : ΞL → ℝ := fun ξ => |(G ξ).φ 0| + b ξ ^ 2 / 2
  set Bc := 1 / 2 + g2
  have hA0 : ∀ ξ, 0 ≤ A ξ := fun ξ => by simp only [A]; positivity
  have hBc : 0 ≤ Bc := by positivity
  have hgr : ∀ ξ a, |(G ξ).φ a| ≤ A ξ + Bc * ‖a‖ ^ 2 := fun ξ a => by
    have h1 := (G ξ).abs_le2 a
    have h2 : (G ξ).g₁ ^ 2 ≤ b ξ ^ 2 := pow_le_pow_left₀ (G ξ).g₁_nonneg (hb ξ) 2
    have h3 := hg2 ξ
    simp only [A, Bc]
    nlinarith [sq_nonneg ‖a‖]
  have hY := memLp_sq_of_four P.PL hbc hb4
  have hA2 : MemLp A 2 P.PL := MemLp.ae_eq (ae_of_all _ fun x => by
    show |(G x).φ 0| + 1 / 2 * b x ^ 2 = A x; simp only [A]; ring) (hΦ0.abs.add (hY.const_mul (1 / 2)))
  set Gb : Set ((ι → ΞL) × (κ → ΞR)) := {w | P.E1 w} ∩ {w | ∑ i : ι, b (w.1 i) ^ 2 / nR ≤ ∫ x, b x ^ 2 ∂P.PL + 1}
  have hGb_m : MeasurableSet Gb := by
    refine (P.E1_meas).inter ?_
    have hm : Measurable fun w : (ι → ΞL) × (κ → ΞR) => ∑ i : ι, b (w.1 i) ^ 2 / nR :=
      Finset.measurable_sum _ fun i _ => ((hbc.comp ((measurable_pi_apply i).comp measurable_fst)).pow_const 2).div_const _
    exact measurableSet_le hm measurable_const
  have hGb_compl : μW.real Gbᶜ ≤
      (variance (g0sq P.FL) P.PL + Q.α * variance (g0sq P.FR) P.PR + variance (fun x => b x ^ 2) P.PL) / nR := by
    have hsub : Gbᶜ ⊆ {w | P.E1 w}ᶜ ∪ {w | ∫ x, b x ^ 2 ∂P.PL + 1 < ∑ i : ι, b (w.1 i) ^ 2 / nR} := by
      intro w hw
      simp only [Gb, Set.mem_compl_iff, Set.mem_inter_iff, Set.mem_setOf_eq, not_and_or, not_le] at hw
      exact hw
    have hbad1 := P.E1_compl_le (Q := Q) mL mR
    have hbad2 : μW.real {w : (ι → ΞL) × (κ → ΞR) | ∫ x, b x ^ 2 ∂P.PL + 1 < ∑ i : ι, b (w.1 i) ^ 2 / nR} ≤
        variance (fun x => b x ^ 2) P.PL / nR := by
      have hsq := sq_bad (τ := ι) P.PL hY
      have hpre : μW {w : (ι → ΞL) × (κ → ΞR) | ∫ x, b x ^ 2 ∂P.PL + 1 < ∑ i : ι, b (w.1 i) ^ 2 / nR} ≤
          μL {ξ : ι → ΞL | ∫ x, b x ^ 2 ∂P.PL + 1 < ∑ i : ι, b (ξ i) ^ 2 / nR} :=
        prod_fst_le μL μR {ξ : ι → ΞL | ∫ x, b x ^ 2 ∂P.PL + 1 < ∑ i : ι, b (ξ i) ^ 2 / nR}
      have hle := hpre.trans (by
        refine (measure_mono fun ξ hξ => ?_).trans hsq
        exact not_le.2 hξ)
      rw [measureReal_def]
      exact ENNReal.toReal_le_of_le_ofReal (div_nonneg (variance_nonneg _ _) hn.le) hle
    have hU_le : μW.real Gbᶜ ≤ μW.real {w | P.E1 w}ᶜ +
        μW.real {w : (ι → ΞL) × (κ → ΞR) | ∫ x, b x ^ 2 ∂P.PL + 1 < ∑ i : ι, b (w.1 i) ^ 2 / nR} :=
      (measureReal_mono hsub (measure_ne_top _ _)).trans (measureReal_union_le _ _)
    calc μW.real Gbᶜ ≤ _ := hU_le
      _ ≤ (variance (g0sq P.FL) P.PL + Q.α * variance (g0sq P.FR) P.PR) / nR +
            variance (fun x => b x ^ 2) P.PL / nR := add_le_add hbad1 hbad2
      _ = _ := by ring
  set U : (ι → ΞL) × (κ → ΞR) → ℝ := fun w => (E0 + E1s * P.Ebw V Q w) / Q.s
  have hU0 : ∀ w, 0 ≤ U w := fun w => by have := P.Ebw_nonneg V Q w; simp only [U]; positivity
  obtain ⟨hEbw_i, hEbw_le⟩ := P.Ebw_integral_le V H mL mR
  have hUi : Integrable U μW := ((integrable_const E0).add (hEbw_i.const_mul E1s)).div_const Q.s
  have hqu : ∀ w ∈ Gb,
      |∫ g, nR⁻¹ * ∑ i : ι, (G (w.1 i)).φ (rowL (Sum.inl i) ((P.inst V w.1 w.2).core.X (θs s g)))
          ∂(gaussPi (NC ι κ K + 1)) -
        ∫ g, nR⁻¹ * ∑ i : ι, (G (w.1 i)).φ (rowL (Sum.inl i) ((P.inst V w.1 w.2).core.X (θs 0 g)))
          ∂(gaussPi (NC ι κ K + 1))| ≤ U w := fun w hw => by
    have hb_inst := (P.inst V w.1 w.2).bhyps H.h3 H.h4 H.hQ
    have hg4 := (P.inst V w.1 w.2).g4
    have h4 : ∀ t ∈ Set.Icc (0:ℝ) 1, ∫ g, Mask.Wt (P.inst V w.1 w.2).core (θs t g) ^ 4
        ∂(gaussPi (NC ι κ K + 1)) ≤ P.Mo V 1 := fun t ht => P.moment4_E1 V H.hα hw.1 ht
    have hB : ∀ t ∈ Set.Ioo (0:ℝ) 1, ‖Mask.βC (P.inst V w.1 w.2).coords t‖ + Q.s⁻¹ ≤
        P.Ebw V Q w * Q.s⁻¹ := fun t ht => P.beta_E1 V H hA hV hw.1 (Set.Ioo_subset_Icc_self ht)
    have h1 : Real.sqrt 2 * Real.sqrt (∑ i : ι, (G (w.1 i)).g₁ ^ 2 / nR) ≤ Real.sqrt 2 * (Sb + g2) := by
      have hsum : ∑ i : ι, (G (w.1 i)).g₁ ^ 2 / nR ≤ ∫ x, b x ^ 2 ∂P.PL + 1 :=
        (sum_le_sum fun i _ => div_le_div_of_nonneg_right
          (pow_le_pow_left₀ (G (w.1 i)).g₁_nonneg (hb (w.1 i)) 2) hn.le).trans hw.2
      have hsq : Real.sqrt (∑ i : ι, (G (w.1 i)).g₁ ^ 2 / nR) ≤ Sb := Real.sqrt_le_sqrt hsum
      exact mul_le_mul_of_nonneg_left (by linarith) (Real.sqrt_nonneg 2)
    have h2 : ∀ i : ι, Real.sqrt 2 * (G (w.1 i)).g₂ ≤ Real.sqrt 2 * (Sb + g2) := fun i =>
      mul_le_mul_of_nonneg_left (by linarith [Real.sqrt_nonneg (∫ x, b x ^ 2 ∂P.PL + 1), hg2 (w.1 i)])
        (Real.sqrt_nonneg 2)
    have h3 : ∀ i : ι, (G (w.1 i)).k₁ ≤ (k1 + k2) * Q.s := fun i => by
      have hQ1 : 1 ≤ Q.s := Q.s_one; have := hk1 (w.1 i); nlinarith
    have h4' : ∀ i : ι, (G (w.1 i)).k₂ ≤ k1 + k2 := fun i => by linarith [hk2 (w.1 i)]
    have h5 : ∑ i : ι, (G (w.1 i)).k₁ / nR ≤ k1 + k2 := by
      calc ∑ i : ι, (G (w.1 i)).k₁ / nR ≤ ∑ _i : ι, k1 / nR :=
            sum_le_sum fun i _ => div_le_div_of_nonneg_right (hk1 (w.1 i)) hn.le
        _ = k1 := by rw [sum_const, card_univ, nsmul_eq_mul]; field_simp [hn.ne']
        _ ≤ k1 + k2 := by linarith
    have h6 : Real.sqrt (∑ i : ι, (G (w.1 i)).k₂ ^ 2 / nR) ≤ k1 + k2 := by
      have hsum : ∑ i : ι, (G (w.1 i)).k₂ ^ 2 / nR ≤ k2 ^ 2 := by
        calc ∑ i : ι, (G (w.1 i)).k₂ ^ 2 / nR ≤ ∑ _i : ι, k2 ^ 2 / nR :=
              sum_le_sum fun i _ => div_le_div_of_nonneg_right
                (pow_le_pow_left₀ (G (w.1 i)).hk₂ (hk2 (w.1 i)) 2) hn.le
          _ = k2 ^ 2 := by rw [sum_const, card_univ, nsmul_eq_mul]; field_simp [hn.ne']
      calc Real.sqrt (∑ i : ι, (G (w.1 i)).k₂ ^ 2 / nR) ≤ Real.sqrt (k2 ^ 2) := Real.sqrt_le_sqrt hsum
        _ = k2 := Real.sqrt_sq hk20
        _ ≤ k1 + k2 := by linarith
    have hr := Mask.rate_famC_L hs hb_inst hg4 h4 hB (fun i => G (w.1 i)) hA' hB' h1 h2 h3 h4' h5 h6
    have habs : |∫ g, nR⁻¹ * ∑ i : ι, (G (w.1 i)).φ (rowL (Sum.inl i) ((P.inst V w.1 w.2).core.X (θs s g)))
          ∂(gaussPi (NC ι κ K + 1)) -
        ∫ g, nR⁻¹ * ∑ i : ι, (G (w.1 i)).φ (rowL (Sum.inl i) ((P.inst V w.1 w.2).core.X (θs 0 g)))
          ∂(gaussPi (NC ι κ K + 1))| ≤
        ∫ g, |nR⁻¹ * ∑ i : ι, (G (w.1 i)).φ (rowL (Sum.inl i) ((P.inst V w.1 w.2).core.X (θs s g))) -
          ∫ g', nR⁻¹ * ∑ i : ι, (G (w.1 i)).φ (rowL (Sum.inl i) ((P.inst V w.1 w.2).core.X (θs 0 g')))
            ∂(gaussPi (NC ι κ K + 1))| ∂(gaussPi (NC ι κ K + 1)) := by
      set f1 := fun g => nR⁻¹ * ∑ i : ι, (G (w.1 i)).φ (rowL (Sum.inl i) ((P.inst V w.1 w.2).core.X (θs s g)))
      set c0 := ∫ g', nR⁻¹ * ∑ i : ι, (G (w.1 i)).φ (rowL (Sum.inl i) ((P.inst V w.1 w.2).core.X (θs 0 g')))
          ∂(gaussPi (NC ι κ K + 1))
      have hf1_int : Integrable f1 (gaussPi (NC ι κ K + 1)) := by
        have hfc : Continuous f1 := continuous_const.mul (continuous_finsetSum _ fun i _ =>
          (continuous_iff_continuousAt.2 fun y => ((G (w.1 i)).hφ y).continuousAt).comp
            ((rowL (Sum.inl i)).continuous.comp
              ((P.inst V w.1 w.2).core.contDiff_X.continuous.comp (continuous_thS s))))
        have hiW2 : Integrable (fun g => Mask.Wt (P.inst V w.1 w.2).core (θs s g) ^ 2)
            (gaussPi (NC ι κ K + 1)) :=
          (Mask.pg_Wt_s _ s 2).integrable (Mask.continuous_Wt_s _ s 2).aestronglyMeasurable
        refine ((integrable_const (nR⁻¹ * ∑ i, A (w.1 i))).add (hiW2.const_mul Bc)).mono'
          hfc.aestronglyMeasurable (ae_of_all _ fun g => ?_)
        rw [Real.norm_eq_abs]
        have h1' : |f1 g| ≤ nR⁻¹ * ∑ i, A (w.1 i) +
            Bc * (nR⁻¹ * ∑ i, ‖rowL (Sum.inl i) ((P.inst V w.1 w.2).core.X (θs s g))‖ ^ 2) := by
          simp only [f1, abs_mul, abs_of_nonneg (inv_nonneg.2 hn.le)]
          calc nR⁻¹ * |∑ i, (G (w.1 i)).φ _| ≤ nR⁻¹ * ∑ i, |(G (w.1 i)).φ _| :=
                mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (by positivity)
            _ ≤ nR⁻¹ * ∑ i, (A (w.1 i) + Bc * ‖rowL (Sum.inl i) _‖ ^ 2) :=
                mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => hgr _ _) (by positivity)
            _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum]; ring
        exact h1'.trans (add_le_add_right (mul_le_mul_of_nonneg_left (P.rowL_sq_le_Wt V Q w s g) hBc) _)
      have : ∫ g, f1 g ∂(gaussPi (NC ι κ K + 1)) - c0 =
          ∫ g, (f1 g - c0) ∂(gaussPi (NC ι κ K + 1)) := by
        rw [integral_sub hf1_int (integrable_const c0), integral_const, probReal_univ, one_smul]
      rw [this]; exact abs_integral_le_integral_abs
    refine habs.trans (hr.trans (le_of_eq ?_))
    unfold Mask.EFamC Mask.VC U E0 E1s
    rw [P.G0C_inst H.hα, P.Vb_inst H.hα, EFam2_eq Q hVb hMo (P.Ebw_nonneg V Q w) hA' hB']
  have hgen := P.joint_gen_L_s V H m4L m4R hs (fun ξ a => (G ξ).φ a)
    (fun ξ => continuous_iff_continuousAt.2 fun y => ((G ξ).hφ y).continuousAt) hGm hA0 hA2 hBc hgr hGb_m hU0 hUi hqu
  refine hgen.trans ?_
  have hUint : ∫ w, U w ∂μW ≤ Mask.EFam2 Q K (P.G0 V) (P.Vb V Q 1) (P.Mo V 1) (P.Eb_mean V Q) hA' hB' / Q.s := by
    simp only [U]
    rw [integral_div, integral_add (integrable_const E0) (hEbw_i.const_mul E1s),
      integral_const, probReal_univ, one_smul, MeasureTheory.integral_const_mul,
      EFam2_eq Q hVb hMo (P.Eb_mean_nonneg V Q) hA' hB']
    gcongr
  have hQbad : Q.s * μW.real Gbᶜ ≤
      (variance (g0sq P.FL) P.PL + Q.α * variance (g0sq P.FR) P.PR + variance (fun x => b x ^ 2) P.PL) / Q.s := by
    calc Q.s * μW.real Gbᶜ
        ≤ Q.s * ((variance (g0sq P.FL) P.PL + Q.α * variance (g0sq P.FR) P.PR +
            variance (fun x => b x ^ 2) P.PL) / nR) := mul_le_mul_of_nonneg_left hGb_compl hs0.le
      _ = (variance (g0sq P.FL) P.PL + Q.α * variance (g0sq P.FR) P.PR +
            variance (fun x => b x ^ 2) P.PL) / Q.s := by
          have : nR = Q.s ^ 2 := (Real.sq_sqrt hn.le).symm
          rw [this]; field_simp [hs0.ne']
  have hsum_eq :
      Mask.EFam2 Q K (P.G0 V) (P.Vb V Q 1) (P.Mo V 1) (P.Eb_mean V Q) hA' hB' / Q.s +
        (variance (g0sq P.FL) P.PL + Q.α * variance (g0sq P.FR) P.PR + variance (fun x => b x ^ 2) P.PL) / Q.s +
        (2 * ∫ x, A x ^ 2 ∂P.PL + 2 * Bc ^ 2 * P.MG_msr V Q) / Q.s =
      (Mask.EFam2 Q K (P.G0 V) (P.Vb V Q 1) (P.Mo V 1) (P.Eb_mean V Q) hA' hB' +
        variance (g0sq P.FL) P.PL + Q.α * variance (g0sq P.FR) P.PR +
        variance (fun x => b x ^ 2) P.PL +
        2 * ∫ x, (|(G x).φ 0| + b x ^ 2 / 2) ^ 2 ∂P.PL + 2 * (1 / 2 + g2) ^ 2 * P.MG_msr V Q) / Q.s := by
    simp only [A, Bc]; ring
  linarith

/-- **`thm:nonconvex` / `thm:sgd`, `thm:obs-w2`(iii), annealed first case, `R`-rows, every `s ∈ [0, 1]`**:
`|E p⁻¹ ∑_j φ(ς_j, ρ_j(x_s)) - E φ(ς, ρ*)| ≤ K / √n`, with `K` independent of `n`. -/
theorem joint_fam_R_s [Nonempty K] [Nonempty ι] [Nonempty κ] {Q : Consts ι κ} (H : P.QHyps Q)
    (hA : S.A.Nonempty) (hV : P.Φ V = V)
    (m4L : Integrable (fun ξ => g0sq P.FL ξ ^ 4) P.PL)
    (m4R : Integrable (fun ς => g0sq P.FR ς ^ 4) P.PR)
    {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1)
    (G : ΞR → RowFn2 K) (hGm : ∀ a, Measurable fun ς => (G ς).φ a)
    {b : ΞR → ℝ} (hbc : Measurable b) (hb : ∀ ς, (G ς).g₁ ≤ b ς) (hb4 : Integrable (fun ς => b ς ^ 4) P.PR)
    {g2 k1 k2 : ℝ} (hg20 : 0 ≤ g2) (hk10 : 0 ≤ k1) (hk20 : 0 ≤ k2)
    (hg2 : ∀ ς, (G ς).g₂ ≤ g2) (hk1 : ∀ ς, (G ς).k₁ ≤ k1) (hk2 : ∀ ς, (G ς).k₂ ≤ k2)
    (hΦ0 : MemLp (fun ς => (G ς).φ 0) 2 P.PR) :
    |∫ p, pR⁻¹ * ∑ j : κ, (G (p.1.2 j)).φ (rowL (Sum.inr j) ((P.inst V p.1.1 p.1.2).core.X (θs s p.2)))
        ∂(P.PJ ι κ) - ∫ ς, P.PhiR_msr V (fun ς a => (G ς).φ a) ς ∂P.PR| ≤
      (Mask.EFam2 Q K (P.G0 V) (P.Vb V Q 1) (P.Mo V 1) (P.Eb_mean V Q)
          (a := Real.sqrt 2 * (Real.sqrt Q.α * Real.sqrt (∫ x, b x ^ 2 ∂P.PR + 1) + Q.α * g2))
          (b := (1 + Q.α) * k1 + (Real.sqrt Q.α + Q.α) * k2)
          (mul_nonneg (Real.sqrt_nonneg _) (add_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (mul_nonneg Q.hα.le hg20)))
          (add_nonneg (mul_nonneg (by linarith [Q.hα]) hk10) (mul_nonneg (add_nonneg (Real.sqrt_nonneg _) Q.hα.le) hk20)) +
        variance (g0sq P.FL) P.PL + Q.α * variance (g0sq P.FR) P.PR +
        Q.α * variance (fun x => b x ^ 2) P.PR +
        2 * ∫ x, (|(G x).φ 0| + b x ^ 2 / 2) ^ 2 ∂P.PR + 2 * (Q.α * (1 / 2 + g2)) ^ 2 * P.MG_msr V Q) / Q.s := by
  have := P.pL; have := P.pR
  have hn := nR_pos Q; have hp := pR_pos Q; have hα := Q.hα; have hs0 := Q.s_pos
  have mL : MemLp (g0sq P.FL) 2 P.PL :=
    memLp_two_of_pow (continuous_g0sq P.FL).aestronglyMeasurable (fun _ => sq_nonneg _) (by norm_num) m4L
  have mR : MemLp (g0sq P.FR) 2 P.PR :=
    memLp_two_of_pow (continuous_g0sq P.FR).aestronglyMeasurable (fun _ => sq_nonneg _) (by norm_num) m4R
  set μL := Measure.pi fun _ : ι => P.PL
  set μR := Measure.pi fun _ : κ => P.PR
  set μW := μL.prod μR
  set Sb := Real.sqrt (∫ x, b x ^ 2 ∂P.PR + 1)
  have hA' : 0 ≤ Real.sqrt 2 * (Real.sqrt Q.α * Sb + Q.α * g2) := by positivity
  have hB' : 0 ≤ (1 + Q.α) * k1 + (Real.sqrt Q.α + Q.α) * k2 := by positivity
  have hMo : 0 ≤ P.Mo V 1 := P.Mo_nonneg V H 1
  have hVb : 0 ≤ P.Vb V Q 1 := P.Vb_nonneg V H 1
  set E0 := EFam0 Q K (P.G0 V) (P.Mo V 1) hA' hB'
  set E1s := EFam1 Q K (P.Vb V Q 1) (P.Mo V 1) hA' hB'
  have hE0 : 0 ≤ E0 := EFam0_nonneg Q hMo hA' hB'
  have hE1s : 0 ≤ E1s := EFam1_nonneg Q hVb hA' hB'
  set A : ΞR → ℝ := fun ς => |(G ς).φ 0| + b ς ^ 2 / 2
  set Bc := 1 / 2 + g2
  have hA0 : ∀ ς, 0 ≤ A ς := fun ς => by simp only [A]; positivity
  have hBc : 0 ≤ Bc := by positivity
  have hgr : ∀ ς a, |(G ς).φ a| ≤ A ς + Bc * ‖a‖ ^ 2 := fun ς a => by
    have h1 := (G ς).abs_le2 a
    have h2 : (G ς).g₁ ^ 2 ≤ b ς ^ 2 := pow_le_pow_left₀ (G ς).g₁_nonneg (hb ς) 2
    have h3 := hg2 ς
    simp only [A, Bc]
    nlinarith [sq_nonneg ‖a‖]
  have hY := memLp_sq_of_four P.PR hbc hb4
  have hA2 : MemLp A 2 P.PR := MemLp.ae_eq (ae_of_all _ fun x => by
    show |(G x).φ 0| + 1 / 2 * b x ^ 2 = A x; simp only [A]; ring) (hΦ0.abs.add (hY.const_mul (1 / 2)))
  set Gb : Set ((ι → ΞL) × (κ → ΞR)) := {w | P.E1 w} ∩ {w | ∑ j : κ, b (w.2 j) ^ 2 / pR ≤ ∫ x, b x ^ 2 ∂P.PR + 1}
  have hGb_m : MeasurableSet Gb := by
    refine (P.E1_meas).inter ?_
    have hm : Measurable fun w : (ι → ΞL) × (κ → ΞR) => ∑ j : κ, b (w.2 j) ^ 2 / pR :=
      Finset.measurable_sum _ fun j _ => ((hbc.comp ((measurable_pi_apply j).comp measurable_snd)).pow_const 2).div_const _
    exact measurableSet_le hm measurable_const
  have hGb_compl : μW.real Gbᶜ ≤
      (variance (g0sq P.FL) P.PL + Q.α * variance (g0sq P.FR) P.PR + Q.α * variance (fun x => b x ^ 2) P.PR) / nR := by
    have hsub : Gbᶜ ⊆ {w | P.E1 w}ᶜ ∪ {w | ∫ x, b x ^ 2 ∂P.PR + 1 < ∑ j : κ, b (w.2 j) ^ 2 / pR} := by
      intro w hw
      simp only [Gb, Set.mem_compl_iff, Set.mem_inter_iff, Set.mem_setOf_eq, not_and_or, not_le] at hw
      exact hw
    have hbad1 := P.E1_compl_le (Q := Q) mL mR
    have hbad2 : μW.real {w : (ι → ΞL) × (κ → ΞR) | ∫ x, b x ^ 2 ∂P.PR + 1 < ∑ j : κ, b (w.2 j) ^ 2 / pR} ≤
        Q.α * variance (fun x => b x ^ 2) P.PR / nR := by
      have hsq := sq_bad (τ := κ) P.PR hY
      have hpre : μW {w : (ι → ΞL) × (κ → ΞR) | ∫ x, b x ^ 2 ∂P.PR + 1 < ∑ j : κ, b (w.2 j) ^ 2 / pR} ≤
          μR {ς : κ → ΞR | ∫ x, b x ^ 2 ∂P.PR + 1 < ∑ j : κ, b (ς j) ^ 2 / pR} :=
        prod_snd_le μL μR {ς : κ → ΞR | ∫ x, b x ^ 2 ∂P.PR + 1 < ∑ j : κ, b (ς j) ^ 2 / pR}
      have hle := hpre.trans (by
        refine (measure_mono fun ς hς => ?_).trans hsq
        exact not_le.2 hς)
      have hp_eq : variance (fun x => b x ^ 2) P.PR / pR = Q.α * variance (fun x => b x ^ 2) P.PR / nR := by
        have : pR = nR / Q.α := by rw [← np_ratio Q]; field_simp
        rw [this]; field_simp
      rw [hp_eq] at hle
      rw [measureReal_def]
      exact ENNReal.toReal_le_of_le_ofReal (div_nonneg (mul_nonneg hα.le (variance_nonneg _ _)) hn.le) hle
    have hU_le : μW.real Gbᶜ ≤ μW.real {w | P.E1 w}ᶜ +
        μW.real {w : (ι → ΞL) × (κ → ΞR) | ∫ x, b x ^ 2 ∂P.PR + 1 < ∑ j : κ, b (w.2 j) ^ 2 / pR} :=
      (measureReal_mono hsub (measure_ne_top _ _)).trans (measureReal_union_le _ _)
    calc μW.real Gbᶜ ≤ _ := hU_le
      _ ≤ (variance (g0sq P.FL) P.PL + Q.α * variance (g0sq P.FR) P.PR) / nR +
            Q.α * variance (fun x => b x ^ 2) P.PR / nR := add_le_add hbad1 hbad2
      _ = _ := by ring
  set U : (ι → ΞL) × (κ → ΞR) → ℝ := fun w => (E0 + E1s * P.Ebw V Q w) / Q.s
  have hU0 : ∀ w, 0 ≤ U w := fun w => by have := P.Ebw_nonneg V Q w; simp only [U]; positivity
  obtain ⟨hEbw_i, hEbw_le⟩ := P.Ebw_integral_le V H mL mR
  have hUi : Integrable U μW := ((integrable_const E0).add (hEbw_i.const_mul E1s)).div_const Q.s
  have hqu : ∀ w ∈ Gb,
      |∫ g, pR⁻¹ * ∑ j : κ, (G (w.2 j)).φ (rowL (Sum.inr j) ((P.inst V w.1 w.2).core.X (θs s g)))
          ∂(gaussPi (NC ι κ K + 1)) -
        ∫ g, pR⁻¹ * ∑ j : κ, (G (w.2 j)).φ (rowL (Sum.inr j) ((P.inst V w.1 w.2).core.X (θs 0 g)))
          ∂(gaussPi (NC ι κ K + 1))| ≤ U w := fun w hw => by
    have hb_inst := (P.inst V w.1 w.2).bhyps H.h3 H.h4 H.hQ
    have hg4 := (P.inst V w.1 w.2).g4
    have h4 : ∀ t ∈ Set.Icc (0:ℝ) 1, ∫ g, Mask.Wt (P.inst V w.1 w.2).core (θs t g) ^ 4
        ∂(gaussPi (NC ι κ K + 1)) ≤ P.Mo V 1 := fun t ht => P.moment4_E1 V H.hα hw.1 ht
    have hB : ∀ t ∈ Set.Ioo (0:ℝ) 1, ‖Mask.βC (P.inst V w.1 w.2).coords t‖ + Q.s⁻¹ ≤
        P.Ebw V Q w * Q.s⁻¹ := fun t ht => P.beta_E1 V H hA hV hw.1 (Set.Ioo_subset_Icc_self ht)
    have h1 : Real.sqrt 2 * Real.sqrt Q.α * Real.sqrt (∑ j : κ, (G (w.2 j)).g₁ ^ 2 / pR) ≤
        Real.sqrt 2 * (Real.sqrt Q.α * Sb + Q.α * g2) := by
      have hsum : ∑ j : κ, (G (w.2 j)).g₁ ^ 2 / pR ≤ ∫ x, b x ^ 2 ∂P.PR + 1 :=
        (sum_le_sum fun j _ => div_le_div_of_nonneg_right
          (pow_le_pow_left₀ (G (w.2 j)).g₁_nonneg (hb (w.2 j)) 2) hp.le).trans hw.2
      have hsq : Real.sqrt (∑ j : κ, (G (w.2 j)).g₁ ^ 2 / pR) ≤ Sb := Real.sqrt_le_sqrt hsum
      have h1' : Real.sqrt Q.α * Real.sqrt (∑ j : κ, (G (w.2 j)).g₁ ^ 2 / pR) ≤ Real.sqrt Q.α * Sb + Q.α * g2 := by
        have := mul_le_mul_of_nonneg_left hsq (Real.sqrt_nonneg Q.α)
        nlinarith [mul_nonneg hα.le hg20]
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left h1' (Real.sqrt_nonneg 2)
    have h2 : ∀ j : κ, Real.sqrt 2 * (Q.α * (G (w.2 j)).g₂) ≤
        Real.sqrt 2 * (Real.sqrt Q.α * Sb + Q.α * g2) := fun j =>
      mul_le_mul_of_nonneg_left (by nlinarith [mul_nonneg (Real.sqrt_nonneg Q.α) (Real.sqrt_nonneg (∫ x, b x ^ 2 ∂P.PR + 1)), hg2 (w.2 j)])
        (Real.sqrt_nonneg 2)
    have h3 : ∀ j : κ, Q.α * (G (w.2 j)).k₁ ≤ ((1 + Q.α) * k1 + (Real.sqrt Q.α + Q.α) * k2) * Q.s := fun j => by
      have hQ1 : 1 ≤ Q.s := Q.s_one; have := hk1 (w.2 j)
      have hnn : 0 ≤ (Real.sqrt Q.α + Q.α) * k2 := by positivity
      nlinarith
    have h4' : ∀ j : κ, Q.α * (G (w.2 j)).k₂ ≤ (1 + Q.α) * k1 + (Real.sqrt Q.α + Q.α) * k2 := fun j => by
      have := hk2 (w.2 j)
      have hnn1 : 0 ≤ (1 + Q.α) * k1 := by positivity
      have hnn2 : 0 ≤ Real.sqrt Q.α * k2 := by positivity
      nlinarith
    have h5 : ∑ j : κ, (G (w.2 j)).k₁ / pR ≤ (1 + Q.α) * k1 + (Real.sqrt Q.α + Q.α) * k2 := by
      calc ∑ j : κ, (G (w.2 j)).k₁ / pR ≤ ∑ _j : κ, k1 / pR :=
            sum_le_sum fun j _ => div_le_div_of_nonneg_right (hk1 (w.2 j)) hp.le
        _ = k1 := by rw [sum_const, card_univ, nsmul_eq_mul]; field_simp [hp.ne']
        _ ≤ (1 + Q.α) * k1 + (Real.sqrt Q.α + Q.α) * k2 := by
            have hnn1 : 0 ≤ Q.α * k1 := by positivity
            have hnn2 : 0 ≤ (Real.sqrt Q.α + Q.α) * k2 := by positivity
            linarith
    have h6 : Real.sqrt Q.α * Real.sqrt (∑ j : κ, (G (w.2 j)).k₂ ^ 2 / pR) ≤
        (1 + Q.α) * k1 + (Real.sqrt Q.α + Q.α) * k2 := by
      have hsum : ∑ j : κ, (G (w.2 j)).k₂ ^ 2 / pR ≤ k2 ^ 2 := by
        calc ∑ j : κ, (G (w.2 j)).k₂ ^ 2 / pR ≤ ∑ _j : κ, k2 ^ 2 / pR :=
              sum_le_sum fun j _ => div_le_div_of_nonneg_right
                (pow_le_pow_left₀ (G (w.2 j)).hk₂ (hk2 (w.2 j)) 2) hp.le
          _ = k2 ^ 2 := by rw [sum_const, card_univ, nsmul_eq_mul]; field_simp [hp.ne']
      calc Real.sqrt Q.α * Real.sqrt (∑ j : κ, (G (w.2 j)).k₂ ^ 2 / pR)
          ≤ Real.sqrt Q.α * Real.sqrt (k2 ^ 2) := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hsum) (Real.sqrt_nonneg _)
        _ = Real.sqrt Q.α * k2 := by rw [Real.sqrt_sq hk20]
        _ ≤ (1 + Q.α) * k1 + (Real.sqrt Q.α + Q.α) * k2 := by
            have hnn1 : 0 ≤ (1 + Q.α) * k1 := by positivity
            have hnn2 : 0 ≤ Q.α * k2 := by positivity
            linarith
    have hr := Mask.rate_famC_R hs hb_inst hg4 h4 hB (fun j => G (w.2 j)) hA' hB' h1 h2 h3 h4' h5 h6
    have habs : |∫ g, pR⁻¹ * ∑ j : κ, (G (w.2 j)).φ (rowL (Sum.inr j) ((P.inst V w.1 w.2).core.X (θs s g)))
          ∂(gaussPi (NC ι κ K + 1)) -
        ∫ g, pR⁻¹ * ∑ j : κ, (G (w.2 j)).φ (rowL (Sum.inr j) ((P.inst V w.1 w.2).core.X (θs 0 g)))
          ∂(gaussPi (NC ι κ K + 1))| ≤
        ∫ g, |pR⁻¹ * ∑ j : κ, (G (w.2 j)).φ (rowL (Sum.inr j) ((P.inst V w.1 w.2).core.X (θs s g))) -
          ∫ g', pR⁻¹ * ∑ j : κ, (G (w.2 j)).φ (rowL (Sum.inr j) ((P.inst V w.1 w.2).core.X (θs 0 g')))
            ∂(gaussPi (NC ι κ K + 1))| ∂(gaussPi (NC ι κ K + 1)) := by
      set f1 := fun g => pR⁻¹ * ∑ j : κ, (G (w.2 j)).φ (rowL (Sum.inr j) ((P.inst V w.1 w.2).core.X (θs s g)))
      set c0 := ∫ g', pR⁻¹ * ∑ j : κ, (G (w.2 j)).φ (rowL (Sum.inr j) ((P.inst V w.1 w.2).core.X (θs 0 g')))
          ∂(gaussPi (NC ι κ K + 1))
      have hf1_int : Integrable f1 (gaussPi (NC ι κ K + 1)) := by
        have hfc : Continuous f1 := continuous_const.mul (continuous_finsetSum _ fun j _ =>
          (continuous_iff_continuousAt.2 fun y => ((G (w.2 j)).hφ y).continuousAt).comp
            ((rowL (Sum.inr j)).continuous.comp
              ((P.inst V w.1 w.2).core.contDiff_X.continuous.comp (continuous_thS s))))
        have hiW2 : Integrable (fun g => Mask.Wt (P.inst V w.1 w.2).core (θs s g) ^ 2)
            (gaussPi (NC ι κ K + 1)) :=
          (Mask.pg_Wt_s _ s 2).integrable (Mask.continuous_Wt_s _ s 2).aestronglyMeasurable
        refine ((integrable_const (pR⁻¹ * ∑ j, A (w.2 j))).add (hiW2.const_mul (Q.α * Bc))).mono'
          hfc.aestronglyMeasurable (ae_of_all _ fun g => ?_)
        rw [Real.norm_eq_abs]
        have h1' : |f1 g| ≤ pR⁻¹ * ∑ j, A (w.2 j) +
            Bc * (pR⁻¹ * ∑ j, ‖rowL (Sum.inr j) ((P.inst V w.1 w.2).core.X (θs s g))‖ ^ 2) := by
          simp only [f1, abs_mul, abs_of_nonneg (inv_nonneg.2 hp.le)]
          calc pR⁻¹ * |∑ j, (G (w.2 j)).φ _| ≤ pR⁻¹ * ∑ j, |(G (w.2 j)).φ _| :=
                mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (by positivity)
            _ ≤ pR⁻¹ * ∑ j, (A (w.2 j) + Bc * ‖rowL (Sum.inr j) _‖ ^ 2) :=
                mul_le_mul_of_nonneg_left (sum_le_sum fun j _ => hgr _ _) (by positivity)
            _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum]; ring
        have h2' : Bc * (pR⁻¹ * ∑ j, ‖rowL (Sum.inr j) ((P.inst V w.1 w.2).core.X (θs s g))‖ ^ 2) ≤
            Q.α * Bc * Mask.Wt (P.inst V w.1 w.2).core (θs s g) ^ 2 := by
          calc Bc * (pR⁻¹ * ∑ j, ‖rowL (Sum.inr j) ((P.inst V w.1 w.2).core.X (θs s g))‖ ^ 2)
              ≤ Bc * (Q.α * Mask.Wt (P.inst V w.1 w.2).core (θs s g) ^ 2) :=
                mul_le_mul_of_nonneg_left (P.rowR_sq_le_Wt V Q w s g) hBc
            _ = Q.α * Bc * Mask.Wt (P.inst V w.1 w.2).core (θs s g) ^ 2 := by ring
        exact h1'.trans (add_le_add_right h2' _)
      have : ∫ g, f1 g ∂(gaussPi (NC ι κ K + 1)) - c0 =
          ∫ g, (f1 g - c0) ∂(gaussPi (NC ι κ K + 1)) := by
        rw [integral_sub hf1_int (integrable_const c0), integral_const, probReal_univ, one_smul]
      rw [this]; exact abs_integral_le_integral_abs
    refine habs.trans (hr.trans (le_of_eq ?_))
    unfold Mask.EFamC Mask.VC U E0 E1s
    rw [P.G0C_inst H.hα, P.Vb_inst H.hα, EFam2_eq Q hVb hMo (P.Ebw_nonneg V Q w) hA' hB']
  have hgen := P.joint_gen_R_s V H m4L m4R hs (fun ς a => (G ς).φ a)
    (fun ς => continuous_iff_continuousAt.2 fun y => ((G ς).hφ y).continuousAt) hGm hA0 hA2 hBc hgr hGb_m hU0 hUi hqu
  refine hgen.trans ?_
  have hUint : ∫ w, U w ∂μW ≤ Mask.EFam2 Q K (P.G0 V) (P.Vb V Q 1) (P.Mo V 1) (P.Eb_mean V Q) hA' hB' / Q.s := by
    simp only [U]
    rw [integral_div, integral_add (integrable_const E0) (hEbw_i.const_mul E1s),
      integral_const, probReal_univ, one_smul, MeasureTheory.integral_const_mul,
      EFam2_eq Q hVb hMo (P.Eb_mean_nonneg V Q) hA' hB']
    gcongr
  have hQbad : Q.s * μW.real Gbᶜ ≤
      (variance (g0sq P.FL) P.PL + Q.α * variance (g0sq P.FR) P.PR + Q.α * variance (fun x => b x ^ 2) P.PR) / Q.s := by
    calc Q.s * μW.real Gbᶜ
        ≤ Q.s * ((variance (g0sq P.FL) P.PL + Q.α * variance (g0sq P.FR) P.PR +
            Q.α * variance (fun x => b x ^ 2) P.PR) / nR) := mul_le_mul_of_nonneg_left hGb_compl hs0.le
      _ = (variance (g0sq P.FL) P.PL + Q.α * variance (g0sq P.FR) P.PR +
            Q.α * variance (fun x => b x ^ 2) P.PR) / Q.s := by
          have : nR = Q.s ^ 2 := (Real.sq_sqrt hn.le).symm
          rw [this]; field_simp [hs0.ne']
  have hsum_eq :
      Mask.EFam2 Q K (P.G0 V) (P.Vb V Q 1) (P.Mo V 1) (P.Eb_mean V Q) hA' hB' / Q.s +
        (variance (g0sq P.FL) P.PL + Q.α * variance (g0sq P.FR) P.PR + Q.α * variance (fun x => b x ^ 2) P.PR) / Q.s +
        (2 * ∫ x, A x ^ 2 ∂P.PR + 2 * (Q.α * Bc) ^ 2 * P.MG_msr V Q) / Q.s =
      (Mask.EFam2 Q K (P.G0 V) (P.Vb V Q 1) (P.Mo V 1) (P.Eb_mean V Q) hA' hB' +
        variance (g0sq P.FL) P.PL + Q.α * variance (g0sq P.FR) P.PR +
        Q.α * variance (fun x => b x ^ 2) P.PR +
        2 * ∫ x, (|(G x).φ 0| + b x ^ 2 / 2) ^ 2 ∂P.PR + 2 * (Q.α * (1 / 2 + g2)) ^ 2 * P.MG_msr V Q) / Q.s := by
    simp only [A, Bc]; ring
  linarith

/-! ### `thm:obs-w2`(iii) annealed, pseudo-Lipschitz (`O(n^{-1/4})`), every `s ∈ [0, 1]` -/

/-- **`thm:nonconvex` / `thm:sgd`, `thm:obs-w2`(iii), annealed pseudo-Lipschitz, `L`-rows, every `s ∈ [0, 1]`**:
`|E n⁻¹ ∑_i Φ(ξ_i, ℓ_i(x_s)) - E Φ(ξ, ℓ*)| ≤ K₁ / n^{1/4} + K₂ / √n`, with `K₁, K₂` independent of `n`. -/
theorem joint_plip_L_s [Nonempty K] [Nonempty ι] [Nonempty κ] {Q : Consts ι κ} (H : P.QHyps Q)
    (hA : S.A.Nonempty) (hV : P.Φ V = V)
    (m4L : Integrable (fun ξ => g0sq P.FL ξ ^ 4) P.PL)
    (m4R : Integrable (fun ς => g0sq P.FR ς ^ 4) P.PR)
    {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1)
    (Φ : ΞL → EK → ℝ) (hΦm : ∀ a, Measurable fun ξ => Φ ξ a)
    {β : ΞL → ℝ} (hβm : Measurable β) (hβ0 : ∀ ξ, 0 ≤ β ξ)
    {L : ℝ} (hL : 0 ≤ L) (hpl : ∀ ξ, IsPLip (Φ ξ) L (β ξ))
    (hβ4 : Integrable (fun ξ => (β ξ + 3) ^ 4) P.PL)
    (hΦ0 : MemLp (fun ξ => Φ ξ 0) 2 P.PL) :
    let Sβ := Real.sqrt (∫ x, (β x + 3) ^ 2 ∂P.PL + 1)
    |∫ p, nR⁻¹ * ∑ i : ι, Φ (p.1.1 i) (rowL (Sum.inl i) ((P.inst V p.1.1 p.1.2).core.X (θs s p.2)))
        ∂(P.PJ ι κ) - ∫ ξ, P.PhiL_msr V Φ ξ ∂P.PL| ≤
      (2 * (L * (Sβ + 2) * P.Mo V 1) +
        Mask.EFam2 Q K (P.G0 V) (P.Vb V Q 1) (P.Mo V 1) (P.Eb_mean V Q)
          (plA_L hL (Real.sqrt_nonneg (∫ x, (β x + 3) ^ 2 ∂P.PL + 1)))
          (plB_L (K := K) hL (Real.sqrt_nonneg (∫ x, (β x + 3) ^ 2 ∂P.PL + 1)))) / Real.sqrt Q.s +
      (variance (g0sq P.FL) P.PL + Q.α * variance (g0sq P.FR) P.PR +
        variance (fun x => (β x + 3) ^ 2) P.PL +
        2 * ∫ x, (|Φ x 0| + L * β x ^ 2 / 2) ^ 2 ∂P.PL + 2 * (3 * L / 2) ^ 2 * P.MG_msr V Q) / Q.s := by
  intro Sβ
  have := P.pL; have := P.pR
  have hn := nR_pos Q; have hs0 := Q.s_pos
  have mL : MemLp (g0sq P.FL) 2 P.PL :=
    memLp_two_of_pow (continuous_g0sq P.FL).aestronglyMeasurable (fun _ => sq_nonneg _) (by norm_num) m4L
  have mR : MemLp (g0sq P.FR) 2 P.PR :=
    memLp_two_of_pow (continuous_g0sq P.FR).aestronglyMeasurable (fun _ => sq_nonneg _) (by norm_num) m4R
  set μL := Measure.pi fun _ : ι => P.PL
  set μR := Measure.pi fun _ : κ => P.PR
  set μW := μL.prod μR
  have hSβ : 0 ≤ Sβ := Real.sqrt_nonneg _
  have hA' := plA_L hL hSβ
  have hB' := plB_L (K := K) hL hSβ
  have hMo : 0 ≤ P.Mo V 1 := P.Mo_nonneg V H 1
  have hVb : 0 ≤ P.Vb V Q 1 := P.Vb_nonneg V H 1
  set E0 := EFam0 Q K (P.G0 V) (P.Mo V 1) hA' hB'
  set E1s := EFam1 Q K (P.Vb V Q 1) (P.Mo V 1) hA' hB'
  have hE0 : 0 ≤ E0 := EFam0_nonneg Q hMo hA' hB'
  have hE1s : 0 ≤ E1s := EFam1_nonneg Q hVb hA' hB'
  have hΦc : ∀ ξ, Continuous (Φ ξ) := fun ξ => by
    rw [Metric.continuous_iff]
    intro a ε hε
    set M := L * (β ξ + 2 * ‖a‖ + 1) + 1
    have hM : 0 < M := by have := hβ0 ξ; positivity
    refine ⟨min 1 (ε / M), lt_min one_pos (div_pos hε hM), fun b hb => ?_⟩
    rw [Real.dist_eq]
    have hb1 : ‖b - a‖ < 1 := by simpa [dist_eq_norm] using hb.trans_le (min_le_left _ _)
    have hb2 : ‖b - a‖ < ε / M := by simpa [dist_eq_norm] using hb.trans_le (min_le_right _ _)
    have hnb : ‖b‖ ≤ ‖a‖ + 1 := by
      calc ‖b‖ = ‖(b - a) + a‖ := by abel_nf
        _ ≤ ‖b - a‖ + ‖a‖ := norm_add_le _ _
        _ ≤ 1 + ‖a‖ := by linarith
        _ = ‖a‖ + 1 := add_comm _ _
    have h1 := hpl ξ b a
    have h2 : L * (β ξ + ‖b‖ + ‖a‖) ≤ M := by
      have : β ξ + ‖b‖ + ‖a‖ ≤ β ξ + 2 * ‖a‖ + 1 := by linarith
      have := mul_le_mul_of_nonneg_left this hL
      linarith
    calc |Φ ξ b - Φ ξ a| ≤ L * (β ξ + ‖b‖ + ‖a‖) * ‖b - a‖ := h1
      _ ≤ M * ‖b - a‖ := mul_le_mul_of_nonneg_right h2 (norm_nonneg _)
      _ < M * (ε / M) := mul_lt_mul_of_pos_left hb2 hM
      _ = ε := mul_div_cancel₀ ε hM.ne'
  set A : ΞL → ℝ := fun ξ => |Φ ξ 0| + L * β ξ ^ 2 / 2
  set Bc := 3 * L / 2
  have hA0 : ∀ ξ, 0 ≤ A ξ := fun ξ => by simp only [A]; positivity
  have hBc : 0 ≤ Bc := by positivity
  have hgr : ∀ ξ a, |Φ ξ a| ≤ A ξ + Bc * ‖a‖ ^ 2 := fun ξ a => by
    have h1 := hpl ξ a 0
    simp only [norm_zero, add_zero, sub_zero] at h1
    have h2 : |Φ ξ a| - |Φ ξ 0| ≤ |Φ ξ a - Φ ξ 0| := abs_sub_abs_le_abs_sub _ _
    have h3 : β ξ * ‖a‖ ≤ β ξ ^ 2 / 2 + ‖a‖ ^ 2 / 2 := by nlinarith [sq_nonneg (β ξ - ‖a‖)]
    simp only [A, Bc]
    nlinarith [mul_le_mul_of_nonneg_left h3 hL]
  have hβ2_mem : MemLp (fun ξ => β ξ ^ 2) 2 P.PL := by
    have h4 : Integrable (fun ξ => β ξ ^ 4) P.PL :=
      hβ4.mono' (hβm.pow_const 4).aestronglyMeasurable (ae_of_all _ fun ξ => by
        rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (hβ0 ξ) 4)]
        exact pow_le_pow_left₀ (hβ0 ξ) (by linarith) 4)
    exact memLp_sq_of_four P.PL hβm h4
  have hA2 : MemLp A 2 P.PL := MemLp.ae_eq (ae_of_all _ fun x => by
    show |Φ x 0| + (L / 2) * β x ^ 2 = A x; simp only [A]; ring) (hΦ0.abs.add (hβ2_mem.const_mul (L / 2)))
  set Gb : Set ((ι → ΞL) × (κ → ΞR)) := {w | P.E1 w} ∩ {w | Bβ (fun i => β (w.1 i)) ≤ Sβ}
  have hGb_m : MeasurableSet Gb := by
    refine (P.E1_meas).inter ?_
    have hm : Measurable fun w : (ι → ΞL) × (κ → ΞR) => Bβ (fun i => β (w.1 i)) := by
      unfold Bβ
      exact (Finset.measurable_sum _ fun i _ =>
        (((hβm.comp ((measurable_pi_apply i).comp measurable_fst)).add measurable_const).pow_const 2).div_const _).sqrt
    exact measurableSet_le hm measurable_const
  have hGb_compl : μW.real Gbᶜ ≤
      (variance (g0sq P.FL) P.PL + Q.α * variance (g0sq P.FR) P.PR + variance (fun x => (β x + 3) ^ 2) P.PL) / nR := by
    have hsub : Gbᶜ ⊆ {w | P.E1 w}ᶜ ∪ {w | Sβ < Bβ (fun i => β (w.1 i))} := by
      intro w hw
      simp only [Gb, Set.mem_compl_iff, Set.mem_inter_iff, Set.mem_setOf_eq, not_and_or, not_le] at hw
      exact hw
    have hbad1 := P.E1_compl_le (Q := Q) mL mR
    have hbad2 : μW.real {w : (ι → ΞL) × (κ → ΞR) | Sβ < Bβ (fun i => β (w.1 i))} ≤
        variance (fun x => (β x + 3) ^ 2) P.PL / nR := by
      have hBbad := Bβ_bad (ι := ι) P.PL (memLp_sq_of_four P.PL (hβm.add measurable_const) hβ4)
      have hpre : μW {w : (ι → ΞL) × (κ → ΞR) | Sβ < Bβ (fun i => β (w.1 i))} ≤
          μL {ξ : ι → ΞL | Sβ < Bβ (fun i => β (ξ i))} :=
        prod_fst_le μL μR {ξ : ι → ΞL | Sβ < Bβ (fun i => β (ξ i))}
      have hle := hpre.trans (by
        refine (measure_mono fun ξ hξ => ?_).trans hBbad
        exact not_le.2 hξ)
      rw [measureReal_def]
      exact ENNReal.toReal_le_of_le_ofReal (div_nonneg (variance_nonneg _ _) hn.le) hle
    have hU_le : μW.real Gbᶜ ≤ μW.real {w | P.E1 w}ᶜ +
        μW.real {w : (ι → ΞL) × (κ → ΞR) | Sβ < Bβ (fun i => β (w.1 i))} :=
      (measureReal_mono hsub (measure_ne_top _ _)).trans (measureReal_union_le _ _)
    calc μW.real Gbᶜ ≤ _ := hU_le
      _ ≤ (variance (g0sq P.FL) P.PL + Q.α * variance (g0sq P.FR) P.PR) / nR +
            variance (fun x => (β x + 3) ^ 2) P.PL / nR := add_le_add hbad1 hbad2
      _ = _ := by ring
  set U : (ι → ΞL) × (κ → ΞR) → ℝ := fun w =>
    (2 * (L * (Sβ + 2) * P.Mo V 1) + (E0 + E1s * P.Ebw V Q w)) / Real.sqrt Q.s
  have hU0 : ∀ w, 0 ≤ U w := fun w => by have := P.Ebw_nonneg V Q w; simp only [U]; positivity
  obtain ⟨hEbw_i, hEbw_le⟩ := P.Ebw_integral_le V H mL mR
  have hUi : Integrable U μW :=
    ((integrable_const _).add ((integrable_const E0).add (hEbw_i.const_mul E1s))).div_const _
  obtain ⟨hδ, hδ1, hopt⟩ := delta_opt Q
  have hqu : ∀ w ∈ Gb,
      |∫ g, nR⁻¹ * ∑ i : ι, Φ (w.1 i) (rowL (Sum.inl i) ((P.inst V w.1 w.2).core.X (θs s g)))
          ∂(gaussPi (NC ι κ K + 1)) -
        ∫ g, nR⁻¹ * ∑ i : ι, Φ (w.1 i) (rowL (Sum.inl i) ((P.inst V w.1 w.2).core.X (θs 0 g)))
          ∂(gaussPi (NC ι κ K + 1))| ≤ U w := fun w hw => by
    have hb_inst := (P.inst V w.1 w.2).bhyps H.h3 H.h4 H.hQ
    have hg4 := (P.inst V w.1 w.2).g4
    have h4 : ∀ t ∈ Set.Icc (0:ℝ) 1, ∫ g, Mask.Wt (P.inst V w.1 w.2).core (θs t g) ^ 4
        ∂(gaussPi (NC ι κ K + 1)) ≤ P.Mo V 1 := fun t ht => P.moment4_E1 V H.hα hw.1 ht
    have hB : ∀ t ∈ Set.Ioo (0:ℝ) 1, ‖Mask.βC (P.inst V w.1 w.2).coords t‖ + Q.s⁻¹ ≤
        P.Ebw V Q w * Q.s⁻¹ := fun t ht => P.beta_E1 V H hA hV hw.1 (Set.Ioo_subset_Icc_self ht)
    have hr := Mask.rate_plipC_L hs hb_inst hg4 h4 hB hL (fun i => hβ0 (w.1 i)) (fun i => hpl (w.1 i))
      hSβ hw.2 hδ hδ1
    have habs : |∫ g, nR⁻¹ * ∑ i : ι, Φ (w.1 i) (rowL (Sum.inl i) ((P.inst V w.1 w.2).core.X (θs s g)))
          ∂(gaussPi (NC ι κ K + 1)) -
        ∫ g, nR⁻¹ * ∑ i : ι, Φ (w.1 i) (rowL (Sum.inl i) ((P.inst V w.1 w.2).core.X (θs 0 g)))
          ∂(gaussPi (NC ι κ K + 1))| ≤
        ∫ g, |nR⁻¹ * ∑ i : ι, Φ (w.1 i) (rowL (Sum.inl i) ((P.inst V w.1 w.2).core.X (θs s g))) -
          ∫ g', nR⁻¹ * ∑ i : ι, Φ (w.1 i) (rowL (Sum.inl i) ((P.inst V w.1 w.2).core.X (θs 0 g')))
            ∂(gaussPi (NC ι κ K + 1))| ∂(gaussPi (NC ι κ K + 1)) := by
      set f1 := fun g => nR⁻¹ * ∑ i : ι, Φ (w.1 i) (rowL (Sum.inl i) ((P.inst V w.1 w.2).core.X (θs s g)))
      set c0 := ∫ g', nR⁻¹ * ∑ i : ι, Φ (w.1 i) (rowL (Sum.inl i) ((P.inst V w.1 w.2).core.X (θs 0 g')))
          ∂(gaussPi (NC ι κ K + 1))
      have hf1_int : Integrable f1 (gaussPi (NC ι κ K + 1)) := by
        have hfc : Continuous f1 := continuous_const.mul (continuous_finsetSum _ fun i _ =>
          (hΦc (w.1 i)).comp ((rowL (Sum.inl i)).continuous.comp
            ((P.inst V w.1 w.2).core.contDiff_X.continuous.comp (continuous_thS s))))
        have hiW2 : Integrable (fun g => Mask.Wt (P.inst V w.1 w.2).core (θs s g) ^ 2)
            (gaussPi (NC ι κ K + 1)) :=
          (Mask.pg_Wt_s _ s 2).integrable (Mask.continuous_Wt_s _ s 2).aestronglyMeasurable
        refine ((integrable_const (nR⁻¹ * ∑ i, A (w.1 i))).add (hiW2.const_mul Bc)).mono'
          hfc.aestronglyMeasurable (ae_of_all _ fun g => ?_)
        rw [Real.norm_eq_abs]
        have h1' : |f1 g| ≤ nR⁻¹ * ∑ i, A (w.1 i) +
            Bc * (nR⁻¹ * ∑ i, ‖rowL (Sum.inl i) ((P.inst V w.1 w.2).core.X (θs s g))‖ ^ 2) := by
          simp only [f1, abs_mul, abs_of_nonneg (inv_nonneg.2 hn.le)]
          calc nR⁻¹ * |∑ i, Φ (w.1 i) _| ≤ nR⁻¹ * ∑ i, |Φ (w.1 i) _| :=
                mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (by positivity)
            _ ≤ nR⁻¹ * ∑ i, (A (w.1 i) + Bc * ‖rowL (Sum.inl i) _‖ ^ 2) :=
                mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => hgr _ _) (by positivity)
            _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum]; ring
        exact h1'.trans (add_le_add_right (mul_le_mul_of_nonneg_left (P.rowL_sq_le_Wt V Q w s g) hBc) _)
      have : ∫ g, f1 g ∂(gaussPi (NC ι κ K + 1)) - c0 =
          ∫ g, (f1 g - c0) ∂(gaussPi (NC ι κ K + 1)) := by
        rw [integral_sub hf1_int (integrable_const c0), integral_const, probReal_univ, one_smul]
      rw [this]; exact abs_integral_le_integral_abs
    refine habs.trans (hr.trans (le_of_eq ?_))
    rw [hopt]
    have hEeq : Mask.EPLC (P.inst V w.1 w.2).coords Q (P.Mo V 1) (P.Ebw V Q w) hSβ hL =
        E0 + E1s * P.Ebw V Q w := by
      unfold Mask.EPLC Mask.EFamC Mask.VC E0 E1s
      rw [P.G0C_inst H.hα, P.Vb_inst H.hα, EFam2_eq Q hVb hMo (P.Ebw_nonneg V Q w) hA' hB']
    rw [hEeq]
  have hgen := P.joint_gen_L_s V H m4L m4R hs Φ hΦc hΦm hA0 hA2 hBc hgr hGb_m hU0 hUi hqu
  refine hgen.trans ?_
  have hUint : ∫ w, U w ∂μW ≤
      (2 * (L * (Sβ + 2) * P.Mo V 1) +
        Mask.EFam2 Q K (P.G0 V) (P.Vb V Q 1) (P.Mo V 1) (P.Eb_mean V Q) hA' hB') / Real.sqrt Q.s := by
    have hUeq : ∫ w, U w ∂μW = (2 * (L * (Sβ + 2) * P.Mo V 1) + (E0 + E1s * ∫ w, P.Ebw V Q w ∂μW)) / Real.sqrt Q.s := by
      simp only [U]
      have h1 : ∫ w, (E0 + E1s * P.Ebw V Q w) ∂μW = E0 + E1s * ∫ w, P.Ebw V Q w ∂μW := by
        rw [integral_add (integrable_const E0) (hEbw_i.const_mul E1s),
          integral_const, probReal_univ, one_smul, MeasureTheory.integral_const_mul]
      have h2i : Integrable (fun w => E0 + E1s * P.Ebw V Q w) μW :=
        (integrable_const E0).add (hEbw_i.const_mul E1s)
      rw [integral_div, integral_add (integrable_const (2 * (L * (Sβ + 2) * P.Mo V 1))) h2i,
        integral_const, probReal_univ, one_smul, h1]
    rw [hUeq, EFam2_eq Q hVb hMo (P.Eb_mean_nonneg V Q) hA' hB']
    gcongr
  have hQbad : Q.s * μW.real Gbᶜ ≤
      (variance (g0sq P.FL) P.PL + Q.α * variance (g0sq P.FR) P.PR +
        variance (fun x => (β x + 3) ^ 2) P.PL) / Q.s := by
    calc Q.s * μW.real Gbᶜ
        ≤ Q.s * ((variance (g0sq P.FL) P.PL + Q.α * variance (g0sq P.FR) P.PR +
            variance (fun x => (β x + 3) ^ 2) P.PL) / nR) := mul_le_mul_of_nonneg_left hGb_compl hs0.le
      _ = (variance (g0sq P.FL) P.PL + Q.α * variance (g0sq P.FR) P.PR +
            variance (fun x => (β x + 3) ^ 2) P.PL) / Q.s := by
          have : nR = Q.s ^ 2 := (Real.sq_sqrt hn.le).symm
          rw [this]; field_simp [hs0.ne']
  have hsum_eq :
      (variance (g0sq P.FL) P.PL + Q.α * variance (g0sq P.FR) P.PR + variance (fun x => (β x + 3) ^ 2) P.PL) / Q.s +
        (2 * ∫ x, A x ^ 2 ∂P.PL + 2 * Bc ^ 2 * P.MG_msr V Q) / Q.s =
      (variance (g0sq P.FL) P.PL + Q.α * variance (g0sq P.FR) P.PR +
        variance (fun x => (β x + 3) ^ 2) P.PL +
        2 * ∫ x, (|Φ x 0| + L * β x ^ 2 / 2) ^ 2 ∂P.PL + 2 * (3 * L / 2) ^ 2 * P.MG_msr V Q) / Q.s := by
    simp only [A, Bc]; ring
  linarith

/-- **`thm:nonconvex` / `thm:sgd`, `thm:obs-w2`(iii), annealed pseudo-Lipschitz, `R`-rows, every `s ∈ [0, 1]`**:
`|E p⁻¹ ∑_j Φ(ς_j, ρ_j(x_s)) - E Φ(ς, ρ*)| ≤ K₁ / n^{1/4} + K₂ / √n`, with `K₁, K₂` independent of `n`. -/
theorem joint_plip_R_s [Nonempty K] [Nonempty ι] [Nonempty κ] {Q : Consts ι κ} (H : P.QHyps Q)
    (hA : S.A.Nonempty) (hV : P.Φ V = V)
    (m4L : Integrable (fun ξ => g0sq P.FL ξ ^ 4) P.PL)
    (m4R : Integrable (fun ς => g0sq P.FR ς ^ 4) P.PR)
    {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1)
    (Φ : ΞR → EK → ℝ) (hΦm : ∀ a, Measurable fun ς => Φ ς a)
    {β : ΞR → ℝ} (hβm : Measurable β) (hβ0 : ∀ ς, 0 ≤ β ς)
    {L : ℝ} (hL : 0 ≤ L) (hpl : ∀ ς, IsPLip (Φ ς) L (β ς))
    (hβ4 : Integrable (fun ς => (β ς + 3) ^ 4) P.PR)
    (hΦ0 : MemLp (fun ς => Φ ς 0) 2 P.PR) :
    let Sβ := Real.sqrt (∫ x, (β x + 3) ^ 2 ∂P.PR + 1)
    |∫ p, pR⁻¹ * ∑ j : κ, Φ (p.1.2 j) (rowL (Sum.inr j) ((P.inst V p.1.1 p.1.2).core.X (θs s p.2)))
        ∂(P.PJ ι κ) - ∫ ς, P.PhiR_msr V Φ ς ∂P.PR| ≤
      (2 * (L * (Sβ + 2 * Real.sqrt Q.α) * P.Mo V 1) +
        Mask.EFam2 Q K (P.G0 V) (P.Vb V Q 1) (P.Mo V 1) (P.Eb_mean V Q)
          (plA_R Q.hα.le hL (Real.sqrt_nonneg (∫ x, (β x + 3) ^ 2 ∂P.PR + 1)))
          (plB_R (K := K) Q.hα.le hL (Real.sqrt_nonneg (∫ x, (β x + 3) ^ 2 ∂P.PR + 1)))) / Real.sqrt Q.s +
      (variance (g0sq P.FL) P.PL + Q.α * variance (g0sq P.FR) P.PR +
        Q.α * variance (fun x => (β x + 3) ^ 2) P.PR +
        2 * ∫ x, (|Φ x 0| + L * β x ^ 2 / 2) ^ 2 ∂P.PR + 2 * (Q.α * (3 * L / 2)) ^ 2 * P.MG_msr V Q) / Q.s := by
  intro Sβ
  have := P.pL; have := P.pR
  have hn := nR_pos Q; have hp := pR_pos Q; have hα := Q.hα; have hs0 := Q.s_pos
  have mL : MemLp (g0sq P.FL) 2 P.PL :=
    memLp_two_of_pow (continuous_g0sq P.FL).aestronglyMeasurable (fun _ => sq_nonneg _) (by norm_num) m4L
  have mR : MemLp (g0sq P.FR) 2 P.PR :=
    memLp_two_of_pow (continuous_g0sq P.FR).aestronglyMeasurable (fun _ => sq_nonneg _) (by norm_num) m4R
  set μL := Measure.pi fun _ : ι => P.PL
  set μR := Measure.pi fun _ : κ => P.PR
  set μW := μL.prod μR
  have hSβ : 0 ≤ Sβ := Real.sqrt_nonneg _
  have hA' := plA_R Q.hα.le hL hSβ
  have hB' := plB_R (K := K) Q.hα.le hL hSβ
  have hMo : 0 ≤ P.Mo V 1 := P.Mo_nonneg V H 1
  have hVb : 0 ≤ P.Vb V Q 1 := P.Vb_nonneg V H 1
  set E0 := EFam0 Q K (P.G0 V) (P.Mo V 1) hA' hB'
  set E1s := EFam1 Q K (P.Vb V Q 1) (P.Mo V 1) hA' hB'
  have hE0 : 0 ≤ E0 := EFam0_nonneg Q hMo hA' hB'
  have hE1s : 0 ≤ E1s := EFam1_nonneg Q hVb hA' hB'
  have hΦc : ∀ ς, Continuous (Φ ς) := fun ς => by
    rw [Metric.continuous_iff]
    intro a ε hε
    set M := L * (β ς + 2 * ‖a‖ + 1) + 1
    have hM : 0 < M := by have := hβ0 ς; positivity
    refine ⟨min 1 (ε / M), lt_min one_pos (div_pos hε hM), fun b hb => ?_⟩
    rw [Real.dist_eq]
    have hb1 : ‖b - a‖ < 1 := by simpa [dist_eq_norm] using hb.trans_le (min_le_left _ _)
    have hb2 : ‖b - a‖ < ε / M := by simpa [dist_eq_norm] using hb.trans_le (min_le_right _ _)
    have hnb : ‖b‖ ≤ ‖a‖ + 1 := by
      calc ‖b‖ = ‖(b - a) + a‖ := by abel_nf
        _ ≤ ‖b - a‖ + ‖a‖ := norm_add_le _ _
        _ ≤ 1 + ‖a‖ := by linarith
        _ = ‖a‖ + 1 := add_comm _ _
    have h1 := hpl ς b a
    have h2 : L * (β ς + ‖b‖ + ‖a‖) ≤ M := by
      have : β ς + ‖b‖ + ‖a‖ ≤ β ς + 2 * ‖a‖ + 1 := by linarith
      have := mul_le_mul_of_nonneg_left this hL
      linarith
    calc |Φ ς b - Φ ς a| ≤ L * (β ς + ‖b‖ + ‖a‖) * ‖b - a‖ := h1
      _ ≤ M * ‖b - a‖ := mul_le_mul_of_nonneg_right h2 (norm_nonneg _)
      _ < M * (ε / M) := mul_lt_mul_of_pos_left hb2 hM
      _ = ε := mul_div_cancel₀ ε hM.ne'
  set A : ΞR → ℝ := fun ς => |Φ ς 0| + L * β ς ^ 2 / 2
  set Bc := 3 * L / 2
  have hA0 : ∀ ς, 0 ≤ A ς := fun ς => by simp only [A]; positivity
  have hBc : 0 ≤ Bc := by positivity
  have hgr : ∀ ς a, |Φ ς a| ≤ A ς + Bc * ‖a‖ ^ 2 := fun ς a => by
    have h1 := hpl ς a 0
    simp only [norm_zero, add_zero, sub_zero] at h1
    have h2 : |Φ ς a| - |Φ ς 0| ≤ |Φ ς a - Φ ς 0| := abs_sub_abs_le_abs_sub _ _
    have h3 : β ς * ‖a‖ ≤ β ς ^ 2 / 2 + ‖a‖ ^ 2 / 2 := by nlinarith [sq_nonneg (β ς - ‖a‖)]
    simp only [A, Bc]
    nlinarith [mul_le_mul_of_nonneg_left h3 hL]
  have hβ2_mem : MemLp (fun ς => β ς ^ 2) 2 P.PR := by
    have h4 : Integrable (fun ς => β ς ^ 4) P.PR :=
      hβ4.mono' (hβm.pow_const 4).aestronglyMeasurable (ae_of_all _ fun ς => by
        rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (hβ0 ς) 4)]
        exact pow_le_pow_left₀ (hβ0 ς) (by linarith) 4)
    exact memLp_sq_of_four P.PR hβm h4
  have hA2 : MemLp A 2 P.PR := MemLp.ae_eq (ae_of_all _ fun x => by
    show |Φ x 0| + (L / 2) * β x ^ 2 = A x; simp only [A]; ring) (hΦ0.abs.add (hβ2_mem.const_mul (L / 2)))
  set Gb : Set ((ι → ΞL) × (κ → ΞR)) := {w | P.E1 w} ∩ {w | BβR (fun j => β (w.2 j)) ≤ Sβ}
  have hGb_m : MeasurableSet Gb := by
    refine (P.E1_meas).inter ?_
    have hm : Measurable fun w : (ι → ΞL) × (κ → ΞR) => BβR (fun j => β (w.2 j)) := by
      unfold BβR
      exact (Finset.measurable_sum _ fun j _ =>
        (((hβm.comp ((measurable_pi_apply j).comp measurable_snd)).add measurable_const).pow_const 2).div_const _).sqrt
    exact measurableSet_le hm measurable_const
  have hGb_compl : μW.real Gbᶜ ≤
      (variance (g0sq P.FL) P.PL + Q.α * variance (g0sq P.FR) P.PR +
        Q.α * variance (fun x => (β x + 3) ^ 2) P.PR) / nR := by
    have hsub : Gbᶜ ⊆ {w | P.E1 w}ᶜ ∪ {w | Sβ < BβR (fun j => β (w.2 j))} := by
      intro w hw
      simp only [Gb, Set.mem_compl_iff, Set.mem_inter_iff, Set.mem_setOf_eq, not_and_or, not_le] at hw
      exact hw
    have hbad1 := P.E1_compl_le (Q := Q) mL mR
    have hbad2 : μW.real {w : (ι → ΞL) × (κ → ΞR) | Sβ < BβR (fun j => β (w.2 j))} ≤
        Q.α * variance (fun x => (β x + 3) ^ 2) P.PR / nR := by
      have hBbad := BβR_bad (κ := κ) P.PR (memLp_sq_of_four P.PR (hβm.add measurable_const) hβ4)
      have hpre : μW {w : (ι → ΞL) × (κ → ΞR) | Sβ < BβR (fun j => β (w.2 j))} ≤
          μR {ς : κ → ΞR | Sβ < BβR (fun j => β (ς j))} :=
        prod_snd_le μL μR {ς : κ → ΞR | Sβ < BβR (fun j => β (ς j))}
      have hle := hpre.trans (by
        refine (measure_mono fun ς hς => ?_).trans hBbad
        exact not_le.2 hς)
      have hp_eq : variance (fun x => (β x + 3) ^ 2) P.PR / pR =
          Q.α * variance (fun x => (β x + 3) ^ 2) P.PR / nR := by
        have : pR = nR / Q.α := by rw [← np_ratio Q]; field_simp
        rw [this]; field_simp
      rw [hp_eq] at hle
      rw [measureReal_def]
      exact ENNReal.toReal_le_of_le_ofReal (div_nonneg (mul_nonneg hα.le (variance_nonneg _ _)) hn.le) hle
    have hU_le : μW.real Gbᶜ ≤ μW.real {w | P.E1 w}ᶜ +
        μW.real {w : (ι → ΞL) × (κ → ΞR) | Sβ < BβR (fun j => β (w.2 j))} :=
      (measureReal_mono hsub (measure_ne_top _ _)).trans (measureReal_union_le _ _)
    calc μW.real Gbᶜ ≤ _ := hU_le
      _ ≤ (variance (g0sq P.FL) P.PL + Q.α * variance (g0sq P.FR) P.PR) / nR +
            Q.α * variance (fun x => (β x + 3) ^ 2) P.PR / nR := add_le_add hbad1 hbad2
      _ = _ := by ring
  set U : (ι → ΞL) × (κ → ΞR) → ℝ := fun w =>
    (2 * (L * (Sβ + 2 * Real.sqrt Q.α) * P.Mo V 1) + (E0 + E1s * P.Ebw V Q w)) / Real.sqrt Q.s
  have hU0 : ∀ w, 0 ≤ U w := fun w => by have := P.Ebw_nonneg V Q w; simp only [U]; positivity
  obtain ⟨hEbw_i, hEbw_le⟩ := P.Ebw_integral_le V H mL mR
  have hUi : Integrable U μW :=
    ((integrable_const _).add ((integrable_const E0).add (hEbw_i.const_mul E1s))).div_const _
  obtain ⟨hδ, hδ1, hopt⟩ := delta_opt Q
  have hqu : ∀ w ∈ Gb,
      |∫ g, pR⁻¹ * ∑ j : κ, Φ (w.2 j) (rowL (Sum.inr j) ((P.inst V w.1 w.2).core.X (θs s g)))
          ∂(gaussPi (NC ι κ K + 1)) -
        ∫ g, pR⁻¹ * ∑ j : κ, Φ (w.2 j) (rowL (Sum.inr j) ((P.inst V w.1 w.2).core.X (θs 0 g)))
          ∂(gaussPi (NC ι κ K + 1))| ≤ U w := fun w hw => by
    have hb_inst := (P.inst V w.1 w.2).bhyps H.h3 H.h4 H.hQ
    have hg4 := (P.inst V w.1 w.2).g4
    have h4 : ∀ t ∈ Set.Icc (0:ℝ) 1, ∫ g, Mask.Wt (P.inst V w.1 w.2).core (θs t g) ^ 4
        ∂(gaussPi (NC ι κ K + 1)) ≤ P.Mo V 1 := fun t ht => P.moment4_E1 V H.hα hw.1 ht
    have hB : ∀ t ∈ Set.Ioo (0:ℝ) 1, ‖Mask.βC (P.inst V w.1 w.2).coords t‖ + Q.s⁻¹ ≤
        P.Ebw V Q w * Q.s⁻¹ := fun t ht => P.beta_E1 V H hA hV hw.1 (Set.Ioo_subset_Icc_self ht)
    have hr := Mask.rate_plipC_R hs hb_inst hg4 h4 hB hL (fun j => hβ0 (w.2 j)) (fun j => hpl (w.2 j))
      hSβ hw.2 hδ hδ1
    have habs : |∫ g, pR⁻¹ * ∑ j : κ, Φ (w.2 j) (rowL (Sum.inr j) ((P.inst V w.1 w.2).core.X (θs s g)))
          ∂(gaussPi (NC ι κ K + 1)) -
        ∫ g, pR⁻¹ * ∑ j : κ, Φ (w.2 j) (rowL (Sum.inr j) ((P.inst V w.1 w.2).core.X (θs 0 g)))
          ∂(gaussPi (NC ι κ K + 1))| ≤
        ∫ g, |pR⁻¹ * ∑ j : κ, Φ (w.2 j) (rowL (Sum.inr j) ((P.inst V w.1 w.2).core.X (θs s g))) -
          ∫ g', pR⁻¹ * ∑ j : κ, Φ (w.2 j) (rowL (Sum.inr j) ((P.inst V w.1 w.2).core.X (θs 0 g')))
            ∂(gaussPi (NC ι κ K + 1))| ∂(gaussPi (NC ι κ K + 1)) := by
      set f1 := fun g => pR⁻¹ * ∑ j : κ, Φ (w.2 j) (rowL (Sum.inr j) ((P.inst V w.1 w.2).core.X (θs s g)))
      set c0 := ∫ g', pR⁻¹ * ∑ j : κ, Φ (w.2 j) (rowL (Sum.inr j) ((P.inst V w.1 w.2).core.X (θs 0 g')))
          ∂(gaussPi (NC ι κ K + 1))
      have hf1_int : Integrable f1 (gaussPi (NC ι κ K + 1)) := by
        have hfc : Continuous f1 := continuous_const.mul (continuous_finsetSum _ fun j _ =>
          (hΦc (w.2 j)).comp ((rowL (Sum.inr j)).continuous.comp
            ((P.inst V w.1 w.2).core.contDiff_X.continuous.comp (continuous_thS s))))
        have hiW2 : Integrable (fun g => Mask.Wt (P.inst V w.1 w.2).core (θs s g) ^ 2)
            (gaussPi (NC ι κ K + 1)) :=
          (Mask.pg_Wt_s _ s 2).integrable (Mask.continuous_Wt_s _ s 2).aestronglyMeasurable
        refine ((integrable_const (pR⁻¹ * ∑ j, A (w.2 j))).add (hiW2.const_mul (Q.α * Bc))).mono'
          hfc.aestronglyMeasurable (ae_of_all _ fun g => ?_)
        rw [Real.norm_eq_abs]
        have h1' : |f1 g| ≤ pR⁻¹ * ∑ j, A (w.2 j) +
            Bc * (pR⁻¹ * ∑ j, ‖rowL (Sum.inr j) ((P.inst V w.1 w.2).core.X (θs s g))‖ ^ 2) := by
          simp only [f1, abs_mul, abs_of_nonneg (inv_nonneg.2 hp.le)]
          calc pR⁻¹ * |∑ j, Φ (w.2 j) _| ≤ pR⁻¹ * ∑ j, |Φ (w.2 j) _| :=
                mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (by positivity)
            _ ≤ pR⁻¹ * ∑ j, (A (w.2 j) + Bc * ‖rowL (Sum.inr j) _‖ ^ 2) :=
                mul_le_mul_of_nonneg_left (sum_le_sum fun j _ => hgr _ _) (by positivity)
            _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum]; ring
        have h2' : Bc * (pR⁻¹ * ∑ j, ‖rowL (Sum.inr j) ((P.inst V w.1 w.2).core.X (θs s g))‖ ^ 2) ≤
            Q.α * Bc * Mask.Wt (P.inst V w.1 w.2).core (θs s g) ^ 2 := by
          calc Bc * (pR⁻¹ * ∑ j, ‖rowL (Sum.inr j) ((P.inst V w.1 w.2).core.X (θs s g))‖ ^ 2)
              ≤ Bc * (Q.α * Mask.Wt (P.inst V w.1 w.2).core (θs s g) ^ 2) :=
                mul_le_mul_of_nonneg_left (P.rowR_sq_le_Wt V Q w s g) hBc
            _ = Q.α * Bc * Mask.Wt (P.inst V w.1 w.2).core (θs s g) ^ 2 := by ring
        exact h1'.trans (add_le_add_right h2' _)
      have : ∫ g, f1 g ∂(gaussPi (NC ι κ K + 1)) - c0 =
          ∫ g, (f1 g - c0) ∂(gaussPi (NC ι κ K + 1)) := by
        rw [integral_sub hf1_int (integrable_const c0), integral_const, probReal_univ, one_smul]
      rw [this]; exact abs_integral_le_integral_abs
    refine habs.trans (hr.trans (le_of_eq ?_))
    rw [hopt]
    have hEeq : Mask.EPLRC (P.inst V w.1 w.2).coords Q (P.Mo V 1) (P.Ebw V Q w) hSβ hL =
        E0 + E1s * P.Ebw V Q w := by
      unfold Mask.EPLRC Mask.EFamC Mask.VC E0 E1s
      rw [P.G0C_inst H.hα, P.Vb_inst H.hα, EFam2_eq Q hVb hMo (P.Ebw_nonneg V Q w) hA' hB']
    rw [hEeq]
  have hgen := P.joint_gen_R_s V H m4L m4R hs Φ hΦc hΦm hA0 hA2 hBc hgr hGb_m hU0 hUi hqu
  refine hgen.trans ?_
  have hUint : ∫ w, U w ∂μW ≤
      (2 * (L * (Sβ + 2 * Real.sqrt Q.α) * P.Mo V 1) +
        Mask.EFam2 Q K (P.G0 V) (P.Vb V Q 1) (P.Mo V 1) (P.Eb_mean V Q) hA' hB') / Real.sqrt Q.s := by
    have hUeq : ∫ w, U w ∂μW = (2 * (L * (Sβ + 2 * Real.sqrt Q.α) * P.Mo V 1) + (E0 + E1s * ∫ w, P.Ebw V Q w ∂μW)) / Real.sqrt Q.s := by
      simp only [U]
      have h1 : ∫ w, (E0 + E1s * P.Ebw V Q w) ∂μW = E0 + E1s * ∫ w, P.Ebw V Q w ∂μW := by
        rw [integral_add (integrable_const E0) (hEbw_i.const_mul E1s),
          integral_const, probReal_univ, one_smul, MeasureTheory.integral_const_mul]
      have h2i : Integrable (fun w => E0 + E1s * P.Ebw V Q w) μW :=
        (integrable_const E0).add (hEbw_i.const_mul E1s)
      rw [integral_div, integral_add (integrable_const (2 * (L * (Sβ + 2 * Real.sqrt Q.α) * P.Mo V 1))) h2i,
        integral_const, probReal_univ, one_smul, h1]
    rw [hUeq, EFam2_eq Q hVb hMo (P.Eb_mean_nonneg V Q) hA' hB']
    gcongr
  have hQbad : Q.s * μW.real Gbᶜ ≤
      (variance (g0sq P.FL) P.PL + Q.α * variance (g0sq P.FR) P.PR +
        Q.α * variance (fun x => (β x + 3) ^ 2) P.PR) / Q.s := by
    calc Q.s * μW.real Gbᶜ
        ≤ Q.s * ((variance (g0sq P.FL) P.PL + Q.α * variance (g0sq P.FR) P.PR +
            Q.α * variance (fun x => (β x + 3) ^ 2) P.PR) / nR) := mul_le_mul_of_nonneg_left hGb_compl hs0.le
      _ = (variance (g0sq P.FL) P.PL + Q.α * variance (g0sq P.FR) P.PR +
            Q.α * variance (fun x => (β x + 3) ^ 2) P.PR) / Q.s := by
          have : nR = Q.s ^ 2 := (Real.sq_sqrt hn.le).symm
          rw [this]; field_simp [hs0.ne']
  have hsum_eq :
      (variance (g0sq P.FL) P.PL + Q.α * variance (g0sq P.FR) P.PR +
          Q.α * variance (fun x => (β x + 3) ^ 2) P.PR) / Q.s +
        (2 * ∫ x, A x ^ 2 ∂P.PR + 2 * (Q.α * Bc) ^ 2 * P.MG_msr V Q) / Q.s =
      (variance (g0sq P.FL) P.PL + Q.α * variance (g0sq P.FR) P.PR +
        Q.α * variance (fun x => (β x + 3) ^ 2) P.PR +
        2 * ∫ x, (|Φ x 0| + L * β x ^ 2 / 2) ^ 2 ∂P.PR + 2 * (Q.α * (3 * L / 2)) ^ 2 * P.MG_msr V Q) / Q.s := by
    simp only [A, Bc]; ring
  linarith

end PopProb

end PopProbRates

end FrozenCGMT.MSR
