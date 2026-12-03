/-
**The frozen comparison with row-local variables and a random `‖H⁻¹‖`** (the comparison step of the proof of
`thm:nonconvex`, for fixed row inputs).

`m` is a `Frozen.Core` in which `X` couples only the columns `A`, `‖H(x(θ))⁻¹‖ ≤ κ(θ)`, and
`W = κ⁵(1 + ‖x‖/√n)`. If `E W_s⁴ ≤ M` on `(0,1)`, then the deviations `βC` of the means of `Γ_{L,R}(Πx_s)`,
`χ_{L,R}(ΠH_s⁻¹Π)` from their targets satisfy
`‖β(s)‖ + n^{-1/2} ≤ (‖β(0)‖ + n^{-1/2}) e^{Ks}` (`mask_comparison_start`), and
`‖β(s)‖ ≤ n^{-1/2}(e^{Ks} - 1)` if `β(0) = 0` (`mask_comparison`). `K` depends only on the constants and `M`.
There is no block-definiteness and no value comparison. The moment bound on `W` is a hypothesis.
-/
import FrozenCGMT.Frozen.MainVar
import FrozenCGMT.Mask.Var

open Matrix Finset RealInnerProductSpace FrozenCGMT.Gauss MeasureTheory WithLp

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxSynthPendingDepth 3

namespace FrozenCGMT.Mask

open FrozenCGMT.Bridge
open FrozenCGMT.Est (Emat Pm bd χL χR ΓL ΓR vn OpLe fro Consts)

variable {ι κ K : Type*} [Fintype ι] [Fintype κ] [Fintype K]
  [DecidableEq ι] [DecidableEq κ] [DecidableEq K]

local notation "Ix" => (ι ⊕ κ) × K
local notation "Sp" => EuclideanSpace ℝ ((ι ⊕ κ) × K)
local notation "nR" => (Fintype.card ι : ℝ)
local notation "pR" => (Fintype.card κ : ℝ)

variable {N : ℕ} {Λ : Type*} [Fintype Λ] {A : Finset K}
variable {m : Frozen.Core (EuclideanSpace ℝ ((ι ⊕ κ) × K)) N}

local notation "γ" => gaussPi (N + 1)
local notation "θs" => Frozen.Core.thS

/-- The targets `Q_L, Q_R, χ⁰_L, χ⁰_R`. -/
noncomputable def tgtC (C : MCoords m A Λ) (i : Fin 4 × K × K) : ℝ :=
  ![C.QL i.2.1 i.2.2, C.QR i.2.1 i.2.2, C.χ0L i.2.1 i.2.2, C.χ0R i.2.1 i.2.2] i.1

/-- `β(s)`: the deviations of the means of the order parameters from their targets. -/
noncomputable def βC (C : MCoords m A Λ) (s : ℝ) : Fin 4 × K × K → ℝ := fun i =>
  (∫ g, entC m A i (θs s g) ∂γ) - tgtC C i

/-- Each entry is the sum of its observable and its response. -/
lemma entC_eq (i : Fin 4 × K × K) (θ : Frozen.Par N) :
    entC m A i θ = (obsOC (ι := ι) (κ := κ) A i.2.1 i.2.2 i.1).Φ (m.X θ) +
      m.Ψ (obsPC A i.2.1 i.2.2 i.1) θ := by
  obtain ⟨j, a, b⟩ := i
  fin_cases j
  · show ΓL (xcp m A θ) a b = (obsOC (ι := ι) (κ := κ) A a b 0).Φ (m.X θ) + m.Ψ 0 θ
    rw [obsΦC_L, ΨC_zero, add_zero]
  · show ΓR (xcp m A θ) a b = (obsOC (ι := ι) (κ := κ) A a b 1).Φ (m.X θ) + m.Ψ 0 θ
    rw [obsΦC_R, ΨC_zero, add_zero]
  · show χL (Gcp m A θ) a b = 0 + m.Ψ (obsPC A a b 2) θ
    rw [ΨC_L, zero_add]
  · show χR (Gcp m A θ) a b = 0 + m.Ψ (obsPC A a b 3) θ
    rw [ΨC_R, zero_add]

lemma continuous_entC (i : Fin 4 × K × K) : Continuous (entC m A i) := by
  have e : entC m A i = fun θ => (obsOC (ι := ι) (κ := κ) A i.2.1 i.2.2 i.1).Φ (m.X θ) +
      m.Ψ (obsPC A i.2.1 i.2.2 i.1) θ := funext (entC_eq i)
  rw [e]
  have hΦ : Continuous (obsOC (ι := ι) (κ := κ) A i.2.1 i.2.2 i.1).Φ :=
    continuous_iff_continuousAt.2 fun z => (Frozen.Obs.hΦ _ z).continuousAt
  exact (hΦ.comp m.contDiff_X.continuous).add (m.continuous_Ψ _)

lemma pgP_entC (i : Fin 4 × K × K) : PolyGrowth (entC m A i) := by
  have e : entC m A i = fun θ => (obsOC (ι := ι) (κ := κ) A i.2.1 i.2.2 i.1).Φ (m.X θ) +
      m.Ψ (obsPC A i.2.1 i.2.2 i.1) θ := funext (entC_eq i)
  rw [e]
  exact (m.pgP_comp_X (Frozen.Obs.p0 _)).add (m.pgP_Ψ _)

lemma int_s {f : Frozen.Par N → ℝ} (hc : Continuous f) (hf : PolyGrowth f) (s : ℝ) :
    Integrable (fun g => f (θs s g)) γ :=
  (hf.comp (Frozen.Core.norm_th_le (Real.sqrt s) (Real.sqrt (1 - s)))).integrable
    (hc.comp (Frozen.Core.continuous_th _ _)).aestronglyMeasurable

lemma integral_entC (i : Fin 4 × K × K) (s : ℝ) :
    ∫ g, entC m A i (θs s g) ∂γ =
      (∫ g, (obsOC (ι := ι) (κ := κ) A i.2.1 i.2.2 i.1).Φ (m.X (θs s g)) ∂γ) +
        ∫ g, m.Ψ (obsPC A i.2.1 i.2.2 i.1) (θs s g) ∂γ := by
  have hΦ : Continuous (obsOC (ι := ι) (κ := κ) A i.2.1 i.2.2 i.1).Φ :=
    continuous_iff_continuousAt.2 fun z => (Frozen.Obs.hΦ _ z).continuousAt
  simp_rw [entC_eq]
  exact integral_add (int_s (hΦ.comp m.contDiff_X.continuous) (m.pgP_comp_X (Frozen.Obs.p0 _)) s)
    (int_s (m.continuous_Ψ _) (m.pgP_Ψ _) s)

lemma contOn_ΦC (m : Frozen.Core Sp N) (o : Frozen.Obs Sp) :
    ContinuousOn (fun s => ∫ g, o.Φ (m.X (θs s g)) ∂γ) (Set.Icc 0 1) := by
  have hΦc : Continuous o.Φ := continuous_iff_continuousAt.2 fun z => (o.hΦ z).continuousAt
  obtain ⟨B, k, hB⟩ := o.p0
  exact m.continuousOn_E (F := fun _ _ x => o.Φ x) (k := k) (hΦc.comp continuous_snd.snd)
    (fun _ _ g x => (hB x).trans (by
      have : 1 ≤ (1 + ‖g‖) ^ k := one_le_pow₀ (by linarith [norm_nonneg g])
      have hB0 : 0 ≤ B := by have := (abs_nonneg _).trans (hB 0); simpa using this
      calc B * (1 + ‖x‖) ^ k = B * 1 * (1 + ‖x‖) ^ k := by ring
        _ ≤ B * (1 + ‖g‖) ^ k * (1 + ‖x‖) ^ k := by gcongr))

/-! ### `(E‖D‖²)^{1/2} ≤ C(‖β‖ + n^{-1/2})` -/

variable {C : MCoords m A Λ} {Q : Consts ι κ}

theorem combinedC (C : MCoords m A Λ) (Q : Consts ι κ) (s : ℝ) {V : ℝ} (hV : 0 ≤ V) (j₁ j₂ : Fin 4)
    (hvar : ∀ i : Fin 4 × K × K,
      ∫ g, entC m A i (θs s g) ^ 2 ∂γ - (∫ g, entC m A i (θs s g) ∂γ) ^ 2 ≤ V / nR)
    {D : Frozen.Par N → ℝ}
    (hD : ∀ θ, D θ = fro (fun a b => entC m A (j₁, a, b) θ - tgtC C (j₁, a, b)) +
      nR / pR * fro (fun a b => entC m A (j₂, a, b) θ - tgtC C (j₂, a, b))) (hDc : Continuous D) :
    Real.sqrt (∫ g, D (θs s g) ^ 2 ∂γ) ≤ Cvar Q K V * (‖βC C s‖ + Q.s⁻¹) := by
  have hn := nR_pos Q
  set b := ‖βC C s‖
  have hb : 0 ≤ b := norm_nonneg _
  set dv : Fin 4 × K × K → (Fin (N + 1) → ℝ) → ℝ := fun i g => (entC m A i (θs s g) - tgtC C i) ^ 2
  have hint : ∀ i, Integrable (dv i) γ := fun i => by
    have hp : PolyGrowth fun θ => entC m A i θ - tgtC C i := by
      simpa [sub_eq_add_neg] using (pgP_entC (m := m) (A := A) i).add (polyGrowth_const (-tgtC C i))
    exact int_s (((continuous_entC i).sub continuous_const).pow 2) (hp.pow 2) s
  have hE : ∀ i, ∫ g, dv i g ∂γ ≤ V / nR + b ^ 2 := fun i => by
    simp only [dv]
    rw [sq_dev (int_s (continuous_entC i) (pgP_entC i) s)
      (int_s ((continuous_entC i).pow 2) ((pgP_entC i).pow 2) s)]
    have h2 : ((∫ g, entC m A i (θs s g) ∂γ) - tgtC C i) ^ 2 ≤ b ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) ((Real.norm_eq_abs _).symm.le.trans
        (norm_le_pi_norm (βC C s) i)) 2
    linarith [hvar i]
  have hpt : ∀ g, D (θs s g) ^ 2 ≤ 2 * ∑ a, ∑ b', dv (j₁, a, b') g +
      2 * Q.α ^ 2 * ∑ a, ∑ b', dv (j₂, a, b') g := fun g => by
    rw [hD, Bridge.np_eq Q]
    set A' := fro (fun a b => entC m A (j₁, a, b) (θs s g) - tgtC C (j₁, a, b))
    set B' := fro (fun a b => entC m A (j₂, a, b) (θs s g) - tgtC C (j₂, a, b))
    have hA : A' ^ 2 = ∑ a, ∑ b', dv (j₁, a, b') g := by
      simp only [A', fro, Est.froSq, dv]; exact Real.sq_sqrt (by positivity)
    have hB : B' ^ 2 = ∑ a, ∑ b', dv (j₂, a, b') g := by
      simp only [B', fro, Est.froSq, dv]; exact Real.sq_sqrt (by positivity)
    rw [← hA, ← hB]
    nlinarith [sq_nonneg (A' - Q.α * B')]
  have hsum : ∀ j, Integrable (fun g => ∑ a, ∑ b', dv (j, a, b') g) γ := fun j =>
    integrable_finsetSum _ fun a _ => integrable_finsetSum _ fun b' _ => hint _
  have hR : Integrable (fun g => 2 * ∑ a, ∑ b', dv (j₁, a, b') g +
      2 * Q.α ^ 2 * ∑ a, ∑ b', dv (j₂, a, b') g) γ :=
    ((hsum j₁).const_mul 2).add ((hsum j₂).const_mul (2 * Q.α ^ 2))
  have hDint : Integrable (fun g => D (θs s g) ^ 2) γ := by
    refine Integrable.mono' hR ((hDc.comp (Frozen.Core.continuous_th _ _)).pow 2).aestronglyMeasurable
      (Filter.Eventually.of_forall fun g => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hpt g
  have hk : (∑ a : K, ∑ b' : K, (V / nR + b ^ 2)) = Fintype.card K ^ 2 * (V / nR + b ^ 2) := by
    simp [Finset.sum_const, Finset.card_univ]; ring
  have hsumE : ∀ j, ∫ g, ∑ a, ∑ b', dv (j, a, b') g ∂γ ≤ Fintype.card K ^ 2 * (V / nR + b ^ 2) :=
    fun j => by
      rw [integral_finsetSum _ fun a _ => integrable_finsetSum _ fun b' _ => hint _, ← hk]
      refine sum_le_sum fun a _ => ?_
      rw [integral_finsetSum _ fun b' _ => hint _]
      exact sum_le_sum fun b' _ => hE _
  have hI : ∫ g, D (θs s g) ^ 2 ∂γ ≤
      2 * Fintype.card K ^ 2 * (1 + Q.α ^ 2) * (V / nR + b ^ 2) := by
    refine (integral_mono hDint hR hpt).trans ?_
    rw [integral_add ((hsum j₁).const_mul 2) ((hsum j₂).const_mul _), integral_const_mul,
      integral_const_mul]
    have := hsumE j₁; have := hsumE j₂
    have : 0 ≤ Q.α ^ 2 := sq_nonneg _
    nlinarith
  have hsV : Real.sqrt (V / nR) = Real.sqrt V * Q.s⁻¹ := by
    rw [Real.sqrt_div' _ hn.le, div_eq_mul_inv]; rfl
  have hsi : 0 ≤ Q.s⁻¹ := inv_nonneg.2 (Real.sqrt_nonneg _)
  have hsq : Real.sqrt (V / nR + b ^ 2) ≤ Real.sqrt V * Q.s⁻¹ + b := by
    rw [Real.sqrt_le_left (by positivity)]
    have : 0 ≤ Real.sqrt V * Q.s⁻¹ * b := by positivity
    have h := Real.sq_sqrt (div_nonneg hV hn.le)
    rw [hsV] at h
    nlinarith
  calc Real.sqrt (∫ g, D (θs s g) ^ 2 ∂γ) ≤
        Real.sqrt (2 * Fintype.card K ^ 2 * (1 + Q.α ^ 2) * (V / nR + b ^ 2)) := Real.sqrt_le_sqrt hI
    _ = Real.sqrt (2 * Fintype.card K ^ 2 * (1 + Q.α ^ 2)) * Real.sqrt (V / nR + b ^ 2) :=
        Real.sqrt_mul (by positivity) _
    _ ≤ Real.sqrt (2 * Fintype.card K ^ 2 * (1 + Q.α ^ 2)) * (Real.sqrt V * Q.s⁻¹ + b) :=
        mul_le_mul_of_nonneg_left hsq (Real.sqrt_nonneg _)
    _ ≤ Cvar Q K V * (b + Q.s⁻¹) := by
        unfold Cvar
        rw [mul_assoc (Real.sqrt _)]
        refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
        have := Real.sqrt_nonneg V
        nlinarith [mul_nonneg this hb, mul_nonneg this hsi]

/-! ### Grönwall -/

/-- The Grönwall constant, with `V = (K_Φ + K_Ψ)M`. -/
noncomputable def KcC (C : MCoords m A Λ) (Q : Consts ι κ) (M : ℝ) : ℝ :=
  Kc Q.base K M M (Cvar Q K ((KΦC C Q + KΨC C Q) * M))

lemma one_le_Wt (H : BHyps C Q) (θ : Frozen.Par N) : 1 ≤ Wt m θ := by
  have h1 : 1 ≤ m.κb θ ^ 5 := one_le_pow₀ (H.hκ θ)
  have h2 : 0 ≤ ‖m.X θ‖ / Real.sqrt nR := div_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)
  unfold Wt
  nlinarith

/-- **The derivative of `β`**, with `‖β'(s)‖ ≤ K(‖β(s)‖ + n^{-1/2})`. -/
theorem mask_deriv (H : BHyps C Q) (hA : A.Nonempty) (g4 : PolyGrowth (fun z : Sp => ‖m.D4 z‖))
    {M : ℝ} (hM : ∀ s ∈ Set.Ioo (0:ℝ) 1, ∫ g, Wt m (θs s g) ^ 4 ∂γ ≤ M) :
    0 < KcC C Q M ∧ ContinuousOn (βC C) (Set.Icc 0 1) ∧
    ∃ β' : ℝ → Fin 4 × K × K → ℝ, ∀ s ∈ Set.Ioo (0:ℝ) 1, HasDerivAt (βC C) (β' s) s ∧
      ‖β' s‖ ≤ KcC C Q M * (‖βC C s‖ + Q.s⁻¹) := by
  obtain ⟨a1, b1, c1, a2, b2, c2⟩ := Est.Frozen.consts_nonneg (K := K) (Q := Q.base)
  have hM0 : 0 ≤ M := (integral_nonneg fun g => by positivity).trans (hM (1 / 2) (by norm_num))
  have hV : 0 ≤ (KΦC C Q + KΨC C Q) * M :=
    mul_nonneg (add_nonneg (KΦC_nonneg C Q) (KΨC_nonneg C Q)) hM0
  have hCv : 0 ≤ Cvar Q K ((KΦC C Q + KΨC C Q) * M) := by unfold Cvar; positivity
  have hK : 0 < KcC C Q M := by
    unfold KcC Kc; have := Real.sqrt_nonneg M; positivity
  have hε : 0 ≤ Q.s⁻¹ := inv_nonneg.2 (Real.sqrt_nonneg _)
  have hβ : βC C = fun s i => (∫ g, (obsOC (ι := ι) (κ := κ) A i.2.1 i.2.2 i.1).Φ (m.X (θs s g)) ∂γ) +
      (∫ g, m.Ψ (obsPC A i.2.1 i.2.2 i.1) (θs s g) ∂γ) - tgtC C i := by
    funext s i; simp only [βC, integral_entC]
  refine ⟨hK, ?_, fun s i => (∫ g, m.RHS (obsOC A i.2.1 i.2.2 i.1) (θs s g) ∂γ) +
    ∫ g, m.RHS2 (obsPC A i.2.1 i.2.2 i.1) s (θs s g) ∂γ, fun s hs => ⟨?_, ?_⟩⟩
  · rw [hβ]
    exact continuousOn_pi.2 fun i =>
      ((contOn_ΦC m _).add (m.continuousOn_EΨ _)).sub continuousOn_const
  · rw [hβ]
    exact hasDerivAt_pi.2 fun i =>
      ((m.prop_O1 _ hs.1 hs.2).add (m.prop_O2 _ g4 hs.1 hs.2)).sub_const _
  · have hb := norm_nonneg (βC C s)
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
    obtain ⟨j, a, b⟩ := i
    have Hj := H.obs a b j
    have h4 := hM s hs
    have h3 : ∫ g, Wt m (θs s g) ^ 3 ∂γ ≤ M := by
      refine le_trans (integral_mono
        ((pg_Wt_s m s 3).integrable (continuous_Wt_s m s 3).aestronglyMeasurable)
        ((pg_Wt_s m s 4).integrable (continuous_Wt_s m s 4).aestronglyMeasurable) fun g => ?_) h4
      exact pow_le_pow_right₀ (one_le_Wt H _) (by norm_num)
    have hvar := varC_ent H g4 (Set.Ioo_subset_Icc_self hs) h4
    have e1 := boundC_O1 Hj s h3 h4
    have e2 := boundC_O2 Hj hA hs.1 hs.2 h3 h4
    have hX : Real.sqrt (∫ g, eχC C (Gcp m A (θs s g)) ^ 2 ∂γ) ≤
        Cvar Q K ((KΦC C Q + KΨC C Q) * M) * (‖βC C s‖ + Q.s⁻¹) :=
      combinedC C Q s hV 3 2 hvar (D := fun θ => eχC C (Gcp m A θ)) (fun θ => rfl) (continuous_eχC C)
    have hY : Real.sqrt (∫ g, eΔC C (xcp m A (θs s g)) ^ 2 ∂γ) ≤
        Cvar Q K ((KΦC C Q + KΨC C Q) * M) * (‖βC C s‖ + Q.s⁻¹) :=
      combinedC C Q s hV 1 0 hvar (D := fun θ => eΔC C (xcp m A θ)) (fun θ => rfl) (continuous_eΔC C)
    unfold KcC
    set Cv := Cvar Q K ((KΦC C Q + KΨC C Q) * M)
    set X := Real.sqrt (∫ g, eχC C (Gcp m A (θs s g)) ^ 2 ∂γ)
    set Y := Real.sqrt (∫ g, eΔC C (xcp m A (θs s g)) ^ 2 ∂γ)
    set u := ‖βC C s‖ + Q.s⁻¹
    have hu : 0 ≤ u := by positivity
    have s4 := Real.sqrt_nonneg M
    rw [Real.norm_eq_abs]
    refine (abs_add_le _ _).trans ?_
    rw [div_eq_mul_inv] at e1 e2
    have k1 : Q.s⁻¹ ≤ u := by simp only [u]; linarith
    have q1 := mul_le_mul_of_nonneg_left hX (mul_nonneg s4 b1)
    have q2 := mul_le_mul_of_nonneg_left hY (mul_nonneg s4 c1)
    have q3 := mul_le_mul_of_nonneg_left hX (mul_nonneg s4 b2)
    have q4 := mul_le_mul_of_nonneg_left hY (mul_nonneg s4 c2)
    have q5 := mul_le_mul_of_nonneg_left k1 (mul_nonneg (add_nonneg a1 a2) hM0)
    unfold Kc
    nlinarith

/-- **The comparison, from a nonzero start.** -/
theorem mask_comparison_start (H : BHyps C Q) (hA : A.Nonempty)
    (g4 : PolyGrowth (fun z : Sp => ‖m.D4 z‖))
    {M : ℝ} (hM : ∀ s ∈ Set.Ioo (0:ℝ) 1, ∫ g, Wt m (θs s g) ^ 4 ∂γ ≤ M) :
    ∀ s ∈ Set.Icc (0:ℝ) 1,
      ‖βC C s‖ + Q.s⁻¹ ≤ (‖βC C 0‖ + Q.s⁻¹) * Real.exp (KcC C Q M * s) := by
  obtain ⟨hK, hc, β', h⟩ := mask_deriv H hA g4 hM
  exact frozen_gronwall_start hK hc (fun s hs => (h s hs).1) fun s hs => (h s hs).2

/-- **The comparison.** -/
theorem mask_comparison (H : BHyps C Q) (hA : A.Nonempty)
    (g4 : PolyGrowth (fun z : Sp => ‖m.D4 z‖))
    {M : ℝ} (hM : ∀ s ∈ Set.Ioo (0:ℝ) 1, ∫ g, Wt m (θs s g) ^ 4 ∂γ ≤ M) (h0 : βC C 0 = 0) :
    ∀ s ∈ Set.Icc (0:ℝ) 1, ‖βC C s‖ ≤ Q.s⁻¹ * (Real.exp (KcC C Q M * s) - 1) := by
  obtain ⟨hK, hc, β', h⟩ := mask_deriv H hA g4 hM
  exact frozen_gronwall hK hc (fun s hs => (h s hs).1) h0 fun s hs => (h s hs).2

end FrozenCGMT.Mask
