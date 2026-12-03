/-
**`thm:obs`, `cor:obs-smooth`, and order-parameter tail bounds for MSR actions, GD, and SGD,
for EVERY `s ∈ [0, 1]`** (extending `MSR/ObsRate` and `MSR/ObsRateGD` from `s = 1` to all `s ∈ [0, 1]`).

* `Mask.obsC_general_s`: `|E ζ(x_s) − E ζ(x_0)| ≤ C (M₁ + √n M₂)` for every `s ∈ [0, 1]`.
* `MSR.PopProb.obs_msr_s`: `thm:obs` on good row inputs, for every `s ∈ [0, 1]`.
* `MSR.PopProb.obs_smooth_msr_s`: `cor:obs-smooth` on good row inputs (mean error, variance, and
  fluctuation tail), for every `s ∈ [0, 1]`.
* `MSR.PopProb.order_tail_s`: order-parameter tail bound on good row inputs, for every `s ∈ [0, 1]`.
* `MSR.GDPop.obs_gd_s`, `MSR.GDPop.obs_smooth_gd_s`: gradient descent (`thm:nonconvex`) for every `s ∈ [0, 1]`.
* `MSR.SGDPop.obs_sgd_s`, `MSR.SGDPop.obs_smooth_sgd_s`: SGD (`thm:sgd`) for every `s ∈ [0, 1]`.
-/
import FrozenCGMT.MSR.ObsRateGD
import FrozenCGMT.Frozen.IncrS

open Matrix Finset RealInnerProductSpace FrozenCGMT.Gauss MeasureTheory WithLp ProbabilityTheory

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000

namespace FrozenCGMT.Mask

open FrozenCGMT.Bridge
open FrozenCGMT.Est (Consts)

variable {ι κ K : Type*} [Fintype ι] [Fintype κ] [Fintype K]
  [DecidableEq ι] [DecidableEq κ] [DecidableEq K]

local notation "Sp" => EuclideanSpace ℝ ((ι ⊕ κ) × K)
local notation "θs" => Frozen.Core.thS

/-- **`thm:obs` for the causal (MSR) case, for EVERY `s₁ ∈ [0, 1]`**:
`|E ζ(x_{s₁}) − E ζ(x_0)| ≤ C (M₁ + √n M₂)`. -/
theorem obsC_general_s {N : ℕ} {Λ : Type*} [Fintype Λ] {A : Finset K}
    {m : Frozen.Core Sp N} {C : MCoords m A Λ} {Q : Consts ι κ} (H : BHyps C Q)
    (g4 : PolyGrowth (fun z : Sp => ‖m.D4 z‖))
    {M M₈ Eb : ℝ}
    (hM : ∀ s ∈ Set.Ioo (0:ℝ) 1, ∫ g, Wt m (θs s g) ^ 4 ∂(gaussPi (N + 1)) ≤ M)
    (hM8 : ∀ s ∈ Set.Ioo (0:ℝ) 1, ∫ g, Wt m (θs s g) ^ 8 ∂(gaussPi (N + 1)) ≤ M₈)
    (hB : ∀ s ∈ Set.Ioo (0:ℝ) 1, ‖βC C s‖ + Q.s⁻¹ ≤ Eb * Q.s⁻¹)
    {s₁ : ℝ} (hs₁ : s₁ ∈ Set.Icc (0:ℝ) 1)
    (o : Frozen.Obs Sp) {M₁ M₂ : ℝ} (hM1 : 0 ≤ M₁) (hM2 : 0 ≤ M₂)
    (h1 : ∀ s ∈ Set.Ioo (0:ℝ) 1, ∫ g, ‖o.gΦ (m.X (θs s g))‖ ^ 4 ∂(gaussPi (N + 1)) ≤ M₁ ^ 4)
    (h2 : ∀ s ∈ Set.Ioo (0:ℝ) 1, ∫ g, ‖fderiv ℝ o.gΦ (m.X (θs s g))‖ ^ 2 ∂(gaussPi (N + 1)) ≤ M₂ ^ 2) :
    |∫ g, o.Φ (m.X (θs s₁ g)) ∂(gaussPi (N + 1)) - ∫ g, o.Φ (m.X (θs 0 g)) ∂(gaussPi (N + 1))| ≤
      cObsC Q K (Real.sqrt (Real.sqrt M)) (Cvar Q K ((KΦC C Q + KΨC C Q) * M) * Eb)
        (Real.sqrt (Real.sqrt (cΔ4 Q K (KΦC C Q) M₈ Eb))) * (M₁ + Q.s * M₂) := by
  set γ := gaussPi (N + 1)
  have hs0 := Q.s_pos
  have hs1 := Q.s_one
  have hM0 : 0 ≤ M := (integral_nonneg fun g => by positivity).trans (hM (1 / 2) (by norm_num))
  have hV : 0 ≤ (KΦC C Q + KΨC C Q) * M :=
    mul_nonneg (add_nonneg (KΦC_nonneg C Q) (KΨC_nonneg C Q)) hM0
  have hCv : 0 ≤ Cvar Q K ((KΦC C Q + KΨC C Q) * M) := by unfold Cvar; positivity
  have hEb : 0 ≤ Eb := by
    have := hB (1 / 2) (by norm_num)
    have h0 : 0 < Q.s⁻¹ := inv_pos.2 hs0
    by_contra hc
    nlinarith [norm_nonneg (βC C (1 / 2)), mul_neg_of_neg_of_pos (not_le.1 hc) h0]
  set T := Real.sqrt (Real.sqrt M) with hTd
  set D := Cvar Q K ((KΦC C Q + KΨC C Q) * M) * Eb with hDd
  have hT0 : 0 ≤ T := Real.sqrt_nonneg _
  have hT4 : T ^ 4 = M := by
    rw [show T ^ 4 = (T ^ 2) ^ 2 by ring, hTd, Real.sq_sqrt (Real.sqrt_nonneg _), Real.sq_sqrt hM0]
  have hD : 0 ≤ D := mul_nonneg hCv hEb
  set D' := Real.sqrt (Real.sqrt (cΔ4 Q K (KΦC C Q) M₈ Eb)) with hD'd
  have hD' : 0 ≤ D' := Real.sqrt_nonneg _
  have hM80 : 0 ≤ M₈ := (integral_nonneg fun g => (even_iff_two_dvd.2 (by norm_num)).pow_nonneg _).trans
    (hM8 (1 / 2) (by norm_num))
  have hc4 : 0 ≤ cΔ4 Q K (KΦC C Q) M₈ Eb := by
    have := Q.hα; unfold cΔ4; positivity
  have hD4 : D' ^ 4 = cΔ4 Q K (KΦC C Q) M₈ Eb := by
    rw [show D' ^ 4 = (D' ^ 2) ^ 2 by ring, hD'd, Real.sq_sqrt (Real.sqrt_nonneg _), Real.sq_sqrt hc4]
  refine m.O1_increment_s hs₁ o fun s hs => ?_
  have hs' := Set.Ioo_subset_Icc_self hs
  have h4 := hM s hs
  have cX : Continuous fun g : Fin (N + 1) → ℝ => m.X (θs s g) :=
    m.contDiff_X.continuous.comp (Frozen.Core.continuous_th _ _)
  let gg : (Fin (N + 1) → ℝ) → ℝ := fun g => ‖o.gΦ (m.X (θs s g))‖
  let hh : (Fin (N + 1) → ℝ) → ℝ := fun g => ‖fderiv ℝ o.gΦ (m.X (θs s g))‖
  let W : (Fin (N + 1) → ℝ) → ℝ := fun g => Wt m (θs s g)
  let a : (Fin (N + 1) → ℝ) → ℝ := fun g => eχC C (Gcp m A (θs s g))
  let b : (Fin (N + 1) → ℝ) → ℝ := fun g => eΔC C (xcp m A (θs s g))
  have cg : Continuous gg := (o.hgΦ.continuous.comp cX).norm
  have ch : Continuous hh := ((o.hgΦ.continuous_fderiv one_ne_zero).comp cX).norm
  have cW : Continuous W := (continuous_Wt m).comp (Frozen.Core.continuous_th _ _)
  have ca : Continuous a := (continuous_eχC C).comp (Frozen.Core.continuous_th _ _)
  have cb : Continuous b := (continuous_eΔC C).comp (Frozen.Core.continuous_th _ _)
  have pg : PolyGrowth gg := m.pg_comp_X (Real.sqrt s) (Real.sqrt (1 - s)) o.p1
  have ph : PolyGrowth hh := m.pg_comp_X (Real.sqrt s) (Real.sqrt (1 - s)) o.p2
  have pW : PolyGrowth W := (pgP_Wt m).comp (Frozen.Core.norm_th_le (Real.sqrt s) (Real.sqrt (1 - s)))
  have pa : PolyGrowth a := (pgP_eχC C).comp (Frozen.Core.norm_th_le (Real.sqrt s) (Real.sqrt (1 - s)))
  have pb : PolyGrowth b := (pgP_eΔC C).comp (Frozen.Core.norm_th_le (Real.sqrt s) (Real.sqrt (1 - s)))
  have g0 : ∀ g, 0 ≤ gg g := fun g => norm_nonneg _
  have h0 : ∀ g, 0 ≤ hh g := fun g => norm_nonneg _
  have W0 : ∀ g, 0 ≤ W g := fun g => zero_le_one.trans (one_le_Wt H _)
  have a0 : ∀ g, 0 ≤ a g := fun g => eχC_nonneg C _
  have b0 : ∀ g, 0 ≤ b g := fun g => eΔC_nonneg C _
  have sq4 : ∀ {F : (Fin (N + 1) → ℝ) → ℝ} {B : ℝ}, ∫ g, F g ^ 4 ∂γ ≤ B ^ 4 →
      ∫ g, (F g ^ 2) ^ 2 ∂γ ≤ (B ^ 2) ^ 2 := fun {F B} hF => by
    simp_rw [← pow_mul]; exact hF
  have eW4 : ∫ g, (W g ^ 2) ^ 2 ∂γ ≤ (T ^ 2) ^ 2 := sq4 (by rw [hT4]; exact h4)
  have eg4 : ∫ g, (gg g ^ 2) ^ 2 ∂γ ≤ (M₁ ^ 2) ^ 2 := sq4 (h1 s hs)
  have l2 : ∀ {F : (Fin (N + 1) → ℝ) → ℝ} {B : ℝ}, Continuous F → PolyGrowth F →
      ∫ g, (F g ^ 2) ^ 2 ∂γ ≤ (B ^ 2) ^ 2 → ∫ g, F g ^ 2 ∂γ ≤ B ^ 2 := fun {F B} cF pF hF => by
    have := cs_pg (cF.pow 2) (pF.pow 2) (continuous_const (y := (1:ℝ))) (polyGrowth_const 1)
      (fun g => sq_nonneg _) (fun g => zero_le_one) (sq_nonneg B) zero_le_one hF (by simp)
    simpa using this
  have eg2 := l2 cg pg eg4
  have eh2 : ∫ g, hh g ^ 2 ∂γ ≤ M₂ ^ 2 := h2 s hs
  have prod2 : ∀ {F : (Fin (N + 1) → ℝ) → ℝ} {B : ℝ}, Continuous F → PolyGrowth F →
      ∫ g, (F g ^ 2) ^ 2 ∂γ ≤ (B ^ 2) ^ 2 → ∫ g, (F g * W g) ^ 2 ∂γ ≤ (B * T) ^ 2 := fun {F B} cF pF hF => by
    have := cs_pg (cF.pow 2) (pF.pow 2) (cW.pow 2) (pW.pow 2) (fun g => sq_nonneg _)
      (fun g => sq_nonneg _) (sq_nonneg B) (sq_nonneg T) hF eW4
    simp_rw [mul_pow]; exact this
  have egW := prod2 cg pg eg4
  have hvar := varC_ent H g4 hs' h4
  have hX : Real.sqrt (∫ g, eχC C (Gcp m A (θs s g)) ^ 2 ∂γ) ≤
      Cvar Q K ((KΦC C Q + KΨC C Q) * M) * (‖βC C s‖ + Q.s⁻¹) :=
    combinedC C Q s hV 3 2 hvar (D := fun θ => eχC C (Gcp m A θ)) (fun θ => rfl) (continuous_eχC C)
  have hY : Real.sqrt (∫ g, eΔC C (xcp m A (θs s g)) ^ 2 ∂γ) ≤
      Cvar Q K ((KΦC C Q + KΨC C Q) * M) * (‖βC C s‖ + Q.s⁻¹) :=
    combinedC C Q s hV 1 0 hvar (D := fun θ => eΔC C (xcp m A θ)) (fun θ => rfl) (continuous_eΔC C)
  have hb := (mul_le_mul_of_nonneg_left (hB s hs) hCv).trans_eq
    (show _ = D * Q.s⁻¹ by rw [hDd]; ring)
  have hDs : 0 ≤ D * Q.s⁻¹ := mul_nonneg hD (inv_nonneg.2 hs0.le)
  have ea : ∫ g, a g ^ 2 ∂γ ≤ (D * Q.s⁻¹) ^ 2 := (Real.sqrt_le_left hDs).1 (hX.trans hb)
  have hDs' : 0 ≤ D' * Q.s⁻¹ := mul_nonneg hD' (inv_nonneg.2 hs0.le)
  have eb4 : ∫ g, b g ^ 4 ∂γ ≤ (D' * Q.s⁻¹) ^ 4 := by
    refine (eΔC_four H hs' (hM8 s hs) ((le_add_of_nonneg_right (inv_nonneg.2 hs0.le)).trans (hB s hs))).trans
      (le_of_eq ?_)
    rw [mul_pow, hD4, inv_pow, show Q.s ^ 4 = (Q.s ^ 2) ^ 2 by ring, Q.s_sq]; rfl
  have ebW := prod2 cb pb (sq4 eb4)
  have eb : ∫ g, b g ^ 2 ∂γ ≤ (D * Q.s⁻¹) ^ 2 := (Real.sqrt_le_left hDs).1 (hY.trans hb)
  have i1 := cs_pg cg pg (cW.pow 2) (pW.pow 2) g0 (fun g => sq_nonneg _) hM1 (sq_nonneg T) eg2 eW4
  have i2 := cs_pg ch ph (cW.pow 2) (pW.pow 2) h0 (fun g => sq_nonneg _) hM2 (sq_nonneg T) eh2 eW4
  have i3 := cs_pg (cg.mul cW) (pg.mul pW) ca pa (fun g => mul_nonneg (g0 g) (W0 g)) a0
    (mul_nonneg hM1 hT0) hDs egW ea
  have i4 : ∫ g, hh g * W g * b g ∂γ ≤ M₂ * (D' * Q.s⁻¹ * T) := by
    have h := cs_pg ch ph (cb.mul cW) (pb.mul pW) h0 (fun g => mul_nonneg (b0 g) (W0 g)) hM2
      (mul_nonneg hDs' hT0) eh2 ebW
    refine le_trans (le_of_eq (integral_congr_ae (Filter.Eventually.of_forall fun g => ?_))) h
    show hh g * W g * b g = hh g * (b g * W g); ring
  have i5 := cs_pg (cg.mul cW) (pg.mul pW) cb pb (fun g => mul_nonneg (g0 g) (W0 g)) b0
    (mul_nonneg hM1 hT0) hDs egW eb
  have n1 : Integrable (fun g => gg g * W g ^ 2) γ :=
    (pg.mul (pW.pow 2)).integrable (cg.mul (cW.pow 2)).aestronglyMeasurable
  have n2 : Integrable (fun g => hh g * W g ^ 2) γ :=
    (ph.mul (pW.pow 2)).integrable (ch.mul (cW.pow 2)).aestronglyMeasurable
  have n3 : Integrable (fun g => gg g * W g * a g) γ :=
    ((pg.mul pW).mul pa).integrable ((cg.mul cW).mul ca).aestronglyMeasurable
  have n4 : Integrable (fun g => hh g * W g * b g) γ :=
    ((ph.mul pW).mul pb).integrable ((ch.mul cW).mul cb).aestronglyMeasurable
  have n5 : Integrable (fun g => gg g * W g * b g) γ :=
    ((pg.mul pW).mul pb).integrable ((cg.mul cW).mul cb).aestronglyMeasurable
  have k1 := cO1_nonneg (K := K) Q.base
  have k2 := cO2_nonneg (K := K) Q.base
  have hA : Integrable (fun g => cO1 Q.base K * (gg g * W g ^ 2 + hh g * W g ^ 2)) γ :=
    (n1.add n2).const_mul _
  have hB1 : Integrable (fun g => Q.s * (gg g * W g * a g)) γ := n3.const_mul _
  have hB2 : Integrable (fun g => Q.s ^ 2 * (hh g * W g * b g)) γ := n4.const_mul _
  have hB3 : Integrable (fun g => Q.s * (gg g * W g * b g)) γ := n5.const_mul _
  have hB12 : Integrable (fun g => Q.s * (gg g * W g * a g) + Q.s ^ 2 * (hh g * W g * b g)) γ := hB1.add hB2
  have hBB : Integrable (fun g => cO2 Q.base K * (Q.s * (gg g * W g * a g) +
      Q.s ^ 2 * (hh g * W g * b g) + Q.s * (gg g * W g * b g))) γ := (hB12.add hB3).const_mul _
  have hval : ∫ g, (cO1 Q.base K * (gg g * W g ^ 2 + hh g * W g ^ 2) +
      cO2 Q.base K * (Q.s * (gg g * W g * a g) + Q.s ^ 2 * (hh g * W g * b g) +
        Q.s * (gg g * W g * b g))) ∂γ =
      cO1 Q.base K * (∫ g, gg g * W g ^ 2 ∂γ + ∫ g, hh g * W g ^ 2 ∂γ) +
      cO2 Q.base K * (Q.s * ∫ g, gg g * W g * a g ∂γ + Q.s ^ 2 * ∫ g, hh g * W g * b g ∂γ +
        Q.s * ∫ g, gg g * W g * b g ∂γ) := by
    rw [integral_add hA hBB, integral_const_mul, integral_const_mul, integral_add n1 n2,
      integral_add hB12 hB3, integral_add hB1 hB2, integral_const_mul, integral_const_mul, integral_const_mul]
  calc |∫ g, m.RHS o (θs s g) ∂γ| ≤ ∫ g, |m.RHS o (θs s g)| ∂γ := abs_integral_le_integral_abs
    _ ≤ _ := integral_mono_of_nonneg (Filter.Eventually.of_forall fun g => abs_nonneg _) (hA.add hBB)
        (Filter.Eventually.of_forall fun g => by
          refine (abs_rhs_locC H o (θs s g)).trans (le_of_eq ?_)
          show cO1 Q.base K * ((gg g + hh g) * W g ^ 2) + cO2 Q.base K * (Q.s * (gg g * W g * a g) +
            Q.s ^ 2 * (hh g * W g * b g) + Q.s * (gg g * W g * b g)) =
            cO1 Q.base K * (gg g * W g ^ 2 + hh g * W g ^ 2) + cO2 Q.base K * (Q.s * (gg g * W g * a g) +
            Q.s ^ 2 * (hh g * W g * b g) + Q.s * (gg g * W g * b g)); ring)
    _ = _ := hval
    _ ≤ cO1 Q.base K * (M₁ * T ^ 2 + M₂ * T ^ 2) + cO2 Q.base K * (Q.s * (M₁ * T * (D * Q.s⁻¹)) +
          Q.s ^ 2 * (M₂ * (D' * Q.s⁻¹ * T)) + Q.s * (M₁ * T * (D * Q.s⁻¹))) :=
        add_le_add (mul_le_mul_of_nonneg_left (add_le_add i1 i2) k1)
          (mul_le_mul_of_nonneg_left (add_le_add (add_le_add (mul_le_mul_of_nonneg_left i3 hs0.le)
            (mul_le_mul_of_nonneg_left i4 (sq_nonneg _))) (mul_le_mul_of_nonneg_left i5 hs0.le)) k2)
    _ = cO1 Q.base K * T ^ 2 * (M₁ + M₂) + cO2 Q.base K * T * (2 * D * M₁ + D' * (Q.s * M₂)) := by
        field_simp; ring
    _ ≤ _ := by
        unfold cObsC
        have q1 : M₂ ≤ Q.s * M₂ := le_mul_of_one_le_left hM2 hs1
        have q2 : 0 ≤ cO1 Q.base K * T ^ 2 := by positivity
        have q3 : 0 ≤ cO2 Q.base K * T := by positivity
        have q5 : 0 ≤ Q.s * M₂ := by positivity
        have q6 : 2 * D * M₁ + D' * (Q.s * M₂) ≤ (2 * D + D') * (M₁ + Q.s * M₂) := by
          nlinarith [mul_nonneg hD q5, mul_nonneg hD' hM1]
        have q7 := mul_le_mul_of_nonneg_left q6 q3
        have q8 := mul_le_mul_of_nonneg_left (add_le_add_right q1 M₁) q2
        refine (add_le_add q8 q7).trans (le_of_eq ?_); ring

end FrozenCGMT.Mask

namespace FrozenCGMT.MSR

open FrozenCGMT.Bridge
open FrozenCGMT.Est (Consts)

variable {ι κ K τ : Type*} [Fintype ι] [Fintype κ] [Fintype K] [Fintype τ]
  [DecidableEq ι] [DecidableEq κ] [DecidableEq K]

local notation "nR" => (Fintype.card ι : ℝ)
local notation "θs" => Frozen.Core.thS
local notation "Sp" => EuclideanSpace ℝ ((ι ⊕ κ) × K)

namespace PopProb

variable {ΞL ΞR : Type*} [TopologicalSpace ΞL] [MeasurableSpace ΞL] [OpensMeasurableSpace ΞL]
  [SecondCountableTopology ΞL] [TopologicalSpace ΞR] [MeasurableSpace ΞR] [OpensMeasurableSpace ΞR]
  [SecondCountableTopology ΞR]
  {S : Cols K} (P : PopProb S τ ΞL ΞR) {V : KP S} {Q : Consts ι κ} {d : ℝ} {ξ : ι → ΞL} {ς : κ → ΞR}

/-- **`thm:obs` for MSR actions, for EVERY `s₁ ∈ [0, 1]`**, on good row inputs. -/
theorem obs_msr_s (H : P.QHyps Q) (hA : S.A.Nonempty) (hV : P.Φ V = V) (hd : 0 ≤ d)
    (G : P.GoodS V Q d (ξ, ς)) {s₁ : ℝ} (hs₁ : s₁ ∈ Set.Icc (0:ℝ) 1)
    (o : Frozen.Obs Sp) {M₁ M₂ : ℝ} (hM1 : 0 ≤ M₁) (hM2 : 0 ≤ M₂)
    (h1 : ∀ s ∈ Set.Ioo (0:ℝ) 1, ∫ g, ‖o.gΦ ((P.inst V ξ ς).core.X (θs s g))‖ ^ 4
      ∂(gaussPi (NC ι κ K + 1)) ≤ M₁ ^ 4)
    (h2 : ∀ s ∈ Set.Ioo (0:ℝ) 1, ∫ g, ‖fderiv ℝ o.gΦ ((P.inst V ξ ς).core.X (θs s g))‖ ^ 2
      ∂(gaussPi (NC ι κ K + 1)) ≤ M₂ ^ 2) :
    |∫ g, o.Φ ((P.inst V ξ ς).core.X (θs s₁ g)) ∂(gaussPi (NC ι κ K + 1)) -
      ∫ g, o.Φ ((P.inst V ξ ς).core.X (θs 0 g)) ∂(gaussPi (NC ι κ K + 1))| ≤
      P.KObs V Q d * (M₁ + Q.s * M₂) := by
  have h := Mask.obsC_general_s ((P.inst V ξ ς).bhyps H.h3 H.h4 H.hQ) (P.inst V ξ ς).g4
    (fun s hs => P.moment4_good H.hα hd G (Set.Ioo_subset_Icc_self hs))
    (fun s hs => P.moments_good H.hα hd G (r := 2) (by norm_num) (Set.Ioo_subset_Icc_self hs))
    (fun s hs => P.beta_good H hA hV hd G (Set.Ioo_subset_Icc_self hs))
    hs₁ o hM1 hM2 h1 h2
  have hK : Mask.KΦC (P.inst V ξ ς).coords Q = (4 * Q.α + P.G0 V) * Q.φ₁ ^ 2 := by
    unfold Mask.KΦC; rw [P.G0C_inst H.hα]
  rw [P.Vb_inst H.hα, hK] at h
  exact h

/-- **`cor:obs-smooth` for MSR actions, for EVERY `s₁ ∈ [0, 1]`**, on good row inputs. -/
theorem obs_smooth_msr_s (H : P.QHyps Q) (hA : S.A.Nonempty) (hV : P.Φ V = V) (hd : 0 ≤ d)
    (G : P.GoodS V Q d (ξ, ς)) {s₁ : ℝ} (hs₁ : s₁ ∈ Set.Icc (0:ℝ) 1)
    (o : Frozen.Obs Sp) {Cζ : ℝ} (hC : 0 ≤ Cζ) (q : ℕ)
    (h1 : ∀ z, ‖o.gΦ z‖ ≤ Cζ / Q.s * (1 + ‖z‖ / Q.s) ^ q)
    (h2 : ∀ z, ‖fderiv ℝ o.gΦ z‖ ≤ Cζ / nR * (1 + ‖z‖ / Q.s) ^ q) :
    let R := Cζ * Real.sqrt (Real.sqrt (P.MoR V d (q + 1)))
    |∫ g, o.Φ ((P.inst V ξ ς).core.X (θs s₁ g)) ∂(gaussPi (NC ι κ K + 1)) -
      ∫ g, o.Φ ((P.inst V ξ ς).core.X (θs 0 g)) ∂(gaussPi (NC ι κ K + 1))| ≤ P.KObs V Q d * (2 * R) / Q.s ∧
    (∫ g, o.Φ ((P.inst V ξ ς).core.X (θs s₁ g)) ^ 2 ∂(gaussPi (NC ι κ K + 1)) -
      (∫ g, o.Φ ((P.inst V ξ ς).core.X (θs s₁ g)) ∂(gaussPi (NC ι κ K + 1))) ^ 2 ≤ P.KVar V Q d * R ^ 2 / nR) ∧
    ∀ t : ℝ, 0 < t → gaussPi (NC ι κ K + 1) {g | (P.KObs V Q d * (2 * R) + t) / Q.s ≤
      |o.Φ ((P.inst V ξ ς).core.X (θs s₁ g)) -
        ∫ g, o.Φ ((P.inst V ξ ς).core.X (θs 0 g)) ∂(gaussPi (NC ι κ K + 1))|} ≤
      ENNReal.ofReal (P.KVar V Q d * R ^ 2 / t ^ 2) := by
  intro R
  have hs0 := Q.s_pos
  have hn := nR_pos Q
  have hR : 0 ≤ R := mul_nonneg hC (Real.sqrt_nonneg _)
  have m1 : ∀ s ∈ Set.Icc (0:ℝ) 1, ∫ g, ‖o.gΦ ((P.inst V ξ ς).core.X (θs s g))‖ ^ 4
      ∂(gaussPi (NC ι κ K + 1)) ≤ (R / Q.s) ^ 4 := fun s hs => by
    refine (P.growth_L4 H hd G q (F := fun z => ‖o.gΦ z‖) (div_nonneg hC hs0.le)
      (fun z => norm_nonneg _) h1 hs).trans (le_of_eq ?_)
    simp only [R]; ring
  have m2 : ∀ s ∈ Set.Icc (0:ℝ) 1, ∫ g, ‖fderiv ℝ o.gΦ ((P.inst V ξ ς).core.X (θs s g))‖ ^ 4
      ∂(gaussPi (NC ι κ K + 1)) ≤ (R / nR) ^ 4 := fun s hs => by
    refine (P.growth_L4 H hd G q (F := fun z => ‖fderiv ℝ o.gΦ z‖)
      (div_nonneg hC hn.le) (fun z => norm_nonneg _) h2 hs).trans (le_of_eq ?_)
    simp only [R]; ring
  have m2' : ∀ s ∈ Set.Icc (0:ℝ) 1, ∫ g, ‖fderiv ℝ o.gΦ ((P.inst V ξ ς).core.X (θs s g))‖ ^ 2
      ∂(gaussPi (NC ι κ K + 1)) ≤ (R / nR) ^ 2 := fun s hs => by
    have ch : Continuous fun g => ‖fderiv ℝ o.gΦ ((P.inst V ξ ς).core.X (θs s g))‖ :=
      ((o.hgΦ.continuous_fderiv one_ne_zero).comp
        ((P.inst V ξ ς).core.contDiff_X.continuous.comp (Frozen.Core.continuous_th _ _))).norm
    have ph := (P.inst V ξ ς).core.pg_comp_X (Real.sqrt s) (Real.sqrt (1 - s)) o.p2
    have h := cs_pg (ch.pow 2) (ph.pow 2) (continuous_const (y := (1:ℝ))) (polyGrowth_const 1)
      (fun g => sq_nonneg _) (fun g => zero_le_one) (sq_nonneg (R / nR)) zero_le_one
      (by
        refine le_trans (le_of_eq (integral_congr_ae (Filter.Eventually.of_forall fun g => ?_)))
          ((m2 s hs).trans (le_of_eq (by ring)))
        exact (pow_mul _ 2 2).symm) (by simp)
    simpa using h
  have a1 := P.obs_msr_s H hA hV hd G hs₁ o (div_nonneg hR hs0.le) (div_nonneg hR hn.le)
    (fun s hs => m1 s (Set.Ioo_subset_Icc_self hs)) (fun s hs => m2' s (Set.Ioo_subset_Icc_self hs))
  have a1' : |∫ g, o.Φ ((P.inst V ξ ς).core.X (θs s₁ g)) ∂(gaussPi (NC ι κ K + 1)) -
      ∫ g, o.Φ ((P.inst V ξ ς).core.X (θs 0 g)) ∂(gaussPi (NC ι κ K + 1))| ≤
      P.KObs V Q d * (2 * R) / Q.s := by
    refine a1.trans (le_of_eq ?_)
    rw [← Q.s_sq]; field_simp; ring
  have a2 : ∫ g, o.Φ ((P.inst V ξ ς).core.X (θs s₁ g)) ^ 2 ∂(gaussPi (NC ι κ K + 1)) -
      (∫ g, o.Φ ((P.inst V ξ ς).core.X (θs s₁ g)) ∂(gaussPi (NC ι κ K + 1))) ^ 2 ≤
      P.KVar V Q d * R ^ 2 / nR := by
    refine (P.obs_var_msr H hd G o hs₁ (div_nonneg hR hs0.le) (m1 s₁ hs₁)).trans (le_of_eq ?_)
    rw [div_pow, Q.s_sq]; ring
  refine ⟨a1', a2, fun t ht => ?_⟩
  refine cheb_step (memLp_of_pg ((P.inst V ξ ς).core.contDiff_FΦ o _ _).continuous
    ((P.inst V ξ ς).core.pg_FΦ o _ _)) hs0 ht a1' ?_
  rw [Q.s_sq]; exact a2

/-- **Tail bound for the order parameters, for EVERY `s ∈ [0, 1]`**, on good row inputs. -/
theorem order_tail_s (H : P.QHyps Q) (hA : S.A.Nonempty) (hV : P.Φ V = V) (hd : 0 ≤ d)
    (G : P.GoodS V Q d (ξ, ς)) {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1)
    (i : Fin 4 × K × K) {t : ℝ} (ht : 0 < t) :
    gaussPi (NC ι κ K + 1) {g | (P.Ebd V Q d + t) / Q.s ≤
      |Mask.entC (P.inst V ξ ς).core S.A i (θs s g) - Mask.tgtC (P.inst V ξ ς).coords i|} ≤
      ENNReal.ofReal (P.Vb V Q d / t ^ 2) := by
  have hs0 := Q.s_pos
  have hc := (Mask.continuous_entC (m := (P.inst V ξ ς).core) (A := S.A) i).comp
    (Frozen.Core.continuous_th (N := NC ι κ K) (Real.sqrt s) (Real.sqrt (1 - s)))
  have hp := (Mask.pgP_entC (m := (P.inst V ξ ς).core) (A := S.A) i).comp
    (Frozen.Core.norm_th_le (N := NC ι κ K) (Real.sqrt s) (Real.sqrt (1 - s)))
  refine cheb_step (Y := fun g => Mask.entC (P.inst V ξ ς).core S.A i (θs s g))
    (memLp_of_pg hc hp) hs0 ht ?_ ?_
  · have h := P.beta_good H hA hV hd G hs
    have h' : |Mask.βC (P.inst V ξ ς).coords s i| ≤ ‖Mask.βC (P.inst V ξ ς).coords s‖ := by
      rw [← Real.norm_eq_abs]; exact norm_le_pi_norm _ i
    have h0 : 0 ≤ Q.s⁻¹ := inv_nonneg.2 hs0.le
    rw [div_eq_mul_inv]
    exact h'.trans (by linarith)
  · have h := Mask.varC_ent ((P.inst V ξ ς).bhyps H.h3 H.h4 H.hQ) (P.inst V ξ ς).g4 hs
      (P.moment4_good H.hα hd G hs) i
    rw [P.Vb_inst H.hα] at h
    rw [Q.s_sq]
    exact h

end PopProb

/-- `ObsConcl` for every `s ∈ [0, 1]`. -/
def ObsConclS {K τ : Type*} [Fintype K] [DecidableEq K] [Fintype τ] (P : MProb ι κ K τ) (Q : Consts ι κ)
    (C : ℝ) : Prop :=
  ∀ s₁ ∈ Set.Icc (0:ℝ) 1,
    ∀ (o : Frozen.Obs (EuclideanSpace ℝ ((ι ⊕ κ) × K))) (M₁ M₂ : ℝ), 0 ≤ M₁ → 0 ≤ M₂ →
      (∀ s ∈ Set.Ioo (0:ℝ) 1, ∫ g, ‖o.gΦ (P.core.X (θs s g))‖ ^ 4 ∂(gaussPi (NC ι κ K + 1)) ≤ M₁ ^ 4) →
      (∀ s ∈ Set.Ioo (0:ℝ) 1, ∫ g, ‖fderiv ℝ o.gΦ (P.core.X (θs s g))‖ ^ 2
        ∂(gaussPi (NC ι κ K + 1)) ≤ M₂ ^ 2) →
      |∫ g, o.Φ (P.core.X (θs s₁ g)) ∂(gaussPi (NC ι κ K + 1)) -
        ∫ g, o.Φ (P.core.X (θs 0 g)) ∂(gaussPi (NC ι κ K + 1))| ≤ C * (M₁ + Q.s * M₂)

/-- `SmoothConcl` for every `s ∈ [0, 1]`. -/
def SmoothConclS {K τ : Type*} [Fintype K] [DecidableEq K] [Fintype τ] (P : MProb ι κ K τ) (Q : Consts ι κ)
    (C Cv : ℝ) (R : ℕ → ℝ) : Prop :=
  ∀ s₁ ∈ Set.Icc (0:ℝ) 1,
    ∀ (o : Frozen.Obs (EuclideanSpace ℝ ((ι ⊕ κ) × K))) (Cζ : ℝ) (q : ℕ), 0 ≤ Cζ →
      (∀ z, ‖o.gΦ z‖ ≤ Cζ / Q.s * (1 + ‖z‖ / Q.s) ^ q) →
      (∀ z, ‖fderiv ℝ o.gΦ z‖ ≤ Cζ / (Fintype.card ι : ℝ) * (1 + ‖z‖ / Q.s) ^ q) →
      |∫ g, o.Φ (P.core.X (θs s₁ g)) ∂(gaussPi (NC ι κ K + 1)) -
        ∫ g, o.Φ (P.core.X (θs 0 g)) ∂(gaussPi (NC ι κ K + 1))| ≤ C * (2 * (Cζ * R q)) / Q.s ∧
      (∫ g, o.Φ (P.core.X (θs s₁ g)) ^ 2 ∂(gaussPi (NC ι κ K + 1)) -
        (∫ g, o.Φ (P.core.X (θs s₁ g)) ∂(gaussPi (NC ι κ K + 1))) ^ 2 ≤
          Cv * (Cζ * R q) ^ 2 / (Fintype.card ι : ℝ)) ∧
      ∀ t : ℝ, 0 < t → gaussPi (NC ι κ K + 1) {g | (C * (2 * (Cζ * R q)) + t) / Q.s ≤
        |o.Φ (P.core.X (θs s₁ g)) - ∫ g, o.Φ (P.core.X (θs 0 g)) ∂(gaussPi (NC ι κ K + 1))|} ≤
        ENNReal.ofReal (Cv * (Cζ * R q) ^ 2 / t ^ 2)

namespace GDPop

variable (D : GDPop) {M : ℕ} {Q : Consts ι κ} {d : ℝ}

/-- **`thm:obs` for gradient descent, for EVERY `s ∈ [0, 1]`**, on good row inputs. -/
theorem obs_gd_s (hM : 0 < M) (H : (D.pop M).QHyps Q) (hd : 0 ≤ d) {ξ : ι → ℝ} {ς : κ → ℝ}
    (hL : D.GoodL M Q d ξ) (hR : D.GoodR M Q d ς) :
    ObsConclS (D.path M ξ ς) Q ((D.pop M).KObs (D.fp M) Q d) := fun _ hs o _ _ m1 m2 h1 h2 =>
  (D.pop M).obs_msr_s H ⟨_, mem_U ⟨0, hM⟩⟩ (D.pop M).fp_spec hd ⟨hL, hR⟩ hs o m1 m2 h1 h2

/-- **`cor:obs-smooth` for gradient descent, for EVERY `s ∈ [0, 1]`**, on good row inputs. -/
theorem obs_smooth_gd_s (hM : 0 < M) (H : (D.pop M).QHyps Q) (hd : 0 ≤ d) {ξ : ι → ℝ} {ς : κ → ℝ}
    (hL : D.GoodL M Q d ξ) (hR : D.GoodR M Q d ς) :
    SmoothConclS (D.path M ξ ς) Q ((D.pop M).KObs (D.fp M) Q d) ((D.pop M).KVar (D.fp M) Q d)
      (fun q => Real.sqrt (Real.sqrt ((D.pop M).MoR (D.fp M) d (q + 1)))) := fun _ hs o _ q hC h1 h2 =>
  (D.pop M).obs_smooth_msr_s H ⟨_, mem_U ⟨0, hM⟩⟩ (D.pop M).fp_spec hd ⟨hL, hR⟩ hs o hC q h1 h2

end GDPop

namespace SGDPop

variable {M : ℕ} (D : SGDPop M) {Q : Consts ι κ} {d : ℝ}

/-- **`thm:obs` for SGD, for EVERY `s ∈ [0, 1]`**, on good row inputs. -/
theorem obs_sgd_s (hM : 0 < M) (H : D.pop.QHyps Q) (hd : 0 ≤ d) {ξ : ι → Inp M} {ς : κ → Inp M}
    (G : D.pop.GoodS D.pop.fp Q d (ξ, ς)) :
    ObsConclS (D.path D.pop.fp ξ ς) Q (D.pop.KObs D.pop.fp Q d) := fun _ hs o _ _ m1 m2 h1 h2 =>
  D.pop.obs_msr_s H ⟨_, memS_U ⟨0, hM⟩⟩ D.pop.fp_spec hd G hs o m1 m2 h1 h2

/-- **`cor:obs-smooth` for SGD, for EVERY `s ∈ [0, 1]`**, on good row inputs. -/
theorem obs_smooth_sgd_s (hM : 0 < M) (H : D.pop.QHyps Q) (hd : 0 ≤ d) {ξ : ι → Inp M} {ς : κ → Inp M}
    (G : D.pop.GoodS D.pop.fp Q d (ξ, ς)) :
    SmoothConclS (D.path D.pop.fp ξ ς) Q (D.pop.KObs D.pop.fp Q d) (D.pop.KVar D.pop.fp Q d)
      (fun q => Real.sqrt (Real.sqrt (D.pop.MoR D.pop.fp d (q + 1)))) := fun _ hs o _ q hC h1 h2 =>
  D.pop.obs_smooth_msr_s H ⟨_, memS_U ⟨0, hM⟩⟩ D.pop.fp_spec hd G hs o hC q h1 h2

end SGDPop

end FrozenCGMT.MSR
