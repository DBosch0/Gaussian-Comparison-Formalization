/-
**Observables of the stationary point, with row-local variables and a random `‖H⁻¹‖`** (`cor:rowlaw` in the setting
of `thm:nonconvex`, for fixed row inputs).

For a `Core` with coupled columns `A` as in `Mask/Comparison`, and a `C²` observable with
`‖∇Φ(x)‖ ≤ φ₁(√n + ‖x‖)/n`, `‖∇²Φ‖ ≤ φ₂/n`:

* `obsC_transfer`: `|E Φ(x₁) − E Φ(x₀)| ≤ K_O/√n` if `‖β(s)‖ + n^{-1/2} ≤ E_b n^{-1/2}` on `(0,1)`;
* `obsC_var`: `Var Φ(x_s) ≤ K_Φ M/n`;
* **`obsC_fluct`**: `P(|Φ(x₁) − E Φ(x₀)| ≥ (K_O + t)/√n) ≤ K_Φ M/t²`;
* `ohyps_L`, `ohyps_R`: the row averages `n⁻¹Σ_i φ(ℓ_i)`, `p⁻¹Σ_j φ(ρ_j)` satisfy the hypotheses. The rows are full rows:
  they include the row-local variables.
-/
import FrozenCGMT.Mask.Comparison
import FrozenCGMT.Frozen.RowObs

open Matrix Finset RealInnerProductSpace FrozenCGMT.Gauss MeasureTheory WithLp

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option maxSynthPendingDepth 3

namespace FrozenCGMT.Mask

open FrozenCGMT.Bridge
open FrozenCGMT.Est (Emat Pm bd χL χR ΓL ΓR vn OpLe fro Consts)

variable {ι κ K : Type*} [Fintype ι] [Fintype κ] [Fintype K]
  [DecidableEq ι] [DecidableEq κ] [DecidableEq K]

local notation "Sp" => EuclideanSpace ℝ ((ι ⊕ κ) × K)
local notation "nR" => (Fintype.card ι : ℝ)
local notation "pR" => (Fintype.card κ : ℝ)

variable {N : ℕ} {Λ : Type*} [Fintype Λ] {A : Finset K}
variable {m : Frozen.Core (EuclideanSpace ℝ ((ι ⊕ κ) × K)) N}
variable {C : MCoords m A Λ} {Q : Consts ι κ}

local notation "γ" => gaussPi (N + 1)
local notation "θs" => Frozen.Core.thS

/-- An observable with the bounds of `eq:Phiass`. -/
structure OHyps (Q : Consts ι κ) (o : Frozen.Obs (EuclideanSpace ℝ ((ι ⊕ κ) × K))) : Prop where
  hg : ∀ z, vn (ofLp (o.gΦ z)) ≤ Q.φ₁ * (Real.sqrt nR + vn (ofLp z)) / nR
  hM : ∀ z, OpLe (mat (fderiv ℝ o.gΦ z)) (Q.φ₂ / nR)

lemma OHyps.ch {o : Frozen.Obs (EuclideanSpace ℝ ((ι ⊕ κ) × K))} (O : OHyps Q o) (H : BHyps C Q) :
    CHyps C Q 0 o where
  hκ := H.hκ
  hT := H.hT
  hF := H.hF
  hPs := by simp
  hP := zero_hP (div_nonneg Q.hπ₀ (nR_pos Q).le)
  hg _ := O.hg _
  hM _ := Est.MBound.of_opLe (O.hM _)

/-- The constant `K_O`. -/
noncomputable def KOC (C : MCoords m A Λ) (Q : Consts ι κ) (M Eb : ℝ) : ℝ :=
  Est.Frozen.A1 (K := K) (Q := Q.base) * M + Real.sqrt M *
    ((Est.Frozen.B1 (Q := Q.base) + Est.Frozen.C1' (K := K) (Q := Q.base)) *
      (Cvar Q K ((KΦC C Q + KΨC C Q) * M) * Eb))

/-- **Transfer of the mean.** -/
theorem obsC_transfer (H : BHyps C Q) (g4 : PolyGrowth (fun z : Sp => ‖m.D4 z‖))
    {M : ℝ} (hM : ∀ s ∈ Set.Ioo (0:ℝ) 1, ∫ g, Wt m (θs s g) ^ 4 ∂γ ≤ M)
    {Eb : ℝ} (hB : ∀ s ∈ Set.Ioo (0:ℝ) 1, ‖βC C s‖ + Q.s⁻¹ ≤ Eb * Q.s⁻¹)
    {o : Frozen.Obs (EuclideanSpace ℝ ((ι ⊕ κ) × K))} (O : OHyps Q o) :
    |∫ g, o.Φ (m.X (θs 1 g)) ∂γ - ∫ g, o.Φ (m.X (θs 0 g)) ∂γ| ≤ KOC C Q M Eb / Q.s := by
  obtain ⟨a1, b1, c1, -, -, -⟩ := Est.Frozen.consts_nonneg (K := K) (Q := Q.base)
  have hM0 : 0 ≤ M := (integral_nonneg fun g => by positivity).trans (hM (1 / 2) (by norm_num))
  have hV : 0 ≤ (KΦC C Q + KΨC C Q) * M :=
    mul_nonneg (add_nonneg (KΦC_nonneg C Q) (KΨC_nonneg C Q)) hM0
  have hCv : 0 ≤ Cvar Q K ((KΦC C Q + KΨC C Q) * M) := by unfold Cvar; positivity
  have hs := Q.s_pos
  refine m.O1_increment o fun s hs' => ?_
  have h4 := hM s hs'
  have h3 : ∫ g, Wt m (θs s g) ^ 3 ∂γ ≤ M := by
    refine le_trans (integral_mono
      ((pg_Wt_s m s 3).integrable (continuous_Wt_s m s 3).aestronglyMeasurable)
      ((pg_Wt_s m s 4).integrable (continuous_Wt_s m s 4).aestronglyMeasurable) fun g => ?_) h4
    exact pow_le_pow_right₀ (one_le_Wt H _) (by norm_num)
  have hvar := varC_ent H g4 (Set.Ioo_subset_Icc_self hs') h4
  have e1 := boundC_O1 (O.ch H) s h3 h4
  have hX : Real.sqrt (∫ g, eχC C (Gcp m A (θs s g)) ^ 2 ∂γ) ≤
      Cvar Q K ((KΦC C Q + KΨC C Q) * M) * (‖βC C s‖ + Q.s⁻¹) :=
    combinedC C Q s hV 3 2 hvar (D := fun θ => eχC C (Gcp m A θ)) (fun θ => rfl) (continuous_eχC C)
  have hY : Real.sqrt (∫ g, eΔC C (xcp m A (θs s g)) ^ 2 ∂γ) ≤
      Cvar Q K ((KΦC C Q + KΨC C Q) * M) * (‖βC C s‖ + Q.s⁻¹) :=
    combinedC C Q s hV 1 0 hvar (D := fun θ => eΔC C (xcp m A θ)) (fun θ => rfl) (continuous_eΔC C)
  have hb := mul_le_mul_of_nonneg_left (hB s hs') hCv
  refine e1.trans ?_
  have s4 := Real.sqrt_nonneg M
  have q1 := mul_le_mul_of_nonneg_left (hX.trans hb) b1
  have q2 := mul_le_mul_of_nonneg_left (hY.trans hb) c1
  have q3 := mul_le_mul_of_nonneg_left (add_le_add q1 q2) s4
  refine (add_le_add_right q3 _).trans (le_of_eq ?_)
  unfold KOC
  field_simp

/-- **`Var Φ(x_s) ≤ K_Φ M/n`.** -/
theorem obsC_var (H : BHyps C Q) {s M : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1)
    (hM : ∫ g, Wt m (θs s g) ^ 4 ∂γ ≤ M) {o : Frozen.Obs (EuclideanSpace ℝ ((ι ⊕ κ) × K))} (O : OHyps Q o) :
    ∫ g, o.Φ (m.X (θs s g)) ^ 2 ∂γ - (∫ g, o.Φ (m.X (θs s g)) ∂γ) ^ 2 ≤ KΦC C Q * M / nR := by
  obtain ⟨h1, h2⟩ := sqrt_s_le hs
  refine (m.var_Φ o (Real.sqrt s) (Real.sqrt (1 - s))).trans ?_
  refine int_gradC m s (f := fun c g => m.FΦd o (Real.sqrt s) (Real.sqrt (1 - s)) c g)
    (fun c => ((m.pg_FΦd o _ _ c).pow 2).integrable
      (((m.contDiff_FΦd o _ _ c).continuous.pow 2).aestronglyMeasurable)) (KΦC_nonneg C Q) (nR_pos Q)
    (fun g => ?_) hM
  simp_rw [m.FΦd_eq o _ _, neg_sq]
  exact gradΦ_W (O.ch H) (Frozen.Core.th _ _ g) h1 h2

/-- **Observables: `Φ(x₁) = E Φ(x₀) + O_P(n^{-1/2})`.** -/
theorem obsC_fluct (H : BHyps C Q) (g4 : PolyGrowth (fun z : Sp => ‖m.D4 z‖))
    {M : ℝ} (hM : ∀ s ∈ Set.Icc (0:ℝ) 1, ∫ g, Wt m (θs s g) ^ 4 ∂γ ≤ M)
    {Eb : ℝ} (hB : ∀ s ∈ Set.Ioo (0:ℝ) 1, ‖βC C s‖ + Q.s⁻¹ ≤ Eb * Q.s⁻¹)
    {o : Frozen.Obs (EuclideanSpace ℝ ((ι ⊕ κ) × K))} (O : OHyps Q o) {t : ℝ} (ht : 0 < t) :
    γ {g | (KOC C Q M Eb + t) / Q.s ≤ |o.Φ (m.X (θs 1 g)) - ∫ g, o.Φ (m.X (θs 0 g)) ∂γ|} ≤
      ENNReal.ofReal (KΦC C Q * M / t ^ 2) := by
  have hs1 : (1:ℝ) ∈ Set.Icc (0:ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  refine cheb_step (memLp_of_pg (m.contDiff_FΦ o _ _).continuous (m.pg_FΦ o _ _)) Q.s_pos ht
    (obsC_transfer H g4 (fun s hs => hM s (Set.Ioo_subset_Icc_self hs)) hB O) ?_
  rw [Q.s_sq]
  exact obsC_var H hs1 (hM 1 hs1) O

/-! ### Row averages -/

/-- The row average over the `L`-rows satisfies the observable hypotheses. -/
lemma ohyps_L (Q : Consts ι κ) (F : RowFn K) (hF1 : Real.sqrt 2 * F.h₁ ≤ Q.φ₁) (hF2 : Real.sqrt 2 * F.h₂ ≤ Q.φ₁)
    (hF3 : F.h₂ ≤ Q.φ₂) : OHyps Q (rowObs F (wL (ι := ι) (κ := κ))) := by
  have hn := nR_pos Q
  have hw : ∀ r, 0 ≤ wL (ι := ι) (κ := κ) r := fun r => by
    rcases r with i | j <;> simp [wL] <;> positivity
  have hwm : ∀ r, wL (ι := ι) (κ := κ) r ≤ nR⁻¹ := fun r => by
    rcases r with i | j <;> simp [wL] <;> positivity
  have hS : ∑ r, wL (ι := ι) (κ := κ) r ^ 2 = nR⁻¹ := by
    simp [wL, Fintype.sum_sum_type]; field_simp
  refine ⟨fun z => ?_, fun z => opLe_mat ((rowObs_hM hw (by positivity) hwm z).trans (by
      rw [div_eq_inv_mul]; exact mul_le_mul_of_nonneg_left hF3 (by positivity)))⟩
  rw [vn_ofLp, vn_ofLp]
  refine (rowObs_hg hw (by positivity) hwm z).trans ?_
  rw [hS, Real.sqrt_inv, sqrt_inv_eq hn]
  have hz := norm_nonneg z
  have hsn := Real.sqrt_nonneg nR
  calc Real.sqrt 2 * (F.h₁ * (Real.sqrt nR / nR) + F.h₂ * nR⁻¹ * ‖z‖) =
        (Real.sqrt 2 * F.h₁ * Real.sqrt nR + Real.sqrt 2 * F.h₂ * ‖z‖) / nR := by
        field_simp
    _ ≤ (Q.φ₁ * Real.sqrt nR + Q.φ₁ * ‖z‖) / nR := by gcongr
    _ = _ := by ring

/-- The row average over the `R`-rows satisfies the observable hypotheses. -/
lemma ohyps_R (Q : Consts ι κ) (F : RowFn K) (hF1 : Real.sqrt 2 * Real.sqrt Q.α * F.h₁ ≤ Q.φ₁)
    (hF2 : Real.sqrt 2 * Q.α * F.h₂ ≤ Q.φ₁) (hF3 : Q.α * F.h₂ ≤ Q.φ₂) :
    OHyps Q (rowObs F (wR (ι := ι) (κ := κ))) := by
  have hn := nR_pos Q
  have hp := pR_pos Q
  have hα := Q.hα
  have hw : ∀ r, 0 ≤ wR (ι := ι) (κ := κ) r := fun r => by
    rcases r with i | j <;> simp [wR] <;> positivity
  have hwm : ∀ r, wR (ι := ι) (κ := κ) r ≤ pR⁻¹ := fun r => by
    rcases r with i | j <;> simp [wR] <;> positivity
  have hS : ∑ r, wR (ι := ι) (κ := κ) r ^ 2 = pR⁻¹ := by
    simp [wR, Fintype.sum_sum_type]; field_simp
  have hpi : pR⁻¹ = Q.α / nR := pinv_eq Q
  have hsp : Real.sqrt pR⁻¹ = Real.sqrt Q.α * Real.sqrt nR / nR := by
    rw [hpi, Real.sqrt_div hα.le, div_eq_mul_inv, ← Real.sqrt_inv, Real.sqrt_inv, sqrt_inv_eq hn]
    ring
  refine ⟨fun z => ?_, fun z => opLe_mat ((rowObs_hM hw (by positivity) hwm z).trans (by
      rw [hpi, div_mul_eq_mul_div, mul_comm]
      exact div_le_div_of_nonneg_right (by linarith) hn.le))⟩
  rw [vn_ofLp, vn_ofLp]
  refine (rowObs_hg hw (by positivity) hwm z).trans ?_
  rw [hS, hsp, hpi]
  have hz := norm_nonneg z
  have hsn := Real.sqrt_nonneg nR
  calc Real.sqrt 2 * (F.h₁ * (Real.sqrt Q.α * Real.sqrt nR / nR) + F.h₂ * (Q.α / nR) * ‖z‖) =
        (Real.sqrt 2 * Real.sqrt Q.α * F.h₁ * Real.sqrt nR + Real.sqrt 2 * Q.α * F.h₂ * ‖z‖) / nR := by
        field_simp
    _ ≤ (Q.φ₁ * Real.sqrt nR + Q.φ₁ * ‖z‖) / nR := by gcongr
    _ = _ := by ring

end FrozenCGMT.Mask
