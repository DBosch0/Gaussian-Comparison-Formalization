/-
**`thm:obs-w2`(iii), the `O(n^{-1/4})` case, for globally Lipschitz row functions** (quenched rows).

* `obs_transferE2`: the transfer bound with the observable's constants `φ₁, φ₂` taken from a second record
  `Q' = Q.wObs a b`, while the response/Gram deviations (`Cvar`) keep the model's record `Q`. The resulting
  constant `KOE2` is linear in `(a, b)` (`KOE2_scale`), and `K_Φ` is quadratic in `a` (`KΦ_scale`).
* `rate_lip_L`, `rate_lip_R`: for `|φ(a) − φ(a')| ≤ L|a − a'|` and `0 < δ ≤ 1`, smoothing (`mollify`) gives
  `E|n⁻¹Σ_i φ(ℓ_i(x₁)) − E n⁻¹Σ_i φ(ℓ_i(x₀))| ≤ 2Lδ + E_L/(δ√n)`; with `δ = n^{-1/4}` (`rate_lip_L'`)
  this is `(2L + E_L) n^{-1/4}`.
-/
import FrozenCGMT.Frozen.IncrS
import FrozenCGMT.W2.RatesRow
import FrozenCGMT.W2.Mollify

open Matrix Finset FrozenCGMT.Gauss MeasureTheory WithLp

set_option linter.unusedSectionVars false

namespace FrozenCGMT.Bridge

open FrozenCGMT.Est (vn OpLe Consts)

variable {ι κ K : Type*} [Fintype ι] [Fintype κ] [Fintype K]
  [DecidableEq ι] [DecidableEq κ] [DecidableEq K]

local notation "Sp" => EuclideanSpace ℝ ((ι ⊕ κ) × K)
local notation "nR" => (Fintype.card ι : ℝ)
local notation "pR" => (Fintype.card κ : ℝ)

variable {N : ℕ} {Λ : Type*} [Fintype Λ]

local notation "γ" => gaussPi (N + 1)
local notation "θs" => Frozen.Core.thS

/-- The record `Q` with the observable constants replaced by `(a, b)`. -/
def wObs (Q : Consts ι κ) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : Consts ι κ :=
  { Q with φ₁ := a, φ₂ := b, hφ₁ := ha, hφ₂ := hb }

/-- The transfer constant with observable record `Q'` and model record `Q`. -/
noncomputable def KOE2 {m : Frozen.Model Sp N} (C : Coords m Λ) (Q Q' : Consts ι κ) (K : Type*) [Fintype K]
    [DecidableEq K] (c₀ Eb : ℝ) : ℝ :=
  Est.Frozen.A1 (K := K) (Q := Q') * M4c C c₀ + Real.sqrt (M4c C c₀) *
    (Est.Frozen.B1 (Q := Q') + Est.Frozen.C1' (K := K) (Q := Q')) * Cvar Q K (Vc C Q c₀) * Eb

/-- **Observable transfer, two records**: `|EΦ(x₁) − EΦ(x₀)| ≤ K_O'/√n`. -/
theorem obs_transferE2_s {s₁ : ℝ} (hs₁ : s₁ ∈ Set.Icc (0:ℝ) 1) [Nonempty K] {m : Frozen.Model Sp N} {C : Coords m Λ} {Q : Consts ι κ}
    (H : MHyps C Q) {c₀ : ℝ} (hc₀ : 0 ≤ c₀) (hf0 : ‖m.gf 0‖ ≤ c₀ * Real.sqrt nR) {Eb : ℝ}
    (hB : ∀ s ∈ Set.Icc (0:ℝ) 1, ‖βv C s‖ + Q.s⁻¹ ≤ Eb * Q.s⁻¹)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    {o : Frozen.Obs Sp} (hg : ∀ z, vn (ofLp (o.gΦ z)) ≤ a * (Real.sqrt nR + vn (ofLp z)) / nR)
    (hM : ∀ z, Est.MBound (wObs Q a b ha hb) (mat (fderiv ℝ o.gΦ z)) (ofLp z)) :
    |∫ g, o.Φ (m.X (θs s₁ g)) ∂γ - ∫ g, o.Φ (m.X (θs 0 g)) ∂γ| ≤
      KOE2 C Q (wObs Q a b ha hb) K c₀ Eb / Q.s := by
  set Q' := wObs Q a b ha hb
  have hn := nR_pos Q
  have Ho : Hyps C Q' 0 o := ⟨H.hμ, H.hT, H.hF, by simp, zero_hP (div_nonneg Q.hπ₀ hn.le), hg, hM⟩
  obtain ⟨a1, b1, c1, -, -, -⟩ := Est.Frozen.consts_nonneg (K := K) (Q := Q')
  have hM0 := M4c_nonneg C hc₀
  have hCv : 0 ≤ Cvar Q K (Vc C Q c₀) := by unfold Cvar; have := Vc_nonneg C Q hc₀; positivity
  refine m.O1_increment_s hs₁ o fun s hs => ?_
  have hs' := Set.Ioo_subset_Icc_self hs
  have hT : Tv m.nv ≤ (trace C.QR + trace C.QL) * nR := by rw [Tv_eq C (Q := Q), mul_comm]
  have h3 : ∫ g, (rec Ho (θs s g)).Z ^ 3 ∂γ ≤ M4c C c₀ := by
    simp only [rec_Z]; exact m.apriori3 hn hc₀ hf0 hT hs'
  have h4 : ∫ g, (rec Ho (θs s g)).Z ^ 4 ∂γ ≤ M4c C c₀ := by
    simp only [rec_Z]; exact m.apriori4 hn hc₀ hf0 hT hs'
  have e1 := bound_O1 Ho s h3 h4
  obtain ⟨hX, hY⟩ := dev_leE H hc₀ hf0 hB hs'
  have hX' : Real.sqrt (∫ g, (rec Ho (θs s g)).δχ ^ 2 ∂γ) ≤
      Cvar Q K (Vc C Q c₀) * (Eb * Q.s⁻¹) := hX
  have hY' : Real.sqrt (∫ g, (rec Ho (θs s g)).δΔ ^ 2 ∂γ) ≤
      Cvar Q K (Vc C Q c₀) * (Eb * Q.s⁻¹) := hY
  refine e1.trans ?_
  have s4 := Real.sqrt_nonneg (M4c C c₀)
  have q1 := mul_le_mul_of_nonneg_left hX' (mul_nonneg s4 b1)
  have q2 := mul_le_mul_of_nonneg_left hY' (mul_nonneg s4 c1)
  have es : Q'.s = Q.s := rfl
  unfold KOE2
  rw [es, div_eq_mul_inv, div_eq_mul_inv]
  nlinarith

/-- `obs_transferE2_s` at `s = 1`. -/
theorem obs_transferE2 [Nonempty K] {m : Frozen.Model Sp N} {C : Coords m Λ} {Q : Consts ι κ}
    (H : MHyps C Q) {c₀ : ℝ} (hc₀ : 0 ≤ c₀) (hf0 : ‖m.gf 0‖ ≤ c₀ * Real.sqrt nR) {Eb : ℝ}
    (hB : ∀ s ∈ Set.Icc (0:ℝ) 1, ‖βv C s‖ + Q.s⁻¹ ≤ Eb * Q.s⁻¹)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    {o : Frozen.Obs Sp} (hg : ∀ z, vn (ofLp (o.gΦ z)) ≤ a * (Real.sqrt nR + vn (ofLp z)) / nR)
    (hM : ∀ z, Est.MBound (wObs Q a b ha hb) (mat (fderiv ℝ o.gΦ z)) (ofLp z)) :
    |∫ g, o.Φ (m.X (θs 1 g)) ∂γ - ∫ g, o.Φ (m.X (θs 0 g)) ∂γ| ≤
      KOE2 C Q (wObs Q a b ha hb) K c₀ Eb / Q.s :=
  obs_transferE2_s ⟨zero_le_one, le_rfl⟩ H hc₀ hf0 hB ha hb hg hM

/-! ### Scaling of the constants -/

lemma KOE2_scale {m : Frozen.Model Sp N} (C : Coords m Λ) (Q : Consts ι κ) (c₀ Eb : ℝ)
    {a b l : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hl : 0 ≤ l) :
    KOE2 C Q (wObs Q (l * a) (l * b) (mul_nonneg hl ha) (mul_nonneg hl hb)) K c₀ Eb =
      l * KOE2 C Q (wObs Q a b ha hb) K c₀ Eb := by
  simp only [KOE2, Est.Frozen.A1, Est.Frozen.B1, Est.Frozen.C1', Est.Frozen.K1, Est.Frozen.K2,
    Est.Frozen.K3, Est.Frozen.K11, Est.Frozen.K12, Est.Frozen.K13, wObs, Est.Consts.β]
  ring

lemma KΦ_scale {m : Frozen.Model Sp N} (C : Coords m Λ) (Q : Consts ι κ)
    {a b l a' b' : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hl : 0 ≤ l) (ha' : 0 ≤ a') (hb' : 0 ≤ b')
    (e : a' = l * a) :
    KΦ C (wObs Q a' b' ha' hb') = l ^ 2 * KΦ C (wObs Q a b ha hb) := by
  subst e
  simp only [KΦ, wObs]
  ring


/-! ### Mean error with two records -/

/-- `E|Φ(x₁) − EΦ(x₀)| ≤ (K_O'⁺ + 2√(K_Φ' M₄))/√n`, with `K_Φ'` from the observable record. -/
theorem obs_mean2_s {s₁ : ℝ} (hs₁ : s₁ ∈ Set.Icc (0:ℝ) 1) [Nonempty K] {m : Frozen.Model Sp N} {C : Coords m Λ} {Q : Consts ι κ}
    (H : MHyps C Q) {c₀ : ℝ} (hc₀ : 0 ≤ c₀) (hf0 : ‖m.gf 0‖ ≤ c₀ * Real.sqrt nR) {Eb : ℝ}
    (hB : ∀ s ∈ Set.Icc (0:ℝ) 1, ‖βv C s‖ + Q.s⁻¹ ≤ Eb * Q.s⁻¹)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (H' : MHyps C (wObs Q a b ha hb))
    {o : Frozen.Obs Sp} (hg : ∀ z, vn (ofLp (o.gΦ z)) ≤ a * (Real.sqrt nR + vn (ofLp z)) / nR)
    (hM : ∀ z, Est.MBound (wObs Q a b ha hb) (mat (fderiv ℝ o.gΦ z)) (ofLp z)) :
    ∫ g, |o.Φ (m.X (θs s₁ g)) - ∫ g, o.Φ (m.X (θs 0 g)) ∂γ| ∂γ ≤
      (max (KOE2 C Q (wObs Q a b ha hb) K c₀ Eb) 0 +
        2 * Real.sqrt (KΦ C (wObs Q a b ha hb) * M4c C c₀)) / Q.s := by
  have hs1 := hs₁
  have hc1 : Continuous fun g => o.Φ (m.X (θs s₁ g)) := (m.contDiff_FΦ o _ _).continuous
  refine mean_of_tail' (hc1.sub continuous_const).measurable.aemeasurable Q.s_pos
    (mul_nonneg (KΦ_nonneg C _) (M4c_nonneg C hc₀)) fun t ht => ?_
  refine cheb_step (memLp_of_pg (m.contDiff_FΦ o _ _).continuous (m.pg_FΦ o _ _)) Q.s_pos ht
    (obs_transferE2_s hs₁ H hc₀ hf0 hB ha hb hg hM) ?_
  rw [Q.s_sq]
  exact obs_var H' hc₀ hf0 hg hM hs1

/-- `obs_mean2_s` at `s = 1`. -/
theorem obs_mean2 [Nonempty K] {m : Frozen.Model Sp N} {C : Coords m Λ} {Q : Consts ι κ}
    (H : MHyps C Q) {c₀ : ℝ} (hc₀ : 0 ≤ c₀) (hf0 : ‖m.gf 0‖ ≤ c₀ * Real.sqrt nR) {Eb : ℝ}
    (hB : ∀ s ∈ Set.Icc (0:ℝ) 1, ‖βv C s‖ + Q.s⁻¹ ≤ Eb * Q.s⁻¹)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (H' : MHyps C (wObs Q a b ha hb))
    {o : Frozen.Obs Sp} (hg : ∀ z, vn (ofLp (o.gΦ z)) ≤ a * (Real.sqrt nR + vn (ofLp z)) / nR)
    (hM : ∀ z, Est.MBound (wObs Q a b ha hb) (mat (fderiv ℝ o.gΦ z)) (ofLp z)) :
    ∫ g, |o.Φ (m.X (θs 1 g)) - ∫ g, o.Φ (m.X (θs 0 g)) ∂γ| ∂γ ≤
      (max (KOE2 C Q (wObs Q a b ha hb) K c₀ Eb) 0 +
        2 * Real.sqrt (KΦ C (wObs Q a b ha hb) * M4c C c₀)) / Q.s :=
  obs_mean2_s ⟨zero_le_one, le_rfl⟩ H hc₀ hf0 hB ha hb H' hg hM

/-- The row hypotheses for `n⁻¹Σ_i φ(ℓ_i)` with constants `(a, b)`. -/
lemma rowL_hyps (Q : Consts ι κ) (F : RowFn K) {a b : ℝ} (hF1 : Real.sqrt 2 * F.h₁ ≤ a)
    (hF2 : Real.sqrt 2 * F.h₂ ≤ a) (hF3 : F.h₂ ≤ b) :
    (∀ z, vn (ofLp ((rowObs F (wL (ι := ι) (κ := κ))).gΦ z)) ≤ a * (Real.sqrt nR + vn (ofLp z)) / nR) ∧
    (∀ z, OpLe (mat (fderiv ℝ (rowObs F (wL (ι := ι) (κ := κ))).gΦ z)) (b / nR)) := by
  have hn := nR_pos Q
  have hw : ∀ r, 0 ≤ wL (ι := ι) (κ := κ) r := fun r => by
    rcases r with i | j <;> simp [wL] <;> positivity
  have hwm : ∀ r, wL (ι := ι) (κ := κ) r ≤ nR⁻¹ := fun r => by
    rcases r with i | j <;> simp [wL] <;> positivity
  have hS : ∑ r, wL (ι := ι) (κ := κ) r ^ 2 = nR⁻¹ := by
    simp [wL, Fintype.sum_sum_type]; field_simp
  have h1 := F.h₁_nonneg; have h2 := F.h₂_nonneg
  refine ⟨fun z => ?_, fun z => ?_⟩
  · rw [vn_ofLp, vn_ofLp]
    refine (rowObs_hg hw (by positivity) hwm z).trans ?_
    rw [hS, Real.sqrt_inv, sqrt_inv_eq hn]
    have hz := norm_nonneg z
    have hsn := Real.sqrt_nonneg nR
    calc Real.sqrt 2 * (F.h₁ * (Real.sqrt nR / nR) + F.h₂ * nR⁻¹ * ‖z‖) =
          (Real.sqrt 2 * F.h₁ * Real.sqrt nR + Real.sqrt 2 * F.h₂ * ‖z‖) / nR := by
          field_simp
      _ ≤ (a * Real.sqrt nR + a * ‖z‖) / nR := by gcongr
      _ = _ := by ring
  · exact opLe_mat ((rowObs_hM hw (by positivity) hwm z).trans (by
      rw [div_eq_inv_mul]; exact mul_le_mul_of_nonneg_left hF3 (by positivity)))

/-- The row hypotheses for `p⁻¹Σ_j φ(ρ_j)` with constants `(a, b)`. -/
lemma rowR_hyps (Q : Consts ι κ) (F : RowFn K) {a b : ℝ}
    (hF1 : Real.sqrt 2 * Real.sqrt Q.α * F.h₁ ≤ a) (hF2 : Real.sqrt 2 * Q.α * F.h₂ ≤ a)
    (hF3 : Q.α * F.h₂ ≤ b) :
    (∀ z, vn (ofLp ((rowObs F (wR (ι := ι) (κ := κ))).gΦ z)) ≤ a * (Real.sqrt nR + vn (ofLp z)) / nR) ∧
    (∀ z, OpLe (mat (fderiv ℝ (rowObs F (wR (ι := ι) (κ := κ))).gΦ z)) (b / nR)) := by
  have hn := nR_pos Q
  have hp := pR_pos Q
  have hα := Q.hα
  have hw : ∀ r, 0 ≤ wR (ι := ι) (κ := κ) r := fun r => by
    rcases r with i | j <;> simp [wR] <;> positivity
  have hwm : ∀ r, wR (ι := ι) (κ := κ) r ≤ pR⁻¹ := fun r => by
    rcases r with i | j <;> simp [wR] <;> positivity
  have hS : ∑ r, wR (ι := ι) (κ := κ) r ^ 2 = pR⁻¹ := by
    simp [wR, Fintype.sum_sum_type]; field_simp
  have h1 := F.h₁_nonneg; have h2 := F.h₂_nonneg
  have hpi : pR⁻¹ = Q.α / nR := pinv_eq Q
  have hsp : Real.sqrt pR⁻¹ = Real.sqrt Q.α * Real.sqrt nR / nR := by
    rw [hpi, Real.sqrt_div hα.le, div_eq_mul_inv, ← Real.sqrt_inv, Real.sqrt_inv, sqrt_inv_eq hn]
    ring
  refine ⟨fun z => ?_, fun z => ?_⟩
  · rw [vn_ofLp, vn_ofLp]
    refine (rowObs_hg hw (by positivity) hwm z).trans ?_
    rw [hS, hsp, hpi]
    have hz := norm_nonneg z
    have hsn := Real.sqrt_nonneg nR
    calc Real.sqrt 2 * (F.h₁ * (Real.sqrt Q.α * Real.sqrt nR / nR) + F.h₂ * (Q.α / nR) * ‖z‖) =
          (Real.sqrt 2 * Real.sqrt Q.α * F.h₁ * Real.sqrt nR + Real.sqrt 2 * Q.α * F.h₂ * ‖z‖) / nR := by
          field_simp
      _ ≤ (a * Real.sqrt nR + a * ‖z‖) / nR := by gcongr
      _ = _ := by ring
  · exact opLe_mat ((rowObs_hM hw (by positivity) hwm z).trans (by
      rw [hpi, div_mul_eq_mul_div, mul_comm]
      exact div_le_div_of_nonneg_right (by linarith) hn.le))


/-! ### Smoothing step -/

local notation "EK" => EuclideanSpace ℝ K

/-- Averages of `φ` and `φ_δ` over any rows differ by at most `Lδ`. -/
lemma avg_mol_le {α : Type*} [Fintype α] {c : ℝ} (hc0 : 0 ≤ c) (hc : c * Fintype.card α ≤ 1)
    {φ : EK → ℝ} {L δ : ℝ} (hδ : 0 < δ) (hL0 : 0 ≤ L) (hL : IsLip φ L) (y : α → EK) :
    |c * ∑ i, φ (y i) - c * ∑ i, molF φ δ (y i)| ≤ L * δ := by
  rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_nonneg hc0]
  have h : |∑ i, (φ (y i) - molF φ δ (y i))| ≤ Fintype.card α * (L * δ) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have := Finset.sum_le_sum (s := Finset.univ) fun i _ => (show |φ (y i) - molF φ δ (y i)| ≤ L * δ by
      rw [abs_sub_comm]; exact molF_approx hδ hL0 hL (y i))
    simpa using this
  have hLd : 0 ≤ L * δ := by positivity
  calc c * |∑ i, (φ (y i) - molF φ δ (y i))| ≤ c * (Fintype.card α * (L * δ)) :=
        mul_le_mul_of_nonneg_left h hc0
    _ = (c * Fintype.card α) * (L * δ) := by ring
    _ ≤ 1 * (L * δ) := mul_le_mul_of_nonneg_right hc hLd
    _ = L * δ := one_mul _

/-- The smoothing comparison: `E|ζ₁ − Eζ₀| ≤ E|ζ₁^δ − Eζ₀^δ| + 2Lδ` for averages `ζ` of `φ` and `ζ^δ` of `φ_δ`. -/
lemma smooth_cmp {Y Yd Z Zd : (Fin (N + 1) → ℝ) → ℝ} {e : ℝ} (he : 0 ≤ e)
    (hYd : Integrable Yd γ) (hZd : Integrable Zd γ) (hZm : AEStronglyMeasurable Z γ)
    (hY : ∀ g, |Y g - Yd g| ≤ e) (hZ : ∀ g, |Z g - Zd g| ≤ e) :
    ∫ g, |Y g - ∫ g, Z g ∂γ| ∂γ ≤ ∫ g, |Yd g - ∫ g, Zd g ∂γ| ∂γ + 2 * e := by
  have hD : Integrable (fun g => Z g - Zd g) γ :=
    Integrable.of_bound (hZm.sub hZd.aestronglyMeasurable) e
      (Filter.Eventually.of_forall fun g => by rw [Real.norm_eq_abs]; exact hZ g)
  have hZi : Integrable Z γ := (hD.add hZd).congr (Filter.Eventually.of_forall fun g => by simp)
  have hint : |∫ g, Z g ∂γ - ∫ g, Zd g ∂γ| ≤ e := by
    rw [← integral_sub hZi hZd]
    refine (abs_integral_le_integral_abs).trans ?_
    have := integral_mono_of_nonneg (Filter.Eventually.of_forall fun g => abs_nonneg (Z g - Zd g))
      (integrable_const (μ := γ) e) (Filter.Eventually.of_forall hZ)
    simpa using this
  have hR : Integrable (fun g => |Yd g - ∫ g, Zd g ∂γ| + 2 * e) γ :=
    ((hYd.sub (integrable_const _)).abs).add (integrable_const _)
  refine (integral_mono_of_nonneg (Filter.Eventually.of_forall fun g => abs_nonneg _) hR
    (Filter.Eventually.of_forall fun g => ?_)).trans (le_of_eq ?_)
  · have := hY g
    calc |Y g - ∫ g, Z g ∂γ| ≤ |Yd g - ∫ g, Zd g ∂γ| + |Y g - Yd g| +
          |∫ g, Z g ∂γ - ∫ g, Zd g ∂γ| := by
          have := abs_add_three (Yd g - ∫ g, Zd g ∂γ) (Y g - Yd g) (-(∫ g, Z g ∂γ - ∫ g, Zd g ∂γ))
          rw [abs_neg] at this
          refine le_trans (le_of_eq ?_) this; ring_nf
      _ ≤ _ := by linarith
  · have h1 : Integrable (fun g => |Yd g - ∫ g, Zd g ∂γ|) γ := (hYd.sub (integrable_const _)).abs
    rw [integral_add h1 (integrable_const _)]
    simp


/-! ### The rate for Lipschitz row functions -/

/-- `a_L = φ₁ + √2 L (1 + c_k)`. -/
noncomputable def aL (Q : Consts ι κ) (L : ℝ) : ℝ := Q.φ₁ + Real.sqrt 2 * L * (1 + cK K)
/-- `b_L = φ₂ + c_k L`. -/
noncomputable def bL (Q : Consts ι κ) (L : ℝ) : ℝ := Q.φ₂ + cK K * L

lemma aL_nonneg (Q : Consts ι κ) {L : ℝ} (hL0 : 0 ≤ L) : 0 ≤ aL (K := K) Q L := by
  unfold aL; have := Q.hφ₁; have := cK_nonneg (K := K); positivity
lemma bL_nonneg (Q : Consts ι κ) {L : ℝ} (hL0 : 0 ≤ L) : 0 ≤ bL (K := K) Q L := by
  unfold bL; have := Q.hφ₂; have := cK_nonneg (K := K); positivity

/-- The constant `E_L` of the Lipschitz rate. -/
noncomputable def ELip {m : Frozen.Model Sp N} (C : Coords m Λ) (Q : Consts ι κ) (K : Type*) [Fintype K]
    [DecidableEq K] (c₀ Eb : ℝ) {L : ℝ} (hL0 : 0 ≤ L) : ℝ :=
  max (KOE2 C Q (wObs Q (aL (K := K) Q L) (bL (K := K) Q L) (aL_nonneg Q hL0) (bL_nonneg Q hL0)) K c₀ Eb) 0 +
    2 * Real.sqrt (KΦ C (wObs Q (aL (K := K) Q L) (bL (K := K) Q L) (aL_nonneg Q hL0) (bL_nonneg Q hL0)) *
      M4c C c₀)

lemma scale_bound {m : Frozen.Model Sp N} (C : Coords m Λ) (Q : Consts ι κ) (c₀ Eb : ℝ)
    {a b l : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hl : 0 ≤ l) (hc₀ : 0 ≤ c₀) :
    max (KOE2 C Q (wObs Q (l * a) (l * b) (mul_nonneg hl ha) (mul_nonneg hl hb)) K c₀ Eb) 0 +
      2 * Real.sqrt (KΦ C (wObs Q (l * a) (l * b) (mul_nonneg hl ha) (mul_nonneg hl hb)) * M4c C c₀) =
    l * (max (KOE2 C Q (wObs Q a b ha hb) K c₀ Eb) 0 +
      2 * Real.sqrt (KΦ C (wObs Q a b ha hb) * M4c C c₀)) := by
  rw [KOE2_scale C Q c₀ Eb ha hb hl, KΦ_scale C Q ha hb hl _ _ rfl (b' := l * b)]
  rw [mul_assoc, Real.sqrt_mul (sq_nonneg l), Real.sqrt_sq hl]
  have : max (l * KOE2 C Q (wObs Q a b ha hb) K c₀ Eb) 0 =
      l * max (KOE2 C Q (wObs Q a b ha hb) K c₀ Eb) 0 := by
    rw [mul_max_of_nonneg _ _ hl, mul_zero]
  rw [this]; ring

lemma intg_rowFn {m : Frozen.Model Sp N} (F : RowFn K) (s : ℝ) :
    Integrable (fun g => nR⁻¹ * ∑ i, F.φ (rowL (Sum.inl i) (m.X (θs s g)))) γ := by
  have := (memLp_of_pg (m.contDiff_FΦ (rowObs F (wL (ι := ι) (κ := κ))) (Real.sqrt s)
    (Real.sqrt (1 - s))).continuous (m.pg_FΦ _ _ _)).integrable one_le_two
  refine this.congr (Filter.Eventually.of_forall fun g => ?_)
  simp only [Frozen.Core.FΦ, rowObs, rΦ_wL]; rfl

lemma intg_rowFnR {m : Frozen.Model Sp N} (F : RowFn K) (s : ℝ) :
    Integrable (fun g => pR⁻¹ * ∑ j, F.φ (rowL (Sum.inr j) (m.X (θs s g)))) γ := by
  have := (memLp_of_pg (m.contDiff_FΦ (rowObs F (wR (ι := ι) (κ := κ))) (Real.sqrt s)
    (Real.sqrt (1 - s))).continuous (m.pg_FΦ _ _ _)).integrable one_le_two
  refine this.congr (Filter.Eventually.of_forall fun g => ?_)
  simp only [Frozen.Core.FΦ, rowObs, rΦ_wR]; rfl

/-- **Mean error for a Lipschitz row function, `L`-rows** (quenched): for `0 < δ ≤ 1`,
`E|n⁻¹Σ_i φ(ℓ_i(x₁)) − E n⁻¹Σ_i φ(ℓ_i(x₀))| ≤ 2Lδ + E_L/(δ√n)`. -/
theorem rate_lip_L [Nonempty K] {m : Frozen.Model Sp N} {C : Coords m Λ} {Q : Consts ι κ}
    (H : MHyps C Q) {c₀ : ℝ} (hc₀ : 0 ≤ c₀) (hf0 : ‖m.gf 0‖ ≤ c₀ * Real.sqrt nR) {Eb : ℝ}
    (hB : ∀ s ∈ Set.Icc (0:ℝ) 1, ‖βv C s‖ + Q.s⁻¹ ≤ Eb * Q.s⁻¹)
    {φ : EK → ℝ} {L : ℝ} (hL0 : 0 ≤ L) (hL : IsLip φ L) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∫ g, |nR⁻¹ * ∑ i, φ (rowL (Sum.inl i) (m.X (θs 1 g))) -
        ∫ g, nR⁻¹ * ∑ i, φ (rowL (Sum.inl i) (m.X (θs 0 g))) ∂γ| ∂γ ≤
      2 * (L * δ) + ELip C Q K c₀ Eb hL0 / (δ * Q.s) := by
  set F := mollify φ hδ hL0 hL
  have hn := nR_pos Q
  set l := δ⁻¹ with hl_def
  have hl0 : 0 ≤ l := inv_nonneg.2 hδ.le
  have hl1 : 1 ≤ l := one_le_inv₀ hδ |>.2 hδ1
  have ha0 := aL_nonneg (K := K) Q hL0
  have hb0 := bL_nonneg (K := K) Q hL0
  have hcK := cK_nonneg (K := K)
  have hs2 := Real.sqrt_nonneg 2
  have hφ1 := Q.hφ₁; have hφ2 := Q.hφ₂
  have hA : aL (K := K) Q L ≤ l * aL (K := K) Q L := le_mul_of_one_le_left ha0 hl1
  have hBb : bL (K := K) Q L ≤ l * bL (K := K) Q L := le_mul_of_one_le_left hb0 hl1
  have H' : MHyps C (wObs Q (l * aL (K := K) Q L) (l * bL (K := K) Q L) (mul_nonneg hl0 ha0)
      (mul_nonneg hl0 hb0)) := by
    have e1 : Q.φ₁ ≤ aL (K := K) Q L := by
      unfold aL; have : 0 ≤ Real.sqrt 2 * L * (1 + cK K) := by positivity
      linarith
    have e2 : Q.φ₂ ≤ bL (K := K) Q L := by
      unfold bL; have : 0 ≤ cK K * L := by positivity
      linarith
    exact ⟨H.hμ, H.hT, H.hF, ⟨by have := H.hφ₁.1; show 2 ≤ l * aL Q L; linarith,
      by have := H.hφ₁.2; show 2 * Q.α ≤ l * aL Q L; linarith⟩,
      ⟨by have := H.hφ₂.1; show 2 ≤ l * bL Q L; linarith,
      by have := H.hφ₂.2; show 2 * Q.α ≤ l * bL Q L; linarith⟩, H.hπ₀⟩
  have hF1 : Real.sqrt 2 * F.h₁ ≤ l * aL (K := K) Q L := by
    show Real.sqrt 2 * L ≤ _
    have : Real.sqrt 2 * L ≤ aL (K := K) Q L := by
      unfold aL; have : 0 ≤ Real.sqrt 2 * L * cK K := by positivity
      nlinarith
    linarith
  have hF2 : Real.sqrt 2 * F.h₂ ≤ l * aL (K := K) Q L := by
    show Real.sqrt 2 * (cK K * L / δ) ≤ _
    have : Real.sqrt 2 * (cK K * L / δ) = l * (Real.sqrt 2 * cK K * L) := by
      rw [hl_def]; field_simp
    rw [this]
    refine mul_le_mul_of_nonneg_left ?_ hl0
    unfold aL; have : 0 ≤ Real.sqrt 2 * L := by positivity
    nlinarith
  have hF3 : F.h₂ ≤ l * bL (K := K) Q L := by
    show cK K * L / δ ≤ _
    have : cK K * L / δ = l * (cK K * L) := by rw [hl_def]; field_simp
    rw [this]
    exact mul_le_mul_of_nonneg_left (by unfold bL; linarith) hl0
  obtain ⟨hg, hM⟩ := rowL_hyps Q F hF1 hF2 hF3
  have main := obs_mean2 H hc₀ hf0 hB _ _ H' hg (fun z => Est.MBound.of_opLe (hM z))
  rw [scale_bound C Q c₀ Eb ha0 hb0 hl0 hc₀] at main
  simp only [rowObs, rΦ_wL] at main
  have hc : Continuous fun g => nR⁻¹ * ∑ i, φ (rowL (Sum.inl i) (m.X (θs 0 g))) :=
    continuous_const.mul (continuous_finsetSum _ fun i _ => (hL.cont hL0).comp
      ((rowL _).continuous.comp (continuous_X_s 0)))
  have hnc : nR⁻¹ * (Fintype.card ι : ℝ) ≤ 1 := by rw [inv_mul_cancel₀ hn.ne']
  refine (smooth_cmp (by positivity) (intg_rowFn F 1) (intg_rowFn F 0) hc.aestronglyMeasurable
    (fun g => avg_mol_le (inv_nonneg.2 hn.le) hnc hδ hL0 hL _)
    (fun g => avg_mol_le (inv_nonneg.2 hn.le) hnc hδ hL0 hL _)).trans ?_
  have e : l * ELip C Q K c₀ Eb hL0 / Q.s = ELip C Q K c₀ Eb hL0 / (δ * Q.s) := by
    rw [hl_def]; field_simp
  have : ∫ g, |nR⁻¹ * ∑ i, F.φ (rowL (Sum.inl i) (m.X (θs 1 g))) -
      ∫ g, nR⁻¹ * ∑ i, F.φ (rowL (Sum.inl i) (m.X (θs 0 g))) ∂γ| ∂γ ≤
      l * ELip C Q K c₀ Eb hL0 / Q.s := main
  rw [e] at this
  show _ ≤ _
  linarith

/-- **`O(n^{-1/4})` for Lipschitz row functions, `L`-rows**: with `δ = n^{-1/4}`,
`E|n⁻¹Σ_i φ(ℓ_i(x₁)) − E n⁻¹Σ_i φ(ℓ_i(x₀))| ≤ (2L + E_L)/n^{1/4}` (`√(√n) = n^{1/4}`). -/
theorem rate_lip_L' [Nonempty K] {m : Frozen.Model Sp N} {C : Coords m Λ} {Q : Consts ι κ}
    (H : MHyps C Q) {c₀ : ℝ} (hc₀ : 0 ≤ c₀) (hf0 : ‖m.gf 0‖ ≤ c₀ * Real.sqrt nR) {Eb : ℝ}
    (hB : ∀ s ∈ Set.Icc (0:ℝ) 1, ‖βv C s‖ + Q.s⁻¹ ≤ Eb * Q.s⁻¹)
    {φ : EK → ℝ} {L : ℝ} (hL0 : 0 ≤ L) (hL : IsLip φ L) :
    ∫ g, |nR⁻¹ * ∑ i, φ (rowL (Sum.inl i) (m.X (θs 1 g))) -
        ∫ g, nR⁻¹ * ∑ i, φ (rowL (Sum.inl i) (m.X (θs 0 g))) ∂γ| ∂γ ≤
      (2 * L + ELip C Q K c₀ Eb hL0) / Real.sqrt Q.s := by
  have hs := Q.s_pos
  have hq : 0 < Real.sqrt Q.s := Real.sqrt_pos.2 hs
  have hq1 : 1 ≤ Real.sqrt Q.s := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt Q.s_one
  have hδ : 0 < (Real.sqrt Q.s)⁻¹ := inv_pos.2 hq
  have hδ1 : (Real.sqrt Q.s)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hq1
  refine (rate_lip_L H hc₀ hf0 hB hL0 hL hδ hδ1).trans (le_of_eq ?_)
  have e : (Real.sqrt Q.s)⁻¹ * Q.s = Real.sqrt Q.s := by
    nth_rewrite 2 [← Real.mul_self_sqrt hs.le]; field_simp
  rw [e]; field_simp

/-- `a_R = φ₁ + √2 (√α + α) L (1 + c_k)`. -/
noncomputable def aR (Q : Consts ι κ) (L : ℝ) : ℝ :=
  Q.φ₁ + Real.sqrt 2 * (Real.sqrt Q.α + Q.α) * L * (1 + cK K)
/-- `b_R = φ₂ + α c_k L`. -/
noncomputable def bR (Q : Consts ι κ) (L : ℝ) : ℝ := Q.φ₂ + Q.α * (cK K * L)

lemma aR_nonneg (Q : Consts ι κ) {L : ℝ} (hL0 : 0 ≤ L) : 0 ≤ aR (K := K) Q L := by
  unfold aR; have := Q.hφ₁; have := Q.hα; have := cK_nonneg (K := K); positivity
lemma bR_nonneg (Q : Consts ι κ) {L : ℝ} (hL0 : 0 ≤ L) : 0 ≤ bR (K := K) Q L := by
  unfold bR; have := Q.hφ₂; have := Q.hα; have := cK_nonneg (K := K); positivity

/-- The constant `E_R` of the Lipschitz rate for the `R`-rows. -/
noncomputable def ELipR {m : Frozen.Model Sp N} (C : Coords m Λ) (Q : Consts ι κ) (K : Type*) [Fintype K]
    [DecidableEq K] (c₀ Eb : ℝ) {L : ℝ} (hL0 : 0 ≤ L) : ℝ :=
  max (KOE2 C Q (wObs Q (aR (K := K) Q L) (bR (K := K) Q L) (aR_nonneg Q hL0) (bR_nonneg Q hL0)) K c₀ Eb) 0 +
    2 * Real.sqrt (KΦ C (wObs Q (aR (K := K) Q L) (bR (K := K) Q L) (aR_nonneg Q hL0) (bR_nonneg Q hL0)) *
      M4c C c₀)

/-- **Mean error for a Lipschitz row function, `R`-rows** (quenched): for `0 < δ ≤ 1`,
`E|p⁻¹Σ_j φ(ρ_j(x₁)) − E p⁻¹Σ_j φ(ρ_j(x₀))| ≤ 2Lδ + E_L/(δ√n)`. -/
theorem rate_lip_R [Nonempty K] {m : Frozen.Model Sp N} {C : Coords m Λ} {Q : Consts ι κ}
    (H : MHyps C Q) {c₀ : ℝ} (hc₀ : 0 ≤ c₀) (hf0 : ‖m.gf 0‖ ≤ c₀ * Real.sqrt nR) {Eb : ℝ}
    (hB : ∀ s ∈ Set.Icc (0:ℝ) 1, ‖βv C s‖ + Q.s⁻¹ ≤ Eb * Q.s⁻¹)
    {φ : EK → ℝ} {L : ℝ} (hL0 : 0 ≤ L) (hL : IsLip φ L) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∫ g, |pR⁻¹ * ∑ j, φ (rowL (Sum.inr j) (m.X (θs 1 g))) -
        ∫ g, pR⁻¹ * ∑ j, φ (rowL (Sum.inr j) (m.X (θs 0 g))) ∂γ| ∂γ ≤
      2 * (L * δ) + ELipR C Q K c₀ Eb hL0 / (δ * Q.s) := by
  set F := mollify φ hδ hL0 hL
  have hn := nR_pos Q
  set l := δ⁻¹ with hl_def
  have hl0 : 0 ≤ l := inv_nonneg.2 hδ.le
  have hl1 : 1 ≤ l := one_le_inv₀ hδ |>.2 hδ1
  have ha0 := aR_nonneg (K := K) Q hL0
  have hb0 := bR_nonneg (K := K) Q hL0
  have hcK := cK_nonneg (K := K)
  have hs2 := Real.sqrt_nonneg 2
  have hφ1 := Q.hφ₁; have hφ2 := Q.hφ₂
  have hA : aR (K := K) Q L ≤ l * aR (K := K) Q L := le_mul_of_one_le_left ha0 hl1
  have hBb : bR (K := K) Q L ≤ l * bR (K := K) Q L := le_mul_of_one_le_left hb0 hl1
  have H' : MHyps C (wObs Q (l * aR (K := K) Q L) (l * bR (K := K) Q L) (mul_nonneg hl0 ha0)
      (mul_nonneg hl0 hb0)) := by
    have e1 : Q.φ₁ ≤ aR (K := K) Q L := by
      unfold aR; have := Q.hα
      have : 0 ≤ Real.sqrt 2 * (Real.sqrt Q.α + Q.α) * L * (1 + cK K) := by positivity
      linarith
    have e2 : Q.φ₂ ≤ bR (K := K) Q L := by
      unfold bR; have := Q.hα; have : 0 ≤ Q.α * (cK K * L) := by positivity
      linarith
    exact ⟨H.hμ, H.hT, H.hF, ⟨by have := H.hφ₁.1; show 2 ≤ l * aR Q L; linarith,
      by have := H.hφ₁.2; show 2 * Q.α ≤ l * aR Q L; linarith⟩,
      ⟨by have := H.hφ₂.1; show 2 ≤ l * bR Q L; linarith,
      by have := H.hφ₂.2; show 2 * Q.α ≤ l * bR Q L; linarith⟩, H.hπ₀⟩
  have hα := Q.hα
  have hsa := Real.sqrt_nonneg Q.α
  have hF1 : Real.sqrt 2 * Real.sqrt Q.α * F.h₁ ≤ l * aR (K := K) Q L := by
    show Real.sqrt 2 * Real.sqrt Q.α * L ≤ _
    have : Real.sqrt 2 * Real.sqrt Q.α * L ≤ aR (K := K) Q L := by
      unfold aR
      have h1 : 0 ≤ Real.sqrt 2 * Real.sqrt Q.α * L * cK K := by positivity
      have h2 : 0 ≤ Real.sqrt 2 * Q.α * L * (1 + cK K) := by positivity
      nlinarith
    linarith
  have hF2 : Real.sqrt 2 * Q.α * F.h₂ ≤ l * aR (K := K) Q L := by
    show Real.sqrt 2 * Q.α * (cK K * L / δ) ≤ _
    have : Real.sqrt 2 * Q.α * (cK K * L / δ) = l * (Real.sqrt 2 * Q.α * L * cK K) := by
      rw [hl_def]; field_simp
    rw [this]
    refine mul_le_mul_of_nonneg_left ?_ hl0
    unfold aR
    have h1 : 0 ≤ Real.sqrt 2 * Real.sqrt Q.α * L * (1 + cK K) := by positivity
    have h2 : 0 ≤ Real.sqrt 2 * Q.α * L := by positivity
    nlinarith
  have hF3 : Q.α * F.h₂ ≤ l * bR (K := K) Q L := by
    show Q.α * (cK K * L / δ) ≤ _
    have : Q.α * (cK K * L / δ) = l * (Q.α * (cK K * L)) := by rw [hl_def]; field_simp
    rw [this]
    exact mul_le_mul_of_nonneg_left (by unfold bR; linarith) hl0
  obtain ⟨hg, hM⟩ := rowR_hyps Q F hF1 hF2 hF3
  have main := obs_mean2 H hc₀ hf0 hB _ _ H' hg (fun z => Est.MBound.of_opLe (hM z))
  rw [scale_bound C Q c₀ Eb ha0 hb0 hl0 hc₀] at main
  simp only [rowObs, rΦ_wR] at main
  have hc : Continuous fun g => pR⁻¹ * ∑ j, φ (rowL (Sum.inr j) (m.X (θs 0 g))) :=
    continuous_const.mul (continuous_finsetSum _ fun i _ => (hL.cont hL0).comp
      ((rowL _).continuous.comp (continuous_X_s 0)))
  have hp := pR_pos Q
  have hpc : pR⁻¹ * (Fintype.card κ : ℝ) ≤ 1 := by rw [inv_mul_cancel₀ hp.ne']
  refine (smooth_cmp (by positivity) (intg_rowFnR F 1) (intg_rowFnR F 0) hc.aestronglyMeasurable
    (fun g => avg_mol_le (inv_nonneg.2 hp.le) hpc hδ hL0 hL _)
    (fun g => avg_mol_le (inv_nonneg.2 hp.le) hpc hδ hL0 hL _)).trans ?_
  have e : l * ELipR C Q K c₀ Eb hL0 / Q.s = ELipR C Q K c₀ Eb hL0 / (δ * Q.s) := by
    rw [hl_def]; field_simp
  have : ∫ g, |pR⁻¹ * ∑ j, F.φ (rowL (Sum.inr j) (m.X (θs 1 g))) -
      ∫ g, pR⁻¹ * ∑ j, F.φ (rowL (Sum.inr j) (m.X (θs 0 g))) ∂γ| ∂γ ≤
      l * ELipR C Q K c₀ Eb hL0 / Q.s := main
  rw [e] at this
  show _ ≤ _
  linarith

/-- **`O(n^{-1/4})` for Lipschitz row functions, `R`-rows**: with `δ = n^{-1/4}`,
`E|p⁻¹Σ_j φ(ρ_j(x₁)) − E p⁻¹Σ_j φ(ρ_j(x₀))| ≤ (2L + E_L)/n^{1/4}` (`√(√n) = n^{1/4}`). -/
theorem rate_lip_R' [Nonempty K] {m : Frozen.Model Sp N} {C : Coords m Λ} {Q : Consts ι κ}
    (H : MHyps C Q) {c₀ : ℝ} (hc₀ : 0 ≤ c₀) (hf0 : ‖m.gf 0‖ ≤ c₀ * Real.sqrt nR) {Eb : ℝ}
    (hB : ∀ s ∈ Set.Icc (0:ℝ) 1, ‖βv C s‖ + Q.s⁻¹ ≤ Eb * Q.s⁻¹)
    {φ : EK → ℝ} {L : ℝ} (hL0 : 0 ≤ L) (hL : IsLip φ L) :
    ∫ g, |pR⁻¹ * ∑ j, φ (rowL (Sum.inr j) (m.X (θs 1 g))) -
        ∫ g, pR⁻¹ * ∑ j, φ (rowL (Sum.inr j) (m.X (θs 0 g))) ∂γ| ∂γ ≤
      (2 * L + ELipR C Q K c₀ Eb hL0) / Real.sqrt Q.s := by
  have hs := Q.s_pos
  have hq : 0 < Real.sqrt Q.s := Real.sqrt_pos.2 hs
  have hq1 : 1 ≤ Real.sqrt Q.s := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt Q.s_one
  have hδ : 0 < (Real.sqrt Q.s)⁻¹ := inv_pos.2 hq
  have hδ1 : (Real.sqrt Q.s)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hq1
  refine (rate_lip_R H hc₀ hf0 hB hL0 hL hδ hδ1).trans (le_of_eq ?_)
  have e : (Real.sqrt Q.s)⁻¹ * Q.s = Real.sqrt Q.s := by
    nth_rewrite 2 [← Real.mul_self_sqrt hs.le]; field_simp
  rw [e]; field_simp

end FrozenCGMT.Bridge
