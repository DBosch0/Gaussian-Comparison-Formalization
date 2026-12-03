/-
**`thm:obs-w2`(iii) for per-row test functions** (quenched rows): `n⁻¹Σ_i φ_i(ℓ_i)` with `φ_i = φ(·, ξ_i)`.

* `fam_hyps`: the family observable `Σ_r w_r F_r(z_r)` satisfies the observable hypotheses `hg` and `MBound` of the
  record `wObs Q a b` under averaged conditions on the per-row constants (`MBound.tr` uses the row-block bound
  `rowObsF_tr`, so `max_r k₁,r` only enters through `k₁,r ≤ b√n`).
* `rate_fam_L`: first case with `ξ`-dependence. If `√2 (n⁻¹Σ_i g₁,i²)^{1/2} ≤ A`, `√2 g₂,i ≤ A`, `k₁,i ≤ B√n`,
  `k₂,i ≤ B`, `n⁻¹Σ_i k₁,i ≤ B`, `(n⁻¹Σ_i k₂,i²)^{1/2} ≤ B`, then
  `E|n⁻¹Σ_i φ_i(ℓ_i(x₁)) − E n⁻¹Σ_i φ_i(ℓ_i(x₀))| ≤ E_F(A,B)/√n`.
* `rate_plip_L`, `rate_plip_L'`: the pseudo-Lipschitz case with `ξ`-dependence, `O(n^{-1/4})`.
-/
import FrozenCGMT.W2.MollifyP

open Matrix Finset FrozenCGMT.Gauss MeasureTheory WithLp

set_option linter.unusedSectionVars false

namespace FrozenCGMT.Bridge

open FrozenCGMT.Est (vn OpLe Consts)

variable {ι κ K : Type*} [Fintype ι] [Fintype κ] [Fintype K]
  [DecidableEq ι] [DecidableEq κ] [DecidableEq K]

local notation "Ix" => (ι ⊕ κ) × K
local notation "Sp" => EuclideanSpace ℝ ((ι ⊕ κ) × K)
local notation "EK" => EuclideanSpace ℝ K
local notation "nR" => (Fintype.card ι : ℝ)
local notation "pR" => (Fintype.card κ : ℝ)

variable {N : ℕ} {Λ : Type*} [Fintype Λ]

local notation "γ" => gaussPi (N + 1)
local notation "θs" => Frozen.Core.thS

/-- The zero row function. -/
noncomputable def RowFn2.zero (K : Type*) [Fintype K] : RowFn2 K where
  φ := fun _ => 0
  gφ := fun _ => 0
  hφ y := by simpa using hasFDerivAt_const (0:ℝ) y
  hgφ := contDiff_const
  g₁ := 0
  g₂ := 0
  k₁ := 0
  k₂ := 0
  hg₂ := le_rfl
  hk₂ := le_rfl
  hg y := by simp
  hk y := by simp

/-- **The observable hypotheses for the family observable.** -/
lemma fam_hyps (Q : Consts ι κ) (F : ι ⊕ κ → RowFn2 K) (w : ι ⊕ κ → ℝ) (hw : ∀ r, 0 ≤ w r)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h1 : Real.sqrt 2 * Real.sqrt (∑ r, w r ^ 2 * (F r).g₁ ^ 2) ≤ a / Q.s)
    (h2 : ∀ r, Real.sqrt 2 * (w r * (F r).g₂) ≤ a / nR)
    (h3 : ∀ r, w r * (F r).k₁ ≤ b * Q.s / nR)
    (h4 : ∀ r, w r * (F r).k₂ ≤ b / nR)
    (h5 : ∑ r, w r * (F r).k₁ ≤ b)
    (h6 : Real.sqrt (∑ r, w r ^ 2 * (F r).k₂ ^ 2) ≤ b / Q.s) :
    (∀ z, vn (ofLp ((rowObsF F w).gΦ z)) ≤ a * (Real.sqrt nR + vn (ofLp z)) / nR) ∧
    (∀ z, Est.MBound (wObs Q a b ha hb) (mat (fderiv ℝ (rowObsF F w).gΦ z)) (ofLp z)) := by
  have hn := nR_pos Q
  have hs := Q.s_pos
  have hs2 := Q.s_sq
  have hsq2 : 0 < Real.sqrt 2 := by positivity
  have es : Real.sqrt nR = Q.s := rfl
  refine ⟨fun z => ?_, fun z => ⟨?_, fun A c hc hA => ?_⟩⟩
  · rw [vn_ofLp, vn_ofLp, es]
    have hgm : ∀ r, w r * (F r).g₂ ≤ a / (Real.sqrt 2 * nR) := fun r => by
      rw [le_div_iff₀ (by positivity)]; have := h2 r; rw [le_div_iff₀ hn] at this; linarith
    refine (rowObsF_hg hw (by positivity) hgm z).trans ?_
    have e1 : Real.sqrt 2 * (a / (Real.sqrt 2 * nR) * ‖z‖) = a * ‖z‖ / nR := by field_simp
    have e2 : a / Q.s = a * Q.s / nR := by rw [← hs2]; field_simp
    rw [mul_add, e1]
    rw [e2] at h1
    calc Real.sqrt 2 * Real.sqrt (∑ r, w r ^ 2 * (F r).g₁ ^ 2) + a * ‖z‖ / nR ≤
          a * Q.s / nR + a * ‖z‖ / nR := by linarith
      _ = _ := by ring
  · show OpLe _ (b * (Real.sqrt nR + vn (ofLp z)) / nR)
    rw [vn_ofLp, es]
    refine opLe_mat ((rowObsF_op hw (by positivity) (by positivity) h3 h4 z).trans (le_of_eq ?_))
    ring
  · show |trace (mat (fderiv ℝ (fgΦ F w) z) * A)| ≤
      b * (1 + Q.α⁻¹) * Fintype.card K * (1 + vn (ofLp z) / Real.sqrt nR) * c
    rw [vn_ofLp, es]
    refine (rowObsF_tr hw z hc hA).trans ?_
    have hz := norm_nonneg z
    have hk : (0:ℝ) ≤ Fintype.card K := Nat.cast_nonneg _
    have hα := inv_nonneg.2 Q.hα.le
    have h7 : ∑ r, w r * (F r).k₁ + Real.sqrt (∑ r, w r ^ 2 * (F r).k₂ ^ 2) * ‖z‖ ≤
        b * (1 + ‖z‖ / Q.s) := by
      have := mul_le_mul_of_nonneg_right h6 hz
      have e : b / Q.s * ‖z‖ = b * (‖z‖ / Q.s) := by ring
      rw [e] at this; linarith
    have h8 : b * (1 + ‖z‖ / Q.s) ≤ b * (1 + Q.α⁻¹) * (1 + ‖z‖ / Q.s) := by
      have : 0 ≤ b * (1 + ‖z‖ / Q.s) := by positivity
      nlinarith [mul_nonneg hα this]
    calc c * Fintype.card K * (∑ r, w r * (F r).k₁ + Real.sqrt (∑ r, w r ^ 2 * (F r).k₂ ^ 2) * ‖z‖) ≤
          c * Fintype.card K * (b * (1 + Q.α⁻¹) * (1 + ‖z‖ / Q.s)) :=
          mul_le_mul_of_nonneg_left (h7.trans h8) (by positivity)
      _ = _ := by ring

/-! ### `L`-rows -/

/-- The family on the `L`-rows (zero on the `R`-rows). -/
noncomputable def famL (G : ι → RowFn2 K) : ι ⊕ κ → RowFn2 K := Sum.elim G fun _ => RowFn2.zero K

lemma fΦ_famL (G : ι → RowFn2 K) (z : Sp) :
    fΦ (famL (κ := κ) G) (wL (ι := ι) (κ := κ)) z = nR⁻¹ * ∑ i, (G i).φ (rowL (Sum.inl i) z) := by
  simp [fΦ, famL, wL, Fintype.sum_sum_type, Finset.mul_sum, RowFn2.zero]

lemma sum_famL (G : ι → RowFn2 K) (f : RowFn2 K → ℝ) (hf : f (RowFn2.zero K) = 0) (e : ℝ → ℝ)
    (he : e 0 = 0) :
    ∑ r, e (wL (ι := ι) (κ := κ) r) * f (famL (κ := κ) G r) = e nR⁻¹ * ∑ i, f (G i) := by
  simp [famL, wL, Fintype.sum_sum_type, Finset.mul_sum, hf, he]

/-- The averaged conditions on the `L`-rows give `fam_hyps`. -/
lemma famL_hyps (Q : Consts ι κ) (G : ι → RowFn2 K) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h1 : Real.sqrt 2 * Real.sqrt (∑ i, (G i).g₁ ^ 2 / nR) ≤ a)
    (h2 : ∀ i, Real.sqrt 2 * (G i).g₂ ≤ a)
    (h3 : ∀ i, (G i).k₁ ≤ b * Q.s)
    (h4 : ∀ i, (G i).k₂ ≤ b)
    (h5 : ∑ i, (G i).k₁ / nR ≤ b)
    (h6 : Real.sqrt (∑ i, (G i).k₂ ^ 2 / nR) ≤ b) :
    (∀ z, vn (ofLp ((rowObsF (famL (κ := κ) G) wL).gΦ z)) ≤ a * (Real.sqrt nR + vn (ofLp z)) / nR) ∧
    (∀ z, Est.MBound (wObs Q a b ha hb) (mat (fderiv ℝ (rowObsF (famL (κ := κ) G) wL).gΦ z)) (ofLp z)) := by
  have hn := nR_pos Q
  have hs := Q.s_pos
  have hs2 := Q.s_sq
  have hw : ∀ r, 0 ≤ wL (ι := ι) (κ := κ) r := fun r => by
    rcases r with i | j <;> simp [wL] <;> positivity
  have hsum : ∀ f : RowFn2 K → ℝ, f (RowFn2.zero K) = 0 →
      ∑ r, wL (ι := ι) (κ := κ) r ^ 2 * f (famL (κ := κ) G r) = (∑ i, f (G i) / nR) / nR := by
    intro f hf
    rw [sum_famL G f hf (fun t => t ^ 2) (by simp), ← Finset.sum_div]
    field_simp
  have hsq : ∀ t : ℝ, 0 ≤ t → Real.sqrt (t / nR) = Real.sqrt t / Q.s := fun t ht => by
    rw [Real.sqrt_div' t (Nat.cast_nonneg _)]; rfl
  refine fam_hyps Q (famL G) wL hw ha hb ?_ ?_ ?_ ?_ ?_ ?_
  · rw [hsum (fun F => F.g₁ ^ 2) (by simp [RowFn2.zero]),
      hsq _ (sum_nonneg fun i _ => by positivity), ← mul_div_assoc]
    exact div_le_div_of_nonneg_right h1 hs.le
  · rintro (i | j)
    · simp only [famL, wL, Sum.elim_inl]
      rw [← mul_assoc, mul_comm _ nR⁻¹, mul_assoc, ← div_eq_inv_mul]
      exact div_le_div_of_nonneg_right (h2 i) hn.le
    · simp [famL, wL, RowFn2.zero]; positivity
  · rintro (i | j)
    · simp only [famL, wL, Sum.elim_inl]
      rw [← div_eq_inv_mul]; exact div_le_div_of_nonneg_right (h3 i) hn.le
    · simp [famL, wL, RowFn2.zero]; positivity
  · rintro (i | j)
    · simp only [famL, wL, Sum.elim_inl]
      rw [← div_eq_inv_mul]; exact div_le_div_of_nonneg_right (h4 i) hn.le
    · simp [famL, wL, RowFn2.zero]; positivity
  · have := sum_famL (κ := κ) G (fun F => F.k₁) (by simp [RowFn2.zero]) id rfl
    simp only [id] at this
    rw [this, Finset.mul_sum]
    refine le_trans (le_of_eq ?_) h5
    refine sum_congr rfl fun i _ => ?_; ring
  · rw [hsum (fun F => F.k₂ ^ 2) (by simp [RowFn2.zero]),
      hsq _ (sum_nonneg fun i _ => by positivity)]
    exact div_le_div_of_nonneg_right h6 hs.le


/-! ### The first case with per-row functions -/

/-- The constant of the family rate, at observable record `(φ₁ + A, φ₂ + B)`. -/
noncomputable def EFam {m : Frozen.Model Sp N} (C : Coords m Λ) (Q : Consts ι κ) (K : Type*) [Fintype K]
    [DecidableEq K] (c₀ Eb : ℝ) {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) : ℝ :=
  max (KOE2 C Q (wObs Q (Q.φ₁ + A) (Q.φ₂ + B) (by have := Q.hφ₁; positivity)
    (by have := Q.hφ₂; positivity)) K c₀ Eb) 0 +
    2 * Real.sqrt (KΦ C (wObs Q (Q.φ₁ + A) (Q.φ₂ + B) (by have := Q.hφ₁; positivity)
      (by have := Q.hφ₂; positivity)) * M4c C c₀)

lemma mhyps_wObs {m : Frozen.Model Sp N} {C : Coords m Λ} {Q : Consts ι κ} (H : MHyps C Q) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (h1 : Q.φ₁ ≤ a) (h2 : Q.φ₂ ≤ b) : MHyps C (wObs Q a b ha hb) :=
  ⟨H.hμ, H.hT, H.hF, ⟨by have := H.hφ₁.1; show 2 ≤ a; linarith,
    by have := H.hφ₁.2; show 2 * Q.α ≤ a; linarith⟩,
    ⟨by have := H.hφ₂.1; show 2 ≤ b; linarith, by have := H.hφ₂.2; show 2 * Q.α ≤ b; linarith⟩, H.hπ₀⟩

lemma intg_fam {m : Frozen.Model Sp N} (G : ι → RowFn2 K) (s : ℝ) :
    Integrable (fun g => nR⁻¹ * ∑ i, (G i).φ (rowL (Sum.inl i) (m.X (θs s g)))) γ := by
  have := (memLp_of_pg (m.contDiff_FΦ (rowObsF (famL (κ := κ) G) (wL (ι := ι) (κ := κ))) (Real.sqrt s)
    (Real.sqrt (1 - s))).continuous (m.pg_FΦ _ _ _)).integrable one_le_two
  refine this.congr (Filter.Eventually.of_forall fun g => ?_)
  simp only [Frozen.Core.FΦ, rowObsF, fΦ_famL]; rfl

/-- **`thm:obs-w2`(iii), first case, per-row functions `φ_i = φ(·, ξ_i)`, `L`-rows** (quenched). -/
theorem rate_fam_L_s {s₁ : ℝ} (hs₁ : s₁ ∈ Set.Icc (0:ℝ) 1) [Nonempty K] {m : Frozen.Model Sp N} {C : Coords m Λ} {Q : Consts ι κ}
    (H : MHyps C Q) {c₀ : ℝ} (hc₀ : 0 ≤ c₀) (hf0 : ‖m.gf 0‖ ≤ c₀ * Real.sqrt nR) {Eb : ℝ}
    (hB : ∀ s ∈ Set.Icc (0:ℝ) 1, ‖βv C s‖ + Q.s⁻¹ ≤ Eb * Q.s⁻¹)
    (G : ι → RowFn2 K) {A B : ℝ} (hA : 0 ≤ A) (hB0 : 0 ≤ B)
    (h1 : Real.sqrt 2 * Real.sqrt (∑ i, (G i).g₁ ^ 2 / nR) ≤ A)
    (h2 : ∀ i, Real.sqrt 2 * (G i).g₂ ≤ A) (h3 : ∀ i, (G i).k₁ ≤ B * Q.s) (h4 : ∀ i, (G i).k₂ ≤ B)
    (h5 : ∑ i, (G i).k₁ / nR ≤ B) (h6 : Real.sqrt (∑ i, (G i).k₂ ^ 2 / nR) ≤ B) :
    ∫ g, |nR⁻¹ * ∑ i, (G i).φ (rowL (Sum.inl i) (m.X (θs s₁ g))) -
        ∫ g, nR⁻¹ * ∑ i, (G i).φ (rowL (Sum.inl i) (m.X (θs 0 g))) ∂γ| ∂γ ≤
      EFam C Q K c₀ Eb hA hB0 / Q.s := by
  have hφ1 := Q.hφ₁; have hφ2 := Q.hφ₂; have hs := Q.s_pos
  have ha : 0 ≤ Q.φ₁ + A := by positivity
  have hb : 0 ≤ Q.φ₂ + B := by positivity
  obtain ⟨hg, hM⟩ := famL_hyps (κ := κ) Q G ha hb (by linarith) (fun i => by linarith [h2 i])
    (fun i => (h3 i).trans (by nlinarith)) (fun i => by linarith [h4 i]) (by linarith) (by linarith)
  have main := obs_mean2_s hs₁ H hc₀ hf0 hB ha hb (mhyps_wObs H ha hb (by linarith) (by linarith)) hg hM
  simp only [rowObsF, fΦ_famL] at main
  exact main

/-- `rate_fam_L_s` at `s = 1`. -/
theorem rate_fam_L [Nonempty K] {m : Frozen.Model Sp N} {C : Coords m Λ} {Q : Consts ι κ}
    (H : MHyps C Q) {c₀ : ℝ} (hc₀ : 0 ≤ c₀) (hf0 : ‖m.gf 0‖ ≤ c₀ * Real.sqrt nR) {Eb : ℝ}
    (hB : ∀ s ∈ Set.Icc (0:ℝ) 1, ‖βv C s‖ + Q.s⁻¹ ≤ Eb * Q.s⁻¹)
    (G : ι → RowFn2 K) {A B : ℝ} (hA : 0 ≤ A) (hB0 : 0 ≤ B)
    (h1 : Real.sqrt 2 * Real.sqrt (∑ i, (G i).g₁ ^ 2 / nR) ≤ A)
    (h2 : ∀ i, Real.sqrt 2 * (G i).g₂ ≤ A) (h3 : ∀ i, (G i).k₁ ≤ B * Q.s) (h4 : ∀ i, (G i).k₂ ≤ B)
    (h5 : ∑ i, (G i).k₁ / nR ≤ B) (h6 : Real.sqrt (∑ i, (G i).k₂ ^ 2 / nR) ≤ B) :
    ∫ g, |nR⁻¹ * ∑ i, (G i).φ (rowL (Sum.inl i) (m.X (θs 1 g))) -
        ∫ g, nR⁻¹ * ∑ i, (G i).φ (rowL (Sum.inl i) (m.X (θs 0 g))) ∂γ| ∂γ ≤
      EFam C Q K c₀ Eb hA hB0 / Q.s :=
  rate_fam_L_s ⟨zero_le_one, le_rfl⟩ H hc₀ hf0 hB G hA hB0 h1 h2 h3 h4 h5 h6


/-! ### The pseudo-Lipschitz case -/

/-- `W_s = 1 + ‖x_s‖/√n` is integrable with `E W_s ≤ M₄`. -/
lemma W_int {m : Frozen.Model Sp N} {C : Coords m Λ} {Q : Consts ι κ} (H : MHyps C Q) {c₀ : ℝ}
    (hc₀ : 0 ≤ c₀) (hf0 : ‖m.gf 0‖ ≤ c₀ * Real.sqrt nR) {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) :
    Integrable (fun g => 1 + ‖m.X (θs s g)‖ / Q.s) γ ∧
      ∫ g, (1 + ‖m.X (θs s g)‖ / Q.s) ∂γ ≤ M4c C c₀ := by
  have hn := nR_pos Q
  have hsp := Q.s_pos
  have hpg : PolyGrowth (fun z : Sp => 1 + ‖z‖ / Q.s) := polyGrowth_of_linear (K := 1 + Q.s⁻¹) fun z => by
    have := norm_nonneg z; have := inv_pos.2 hsp
    rw [abs_of_nonneg (by positivity), div_eq_mul_inv]; nlinarith
  have hc : Continuous fun g => 1 + ‖m.X (θs s g)‖ / Q.s := by
    have : Continuous fun g => ‖m.X (θs s g)‖ := (continuous_X_s (m := m) s).norm
    exact continuous_const.add (this.div_const _)
  have hI : Integrable (fun g => 1 + ‖m.X (θs s g)‖ / Q.s) γ :=
    (m.pg_comp_X (Real.sqrt s) (Real.sqrt (1 - s)) hpg).integrable hc.aestronglyMeasurable
  have hI4 : Integrable (fun g => (1 + ‖m.X (θs s g)‖ / Q.s) ^ 4) γ :=
    ((m.pg_comp_X (Real.sqrt s) (Real.sqrt (1 - s)) hpg).pow 4).integrable (hc.pow 4).aestronglyMeasurable
  refine ⟨hI, ?_⟩
  have hT : Tv m.nv ≤ (trace C.QR + trace C.QL) * nR := by rw [Tv_eq C (Q := Q), mul_comm]
  refine (integral_mono hI hI4 fun g => ?_).trans (m.apriori4 hn hc₀ hf0 hT hs)
  have h1 : 1 ≤ 1 + ‖m.X (θs s g)‖ / Q.s := by have := div_nonneg (norm_nonneg (m.X (θs s g))) hsp.le; linarith
  calc 1 + ‖m.X (θs s g)‖ / Q.s = (1 + ‖m.X (θs s g)‖ / Q.s) ^ 1 := (pow_one _).symm
    _ ≤ _ := pow_le_pow_right₀ h1 (by norm_num)

/-- The weighted smoothing comparison: `|Y − Y^δ| ≤ e W₁`, `|Z − Z^δ| ≤ e W₀`, `E W ≤ M`. -/
lemma smooth_cmpW {Y Yd Z Zd W1 W0 : (Fin (N + 1) → ℝ) → ℝ} {e M : ℝ} (he : 0 ≤ e)
    (hYd : Integrable Yd γ) (hZd : Integrable Zd γ) (hZm : AEStronglyMeasurable Z γ)
    (hW1 : Integrable W1 γ) (hW0 : Integrable W0 γ) (hM1 : ∫ g, W1 g ∂γ ≤ M) (hM0 : ∫ g, W0 g ∂γ ≤ M)
    (hY : ∀ g, |Y g - Yd g| ≤ e * W1 g) (hZ : ∀ g, |Z g - Zd g| ≤ e * W0 g) :
    ∫ g, |Y g - ∫ g, Z g ∂γ| ∂γ ≤ ∫ g, |Yd g - ∫ g, Zd g ∂γ| ∂γ + 2 * (e * M) := by
  have hD : Integrable (fun g => Z g - Zd g) γ :=
    Integrable.mono' (hW0.const_mul e) (hZm.sub hZd.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun g => by rw [Real.norm_eq_abs]; exact hZ g)
  have hZi : Integrable Z γ := (hD.add hZd).congr (Filter.Eventually.of_forall fun g => by simp)
  have hint : |∫ g, Z g ∂γ - ∫ g, Zd g ∂γ| ≤ e * M := by
    rw [← integral_sub hZi hZd]
    refine (abs_integral_le_integral_abs).trans ?_
    refine (integral_mono hD.abs (hW0.const_mul e) hZ).trans ?_
    rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left hM0 he
  have h1 : Integrable (fun g => |Yd g - ∫ g, Zd g ∂γ|) γ := (hYd.sub (integrable_const _)).abs
  have hR : Integrable (fun g => |Yd g - ∫ g, Zd g ∂γ| + e * W1 g + e * M) γ :=
    (h1.add (hW1.const_mul e)).add (integrable_const _)
  refine (integral_mono_of_nonneg (Filter.Eventually.of_forall fun g => abs_nonneg _) hR
    (Filter.Eventually.of_forall fun g => ?_)).trans ?_
  · have := hY g
    have h3 := abs_add_three (Yd g - ∫ g, Zd g ∂γ) (Y g - Yd g) (-(∫ g, Z g ∂γ - ∫ g, Zd g ∂γ))
    rw [abs_neg] at h3
    have e3 : Y g - ∫ g, Z g ∂γ = (Yd g - ∫ g, Zd g ∂γ) + (Y g - Yd g) + -(∫ g, Z g ∂γ - ∫ g, Zd g ∂γ) := by
      ring
    show |Y g - ∫ g, Z g ∂γ| ≤ |Yd g - ∫ g, Zd g ∂γ| + e * W1 g + e * M
    rw [e3]; linarith
  · have h2 : Integrable (fun g => |Yd g - ∫ g, Zd g ∂γ| + e * W1 g) γ := h1.add (hW1.const_mul e)
    have e1 : ∫ g, (|Yd g - ∫ g, Zd g ∂γ| + e * W1 g + e * M) ∂γ =
        ∫ g, (|Yd g - ∫ g, Zd g ∂γ| + e * W1 g) ∂γ + e * M := by
      rw [integral_add h2 (integrable_const _)]; simp
    have e2 : ∫ g, (|Yd g - ∫ g, Zd g ∂γ| + e * W1 g) ∂γ =
        ∫ g, |Yd g - ∫ g, Zd g ∂γ| ∂γ + e * ∫ g, W1 g ∂γ := by
      rw [integral_add h1 (hW1.const_mul e), integral_const_mul]
    rw [e1, e2]
    have := mul_le_mul_of_nonneg_left hM1 he
    linarith

/-- `n⁻¹Σ_i u_i ≤ (n⁻¹Σ_i u_i²)^{1/2}`. -/
lemma avg_le_rms (hn : (0:ℝ) < Fintype.card ι) (u : ι → ℝ) :
    ∑ i, u i / nR ≤ Real.sqrt (∑ i, u i ^ 2 / nR) := by
  have cs := Real.sum_mul_le_sqrt_mul_sqrt univ u (fun _ => (1:ℝ))
  simp only [mul_one, one_pow, sum_const, card_univ, nsmul_eq_mul] at cs
  rw [← Finset.sum_div, ← Finset.sum_div, Real.sqrt_div' _ hn.le]
  rw [div_le_div_iff₀ hn (Real.sqrt_pos.2 hn)]
  calc (∑ i, u i) * Real.sqrt nR ≤ Real.sqrt (∑ i, u i ^ 2) * Real.sqrt nR * Real.sqrt nR :=
        mul_le_mul_of_nonneg_right cs (Real.sqrt_nonneg _)
    _ = Real.sqrt (∑ i, u i ^ 2) * nR := by rw [mul_assoc, Real.mul_self_sqrt hn.le]

/-- `u_j ≤ √n (n⁻¹Σ_i u_i²)^{1/2}`. -/
lemma single_le_rms (hn : (0:ℝ) < Fintype.card ι) (u : ι → ℝ) (j : ι) :
    u j ≤ Real.sqrt nR * Real.sqrt (∑ i, u i ^ 2 / nR) := by
  rw [← Real.sqrt_mul hn.le, mul_comm, ← Finset.sum_div, div_mul_cancel₀ _ hn.ne']
  refine (le_abs_self _).trans ?_
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (single_le_sum (f := fun i => u i ^ 2) (fun i _ => sq_nonneg _) (mem_univ j))

/-- `Bβ = (n⁻¹Σ_i (β_i + 3)²)^{1/2}`. -/
noncomputable def Bβ (β : ι → ℝ) : ℝ := Real.sqrt (∑ i, (β i + 3) ^ 2 / nR)

/-- The constant of the pseudo-Lipschitz rate. -/
noncomputable def EPL {m : Frozen.Model Sp N} (C : Coords m Λ) (Q : Consts ι κ) (K : Type*) [Fintype K]
    [DecidableEq K] (c₀ Eb : ℝ) (β : ι → ℝ) {L : ℝ} (hL0 : 0 ≤ L) : ℝ :=
  EFam C Q K c₀ Eb (A := Real.sqrt 2 * L * (Bβ β + 2)) (B := cK K * L * (Bβ β + 2))
    (by have := Real.sqrt_nonneg (∑ i, (β i + 3) ^ 2 / nR); unfold Bβ; positivity)
    (by have := cK_nonneg (K := K); have := Real.sqrt_nonneg (∑ i, (β i + 3) ^ 2 / nR); unfold Bβ;
        positivity)

/-- `E_PL` with `B_β` replaced by an upper bound `S`. -/
noncomputable def EPLS {m : Frozen.Model Sp N} (C : Coords m Λ) (Q : Consts ι κ) (K : Type*) [Fintype K]
    [DecidableEq K] (c₀ Eb : ℝ) {S L : ℝ} (hS : 0 ≤ S) (hL0 : 0 ≤ L) : ℝ :=
  EFam C Q K c₀ Eb (A := Real.sqrt 2 * L * (S + 2)) (B := cK K * L * (S + 2))
    (by positivity) (by have := cK_nonneg (K := K); positivity)

lemma Bβ_nonneg (β : ι → ℝ) : 0 ≤ Bβ β := Real.sqrt_nonneg _

/-- The row-average smoothing error: `|n⁻¹Σ_i (φ_i − φ_{i,δ})(z_i)| ≤ Lδ(Bβ + 2)(1 + ‖z‖/√n)`. -/
lemma avg_plip (Q : Consts ι κ) {φ : ι → EK → ℝ} {L δ : ℝ} (hL0 : 0 ≤ L) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    {β : ι → ℝ} (hβ : ∀ i, 0 ≤ β i) (hL : ∀ i, IsPLip (φ i) L (β i)) (z : Sp) :
    |nR⁻¹ * ∑ i, φ i (rowL (Sum.inl i) z) - nR⁻¹ * ∑ i, molF (φ i) δ (rowL (Sum.inl i) z)| ≤
      L * δ * (Bβ β + 2) * (1 + ‖z‖ / Q.s) := by
  have hn := nR_pos Q
  have hs := Q.s_pos
  set y := fun i => rowL (κ := κ) (Sum.inl i) z
  rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_pos (inv_pos.2 hn)]
  have h1 : |∑ i, (φ i (y i) - molF (φ i) δ (y i))| ≤ ∑ i, L * δ * (β i + 2 * ‖y i‖ + δ) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
    rw [abs_sub_comm]; exact molF_approxP hδ hL0 (hβ i) (hL i) (y i)
  have h2 : ∑ i, (β i + 3) / nR ≤ Bβ β := avg_le_rms hn _
  have h3 : ∑ i, ‖y i‖ / nR ≤ ‖z‖ / Q.s := by
    refine (avg_le_rms hn _).trans ?_
    rw [← Finset.sum_div, Real.sqrt_div' _ hn.le]
    refine div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg _)
    rw [← Real.sqrt_sq (norm_nonneg z)]
    refine Real.sqrt_le_sqrt ?_
    rw [← sum_norm_rowL_sq z, Fintype.sum_sum_type]
    have : 0 ≤ ∑ j : κ, ‖rowL (ι := ι) (Sum.inr j) z‖ ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
    linarith
  have hLd : 0 ≤ L * δ := by positivity
  have e1 : nR⁻¹ * ∑ i, L * δ * (β i + 2 * ‖y i‖ + δ) =
      L * δ * (∑ i, (β i + 3) / nR) + 2 * (L * δ) * (∑ i, ‖y i‖ / nR) + L * δ * (δ - 3) * (∑ _i : ι, 1 / nR) := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    field_simp; ring
  have e2 : ∑ _i : ι, 1 / nR = 1 := by rw [sum_const, card_univ, nsmul_eq_mul]; field_simp
  rw [e2, mul_one] at e1
  have hδ3 : L * δ * (δ - 3) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hLd (by linarith)
  calc nR⁻¹ * |∑ i, (φ i (y i) - molF (φ i) δ (y i))| ≤ nR⁻¹ * ∑ i, L * δ * (β i + 2 * ‖y i‖ + δ) :=
        mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 hn.le)
    _ = _ := e1
    _ ≤ L * δ * Bβ β + 2 * (L * δ) * (‖z‖ / Q.s) := by
        have := mul_le_mul_of_nonneg_left h2 hLd
        have := mul_le_mul_of_nonneg_left h3 (by positivity : (0:ℝ) ≤ 2 * (L * δ))
        linarith
    _ ≤ L * δ * (Bβ β + 2) * (1 + ‖z‖ / Q.s) := by
        have := Bβ_nonneg β; have := div_nonneg (norm_nonneg z) hs.le
        nlinarith [mul_nonneg hLd this, mul_nonneg (mul_nonneg hLd (Bβ_nonneg β)) this]

/-- **`thm:obs-w2`(iii), pseudo-Lipschitz case with `ξ`-dependence, `L`-rows, any `S ≥ B_β`** (quenched): if
`|φ_i(a) − φ_i(a')| ≤ L(β_i + |a| + |a'|)|a − a'|`, then for `0 < δ ≤ 1`,
`E|n⁻¹Σ_i φ_i(ℓ_i(x₁)) − E n⁻¹Σ_i φ_i(ℓ_i(x₀))| ≤ 2Lδ(Bβ + 2)M₄ + E_PL/(δ√n)`. -/
theorem rate_plip_LS_s {s₁ : ℝ} (hs₁ : s₁ ∈ Set.Icc (0:ℝ) 1) [Nonempty K] {m : Frozen.Model Sp N} {C : Coords m Λ} {Q : Consts ι κ}
    (H : MHyps C Q) {c₀ : ℝ} (hc₀ : 0 ≤ c₀) (hf0 : ‖m.gf 0‖ ≤ c₀ * Real.sqrt nR) {Eb : ℝ}
    (hB : ∀ s ∈ Set.Icc (0:ℝ) 1, ‖βv C s‖ + Q.s⁻¹ ≤ Eb * Q.s⁻¹)
    {φ : ι → EK → ℝ} {L : ℝ} (hL0 : 0 ≤ L) {β : ι → ℝ} (hβ : ∀ i, 0 ≤ β i)
    (hL : ∀ i, IsPLip (φ i) L (β i)) {S : ℝ} (hS0 : 0 ≤ S) (hSβ : Bβ β ≤ S) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∫ g, |nR⁻¹ * ∑ i, φ i (rowL (Sum.inl i) (m.X (θs s₁ g))) -
        ∫ g, nR⁻¹ * ∑ i, φ i (rowL (Sum.inl i) (m.X (θs 0 g))) ∂γ| ∂γ ≤
      2 * (L * δ * (S + 2) * M4c C c₀) + EPLS C Q K c₀ Eb hS0 hL0 / (δ * Q.s) := by
  set G : ι → RowFn2 K := fun i => mollifyP (φ i) hδ hδ1 hL0 (hβ i) (hL i)
  have hn := nR_pos Q
  have hs := Q.s_pos
  set l := δ⁻¹ with hl_def
  have hl0 : 0 ≤ l := inv_nonneg.2 hδ.le
  have hl1 : 1 ≤ l := one_le_inv₀ hδ |>.2 hδ1
  have hS := hS0
  have hcK := cK_nonneg (K := K)
  have hφ1 := Q.hφ₁; have hφ2 := Q.hφ₂
  set A₀ := Real.sqrt 2 * L * (S + 2)
  set B₀ := cK K * L * (S + 2)
  have ha0 : 0 ≤ Q.φ₁ + A₀ := by positivity
  have hb0 : 0 ≤ Q.φ₂ + B₀ := by positivity
  have ha := mul_nonneg hl0 ha0
  have hb := mul_nonneg hl0 hb0
  have hA : Q.φ₁ + A₀ ≤ l * (Q.φ₁ + A₀) := le_mul_of_one_le_left ha0 hl1
  have hBb : Q.φ₂ + B₀ ≤ l * (Q.φ₂ + B₀) := le_mul_of_one_le_left hb0 hl1
  have hlB : l * B₀ ≤ l * (Q.φ₂ + B₀) := mul_le_mul_of_nonneg_left (by linarith) hl0
  have ek : cK K * L / δ = l * (cK K * L) := by rw [hl_def]; field_simp
  have hs2 := Real.sqrt_nonneg (2:ℝ)
  -- the six averaged conditions
  have h1 : Real.sqrt 2 * Real.sqrt (∑ i, (G i).g₁ ^ 2 / nR) ≤ l * (Q.φ₁ + A₀) := by
    have e : ∑ i, (G i).g₁ ^ 2 / nR = L ^ 2 * (∑ i, (β i + 3) ^ 2 / nR) := by
      rw [Finset.mul_sum]; refine sum_congr rfl fun i _ => ?_
      show (L * (β i + 3)) ^ 2 / nR = _; ring
    have eS : Real.sqrt (∑ i, (β i + 3) ^ 2 / nR) = Bβ β := rfl
    rw [e, Real.sqrt_mul (sq_nonneg L), Real.sqrt_sq hL0, eS]
    have : Real.sqrt 2 * (L * Bβ β) ≤ Real.sqrt 2 * (L * S) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hSβ hL0) hs2
    have : Real.sqrt 2 * (L * S) ≤ A₀ := by
      show _ ≤ Real.sqrt 2 * L * (S + 2); nlinarith [mul_nonneg hs2 hL0]
    linarith
  have h2 : ∀ i, Real.sqrt 2 * (G i).g₂ ≤ l * (Q.φ₁ + A₀) := fun i => by
    show Real.sqrt 2 * (2 * L) ≤ _
    have : Real.sqrt 2 * (2 * L) ≤ A₀ := by
      show _ ≤ Real.sqrt 2 * L * (S + 2); nlinarith [mul_nonneg hs2 hL0]
    linarith
  have h3 : ∀ i, (G i).k₁ ≤ l * (Q.φ₂ + B₀) * Q.s := fun i => by
    show cK K * L / δ * (β i + 3) ≤ _
    have hsi : β i + 3 ≤ Q.s * S :=
      (single_le_rms hn (fun i => β i + 3) i).trans (mul_le_mul_of_nonneg_left hSβ hs.le)
    rw [ek]
    have hcL : 0 ≤ l * (cK K * L) := by positivity
    calc l * (cK K * L) * (β i + 3) ≤ l * (cK K * L) * (Q.s * S) :=
          mul_le_mul_of_nonneg_left hsi hcL
      _ ≤ l * B₀ * Q.s := by
          have : cK K * L * S ≤ B₀ := by show _ ≤ cK K * L * (S + 2); nlinarith [mul_nonneg hcK hL0]
          nlinarith [mul_le_mul_of_nonneg_left this hl0]
      _ ≤ _ := mul_le_mul_of_nonneg_right hlB hs.le
  have hk2 : 2 * (cK K * L / δ) ≤ l * (Q.φ₂ + B₀) := by
    rw [ek]
    have : 2 * (cK K * L) ≤ B₀ := by show _ ≤ cK K * L * (S + 2); nlinarith [mul_nonneg hcK hL0]
    nlinarith [mul_le_mul_of_nonneg_left this hl0]
  have h4 : ∀ i, (G i).k₂ ≤ l * (Q.φ₂ + B₀) := fun i => hk2
  have h5 : ∑ i, (G i).k₁ / nR ≤ l * (Q.φ₂ + B₀) := by
    have e : ∑ i, (G i).k₁ / nR = cK K * L / δ * (∑ i, (β i + 3) / nR) := by
      rw [Finset.mul_sum]; refine sum_congr rfl fun i _ => ?_
      show cK K * L / δ * (β i + 3) / nR = _; ring
    rw [e, ek]
    have hav := (avg_le_rms hn (fun i => β i + 3)).trans hSβ
    have hcL : 0 ≤ l * (cK K * L) := by positivity
    calc l * (cK K * L) * (∑ i, (β i + 3) / nR) ≤ l * (cK K * L) * S := mul_le_mul_of_nonneg_left hav hcL
      _ ≤ l * B₀ := by
          have : cK K * L * S ≤ B₀ := by show _ ≤ cK K * L * (S + 2); nlinarith [mul_nonneg hcK hL0]
          nlinarith [mul_le_mul_of_nonneg_left this hl0]
      _ ≤ _ := hlB
  have h6 : Real.sqrt (∑ i, (G i).k₂ ^ 2 / nR) ≤ l * (Q.φ₂ + B₀) := by
    have e : ∑ i, (G i).k₂ ^ 2 / nR = (2 * (cK K * L / δ)) ^ 2 := by
      show ∑ _i : ι, (2 * (cK K * L / δ)) ^ 2 / nR = _
      rw [sum_const, card_univ, nsmul_eq_mul]; field_simp
    rw [e, Real.sqrt_sq (by positivity)]; exact hk2
  obtain ⟨hg, hM⟩ := famL_hyps (κ := κ) Q G ha hb h1 h2 h3 h4 h5 h6
  have main := obs_mean2_s hs₁ H hc₀ hf0 hB ha hb
    (mhyps_wObs H ha hb (by have : 0 ≤ A₀ := by simp only [A₀]; positivity
                            linarith)
      (by have : 0 ≤ B₀ := by simp only [B₀]; positivity
          linarith)) hg hM
  rw [scale_bound C Q c₀ Eb ha0 hb0 hl0 hc₀] at main
  simp only [rowObsF, fΦ_famL] at main
  have hcY : Continuous fun g => nR⁻¹ * ∑ i, φ i (rowL (Sum.inl i) (m.X (θs 0 g))) :=
    continuous_const.mul (continuous_finsetSum _ fun i _ => ((hL i).cont hL0 (hβ i)).comp
      ((rowL _).continuous.comp (continuous_X_s 0)))
  obtain ⟨hW1, hM1⟩ := W_int H hc₀ hf0 (s := s₁) hs₁
  obtain ⟨hW0, hM0⟩ := W_int H hc₀ hf0 (s := 0) ⟨le_rfl, zero_le_one⟩
  have he : 0 ≤ L * δ * (S + 2) := by positivity
  have hmono : ∀ z : Sp, L * δ * (Bβ β + 2) * (1 + ‖z‖ / Q.s) ≤ L * δ * (S + 2) * (1 + ‖z‖ / Q.s) := fun z =>
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
      (by have := div_nonneg (norm_nonneg z) hs.le; linarith)
  refine (smooth_cmpW he (intg_fam G s₁) (intg_fam G 0) hcY.aestronglyMeasurable hW1 hW0 hM1 hM0
    (fun g => (avg_plip Q hL0 hδ hδ1 hβ hL _).trans (hmono _)) (fun g => (avg_plip Q hL0 hδ hδ1 hβ hL _).trans (hmono _))).trans ?_
  have eE : l * EPLS C Q K c₀ Eb hS0 hL0 / Q.s = EPLS C Q K c₀ Eb hS0 hL0 / (δ * Q.s) := by
    rw [hl_def]; field_simp
  have main' : ∫ g, |nR⁻¹ * ∑ i, (G i).φ (rowL (Sum.inl i) (m.X (θs s₁ g))) -
      ∫ g, nR⁻¹ * ∑ i, (G i).φ (rowL (Sum.inl i) (m.X (θs 0 g))) ∂γ| ∂γ ≤
      l * EPLS C Q K c₀ Eb hS0 hL0 / Q.s := main
  rw [eE] at main'
  show _ ≤ _
  linarith

/-- `rate_plip_LS_s` at `s = 1`. -/
theorem rate_plip_LS [Nonempty K] {m : Frozen.Model Sp N} {C : Coords m Λ} {Q : Consts ι κ}
    (H : MHyps C Q) {c₀ : ℝ} (hc₀ : 0 ≤ c₀) (hf0 : ‖m.gf 0‖ ≤ c₀ * Real.sqrt nR) {Eb : ℝ}
    (hB : ∀ s ∈ Set.Icc (0:ℝ) 1, ‖βv C s‖ + Q.s⁻¹ ≤ Eb * Q.s⁻¹)
    {φ : ι → EK → ℝ} {L : ℝ} (hL0 : 0 ≤ L) {β : ι → ℝ} (hβ : ∀ i, 0 ≤ β i)
    (hL : ∀ i, IsPLip (φ i) L (β i)) {S : ℝ} (hS0 : 0 ≤ S) (hSβ : Bβ β ≤ S) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∫ g, |nR⁻¹ * ∑ i, φ i (rowL (Sum.inl i) (m.X (θs 1 g))) -
        ∫ g, nR⁻¹ * ∑ i, φ i (rowL (Sum.inl i) (m.X (θs 0 g))) ∂γ| ∂γ ≤
      2 * (L * δ * (S + 2) * M4c C c₀) + EPLS C Q K c₀ Eb hS0 hL0 / (δ * Q.s) :=
  rate_plip_LS_s ⟨zero_le_one, le_rfl⟩ H hc₀ hf0 hB hL0 hβ hL hS0 hSβ hδ hδ1

/-- **`thm:obs-w2`(iii), pseudo-Lipschitz case with `ξ`-dependence, `L`-rows** (quenched): if
`|φ_i(a) − φ_i(a')| ≤ L(β_i + |a| + |a'|)|a − a'|`, then for `0 < δ ≤ 1`,
`E|n⁻¹Σ_i φ_i(ℓ_i(x₁)) − E n⁻¹Σ_i φ_i(ℓ_i(x₀))| ≤ 2Lδ(Bβ + 2)M₄ + E_PL/(δ√n)`. -/
theorem rate_plip_L [Nonempty K] {m : Frozen.Model Sp N} {C : Coords m Λ} {Q : Consts ι κ}
    (H : MHyps C Q) {c₀ : ℝ} (hc₀ : 0 ≤ c₀) (hf0 : ‖m.gf 0‖ ≤ c₀ * Real.sqrt nR) {Eb : ℝ}
    (hB : ∀ s ∈ Set.Icc (0:ℝ) 1, ‖βv C s‖ + Q.s⁻¹ ≤ Eb * Q.s⁻¹)
    {φ : ι → EK → ℝ} {L : ℝ} (hL0 : 0 ≤ L) {β : ι → ℝ} (hβ : ∀ i, 0 ≤ β i)
    (hL : ∀ i, IsPLip (φ i) L (β i)) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∫ g, |nR⁻¹ * ∑ i, φ i (rowL (Sum.inl i) (m.X (θs 1 g))) -
        ∫ g, nR⁻¹ * ∑ i, φ i (rowL (Sum.inl i) (m.X (θs 0 g))) ∂γ| ∂γ ≤
      2 * (L * δ * (Bβ β + 2) * M4c C c₀) + EPL C Q K c₀ Eb β hL0 / (δ * Q.s) :=
  rate_plip_LS H hc₀ hf0 hB hL0 hβ hL (Bβ_nonneg β) le_rfl hδ hδ1

/-- **`O(n^{-1/4})`**: with `δ = n^{-1/4}`, the bound of `rate_plip_L` is `(2L(Bβ + 2)M₄ + E_PL)/n^{1/4}`. -/
theorem rate_plip_L' [Nonempty K] {m : Frozen.Model Sp N} {C : Coords m Λ} {Q : Consts ι κ}
    (H : MHyps C Q) {c₀ : ℝ} (hc₀ : 0 ≤ c₀) (hf0 : ‖m.gf 0‖ ≤ c₀ * Real.sqrt nR) {Eb : ℝ}
    (hB : ∀ s ∈ Set.Icc (0:ℝ) 1, ‖βv C s‖ + Q.s⁻¹ ≤ Eb * Q.s⁻¹)
    {φ : ι → EK → ℝ} {L : ℝ} (hL0 : 0 ≤ L) {β : ι → ℝ} (hβ : ∀ i, 0 ≤ β i)
    (hL : ∀ i, IsPLip (φ i) L (β i)) :
    ∫ g, |nR⁻¹ * ∑ i, φ i (rowL (Sum.inl i) (m.X (θs 1 g))) -
        ∫ g, nR⁻¹ * ∑ i, φ i (rowL (Sum.inl i) (m.X (θs 0 g))) ∂γ| ∂γ ≤
      (2 * (L * (Bβ β + 2) * M4c C c₀) + EPL C Q K c₀ Eb β hL0) / Real.sqrt Q.s := by
  have hs := Q.s_pos
  have hq : 0 < Real.sqrt Q.s := Real.sqrt_pos.2 hs
  have hq1 : 1 ≤ Real.sqrt Q.s := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt Q.s_one
  have hδ : 0 < (Real.sqrt Q.s)⁻¹ := inv_pos.2 hq
  have hδ1 : (Real.sqrt Q.s)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hq1
  refine (rate_plip_L H hc₀ hf0 hB hL0 hβ hL hδ hδ1).trans (le_of_eq ?_)
  have e : (Real.sqrt Q.s)⁻¹ * Q.s = Real.sqrt Q.s := by
    nth_rewrite 2 [← Real.mul_self_sqrt hs.le]; field_simp
  rw [e]; field_simp


/-! ### `R`-rows -/

/-- The family on the `R`-rows (zero on the `L`-rows). -/
noncomputable def famR (G : κ → RowFn2 K) : ι ⊕ κ → RowFn2 K := Sum.elim (fun _ => RowFn2.zero K) G

lemma fΦ_famR (G : κ → RowFn2 K) (z : Sp) :
    fΦ (famR (ι := ι) G) (wR (ι := ι) (κ := κ)) z = pR⁻¹ * ∑ j, (G j).φ (rowL (Sum.inr j) z) := by
  simp [fΦ, famR, wR, Fintype.sum_sum_type, Finset.mul_sum, RowFn2.zero]

lemma sum_famR (G : κ → RowFn2 K) (f : RowFn2 K → ℝ) (hf : f (RowFn2.zero K) = 0) (e : ℝ → ℝ)
    (he : e 0 = 0) :
    ∑ r, e (wR (ι := ι) (κ := κ) r) * f (famR (ι := ι) G r) = e pR⁻¹ * ∑ j, f (G j) := by
  simp [famR, wR, Fintype.sum_sum_type, Finset.mul_sum, hf, he]

lemma s_eq_R (Q : Consts ι κ) : Q.s = Real.sqrt Q.α * Real.sqrt pR := by
  rw [← Real.sqrt_mul Q.hα.le, ← Q.hnp]; rfl

/-- The averaged conditions on the `R`-rows give `fam_hyps`. -/
lemma famR_hyps (Q : Consts ι κ) (G : κ → RowFn2 K) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h1 : Real.sqrt 2 * Real.sqrt Q.α * Real.sqrt (∑ j, (G j).g₁ ^ 2 / pR) ≤ a)
    (h2 : ∀ j, Real.sqrt 2 * (Q.α * (G j).g₂) ≤ a)
    (h3 : ∀ j, Q.α * (G j).k₁ ≤ b * Q.s)
    (h4 : ∀ j, Q.α * (G j).k₂ ≤ b)
    (h5 : ∑ j, (G j).k₁ / pR ≤ b)
    (h6 : Real.sqrt Q.α * Real.sqrt (∑ j, (G j).k₂ ^ 2 / pR) ≤ b) :
    (∀ z, vn (ofLp ((rowObsF (famR (ι := ι) G) wR).gΦ z)) ≤ a * (Real.sqrt nR + vn (ofLp z)) / nR) ∧
    (∀ z, Est.MBound (wObs Q a b ha hb) (mat (fderiv ℝ (rowObsF (famR (ι := ι) G) wR).gΦ z)) (ofLp z)) := by
  have hn := nR_pos Q
  have hp := pR_pos Q
  have hα := Q.hα
  have hsa : 0 < Real.sqrt Q.α := Real.sqrt_pos.2 hα
  have hsp : 0 < Real.sqrt pR := Real.sqrt_pos.2 hp
  have hsR := s_eq_R Q
  have hpi := pinv_eq Q
  have hw : ∀ r, 0 ≤ wR (ι := ι) (κ := κ) r := fun r => by
    rcases r with i | j <;> simp [wR] <;> positivity
  have hsum : ∀ f : RowFn2 K → ℝ, f (RowFn2.zero K) = 0 →
      ∑ r, wR (ι := ι) (κ := κ) r ^ 2 * f (famR (ι := ι) G r) = (∑ j, f (G j) / pR) / pR := by
    intro f hf
    rw [sum_famR G f hf (fun t => t ^ 2) (by simp), ← Finset.sum_div]
    field_simp
  have hsq : ∀ t : ℝ, 0 ≤ t → Real.sqrt (t / pR) = Real.sqrt t / Real.sqrt pR := fun t ht => by
    rw [Real.sqrt_div' t (Nat.cast_nonneg _)]
  have hone : ∀ {u v : ℝ}, Real.sqrt Q.α * u ≤ v → u / Real.sqrt pR ≤ v / Q.s := fun {u v} h => by
    rw [hsR, div_le_div_iff₀ hsp (mul_pos hsa hsp)]; nlinarith
  refine fam_hyps Q (famR G) wR hw ha hb ?_ ?_ ?_ ?_ ?_ ?_
  · rw [hsum (fun F => F.g₁ ^ 2) (by simp [RowFn2.zero]),
      hsq _ (sum_nonneg fun j _ => by positivity), ← mul_div_assoc]
    refine hone ?_
    linarith [show Real.sqrt Q.α * (Real.sqrt 2 * Real.sqrt (∑ j, (G j).g₁ ^ 2 / pR)) =
      Real.sqrt 2 * Real.sqrt Q.α * Real.sqrt (∑ j, (G j).g₁ ^ 2 / pR) by ring]
  · rintro (i | j)
    · simp [famR, wR, RowFn2.zero]; have := Q.s_pos; positivity
    · simp only [famR, wR, Sum.elim_inr]
      rw [hpi, show Real.sqrt 2 * (Q.α / nR * (G j).g₂) = Real.sqrt 2 * (Q.α * (G j).g₂) / nR by ring]
      exact div_le_div_of_nonneg_right (h2 j) hn.le
  · rintro (i | j)
    · simp [famR, wR, RowFn2.zero]; have := Q.s_pos; positivity
    · simp only [famR, wR, Sum.elim_inr]
      rw [hpi, show Q.α / nR * (G j).k₁ = Q.α * (G j).k₁ / nR by ring]
      exact div_le_div_of_nonneg_right (h3 j) hn.le
  · rintro (i | j)
    · simp [famR, wR, RowFn2.zero]; have := Q.s_pos; positivity
    · simp only [famR, wR, Sum.elim_inr]
      rw [hpi, show Q.α / nR * (G j).k₂ = Q.α * (G j).k₂ / nR by ring]
      exact div_le_div_of_nonneg_right (h4 j) hn.le
  · have := sum_famR (ι := ι) G (fun F => F.k₁) (by simp [RowFn2.zero]) id rfl
    simp only [id] at this
    rw [this, Finset.mul_sum]
    refine le_trans (le_of_eq ?_) h5
    refine sum_congr rfl fun j _ => ?_; ring
  · rw [hsum (fun F => F.k₂ ^ 2) (by simp [RowFn2.zero]),
      hsq _ (sum_nonneg fun j _ => by positivity)]
    exact hone h6

lemma intg_famR {m : Frozen.Model Sp N} (G : κ → RowFn2 K) (s : ℝ) :
    Integrable (fun g => pR⁻¹ * ∑ j, (G j).φ (rowL (Sum.inr j) (m.X (θs s g)))) γ := by
  have := (memLp_of_pg (m.contDiff_FΦ (rowObsF (famR (ι := ι) G) (wR (ι := ι) (κ := κ))) (Real.sqrt s)
    (Real.sqrt (1 - s))).continuous (m.pg_FΦ _ _ _)).integrable one_le_two
  refine this.congr (Filter.Eventually.of_forall fun g => ?_)
  simp only [Frozen.Core.FΦ, rowObsF, fΦ_famR]; rfl

/-- **`thm:obs-w2`(iii), first case, per-row functions, `R`-rows** (quenched). -/
theorem rate_fam_R_s {s₁ : ℝ} (hs₁ : s₁ ∈ Set.Icc (0:ℝ) 1) [Nonempty K] {m : Frozen.Model Sp N} {C : Coords m Λ} {Q : Consts ι κ}
    (H : MHyps C Q) {c₀ : ℝ} (hc₀ : 0 ≤ c₀) (hf0 : ‖m.gf 0‖ ≤ c₀ * Real.sqrt nR) {Eb : ℝ}
    (hB : ∀ s ∈ Set.Icc (0:ℝ) 1, ‖βv C s‖ + Q.s⁻¹ ≤ Eb * Q.s⁻¹)
    (G : κ → RowFn2 K) {A B : ℝ} (hA : 0 ≤ A) (hB0 : 0 ≤ B)
    (h1 : Real.sqrt 2 * Real.sqrt Q.α * Real.sqrt (∑ j, (G j).g₁ ^ 2 / pR) ≤ A)
    (h2 : ∀ j, Real.sqrt 2 * (Q.α * (G j).g₂) ≤ A) (h3 : ∀ j, Q.α * (G j).k₁ ≤ B * Q.s)
    (h4 : ∀ j, Q.α * (G j).k₂ ≤ B) (h5 : ∑ j, (G j).k₁ / pR ≤ B)
    (h6 : Real.sqrt Q.α * Real.sqrt (∑ j, (G j).k₂ ^ 2 / pR) ≤ B) :
    ∫ g, |pR⁻¹ * ∑ j, (G j).φ (rowL (Sum.inr j) (m.X (θs s₁ g))) -
        ∫ g, pR⁻¹ * ∑ j, (G j).φ (rowL (Sum.inr j) (m.X (θs 0 g))) ∂γ| ∂γ ≤
      EFam C Q K c₀ Eb hA hB0 / Q.s := by
  have hφ1 := Q.hφ₁; have hφ2 := Q.hφ₂; have hs := Q.s_pos
  have ha : 0 ≤ Q.φ₁ + A := by positivity
  have hb : 0 ≤ Q.φ₂ + B := by positivity
  obtain ⟨hg, hM⟩ := famR_hyps (ι := ι) Q G ha hb (by linarith) (fun j => by linarith [h2 j])
    (fun j => (h3 j).trans (by nlinarith)) (fun j => by linarith [h4 j]) (by linarith) (by linarith)
  have main := obs_mean2_s hs₁ H hc₀ hf0 hB ha hb (mhyps_wObs H ha hb (by linarith) (by linarith)) hg hM
  simp only [rowObsF, fΦ_famR] at main
  exact main

/-- `rate_fam_R_s` at `s = 1`. -/
theorem rate_fam_R [Nonempty K] {m : Frozen.Model Sp N} {C : Coords m Λ} {Q : Consts ι κ}
    (H : MHyps C Q) {c₀ : ℝ} (hc₀ : 0 ≤ c₀) (hf0 : ‖m.gf 0‖ ≤ c₀ * Real.sqrt nR) {Eb : ℝ}
    (hB : ∀ s ∈ Set.Icc (0:ℝ) 1, ‖βv C s‖ + Q.s⁻¹ ≤ Eb * Q.s⁻¹)
    (G : κ → RowFn2 K) {A B : ℝ} (hA : 0 ≤ A) (hB0 : 0 ≤ B)
    (h1 : Real.sqrt 2 * Real.sqrt Q.α * Real.sqrt (∑ j, (G j).g₁ ^ 2 / pR) ≤ A)
    (h2 : ∀ j, Real.sqrt 2 * (Q.α * (G j).g₂) ≤ A) (h3 : ∀ j, Q.α * (G j).k₁ ≤ B * Q.s)
    (h4 : ∀ j, Q.α * (G j).k₂ ≤ B) (h5 : ∑ j, (G j).k₁ / pR ≤ B)
    (h6 : Real.sqrt Q.α * Real.sqrt (∑ j, (G j).k₂ ^ 2 / pR) ≤ B) :
    ∫ g, |pR⁻¹ * ∑ j, (G j).φ (rowL (Sum.inr j) (m.X (θs 1 g))) -
        ∫ g, pR⁻¹ * ∑ j, (G j).φ (rowL (Sum.inr j) (m.X (θs 0 g))) ∂γ| ∂γ ≤
      EFam C Q K c₀ Eb hA hB0 / Q.s :=
  rate_fam_R_s ⟨zero_le_one, le_rfl⟩ H hc₀ hf0 hB G hA hB0 h1 h2 h3 h4 h5 h6


/-- `BβR = (p⁻¹Σ_j (β_j + 3)²)^{1/2}`. -/
noncomputable def BβR (β : κ → ℝ) : ℝ := Real.sqrt (∑ j, (β j + 3) ^ 2 / pR)

lemma BβR_nonneg (β : κ → ℝ) : 0 ≤ BβR β := Real.sqrt_nonneg _

/-- The constant of the pseudo-Lipschitz rate, `R`-rows. -/
noncomputable def EPLR {m : Frozen.Model Sp N} (C : Coords m Λ) (Q : Consts ι κ) (K : Type*) [Fintype K]
    [DecidableEq K] (c₀ Eb : ℝ) (β : κ → ℝ) {L : ℝ} (hL0 : 0 ≤ L) : ℝ :=
  EFam C Q K c₀ Eb (A := Real.sqrt 2 * L * ((Real.sqrt Q.α + Q.α) * (BβR β + 2)))
    (B := cK K * L * ((1 + Real.sqrt Q.α + Q.α) * (BβR β + 2)))
    (by have := BβR_nonneg β; have := Q.hα; positivity)
    (by have := cK_nonneg (K := K); have := BβR_nonneg β; have := Q.hα; positivity)

/-- `E_PL` for `R`-rows with `B_β` replaced by an upper bound `S`. -/
noncomputable def EPLRS {m : Frozen.Model Sp N} (C : Coords m Λ) (Q : Consts ι κ) (K : Type*) [Fintype K]
    [DecidableEq K] (c₀ Eb : ℝ) {S L : ℝ} (hS : 0 ≤ S) (hL0 : 0 ≤ L) : ℝ :=
  EFam C Q K c₀ Eb (A := Real.sqrt 2 * L * ((Real.sqrt Q.α + Q.α) * (S + 2)))
    (B := cK K * L * ((1 + Real.sqrt Q.α + Q.α) * (S + 2)))
    (by have := Q.hα; positivity)
    (by have := cK_nonneg (K := K); have := Q.hα; positivity)

lemma avg_plipR (Q : Consts ι κ) {φ : κ → EK → ℝ} {L δ : ℝ} (hL0 : 0 ≤ L) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    {β : κ → ℝ} (hβ : ∀ j, 0 ≤ β j) (hL : ∀ j, IsPLip (φ j) L (β j)) (z : Sp) :
    |pR⁻¹ * ∑ j, φ j (rowL (Sum.inr j) z) - pR⁻¹ * ∑ j, molF (φ j) δ (rowL (Sum.inr j) z)| ≤
      L * δ * (BβR β + 2 * Real.sqrt Q.α) * (1 + ‖z‖ / Q.s) := by
  have hp := pR_pos Q
  have hs := Q.s_pos
  have hsa := Real.sqrt_nonneg Q.α
  have hsp : 0 < Real.sqrt pR := Real.sqrt_pos.2 hp
  have hsR := s_eq_R Q
  set y := fun j => rowL (ι := ι) (Sum.inr j) z
  rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_pos (inv_pos.2 hp)]
  have h1 : |∑ j, (φ j (y j) - molF (φ j) δ (y j))| ≤ ∑ j, L * δ * (β j + 2 * ‖y j‖ + δ) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
    rw [abs_sub_comm]; exact molF_approxP hδ hL0 (hβ j) (hL j) (y j)
  have h2 : ∑ j, (β j + 3) / pR ≤ BβR β := avg_le_rms hp _
  have h3 : ∑ j, ‖y j‖ / pR ≤ Real.sqrt Q.α * (‖z‖ / Q.s) := by
    refine (avg_le_rms hp _).trans ?_
    rw [← Finset.sum_div, Real.sqrt_div' _ hp.le]
    have : Real.sqrt (∑ j, ‖y j‖ ^ 2) ≤ ‖z‖ := by
      rw [← Real.sqrt_sq (norm_nonneg z)]
      refine Real.sqrt_le_sqrt ?_
      rw [← sum_norm_rowL_sq z, Fintype.sum_sum_type]
      have : 0 ≤ ∑ i : ι, ‖rowL (κ := κ) (Sum.inl i) z‖ ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
      linarith
    rw [hsR, div_le_iff₀ hsp]
    have e : Real.sqrt Q.α * (‖z‖ / (Real.sqrt Q.α * Real.sqrt pR)) * Real.sqrt pR = ‖z‖ := by
      have : 0 < Real.sqrt Q.α := Real.sqrt_pos.2 Q.hα
      field_simp
    rw [e]; exact this
  have hLd : 0 ≤ L * δ := by positivity
  have e1 : pR⁻¹ * ∑ j, L * δ * (β j + 2 * ‖y j‖ + δ) =
      L * δ * (∑ j, (β j + 3) / pR) + 2 * (L * δ) * (∑ j, ‖y j‖ / pR) + L * δ * (δ - 3) * (∑ _j : κ, 1 / pR) := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    field_simp; ring
  have e2 : ∑ _j : κ, 1 / pR = 1 := by rw [sum_const, card_univ, nsmul_eq_mul]; field_simp
  rw [e2, mul_one] at e1
  have hδ3 : L * δ * (δ - 3) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hLd (by linarith)
  have hz := div_nonneg (norm_nonneg z) hs.le
  calc pR⁻¹ * |∑ j, (φ j (y j) - molF (φ j) δ (y j))| ≤ pR⁻¹ * ∑ j, L * δ * (β j + 2 * ‖y j‖ + δ) :=
        mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 hp.le)
    _ = _ := e1
    _ ≤ L * δ * BβR β + 2 * (L * δ) * (Real.sqrt Q.α * (‖z‖ / Q.s)) := by
        have := mul_le_mul_of_nonneg_left h2 hLd
        have := mul_le_mul_of_nonneg_left h3 (by positivity : (0:ℝ) ≤ 2 * (L * δ))
        linarith
    _ ≤ L * δ * (BβR β + 2 * Real.sqrt Q.α) * (1 + ‖z‖ / Q.s) := by
        have := BβR_nonneg β
        nlinarith [mul_nonneg hLd hz, mul_nonneg (mul_nonneg hLd this) hz, mul_nonneg (mul_nonneg hLd hsa) hz,
          mul_nonneg hLd hsa]

set_option maxHeartbeats 1000000 in
/-- **`thm:obs-w2`(iii), pseudo-Lipschitz case with `ξ`-dependence, `R`-rows, any `S ≥ B_β`** (quenched). -/
theorem rate_plip_RS_s {s₁ : ℝ} (hs₁ : s₁ ∈ Set.Icc (0:ℝ) 1) [Nonempty K] {m : Frozen.Model Sp N} {C : Coords m Λ} {Q : Consts ι κ}
    (H : MHyps C Q) {c₀ : ℝ} (hc₀ : 0 ≤ c₀) (hf0 : ‖m.gf 0‖ ≤ c₀ * Real.sqrt nR) {Eb : ℝ}
    (hB : ∀ s ∈ Set.Icc (0:ℝ) 1, ‖βv C s‖ + Q.s⁻¹ ≤ Eb * Q.s⁻¹)
    {φ : κ → EK → ℝ} {L : ℝ} (hL0 : 0 ≤ L) {β : κ → ℝ} (hβ : ∀ j, 0 ≤ β j)
    (hL : ∀ j, IsPLip (φ j) L (β j)) {S : ℝ} (hS0 : 0 ≤ S) (hSβ : BβR β ≤ S) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∫ g, |pR⁻¹ * ∑ j, φ j (rowL (Sum.inr j) (m.X (θs s₁ g))) -
        ∫ g, pR⁻¹ * ∑ j, φ j (rowL (Sum.inr j) (m.X (θs 0 g))) ∂γ| ∂γ ≤
      2 * (L * δ * (S + 2 * Real.sqrt Q.α) * M4c C c₀) + EPLRS C Q K c₀ Eb hS0 hL0 / (δ * Q.s) := by
  set G : κ → RowFn2 K := fun j => mollifyP (φ j) hδ hδ1 hL0 (hβ j) (hL j)
  have hp := pR_pos Q
  have hs := Q.s_pos
  have hα := Q.hα
  have hsa := Real.sqrt_nonneg Q.α
  have hsaa : Real.sqrt Q.α * Real.sqrt Q.α = Q.α := Real.mul_self_sqrt hα.le
  have hsR := s_eq_R Q
  set l := δ⁻¹ with hl_def
  have hl0 : 0 ≤ l := inv_nonneg.2 hδ.le
  have hl1 : 1 ≤ l := one_le_inv₀ hδ |>.2 hδ1
  have hS := hS0
  have hcK := cK_nonneg (K := K)
  have hφ1 := Q.hφ₁; have hφ2 := Q.hφ₂
  set A₀ := Real.sqrt 2 * L * ((Real.sqrt Q.α + Q.α) * (S + 2))
  set B₀ := cK K * L * ((1 + Real.sqrt Q.α + Q.α) * (S + 2))
  have hA00 : 0 ≤ A₀ := by simp only [A₀]; positivity
  have hB00 : 0 ≤ B₀ := by simp only [B₀]; positivity
  have ha0 : 0 ≤ Q.φ₁ + A₀ := by positivity
  have hb0 : 0 ≤ Q.φ₂ + B₀ := by positivity
  have ha := mul_nonneg hl0 ha0
  have hb := mul_nonneg hl0 hb0
  have hA : Q.φ₁ + A₀ ≤ l * (Q.φ₁ + A₀) := le_mul_of_one_le_left ha0 hl1
  have hlA : A₀ ≤ l * (Q.φ₁ + A₀) := by linarith
  have hlB : l * B₀ ≤ l * (Q.φ₂ + B₀) := mul_le_mul_of_nonneg_left (by linarith) hl0
  have ek : cK K * L / δ = l * (cK K * L) := by rw [hl_def]; field_simp
  have hs2 := Real.sqrt_nonneg (2:ℝ)
  have hcL : 0 ≤ cK K * L := by positivity
  -- elementary comparisons with the constants
  have c1 : Real.sqrt Q.α * S ≤ (Real.sqrt Q.α + Q.α) * (S + 2) := by nlinarith
  have c2 : 2 * Q.α ≤ (Real.sqrt Q.α + Q.α) * (S + 2) := by nlinarith
  have d1 : Real.sqrt Q.α * S ≤ (1 + Real.sqrt Q.α + Q.α) * (S + 2) := by nlinarith
  have d2 : 2 * Q.α ≤ (1 + Real.sqrt Q.α + Q.α) * (S + 2) := by nlinarith
  have d3 : S ≤ (1 + Real.sqrt Q.α + Q.α) * (S + 2) := by nlinarith
  have d4 : 2 * Real.sqrt Q.α ≤ (1 + Real.sqrt Q.α + Q.α) * (S + 2) := by nlinarith
  have lB : ∀ {u : ℝ}, u ≤ (1 + Real.sqrt Q.α + Q.α) * (S + 2) → l * (cK K * L) * u ≤ l * (Q.φ₂ + B₀) :=
    fun {u} hu => by
      have := mul_le_mul_of_nonneg_left hu (mul_nonneg hl0 hcL)
      have e : l * (cK K * L) * ((1 + Real.sqrt Q.α + Q.α) * (S + 2)) = l * B₀ := by simp only [B₀]; ring
      linarith
  have h1 : Real.sqrt 2 * Real.sqrt Q.α * Real.sqrt (∑ j, (G j).g₁ ^ 2 / pR) ≤ l * (Q.φ₁ + A₀) := by
    have e : ∑ j, (G j).g₁ ^ 2 / pR = L ^ 2 * (∑ j, (β j + 3) ^ 2 / pR) := by
      rw [Finset.mul_sum]; refine sum_congr rfl fun j _ => ?_
      show (L * (β j + 3)) ^ 2 / pR = _; ring
    have eS : Real.sqrt (∑ j, (β j + 3) ^ 2 / pR) = BβR β := rfl
    rw [e, Real.sqrt_mul (sq_nonneg L), Real.sqrt_sq hL0, eS]
    have : Real.sqrt 2 * Real.sqrt Q.α * (L * BβR β) ≤ Real.sqrt 2 * Real.sqrt Q.α * (L * S) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hSβ hL0) (mul_nonneg hs2 hsa)
    have : Real.sqrt 2 * Real.sqrt Q.α * (L * S) ≤ A₀ := by
      have := mul_le_mul_of_nonneg_left c1 (mul_nonneg hs2 hL0)
      simp only [A₀]; nlinarith
    linarith
  have h2 : ∀ j, Real.sqrt 2 * (Q.α * (G j).g₂) ≤ l * (Q.φ₁ + A₀) := fun j => by
    show Real.sqrt 2 * (Q.α * (2 * L)) ≤ _
    have : Real.sqrt 2 * (Q.α * (2 * L)) ≤ A₀ := by
      have := mul_le_mul_of_nonneg_left c2 (mul_nonneg hs2 hL0)
      simp only [A₀]; nlinarith
    linarith
  have h3 : ∀ j, Q.α * (G j).k₁ ≤ l * (Q.φ₂ + B₀) * Q.s := fun j => by
    show Q.α * (cK K * L / δ * (β j + 3)) ≤ _
    have hsj : β j + 3 ≤ Real.sqrt pR * S :=
      (single_le_rms hp (fun j => β j + 3) j).trans (mul_le_mul_of_nonneg_left hSβ (Real.sqrt_nonneg _))
    rw [ek]
    calc Q.α * (l * (cK K * L) * (β j + 3)) ≤ Q.α * (l * (cK K * L) * (Real.sqrt pR * S)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsj (by positivity)) hα.le
      _ = l * (cK K * L) * (Real.sqrt Q.α * S) * Q.s := by
          rw [hsR]; linear_combination (-(l * (cK K * L) * Real.sqrt pR * S)) * hsaa
      _ ≤ _ := mul_le_mul_of_nonneg_right (lB d1) hs.le
  have hk2 : Q.α * (2 * (cK K * L / δ)) ≤ l * (Q.φ₂ + B₀) := by
    rw [ek]
    have e : Q.α * (2 * (l * (cK K * L))) = l * (cK K * L) * (2 * Q.α) := by ring
    rw [e]; exact lB d2
  have h4 : ∀ j, Q.α * (G j).k₂ ≤ l * (Q.φ₂ + B₀) := fun j => hk2
  have h5 : ∑ j, (G j).k₁ / pR ≤ l * (Q.φ₂ + B₀) := by
    have e : ∑ j, (G j).k₁ / pR = cK K * L / δ * (∑ j, (β j + 3) / pR) := by
      rw [Finset.mul_sum]; refine sum_congr rfl fun j _ => ?_
      show cK K * L / δ * (β j + 3) / pR = _; ring
    rw [e, ek]
    have hav : ∑ j, (β j + 3) / pR ≤ S := (avg_le_rms hp (fun j => β j + 3)).trans hSβ
    exact (mul_le_mul_of_nonneg_left hav (mul_nonneg hl0 hcL)).trans (lB d3)
  have h6 : Real.sqrt Q.α * Real.sqrt (∑ j, (G j).k₂ ^ 2 / pR) ≤ l * (Q.φ₂ + B₀) := by
    have e : ∑ j, (G j).k₂ ^ 2 / pR = (2 * (cK K * L / δ)) ^ 2 := by
      show ∑ _j : κ, (2 * (cK K * L / δ)) ^ 2 / pR = _
      rw [sum_const, card_univ, nsmul_eq_mul, mul_div_cancel₀ _ hp.ne']
    rw [e, Real.sqrt_sq (by positivity), ek]
    have e' : Real.sqrt Q.α * (2 * (l * (cK K * L))) = l * (cK K * L) * (2 * Real.sqrt Q.α) := by ring
    rw [e']; exact lB d4
  obtain ⟨hg, hM⟩ := famR_hyps (ι := ι) Q G ha hb h1 h2 h3 h4 h5 h6
  have main := obs_mean2_s hs₁ H hc₀ hf0 hB ha hb
    (mhyps_wObs H ha hb (by linarith) (by linarith [le_mul_of_one_le_left hb0 hl1])) hg hM
  rw [scale_bound C Q c₀ Eb ha0 hb0 hl0 hc₀] at main
  simp only [rowObsF, fΦ_famR] at main
  have hcY : Continuous fun g => pR⁻¹ * ∑ j, φ j (rowL (Sum.inr j) (m.X (θs 0 g))) :=
    continuous_const.mul (continuous_finsetSum _ fun j _ => ((hL j).cont hL0 (hβ j)).comp
      ((rowL _).continuous.comp (continuous_X_s 0)))
  obtain ⟨hW1, hM1⟩ := W_int H hc₀ hf0 (s := s₁) hs₁
  obtain ⟨hW0, hM0⟩ := W_int H hc₀ hf0 (s := 0) ⟨le_rfl, zero_le_one⟩
  have he : 0 ≤ L * δ * (S + 2 * Real.sqrt Q.α) := by positivity
  have hmono : ∀ z : Sp, L * δ * (BβR β + 2 * Real.sqrt Q.α) * (1 + ‖z‖ / Q.s) ≤
      L * δ * (S + 2 * Real.sqrt Q.α) * (1 + ‖z‖ / Q.s) := fun z =>
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
      (by have := div_nonneg (norm_nonneg z) hs.le; linarith)
  refine (smooth_cmpW he (intg_famR G s₁) (intg_famR G 0) hcY.aestronglyMeasurable hW1 hW0 hM1 hM0
    (fun g => (avg_plipR Q hL0 hδ hδ1 hβ hL _).trans (hmono _))
    (fun g => (avg_plipR Q hL0 hδ hδ1 hβ hL _).trans (hmono _))).trans ?_
  have eE : l * EPLRS C Q K c₀ Eb hS0 hL0 / Q.s = EPLRS C Q K c₀ Eb hS0 hL0 / (δ * Q.s) := by
    rw [hl_def]; field_simp
  have main' : ∫ g, |pR⁻¹ * ∑ j, (G j).φ (rowL (Sum.inr j) (m.X (θs s₁ g))) -
      ∫ g, pR⁻¹ * ∑ j, (G j).φ (rowL (Sum.inr j) (m.X (θs 0 g))) ∂γ| ∂γ ≤
      l * EPLRS C Q K c₀ Eb hS0 hL0 / Q.s := main
  rw [eE] at main'
  show _ ≤ _
  linarith

/-- `rate_plip_RS_s` at `s = 1`. -/
theorem rate_plip_RS [Nonempty K] {m : Frozen.Model Sp N} {C : Coords m Λ} {Q : Consts ι κ}
    (H : MHyps C Q) {c₀ : ℝ} (hc₀ : 0 ≤ c₀) (hf0 : ‖m.gf 0‖ ≤ c₀ * Real.sqrt nR) {Eb : ℝ}
    (hB : ∀ s ∈ Set.Icc (0:ℝ) 1, ‖βv C s‖ + Q.s⁻¹ ≤ Eb * Q.s⁻¹)
    {φ : κ → EK → ℝ} {L : ℝ} (hL0 : 0 ≤ L) {β : κ → ℝ} (hβ : ∀ j, 0 ≤ β j)
    (hL : ∀ j, IsPLip (φ j) L (β j)) {S : ℝ} (hS0 : 0 ≤ S) (hSβ : BβR β ≤ S) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∫ g, |pR⁻¹ * ∑ j, φ j (rowL (Sum.inr j) (m.X (θs 1 g))) -
        ∫ g, pR⁻¹ * ∑ j, φ j (rowL (Sum.inr j) (m.X (θs 0 g))) ∂γ| ∂γ ≤
      2 * (L * δ * (S + 2 * Real.sqrt Q.α) * M4c C c₀) + EPLRS C Q K c₀ Eb hS0 hL0 / (δ * Q.s) :=
  rate_plip_RS_s ⟨zero_le_one, le_rfl⟩ H hc₀ hf0 hB hL0 hβ hL hS0 hSβ hδ hδ1

/-- **`thm:obs-w2`(iii), pseudo-Lipschitz case with `ξ`-dependence, `R`-rows** (quenched). -/
theorem rate_plip_R [Nonempty K] {m : Frozen.Model Sp N} {C : Coords m Λ} {Q : Consts ι κ}
    (H : MHyps C Q) {c₀ : ℝ} (hc₀ : 0 ≤ c₀) (hf0 : ‖m.gf 0‖ ≤ c₀ * Real.sqrt nR) {Eb : ℝ}
    (hB : ∀ s ∈ Set.Icc (0:ℝ) 1, ‖βv C s‖ + Q.s⁻¹ ≤ Eb * Q.s⁻¹)
    {φ : κ → EK → ℝ} {L : ℝ} (hL0 : 0 ≤ L) {β : κ → ℝ} (hβ : ∀ j, 0 ≤ β j)
    (hL : ∀ j, IsPLip (φ j) L (β j)) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∫ g, |pR⁻¹ * ∑ j, φ j (rowL (Sum.inr j) (m.X (θs 1 g))) -
        ∫ g, pR⁻¹ * ∑ j, φ j (rowL (Sum.inr j) (m.X (θs 0 g))) ∂γ| ∂γ ≤
      2 * (L * δ * (BβR β + 2 * Real.sqrt Q.α) * M4c C c₀) + EPLR C Q K c₀ Eb β hL0 / (δ * Q.s) :=
  rate_plip_RS H hc₀ hf0 hB hL0 hβ hL (BβR_nonneg β) le_rfl hδ hδ1

/-- **`O(n^{-1/4})`, `R`-rows**: `δ = n^{-1/4}` in `rate_plip_R`. -/
theorem rate_plip_R' [Nonempty K] {m : Frozen.Model Sp N} {C : Coords m Λ} {Q : Consts ι κ}
    (H : MHyps C Q) {c₀ : ℝ} (hc₀ : 0 ≤ c₀) (hf0 : ‖m.gf 0‖ ≤ c₀ * Real.sqrt nR) {Eb : ℝ}
    (hB : ∀ s ∈ Set.Icc (0:ℝ) 1, ‖βv C s‖ + Q.s⁻¹ ≤ Eb * Q.s⁻¹)
    {φ : κ → EK → ℝ} {L : ℝ} (hL0 : 0 ≤ L) {β : κ → ℝ} (hβ : ∀ j, 0 ≤ β j)
    (hL : ∀ j, IsPLip (φ j) L (β j)) :
    ∫ g, |pR⁻¹ * ∑ j, φ j (rowL (Sum.inr j) (m.X (θs 1 g))) -
        ∫ g, pR⁻¹ * ∑ j, φ j (rowL (Sum.inr j) (m.X (θs 0 g))) ∂γ| ∂γ ≤
      (2 * (L * (BβR β + 2 * Real.sqrt Q.α) * M4c C c₀) + EPLR C Q K c₀ Eb β hL0) /
        Real.sqrt Q.s := by
  have hs := Q.s_pos
  have hq : 0 < Real.sqrt Q.s := Real.sqrt_pos.2 hs
  have hq1 : 1 ≤ Real.sqrt Q.s := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt Q.s_one
  have hδ : 0 < (Real.sqrt Q.s)⁻¹ := inv_pos.2 hq
  have hδ1 : (Real.sqrt Q.s)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hq1
  refine (rate_plip_R H hc₀ hf0 hB hL0 hβ hL hδ hδ1).trans (le_of_eq ?_)
  have e : (Real.sqrt Q.s)⁻¹ * Q.s = Real.sqrt Q.s := by
    nth_rewrite 2 [← Real.mul_self_sqrt hs.le]; field_simp
  rw [e]; field_simp

end FrozenCGMT.Bridge
