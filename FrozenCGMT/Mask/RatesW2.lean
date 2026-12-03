/-
**`thm:obs-w2`(iii) for the MSR framework** (quenched rows): both rates, for per-row test functions `φ_i = φ(·, ξ_i)`.

* `obsC_transfer2`, `meanC`: transfer and mean error, with the observable's constants `φ₁, φ₂` taken from a second
  record `wObs Q a b`. The response and Gram deviations keep the model's record `Q`.
* `rate_famC_L`, `rate_famC_R`: `O(n^{-1/2})` for `C²` row functions with linearly growing gradient and Hessian.
* `rate_plipC_L`, `rate_plipC_R`: for pseudo-Lipschitz row functions, `2Lδ(S + 2)M + E/(δ√n)` for every `0 < δ ≤ 1`
  (`S + 2√α` for the `R`-rows). With `δ = n^{-1/4}` this is `O(n^{-1/4})`.

`M` bounds `E W⁴`. The conditions on the row functions and the smoothing lemmas are those of `W2/RatesFam`.
-/
import FrozenCGMT.Frozen.IncrS
import FrozenCGMT.Mask.Obs
import FrozenCGMT.W2.RatesFam

open Matrix Finset RealInnerProductSpace FrozenCGMT.Gauss MeasureTheory WithLp

set_option linter.unusedSectionVars false
set_option maxSynthPendingDepth 3

namespace FrozenCGMT.Mask

open FrozenCGMT.Bridge
open FrozenCGMT.Est (vn OpLe Consts)

variable {ι κ K : Type*} [Fintype ι] [Fintype κ] [Fintype K]
  [DecidableEq ι] [DecidableEq κ] [DecidableEq K]

local notation "Sp" => EuclideanSpace ℝ ((ι ⊕ κ) × K)
local notation "EK" => EuclideanSpace ℝ K
local notation "nR" => (Fintype.card ι : ℝ)
local notation "pR" => (Fintype.card κ : ℝ)

variable {N : ℕ} {Λ : Type*} [Fintype Λ] {A : Finset K}
variable {m : Frozen.Core (EuclideanSpace ℝ ((ι ⊕ κ) × K)) N}
variable {C : MCoords m A Λ} {Q : Consts ι κ}

local notation "γ" => gaussPi (N + 1)
local notation "θs" => Frozen.Core.thS

/-- The transfer constant with model record `Q` and observable record `Q'`. `V` bounds the variances. -/
noncomputable def KT2 (Q Q' : Consts ι κ) (K : Type*) [Fintype K] [DecidableEq K] (V M Eb : ℝ) : ℝ :=
  Est.Frozen.A1 (K := K) (Q := Q'.base) * M + Real.sqrt M *
    ((Est.Frozen.B1 (Q := Q'.base) + Est.Frozen.C1' (K := K) (Q := Q'.base)) * (Cvar Q K V * Eb))

/-- The constant of the mean error. `G` is `G0C`. -/
noncomputable def KM2 (Q Q' : Consts ι κ) (K : Type*) [Fintype K] [DecidableEq K] (G V M Eb : ℝ) : ℝ :=
  max (KT2 Q Q' K V M Eb) 0 + 2 * Real.sqrt ((4 * Q.α + G) * Q'.φ₁ ^ 2 * M)

/-- The variance bound of the model. -/
noncomputable def VC (C : MCoords m A Λ) (Q : Consts ι κ) (M : ℝ) : ℝ := (KΦC C Q + KΨC C Q) * M

lemma bhyps_wObs (H : BHyps C Q) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h1 : Q.φ₁ ≤ a) (h2 : Q.φ₂ ≤ b) :
    BHyps C (wObs Q a b ha hb) :=
  ⟨H.hκ, H.hT, H.hF, ⟨by have := H.hφ₁.1; show 2 ≤ a; linarith,
    by have := H.hφ₁.2; show 2 * Q.α ≤ a; linarith⟩,
    ⟨by have := H.hφ₂.1; show 2 ≤ b; linarith, by have := H.hφ₂.2; show 2 * Q.α ≤ b; linarith⟩, H.hπ₀⟩

/-- **Transfer of the mean, two records.** -/
theorem obsC_transfer2 {s₁ : ℝ} (hs₁ : s₁ ∈ Set.Icc (0:ℝ) 1) (H : BHyps C Q) (g4 : PolyGrowth (fun z : Sp => ‖m.D4 z‖))
    {M : ℝ} (hM : ∀ s ∈ Set.Ioo (0:ℝ) 1, ∫ g, Wt m (θs s g) ^ 4 ∂γ ≤ M)
    {Eb : ℝ} (hB : ∀ s ∈ Set.Ioo (0:ℝ) 1, ‖βC C s‖ + Q.s⁻¹ ≤ Eb * Q.s⁻¹)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) {o : Frozen.Obs (EuclideanSpace ℝ ((ι ⊕ κ) × K))}
    (O : CHyps C (wObs Q a b ha hb) 0 o) :
    |∫ g, o.Φ (m.X (θs s₁ g)) ∂γ - ∫ g, o.Φ (m.X (θs 0 g)) ∂γ| ≤
      KT2 Q (wObs Q a b ha hb) K (VC C Q M) M Eb / Q.s := by
  set Q' := wObs Q a b ha hb
  obtain ⟨a1, b1, c1, -, -, -⟩ := Est.Frozen.consts_nonneg (K := K) (Q := Q'.base)
  have hM0 : 0 ≤ M := (integral_nonneg fun g => by positivity).trans (hM (1 / 2) (by norm_num))
  have hV : 0 ≤ (KΦC C Q + KΨC C Q) * M :=
    mul_nonneg (add_nonneg (KΦC_nonneg C Q) (KΨC_nonneg C Q)) hM0
  have hCv : 0 ≤ Cvar Q K ((KΦC C Q + KΨC C Q) * M) := by unfold Cvar; positivity
  have hs := Q.s_pos
  refine m.O1_increment_s hs₁ o fun s hs' => ?_
  have h4 := hM s hs'
  have h3 : ∫ g, Wt m (θs s g) ^ 3 ∂γ ≤ M := by
    refine le_trans (integral_mono
      ((pg_Wt_s m s 3).integrable (continuous_Wt_s m s 3).aestronglyMeasurable)
      ((pg_Wt_s m s 4).integrable (continuous_Wt_s m s 4).aestronglyMeasurable) fun g => ?_) h4
    exact pow_le_pow_right₀ (one_le_Wt H _) (by norm_num)
  have hvar := varC_ent H g4 (Set.Ioo_subset_Icc_self hs') h4
  have e1 := boundC_O1 O s h3 h4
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
  have eQ : Q'.s = Q.s := rfl
  rw [eQ]
  unfold KT2 VC
  field_simp

/-- **The mean error, two records**: `E|Φ(x₁) − E Φ(x₀)| ≤ K/√n`. -/
theorem meanC {s₁ : ℝ} (hs₁ : s₁ ∈ Set.Icc (0:ℝ) 1) (H : BHyps C Q) (g4 : PolyGrowth (fun z : Sp => ‖m.D4 z‖)) {M : ℝ}
    (hM4 : ∀ s ∈ Set.Icc (0:ℝ) 1, ∫ g, Wt m (θs s g) ^ 4 ∂γ ≤ M) {Eb : ℝ}
    (hB : ∀ s ∈ Set.Ioo (0:ℝ) 1, ‖βC C s‖ + Q.s⁻¹ ≤ Eb * Q.s⁻¹)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (H' : BHyps C (wObs Q a b ha hb))
    {o : Frozen.Obs (EuclideanSpace ℝ ((ι ⊕ κ) × K))}
    (hg : ∀ z, vn (ofLp (o.gΦ z)) ≤ a * (Real.sqrt nR + vn (ofLp z)) / nR)
    (hM : ∀ z, Est.MBound (wObs Q a b ha hb) (mat (fderiv ℝ o.gΦ z)) (ofLp z)) :
    ∫ g, |o.Φ (m.X (θs s₁ g)) - ∫ g, o.Φ (m.X (θs 0 g)) ∂γ| ∂γ ≤
      KM2 Q (wObs Q a b ha hb) K (G0C C) (VC C Q M) M Eb / Q.s := by
  set Q' := wObs Q a b ha hb with hQ'
  have O : CHyps C Q' 0 o := ⟨H'.hκ, H'.hT, H'.hF, by simp, zero_hP (div_nonneg Q.hπ₀ (nR_pos Q).le),
    fun _ => hg _, fun _ => hM _⟩
  have hs1 := hs₁
  have hM0 : 0 ≤ M := (integral_nonneg fun g => by positivity).trans (hM4 s₁ hs1)
  have hc1 : Continuous fun g => o.Φ (m.X (θs s₁ g)) := (m.contDiff_FΦ o _ _).continuous
  refine mean_of_tail' (B := KΦC C Q' * M) (hc1.sub continuous_const).measurable.aemeasurable Q.s_pos
    (mul_nonneg (KΦC_nonneg C Q') hM0) fun t ht => ?_
  refine cheb_step (memLp_of_pg (m.contDiff_FΦ o _ _).continuous (m.pg_FΦ o _ _)) Q.s_pos ht
    (obsC_transfer2 hs₁ H g4 (fun s hs => hM4 s (Set.Ioo_subset_Icc_self hs)) hB ha hb O) ?_
  rw [Q.s_sq]
  obtain ⟨h1, h2⟩ := sqrt_s_le hs1
  refine (m.var_Φ o (Real.sqrt s₁) (Real.sqrt (1 - s₁))).trans ?_
  refine int_gradC m s₁ (f := fun c g => m.FΦd o (Real.sqrt s₁) (Real.sqrt (1 - s₁)) c g)
    (fun c => ((m.pg_FΦd o _ _ c).pow 2).integrable
      (((m.contDiff_FΦd o _ _ c).continuous.pow 2).aestronglyMeasurable)) (KΦC_nonneg C Q') (nR_pos Q)
    (fun g => ?_) (hM4 s₁ hs1)
  simp_rw [m.FΦd_eq o _ _, neg_sq]
  exact gradΦ_W O (Frozen.Core.th _ _ g) h1 h2

/-- The mean-error constant is linear in `(a, b)`. -/
lemma KM2_scale (Q : Consts ι κ) {a b l : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hl : 0 ≤ l) (G V M Eb : ℝ) :
    KM2 Q (wObs Q (l * a) (l * b) (mul_nonneg hl ha) (mul_nonneg hl hb)) K G V M Eb =
      l * KM2 Q (wObs Q a b ha hb) K G V M Eb := by
  have e1 : KT2 Q (wObs Q (l * a) (l * b) (mul_nonneg hl ha) (mul_nonneg hl hb)) K V M Eb =
      l * KT2 Q (wObs Q a b ha hb) K V M Eb := by
    simp only [KT2, Est.Frozen.A1, Est.Frozen.B1, Est.Frozen.C1', Est.Frozen.K1, Est.Frozen.K2,
      Est.Frozen.K3, Est.Frozen.K11, Est.Frozen.K12, Est.Frozen.K13, wObs, Est.Consts.β, Est.Consts.base, Est.Consts.atK]
    ring
  have e2 : (4 * Q.α + G) * (l * a) ^ 2 * M = l ^ 2 * ((4 * Q.α + G) * a ^ 2 * M) := by ring
  show max (KT2 Q _ K V M Eb) 0 + 2 * Real.sqrt ((4 * Q.α + G) * (l * a) ^ 2 * M) =
    l * (max (KT2 Q _ K V M Eb) 0 + 2 * Real.sqrt ((4 * Q.α + G) * a ^ 2 * M))
  rw [e1, e2, Real.sqrt_mul (sq_nonneg l), Real.sqrt_sq hl, ← mul_zero l, ← mul_max_of_nonneg _ _ hl, mul_zero]
  ring

lemma continuous_XC (m : Frozen.Core (EuclideanSpace ℝ ((ι ⊕ κ) × K)) N) (s : ℝ) :
    Continuous fun g => m.X (θs s g) :=
  m.contDiff_X.continuous.comp (Frozen.Core.continuous_th _ _)

/-- `E(1 + ‖x_s‖/√n) ≤ E W⁴`. -/
lemma W_intC (H : BHyps C Q) {M : ℝ} (hM4 : ∀ s ∈ Set.Icc (0:ℝ) 1, ∫ g, Wt m (θs s g) ^ 4 ∂γ ≤ M)
    {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) :
    Integrable (fun g => 1 + ‖m.X (θs s g)‖ / Q.s) γ ∧ ∫ g, (1 + ‖m.X (θs s g)‖ / Q.s) ∂γ ≤ M := by
  have hsp := Q.s_pos
  have hI4 : Integrable (fun g => Wt m (θs s g) ^ 4) γ :=
    (pg_Wt_s m s 4).integrable (continuous_Wt_s m s 4).aestronglyMeasurable
  have hle : ∀ g, 1 + ‖m.X (θs s g)‖ / Q.s ≤ Wt m (θs s g) ^ 4 := fun g => by
    have h0 : 0 ≤ ‖m.X (θs s g)‖ / Q.s := div_nonneg (norm_nonneg _) hsp.le
    have h1 : 1 + ‖m.X (θs s g)‖ / Q.s ≤ Wt m (θs s g) := by
      have hk : 1 ≤ m.κb (θs s g) ^ 5 := one_le_pow₀ (H.hκ _)
      have e : Wt m (θs s g) = m.κb (θs s g) ^ 5 * (1 + ‖m.X (θs s g)‖ / Q.s) := rfl
      rw [e]
      exact le_mul_of_one_le_left (by linarith) hk
    exact h1.trans (le_self_pow₀ (one_le_Wt H _) (by norm_num))
  have hc : Continuous fun g => 1 + ‖m.X (θs s g)‖ / Q.s :=
    continuous_const.add ((continuous_XC m s).norm.div_const _)
  have hI : Integrable (fun g => 1 + ‖m.X (θs s g)‖ / Q.s) γ :=
    Integrable.mono' hI4 hc.aestronglyMeasurable (Filter.Eventually.of_forall fun g => by
      have h0 : 0 ≤ ‖m.X (θs s g)‖ / Q.s := div_nonneg (norm_nonneg _) hsp.le
      rw [Real.norm_eq_abs, abs_of_nonneg (by linarith)]; exact hle g)
  exact ⟨hI, (integral_mono hI hI4 hle).trans (hM4 s hs)⟩

lemma intg_famC (G : ι → RowFn2 K) (s : ℝ) :
    Integrable (fun g => nR⁻¹ * ∑ i, (G i).φ (rowL (Sum.inl i) (m.X (θs s g)))) γ := by
  have := (memLp_of_pg (m.contDiff_FΦ (rowObsF (famL (κ := κ) G) (wL (ι := ι) (κ := κ))) (Real.sqrt s)
    (Real.sqrt (1 - s))).continuous (m.pg_FΦ _ _ _)).integrable one_le_two
  refine this.congr (Filter.Eventually.of_forall fun g => ?_)
  simp only [Frozen.Core.FΦ, rowObsF, fΦ_famL]; rfl

lemma intg_famRC (G : κ → RowFn2 K) (s : ℝ) :
    Integrable (fun g => pR⁻¹ * ∑ i, (G i).φ (rowL (Sum.inr i) (m.X (θs s g)))) γ := by
  have := (memLp_of_pg (m.contDiff_FΦ (rowObsF (famR (ι := ι) G) (wR (ι := ι) (κ := κ))) (Real.sqrt s)
    (Real.sqrt (1 - s))).continuous (m.pg_FΦ _ _ _)).integrable one_le_two
  refine this.congr (Filter.Eventually.of_forall fun g => ?_)
  simp only [Frozen.Core.FΦ, rowObsF, fΦ_famR]; rfl

/-- The constant of the rate, as a function of scalars: `G` is `G0C` and `V` is `VC`. -/
noncomputable def EFam2 (Q : Consts ι κ) (K : Type*) [Fintype K] [DecidableEq K] (G V M Eb : ℝ) {a b : ℝ}
    (hA : 0 ≤ a) (hB : 0 ≤ b) : ℝ :=
  KM2 Q (wObs Q (Q.φ₁ + a) (Q.φ₂ + b) (add_nonneg Q.hφ₁ hA) (add_nonneg Q.hφ₂ hB)) K G V M Eb

/-- The constant of the first rate. -/
noncomputable def EFamC (C : MCoords m A Λ) (Q : Consts ι κ) (M Eb : ℝ) {a b : ℝ} (hA : 0 ≤ a) (hB : 0 ≤ b) : ℝ :=
  EFam2 Q K (G0C C) (VC C Q M) M Eb hA hB

/-- The constant of the pseudo-Lipschitz rate, `L`-rows. -/
noncomputable def EPLC (C : MCoords m A Λ) (Q : Consts ι κ) (M Eb : ℝ) {S L : ℝ} (hS : 0 ≤ S) (hL0 : 0 ≤ L) : ℝ :=
  EFamC C Q M Eb (a := Real.sqrt 2 * L * (S + 2)) (b := cK K * L * (S + 2))
    (by positivity) (by have := cK_nonneg (K := K); positivity)

/-- The constant of the pseudo-Lipschitz rate, `R`-rows. -/
noncomputable def EPLRC (C : MCoords m A Λ) (Q : Consts ι κ) (M Eb : ℝ) {S L : ℝ} (hS : 0 ≤ S) (hL0 : 0 ≤ L) : ℝ :=
  EFamC C Q M Eb (a := Real.sqrt 2 * L * ((Real.sqrt Q.α + Q.α) * (S + 2)))
    (b := cK K * L * ((1 + Real.sqrt Q.α + Q.α) * (S + 2)))
    (by have := Q.hα; positivity) (by have := cK_nonneg (K := K); have := Q.hα; positivity)

/-- **`thm:obs-w2`(iii), first case, `L`-rows** (quenched). -/
theorem rate_famC_L {s₁ : ℝ} (hs₁ : s₁ ∈ Set.Icc (0:ℝ) 1) [Nonempty K]
    (H : BHyps C Q) (g4 : PolyGrowth (fun z : Sp => ‖m.D4 z‖)) {M : ℝ}
    (hM4 : ∀ s ∈ Set.Icc (0:ℝ) 1, ∫ g, Wt m (θs s g) ^ 4 ∂γ ≤ M) {Eb : ℝ}
    (hB : ∀ s ∈ Set.Ioo (0:ℝ) 1, ‖βC C s‖ + Q.s⁻¹ ≤ Eb * Q.s⁻¹)
    (G : ι → RowFn2 K) {A B : ℝ} (hA : 0 ≤ A) (hB0 : 0 ≤ B)
    (h1 : Real.sqrt 2 * Real.sqrt (∑ i, (G i).g₁ ^ 2 / nR) ≤ A)
    (h2 : ∀ i, Real.sqrt 2 * (G i).g₂ ≤ A) (h3 : ∀ i, (G i).k₁ ≤ B * Q.s) (h4 : ∀ i, (G i).k₂ ≤ B)
    (h5 : ∑ i, (G i).k₁ / nR ≤ B) (h6 : Real.sqrt (∑ i, (G i).k₂ ^ 2 / nR) ≤ B) :
    ∫ g, |nR⁻¹ * ∑ i, (G i).φ (rowL (Sum.inl i) (m.X (θs s₁ g))) -
        ∫ g, nR⁻¹ * ∑ i, (G i).φ (rowL (Sum.inl i) (m.X (θs 0 g))) ∂γ| ∂γ ≤
      EFamC C Q M Eb hA hB0 / Q.s := by
  have hφ1 := Q.hφ₁; have hφ2 := Q.hφ₂; have hs := Q.s_pos
  have ha : 0 ≤ Q.φ₁ + A := by positivity
  have hb : 0 ≤ Q.φ₂ + B := by positivity
  obtain ⟨hg, hM⟩ := famL_hyps (κ := κ) Q G ha hb (by linarith) (fun i => by linarith [h2 i])
    (fun i => (h3 i).trans (by nlinarith)) (fun i => by linarith [h4 i]) (by linarith) (by linarith)
  have main := meanC hs₁ H g4 hM4 hB ha hb (bhyps_wObs H ha hb (by linarith) (by linarith)) hg hM
  simp only [rowObsF, fΦ_famL] at main
  exact main

/-- **`thm:obs-w2`(iii), pseudo-Lipschitz case, `L`-rows**, for any `S ≥ B_β` (quenched). -/
theorem rate_plipC_L {s₁ : ℝ} (hs₁ : s₁ ∈ Set.Icc (0:ℝ) 1) [Nonempty K]
    (H : BHyps C Q) (g4 : PolyGrowth (fun z : Sp => ‖m.D4 z‖)) {M : ℝ}
    (hM4 : ∀ s ∈ Set.Icc (0:ℝ) 1, ∫ g, Wt m (θs s g) ^ 4 ∂γ ≤ M) {Eb : ℝ}
    (hB : ∀ s ∈ Set.Ioo (0:ℝ) 1, ‖βC C s‖ + Q.s⁻¹ ≤ Eb * Q.s⁻¹)
    {φ : ι → EK → ℝ} {L : ℝ} (hL0 : 0 ≤ L) {β : ι → ℝ} (hβ : ∀ i, 0 ≤ β i)
    (hL : ∀ i, IsPLip (φ i) L (β i)) {S : ℝ} (hS0 : 0 ≤ S) (hSβ : Bβ β ≤ S) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∫ g, |nR⁻¹ * ∑ i, φ i (rowL (Sum.inl i) (m.X (θs s₁ g))) -
        ∫ g, nR⁻¹ * ∑ i, φ i (rowL (Sum.inl i) (m.X (θs 0 g))) ∂γ| ∂γ ≤
      2 * (L * δ * (S + 2) * M) + EPLC C Q M Eb hS0 hL0 / (δ * Q.s) := by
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
  have main := meanC hs₁ H g4 hM4 hB ha hb
    (bhyps_wObs H ha hb (by have : 0 ≤ A₀ := by simp only [A₀]; positivity
                            linarith)
      (by have : 0 ≤ B₀ := by simp only [B₀]; positivity
          linarith)) hg hM
  rw [KM2_scale Q ha0 hb0 hl0] at main
  simp only [rowObsF, fΦ_famL] at main
  have hcY : Continuous fun g => nR⁻¹ * ∑ i, φ i (rowL (Sum.inl i) (m.X (θs 0 g))) :=
    continuous_const.mul (continuous_finsetSum _ fun i _ => ((hL i).cont hL0 (hβ i)).comp
      ((rowL _).continuous.comp (continuous_XC m 0)))
  obtain ⟨hW1, hM1⟩ := W_intC H hM4 (s := s₁) hs₁
  obtain ⟨hW0, hM0⟩ := W_intC H hM4 (s := 0) ⟨le_rfl, zero_le_one⟩
  have he : 0 ≤ L * δ * (S + 2) := by positivity
  have hmono : ∀ z : Sp, L * δ * (Bβ β + 2) * (1 + ‖z‖ / Q.s) ≤ L * δ * (S + 2) * (1 + ‖z‖ / Q.s) := fun z =>
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
      (by have := div_nonneg (norm_nonneg z) hs.le; linarith)
  refine (smooth_cmpW he (intg_famC (m := m) G s₁) (intg_famC (m := m) G 0) hcY.aestronglyMeasurable hW1 hW0 hM1 hM0
    (fun g => (avg_plip Q hL0 hδ hδ1 hβ hL _).trans (hmono _)) (fun g => (avg_plip Q hL0 hδ hδ1 hβ hL _).trans (hmono _))).trans ?_
  have eE : l * EPLC C Q M Eb hS0 hL0 / Q.s = EPLC C Q M Eb hS0 hL0 / (δ * Q.s) := by
    rw [hl_def]; field_simp
  have main' : ∫ g, |nR⁻¹ * ∑ i, (G i).φ (rowL (Sum.inl i) (m.X (θs s₁ g))) -
      ∫ g, nR⁻¹ * ∑ i, (G i).φ (rowL (Sum.inl i) (m.X (θs 0 g))) ∂γ| ∂γ ≤
      l * EPLC C Q M Eb hS0 hL0 / Q.s := main
  rw [eE] at main'
  show _ ≤ _
  linarith

/-- **`thm:obs-w2`(iii), first case, `R`-rows** (quenched). -/
theorem rate_famC_R {s₁ : ℝ} (hs₁ : s₁ ∈ Set.Icc (0:ℝ) 1) [Nonempty K]
    (H : BHyps C Q) (g4 : PolyGrowth (fun z : Sp => ‖m.D4 z‖)) {M : ℝ}
    (hM4 : ∀ s ∈ Set.Icc (0:ℝ) 1, ∫ g, Wt m (θs s g) ^ 4 ∂γ ≤ M) {Eb : ℝ}
    (hB : ∀ s ∈ Set.Ioo (0:ℝ) 1, ‖βC C s‖ + Q.s⁻¹ ≤ Eb * Q.s⁻¹)
    (G : κ → RowFn2 K) {A B : ℝ} (hA : 0 ≤ A) (hB0 : 0 ≤ B)
    (h1 : Real.sqrt 2 * Real.sqrt Q.α * Real.sqrt (∑ j, (G j).g₁ ^ 2 / pR) ≤ A)
    (h2 : ∀ j, Real.sqrt 2 * (Q.α * (G j).g₂) ≤ A) (h3 : ∀ j, Q.α * (G j).k₁ ≤ B * Q.s)
    (h4 : ∀ j, Q.α * (G j).k₂ ≤ B) (h5 : ∑ j, (G j).k₁ / pR ≤ B)
    (h6 : Real.sqrt Q.α * Real.sqrt (∑ j, (G j).k₂ ^ 2 / pR) ≤ B) :
    ∫ g, |pR⁻¹ * ∑ j, (G j).φ (rowL (Sum.inr j) (m.X (θs s₁ g))) -
        ∫ g, pR⁻¹ * ∑ j, (G j).φ (rowL (Sum.inr j) (m.X (θs 0 g))) ∂γ| ∂γ ≤
      EFamC C Q M Eb hA hB0 / Q.s := by
  have hφ1 := Q.hφ₁; have hφ2 := Q.hφ₂; have hs := Q.s_pos
  have ha : 0 ≤ Q.φ₁ + A := by positivity
  have hb : 0 ≤ Q.φ₂ + B := by positivity
  obtain ⟨hg, hM⟩ := famR_hyps (ι := ι) Q G ha hb (by linarith) (fun j => by linarith [h2 j])
    (fun j => (h3 j).trans (by nlinarith)) (fun j => by linarith [h4 j]) (by linarith) (by linarith)
  have main := meanC hs₁ H g4 hM4 hB ha hb (bhyps_wObs H ha hb (by linarith) (by linarith)) hg hM
  simp only [rowObsF, fΦ_famR] at main
  exact main

/-- **`thm:obs-w2`(iii), pseudo-Lipschitz case, `R`-rows**, for any `S ≥ B_β` (quenched). -/
theorem rate_plipC_R {s₁ : ℝ} (hs₁ : s₁ ∈ Set.Icc (0:ℝ) 1) [Nonempty K]
    (H : BHyps C Q) (g4 : PolyGrowth (fun z : Sp => ‖m.D4 z‖)) {M : ℝ}
    (hM4 : ∀ s ∈ Set.Icc (0:ℝ) 1, ∫ g, Wt m (θs s g) ^ 4 ∂γ ≤ M) {Eb : ℝ}
    (hB : ∀ s ∈ Set.Ioo (0:ℝ) 1, ‖βC C s‖ + Q.s⁻¹ ≤ Eb * Q.s⁻¹)
    {φ : κ → EK → ℝ} {L : ℝ} (hL0 : 0 ≤ L) {β : κ → ℝ} (hβ : ∀ j, 0 ≤ β j)
    (hL : ∀ j, IsPLip (φ j) L (β j)) {S : ℝ} (hS0 : 0 ≤ S) (hSβ : BβR β ≤ S) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∫ g, |pR⁻¹ * ∑ j, φ j (rowL (Sum.inr j) (m.X (θs s₁ g))) -
        ∫ g, pR⁻¹ * ∑ j, φ j (rowL (Sum.inr j) (m.X (θs 0 g))) ∂γ| ∂γ ≤
      2 * (L * δ * (S + 2 * Real.sqrt Q.α) * M) + EPLRC C Q M Eb hS0 hL0 / (δ * Q.s) := by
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
  have main := meanC hs₁ H g4 hM4 hB ha hb
    (bhyps_wObs H ha hb (by linarith) (by linarith [le_mul_of_one_le_left hb0 hl1])) hg hM
  rw [KM2_scale Q ha0 hb0 hl0] at main
  simp only [rowObsF, fΦ_famR] at main
  have hcY : Continuous fun g => pR⁻¹ * ∑ j, φ j (rowL (Sum.inr j) (m.X (θs 0 g))) :=
    continuous_const.mul (continuous_finsetSum _ fun j _ => ((hL j).cont hL0 (hβ j)).comp
      ((rowL _).continuous.comp (continuous_XC m 0)))
  obtain ⟨hW1, hM1⟩ := W_intC H hM4 (s := s₁) hs₁
  obtain ⟨hW0, hM0⟩ := W_intC H hM4 (s := 0) ⟨le_rfl, zero_le_one⟩
  have he : 0 ≤ L * δ * (S + 2 * Real.sqrt Q.α) := by positivity
  have hmono : ∀ z : Sp, L * δ * (BβR β + 2 * Real.sqrt Q.α) * (1 + ‖z‖ / Q.s) ≤
      L * δ * (S + 2 * Real.sqrt Q.α) * (1 + ‖z‖ / Q.s) := fun z =>
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
      (by have := div_nonneg (norm_nonneg z) hs.le; linarith)
  refine (smooth_cmpW he (intg_famRC (m := m) G s₁) (intg_famRC (m := m) G 0) hcY.aestronglyMeasurable hW1 hW0 hM1 hM0
    (fun g => (avg_plipR Q hL0 hδ hδ1 hβ hL _).trans (hmono _))
    (fun g => (avg_plipR Q hL0 hδ hδ1 hβ hL _).trans (hmono _))).trans ?_
  have eE : l * EPLRC C Q M Eb hS0 hL0 / Q.s = EPLRC C Q M Eb hS0 hL0 / (δ * Q.s) := by
    rw [hl_def]; field_simp
  have main' : ∫ g, |pR⁻¹ * ∑ j, (G j).φ (rowL (Sum.inr j) (m.X (θs s₁ g))) -
      ∫ g, pR⁻¹ * ∑ j, (G j).φ (rowL (Sum.inr j) (m.X (θs 0 g))) ∂γ| ∂γ ≤
      l * EPLRC C Q M Eb hS0 hL0 / Q.s := main
  rw [eE] at main'
  show _ ≤ _
  linarith

end FrozenCGMT.Mask
