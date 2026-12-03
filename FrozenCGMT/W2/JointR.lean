/-
**Weighted row laws for the `R`-rows: test functions of `(ρ_j, ς_j)` jointly.** The argument of `W2/Joint` with the
weights `b(ς_j)/p` on the `R`-rows, `joint_rowlaw_R`'s ingredients (`avg_prob_R`, `add_R_le`) and the noise covariance
`αQ_L`.
-/
import FrozenCGMT.W2.Joint
import FrozenCGMT.W2.AsympR

open Matrix Finset RealInnerProductSpace FrozenCGMT.Gauss MeasureTheory WithLp ProbabilityTheory

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxSynthPendingDepth 3

namespace FrozenCGMT.Bridge

open FrozenCGMT.Est (bd vn OpLe Consts)

variable {ι κ K : Type*} [Fintype ι] [Fintype κ] [Fintype K]
  [DecidableEq ι] [DecidableEq κ] [DecidableEq K]

local notation "Sp" => EuclideanSpace ℝ ((ι ⊕ κ) × K)
local notation "nR" => (Fintype.card ι : ℝ)
local notation "pR" => (Fintype.card κ : ℝ)

variable {N : ℕ} {Λ : Type*} [Fintype Λ]

local notation "γ" => gaussPi (N + 1)
local notation "θs" => Frozen.Core.thS

/-- Weights `b_j/p` on the `R`-rows. -/
noncomputable def wRb (b : κ → ℝ) : ι ⊕ κ → ℝ := Sum.elim (fun _ => 0) (fun j => pR⁻¹ * b j)

lemma rΦ_wRb (F : RowFn K) (b : κ → ℝ) (z : Sp) :
    rΦ F (wRb (ι := ι) b) z = pR⁻¹ * ∑ j, b j * F.φ (rowL (Sum.inr j) z) := by
  simp [rΦ, wRb, Fintype.sum_sum_type, Finset.mul_sum, mul_assoc]

/-- **Weighted `cor:rowlaw`, `R`-rows, quenched.** -/
theorem rowlaw_REw [Nonempty K] {m : Frozen.Model Sp N} {C : Coords m Λ} {Q : Consts ι κ}
    (H : MHyps C Q) {c₀ : ℝ} (hc₀ : 0 ≤ c₀) (hf0 : ‖m.gf 0‖ ≤ c₀ * Real.sqrt nR) {Eb : ℝ}
    (hB : ∀ s ∈ Set.Icc (0:ℝ) 1, ‖βv C s‖ + Q.s⁻¹ ≤ Eb * Q.s⁻¹)
    (F : RowFn K) (hF1 : Real.sqrt 2 * Real.sqrt Q.α * F.h₁ ≤ Q.φ₁)
    (hF2 : Real.sqrt 2 * Q.α * F.h₂ ≤ Q.φ₁) (hF3 : Q.α * F.h₂ ≤ Q.φ₂)
    (b : κ → ℝ) (hb0 : ∀ j, 0 ≤ b j) (hb1 : ∀ j, b j ≤ 1) {t : ℝ} (ht : 0 < t) :
    γ {g | (KOE C Q K c₀ Eb + t) / Q.s ≤
        |pR⁻¹ * ∑ j, b j * F.φ (rowL (Sum.inr j) (m.X (θs 1 g))) -
          ∫ g, pR⁻¹ * ∑ j, b j * F.φ (rowL (Sum.inr j) (m.X (θs 0 g))) ∂γ|} ≤
      ENNReal.ofReal (KΦ C Q * M4c C c₀ / t ^ 2) := by
  have hn := nR_pos Q
  have hp := pR_pos Q
  have hα := Q.hα
  have hw : ∀ r, 0 ≤ wRb (ι := ι) b r := fun r => by
    rcases r with i | j
    · simp [wRb]
    · simp only [wRb, Sum.elim_inr]; exact mul_nonneg (by positivity) (hb0 j)
  have hwm : ∀ r, wRb (ι := ι) b r ≤ pR⁻¹ := fun r => by
    rcases r with i | j
    · simp [wRb]
    · simp only [wRb, Sum.elim_inr]
      calc pR⁻¹ * b j ≤ pR⁻¹ * 1 := mul_le_mul_of_nonneg_left (hb1 j) (by positivity)
        _ = pR⁻¹ := mul_one _
  have hS : ∑ r, wRb (ι := ι) b r ^ 2 ≤ pR⁻¹ := by
    simp only [wRb, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sum_const_zero, zero_add]
    calc ∑ j, (pR⁻¹ * b j) ^ 2 ≤ ∑ _j : κ, (pR⁻¹) ^ 2 := sum_le_sum fun j _ => by
          rw [mul_pow]
          calc pR⁻¹ ^ 2 * b j ^ 2 ≤ pR⁻¹ ^ 2 * 1 :=
                mul_le_mul_of_nonneg_left (by nlinarith [hb0 j, hb1 j]) (by positivity)
            _ = _ := mul_one _
      _ = pR⁻¹ := by rw [sum_const, card_univ, nsmul_eq_mul]; field_simp
  have h1 := F.h₁_nonneg; have h2 := F.h₂_nonneg
  have hpi : pR⁻¹ = Q.α / nR := pinv_eq Q
  have hsp : Real.sqrt pR⁻¹ = Real.sqrt Q.α * Real.sqrt nR / nR := by
    rw [hpi, Real.sqrt_div hα.le, div_eq_mul_inv, ← Real.sqrt_inv, Real.sqrt_inv, sqrt_inv_eq hn]
    ring
  have hS' : Real.sqrt (∑ r, wRb (ι := ι) b r ^ 2) ≤ Real.sqrt Q.α * Real.sqrt nR / nR := by
    rw [← hsp]; exact Real.sqrt_le_sqrt hS
  have hg : ∀ z, vn (ofLp ((rowObs F (wRb (ι := ι) b)).gΦ z)) ≤
      Q.φ₁ * (Real.sqrt nR + vn (ofLp z)) / nR := by
    intro z
    rw [vn_ofLp, vn_ofLp]
    refine (rowObs_hg hw (by positivity) hwm z).trans ?_
    rw [hpi]
    have hz := norm_nonneg z
    have hsn := Real.sqrt_nonneg nR
    calc Real.sqrt 2 * (F.h₁ * Real.sqrt (∑ r, wRb (ι := ι) b r ^ 2) + F.h₂ * (Q.α / nR) * ‖z‖) ≤
          Real.sqrt 2 * (F.h₁ * (Real.sqrt Q.α * Real.sqrt nR / nR) + F.h₂ * (Q.α / nR) * ‖z‖) := by
          gcongr
      _ = (Real.sqrt 2 * Real.sqrt Q.α * F.h₁ * Real.sqrt nR + Real.sqrt 2 * Q.α * F.h₂ * ‖z‖) / nR := by
          field_simp
      _ ≤ (Q.φ₁ * Real.sqrt nR + Q.φ₁ * ‖z‖) / nR := by gcongr
      _ = _ := by ring
  have hM : ∀ z, OpLe (mat (fderiv ℝ (rowObs F (wRb (ι := ι) b)).gΦ z)) (Q.φ₂ / nR) := fun z =>
    opLe_mat ((rowObs_hM hw (by positivity) hwm z).trans (by
      rw [hpi, div_mul_eq_mul_div, mul_comm]
      exact div_le_div_of_nonneg_right (by linarith) hn.le))
  have := obs_fluctE H hc₀ hf0 hB hg hM ht
  simpa only [rowObs, rΦ_wRb] using this

lemma E_rows_wR {m : Frozen.Model Sp N} {C : Coords m Λ} (R : RowSep C) (F : RowFn K) (b : κ → ℝ) :
    ∫ g, pR⁻¹ * ∑ j, b j * F.φ (rowL (Sum.inr j) (m.X (θs 0 g))) ∂γ =
      pR⁻¹ * ∑ j, b j * ∫ g, F.φ (xr R (Sum.inr j) g) ∂γ := by
  simp_rw [rowL_X R _ (thS0_fst _)]
  rw [integral_const_mul, integral_finsetSum _ fun j _ =>
    (int_X_comp (R.rowModel (Sum.inr j)) F.pg_φ (continuous_rowFn F) ⟨le_rfl, zero_le_one⟩).const_mul _]
  congr 1
  exact sum_congr rfl fun j _ => integral_const_mul _ _

variable {ΞL ΞR : Type*} [TopologicalSpace ΞL] [TopologicalSpace ΞR] [MeasurableSpace ΞL] [MeasurableSpace ΞR]

theorem iid_rowlaw_Rw [Nonempty K] {m : Frozen.Model Sp N} {C : Coords m Λ} {Q : Consts ι κ}
    (H : MHyps C Q) {R : RowSep C} {FL : RowSide ΞL K} {FR : RowSide ΞR K} {ξ : ι → ΞL} {ς : κ → ΞR}
    {PL : Measure ΞL} {PR : Measure ΞR} (RI : RowInputs R FL FR ξ ς) (fp : PopFP C Q FL FR PL PR)
    {c₀ : ℝ} (hc₀ : 0 ≤ c₀) (hg0 : ∑ i, ‖FL.g (ξ i) 0‖ ^ 2 + ∑ j, ‖FR.g (ς j) 0‖ ^ 2 ≤ c₀ ^ 2 * nR)
    {d : ℝ} (hd : 0 ≤ d) (hL : GoodL C Q FL PL d ξ) (hR : GoodR C Q FR PR d ς)
    (φ : RowFn K) (hF1 : Real.sqrt 2 * Real.sqrt Q.α * φ.h₁ ≤ Q.φ₁)
    (hF2 : Real.sqrt 2 * Q.α * φ.h₂ ≤ Q.φ₁) (hF3 : Q.α * φ.h₂ ≤ Q.φ₂)
    (bf : ΞR → ℝ) (hb0 : ∀ x, 0 ≤ bf x) (hb1 : ∀ x, bf x ≤ 1) {d' : ℝ}
    (hφ : |pR⁻¹ * ∑ j, bf (ς j) * Φbar FR (Q.α • C.QL) φ (ς j) -
      ∫ x, bf x * Φbar FR (Q.α • C.QL) φ x ∂PR| ≤ d' * Q.s⁻¹)
    {t : ℝ} (ht : 0 < t) :
    γ {g | (KOE C Q K c₀ ((1 + d) * Real.exp (Kbc C Q K c₀)) + t + d') / Q.s ≤
        |pR⁻¹ * ∑ j, bf (ς j) * φ.φ (rowL (Sum.inr j) (m.X (θs 1 g))) -
          ∫ x, bf x * Φbar FR (Q.α • C.QL) φ x ∂PR|} ≤
      ENNReal.ofReal (KΦ C Q * M4c C c₀ / t ^ 2) := by
  have h := rowlaw_REw H hc₀ (gf0_of_rows Q RI hc₀ hg0)
    (hB_of_start H hc₀ (gf0_of_rows Q RI hc₀ hg0) hd (beta0_le RI fp hd hL hR)) φ hF1 hF2 hF3
    (fun j => bf (ς j)) (fun j => hb0 _) (fun j => hb1 _) ht
  have e := E_rows_wR R φ (fun j => bf (ς j))
  have e2 : ∀ j, ∫ g, φ.φ (xr R (Sum.inr j) g) ∂γ = Φbar FR (Q.α • C.QL) φ (ς j) := fun j => by
    simp_rw [xr_R RI]
    refine (int_rowNoise (Φ := fun x z => φ.φ (FR.sol x z)) (cont_solφ FR φ) (ς j) _).trans ?_
    rw [noiseCov_R C, np_ratio Q]; rfl
  simp_rw [e2] at e
  rw [e] at h
  have hs := Q.s_pos
  refine (measure_mono fun g hg => ?_).trans h
  simp only [Set.mem_ofPred_eq] at hg ⊢
  have := abs_sub_le (pR⁻¹ * ∑ j, bf (ς j) * φ.φ (rowL (Sum.inr j) (m.X (θs 1 g))))
    (pR⁻¹ * ∑ j, bf (ς j) * Φbar FR (Q.α • C.QL) φ (ς j)) (∫ x, bf x * Φbar FR (Q.α • C.QL) φ x ∂PR)
  rw [add_div] at hg
  rw [div_eq_mul_inv] at hg ⊢
  rw [div_eq_mul_inv] at hg
  nlinarith

section JointWR

variable [OpensMeasurableSpace ΞL] [OpensMeasurableSpace ΞR] [SecondCountableTopology ΞL] [SecondCountableTopology ΞR]
  {Q : Consts ι κ} {FL : RowSide ΞL K} {FR : RowSide ΞR K}

local notation "W" => (ι → ΞL) × (κ → ΞR)

theorem joint_rowlaw_Rw [Nonempty K] [Nonempty ι] [Nonempty κ] (F : IIDFam Q FL FR Λ N)
    (PL : Measure ΞL) (PR : Measure ΞR) [IsProbabilityMeasure PL] [IsProbabilityMeasure PR]
    (fp : PopFP F.C₀ Q FL FR PL PR)
    (hg4L : Integrable (fun ξ => ‖FL.g ξ 0‖ ^ 4) PL) (hg4R : Integrable (fun ς => ‖FR.g ς 0‖ ^ 4) PR)
    {d cL cR d' : ℝ} (hd : 0 < d) (hcL : 0 < cL) (hcR : 0 < cR) (hd' : 0 < d')
    (φ : RowFn K) (hF1 : Real.sqrt 2 * Real.sqrt Q.α * φ.h₁ ≤ Q.φ₁)
    (hF2 : Real.sqrt 2 * Q.α * φ.h₂ ≤ Q.φ₁) (hF3 : Q.α * φ.h₂ ≤ Q.φ₂) {bf : ΞR → ℝ} (hbm : Measurable bf)
    (hb0 : ∀ x, 0 ≤ bf x) (hb1 : ∀ x, bf x ≤ 1) {t : ℝ} (ht : 0 < t) :
    (((Measure.pi fun _ : ι => PL).prod (Measure.pi fun _ : κ => PR)).prod γ)
      {p | (KOE F.C₀ Q K (Real.sqrt (cL ^ 2 + cR ^ 2 / Q.α))
          ((1 + d) * Real.exp (Kbc F.C₀ Q K (Real.sqrt (cL ^ 2 + cR ^ 2 / Q.α)))) + t + d') / Q.s ≤
        |pR⁻¹ * ∑ j, bf (p.1.2 j) * φ.φ (rowL (Sum.inr j) ((F.m p.1).X (θs 1 p.2))) -
          ∫ x, bf x * Φbar FR (Q.α • F.C₀.QL) φ x ∂PR|} ≤
      (err0 F PL PR d cL cR +
        ENNReal.ofReal (Q.α * variance (fun x => bf x * Φbar FR (Q.α • F.C₀.QL) φ x) PR / d' ^ 2)) +
      ENNReal.ofReal (KΦ F.C₀ Q * M4c F.C₀ (Real.sqrt (cL ^ 2 + cR ^ 2 / Q.α)) / t ^ 2) := by
  have hc₀ : 0 ≤ Real.sqrt (cL ^ 2 + cR ^ 2 / Q.α) := Real.sqrt_nonneg _
  have hX : Continuous fun p : W × (Fin (N + 1) → ℝ) => (F.m p.1).X (θs 1 p.2) :=
    F.continuous_X.comp (continuous_fst.prodMk ((continuous_thS 1).comp continuous_snd))
  have hmeas : Measurable fun p : W × (Fin (N + 1) → ℝ) =>
      pR⁻¹ * ∑ j, bf (p.1.2 j) * φ.φ (rowL (Sum.inr j) ((F.m p.1).X (θs 1 p.2))) :=
    (Finset.measurable_sum _ fun j _ => (hbm.comp ((measurable_pi_apply j).comp measurable_fst.snd)).mul
      ((continuous_rowFn φ).comp ((rowL _).continuous.comp hX)).measurable).const_mul _
  have hA : MeasurableSet {p : W × (Fin (N + 1) → ℝ) | (KOE F.C₀ Q K (Real.sqrt (cL ^ 2 + cR ^ 2 / Q.α))
      ((1 + d) * Real.exp (Kbc F.C₀ Q K (Real.sqrt (cL ^ 2 + cR ^ 2 / Q.α)))) + t + d') / Q.s ≤
        |pR⁻¹ * ∑ j, bf (p.1.2 j) * φ.φ (rowL (Sum.inr j) ((F.m p.1).X (θs 1 p.2))) -
          ∫ x, bf x * Φbar FR (Q.α • F.C₀.QL) φ x ∂PR|} :=
    measurableSet_le measurable_const (hmeas.sub measurable_const).abs
  set qφ : (κ → ΞR) → Prop := fun ς =>
    |pR⁻¹ * ∑ j, bf (ς j) * Φbar FR (Q.α • F.C₀.QL) φ (ς j) -
      ∫ x, bf x * Φbar FR (Q.α • F.C₀.QL) φ x ∂PR| ≤ d' * Q.s⁻¹
  refine (prod_le_of_sections _ _ hA {w | w ∈ good0 F PL PR d cL cR ∧ qφ w.2} fun w hw => ?_).trans
    (add_le_add ((add_R_le _ _ _ qφ).trans (add_le_add (bad_first F PL PR hg4L hg4R hd hcL hcR)
      (avg_prob_R Q PR (memLp_bΦbar FR _ PR hg4R φ hbm hb0 hb1) hd'))) le_rfl)
  obtain ⟨⟨⟨hL, hgL⟩, hR, hgR⟩, hq⟩ := hw
  have hq' : |pR⁻¹ * ∑ j, bf (w.2 j) * Φbar FR (Q.α • (F.C w).QL) φ (w.2 j) -
      ∫ x, bf x * Φbar FR (Q.α • (F.C w).QL) φ x ∂PR| ≤ d' * Q.s⁻¹ := by rw [F.hQL w]; exact hq
  have h := iid_rowlaw_Rw (F.H w) (F.RI w) (F.popFP w fp) hc₀ (hg0_of (Q := Q) hgL hgR) hd.le
    (goodL_of w hL) (goodR_of w hR) φ hF1 hF2 hF3 bf hb0 hb1 hq' ht
  rw [F.KOE_eq, F.Kbc_eq, F.KΦ_eq, F.M4c_eq, F.hQL w] at h
  exact h

end JointWR

/-! ### Along the sequence -/

section SeqWR

open Filter Topology

variable {K : Type*} [Fintype K] [DecidableEq K] [Nonempty K]
  {ΞL ΞR : Type*} [TopologicalSpace ΞL] [TopologicalSpace ΞR]
  [MeasurableSpace ΞL] [MeasurableSpace ΞR] [OpensMeasurableSpace ΞL] [OpensMeasurableSpace ΞR]
  [SecondCountableTopology ΞL] [SecondCountableTopology ΞR]
  {FL : RowSide ΞL K} {FR : RowSide ΞR K}
  {ι κ Λ : ℕ → Type*} [∀ n, Fintype (ι n)] [∀ n, Fintype (κ n)] [∀ n, Fintype (Λ n)]
  [∀ n, DecidableEq (ι n)] [∀ n, DecidableEq (κ n)] [∀ n, Nonempty (ι n)] [∀ n, Nonempty (κ n)]
  {N : ℕ → ℕ} {Q : ∀ n, Consts (ι n) (κ n)}
  {F : ∀ n, IIDFam (Q n) FL FR (Λ n) (N n)} {PL : Measure ΞL} {PR : Measure ΞR}
  [IsProbabilityMeasure PL] [IsProbabilityMeasure PR]

/-- The weighted deviation `p⁻¹Σ_j b(ς_j) φ(ρ_j(x₁)) − E b(ς)Φ̄(ς)`. -/
noncomputable def devRw (F : ∀ n, IIDFam (Q n) FL FR (Λ n) (N n)) (PR : Measure ΞR) (bf : ΞR → ℝ)
    (φ : RowFn K) (n : ℕ) (ω : ((ι n → ΞL) × (κ n → ΞR)) × (Fin (N n + 1) → ℝ)) : ℝ :=
  (Fintype.card (κ n) : ℝ)⁻¹ * ∑ j, bf (ω.1.2 j) * φ.φ (rowvR F n ω j) -
    ∫ x, bf x * Φbar FR ((Q 0).α • (F 0).C₀.QL) φ x ∂PR

theorem seqR_boundw (S : SeqHyp F PL PR) (φ : RowFn K)
    (hF1 : Real.sqrt 2 * Real.sqrt (Q 0).α * φ.h₁ ≤ (Q 0).φ₁)
    (hF2 : Real.sqrt 2 * (Q 0).α * φ.h₂ ≤ (Q 0).φ₁) (hF3 : (Q 0).α * φ.h₂ ≤ (Q 0).φ₂)
    {bf : ΞR → ℝ} (hbm : Measurable bf) (hb0 : ∀ x, 0 ≤ bf x) (hb1 : ∀ x, bf x ≤ 1) {R : ℝ} (hR : 0 < R)
    (n : ℕ) {t : ℝ} (ht : 0 < t) :
    Pn PL PR n {ω | (KOE (F 0).C₀ (Q 0) K (Real.sqrt (R ^ 2 + R ^ 2 / (Q 0).α))
          ((1 + R) * Real.exp (Kbc (F 0).C₀ (Q 0) K (Real.sqrt (R ^ 2 + R ^ 2 / (Q 0).α)))) + R + t) /
          (Q n).s ≤ |devRw F PR bf φ n ω|} ≤
      (err0 (F 0) PL PR R R R + ENNReal.ofReal ((Q 0).α *
        variance (fun x => bf x * Φbar FR ((Q 0).α • (F 0).C₀.QL) φ x) PR / R ^ 2)) +
      ENNReal.ofReal (KΦ (F 0).C₀ (Q 0) * M4c (F 0).C₀ (Real.sqrt (R ^ 2 + R ^ 2 / (Q 0).α)) / t ^ 2) := by
  have hQn := S.hQ n
  have h := joint_rowlaw_Rw (F n) PL PR (S.fp n) S.hg4L S.hg4R hR hR hR hR φ
    (by rw [hQn.hφ₁, hQn.hα]; exact hF1) (by rw [hQn.hφ₁, hQn.hα]; exact hF2)
    (by rw [hQn.hφ₂, hQn.hα]; exact hF3) hbm hb0 hb1 ht
  rw [hQn.hα, KOE_congr _ _ hQn (S.hL n) (S.hR n) (S.hm n), Kbc_congr _ _ hQn (S.hL n) (S.hR n) (S.hm n),
    KΦ_congr _ _ hQn (S.hL n) (S.hR n) (S.hm n), M4c_congr _ _ hQn (S.hL n) (S.hR n) (S.hm n),
    err0_congr F PL PR S.hQ S.hL S.hR n, S.hL n] at h
  refine le_trans (measure_mono fun ω hω => ?_) h
  simp only [Set.mem_ofPred_eq, devRw, rowvR] at hω ⊢
  convert hω using 2
  ring

theorem seqR_tendstow (S : SeqHyp F PL PR) (φ : RowFn K) {bf : ΞR → ℝ} (hbm : Measurable bf)
    (hb0 : ∀ x, 0 ≤ bf x) (hb1 : ∀ x, bf x ≤ 1) {τ : ℝ} (hτ : 0 < τ) :
    Tendsto (fun n => Pn PL PR n {ω | τ ≤ |devRw F PR bf φ n ω|}) atTop (𝓝 0) := by
  have h1 := φ.h₁_nonneg
  have h2 := φ.h₂_nonneg
  have hα := (Q 0).hα
  set a := (Q 0).α
  set m := min (Q 0).φ₁ (Q 0).φ₂
  have hm : 0 < m := lt_min S.hφ₁ S.hφ₂
  have hm1 : m ≤ (Q 0).φ₁ := min_le_left _ _
  have hm2 : m ≤ (Q 0).φ₂ := min_le_right _ _
  set X1 := Real.sqrt 2 * Real.sqrt a * φ.h₁
  set X2 := Real.sqrt 2 * a * φ.h₂
  set X3 := a * φ.h₂
  have hX1 : 0 ≤ X1 := by positivity
  have hX2 : 0 ≤ X2 := by positivity
  have hX3 : 0 ≤ X3 := by positivity
  set D := X1 + X2 + X3 + 1
  have hD : 0 < D := by positivity
  set c := m / D
  have hc : 0 < c := div_pos hm hD
  have hcD : c * D = m := div_mul_cancel₀ m hD.ne'
  have hle : ∀ X, X ≤ D → c * X ≤ m := fun X hX => hcD ▸ mul_le_mul_of_nonneg_left hX hc.le
  set ψ := φ.smul c hc.le
  have hF1 : Real.sqrt 2 * Real.sqrt a * ψ.h₁ ≤ (Q 0).φ₁ := by
    show Real.sqrt 2 * Real.sqrt a * (c * φ.h₁) ≤ _
    have := hle X1 (by linarith); rw [show Real.sqrt 2 * Real.sqrt a * (c * φ.h₁) = c * X1 by ring]; linarith
  have hF2 : Real.sqrt 2 * a * ψ.h₂ ≤ (Q 0).φ₁ := by
    show Real.sqrt 2 * a * (c * φ.h₂) ≤ _
    have := hle X2 (by linarith); rw [show Real.sqrt 2 * a * (c * φ.h₂) = c * X2 by ring]; linarith
  have hF3 : a * ψ.h₂ ≤ (Q 0).φ₂ := by
    show a * (c * φ.h₂) ≤ _
    have := hle X3 (by linarith); rw [show a * (c * φ.h₂) = c * X3 by ring]; linarith
  have hdev : ∀ n ω, devRw F PR bf ψ n ω = c * devRw F PR bf φ n ω := fun n ω => by
    have hΦ : ∀ x, bf x * Φbar FR ((Q 0).α • (F 0).C₀.QL) ψ x =
        c * (bf x * Φbar FR ((Q 0).α • (F 0).C₀.QL) φ x) := fun x => by
      rw [Φbar_smul FR _ φ hc.le]; ring
    simp only [devRw, hΦ, integral_const_mul]
    simp only [ψ, RowFn.smul]
    rw [mul_sub, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by ring
  have hs : Tendsto (fun n => (Q n).s) atTop atTop := by
    simp only [Est.Consts.s]; exact Real.tendsto_sqrt_atTop.comp S.hn
  have hb : ∀ ε : ℝ, 0 < ε → ∃ c' b : ℝ, ∃ a' : ENNReal, a' ≤ ENNReal.ofReal ε ∧
      ∀ n (t : ℝ), 0 < t → Pn PL PR n {ω | (c' + t) / (Q n).s ≤ |devRw F PR bf ψ n ω|} ≤
        a' + ENNReal.ofReal (b / t ^ 2) := by
    intro ε hε
    have hg := (tendsto_err0 F PL PR).add
      (tendsto_ofReal_div_sq (a * variance (fun x => bf x * Φbar FR (a • (F 0).C₀.QL) ψ x) PR))
    rw [add_zero] at hg
    obtain ⟨R, hR1, hR2⟩ := ((hg.eventually (ge_mem_nhds (ENNReal.ofReal_pos.2 hε))).and
      (eventually_gt_atTop 0)).exists
    exact ⟨_, _, _, hR1, fun n t ht => seqR_boundw S ψ hF1 hF2 hF3 hbm hb0 hb1 hR2 n ht⟩
  have key := W2.tendsto_of_scaled_bound (P := Pn PL PR) (fun n => devRw F PR bf ψ n) hs hb (mul_pos hc hτ)
  refine key.congr fun n => ?_
  congr 1
  ext ω
  simp only [Set.mem_ofPred_eq, hdev, abs_mul, abs_of_pos hc]
  exact mul_le_mul_iff_of_pos_left hc

/-- The deviation `n⁻¹Σ_i h(ξ_i, ℓ_i(x₁)) − E h(ξ, ℓ*)` for a test function of the row and its input. -/
noncomputable def devJR (F : ∀ n, IIDFam (Q n) FL FR (Λ n) (N n)) (PR : Measure ΞR)
    (h : ΞR × EuclideanSpace ℝ K → ℝ) (n : ℕ) (ω : ((ι n → ΞL) × (κ n → ΞR)) × (Fin (N n + 1) → ℝ)) : ℝ :=
  (Fintype.card (κ n) : ℝ)⁻¹ * ∑ i, h (ω.1.2 i, rowvR F n ω i) - ∫ q, h q ∂(jointLaw FR ((Q 0).α • (F 0).C₀.QL) PR)

/-- **Weighted `cor:rowlaw` for bounded Lipschitz `a`**: `p⁻¹Σ_j b(ς_j) a(ρ_j(x₁)) → E b(ς)a(ρ*)` in probability. -/
theorem seqR_tendsto_lip (S : SeqHyp F PL PR) {a : EuclideanSpace ℝ K → ℝ} {Ka : NNReal} (ha : LipschitzWith Ka a)
    {M : ℝ} (haM : ∀ y, |a y| ≤ M) {bf : ΞR → ℝ} (hbm : Measurable bf) (hb0 : ∀ x, 0 ≤ bf x)
    (hb1 : ∀ x, bf x ≤ 1) {τ : ℝ} (hτ : 0 < τ) :
    Tendsto (fun n => Pn PL PR n {ω | τ ≤ |devJR F PR (fun q => bf q.1 * a q.2) n ω|}) atTop (𝓝 0) := by
  obtain ⟨φ, hφ⟩ := W2.exists_rowFn_close ha haM (η := τ / 4) (by positivity)
  have hbabs : ∀ x, |bf x| ≤ 1 := fun x => by rw [abs_of_nonneg (hb0 x)]; exact hb1 x
  have hI := integral_jointLaw FR ((Q 0).α • (F 0).C₀.QL) PR S.hg4R φ hbm hbabs
  set J := jointLaw FR ((Q 0).α • (F 0).C₀.QL) PR
  have ham : Measurable a := ha.continuous.measurable
  have hφm : Measurable φ.φ := (continuous_rowFn φ).measurable
  have hia : Integrable (fun q : ΞR × EuclideanSpace ℝ K => bf q.1 * a q.2) J :=
    (integrable_const M).mono' ((hbm.comp measurable_fst).mul (ham.comp measurable_snd)).aestronglyMeasurable
      (ae_of_all _ fun q => by
        rw [Real.norm_eq_abs, abs_mul]
        exact (mul_le_of_le_one_left (abs_nonneg _) (hbabs _)).trans (haM _))
  have hiφ : Integrable (fun q : ΞR × EuclideanSpace ℝ K => bf q.1 * φ.φ q.2) J :=
    (integrable_const (M + τ / 4)).mono'
      ((hbm.comp measurable_fst).mul (hφm.comp measurable_snd)).aestronglyMeasurable
      (ae_of_all _ fun q => by
        rw [Real.norm_eq_abs, abs_mul]
        refine (mul_le_of_le_one_left (abs_nonneg _) (hbabs _)).trans ?_
        have := hφ q.2
        have := haM q.2
        have := abs_sub_abs_le_abs_sub (φ.φ q.2) (a q.2)
        rw [abs_sub_comm] at this
        linarith)
  have hdiff : ∀ q : ΞR × EuclideanSpace ℝ K, |bf q.1 * a q.2 - bf q.1 * φ.φ q.2| ≤ τ / 4 := fun q => by
    rw [← mul_sub, abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hbabs _)).trans (hφ q.2)
  have key : ∀ n ω, |devJR F PR (fun q => bf q.1 * a q.2) n ω| ≤ |devRw F PR bf φ n ω| + τ / 2 := by
    intro n ω
    have h1 : |(Fintype.card (κ n) : ℝ)⁻¹ * ∑ i, (bf (ω.1.2 i) * a (rowvR F n ω i) -
        bf (ω.1.2 i) * φ.φ (rowvR F n ω i))| ≤ τ / 4 :=
      abs_avg_le _ (by positivity) fun i => hdiff (ω.1.2 i, rowvR F n ω i)
    have h2 : |∫ q, (bf q.1 * a q.2 - bf q.1 * φ.φ q.2) ∂J| ≤ τ / 4 := by
      have := norm_integral_le_of_norm_le_const (μ := J)
        (f := fun q : ΞR × EuclideanSpace ℝ K => bf q.1 * a q.2 - bf q.1 * φ.φ q.2) (C := τ / 4)
        (ae_of_all _ fun q => by rw [Real.norm_eq_abs]; exact hdiff q)
      rw [probReal_univ, mul_one, Real.norm_eq_abs] at this
      exact this
    rw [integral_sub hia hiφ] at h2
    have e : devJR F PR (fun q => bf q.1 * a q.2) n ω = devRw F PR bf φ n ω +
        (Fintype.card (κ n) : ℝ)⁻¹ * ∑ i, (bf (ω.1.2 i) * a (rowvR F n ω i) -
          bf (ω.1.2 i) * φ.φ (rowvR F n ω i)) -
        (∫ q, bf q.1 * a q.2 ∂J - ∫ q, bf q.1 * φ.φ q.2 ∂J) := by
      simp only [devJR, devRw, Finset.sum_sub_distrib, hI]
      ring
    rw [e]
    have := abs_add_le (devRw F PR bf φ n ω) ((Fintype.card (κ n) : ℝ)⁻¹ * ∑ i, (bf (ω.1.2 i) *
      a (rowvR F n ω i) - bf (ω.1.2 i) * φ.φ (rowvR F n ω i)))
    have := abs_sub (devRw F PR bf φ n ω + (Fintype.card (κ n) : ℝ)⁻¹ * ∑ i, (bf (ω.1.2 i) *
      a (rowvR F n ω i) - bf (ω.1.2 i) * φ.φ (rowvR F n ω i)))
      (∫ q, bf q.1 * a q.2 ∂J - ∫ q, bf q.1 * φ.φ q.2 ∂J)
    linarith
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (seqR_tendstow S φ hbm hb0 hb1 (half_pos hτ)) (fun _ => bot_le) fun n => measure_mono fun ω hω => ?_
  simp only [Set.mem_ofPred_eq] at hω ⊢
  linarith [key n ω]

/-- **`thm:obs-w2`(ii) for test functions of `(ξ_i, ℓ_i)` jointly, `L`-rows**: for every measurable `h` on
`Ξ_L × ℝ^k` that is bounded and Lipschitz in the row variable uniformly in `ξ`,
`p⁻¹Σ_j h(ς_j, ρ_j(x₁)) → E h(ς, ρ*)` in probability. -/
theorem seqR_tendsto_joint (S : SeqHyp F PL PR) {h : ΞR × EuclideanSpace ℝ K → ℝ} (hm : Measurable h)
    {M : ℝ} (hM : ∀ q, |h q| ≤ M) {L : ℝ} (hL : ∀ x y y', |h (x, y) - h (x, y')| ≤ L * dist y y')
    {τ : ℝ} (hτ : 0 < τ) :
    Tendsto (fun n => Pn PL PR n {ω | τ ≤ |devJR F PR h n ω|}) atTop (𝓝 0) := by
  set J := jointLaw FR ((Q 0).α • (F 0).C₀.QL) PR
  set M' := max M 0 + 1
  have hM0 : 0 < M' := by positivity
  have hM' : ∀ q, |h q| ≤ M' := fun q => (hM q).trans (by simp only [M']; linarith [le_max_left M 0])
  set L' := max L 0
  have hL0 : 0 ≤ L' := le_max_right _ _
  have hL' : ∀ x y y', |h (x, y) - h (x, y')| ≤ L' * dist y y' := fun x y y' =>
    (hL x y y').trans (mul_le_mul_of_nonneg_right (le_max_left _ _) dist_nonneg)
  set δ := τ / (8 * (L' + 1))
  have hδ : 0 < δ := by positivity
  have hLδ : 2 * (L' * δ) ≤ τ / 4 := by
    have : L' * δ ≤ (L' + 1) * δ := by nlinarith
    have e : (L' + 1) * δ = τ / 8 := by simp only [δ]; field_simp
    linarith
  -- the tail of `J`
  obtain ⟨N, hN⟩ : ∃ N : ℕ, ∫ q, Set.indicator {q : ΞR × EuclideanSpace ℝ K | (N : ℝ) < ‖q.2‖}
      (fun _ => (1 : ℝ)) q ∂J < τ / (16 * M') :=
    ((tendsto_order.1 (tendsto_tail_snd J)).2 _ (by positivity)).exists
  obtain ⟨t, htK, hcov⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ K) N).elim_nhds_subcover
    (fun x => Metric.ball x (δ / 2)) (fun x _ => Metric.ball_mem_nhds x (by positivity))
  have hSi : Integrable (fun q : ΞR × EuclideanSpace ℝ K => 1 - ∑ c : t, W2.pou t δ c q.2) J :=
    (integrable_const (1 : ℝ)).mono' (measurable_const.sub (Finset.measurable_sum _ fun c _ =>
      (W2.continuous_pou t δ c).measurable.comp measurable_snd)).aestronglyMeasurable
      (ae_of_all _ fun q => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 (W2.sum_pou_le_one t δ q.2))]
        linarith [sum_nonneg fun c (_ : c ∈ univ) => W2.pou_nonneg t δ c q.2])
  have htail : 2 * M' * ∫ q, (1 - ∑ c : t, W2.pou t δ c q.2) ∂J ≤ τ / 8 := by
    have hle : ∫ q, (1 - ∑ c : t, W2.pou t δ c q.2) ∂J ≤
        ∫ q, Set.indicator {q : ΞR × EuclideanSpace ℝ K | (N : ℝ) < ‖q.2‖} (fun _ => (1 : ℝ)) q ∂J := by
      refine integral_mono hSi ((integrable_const (1 : ℝ)).indicator (measurableSet_lt measurable_const
        (continuous_norm.measurable.comp measurable_snd))) fun q => ?_
      by_cases hq : q ∈ {q : ΞR × EuclideanSpace ℝ K | (N : ℝ) < ‖q.2‖}
      · rw [Set.indicator_of_mem hq]
        linarith [sum_nonneg fun c (_ : c ∈ univ) => W2.pou_nonneg t δ c q.2]
      · rw [Set.indicator_of_notMem hq]
        simp only [Set.mem_ofPred_eq, not_lt] at hq
        obtain ⟨c, hc, hxc⟩ := Set.mem_iUnion₂.1 (hcov (mem_closedBall_zero_iff.2 hq))
        rw [W2.sum_pou_eq_one t hδ hc (Metric.mem_ball.1 hxc), sub_self]
    have := mul_le_mul_of_nonneg_left (hle.trans hN.le) (by positivity : (0 : ℝ) ≤ 2 * M')
    have e : 2 * M' * (τ / (16 * M')) = τ / 8 := by field_simp; ring
    linarith
  -- the finitely many product test functions
  set k : ℝ := (t.card : ℝ)
  set σ := τ / (8 * M' * (k + 1))
  have hσ : 0 < σ := by positivity
  have hkσ : 2 * M' * (k * (2 * σ)) ≤ τ / 2 := by
    have hk1 : k + 1 ≠ 0 := by positivity
    have e : 2 * M' * ((k + 1) * (2 * σ)) = τ / 2 := by simp only [σ]; field_simp; ring
    nlinarith
  set b : t → ΞR → ℝ := fun c x => (h (x, (c : EuclideanSpace ℝ K)) + M') / (2 * M')
  have hbm : ∀ c : t, Measurable (b c) := fun c =>
    ((hm.comp (measurable_id.prodMk measurable_const)).add_const _).div_const _
  have hb0 : ∀ c x, 0 ≤ b c x := fun c x => div_nonneg (by linarith [(abs_le.1 (hM' (x, (c : _)))).1])
    (by positivity)
  have hb1 : ∀ c x, b c x ≤ 1 := fun c x => by
    rw [div_le_one (by positivity)]; linarith [(abs_le.1 (hM' (x, (c : EuclideanSpace ℝ K)))).2]
  have hpb : ∀ (c : t) y, |W2.pou t δ c y| ≤ 1 := fun c y => by
    rw [abs_of_nonneg (W2.pou_nonneg t δ c y)]; exact W2.pou_le_one t δ c y
  have hP1 : ∀ c : t, Tendsto (fun n => Pn PL PR n
      {ω | σ ≤ |devJR F PR (fun q => (1 : ℝ) * W2.pou t δ c q.2) n ω|}) atTop (𝓝 0) := fun c =>
    seqR_tendsto_lip S (W2.lipschitz_pou t hδ c) (hpb c) measurable_const (fun _ => zero_le_one)
      (fun _ => le_rfl) hσ
  have hP2 : ∀ c : t, Tendsto (fun n => Pn PL PR n
      {ω | σ ≤ |devJR F PR (fun q => b c q.1 * W2.pou t δ c q.2) n ω|}) atTop (𝓝 0) := fun c =>
    seqR_tendsto_lip S (W2.lipschitz_pou t hδ c) (hpb c) (hbm c) (hb0 c) (hb1 c) hσ
  -- the deviation is controlled by these
  have hdev : ∀ n ω, ∀ f : ΞR × EuclideanSpace ℝ K → ℝ, Measurable f →
      ∫ q, f q ∂(empM (fun i => (ω.1.2 i, rowvR F n ω i))) - ∫ q, f q ∂J = devJR F PR f n ω :=
    fun n ω f hf => by rw [integral_empM' _ hf]; rfl
  have hsub : ∀ n, {ω | τ ≤ |devJR F PR h n ω|} ⊆
      (⋃ c : t, {ω | σ ≤ |devJR F PR (fun q => (1 : ℝ) * W2.pou t δ c q.2) n ω|}) ∪
        ⋃ c : t, {ω | σ ≤ |devJR F PR (fun q => b c q.1 * W2.pou t δ c q.2) n ω|} := fun n ω hω => by
    have := empM_prob (fun i => (ω.1.2 i, rowvR F n ω i))
    by_contra hc
    simp only [Set.mem_union, Set.mem_iUnion, Set.mem_ofPred_eq, not_or, not_exists, not_le] at hc hω
    obtain ⟨h1, h2⟩ := hc
    have hb := W2.joint_approx (empM (fun i => (ω.1.2 i, rowvR F n ω i))) J t hδ hm hM0 hM' hL0 hL'
    have hpm : ∀ c : t, Measurable fun q : ΞR × EuclideanSpace ℝ K => W2.pou t δ c q.2 := fun c =>
      (W2.continuous_pou t δ c).measurable.comp measurable_snd
    rw [hdev n ω h hm] at hb
    have e1 : ∀ c : t, ∫ q, W2.pou t δ c q.2 ∂(empM (fun i => (ω.1.2 i, rowvR F n ω i))) -
        ∫ q, W2.pou t δ c q.2 ∂J = devJR F PR (fun q => (1 : ℝ) * W2.pou t δ c q.2) n ω := fun c => by
      simp only [one_mul]; exact hdev n ω _ (hpm c)
    have e2 : ∀ c : t, ∫ q, (h (q.1, (c : EuclideanSpace ℝ K)) + M') / (2 * M') * W2.pou t δ c q.2
          ∂(empM (fun i => (ω.1.2 i, rowvR F n ω i))) -
        ∫ q, (h (q.1, (c : EuclideanSpace ℝ K)) + M') / (2 * M') * W2.pou t δ c q.2 ∂J =
        devJR F PR (fun q => b c q.1 * W2.pou t δ c q.2) n ω := fun c =>
      hdev n ω _ ((hbm c).comp measurable_fst |>.mul (hpm c))
    simp only [e1, e2] at hb
    have hs : ∑ c : t, (|devJR F PR (fun q => (1 : ℝ) * W2.pou t δ c q.2) n ω| +
        |devJR F PR (fun q => b c q.1 * W2.pou t δ c q.2) n ω|) ≤ k * (2 * σ) := by
      calc _ ≤ ∑ _c : t, 2 * σ := sum_le_sum fun c _ => by linarith [h1 c, h2 c]
        _ = k * (2 * σ) := by simp [k]
    have := mul_le_mul_of_nonneg_left hs (by positivity : (0 : ℝ) ≤ 2 * M')
    linarith
  have hsum := (tendsto_finsetSum (univ : Finset t) fun c _ => hP1 c).add
    (tendsto_finsetSum (univ : Finset t) fun c _ => hP2 c)
  simp only [Finset.sum_const_zero, add_zero] at hsum
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum (fun _ => bot_le)
    fun n => (measure_mono (hsub n)).trans ((measure_union_le _ _).trans
      (add_le_add (measure_iUnion_fintype_le _ _) (measure_iUnion_fintype_le _ _)))

end SeqWR

end FrozenCGMT.Bridge
