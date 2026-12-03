/-
**`thm:obs-w2`(ii) for test functions of `(ℓ_i, ξ_i)` jointly (`L`-rows).**

The observable `n⁻¹Σ_i b(ξ_i) φ(ℓ_i)` with `0 ≤ b ≤ 1` is a row observable with weights `w_i = b(ξ_i)/n ∈ [0, 1/n]`, so
`rowObs` and `obs_fluctE` apply unchanged (`rowlaw_LEw`). At `s = 0` the rows decouple and its mean is
`n⁻¹Σ_i b(ξ_i) Φ̄_φ(ξ_i)` (`iid_rowlaw_Lw`). Averaging over the row inputs (`joint_rowlaw_Lw`) and passing to the sequence
(`seq_tendstow`) gives `n⁻¹Σ_i b(ξ_i)φ(ℓ_i(x₁)) → E b(ξ)φ(ℓ*)` in probability. Uniform approximation extends this to bounded
Lipschitz `φ` (`seq_tendsto_lip`), and `joint_approx` extends it to every measurable `h(ξ, ℓ)` that is bounded and Lipschitz
in `ℓ` uniformly in `ξ` (`seq_tendsto_joint`). The limit is the joint law of `(ξ, ℓ*)` (`jointLaw`).
-/
import FrozenCGMT.W2.JointApprox
import FrozenCGMT.W2.Asymp

open Matrix Finset RealInnerProductSpace FrozenCGMT.Gauss MeasureTheory WithLp ProbabilityTheory

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxSynthPendingDepth 3

namespace FrozenCGMT.Bridge

open FrozenCGMT.Est (bd vn OpLe Consts)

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

/-- Weights `b_i/n` on the `L`-rows. -/
noncomputable def wLb (b : ι → ℝ) : ι ⊕ κ → ℝ := Sum.elim (fun i => nR⁻¹ * b i) (fun _ => 0)

lemma rΦ_wLb (F : RowFn K) (b : ι → ℝ) (z : Sp) :
    rΦ F (wLb (κ := κ) b) z = nR⁻¹ * ∑ i, b i * F.φ (rowL (Sum.inl i) z) := by
  simp [rΦ, wLb, Fintype.sum_sum_type, Finset.mul_sum, mul_assoc]

/-- **Weighted `cor:rowlaw`, `L`-rows, quenched.** -/
theorem rowlaw_LEw [Nonempty K] {m : Frozen.Model Sp N} {C : Coords m Λ} {Q : Consts ι κ}
    (H : MHyps C Q) {c₀ : ℝ} (hc₀ : 0 ≤ c₀) (hf0 : ‖m.gf 0‖ ≤ c₀ * Real.sqrt nR) {Eb : ℝ}
    (hB : ∀ s ∈ Set.Icc (0:ℝ) 1, ‖βv C s‖ + Q.s⁻¹ ≤ Eb * Q.s⁻¹)
    (F : RowFn K) (hF1 : Real.sqrt 2 * F.h₁ ≤ Q.φ₁) (hF2 : Real.sqrt 2 * F.h₂ ≤ Q.φ₁)
    (hF3 : F.h₂ ≤ Q.φ₂) (b : ι → ℝ) (hb0 : ∀ i, 0 ≤ b i) (hb1 : ∀ i, b i ≤ 1) {t : ℝ} (ht : 0 < t) :
    γ {g | (KOE C Q K c₀ Eb + t) / Q.s ≤
        |nR⁻¹ * ∑ i, b i * F.φ (rowL (Sum.inl i) (m.X (θs 1 g))) -
          ∫ g, nR⁻¹ * ∑ i, b i * F.φ (rowL (Sum.inl i) (m.X (θs 0 g))) ∂γ|} ≤
      ENNReal.ofReal (KΦ C Q * M4c C c₀ / t ^ 2) := by
  have hn := nR_pos Q
  have hw : ∀ r, 0 ≤ wLb (κ := κ) b r := fun r => by
    rcases r with i | j
    · simp only [wLb, Sum.elim_inl]; exact mul_nonneg (by positivity) (hb0 i)
    · simp [wLb]
  have hwm : ∀ r, wLb (κ := κ) b r ≤ nR⁻¹ := fun r => by
    rcases r with i | j
    · simp only [wLb, Sum.elim_inl]
      calc nR⁻¹ * b i ≤ nR⁻¹ * 1 := mul_le_mul_of_nonneg_left (hb1 i) (by positivity)
        _ = nR⁻¹ := mul_one _
    · simp [wLb]
  have hS : ∑ r, wLb (κ := κ) b r ^ 2 ≤ nR⁻¹ := by
    simp only [wLb, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sum_const_zero, add_zero]
    calc ∑ i, (nR⁻¹ * b i) ^ 2 ≤ ∑ _i : ι, (nR⁻¹) ^ 2 := sum_le_sum fun i _ => by
          rw [mul_pow]
          calc nR⁻¹ ^ 2 * b i ^ 2 ≤ nR⁻¹ ^ 2 * 1 :=
                mul_le_mul_of_nonneg_left (by nlinarith [hb0 i, hb1 i]) (by positivity)
            _ = _ := mul_one _
      _ = nR⁻¹ := by rw [sum_const, card_univ, nsmul_eq_mul]; field_simp
  have hS' : Real.sqrt (∑ r, wLb (κ := κ) b r ^ 2) ≤ Real.sqrt nR / nR := by
    rw [← sqrt_inv_eq hn, ← Real.sqrt_inv]; exact Real.sqrt_le_sqrt hS
  have h1 := F.h₁_nonneg; have h2 := F.h₂_nonneg
  have hg : ∀ z, vn (ofLp ((rowObs F (wLb (κ := κ) b)).gΦ z)) ≤
      Q.φ₁ * (Real.sqrt nR + vn (ofLp z)) / nR := by
    intro z
    rw [vn_ofLp, vn_ofLp]
    refine (rowObs_hg hw (by positivity) hwm z).trans ?_
    have hz := norm_nonneg z
    have hsn := Real.sqrt_nonneg nR
    calc Real.sqrt 2 * (F.h₁ * Real.sqrt (∑ r, wLb (κ := κ) b r ^ 2) + F.h₂ * nR⁻¹ * ‖z‖) ≤
          Real.sqrt 2 * (F.h₁ * (Real.sqrt nR / nR) + F.h₂ * nR⁻¹ * ‖z‖) := by gcongr
      _ = (Real.sqrt 2 * F.h₁ * Real.sqrt nR + Real.sqrt 2 * F.h₂ * ‖z‖) / nR := by
          field_simp
      _ ≤ (Q.φ₁ * Real.sqrt nR + Q.φ₁ * ‖z‖) / nR := by gcongr
      _ = _ := by ring
  have hM : ∀ z, OpLe (mat (fderiv ℝ (rowObs F (wLb (κ := κ) b)).gΦ z)) (Q.φ₂ / nR) := fun z =>
    opLe_mat ((rowObs_hM hw (by positivity) hwm z).trans (by
      rw [div_eq_inv_mul]; exact mul_le_mul_of_nonneg_left hF3 (by positivity)))
  have := obs_fluctE H hc₀ hf0 hB hg hM ht
  simpa only [rowObs, rΦ_wLb] using this

/-- The weighted mean at `s = 0` is a weighted sum of row expectations. -/
lemma E_rows_w {m : Frozen.Model Sp N} {C : Coords m Λ} (R : RowSep C) (F : RowFn K) (b : ι → ℝ) :
    ∫ g, nR⁻¹ * ∑ i, b i * F.φ (rowL (Sum.inl i) (m.X (θs 0 g))) ∂γ =
      nR⁻¹ * ∑ i, b i * ∫ g, F.φ (xr R (Sum.inl i) g) ∂γ := by
  simp_rw [rowL_X R _ (thS0_fst _)]
  rw [integral_const_mul, integral_finsetSum _ fun i _ =>
    (int_X_comp (R.rowModel (Sum.inl i)) F.pg_φ (continuous_rowFn F) ⟨le_rfl, zero_le_one⟩).const_mul _]
  congr 1
  exact sum_congr rfl fun i _ => integral_const_mul _ _

variable {ΞL ΞR : Type*} [TopologicalSpace ΞL] [TopologicalSpace ΞR] [MeasurableSpace ΞL] [MeasurableSpace ΞR]

/-- **Weighted `cor:rowlaw`, `L`-rows, random row inputs**: if `|n⁻¹Σ_i b(ξ_i)Φ̄(ξ_i) − E bΦ̄| ≤ d' n^{-1/2}`, then
`P(|n⁻¹Σ_i b(ξ_i) φ(ℓ_i(x₁)) − E b(ξ)Φ̄(ξ)| ≥ (K_O + t + d')/√n) ≤ K_Φ M₄/t²`, and `E b(ξ)Φ̄(ξ) = E b(ξ)φ(ℓ*)`. -/
theorem iid_rowlaw_Lw [Nonempty K] {m : Frozen.Model Sp N} {C : Coords m Λ} {Q : Consts ι κ}
    (H : MHyps C Q) {R : RowSep C} {FL : RowSide ΞL K} {FR : RowSide ΞR K} {ξ : ι → ΞL} {ς : κ → ΞR}
    {PL : Measure ΞL} {PR : Measure ΞR} (RI : RowInputs R FL FR ξ ς) (fp : PopFP C Q FL FR PL PR)
    {c₀ : ℝ} (hc₀ : 0 ≤ c₀) (hg0 : ∑ i, ‖FL.g (ξ i) 0‖ ^ 2 + ∑ j, ‖FR.g (ς j) 0‖ ^ 2 ≤ c₀ ^ 2 * nR)
    {d : ℝ} (hd : 0 ≤ d) (hL : GoodL C Q FL PL d ξ) (hR : GoodR C Q FR PR d ς)
    (φ : RowFn K) (hF1 : Real.sqrt 2 * φ.h₁ ≤ Q.φ₁) (hF2 : Real.sqrt 2 * φ.h₂ ≤ Q.φ₁)
    (hF3 : φ.h₂ ≤ Q.φ₂) (bf : ΞL → ℝ) (hb0 : ∀ x, 0 ≤ bf x) (hb1 : ∀ x, bf x ≤ 1) {d' : ℝ}
    (hφ : |nR⁻¹ * ∑ i, bf (ξ i) * Φbar FL C.QR φ (ξ i) - ∫ x, bf x * Φbar FL C.QR φ x ∂PL| ≤ d' * Q.s⁻¹)
    {t : ℝ} (ht : 0 < t) :
    γ {g | (KOE C Q K c₀ ((1 + d) * Real.exp (Kbc C Q K c₀)) + t + d') / Q.s ≤
        |nR⁻¹ * ∑ i, bf (ξ i) * φ.φ (rowL (Sum.inl i) (m.X (θs 1 g))) -
          ∫ x, bf x * Φbar FL C.QR φ x ∂PL|} ≤
      ENNReal.ofReal (KΦ C Q * M4c C c₀ / t ^ 2) := by
  have h := rowlaw_LEw H hc₀ (gf0_of_rows Q RI hc₀ hg0)
    (hB_of_start H hc₀ (gf0_of_rows Q RI hc₀ hg0) hd (beta0_le RI fp hd hL hR)) φ hF1 hF2 hF3
    (fun i => bf (ξ i)) (fun i => hb0 _) (fun i => hb1 _) ht
  have e := E_rows_w R φ (fun i => bf (ξ i))
  have e2 : ∀ i, ∫ g, φ.φ (xr R (Sum.inl i) g) ∂γ = Φbar FL C.QR φ (ξ i) := fun i => by
    simp_rw [xr_L RI]
    refine (int_rowNoise (Φ := fun x z => φ.φ (FL.sol x z)) (cont_solφ FL φ) (ξ i) _).trans ?_
    rw [noiseCov_L C]; rfl
  simp_rw [e2] at e
  rw [e] at h
  have hs := Q.s_pos
  refine (measure_mono fun g hg => ?_).trans h
  simp only [Set.mem_ofPred_eq] at hg ⊢
  have := abs_sub_le (nR⁻¹ * ∑ i, bf (ξ i) * φ.φ (rowL (Sum.inl i) (m.X (θs 1 g))))
    (nR⁻¹ * ∑ i, bf (ξ i) * Φbar FL C.QR φ (ξ i)) (∫ x, bf x * Φbar FL C.QR φ x ∂PL)
  rw [add_div] at hg
  rw [div_eq_mul_inv] at hg ⊢
  rw [div_eq_mul_inv] at hg
  nlinarith

section JointW

variable [OpensMeasurableSpace ΞL] [OpensMeasurableSpace ΞR] [SecondCountableTopology ΞL] [SecondCountableTopology ΞR]
  {Q : Consts ι κ} {FL : RowSide ΞL K} {FR : RowSide ΞR K}

local notation "W" => (ι → ΞL) × (κ → ΞR)

lemma memLp_bΦbar (FL : RowSide ΞL K) (Sg : Matrix K K ℝ) (PL : Measure ΞL) [IsProbabilityMeasure PL]
    (hg4 : Integrable (fun ξ => ‖FL.g ξ 0‖ ^ 4) PL) (φ : RowFn K) {bf : ΞL → ℝ} (hbm : Measurable bf)
    (hb0 : ∀ x, 0 ≤ bf x) (hb1 : ∀ x, bf x ≤ 1) :
    MemLp (fun x => bf x * Φbar FL Sg φ x) 2 PL := by
  have h := memLp_Φbar FL Sg PL hg4 φ
  refine h.of_le (hbm.aestronglyMeasurable.mul h.aestronglyMeasurable) (ae_of_all _ fun x => ?_)
  rw [norm_mul, Real.norm_eq_abs (bf x), abs_of_nonneg (hb0 x)]
  exact mul_le_of_le_one_left (norm_nonneg _) (hb1 x)

/-- **Weighted `cor:rowlaw` (`L`-rows), joint over the row inputs and the Gaussian variables.** -/
theorem joint_rowlaw_Lw [Nonempty K] [Nonempty ι] [Nonempty κ] (F : IIDFam Q FL FR Λ N)
    (PL : Measure ΞL) (PR : Measure ΞR) [IsProbabilityMeasure PL] [IsProbabilityMeasure PR]
    (fp : PopFP F.C₀ Q FL FR PL PR)
    (hg4L : Integrable (fun ξ => ‖FL.g ξ 0‖ ^ 4) PL) (hg4R : Integrable (fun ς => ‖FR.g ς 0‖ ^ 4) PR)
    {d cL cR d' : ℝ} (hd : 0 < d) (hcL : 0 < cL) (hcR : 0 < cR) (hd' : 0 < d')
    (φ : RowFn K) (hF1 : Real.sqrt 2 * φ.h₁ ≤ Q.φ₁) (hF2 : Real.sqrt 2 * φ.h₂ ≤ Q.φ₁)
    (hF3 : φ.h₂ ≤ Q.φ₂) {bf : ΞL → ℝ} (hbm : Measurable bf) (hb0 : ∀ x, 0 ≤ bf x)
    (hb1 : ∀ x, bf x ≤ 1) {t : ℝ} (ht : 0 < t) :
    (((Measure.pi fun _ : ι => PL).prod (Measure.pi fun _ : κ => PR)).prod γ)
      {p | (KOE F.C₀ Q K (Real.sqrt (cL ^ 2 + cR ^ 2 / Q.α))
          ((1 + d) * Real.exp (Kbc F.C₀ Q K (Real.sqrt (cL ^ 2 + cR ^ 2 / Q.α)))) + t + d') / Q.s ≤
        |nR⁻¹ * ∑ i, bf (p.1.1 i) * φ.φ (rowL (Sum.inl i) ((F.m p.1).X (θs 1 p.2))) -
          ∫ x, bf x * Φbar FL F.C₀.QR φ x ∂PL|} ≤
      (err0 F PL PR d cL cR + ENNReal.ofReal (variance (fun x => bf x * Φbar FL F.C₀.QR φ x) PL / d' ^ 2)) +
      ENNReal.ofReal (KΦ F.C₀ Q * M4c F.C₀ (Real.sqrt (cL ^ 2 + cR ^ 2 / Q.α)) / t ^ 2) := by
  have hc₀ : 0 ≤ Real.sqrt (cL ^ 2 + cR ^ 2 / Q.α) := Real.sqrt_nonneg _
  have hX : Continuous fun p : W × (Fin (N + 1) → ℝ) => (F.m p.1).X (θs 1 p.2) :=
    F.continuous_X.comp (continuous_fst.prodMk ((continuous_thS 1).comp continuous_snd))
  have hmeas : Measurable fun p : W × (Fin (N + 1) → ℝ) =>
      nR⁻¹ * ∑ i, bf (p.1.1 i) * φ.φ (rowL (Sum.inl i) ((F.m p.1).X (θs 1 p.2))) :=
    (Finset.measurable_sum _ fun i _ => (hbm.comp ((measurable_pi_apply i).comp measurable_fst.fst)).mul
      ((continuous_rowFn φ).comp ((rowL _).continuous.comp hX)).measurable).const_mul _
  have hA : MeasurableSet {p : W × (Fin (N + 1) → ℝ) | (KOE F.C₀ Q K (Real.sqrt (cL ^ 2 + cR ^ 2 / Q.α))
      ((1 + d) * Real.exp (Kbc F.C₀ Q K (Real.sqrt (cL ^ 2 + cR ^ 2 / Q.α)))) + t + d') / Q.s ≤
        |nR⁻¹ * ∑ i, bf (p.1.1 i) * φ.φ (rowL (Sum.inl i) ((F.m p.1).X (θs 1 p.2))) -
          ∫ x, bf x * Φbar FL F.C₀.QR φ x ∂PL|} :=
    measurableSet_le measurable_const (hmeas.sub measurable_const).abs
  set qφ : (ι → ΞL) → Prop := fun ξ =>
    |nR⁻¹ * ∑ i, bf (ξ i) * Φbar FL F.C₀.QR φ (ξ i) - ∫ x, bf x * Φbar FL F.C₀.QR φ x ∂PL| ≤ d' * Q.s⁻¹
  refine (prod_le_of_sections _ _ hA {w | w ∈ good0 F PL PR d cL cR ∧ qφ w.1} fun w hw => ?_).trans
    (add_le_add ((add_L_le _ _ _ qφ).trans (add_le_add (bad_first F PL PR hg4L hg4R hd hcL hcR)
      (avg_prob_L Q PL (memLp_bΦbar FL _ PL hg4L φ hbm hb0 hb1) hd'))) le_rfl)
  obtain ⟨⟨⟨hL, hgL⟩, hR, hgR⟩, hq⟩ := hw
  have hq' : |nR⁻¹ * ∑ i, bf (w.1 i) * Φbar FL (F.C w).QR φ (w.1 i) -
      ∫ x, bf x * Φbar FL (F.C w).QR φ x ∂PL| ≤ d' * Q.s⁻¹ := by rw [F.hQR w]; exact hq
  have h := iid_rowlaw_Lw (F.H w) (F.RI w) (F.popFP w fp) hc₀ (hg0_of (Q := Q) hgL hgR) hd.le
    (goodL_of w hL) (goodR_of w hR) φ hF1 hF2 hF3 bf hb0 hb1 hq' ht
  rw [F.KOE_eq, F.Kbc_eq, F.KΦ_eq, F.M4c_eq, F.hQR w] at h
  exact h

end JointW

/-! ### The joint law of `(ξ, ℓ*)` -/

section JointLawMeasure

variable {K : Type*} [Fintype K] [DecidableEq K]
  {Ξ : Type*} [TopologicalSpace Ξ] [MeasurableSpace Ξ] [OpensMeasurableSpace Ξ] [SecondCountableTopology Ξ]

/-- The joint law of `(ξ, ℓ*)`, `ℓ* = sol(ξ, z)` with `ξ ∼ P` and `z ∼ N(0, Σ)` independent. -/
noncomputable def jointLaw (G : RowSide Ξ K) (Sg : Matrix K K ℝ) (P : Measure Ξ) :
    Measure (Ξ × EuclideanSpace ℝ K) :=
  (P.prod (multivariateGaussian 0 Sg)).map (fun p => (p.1, G.sol p.1 p.2))

variable (G : RowSide Ξ K) (Sg : Matrix K K ℝ) (P : Measure Ξ) [IsProbabilityMeasure P]

lemma measurable_jsol : Measurable (fun p : Ξ × EuclideanSpace ℝ K => (p.1, G.sol p.1 p.2)) :=
  measurable_fst.prodMk G.continuous_sol.measurable

instance jointLaw_prob : IsProbabilityMeasure (jointLaw G Sg P) := by
  unfold jointLaw; infer_instance

/-- `∫ b(ξ)φ(ℓ*) = E_ξ b(ξ)Φ̄(ξ)` for a row function `φ` and bounded measurable `b`. -/
theorem integral_jointLaw (hg4 : Integrable (fun ξ => ‖G.g ξ 0‖ ^ 4) P) (φ : RowFn K) {b : Ξ → ℝ}
    (hbm : Measurable b) (hb : ∀ x, |b x| ≤ 1) :
    ∫ q, b q.1 * φ.φ q.2 ∂(jointLaw G Sg P) = ∫ x, b x * Φbar G Sg φ x ∂P := by
  have hfm : Measurable fun q : Ξ × EuclideanSpace ℝ K => b q.1 * φ.φ q.2 :=
    (hbm.comp measurable_fst).mul ((continuous_rowFn φ).measurable.comp measurable_snd)
  rw [jointLaw, integral_map (measurable_jsol G).aemeasurable hfm.aestronglyMeasurable]
  have hint : Integrable (fun p : Ξ × EuclideanSpace ℝ K => b p.1 * φ.φ (G.sol p.1 p.2))
      (P.prod (multivariateGaussian 0 Sg)) :=
    (integrable_rowFn_sol G Sg P hg4 φ).norm.mono' (hfm.comp (measurable_jsol G)).aestronglyMeasurable
      (ae_of_all _ fun p => by
        rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
        exact mul_le_of_le_one_left (abs_nonneg _) (hb _))
  rw [integral_prod _ hint]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [Φbar, rE]
  exact integral_const_mul _ _

end JointLawMeasure

lemma integral_empM' {α E : Type*} [Fintype α] [MeasurableSpace E] (y : α → E) {f : E → ℝ}
    (hf : Measurable f) : ∫ x, f x ∂(empM y) = (Fintype.card α : ℝ)⁻¹ * ∑ i, f (y i) := by
  rw [empM, integral_smul_measure, integral_finsetSum_measure fun i _ =>
    integrable_dirac' hf.stronglyMeasurable (by simp)]
  simp [integral_dirac' _ _ hf.stronglyMeasurable, ENNReal.toReal_inv]

open Filter Topology in
/-- The tail `∫ 1{‖y‖ > N} dρ → 0`. -/
lemma tendsto_tail_snd {Ξ E : Type*} [MeasurableSpace Ξ] [NormedAddCommGroup E] [MeasurableSpace E]
    [OpensMeasurableSpace E] (ρ : Measure (Ξ × E)) [IsProbabilityMeasure ρ] :
    Tendsto (fun N : ℕ => ∫ q, Set.indicator {q : Ξ × E | (N : ℝ) < ‖q.2‖} (fun _ => (1 : ℝ)) q ∂ρ)
      atTop (𝓝 0) := by
  have hm : ∀ N : ℕ, MeasurableSet {q : Ξ × E | (N : ℝ) < ‖q.2‖} := fun N =>
    measurableSet_lt measurable_const (continuous_norm.measurable.comp measurable_snd)
  rw [show (0 : ℝ) = ∫ _q, (0 : ℝ) ∂ρ by simp]
  refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
    (fun N => (measurable_const.indicator (hm N)).aestronglyMeasurable) (integrable_const 1)
    (fun N => ae_of_all _ fun q => ?_) (ae_of_all _ fun q => ?_)
  · by_cases hq : q ∈ {q : Ξ × E | (N : ℝ) < ‖q.2‖}
    · simp [Set.indicator_of_mem hq]
    · simp [Set.indicator_of_notMem hq]
  · refine tendsto_const_nhds.congr' ((eventually_ge_atTop ⌈‖q.2‖⌉₊).mono fun N hN => ?_)
    have : ¬ (N : ℝ) < ‖q.2‖ := not_lt.2 ((Nat.le_ceil _).trans (Nat.cast_le.2 hN))
    show (0 : ℝ) = Set.indicator {q : Ξ × E | (N : ℝ) < ‖q.2‖} (fun _ => (1 : ℝ)) q
    rw [Set.indicator_of_notMem (show q ∉ {q : Ξ × E | (N : ℝ) < ‖q.2‖} from this)]

/-! ### Along the sequence -/

section SeqW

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

/-- The weighted deviation `n⁻¹Σ_i b(ξ_i) φ(ℓ_i(x₁)) − E b(ξ)Φ̄(ξ)`. -/
noncomputable def devLw (F : ∀ n, IIDFam (Q n) FL FR (Λ n) (N n)) (PL : Measure ΞL) (bf : ΞL → ℝ)
    (φ : RowFn K) (n : ℕ) (ω : ((ι n → ΞL) × (κ n → ΞR)) × (Fin (N n + 1) → ℝ)) : ℝ :=
  (Fintype.card (ι n) : ℝ)⁻¹ * ∑ i, bf (ω.1.1 i) * φ.φ (rowv F n ω i) -
    ∫ x, bf x * Φbar FL (F 0).C₀.QR φ x ∂PL

theorem seq_boundw (S : SeqHyp F PL PR) (φ : RowFn K) (hF1 : Real.sqrt 2 * φ.h₁ ≤ (Q 0).φ₁)
    (hF2 : Real.sqrt 2 * φ.h₂ ≤ (Q 0).φ₁) (hF3 : φ.h₂ ≤ (Q 0).φ₂) {bf : ΞL → ℝ} (hbm : Measurable bf)
    (hb0 : ∀ x, 0 ≤ bf x) (hb1 : ∀ x, bf x ≤ 1) {R : ℝ} (hR : 0 < R) (n : ℕ) {t : ℝ} (ht : 0 < t) :
    Pn PL PR n {ω | (KOE (F 0).C₀ (Q 0) K (Real.sqrt (R ^ 2 + R ^ 2 / (Q 0).α))
          ((1 + R) * Real.exp (Kbc (F 0).C₀ (Q 0) K (Real.sqrt (R ^ 2 + R ^ 2 / (Q 0).α)))) + R + t) /
          (Q n).s ≤ |devLw F PL bf φ n ω|} ≤
      (err0 (F 0) PL PR R R R +
        ENNReal.ofReal (variance (fun x => bf x * Φbar FL (F 0).C₀.QR φ x) PL / R ^ 2)) +
      ENNReal.ofReal (KΦ (F 0).C₀ (Q 0) * M4c (F 0).C₀ (Real.sqrt (R ^ 2 + R ^ 2 / (Q 0).α)) / t ^ 2) := by
  have hQn := S.hQ n
  have h := joint_rowlaw_Lw (F n) PL PR (S.fp n) S.hg4L S.hg4R hR hR hR hR φ (by rw [hQn.hφ₁]; exact hF1)
    (by rw [hQn.hφ₁]; exact hF2) (by rw [hQn.hφ₂]; exact hF3) hbm hb0 hb1 ht
  rw [hQn.hα, KOE_congr _ _ hQn (S.hL n) (S.hR n) (S.hm n), Kbc_congr _ _ hQn (S.hL n) (S.hR n) (S.hm n),
    KΦ_congr _ _ hQn (S.hL n) (S.hR n) (S.hm n), M4c_congr _ _ hQn (S.hL n) (S.hR n) (S.hm n),
    err0_congr F PL PR S.hQ S.hL S.hR n, S.hR n] at h
  refine le_trans (measure_mono fun ω hω => ?_) h
  simp only [Set.mem_ofPred_eq, devLw, rowv] at hω ⊢
  convert hω using 2
  ring

/-- **Weighted `cor:rowlaw` along the sequence**: for every row function `φ` and measurable `b` with values in
`[0, 1]`, `n⁻¹Σ_i b(ξ_i) φ(ℓ_i(x₁)) → E b(ξ)φ(ℓ*)` in probability. -/
theorem seq_tendstow (S : SeqHyp F PL PR) (φ : RowFn K) {bf : ΞL → ℝ} (hbm : Measurable bf)
    (hb0 : ∀ x, 0 ≤ bf x) (hb1 : ∀ x, bf x ≤ 1) {τ : ℝ} (hτ : 0 < τ) :
    Tendsto (fun n => Pn PL PR n {ω | τ ≤ |devLw F PL bf φ n ω|}) atTop (𝓝 0) := by
  have h1 := φ.h₁_nonneg
  have h2 := φ.h₂_nonneg
  set m := min (Q 0).φ₁ (Q 0).φ₂
  have hm : 0 < m := lt_min S.hφ₁ S.hφ₂
  set D := Real.sqrt 2 * (φ.h₁ + φ.h₂) + φ.h₂ + 1
  have hs2 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  have hD : 0 < D := by positivity
  set c := m / D
  have hc : 0 < c := div_pos hm hD
  have hcD : c * D = m := div_mul_cancel₀ m hD.ne'
  have hm1 : m ≤ (Q 0).φ₁ := min_le_left _ _
  have hm2 : m ≤ (Q 0).φ₂ := min_le_right _ _
  set ψ := φ.smul c hc.le
  have hF1 : Real.sqrt 2 * ψ.h₁ ≤ (Q 0).φ₁ := by
    show Real.sqrt 2 * (c * φ.h₁) ≤ _
    nlinarith [mul_nonneg hs2 h2, mul_nonneg hc.le (mul_nonneg hs2 h2), mul_nonneg hc.le h2]
  have hF2 : Real.sqrt 2 * ψ.h₂ ≤ (Q 0).φ₁ := by
    show Real.sqrt 2 * (c * φ.h₂) ≤ _
    nlinarith [mul_nonneg hs2 h1, mul_nonneg hc.le (mul_nonneg hs2 h1), mul_nonneg hc.le h2]
  have hF3 : ψ.h₂ ≤ (Q 0).φ₂ := by
    show c * φ.h₂ ≤ _
    nlinarith [mul_nonneg hs2 h1, mul_nonneg hc.le (mul_nonneg hs2 h1), mul_nonneg hc.le (mul_nonneg hs2 h2)]
  have hdev : ∀ n ω, devLw F PL bf ψ n ω = c * devLw F PL bf φ n ω := fun n ω => by
    have hΦ : ∀ x, bf x * Φbar FL (F 0).C₀.QR ψ x = c * (bf x * Φbar FL (F 0).C₀.QR φ x) := fun x => by
      rw [Φbar_smul FL _ φ hc.le]; ring
    simp only [devLw, hΦ, integral_const_mul]
    simp only [ψ, RowFn.smul]
    rw [mul_sub, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by ring
  have hs : Tendsto (fun n => (Q n).s) atTop atTop := by
    simp only [Est.Consts.s]; exact Real.tendsto_sqrt_atTop.comp S.hn
  have hb : ∀ ε : ℝ, 0 < ε → ∃ c' b : ℝ, ∃ a : ENNReal, a ≤ ENNReal.ofReal ε ∧
      ∀ n (t : ℝ), 0 < t → Pn PL PR n {ω | (c' + t) / (Q n).s ≤ |devLw F PL bf ψ n ω|} ≤
        a + ENNReal.ofReal (b / t ^ 2) := by
    intro ε hε
    have hg := (tendsto_err0 F PL PR).add
      (tendsto_ofReal_div_sq (variance (fun x => bf x * Φbar FL (F 0).C₀.QR ψ x) PL))
    rw [add_zero] at hg
    obtain ⟨R, hR1, hR2⟩ := ((hg.eventually (ge_mem_nhds (ENNReal.ofReal_pos.2 hε))).and
      (eventually_gt_atTop 0)).exists
    exact ⟨_, _, _, hR1, fun n t ht => seq_boundw S ψ hF1 hF2 hF3 hbm hb0 hb1 hR2 n ht⟩
  have key := W2.tendsto_of_scaled_bound (P := Pn PL PR) (fun n => devLw F PL bf ψ n) hs hb (mul_pos hc hτ)
  refine key.congr fun n => ?_
  congr 1
  ext ω
  simp only [Set.mem_ofPred_eq, hdev, abs_mul, abs_of_pos hc]
  exact mul_le_mul_iff_of_pos_left hc

/-- The deviation `n⁻¹Σ_i h(ξ_i, ℓ_i(x₁)) − E h(ξ, ℓ*)` for a test function of the row and its input. -/
noncomputable def devJ (F : ∀ n, IIDFam (Q n) FL FR (Λ n) (N n)) (PL : Measure ΞL)
    (h : ΞL × EuclideanSpace ℝ K → ℝ) (n : ℕ) (ω : ((ι n → ΞL) × (κ n → ΞR)) × (Fin (N n + 1) → ℝ)) : ℝ :=
  (Fintype.card (ι n) : ℝ)⁻¹ * ∑ i, h (ω.1.1 i, rowv F n ω i) - ∫ q, h q ∂(jointLaw FL (F 0).C₀.QR PL)

/-- **Weighted `cor:rowlaw` for bounded Lipschitz `a`**: `n⁻¹Σ_i b(ξ_i) a(ℓ_i(x₁)) → E b(ξ)a(ℓ*)` in probability. -/
theorem seq_tendsto_lip (S : SeqHyp F PL PR) {a : EuclideanSpace ℝ K → ℝ} {Ka : NNReal} (ha : LipschitzWith Ka a)
    {M : ℝ} (haM : ∀ y, |a y| ≤ M) {bf : ΞL → ℝ} (hbm : Measurable bf) (hb0 : ∀ x, 0 ≤ bf x)
    (hb1 : ∀ x, bf x ≤ 1) {τ : ℝ} (hτ : 0 < τ) :
    Tendsto (fun n => Pn PL PR n {ω | τ ≤ |devJ F PL (fun q => bf q.1 * a q.2) n ω|}) atTop (𝓝 0) := by
  obtain ⟨φ, hφ⟩ := W2.exists_rowFn_close ha haM (η := τ / 4) (by positivity)
  have hbabs : ∀ x, |bf x| ≤ 1 := fun x => by rw [abs_of_nonneg (hb0 x)]; exact hb1 x
  have hI := integral_jointLaw FL (F 0).C₀.QR PL S.hg4L φ hbm hbabs
  set J := jointLaw FL (F 0).C₀.QR PL
  have ham : Measurable a := ha.continuous.measurable
  have hφm : Measurable φ.φ := (continuous_rowFn φ).measurable
  have hia : Integrable (fun q : ΞL × EuclideanSpace ℝ K => bf q.1 * a q.2) J :=
    (integrable_const M).mono' ((hbm.comp measurable_fst).mul (ham.comp measurable_snd)).aestronglyMeasurable
      (ae_of_all _ fun q => by
        rw [Real.norm_eq_abs, abs_mul]
        exact (mul_le_of_le_one_left (abs_nonneg _) (hbabs _)).trans (haM _))
  have hiφ : Integrable (fun q : ΞL × EuclideanSpace ℝ K => bf q.1 * φ.φ q.2) J :=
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
  have hdiff : ∀ q : ΞL × EuclideanSpace ℝ K, |bf q.1 * a q.2 - bf q.1 * φ.φ q.2| ≤ τ / 4 := fun q => by
    rw [← mul_sub, abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hbabs _)).trans (hφ q.2)
  have key : ∀ n ω, |devJ F PL (fun q => bf q.1 * a q.2) n ω| ≤ |devLw F PL bf φ n ω| + τ / 2 := by
    intro n ω
    have h1 : |(Fintype.card (ι n) : ℝ)⁻¹ * ∑ i, (bf (ω.1.1 i) * a (rowv F n ω i) -
        bf (ω.1.1 i) * φ.φ (rowv F n ω i))| ≤ τ / 4 :=
      abs_avg_le _ (by positivity) fun i => hdiff (ω.1.1 i, rowv F n ω i)
    have h2 : |∫ q, (bf q.1 * a q.2 - bf q.1 * φ.φ q.2) ∂J| ≤ τ / 4 := by
      have := norm_integral_le_of_norm_le_const (μ := J)
        (f := fun q : ΞL × EuclideanSpace ℝ K => bf q.1 * a q.2 - bf q.1 * φ.φ q.2) (C := τ / 4)
        (ae_of_all _ fun q => by rw [Real.norm_eq_abs]; exact hdiff q)
      rw [probReal_univ, mul_one, Real.norm_eq_abs] at this
      exact this
    rw [integral_sub hia hiφ] at h2
    have e : devJ F PL (fun q => bf q.1 * a q.2) n ω = devLw F PL bf φ n ω +
        (Fintype.card (ι n) : ℝ)⁻¹ * ∑ i, (bf (ω.1.1 i) * a (rowv F n ω i) -
          bf (ω.1.1 i) * φ.φ (rowv F n ω i)) -
        (∫ q, bf q.1 * a q.2 ∂J - ∫ q, bf q.1 * φ.φ q.2 ∂J) := by
      simp only [devJ, devLw, Finset.sum_sub_distrib, hI]
      ring
    rw [e]
    have := abs_add_le (devLw F PL bf φ n ω) ((Fintype.card (ι n) : ℝ)⁻¹ * ∑ i, (bf (ω.1.1 i) *
      a (rowv F n ω i) - bf (ω.1.1 i) * φ.φ (rowv F n ω i)))
    have := abs_sub (devLw F PL bf φ n ω + (Fintype.card (ι n) : ℝ)⁻¹ * ∑ i, (bf (ω.1.1 i) *
      a (rowv F n ω i) - bf (ω.1.1 i) * φ.φ (rowv F n ω i)))
      (∫ q, bf q.1 * a q.2 ∂J - ∫ q, bf q.1 * φ.φ q.2 ∂J)
    linarith
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (seq_tendstow S φ hbm hb0 hb1 (half_pos hτ)) (fun _ => bot_le) fun n => measure_mono fun ω hω => ?_
  simp only [Set.mem_ofPred_eq] at hω ⊢
  linarith [key n ω]

/-- **`thm:obs-w2`(ii) for test functions of `(ξ_i, ℓ_i)` jointly, `L`-rows**: for every measurable `h` on
`Ξ_L × ℝ^k` that is bounded and Lipschitz in the row variable uniformly in `ξ`,
`n⁻¹Σ_i h(ξ_i, ℓ_i(x₁)) → E h(ξ, ℓ*)` in probability. -/
theorem seq_tendsto_joint (S : SeqHyp F PL PR) {h : ΞL × EuclideanSpace ℝ K → ℝ} (hm : Measurable h)
    {M : ℝ} (hM : ∀ q, |h q| ≤ M) {L : ℝ} (hL : ∀ x y y', |h (x, y) - h (x, y')| ≤ L * dist y y')
    {τ : ℝ} (hτ : 0 < τ) :
    Tendsto (fun n => Pn PL PR n {ω | τ ≤ |devJ F PL h n ω|}) atTop (𝓝 0) := by
  set J := jointLaw FL (F 0).C₀.QR PL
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
  obtain ⟨N, hN⟩ : ∃ N : ℕ, ∫ q, Set.indicator {q : ΞL × EuclideanSpace ℝ K | (N : ℝ) < ‖q.2‖}
      (fun _ => (1 : ℝ)) q ∂J < τ / (16 * M') :=
    ((tendsto_order.1 (tendsto_tail_snd J)).2 _ (by positivity)).exists
  obtain ⟨t, htK, hcov⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ K) N).elim_nhds_subcover
    (fun x => Metric.ball x (δ / 2)) (fun x _ => Metric.ball_mem_nhds x (by positivity))
  have hSi : Integrable (fun q : ΞL × EuclideanSpace ℝ K => 1 - ∑ c : t, W2.pou t δ c q.2) J :=
    (integrable_const (1 : ℝ)).mono' (measurable_const.sub (Finset.measurable_sum _ fun c _ =>
      (W2.continuous_pou t δ c).measurable.comp measurable_snd)).aestronglyMeasurable
      (ae_of_all _ fun q => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 (W2.sum_pou_le_one t δ q.2))]
        linarith [sum_nonneg fun c (_ : c ∈ univ) => W2.pou_nonneg t δ c q.2])
  have htail : 2 * M' * ∫ q, (1 - ∑ c : t, W2.pou t δ c q.2) ∂J ≤ τ / 8 := by
    have hle : ∫ q, (1 - ∑ c : t, W2.pou t δ c q.2) ∂J ≤
        ∫ q, Set.indicator {q : ΞL × EuclideanSpace ℝ K | (N : ℝ) < ‖q.2‖} (fun _ => (1 : ℝ)) q ∂J := by
      refine integral_mono hSi ((integrable_const (1 : ℝ)).indicator (measurableSet_lt measurable_const
        (continuous_norm.measurable.comp measurable_snd))) fun q => ?_
      by_cases hq : q ∈ {q : ΞL × EuclideanSpace ℝ K | (N : ℝ) < ‖q.2‖}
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
  set b : t → ΞL → ℝ := fun c x => (h (x, (c : EuclideanSpace ℝ K)) + M') / (2 * M')
  have hbm : ∀ c : t, Measurable (b c) := fun c =>
    ((hm.comp (measurable_id.prodMk measurable_const)).add_const _).div_const _
  have hb0 : ∀ c x, 0 ≤ b c x := fun c x => div_nonneg (by linarith [(abs_le.1 (hM' (x, (c : _)))).1])
    (by positivity)
  have hb1 : ∀ c x, b c x ≤ 1 := fun c x => by
    rw [div_le_one (by positivity)]; linarith [(abs_le.1 (hM' (x, (c : EuclideanSpace ℝ K)))).2]
  have hpb : ∀ (c : t) y, |W2.pou t δ c y| ≤ 1 := fun c y => by
    rw [abs_of_nonneg (W2.pou_nonneg t δ c y)]; exact W2.pou_le_one t δ c y
  have hP1 : ∀ c : t, Tendsto (fun n => Pn PL PR n
      {ω | σ ≤ |devJ F PL (fun q => (1 : ℝ) * W2.pou t δ c q.2) n ω|}) atTop (𝓝 0) := fun c =>
    seq_tendsto_lip S (W2.lipschitz_pou t hδ c) (hpb c) measurable_const (fun _ => zero_le_one)
      (fun _ => le_rfl) hσ
  have hP2 : ∀ c : t, Tendsto (fun n => Pn PL PR n
      {ω | σ ≤ |devJ F PL (fun q => b c q.1 * W2.pou t δ c q.2) n ω|}) atTop (𝓝 0) := fun c =>
    seq_tendsto_lip S (W2.lipschitz_pou t hδ c) (hpb c) (hbm c) (hb0 c) (hb1 c) hσ
  -- the deviation is controlled by these
  have hdev : ∀ n ω, ∀ f : ΞL × EuclideanSpace ℝ K → ℝ, Measurable f →
      ∫ q, f q ∂(empM (fun i => (ω.1.1 i, rowv F n ω i))) - ∫ q, f q ∂J = devJ F PL f n ω :=
    fun n ω f hf => by rw [integral_empM' _ hf]; rfl
  have hsub : ∀ n, {ω | τ ≤ |devJ F PL h n ω|} ⊆
      (⋃ c : t, {ω | σ ≤ |devJ F PL (fun q => (1 : ℝ) * W2.pou t δ c q.2) n ω|}) ∪
        ⋃ c : t, {ω | σ ≤ |devJ F PL (fun q => b c q.1 * W2.pou t δ c q.2) n ω|} := fun n ω hω => by
    have := empM_prob (fun i => (ω.1.1 i, rowv F n ω i))
    by_contra hc
    simp only [Set.mem_union, Set.mem_iUnion, Set.mem_ofPred_eq, not_or, not_exists, not_le] at hc hω
    obtain ⟨h1, h2⟩ := hc
    have hb := W2.joint_approx (empM (fun i => (ω.1.1 i, rowv F n ω i))) J t hδ hm hM0 hM' hL0 hL'
    have hpm : ∀ c : t, Measurable fun q : ΞL × EuclideanSpace ℝ K => W2.pou t δ c q.2 := fun c =>
      (W2.continuous_pou t δ c).measurable.comp measurable_snd
    rw [hdev n ω h hm] at hb
    have e1 : ∀ c : t, ∫ q, W2.pou t δ c q.2 ∂(empM (fun i => (ω.1.1 i, rowv F n ω i))) -
        ∫ q, W2.pou t δ c q.2 ∂J = devJ F PL (fun q => (1 : ℝ) * W2.pou t δ c q.2) n ω := fun c => by
      simp only [one_mul]; exact hdev n ω _ (hpm c)
    have e2 : ∀ c : t, ∫ q, (h (q.1, (c : EuclideanSpace ℝ K)) + M') / (2 * M') * W2.pou t δ c q.2
          ∂(empM (fun i => (ω.1.1 i, rowv F n ω i))) -
        ∫ q, (h (q.1, (c : EuclideanSpace ℝ K)) + M') / (2 * M') * W2.pou t δ c q.2 ∂J =
        devJ F PL (fun q => b c q.1 * W2.pou t δ c q.2) n ω := fun c =>
      hdev n ω _ ((hbm c).comp measurable_fst |>.mul (hpm c))
    simp only [e1, e2] at hb
    have hs : ∑ c : t, (|devJ F PL (fun q => (1 : ℝ) * W2.pou t δ c q.2) n ω| +
        |devJ F PL (fun q => b c q.1 * W2.pou t δ c q.2) n ω|) ≤ k * (2 * σ) := by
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

end SeqW

end FrozenCGMT.Bridge
