/-
Paper I, Section 9 (`sec:gordon`), `prop:gordon` (Step 4 and bundled theorem):
under (A1)–(A3), `Q_L, Q_R ≻ 0`, and `(C_∞)` (`I - DΘ_∞(θ*)` invertible):
1. `gordon_step4_v0`: `(Ω_aux(x₀) - (V(0) + n c⋆)) / √n = O_p(1)`.
2. `gordon_step4_diff`: `|Ω_aux(x₀) - Ω_aux(x°)| = O_p(1)` via the first-order MVT along `[x°, x₀]`.
3. `prop_gordon`: bundled statement of `prop:gordon` combining Steps 1–4.
-/
import FrozenCGMT.Gaussian.GordonMain

open Matrix Finset Filter Topology Metric MeasureTheory ProbabilityTheory RealInnerProductSpace
open scoped MatrixOrder NNReal ENNReal

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxSynthPendingDepth 3

namespace FrozenCGMT.Gauss

open FrozenCGMT.Bridge

section Value

variable {ι₀ κ₀ K : Type*} [Fintype ι₀] [Fintype κ₀] [Fintype K]
  [DecidableEq ι₀] [DecidableEq κ₀] [DecidableEq K]
  {ΞL ΞR : Type*} [TopologicalSpace ΞL] [TopologicalSpace ΞR] [MeasurableSpace ΞL]
  [MeasurableSpace ΞR] [OpensMeasurableSpace ΞL] [OpensMeasurableSpace ΞR]
  [SecondCountableTopology ΞL] [SecondCountableTopology ΞR]

local notation "EK" => EuclideanSpace ℝ K

/-! ### `s = 0` value `V₀`, constant `c⋆`, and `BddP` helpers -/

/-- The `s = 0` decoupled value `V(0) = Ω_0(x₀)` for given `(L, R)`:
`√α tr(gᵀ R Q_L^{1/2}) + tr(hᵀ L Q_R^{1/2}) + ∑ f^L + ∑ f^R + ½ n tr(t_L Γ_L) + ½ p tr(t_R Γ_R)`. -/
noncomputable def omegaZero {n p : ℕ} (α : ℝ) (QL QR tL tR : Matrix K K ℝ)
    (g : Matrix (Fin p) K ℝ) (h : Matrix (Fin n) K ℝ)
    (fL : Fin n → (K → ℝ) → ℝ) (fR : Fin p → (K → ℝ) → ℝ)
    (L : Fin n → K → ℝ) (R : Fin p → K → ℝ) : ℝ :=
  Real.sqrt α * trace (gᵀ * Matrix.of R * CFC.sqrt QL) +
  trace (hᵀ * Matrix.of L * CFC.sqrt QR) +
  (∑ i : Fin n, fL i (L i)) + (∑ j : Fin p, fR j (R j)) +
  ((n : ℝ) / 2) * trace (tL * ΓL L) + ((p : ℝ) / 2) * trace (tR * ΓR R)

/-- The asymptotic value constant `c⋆ = ½ (tr(χ⁰_R Q_L) + tr(χ⁰_L Q_R))` of `PopSol`. -/
noncomputable def cstarPop {Q : Est.Consts ι₀ κ₀} {FL : RowSide ΞL K} {FR : RowSide ΞR K}
    {PL : Measure ΞL} {PR : Measure ΞR} (S : PopSol Q FL FR PL PR) : ℝ :=
  (1 / 2 : ℝ) * (trace (S.χR * S.QL) + trace (S.χL * S.QR))

/-- Exact algebraic identity:
`Ω_aux(L, R) - (Ω_0(L, R) + n c⋆)` splits into the square-root differences and the Onsager
deviation from `(Q_L, Q_R)`. -/
lemma omegaAux_sub_omegaZero_cstar {Q : Est.Consts ι₀ κ₀} {FL : RowSide ΞL K} {FR : RowSide ΞR K}
    {PL : Measure ΞL} {PR : Measure ΞR} (S : PopSol Q FL FR PL PR)
    {n p : ℕ} (hnp : (n : ℝ) = Q.α * (p : ℝ))
    (g : Matrix (Fin p) K ℝ) (h : Matrix (Fin n) K ℝ)
    (fL : Fin n → (K → ℝ) → ℝ) (fR : Fin p → (K → ℝ) → ℝ)
    (L : Fin n → K → ℝ) (R : Fin p → K → ℝ) :
    omegaAux Q.α g h fL fR (L, R) -
      (omegaZero Q.α S.QL S.QR (S.tL : Matrix K K ℝ) (S.tR : Matrix K K ℝ) g h fL fR L R +
        (n : ℝ) * cstarPop S) =
    Real.sqrt Q.α * trace (gᵀ * Matrix.of R * (CFC.sqrt (ΓL L) - CFC.sqrt S.QL)) +
    trace (hᵀ * Matrix.of L * (CFC.sqrt (ΓR R) - CFC.sqrt S.QR)) -
    ((n : ℝ) / 2) * trace ((S.tL : Matrix K K ℝ) * (ΓL L - S.QL)) -
    ((p : ℝ) / 2) * trace ((S.tR : Matrix K K ℝ) * (ΓR R - S.QR)) := by
  have htL : (S.tL : Matrix K K ℝ) = -S.χR := by
    rw [S.χR_eq, neg_neg]
  have htR : (S.tR : Matrix K K ℝ) = -(Q.α • S.χL) := by
    rw [S.αχL_eq, neg_neg]
  have hc : (n : ℝ) * cstarPop S =
      -((n : ℝ) / 2) * trace ((S.tL : Matrix K K ℝ) * S.QL) -
      ((p : ℝ) / 2) * trace ((S.tR : Matrix K K ℝ) * S.QR) := by
    rw [cstarPop, htL, htR, Matrix.neg_mul, trace_neg, Matrix.neg_mul, Matrix.smul_mul,
      trace_neg, trace_smul, smul_eq_mul, hnp]
    ring
  unfold omegaAux psiOld omegaZero
  rw [hc, Matrix.mul_sub, trace_sub, Matrix.mul_sub, trace_sub,
    Matrix.mul_sub, trace_sub, Matrix.mul_sub, trace_sub]
  ring

/-- `BddP` transfers across an event whose complement has probability `→ 0`. -/
lemma BddP.of_ev_le {Ω : ℕ → Type*} [∀ m, MeasurableSpace (Ω m)]
    {P : ∀ m, Measure (Ω m)} [∀ m, IsProbabilityMeasure (P m)]
    {Z W : ∀ m, Ω m → ℝ} {Bad : ∀ m, Set (Ω m)}
    (hBad : Tendsto (fun m => (P m).real (Bad m)) atTop (𝓝 0))
    (hW : BddP P W)
    (hle : ∀ᶠ m in atTop, ∀ ω, ω ∉ Bad m → |Z m ω| ≤ |W m ω|) :
    BddP P Z := by
  intro ε hε
  obtain ⟨C, hC⟩ := hW (ε / 2) (half_pos hε)
  refine ⟨C, (hC.and (hle.and (hBad.eventually (ge_mem_nhds (half_pos hε))))).mono fun m ⟨hm1, hm2, hm3⟩ => ?_⟩
  have hsub : {ω | C < |Z m ω|} ⊆ Bad m ∪ {ω | C < |W m ω|} := fun ω hω => by
    by_cases hb : ω ∈ Bad m
    · exact Or.inl hb
    · exact Or.inr (lt_of_lt_of_le hω (hm2 ω hb))
  calc (P m).real {ω | C < |Z m ω|}
      ≤ (P m).real (Bad m ∪ {ω | C < |W m ω|}) := measureReal_mono hsub
    _ ≤ (P m).real (Bad m) + (P m).real {ω | C < |W m ω|} := measureReal_union_le _ _
    _ ≤ ε / 2 + ε / 2 := add_le_add hm3 hm1
    _ = ε := by ring

lemma BddP.sqrt_of_nonneg {Ω : ℕ → Type*} [∀ m, MeasurableSpace (Ω m)]
    {P : ∀ m, Measure (Ω m)} [∀ m, IsProbabilityMeasure (P m)]
    {Z : ∀ m, Ω m → ℝ} (hZ0 : ∀ m ω, 0 ≤ Z m ω) (hZ : BddP P Z) :
    BddP P (fun m ω => Real.sqrt (Z m ω)) := by
  have h1 := (BddP.const (P := P) (1 : ℝ)).add hZ
  refine h1.of_le (Eventually.of_forall fun m ω => ?_)
  have ha := hZ0 m ω
  rw [abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg (by linarith)]
  have hsq : (Real.sqrt (Z m ω)) ^ 2 ≤ (1 + Z m ω) ^ 2 := by
    rw [Real.sq_sqrt ha]; nlinarith
  exact le_of_sq_le_sq hsq (by linarith)

/-! ### Elementary matrix / trace / Frobenius norm inequalities -/

private lemma abs_trace_mul_le (A B : Matrix K K ℝ) :
    |trace (A * B)| ≤ (Fintype.card K : ℝ) ^ 2 * ‖Matrix.of.symm A‖ * ‖Matrix.of.symm B‖ := by
  have hA : ∀ a b, |A a b| ≤ ‖Matrix.of.symm A‖ := fun a b =>
    (norm_le_pi_norm (Matrix.of.symm A a) b).trans (norm_le_pi_norm (Matrix.of.symm A) a)
  have hB : ∀ a b, |B a b| ≤ ‖Matrix.of.symm B‖ := fun a b =>
    (norm_le_pi_norm (Matrix.of.symm B a) b).trans (norm_le_pi_norm (Matrix.of.symm B) a)
  calc |trace (A * B)| = |∑ a : K, ∑ b : K, A a b * B b a| := by
        simp [trace, diag_apply, Matrix.mul_apply]
    _ ≤ ∑ a : K, |∑ b : K, A a b * B b a| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ a : K, ∑ b : K, |A a b * B b a| := Finset.sum_le_sum fun a _ => Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _a : K, ∑ _b : K, ‖Matrix.of.symm A‖ * ‖Matrix.of.symm B‖ :=
        Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => by
          rw [abs_mul]; exact mul_le_mul (hA a b) (hB b a) (abs_nonneg _) (norm_nonneg _)
    _ = (Fintype.card K : ℝ) ^ 2 * ‖Matrix.of.symm A‖ * ‖Matrix.of.symm B‖ := by
        simp [Finset.sum_const, nsmul_eq_mul]; ring

private lemma abs_trace_t_mul_mul_le {m : ℕ}
    (A B : Matrix (Fin m) K ℝ) (C : Matrix K K ℝ) :
    |trace (Aᵀ * B * C)| ≤
      (Fintype.card K : ℝ) ^ 2 * ‖Matrix.of.symm C‖ *
        (∑ j : Fin m, (‖WithLp.toLp 2 (A j)‖ ^ 2 + ‖WithLp.toLp 2 (B j)‖ ^ 2)) := by
  have hC : ∀ b a, |C b a| ≤ ‖Matrix.of.symm C‖ := fun b a =>
    (norm_le_pi_norm (Matrix.of.symm C b) a).trans (norm_le_pi_norm (Matrix.of.symm C) b)
  have hab : ∀ (j : Fin m) (a b : K), |A j a * B j b| ≤
      ‖WithLp.toLp 2 (A j)‖ ^ 2 + ‖WithLp.toLp 2 (B j)‖ ^ 2 := fun j a b => by
    rw [abs_mul]
    have ha : |A j a| ≤ ‖WithLp.toLp 2 (A j)‖ := PiLp.norm_apply_le (WithLp.toLp 2 (A j)) a
    have hb : |B j b| ≤ ‖WithLp.toLp 2 (B j)‖ := PiLp.norm_apply_le (WithLp.toLp 2 (B j)) b
    have hmul : |A j a| * |B j b| ≤ ‖WithLp.toLp 2 (A j)‖ * ‖WithLp.toLp 2 (B j)‖ :=
      mul_le_mul ha hb (abs_nonneg _) (norm_nonneg _)
    nlinarith [sq_nonneg (‖WithLp.toLp 2 (A j)‖ - ‖WithLp.toLp 2 (B j)‖)]
  have htr : trace (Aᵀ * B * C) = ∑ a : K, ∑ b : K, (∑ j : Fin m, A j a * B j b) * C b a := by
    simp only [trace, diag_apply, Matrix.mul_apply, transpose_apply]
  rw [htr]
  calc |∑ a : K, ∑ b : K, (∑ j : Fin m, A j a * B j b) * C b a|
      ≤ ∑ a : K, ∑ b : K, |(∑ j : Fin m, A j a * B j b) * C b a| :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ _a : K, ∑ _b : K, ‖Matrix.of.symm C‖ *
          (∑ j : Fin m, (‖WithLp.toLp 2 (A j)‖ ^ 2 + ‖WithLp.toLp 2 (B j)‖ ^ 2)) := by
        refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
        rw [abs_mul, mul_comm]
        exact mul_le_mul (hC b a)
          ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => hab j a b))
          (abs_nonneg _) (norm_nonneg _)
    _ = (Fintype.card K : ℝ) ^ 2 * ‖Matrix.of.symm C‖ *
          (∑ j : Fin m, (‖WithLp.toLp 2 (A j)‖ ^ 2 + ‖WithLp.toLp 2 (B j)‖ ^ 2)) := by
        simp [Finset.sum_const, nsmul_eq_mul]; ring

private lemma norm_mulVec_le_of_mat (M : Matrix K K ℝ) (v : EK) :
    ‖WithLp.toLp 2 (M *ᵥ WithLp.ofLp v)‖ ≤ (Fintype.card K : ℝ) * ‖Matrix.of.symm M‖ * ‖v‖ := by
  have heq : WithLp.toLp 2 (M *ᵥ WithLp.ofLp v) = mclm M v := by
    ext a; simp [mclm_apply, mulVec, dotProduct]
  rw [heq]
  have hop : ‖mclm M‖ ≤ (Fintype.card K : ℝ) * ‖Matrix.of.symm M‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u => ?_
    rw [EuclideanSpace.norm_eq]
    have hsq : ∑ a : K, ‖(mclm M u) a‖ ^ 2 ≤ ((Fintype.card K : ℝ) * ‖Matrix.of.symm M‖ * ‖u‖) ^ 2 := by
      have ha : ∀ a : K, |(mclm M u) a| ≤ (Fintype.card K : ℝ) * ‖Matrix.of.symm M‖ * ‖u‖ := fun a => by
        simp only [mclm_apply]
        calc |∑ b : K, M a b * u b| ≤ ∑ b : K, |M a b * u b| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _b : K, ‖Matrix.of.symm M‖ * ‖u‖ := Finset.sum_le_sum fun b _ => by
              rw [abs_mul]
              exact mul_le_mul
                ((norm_le_pi_norm (Matrix.of.symm M a) b).trans (norm_le_pi_norm (Matrix.of.symm M) a))
                (PiLp.norm_apply_le u b) (abs_nonneg _) (norm_nonneg _)
          _ = (Fintype.card K : ℝ) * ‖Matrix.of.symm M‖ * ‖u‖ := by
              simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
      have hcard : (Fintype.card K : ℝ) ≤ (Fintype.card K : ℝ) ^ 2 := by
        have hk : (0 : ℝ) ≤ Fintype.card K := Nat.cast_nonneg _
        by_cases h0 : Fintype.card K = 0
        · simp [h0]
        · have h1 : (1 : ℝ) ≤ Fintype.card K := by exact_mod_cast Nat.pos_of_ne_zero h0
          nlinarith
      -- Wait: better bound using `‖u‖` directly: `∑_a (∑_b M_ab u_b)² ≤ ∑_a (∑_b M_ab²)(∑_b u_b²) ≤ k² ‖M‖² ‖u‖²`!
      calc ∑ a : K, ‖(mclm M u) a‖ ^ 2
          = ∑ a : K, (∑ b : K, M a b * u b) ^ 2 := by
              refine Finset.sum_congr rfl fun a _ => ?_
              simp [mclm_apply, Real.norm_eq_abs, sq_abs]
        _ ≤ ∑ a : K, (∑ b : K, (M a b) ^ 2) * (∑ b : K, (u b) ^ 2) :=
              Finset.sum_le_sum fun a _ => Finset.sum_mul_sq_le_sq_mul_sq _ _ _
        _ ≤ ∑ _a : K, ((Fintype.card K : ℝ) * ‖Matrix.of.symm M‖ ^ 2) * ‖u‖ ^ 2 := by
              refine Finset.sum_le_sum fun a _ => mul_le_mul ?_ ?_ (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
              · calc ∑ b : K, (M a b) ^ 2 ≤ ∑ _b : K, ‖Matrix.of.symm M‖ ^ 2 :=
                    Finset.sum_le_sum fun b _ => by
                      have h1 : |M a b| ≤ ‖Matrix.of.symm M‖ :=
                        (norm_le_pi_norm (Matrix.of.symm M a) b).trans (norm_le_pi_norm (Matrix.of.symm M) a)
                      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
                  _ = (Fintype.card K : ℝ) * ‖Matrix.of.symm M‖ ^ 2 := by simp
              · rw [EuclideanSpace.norm_sq_eq]
                refine le_of_eq (Finset.sum_congr rfl fun b _ => ?_)
                rw [Real.norm_eq_abs, sq_abs]
        _ = ((Fintype.card K : ℝ) * ‖Matrix.of.symm M‖ * ‖u‖) ^ 2 := by
              simp [Finset.sum_const, nsmul_eq_mul]; ring
    exact Real.sqrt_le_iff.2 ⟨by positivity, hsq⟩
  exact ((mclm M).le_opNorm v).trans (mul_le_mul_of_nonneg_right hop (norm_nonneg v))

private lemma sum_mul_le_sqrt_mul_sqrt {m : ℕ} (a b : Fin m → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) :
    ∑ i : Fin m, a i * b i ≤ Real.sqrt (∑ i : Fin m, (a i) ^ 2) * Real.sqrt (∑ i : Fin m, (b i) ^ 2) := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin m)) a b
  have h1 : 0 ≤ ∑ i : Fin m, a i * b i := Finset.sum_nonneg fun i _ => mul_nonneg (ha i) (hb i)
  have h2 : 0 ≤ Real.sqrt (∑ i : Fin m, (a i) ^ 2) * Real.sqrt (∑ i : Fin m, (b i) ^ 2) := by positivity
  refine le_of_sq_le_sq ?_ h2
  rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  exact hcs

/-! ### Lipschitz bounds for `matSqrtSym`, `tildeSL_s`, `tildeSR_s` on `closedBall θ* r₀` -/

private lemma exists_lip_gordon_maps {Q : Est.Consts ι₀ κ₀} {FL : RowSide ΞL K} {FR : RowSide ΞR K}
    {PL : Measure ΞL} {PR : Measure ΞR} (S : PopSol Q FL FR PL PR)
    {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hball : ∀ θ ∈ ball (thetaStar S) (2 * r₀),
      (Matrix.of θ.1.1).PosDef ∧ (Matrix.of θ.2.1.1).PosDef ∧
      ‖(2 : ℝ) • symCLM (tildeSL_s Q.α θ) - mclm (S.tL : Matrix K K ℝ)‖ ≤ Q.μ / 2 ∧
      ‖(2 : ℝ) • symCLM (tildeSR_s Q.α θ) - mclm (S.tR : Matrix K K ℝ)‖ ≤ Q.μ / 2) :
    ∃ M ≥ 0, ∀ θ₁ ∈ closedBall (thetaStar S) r₀, ∀ θ₂ ∈ closedBall (thetaStar S) r₀,
      ‖tildeSL_s Q.α θ₁‖ ≤ M ∧
      ‖tildeSR_s Q.α θ₁‖ ≤ M ∧
      ‖matSqrtSym θ₁.1 - matSqrtSym θ₂.1‖ ≤ M * ‖θ₁ - θ₂‖ ∧
      ‖matSqrtSym θ₁.2.1 - matSqrtSym θ₂.2.1‖ ≤ M * ‖θ₁ - θ₂‖ ∧
      ‖tildeSL_s Q.α θ₁ - tildeSL_s Q.α θ₂‖ ≤ M * ‖θ₁ - θ₂‖ ∧
      ‖tildeSR_s Q.α θ₁ - tildeSR_s Q.α θ₂‖ ≤ M * ‖θ₁ - θ₂‖ := by
  have hsub : closedBall (thetaStar S) r₀ ⊆ ball (thetaStar S) (2 * r₀) := fun θ hθ => by
    rw [mem_closedBall] at hθ; rw [mem_ball]; linarith
  have hK : IsCompact (closedBall (thetaStar S) r₀) := isCompact_closedBall _ _
  have hC_sq1 : ContDiffOn ℝ 1 (fun θ : ColSpace K => matSqrtSym θ.1) (ball (thetaStar S) (2 * r₀)) :=
    fun θ hθ => ((contDiffAt_matSqrtSym (hball θ hθ).1).comp θ contDiffAt_fst).of_le (by simp) |>.contDiffWithinAt
  have hC_sq2 : ContDiffOn ℝ 1 (fun θ : ColSpace K => matSqrtSym θ.2.1) (ball (thetaStar S) (2 * r₀)) :=
    fun θ hθ => ((contDiffAt_matSqrtSym (hball θ hθ).2.1).comp θ
      (contDiffAt_fst.comp θ contDiffAt_snd)).of_le (by simp) |>.contDiffWithinAt
  have hC_sL : ContDiffOn ℝ 1 (tildeSL_s Q.α) (ball (thetaStar S) (2 * r₀)) :=
    fun θ hθ => ((contDiffAt_tildeSL_s Q.α (hball θ hθ).1).of_le (by simp)).contDiffWithinAt
  have hC_sR : ContDiffOn ℝ 1 (tildeSR_s Q.α) (ball (thetaStar S) (2 * r₀)) :=
    fun θ hθ => ((contDiffAt_tildeSR_s Q.α (hball θ hθ).2.1).of_le (by simp)).contDiffWithinAt
  have hbd_of : ∀ (f : ColSpace K → SymMat K), ContDiffOn ℝ 1 f (ball (thetaStar S) (2 * r₀)) →
      ∃ C ≥ 0, (∀ θ ∈ closedBall (thetaStar S) r₀, ‖f θ‖ ≤ C) ∧
        (∀ θ₁ ∈ closedBall (thetaStar S) r₀, ∀ θ₂ ∈ closedBall (thetaStar S) r₀,
          ‖f θ₁ - f θ₂‖ ≤ C * ‖θ₁ - θ₂‖) := by
    intro f hf
    have hfc : ContinuousOn f (closedBall (thetaStar S) r₀) := hf.continuousOn.mono hsub
    have hdfc : ContinuousOn (fderiv ℝ f) (closedBall (thetaStar S) r₀) :=
      (hf.continuousOn_fderiv_of_isOpen isOpen_ball le_rfl).mono hsub
    obtain ⟨C1, hC1⟩ := hK.exists_bound_of_continuousOn hfc
    obtain ⟨C2, hC2⟩ := hK.exists_bound_of_continuousOn hdfc
    refine ⟨max (max C1 C2) 0, le_max_right _ _,
      fun θ hθ => (hC1 θ hθ).trans ((le_max_left _ _).trans (le_max_left _ _)),
      fun θ₁ hθ₁ θ₂ hθ₂ => ?_⟩
    have hbd' : ∀ θ ∈ closedBall (thetaStar S) r₀, ‖fderiv ℝ f θ‖ ≤ max (max C1 C2) 0 := fun θ hθ =>
      (hC2 θ hθ).trans ((le_max_right _ _).trans (le_max_left _ _))
    exact (convex_closedBall (thetaStar S) r₀).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun θ hθ => ((hf.contDiffAt (isOpen_ball.mem_nhds (hsub hθ))).differentiableAt (by norm_num)).hasFDerivAt.hasFDerivWithinAt)
      hbd' hθ₂ hθ₁
  obtain ⟨M1, hM1, _, hL1⟩ := hbd_of _ hC_sq1
  obtain ⟨M2, hM2, _, hL2⟩ := hbd_of _ hC_sq2
  obtain ⟨M3, hM3, hB3, hL3⟩ := hbd_of _ hC_sL
  obtain ⟨M4, hM4, hB4, hL4⟩ := hbd_of _ hC_sR
  set M := max (max M1 M2) (max M3 M4)
  refine ⟨M, by positivity, fun θ₁ hθ₁ θ₂ hθ₂ => ⟨?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · exact (hB3 θ₁ hθ₁).trans ((le_max_left _ _).trans (le_max_right _ _))
  · exact (hB4 θ₁ hθ₁).trans ((le_max_right _ _).trans (le_max_right _ _))
  · exact (hL1 θ₁ hθ₁ θ₂ hθ₂).trans (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_left _ _)) (norm_nonneg _))
  · exact (hL2 θ₁ hθ₁ θ₂ hθ₂).trans (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_left _ _)) (norm_nonneg _))
  · exact (hL3 θ₁ hθ₁ θ₂ hθ₂).trans (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) (norm_nonneg _))
  · exact (hL4 θ₁ hθ₁ θ₂ hθ₂).trans (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) (norm_nonneg _))

/-! ### Helper: `BddP` for i.i.d. averages over `gordonMeas` -/

private lemma mp_gordonL' (PL : Measure ΞL) (PR : Measure ΞR)
    [IsProbabilityMeasure PL] [IsProbabilityMeasure PR] (n p : ℕ) (i : Fin n) :
    MeasurePreserving (fun ω : GordonΩ ΞL ΞR K n p => ω.1 i)
      (gordonMeas PL PR n p) (PL.prod (stdGauss K)) :=
  (MeasureTheory.measurePreserving_eval (fun _ : Fin n => PL.prod (stdGauss K)) i).comp
    (MeasureTheory.measurePreserving_fst
      (μ := Measure.pi fun _ : Fin n => PL.prod (stdGauss K))
      (ν := Measure.pi fun _ : Fin p => PR.prod (stdGauss K)))

private lemma mp_gordonR' (PL : Measure ΞL) (PR : Measure ΞR)
    [IsProbabilityMeasure PL] [IsProbabilityMeasure PR] (n p : ℕ) (j : Fin p) :
    MeasurePreserving (fun ω : GordonΩ ΞL ΞR K n p => ω.2 j)
      (gordonMeas PL PR n p) (PR.prod (stdGauss K)) :=
  (MeasureTheory.measurePreserving_eval (fun _ : Fin p => PR.prod (stdGauss K)) j).comp
    (MeasureTheory.measurePreserving_snd
      (μ := Measure.pi fun _ : Fin n => PL.prod (stdGauss K))
      (ν := Measure.pi fun _ : Fin p => PR.prod (stdGauss K)))

private lemma integral_gordonL' (PL : Measure ΞL) (PR : Measure ΞR)
    [IsProbabilityMeasure PL] [IsProbabilityMeasure PR] (n p : ℕ) (i : Fin n)
    {g : ΞL × EK → ℝ} (hg : AEStronglyMeasurable g (PL.prod (stdGauss K))) :
    ∫ ω, g (ω.1 i) ∂(gordonMeas PL PR n p) = ∫ w, g w ∂(PL.prod (stdGauss K)) := by
  have hmp := mp_gordonL' (K := K) PL PR n p i
  rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable (by rwa [hmp.map_eq])]

private lemma integral_gordonR' (PL : Measure ΞL) (PR : Measure ΞR)
    [IsProbabilityMeasure PL] [IsProbabilityMeasure PR] (n p : ℕ) (j : Fin p)
    {g : ΞR × EK → ℝ} (hg : AEStronglyMeasurable g (PR.prod (stdGauss K))) :
    ∫ ω, g (ω.2 j) ∂(gordonMeas PL PR n p) = ∫ w, g w ∂(PR.prod (stdGauss K)) := by
  have hmp := mp_gordonR' (K := K) PL PR n p j
  rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable (by rwa [hmp.map_eq])]

private lemma bddP_avgL {PL : Measure ΞL} {PR : Measure ΞR}
    [IsProbabilityMeasure PL] [IsProbabilityMeasure PR]
    (nSeq pSeq : ℕ → ℕ)
    {φ : ΞL × EK → ℝ} (hφ0 : ∀ w, 0 ≤ φ w) (hφ : Integrable φ (PL.prod (stdGauss K))) :
    BddP (fun m => gordonMeas (K := K) PL PR (nSeq m) (pSeq m))
      (fun m ω => (nSeq m : ℝ)⁻¹ * ∑ i : Fin (nSeq m), φ (ω.1 i)) := by
  set M := ∫ w, φ w ∂(PL.prod (stdGauss K))
  have hM0 : 0 ≤ M := integral_nonneg hφ0
  refine BddP.of_integral (M := M) (fun m => ?_) (fun m => ?_)
  · have hi : ∀ i : Fin (nSeq m), Integrable (fun ω : GordonΩ ΞL ΞR K (nSeq m) (pSeq m) => φ (ω.1 i))
        (gordonMeas PL PR (nSeq m) (pSeq m)) := fun i =>
      (mp_gordonL' PL PR (nSeq m) (pSeq m) i).integrable_comp_of_integrable hφ
    exact (integrable_finsetSum _ fun i _ => hi i).const_mul _
  · have hnon : ∀ ω : GordonΩ ΞL ΞR K (nSeq m) (pSeq m),
        0 ≤ (nSeq m : ℝ)⁻¹ * ∑ i : Fin (nSeq m), φ (ω.1 i) := fun ω =>
      mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) (Finset.sum_nonneg fun i _ => hφ0 _)
    simp_rw [abs_of_nonneg (hnon _)]
    have hi : ∀ i : Fin (nSeq m), Integrable (fun ω : GordonΩ ΞL ΞR K (nSeq m) (pSeq m) => φ (ω.1 i))
        (gordonMeas PL PR (nSeq m) (pSeq m)) := fun i =>
      (mp_gordonL' PL PR (nSeq m) (pSeq m) i).integrable_comp_of_integrable hφ
    rw [MeasureTheory.integral_const_mul, integral_finsetSum _ fun i _ => hi i]
    have hval : ∀ i : Fin (nSeq m),
        ∫ ω, φ (ω.1 i) ∂(gordonMeas PL PR (nSeq m) (pSeq m)) = M := fun i =>
      integral_gordonL' PL PR (nSeq m) (pSeq m) i hφ.aestronglyMeasurable
    simp_rw [hval, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    by_cases h0 : nSeq m = 0
    · simp [h0, hM0]
    · have hpos : (nSeq m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 h0
      rw [← mul_assoc, inv_mul_cancel₀ hpos, one_mul]

private lemma bddP_avgR {PL : Measure ΞL} {PR : Measure ΞR}
    [IsProbabilityMeasure PL] [IsProbabilityMeasure PR]
    (nSeq pSeq : ℕ → ℕ)
    {φ : ΞR × EK → ℝ} (hφ0 : ∀ w, 0 ≤ φ w) (hφ : Integrable φ (PR.prod (stdGauss K))) :
    BddP (fun m => gordonMeas (K := K) PL PR (nSeq m) (pSeq m))
      (fun m ω => (pSeq m : ℝ)⁻¹ * ∑ j : Fin (pSeq m), φ (ω.2 j)) := by
  set M := ∫ w, φ w ∂(PR.prod (stdGauss K))
  have hM0 : 0 ≤ M := integral_nonneg hφ0
  refine BddP.of_integral (M := M) (fun m => ?_) (fun m => ?_)
  · have hj : ∀ j : Fin (pSeq m), Integrable (fun ω : GordonΩ ΞL ΞR K (nSeq m) (pSeq m) => φ (ω.2 j))
        (gordonMeas PL PR (nSeq m) (pSeq m)) := fun j =>
      (mp_gordonR' PL PR (nSeq m) (pSeq m) j).integrable_comp_of_integrable hφ
    exact (integrable_finsetSum _ fun j _ => hj j).const_mul _
  · have hnon : ∀ ω : GordonΩ ΞL ΞR K (nSeq m) (pSeq m),
        0 ≤ (pSeq m : ℝ)⁻¹ * ∑ j : Fin (pSeq m), φ (ω.2 j) := fun ω =>
      mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) (Finset.sum_nonneg fun j _ => hφ0 _)
    simp_rw [abs_of_nonneg (hnon _)]
    have hj : ∀ j : Fin (pSeq m), Integrable (fun ω : GordonΩ ΞL ΞR K (nSeq m) (pSeq m) => φ (ω.2 j))
        (gordonMeas PL PR (nSeq m) (pSeq m)) := fun j =>
      (mp_gordonR' PL PR (nSeq m) (pSeq m) j).integrable_comp_of_integrable hφ
    rw [MeasureTheory.integral_const_mul, integral_finsetSum _ fun j _ => hj j]
    have hval : ∀ j : Fin (pSeq m),
        ∫ ω, φ (ω.2 j) ∂(gordonMeas PL PR (nSeq m) (pSeq m)) = M := fun j =>
      integral_gordonR' PL PR (nSeq m) (pSeq m) j hφ.aestronglyMeasurable
    simp_rw [hval, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    by_cases h0 : pSeq m = 0
    · simp [h0, hM0]
    · have hpos : (pSeq m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 h0
      rw [← mul_assoc, inv_mul_cancel₀ hpos, one_mul]

/-! ### Step 4a: `(Ω_aux(x₀) - (V(0) + n c⋆)) / √n = O_p(1)` -/

private lemma step4_v0_det {Q : Est.Consts ι₀ κ₀} {FL : RowSide ΞL K} {FR : RowSide ΞR K}
    {PL : Measure ΞL} {PR : Measure ΞR} (S : PopSol Q FL FR PL PR)
    {r₀ M C₀L C₀R : ℝ} (hr₀ : 0 < r₀) (hM0 : 0 ≤ M) (hC₀L : 0 ≤ C₀L) (hC₀R : 0 ≤ C₀R)
    (hM : ∀ θ₁ ∈ closedBall (thetaStar S) r₀, ∀ θ₂ ∈ closedBall (thetaStar S) r₀,
      ‖matSqrtSym θ₁.1 - matSqrtSym θ₂.1‖ ≤ M * ‖θ₁ - θ₂‖ ∧
      ‖matSqrtSym θ₁.2.1 - matSqrtSym θ₂.2.1‖ ≤ M * ‖θ₁ - θ₂‖)
    (hbdL : ∀ (ξ : ΞL) (h : EK), ‖rowSolL Q.α FL ξ h (thetaStar S)‖ ≤ C₀L * (1 + ‖FL.g ξ 0‖ + ‖h‖))
    (hbdR : ∀ (ς : ΞR) (g : EK), ‖rowSolR Q.α FR ς g (thetaStar S)‖ ≤ C₀R * (1 + ‖FR.g ς 0‖ + ‖g‖))
    (fL : ΞL → (K → ℝ) → ℝ) (fR : ΞR → (K → ℝ) → ℝ)
    {n p : ℕ} (hn1 : 1 ≤ n) (hnp : (n : ℝ) = Q.α * (p : ℝ))
    (ω : GordonΩ ΞL ΞR K n p)
    (hgood : ‖ThetaN Q.α FL FR n p ω (thetaStar S) - thetaStar S‖ ≤ r₀) :
    let L₀ := LsolN Q.α FL n p ω (thetaStar S)
    let R₀ := RsolN Q.α FR n p ω (thetaStar S)
    let g := gMatN n p ω
    let h := hMatN n p ω
    let k2 : ℝ := (Fintype.card K : ℝ) ^ 2
    let cR : ℝ := Real.sqrt Q.α * k2 * M * Q.α⁻¹ * (1 + C₀R ^ 2)
    let cL : ℝ := k2 * M * (1 + C₀L ^ 2)
    let ctL : ℝ := (1 / 2 : ℝ) * k2 * ‖Matrix.of.symm (S.tL : Matrix K K ℝ)‖
    let ctR : ℝ := (1 / 2 : ℝ) * Q.α⁻¹ * k2 * ‖Matrix.of.symm (S.tR : Matrix K K ℝ)‖
    |(omegaAux Q.α g h (fun i => fL (ω.1 i).1) (fun j => fR (ω.2 j).1) (L₀, R₀) -
      (omegaZero Q.α S.QL S.QR (S.tL : Matrix K K ℝ) (S.tR : Matrix K K ℝ)
        g h (fun i => fL (ω.1 i).1) (fun j => fR (ω.2 j).1) L₀ R₀ +
        (n : ℝ) * cstarPop S)) / √(n : ℝ)| ≤
    |(√(n : ℝ) * ‖ThetaN Q.α FL FR n p ω (thetaStar S) - thetaStar S‖) *
      (cR * ((p : ℝ)⁻¹ * ∑ j : Fin p, (1 + ‖FR.g (ω.2 j).1 0‖ + ‖(ω.2 j).2‖) ^ 2) +
       cL * ((n : ℝ)⁻¹ * ∑ i : Fin n, (1 + ‖FL.g (ω.1 i).1 0‖ + ‖(ω.1 i).2‖) ^ 2) +
       ctL + ctR)| := by
  intro L₀ R₀ g h k2 cR cL ctL ctR
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn1
  have hsn_pos : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn_pos
  have hp_eq : (p : ℝ) = Q.α⁻¹ * (n : ℝ) := by rw [hnp, inv_mul_cancel_left₀ Q.hα.ne']
  have hp_pos : (0 : ℝ) < p := by rw [hp_eq]; have := Q.hα; positivity
  set θ₀ := ThetaN Q.α FL FR n p ω (thetaStar S)
  have hθ₀_mem : θ₀ ∈ closedBall (thetaStar S) r₀ := by rw [mem_closedBall, dist_eq_norm]; exact hgood
  have hθs_mem : thetaStar S ∈ closedBall (thetaStar S) r₀ := mem_closedBall_self hr₀.le
  have hcol := toCol_ThetaN_eq_theta Q.α FL FR n p ω (thetaStar S)
  have hΓL : ΓL L₀ = Matrix.of θ₀.1.1 := (congrArg Collective.ΓL hcol).symm
  have hΓR : ΓR R₀ = Matrix.of θ₀.2.1.1 := (congrArg Collective.ΓR hcol).symm
  have hsqL : ‖Matrix.of.symm (CFC.sqrt (ΓL L₀) - CFC.sqrt S.QL)‖ ≤ M * ‖θ₀ - thetaStar S‖ := by
    have heq : Matrix.of.symm (CFC.sqrt (ΓL L₀) - CFC.sqrt S.QL) =
        (matSqrtSym θ₀.1 - matSqrtSym (thetaStar S).1).1 := by rw [hΓL]; rfl
    rw [heq]; exact (hM θ₀ hθ₀_mem (thetaStar S) hθs_mem).1
  have hsqR : ‖Matrix.of.symm (CFC.sqrt (ΓR R₀) - CFC.sqrt S.QR)‖ ≤ M * ‖θ₀ - thetaStar S‖ := by
    have heq : Matrix.of.symm (CFC.sqrt (ΓR R₀) - CFC.sqrt S.QR) =
        (matSqrtSym θ₀.2.1 - matSqrtSym (thetaStar S).2.1).1 := by rw [hΓR]; rfl
    rw [heq]; exact (hM θ₀ hθ₀_mem (thetaStar S) hθs_mem).2
  have hdL : ‖Matrix.of.symm (ΓL L₀ - S.QL)‖ ≤ ‖θ₀ - thetaStar S‖ := by
    have heq : Matrix.of.symm (ΓL L₀ - S.QL) = (θ₀.1 - (thetaStar S).1).1 := by rw [hΓL]; rfl
    rw [heq]; exact le_max_left _ _
  have hdR : ‖Matrix.of.symm (ΓR R₀ - S.QR)‖ ≤ ‖θ₀ - thetaStar S‖ := by
    have heq : Matrix.of.symm (ΓR R₀ - S.QR) = (θ₀.2.1 - (thetaStar S).2.1).1 := by rw [hΓR]; rfl
    rw [heq]; exact (le_max_left _ _).trans (le_max_right _ _)
  have hsumR : ∑ j : Fin p, (‖WithLp.toLp 2 (g j)‖ ^ 2 + ‖WithLp.toLp 2 (R₀ j)‖ ^ 2) ≤
      (1 + C₀R ^ 2) * ∑ j : Fin p, (1 + ‖FR.g (ω.2 j).1 0‖ + ‖(ω.2 j).2‖) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    set RR := 1 + ‖FR.g (ω.2 j).1 0‖ + ‖(ω.2 j).2‖
    have h1 : ‖WithLp.toLp 2 (g j)‖ ≤ RR := by
      show ‖(ω.2 j).2‖ ≤ RR; simp only [RR]; linarith [norm_nonneg (FR.g (ω.2 j).1 0)]
    have h2 : ‖WithLp.toLp 2 (R₀ j)‖ ≤ C₀R * RR := hbdR (ω.2 j).1 (ω.2 j).2
    have h1s := pow_le_pow_left₀ (norm_nonneg _) h1 2
    have h2s := pow_le_pow_left₀ (norm_nonneg _) h2 2
    linarith [show (C₀R * RR) ^ 2 = C₀R ^ 2 * RR ^ 2 by ring]
  have hsumL : ∑ i : Fin n, (‖WithLp.toLp 2 (h i)‖ ^ 2 + ‖WithLp.toLp 2 (L₀ i)‖ ^ 2) ≤
      (1 + C₀L ^ 2) * ∑ i : Fin n, (1 + ‖FL.g (ω.1 i).1 0‖ + ‖(ω.1 i).2‖) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    set RL := 1 + ‖FL.g (ω.1 i).1 0‖ + ‖(ω.1 i).2‖
    have h1 : ‖WithLp.toLp 2 (h i)‖ ≤ RL := by
      show ‖(ω.1 i).2‖ ≤ RL; simp only [RL]; linarith [norm_nonneg (FL.g (ω.1 i).1 0)]
    have h2 : ‖WithLp.toLp 2 (L₀ i)‖ ≤ C₀L * RL := hbdL (ω.1 i).1 (ω.1 i).2
    have h1s := pow_le_pow_left₀ (norm_nonneg _) h1 2
    have h2s := pow_le_pow_left₀ (norm_nonneg _) h2 2
    linarith [show (C₀L * RL) ^ 2 = C₀L ^ 2 * RL ^ 2 by ring]
  have hsqn : √(n : ℝ) * √(n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
  have ht1 : |Real.sqrt Q.α * trace (gᵀ * Matrix.of R₀ * (CFC.sqrt (ΓL L₀) - CFC.sqrt S.QL))| / √(n : ℝ) ≤
      (√(n : ℝ) * ‖θ₀ - thetaStar S‖) *
        (cR * ((p : ℝ)⁻¹ * ∑ j : Fin p, (1 + ‖FR.g (ω.2 j).1 0‖ + ‖(ω.2 j).2‖) ^ 2)) := by
    rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), div_le_iff₀ hsn_pos]
    have htr := abs_trace_t_mul_mul_le g (Matrix.of R₀) (CFC.sqrt (ΓL L₀) - CFC.sqrt S.QL)
    have hmul : Real.sqrt Q.α * |trace (gᵀ * Matrix.of R₀ * (CFC.sqrt (ΓL L₀) - CFC.sqrt S.QL))| ≤
        Real.sqrt Q.α * (k2 * (M * ‖θ₀ - thetaStar S‖) *
          ((1 + C₀R ^ 2) * ∑ j : Fin p, (1 + ‖FR.g (ω.2 j).1 0‖ + ‖(ω.2 j).2‖) ^ 2)) :=
      mul_le_mul_of_nonneg_left (htr.trans (mul_le_mul (mul_le_mul_of_nonneg_left hsqL (by positivity)) hsumR
        (Finset.sum_nonneg fun _ _ => by positivity) (by positivity))) (Real.sqrt_nonneg _)
    refine hmul.trans (le_of_eq ?_)
    have hα0 : Q.α ≠ 0 := Q.hα.ne'
    simp only [cR]
    calc Real.sqrt Q.α * (k2 * (M * ‖θ₀ - thetaStar S‖) *
            ((1 + C₀R ^ 2) * ∑ j : Fin p, (1 + ‖FR.g (ω.2 j).1 0‖ + ‖(ω.2 j).2‖) ^ 2))
        = (n : ℝ) * (Real.sqrt Q.α * k2 * M * Q.α⁻¹ * (1 + C₀R ^ 2)) * ‖θ₀ - thetaStar S‖ *
            ((p : ℝ)⁻¹ * ∑ j : Fin p, (1 + ‖FR.g (ω.2 j).1 0‖ + ‖(ω.2 j).2‖) ^ 2) := by
          have hnp1 : (n : ℝ) * Q.α⁻¹ * (p : ℝ)⁻¹ = 1 := by
            rw [hp_eq, mul_comm (n : ℝ)]
            exact mul_inv_cancel₀ (mul_ne_zero (inv_ne_zero hα0) hn_pos.ne')
          calc _ = ((n : ℝ) * Q.α⁻¹ * (p : ℝ)⁻¹) * (Real.sqrt Q.α * (k2 * (M * ‖θ₀ - thetaStar S‖) *
                    ((1 + C₀R ^ 2) * ∑ j : Fin p, (1 + ‖FR.g (ω.2 j).1 0‖ + ‖(ω.2 j).2‖) ^ 2))) := by
                  rw [hnp1, one_mul]
            _ = _ := by ring
      _ = (√(n : ℝ) * ‖θ₀ - thetaStar S‖) *
            (cR * ((p : ℝ)⁻¹ * ∑ j : Fin p, (1 + ‖FR.g (ω.2 j).1 0‖ + ‖(ω.2 j).2‖) ^ 2)) * √(n : ℝ) := by
          simp only [cR]
          calc (n : ℝ) * (Real.sqrt Q.α * k2 * M * Q.α⁻¹ * (1 + C₀R ^ 2)) * ‖θ₀ - thetaStar S‖ *
                  ((p : ℝ)⁻¹ * ∑ j : Fin p, (1 + ‖FR.g (ω.2 j).1 0‖ + ‖(ω.2 j).2‖) ^ 2)
              = (√(n : ℝ) * √(n : ℝ)) * (Real.sqrt Q.α * k2 * M * Q.α⁻¹ * (1 + C₀R ^ 2)) * ‖θ₀ - thetaStar S‖ *
                  ((p : ℝ)⁻¹ * ∑ j : Fin p, (1 + ‖FR.g (ω.2 j).1 0‖ + ‖(ω.2 j).2‖) ^ 2) := by rw [hsqn]
            _ = _ := by ring
  have ht2 : |trace (hᵀ * Matrix.of L₀ * (CFC.sqrt (ΓR R₀) - CFC.sqrt S.QR))| / √(n : ℝ) ≤
      (√(n : ℝ) * ‖θ₀ - thetaStar S‖) *
        (cL * ((n : ℝ)⁻¹ * ∑ i : Fin n, (1 + ‖FL.g (ω.1 i).1 0‖ + ‖(ω.1 i).2‖) ^ 2)) := by
    rw [div_le_iff₀ hsn_pos]
    have htr := abs_trace_t_mul_mul_le h (Matrix.of L₀) (CFC.sqrt (ΓR R₀) - CFC.sqrt S.QR)
    have hmul : |trace (hᵀ * Matrix.of L₀ * (CFC.sqrt (ΓR R₀) - CFC.sqrt S.QR))| ≤
        k2 * (M * ‖θ₀ - thetaStar S‖) *
          ((1 + C₀L ^ 2) * ∑ i : Fin n, (1 + ‖FL.g (ω.1 i).1 0‖ + ‖(ω.1 i).2‖) ^ 2) :=
      htr.trans (mul_le_mul (mul_le_mul_of_nonneg_left hsqR (by positivity)) hsumL
        (Finset.sum_nonneg fun _ _ => by positivity) (by positivity))
    refine hmul.trans (le_of_eq ?_)
    simp only [cL]
    calc k2 * (M * ‖θ₀ - thetaStar S‖) *
            ((1 + C₀L ^ 2) * ∑ i : Fin n, (1 + ‖FL.g (ω.1 i).1 0‖ + ‖(ω.1 i).2‖) ^ 2)
        = (n : ℝ) * (k2 * M * (1 + C₀L ^ 2)) * ‖θ₀ - thetaStar S‖ *
            ((n : ℝ)⁻¹ * ∑ i : Fin n, (1 + ‖FL.g (ω.1 i).1 0‖ + ‖(ω.1 i).2‖) ^ 2) := by
          have hnn : (n : ℝ) * (n : ℝ)⁻¹ = 1 := mul_inv_cancel₀ hn_pos.ne'
          calc _ = ((n : ℝ) * (n : ℝ)⁻¹) * (k2 * (M * ‖θ₀ - thetaStar S‖) *
                    ((1 + C₀L ^ 2) * ∑ i : Fin n, (1 + ‖FL.g (ω.1 i).1 0‖ + ‖(ω.1 i).2‖) ^ 2)) := by
                  rw [hnn, one_mul]
            _ = _ := by ring
      _ = (√(n : ℝ) * ‖θ₀ - thetaStar S‖) *
            (cL * ((n : ℝ)⁻¹ * ∑ i : Fin n, (1 + ‖FL.g (ω.1 i).1 0‖ + ‖(ω.1 i).2‖) ^ 2)) * √(n : ℝ) := by
          simp only [cL]
          calc (n : ℝ) * (k2 * M * (1 + C₀L ^ 2)) * ‖θ₀ - thetaStar S‖ *
                  ((n : ℝ)⁻¹ * ∑ i : Fin n, (1 + ‖FL.g (ω.1 i).1 0‖ + ‖(ω.1 i).2‖) ^ 2)
              = (√(n : ℝ) * √(n : ℝ)) * (k2 * M * (1 + C₀L ^ 2)) * ‖θ₀ - thetaStar S‖ *
                  ((n : ℝ)⁻¹ * ∑ i : Fin n, (1 + ‖FL.g (ω.1 i).1 0‖ + ‖(ω.1 i).2‖) ^ 2) := by rw [hsqn]
            _ = _ := by ring
  have ht3 : |((n : ℝ) / 2) * trace ((S.tL : Matrix K K ℝ) * (ΓL L₀ - S.QL))| / √(n : ℝ) ≤
      (√(n : ℝ) * ‖θ₀ - thetaStar S‖) * ctL := by
    rw [abs_mul, abs_of_nonneg (by positivity), div_le_iff₀ hsn_pos]
    have htr := (abs_trace_mul_le (S.tL : Matrix K K ℝ) (ΓL L₀ - S.QL)).trans
      (mul_le_mul_of_nonneg_left hdL (by positivity))
    calc ((n : ℝ) / 2) * |trace ((S.tL : Matrix K K ℝ) * (ΓL L₀ - S.QL))|
        ≤ ((n : ℝ) / 2) * (k2 * ‖Matrix.of.symm (S.tL : Matrix K K ℝ)‖ * ‖θ₀ - thetaStar S‖) :=
          mul_le_mul_of_nonneg_left htr (by positivity)
      _ = (√(n : ℝ) * ‖θ₀ - thetaStar S‖) * ctL * √(n : ℝ) := by
          simp only [ctL]
          calc (n : ℝ) / 2 * (k2 * ‖Matrix.of.symm (S.tL : Matrix K K ℝ)‖ * ‖θ₀ - thetaStar S‖)
              = (√(n : ℝ) * √(n : ℝ)) / 2 *
                  (k2 * ‖Matrix.of.symm (S.tL : Matrix K K ℝ)‖ * ‖θ₀ - thetaStar S‖) := by rw [hsqn]
            _ = _ := by ring
  have ht4 : |((p : ℝ) / 2) * trace ((S.tR : Matrix K K ℝ) * (ΓR R₀ - S.QR))| / √(n : ℝ) ≤
      (√(n : ℝ) * ‖θ₀ - thetaStar S‖) * ctR := by
    rw [abs_mul, abs_of_nonneg (by positivity), div_le_iff₀ hsn_pos]
    have htr := (abs_trace_mul_le (S.tR : Matrix K K ℝ) (ΓR R₀ - S.QR)).trans
      (mul_le_mul_of_nonneg_left hdR (by positivity))
    calc ((p : ℝ) / 2) * |trace ((S.tR : Matrix K K ℝ) * (ΓR R₀ - S.QR))|
        ≤ ((p : ℝ) / 2) * (k2 * ‖Matrix.of.symm (S.tR : Matrix K K ℝ)‖ * ‖θ₀ - thetaStar S‖) :=
          mul_le_mul_of_nonneg_left htr (by positivity)
      _ = (√(n : ℝ) * ‖θ₀ - thetaStar S‖) * ctR * √(n : ℝ) := by
          simp only [ctR]; rw [hp_eq]
          calc Q.α⁻¹ * (n : ℝ) / 2 * (k2 * ‖Matrix.of.symm (S.tR : Matrix K K ℝ)‖ * ‖θ₀ - thetaStar S‖)
              = Q.α⁻¹ * (√(n : ℝ) * √(n : ℝ)) / 2 *
                  (k2 * ‖Matrix.of.symm (S.tR : Matrix K K ℝ)‖ * ‖θ₀ - thetaStar S‖) := by rw [hsqn]
            _ = _ := by ring
  rw [omegaAux_sub_omegaZero_cstar S hnp, abs_div, abs_of_pos hsn_pos]
  set a1 := Real.sqrt Q.α * trace (gᵀ * Matrix.of R₀ * (CFC.sqrt (ΓL L₀) - CFC.sqrt S.QL))
  set a2 := trace (hᵀ * Matrix.of L₀ * (CFC.sqrt (ΓR R₀) - CFC.sqrt S.QR))
  set a3 := ((n : ℝ) / 2) * trace ((S.tL : Matrix K K ℝ) * (ΓL L₀ - S.QL))
  set a4 := ((p : ℝ) / 2) * trace ((S.tR : Matrix K K ℝ) * (ΓR R₀ - S.QR))
  have htri : |a1 + a2 - a3 - a4| ≤ |a1| + |a2| + |a3| + |a4| := by
    have h1 := abs_sub (a1 + a2 - a3) a4
    have h2 := abs_sub (a1 + a2) a3
    have h3 := abs_add_le a1 a2
    linarith
  have hdiv : |a1 + a2 - a3 - a4| / √(n : ℝ) ≤
      |a1| / √(n : ℝ) + |a2| / √(n : ℝ) + |a3| / √(n : ℝ) + |a4| / √(n : ℝ) := by
    have := div_le_div_of_nonneg_right htri hsn_pos.le
    linarith [add_div |a1| |a2| √(n : ℝ), add_div (|a1| + |a2|) |a3| √(n : ℝ),
      add_div (|a1| + |a2| + |a3|) |a4| √(n : ℝ)]
  have hW_nn : 0 ≤ (√(n : ℝ) * ‖θ₀ - thetaStar S‖) *
      (cR * ((p : ℝ)⁻¹ * ∑ j : Fin p, (1 + ‖FR.g (ω.2 j).1 0‖ + ‖(ω.2 j).2‖) ^ 2) +
       cL * ((n : ℝ)⁻¹ * ∑ i : Fin n, (1 + ‖FL.g (ω.1 i).1 0‖ + ‖(ω.1 i).2‖) ^ 2) +
       ctL + ctR) := by
    refine mul_nonneg (by positivity) ?_
    have h1 : 0 ≤ cR := by simp only [cR]; have := Q.hα; positivity
    have h2 : 0 ≤ cL := by simp only [cL]; positivity
    have h3 : 0 ≤ ctL := by simp only [ctL]; positivity
    have h4 : 0 ≤ ctR := by simp only [ctR]; have := Q.hα; positivity
    have h5 : 0 ≤ (p : ℝ)⁻¹ * ∑ j : Fin p, (1 + ‖FR.g (ω.2 j).1 0‖ + ‖(ω.2 j).2‖) ^ 2 :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have h6 : 0 ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, (1 + ‖FL.g (ω.1 i).1 0‖ + ‖(ω.1 i).2‖) ^ 2 :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    nlinarith
  rw [abs_of_nonneg hW_nn]
  linarith

/-- **Step 4a of `prop:gordon`**: `(Ω_aux(x₀) - (V(0) + n c⋆)) / √n = O_p(1)`. -/
theorem gordon_step4_v0 {Q : Est.Consts ι₀ κ₀} {FL : RowSide ΞL K} {FR : RowSide ΞR K}
    {PL : Measure ΞL} {PR : Measure ΞR} (S : PopSol Q FL FR PL PR) (H : PopHyp Q FL FR PL PR)
    (hQL : S.QL.PosDef) (hQR : S.QR.PosDef)
    {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hball : ∀ θ ∈ ball (thetaStar S) (2 * r₀),
      (Matrix.of θ.1.1).PosDef ∧ (Matrix.of θ.2.1.1).PosDef ∧
      ‖(2 : ℝ) • symCLM (tildeSL_s Q.α θ) - mclm (S.tL : Matrix K K ℝ)‖ ≤ Q.μ / 2 ∧
      ‖(2 : ℝ) • symCLM (tildeSR_s Q.α θ) - mclm (S.tR : Matrix K K ℝ)‖ ≤ Q.μ / 2)
    (hg6L : MemLp (fun ξ => ‖FL.g ξ 0‖) (6 : ℝ≥0) PL)
    (hg6R : MemLp (fun ς => ‖FR.g ς 0‖) (6 : ℝ≥0) PR)
    (fL : ΞL → (K → ℝ) → ℝ) (fR : ΞR → (K → ℝ) → ℝ)
    (nSeq pSeq : ℕ → ℕ)
    (hnp : ∀ m, (nSeq m : ℝ) = Q.α * (pSeq m : ℝ))
    (hn_lim : Tendsto nSeq atTop atTop) :
    BddP (fun m => gordonMeas (K := K) PL PR (nSeq m) (pSeq m))
      (fun m ω =>
        let L₀ := LsolN Q.α FL (nSeq m) (pSeq m) ω (thetaStar S)
        let R₀ := RsolN Q.α FR (nSeq m) (pSeq m) ω (thetaStar S)
        let g := gMatN (nSeq m) (pSeq m) ω
        let h := hMatN (nSeq m) (pSeq m) ω
        (omegaAux Q.α g h (fun i => fL (ω.1 i).1) (fun j => fR (ω.2 j).1) (L₀, R₀) -
          (omegaZero Q.α S.QL S.QR (S.tL : Matrix K K ℝ) (S.tR : Matrix K K ℝ)
            g h (fun i => fL (ω.1 i).1) (fun j => fR (ω.2 j).1) L₀ R₀ +
            (nSeq m : ℝ) * cstarPop S)) / √(nSeq m : ℝ)) := by
  have : IsProbabilityMeasure PL := H.probL
  have : IsProbabilityMeasure PR := H.probR
  obtain ⟨_, hO⟩ := gordon_step1 S H hQL hQR hr₀ hball hg6L hg6R nSeq pSeq hnp hn_lim
  obtain ⟨M, hM0, hM⟩ := exists_lip_gordon_maps S hr₀ hball
  obtain ⟨C₀L, hC₀L, _, _, _, _, hbdL⟩ := rowSolL_bounds S H hr₀ hball
  obtain ⟨C₀R, hC₀R, _, _, _, _, hbdR⟩ := rowSolR_bounds S H hr₀ hball
  have hBad : Tendsto (fun m => (gordonMeas (K := K) PL PR (nSeq m) (pSeq m)).real
      {ω | r₀ < ‖ThetaN Q.α FL FR (nSeq m) (pSeq m) ω (thetaStar S) - thetaStar S‖}) atTop (𝓝 0) :=
    tendsto_of_bddP_sqrt (fun m => gordonMeas (K := K) PL PR (nSeq m) (pSeq m)) nSeq hn_lim _
      (fun _ _ => norm_nonneg _) hO hr₀
  have havgL := bddP_avgL (K := K) (PL := PL) (PR := PR) nSeq pSeq
    (φ := fun w => (1 + ‖FL.g w.1 0‖ + ‖w.2‖) ^ 2) (fun _ => sq_nonneg _)
    (integrable_RL_pow FL PL hg6L (m := 2) (by norm_num))
  have havgR := bddP_avgR (K := K) (PL := PL) (PR := PR) nSeq pSeq
    (φ := fun w => (1 + ‖FR.g w.1 0‖ + ‖w.2‖) ^ 2) (fun _ => sq_nonneg _)
    (integrable_RL_pow FR PR hg6R (m := 2) (by norm_num))
  let k2 : ℝ := (Fintype.card K : ℝ) ^ 2
  let cR : ℝ := Real.sqrt Q.α * k2 * M * Q.α⁻¹ * (1 + C₀R ^ 2)
  let cL : ℝ := k2 * M * (1 + C₀L ^ 2)
  let ctL : ℝ := (1 / 2 : ℝ) * k2 * ‖Matrix.of.symm (S.tL : Matrix K K ℝ)‖
  let ctR : ℝ := (1 / 2 : ℝ) * Q.α⁻¹ * k2 * ‖Matrix.of.symm (S.tR : Matrix K K ℝ)‖
  have hW : BddP (fun m => gordonMeas (K := K) PL PR (nSeq m) (pSeq m)) (fun m ω =>
      (√(nSeq m : ℝ) * ‖ThetaN Q.α FL FR (nSeq m) (pSeq m) ω (thetaStar S) - thetaStar S‖) *
        (cR * ((pSeq m : ℝ)⁻¹ * ∑ j : Fin (pSeq m), (1 + ‖FR.g (ω.2 j).1 0‖ + ‖(ω.2 j).2‖) ^ 2) +
         cL * ((nSeq m : ℝ)⁻¹ * ∑ i : Fin (nSeq m), (1 + ‖FL.g (ω.1 i).1 0‖ + ‖(ω.1 i).2‖) ^ 2) +
         ctL + ctR)) :=
    hO.mul (((((BddP.const cR).mul havgR).add ((BddP.const cL).mul havgL)).add
      (BddP.const ctL)).add (BddP.const ctR))
  refine hW.of_ev_le hBad ?_
  filter_upwards [hn_lim.eventually (Filter.eventually_ge_atTop 1)] with m hm ω hgood
  have hθs_mem : thetaStar S ∈ closedBall (thetaStar S) r₀ := mem_closedBall_self hr₀.le
  exact step4_v0_det S hr₀ hM0 hC₀L hC₀R
    (fun θ₁ h₁ θ₂ h₂ => ⟨(hM θ₁ h₁ θ₂ h₂).2.2.1, (hM θ₁ h₁ θ₂ h₂).2.2.2.1⟩)
    (fun ξ h => ((hbdL ξ h).1 _ hθs_mem).1)
    (fun ς g => ((hbdR ς g).1 _ hθs_mem).1)
    fL fR hm (hnp m) ω (not_lt.1 hgood)

/-! ### Step 4b: `|Ω_aux(x₀) - Ω_aux(x°)| = O_p(1)` -/

/-- Convert `(L, R)` to `ColSpace K` via `ΓL, ΓR, Mg, Mh`. -/
noncomputable def thetaCol {n p : ℕ} (g : Matrix (Fin p) K ℝ) (h : Matrix (Fin n) K ℝ)
    (L : Fin n → K → ℝ) (R : Fin p → K → ℝ) : ColSpace K :=
  (⟨Matrix.of.symm (ΓL L), transpose_ΓL L⟩,
   ⟨Matrix.of.symm (ΓR R), transpose_ΓR R⟩,
   Matrix.of.symm (Mg g R),
   Matrix.of.symm (Mh h L))

lemma toCol_thetaCol {n p : ℕ} (g : Matrix (Fin p) K ℝ) (h : Matrix (Fin n) K ℝ)
    (L : Fin n → K → ℝ) (R : Fin p → K → ℝ) :
    (thetaCol g h L R).toCol = theta g h L R := rfl

/-- Uniform bound on `‖θ_s(L° + t dL, R° + t dR) - θ_s(L°, R°)‖` for `t ∈ [0, 1]`. -/
private lemma norm_thetaCol_seg_sub_le {n p : ℕ} (hn : 0 < (n : ℝ)) (hp : 0 < (p : ℝ))
    (g : Matrix (Fin p) K ℝ) (h : Matrix (Fin n) K ℝ)
    (L₀ dL : Fin n → K → ℝ) (R₀ dR : Fin p → K → ℝ) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    let nL₀ := Real.sqrt (∑ i : Fin n, ‖WithLp.toLp 2 (L₀ i)‖ ^ 2)
    let nR₀ := Real.sqrt (∑ j : Fin p, ‖WithLp.toLp 2 (R₀ j)‖ ^ 2)
    let ndL := Real.sqrt (∑ i : Fin n, ‖WithLp.toLp 2 (dL i)‖ ^ 2)
    let ndR := Real.sqrt (∑ j : Fin p, ‖WithLp.toLp 2 (dR j)‖ ^ 2)
    let nh := Real.sqrt (∑ i : Fin n, ‖WithLp.toLp 2 (h i)‖ ^ 2)
    let ng := Real.sqrt (∑ j : Fin p, ‖WithLp.toLp 2 (g j)‖ ^ 2)
    ‖thetaCol g h (L₀ + t • dL) (R₀ + t • dR) - thetaCol g h L₀ R₀‖ ≤
      max ((n : ℝ)⁻¹ * (2 * nL₀ * ndL + ndL ^ 2))
        (max ((p : ℝ)⁻¹ * (2 * nR₀ * ndR + ndR ^ 2))
          (max ((p : ℝ)⁻¹ * (ng * ndR)) ((n : ℝ)⁻¹ * (nh * ndL)))) := by
  intro nL₀ nR₀ ndL ndR nh ng
  have ht0 : 0 ≤ t := ht.1
  have ht1 : t ≤ 1 := ht.2
  have hcoord : ∀ {m : ℕ} (U V : Fin m → K → ℝ) (a b : K),
      |∑ i : Fin m, U i a * V i b| ≤
        Real.sqrt (∑ i : Fin m, ‖WithLp.toLp 2 (U i)‖ ^ 2) *
        Real.sqrt (∑ i : Fin m, ‖WithLp.toLp 2 (V i)‖ ^ 2) := fun U V a b => by
    calc |∑ i, U i a * V i b| ≤ ∑ i, |U i a * V i b| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i, ‖WithLp.toLp 2 (U i)‖ * ‖WithLp.toLp 2 (V i)‖ := Finset.sum_le_sum fun i _ => by
          rw [abs_mul]
          exact mul_le_mul (PiLp.norm_apply_le (WithLp.toLp 2 (U i)) a)
            (PiLp.norm_apply_le (WithLp.toLp 2 (V i)) b) (abs_nonneg _) (norm_nonneg _)
      _ ≤ _ := sum_mul_le_sqrt_mul_sqrt _ _ (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
  have h1 : ‖(thetaCol g h (L₀ + t • dL) (R₀ + t • dR)).1 - (thetaCol g h L₀ R₀).1‖ ≤
      (n : ℝ)⁻¹ * (2 * nL₀ * ndL + ndL ^ 2) := by
    rw [show ‖(thetaCol g h (L₀ + t • dL) (R₀ + t • dR)).1 - (thetaCol g h L₀ R₀).1‖ =
        ‖Matrix.of.symm (ΓL (L₀ + t • dL) - ΓL L₀)‖ from rfl]
    rw [pi_norm_le_iff_of_nonneg (by positivity)]
    intro a
    rw [pi_norm_le_iff_of_nonneg (by positivity)]
    intro b
    have heq : (ΓL (L₀ + t • dL) - ΓL L₀) a b =
        (n : ℝ)⁻¹ * (t * (∑ i, L₀ i a * dL i b) + t * (∑ i, dL i a * L₀ i b) +
          t ^ 2 * (∑ i, dL i a * dL i b)) := by
      simp only [ΓL, Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_apply, transpose_apply,
        Matrix.of_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fintype.card_fin]
      rw [← mul_sub, ← Finset.sum_sub_distrib]
      congr 1
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring
    change |(ΓL (L₀ + t • dL) - ΓL L₀) a b| ≤ _
    rw [heq, abs_mul, abs_of_pos (inv_pos.2 hn)]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hn.le)
    have hA := hcoord L₀ dL a b
    have hB := hcoord dL L₀ a b
    have hC := hcoord dL dL a b
    have htri : |t * (∑ i, L₀ i a * dL i b) + t * (∑ i, dL i a * L₀ i b) +
        t ^ 2 * (∑ i, dL i a * dL i b)| ≤
        t * |∑ i, L₀ i a * dL i b| + t * |∑ i, dL i a * L₀ i b| +
        t ^ 2 * |∑ i, dL i a * dL i b| := by
      have h12 := abs_add_le (t * (∑ i, L₀ i a * dL i b) + t * (∑ i, dL i a * L₀ i b))
        (t ^ 2 * (∑ i, dL i a * dL i b))
      have h1' := abs_add_le (t * (∑ i, L₀ i a * dL i b)) (t * (∑ i, dL i a * L₀ i b))
      rw [abs_mul, abs_of_nonneg (sq_nonneg t)] at h12
      rw [abs_mul, abs_mul, abs_of_nonneg ht0] at h1'
      linarith
    have hndL2 : ndL * ndL = ndL ^ 2 := (sq ndL).symm
    have htn1 : t * (nL₀ * ndL) ≤ nL₀ * ndL := mul_le_of_le_one_left (by positivity) ht1
    have htn2 : t ^ 2 * (ndL * ndL) ≤ ndL ^ 2 := by
      rw [hndL2]; exact mul_le_of_le_one_left (sq_nonneg _) (by nlinarith)
    nlinarith [mul_le_mul_of_nonneg_left hA ht0, mul_le_mul_of_nonneg_left hB ht0,
      mul_le_mul_of_nonneg_left hC (sq_nonneg t)]
  have h2 : ‖(thetaCol g h (L₀ + t • dL) (R₀ + t • dR)).2.1 - (thetaCol g h L₀ R₀).2.1‖ ≤
      (p : ℝ)⁻¹ * (2 * nR₀ * ndR + ndR ^ 2) := by
    rw [show ‖(thetaCol g h (L₀ + t • dL) (R₀ + t • dR)).2.1 - (thetaCol g h L₀ R₀).2.1‖ =
        ‖Matrix.of.symm (ΓR (R₀ + t • dR) - ΓR R₀)‖ from rfl]
    rw [pi_norm_le_iff_of_nonneg (by positivity)]
    intro a
    rw [pi_norm_le_iff_of_nonneg (by positivity)]
    intro b
    have heq : (ΓR (R₀ + t • dR) - ΓR R₀) a b =
        (p : ℝ)⁻¹ * (t * (∑ j, R₀ j a * dR j b) + t * (∑ j, dR j a * R₀ j b) +
          t ^ 2 * (∑ j, dR j a * dR j b)) := by
      simp only [ΓR, Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_apply, transpose_apply,
        Matrix.of_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fintype.card_fin]
      rw [← mul_sub, ← Finset.sum_sub_distrib]
      congr 1
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => by ring
    change |(ΓR (R₀ + t • dR) - ΓR R₀) a b| ≤ _
    rw [heq, abs_mul, abs_of_pos (inv_pos.2 hp)]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hp.le)
    have hA := hcoord R₀ dR a b
    have hB := hcoord dR R₀ a b
    have hC := hcoord dR dR a b
    have htri : |t * (∑ j, R₀ j a * dR j b) + t * (∑ j, dR j a * R₀ j b) +
        t ^ 2 * (∑ j, dR j a * dR j b)| ≤
        t * |∑ j, R₀ j a * dR j b| + t * |∑ j, dR j a * R₀ j b| +
        t ^ 2 * |∑ j, dR j a * dR j b| := by
      have h12 := abs_add_le (t * (∑ j, R₀ j a * dR j b) + t * (∑ j, dR j a * R₀ j b))
        (t ^ 2 * (∑ j, dR j a * dR j b))
      have h1' := abs_add_le (t * (∑ j, R₀ j a * dR j b)) (t * (∑ j, dR j a * R₀ j b))
      rw [abs_mul, abs_of_nonneg (sq_nonneg t)] at h12
      rw [abs_mul, abs_mul, abs_of_nonneg ht0] at h1'
      linarith
    have hndR2 : ndR * ndR = ndR ^ 2 := (sq ndR).symm
    have htn1 : t * (nR₀ * ndR) ≤ nR₀ * ndR := mul_le_of_le_one_left (by positivity) ht1
    have htn2 : t ^ 2 * (ndR * ndR) ≤ ndR ^ 2 := by
      rw [hndR2]; exact mul_le_of_le_one_left (sq_nonneg _) (by nlinarith)
    nlinarith [mul_le_mul_of_nonneg_left hA ht0, mul_le_mul_of_nonneg_left hB ht0,
      mul_le_mul_of_nonneg_left hC (sq_nonneg t)]
  have h3 : ‖(thetaCol g h (L₀ + t • dL) (R₀ + t • dR)).2.2.1 - (thetaCol g h L₀ R₀).2.2.1‖ ≤
      (p : ℝ)⁻¹ * (ng * ndR) := by
    rw [show ‖(thetaCol g h (L₀ + t • dL) (R₀ + t • dR)).2.2.1 - (thetaCol g h L₀ R₀).2.2.1‖ =
        ‖Matrix.of.symm (Mg g (R₀ + t • dR) - Mg g R₀)‖ from rfl]
    rw [pi_norm_le_iff_of_nonneg (by positivity)]
    intro a
    rw [pi_norm_le_iff_of_nonneg (by positivity)]
    intro b
    have heq : (Mg g (R₀ + t • dR) - Mg g R₀) a b = (p : ℝ)⁻¹ * (t * ∑ j, g j a * dR j b) := by
      simp only [Mg, Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_apply, transpose_apply,
        Matrix.of_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fintype.card_fin]
      rw [← mul_sub, ← Finset.sum_sub_distrib]
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    change |(Mg g (R₀ + t • dR) - Mg g R₀) a b| ≤ _
    rw [heq, abs_mul, abs_of_pos (inv_pos.2 hp), abs_mul, abs_of_nonneg ht0]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hp.le)
    exact (mul_le_mul_of_nonneg_left (hcoord g dR a b) ht0).trans (mul_le_of_le_one_left (by positivity) ht1)
  have h4 : ‖(thetaCol g h (L₀ + t • dL) (R₀ + t • dR)).2.2.2 - (thetaCol g h L₀ R₀).2.2.2‖ ≤
      (n : ℝ)⁻¹ * (nh * ndL) := by
    rw [show ‖(thetaCol g h (L₀ + t • dL) (R₀ + t • dR)).2.2.2 - (thetaCol g h L₀ R₀).2.2.2‖ =
        ‖Matrix.of.symm (Mh h (L₀ + t • dL) - Mh h L₀)‖ from rfl]
    rw [pi_norm_le_iff_of_nonneg (by positivity)]
    intro a
    rw [pi_norm_le_iff_of_nonneg (by positivity)]
    intro b
    have heq : (Mh h (L₀ + t • dL) - Mh h L₀) a b = (n : ℝ)⁻¹ * (t * ∑ i, h i a * dL i b) := by
      simp only [Mh, Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_apply, transpose_apply,
        Matrix.of_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fintype.card_fin]
      rw [← mul_sub, ← Finset.sum_sub_distrib]
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by ring
    change |(Mh h (L₀ + t • dL) - Mh h L₀) a b| ≤ _
    rw [heq, abs_mul, abs_of_pos (inv_pos.2 hn), abs_mul, abs_of_nonneg ht0]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hn.le)
    exact (mul_le_mul_of_nonneg_left (hcoord h dL a b) ht0).trans (mul_le_of_le_one_left (by positivity) ht1)
  simp only [Prod.norm_def, Prod.fst_sub, Prod.snd_sub]
  exact max_le_max h1 (max_le_max h2 (max_le_max h3 h4))

private noncomputable def sRL_fn (FL : RowSide ΞL K) (n p : ℕ) (ω : GordonΩ ΞL ΞR K n p) : ℝ :=
  Real.sqrt ((n : ℝ)⁻¹ * ∑ i : Fin n, (1 + ‖FL.g (ω.1 i).1 0‖ + ‖(ω.1 i).2‖) ^ 2)

private noncomputable def sRR_fn (FR : RowSide ΞR K) (n p : ℕ) (ω : GordonΩ ΞL ΞR K n p) : ℝ :=
  Real.sqrt ((p : ℝ)⁻¹ * ∑ j : Fin p, (1 + ‖FR.g (ω.2 j).1 0‖ + ‖(ω.2 j).2‖) ^ 2)

private noncomputable def bd_dL_fn (FL : RowSide ΞL K) (C₁L : ℝ) (θs θn : ColSpace K)
    (n p : ℕ) (ω : GordonΩ ΞL ΞR K n p) : ℝ :=
  C₁L * (√(n : ℝ) * ‖θn - θs‖) * sRL_fn FL n p ω

private noncomputable def bd_dR_fn (FR : RowSide ΞR K) (α C₁R : ℝ) (θs θn : ColSpace K)
    (n p : ℕ) (ω : GordonΩ ΞL ΞR K n p) : ℝ :=
  C₁R * (Real.sqrt α)⁻¹ * (√(n : ℝ) * ‖θn - θs‖) * sRR_fn FR n p ω

private noncomputable def Bseg_sc_fn (FL : RowSide ΞL K) (FR : RowSide ΞR K)
    (α C₀L C₁L C₀R C₁R : ℝ) (θs θn : ColSpace K) (n p : ℕ) (ω : GordonΩ ΞL ΞR K n p) : ℝ :=
  let sL := sRL_fn FL n p ω
  let sR := sRR_fn FR n p ω
  let dL := bd_dL_fn FL C₁L θs θn n p ω
  let dR := bd_dR_fn FR α C₁R θs θn n p ω
  (2 * C₀L * sL * dL + dL ^ 2) +
  Real.sqrt α * (2 * C₀R * sR * dR + dR ^ 2) +
  Real.sqrt α * (sR * dR) +
  (sL * dL)

private noncomputable def Mval_fn (FL : RowSide ΞL K) (FR : RowSide ΞR K)
    (α c₃ M C₀L C₁L C₀R C₁R : ℝ) (θs θn : ColSpace K) (n p : ℕ) (ω : GordonΩ ΞL ΞR K n p) : ℝ :=
  let kR : ℝ := (Fintype.card K : ℝ)
  let sL := sRL_fn FL n p ω
  let sR := sRR_fn FR n p ω
  let dL := bd_dL_fn FL C₁L θs θn n p ω
  let dR := bd_dR_fn FR α C₁R θs θn n p ω
  let Bs := Bseg_sc_fn FL FR α C₀L C₁L C₀R C₁R θs θn n p ω
  (√(n : ℝ) * ‖θn - θs‖) ^ 2 *
    (C₁L ^ 2 * ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖fderiv ℝ (FL.g (ω.1 i).1) 0‖ ^ 2 +
        (n : ℝ)⁻¹ * ∑ i : Fin n, (1 + ‖FL.g (ω.1 i).1 0‖ + ‖(ω.1 i).2‖) ^ 4 +
        c₃ * C₀L * ((n : ℝ)⁻¹ * ∑ i : Fin n, (1 + ‖FL.g (ω.1 i).1 0‖ + ‖(ω.1 i).2‖) ^ 3)) +
     α⁻¹ * C₁R ^ 2 * ((p : ℝ)⁻¹ * ∑ j : Fin p, ‖fderiv ℝ (FR.g (ω.2 j).1) 0‖ ^ 2 +
        (p : ℝ)⁻¹ * ∑ j : Fin p, (1 + ‖FR.g (ω.2 j).1 0‖ + ‖(ω.2 j).2‖) ^ 4 +
        c₃ * C₀R * ((p : ℝ)⁻¹ * ∑ j : Fin p, (1 + ‖FR.g (ω.2 j).1 0‖ + ‖(ω.2 j).2‖) ^ 3))) +
  kR * M * Bs * sL * dL +
  Real.sqrt α * kR * M * (Real.sqrt α)⁻¹ * Bs * sR * dR +
  2 * kR * M * dL ^ 2 +
  2 * kR * M * Bs * (C₀L * sL) * dL +
  2 * kR * M * dR ^ 2 +
  2 * kR * M * (Real.sqrt α)⁻¹ * Bs * (C₀R * sR) * dR

set_option maxHeartbeats 600000 in
private lemma step4_diff_det {Q : Est.Consts ι₀ κ₀} {FL : RowSide ΞL K} {FR : RowSide ΞR K}
    {PL : Measure ΞL} {PR : Measure ΞR} (S : PopSol Q FL FR PL PR) (H : PopHyp Q FL FR PL PR)
    {r₀ M C₀L C₁L C₀R C₁R : ℝ} (hr₀ : 0 < r₀) (hM0 : 0 ≤ M)
    (hC₀L : 0 ≤ C₀L) (hC₁L : 0 ≤ C₁L) (hC₀R : 0 ≤ C₀R) (hC₁R : 0 ≤ C₁R)
    (hball : ∀ θ ∈ ball (thetaStar S) (2 * r₀),
      (Matrix.of θ.1.1).PosDef ∧ (Matrix.of θ.2.1.1).PosDef ∧
      ‖(2 : ℝ) • symCLM (tildeSL_s Q.α θ) - mclm (S.tL : Matrix K K ℝ)‖ ≤ Q.μ / 2 ∧
      ‖(2 : ℝ) • symCLM (tildeSR_s Q.α θ) - mclm (S.tR : Matrix K K ℝ)‖ ≤ Q.μ / 2)
    (hM : ∀ θ₁ ∈ closedBall (thetaStar S) r₀, ∀ θ₂ ∈ closedBall (thetaStar S) r₀,
      ‖tildeSL_s Q.α θ₁‖ ≤ M ∧
      ‖tildeSR_s Q.α θ₁‖ ≤ M ∧
      ‖matSqrtSym θ₁.1 - matSqrtSym θ₂.1‖ ≤ M * ‖θ₁ - θ₂‖ ∧
      ‖matSqrtSym θ₁.2.1 - matSqrtSym θ₂.2.1‖ ≤ M * ‖θ₁ - θ₂‖ ∧
      ‖tildeSL_s Q.α θ₁ - tildeSL_s Q.α θ₂‖ ≤ M * ‖θ₁ - θ₂‖ ∧
      ‖tildeSR_s Q.α θ₁ - tildeSR_s Q.α θ₂‖ ≤ M * ‖θ₁ - θ₂‖)
    (hbdL : ∀ (ξ : ΞL) (h : EK),
      let RL := 1 + ‖FL.g ξ 0‖ + ‖h‖
      (∀ θ ∈ closedBall (thetaStar S) r₀, ‖rowSolL Q.α FL ξ h θ‖ ≤ C₀L * RL) ∧
      (∀ θ₁ ∈ closedBall (thetaStar S) r₀, ∀ θ₂ ∈ closedBall (thetaStar S) r₀,
        ‖rowSolL Q.α FL ξ h θ₁ - rowSolL Q.α FL ξ h θ₂‖ ≤ C₁L * RL * ‖θ₁ - θ₂‖))
    (hbdR : ∀ (ς : ΞR) (g : EK),
      let RR := 1 + ‖FR.g ς 0‖ + ‖g‖
      (∀ θ ∈ closedBall (thetaStar S) r₀, ‖rowSolR Q.α FR ς g θ‖ ≤ C₀R * RR) ∧
      (∀ θ₁ ∈ closedBall (thetaStar S) r₀, ∀ θ₂ ∈ closedBall (thetaStar S) r₀,
        ‖rowSolR Q.α FR ς g θ₁ - rowSolR Q.α FR ς g θ₂‖ ≤ C₁R * RR * ‖θ₁ - θ₂‖))
    {fL : ΞL → (K → ℝ) → ℝ} {fR : ΞR → (K → ℝ) → ℝ}
    (hfL : ∀ ξ ℓ, HasFDerivAt (fL ξ) (dotCLM (WithLp.ofLp (FL.g ξ (WithLp.toLp 2 ℓ)))) ℓ)
    (hfR : ∀ ς ρ, HasFDerivAt (fR ς) (dotCLM (WithLp.ofLp (FR.g ς (WithLp.toLp 2 ρ)))) ρ)
    {n p : ℕ} (hn1 : 1 ≤ n) (hnp : (n : ℝ) = Q.α * (p : ℝ))
    (ω : GordonΩ ΞL ΞR K n p) (θn : ColSpace K)
    (hθn_m : θn ∈ closedBall (thetaStar S) r₀)
    (hθn_f : ThetaN Q.α FL FR n p ω θn = θn)
    (hseg_r₀ : ‖θn - thetaStar S‖ +
      Bseg_sc_fn FL FR Q.α C₀L C₁L C₀R C₁R (thetaStar S) θn n p ω / √(n : ℝ) ≤ r₀) :
    let Ωaux := omegaAux Q.α (gMatN n p ω) (hMatN n p ω) (fun i => fL (ω.1 i).1) (fun j => fR (ω.2 j).1)
    |Ωaux (LsolN Q.α FL n p ω (thetaStar S), RsolN Q.α FR n p ω (thetaStar S)) -
     Ωaux (LsolN Q.α FL n p ω θn, RsolN Q.α FR n p ω θn)| ≤
    |Mval_fn FL FR Q.α Q.c₃ M C₀L C₁L C₀R C₁R (thetaStar S) θn n p ω| := by
  intro Ωaux
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn1
  have hsn_pos : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn_pos
  have hp_eq : (p : ℝ) = Q.α⁻¹ * (n : ℝ) := by rw [hnp, inv_mul_cancel_left₀ Q.hα.ne']
  have hp_pos : (0 : ℝ) < p := by rw [hp_eq]; have := Q.hα; positivity
  have hsp_pos : 0 < √(p : ℝ) := Real.sqrt_pos.2 hp_pos
  have hsq_np : √(n : ℝ) = Real.sqrt Q.α * √(p : ℝ) := by rw [hnp, Real.sqrt_mul Q.hα.le]
  have hθs_m : thetaStar S ∈ closedBall (thetaStar S) r₀ := mem_closedBall_self hr₀.le
  set Ldeg := LsolN Q.α FL n p ω θn
  set Rdeg := RsolN Q.α FR n p ω θn
  set L₀ := LsolN Q.α FL n p ω (thetaStar S)
  set R₀ := RsolN Q.α FR n p ω (thetaStar S)
  set dL : Fin n → K → ℝ := L₀ - Ldeg
  set dR : Fin p → K → ℝ := R₀ - Rdeg
  set g := gMatN n p ω
  set h := hMatN n p ω
  set sL := sRL_fn FL n p ω
  set sR := sRR_fn FR n p ω
  set bdL := bd_dL_fn FL C₁L (thetaStar S) θn n p ω
  set bdR := bd_dR_fn FR Q.α C₁R (thetaStar S) θn n p ω
  set Bs := Bseg_sc_fn FL FR Q.α C₀L C₁L C₀R C₁R (thetaStar S) θn n p ω
  set kR : ℝ := (Fintype.card K : ℝ)
  have hRL_nn : 0 ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, (1 + ‖FL.g (ω.1 i).1 0‖ + ‖(ω.1 i).2‖) ^ 2 :=
    mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hRR_nn : 0 ≤ (p : ℝ)⁻¹ * ∑ j : Fin p, (1 + ‖FR.g (ω.2 j).1 0‖ + ‖(ω.2 j).2‖) ^ 2 :=
    mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hsL0 : 0 ≤ sL := Real.sqrt_nonneg _
  have hsR0 : 0 ≤ sR := Real.sqrt_nonneg _
  have hbdL0 : 0 ≤ bdL := by simp only [bdL, bd_dL_fn]; positivity
  have hbdR0 : 0 ≤ bdR := by simp only [bdR, bd_dR_fn]; positivity
  have hBs0 : 0 ≤ Bs := by simp only [Bs, Bseg_sc_fn]; positivity
  -- Key norm bounds
  have hndL_le : Real.sqrt (∑ i : Fin n, ‖WithLp.toLp 2 (dL i)‖ ^ 2) ≤ bdL := by
    have hsq : ∑ i : Fin n, ‖WithLp.toLp 2 (dL i)‖ ^ 2 ≤ bdL ^ 2 := by
      calc ∑ i : Fin n, ‖WithLp.toLp 2 (dL i)‖ ^ 2
          ≤ ∑ i : Fin n, (C₁L * (1 + ‖FL.g (ω.1 i).1 0‖ + ‖(ω.1 i).2‖) * ‖θn - thetaStar S‖) ^ 2 :=
            Finset.sum_le_sum fun i _ => by
              have hde : WithLp.toLp 2 (dL i) =
                  rowSolL Q.α FL (ω.1 i).1 (ω.1 i).2 (thetaStar S) -
                  rowSolL Q.α FL (ω.1 i).1 (ω.1 i).2 θn := rfl
              rw [hde]
              have hli := (hbdL (ω.1 i).1 (ω.1 i).2).2 (thetaStar S) hθs_m θn hθn_m
              rw [norm_sub_rev (thetaStar S)] at hli
              exact pow_le_pow_left₀ (norm_nonneg _) hli 2
        _ = (C₁L * ‖θn - thetaStar S‖) ^ 2 *
              ∑ i : Fin n, (1 + ‖FL.g (ω.1 i).1 0‖ + ‖(ω.1 i).2‖) ^ 2 := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
        _ = bdL ^ 2 := by
            have hnn : (n : ℝ) * (n : ℝ)⁻¹ = 1 := mul_inv_cancel₀ hn_pos.ne'
            simp only [bdL, bd_dL_fn, sRL_fn, mul_pow, Real.sq_sqrt hRL_nn, Real.sq_sqrt hn_pos.le]
            calc _ = ((n : ℝ) * (n : ℝ)⁻¹) * ((C₁L ^ 2 * ‖θn - thetaStar S‖ ^ 2) *
                      ∑ i : Fin n, (1 + ‖FL.g (ω.1 i).1 0‖ + ‖(ω.1 i).2‖) ^ 2) := by rw [hnn, one_mul]
              _ = _ := by ring
    exact Real.sqrt_le_iff.2 ⟨hbdL0, hsq⟩
  have hndR_le : Real.sqrt (∑ j : Fin p, ‖WithLp.toLp 2 (dR j)‖ ^ 2) ≤ bdR := by
    have hsq : ∑ j : Fin p, ‖WithLp.toLp 2 (dR j)‖ ^ 2 ≤ bdR ^ 2 := by
      calc ∑ j : Fin p, ‖WithLp.toLp 2 (dR j)‖ ^ 2
          ≤ ∑ j : Fin p, (C₁R * (1 + ‖FR.g (ω.2 j).1 0‖ + ‖(ω.2 j).2‖) * ‖θn - thetaStar S‖) ^ 2 :=
            Finset.sum_le_sum fun j _ => by
              have hde : WithLp.toLp 2 (dR j) =
                  rowSolR Q.α FR (ω.2 j).1 (ω.2 j).2 (thetaStar S) -
                  rowSolR Q.α FR (ω.2 j).1 (ω.2 j).2 θn := rfl
              rw [hde]
              have hri := (hbdR (ω.2 j).1 (ω.2 j).2).2 (thetaStar S) hθs_m θn hθn_m
              rw [norm_sub_rev (thetaStar S)] at hri
              exact pow_le_pow_left₀ (norm_nonneg _) hri 2
        _ = (C₁R * ‖θn - thetaStar S‖) ^ 2 *
              ∑ j : Fin p, (1 + ‖FR.g (ω.2 j).1 0‖ + ‖(ω.2 j).2‖) ^ 2 := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
        _ = bdR ^ 2 := by
            have hnp1 : (n : ℝ) * Q.α⁻¹ * (p : ℝ)⁻¹ = 1 := by
              rw [hp_eq, mul_comm (n : ℝ)]
              exact mul_inv_cancel₀ (mul_ne_zero (inv_ne_zero Q.hα.ne') hn_pos.ne')
            simp only [bdR, bd_dR_fn, sRR_fn, mul_pow, inv_pow, Real.sq_sqrt hRR_nn,
              Real.sq_sqrt hn_pos.le, Real.sq_sqrt Q.hα.le]
            calc _ = ((n : ℝ) * Q.α⁻¹ * (p : ℝ)⁻¹) * ((C₁R ^ 2 * ‖θn - thetaStar S‖ ^ 2) *
                      ∑ j : Fin p, (1 + ‖FR.g (ω.2 j).1 0‖ + ‖(ω.2 j).2‖) ^ 2) := by rw [hnp1, one_mul]
              _ = _ := by ring
    exact Real.sqrt_le_iff.2 ⟨hbdR0, hsq⟩
  have hnLdeg_le : Real.sqrt (∑ i : Fin n, ‖WithLp.toLp 2 (Ldeg i)‖ ^ 2) ≤ C₀L * √(n : ℝ) * sL := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    calc ∑ i : Fin n, ‖WithLp.toLp 2 (Ldeg i)‖ ^ 2
        ≤ ∑ i : Fin n, (C₀L * (1 + ‖FL.g (ω.1 i).1 0‖ + ‖(ω.1 i).2‖)) ^ 2 :=
          Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) ((hbdL (ω.1 i).1 (ω.1 i).2).1 θn hθn_m) 2
      _ = (C₀L * √(n : ℝ) * sL) ^ 2 := by
          have hnn : (n : ℝ) * (n : ℝ)⁻¹ = 1 := mul_inv_cancel₀ hn_pos.ne'
          simp only [sL, sRL_fn, mul_pow, Real.sq_sqrt hn_pos.le, Real.sq_sqrt hRL_nn]
          rw [← Finset.mul_sum]
          calc _ = ((n : ℝ) * (n : ℝ)⁻¹) * (C₀L ^ 2 *
                    ∑ i : Fin n, (1 + ‖FL.g (ω.1 i).1 0‖ + ‖(ω.1 i).2‖) ^ 2) := by rw [hnn, one_mul]
            _ = _ := by ring
  have hnRdeg_le : Real.sqrt (∑ j : Fin p, ‖WithLp.toLp 2 (Rdeg j)‖ ^ 2) ≤ C₀R * √(p : ℝ) * sR := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    calc ∑ j : Fin p, ‖WithLp.toLp 2 (Rdeg j)‖ ^ 2
        ≤ ∑ j : Fin p, (C₀R * (1 + ‖FR.g (ω.2 j).1 0‖ + ‖(ω.2 j).2‖)) ^ 2 :=
          Finset.sum_le_sum fun j _ => pow_le_pow_left₀ (norm_nonneg _) ((hbdR (ω.2 j).1 (ω.2 j).2).1 θn hθn_m) 2
      _ = (C₀R * √(p : ℝ) * sR) ^ 2 := by
          have hpp : (p : ℝ) * (p : ℝ)⁻¹ = 1 := mul_inv_cancel₀ hp_pos.ne'
          simp only [sR, sRR_fn, mul_pow, Real.sq_sqrt hp_pos.le, Real.sq_sqrt hRR_nn]
          rw [← Finset.mul_sum]
          calc _ = ((p : ℝ) * (p : ℝ)⁻¹) * (C₀R ^ 2 *
                    ∑ j : Fin p, (1 + ‖FR.g (ω.2 j).1 0‖ + ‖(ω.2 j).2‖) ^ 2) := by rw [hpp, one_mul]
            _ = _ := by ring
  have hnh_le : Real.sqrt (∑ i : Fin n, ‖WithLp.toLp 2 (h i)‖ ^ 2) ≤ √(n : ℝ) * sL := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    calc ∑ i : Fin n, ‖WithLp.toLp 2 (h i)‖ ^ 2
        ≤ ∑ i : Fin n, (1 + ‖FL.g (ω.1 i).1 0‖ + ‖(ω.1 i).2‖) ^ 2 :=
          Finset.sum_le_sum fun i _ =>
            pow_le_pow_left₀ (norm_nonneg _) (by show ‖(ω.1 i).2‖ ≤ _; linarith [norm_nonneg (FL.g (ω.1 i).1 0)]) 2
      _ = (√(n : ℝ) * sL) ^ 2 := by
          have hnn : (n : ℝ) * (n : ℝ)⁻¹ = 1 := mul_inv_cancel₀ hn_pos.ne'
          simp only [sL, sRL_fn, mul_pow, Real.sq_sqrt hn_pos.le, Real.sq_sqrt hRL_nn]
          calc _ = ((n : ℝ) * (n : ℝ)⁻¹) * ∑ i : Fin n, (1 + ‖FL.g (ω.1 i).1 0‖ + ‖(ω.1 i).2‖) ^ 2 := by
                rw [hnn, one_mul]
            _ = _ := by ring
  have hng_le : Real.sqrt (∑ j : Fin p, ‖WithLp.toLp 2 (g j)‖ ^ 2) ≤ √(p : ℝ) * sR := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    calc ∑ j : Fin p, ‖WithLp.toLp 2 (g j)‖ ^ 2
        ≤ ∑ j : Fin p, (1 + ‖FR.g (ω.2 j).1 0‖ + ‖(ω.2 j).2‖) ^ 2 :=
          Finset.sum_le_sum fun j _ =>
            pow_le_pow_left₀ (norm_nonneg _) (by show ‖(ω.2 j).2‖ ≤ _; linarith [norm_nonneg (FR.g (ω.2 j).1 0)]) 2
      _ = (√(p : ℝ) * sR) ^ 2 := by
          have hpp : (p : ℝ) * (p : ℝ)⁻¹ = 1 := mul_inv_cancel₀ hp_pos.ne'
          simp only [sR, sRR_fn, mul_pow, Real.sq_sqrt hp_pos.le, Real.sq_sqrt hRR_nn]
          calc _ = ((p : ℝ) * (p : ℝ)⁻¹) * ∑ j : Fin p, (1 + ‖FR.g (ω.2 j).1 0‖ + ‖(ω.2 j).2‖) ^ 2 := by
                rw [hpp, one_mul]
            _ = _ := by ring
  have hθdeg_eq : thetaCol g h Ldeg Rdeg = θn := by
    apply toCol_injective
    rw [toCol_thetaCol, ← toCol_ThetaN_eq_theta, hθn_f]
  have hseg_diff : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ‖thetaCol g h (Ldeg + t • dL) (Rdeg + t • dR) - θn‖ ≤ Bs / √(n : ℝ) := by
    intro t ht
    rw [← hθdeg_eq]
    refine (norm_thetaCol_seg_sub_le hn_pos hp_pos g h Ldeg dL Rdeg dR ht).trans ?_
    have hsn1 : (1 : ℝ) ≤ √(n : ℝ) := Real.one_le_sqrt.2 (by exact_mod_cast hn1)
    have hsp1 : (1 : ℝ) ≤ √(p : ℝ) := by
      have h1 : 1 ≤ p := Nat.pos_of_ne_zero fun h0 => by
        rw [h0, Nat.cast_zero] at hp_pos; exact lt_irrefl 0 hp_pos
      exact Real.one_le_sqrt.2 (by exact_mod_cast h1)
    have hsqn : √(n : ℝ) * √(n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
    have hsqp : √(p : ℝ) * √(p : ℝ) = (p : ℝ) := Real.mul_self_sqrt hp_pos.le
    have h1 : (n : ℝ)⁻¹ * (2 * Real.sqrt (∑ i, ‖WithLp.toLp 2 (Ldeg i)‖ ^ 2) *
          Real.sqrt (∑ i, ‖WithLp.toLp 2 (dL i)‖ ^ 2) +
          (Real.sqrt (∑ i, ‖WithLp.toLp 2 (dL i)‖ ^ 2)) ^ 2) ≤
        (2 * C₀L * sL * bdL + bdL ^ 2) / √(n : ℝ) := by
      have hterm1 : 2 * Real.sqrt (∑ i, ‖WithLp.toLp 2 (Ldeg i)‖ ^ 2) *
            Real.sqrt (∑ i, ‖WithLp.toLp 2 (dL i)‖ ^ 2) ≤ 2 * (C₀L * √(n : ℝ) * sL) * bdL :=
        mul_le_mul (mul_le_mul_of_nonneg_left hnLdeg_le (by norm_num)) hndL_le (Real.sqrt_nonneg _) (by positivity)
      have hterm2 : (Real.sqrt (∑ i, ‖WithLp.toLp 2 (dL i)‖ ^ 2)) ^ 2 ≤ √(n : ℝ) * bdL ^ 2 :=
        (pow_le_pow_left₀ (Real.sqrt_nonneg _) hndL_le 2).trans (le_mul_of_one_le_left (sq_nonneg _) hsn1)
      rw [le_div_iff₀ hsn_pos]
      calc (n : ℝ)⁻¹ * _ * √(n : ℝ)
          ≤ (n : ℝ)⁻¹ * (2 * (C₀L * √(n : ℝ) * sL) * bdL + √(n : ℝ) * bdL ^ 2) * √(n : ℝ) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (add_le_add hterm1 hterm2) (by positivity)) hsn_pos.le
        _ = 2 * C₀L * sL * bdL + bdL ^ 2 := by
            have : (n : ℝ)⁻¹ * (√(n : ℝ) * √(n : ℝ)) = 1 := by rw [hsqn, inv_mul_cancel₀ hn_pos.ne']
            calc _ = ((n : ℝ)⁻¹ * (√(n : ℝ) * √(n : ℝ))) * (2 * C₀L * sL * bdL + bdL ^ 2) := by ring
              _ = _ := by rw [this, one_mul]
    have h2 : (p : ℝ)⁻¹ * (2 * Real.sqrt (∑ j, ‖WithLp.toLp 2 (Rdeg j)‖ ^ 2) *
          Real.sqrt (∑ j, ‖WithLp.toLp 2 (dR j)‖ ^ 2) +
          (Real.sqrt (∑ j, ‖WithLp.toLp 2 (dR j)‖ ^ 2)) ^ 2) ≤
        Real.sqrt Q.α * (2 * C₀R * sR * bdR + bdR ^ 2) / √(n : ℝ) := by
      have hterm1 : 2 * Real.sqrt (∑ j, ‖WithLp.toLp 2 (Rdeg j)‖ ^ 2) *
            Real.sqrt (∑ j, ‖WithLp.toLp 2 (dR j)‖ ^ 2) ≤ 2 * (C₀R * √(p : ℝ) * sR) * bdR :=
        mul_le_mul (mul_le_mul_of_nonneg_left hnRdeg_le (by norm_num)) hndR_le (Real.sqrt_nonneg _) (by positivity)
      have hterm2 : (Real.sqrt (∑ j, ‖WithLp.toLp 2 (dR j)‖ ^ 2)) ^ 2 ≤ √(p : ℝ) * bdR ^ 2 :=
        (pow_le_pow_left₀ (Real.sqrt_nonneg _) hndR_le 2).trans (le_mul_of_one_le_left (sq_nonneg _) hsp1)
      rw [le_div_iff₀ hsn_pos]
      calc (p : ℝ)⁻¹ * _ * √(n : ℝ)
          ≤ (p : ℝ)⁻¹ * (2 * (C₀R * √(p : ℝ) * sR) * bdR + √(p : ℝ) * bdR ^ 2) * √(n : ℝ) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (add_le_add hterm1 hterm2) (by positivity)) hsn_pos.le
        _ = Real.sqrt Q.α * (2 * C₀R * sR * bdR + bdR ^ 2) := by
            rw [hsq_np]
            have : (p : ℝ)⁻¹ * (√(p : ℝ) * √(p : ℝ)) = 1 := by rw [hsqp, inv_mul_cancel₀ hp_pos.ne']
            calc _ = ((p : ℝ)⁻¹ * (√(p : ℝ) * √(p : ℝ))) * (Real.sqrt Q.α * (2 * C₀R * sR * bdR + bdR ^ 2)) := by ring
              _ = _ := by rw [this, one_mul]
    have h3 : (p : ℝ)⁻¹ * (Real.sqrt (∑ j, ‖WithLp.toLp 2 (g j)‖ ^ 2) *
          Real.sqrt (∑ j, ‖WithLp.toLp 2 (dR j)‖ ^ 2)) ≤ Real.sqrt Q.α * (sR * bdR) / √(n : ℝ) := by
      rw [le_div_iff₀ hsn_pos]
      calc (p : ℝ)⁻¹ * _ * √(n : ℝ)
          ≤ (p : ℝ)⁻¹ * ((√(p : ℝ) * sR) * bdR) * √(n : ℝ) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
              (mul_le_mul hng_le hndR_le (Real.sqrt_nonneg _) (by positivity)) (by positivity)) hsn_pos.le
        _ = Real.sqrt Q.α * (sR * bdR) := by
            rw [hsq_np]
            have : (p : ℝ)⁻¹ * (√(p : ℝ) * √(p : ℝ)) = 1 := by rw [hsqp, inv_mul_cancel₀ hp_pos.ne']
            calc _ = ((p : ℝ)⁻¹ * (√(p : ℝ) * √(p : ℝ))) * (Real.sqrt Q.α * (sR * bdR)) := by ring
              _ = _ := by rw [this, one_mul]
    have h4 : (n : ℝ)⁻¹ * (Real.sqrt (∑ i, ‖WithLp.toLp 2 (h i)‖ ^ 2) *
          Real.sqrt (∑ i, ‖WithLp.toLp 2 (dL i)‖ ^ 2)) ≤ (sL * bdL) / √(n : ℝ) := by
      rw [le_div_iff₀ hsn_pos]
      calc (n : ℝ)⁻¹ * _ * √(n : ℝ)
          ≤ (n : ℝ)⁻¹ * ((√(n : ℝ) * sL) * bdL) * √(n : ℝ) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
              (mul_le_mul hnh_le hndL_le (Real.sqrt_nonneg _) (by positivity)) (by positivity)) hsn_pos.le
        _ = sL * bdL := by
            have : (n : ℝ)⁻¹ * (√(n : ℝ) * √(n : ℝ)) = 1 := by rw [hsqn, inv_mul_cancel₀ hn_pos.ne']
            calc _ = ((n : ℝ)⁻¹ * (√(n : ℝ) * √(n : ℝ))) * (sL * bdL) := by ring
              _ = _ := by rw [this, one_mul]
    have hd : ∀ a b c d : ℝ, 0 ≤ a → 0 ≤ b → 0 ≤ c → 0 ≤ d →
        max (a / √(n : ℝ)) (max (b / √(n : ℝ)) (max (c / √(n : ℝ)) (d / √(n : ℝ)))) ≤
          (a + b + c + d) / √(n : ℝ) := fun a b c d ha hb hc hd =>
      max_le (div_le_div_of_nonneg_right (by linarith) hsn_pos.le)
        (max_le (div_le_div_of_nonneg_right (by linarith) hsn_pos.le)
          (max_le (div_le_div_of_nonneg_right (by linarith) hsn_pos.le)
            (div_le_div_of_nonneg_right (by linarith) hsn_pos.le)))
    exact (max_le_max h1 (max_le_max h2 (max_le_max h3 h4))).trans
      (hd _ _ _ _ (by positivity) (by positivity) (by positivity) (by positivity))
  have hseg_mem : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      thetaCol g h (Ldeg + t • dL) (Rdeg + t • dR) ∈ closedBall (thetaStar S) r₀ := fun t ht => by
    rw [mem_closedBall, dist_eq_norm]
    have htri : ‖thetaCol g h (Ldeg + t • dL) (Rdeg + t • dR) - thetaStar S‖ ≤
        ‖thetaCol g h (Ldeg + t • dL) (Rdeg + t • dR) - θn‖ + ‖θn - thetaStar S‖ := by
      calc _ = ‖(thetaCol g h (Ldeg + t • dL) (Rdeg + t • dR) - θn) + (θn - thetaStar S)‖ := by abel_nf
        _ ≤ _ := norm_add_le _ _
    linarith [hseg_diff t ht]
  set γ : ℝ → (Fin n → K → ℝ) × (Fin p → K → ℝ) := fun t => (Ldeg + t • dL, Rdeg + t • dR)
  have hsub : closedBall (thetaStar S) r₀ ⊆ ball (thetaStar S) (2 * r₀) := fun θ hθ => by
    rw [mem_closedBall] at hθ; rw [mem_ball]; linarith
  have hαeq : Q.α = (Fintype.card (Fin n) : ℝ) / (Fintype.card (Fin p) : ℝ) := by
    simp only [Fintype.card_fin]; rw [hnp]; field_simp
  have hφ_deriv : ∀ t (ht : t ∈ Set.Icc (0 : ℝ) 1),
      HasDerivAt (fun s => Ωaux (γ s))
        (∑ i : Fin n,
            rowGradL Q.α h (fun i' v => WithLp.ofLp (FL.g (ω.1 i').1 (WithLp.toLp 2 v)))
              (thetaCol g h (Ldeg + t • dL) (Rdeg + t • dR)).toCol
              (hball _ (hsub (hseg_mem t ht))).1 i ((Ldeg + t • dL) i) ⬝ᵥ dL i +
         ∑ j : Fin p,
            rowGradR Q.α g (fun j' v => WithLp.ofLp (FR.g (ω.2 j').1 (WithLp.toLp 2 v)))
              (thetaCol g h (Ldeg + t • dL) (Rdeg + t • dR)).toCol
              (hball _ (hsub (hseg_mem t ht))).2.1 j ((Rdeg + t • dR) j) ⬝ᵥ dR j) t := by
    intro t ht
    have hLpos : (ΓL (Ldeg + t • dL)).PosDef := (hball _ (hsub (hseg_mem t ht))).1
    have hRpos : (ΓR (Rdeg + t • dR)).PosDef := (hball _ (hsub (hseg_mem t ht))).2.1
    have hF := hasFDerivAt_omegaAux hαeq (by simp only [Fintype.card_fin]; omega)
      (by simp only [Fintype.card_fin]; omega) g h
      (fun i ℓ => hfL (ω.1 i).1 ℓ) (fun j ρ => hfR (ω.2 j).1 ρ)
      (Ldeg + t • dL) (Rdeg + t • dR) hLpos hRpos
    have hγd : HasDerivAt γ (dL, dR) t := by
      have h1 : HasDerivAt (fun x : ℝ => Ldeg + x • dL) dL t := by
        simpa only [one_smul] using ((hasDerivAt_id' t).smul_const dL).const_add Ldeg
      have h2 : HasDerivAt (fun x : ℝ => Rdeg + x • dR) dR t := by
        simpa only [one_smul] using ((hasDerivAt_id' t).smul_const dR).const_add Rdeg
      exact h1.prodMk h2
    have hcomp := hF.comp_hasDerivAt t hγd
    have htr_dot : ∀ {m : Type} [Fintype m] [DecidableEq m] (A D : m → K → ℝ),
        trace ((Matrix.of A)ᵀ * Matrix.of D) = ∑ i, A i ⬝ᵥ D i := fun A D => by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply,
        Matrix.of_apply, dotProduct]
      exact Finset.sum_comm
    have hder : ((frobCLM (Matrix.of fun i =>
            rowGradL Q.α h (fun i' v => WithLp.ofLp (FL.g (ω.1 i').1 (WithLp.toLp 2 v)))
              (theta g h (Ldeg + t • dL) (Rdeg + t • dR)) hLpos i ((Ldeg + t • dL) i))).comp
            (ContinuousLinearMap.fst ℝ (Fin n → K → ℝ) (Fin p → K → ℝ)) +
          (frobCLM (Matrix.of fun j =>
            rowGradR Q.α g (fun j' v => WithLp.ofLp (FR.g (ω.2 j').1 (WithLp.toLp 2 v)))
              (theta g h (Ldeg + t • dL) (Rdeg + t • dR)) hRpos j ((Rdeg + t • dR) j))).comp
            (ContinuousLinearMap.snd ℝ (Fin n → K → ℝ) (Fin p → K → ℝ))) (dL, dR) =
        (∑ i : Fin n,
            rowGradL Q.α h (fun i' v => WithLp.ofLp (FL.g (ω.1 i').1 (WithLp.toLp 2 v)))
              (thetaCol g h (Ldeg + t • dL) (Rdeg + t • dR)).toCol
              (hball _ (hsub (hseg_mem t ht))).1 i ((Ldeg + t • dL) i) ⬝ᵥ dL i +
         ∑ j : Fin p,
            rowGradR Q.α g (fun j' v => WithLp.ofLp (FR.g (ω.2 j').1 (WithLp.toLp 2 v)))
              (thetaCol g h (Ldeg + t • dL) (Rdeg + t • dR)).toCol
              (hball _ (hsub (hseg_mem t ht))).2.1 j ((Rdeg + t • dR) j) ⬝ᵥ dR j) := by
      simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
        ContinuousLinearMap.coe_snd', frobCLM_apply, toCol_thetaCol]
      rw [htr_dot, htr_dot]
    rw [hder] at hcomp
    exact hcomp
  have hstatL : ∀ i : Fin n,
      rowGradL Q.α h (fun i' v => WithLp.ofLp (FL.g (ω.1 i').1 (WithLp.toLp 2 v)))
        θn.toCol (hball θn (hsub hθn_m)).1 i (Ldeg i) = 0 := fun i =>
    (rowGradL_eq_zero_iff_rowFieldL Q.α FL n p ω θn (hball θn (hsub hθn_m)).1 i (Ldeg i)).2
      (rowSolL_spec S H (hball θn (hsub hθn_m)).2.2.1 (ω.1 i).1 (ω.1 i).2).1
  have hstatR : ∀ j : Fin p,
      rowGradR Q.α g (fun j' v => WithLp.ofLp (FR.g (ω.2 j').1 (WithLp.toLp 2 v)))
        θn.toCol (hball θn (hsub hθn_m)).2.1 j (Rdeg j) = 0 := fun j =>
    (rowGradR_eq_zero_iff_rowFieldR Q.α FR n p ω θn (hball θn (hsub hθn_m)).2.1 j (Rdeg j)).2
      (rowSolR_spec S H (hball θn (hsub hθn_m)).2.2.2 (ω.2 j).1 (ω.2 j).2).1
  have hderiv_le : ∀ t (ht : t ∈ Set.Icc (0 : ℝ) 1),
      |∑ i : Fin n,
          rowGradL Q.α h (fun i' v => WithLp.ofLp (FL.g (ω.1 i').1 (WithLp.toLp 2 v)))
            (thetaCol g h (Ldeg + t • dL) (Rdeg + t • dR)).toCol
            (hball _ (hsub (hseg_mem t ht))).1 i ((Ldeg + t • dL) i) ⬝ᵥ dL i +
       ∑ j : Fin p,
          rowGradR Q.α g (fun j' v => WithLp.ofLp (FR.g (ω.2 j').1 (WithLp.toLp 2 v)))
            (thetaCol g h (Ldeg + t • dL) (Rdeg + t • dR)).toCol
            (hball _ (hsub (hseg_mem t ht))).2.1 j ((Rdeg + t • dR) j) ⬝ᵥ dR j| ≤
      Mval_fn FL FR Q.α Q.c₃ M C₀L C₁L C₀R C₁R (thetaStar S) θn n p ω := by
    intro t ht
    set θt := thetaCol g h (Ldeg + t • dL) (Rdeg + t • dR)
    have hθt_m : θt ∈ closedBall (thetaStar S) r₀ := hseg_mem t ht
    have hθt_diff : ‖θt - θn‖ ≤ Bs / √(n : ℝ) := hseg_diff t ht
    have ht0 : 0 ≤ t := ht.1
    have ht1 : t ≤ 1 := ht.2
    have hL_split : ∀ i : Fin n,
        rowGradL Q.α h (fun i' v => WithLp.ofLp (FL.g (ω.1 i').1 (WithLp.toLp 2 v)))
            θt.toCol (hball θt (hsub hθt_m)).1 i ((Ldeg + t • dL) i) ⬝ᵥ dL i =
        ⟪FL.g (ω.1 i).1 (WithLp.toLp 2 (Ldeg i) + t • WithLp.toLp 2 (dL i)) -
          FL.g (ω.1 i).1 (WithLp.toLp 2 (Ldeg i)), WithLp.toLp 2 (dL i)⟫ +
        ⟪WithLp.toLp 2 ((Matrix.of (matSqrtSym θt.2.1 - matSqrtSym θn.2.1).1) *ᵥ h i),
          WithLp.toLp 2 (dL i)⟫ +
        2 * t * ⟪WithLp.toLp 2 ((Matrix.of (tildeSL_s Q.α θt).1) *ᵥ dL i), WithLp.toLp 2 (dL i)⟫ +
        2 * ⟪WithLp.toLp 2 ((Matrix.of (tildeSL_s Q.α θt - tildeSL_s Q.α θn).1) *ᵥ Ldeg i),
          WithLp.toLp 2 (dL i)⟫ := fun i => by
      have h0 : rowGradL Q.α h (fun i' v => WithLp.ofLp (FL.g (ω.1 i').1 (WithLp.toLp 2 v)))
          θn.toCol (hball θn (hsub hθn_m)).1 i (Ldeg i) ⬝ᵥ dL i = 0 := by
        rw [hstatL i, zero_dotProduct]
      rw [← sub_zero (_ ⬝ᵥ dL i), ← h0, ← sub_dotProduct]
      have hSt : tildeSL Q.α θt.toCol (hball θt (hsub hθt_m)).1 = Matrix.of (tildeSL_s Q.α θt).1 :=
        (tildeSL_s_eq (hball θt (hsub hθt_m)).1).symm
      have hSn : tildeSL Q.α θn.toCol (hball θn (hsub hθn_m)).1 = Matrix.of (tildeSL_s Q.α θn).1 :=
        (tildeSL_s_eq (hball θn (hsub hθn_m)).1).symm
      have hRt : CFC.sqrt θt.toCol.ΓR = Matrix.of (matSqrtSym θt.2.1).1 := rfl
      have hRn : CFC.sqrt θn.toCol.ΓR = Matrix.of (matSqrtSym θn.2.1).1 := rfl
      simp only [rowGradL, hSt, hSn, hRt, hRn, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
        dotProduct, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mulVec,
        Matrix.sub_apply, Matrix.of_apply, WithLp.ofLp_sub, WithLp.ofLp_add, WithLp.ofLp_smul,
        Submodule.coe_sub, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      have he2 : WithLp.toLp 2 (Ldeg i + t • dL i) = WithLp.toLp 2 (Ldeg i) + t • WithLp.toLp 2 (dL i) := rfl
      rw [he2]
      have hs : (∑ x : K, (matSqrtSym θt.2.1).1 a x * h i x +
            ∑ x : K, 2 * ((tildeSL_s Q.α θt).1 a x * (Ldeg i x + t * dL i x)) -
            (∑ x : K, (matSqrtSym θn.2.1).1 a x * h i x +
            ∑ x : K, 2 * ((tildeSL_s Q.α θn).1 a x * Ldeg i x))) * dL i a =
          ∑ x : K, dL i a * (((matSqrtSym θt.2.1).1 a x - (matSqrtSym θn.2.1).1 a x) * h i x) +
          ∑ x : K, 2 * t * (dL i a * ((tildeSL_s Q.α θt).1 a x * dL i x)) +
          ∑ x : K, 2 * (dL i a * (((tildeSL_s Q.α θt).1 a x - (tildeSL_s Q.α θn).1 a x) * Ldeg i x)) := by
        simp only [sub_mul, add_mul, Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun x _ => by ring
      linarith
    have hR_split : ∀ j : Fin p,
        rowGradR Q.α g (fun j' v => WithLp.ofLp (FR.g (ω.2 j').1 (WithLp.toLp 2 v)))
            θt.toCol (hball θt (hsub hθt_m)).2.1 j ((Rdeg + t • dR) j) ⬝ᵥ dR j =
        ⟪FR.g (ω.2 j).1 (WithLp.toLp 2 (Rdeg j) + t • WithLp.toLp 2 (dR j)) -
          FR.g (ω.2 j).1 (WithLp.toLp 2 (Rdeg j)), WithLp.toLp 2 (dR j)⟫ +
        Real.sqrt Q.α * ⟪WithLp.toLp 2 ((Matrix.of (matSqrtSym θt.1 - matSqrtSym θn.1).1) *ᵥ g j),
          WithLp.toLp 2 (dR j)⟫ +
        2 * t * ⟪WithLp.toLp 2 ((Matrix.of (tildeSR_s Q.α θt).1) *ᵥ dR j), WithLp.toLp 2 (dR j)⟫ +
        2 * ⟪WithLp.toLp 2 ((Matrix.of (tildeSR_s Q.α θt - tildeSR_s Q.α θn).1) *ᵥ Rdeg j),
          WithLp.toLp 2 (dR j)⟫ := fun j => by
      have h0 : rowGradR Q.α g (fun j' v => WithLp.ofLp (FR.g (ω.2 j').1 (WithLp.toLp 2 v)))
          θn.toCol (hball θn (hsub hθn_m)).2.1 j (Rdeg j) ⬝ᵥ dR j = 0 := by
        rw [hstatR j, zero_dotProduct]
      rw [← sub_zero (_ ⬝ᵥ dR j), ← h0, ← sub_dotProduct]
      have hSt : tildeSR Q.α θt.toCol (hball θt (hsub hθt_m)).2.1 = Matrix.of (tildeSR_s Q.α θt).1 :=
        (tildeSR_s_eq (hball θt (hsub hθt_m)).2.1).symm
      have hSn : tildeSR Q.α θn.toCol (hball θn (hsub hθn_m)).2.1 = Matrix.of (tildeSR_s Q.α θn).1 :=
        (tildeSR_s_eq (hball θn (hsub hθn_m)).2.1).symm
      have hLt : CFC.sqrt θt.toCol.ΓL = Matrix.of (matSqrtSym θt.1).1 := rfl
      have hLn : CFC.sqrt θn.toCol.ΓL = Matrix.of (matSqrtSym θn.1).1 := rfl
      simp only [rowGradR, hSt, hSn, hLt, hLn, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
        dotProduct, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mulVec,
        Matrix.sub_apply, Matrix.of_apply, WithLp.ofLp_sub, WithLp.ofLp_add, WithLp.ofLp_smul,
        Submodule.coe_sub, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      have he2 : WithLp.toLp 2 (Rdeg j + t • dR j) = WithLp.toLp 2 (Rdeg j) + t • WithLp.toLp 2 (dR j) := rfl
      rw [he2]
      have hs : (∑ x : K, Real.sqrt Q.α * ((matSqrtSym θt.1).1 a x * g j x) +
            ∑ x : K, 2 * ((tildeSR_s Q.α θt).1 a x * (Rdeg j x + t * dR j x)) -
            (∑ x : K, Real.sqrt Q.α * ((matSqrtSym θn.1).1 a x * g j x) +
            ∑ x : K, 2 * ((tildeSR_s Q.α θn).1 a x * Rdeg j x))) * dR j a =
          ∑ x : K, Real.sqrt Q.α * (dR j a * (((matSqrtSym θt.1).1 a x - (matSqrtSym θn.1).1 a x) * g j x)) +
          ∑ x : K, 2 * t * (dR j a * ((tildeSR_s Q.α θt).1 a x * dR j x)) +
          ∑ x : K, 2 * (dR j a * (((tildeSR_s Q.α θt).1 a x - (tildeSR_s Q.α θn).1 a x) * Rdeg j x)) := by
        simp only [sub_mul, add_mul, Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun x _ => by ring
      linarith
    have hfL_sum : |∑ i : Fin n,
        ⟪FL.g (ω.1 i).1 (WithLp.toLp 2 (Ldeg i) + t • WithLp.toLp 2 (dL i)) -
          FL.g (ω.1 i).1 (WithLp.toLp 2 (Ldeg i)), WithLp.toLp 2 (dL i)⟫| ≤
        (√(n : ℝ) * ‖θn - thetaStar S‖) ^ 2 *
          (C₁L ^ 2 * ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖fderiv ℝ (FL.g (ω.1 i).1) 0‖ ^ 2 +
            (n : ℝ)⁻¹ * ∑ i : Fin n, (1 + ‖FL.g (ω.1 i).1 0‖ + ‖(ω.1 i).2‖) ^ 4 +
            Q.c₃ * C₀L * ((n : ℝ)⁻¹ * ∑ i : Fin n, (1 + ‖FL.g (ω.1 i).1 0‖ + ‖(ω.1 i).2‖) ^ 3))) := by
      have hrow : ∀ i : Fin n,
          |⟪FL.g (ω.1 i).1 (WithLp.toLp 2 (Ldeg i) + t • WithLp.toLp 2 (dL i)) -
            FL.g (ω.1 i).1 (WithLp.toLp 2 (Ldeg i)), WithLp.toLp 2 (dL i)⟫| ≤
          ‖θn - thetaStar S‖ ^ 2 * C₁L ^ 2 *
            (‖fderiv ℝ (FL.g (ω.1 i).1) 0‖ ^ 2 + (1 + ‖FL.g (ω.1 i).1 0‖ + ‖(ω.1 i).2‖) ^ 4 +
              Q.c₃ * C₀L * (1 + ‖FL.g (ω.1 i).1 0‖ + ‖(ω.1 i).2‖) ^ 3) := fun i => by
        set RL := 1 + ‖FL.g (ω.1 i).1 0‖ + ‖(ω.1 i).2‖
        have hRL0 : 0 ≤ RL := by simp only [RL]; positivity
        set B := ‖fderiv ℝ (FL.g (ω.1 i).1) 0‖ + Q.c₃ * (C₀L * RL)
        have hdiff_g : Differentiable ℝ (FL.g (ω.1 i).1) := (H.regL.hc (ω.1 i).1).differentiable (by norm_num)
        have hdiff_dg : Differentiable ℝ (fderiv ℝ (FL.g (ω.1 i).1)) :=
          ((H.regL.hc (ω.1 i).1).fderiv_right (m := 2) (by norm_num)).differentiable (by norm_num)
        have hnorm_seg : ∀ u ∈ closedBall (0 : EK) (C₀L * RL), ‖fderiv ℝ (FL.g (ω.1 i).1) u‖ ≤ B := fun u hu => by
          rw [mem_closedBall, dist_zero_right] at hu
          have hlip : ‖fderiv ℝ (FL.g (ω.1 i).1) u - fderiv ℝ (FL.g (ω.1 i).1) 0‖ ≤ Q.c₃ * ‖u - 0‖ :=
            convex_univ.norm_image_sub_le_of_norm_fderiv_le (fun y _ => hdiff_dg y)
              (fun y _ => H.regL.h3 (ω.1 i).1 y) (Set.mem_univ _) (Set.mem_univ _)
          rw [sub_zero] at hlip
          have htri : ‖fderiv ℝ (FL.g (ω.1 i).1) u‖ ≤ ‖fderiv ℝ (FL.g (ω.1 i).1) 0‖ +
              ‖fderiv ℝ (FL.g (ω.1 i).1) u - fderiv ℝ (FL.g (ω.1 i).1) 0‖ := by
            calc _ = ‖fderiv ℝ (FL.g (ω.1 i).1) 0 + (fderiv ℝ (FL.g (ω.1 i).1) u - fderiv ℝ (FL.g (ω.1 i).1) 0)‖ := by abel_nf
              _ ≤ _ := norm_add_le _ _
          have := mul_le_mul_of_nonneg_left hu Q.hc₃
          linarith
        have hLdeg_b : WithLp.toLp 2 (Ldeg i) ∈ closedBall (0 : EK) (C₀L * RL) := by
          rw [mem_closedBall, dist_zero_right]; exact (hbdL (ω.1 i).1 (ω.1 i).2).1 θn hθn_m
        have hL0_b : WithLp.toLp 2 (L₀ i) ∈ closedBall (0 : EK) (C₀L * RL) := by
          rw [mem_closedBall, dist_zero_right]; exact (hbdL (ω.1 i).1 (ω.1 i).2).1 _ hθs_m
        have hpt_b : WithLp.toLp 2 (Ldeg i) + t • WithLp.toLp 2 (dL i) ∈ closedBall (0 : EK) (C₀L * RL) := by
          have heq : WithLp.toLp 2 (Ldeg i) + t • WithLp.toLp 2 (dL i) =
              (1 - t) • WithLp.toLp 2 (Ldeg i) + t • WithLp.toLp 2 (L₀ i) := by
            have hd : WithLp.toLp 2 (dL i) = WithLp.toLp 2 (L₀ i) - WithLp.toLp 2 (Ldeg i) := rfl
            rw [hd, smul_sub, sub_smul, one_smul]; abel
          rw [heq]
          exact (convex_closedBall (0 : EK) (C₀L * RL)) hLdeg_b hL0_b (by linarith) ht0 (by ring)
        have hdg := (convex_closedBall (0 : EK) (C₀L * RL)).norm_image_sub_le_of_norm_hasFDerivWithin_le
          (fun u _ => (hdiff_g u).hasFDerivAt.hasFDerivWithinAt) hnorm_seg hLdeg_b hpt_b
        have hsub_t : (WithLp.toLp 2 (Ldeg i) + t • WithLp.toLp 2 (dL i)) - WithLp.toLp 2 (Ldeg i) =
            t • WithLp.toLp 2 (dL i) := by abel
        rw [hsub_t, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht0] at hdg
        have hd_le : ‖WithLp.toLp 2 (dL i)‖ ≤ C₁L * RL * ‖θn - thetaStar S‖ := by
          have hde : WithLp.toLp 2 (dL i) =
              rowSolL Q.α FL (ω.1 i).1 (ω.1 i).2 (thetaStar S) -
              rowSolL Q.α FL (ω.1 i).1 (ω.1 i).2 θn := rfl
          rw [hde]
          have hli := (hbdL (ω.1 i).1 (ω.1 i).2).2 (thetaStar S) hθs_m θn hθn_m
          rwa [norm_sub_rev (thetaStar S)] at hli
        have hB0 : 0 ≤ B := by simp only [B]; have := Q.hc₃; positivity
        calc |⟪FL.g (ω.1 i).1 (WithLp.toLp 2 (Ldeg i) + t • WithLp.toLp 2 (dL i)) -
              FL.g (ω.1 i).1 (WithLp.toLp 2 (Ldeg i)), WithLp.toLp 2 (dL i)⟫|
            ≤ ‖FL.g (ω.1 i).1 (WithLp.toLp 2 (Ldeg i) + t • WithLp.toLp 2 (dL i)) -
                FL.g (ω.1 i).1 (WithLp.toLp 2 (Ldeg i))‖ * ‖WithLp.toLp 2 (dL i)‖ := abs_real_inner_le_norm _ _
          _ ≤ (B * (t * ‖WithLp.toLp 2 (dL i)‖)) * ‖WithLp.toLp 2 (dL i)‖ :=
              mul_le_mul_of_nonneg_right hdg (norm_nonneg _)
          _ ≤ B * ‖WithLp.toLp 2 (dL i)‖ ^ 2 := by
              calc (B * (t * ‖WithLp.toLp 2 (dL i)‖)) * ‖WithLp.toLp 2 (dL i)‖
                  = B * ((t * ‖WithLp.toLp 2 (dL i)‖) * ‖WithLp.toLp 2 (dL i)‖) := by ring
                _ ≤ B * (‖WithLp.toLp 2 (dL i)‖ * ‖WithLp.toLp 2 (dL i)‖) :=
                    mul_le_mul_of_nonneg_left
                      (mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (norm_nonneg _) ht1) (norm_nonneg _)) hB0
                _ = B * ‖WithLp.toLp 2 (dL i)‖ ^ 2 := by ring
          _ ≤ B * (C₁L * RL * ‖θn - thetaStar S‖) ^ 2 :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hd_le 2) hB0
          _ = ‖θn - thetaStar S‖ ^ 2 * C₁L ^ 2 * (‖fderiv ℝ (FL.g (ω.1 i).1) 0‖ * RL ^ 2 + Q.c₃ * C₀L * RL ^ 3) := by
              simp only [B]; ring
          _ ≤ ‖θn - thetaStar S‖ ^ 2 * C₁L ^ 2 * (‖fderiv ℝ (FL.g (ω.1 i).1) 0‖ ^ 2 + RL ^ 4 + Q.c₃ * C₀L * RL ^ 3) := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              nlinarith [sq_nonneg (‖fderiv ℝ (FL.g (ω.1 i).1) 0‖ - RL ^ 2)]
      calc |∑ i, _| ≤ ∑ i, |⟪_, _⟫| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i, ‖θn - thetaStar S‖ ^ 2 * C₁L ^ 2 *
              (‖fderiv ℝ (FL.g (ω.1 i).1) 0‖ ^ 2 + (1 + ‖FL.g (ω.1 i).1 0‖ + ‖(ω.1 i).2‖) ^ 4 +
                Q.c₃ * C₀L * (1 + ‖FL.g (ω.1 i).1 0‖ + ‖(ω.1 i).2‖) ^ 3) :=
            Finset.sum_le_sum fun i _ => hrow i
        _ = _ := by
            have hnn : (n : ℝ) * (n : ℝ)⁻¹ = 1 := mul_inv_cancel₀ hn_pos.ne'
            rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
              mul_pow, Real.sq_sqrt hn_pos.le]
            calc _ = ((n : ℝ) * (n : ℝ)⁻¹) * (‖θn - thetaStar S‖ ^ 2 * C₁L ^ 2 *
                      (∑ i : Fin n, ‖fderiv ℝ (FL.g (ω.1 i).1) 0‖ ^ 2 +
                        ∑ i : Fin n, (1 + ‖FL.g (ω.1 i).1 0‖ + ‖(ω.1 i).2‖) ^ 4 +
                        Q.c₃ * C₀L * ∑ i : Fin n, (1 + ‖FL.g (ω.1 i).1 0‖ + ‖(ω.1 i).2‖) ^ 3)) := by
                  rw [hnn, one_mul]
              _ = _ := by ring
    have hfR_sum : |∑ j : Fin p,
        ⟪FR.g (ω.2 j).1 (WithLp.toLp 2 (Rdeg j) + t • WithLp.toLp 2 (dR j)) -
          FR.g (ω.2 j).1 (WithLp.toLp 2 (Rdeg j)), WithLp.toLp 2 (dR j)⟫| ≤
        (√(n : ℝ) * ‖θn - thetaStar S‖) ^ 2 *
          (Q.α⁻¹ * C₁R ^ 2 * ((p : ℝ)⁻¹ * ∑ j : Fin p, ‖fderiv ℝ (FR.g (ω.2 j).1) 0‖ ^ 2 +
            (p : ℝ)⁻¹ * ∑ j : Fin p, (1 + ‖FR.g (ω.2 j).1 0‖ + ‖(ω.2 j).2‖) ^ 4 +
            Q.c₃ * C₀R * ((p : ℝ)⁻¹ * ∑ j : Fin p, (1 + ‖FR.g (ω.2 j).1 0‖ + ‖(ω.2 j).2‖) ^ 3))) := by
      have hrow : ∀ j : Fin p,
          |⟪FR.g (ω.2 j).1 (WithLp.toLp 2 (Rdeg j) + t • WithLp.toLp 2 (dR j)) -
            FR.g (ω.2 j).1 (WithLp.toLp 2 (Rdeg j)), WithLp.toLp 2 (dR j)⟫| ≤
          ‖θn - thetaStar S‖ ^ 2 * C₁R ^ 2 *
            (‖fderiv ℝ (FR.g (ω.2 j).1) 0‖ ^ 2 + (1 + ‖FR.g (ω.2 j).1 0‖ + ‖(ω.2 j).2‖) ^ 4 +
              Q.c₃ * C₀R * (1 + ‖FR.g (ω.2 j).1 0‖ + ‖(ω.2 j).2‖) ^ 3) := fun j => by
        set RR := 1 + ‖FR.g (ω.2 j).1 0‖ + ‖(ω.2 j).2‖
        have hRR0 : 0 ≤ RR := by simp only [RR]; positivity
        set B := ‖fderiv ℝ (FR.g (ω.2 j).1) 0‖ + Q.c₃ * (C₀R * RR)
        have hdiff_g : Differentiable ℝ (FR.g (ω.2 j).1) := (H.regR.hc (ω.2 j).1).differentiable (by norm_num)
        have hdiff_dg : Differentiable ℝ (fderiv ℝ (FR.g (ω.2 j).1)) :=
          ((H.regR.hc (ω.2 j).1).fderiv_right (m := 2) (by norm_num)).differentiable (by norm_num)
        have hnorm_seg : ∀ u ∈ closedBall (0 : EK) (C₀R * RR), ‖fderiv ℝ (FR.g (ω.2 j).1) u‖ ≤ B := fun u hu => by
          rw [mem_closedBall, dist_zero_right] at hu
          have hlip : ‖fderiv ℝ (FR.g (ω.2 j).1) u - fderiv ℝ (FR.g (ω.2 j).1) 0‖ ≤ Q.c₃ * ‖u - 0‖ :=
            convex_univ.norm_image_sub_le_of_norm_fderiv_le (fun y _ => hdiff_dg y)
              (fun y _ => H.regR.h3 (ω.2 j).1 y) (Set.mem_univ _) (Set.mem_univ _)
          rw [sub_zero] at hlip
          have htri : ‖fderiv ℝ (FR.g (ω.2 j).1) u‖ ≤ ‖fderiv ℝ (FR.g (ω.2 j).1) 0‖ +
              ‖fderiv ℝ (FR.g (ω.2 j).1) u - fderiv ℝ (FR.g (ω.2 j).1) 0‖ := by
            calc _ = ‖fderiv ℝ (FR.g (ω.2 j).1) 0 + (fderiv ℝ (FR.g (ω.2 j).1) u - fderiv ℝ (FR.g (ω.2 j).1) 0)‖ := by abel_nf
              _ ≤ _ := norm_add_le _ _
          have := mul_le_mul_of_nonneg_left hu Q.hc₃
          linarith
        have hRdeg_b : WithLp.toLp 2 (Rdeg j) ∈ closedBall (0 : EK) (C₀R * RR) := by
          rw [mem_closedBall, dist_zero_right]; exact (hbdR (ω.2 j).1 (ω.2 j).2).1 θn hθn_m
        have hR0_b : WithLp.toLp 2 (R₀ j) ∈ closedBall (0 : EK) (C₀R * RR) := by
          rw [mem_closedBall, dist_zero_right]; exact (hbdR (ω.2 j).1 (ω.2 j).2).1 _ hθs_m
        have hpt_b : WithLp.toLp 2 (Rdeg j) + t • WithLp.toLp 2 (dR j) ∈ closedBall (0 : EK) (C₀R * RR) := by
          have heq : WithLp.toLp 2 (Rdeg j) + t • WithLp.toLp 2 (dR j) =
              (1 - t) • WithLp.toLp 2 (Rdeg j) + t • WithLp.toLp 2 (R₀ j) := by
            have hd : WithLp.toLp 2 (dR j) = WithLp.toLp 2 (R₀ j) - WithLp.toLp 2 (Rdeg j) := rfl
            rw [hd, smul_sub, sub_smul, one_smul]; abel
          rw [heq]
          exact (convex_closedBall (0 : EK) (C₀R * RR)) hRdeg_b hR0_b (by linarith) ht0 (by ring)
        have hdg := (convex_closedBall (0 : EK) (C₀R * RR)).norm_image_sub_le_of_norm_hasFDerivWithin_le
          (fun u _ => (hdiff_g u).hasFDerivAt.hasFDerivWithinAt) hnorm_seg hRdeg_b hpt_b
        have hsub_t : (WithLp.toLp 2 (Rdeg j) + t • WithLp.toLp 2 (dR j)) - WithLp.toLp 2 (Rdeg j) =
            t • WithLp.toLp 2 (dR j) := by abel
        rw [hsub_t, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht0] at hdg
        have hd_le : ‖WithLp.toLp 2 (dR j)‖ ≤ C₁R * RR * ‖θn - thetaStar S‖ := by
          have hde : WithLp.toLp 2 (dR j) =
              rowSolR Q.α FR (ω.2 j).1 (ω.2 j).2 (thetaStar S) -
              rowSolR Q.α FR (ω.2 j).1 (ω.2 j).2 θn := rfl
          rw [hde]
          have hri := (hbdR (ω.2 j).1 (ω.2 j).2).2 (thetaStar S) hθs_m θn hθn_m
          rwa [norm_sub_rev (thetaStar S)] at hri
        have hB0 : 0 ≤ B := by simp only [B]; have := Q.hc₃; positivity
        calc |⟪FR.g (ω.2 j).1 (WithLp.toLp 2 (Rdeg j) + t • WithLp.toLp 2 (dR j)) -
              FR.g (ω.2 j).1 (WithLp.toLp 2 (Rdeg j)), WithLp.toLp 2 (dR j)⟫|
            ≤ ‖FR.g (ω.2 j).1 (WithLp.toLp 2 (Rdeg j) + t • WithLp.toLp 2 (dR j)) -
                FR.g (ω.2 j).1 (WithLp.toLp 2 (Rdeg j))‖ * ‖WithLp.toLp 2 (dR j)‖ := abs_real_inner_le_norm _ _
          _ ≤ (B * (t * ‖WithLp.toLp 2 (dR j)‖)) * ‖WithLp.toLp 2 (dR j)‖ :=
              mul_le_mul_of_nonneg_right hdg (norm_nonneg _)
          _ ≤ B * ‖WithLp.toLp 2 (dR j)‖ ^ 2 := by
              calc (B * (t * ‖WithLp.toLp 2 (dR j)‖)) * ‖WithLp.toLp 2 (dR j)‖
                  = B * ((t * ‖WithLp.toLp 2 (dR j)‖) * ‖WithLp.toLp 2 (dR j)‖) := by ring
                _ ≤ B * (‖WithLp.toLp 2 (dR j)‖ * ‖WithLp.toLp 2 (dR j)‖) :=
                    mul_le_mul_of_nonneg_left
                      (mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (norm_nonneg _) ht1) (norm_nonneg _)) hB0
                _ = B * ‖WithLp.toLp 2 (dR j)‖ ^ 2 := by ring
          _ ≤ B * (C₁R * RR * ‖θn - thetaStar S‖) ^ 2 :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hd_le 2) hB0
          _ = ‖θn - thetaStar S‖ ^ 2 * C₁R ^ 2 * (‖fderiv ℝ (FR.g (ω.2 j).1) 0‖ * RR ^ 2 + Q.c₃ * C₀R * RR ^ 3) := by
              simp only [B]; ring
          _ ≤ ‖θn - thetaStar S‖ ^ 2 * C₁R ^ 2 * (‖fderiv ℝ (FR.g (ω.2 j).1) 0‖ ^ 2 + RR ^ 4 + Q.c₃ * C₀R * RR ^ 3) := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              nlinarith [sq_nonneg (‖fderiv ℝ (FR.g (ω.2 j).1) 0‖ - RR ^ 2)]
      calc |∑ j, _| ≤ ∑ j, |⟪_, _⟫| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ j, ‖θn - thetaStar S‖ ^ 2 * C₁R ^ 2 *
              (‖fderiv ℝ (FR.g (ω.2 j).1) 0‖ ^ 2 + (1 + ‖FR.g (ω.2 j).1 0‖ + ‖(ω.2 j).2‖) ^ 4 +
                Q.c₃ * C₀R * (1 + ‖FR.g (ω.2 j).1 0‖ + ‖(ω.2 j).2‖) ^ 3) :=
            Finset.sum_le_sum fun j _ => hrow j
        _ = _ := by
            have hnp1 : (n : ℝ) * Q.α⁻¹ * (p : ℝ)⁻¹ = 1 := by
              rw [hp_eq, mul_comm (n : ℝ)]
              exact mul_inv_cancel₀ (mul_ne_zero (inv_ne_zero Q.hα.ne') hn_pos.ne')
            rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
              mul_pow, Real.sq_sqrt hn_pos.le]
            calc _ = ((n : ℝ) * Q.α⁻¹ * (p : ℝ)⁻¹) * (‖θn - thetaStar S‖ ^ 2 * C₁R ^ 2 *
                      (∑ j : Fin p, ‖fderiv ℝ (FR.g (ω.2 j).1) 0‖ ^ 2 +
                        ∑ j : Fin p, (1 + ‖FR.g (ω.2 j).1 0‖ + ‖(ω.2 j).2‖) ^ 4 +
                        Q.c₃ * C₀R * ∑ j : Fin p, (1 + ‖FR.g (ω.2 j).1 0‖ + ‖(ω.2 j).2‖) ^ 3)) := by
                  rw [hnp1, one_mul]
              _ = _ := by ring
    have hsqR_sum : |∑ i : Fin n,
        ⟪WithLp.toLp 2 ((Matrix.of (matSqrtSym θt.2.1 - matSqrtSym θn.2.1).1) *ᵥ h i),
          WithLp.toLp 2 (dL i)⟫| ≤ kR * M * Bs * sL * bdL := by
      have hmn : ‖Matrix.of.symm (Matrix.of (matSqrtSym θt.2.1 - matSqrtSym θn.2.1).1)‖ ≤ M * (Bs / √(n : ℝ)) :=
        ((hM θt hθt_m θn hθn_m).2.2.2.1).trans (mul_le_mul_of_nonneg_left hθt_diff hM0)
      calc |∑ i, _| ≤ ∑ i, |⟪_, _⟫| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i, kR * (M * (Bs / √(n : ℝ))) * ‖WithLp.toLp 2 (h i)‖ * ‖WithLp.toLp 2 (dL i)‖ :=
            Finset.sum_le_sum fun i _ => (abs_real_inner_le_norm _ _).trans
              (mul_le_mul_of_nonneg_right
                ((norm_mulVec_le_of_mat _ (WithLp.toLp 2 (h i))).trans
                  (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmn (by positivity)) (norm_nonneg _)))
                (norm_nonneg _))
        _ = kR * (M * (Bs / √(n : ℝ))) * ∑ i, ‖WithLp.toLp 2 (h i)‖ * ‖WithLp.toLp 2 (dL i)‖ := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
        _ ≤ kR * (M * (Bs / √(n : ℝ))) * ((√(n : ℝ) * sL) * bdL) :=
            mul_le_mul_of_nonneg_left
              ((sum_mul_le_sqrt_mul_sqrt _ _ (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)).trans
                (mul_le_mul hnh_le hndL_le (Real.sqrt_nonneg _) (by positivity))) (by positivity)
        _ = kR * M * Bs * sL * bdL := by field_simp
    have hsqL_sum : |∑ j : Fin p,
        Real.sqrt Q.α * ⟪WithLp.toLp 2 ((Matrix.of (matSqrtSym θt.1 - matSqrtSym θn.1).1) *ᵥ g j),
          WithLp.toLp 2 (dR j)⟫| ≤
        Real.sqrt Q.α * kR * M * (Real.sqrt Q.α)⁻¹ * Bs * sR * bdR := by
      have hmn : ‖Matrix.of.symm (Matrix.of (matSqrtSym θt.1 - matSqrtSym θn.1).1)‖ ≤ M * (Bs / √(n : ℝ)) :=
        ((hM θt hθt_m θn hθn_m).2.2.1).trans (mul_le_mul_of_nonneg_left hθt_diff hM0)
      calc |∑ j, _| ≤ ∑ j, |Real.sqrt Q.α * ⟪_, _⟫| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ j, Real.sqrt Q.α * (kR * (M * (Bs / √(n : ℝ))) * ‖WithLp.toLp 2 (g j)‖ * ‖WithLp.toLp 2 (dR j)‖) :=
            Finset.sum_le_sum fun j _ => by
              rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
              exact mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm _ _).trans
                (mul_le_mul_of_nonneg_right
                  ((norm_mulVec_le_of_mat _ (WithLp.toLp 2 (g j))).trans
                    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmn (by positivity)) (norm_nonneg _)))
                  (norm_nonneg _))) (Real.sqrt_nonneg _)
        _ = Real.sqrt Q.α * (kR * (M * (Bs / √(n : ℝ)))) * ∑ j, ‖WithLp.toLp 2 (g j)‖ * ‖WithLp.toLp 2 (dR j)‖ := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
        _ ≤ Real.sqrt Q.α * (kR * (M * (Bs / √(n : ℝ)))) * ((√(p : ℝ) * sR) * bdR) :=
            mul_le_mul_of_nonneg_left
              ((sum_mul_le_sqrt_mul_sqrt _ _ (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)).trans
                (mul_le_mul hng_le hndR_le (Real.sqrt_nonneg _) (by positivity))) (by positivity)
        _ = Real.sqrt Q.α * kR * M * (Real.sqrt Q.α)⁻¹ * Bs * sR * bdR := by
            rw [hsq_np]; have hαs : Real.sqrt Q.α ≠ 0 := (Real.sqrt_pos.2 Q.hα).ne'; field_simp
    have hSL1_sum : |∑ i : Fin n,
        2 * t * ⟪WithLp.toLp 2 ((Matrix.of (tildeSL_s Q.α θt).1) *ᵥ dL i), WithLp.toLp 2 (dL i)⟫| ≤
        2 * kR * M * bdL ^ 2 := by
      have hmn : ‖Matrix.of.symm (Matrix.of (tildeSL_s Q.α θt).1)‖ ≤ M := (hM θt hθt_m θn hθn_m).1
      calc |∑ i, _| ≤ ∑ i, |2 * t * ⟪_, _⟫| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i, 2 * (kR * M) * ‖WithLp.toLp 2 (dL i)‖ ^ 2 :=
            Finset.sum_le_sum fun i _ => by
              rw [abs_mul, abs_of_nonneg (by positivity)]
              exact (mul_le_mul (by linarith : 2 * t ≤ 2) ((abs_real_inner_le_norm _ _).trans
                (mul_le_mul_of_nonneg_right
                  ((norm_mulVec_le_of_mat _ (WithLp.toLp 2 (dL i))).trans
                    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmn (by positivity)) (norm_nonneg _)))
                  (norm_nonneg _))) (abs_nonneg _) (by norm_num)).trans (le_of_eq (by simp only [kR]; ring))
        _ = 2 * kR * M * ∑ i, ‖WithLp.toLp 2 (dL i)‖ ^ 2 := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
        _ ≤ 2 * kR * M * bdL ^ 2 := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hndL_le 2
            rwa [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)] at hsq
    have hSL2_sum : |∑ i : Fin n,
        2 * ⟪WithLp.toLp 2 ((Matrix.of (tildeSL_s Q.α θt - tildeSL_s Q.α θn).1) *ᵥ Ldeg i),
          WithLp.toLp 2 (dL i)⟫| ≤ 2 * kR * M * Bs * (C₀L * sL) * bdL := by
      have hmn : ‖Matrix.of.symm (Matrix.of (tildeSL_s Q.α θt - tildeSL_s Q.α θn).1)‖ ≤ M * (Bs / √(n : ℝ)) :=
        ((hM θt hθt_m θn hθn_m).2.2.2.2.1).trans (mul_le_mul_of_nonneg_left hθt_diff hM0)
      calc |∑ i, _| ≤ ∑ i, |2 * ⟪_, _⟫| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i, 2 * (kR * (M * (Bs / √(n : ℝ)))) * ‖WithLp.toLp 2 (Ldeg i)‖ * ‖WithLp.toLp 2 (dL i)‖ :=
            Finset.sum_le_sum fun i _ => by
              rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
              exact (mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm _ _).trans
                (mul_le_mul_of_nonneg_right
                  ((norm_mulVec_le_of_mat _ (WithLp.toLp 2 (Ldeg i))).trans
                    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmn (by positivity)) (norm_nonneg _)))
                  (norm_nonneg _))) (by norm_num : (0 : ℝ) ≤ 2)).trans (le_of_eq (by ring))
        _ = 2 * kR * (M * (Bs / √(n : ℝ))) * ∑ i, ‖WithLp.toLp 2 (Ldeg i)‖ * ‖WithLp.toLp 2 (dL i)‖ := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
        _ ≤ 2 * kR * (M * (Bs / √(n : ℝ))) * ((C₀L * √(n : ℝ) * sL) * bdL) :=
            mul_le_mul_of_nonneg_left
              ((sum_mul_le_sqrt_mul_sqrt _ _ (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)).trans
                (mul_le_mul hnLdeg_le hndL_le (Real.sqrt_nonneg _) (by positivity))) (by positivity)
        _ = 2 * kR * M * Bs * (C₀L * sL) * bdL := by field_simp
    have hSR1_sum : |∑ j : Fin p,
        2 * t * ⟪WithLp.toLp 2 ((Matrix.of (tildeSR_s Q.α θt).1) *ᵥ dR j), WithLp.toLp 2 (dR j)⟫| ≤
        2 * kR * M * bdR ^ 2 := by
      have hmn : ‖Matrix.of.symm (Matrix.of (tildeSR_s Q.α θt).1)‖ ≤ M := (hM θt hθt_m θn hθn_m).2.1
      calc |∑ j, _| ≤ ∑ j, |2 * t * ⟪_, _⟫| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ j, 2 * (kR * M) * ‖WithLp.toLp 2 (dR j)‖ ^ 2 :=
            Finset.sum_le_sum fun j _ => by
              rw [abs_mul, abs_of_nonneg (by positivity)]
              exact (mul_le_mul (by linarith : 2 * t ≤ 2) ((abs_real_inner_le_norm _ _).trans
                (mul_le_mul_of_nonneg_right
                  ((norm_mulVec_le_of_mat _ (WithLp.toLp 2 (dR j))).trans
                    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmn (by positivity)) (norm_nonneg _)))
                  (norm_nonneg _))) (abs_nonneg _) (by norm_num)).trans (le_of_eq (by simp only [kR]; ring))
        _ = 2 * kR * M * ∑ j, ‖WithLp.toLp 2 (dR j)‖ ^ 2 := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
        _ ≤ 2 * kR * M * bdR ^ 2 := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hndR_le 2
            rwa [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)] at hsq
    have hSR2_sum : |∑ j : Fin p,
        2 * ⟪WithLp.toLp 2 ((Matrix.of (tildeSR_s Q.α θt - tildeSR_s Q.α θn).1) *ᵥ Rdeg j),
          WithLp.toLp 2 (dR j)⟫| ≤ 2 * kR * M * (Real.sqrt Q.α)⁻¹ * Bs * (C₀R * sR) * bdR := by
      have hmn : ‖Matrix.of.symm (Matrix.of (tildeSR_s Q.α θt - tildeSR_s Q.α θn).1)‖ ≤ M * (Bs / √(n : ℝ)) :=
        ((hM θt hθt_m θn hθn_m).2.2.2.2.2).trans (mul_le_mul_of_nonneg_left hθt_diff hM0)
      calc |∑ j, _| ≤ ∑ j, |2 * ⟪_, _⟫| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ j, 2 * (kR * (M * (Bs / √(n : ℝ)))) * ‖WithLp.toLp 2 (Rdeg j)‖ * ‖WithLp.toLp 2 (dR j)‖ :=
            Finset.sum_le_sum fun j _ => by
              rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
              exact (mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm _ _).trans
                (mul_le_mul_of_nonneg_right
                  ((norm_mulVec_le_of_mat _ (WithLp.toLp 2 (Rdeg j))).trans
                    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmn (by positivity)) (norm_nonneg _)))
                  (norm_nonneg _))) (by norm_num : (0 : ℝ) ≤ 2)).trans (le_of_eq (by ring))
        _ = 2 * kR * (M * (Bs / √(n : ℝ))) * ∑ j, ‖WithLp.toLp 2 (Rdeg j)‖ * ‖WithLp.toLp 2 (dR j)‖ := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
        _ ≤ 2 * kR * (M * (Bs / √(n : ℝ))) * ((C₀R * √(p : ℝ) * sR) * bdR) :=
            mul_le_mul_of_nonneg_left
              ((sum_mul_le_sqrt_mul_sqrt _ _ (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)).trans
                (mul_le_mul hnRdeg_le hndR_le (Real.sqrt_nonneg _) (by positivity))) (by positivity)
        _ = 2 * kR * M * (Real.sqrt Q.α)⁻¹ * Bs * (C₀R * sR) * bdR := by
            rw [hsq_np]; have hαs : Real.sqrt Q.α ≠ 0 := (Real.sqrt_pos.2 Q.hα).ne'; field_simp
    have hsumL : ∑ i : Fin n,
        rowGradL Q.α h (fun i' v => WithLp.ofLp (FL.g (ω.1 i').1 (WithLp.toLp 2 v)))
          θt.toCol (hball θt (hsub hθt_m)).1 i ((Ldeg + t • dL) i) ⬝ᵥ dL i =
        (∑ i, ⟪FL.g (ω.1 i).1 (WithLp.toLp 2 (Ldeg i) + t • WithLp.toLp 2 (dL i)) -
            FL.g (ω.1 i).1 (WithLp.toLp 2 (Ldeg i)), WithLp.toLp 2 (dL i)⟫) +
        (∑ i, ⟪WithLp.toLp 2 ((Matrix.of (matSqrtSym θt.2.1 - matSqrtSym θn.2.1).1) *ᵥ h i),
            WithLp.toLp 2 (dL i)⟫) +
        (∑ i, 2 * t * ⟪WithLp.toLp 2 ((Matrix.of (tildeSL_s Q.α θt).1) *ᵥ dL i), WithLp.toLp 2 (dL i)⟫) +
        (∑ i, 2 * ⟪WithLp.toLp 2 ((Matrix.of (tildeSL_s Q.α θt - tildeSL_s Q.α θn).1) *ᵥ Ldeg i),
            WithLp.toLp 2 (dL i)⟫) := by
      rw [Finset.sum_congr rfl fun i _ => hL_split i]
      simp only [Finset.sum_add_distrib]
    have hsumR : ∑ j : Fin p,
        rowGradR Q.α g (fun j' v => WithLp.ofLp (FR.g (ω.2 j').1 (WithLp.toLp 2 v)))
          θt.toCol (hball θt (hsub hθt_m)).2.1 j ((Rdeg + t • dR) j) ⬝ᵥ dR j =
        (∑ j, ⟪FR.g (ω.2 j).1 (WithLp.toLp 2 (Rdeg j) + t • WithLp.toLp 2 (dR j)) -
            FR.g (ω.2 j).1 (WithLp.toLp 2 (Rdeg j)), WithLp.toLp 2 (dR j)⟫) +
        (∑ j, Real.sqrt Q.α * ⟪WithLp.toLp 2 ((Matrix.of (matSqrtSym θt.1 - matSqrtSym θn.1).1) *ᵥ g j),
            WithLp.toLp 2 (dR j)⟫) +
        (∑ j, 2 * t * ⟪WithLp.toLp 2 ((Matrix.of (tildeSR_s Q.α θt).1) *ᵥ dR j), WithLp.toLp 2 (dR j)⟫) +
        (∑ j, 2 * ⟪WithLp.toLp 2 ((Matrix.of (tildeSR_s Q.α θt - tildeSR_s Q.α θn).1) *ᵥ Rdeg j),
            WithLp.toLp 2 (dR j)⟫) := by
      rw [Finset.sum_congr rfl fun j _ => hR_split j]
      simp only [Finset.sum_add_distrib]
    rw [show ∑ i : Fin n,
          rowGradL Q.α h (fun i' v => WithLp.ofLp (FL.g (ω.1 i').1 (WithLp.toLp 2 v)))
            (thetaCol g h (Ldeg + t • dL) (Rdeg + t • dR)).toCol
            (hball _ (hsub (hseg_mem t ht))).1 i ((Ldeg + t • dL) i) ⬝ᵥ dL i = _ from hsumL,
        show ∑ j : Fin p,
          rowGradR Q.α g (fun j' v => WithLp.ofLp (FR.g (ω.2 j').1 (WithLp.toLp 2 v)))
            (thetaCol g h (Ldeg + t • dL) (Rdeg + t • dR)).toCol
            (hball _ (hsub (hseg_mem t ht))).2.1 j ((Rdeg + t • dR) j) ⬝ᵥ dR j = _ from hsumR]
    have htri := abs_add_le
      (((∑ i, ⟪FL.g (ω.1 i).1 (WithLp.toLp 2 (Ldeg i) + t • WithLp.toLp 2 (dL i)) -
          FL.g (ω.1 i).1 (WithLp.toLp 2 (Ldeg i)), WithLp.toLp 2 (dL i)⟫) +
        (∑ i, ⟪WithLp.toLp 2 ((Matrix.of (matSqrtSym θt.2.1 - matSqrtSym θn.2.1).1) *ᵥ h i),
          WithLp.toLp 2 (dL i)⟫) +
        (∑ i, 2 * t * ⟪WithLp.toLp 2 ((Matrix.of (tildeSL_s Q.α θt).1) *ᵥ dL i), WithLp.toLp 2 (dL i)⟫) +
        (∑ i, 2 * ⟪WithLp.toLp 2 ((Matrix.of (tildeSL_s Q.α θt - tildeSL_s Q.α θn).1) *ᵥ Ldeg i),
          WithLp.toLp 2 (dL i)⟫)))
      (((∑ j, ⟪FR.g (ω.2 j).1 (WithLp.toLp 2 (Rdeg j) + t • WithLp.toLp 2 (dR j)) -
          FR.g (ω.2 j).1 (WithLp.toLp 2 (Rdeg j)), WithLp.toLp 2 (dR j)⟫) +
        (∑ j, Real.sqrt Q.α * ⟪WithLp.toLp 2 ((Matrix.of (matSqrtSym θt.1 - matSqrtSym θn.1).1) *ᵥ g j),
          WithLp.toLp 2 (dR j)⟫) +
        (∑ j, 2 * t * ⟪WithLp.toLp 2 ((Matrix.of (tildeSR_s Q.α θt).1) *ᵥ dR j), WithLp.toLp 2 (dR j)⟫) +
        (∑ j, 2 * ⟪WithLp.toLp 2 ((Matrix.of (tildeSR_s Q.α θt - tildeSR_s Q.α θn).1) *ᵥ Rdeg j),
          WithLp.toLp 2 (dR j)⟫)))
    have htriL : ∀ a b c d : ℝ, |a + b + c + d| ≤ |a| + |b| + |c| + |d| := fun a b c d => by
      have h1 := abs_add_le (a + b + c) d
      have h2 := abs_add_le (a + b) c
      have h3 := abs_add_le a b
      linarith
    have hL4 := htriL
      (∑ i, ⟪FL.g (ω.1 i).1 (WithLp.toLp 2 (Ldeg i) + t • WithLp.toLp 2 (dL i)) -
        FL.g (ω.1 i).1 (WithLp.toLp 2 (Ldeg i)), WithLp.toLp 2 (dL i)⟫)
      (∑ i, ⟪WithLp.toLp 2 ((Matrix.of (matSqrtSym θt.2.1 - matSqrtSym θn.2.1).1) *ᵥ h i),
        WithLp.toLp 2 (dL i)⟫)
      (∑ i, 2 * t * ⟪WithLp.toLp 2 ((Matrix.of (tildeSL_s Q.α θt).1) *ᵥ dL i), WithLp.toLp 2 (dL i)⟫)
      (∑ i, 2 * ⟪WithLp.toLp 2 ((Matrix.of (tildeSL_s Q.α θt - tildeSL_s Q.α θn).1) *ᵥ Ldeg i),
        WithLp.toLp 2 (dL i)⟫)
    have hR4 := htriL
      (∑ j, ⟪FR.g (ω.2 j).1 (WithLp.toLp 2 (Rdeg j) + t • WithLp.toLp 2 (dR j)) -
        FR.g (ω.2 j).1 (WithLp.toLp 2 (Rdeg j)), WithLp.toLp 2 (dR j)⟫)
      (∑ j, Real.sqrt Q.α * ⟪WithLp.toLp 2 ((Matrix.of (matSqrtSym θt.1 - matSqrtSym θn.1).1) *ᵥ g j),
        WithLp.toLp 2 (dR j)⟫)
      (∑ j, 2 * t * ⟪WithLp.toLp 2 ((Matrix.of (tildeSR_s Q.α θt).1) *ᵥ dR j), WithLp.toLp 2 (dR j)⟫)
      (∑ j, 2 * ⟪WithLp.toLp 2 ((Matrix.of (tildeSR_s Q.α θt - tildeSR_s Q.α θn).1) *ᵥ Rdeg j),
        WithLp.toLp 2 (dR j)⟫)
    unfold Mval_fn
    dsimp only
    linarith
  let f' : ℝ → ℝ := fun s =>
    if hs : s ∈ Set.Icc (0 : ℝ) 1 then
      ∑ i : Fin n,
          rowGradL Q.α h (fun i' v => WithLp.ofLp (FL.g (ω.1 i').1 (WithLp.toLp 2 v)))
            (thetaCol g h (Ldeg + s • dL) (Rdeg + s • dR)).toCol
            (hball _ (hsub (hseg_mem s hs))).1 i ((Ldeg + s • dL) i) ⬝ᵥ dL i +
      ∑ j : Fin p,
          rowGradR Q.α g (fun j' v => WithLp.ofLp (FR.g (ω.2 j').1 (WithLp.toLp 2 v)))
            (thetaCol g h (Ldeg + s • dL) (Rdeg + s • dR)).toCol
            (hball _ (hsub (hseg_mem s hs))).2.1 j ((Rdeg + s • dR) j) ⬝ᵥ dR j
    else 0
  have hmvt := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun s => Ωaux (γ s)) (f' := f')
    (C := Mval_fn FL FR Q.α Q.c₃ M C₀L C₁L C₀R C₁R (thetaStar S) θn n p ω)
    (fun s hs => by
      have hf's : f' s = _ := dite_eq_left hs
      rw [hf's]; exact (hφ_deriv s hs).hasDerivWithinAt)
    (fun s hs => by
      have hf's : f' s = _ := dite_eq_left hs
      rw [hf's, Real.norm_eq_abs]; exact hderiv_le s hs)
    (Set.left_mem_Icc.2 zero_le_one) (Set.right_mem_Icc.2 zero_le_one)
  have hγ0 : γ 0 = (Ldeg, Rdeg) := by simp [γ]
  have hγ1 : γ 1 = (L₀, R₀) := by simp [γ, dL, dR]
  rw [hγ1, hγ0, Real.norm_eq_abs, Real.norm_eq_abs, sub_zero, abs_one, mul_one] at hmvt
  exact hmvt.trans (le_abs_self _)

/-- **Step 4b of `prop:gordon`**: `|Ω_aux(x₀) - Ω_aux(x°)| = O_p(1)` along the segment `[x°, x₀]`. -/
theorem gordon_step4_diff {Q : Est.Consts ι₀ κ₀} {FL : RowSide ΞL K} {FR : RowSide ΞR K}
    {PL : Measure ΞL} {PR : Measure ΞR} (S : PopSol Q FL FR PL PR) (H : PopHyp Q FL FR PL PR)
    (hQL : S.QL.PosDef) (hQR : S.QR.PosDef)
    {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hball : ∀ θ ∈ ball (thetaStar S) (2 * r₀),
      (Matrix.of θ.1.1).PosDef ∧ (Matrix.of θ.2.1.1).PosDef ∧
      ‖(2 : ℝ) • symCLM (tildeSL_s Q.α θ) - mclm (S.tL : Matrix K K ℝ)‖ ≤ Q.μ / 2 ∧
      ‖(2 : ℝ) • symCLM (tildeSR_s Q.α θ) - mclm (S.tR : Matrix K K ℝ)‖ ≤ Q.μ / 2)
    (hg6L : MemLp (fun ξ => ‖FL.g ξ 0‖) (6 : ℝ≥0) PL)
    (hg6R : MemLp (fun ς => ‖FR.g ς 0‖) (6 : ℝ≥0) PR)
    (hd2L : Integrable (fun ξ => ‖fderiv ℝ (FL.g ξ) 0‖ ^ 2) PL)
    (hd2R : Integrable (fun ς => ‖fderiv ℝ (FR.g ς) 0‖ ^ 2) PR)
    {fL : ΞL → (K → ℝ) → ℝ} {fR : ΞR → (K → ℝ) → ℝ}
    (hfL : ∀ ξ ℓ, HasFDerivAt (fL ξ) (dotCLM (WithLp.ofLp (FL.g ξ (WithLp.toLp 2 ℓ)))) ℓ)
    (hfR : ∀ ς ρ, HasFDerivAt (fR ς) (dotCLM (WithLp.ofLp (FR.g ς (WithLp.toLp 2 ρ)))) ρ)
    (nSeq pSeq : ℕ → ℕ)
    (hnp : ∀ m, (nSeq m : ℝ) = Q.α * (pSeq m : ℝ))
    (hn_lim : Tendsto nSeq atTop atTop)
    {r : ℝ} (hr : 0 < r) (hrr₀ : r ≤ r₀)
    (huniq_lim : Tendsto (fun m => (gordonMeas (K := K) PL PR (nSeq m) (pSeq m)).real
      {ω | ¬ (∃! θ, θ ∈ closedBall (thetaStar S) r ∧
                ThetaN Q.α FL FR (nSeq m) (pSeq m) ω θ = θ)}) atTop (𝓝 0))
    (hθ_rate : BddP (fun m => gordonMeas (K := K) PL PR (nSeq m) (pSeq m))
      (fun m ω => √(nSeq m : ℝ) *
        ‖thetaSel Q.α FL FR (thetaStar S) r (nSeq m) (pSeq m) ω - thetaStar S‖)) :
    BddP (fun m => gordonMeas (K := K) PL PR (nSeq m) (pSeq m))
      (fun m ω =>
        let θn := thetaSel Q.α FL FR (thetaStar S) r (nSeq m) (pSeq m) ω
        let xDeg := (LsolN Q.α FL (nSeq m) (pSeq m) ω θn, RsolN Q.α FR (nSeq m) (pSeq m) ω θn)
        let xZero := (LsolN Q.α FL (nSeq m) (pSeq m) ω (thetaStar S),
                      RsolN Q.α FR (nSeq m) (pSeq m) ω (thetaStar S))
        let Ωaux := omegaAux Q.α (gMatN (nSeq m) (pSeq m) ω) (hMatN (nSeq m) (pSeq m) ω)
          (fun i => fL (ω.1 i).1) (fun j => fR (ω.2 j).1)
        Ωaux xZero - Ωaux xDeg) := by
  have : IsProbabilityMeasure PL := H.probL
  have : IsProbabilityMeasure PR := H.probR
  obtain ⟨M, hM0, hM⟩ := exists_lip_gordon_maps S hr₀ hball
  obtain ⟨C₀L, hC₀L, C₁L, hC₁L, _, _, hbdL⟩ := rowSolL_bounds S H hr₀ hball
  obtain ⟨C₀R, hC₀R, C₁R, hC₁R, _, _, hbdR⟩ := rowSolR_bounds S H hr₀ hball
  have havgL2 := bddP_avgL (K := K) (PL := PL) (PR := PR) nSeq pSeq
    (φ := fun w => (1 + ‖FL.g w.1 0‖ + ‖w.2‖) ^ 2) (fun _ => sq_nonneg _)
    (integrable_RL_pow FL PL hg6L (m := 2) (by norm_num))
  have havgR2 := bddP_avgR (K := K) (PL := PL) (PR := PR) nSeq pSeq
    (φ := fun w => (1 + ‖FR.g w.1 0‖ + ‖w.2‖) ^ 2) (fun _ => sq_nonneg _)
    (integrable_RL_pow FR PR hg6R (m := 2) (by norm_num))
  have havgL3 := bddP_avgL (K := K) (PL := PL) (PR := PR) nSeq pSeq
    (φ := fun w => (1 + ‖FL.g w.1 0‖ + ‖w.2‖) ^ 3) (fun _ => by positivity)
    (integrable_RL_pow FL PL hg6L (m := 3) (by norm_num))
  have havgR3 := bddP_avgR (K := K) (PL := PL) (PR := PR) nSeq pSeq
    (φ := fun w => (1 + ‖FR.g w.1 0‖ + ‖w.2‖) ^ 3) (fun _ => by positivity)
    (integrable_RL_pow FR PR hg6R (m := 3) (by norm_num))
  have havgL4 := bddP_avgL (K := K) (PL := PL) (PR := PR) nSeq pSeq
    (φ := fun w => (1 + ‖FL.g w.1 0‖ + ‖w.2‖) ^ 4) (fun _ => by positivity)
    (integrable_RL_pow FL PL hg6L (m := 4) (by norm_num))
  have havgR4 := bddP_avgR (K := K) (PL := PL) (PR := PR) nSeq pSeq
    (φ := fun w => (1 + ‖FR.g w.1 0‖ + ‖w.2‖) ^ 4) (fun _ => by positivity)
    (integrable_RL_pow FR PR hg6R (m := 4) (by norm_num))
  have havg_d2L := bddP_avgL (K := K) (PL := PL) (PR := PR) nSeq pSeq
    (φ := fun w => ‖fderiv ℝ (FL.g w.1) 0‖ ^ 2) (fun _ => sq_nonneg _)
    ((MeasureTheory.measurePreserving_fst (μ := PL) (ν := stdGauss K)).integrable_comp_of_integrable hd2L)
  have havg_d2R := bddP_avgR (K := K) (PL := PL) (PR := PR) nSeq pSeq
    (φ := fun w => ‖fderiv ℝ (FR.g w.1) 0‖ ^ 2) (fun _ => sq_nonneg _)
    ((MeasureTheory.measurePreserving_fst (μ := PR) (ν := stdGauss K)).integrable_comp_of_integrable hd2R)
  have hsRL : BddP (fun m => gordonMeas (K := K) PL PR (nSeq m) (pSeq m))
      (fun m ω => sRL_fn FL (nSeq m) (pSeq m) ω) :=
    havgL2.sqrt_of_nonneg (fun _ _ => mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  have hsRR : BddP (fun m => gordonMeas (K := K) PL PR (nSeq m) (pSeq m))
      (fun m ω => sRR_fn FR (nSeq m) (pSeq m) ω) :=
    havgR2.sqrt_of_nonneg (fun _ _ => mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  have hbd_dL_op : BddP (fun m => gordonMeas (K := K) PL PR (nSeq m) (pSeq m))
      (fun m ω => bd_dL_fn FL C₁L (thetaStar S)
        (thetaSel Q.α FL FR (thetaStar S) r (nSeq m) (pSeq m) ω) (nSeq m) (pSeq m) ω) :=
    ((BddP.const C₁L).mul hθ_rate).mul hsRL
  have hbd_dR_op : BddP (fun m => gordonMeas (K := K) PL PR (nSeq m) (pSeq m))
      (fun m ω => bd_dR_fn FR Q.α C₁R (thetaStar S)
        (thetaSel Q.α FL FR (thetaStar S) r (nSeq m) (pSeq m) ω) (nSeq m) (pSeq m) ω) :=
    ((BddP.const (C₁R * (Real.sqrt Q.α)⁻¹)).mul hθ_rate).mul hsRR
  have hBseg_op : BddP (fun m => gordonMeas (K := K) PL PR (nSeq m) (pSeq m))
      (fun m ω => Bseg_sc_fn FL FR Q.α C₀L C₁L C₀R C₁R (thetaStar S)
        (thetaSel Q.α FL FR (thetaStar S) r (nSeq m) (pSeq m) ω) (nSeq m) (pSeq m) ω) := by
    have h1 := (((BddP.const (2 * C₀L)).mul hsRL).mul hbd_dL_op).add
      (by simpa only [← sq] using hbd_dL_op.mul hbd_dL_op)
    have h2 := (BddP.const (Real.sqrt Q.α)).mul
      ((((BddP.const (2 * C₀R)).mul hsRR).mul hbd_dR_op).add
        (by simpa only [← sq] using hbd_dR_op.mul hbd_dR_op))
    have h3 := (BddP.const (Real.sqrt Q.α)).mul (hsRR.mul hbd_dR_op)
    have h4 := hsRL.mul hbd_dL_op
    unfold Bseg_sc_fn
    exact ((h1.add h2).add h3).add h4
  have hMval_op : BddP (fun m => gordonMeas (K := K) PL PR (nSeq m) (pSeq m))
      (fun m ω => Mval_fn FL FR Q.α Q.c₃ M C₀L C₁L C₀R C₁R (thetaStar S)
        (thetaSel Q.α FL FR (thetaStar S) r (nSeq m) (pSeq m) ω) (nSeq m) (pSeq m) ω) := by
    let kR : ℝ := (Fintype.card K : ℝ)
    have hA : BddP (fun m => gordonMeas (K := K) PL PR (nSeq m) (pSeq m)) (fun m ω =>
        (√(nSeq m : ℝ) * ‖thetaSel Q.α FL FR (thetaStar S) r (nSeq m) (pSeq m) ω - thetaStar S‖) ^ 2) := by
      simpa only [← sq] using hθ_rate.mul hθ_rate
    have hBL := (BddP.const (C₁L ^ 2)).mul ((havg_d2L.add havgL4).add ((BddP.const (Q.c₃ * C₀L)).mul havgL3))
    have hBR := (BddP.const (Q.α⁻¹ * C₁R ^ 2)).mul ((havg_d2R.add havgR4).add ((BddP.const (Q.c₃ * C₀R)).mul havgR3))
    have h1 := hA.mul (hBL.add hBR)
    have h2 := (((BddP.const (kR * M)).mul hBseg_op).mul hsRL).mul hbd_dL_op
    have h3 := (((BddP.const (Real.sqrt Q.α * kR * M * (Real.sqrt Q.α)⁻¹)).mul hBseg_op).mul hsRR).mul hbd_dR_op
    have h4 := (BddP.const (2 * kR * M)).mul (by simpa only [← sq] using hbd_dL_op.mul hbd_dL_op)
    have h5 := (((BddP.const (2 * kR * M)).mul hBseg_op).mul ((BddP.const C₀L).mul hsRL)).mul hbd_dL_op
    have h6 := (BddP.const (2 * kR * M)).mul (by simpa only [← sq] using hbd_dR_op.mul hbd_dR_op)
    have h7 := (((BddP.const (2 * kR * M * (Real.sqrt Q.α)⁻¹)).mul hBseg_op).mul ((BddP.const C₀R).mul hsRR)).mul hbd_dR_op
    unfold Mval_fn
    exact (((((h1.add h2).add h3).add h4).add h5).add h6).add h7
  have hBad : Tendsto (fun m => (gordonMeas (K := K) PL PR (nSeq m) (pSeq m)).real
      ({ω | ¬ (∃! θ, θ ∈ closedBall (thetaStar S) r ∧
                ThetaN Q.α FL FR (nSeq m) (pSeq m) ω θ = θ)} ∪
       {ω | r₀ < ‖thetaSel Q.α FL FR (thetaStar S) r (nSeq m) (pSeq m) ω - thetaStar S‖ +
                Bseg_sc_fn FL FR Q.α C₀L C₁L C₀R C₁R (thetaStar S)
                  (thetaSel Q.α FL FR (thetaStar S) r (nSeq m) (pSeq m) ω) (nSeq m) (pSeq m) ω /
                  √(nSeq m : ℝ)})) atTop (𝓝 0) := by
    have hsum_op : BddP (fun m => gordonMeas (K := K) PL PR (nSeq m) (pSeq m)) (fun m ω =>
        √(nSeq m : ℝ) * (‖thetaSel Q.α FL FR (thetaStar S) r (nSeq m) (pSeq m) ω - thetaStar S‖ +
          Bseg_sc_fn FL FR Q.α C₀L C₁L C₀R C₁R (thetaStar S)
            (thetaSel Q.α FL FR (thetaStar S) r (nSeq m) (pSeq m) ω) (nSeq m) (pSeq m) ω /
            √(nSeq m : ℝ))) := by
      refine (hθ_rate.add hBseg_op).of_le ((hn_lim.eventually (Filter.eventually_ge_atTop 1)).mono fun m hm ω => ?_)
      have hsn : 0 < √(nSeq m : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hm)
      have heq : √(nSeq m : ℝ) * (‖thetaSel Q.α FL FR (thetaStar S) r (nSeq m) (pSeq m) ω - thetaStar S‖ +
          Bseg_sc_fn FL FR Q.α C₀L C₁L C₀R C₁R (thetaStar S)
            (thetaSel Q.α FL FR (thetaStar S) r (nSeq m) (pSeq m) ω) (nSeq m) (pSeq m) ω /
            √(nSeq m : ℝ)) =
          √(nSeq m : ℝ) * ‖thetaSel Q.α FL FR (thetaStar S) r (nSeq m) (pSeq m) ω - thetaStar S‖ +
          Bseg_sc_fn FL FR Q.α C₀L C₁L C₀R C₁R (thetaStar S)
            (thetaSel Q.α FL FR (thetaStar S) r (nSeq m) (pSeq m) ω) (nSeq m) (pSeq m) ω := by
        field_simp
      rw [heq]
    have hseg_nn : ∀ m ω, 0 ≤ ‖thetaSel Q.α FL FR (thetaStar S) r (nSeq m) (pSeq m) ω - thetaStar S‖ +
        Bseg_sc_fn FL FR Q.α C₀L C₁L C₀R C₁R (thetaStar S)
          (thetaSel Q.α FL FR (thetaStar S) r (nSeq m) (pSeq m) ω) (nSeq m) (pSeq m) ω /
          √(nSeq m : ℝ) := fun m ω => by
      have : 0 ≤ Bseg_sc_fn FL FR Q.α C₀L C₁L C₀R C₁R (thetaStar S)
          (thetaSel Q.α FL FR (thetaStar S) r (nSeq m) (pSeq m) ω) (nSeq m) (pSeq m) ω := by
        unfold Bseg_sc_fn bd_dL_fn bd_dR_fn sRL_fn sRR_fn; positivity
      positivity
    have h2 := tendsto_of_bddP_sqrt (fun m => gordonMeas (K := K) PL PR (nSeq m) (pSeq m))
      nSeq hn_lim _ hseg_nn hsum_op hr₀
    have hsum := huniq_lim.add h2
    rw [zero_add] at hsum
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
      (Eventually.of_forall fun _ => measureReal_nonneg)
      (Eventually.of_forall fun m => measureReal_union_le _ _)
  refine hMval_op.of_ev_le hBad ?_
  filter_upwards [hn_lim.eventually (Filter.eventually_ge_atTop 1)] with m hm ω hgood
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_lt] at hgood
  obtain ⟨huniq_ω, hseg_r₀⟩ := hgood
  obtain ⟨θ₀, ⟨hθ₀_m, hθ₀_f⟩, hθ₀_u⟩ := not_not.1 huniq_ω
  have hθn_eq : thetaSel Q.α FL FR (thetaStar S) r (nSeq m) (pSeq m) ω = θ₀ := by
    have hex : ∃ θ ∈ closedBall (thetaStar S) r, ThetaN Q.α FL FR (nSeq m) (pSeq m) ω θ = θ :=
      ⟨θ₀, hθ₀_m, hθ₀_f⟩
    unfold thetaSel; rw [dite_eq_left hex]
    exact hθ₀_u hex.choose hex.choose_spec
  have hθn_m : thetaSel Q.α FL FR (thetaStar S) r (nSeq m) (pSeq m) ω ∈ closedBall (thetaStar S) r₀ :=
    closedBall_subset_closedBall hrr₀ (hθn_eq ▸ hθ₀_m)
  have hθn_f : ThetaN Q.α FL FR (nSeq m) (pSeq m) ω
      (thetaSel Q.α FL FR (thetaStar S) r (nSeq m) (pSeq m) ω) =
      thetaSel Q.α FL FR (thetaStar S) r (nSeq m) (pSeq m) ω := by
    rw [hθn_eq]; exact hθ₀_f
  exact step4_diff_det S H hr₀ hM0 hC₀L hC₁L hC₀R hC₁R hball hM
    (fun ξ h => ⟨fun θ hθ => ((hbdL ξ h).1 θ hθ).1, fun θ₁ h₁ θ₂ h₂ => ((hbdL ξ h).2 θ₁ h₁ θ₂ h₂).1⟩)
    (fun ς g => ⟨fun θ hθ => ((hbdR ς g).1 θ hθ).1, fun θ₁ h₁ θ₂ h₂ => ((hbdR ς g).2 θ₁ h₁ θ₂ h₂).1⟩)
    hfL hfR hm (hnp m) ω _ hθn_m hθn_f hseg_r₀

/-! ### Bundled `prop:gordon` -/

/-- **`prop:gordon` (Gordon form, full statement)**:
Assume (A1)–(A3) (`PopSol`, `PopHyp`), `Q_L, Q_R ≻ 0`, `(C_∞)` (`I - DΘ_∞(θ*)` invertible),
finite 6th moments of `‖∇f(0)‖`, and finite 2nd moments of `‖∇²f(0)‖`.
Then along any sequence `(n_m, p_m)` with `n_m = α p_m → ∞`, there exists a closed neighbourhood
`U' = B̄(θ*, r)` of `θ*` such that:
1. w.p. → 1, `Θ_n` has a unique fixed point `θ_n ∈ U'`, `x° = x(θ_n)` satisfies `θ(x°) = θ_n`,
   and `x°` is the unique stationary point of `Ω_aux` with `θ(x) ∈ U'`;
2. `√n ‖θ_n - θ*‖ = O_p(1)`;
3. `‖x° - x₀‖_F = O_p(1)`;
4. `|Ω_aux(x₀) - Ω_aux(x°)| = O_p(1)`;
5. `(Ω_aux(x°) - (V(0) + n c⋆)) / √n = O_p(1)`. -/
theorem prop_gordon {Q : Est.Consts ι₀ κ₀} {FL : RowSide ΞL K} {FR : RowSide ΞR K}
    {PL : Measure ΞL} {PR : Measure ΞR} (S : PopSol Q FL FR PL PR) (H : PopHyp Q FL FR PL PR)
    (hQL : S.QL.PosDef) (hQR : S.QR.PosDef)
    (hCinf : ∃ B : ColSpace K ≃L[ℝ] ColSpace K,
      (B : ColSpace K →L[ℝ] ColSpace K) =
        ContinuousLinearMap.id ℝ (ColSpace K) - DThetaInf Q.α FL FR PL PR (thetaStar S))
    (hg6L : MemLp (fun ξ => ‖FL.g ξ 0‖) (6 : ℝ≥0) PL)
    (hg6R : MemLp (fun ς => ‖FR.g ς 0‖) (6 : ℝ≥0) PR)
    (hd2L : Integrable (fun ξ => ‖fderiv ℝ (FL.g ξ) 0‖ ^ 2) PL)
    (hd2R : Integrable (fun ς => ‖fderiv ℝ (FR.g ς) 0‖ ^ 2) PR)
    {fL : ΞL → (K → ℝ) → ℝ} {fR : ΞR → (K → ℝ) → ℝ}
    (hfL : ∀ ξ ℓ, HasFDerivAt (fL ξ) (dotCLM (WithLp.ofLp (FL.g ξ (WithLp.toLp 2 ℓ)))) ℓ)
    (hfR : ∀ ς ρ, HasFDerivAt (fR ς) (dotCLM (WithLp.ofLp (FR.g ς (WithLp.toLp 2 ρ)))) ρ)
    (nSeq pSeq : ℕ → ℕ)
    (hnp : ∀ m, (nSeq m : ℝ) = Q.α * (pSeq m : ℝ))
    (hn_lim : Tendsto nSeq atTop atTop) :
    let Pm : ∀ m, Measure (GordonΩ ΞL ΞR K (nSeq m) (pSeq m)) :=
      fun m => gordonMeas PL PR (nSeq m) (pSeq m)
    ∃ r > 0,
      let θn : ∀ m, GordonΩ ΞL ΞR K (nSeq m) (pSeq m) → ColSpace K :=
        fun m ω => thetaSel Q.α FL FR (thetaStar S) r (nSeq m) (pSeq m) ω
      let xDeg : ∀ m, GordonΩ ΞL ΞR K (nSeq m) (pSeq m) →
          (Fin (nSeq m) → K → ℝ) × (Fin (pSeq m) → K → ℝ) :=
        fun m ω => (LsolN Q.α FL (nSeq m) (pSeq m) ω (θn m ω),
                    RsolN Q.α FR (nSeq m) (pSeq m) ω (θn m ω))
      let xZero : ∀ m, GordonΩ ΞL ΞR K (nSeq m) (pSeq m) →
          (Fin (nSeq m) → K → ℝ) × (Fin (pSeq m) → K → ℝ) :=
        fun m ω => (LsolN Q.α FL (nSeq m) (pSeq m) ω (thetaStar S),
                    RsolN Q.α FR (nSeq m) (pSeq m) ω (thetaStar S))
      let Ωaux : ∀ m, GordonΩ ΞL ΞR K (nSeq m) (pSeq m) →
          ((Fin (nSeq m) → K → ℝ) × (Fin (pSeq m) → K → ℝ)) → ℝ :=
        fun m ω => omegaAux Q.α (gMatN (nSeq m) (pSeq m) ω) (hMatN (nSeq m) (pSeq m) ω)
          (fun i => fL (ω.1 i).1) (fun j => fR (ω.2 j).1)
      let V0 : ∀ m, GordonΩ ΞL ΞR K (nSeq m) (pSeq m) → ℝ :=
        fun m ω => omegaZero Q.α S.QL S.QR (S.tL : Matrix K K ℝ) (S.tR : Matrix K K ℝ)
          (gMatN (nSeq m) (pSeq m) ω) (hMatN (nSeq m) (pSeq m) ω)
          (fun i => fL (ω.1 i).1) (fun j => fR (ω.2 j).1) (xZero m ω).1 (xZero m ω).2
      Tendsto (fun m => (Pm m).real
        {ω | ¬ (∃! θ, θ ∈ closedBall (thetaStar S) r ∧
                  ThetaN Q.α FL FR (nSeq m) (pSeq m) ω θ = θ) ∨
             ¬ (theta (gMatN (nSeq m) (pSeq m) ω) (hMatN (nSeq m) (pSeq m) ω)
                  (xDeg m ω).1 (xDeg m ω).2 = (θn m ω).toCol ∧
                fderiv ℝ (Ωaux m ω) (xDeg m ω) = 0 ∧
                ∀ x, theta (gMatN (nSeq m) (pSeq m) ω) (hMatN (nSeq m) (pSeq m) ω) x.1 x.2 ∈
                  ColSpace.toCol '' closedBall (thetaStar S) r →
                  fderiv ℝ (Ωaux m ω) x = 0 → x = xDeg m ω)})
        atTop (𝓝 0) ∧
      BddP Pm (fun m ω => √(nSeq m : ℝ) * ‖θn m ω - thetaStar S‖) ∧
      BddP Pm (fun m ω => √(frobDistSq (xDeg m ω) (xZero m ω))) ∧
      BddP Pm (fun m ω => Ωaux m ω (xZero m ω) - Ωaux m ω (xDeg m ω)) ∧
      BddP Pm (fun m ω => (Ωaux m ω (xDeg m ω) - (V0 m ω + (nSeq m : ℝ) * cstarPop S)) / √(nSeq m : ℝ)) := by
  have : IsProbabilityMeasure PL := H.probL
  have : IsProbabilityMeasure PR := H.probR
  intro Pm
  obtain ⟨r₀, hr₀, hball⟩ := exists_gordon_ball S H hQL hQR
  obtain ⟨r, hr, hrr₀, hstep3, hθ_rate, _, hdist_op⟩ :=
    gordon_step3 S H hQL hQR hr₀ hball hCinf hg6L hg6R hfL hfR nSeq pSeq hnp hn_lim
  have huniq_lim : Tendsto (fun m => (Pm m).real
      {ω | ¬ (∃! θ, θ ∈ closedBall (thetaStar S) r ∧
                ThetaN Q.α FL FR (nSeq m) (pSeq m) ω θ = θ)}) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hstep3
      (Eventually.of_forall fun _ => measureReal_nonneg)
      (Eventually.of_forall fun m => measureReal_mono fun ω hω => Or.inl hω)
  have hdiff_op := gordon_step4_diff S H hQL hQR hr₀ hball hg6L hg6R hd2L hd2R hfL hfR
    nSeq pSeq hnp hn_lim hr hrr₀ huniq_lim hθ_rate
  have hv0_op := gordon_step4_v0 S H hQL hQR hr₀ hball hg6L hg6R fL fR nSeq pSeq hnp hn_lim
  refine ⟨r, hr, hstep3, hθ_rate, hdist_op, hdiff_op, ?_⟩
  -- Combine `Ωaux(x°) - (V0 + n c⋆) = (Ωaux(x₀) - (V0 + n c⋆)) - (Ωaux(x₀) - Ωaux(x°))`
  have hv0_abs : BddP Pm (fun m ω =>
      |(omegaAux Q.α (gMatN (nSeq m) (pSeq m) ω) (hMatN (nSeq m) (pSeq m) ω)
        (fun i => fL (ω.1 i).1) (fun j => fR (ω.2 j).1)
        (LsolN Q.α FL (nSeq m) (pSeq m) ω (thetaStar S), RsolN Q.α FR (nSeq m) (pSeq m) ω (thetaStar S)) -
        (omegaZero Q.α S.QL S.QR (S.tL : Matrix K K ℝ) (S.tR : Matrix K K ℝ)
          (gMatN (nSeq m) (pSeq m) ω) (hMatN (nSeq m) (pSeq m) ω)
          (fun i => fL (ω.1 i).1) (fun j => fR (ω.2 j).1)
          (LsolN Q.α FL (nSeq m) (pSeq m) ω (thetaStar S)) (RsolN Q.α FR (nSeq m) (pSeq m) ω (thetaStar S)) +
          (nSeq m : ℝ) * cstarPop S)) / √(nSeq m : ℝ)|) :=
    hv0_op.of_le (Eventually.of_forall fun _ _ => by rw [abs_abs])
  have hdiff_abs : BddP Pm (fun m ω =>
      |omegaAux Q.α (gMatN (nSeq m) (pSeq m) ω) (hMatN (nSeq m) (pSeq m) ω)
        (fun i => fL (ω.1 i).1) (fun j => fR (ω.2 j).1)
        (LsolN Q.α FL (nSeq m) (pSeq m) ω (thetaStar S), RsolN Q.α FR (nSeq m) (pSeq m) ω (thetaStar S)) -
        omegaAux Q.α (gMatN (nSeq m) (pSeq m) ω) (hMatN (nSeq m) (pSeq m) ω)
          (fun i => fL (ω.1 i).1) (fun j => fR (ω.2 j).1)
          (LsolN Q.α FL (nSeq m) (pSeq m) ω (thetaSel Q.α FL FR (thetaStar S) r (nSeq m) (pSeq m) ω),
           RsolN Q.α FR (nSeq m) (pSeq m) ω (thetaSel Q.α FL FR (thetaStar S) r (nSeq m) (pSeq m) ω))|) :=
    hdiff_op.of_le (Eventually.of_forall fun _ _ => by rw [abs_abs])
  have hcomb := hv0_abs.add hdiff_abs
  refine hcomb.of_le ((hn_lim.eventually (Filter.eventually_ge_atTop 1)).mono fun m hm ω => ?_)
  have hsn : 1 ≤ √(nSeq m : ℝ) := Real.one_le_sqrt.2 (by exact_mod_cast hm)
  have hsn0 : 0 < √(nSeq m : ℝ) := by linarith
  set a := omegaAux Q.α (gMatN (nSeq m) (pSeq m) ω) (hMatN (nSeq m) (pSeq m) ω)
    (fun i => fL (ω.1 i).1) (fun j => fR (ω.2 j).1)
    (LsolN Q.α FL (nSeq m) (pSeq m) ω (thetaStar S), RsolN Q.α FR (nSeq m) (pSeq m) ω (thetaStar S)) -
    (omegaZero Q.α S.QL S.QR (S.tL : Matrix K K ℝ) (S.tR : Matrix K K ℝ)
      (gMatN (nSeq m) (pSeq m) ω) (hMatN (nSeq m) (pSeq m) ω)
      (fun i => fL (ω.1 i).1) (fun j => fR (ω.2 j).1)
      (LsolN Q.α FL (nSeq m) (pSeq m) ω (thetaStar S)) (RsolN Q.α FR (nSeq m) (pSeq m) ω (thetaStar S)) +
      (nSeq m : ℝ) * cstarPop S)
  set b := omegaAux Q.α (gMatN (nSeq m) (pSeq m) ω) (hMatN (nSeq m) (pSeq m) ω)
    (fun i => fL (ω.1 i).1) (fun j => fR (ω.2 j).1)
    (LsolN Q.α FL (nSeq m) (pSeq m) ω (thetaStar S), RsolN Q.α FR (nSeq m) (pSeq m) ω (thetaStar S)) -
    omegaAux Q.α (gMatN (nSeq m) (pSeq m) ω) (hMatN (nSeq m) (pSeq m) ω)
      (fun i => fL (ω.1 i).1) (fun j => fR (ω.2 j).1)
      (LsolN Q.α FL (nSeq m) (pSeq m) ω (thetaSel Q.α FL FR (thetaStar S) r (nSeq m) (pSeq m) ω),
       RsolN Q.α FR (nSeq m) (pSeq m) ω (thetaSel Q.α FL FR (thetaStar S) r (nSeq m) (pSeq m) ω))
  have heq : (omegaAux Q.α (gMatN (nSeq m) (pSeq m) ω) (hMatN (nSeq m) (pSeq m) ω)
      (fun i => fL (ω.1 i).1) (fun j => fR (ω.2 j).1)
      (LsolN Q.α FL (nSeq m) (pSeq m) ω (thetaSel Q.α FL FR (thetaStar S) r (nSeq m) (pSeq m) ω),
       RsolN Q.α FR (nSeq m) (pSeq m) ω (thetaSel Q.α FL FR (thetaStar S) r (nSeq m) (pSeq m) ω)) -
      (omegaZero Q.α S.QL S.QR (S.tL : Matrix K K ℝ) (S.tR : Matrix K K ℝ)
        (gMatN (nSeq m) (pSeq m) ω) (hMatN (nSeq m) (pSeq m) ω)
        (fun i => fL (ω.1 i).1) (fun j => fR (ω.2 j).1)
        (LsolN Q.α FL (nSeq m) (pSeq m) ω (thetaStar S)) (RsolN Q.α FR (nSeq m) (pSeq m) ω (thetaStar S)) +
        (nSeq m : ℝ) * cstarPop S)) / √(nSeq m : ℝ) = a / √(nSeq m : ℝ) - b / √(nSeq m : ℝ) := by
    simp only [a, b]; ring
  dsimp only
  rw [heq]
  have hb_div : |b / √(nSeq m : ℝ)| ≤ |b| := by
    rw [abs_div, abs_of_pos hsn0]
    exact div_le_self (abs_nonneg b) hsn
  have h1 : |a / √(nSeq m : ℝ) - b / √(nSeq m : ℝ)| ≤ |a / √(nSeq m : ℝ)| + |b| :=
    (abs_sub _ _).trans (add_le_add le_rfl hb_div)
  exact h1.trans (le_abs_self _)

end Value

end FrozenCGMT.Gauss
