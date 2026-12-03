/-
Paper I, Section 9 (`sec:gordon`), `prop:gordon` (Steps 1–3):
under (A1)–(A3), `Q_L, Q_R ≻ 0`, and `(C_∞)` (`I - DΘ_∞(θ*)` invertible):
1. `ThetaInf_thetaStar`: `Θ_∞(θ*) = θ*`, and `DΘ_∞` is Lipschitz on `B̄(θ*, r₀)`.
2. `gordon_step1` (Step 1): `sup_{θ ∈ B̄(θ*, r₀)} ‖DΘ_n(θ) - DΘ_∞(θ)‖ → 0` in probability, and
   `√n ‖Θ_n(θ*) - θ*‖ = O_p(1)`.
3. `gordon_step2` (Step 2): there is `U' = B̄(θ*, r) ⊆ B̄(θ*, r₀)` such that w.p. → 1,
   `Θ_n` has a unique fixed point `θ_n ∈ U'`, with `√n ‖θ_n - θ*‖ = O_p(1)`.
4. `gordon_step3` (Step 3): w.p. → 1, `x° = x(θ_n)` is the unique stationary point of `Ω_aux`
   with `θ(x°) ∈ U'`, and `‖x° - x_0‖_F = O_p(1)`.
-/
import FrozenCGMT.Gaussian.GordonProp

open Matrix Finset Filter Topology Metric MeasureTheory ProbabilityTheory RealInnerProductSpace
open scoped MatrixOrder NNReal ENNReal

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxSynthPendingDepth 3

namespace FrozenCGMT.Gauss

open FrozenCGMT.Bridge

section Main

variable {ι₀ κ₀ K : Type*} [Fintype ι₀] [Fintype κ₀] [Fintype K]
  [DecidableEq ι₀] [DecidableEq κ₀] [DecidableEq K]
  {ΞL ΞR : Type*} [TopologicalSpace ΞL] [TopologicalSpace ΞR] [MeasurableSpace ΞL]
  [MeasurableSpace ΞR] [OpensMeasurableSpace ΞL] [OpensMeasurableSpace ΞR]
  [SecondCountableTopology ΞL] [SecondCountableTopology ΞR]

local notation "EK" => EuclideanSpace ℝ K

/-- Standard Gaussian on `EuclideanSpace ℝ K`. -/
noncomputable def stdGauss (K : Type*) [Fintype K] [DecidableEq K] : Measure (EuclideanSpace ℝ K) :=
  multivariateGaussian 0 (1 : Matrix K K ℝ)

instance instIsProbStdGauss (K : Type*) [Fintype K] [DecidableEq K] :
    IsProbabilityMeasure (stdGauss K) := by
  unfold stdGauss; infer_instance

/-! ### Moment and `MemLp` helpers on `Ξ × EK` -/

private lemma pow_three_sum_le {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (m : ℕ) :
    (a + b + c) ^ m ≤ 3 ^ m * (a ^ m + b ^ m + c ^ m) := by
  have hM0 : 0 ≤ max a (max b c) := le_trans ha (le_max_left _ _)
  have hsum : a + b + c ≤ 3 * max a (max b c) := by
    have h1 : a ≤ max a (max b c) := le_max_left _ _
    have h2 : b ≤ max a (max b c) := le_trans (le_max_left _ _) (le_max_right _ _)
    have h3 : c ≤ max a (max b c) := le_trans (le_max_right _ _) (le_max_right _ _)
    linarith
  have hMm : (max a (max b c)) ^ m ≤ a ^ m + b ^ m + c ^ m := by
    rcases le_total a (max b c) with h1 | h1
    · rw [max_eq_right h1]
      rcases le_total b c with h2 | h2
      · rw [max_eq_right h2]; linarith [pow_nonneg ha m, pow_nonneg hb m]
      · rw [max_eq_left h2]; linarith [pow_nonneg ha m, pow_nonneg hc m]
    · rw [max_eq_left h1]; linarith [pow_nonneg hb m, pow_nonneg hc m]
  calc (a + b + c) ^ m ≤ (3 * max a (max b c)) ^ m := pow_le_pow_left₀ (by linarith) hsum m
    _ = 3 ^ m * (max a (max b c)) ^ m := mul_pow 3 _ m
    _ ≤ 3 ^ m * (a ^ m + b ^ m + c ^ m) := mul_le_mul_of_nonneg_left hMm (by positivity)

private lemma integrable_fst_of_integrable {Ξ : Type*} [MeasurableSpace Ξ]
    (P : Measure Ξ) [IsProbabilityMeasure P] {f : Ξ → ℝ} (hf : Integrable f P) :
    Integrable (fun w : Ξ × EK => f w.1) (P.prod (stdGauss K)) :=
  (MeasureTheory.measurePreserving_fst (μ := P) (ν := stdGauss K)).integrable_comp_of_integrable hf

private lemma integrable_snd_of_integrable {Ξ : Type*} [MeasurableSpace Ξ]
    (P : Measure Ξ) [IsProbabilityMeasure P] {g : EK → ℝ} (hg : Integrable g (stdGauss K)) :
    Integrable (fun w : Ξ × EK => g w.2) (P.prod (stdGauss K)) :=
  (MeasureTheory.measurePreserving_snd (μ := P) (ν := stdGauss K)).integrable_comp_of_integrable hg

lemma integrable_norm_pow_of_memLp {Ξ : Type*} [MeasurableSpace Ξ]
    (P : Measure Ξ) [IsProbabilityMeasure P] {f : Ξ → ℝ} {q : ℕ}
    (hf : MemLp f (q : ℝ≥0) P) {m : ℕ} (hm : m ≤ q) :
    Integrable (fun x => |f x| ^ m) P := by
  have hm' : MemLp f (m : ℝ≥0) P := hf.mono_exponent (by exact_mod_cast hm)
  by_cases h0 : m = 0
  · subst h0; simp
  · have hm0 : (m : ℝ≥0∞) ≠ 0 := by exact_mod_cast h0
    have hint := hm'.integrable_norm_rpow hm0 ENNReal.coe_ne_top
    simpa [Real.norm_eq_abs, Real.rpow_natCast] using hint

lemma integrable_RL_pow {Ξ : Type*} [TopologicalSpace Ξ] [MeasurableSpace Ξ]
    [OpensMeasurableSpace Ξ] [SecondCountableTopology Ξ]
    (F : RowSide Ξ K) (P : Measure Ξ) [IsProbabilityMeasure P] {q m : ℕ}
    (hg : MemLp (fun ξ => ‖F.g ξ 0‖) (q : ℝ≥0) P) (hm : m ≤ q) :
    Integrable (fun w : Ξ × EK => (1 + ‖F.g w.1 0‖ + ‖w.2‖) ^ m) (P.prod (stdGauss K)) := by
  have hcont : Continuous (fun w : Ξ × EK => (1 + ‖F.g w.1 0‖ + ‖w.2‖) ^ m) := by
    have h1 : Continuous (fun w : Ξ × EK => F.g w.1 0) :=
      F.hcont.comp (continuous_fst.prodMk continuous_const)
    exact ((continuous_const.add h1.norm).add continuous_snd.norm).pow m
  have h1 : Integrable (fun _ : Ξ × EK => (1 : ℝ) ^ m) (P.prod (stdGauss K)) := integrable_const _
  have h2 : Integrable (fun w : Ξ × EK => ‖F.g w.1 0‖ ^ m) (P.prod (stdGauss K)) := by
    have hraw := integrable_norm_pow_of_memLp P hg hm
    have heq : (fun ξ => |‖F.g ξ 0‖| ^ m) = fun ξ => ‖F.g ξ 0‖ ^ m := by
      ext ξ; rw [abs_of_nonneg (norm_nonneg _)]
    rw [heq] at hraw
    exact integrable_fst_of_integrable P hraw
  have h3 : Integrable (fun w : Ξ × EK => ‖w.2‖ ^ m) (P.prod (stdGauss K)) :=
    integrable_snd_of_integrable P (integrable_norm_pow_gauss (1 : Matrix K K ℝ) m)
  refine ((h1.add h2).add h3).const_mul (3 ^ m : ℝ) |>.mono' hcont.aestronglyMeasurable
    (Eventually.of_forall fun w => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact pow_three_sum_le zero_le_one (norm_nonneg _) (norm_nonneg _) m

lemma memLp_RL_pow {Ξ : Type*} [TopologicalSpace Ξ] [MeasurableSpace Ξ]
    [OpensMeasurableSpace Ξ] [SecondCountableTopology Ξ]
    (F : RowSide Ξ K) (P : Measure Ξ) [IsProbabilityMeasure P] {q m : ℕ}
    (hg : MemLp (fun ξ => ‖F.g ξ 0‖) (q : ℝ≥0) P) (hm : 2 * m ≤ q) :
    MemLp (fun w : Ξ × EK => (1 + ‖F.g w.1 0‖ + ‖w.2‖) ^ m) 2 (P.prod (stdGauss K)) := by
  have hcont : Continuous (fun w : Ξ × EK => (1 + ‖F.g w.1 0‖ + ‖w.2‖) ^ m) := by
    have h1 : Continuous (fun w : Ξ × EK => F.g w.1 0) :=
      F.hcont.comp (continuous_fst.prodMk continuous_const)
    exact ((continuous_const.add h1.norm).add continuous_snd.norm).pow m
  rw [memLp_two_iff_integrable_sq_norm hcont.aestronglyMeasurable]
  have heq : (fun w : Ξ × EK => ‖(1 + ‖F.g w.1 0‖ + ‖w.2‖) ^ m‖ ^ 2) =
      fun w => (1 + ‖F.g w.1 0‖ + ‖w.2‖) ^ (2 * m) := by
    ext w
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), ← pow_mul, mul_comm]
  rw [heq]
  exact integrable_RL_pow F P hg hm

lemma memLp_of_bound_two {Ξ F : Type*} [MeasurableSpace Ξ]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {μ : Measure Ξ} {f : Ξ → F} {g : Ξ → ℝ}
    (hf : AEStronglyMeasurable f μ) (hg : MemLp g 2 μ) (hg0 : ∀ x, 0 ≤ g x) (hle : ∀ x, ‖f x‖ ≤ g x) :
    MemLp f 2 μ := by
  rw [memLp_two_iff_integrable_sq_norm hf]
  have hgsq : Integrable (fun x => (g x) ^ 2) μ := by
    have h := (memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).1 hg
    refine h.congr (Eventually.of_forall fun x => ?_)
    dsimp only; rw [Real.norm_eq_abs, sq_abs]
  exact hgsq.mono' (hf.norm.pow 2)
    (Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) (hle x) 2)

lemma continuous_phiL_in_row {Q : Est.Consts ι₀ κ₀} {FL : RowSide ΞL K} {FR : RowSide ΞR K}
    {PL : Measure ΞL} {PR : Measure ΞR} (S : PopSol Q FL FR PL PR) (H : PopHyp Q FL FR PL PR)
    {θ : ColSpace K}
    (hS : ‖(2 : ℝ) • symCLM (tildeSL_s Q.α θ) - mclm (S.tL : Matrix K K ℝ)‖ ≤ Q.μ / 2) :
    Continuous (fun w : ΞL × EK => phiL Q.α FL θ w) := by
  have hℓc := continuous_rowSolL_in_row S H hS
  have h1 : Continuous (fun w : ΞL × EK => symOuter (rowSolL Q.α FL w.1 w.2 θ)) := by
    refine Continuous.subtype_mk ?_ _
    exact (outerCLM (K := K)).isBoundedBilinearMap.continuous.comp (hℓc.prodMk hℓc)
  have h4 : Continuous (fun w : ΞL × EK => outerCLM w.2 (rowSolL Q.α FL w.1 w.2 θ)) :=
    (outerCLM (K := K)).isBoundedBilinearMap.continuous.comp (continuous_snd.prodMk hℓc)
  exact h1.prodMk (continuous_const.prodMk (continuous_const.prodMk h4))

lemma continuous_phiR_in_row {Q : Est.Consts ι₀ κ₀} {FL : RowSide ΞL K} {FR : RowSide ΞR K}
    {PL : Measure ΞL} {PR : Measure ΞR} (S : PopSol Q FL FR PL PR) (H : PopHyp Q FL FR PL PR)
    {θ : ColSpace K}
    (hS : ‖(2 : ℝ) • symCLM (tildeSR_s Q.α θ) - mclm (S.tR : Matrix K K ℝ)‖ ≤ Q.μ / 2) :
    Continuous (fun w : ΞR × EK => phiR Q.α FR θ w) := by
  have hρc := continuous_rowSolR_in_row S H hS
  have h2 : Continuous (fun w : ΞR × EK => symOuter (rowSolR Q.α FR w.1 w.2 θ)) := by
    refine Continuous.subtype_mk ?_ _
    exact (outerCLM (K := K)).isBoundedBilinearMap.continuous.comp (hρc.prodMk hρc)
  have h3 : Continuous (fun w : ΞR × EK => outerCLM w.2 (rowSolR Q.α FR w.1 w.2 θ)) :=
    (outerCLM (K := K)).isBoundedBilinearMap.continuous.comp (continuous_snd.prodMk hρc)
  exact continuous_const.prodMk (h2.prodMk (h3.prodMk continuous_const))

/-! ### Fixed-point identity `Θ_∞(θ*) = θ*` and continuity of `DΘ_∞` -/

private noncomputable def evalCol1 (a b : K) : ColSpace K →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun θ => θ.1.1 a b
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

private noncomputable def evalCol2 (a b : K) : ColSpace K →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun θ => θ.2.1.1 a b
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

private noncomputable def evalCol3 (a b : K) : ColSpace K →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun θ => θ.2.2.1 a b
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

private noncomputable def evalCol4 (a b : K) : ColSpace K →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun θ => θ.2.2.2 a b
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

/-- **`Θ_∞(θ*) = θ*`**: the population collective point `θ*` is a fixed point of `Θ_∞`. -/
theorem ThetaInf_thetaStar {Q : Est.Consts ι₀ κ₀} {FL : RowSide ΞL K} {FR : RowSide ΞR K}
    {PL : Measure ΞL} {PR : Measure ΞR} (S : PopSol Q FL FR PL PR) (H : PopHyp Q FL FR PL PR)
    (hQL : S.QL.PosDef) (hQR : S.QR.PosDef)
    (hg4L : MemLp (fun ξ => ‖FL.g ξ 0‖) (4 : ℝ≥0) PL)
    (hg4R : MemLp (fun ς => ‖FR.g ς 0‖) (4 : ℝ≥0) PR) :
    ThetaInf Q.α FL FR PL PR (thetaStar S) = thetaStar S := by
  have : IsProbabilityMeasure PL := H.probL
  have : IsProbabilityMeasure PR := H.probR
  obtain ⟨r₀, hr₀, hball⟩ := exists_gordon_ball S H hQL hQR
  have hθs_mem : thetaStar S ∈ closedBall (thetaStar S) r₀ := mem_closedBall_self hr₀.le
  have hθs_open : thetaStar S ∈ ball (thetaStar S) (2 * r₀) := mem_ball_self (by positivity)
  obtain ⟨K₀L, hK₀L, _, _, _, _, hbdL⟩ := dPhiL_bounds S H hr₀ hball
  obtain ⟨K₀R, hK₀R, _, _, _, _, hbdR⟩ := dPhiR_bounds S H hr₀ hball
  have hintL : Integrable (fun w => phiL Q.α FL (thetaStar S) w) (PL.prod (stdGauss K)) := by
    have hRL := memLp_RL_pow FL PL hg4L (m := 2) (by norm_num)
    exact (memLp_of_bound_two (continuous_phiL_in_row S H (hball _ hθs_open).2.2.1).aestronglyMeasurable
      (hRL.const_mul K₀L) (fun w => by positivity) (fun w => ((hbdL w).1 _ hθs_mem).1)).integrable one_le_two
  have hintR : Integrable (fun w => phiR Q.α FR (thetaStar S) w) (PR.prod (stdGauss K)) := by
    have hRR := memLp_RL_pow FR PR hg4R (m := 2) (by norm_num)
    exact (memLp_of_bound_two (continuous_phiR_in_row S H (hball _ hθs_open).2.2.2).aestronglyMeasurable
      (hRR.const_mul K₀R) (fun w => by positivity) (fun w => ((hbdR w).1 _ hθs_mem).1)).integrable one_le_two
  have hLstar : ∀ w : ΞL × EK, rowSolL Q.α FL w.1 w.2 (thetaStar S) =
      (FL.withT S.tL).sol w.1 (mclm (CFC.sqrt S.QR) w.2) := fun w =>
    rowSolL_at_star S H hQL w.1 w.2
  have hRstar : ∀ w : ΞR × EK, rowSolR Q.α FR w.1 w.2 (thetaStar S) =
      (FR.withT S.tR).sol w.1 (mclm (Real.sqrt Q.α • CFC.sqrt S.QL) w.2) := fun w =>
    rowSolR_at_star S H hQR w.1 w.2
  have hmapR : (stdGauss K).map (mclm (CFC.sqrt S.QR)) = multivariateGaussian 0 S.QR := by
    unfold stdGauss
    rw [map_mclm_multivariateGaussian_one, transpose_sqrt,
      CFC.sqrt_mul_sqrt_self S.QR hQR.posSemidef.nonneg]
  have hmapL : (stdGauss K).map (mclm (Real.sqrt Q.α • CFC.sqrt S.QL)) =
      multivariateGaussian 0 (Q.α • S.QL) := by
    unfold stdGauss
    rw [map_mclm_multivariateGaussian_one, transpose_smul, transpose_sqrt,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, Real.mul_self_sqrt Q.hα.le,
      CFC.sqrt_mul_sqrt_self S.QL hQL.posSemidef.nonneg]
  have hTI : ThetaInf Q.α FL FR PL PR (thetaStar S) =
      (∫ w, phiL Q.α FL (thetaStar S) w ∂(PL.prod (stdGauss K))) +
      (∫ w, phiR Q.α FR (thetaStar S) w ∂(PR.prod (stdGauss K))) := rfl
  refine Prod.ext (Subtype.ext ?_) (Prod.ext (Subtype.ext ?_) (Prod.ext ?_ ?_))
  · -- Component 1: `Γ_L = Q_L`
    ext a b
    change evalCol1 a b (ThetaInf Q.α FL FR PL PR (thetaStar S)) = (thetaStar S).1.1 a b
    rw [hTI, map_add, ← ContinuousLinearMap.integral_comp_comm _ hintL,
      ← ContinuousLinearMap.integral_comp_comm _ hintR]
    have hR0 : ∫ w, evalCol1 a b (phiR Q.α FR (thetaStar S) w) ∂(PR.prod (stdGauss K)) = 0 := by
      simp [evalCol1, phiR]
    rw [hR0, add_zero]
    have hint1 : Integrable (fun w => evalCol1 a b (phiL Q.α FL (thetaStar S) w)) (PL.prod (stdGauss K)) :=
      (evalCol1 a b).integrable_comp hintL
    rw [integral_prod _ hint1]
    have hinner : ∀ ξ : ΞL,
        (∫ h : EK, evalCol1 a b (phiL Q.α FL (thetaStar S) (ξ, h)) ∂(stdGauss K)) =
        YQ (FL.withT S.tL) S.QR a b ξ := fun ξ => by
      have heq : (fun h : EK => evalCol1 a b (phiL Q.α FL (thetaStar S) (ξ, h))) =
          fun h => (FL.withT S.tL).sol ξ (mclm (CFC.sqrt S.QR) h) a *
            (FL.withT S.tL).sol ξ (mclm (CFC.sqrt S.QR) h) b := by
        ext h; simp [evalCol1, phiL, symOuter, outerCLM, hLstar (ξ, h)]
      rw [heq, YQ, rE, ← hmapR, integral_map (mclm (CFC.sqrt S.QR)).continuous.aemeasurable]
      exact (((FL.withT S.tL).contDiff_solCoord ξ a).continuous.mul
        ((FL.withT S.tL).contDiff_solCoord ξ b).continuous).aestronglyMeasurable
    simp_rw [hinner]
    exact S.eQL a b
  · -- Component 2: `Γ_R = Q_R`
    ext a b
    change evalCol2 a b (ThetaInf Q.α FL FR PL PR (thetaStar S)) = (thetaStar S).2.1.1 a b
    rw [hTI, map_add, ← ContinuousLinearMap.integral_comp_comm _ hintL,
      ← ContinuousLinearMap.integral_comp_comm _ hintR]
    have hL0 : ∫ w, evalCol2 a b (phiL Q.α FL (thetaStar S) w) ∂(PL.prod (stdGauss K)) = 0 := by
      simp [evalCol2, phiL]
    rw [hL0, zero_add]
    have hint2 : Integrable (fun w => evalCol2 a b (phiR Q.α FR (thetaStar S) w)) (PR.prod (stdGauss K)) :=
      (evalCol2 a b).integrable_comp hintR
    rw [integral_prod _ hint2]
    have hinner : ∀ ς : ΞR,
        (∫ g : EK, evalCol2 a b (phiR Q.α FR (thetaStar S) (ς, g)) ∂(stdGauss K)) =
        YQ (FR.withT S.tR) (Q.α • S.QL) a b ς := fun ς => by
      have heq : (fun g : EK => evalCol2 a b (phiR Q.α FR (thetaStar S) (ς, g))) =
          fun g => (FR.withT S.tR).sol ς (mclm (Real.sqrt Q.α • CFC.sqrt S.QL) g) a *
            (FR.withT S.tR).sol ς (mclm (Real.sqrt Q.α • CFC.sqrt S.QL) g) b := by
        ext g; simp [evalCol2, phiR, symOuter, outerCLM, hRstar (ς, g)]
      rw [heq, YQ, rE, ← hmapL, integral_map (mclm (Real.sqrt Q.α • CFC.sqrt S.QL)).continuous.aemeasurable]
      exact (((FR.withT S.tR).contDiff_solCoord ς a).continuous.mul
        ((FR.withT S.tR).contDiff_solCoord ς b).continuous).aestronglyMeasurable
    simp_rw [hinner]
    exact S.eQR a b
  · -- Component 3: `M_g = E[g ρ*ᵀ]`
    ext a b
    change evalCol3 a b (ThetaInf Q.α FL FR PL PR (thetaStar S)) = (thetaStar S).2.2.1 a b
    rw [hTI, map_add, ← ContinuousLinearMap.integral_comp_comm _ hintL,
      ← ContinuousLinearMap.integral_comp_comm _ hintR]
    have hL0 : ∫ w, evalCol3 a b (phiL Q.α FL (thetaStar S) w) ∂(PL.prod (stdGauss K)) = 0 := by
      simp [evalCol3, phiL]
    rw [hL0, zero_add]
    have hint3 : Integrable (fun w => evalCol3 a b (phiR Q.α FR (thetaStar S) w)) (PR.prod (stdGauss K)) :=
      (evalCol3 a b).integrable_comp hintR
    rw [integral_prod _ hint3]
    refine integral_congr_ae (Eventually.of_forall fun ς => integral_congr_ae (Eventually.of_forall fun g => ?_))
    simp [evalCol3, phiR, outerCLM, hRstar (ς, g)]
  · -- Component 4: `M_h = E[h ℓ*ᵀ]`
    ext a b
    change evalCol4 a b (ThetaInf Q.α FL FR PL PR (thetaStar S)) = (thetaStar S).2.2.2 a b
    rw [hTI, map_add, ← ContinuousLinearMap.integral_comp_comm _ hintL,
      ← ContinuousLinearMap.integral_comp_comm _ hintR]
    have hR0 : ∫ w, evalCol4 a b (phiR Q.α FR (thetaStar S) w) ∂(PR.prod (stdGauss K)) = 0 := by
      simp [evalCol4, phiR]
    rw [hR0, add_zero]
    have hint4 : Integrable (fun w => evalCol4 a b (phiL Q.α FL (thetaStar S) w)) (PL.prod (stdGauss K)) :=
      (evalCol4 a b).integrable_comp hintL
    rw [integral_prod _ hint4]
    refine integral_congr_ae (Eventually.of_forall fun ξ => integral_congr_ae (Eventually.of_forall fun h => ?_))
    simp [evalCol4, phiL, outerCLM, hLstar (ξ, h)]

/-- `DΘ_∞` is Lipschitz on `closedBall (thetaStar S) r₀`, hence continuous at `thetaStar S`. -/
lemma continuousAt_DThetaInf {Q : Est.Consts ι₀ κ₀} {FL : RowSide ΞL K} {FR : RowSide ΞR K}
    {PL : Measure ΞL} {PR : Measure ΞR} (S : PopSol Q FL FR PL PR) (H : PopHyp Q FL FR PL PR)
    {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hball : ∀ θ ∈ ball (thetaStar S) (2 * r₀),
      (Matrix.of θ.1.1).PosDef ∧ (Matrix.of θ.2.1.1).PosDef ∧
      ‖(2 : ℝ) • symCLM (tildeSL_s Q.α θ) - mclm (S.tL : Matrix K K ℝ)‖ ≤ Q.μ / 2 ∧
      ‖(2 : ℝ) • symCLM (tildeSR_s Q.α θ) - mclm (S.tR : Matrix K K ℝ)‖ ≤ Q.μ / 2)
    (hg4L : MemLp (fun ξ => ‖FL.g ξ 0‖) (4 : ℝ≥0) PL)
    (hg4R : MemLp (fun ς => ‖FR.g ς 0‖) (4 : ℝ≥0) PR) :
    ContinuousAt (DThetaInf Q.α FL FR PL PR) (thetaStar S) := by
  have : IsProbabilityMeasure PL := H.probL
  have : IsProbabilityMeasure PR := H.probR
  have hsub : closedBall (thetaStar S) r₀ ⊆ ball (thetaStar S) (2 * r₀) := fun θ hθ => by
    rw [mem_closedBall] at hθ; rw [mem_ball]; linarith
  obtain ⟨_, _, K₁L, hK₁L, K₂L, hK₂L, hbdL⟩ := dPhiL_bounds S H hr₀ hball
  obtain ⟨_, _, K₁R, hK₁R, K₂R, hK₂R, hbdR⟩ := dPhiR_bounds S H hr₀ hball
  have hint_dL : ∀ θ ∈ closedBall (thetaStar S) r₀,
      Integrable (fun w => dPhiL Q.α FL θ w) (PL.prod (stdGauss K)) := fun θ hθ => by
    have hRL := memLp_RL_pow FL PL hg4L (m := 2) (by norm_num)
    exact (memLp_of_bound_two (continuous_dPhiL_in_row S H hball (hsub hθ)).aestronglyMeasurable
      (hRL.const_mul K₁L) (fun w => by positivity) (fun w => ((hbdL w).1 θ hθ).2)).integrable one_le_two
  have hint_dR : ∀ θ ∈ closedBall (thetaStar S) r₀,
      Integrable (fun w => dPhiR Q.α FR θ w) (PR.prod (stdGauss K)) := fun θ hθ => by
    have hRR := memLp_RL_pow FR PR hg4R (m := 2) (by norm_num)
    exact (memLp_of_bound_two (continuous_dPhiR_in_row S H hball (hsub hθ)).aestronglyMeasurable
      (hRR.const_mul K₁R) (fun w => by positivity) (fun w => ((hbdR w).1 θ hθ).2)).integrable one_le_two
  have hint3L : Integrable (fun w : ΞL × EK => (1 + ‖FL.g w.1 0‖ + ‖w.2‖) ^ 3) (PL.prod (stdGauss K)) :=
    integrable_RL_pow FL PL hg4L (m := 3) (by norm_num)
  have hint3R : Integrable (fun w : ΞR × EK => (1 + ‖FR.g w.1 0‖ + ‖w.2‖) ^ 3) (PR.prod (stdGauss K)) :=
    integrable_RL_pow FR PR hg4R (m := 3) (by norm_num)
  set C := K₂L * (∫ w : ΞL × EK, (1 + ‖FL.g w.1 0‖ + ‖w.2‖) ^ 3 ∂(PL.prod (stdGauss K))) +
           K₂R * (∫ w : ΞR × EK, (1 + ‖FR.g w.1 0‖ + ‖w.2‖) ^ 3 ∂(PR.prod (stdGauss K)))
  have hlip : ∀ θ ∈ closedBall (thetaStar S) r₀,
      ‖DThetaInf Q.α FL FR PL PR θ - DThetaInf Q.α FL FR PL PR (thetaStar S)‖ ≤
        C * ‖θ - thetaStar S‖ := fun θ hθ => by
    have hθs : thetaStar S ∈ closedBall (thetaStar S) r₀ := mem_closedBall_self hr₀.le
    have hL : ‖(∫ w, dPhiL Q.α FL θ w ∂(PL.prod (stdGauss K))) -
        (∫ w, dPhiL Q.α FL (thetaStar S) w ∂(PL.prod (stdGauss K)))‖ ≤
        K₂L * (∫ w : ΞL × EK, (1 + ‖FL.g w.1 0‖ + ‖w.2‖) ^ 3 ∂(PL.prod (stdGauss K))) *
          ‖θ - thetaStar S‖ := by
      rw [← integral_sub (hint_dL θ hθ) (hint_dL _ hθs)]
      calc ‖∫ w, (dPhiL Q.α FL θ w - dPhiL Q.α FL (thetaStar S) w) ∂(PL.prod (stdGauss K))‖
          ≤ ∫ w, ‖dPhiL Q.α FL θ w - dPhiL Q.α FL (thetaStar S) w‖ ∂(PL.prod (stdGauss K)) :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ w, K₂L * (1 + ‖FL.g w.1 0‖ + ‖w.2‖) ^ 3 * ‖θ - thetaStar S‖ ∂(PL.prod (stdGauss K)) :=
            integral_mono ((hint_dL θ hθ).sub (hint_dL _ hθs)).norm
              ((hint3L.const_mul K₂L).mul_const _) (fun w => (hbdL w).2 θ hθ _ hθs)
        _ = K₂L * (∫ w : ΞL × EK, (1 + ‖FL.g w.1 0‖ + ‖w.2‖) ^ 3 ∂(PL.prod (stdGauss K))) *
            ‖θ - thetaStar S‖ := by
            rw [integral_mul_const, MeasureTheory.integral_const_mul]
    have hR : ‖(∫ w, dPhiR Q.α FR θ w ∂(PR.prod (stdGauss K))) -
        (∫ w, dPhiR Q.α FR (thetaStar S) w ∂(PR.prod (stdGauss K)))‖ ≤
        K₂R * (∫ w : ΞR × EK, (1 + ‖FR.g w.1 0‖ + ‖w.2‖) ^ 3 ∂(PR.prod (stdGauss K))) *
          ‖θ - thetaStar S‖ := by
      rw [← integral_sub (hint_dR θ hθ) (hint_dR _ hθs)]
      calc ‖∫ w, (dPhiR Q.α FR θ w - dPhiR Q.α FR (thetaStar S) w) ∂(PR.prod (stdGauss K))‖
          ≤ ∫ w, ‖dPhiR Q.α FR θ w - dPhiR Q.α FR (thetaStar S) w‖ ∂(PR.prod (stdGauss K)) :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ w, K₂R * (1 + ‖FR.g w.1 0‖ + ‖w.2‖) ^ 3 * ‖θ - thetaStar S‖ ∂(PR.prod (stdGauss K)) :=
            integral_mono ((hint_dR θ hθ).sub (hint_dR _ hθs)).norm
              ((hint3R.const_mul K₂R).mul_const _) (fun w => (hbdR w).2 θ hθ _ hθs)
        _ = K₂R * (∫ w : ΞR × EK, (1 + ‖FR.g w.1 0‖ + ‖w.2‖) ^ 3 ∂(PR.prod (stdGauss K))) *
            ‖θ - thetaStar S‖ := by
            rw [integral_mul_const, MeasureTheory.integral_const_mul]
    have hDTI : ∀ θ', DThetaInf Q.α FL FR PL PR θ' =
        (∫ w, dPhiL Q.α FL θ' w ∂(PL.prod (stdGauss K))) +
        (∫ w, dPhiR Q.α FR θ' w ∂(PR.prod (stdGauss K))) := fun _ => rfl
    have hsplit : DThetaInf Q.α FL FR PL PR θ - DThetaInf Q.α FL FR PL PR (thetaStar S) =
        ((∫ w, dPhiL Q.α FL θ w ∂(PL.prod (stdGauss K))) -
          (∫ w, dPhiL Q.α FL (thetaStar S) w ∂(PL.prod (stdGauss K)))) +
        ((∫ w, dPhiR Q.α FR θ w ∂(PR.prod (stdGauss K))) -
          (∫ w, dPhiR Q.α FR (thetaStar S) w ∂(PR.prod (stdGauss K)))) := by
      rw [hDTI θ, hDTI (thetaStar S)]; abel
    rw [hsplit]
    calc ‖((∫ w, dPhiL Q.α FL θ w ∂(PL.prod (stdGauss K))) -
            (∫ w, dPhiL Q.α FL (thetaStar S) w ∂(PL.prod (stdGauss K)))) +
          ((∫ w, dPhiR Q.α FR θ w ∂(PR.prod (stdGauss K))) -
            (∫ w, dPhiR Q.α FR (thetaStar S) w ∂(PR.prod (stdGauss K))))‖
        ≤ ‖(∫ w, dPhiL Q.α FL θ w ∂(PL.prod (stdGauss K))) -
            (∫ w, dPhiL Q.α FL (thetaStar S) w ∂(PL.prod (stdGauss K)))‖ +
          ‖(∫ w, dPhiR Q.α FR θ w ∂(PR.prod (stdGauss K))) -
            (∫ w, dPhiR Q.α FR (thetaStar S) w ∂(PR.prod (stdGauss K)))‖ := norm_add_le _ _
      _ ≤ _ := add_le_add hL hR
      _ = C * ‖θ - thetaStar S‖ := by ring
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (g := fun θ => C * ‖θ - thetaStar S‖)
    (Eventually.of_forall fun _ => norm_nonneg _) ?_ ?_
  · filter_upwards [closedBall_mem_nhds (thetaStar S) hr₀] with θ hθ
    exact hlip θ hθ
  · have h0 : Tendsto (fun θ : ColSpace K => C * ‖θ - thetaStar S‖) (𝓝 (thetaStar S)) (𝓝 (C * 0)) :=
      tendsto_const_nhds.mul (tendsto_iff_norm_sub_tendsto_zero.1 continuousAt_id)
    simpa only [mul_zero] using h0

/-! ### Joint probability space for the sequence `(n_m, p_m)` -/

/-- The joint sample space at index `m` with `n` `L`-rows and `p` `R`-rows. -/
abbrev GordonΩ (ΞL ΞR K : Type*) [Fintype K] [DecidableEq K] (n p : ℕ) :=
  (Fin n → ΞL × EuclideanSpace ℝ K) × (Fin p → ΞR × EuclideanSpace ℝ K)

/-- The product probability measure on `GordonΩ ΞL ΞR K n p`. -/
noncomputable def gordonMeas (PL : Measure ΞL) (PR : Measure ΞR) (n p : ℕ) :
    Measure (GordonΩ ΞL ΞR K n p) :=
  (Measure.pi fun _ : Fin n => PL.prod (stdGauss K)).prod
    (Measure.pi fun _ : Fin p => PR.prod (stdGauss K))

instance instIsProbGordonMeas (PL : Measure ΞL) (PR : Measure ΞR)
    [IsProbabilityMeasure PL] [IsProbabilityMeasure PR] (n p : ℕ) :
    IsProbabilityMeasure (gordonMeas (K := K) PL PR n p) := by
  unfold gordonMeas; infer_instance

private lemma measureReal_prod_fst {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (A : Set α) :
    (μ.prod ν).real (Prod.fst ⁻¹' A) = μ.real A := by
  have h : Prod.fst ⁻¹' A = A ×ˢ (Set.univ : Set β) := by ext ⟨a, b⟩; simp
  rw [h, measureReal_def, Measure.prod_prod, measure_univ, mul_one, measureReal_def]

private lemma measureReal_prod_snd {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (B : Set β) :
    (μ.prod ν).real (Prod.snd ⁻¹' B) = ν.real B := by
  have h : Prod.snd ⁻¹' B = (Set.univ : Set α) ×ˢ B := by ext ⟨a, b⟩; simp
  rw [h, measureReal_def, Measure.prod_prod, measure_univ, one_mul, measureReal_def]

private lemma mp_gordonL (PL : Measure ΞL) (PR : Measure ΞR)
    [IsProbabilityMeasure PL] [IsProbabilityMeasure PR] (n p : ℕ) (i : Fin n) :
    MeasurePreserving (fun ω : GordonΩ ΞL ΞR K n p => ω.1 i)
      (gordonMeas PL PR n p) (PL.prod (stdGauss K)) :=
  (MeasureTheory.measurePreserving_eval (fun _ : Fin n => PL.prod (stdGauss K)) i).comp
    (MeasureTheory.measurePreserving_fst
      (μ := Measure.pi fun _ : Fin n => PL.prod (stdGauss K))
      (ν := Measure.pi fun _ : Fin p => PR.prod (stdGauss K)))

private lemma mp_gordonR (PL : Measure ΞL) (PR : Measure ΞR)
    [IsProbabilityMeasure PL] [IsProbabilityMeasure PR] (n p : ℕ) (j : Fin p) :
    MeasurePreserving (fun ω : GordonΩ ΞL ΞR K n p => ω.2 j)
      (gordonMeas PL PR n p) (PR.prod (stdGauss K)) :=
  (MeasureTheory.measurePreserving_eval (fun _ : Fin p => PR.prod (stdGauss K)) j).comp
    (MeasureTheory.measurePreserving_snd
      (μ := Measure.pi fun _ : Fin n => PL.prod (stdGauss K))
      (ν := Measure.pi fun _ : Fin p => PR.prod (stdGauss K)))

private lemma integral_gordonL (PL : Measure ΞL) (PR : Measure ΞR)
    [IsProbabilityMeasure PL] [IsProbabilityMeasure PR] (n p : ℕ) (i : Fin n)
    {g : ΞL × EK → ℝ} (hg : AEStronglyMeasurable g (PL.prod (stdGauss K))) :
    ∫ ω, g (ω.1 i) ∂(gordonMeas PL PR n p) = ∫ w, g w ∂(PL.prod (stdGauss K)) := by
  have hmp := mp_gordonL (K := K) PL PR n p i
  rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable (by rwa [hmp.map_eq])]

private lemma integral_gordonR (PL : Measure ΞL) (PR : Measure ΞR)
    [IsProbabilityMeasure PL] [IsProbabilityMeasure PR] (n p : ℕ) (j : Fin p)
    {g : ΞR × EK → ℝ} (hg : AEStronglyMeasurable g (PR.prod (stdGauss K))) :
    ∫ ω, g (ω.2 j) ∂(gordonMeas PL PR n p) = ∫ w, g w ∂(PR.prod (stdGauss K)) := by
  have hmp := mp_gordonR (K := K) PL PR n p j
  rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable (by rwa [hmp.map_eq])]

/-! ### Step 1: ULLN for `DΘ_n` and `O_p(n^{-1/2})` for `Θ_n(θ*) - θ*` -/

/-- **Step 1 of `prop:gordon`**: uniform LLN for `DΘ_n` on `closedBall θ* r₀`, and
`√n ‖Θ_n(θ*) - θ*‖ = O_p(1)` along any sequence `(n_m, p_m)` with `n_m = α p_m → ∞`. -/
theorem gordon_step1 {Q : Est.Consts ι₀ κ₀} {FL : RowSide ΞL K} {FR : RowSide ΞR K}
    {PL : Measure ΞL} {PR : Measure ΞR} (S : PopSol Q FL FR PL PR) (H : PopHyp Q FL FR PL PR)
    (hQL : S.QL.PosDef) (hQR : S.QR.PosDef)
    {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hball : ∀ θ ∈ ball (thetaStar S) (2 * r₀),
      (Matrix.of θ.1.1).PosDef ∧ (Matrix.of θ.2.1.1).PosDef ∧
      ‖(2 : ℝ) • symCLM (tildeSL_s Q.α θ) - mclm (S.tL : Matrix K K ℝ)‖ ≤ Q.μ / 2 ∧
      ‖(2 : ℝ) • symCLM (tildeSR_s Q.α θ) - mclm (S.tR : Matrix K K ℝ)‖ ≤ Q.μ / 2)
    (hg6L : MemLp (fun ξ => ‖FL.g ξ 0‖) (6 : ℝ≥0) PL)
    (hg6R : MemLp (fun ς => ‖FR.g ς 0‖) (6 : ℝ≥0) PR)
    (nSeq pSeq : ℕ → ℕ)
    (hnp : ∀ m, (nSeq m : ℝ) = Q.α * (pSeq m : ℝ))
    (hn_lim : Tendsto nSeq atTop atTop) :
    let Pm : ∀ m, Measure (GordonΩ ΞL ΞR K (nSeq m) (pSeq m)) :=
      fun m => gordonMeas PL PR (nSeq m) (pSeq m)
    (∀ ε > 0, Tendsto (fun m => (Pm m).real
      {ω | ∃ θ ∈ closedBall (thetaStar S) r₀,
        ε < ‖DThetaN Q.α FL FR (nSeq m) (pSeq m) ω θ - DThetaInf Q.α FL FR PL PR θ‖})
      atTop (𝓝 0)) ∧
    BddP Pm (fun m ω => √(nSeq m : ℝ) *
      ‖ThetaN Q.α FL FR (nSeq m) (pSeq m) ω (thetaStar S) - thetaStar S‖) := by
  have : IsProbabilityMeasure PL := H.probL
  have : IsProbabilityMeasure PR := H.probR
  intro Pm
  have hp_lim : Tendsto pSeq atTop atTop := by
    rw [Filter.tendsto_atTop_atTop] at hn_lim ⊢
    intro b
    obtain ⟨N, hN⟩ := hn_lim (Nat.ceil (Q.α * b))
    refine ⟨N, fun m hm => ?_⟩
    have h1 : Q.α * b ≤ (nSeq m : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast hN m hm)
    rw [hnp m] at h1
    have h2 : (b : ℝ) ≤ (pSeq m : ℝ) := le_of_mul_le_mul_left h1 Q.hα
    exact_mod_cast h2
  have hsub : closedBall (thetaStar S) r₀ ⊆ ball (thetaStar S) (2 * r₀) := fun θ hθ => by
    rw [mem_closedBall] at hθ; rw [mem_ball]; linarith
  have hθs_mem : thetaStar S ∈ closedBall (thetaStar S) r₀ := mem_closedBall_self hr₀.le
  obtain ⟨K₀L, hK₀L, K₁L, hK₁L, K₂L, hK₂L, hbdL⟩ := dPhiL_bounds S H hr₀ hball
  obtain ⟨K₀R, hK₀R, K₁R, hK₁R, K₂R, hK₂R, hbdR⟩ := dPhiR_bounds S H hr₀ hball
  have hRL2 : MemLp (fun w : ΞL × EK => (1 + ‖FL.g w.1 0‖ + ‖w.2‖) ^ 2) 2 (PL.prod (stdGauss K)) :=
    memLp_RL_pow FL PL hg6L (m := 2) (by norm_num)
  have hRR2 : MemLp (fun w : ΞR × EK => (1 + ‖FR.g w.1 0‖ + ‖w.2‖) ^ 2) 2 (PR.prod (stdGauss K)) :=
    memLp_RL_pow FR PR hg6R (m := 2) (by norm_num)
  have hRL3 : MemLp (fun w : ΞL × EK => (1 + ‖FL.g w.1 0‖ + ‖w.2‖) ^ 3) 2 (PL.prod (stdGauss K)) :=
    memLp_RL_pow FL PL hg6L (m := 3) (by norm_num)
  have hRR3 : MemLp (fun w : ΞR × EK => (1 + ‖FR.g w.1 0‖ + ‖w.2‖) ^ 3) 2 (PR.prod (stdGauss K)) :=
    memLp_RL_pow FR PR hg6R (m := 3) (by norm_num)
  open Classical in
  let dPhiL_c : ColSpace K → ΞL × EK → (ColSpace K →L[ℝ] ColSpace K) :=
    fun θ w => if θ ∈ closedBall (thetaStar S) r₀ then dPhiL Q.α FL θ w else 0
  open Classical in
  let dPhiR_c : ColSpace K → ΞR × EK → (ColSpace K →L[ℝ] ColSpace K) :=
    fun θ w => if θ ∈ closedBall (thetaStar S) r₀ then dPhiR Q.α FR θ w else 0
  have hdL_mem : ∀ θ, MemLp (dPhiL_c θ) 2 (PL.prod (stdGauss K)) := fun θ => by
    by_cases hθ : θ ∈ closedBall (thetaStar S) r₀
    · have heq : dPhiL_c θ = dPhiL Q.α FL θ := funext fun w => by dsimp only [dPhiL_c]; exact ite_eq_left hθ
      rw [heq]
      exact memLp_of_bound_two (continuous_dPhiL_in_row S H hball (hsub hθ)).aestronglyMeasurable
        (hRL2.const_mul K₁L) (fun w => by positivity) (fun w => ((hbdL w).1 θ hθ).2)
    · have heq : dPhiL_c θ = 0 := funext fun w => by dsimp only [dPhiL_c]; exact ite_eq_right hθ
      rw [heq]; exact memLp_const 0
  have hdR_mem : ∀ θ, MemLp (dPhiR_c θ) 2 (PR.prod (stdGauss K)) := fun θ => by
    by_cases hθ : θ ∈ closedBall (thetaStar S) r₀
    · have heq : dPhiR_c θ = dPhiR Q.α FR θ := funext fun w => by dsimp only [dPhiR_c]; exact ite_eq_left hθ
      rw [heq]
      exact memLp_of_bound_two (continuous_dPhiR_in_row S H hball (hsub hθ)).aestronglyMeasurable
        (hRR2.const_mul K₁R) (fun w => by positivity) (fun w => ((hbdR w).1 θ hθ).2)
    · have heq : dPhiR_c θ = 0 := funext fun w => by dsimp only [dPhiR_c]; exact ite_eq_right hθ
      rw [heq]; exact memLp_const 0
  constructor
  · -- Part 1: ULLN for `DThetaN`
    intro ε hε
    have hL_ulln := (ulln_fin (PL.prod (stdGauss K)) (isCompact_closedBall (thetaStar S) r₀)
      hdL_mem (hRL3.const_mul K₂L) (fun w => by positivity)
      (fun θ₁ hθ₁ θ₂ hθ₂ w => by
        dsimp only [dPhiL_c]
        rw [ite_eq_left hθ₁, ite_eq_left hθ₂, dist_eq_norm]
        exact (hbdL w).2 θ₁ hθ₁ θ₂ hθ₂)
      (ε / 2) (half_pos hε)).comp hn_lim
    have hR_ulln := (ulln_fin (PR.prod (stdGauss K)) (isCompact_closedBall (thetaStar S) r₀)
      hdR_mem (hRR3.const_mul K₂R) (fun w => by positivity)
      (fun θ₁ hθ₁ θ₂ hθ₂ w => by
        dsimp only [dPhiR_c]
        rw [ite_eq_left hθ₁, ite_eq_left hθ₂, dist_eq_norm]
        exact (hbdR w).2 θ₁ hθ₁ θ₂ hθ₂)
      (ε / 2) (half_pos hε)).comp hp_lim
    have hsum := hL_ulln.add hR_ulln
    rw [zero_add] at hsum
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
      (Eventually.of_forall fun _ => measureReal_nonneg) (Eventually.of_forall fun m => ?_)
    have hsub_ev : {ω : GordonΩ ΞL ΞR K (nSeq m) (pSeq m) |
        ∃ θ ∈ closedBall (thetaStar S) r₀,
          ε < ‖DThetaN Q.α FL FR (nSeq m) (pSeq m) ω θ - DThetaInf Q.α FL FR PL PR θ‖} ⊆
      (Prod.fst ⁻¹' {ξ | ∃ θ ∈ closedBall (thetaStar S) r₀,
        ε / 2 < ‖(nSeq m : ℝ)⁻¹ • ∑ i, dPhiL_c θ (ξ i) - ∫ x, dPhiL_c θ x ∂(PL.prod (stdGauss K))‖}) ∪
      (Prod.snd ⁻¹' {ς | ∃ θ ∈ closedBall (thetaStar S) r₀,
        ε / 2 < ‖(pSeq m : ℝ)⁻¹ • ∑ j, dPhiR_c θ (ς j) - ∫ x, dPhiR_c θ x ∂(PR.prod (stdGauss K))‖}) := by
      rintro ω ⟨θ, hθ, hlt⟩
      by_contra hno
      simp only [Set.mem_union, Set.mem_preimage, Set.mem_ofPred_eq, not_or, not_exists,
        not_and, not_lt] at hno
      have h1 := hno.1 θ hθ
      have h2 := hno.2 θ hθ
      have hcL : dPhiL_c θ = dPhiL Q.α FL θ := funext fun w => by dsimp only [dPhiL_c]; exact ite_eq_left hθ
      have hcR : dPhiR_c θ = dPhiR Q.α FR θ := funext fun w => by dsimp only [dPhiR_c]; exact ite_eq_left hθ
      rw [hcL] at h1; rw [hcR] at h2
      have hsplit : DThetaN Q.α FL FR (nSeq m) (pSeq m) ω θ - DThetaInf Q.α FL FR PL PR θ =
          ((nSeq m : ℝ)⁻¹ • ∑ i, dPhiL Q.α FL θ (ω.1 i) -
            ∫ x, dPhiL Q.α FL θ x ∂(PL.prod (stdGauss K))) +
          ((pSeq m : ℝ)⁻¹ • ∑ j, dPhiR Q.α FR θ (ω.2 j) -
            ∫ x, dPhiR Q.α FR θ x ∂(PR.prod (stdGauss K))) := by
        unfold DThetaN DThetaInf stdGauss; exact add_sub_add_comm _ _ _ _
      rw [hsplit] at hlt
      linarith [norm_add_le
        ((nSeq m : ℝ)⁻¹ • ∑ i, dPhiL Q.α FL θ (ω.1 i) - ∫ x, dPhiL Q.α FL θ x ∂(PL.prod (stdGauss K)))
        ((pSeq m : ℝ)⁻¹ • ∑ j, dPhiR Q.α FR θ (ω.2 j) - ∫ x, dPhiR Q.α FR θ x ∂(PR.prod (stdGauss K)))]
    calc (Pm m).real _ ≤ (Pm m).real (_ ∪ _) := measureReal_mono hsub_ev
      _ ≤ (Pm m).real (Prod.fst ⁻¹' _) + (Pm m).real (Prod.snd ⁻¹' _) := measureReal_union_le _ _
      _ = _ := by
        dsimp only [Pm]; unfold gordonMeas
        rw [measureReal_prod_fst, measureReal_prod_snd]; rfl
  · -- Part 2: `√(nSeq m) * ‖ThetaN(θ*) - θ*‖ = O_p(1)`
    have hg4L : MemLp (fun ξ => ‖FL.g ξ 0‖) (4 : ℝ≥0) PL := hg6L.mono_exponent (by norm_num)
    have hg4R : MemLp (fun ς => ‖FR.g ς 0‖) (4 : ℝ≥0) PR := hg6R.mono_exponent (by norm_num)
    have hfp : ThetaInf Q.α FL FR PL PR (thetaStar S) = thetaStar S :=
      ThetaInf_thetaStar S H hQL hQR hg4L hg4R
    have hφL_mem : MemLp (phiL Q.α FL (thetaStar S)) 2 (PL.prod (stdGauss K)) :=
      memLp_of_bound_two (continuous_phiL_in_row S H (hball _ (hsub hθs_mem)).2.2.1).aestronglyMeasurable
        (hRL2.const_mul K₀L) (fun w => by positivity) (fun w => ((hbdL w).1 _ hθs_mem).1)
    have hφR_mem : MemLp (phiR Q.α FR (thetaStar S)) 2 (PR.prod (stdGauss K)) :=
      memLp_of_bound_two (continuous_phiR_in_row S H (hball _ (hsub hθs_mem)).2.2.2).aestronglyMeasurable
        (hRR2.const_mul K₀R) (fun w => by positivity) (fun w => ((hbdR w).1 _ hθs_mem).1)
    intro ε hε
    obtain ⟨CL, hCL, hbL⟩ := op_sqrt_fin (PL.prod (stdGauss K)) hφL_mem (ε / 2) (half_pos hε)
    obtain ⟨CR, hCR, hbR⟩ := op_sqrt_fin (PR.prod (stdGauss K)) hφR_mem (ε / 2) (half_pos hε)
    refine ⟨CL + Real.sqrt Q.α * CR, ?_⟩
    filter_upwards [hn_lim.eventually (Filter.eventually_gt_atTop 0),
      hp_lim.eventually (Filter.eventually_gt_atTop 0)] with m hnm hpm
    have hsub_ev : {ω : GordonΩ ΞL ΞR K (nSeq m) (pSeq m) |
        CL + Real.sqrt Q.α * CR < |√(nSeq m : ℝ) *
          ‖ThetaN Q.α FL FR (nSeq m) (pSeq m) ω (thetaStar S) - thetaStar S‖|} ⊆
      (Prod.fst ⁻¹' {ξ | CL < √(nSeq m : ℝ) *
        ‖(nSeq m : ℝ)⁻¹ • ∑ i, phiL Q.α FL (thetaStar S) (ξ i) -
          ∫ x, phiL Q.α FL (thetaStar S) x ∂(PL.prod (stdGauss K))‖}) ∪
      (Prod.snd ⁻¹' {ς | CR < √(pSeq m : ℝ) *
        ‖(pSeq m : ℝ)⁻¹ • ∑ j, phiR Q.α FR (thetaStar S) (ς j) -
          ∫ x, phiR Q.α FR (thetaStar S) x ∂(PR.prod (stdGauss K))‖}) := by
      intro ω hlt
      by_contra hno
      simp only [Set.mem_union, Set.mem_preimage, Set.mem_ofPred_eq, not_or, not_lt] at hno
      have hL_term : (nSeq m : ℝ)⁻¹ • ∑ i, phiL Q.α FL (thetaStar S) (ω.1 i) -
          ∫ x, phiL Q.α FL (thetaStar S) x ∂(PL.prod (stdGauss K)) =
          (nSeq m : ℝ)⁻¹ • ∑ i, phiL Q.α FL (thetaStar S) (ω.1 i) -
          ∫ x, phiL Q.α FL (thetaStar S) x ∂(PL.prod (stdGauss K)) := rfl
      set aL := (nSeq m : ℝ)⁻¹ • ∑ i, phiL Q.α FL (thetaStar S) (ω.1 i)
      set aR := (pSeq m : ℝ)⁻¹ • ∑ j, phiR Q.α FR (thetaStar S) (ω.2 j)
      set mL := ∫ x, phiL Q.α FL (thetaStar S) x ∂(PL.prod (stdGauss K))
      set mR := ∫ x, phiR Q.α FR (thetaStar S) x ∂(PR.prod (stdGauss K))
      have hsplit : ThetaN Q.α FL FR (nSeq m) (pSeq m) ω (thetaStar S) - thetaStar S =
          (aL - mL) + (aR - mR) := by
        have hTI : thetaStar S = mL + mR := hfp.symm
        have hTN : ThetaN Q.α FL FR (nSeq m) (pSeq m) ω (thetaStar S) = aL + aR := rfl
        rw [hTN, hTI]
        exact add_sub_add_comm aL aR mL mR
      have hsq : √(nSeq m : ℝ) = Real.sqrt Q.α * √(pSeq m : ℝ) := by
        rw [hnp m, Real.sqrt_mul Q.hα.le]
      have hle : √(nSeq m : ℝ) * ‖ThetaN Q.α FL FR (nSeq m) (pSeq m) ω (thetaStar S) - thetaStar S‖ ≤
          CL + Real.sqrt Q.α * CR := by
        rw [hsplit]
        calc √(nSeq m : ℝ) * ‖(aL - mL) + (aR - mR)‖
            ≤ √(nSeq m : ℝ) * (‖aL - mL‖ + ‖aR - mR‖) :=
              mul_le_mul_of_nonneg_left (norm_add_le _ _) (Real.sqrt_nonneg _)
          _ = √(nSeq m : ℝ) * ‖aL - mL‖ + Real.sqrt Q.α * (√(pSeq m : ℝ) * ‖aR - mR‖) := by
              rw [mul_add, hsq]; ring
          _ ≤ CL + Real.sqrt Q.α * CR :=
              add_le_add hno.1 (mul_le_mul_of_nonneg_left hno.2 (Real.sqrt_nonneg _))
      have hlt' : CL + Real.sqrt Q.α * CR <
          |√(nSeq m : ℝ) * ‖ThetaN Q.α FL FR (nSeq m) (pSeq m) ω (thetaStar S) - thetaStar S‖| := hlt
      rw [abs_of_nonneg (by positivity)] at hlt'
      linarith
    calc (Pm m).real _ ≤ (Pm m).real (_ ∪ _) := measureReal_mono hsub_ev
      _ ≤ (Pm m).real (Prod.fst ⁻¹' _) + (Pm m).real (Prod.snd ⁻¹' _) := measureReal_union_le _ _
      _ = _ := by dsimp only [Pm]; unfold gordonMeas; rw [measureReal_prod_fst, measureReal_prod_snd]
      _ ≤ ε / 2 + ε / 2 := add_le_add (hbL (nSeq m) hnm) (hbR (pSeq m) hpm)
      _ = ε := by ring

/-! ### Step 2: Collective fixed point `θ_n` in `U' = closedBall θ* r` -/

/-- From `BddP` for `√(nSeq m) * Z m` with `nSeq m → ∞`, deduce `P(Z m > c) → 0`. -/
lemma tendsto_of_bddP_sqrt {Ω : ℕ → Type*} [∀ m, MeasurableSpace (Ω m)]
    (P : ∀ m, Measure (Ω m)) [∀ m, IsProbabilityMeasure (P m)]
    (nSeq : ℕ → ℕ) (hn_lim : Tendsto nSeq atTop atTop)
    (Z : ∀ m, Ω m → ℝ) (hZ0 : ∀ m ω, 0 ≤ Z m ω)
    (hO : BddP P (fun m ω => √(nSeq m : ℝ) * Z m ω)) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun m => (P m).real {ω | c < Z m ω}) atTop (𝓝 0) := by
  refine tendsto_zero_of_ev_le (fun _ => measureReal_nonneg) fun ε hε => ?_
  obtain ⟨C, hC⟩ := hO ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt ((max C 0 / c) ^ 2)
  filter_upwards [hC, hn_lim.eventually (Filter.eventually_ge_atTop (N + 1))] with m hm hmN
  refine le_trans (measureReal_mono fun ω (hω : c < Z m ω) => ?_) hm
  show C < |√(nSeq m : ℝ) * Z m ω|
  rw [abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (hZ0 m ω))]
  have hn1 : (N : ℝ) + 1 ≤ nSeq m := by exact_mod_cast hmN
  have hsq : max C 0 / c < √(nSeq m : ℝ) :=
    (Real.lt_sqrt (div_nonneg (le_max_right _ _) hc.le)).2 (by linarith)
  have h1 : max C 0 < √(nSeq m : ℝ) * c := by rwa [div_lt_iff₀ hc] at hsq
  have h2 : √(nSeq m : ℝ) * c < √(nSeq m : ℝ) * Z m ω :=
    mul_lt_mul_of_pos_left hω (Real.sqrt_pos.2 (by linarith))
  linarith [le_max_left C 0]

/-- Canonical selection of a fixed point of `Θ_n` in `closedBall θ* r` (defaulting to `θ*`). -/
noncomputable def thetaSel (α : ℝ) (FL : RowSide ΞL K) (FR : RowSide ΞR K)
    (θs : ColSpace K) (r : ℝ) (n p : ℕ) (ω : GordonΩ ΞL ΞR K n p) : ColSpace K :=
  open Classical in
  if h : ∃ θ ∈ closedBall θs r, ThetaN α FL FR n p ω θ = θ then h.choose else θs

lemma thetaSel_mem {α : ℝ} {FL : RowSide ΞL K} {FR : RowSide ΞR K}
    {θs : ColSpace K} {r : ℝ} (hr : 0 < r) (n p : ℕ) (ω : GordonΩ ΞL ΞR K n p) :
    thetaSel α FL FR θs r n p ω ∈ closedBall θs r := by
  classical
  unfold thetaSel
  split_ifs with h
  · exact h.choose_spec.1
  · exact mem_closedBall_self hr.le

/-- **Step 2 of `prop:gordon`**: under `(C_∞)`, there is `0 < r ≤ r₀` such that w.p. → 1,
`Θ_n` has a unique fixed point `θ_n ∈ closedBall θ* r`, and `√(n_m) ‖θ_n - θ*‖ = O_p(1)`. -/
theorem gordon_step2 {Q : Est.Consts ι₀ κ₀} {FL : RowSide ΞL K} {FR : RowSide ΞR K}
    {PL : Measure ΞL} {PR : Measure ΞR} (S : PopSol Q FL FR PL PR) (H : PopHyp Q FL FR PL PR)
    (hQL : S.QL.PosDef) (hQR : S.QR.PosDef)
    {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hball : ∀ θ ∈ ball (thetaStar S) (2 * r₀),
      (Matrix.of θ.1.1).PosDef ∧ (Matrix.of θ.2.1.1).PosDef ∧
      ‖(2 : ℝ) • symCLM (tildeSL_s Q.α θ) - mclm (S.tL : Matrix K K ℝ)‖ ≤ Q.μ / 2 ∧
      ‖(2 : ℝ) • symCLM (tildeSR_s Q.α θ) - mclm (S.tR : Matrix K K ℝ)‖ ≤ Q.μ / 2)
    (hCinf : ∃ B : ColSpace K ≃L[ℝ] ColSpace K,
      (B : ColSpace K →L[ℝ] ColSpace K) =
        ContinuousLinearMap.id ℝ (ColSpace K) - DThetaInf Q.α FL FR PL PR (thetaStar S))
    (hg6L : MemLp (fun ξ => ‖FL.g ξ 0‖) (6 : ℝ≥0) PL)
    (hg6R : MemLp (fun ς => ‖FR.g ς 0‖) (6 : ℝ≥0) PR)
    (nSeq pSeq : ℕ → ℕ)
    (hnp : ∀ m, (nSeq m : ℝ) = Q.α * (pSeq m : ℝ))
    (hn_lim : Tendsto nSeq atTop atTop) :
    let Pm : ∀ m, Measure (GordonΩ ΞL ΞR K (nSeq m) (pSeq m)) :=
      fun m => gordonMeas PL PR (nSeq m) (pSeq m)
    ∃ r > 0, r ≤ r₀ ∧
      Tendsto (fun m => (Pm m).real
        {ω | ¬ ∃! θ, θ ∈ closedBall (thetaStar S) r ∧
          ThetaN Q.α FL FR (nSeq m) (pSeq m) ω θ = θ}) atTop (𝓝 0) ∧
      BddP Pm (fun m ω => √(nSeq m : ℝ) *
        ‖thetaSel Q.α FL FR (thetaStar S) r (nSeq m) (pSeq m) ω - thetaStar S‖) := by
  have : IsProbabilityMeasure PL := H.probL
  have : IsProbabilityMeasure PR := H.probR
  intro Pm
  have hsub : closedBall (thetaStar S) r₀ ⊆ ball (thetaStar S) (2 * r₀) := fun θ hθ => by
    rw [mem_closedBall] at hθ; rw [mem_ball]; linarith
  have hg4L : MemLp (fun ξ => ‖FL.g ξ 0‖) (4 : ℝ≥0) PL := hg6L.mono_exponent (by norm_num)
  have hg4R : MemLp (fun ς => ‖FR.g ς 0‖) (4 : ℝ≥0) PR := hg6R.mono_exponent (by norm_num)
  obtain ⟨hU, hO⟩ := gordon_step1 S H hQL hQR hr₀ hball hg6L hg6R nSeq pSeq hnp hn_lim
  have hcont := continuousAt_DThetaInf S H hr₀ hball hg4L hg4R
  obtain ⟨B, hB⟩ := hCinf
  set β := ‖(B.symm : ColSpace K →L[ℝ] ColSpace K)‖ + 1
  have hβ0 : 0 < β := by positivity
  have hβ : ‖(B.symm : ColSpace K →L[ℝ] ColSpace K)‖ ≤ β := by linarith
  obtain ⟨r₁, hr₁, hc₁⟩ := Metric.continuousAt_iff.1 hcont (1 / (4 * β)) (by positivity)
  set r := min r₀ (r₁ / 2)
  have hr : 0 < r := lt_min hr₀ (by positivity)
  have hrr₀ : r ≤ r₀ := min_le_left _ _
  have hball_c : ∀ θ ∈ closedBall (thetaStar S) r,
      ‖DThetaInf Q.α FL FR PL PR θ - DThetaInf Q.α FL FR PL PR (thetaStar S)‖ ≤ 1 / (4 * β) :=
    fun θ hθ => by
      have : dist θ (thetaStar S) < r₁ :=
        lt_of_le_of_lt hθ (lt_of_le_of_lt (min_le_right _ _) (by linarith))
      rw [← dist_eq_norm]; exact (hc₁ this).le
  set Bad : ∀ m, Set (GordonΩ ΞL ΞR K (nSeq m) (pSeq m)) := fun m =>
    {ω | ∃ θ ∈ closedBall (thetaStar S) r₀,
        1 / (4 * β) < ‖DThetaN Q.α FL FR (nSeq m) (pSeq m) ω θ - DThetaInf Q.α FL FR PL PR θ‖} ∪
    {ω | r / (2 * β) < ‖ThetaN Q.α FL FR (nSeq m) (pSeq m) ω (thetaStar S) - thetaStar S‖}
  have hbad : Tendsto (fun m => (Pm m).real (Bad m)) atTop (𝓝 0) := by
    have h1 := hU (1 / (4 * β)) (by positivity)
    have h2 := tendsto_of_bddP_sqrt Pm nSeq hn_lim
      (fun m ω => ‖ThetaN Q.α FL FR (nSeq m) (pSeq m) ω (thetaStar S) - thetaStar S‖)
      (fun _ _ => norm_nonneg _) hO (by positivity : 0 < r / (2 * β))
    have hsum := h1.add h2
    rw [zero_add] at hsum
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
      (Eventually.of_forall fun _ => measureReal_nonneg)
      (Eventually.of_forall fun m => measureReal_union_le _ _)
  have hgood : ∀ m ω, ω ∉ Bad m →
      (∃! θ, θ ∈ closedBall (thetaStar S) r ∧ ThetaN Q.α FL FR (nSeq m) (pSeq m) ω θ = θ) ∧
      ∀ θ ∈ closedBall (thetaStar S) r, ThetaN Q.α FL FR (nSeq m) (pSeq m) ω θ = θ →
        ‖θ - thetaStar S‖ ≤ 2 * β * ‖ThetaN Q.α FL FR (nSeq m) (pSeq m) ω (thetaStar S) - thetaStar S‖ := by
    intro m ω hω
    simp only [Bad, Set.mem_union, Set.mem_ofPred_eq, not_or, not_exists, not_and, not_lt] at hω
    obtain ⟨h1, h2⟩ := hω
    have hz := zero_near (G := fun θ => θ - ThetaN Q.α FL FR (nSeq m) (pSeq m) ω θ)
      (DG := fun θ => ContinuousLinearMap.id ℝ (ColSpace K) - DThetaN Q.α FL FR (nSeq m) (pSeq m) ω θ)
      B hβ hβ0 hr
      (fun θ hθ => (hasFDerivAt_id θ).sub
        (hasFDerivAt_ThetaN S H hball (nSeq m) (pSeq m) ω (hsub (closedBall_subset_closedBall hrr₀ hθ))))
      (fun θ hθ => by
        rw [hB]
        have e : ContinuousLinearMap.id ℝ (ColSpace K) - DThetaN Q.α FL FR (nSeq m) (pSeq m) ω θ -
            (ContinuousLinearMap.id ℝ (ColSpace K) - DThetaInf Q.α FL FR PL PR (thetaStar S)) =
            (DThetaInf Q.α FL FR PL PR θ - DThetaN Q.α FL FR (nSeq m) (pSeq m) ω θ) +
            (DThetaInf Q.α FL FR PL PR (thetaStar S) - DThetaInf Q.α FL FR PL PR θ) := by abel
        rw [e]
        have h3 := h1 θ (closedBall_subset_closedBall hrr₀ hθ)
        rw [norm_sub_rev] at h3
        have h4 := hball_c θ hθ
        rw [norm_sub_rev] at h4
        calc ‖_ + _‖ ≤ ‖_‖ + ‖_‖ := norm_add_le _ _
          _ ≤ 1 / (4 * β) + 1 / (4 * β) := add_le_add h3 h4
          _ = 1 / (2 * β) := by field_simp; ring)
      (by rw [norm_sub_rev]; exact h2)
    obtain ⟨⟨θ₀, hθ₀, hz₀⟩, huniq, hrate⟩ := hz
    have hfix : ∀ θ, θ - ThetaN Q.α FL FR (nSeq m) (pSeq m) ω θ = 0 ↔
        ThetaN Q.α FL FR (nSeq m) (pSeq m) ω θ = θ := fun θ => by rw [sub_eq_zero, eq_comm]
    refine ⟨⟨θ₀, ⟨hθ₀, (hfix θ₀).1 hz₀⟩, fun θ ⟨hθ, hθf⟩ => huniq θ hθ θ₀ hθ₀ ((hfix θ).2 hθf) hz₀⟩,
      fun θ hθ hθf => ?_⟩
    have := hrate θ hθ ((hfix θ).2 hθf)
    rwa [norm_sub_rev (thetaStar S)] at this
  refine ⟨r, hr, hrr₀, ?_, ?_⟩
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbad
      (Eventually.of_forall fun _ => measureReal_nonneg)
      (Eventually.of_forall fun m => measureReal_mono fun ω hω => ?_)
    by_contra hb
    exact hω (hgood m ω hb).1
  · intro ε hε
    obtain ⟨C, hC⟩ := hO (ε / 2) (half_pos hε)
    refine ⟨2 * β * max C 0, ?_⟩
    filter_upwards [hC, hbad.eventually (ge_mem_nhds (half_pos hε))] with m hm hb
    have hsub_ev : {ω : GordonΩ ΞL ΞR K (nSeq m) (pSeq m) |
        2 * β * max C 0 < |√(nSeq m : ℝ) *
          ‖thetaSel Q.α FL FR (thetaStar S) r (nSeq m) (pSeq m) ω - thetaStar S‖|} ⊆
        Bad m ∪ {ω | C < |√(nSeq m : ℝ) *
          ‖ThetaN Q.α FL FR (nSeq m) (pSeq m) ω (thetaStar S) - thetaStar S‖|} := by
      intro ω hlt
      by_cases hω : ω ∈ Bad m
      · exact Or.inl hω
      · right
        obtain ⟨⟨θ₀, ⟨hθ₀, hfix₀⟩, -⟩, hrate⟩ := hgood m ω hω
        have hex : ∃ θ ∈ closedBall (thetaStar S) r, ThetaN Q.α FL FR (nSeq m) (pSeq m) ω θ = θ :=
          ⟨θ₀, hθ₀, hfix₀⟩
        have hsel_spec : thetaSel Q.α FL FR (thetaStar S) r (nSeq m) (pSeq m) ω ∈
            closedBall (thetaStar S) r ∧
            ThetaN Q.α FL FR (nSeq m) (pSeq m) ω
              (thetaSel Q.α FL FR (thetaStar S) r (nSeq m) (pSeq m) ω) =
              thetaSel Q.α FL FR (thetaStar S) r (nSeq m) (pSeq m) ω := by
          unfold thetaSel; rw [dite_eq_left hex]; exact hex.choose_spec
        have h1 := hrate _ hsel_spec.1 hsel_spec.2
        have h2 : √(nSeq m : ℝ) * ‖thetaSel Q.α FL FR (thetaStar S) r (nSeq m) (pSeq m) ω - thetaStar S‖ ≤
            2 * β * (√(nSeq m : ℝ) * ‖ThetaN Q.α FL FR (nSeq m) (pSeq m) ω (thetaStar S) - thetaStar S‖) := by
          have := mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg (nSeq m : ℝ))
          linarith
        have hlt' : 2 * β * max C 0 < √(nSeq m : ℝ) *
            ‖thetaSel Q.α FL FR (thetaStar S) r (nSeq m) (pSeq m) ω - thetaStar S‖ := by
          have : |√(nSeq m : ℝ) * ‖thetaSel Q.α FL FR (thetaStar S) r (nSeq m) (pSeq m) ω - thetaStar S‖| =
              √(nSeq m : ℝ) * ‖thetaSel Q.α FL FR (thetaStar S) r (nSeq m) (pSeq m) ω - thetaStar S‖ :=
            abs_of_nonneg (by positivity)
          rwa [← this]
        show C < |√(nSeq m : ℝ) * ‖ThetaN Q.α FL FR (nSeq m) (pSeq m) ω (thetaStar S) - thetaStar S‖|
        rw [abs_of_nonneg (by positivity)]
        have : max C 0 < √(nSeq m : ℝ) * ‖ThetaN Q.α FL FR (nSeq m) (pSeq m) ω (thetaStar S) - thetaStar S‖ := by
          nlinarith
        linarith [le_max_left C 0]
    calc (Pm m).real _ ≤ (Pm m).real (_ ∪ _) := measureReal_mono hsub_ev
      _ ≤ (Pm m).real (Bad m) + (Pm m).real _ := measureReal_union_le _ _
      _ ≤ ε / 2 + ε / 2 := add_le_add hb hm
      _ = ε := by ring

/-! ### Step 3: Stationary point `x° = x(θ_n)` of `Ω_aux` and `‖x° - x₀‖_F = O_p(1)` -/

/-- `L`-matrix of row solutions at collective parameter `θ`. -/
noncomputable def LsolN (α : ℝ) (FL : RowSide ΞL K) (n p : ℕ)
    (ω : GordonΩ ΞL ΞR K n p) (θ : ColSpace K) : Fin n → K → ℝ :=
  fun i => WithLp.ofLp (rowSolL α FL (ω.1 i).1 (ω.1 i).2 θ)

/-- `R`-matrix of row solutions at collective parameter `θ`. -/
noncomputable def RsolN (α : ℝ) (FR : RowSide ΞR K) (n p : ℕ)
    (ω : GordonΩ ΞL ΞR K n p) (θ : ColSpace K) : Fin p → K → ℝ :=
  fun j => WithLp.ofLp (rowSolR α FR (ω.2 j).1 (ω.2 j).2 θ)

/-- Gaussian matrix `h ∈ ℝ^{n × k}` extracted from `ω`. -/
def hMatN (n p : ℕ) (ω : GordonΩ ΞL ΞR K n p) : Matrix (Fin n) K ℝ :=
  Matrix.of fun i => WithLp.ofLp (ω.1 i).2

/-- Gaussian matrix `g ∈ ℝ^{p × k}` extracted from `ω`. -/
def gMatN (n p : ℕ) (ω : GordonΩ ΞL ΞR K n p) : Matrix (Fin p) K ℝ :=
  Matrix.of fun j => WithLp.ofLp (ω.2 j).2

/-- `(ThetaN α FL FR n p ω θ).toCol` coincides with `theta (gMatN n p ω) (hMatN n p ω) (LsolN ...) (RsolN ...)`. -/
lemma toCol_ThetaN_eq_theta (α : ℝ) (FL : RowSide ΞL K) (FR : RowSide ΞR K)
    (n p : ℕ) (ω : GordonΩ ΞL ΞR K n p) (θ : ColSpace K) :
    (ThetaN α FL FR n p ω θ).toCol =
      theta (gMatN n p ω) (hMatN n p ω) (LsolN α FL n p ω θ) (RsolN α FR n p ω θ) := by
  cases h : theta (gMatN n p ω) (hMatN n p ω) (LsolN α FL n p ω θ) (RsolN α FR n p ω θ) with
  | mk gL gR mg mh =>
    have h1 : (ThetaN α FL FR n p ω θ).toCol.ΓL = gL := by
      have : gL = ΓL (LsolN α FL n p ω θ) := congrArg Collective.ΓL h.symm
      rw [this]; ext a b
      simp [ColSpace.toCol, ThetaN, phiL, phiR, symOuter, outerCLM, ΓL, LsolN, Function.swap,
        Matrix.mul_apply, Fintype.card_fin, Finset.mul_sum, Prod.fst_sum]
    have h2 : (ThetaN α FL FR n p ω θ).toCol.ΓR = gR := by
      have : gR = ΓR (RsolN α FR n p ω θ) := congrArg Collective.ΓR h.symm
      rw [this]; ext a b
      simp [ColSpace.toCol, ThetaN, phiL, phiR, symOuter, outerCLM, ΓR, RsolN, Function.swap,
        Matrix.mul_apply, Fintype.card_fin, Finset.mul_sum, Prod.fst_sum, Prod.snd_sum]
    have h3 : (ThetaN α FL FR n p ω θ).toCol.Mg = mg := by
      have : mg = Mg (gMatN n p ω) (RsolN α FR n p ω θ) := congrArg Collective.Mg h.symm
      rw [this]; ext a b
      simp [ColSpace.toCol, ThetaN, phiL, phiR, outerCLM, Mg, gMatN, RsolN,
        Matrix.mul_apply, Fintype.card_fin, Finset.mul_sum, Prod.fst_sum, Prod.snd_sum]
    have h4 : (ThetaN α FL FR n p ω θ).toCol.Mh = mh := by
      have : mh = Mh (hMatN n p ω) (LsolN α FL n p ω θ) := congrArg Collective.Mh h.symm
      rw [this]; ext a b
      simp [ColSpace.toCol, ThetaN, phiL, phiR, outerCLM, Mh, hMatN, LsolN,
        Matrix.mul_apply, Fintype.card_fin, Finset.mul_sum, Prod.snd_sum]
    cases h0 : (ThetaN α FL FR n p ω θ).toCol
    simp only [h0] at h1 h2 h3 h4
    subst h1; subst h2; subst h3; subst h4; rfl

/-- Injectivity of `ColSpace.toCol`. -/
lemma toCol_injective : Function.Injective (ColSpace.toCol (K := K)) := by
  intro θ₁ θ₂ h
  have h1 : θ₁.1.1 = θ₂.1.1 := by
    have := congrArg Collective.ΓL h
    exact Matrix.of.injective this
  have h2 : θ₁.2.1.1 = θ₂.2.1.1 := by
    have := congrArg Collective.ΓR h
    exact Matrix.of.injective this
  have h3 : θ₁.2.2.1 = θ₂.2.2.1 := by
    have := congrArg Collective.Mg h
    exact Matrix.of.injective this
  have h4 : θ₁.2.2.2 = θ₂.2.2.2 := by
    have := congrArg Collective.Mh h
    exact Matrix.of.injective this
  exact Prod.ext (Subtype.ext h1) (Prod.ext (Subtype.ext h2) (Prod.ext h3 h4))

/-- Equivalence between `rowGradL = 0` (in `K → ℝ`) and `rowFieldL = 0` (in `EK`). -/
lemma rowGradL_eq_zero_iff_rowFieldL (α : ℝ) (FL : RowSide ΞL K) (n p : ℕ)
    (ω : GordonΩ ΞL ΞR K n p) (θ : ColSpace K) (hL : θ.toCol.ΓL.PosDef) (i : Fin n) (ℓ : K → ℝ) :
    rowGradL α (hMatN n p ω) (fun i' v => WithLp.ofLp (FL.g (ω.1 i').1 (WithLp.toLp 2 v)))
        θ.toCol hL i ℓ = 0 ↔
      rowFieldL α FL (ω.1 i).1 (ω.1 i).2 (θ, WithLp.toLp 2 ℓ) = 0 := by
  have hJ0 : ∀ v : EK, FL.J v = 0 ↔ v = 0 := fun v =>
    ⟨fun hv => by have := congrArg FL.J hv; rw [FL.hJJ, map_zero] at this; exact this,
     fun hv => by rw [hv, map_zero]⟩
  rw [rowFieldL, hJ0]
  have hSt : Matrix.of (tildeSL_s α θ).1 = tildeSL α θ.toCol hL := tildeSL_s_eq hL
  have hvec : WithLp.ofLp (FL.g (ω.1 i).1 (WithLp.toLp 2 ℓ) +
      symCLM (matSqrtSym θ.2.1) (ω.1 i).2 + (2 : ℝ) • symCLM (tildeSL_s α θ) (WithLp.toLp 2 ℓ)) =
      rowGradL α (hMatN n p ω) (fun i' v => WithLp.ofLp (FL.g (ω.1 i').1 (WithLp.toLp 2 v)))
        θ.toCol hL i ℓ := by
    ext a
    simp only [rowGradL, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mulVec, dotProduct,
      symCLM, mclm_apply, hSt, hMatN, Matrix.of_apply, ColSpace.toCol, matSqrtSym,
      WithLp.ofLp_add, WithLp.ofLp_smul]
    rfl
  constructor
  · intro h; apply WithLp.ofLp_injective 2; rw [hvec, h]; rfl
  · intro h; rw [← hvec, h]; rfl

/-- Equivalence between `rowGradR = 0` (in `K → ℝ`) and `rowFieldR = 0` (in `EK`). -/
lemma rowGradR_eq_zero_iff_rowFieldR (α : ℝ) (FR : RowSide ΞR K) (n p : ℕ)
    (ω : GordonΩ ΞL ΞR K n p) (θ : ColSpace K) (hR : θ.toCol.ΓR.PosDef) (j : Fin p) (ρ : K → ℝ) :
    rowGradR α (gMatN n p ω) (fun j' v => WithLp.ofLp (FR.g (ω.2 j').1 (WithLp.toLp 2 v)))
        θ.toCol hR j ρ = 0 ↔
      rowFieldR α FR (ω.2 j).1 (ω.2 j).2 (θ, WithLp.toLp 2 ρ) = 0 := by
  have hJ0 : ∀ v : EK, FR.J v = 0 ↔ v = 0 := fun v =>
    ⟨fun hv => by have := congrArg FR.J hv; rw [FR.hJJ, map_zero] at this; exact this,
     fun hv => by rw [hv, map_zero]⟩
  rw [rowFieldR, hJ0]
  have hSt : Matrix.of (tildeSR_s α θ).1 = tildeSR α θ.toCol hR := tildeSR_s_eq hR
  have hvec : WithLp.ofLp (FR.g (ω.2 j).1 (WithLp.toLp 2 ρ) +
      Real.sqrt α • symCLM (matSqrtSym θ.1) (ω.2 j).2 +
      (2 : ℝ) • symCLM (tildeSR_s α θ) (WithLp.toLp 2 ρ)) =
      rowGradR α (gMatN n p ω) (fun j' v => WithLp.ofLp (FR.g (ω.2 j').1 (WithLp.toLp 2 v)))
        θ.toCol hR j ρ := by
    ext a
    simp only [rowGradR, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mulVec, dotProduct,
      symCLM, mclm_apply, hSt, gMatN, Matrix.of_apply, ColSpace.toCol, matSqrtSym,
      WithLp.ofLp_add, WithLp.ofLp_smul]
    rfl
  constructor
  · intro h; apply WithLp.ofLp_injective 2; rw [hvec, h]; rfl
  · intro h; rw [← hvec, h]; rfl

/-- Squared Frobenius distance between two `(L, R)` pairs. -/
noncomputable def frobDistSq {n p : ℕ} (x y : (Fin n → K → ℝ) × (Fin p → K → ℝ)) : ℝ :=
  ∑ i : Fin n, ‖WithLp.toLp 2 (x.1 i) - WithLp.toLp 2 (y.1 i)‖ ^ 2 +
  ∑ j : Fin p, ‖WithLp.toLp 2 (x.2 j) - WithLp.toLp 2 (y.2 j)‖ ^ 2

lemma frobDistSq_nonneg {n p : ℕ} (x y : (Fin n → K → ℝ) × (Fin p → K → ℝ)) :
    0 ≤ frobDistSq x y :=
  add_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)

/-- **Step 3 of `prop:gordon`**: on the neighbourhood `U' = closedBall θ* r` from Step 2,
with probability → 1:
1. `x° = (LsolN θ_n, RsolN θ_n)` is the unique stationary point of `Ω_aux` with `θ(x°) ∈ U'`;
2. `‖x° - x₀‖_F² = O_p(1)` and `‖x° - x₀‖_F = O_p(1)`. -/
theorem gordon_step3 {Q : Est.Consts ι₀ κ₀} {FL : RowSide ΞL K} {FR : RowSide ΞR K}
    {PL : Measure ΞL} {PR : Measure ΞR} (S : PopSol Q FL FR PL PR) (H : PopHyp Q FL FR PL PR)
    (hQL : S.QL.PosDef) (hQR : S.QR.PosDef)
    {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hball : ∀ θ ∈ ball (thetaStar S) (2 * r₀),
      (Matrix.of θ.1.1).PosDef ∧ (Matrix.of θ.2.1.1).PosDef ∧
      ‖(2 : ℝ) • symCLM (tildeSL_s Q.α θ) - mclm (S.tL : Matrix K K ℝ)‖ ≤ Q.μ / 2 ∧
      ‖(2 : ℝ) • symCLM (tildeSR_s Q.α θ) - mclm (S.tR : Matrix K K ℝ)‖ ≤ Q.μ / 2)
    (hCinf : ∃ B : ColSpace K ≃L[ℝ] ColSpace K,
      (B : ColSpace K →L[ℝ] ColSpace K) =
        ContinuousLinearMap.id ℝ (ColSpace K) - DThetaInf Q.α FL FR PL PR (thetaStar S))
    (hg6L : MemLp (fun ξ => ‖FL.g ξ 0‖) (6 : ℝ≥0) PL)
    (hg6R : MemLp (fun ς => ‖FR.g ς 0‖) (6 : ℝ≥0) PR)
    {fL : ΞL → (K → ℝ) → ℝ} {fR : ΞR → (K → ℝ) → ℝ}
    (hfL : ∀ ξ ℓ, HasFDerivAt (fL ξ) (dotCLM (WithLp.ofLp (FL.g ξ (WithLp.toLp 2 ℓ)))) ℓ)
    (hfR : ∀ ς ρ, HasFDerivAt (fR ς) (dotCLM (WithLp.ofLp (FR.g ς (WithLp.toLp 2 ρ)))) ρ)
    (nSeq pSeq : ℕ → ℕ)
    (hnp : ∀ m, (nSeq m : ℝ) = Q.α * (pSeq m : ℝ))
    (hn_lim : Tendsto nSeq atTop atTop) :
    let Pm : ∀ m, Measure (GordonΩ ΞL ΞR K (nSeq m) (pSeq m)) :=
      fun m => gordonMeas PL PR (nSeq m) (pSeq m)
    ∃ r > 0, r ≤ r₀ ∧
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
      BddP Pm (fun m ω => frobDistSq (xDeg m ω) (xZero m ω)) ∧
      BddP Pm (fun m ω => √(frobDistSq (xDeg m ω) (xZero m ω))) := by
  have : IsProbabilityMeasure PL := H.probL
  have : IsProbabilityMeasure PR := H.probR
  intro Pm
  obtain ⟨r, hr, hrr₀, huniq_lim, hθ_rate⟩ :=
    gordon_step2 S H hQL hQR hr₀ hball hCinf hg6L hg6R nSeq pSeq hnp hn_lim
  have hsq_bdd : BddP Pm (fun m ω => frobDistSq
      (LsolN Q.α FL (nSeq m) (pSeq m) ω (thetaSel Q.α FL FR (thetaStar S) r (nSeq m) (pSeq m) ω),
       RsolN Q.α FR (nSeq m) (pSeq m) ω (thetaSel Q.α FL FR (thetaStar S) r (nSeq m) (pSeq m) ω))
      (LsolN Q.α FL (nSeq m) (pSeq m) ω (thetaStar S),
       RsolN Q.α FR (nSeq m) (pSeq m) ω (thetaStar S))) := by
    obtain ⟨_, _, C₁L, hC₁L, _, _, hbdL⟩ := rowSolL_bounds S H hr₀ hball
    obtain ⟨_, _, C₁R, hC₁R, _, _, hbdR⟩ := rowSolR_bounds S H hr₀ hball
    let Sn : ∀ m, GordonΩ ΞL ΞR K (nSeq m) (pSeq m) → ℝ := fun m ω =>
      C₁L ^ 2 * ∑ i : Fin (nSeq m), (1 + ‖FL.g (ω.1 i).1 0‖ + ‖(ω.1 i).2‖) ^ 2 +
      C₁R ^ 2 * ∑ j : Fin (pSeq m), (1 + ‖FR.g (ω.2 j).1 0‖ + ‖(ω.2 j).2‖) ^ 2
    have hD_le : ∀ (m : ℕ) (ω : GordonΩ ΞL ΞR K (nSeq m) (pSeq m)) (θ₁ : ColSpace K),
        θ₁ ∈ closedBall (thetaStar S) r₀ →
        |frobDistSq (LsolN Q.α FL (nSeq m) (pSeq m) ω θ₁, RsolN Q.α FR (nSeq m) (pSeq m) ω θ₁)
          (LsolN Q.α FL (nSeq m) (pSeq m) ω (thetaStar S), RsolN Q.α FR (nSeq m) (pSeq m) ω (thetaStar S))| ≤
        ‖θ₁ - thetaStar S‖ ^ 2 * Sn m ω := by
      intro m ω θ₁ hθ₁
      rw [abs_of_nonneg (frobDistSq_nonneg _ _)]
      have hθs : thetaStar S ∈ closedBall (thetaStar S) r₀ := mem_closedBall_self hr₀.le
      have hLsum : ∑ i : Fin (nSeq m),
          ‖WithLp.toLp 2 (LsolN Q.α FL (nSeq m) (pSeq m) ω θ₁ i) -
            WithLp.toLp 2 (LsolN Q.α FL (nSeq m) (pSeq m) ω (thetaStar S) i)‖ ^ 2 ≤
          ‖θ₁ - thetaStar S‖ ^ 2 *
            (C₁L ^ 2 * ∑ i : Fin (nSeq m), (1 + ‖FL.g (ω.1 i).1 0‖ + ‖(ω.1 i).2‖) ^ 2) := by
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ => ?_
        have hli := ((hbdL (ω.1 i).1 (ω.1 i).2).2 θ₁ hθ₁ (thetaStar S) hθs).1
        calc ‖rowSolL Q.α FL (ω.1 i).1 (ω.1 i).2 θ₁ - rowSolL Q.α FL (ω.1 i).1 (ω.1 i).2 (thetaStar S)‖ ^ 2
            ≤ (C₁L * (1 + ‖FL.g (ω.1 i).1 0‖ + ‖(ω.1 i).2‖) * ‖θ₁ - thetaStar S‖) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) hli 2
          _ = ‖θ₁ - thetaStar S‖ ^ 2 * (C₁L ^ 2 * (1 + ‖FL.g (ω.1 i).1 0‖ + ‖(ω.1 i).2‖) ^ 2) := by ring
      have hRsum : ∑ j : Fin (pSeq m),
          ‖WithLp.toLp 2 (RsolN Q.α FR (nSeq m) (pSeq m) ω θ₁ j) -
            WithLp.toLp 2 (RsolN Q.α FR (nSeq m) (pSeq m) ω (thetaStar S) j)‖ ^ 2 ≤
          ‖θ₁ - thetaStar S‖ ^ 2 *
            (C₁R ^ 2 * ∑ j : Fin (pSeq m), (1 + ‖FR.g (ω.2 j).1 0‖ + ‖(ω.2 j).2‖) ^ 2) := by
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_le_sum fun j _ => ?_
        have hri := ((hbdR (ω.2 j).1 (ω.2 j).2).2 θ₁ hθ₁ (thetaStar S) hθs).1
        calc ‖rowSolR Q.α FR (ω.2 j).1 (ω.2 j).2 θ₁ - rowSolR Q.α FR (ω.2 j).1 (ω.2 j).2 (thetaStar S)‖ ^ 2
            ≤ (C₁R * (1 + ‖FR.g (ω.2 j).1 0‖ + ‖(ω.2 j).2‖) * ‖θ₁ - thetaStar S‖) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) hri 2
          _ = ‖θ₁ - thetaStar S‖ ^ 2 * (C₁R ^ 2 * (1 + ‖FR.g (ω.2 j).1 0‖ + ‖(ω.2 j).2‖) ^ 2) := by ring
      show ∑ i : Fin (nSeq m),
          ‖WithLp.toLp 2 (LsolN Q.α FL (nSeq m) (pSeq m) ω θ₁ i) -
            WithLp.toLp 2 (LsolN Q.α FL (nSeq m) (pSeq m) ω (thetaStar S) i)‖ ^ 2 +
        ∑ j : Fin (pSeq m),
          ‖WithLp.toLp 2 (RsolN Q.α FR (nSeq m) (pSeq m) ω θ₁ j) -
            WithLp.toLp 2 (RsolN Q.α FR (nSeq m) (pSeq m) ω (thetaStar S) j)‖ ^ 2 ≤ _
      calc _ ≤ _ + _ := add_le_add hLsum hRsum
        _ = ‖θ₁ - thetaStar S‖ ^ 2 * Sn m ω := by simp only [Sn]; ring
    have hSn_bdd : BddP Pm (fun m ω => Sn m ω / (nSeq m : ℝ)) := by
      have hintL2 : Integrable (fun w : ΞL × EK => (1 + ‖FL.g w.1 0‖ + ‖w.2‖) ^ 2) (PL.prod (stdGauss K)) :=
        integrable_RL_pow FL PL hg6L (m := 2) (by norm_num)
      have hintR2 : Integrable (fun w : ΞR × EK => (1 + ‖FR.g w.1 0‖ + ‖w.2‖) ^ 2) (PR.prod (stdGauss K)) :=
        integrable_RL_pow FR PR hg6R (m := 2) (by norm_num)
      set ML := ∫ w : ΞL × EK, (1 + ‖FL.g w.1 0‖ + ‖w.2‖) ^ 2 ∂(PL.prod (stdGauss K))
      set MR := ∫ w : ΞR × EK, (1 + ‖FR.g w.1 0‖ + ‖w.2‖) ^ 2 ∂(PR.prod (stdGauss K))
      refine BddP.of_integral (M := C₁L ^ 2 * ML + Q.α⁻¹ * C₁R ^ 2 * MR) (fun m => ?_) (fun m => ?_)
      · have hL_int : ∀ i : Fin (nSeq m),
            Integrable (fun ω : GordonΩ ΞL ΞR K (nSeq m) (pSeq m) =>
              (1 + ‖FL.g (ω.1 i).1 0‖ + ‖(ω.1 i).2‖) ^ 2) (Pm m) := fun i =>
          (mp_gordonL PL PR (nSeq m) (pSeq m) i).integrable_comp_of_integrable hintL2
        have hR_int : ∀ j : Fin (pSeq m),
            Integrable (fun ω : GordonΩ ΞL ΞR K (nSeq m) (pSeq m) =>
              (1 + ‖FR.g (ω.2 j).1 0‖ + ‖(ω.2 j).2‖) ^ 2) (Pm m) := fun j =>
          (mp_gordonR PL PR (nSeq m) (pSeq m) j).integrable_comp_of_integrable hintR2
        exact (((integrable_finsetSum _ fun i _ => hL_int i).const_mul (C₁L ^ 2)).add
          ((integrable_finsetSum _ fun j _ => hR_int j).const_mul (C₁R ^ 2))).div_const _
      · have hnon : ∀ ω, 0 ≤ Sn m ω / (nSeq m : ℝ) := fun ω =>
          div_nonneg (add_nonneg (mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
            (mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _))) (Nat.cast_nonneg _)
        simp_rw [abs_of_nonneg (hnon _)]
        have hL_int : ∀ i : Fin (nSeq m),
            Integrable (fun ω : GordonΩ ΞL ΞR K (nSeq m) (pSeq m) =>
              (1 + ‖FL.g (ω.1 i).1 0‖ + ‖(ω.1 i).2‖) ^ 2) (Pm m) := fun i =>
          (mp_gordonL PL PR (nSeq m) (pSeq m) i).integrable_comp_of_integrable hintL2
        have hR_int : ∀ j : Fin (pSeq m),
            Integrable (fun ω : GordonΩ ΞL ΞR K (nSeq m) (pSeq m) =>
              (1 + ‖FR.g (ω.2 j).1 0‖ + ‖(ω.2 j).2‖) ^ 2) (Pm m) := fun j =>
          (mp_gordonR PL PR (nSeq m) (pSeq m) j).integrable_comp_of_integrable hintR2
        have hL_val : ∀ i : Fin (nSeq m),
            ∫ ω, (1 + ‖FL.g (ω.1 i).1 0‖ + ‖(ω.1 i).2‖) ^ 2 ∂(Pm m) = ML := fun i =>
          integral_gordonL PL PR (nSeq m) (pSeq m) i hintL2.aestronglyMeasurable
        have hR_val : ∀ j : Fin (pSeq m),
            ∫ ω, (1 + ‖FR.g (ω.2 j).1 0‖ + ‖(ω.2 j).2‖) ^ 2 ∂(Pm m) = MR := fun j =>
          integral_gordonR PL PR (nSeq m) (pSeq m) j hintR2.aestronglyMeasurable
        rw [integral_div, integral_add
          ((integrable_finsetSum _ fun i _ => hL_int i).const_mul _)
          ((integrable_finsetSum _ fun j _ => hR_int j).const_mul _),
          MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
          integral_finsetSum _ fun i _ => hL_int i, integral_finsetSum _ fun j _ => hR_int j]
        simp_rw [hL_val, hR_val, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
        by_cases hnm : nSeq m = 0
        · rw [hnm, Nat.cast_zero, div_zero]
          have hML : 0 ≤ ML := integral_nonneg fun _ => sq_nonneg _
          have hMR : 0 ≤ MR := integral_nonneg fun _ => sq_nonneg _
          have hα0 : 0 ≤ Q.α⁻¹ := inv_nonneg.2 Q.hα.le
          positivity
        · have hn_pos : (0 : ℝ) < nSeq m := Nat.cast_pos.2 (Nat.pos_of_ne_zero hnm)
          have hdiv : (C₁L ^ 2 * ((nSeq m : ℝ) * ML) + C₁R ^ 2 * ((pSeq m : ℝ) * MR)) / (nSeq m : ℝ) =
              C₁L ^ 2 * ML + Q.α⁻¹ * C₁R ^ 2 * MR := by
            have hp_eq : (pSeq m : ℝ) = Q.α⁻¹ * (nSeq m : ℝ) := by
              rw [hnp m, inv_mul_cancel_left₀ Q.hα.ne']
            rw [hp_eq]; field_simp
          rw [hdiv]
    have hmul := (hθ_rate.mul hθ_rate).mul hSn_bdd
    refine hmul.of_le ((hn_lim.eventually (Filter.eventually_ge_atTop 1)).mono fun m hm ω => ?_)
    have hn' : (0 : ℝ) < nSeq m := by exact_mod_cast hm
    have e : √(nSeq m : ℝ) * ‖thetaSel Q.α FL FR (thetaStar S) r (nSeq m) (pSeq m) ω - thetaStar S‖ *
        (√(nSeq m : ℝ) * ‖thetaSel Q.α FL FR (thetaStar S) r (nSeq m) (pSeq m) ω - thetaStar S‖) *
        (Sn m ω / (nSeq m : ℝ)) =
        ‖thetaSel Q.α FL FR (thetaStar S) r (nSeq m) (pSeq m) ω - thetaStar S‖ ^ 2 * Sn m ω := by
      have hsq : √(nSeq m : ℝ) * √(nSeq m : ℝ) = (nSeq m : ℝ) := Real.mul_self_sqrt hn'.le
      calc _ = (√(nSeq m : ℝ) * √(nSeq m : ℝ)) *
              (‖thetaSel Q.α FL FR (thetaStar S) r (nSeq m) (pSeq m) ω - thetaStar S‖ ^ 2 * Sn m ω) /
              (nSeq m : ℝ) := by ring
        _ = _ := by rw [hsq, mul_div_cancel_left₀ _ hn'.ne']
    exact (hD_le m ω _ (closedBall_subset_closedBall hrr₀ (thetaSel_mem hr (nSeq m) (pSeq m) ω))).trans
      (by rw [e]; exact le_abs_self _)
  refine ⟨r, hr, hrr₀, ?_, hθ_rate, hsq_bdd, ?_⟩
  · -- Part 1: reduction to unique stationary point `x°` of `Ω_aux`
    have hsub : closedBall (thetaStar S) r ⊆ ball (thetaStar S) (2 * r₀) := fun θ hθ => by
      rw [mem_closedBall] at hθ; rw [mem_ball]; linarith
    have hp_lim : Tendsto pSeq atTop atTop := by
      rw [Filter.tendsto_atTop_atTop] at hn_lim ⊢
      intro b
      obtain ⟨N, hN⟩ := hn_lim (Nat.ceil (Q.α * b))
      refine ⟨N, fun m hm => ?_⟩
      have h1 : Q.α * b ≤ (nSeq m : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hN m hm)
      rw [hnp m] at h1
      exact_mod_cast le_of_mul_le_mul_left h1 Q.hα
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds huniq_lim
      (Eventually.of_forall fun _ => measureReal_nonneg) ?_
    filter_upwards [hn_lim.eventually (Filter.eventually_gt_atTop 0),
      hp_lim.eventually (Filter.eventually_gt_atTop 0)] with m hnm hpm
    refine measureReal_mono fun ω hω => ?_
    show ¬ ∃! θ, θ ∈ closedBall (thetaStar S) r ∧
      ThetaN Q.α FL FR (nSeq m) (pSeq m) ω θ = θ
    intro hgood
    rcases hω with hnot | hfail
    · exact hnot hgood
    · apply hfail
      have hαeq : Q.α = (Fintype.card (Fin (nSeq m)) : ℝ) / (Fintype.card (Fin (pSeq m)) : ℝ) := by
        simp only [Fintype.card_fin]
        have hp0 : (pSeq m : ℝ) ≠ 0 := by positivity
        rw [hnp m]; field_simp
      have hn0 : 0 < (Fintype.card (Fin (nSeq m)) : ℝ) := by simp; exact hnm
      have hp0 : 0 < (Fintype.card (Fin (pSeq m)) : ℝ) := by simp; exact hpm
      classical
      set Ucol : Set (Collective K) := ColSpace.toCol '' closedBall (thetaStar S) r
      -- Build `Lsol`, `Rsol` on `Collective K` by inverting `ColSpace.toCol` via `Classical.choose`
      let invCol : Collective K → ColSpace K := fun θc =>
        if h : ∃ θ ∈ closedBall (thetaStar S) r, θ.toCol = θc then h.choose else thetaStar S
      have hinv_eq : ∀ θ ∈ closedBall (thetaStar S) r, invCol θ.toCol = θ := fun θ hθ => by
        have hex : ∃ θ' ∈ closedBall (thetaStar S) r, θ'.toCol = θ.toCol := ⟨θ, hθ, rfl⟩
        unfold invCol; rw [dite_eq_left hex]
        exact toCol_injective hex.choose_spec.2
      have hinv_mem : ∀ θc ∈ Ucol, invCol θc ∈ closedBall (thetaStar S) r ∧ (invCol θc).toCol = θc := by
        rintro θc ⟨θ, hθ, rfl⟩
        rw [hinv_eq θ hθ]; exact ⟨hθ, rfl⟩
      have hUL : ∀ θc ∈ Ucol, θc.ΓL.PosDef := by
        rintro θc ⟨θ, hθ, rfl⟩; exact (hball θ (hsub hθ)).1
      have hUR : ∀ θc ∈ Ucol, θc.ΓR.PosDef := by
        rintro θc ⟨θ, hθ, rfl⟩; exact (hball θ (hsub hθ)).2.1
      have hred := gordon_reduction hαeq hn0 hp0
        (gMatN (nSeq m) (pSeq m) ω) (hMatN (nSeq m) (pSeq m) ω)
        (fun i ℓ => hfL (ω.1 i).1 ℓ) (fun j ρ => hfR (ω.2 j).1 ρ)
        Ucol hUL hUR
        (fun θc => LsolN Q.α FL (nSeq m) (pSeq m) ω (invCol θc))
        (fun θc => RsolN Q.α FR (nSeq m) (pSeq m) ω (invCol θc))
        (fun θc hθc i => by
          obtain ⟨hm1, hm2⟩ := hinv_mem θc hθc
          have hpos : (invCol θc).toCol.ΓL.PosDef := by rw [hm2]; exact hUL θc hθc
          have hgr := (rowGradL_eq_zero_iff_rowFieldL Q.α FL (nSeq m) (pSeq m) ω (invCol θc) hpos i
            (LsolN Q.α FL (nSeq m) (pSeq m) ω (invCol θc) i)).2
            (rowSolL_spec S H (hball _ (hsub hm1)).2.2.1 (ω.1 i).1 (ω.1 i).2).1
          convert hgr using 2; exact hm2.symm)
        (fun θc hθc j => by
          obtain ⟨hm1, hm2⟩ := hinv_mem θc hθc
          have hpos : (invCol θc).toCol.ΓR.PosDef := by rw [hm2]; exact hUR θc hθc
          have hgr := (rowGradR_eq_zero_iff_rowFieldR Q.α FR (nSeq m) (pSeq m) ω (invCol θc) hpos j
            (RsolN Q.α FR (nSeq m) (pSeq m) ω (invCol θc) j)).2
            (rowSolR_spec S H (hball _ (hsub hm1)).2.2.2 (ω.2 j).1 (ω.2 j).2).1
          convert hgr using 2; exact hm2.symm)
        (fun θc hθc i ℓ hℓ => by
          obtain ⟨hm1, hm2⟩ := hinv_mem θc hθc
          have hpos : (invCol θc).toCol.ΓL.PosDef := by rw [hm2]; exact hUL θc hθc
          have hℓ' : rowGradL Q.α (hMatN (nSeq m) (pSeq m) ω)
              (fun i' v => WithLp.ofLp (FL.g (ω.1 i').1 (WithLp.toLp 2 v)))
              (invCol θc).toCol hpos i ℓ = 0 := by
            convert hℓ using 2
          have hf0 := (rowGradL_eq_zero_iff_rowFieldL Q.α FL (nSeq m) (pSeq m) ω (invCol θc) hpos i ℓ).1 hℓ'
          have hu := (rowSolL_spec S H (hball _ (hsub hm1)).2.2.1 (ω.1 i).1 (ω.1 i).2).2.1 _ hf0
          exact congrArg WithLp.ofLp hu)
        (fun θc hθc j ρ hρ => by
          obtain ⟨hm1, hm2⟩ := hinv_mem θc hθc
          have hpos : (invCol θc).toCol.ΓR.PosDef := by rw [hm2]; exact hUR θc hθc
          have hρ' : rowGradR Q.α (gMatN (nSeq m) (pSeq m) ω)
              (fun j' v => WithLp.ofLp (FR.g (ω.2 j').1 (WithLp.toLp 2 v)))
              (invCol θc).toCol hpos j ρ = 0 := by
            convert hρ using 2
          have hf0 := (rowGradR_eq_zero_iff_rowFieldR Q.α FR (nSeq m) (pSeq m) ω (invCol θc) hpos j ρ).1 hρ'
          have hu := (rowSolR_spec S H (hball _ (hsub hm1)).2.2.2 (ω.2 j).1 (ω.2 j).2).2.1 _ hf0
          exact congrArg WithLp.ofLp hu)
      obtain ⟨θ₀, ⟨hθ₀m, hθ₀f⟩, hθ₀u⟩ := hgood
      have hex : ∃ θ ∈ closedBall (thetaStar S) r, ThetaN Q.α FL FR (nSeq m) (pSeq m) ω θ = θ :=
        ⟨θ₀, hθ₀m, hθ₀f⟩
      have hsel_eq : thetaSel Q.α FL FR (thetaStar S) r (nSeq m) (pSeq m) ω = θ₀ := by
        unfold thetaSel; rw [dite_eq_left hex]
        exact hθ₀u hex.choose hex.choose_spec
      have hfix_col : theta (gMatN (nSeq m) (pSeq m) ω) (hMatN (nSeq m) (pSeq m) ω)
          (LsolN Q.α FL (nSeq m) (pSeq m) ω (invCol θ₀.toCol))
          (RsolN Q.α FR (nSeq m) (pSeq m) ω (invCol θ₀.toCol)) = θ₀.toCol := by
        rw [hinv_eq θ₀ hθ₀m, ← toCol_ThetaN_eq_theta, hθ₀f]
      have hstat := hred.2 θ₀.toCol ⟨θ₀, hθ₀m, rfl⟩ hfix_col
      rw [hinv_eq θ₀ hθ₀m] at hstat
      refine ⟨by rw [hsel_eq]; exact hstat.1, by rw [hsel_eq]; exact hstat.2, ?_⟩
      rintro ⟨L, R⟩ hmem hgrad
      have hiff := (hred.1 L R hmem).1 hgrad
      obtain ⟨θ', hθ'm, hθ'c⟩ := hmem
      have hinv' : invCol (theta (gMatN (nSeq m) (pSeq m) ω) (hMatN (nSeq m) (pSeq m) ω) L R) = θ' := by
        rw [← hθ'c]; exact hinv_eq θ' hθ'm
      have hfix' : ThetaN Q.α FL FR (nSeq m) (pSeq m) ω θ' = θ' := by
        apply toCol_injective
        rw [toCol_ThetaN_eq_theta, hθ'c, ← hinv']
        exact hiff.1.symm
      have heq' : θ' = θ₀ := hθ₀u θ' ⟨hθ'm, hfix'⟩
      have hL_eq : L = LsolN Q.α FL (nSeq m) (pSeq m) ω θ₀ := by
        rw [hiff.2.1, hinv', heq']
      have hR_eq : R = RsolN Q.α FR (nSeq m) (pSeq m) ω θ₀ := by
        rw [hiff.2.2, hinv', heq']
      exact Prod.ext (by rw [hsel_eq]; exact hL_eq) (by rw [hsel_eq]; exact hR_eq)
  · -- Part 3: `‖x° - x₀‖_F = O_p(1)` from `‖x° - x₀‖_F² = O_p(1)` via `√a ≤ 1 + a`
    have h1 := (BddP.const (P := Pm) (1 : ℝ)).add hsq_bdd
    refine h1.of_le (Eventually.of_forall fun m ω => ?_)
    set a := frobDistSq
      (LsolN Q.α FL (nSeq m) (pSeq m) ω (thetaSel Q.α FL FR (thetaStar S) r (nSeq m) (pSeq m) ω),
       RsolN Q.α FR (nSeq m) (pSeq m) ω (thetaSel Q.α FL FR (thetaStar S) r (nSeq m) (pSeq m) ω))
      (LsolN Q.α FL (nSeq m) (pSeq m) ω (thetaStar S),
       RsolN Q.α FR (nSeq m) (pSeq m) ω (thetaStar S))
    have ha : 0 ≤ a := frobDistSq_nonneg _ _
    rw [abs_of_nonneg (Real.sqrt_nonneg a), abs_of_nonneg (by linarith)]
    have hsq : (Real.sqrt a) ^ 2 ≤ (1 + a) ^ 2 := by
      rw [Real.sq_sqrt ha]; nlinarith
    exact le_of_sq_le_sq hsq (by linarith)

end Main

end FrozenCGMT.Gauss
