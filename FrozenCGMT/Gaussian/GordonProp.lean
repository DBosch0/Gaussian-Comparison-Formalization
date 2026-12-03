/-
Paper I, Section 9 (`sec:gordon`), `prop:gordon` (Gordon form):
under (A1)–(A3), `Q_L, Q_R ≻ 0`, and `(C_∞)` (`I - DΘ_∞(θ*)` invertible):
1. Step 1 (ULLN): `sup_{θ ∈ B̄(θ*, r₀)} ‖DΘ_n(θ) - DΘ_∞(θ)‖ → 0` in probability, and
   `√n ‖Θ_n(θ*) - θ*‖ = O_p(1)`.
2. Step 2 (Collective fixed point): there is `U' = B̄(θ*, r) ⊆ B̄(θ*, r₀)` such that w.p. → 1,
   `Θ_n` has a unique fixed point `θ_n ∈ U'`, with `√n ‖θ_n - θ*‖ = O_p(1)`.
3. Step 3 (Stationary point): w.p. → 1, `x° = x(θ_n)` is the unique stationary point of `Ω_aux`
   with `θ(x°) ∈ U'`, and `‖x° - x_0‖_F = O_p(1)`.
4. Step 4 (Value expansion): `|Ω_aux(x_0) - Ω_aux(x°)| = O_p(1)` and
   `Ω_aux(x°) = V(0) + n c_⋆ + O_p(√n)`.
-/
import FrozenCGMT.Gaussian.GordonRow
import FrozenCGMT.Gaussian.GordonSteps

open Matrix Finset Filter Topology Metric MeasureTheory ProbabilityTheory RealInnerProductSpace
open scoped MatrixOrder NNReal ENNReal

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace FrozenCGMT.Gauss

/-! ### Section 1: Finite-dimensional ULLN, `O_p(n^{-1/2})`, and Gaussian moments -/

section Tools

/-- Every polynomial power `‖z‖^q` is integrable under `multivariateGaussian 0 Sg`. -/
lemma integrable_norm_pow_gauss {K : Type*} [Fintype K] [DecidableEq K]
    (Sg : Matrix K K ℝ) (q : ℕ) :
    Integrable (fun z : EuclideanSpace ℝ K => ‖z‖ ^ q) (multivariateGaussian 0 Sg) := by
  by_cases hq : q = 0
  · subst hq; simp
  · have hq0 : (q : ℝ≥0∞) ≠ 0 := by exact_mod_cast hq
    have hm : MemLp (id : EuclideanSpace ℝ K → EuclideanSpace ℝ K) (q : ℝ≥0)
        (multivariateGaussian 0 Sg) :=
      IsGaussian.memLp_id (multivariateGaussian 0 Sg) (q : ℝ≥0) ENNReal.coe_ne_top
    have hint := hm.integrable_norm_rpow hq0 ENNReal.coe_ne_top
    simpa [Real.rpow_natCast] using hint

/-- `MemLp (fun z => ‖z‖ ^ q) 2` under `multivariateGaussian 0 Sg`. -/
lemma memLp_norm_pow_gauss {K : Type*} [Fintype K] [DecidableEq K]
    (Sg : Matrix K K ℝ) (q : ℕ) :
    MemLp (fun z : EuclideanSpace ℝ K => ‖z‖ ^ q) 2 (multivariateGaussian 0 Sg) := by
  have hm : AEStronglyMeasurable (fun z : EuclideanSpace ℝ K => ‖z‖ ^ q) (multivariateGaussian 0 Sg) :=
    (continuous_norm.pow q).aestronglyMeasurable
  rw [memLp_two_iff_integrable_sq_norm hm]
  have heq : (fun z : EuclideanSpace ℝ K => ‖‖z‖ ^ q‖ ^ 2) = fun z => ‖z‖ ^ (2 * q) := by
    ext z
    rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (norm_nonneg _) _), ← pow_mul, mul_comm]
  rw [heq]
  exact integrable_norm_pow_gauss Sg (2 * q)

private lemma exists_fin_coord_bound {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] :
    ∃ (d : ℕ) (coord : Fin d → F →L[ℝ] ℝ) (C : ℝ), 0 < C ∧
      ∀ v : F, ‖v‖ ≤ C * ∑ r : Fin d, |coord r v| := by
  let b := Module.finBasis ℝ F
  let d := Module.finrank ℝ F
  let coord : Fin d → F →L[ℝ] ℝ := fun r => (b.coord r).toContinuousLinearMap
  set C := 1 + ∑ r : Fin d, ‖b r‖
  refine ⟨d, coord, C, by positivity, fun v => ?_⟩
  have hv : v = ∑ r : Fin d, coord r v • b r := by
    simp [coord]
  calc ‖v‖ = ‖∑ r : Fin d, coord r v • b r‖ := by rw [← hv]
    _ ≤ ∑ r : Fin d, ‖coord r v • b r‖ := norm_sum_le _ _
    _ = ∑ r : Fin d, |coord r v| * ‖b r‖ := Finset.sum_congr rfl fun r _ => by rw [norm_smul, Real.norm_eq_abs]
    _ ≤ ∑ r : Fin d, |coord r v| * C := Finset.sum_le_sum fun r _ =>
        mul_le_mul_of_nonneg_left (by
          have : ‖b r‖ ≤ ∑ r' : Fin d, ‖b r'‖ :=
            Finset.single_le_sum (fun r' _ => norm_nonneg _) (Finset.mem_univ r)
          linarith) (abs_nonneg _)
    _ = C * ∑ r : Fin d, |coord r v| := by rw [← Finset.sum_mul, mul_comm]

/-- **ULLN in a finite-dimensional real normed space `F`**:
coordinatewise application of `ulln` from `GordonForm.lean` along a basis of `F`. -/
theorem ulln_fin {Θ Ξ F : Type*} [PseudoMetricSpace Θ] [MeasurableSpace Ξ]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (P : Measure Ξ) [IsProbabilityMeasure P]
    {K : Set Θ} (hK : IsCompact K)
    {φ : Θ → Ξ → F} {Lip : Ξ → ℝ}
    (hφ : ∀ θ, MemLp (φ θ) 2 P) (hL : MemLp Lip 2 P) (hL0 : ∀ ξ, 0 ≤ Lip ξ)
    (hLip : ∀ θ ∈ K, ∀ θ' ∈ K, ∀ ξ, ‖φ θ ξ - φ θ' ξ‖ ≤ Lip ξ * dist θ θ')
    (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n : ℕ => (Measure.pi fun _ : Fin n => P).real
      {ξ | ∃ θ ∈ K, ε < ‖(n : ℝ)⁻¹ • ∑ i, φ θ (ξ i) - ∫ x, φ θ x ∂P‖}) atTop (𝓝 0) := by
  obtain ⟨d, coord, C, hC, hC_le⟩ := exists_fin_coord_bound (F := F)
  by_cases hd : d = 0
  · subst hd
    have hzero : ∀ v : F, ‖v‖ = 0 := fun v => le_antisymm (by simpa using hC_le v) (norm_nonneg v)
    have hsub : ∀ n, {ξ : Fin n → Ξ | ∃ θ ∈ K, ε < ‖(n : ℝ)⁻¹ • ∑ i, φ θ (ξ i) - ∫ x, φ θ x ∂P‖} = ∅ := by
      intro n; ext ξ; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and, not_lt]
      intro θ _; rw [hzero _]; exact hε.le
    simp [hsub]
  have hd_pos : 0 < d := Nat.pos_of_ne_zero hd
  set δ := ε / (C * (d : ℝ))
  have hδ : 0 < δ := by positivity
  have hcoord : ∀ r : Fin d,
      Tendsto (fun n : ℕ => (Measure.pi fun _ : Fin n => P).real
        {ξ | ∃ θ : K, δ < |(n : ℝ)⁻¹ * ∑ i, coord r (φ θ.1 (ξ i)) - ∫ x, coord r (φ θ.1 x) ∂P|})
        atTop (𝓝 0) := fun r => by
    have h1 := ulln P (isCompact_iff_isCompact_univ.1 hK)
      (F := fun (θ : K) (ξ : Ξ) => coord r (φ θ.1 ξ))
      (Lip := fun ξ => ‖coord r‖ * Lip ξ)
      (fun θ => (coord r).comp_memLp' (hφ θ.1))
      (hL.const_mul ‖coord r‖)
      (fun ξ => mul_nonneg (norm_nonneg _) (hL0 ξ))
      (fun θ θ' ξ => by
        rw [← map_sub, ← Real.norm_eq_abs]
        calc ‖coord r (φ θ.1 ξ - φ θ'.1 ξ)‖ ≤ ‖coord r‖ * ‖φ θ.1 ξ - φ θ'.1 ξ‖ := (coord r).le_opNorm _
          _ ≤ ‖coord r‖ * (Lip ξ * dist θ.1 θ'.1) :=
              mul_le_mul_of_nonneg_left (hLip θ.1 θ.2 θ'.1 θ'.2 ξ) (norm_nonneg _)
          _ = ‖coord r‖ * Lip ξ * dist θ θ' := by rw [Subtype.dist_eq]; ring)
      δ hδ
    simpa only [Set.mem_univ, true_and] using h1
  have hsum_lim : Tendsto (fun n : ℕ => ∑ r : Fin d, (Measure.pi fun _ : Fin n => P).real
      {ξ | ∃ θ : K, δ < |(n : ℝ)⁻¹ * ∑ i, coord r (φ θ.1 (ξ i)) - ∫ x, coord r (φ θ.1 x) ∂P|})
      atTop (𝓝 0) := by
    simpa using tendsto_finsetSum (Finset.univ : Finset (Fin d)) fun r _ => hcoord r
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum_lim
    (Eventually.of_forall fun _ => measureReal_nonneg) (Eventually.of_forall fun n => ?_)
  have hsub : {ξ : Fin n → Ξ | ∃ θ ∈ K, ε < ‖(n : ℝ)⁻¹ • ∑ i, φ θ (ξ i) - ∫ x, φ θ x ∂P‖} ⊆
      ⋃ r : Fin d, {ξ | ∃ θ : K, δ < |(n : ℝ)⁻¹ * ∑ i, coord r (φ θ.1 (ξ i)) - ∫ x, coord r (φ θ.1 x) ∂P|} := by
    rintro ξ ⟨θ, hθ, hlt⟩
    by_contra hno
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_lt] at hno
    have hv := hC_le ((n : ℝ)⁻¹ • ∑ i, φ θ (ξ i) - ∫ x, φ θ x ∂P)
    have hcr : ∀ r : Fin d, |coord r ((n : ℝ)⁻¹ • ∑ i, φ θ (ξ i) - ∫ x, φ θ x ∂P)| ≤ δ := fun r => by
      have hint : Integrable (φ θ) P := (hφ θ).integrable one_le_two
      have heq : coord r ((n : ℝ)⁻¹ • ∑ i, φ θ (ξ i) - ∫ x, φ θ x ∂P) =
          (n : ℝ)⁻¹ * ∑ i, coord r (φ θ (ξ i)) - ∫ x, coord r (φ θ x) ∂P := by
        rw [map_sub, map_smul, map_sum, smul_eq_mul, ContinuousLinearMap.integral_comp_comm _ hint]
      rw [heq]
      exact hno r ⟨θ, hθ⟩
    have hsum : ∑ r : Fin d, |coord r ((n : ℝ)⁻¹ • ∑ i, φ θ (ξ i) - ∫ x, φ θ x ∂P)| ≤ (d : ℝ) * δ := by
      calc ∑ r : Fin d, _ ≤ ∑ _r : Fin d, δ := Finset.sum_le_sum fun r _ => hcr r
        _ = (d : ℝ) * δ := by simp
    have hbd : ‖(n : ℝ)⁻¹ • ∑ i, φ θ (ξ i) - ∫ x, φ θ x ∂P‖ ≤ ε := by
      calc _ ≤ C * ((d : ℝ) * δ) := hv.trans (mul_le_mul_of_nonneg_left hsum hC.le)
        _ = ε := by simp only [δ]; field_simp
    linarith
  exact (measureReal_mono hsub).trans (measureReal_iUnion_fintype_le _)

/-- **`O_p(n^{-1/2})` for i.i.d. averages in a finite-dimensional real normed space `F`**. -/
theorem op_sqrt_fin {Ξ F : Type*} [MeasurableSpace Ξ]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (P : Measure Ξ) [IsProbabilityMeasure P] {Y : Ξ → F} (hY : MemLp Y 2 P) :
    ∀ ε > 0, ∃ C > 0, ∀ n : ℕ, 0 < n →
      (Measure.pi fun _ : Fin n => P).real
        {ξ | C < √n * ‖(n : ℝ)⁻¹ • ∑ i, Y (ξ i) - ∫ x, Y x ∂P‖} ≤ ε := by
  obtain ⟨d, coord, C₀, hC₀, hC₀_le⟩ := exists_fin_coord_bound (F := F)
  intro ε hε
  by_cases hd : d = 0
  · subst hd
    have hzero : ∀ v : F, ‖v‖ = 0 := fun v => le_antisymm (by simpa using hC₀_le v) (norm_nonneg v)
    refine ⟨1, one_pos, fun n _ => ?_⟩
    have hempty : {ξ : Fin n → Ξ | (1 : ℝ) < √n * ‖(n : ℝ)⁻¹ • ∑ i, Y (ξ i) - ∫ x, Y x ∂P‖} = ∅ := by
      ext ξ; simp [hzero _]
    rw [hempty, measureReal_empty]; exact hε.le
  have hd_pos : 0 < d := Nat.pos_of_ne_zero hd
  set V := ∑ r : Fin d, variance (fun x => coord r (Y x)) P
  have hV : 0 ≤ V := Finset.sum_nonneg fun r _ => variance_nonneg _ _
  set t := Real.sqrt ((V + 1) / ε)
  have ht : 0 < t := Real.sqrt_pos.2 (by positivity)
  set C := C₀ * (d : ℝ) * t
  refine ⟨C, by positivity, fun n hn => ?_⟩
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hsn : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn'
  have hsub : {ξ : Fin n → Ξ | C < √n * ‖(n : ℝ)⁻¹ • ∑ i, Y (ξ i) - ∫ x, Y x ∂P‖} ⊆
      ⋃ r : Fin d, {ξ | t / √n ≤ |(n : ℝ)⁻¹ * ∑ i, coord r (Y (ξ i)) - ∫ x, coord r (Y x) ∂P|} := by
    rintro ξ hlt
    by_contra hno
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_le] at hno
    have hv := hC₀_le ((n : ℝ)⁻¹ • ∑ i, Y (ξ i) - ∫ x, Y x ∂P)
    have hcr : ∀ r : Fin d, |coord r ((n : ℝ)⁻¹ • ∑ i, Y (ξ i) - ∫ x, Y x ∂P)| ≤ t / √n := fun r => by
      have hint : Integrable Y P := hY.integrable one_le_two
      have heq : coord r ((n : ℝ)⁻¹ • ∑ i, Y (ξ i) - ∫ x, Y x ∂P) =
          (n : ℝ)⁻¹ * ∑ i, coord r (Y (ξ i)) - ∫ x, coord r (Y x) ∂P := by
        rw [map_sub, map_smul, map_sum, smul_eq_mul, ContinuousLinearMap.integral_comp_comm _ hint]
      rw [heq]; exact (hno r).le
    have hsum : ∑ r : Fin d, |coord r ((n : ℝ)⁻¹ • ∑ i, Y (ξ i) - ∫ x, Y x ∂P)| ≤ (d : ℝ) * (t / √n) := by
      calc _ ≤ ∑ _r : Fin d, t / √n := Finset.sum_le_sum fun r _ => hcr r
        _ = (d : ℝ) * (t / √n) := by simp
    have hbd : √n * ‖(n : ℝ)⁻¹ • ∑ i, Y (ξ i) - ∫ x, Y x ∂P‖ ≤ C := by
      calc √n * ‖(n : ℝ)⁻¹ • ∑ i, Y (ξ i) - ∫ x, Y x ∂P‖
          ≤ √n * (C₀ * ((d : ℝ) * (t / √n))) :=
            mul_le_mul_of_nonneg_left (hv.trans (mul_le_mul_of_nonneg_left hsum hC₀.le)) hsn.le
        _ = C := by simp only [C]; field_simp
    have hlt' : C < √n * ‖(n : ℝ)⁻¹ • ∑ i, Y (ξ i) - ∫ x, Y x ∂P‖ := hlt
    linarith
  calc (Measure.pi fun _ : Fin n => P).real _
      ≤ ∑ r : Fin d, (Measure.pi fun _ : Fin n => P).real
          {ξ | t / √n ≤ |(n : ℝ)⁻¹ * ∑ i, coord r (Y (ξ i)) - ∫ x, coord r (Y x) ∂P|} :=
        (measureReal_mono hsub).trans (measureReal_iUnion_fintype_le _)
    _ ≤ ∑ r : Fin d, variance (fun x => coord r (Y x)) P / (n * (t / √n) ^ 2) :=
        Finset.sum_le_sum fun r _ => lln_real P ((coord r).comp_memLp' hY) hn (by positivity)
    _ = V / t ^ 2 := by
        rw [← Finset.sum_div]
        have hden : (n : ℝ) * (t / √n) ^ 2 = t ^ 2 := by
          rw [div_pow, Real.sq_sqrt hn'.le]; field_simp
        rw [hden]
    _ ≤ ε := by
        have ht2 : t ^ 2 = (V + 1) / ε := Real.sq_sqrt (by positivity)
        rw [ht2, div_div_eq_mul_div, div_le_iff₀ (by positivity)]
        nlinarith

end Tools

/-! ### Section 2: Single-row collective maps `φ_L, φ_R`, `Θ_n`, `Θ_∞`, and derivatives -/

section CollectiveMaps

open FrozenCGMT.Bridge

variable {ι₀ κ₀ K : Type*} [Fintype ι₀] [Fintype κ₀] [Fintype K]
  [DecidableEq ι₀] [DecidableEq κ₀] [DecidableEq K]
  {ΞL ΞR : Type*} [TopologicalSpace ΞL] [TopologicalSpace ΞR] [MeasurableSpace ΞL]
  [MeasurableSpace ΞR] [OpensMeasurableSpace ΞL] [OpensMeasurableSpace ΞR]
  [SecondCountableTopology ΞL] [SecondCountableTopology ΞR]

local notation "EK" => EuclideanSpace ℝ K

/-- Outer product `(u, v) ↦ u vᵀ` as a continuous bilinear map `EK →L[ℝ] EK →L[ℝ] (K → K → ℝ)`. -/
noncomputable def outerCLM : EK →L[ℝ] EK →L[ℝ] (K → K → ℝ) :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℝ (fun (u v : EK) (a b : K) => u a * v b)
      (fun u₁ u₂ v => by ext a b; simp [add_mul])
      (fun c u v => by ext a b; simp [mul_assoc])
      (fun u v₁ v₂ => by ext a b; simp [mul_add])
      (fun c u v => by ext a b; simp [mul_left_comm]))
    1
    (fun u v => by
      rw [one_mul, pi_norm_le_iff_of_nonneg (by positivity)]
      intro a
      rw [pi_norm_le_iff_of_nonneg (by positivity)]
      intro b
      show |u a * v b| ≤ ‖u‖ * ‖v‖
      rw [abs_mul]
      exact mul_le_mul (PiLp.norm_apply_le u a) (PiLp.norm_apply_le v b) (abs_nonneg _) (norm_nonneg _))

/-- Symmetric outer product `u ↦ u uᵀ` into `SymMat K` via `outerCLM`. -/
noncomputable def symOuter (u : EK) : SymMat K :=
  ⟨outerCLM u u, by
    ext a b
    change u b * u a = u a * u b
    ring⟩

/-- Derivative of `symOuter` at `u`: `du ↦ du uᵀ + u duᵀ`. -/
noncomputable def dSymOuter (u : EK) : EK →L[ℝ] SymMat K :=
  LinearMap.toContinuousLinearMap
    { toFun := fun du => ⟨outerCLM du u + outerCLM u du, by
        ext a b
        change du b * u a + u b * du a = du a * u b + u a * du b
        ring⟩
      map_add' := fun d₁ d₂ => by
        apply Subtype.ext; ext a b
        change (d₁ a + d₂ a) * u b + u a * (d₁ b + d₂ b) =
          (d₁ a * u b + u a * d₁ b) + (d₂ a * u b + u a * d₂ b)
        ring
      map_smul' := fun c d => by
        apply Subtype.ext; ext a b
        change (c * d a) * u b + u a * (c * d b) = c * (d a * u b + u a * d b)
        ring }

lemma hasFDerivAt_symOuter (u : EK) : HasFDerivAt (symOuter (K := K)) (dSymOuter u) u := by
  have h1 := (outerCLM (K := K)).isBoundedBilinearMap.hasFDerivAt (u, u)
  have h2 := HasFDerivAt.comp (g := fun x : EK × EK => outerCLM x.1 x.2)
    (f := fun x : EK => (x, x)) u h1 ((hasFDerivAt_id u).prodMk (hasFDerivAt_id u))
  have hder : ((outerCLM (K := K)).isBoundedBilinearMap.deriv (u, u)).comp
      ((ContinuousLinearMap.id ℝ EK).prod (ContinuousLinearMap.id ℝ EK)) =
      (SymMat K).subtypeL.comp (dSymOuter u) := by
    ext du a b
    simp [dSymOuter, outerCLM, add_comm]
  rw [hder] at h2
  rw [hasFDerivAt_iff_isLittleO] at h2 ⊢
  exact h2

lemma norm_outerCLM_le (u v : EK) : ‖outerCLM u v‖ ≤ ‖u‖ * ‖v‖ := by
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro a
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro b
  show |u a * v b| ≤ ‖u‖ * ‖v‖
  rw [abs_mul]
  exact mul_le_mul (PiLp.norm_apply_le u a) (PiLp.norm_apply_le v b) (abs_nonneg _) (norm_nonneg _)

lemma norm_symOuter_le (u : EK) : ‖symOuter u‖ ≤ ‖u‖ ^ 2 := by
  change ‖outerCLM u u‖ ≤ ‖u‖ ^ 2
  simpa [sq] using norm_outerCLM_le u u

lemma norm_dSymOuter_le (u : EK) : ‖dSymOuter u‖ ≤ 2 * ‖u‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun du => ?_
  change ‖outerCLM du u + outerCLM u du‖ ≤ 2 * ‖u‖ * ‖du‖
  calc ‖outerCLM du u + outerCLM u du‖ ≤ ‖outerCLM du u‖ + ‖outerCLM u du‖ := norm_add_le _ _
    _ ≤ ‖du‖ * ‖u‖ + ‖u‖ * ‖du‖ := add_le_add (norm_outerCLM_le du u) (norm_outerCLM_le u du)
    _ = 2 * ‖u‖ * ‖du‖ := by ring

lemma norm_dSymOuter_sub_le (u₁ u₂ : EK) : ‖dSymOuter u₁ - dSymOuter u₂‖ ≤ 2 * ‖u₁ - u₂‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun du => ?_
  have heq : ((dSymOuter u₁ - dSymOuter u₂) du).1 = outerCLM du (u₁ - u₂) + outerCLM (u₁ - u₂) du := by
    ext a b
    change (du a * u₁ b + u₁ a * du b) - (du a * u₂ b + u₂ a * du b) =
      du a * (u₁ b - u₂ b) + (u₁ a - u₂ a) * du b
    ring
  change ‖((dSymOuter u₁ - dSymOuter u₂) du).1‖ ≤ 2 * ‖u₁ - u₂‖ * ‖du‖
  rw [heq]
  calc ‖outerCLM du (u₁ - u₂) + outerCLM (u₁ - u₂) du‖
      ≤ ‖outerCLM du (u₁ - u₂)‖ + ‖outerCLM (u₁ - u₂) du‖ := norm_add_le _ _
    _ ≤ ‖du‖ * ‖u₁ - u₂‖ + ‖u₁ - u₂‖ * ‖du‖ := add_le_add (norm_outerCLM_le _ _) (norm_outerCLM_le _ _)
    _ = 2 * ‖u₁ - u₂‖ * ‖du‖ := by ring

/-- Single-row `L`-contribution to `ColSpace K`: `(ℓ ℓᵀ, 0, 0, h ℓᵀ)`. -/
noncomputable def phiL (α : ℝ) (FL : RowSide ΞL K) (θ : ColSpace K) (w : ΞL × EK) : ColSpace K :=
  (symOuter (rowSolL α FL w.1 w.2 θ), 0, 0, outerCLM w.2 (rowSolL α FL w.1 w.2 θ))

/-- Single-row `R`-contribution to `ColSpace K`: `(0, ρ ρᵀ, g ρᵀ, 0)`. -/
noncomputable def phiR (α : ℝ) (FR : RowSide ΞR K) (θ : ColSpace K) (w : ΞR × EK) : ColSpace K :=
  (0, symOuter (rowSolR α FR w.1 w.2 θ), outerCLM w.2 (rowSolR α FR w.1 w.2 θ), 0)

/-- Derivative of `θ ↦ phiL α FL θ w` at `θ`. -/
noncomputable def dPhiL (α : ℝ) (FL : RowSide ΞL K) (θ : ColSpace K) (w : ΞL × EK) :
    ColSpace K →L[ℝ] ColSpace K :=
  let Dℓ := fderiv ℝ (rowSolL α FL w.1 w.2) θ
  let d1 := (dSymOuter (rowSolL α FL w.1 w.2 θ)).comp Dℓ
  let d4 := (outerCLM w.2).comp Dℓ
  d1.prod ((0 : ColSpace K →L[ℝ] SymMat K).prod ((0 : ColSpace K →L[ℝ] (K → K → ℝ)).prod d4))

/-- Derivative of `θ ↦ phiR α FR θ w` at `θ`. -/
noncomputable def dPhiR (α : ℝ) (FR : RowSide ΞR K) (θ : ColSpace K) (w : ΞR × EK) :
    ColSpace K →L[ℝ] ColSpace K :=
  let Dρ := fderiv ℝ (rowSolR α FR w.1 w.2) θ
  let d2 := (dSymOuter (rowSolR α FR w.1 w.2 θ)).comp Dρ
  let d3 := (outerCLM w.2).comp Dρ
  (0 : ColSpace K →L[ℝ] SymMat K).prod (d2.prod (d3.prod (0 : ColSpace K →L[ℝ] (K → K → ℝ))))

lemma hasFDerivAt_phiL {Q : Est.Consts ι₀ κ₀} {FL : RowSide ΞL K} {FR : RowSide ΞR K}
    {PL : Measure ΞL} {PR : Measure ΞR} (S : PopSol Q FL FR PL PR) (H : PopHyp Q FL FR PL PR)
    {r₀ : ℝ}
    (hball : ∀ θ ∈ ball (thetaStar S) (2 * r₀),
      (Matrix.of θ.1.1).PosDef ∧ (Matrix.of θ.2.1.1).PosDef ∧
      ‖(2 : ℝ) • symCLM (tildeSL_s Q.α θ) - mclm (S.tL : Matrix K K ℝ)‖ ≤ Q.μ / 2 ∧
      ‖(2 : ℝ) • symCLM (tildeSR_s Q.α θ) - mclm (S.tR : Matrix K K ℝ)‖ ≤ Q.μ / 2)
    (w : ΞL × EK) {θ : ColSpace K} (hθ : θ ∈ ball (thetaStar S) (2 * r₀)) :
    HasFDerivAt (fun θ' => phiL Q.α FL θ' w) (dPhiL Q.α FL θ w) θ := by
  have hℓ : HasFDerivAt (rowSolL Q.α FL w.1 w.2) (fderiv ℝ (rowSolL Q.α FL w.1 w.2) θ) θ :=
    ((rowSolL_contDiffOn S H hball w.1 w.2).1 θ hθ).differentiableAt (by norm_num) |>.hasFDerivAt
  have h1 : HasFDerivAt (fun θ' => symOuter (rowSolL Q.α FL w.1 w.2 θ'))
      ((dSymOuter (rowSolL Q.α FL w.1 w.2 θ)).comp (fderiv ℝ (rowSolL Q.α FL w.1 w.2) θ)) θ :=
    HasFDerivAt.comp (g := symOuter) (f := rowSolL Q.α FL w.1 w.2) θ
      (hasFDerivAt_symOuter (rowSolL Q.α FL w.1 w.2 θ)) hℓ
  have h4 : HasFDerivAt (fun θ' => outerCLM w.2 (rowSolL Q.α FL w.1 w.2 θ'))
      ((outerCLM w.2).comp (fderiv ℝ (rowSolL Q.α FL w.1 w.2) θ)) θ :=
    (outerCLM w.2).hasFDerivAt.comp θ hℓ
  unfold phiL dPhiL
  exact h1.prodMk ((hasFDerivAt_const (0 : SymMat K) θ).prodMk
    ((hasFDerivAt_const (0 : K → K → ℝ) θ).prodMk h4))

lemma hasFDerivAt_phiR {Q : Est.Consts ι₀ κ₀} {FL : RowSide ΞL K} {FR : RowSide ΞR K}
    {PL : Measure ΞL} {PR : Measure ΞR} (S : PopSol Q FL FR PL PR) (H : PopHyp Q FL FR PL PR)
    {r₀ : ℝ}
    (hball : ∀ θ ∈ ball (thetaStar S) (2 * r₀),
      (Matrix.of θ.1.1).PosDef ∧ (Matrix.of θ.2.1.1).PosDef ∧
      ‖(2 : ℝ) • symCLM (tildeSL_s Q.α θ) - mclm (S.tL : Matrix K K ℝ)‖ ≤ Q.μ / 2 ∧
      ‖(2 : ℝ) • symCLM (tildeSR_s Q.α θ) - mclm (S.tR : Matrix K K ℝ)‖ ≤ Q.μ / 2)
    (w : ΞR × EK) {θ : ColSpace K} (hθ : θ ∈ ball (thetaStar S) (2 * r₀)) :
    HasFDerivAt (fun θ' => phiR Q.α FR θ' w) (dPhiR Q.α FR θ w) θ := by
  have hρ : HasFDerivAt (rowSolR Q.α FR w.1 w.2) (fderiv ℝ (rowSolR Q.α FR w.1 w.2) θ) θ :=
    ((rowSolR_contDiffOn S H hball w.1 w.2).1 θ hθ).differentiableAt (by norm_num) |>.hasFDerivAt
  have h2 : HasFDerivAt (fun θ' => symOuter (rowSolR Q.α FR w.1 w.2 θ'))
      ((dSymOuter (rowSolR Q.α FR w.1 w.2 θ)).comp (fderiv ℝ (rowSolR Q.α FR w.1 w.2) θ)) θ :=
    HasFDerivAt.comp (g := symOuter) (f := rowSolR Q.α FR w.1 w.2) θ
      (hasFDerivAt_symOuter (rowSolR Q.α FR w.1 w.2 θ)) hρ
  have h3 : HasFDerivAt (fun θ' => outerCLM w.2 (rowSolR Q.α FR w.1 w.2 θ'))
      ((outerCLM w.2).comp (fderiv ℝ (rowSolR Q.α FR w.1 w.2) θ)) θ :=
    (outerCLM w.2).hasFDerivAt.comp θ hρ
  unfold phiR dPhiR
  exact (hasFDerivAt_const (0 : SymMat K) θ).prodMk (h2.prodMk (h3.prodMk (hasFDerivAt_const (0 : K → K → ℝ) θ)))

private lemma clm_comp_sub_comp {A B C : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup C] [NormedSpace ℝ C]
    (S₁ S₂ : B →L[ℝ] C) (D₁ D₂ : A →L[ℝ] B) :
    S₁.comp D₁ - S₂.comp D₂ = (S₁ - S₂).comp D₁ + S₂.comp (D₁ - D₂) :=
  ContinuousLinearMap.ext fun u => by simp [sub_apply, add_apply, map_sub]

/-- Bounds on `phiL`, `dPhiL`, and Lipschitz constant of `dPhiL` on `closedBall (thetaStar S) r₀`. -/
lemma dPhiL_bounds {Q : Est.Consts ι₀ κ₀} {FL : RowSide ΞL K} {FR : RowSide ΞR K}
    {PL : Measure ΞL} {PR : Measure ΞR} (S : PopSol Q FL FR PL PR) (H : PopHyp Q FL FR PL PR)
    {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hball : ∀ θ ∈ ball (thetaStar S) (2 * r₀),
      (Matrix.of θ.1.1).PosDef ∧ (Matrix.of θ.2.1.1).PosDef ∧
      ‖(2 : ℝ) • symCLM (tildeSL_s Q.α θ) - mclm (S.tL : Matrix K K ℝ)‖ ≤ Q.μ / 2 ∧
      ‖(2 : ℝ) • symCLM (tildeSR_s Q.α θ) - mclm (S.tR : Matrix K K ℝ)‖ ≤ Q.μ / 2) :
    ∃ K₀ ≥ 0, ∃ K₁ ≥ 0, ∃ K₂ ≥ 0, ∀ (w : ΞL × EK),
      let RL := 1 + ‖FL.g w.1 0‖ + ‖w.2‖
      (∀ θ ∈ closedBall (thetaStar S) r₀,
        ‖phiL Q.α FL θ w‖ ≤ K₀ * RL ^ 2 ∧
        ‖dPhiL Q.α FL θ w‖ ≤ K₁ * RL ^ 2) ∧
      (∀ θ₁ ∈ closedBall (thetaStar S) r₀, ∀ θ₂ ∈ closedBall (thetaStar S) r₀,
        ‖dPhiL Q.α FL θ₁ w - dPhiL Q.α FL θ₂ w‖ ≤ K₂ * RL ^ 3 * ‖θ₁ - θ₂‖) := by
  obtain ⟨C₀, hC₀, C₁, hC₁, C₂, hC₂, hbd⟩ := rowSolL_bounds S H hr₀ hball
  set K₀ := max (C₀ ^ 2) C₀
  set K₁ := max (2 * C₀ * C₁) C₁
  set K₂ := max (2 * C₁ ^ 2 + 2 * C₀ * C₂) C₂
  refine ⟨K₀, by positivity, K₁, by positivity, K₂, by positivity, fun w => ?_⟩
  intro RL
  have hRL1 : 1 ≤ RL := by simp only [RL]; linarith [norm_nonneg (FL.g w.1 0), norm_nonneg w.2]
  have hRL0 : 0 ≤ RL := by linarith
  have hw2 : ‖w.2‖ ≤ RL := by simp only [RL]; linarith [norm_nonneg (FL.g w.1 0)]
  obtain ⟨hb01, hblip⟩ := hbd w.1 w.2
  refine ⟨fun θ hθ => ⟨?_, ?_⟩, fun θ₁ hθ₁ θ₂ hθ₂ => ?_⟩
  · -- `‖phiL θ w‖ ≤ K₀ RL²`
    obtain ⟨h0, -⟩ := hb01 θ hθ
    have h1 : ‖symOuter (rowSolL Q.α FL w.1 w.2 θ)‖ ≤ K₀ * RL ^ 2 := by
      calc _ ≤ ‖rowSolL Q.α FL w.1 w.2 θ‖ ^ 2 := norm_symOuter_le _
        _ ≤ (C₀ * RL) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h0 2
        _ = C₀ ^ 2 * RL ^ 2 := by ring
        _ ≤ K₀ * RL ^ 2 := mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)
    have h4 : ‖outerCLM w.2 (rowSolL Q.α FL w.1 w.2 θ)‖ ≤ K₀ * RL ^ 2 := by
      calc _ ≤ ‖w.2‖ * ‖rowSolL Q.α FL w.1 w.2 θ‖ := norm_outerCLM_le _ _
        _ ≤ RL * (C₀ * RL) := mul_le_mul hw2 h0 (norm_nonneg _) hRL0
        _ = C₀ * RL ^ 2 := by ring
        _ ≤ K₀ * RL ^ 2 := mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)
    simp only [phiL, Prod.norm_def, norm_zero, max_eq_right (norm_nonneg _), max_eq_left (norm_nonneg _)]
    exact max_le h1 h4
  · -- `‖dPhiL θ w‖ ≤ K₁ RL²`
    obtain ⟨h0, h1⟩ := hb01 θ hθ
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    have hd1 : ‖((dSymOuter (rowSolL Q.α FL w.1 w.2 θ)).comp (fderiv ℝ (rowSolL Q.α FL w.1 w.2) θ)) v‖ ≤
        K₁ * RL ^ 2 * ‖v‖ := by
      calc _ ≤ ‖(dSymOuter (rowSolL Q.α FL w.1 w.2 θ)).comp (fderiv ℝ (rowSolL Q.α FL w.1 w.2) θ)‖ * ‖v‖ :=
            ContinuousLinearMap.le_opNorm _ v
        _ ≤ (‖dSymOuter (rowSolL Q.α FL w.1 w.2 θ)‖ * ‖fderiv ℝ (rowSolL Q.α FL w.1 w.2) θ‖) * ‖v‖ :=
            mul_le_mul_of_nonneg_right (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg v)
        _ ≤ ((2 * (C₀ * RL)) * (C₁ * RL)) * ‖v‖ := by
            gcongr
            exact (norm_dSymOuter_le _).trans (mul_le_mul_of_nonneg_left h0 (by norm_num))
        _ = (2 * C₀ * C₁) * RL ^ 2 * ‖v‖ := by ring
        _ ≤ K₁ * RL ^ 2 * ‖v‖ := by gcongr; exact le_max_left _ _
    have hd4 : ‖((outerCLM w.2).comp (fderiv ℝ (rowSolL Q.α FL w.1 w.2) θ)) v‖ ≤ K₁ * RL ^ 2 * ‖v‖ := by
      calc _ = ‖outerCLM w.2 (fderiv ℝ (rowSolL Q.α FL w.1 w.2) θ v)‖ := rfl
        _ ≤ ‖w.2‖ * ‖fderiv ℝ (rowSolL Q.α FL w.1 w.2) θ v‖ := norm_outerCLM_le _ _
        _ ≤ RL * (C₁ * RL * ‖v‖) := mul_le_mul hw2
            ((ContinuousLinearMap.le_opNorm _ v).trans (mul_le_mul_of_nonneg_right h1 (norm_nonneg v)))
            (norm_nonneg _) hRL0
        _ = C₁ * RL ^ 2 * ‖v‖ := by ring
        _ ≤ K₁ * RL ^ 2 * ‖v‖ := by gcongr; exact le_max_right _ _
    simp only [dPhiL, ContinuousLinearMap.prod_apply, zero_apply, Prod.norm_def,
      norm_zero, max_eq_right (norm_nonneg _), max_eq_left (norm_nonneg _)]
    exact max_le hd1 hd4
  · -- `‖dPhiL θ₁ w - dPhiL θ₂ w‖ ≤ K₂ RL³ ‖θ₁ - θ₂‖`
    obtain ⟨h0₁, h1₁⟩ := hb01 θ₁ hθ₁
    obtain ⟨h0₂, h1₂⟩ := hb01 θ₂ hθ₂
    obtain ⟨hlip0, hlip1⟩ := hblip θ₁ hθ₁ θ₂ hθ₂
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    set D₁ := fderiv ℝ (rowSolL Q.α FL w.1 w.2) θ₁
    set D₂ := fderiv ℝ (rowSolL Q.α FL w.1 w.2) θ₂
    set S₁ := dSymOuter (rowSolL Q.α FL w.1 w.2 θ₁)
    set S₂ := dSymOuter (rowSolL Q.α FL w.1 w.2 θ₂)
    have hd1 : ‖(S₁.comp D₁ - S₂.comp D₂) v‖ ≤ K₂ * RL ^ 3 * ‖θ₁ - θ₂‖ * ‖v‖ := by
      have heq : S₁.comp D₁ - S₂.comp D₂ = (S₁ - S₂).comp D₁ + S₂.comp (D₁ - D₂) :=
        clm_comp_sub_comp S₁ S₂ D₁ D₂
      rw [heq]
      calc ‖((S₁ - S₂).comp D₁ + S₂.comp (D₁ - D₂)) v‖
          ≤ ‖(S₁ - S₂).comp D₁ + S₂.comp (D₁ - D₂)‖ * ‖v‖ := ContinuousLinearMap.le_opNorm _ v
        _ ≤ (‖(S₁ - S₂).comp D₁‖ + ‖S₂.comp (D₁ - D₂)‖) * ‖v‖ :=
            mul_le_mul_of_nonneg_right (norm_add_le ((S₁ - S₂).comp D₁) (S₂.comp (D₁ - D₂))) (norm_nonneg v)
        _ ≤ (‖S₁ - S₂‖ * ‖D₁‖ + ‖S₂‖ * ‖D₁ - D₂‖) * ‖v‖ :=
            mul_le_mul_of_nonneg_right (add_le_add (ContinuousLinearMap.opNorm_comp_le _ _)
              (ContinuousLinearMap.opNorm_comp_le _ _)) (norm_nonneg v)
        _ ≤ ((2 * (C₁ * RL * ‖θ₁ - θ₂‖)) * (C₁ * RL) + (2 * (C₀ * RL)) * (C₂ * RL ^ 2 * ‖θ₁ - θ₂‖)) * ‖v‖ := by
            gcongr
            · exact (norm_dSymOuter_sub_le _ _).trans (mul_le_mul_of_nonneg_left hlip0 (by norm_num))
            · exact (norm_dSymOuter_le _).trans (mul_le_mul_of_nonneg_left h0₂ (by norm_num))
        _ ≤ (2 * C₁ ^ 2 + 2 * C₀ * C₂) * RL ^ 3 * ‖θ₁ - θ₂‖ * ‖v‖ := by
            have hRL23 : RL ^ 2 ≤ RL ^ 3 := by nlinarith
            have : (2 * (C₁ * RL * ‖θ₁ - θ₂‖)) * (C₁ * RL) ≤ 2 * C₁ ^ 2 * RL ^ 3 * ‖θ₁ - θ₂‖ := by
              have hnon : 0 ≤ 2 * C₁ ^ 2 * ‖θ₁ - θ₂‖ := by positivity
              nlinarith
            have h2 : (2 * (C₀ * RL)) * (C₂ * RL ^ 2 * ‖θ₁ - θ₂‖) = 2 * C₀ * C₂ * RL ^ 3 * ‖θ₁ - θ₂‖ := by ring
            nlinarith [norm_nonneg v]
        _ ≤ K₂ * RL ^ 3 * ‖θ₁ - θ₂‖ * ‖v‖ := by gcongr; exact le_max_left _ _
    have hd4 : ‖((outerCLM w.2).comp D₁ - (outerCLM w.2).comp D₂) v‖ ≤ K₂ * RL ^ 3 * ‖θ₁ - θ₂‖ * ‖v‖ := by
      have heq : ((outerCLM w.2).comp D₁ - (outerCLM w.2).comp D₂) v = outerCLM w.2 ((D₁ - D₂) v) := by
        simp [sub_apply, map_sub]
      rw [heq]
      calc ‖outerCLM w.2 ((D₁ - D₂) v)‖ ≤ ‖w.2‖ * ‖(D₁ - D₂) v‖ := norm_outerCLM_le _ _
        _ ≤ RL * (‖D₁ - D₂‖ * ‖v‖) := mul_le_mul hw2 (ContinuousLinearMap.le_opNorm _ v) (norm_nonneg _) hRL0
        _ ≤ RL * ((C₂ * RL ^ 2 * ‖θ₁ - θ₂‖) * ‖v‖) := by gcongr
        _ = C₂ * RL ^ 3 * ‖θ₁ - θ₂‖ * ‖v‖ := by ring
        _ ≤ K₂ * RL ^ 3 * ‖θ₁ - θ₂‖ * ‖v‖ := by gcongr; exact le_max_right _ _
    have hcomp : ((dPhiL Q.α FL θ₁ w - dPhiL Q.α FL θ₂ w) v) =
        ((S₁.comp D₁ - S₂.comp D₂) v, (0 : SymMat K), (0 : K → K → ℝ),
          ((outerCLM w.2).comp D₁ - (outerCLM w.2).comp D₂) v) := by
      simp only [dPhiL, sub_apply, ContinuousLinearMap.prod_apply, zero_apply, Prod.mk_sub_mk, sub_self]
      rfl
    rw [hcomp]
    simp only [Prod.norm_def, norm_zero, max_eq_right (norm_nonneg _), max_eq_left (norm_nonneg _)]
    exact max_le hd1 hd4

/-- Bounds on `phiR`, `dPhiR`, and Lipschitz constant of `dPhiR` on `closedBall (thetaStar S) r₀`. -/
lemma dPhiR_bounds {Q : Est.Consts ι₀ κ₀} {FL : RowSide ΞL K} {FR : RowSide ΞR K}
    {PL : Measure ΞL} {PR : Measure ΞR} (S : PopSol Q FL FR PL PR) (H : PopHyp Q FL FR PL PR)
    {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hball : ∀ θ ∈ ball (thetaStar S) (2 * r₀),
      (Matrix.of θ.1.1).PosDef ∧ (Matrix.of θ.2.1.1).PosDef ∧
      ‖(2 : ℝ) • symCLM (tildeSL_s Q.α θ) - mclm (S.tL : Matrix K K ℝ)‖ ≤ Q.μ / 2 ∧
      ‖(2 : ℝ) • symCLM (tildeSR_s Q.α θ) - mclm (S.tR : Matrix K K ℝ)‖ ≤ Q.μ / 2) :
    ∃ K₀ ≥ 0, ∃ K₁ ≥ 0, ∃ K₂ ≥ 0, ∀ (w : ΞR × EK),
      let RR := 1 + ‖FR.g w.1 0‖ + ‖w.2‖
      (∀ θ ∈ closedBall (thetaStar S) r₀,
        ‖phiR Q.α FR θ w‖ ≤ K₀ * RR ^ 2 ∧
        ‖dPhiR Q.α FR θ w‖ ≤ K₁ * RR ^ 2) ∧
      (∀ θ₁ ∈ closedBall (thetaStar S) r₀, ∀ θ₂ ∈ closedBall (thetaStar S) r₀,
        ‖dPhiR Q.α FR θ₁ w - dPhiR Q.α FR θ₂ w‖ ≤ K₂ * RR ^ 3 * ‖θ₁ - θ₂‖) := by
  obtain ⟨C₀, hC₀, C₁, hC₁, C₂, hC₂, hbd⟩ := rowSolR_bounds S H hr₀ hball
  set K₀ := max (C₀ ^ 2) C₀
  set K₁ := max (2 * C₀ * C₁) C₁
  set K₂ := max (2 * C₁ ^ 2 + 2 * C₀ * C₂) C₂
  refine ⟨K₀, by positivity, K₁, by positivity, K₂, by positivity, fun w => ?_⟩
  intro RR
  have hRR1 : 1 ≤ RR := by simp only [RR]; linarith [norm_nonneg (FR.g w.1 0), norm_nonneg w.2]
  have hRR0 : 0 ≤ RR := by linarith
  have hw2 : ‖w.2‖ ≤ RR := by simp only [RR]; linarith [norm_nonneg (FR.g w.1 0)]
  obtain ⟨hb01, hblip⟩ := hbd w.1 w.2
  refine ⟨fun θ hθ => ⟨?_, ?_⟩, fun θ₁ hθ₁ θ₂ hθ₂ => ?_⟩
  · obtain ⟨h0, -⟩ := hb01 θ hθ
    have h2 : ‖symOuter (rowSolR Q.α FR w.1 w.2 θ)‖ ≤ K₀ * RR ^ 2 := by
      calc _ ≤ ‖rowSolR Q.α FR w.1 w.2 θ‖ ^ 2 := norm_symOuter_le _
        _ ≤ (C₀ * RR) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h0 2
        _ = C₀ ^ 2 * RR ^ 2 := by ring
        _ ≤ K₀ * RR ^ 2 := mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)
    have h3 : ‖outerCLM w.2 (rowSolR Q.α FR w.1 w.2 θ)‖ ≤ K₀ * RR ^ 2 := by
      calc _ ≤ ‖w.2‖ * ‖rowSolR Q.α FR w.1 w.2 θ‖ := norm_outerCLM_le _ _
        _ ≤ RR * (C₀ * RR) := mul_le_mul hw2 h0 (norm_nonneg _) hRR0
        _ = C₀ * RR ^ 2 := by ring
        _ ≤ K₀ * RR ^ 2 := mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)
    simp only [phiR, Prod.norm_def, norm_zero]
    exact max_le (by positivity) (max_le h2 (max_le h3 (by positivity)))
  · obtain ⟨h0, h1⟩ := hb01 θ hθ
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    have hd2 : ‖((dSymOuter (rowSolR Q.α FR w.1 w.2 θ)).comp (fderiv ℝ (rowSolR Q.α FR w.1 w.2) θ)) v‖ ≤
        K₁ * RR ^ 2 * ‖v‖ := by
      calc _ ≤ ‖(dSymOuter (rowSolR Q.α FR w.1 w.2 θ)).comp (fderiv ℝ (rowSolR Q.α FR w.1 w.2) θ)‖ * ‖v‖ :=
            ContinuousLinearMap.le_opNorm _ v
        _ ≤ (‖dSymOuter (rowSolR Q.α FR w.1 w.2 θ)‖ * ‖fderiv ℝ (rowSolR Q.α FR w.1 w.2) θ‖) * ‖v‖ :=
            mul_le_mul_of_nonneg_right (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg v)
        _ ≤ ((2 * (C₀ * RR)) * (C₁ * RR)) * ‖v‖ := by
            gcongr
            exact (norm_dSymOuter_le _).trans (mul_le_mul_of_nonneg_left h0 (by norm_num))
        _ = (2 * C₀ * C₁) * RR ^ 2 * ‖v‖ := by ring
        _ ≤ K₁ * RR ^ 2 * ‖v‖ := by gcongr; exact le_max_left _ _
    have hd3 : ‖((outerCLM w.2).comp (fderiv ℝ (rowSolR Q.α FR w.1 w.2) θ)) v‖ ≤ K₁ * RR ^ 2 * ‖v‖ := by
      calc _ = ‖outerCLM w.2 (fderiv ℝ (rowSolR Q.α FR w.1 w.2) θ v)‖ := rfl
        _ ≤ ‖w.2‖ * ‖fderiv ℝ (rowSolR Q.α FR w.1 w.2) θ v‖ := norm_outerCLM_le _ _
        _ ≤ RR * (C₁ * RR * ‖v‖) := mul_le_mul hw2
            ((ContinuousLinearMap.le_opNorm _ v).trans (mul_le_mul_of_nonneg_right h1 (norm_nonneg v)))
            (norm_nonneg _) hRR0
        _ = C₁ * RR ^ 2 * ‖v‖ := by ring
        _ ≤ K₁ * RR ^ 2 * ‖v‖ := by gcongr; exact le_max_right _ _
    simp only [dPhiR, ContinuousLinearMap.prod_apply, zero_apply, Prod.norm_def, norm_zero]
    exact max_le (by positivity) (max_le hd2 (max_le hd3 (by positivity)))
  · obtain ⟨h0₁, h1₁⟩ := hb01 θ₁ hθ₁
    obtain ⟨h0₂, h1₂⟩ := hb01 θ₂ hθ₂
    obtain ⟨hlip0, hlip1⟩ := hblip θ₁ hθ₁ θ₂ hθ₂
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    set D₁ := fderiv ℝ (rowSolR Q.α FR w.1 w.2) θ₁
    set D₂ := fderiv ℝ (rowSolR Q.α FR w.1 w.2) θ₂
    set S₁ := dSymOuter (rowSolR Q.α FR w.1 w.2 θ₁)
    set S₂ := dSymOuter (rowSolR Q.α FR w.1 w.2 θ₂)
    have hd2 : ‖(S₁.comp D₁ - S₂.comp D₂) v‖ ≤ K₂ * RR ^ 3 * ‖θ₁ - θ₂‖ * ‖v‖ := by
      have heq : S₁.comp D₁ - S₂.comp D₂ = (S₁ - S₂).comp D₁ + S₂.comp (D₁ - D₂) :=
        clm_comp_sub_comp S₁ S₂ D₁ D₂
      rw [heq]
      calc ‖((S₁ - S₂).comp D₁ + S₂.comp (D₁ - D₂)) v‖
          ≤ ‖(S₁ - S₂).comp D₁ + S₂.comp (D₁ - D₂)‖ * ‖v‖ := ContinuousLinearMap.le_opNorm _ v
        _ ≤ (‖(S₁ - S₂).comp D₁‖ + ‖S₂.comp (D₁ - D₂)‖) * ‖v‖ :=
            mul_le_mul_of_nonneg_right (norm_add_le ((S₁ - S₂).comp D₁) (S₂.comp (D₁ - D₂))) (norm_nonneg v)
        _ ≤ (‖S₁ - S₂‖ * ‖D₁‖ + ‖S₂‖ * ‖D₁ - D₂‖) * ‖v‖ :=
            mul_le_mul_of_nonneg_right (add_le_add (ContinuousLinearMap.opNorm_comp_le _ _)
              (ContinuousLinearMap.opNorm_comp_le _ _)) (norm_nonneg v)
        _ ≤ ((2 * (C₁ * RR * ‖θ₁ - θ₂‖)) * (C₁ * RR) + (2 * (C₀ * RR)) * (C₂ * RR ^ 2 * ‖θ₁ - θ₂‖)) * ‖v‖ := by
            gcongr
            · exact (norm_dSymOuter_sub_le _ _).trans (mul_le_mul_of_nonneg_left hlip0 (by norm_num))
            · exact (norm_dSymOuter_le _).trans (mul_le_mul_of_nonneg_left h0₂ (by norm_num))
        _ ≤ (2 * C₁ ^ 2 + 2 * C₀ * C₂) * RR ^ 3 * ‖θ₁ - θ₂‖ * ‖v‖ := by
            have hRR23 : RR ^ 2 ≤ RR ^ 3 := by nlinarith
            have : (2 * (C₁ * RR * ‖θ₁ - θ₂‖)) * (C₁ * RR) ≤ 2 * C₁ ^ 2 * RR ^ 3 * ‖θ₁ - θ₂‖ := by
              have hnon : 0 ≤ 2 * C₁ ^ 2 * ‖θ₁ - θ₂‖ := by positivity
              nlinarith
            have h2 : (2 * (C₀ * RR)) * (C₂ * RR ^ 2 * ‖θ₁ - θ₂‖) = 2 * C₀ * C₂ * RR ^ 3 * ‖θ₁ - θ₂‖ := by ring
            nlinarith [norm_nonneg v]
        _ ≤ K₂ * RR ^ 3 * ‖θ₁ - θ₂‖ * ‖v‖ := by gcongr; exact le_max_left _ _
    have hd3 : ‖((outerCLM w.2).comp D₁ - (outerCLM w.2).comp D₂) v‖ ≤ K₂ * RR ^ 3 * ‖θ₁ - θ₂‖ * ‖v‖ := by
      have heq : ((outerCLM w.2).comp D₁ - (outerCLM w.2).comp D₂) v = outerCLM w.2 ((D₁ - D₂) v) := by
        simp [sub_apply, map_sub]
      rw [heq]
      calc ‖outerCLM w.2 ((D₁ - D₂) v)‖ ≤ ‖w.2‖ * ‖(D₁ - D₂) v‖ := norm_outerCLM_le _ _
        _ ≤ RR * (‖D₁ - D₂‖ * ‖v‖) := mul_le_mul hw2 (ContinuousLinearMap.le_opNorm _ v) (norm_nonneg _) hRR0
        _ ≤ RR * ((C₂ * RR ^ 2 * ‖θ₁ - θ₂‖) * ‖v‖) := by gcongr
        _ = C₂ * RR ^ 3 * ‖θ₁ - θ₂‖ * ‖v‖ := by ring
        _ ≤ K₂ * RR ^ 3 * ‖θ₁ - θ₂‖ * ‖v‖ := by gcongr; exact le_max_right _ _
    have hcomp : ((dPhiR Q.α FR θ₁ w - dPhiR Q.α FR θ₂ w) v) =
        ((0 : SymMat K), (S₁.comp D₁ - S₂.comp D₂) v,
          ((outerCLM w.2).comp D₁ - (outerCLM w.2).comp D₂) v, (0 : K → K → ℝ)) := by
      simp only [dPhiR, sub_apply, ContinuousLinearMap.prod_apply, zero_apply, Prod.mk_sub_mk, sub_self]
      rfl
    rw [hcomp]
    simp only [Prod.norm_def, norm_zero]
    exact max_le (by positivity) (max_le hd2 (max_le hd3 (by positivity)))

/-- Continuity of `(ξ, h) ↦ rowSolL α FL ξ h θ` at fixed `θ` in the ball. -/
lemma continuous_rowSolL_in_row {Q : Est.Consts ι₀ κ₀} {FL : RowSide ΞL K} {FR : RowSide ΞR K}
    {PL : Measure ΞL} {PR : Measure ΞR} (S : PopSol Q FL FR PL PR) (H : PopHyp Q FL FR PL PR)
    {θ : ColSpace K}
    (hS : ‖(2 : ℝ) • symCLM (tildeSL_s Q.α θ) - mclm (S.tL : Matrix K K ℝ)‖ ≤ Q.μ / 2) :
    Continuous (fun w : ΞL × EK => rowSolL Q.α FL w.1 w.2 θ) := by
  rw [continuous_iff_continuousAt]
  intro w₀
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  set ℓ₀ := rowSolL Q.α FL w₀.1 w₀.2 θ
  have hb : ∀ w : ΞL × EK, ‖rowSolL Q.α FL w.1 w.2 θ - ℓ₀‖ ≤
      ‖rowFieldL Q.α FL w.1 w.2 (θ, ℓ₀)‖ / (Q.μ / 2) := fun w => by
    have hdiff : Differentiable ℝ (FL.g w.1) := (H.regL.hc w.1).differentiable (by norm_num)
    have hmono : StronglyMonotone (Q.μ / 2) (fun ℓ => rowFieldL Q.α FL w.1 w.2 (θ, ℓ)) :=
      strongMono_of_deriv (hasFDerivAt_rowFieldL_x Q.α FL w.1 w.2 hdiff θ)
        (rowFieldL_strongMono S H hS w.1 w.2)
    exact strongMono_dist_le (half_pos Q.hμ) hmono (rowSolL_spec S H hS w.1 w.2).1 ℓ₀
  have hc : Continuous (fun w : ΞL × EK => ‖rowFieldL Q.α FL w.1 w.2 (θ, ℓ₀)‖ / (Q.μ / 2)) := by
    have hg : Continuous (fun w : ΞL × EK => FL.g w.1 ℓ₀) :=
      FL.hcont.comp (continuous_fst.prodMk continuous_const)
    have hB : Continuous (fun w : ΞL × EK => symCLM (matSqrtSym θ.2.1) w.2) :=
      (symCLM (matSqrtSym θ.2.1)).continuous.comp continuous_snd
    exact (FL.J.continuous.comp ((hg.add hB).add continuous_const)).norm.div_const (Q.μ / 2)
  have hlim : Tendsto (fun w : ΞL × EK => ‖rowFieldL Q.α FL w.1 w.2 (θ, ℓ₀)‖ / (Q.μ / 2))
      (𝓝 w₀) (𝓝 0) := by
    have h0 : ‖rowFieldL Q.α FL w₀.1 w₀.2 (θ, ℓ₀)‖ / (Q.μ / 2) = 0 := by
      simp [ℓ₀, (rowSolL_spec S H hS w₀.1 w₀.2).1]
    rw [← h0]; exact hc.continuousAt.tendsto
  exact squeeze_zero (fun _ => norm_nonneg _) hb hlim

/-- Continuity of `(ς, g) ↦ rowSolR α FR ς g θ` at fixed `θ` in the ball. -/
lemma continuous_rowSolR_in_row {Q : Est.Consts ι₀ κ₀} {FL : RowSide ΞL K} {FR : RowSide ΞR K}
    {PL : Measure ΞL} {PR : Measure ΞR} (S : PopSol Q FL FR PL PR) (H : PopHyp Q FL FR PL PR)
    {θ : ColSpace K}
    (hS : ‖(2 : ℝ) • symCLM (tildeSR_s Q.α θ) - mclm (S.tR : Matrix K K ℝ)‖ ≤ Q.μ / 2) :
    Continuous (fun w : ΞR × EK => rowSolR Q.α FR w.1 w.2 θ) := by
  rw [continuous_iff_continuousAt]
  intro w₀
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  set ρ₀ := rowSolR Q.α FR w₀.1 w₀.2 θ
  have hb : ∀ w : ΞR × EK, ‖rowSolR Q.α FR w.1 w.2 θ - ρ₀‖ ≤
      ‖rowFieldR Q.α FR w.1 w.2 (θ, ρ₀)‖ / (Q.μ / 2) := fun w => by
    have hdiff : Differentiable ℝ (FR.g w.1) := (H.regR.hc w.1).differentiable (by norm_num)
    have hmono : StronglyMonotone (Q.μ / 2) (fun ρ => rowFieldR Q.α FR w.1 w.2 (θ, ρ)) :=
      strongMono_of_deriv (hasFDerivAt_rowFieldR_x Q.α FR w.1 w.2 hdiff θ)
        (rowFieldR_strongMono S H hS w.1 w.2)
    exact strongMono_dist_le (half_pos Q.hμ) hmono (rowSolR_spec S H hS w.1 w.2).1 ρ₀
  have hc : Continuous (fun w : ΞR × EK => ‖rowFieldR Q.α FR w.1 w.2 (θ, ρ₀)‖ / (Q.μ / 2)) := by
    have hg : Continuous (fun w : ΞR × EK => FR.g w.1 ρ₀) :=
      FR.hcont.comp (continuous_fst.prodMk continuous_const)
    have hA : Continuous (fun w : ΞR × EK => Real.sqrt Q.α • symCLM (matSqrtSym θ.1) w.2) :=
      ((symCLM (matSqrtSym θ.1)).continuous.comp continuous_snd).const_smul (Real.sqrt Q.α)
    exact (FR.J.continuous.comp ((hg.add hA).add continuous_const)).norm.div_const (Q.μ / 2)
  have hlim : Tendsto (fun w : ΞR × EK => ‖rowFieldR Q.α FR w.1 w.2 (θ, ρ₀)‖ / (Q.μ / 2))
      (𝓝 w₀) (𝓝 0) := by
    have h0 : ‖rowFieldR Q.α FR w₀.1 w₀.2 (θ, ρ₀)‖ / (Q.μ / 2) = 0 := by
      simp [ρ₀, (rowSolR_spec S H hS w₀.1 w₀.2).1]
    rw [← h0]; exact hc.continuousAt.tendsto
  exact squeeze_zero (fun _ => norm_nonneg _) hb hlim

private lemma continuous_clm_prod {A B C : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [FiniteDimensional ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
    [NormedAddCommGroup C] [NormedSpace ℝ C] [FiniteDimensional ℝ C] :
    Continuous (fun p : (A →L[ℝ] B) × (A →L[ℝ] C) => p.1.prod p.2) := by
  refine continuous_iff_continuousAt.2 fun p₀ => ?_
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have hb : ∀ p : (A →L[ℝ] B) × (A →L[ℝ] C), ‖p.1.prod p.2 - p₀.1.prod p₀.2‖ ≤ ‖p - p₀‖ := fun p => by
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x => ?_
    have heq : (p.1.prod p.2 - p₀.1.prod p₀.2) x = ((p.1 - p₀.1) x, (p.2 - p₀.2) x) := rfl
    rw [heq, Prod.norm_def]
    exact max_le (((p.1 - p₀.1).le_opNorm x).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg x)))
      (((p.2 - p₀.2).le_opNorm x).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg x)))
  exact squeeze_zero (fun _ => norm_nonneg _) hb
    (by simpa using (tendsto_iff_norm_sub_tendsto_zero.1 (continuousAt_id (x := p₀))))

private lemma continuous_clm_comp {W A B C : Type*} [TopologicalSpace W]
    [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup C] [NormedSpace ℝ C]
    {f : W → B →L[ℝ] C} {g : W → A →L[ℝ] B} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun w => (f w).comp (g w)) := by
  rw [continuous_iff_continuousAt]
  intro w₀
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have hb : ∀ w, ‖(f w).comp (g w) - (f w₀).comp (g w₀)‖ ≤
      ‖f w - f w₀‖ * ‖g w‖ + ‖f w₀‖ * ‖g w - g w₀‖ := fun w => by
    have heq : (f w).comp (g w) - (f w₀).comp (g w₀) =
        (f w - f w₀).comp (g w) + (f w₀).comp (g w - g w₀) :=
      ContinuousLinearMap.ext fun x => by simp [sub_apply, add_apply, map_sub]
    rw [heq]
    exact (norm_add_le _ _).trans (add_le_add (ContinuousLinearMap.opNorm_comp_le _ _)
      (ContinuousLinearMap.opNorm_comp_le _ _))
  have h1 : Tendsto (fun w => ‖f w - f w₀‖ * ‖g w‖) (𝓝 w₀) (𝓝 (0 * ‖g w₀‖)) :=
    (tendsto_iff_norm_sub_tendsto_zero.1 hf.continuousAt).mul hg.continuousAt.norm
  have h2 : Tendsto (fun w => ‖f w₀‖ * ‖g w - g w₀‖) (𝓝 w₀) (𝓝 (‖f w₀‖ * 0)) :=
    tendsto_const_nhds.mul (tendsto_iff_norm_sub_tendsto_zero.1 hg.continuousAt)
  have hsum := h1.add h2
  simp only [zero_mul, mul_zero, add_zero] at hsum
  exact squeeze_zero (fun _ => norm_nonneg _) hb hsum

private lemma continuous_inv_of_bound {W E : Type*} [TopologicalSpace W]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : W → E →L[ℝ] E} (hAc : Continuous A) (hinv : ∀ w, (A w).IsInvertible)
    {C : ℝ} (hC : 0 ≤ C) (hb : ∀ w, ‖(A w).inverse‖ ≤ C) :
    Continuous (fun w => (A w).inverse) := by
  rw [continuous_iff_continuousAt]
  intro w₀
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have hle : ∀ w, ‖(A w).inverse - (A w₀).inverse‖ ≤ C ^ 2 * ‖A w - A w₀‖ := fun w => by
    have heq : (A w).inverse - (A w₀).inverse =
        (A w).inverse.comp ((A w₀ - A w).comp (A w₀).inverse) := by
      have h := inv_comp_sub_inv_comp (hinv w) (hinv w₀) (ContinuousLinearMap.id ℝ E) (ContinuousLinearMap.id ℝ E)
      simpa using h
    rw [heq]
    calc ‖(A w).inverse.comp ((A w₀ - A w).comp (A w₀).inverse)‖
        ≤ ‖(A w).inverse‖ * (‖A w₀ - A w‖ * ‖(A w₀).inverse‖) :=
          (ContinuousLinearMap.opNorm_comp_le _ _).trans
            (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))
      _ ≤ C * (‖A w₀ - A w‖ * C) := by gcongr; exact hb w; exact hb w₀
      _ = C ^ 2 * ‖A w - A w₀‖ := by rw [norm_sub_rev]; ring
  have hlim : Tendsto (fun w => C ^ 2 * ‖A w - A w₀‖) (𝓝 w₀) (𝓝 (C ^ 2 * 0)) :=
    tendsto_const_nhds.mul (tendsto_iff_norm_sub_tendsto_zero.1 hAc.continuousAt)
  rw [mul_zero] at hlim
  exact squeeze_zero (fun _ => norm_nonneg _) hle hlim

private lemma continuous_apply_comp {W P : Type*} [TopologicalSpace W]
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    (T : P →L[ℝ] (EK →L[ℝ] EK)) {y : W → EK} (hy : Continuous y) :
    Continuous (fun w => (ContinuousLinearMap.apply ℝ EK (y w)).comp T) := by
  rw [continuous_iff_continuousAt]
  intro w₀
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have hle : ∀ w, ‖(ContinuousLinearMap.apply ℝ EK (y w)).comp T -
      (ContinuousLinearMap.apply ℝ EK (y w₀)).comp T‖ ≤ ‖T‖ * ‖y w - y w₀‖ := fun w => by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    have heq : ((ContinuousLinearMap.apply ℝ EK (y w)).comp T -
        (ContinuousLinearMap.apply ℝ EK (y w₀)).comp T) v = T v (y w - y w₀) := by
      simp [sub_apply, map_sub]
    rw [heq]
    calc ‖T v (y w - y w₀)‖ ≤ ‖T v‖ * ‖y w - y w₀‖ := (T v).le_opNorm _
      _ ≤ (‖T‖ * ‖v‖) * ‖y w - y w₀‖ := mul_le_mul_of_nonneg_right (T.le_opNorm v) (norm_nonneg _)
      _ = ‖T‖ * ‖y w - y w₀‖ * ‖v‖ := by ring
  have hlim : Tendsto (fun w => ‖T‖ * ‖y w - y w₀‖) (𝓝 w₀) (𝓝 (‖T‖ * 0)) :=
    tendsto_const_nhds.mul (tendsto_iff_norm_sub_tendsto_zero.1 hy.continuousAt)
  rw [mul_zero] at hlim
  exact squeeze_zero (fun _ => norm_nonneg _) hle hlim

private lemma continuous_dSymOuter : Continuous (fun u : EK => dSymOuter (K := K) u) := by
  have hlip : LipschitzWith 2 (dSymOuter (K := K)) :=
    LipschitzWith.of_dist_le_mul fun u₁ u₂ => by
      rw [dist_eq_norm, dist_eq_norm]; exact norm_dSymOuter_sub_le u₁ u₂
  exact hlip.continuous

/-- Continuity of `w ↦ dPhiL α FL θ w` at fixed `θ ∈ ball θ* (2 r₀)`. -/
lemma continuous_dPhiL_in_row {Q : Est.Consts ι₀ κ₀} {FL : RowSide ΞL K} {FR : RowSide ΞR K}
    {PL : Measure ΞL} {PR : Measure ΞR} (S : PopSol Q FL FR PL PR) (H : PopHyp Q FL FR PL PR)
    {r₀ : ℝ}
    (hball : ∀ θ ∈ ball (thetaStar S) (2 * r₀),
      (Matrix.of θ.1.1).PosDef ∧ (Matrix.of θ.2.1.1).PosDef ∧
      ‖(2 : ℝ) • symCLM (tildeSL_s Q.α θ) - mclm (S.tL : Matrix K K ℝ)‖ ≤ Q.μ / 2 ∧
      ‖(2 : ℝ) • symCLM (tildeSR_s Q.α θ) - mclm (S.tR : Matrix K K ℝ)‖ ≤ Q.μ / 2)
    {θ : ColSpace K} (hθ : θ ∈ ball (thetaStar S) (2 * r₀)) :
    Continuous (fun w : ΞL × EK => dPhiL Q.α FL θ w) := by
  have hℓc : Continuous (fun w : ΞL × EK => rowSolL Q.α FL w.1 w.2 θ) :=
    continuous_rowSolL_in_row S H (hball θ hθ).2.2.1
  have hpx_eq : ∀ w : ΞL × EK, pdx (rowFieldL Q.α FL w.1 w.2) θ (rowSolL Q.α FL w.1 w.2 θ) =
      FL.J.comp (fderiv ℝ (FL.g w.1) (rowSolL Q.α FL w.1 w.2 θ) + SLmap Q.α θ) := fun w => by
    have hcd := contDiffOn_rowFieldL S H hball w.1 w.2
    have hmem : (θ, rowSolL Q.α FL w.1 w.2 θ) ∈ ball (thetaStar S) (2 * r₀) ×ˢ Set.univ :=
      ⟨hθ, Set.mem_univ _⟩
    have hGdiff : DifferentiableAt ℝ (rowFieldL Q.α FL w.1 w.2) (θ, rowSolL Q.α FL w.1 w.2 θ) :=
      (hcd.contDiffAt ((isOpen_ball.prod isOpen_univ).mem_nhds hmem)).differentiableAt (by norm_num)
    have hdiff_g : Differentiable ℝ (FL.g w.1) := (H.regL.hc w.1).differentiable (by norm_num)
    exact (hGdiff.hasFDerivAt.comp _ (hasFDerivAt_prodMk_right θ _)).unique
      (hasFDerivAt_rowFieldL_x Q.α FL w.1 w.2 hdiff_g θ _)
  have hAc : Continuous (fun w : ΞL × EK => pdx (rowFieldL Q.α FL w.1 w.2) θ (rowSolL Q.α FL w.1 w.2 θ)) := by
    rw [show (fun w : ΞL × EK => pdx (rowFieldL Q.α FL w.1 w.2) θ (rowSolL Q.α FL w.1 w.2 θ)) =
        fun w => FL.J.comp (fderiv ℝ (FL.g w.1) (rowSolL Q.α FL w.1 w.2 θ) + SLmap Q.α θ) from funext hpx_eq]
    exact continuous_clm_comp continuous_const ((FL.hdcont.comp (continuous_fst.prodMk hℓc)).add continuous_const)
  have hBc : Continuous (fun w : ΞL × EK => pdθ (rowFieldL Q.α FL w.1 w.2) θ (rowSolL Q.α FL w.1 w.2 θ)) := by
    rw [show (fun w : ΞL × EK => pdθ (rowFieldL Q.α FL w.1 w.2) θ (rowSolL Q.α FL w.1 w.2 θ)) =
        fun w => FL.J.comp (((ContinuousLinearMap.apply ℝ EK w.2).comp (fderiv ℝ (Bmap (K := K)) θ)) +
          ((ContinuousLinearMap.apply ℝ EK (rowSolL Q.α FL w.1 w.2 θ)).comp (fderiv ℝ (SLmap (K := K) Q.α) θ))) from
      funext fun w => ContinuousLinearMap.ext fun dθ => pdθ_rowFieldL_apply S H hball w.1 w.2 hθ _ dθ]
    exact continuous_clm_comp continuous_const
      ((continuous_apply_comp (fderiv ℝ (Bmap (K := K)) θ) continuous_snd).add
        (continuous_apply_comp (fderiv ℝ (SLmap (K := K) Q.α) θ) hℓc))
  have hposA : ∀ w : ΞL × EK, ∀ u, (Q.μ / 2) * ‖u‖ ^ 2 ≤
      ⟪pdx (rowFieldL Q.α FL w.1 w.2) θ (rowSolL Q.α FL w.1 w.2 θ) u, u⟫ := fun w u => by
    rw [hpx_eq w]; exact rowFieldL_strongMono S H (hball θ hθ).2.2.1 w.1 w.2 _ u
  have hAinv_c : Continuous (fun w : ΞL × EK => (pdx (rowFieldL Q.α FL w.1 w.2) θ (rowSolL Q.α FL w.1 w.2 θ)).inverse) :=
    continuous_inv_of_bound hAc
      (fun w => isInvertible_of_injective fun u₁ u₂ heq => by
        have h0 : pdx (rowFieldL Q.α FL w.1 w.2) θ (rowSolL Q.α FL w.1 w.2 θ) (u₁ - u₂) = 0 := by
          rw [map_sub, heq, sub_self]
        have hp := hposA w (u₁ - u₂); rw [h0, inner_zero_left] at hp
        have : ‖u₁ - u₂‖ ^ 2 ≤ 0 := by nlinarith [Q.hμ]
        exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (u₁ - u₂)])))
      (inv_nonneg.2 (half_pos Q.hμ).le)
      (fun w => norm_inverse_le_of_strongMono (half_pos Q.hμ) (hposA w))
  have hDℓc : Continuous (fun w : ΞL × EK => fderiv ℝ (rowSolL Q.α FL w.1 w.2) θ) := by
    rw [show (fun w : ΞL × EK => fderiv ℝ (rowSolL Q.α FL w.1 w.2) θ) =
        fun w => -((pdx (rowFieldL Q.α FL w.1 w.2) θ (rowSolL Q.α FL w.1 w.2 θ)).inverse.comp
          (pdθ (rowFieldL Q.α FL w.1 w.2) θ (rowSolL Q.α FL w.1 w.2 θ))) from
      funext fun w => ((rowSolL_contDiffOn S H hball w.1 w.2).2 θ hθ).fderiv]
    exact (continuous_clm_comp hAinv_c hBc).neg
  have hd1c : Continuous (fun w : ΞL × EK => (dSymOuter (rowSolL Q.α FL w.1 w.2 θ)).comp
      (fderiv ℝ (rowSolL Q.α FL w.1 w.2) θ)) :=
    continuous_clm_comp (continuous_dSymOuter.comp hℓc) hDℓc
  have hd4c : Continuous (fun w : ΞL × EK => (outerCLM w.2).comp (fderiv ℝ (rowSolL Q.α FL w.1 w.2) θ)) :=
    continuous_clm_comp ((outerCLM (K := K)).continuous.comp continuous_snd) hDℓc
  have h34 : Continuous (fun w : ΞL × EK =>
      (0 : ColSpace K →L[ℝ] (K → K → ℝ)).prod ((outerCLM w.2).comp (fderiv ℝ (rowSolL Q.α FL w.1 w.2) θ))) :=
    continuous_clm_prod.comp (continuous_const.prodMk hd4c)
  have h234 : Continuous (fun w : ΞL × EK =>
      (0 : ColSpace K →L[ℝ] SymMat K).prod
        ((0 : ColSpace K →L[ℝ] (K → K → ℝ)).prod ((outerCLM w.2).comp (fderiv ℝ (rowSolL Q.α FL w.1 w.2) θ)))) :=
    continuous_clm_prod.comp (continuous_const.prodMk h34)
  exact continuous_clm_prod.comp (hd1c.prodMk h234)

/-- Continuity of `w ↦ dPhiR α FR θ w` at fixed `θ ∈ ball θ* (2 r₀)`. -/
lemma continuous_dPhiR_in_row {Q : Est.Consts ι₀ κ₀} {FL : RowSide ΞL K} {FR : RowSide ΞR K}
    {PL : Measure ΞL} {PR : Measure ΞR} (S : PopSol Q FL FR PL PR) (H : PopHyp Q FL FR PL PR)
    {r₀ : ℝ}
    (hball : ∀ θ ∈ ball (thetaStar S) (2 * r₀),
      (Matrix.of θ.1.1).PosDef ∧ (Matrix.of θ.2.1.1).PosDef ∧
      ‖(2 : ℝ) • symCLM (tildeSL_s Q.α θ) - mclm (S.tL : Matrix K K ℝ)‖ ≤ Q.μ / 2 ∧
      ‖(2 : ℝ) • symCLM (tildeSR_s Q.α θ) - mclm (S.tR : Matrix K K ℝ)‖ ≤ Q.μ / 2)
    {θ : ColSpace K} (hθ : θ ∈ ball (thetaStar S) (2 * r₀)) :
    Continuous (fun w : ΞR × EK => dPhiR Q.α FR θ w) := by
  have hρc : Continuous (fun w : ΞR × EK => rowSolR Q.α FR w.1 w.2 θ) :=
    continuous_rowSolR_in_row S H (hball θ hθ).2.2.2
  have hpx_eq : ∀ w : ΞR × EK, pdx (rowFieldR Q.α FR w.1 w.2) θ (rowSolR Q.α FR w.1 w.2 θ) =
      FR.J.comp (fderiv ℝ (FR.g w.1) (rowSolR Q.α FR w.1 w.2 θ) + SRmap Q.α θ) := fun w => by
    have hcd := contDiffOn_rowFieldR S H hball w.1 w.2
    have hmem : (θ, rowSolR Q.α FR w.1 w.2 θ) ∈ ball (thetaStar S) (2 * r₀) ×ˢ Set.univ :=
      ⟨hθ, Set.mem_univ _⟩
    have hGdiff : DifferentiableAt ℝ (rowFieldR Q.α FR w.1 w.2) (θ, rowSolR Q.α FR w.1 w.2 θ) :=
      (hcd.contDiffAt ((isOpen_ball.prod isOpen_univ).mem_nhds hmem)).differentiableAt (by norm_num)
    have hdiff_g : Differentiable ℝ (FR.g w.1) := (H.regR.hc w.1).differentiable (by norm_num)
    exact (hGdiff.hasFDerivAt.comp _ (hasFDerivAt_prodMk_right θ _)).unique
      (hasFDerivAt_rowFieldR_x Q.α FR w.1 w.2 hdiff_g θ _)
  have hAc : Continuous (fun w : ΞR × EK => pdx (rowFieldR Q.α FR w.1 w.2) θ (rowSolR Q.α FR w.1 w.2 θ)) := by
    rw [show (fun w : ΞR × EK => pdx (rowFieldR Q.α FR w.1 w.2) θ (rowSolR Q.α FR w.1 w.2 θ)) =
        fun w => FR.J.comp (fderiv ℝ (FR.g w.1) (rowSolR Q.α FR w.1 w.2 θ) + SRmap Q.α θ) from funext hpx_eq]
    exact continuous_clm_comp continuous_const ((FR.hdcont.comp (continuous_fst.prodMk hρc)).add continuous_const)
  have hBc : Continuous (fun w : ΞR × EK => pdθ (rowFieldR Q.α FR w.1 w.2) θ (rowSolR Q.α FR w.1 w.2 θ)) := by
    rw [show (fun w : ΞR × EK => pdθ (rowFieldR Q.α FR w.1 w.2) θ (rowSolR Q.α FR w.1 w.2 θ)) =
        fun w => FR.J.comp (((ContinuousLinearMap.apply ℝ EK w.2).comp (fderiv ℝ (Amap (K := K) Q.α) θ)) +
          ((ContinuousLinearMap.apply ℝ EK (rowSolR Q.α FR w.1 w.2 θ)).comp (fderiv ℝ (SRmap (K := K) Q.α) θ))) from
      funext fun w => ContinuousLinearMap.ext fun dθ => pdθ_rowFieldR_apply S H hball w.1 w.2 hθ _ dθ]
    exact continuous_clm_comp continuous_const
      ((continuous_apply_comp (fderiv ℝ (Amap (K := K) Q.α) θ) continuous_snd).add
        (continuous_apply_comp (fderiv ℝ (SRmap (K := K) Q.α) θ) hρc))
  have hposA : ∀ w : ΞR × EK, ∀ u, (Q.μ / 2) * ‖u‖ ^ 2 ≤
      ⟪pdx (rowFieldR Q.α FR w.1 w.2) θ (rowSolR Q.α FR w.1 w.2 θ) u, u⟫ := fun w u => by
    rw [hpx_eq w]; exact rowFieldR_strongMono S H (hball θ hθ).2.2.2 w.1 w.2 _ u
  have hAinv_c : Continuous (fun w : ΞR × EK => (pdx (rowFieldR Q.α FR w.1 w.2) θ (rowSolR Q.α FR w.1 w.2 θ)).inverse) :=
    continuous_inv_of_bound hAc
      (fun w => isInvertible_of_injective fun u₁ u₂ heq => by
        have h0 : pdx (rowFieldR Q.α FR w.1 w.2) θ (rowSolR Q.α FR w.1 w.2 θ) (u₁ - u₂) = 0 := by
          rw [map_sub, heq, sub_self]
        have hp := hposA w (u₁ - u₂); rw [h0, inner_zero_left] at hp
        have : ‖u₁ - u₂‖ ^ 2 ≤ 0 := by nlinarith [Q.hμ]
        exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (u₁ - u₂)])))
      (inv_nonneg.2 (half_pos Q.hμ).le)
      (fun w => norm_inverse_le_of_strongMono (half_pos Q.hμ) (hposA w))
  have hDρc : Continuous (fun w : ΞR × EK => fderiv ℝ (rowSolR Q.α FR w.1 w.2) θ) := by
    rw [show (fun w : ΞR × EK => fderiv ℝ (rowSolR Q.α FR w.1 w.2) θ) =
        fun w => -((pdx (rowFieldR Q.α FR w.1 w.2) θ (rowSolR Q.α FR w.1 w.2 θ)).inverse.comp
          (pdθ (rowFieldR Q.α FR w.1 w.2) θ (rowSolR Q.α FR w.1 w.2 θ))) from
      funext fun w => ((rowSolR_contDiffOn S H hball w.1 w.2).2 θ hθ).fderiv]
    exact (continuous_clm_comp hAinv_c hBc).neg
  have hd2c : Continuous (fun w : ΞR × EK => (dSymOuter (rowSolR Q.α FR w.1 w.2 θ)).comp
      (fderiv ℝ (rowSolR Q.α FR w.1 w.2) θ)) :=
    continuous_clm_comp (continuous_dSymOuter.comp hρc) hDρc
  have hd3c : Continuous (fun w : ΞR × EK => (outerCLM w.2).comp (fderiv ℝ (rowSolR Q.α FR w.1 w.2) θ)) :=
    continuous_clm_comp ((outerCLM (K := K)).continuous.comp continuous_snd) hDρc
  have h34 : Continuous (fun w : ΞR × EK =>
      ((outerCLM w.2).comp (fderiv ℝ (rowSolR Q.α FR w.1 w.2) θ)).prod (0 : ColSpace K →L[ℝ] (K → K → ℝ))) :=
    continuous_clm_prod.comp (hd3c.prodMk continuous_const)
  have h234 : Continuous (fun w : ΞR × EK =>
      ((dSymOuter (rowSolR Q.α FR w.1 w.2 θ)).comp (fderiv ℝ (rowSolR Q.α FR w.1 w.2) θ)).prod
        (((outerCLM w.2).comp (fderiv ℝ (rowSolR Q.α FR w.1 w.2) θ)).prod (0 : ColSpace K →L[ℝ] (K → K → ℝ)))) :=
    continuous_clm_prod.comp (hd2c.prodMk h34)
  exact continuous_clm_prod.comp (continuous_const.prodMk h234)

/-- The empirical collective map `Θ_n(ω, θ) = n⁻¹ ∑_i φ_L(θ, w^L_i) + p⁻¹ ∑_j φ_R(θ, w^R_j)`. -/
noncomputable def ThetaN (α : ℝ) (FL : RowSide ΞL K) (FR : RowSide ΞR K) (n p : ℕ)
    (ω : (Fin n → ΞL × EK) × (Fin p → ΞR × EK)) (θ : ColSpace K) : ColSpace K :=
  (n : ℝ)⁻¹ • ∑ i : Fin n, phiL α FL θ (ω.1 i) +
  (p : ℝ)⁻¹ • ∑ j : Fin p, phiR α FR θ (ω.2 j)

/-- Derivative of `ThetaN` with respect to `θ`. -/
noncomputable def DThetaN (α : ℝ) (FL : RowSide ΞL K) (FR : RowSide ΞR K) (n p : ℕ)
    (ω : (Fin n → ΞL × EK) × (Fin p → ΞR × EK)) (θ : ColSpace K) : ColSpace K →L[ℝ] ColSpace K :=
  (n : ℝ)⁻¹ • ∑ i : Fin n, dPhiL α FL θ (ω.1 i) +
  (p : ℝ)⁻¹ • ∑ j : Fin p, dPhiR α FR θ (ω.2 j)

/-- The population collective map `Θ_∞(θ) = E[φ_L(θ)] + E[φ_R(θ)]`. -/
noncomputable def ThetaInf (α : ℝ) (FL : RowSide ΞL K) (FR : RowSide ΞR K)
    (PL : Measure ΞL) (PR : Measure ΞR) (θ : ColSpace K) : ColSpace K :=
  (∫ w, phiL α FL θ w ∂(PL.prod (multivariateGaussian 0 (1 : Matrix K K ℝ)))) +
  (∫ w, phiR α FR θ w ∂(PR.prod (multivariateGaussian 0 (1 : Matrix K K ℝ))))

/-- The population derivative `DΘ_∞(θ) = E[Dφ_L(θ)] + E[Dφ_R(θ)]`. -/
noncomputable def DThetaInf (α : ℝ) (FL : RowSide ΞL K) (FR : RowSide ΞR K)
    (PL : Measure ΞL) (PR : Measure ΞR) (θ : ColSpace K) : ColSpace K →L[ℝ] ColSpace K :=
  (∫ w, dPhiL α FL θ w ∂(PL.prod (multivariateGaussian 0 (1 : Matrix K K ℝ)))) +
  (∫ w, dPhiR α FR θ w ∂(PR.prod (multivariateGaussian 0 (1 : Matrix K K ℝ))))

lemma hasFDerivAt_ThetaN {Q : Est.Consts ι₀ κ₀} {FL : RowSide ΞL K} {FR : RowSide ΞR K}
    {PL : Measure ΞL} {PR : Measure ΞR} (S : PopSol Q FL FR PL PR) (H : PopHyp Q FL FR PL PR)
    {r₀ : ℝ}
    (hball : ∀ θ ∈ ball (thetaStar S) (2 * r₀),
      (Matrix.of θ.1.1).PosDef ∧ (Matrix.of θ.2.1.1).PosDef ∧
      ‖(2 : ℝ) • symCLM (tildeSL_s Q.α θ) - mclm (S.tL : Matrix K K ℝ)‖ ≤ Q.μ / 2 ∧
      ‖(2 : ℝ) • symCLM (tildeSR_s Q.α θ) - mclm (S.tR : Matrix K K ℝ)‖ ≤ Q.μ / 2)
    (n p : ℕ) (ω : (Fin n → ΞL × EK) × (Fin p → ΞR × EK))
    {θ : ColSpace K} (hθ : θ ∈ ball (thetaStar S) (2 * r₀)) :
    HasFDerivAt (ThetaN Q.α FL FR n p ω) (DThetaN Q.α FL FR n p ω θ) θ :=
  ((HasFDerivAt.fun_sum fun i _ => hasFDerivAt_phiL S H hball (ω.1 i) hθ).const_smul (n : ℝ)⁻¹).add
    ((HasFDerivAt.fun_sum fun j _ => hasFDerivAt_phiR S H hball (ω.2 j) hθ).const_smul (p : ℝ)⁻¹)

end CollectiveMaps

end FrozenCGMT.Gauss
