/-
**`cor:chaos` for an MSR action: joint tuples, row inputs, and subquadratic growth.**

* `row_sq_total`: `E‖x₁‖² ≤ C n` over the row inputs and `X`, without any good event. At `s = 1` the sources are absent,
  so `‖x₁‖ ≤ (A + 2k‖X‖)^{m-1}‖∇f(0)‖`. The first factor depends on `X` only, the second on the row inputs only.
* `rowL_sq`, `rowR_sq`: by exchangeability, `E‖ℓ_i‖² ≤ C` and `E‖ρ_j‖² ≤ αC`.
* `chaos2_subquad`: for two families with bounded second moments, weak convergence of the tuples extends to continuous
  test functions of subquadratic growth.
* **`chaosLR_weak`, `chaosLR_aecont`, `chaosLR_subquad`**: `cor:chaos` jointly for `m` `L`-rows and `m'` `R`-rows.
* **`chaosJ_weak`, `chaosJ_aecont`, `chaosJ_subquad`**: the same for the pairs `(j(ξ_i), ℓ_i)`, `(j'(ς_j), ρ_j)`, with
  continuous readouts `j`, `j'` of the inputs into finite-dimensional Euclidean spaces. `chaosJ_subquad` assumes
  `E‖j(ξ)‖², E‖j'(ς)‖² < ∞`.

With `m' = 0` or `m = 0` these are the statements for the rows of one side.
-/
import FrozenCGMT.MSR.JointLaw
import FrozenCGMT.MSR.Quenched

open Matrix Finset RealInnerProductSpace FrozenCGMT.Gauss MeasureTheory WithLp ProbabilityTheory Filter Topology

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1000000

namespace FrozenCGMT.MSR

open FrozenCGMT.Bridge
open FrozenCGMT.Est (Consts)
open W2 (piLaw pi2Law Exch2 ConvP)

/-! ### Subquadratic growth for two families -/

section Gen2

variable {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  [MeasurableSpace E₁] [BorelSpace E₁] [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂]
  [FiniteDimensional ℝ E₂] [MeasurableSpace E₂] [BorelSpace E₂]
  {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {Pr : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (Pr n)]

/-- **From weak convergence to subquadratic growth**, for two families with bounded second moments. -/
theorem chaos2_subquad {m m' : ℕ} {y : ∀ n, Ω n → Fin m → E₁} {z : ∀ n, Ω n → Fin m' → E₂}
    (hy : ∀ n, Measurable (y n)) (hz : ∀ n, Measurable (z n))
    {μ : Measure E₁} [IsProbabilityMeasure μ] {ν : Measure E₂} [IsProbabilityMeasure ν]
    (hw : Tendsto (fun n => W2.tup2PM (Pr n) (y n) (z n)) atTop (𝓝 (W2.pi2PM μ ν m m'))) {H H' : ℝ}
    (h1 : ∀ n j, Integrable (fun ω => ‖y n ω j‖ ^ 2) (Pr n) ∧ ∫ ω, ‖y n ω j‖ ^ 2 ∂(Pr n) ≤ H)
    (h2 : ∀ n k, Integrable (fun ω => ‖z n ω k‖ ^ 2) (Pr n) ∧ ∫ ω, ‖z n ω k‖ ^ 2 ∂(Pr n) ≤ H')
    (hμ : Integrable (fun x => ‖x‖ ^ 2) μ) (hν : Integrable (fun x => ‖x‖ ^ 2) ν)
    (Φ : WithLp 2 ((PiLp 2 fun _ : Fin m => E₁) × (PiLp 2 fun _ : Fin m' => E₂)) → ℝ)
    (hΦ : Continuous Φ) (hsq : ∀ ε > 0, ∃ C, ∀ x, |Φ x| ≤ C + ε * ‖x‖ ^ 2) :
    Tendsto (fun n => ∫ ω, Φ (toLp 2 (toLp 2 (y n ω), toLp 2 (z n ω))) ∂(Pr n)) atTop
      (𝓝 (∫ x, Φ x ∂(pi2Law μ ν m m'))) := by
  have hsqc : Continuous fun x : WithLp 2 ((PiLp 2 fun _ : Fin m => E₁) ×
      (PiLp 2 fun _ : Fin m' => E₂)) => ‖x‖ ^ 2 := by fun_prop
  have hmy := fun n => tup_sq (P := Pr n) (y := y n) fun j => (h1 n j).1
  have hmz := fun n => tup_sq (P := Pr n) (y := z n) fun k => (h2 n k).1
  have h := W2.tendsto_integral_subquad hw (H := m * H + m' * H')
    (fun n => (integrable_tup2PM (hy n) (hz n) hsqc).2 (by
      simp_rw [norm_sq_tup2]; exact (hmy n).1.add (hmz n).1))
    (fun n => by
      rw [integral_tup2PM (hy n) (hz n) hsqc]
      simp_rw [norm_sq_tup2]
      rw [integral_add (hmy n).1 (hmz n).1, (hmy n).2, (hmz n).2]
      have a1 : ∑ j, ∫ ω, ‖y n ω j‖ ^ 2 ∂(Pr n) ≤ m * H := by
        calc _ ≤ ∑ _j : Fin m, H := sum_le_sum fun j _ => (h1 n j).2
          _ = _ := by simp
      have a2 : ∑ k, ∫ ω, ‖z n ω k‖ ^ 2 ∂(Pr n) ≤ m' * H' := by
        calc _ ≤ ∑ _k : Fin m', H' := sum_le_sum fun k _ => (h2 n k).2
          _ = _ := by simp
      linarith)
    (integrable_sq_pi2Law _ _ hμ hν m m') hΦ hsq
  simp_rw [integral_tup2PM (hy _) (hz _) hΦ] at h
  exact h

end Gen2

variable {K τ : Type*} [Fintype K] [Fintype τ] [DecidableEq K]

local notation "θs" => Frozen.Core.thS

/-- The bound on `E κ²`: `A = A₀`, `m` levels. -/
noncomputable def κC (A α k : ℝ) (m : ℕ) : ℝ :=
  2 ^ (2 * (m + 1)) * (A ^ (2 * (m + 1)) + (2 * k) ^ (2 * (m + 1)) *
    (2 * 16 ^ (m + 1) * gm (m + 1) * (α ^ (m + 1) + 1)))

namespace PopProb

variable {ΞL ΞR : Type*} [TopologicalSpace ΞL] [MeasurableSpace ΞL] [OpensMeasurableSpace ΞL]
  [SecondCountableTopology ΞL] [TopologicalSpace ΞR] [MeasurableSpace ΞR] [OpensMeasurableSpace ΞR]
  [SecondCountableTopology ΞR]
variable {S : Cols K} (P : PopProb S τ ΞL ΞR)

/-! ### Second moments of the rows -/

section Mom

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

lemma gf0_sq (V : KP S) (ξ : ι → ΞL) (ς : κ → ΞR) :
    ‖(P.inst V ξ ς).base.gf 0‖ ^ 2 = ∑ i, g0sq P.FL (ξ i) + ∑ j, g0sq P.FR (ς j) := by
  rw [← sum_norm_rowL_sq ((P.inst V ξ ς).base.gf 0), Fintype.sum_sum_type]
  congr 1
  · exact sum_congr rfl fun i _ => by rw [RowBase.rowL_gf, map_zero]; rfl
  · exact sum_congr rfl fun j _ => by rw [RowBase.rowL_gf, map_zero]; rfl

/-- `B(X) = A₀ + 2k‖X‖`. -/
noncomputable def Bx (V : KP S) (g : Fin (NC ι κ K + 1) → ℝ) : ℝ :=
  P.A0 V + 2 * (Fintype.card K : ℝ) * hX (ι := ι) (κ := κ) g

/-- **The pointwise bound**: `‖x₁‖² ≤ (B(X)^{m-1})²‖∇f(0)‖²`. -/
lemma normX_sq_le (V : KP S) (hα : (Fintype.card ι : ℝ) / (Fintype.card κ : ℝ) = P.α) (ξ : ι → ΞL) (ς : κ → ΞR)
    (g : Fin (NC ι κ K + 1) → ℝ) :
    ‖(P.inst V ξ ς).core.X (θs 1 g)‖ ^ 2 ≤ (P.Bx V g ^ (S.YL.m - 1)) ^ 2 *
      (∑ i, g0sq P.FL (ξ i) + ∑ j, g0sq P.FR (ς j)) := by
  set I := P.inst V ξ ς
  have hAc : I.Ac ≤ P.A0 V := by
    have h := I.norm_S0_le
    rw [hα] at h
    have h' : ‖(clm I.S0m : EuclideanSpace ℝ ((ι ⊕ κ) × K) →L[ℝ] _)‖ ≤
      ‖(mclm V.χR : EuclideanSpace ℝ K →L[ℝ] EuclideanSpace ℝ K)‖ +
      P.α * ‖(mclm V.χL : EuclideanSpace ℝ K →L[ℝ] EuclideanSpace ℝ K)‖ := h
    exact add_le_add_right h' _
  have hh := hX_nonneg g
  have hA1 := I.one_le_Ac
  have hκ : I.core.κb (θs 1 g) ≤ P.Bx V g ^ (S.YL.m - 1) := by
    refine (I.κ_le ⟨zero_le_one, le_rfl⟩ g).trans ?_
    refine pow_le_pow_left₀ (add_nonneg (zero_le_one.trans hA1) (by positivity)) ?_ _
    unfold Bx; linarith
  have h1 : ‖I.core.X (θs 1 g)‖ ≤ I.core.κb (θs 1 g) * ‖I.data.gradΩ (θs 1 g) 0‖ :=
    I.cdata.norm_X_le I.cH_nonneg I.fderiv_le (θs 1 g)
  have h2 : I.data.gradΩ (θs 1 g) 0 = I.base.gf 0 := by
    rw [CData.gradΩ_zero]
    have : (θs 1 g : Frozen.Par (NC ι κ K)).2.1 = 0 := by simp [Frozen.Core.thS, Frozen.Core.th]
    rw [this, zero_smul, zero_add]
    rfl
  rw [h2] at h1
  have h3 := h1.trans (mul_le_mul_of_nonneg_right hκ (norm_nonneg _))
  calc _ ≤ (P.Bx V g ^ (S.YL.m - 1) * ‖I.base.gf 0‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h3 2
    _ = _ := by rw [mul_pow, P.gf0_sq]

lemma continuous_hX : Continuous fun g : Fin (NC ι κ K + 1) → ℝ => hX (ι := ι) (κ := κ) g :=
  continuous_const.mul (continuous_opF.comp (continuous_pi fun w => continuous_apply _))

/-- `E (B(X)^{m-1})² ≤ κC`. -/
lemma Bx_moment (V : KP S) {Q : Consts ι κ} (hα : Q.α = P.α) :
    Integrable (fun g => (P.Bx V g ^ (S.YL.m - 1)) ^ 2) (gaussPi (NC ι κ K + 1)) ∧
    ∫ g, (P.Bx (ι := ι) (κ := κ) V g ^ (S.YL.m - 1)) ^ 2 ∂(gaussPi (NC ι κ K + 1)) ≤
      κC (P.A0 V) P.α (Fintype.card K) S.YL.m := by
  set q := S.YL.m + 1 with hq
  obtain ⟨i1, m1⟩ := MProb.hX_moment (K := K) Q (q := q) (by omega)
  have hA1 : 1 ≤ P.A0 V := by
    have h0 : 0 ≤ P.α := hα ▸ Q.hα.le
    have h1 : 0 ≤ max P.FL.cB P.FR.cB + Fintype.card τ * (P.C1 * 2) := by
      have a1 : 0 ≤ max P.FL.cB P.FR.cB := le_max_of_le_left P.FL.hcB
      have a2 : 0 ≤ P.C1 := le_max_of_le_left P.FL.hc₁
      positivity
    have h2 := norm_nonneg (mclm V.χR : EuclideanSpace ℝ K →L[ℝ] EuclideanSpace ℝ K)
    have h3 := mul_nonneg h0 (norm_nonneg (mclm V.χL : EuclideanSpace ℝ K →L[ℝ] EuclideanSpace ℝ K))
    unfold A0; linarith
  have hb : ∀ g : Fin (NC ι κ K + 1) → ℝ, (P.Bx (ι := ι) (κ := κ) V g ^ (S.YL.m - 1)) ^ 2 ≤
      2 ^ (2 * q) * (P.A0 V ^ (2 * q) + (2 * (Fintype.card K : ℝ)) ^ (2 * q) *
        hX (ι := ι) (κ := κ) g ^ (2 * q)) := fun g => by
    have hh := hX_nonneg (ι := ι) (κ := κ) (K := K) g
    have hB : 1 ≤ P.Bx (ι := ι) (κ := κ) V g := by
      have : 0 ≤ 2 * (Fintype.card K : ℝ) * hX (ι := ι) (κ := κ) g := by positivity
      unfold Bx; linarith
    rw [← pow_mul]
    refine (pow_le_pow_right₀ hB (show (S.YL.m - 1) * 2 ≤ 2 * q by omega)).trans ?_
    exact add_pow_le' (zero_le_one.trans hA1) (by positivity) hh _
  have j1 := ((integrable_const (P.A0 V ^ (2 * q))).add
    (i1.const_mul ((2 * (Fintype.card K : ℝ)) ^ (2 * q)))).const_mul (2 ^ (2 * q))
  have hc : Continuous fun g : Fin (NC ι κ K + 1) → ℝ => (P.Bx (ι := ι) (κ := κ) V g ^ (S.YL.m - 1)) ^ 2 :=
    ((continuous_const.add (continuous_const.mul continuous_hX)).pow _).pow _
  have hi : Integrable (fun g => (P.Bx (ι := ι) (κ := κ) V g ^ (S.YL.m - 1)) ^ 2) (gaussPi (NC ι κ K + 1)) :=
    j1.mono' hc.aestronglyMeasurable (ae_of_all _ fun g => by
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]; exact hb g)
  refine ⟨hi, (integral_mono hi j1 hb).trans ?_⟩
  simp only [Pi.add_apply]
  rw [integral_const_mul, integral_add (integrable_const _) (i1.const_mul _), integral_const_mul]
  rw [hα] at m1
  have := mul_le_mul_of_nonneg_left m1 (show (0:ℝ) ≤ (2 * (Fintype.card K : ℝ)) ^ (2 * q) by positivity)
  unfold κC
  rw [← hq]
  simp only [integral_const, probReal_univ, one_smul]
  gcongr

/-- The bound on `n⁻¹E‖x₁‖²`. -/
noncomputable def HS (V : KP S) : ℝ := κC (P.A0 V) P.α (Fintype.card K) S.YL.m *
  ((∫ ξ, g0sq P.FL ξ ∂P.PL) + P.α⁻¹ * ∫ ς, g0sq P.FR ς ∂P.PR)

/-- **`E‖x₁‖² ≤ C n` over the row inputs and `X`**, without a good event. -/
theorem row_sq_total {Q : Consts ι κ} (hα : Q.α = P.α) (mL : Integrable (g0sq P.FL) P.PL)
    (mR : Integrable (g0sq P.FR) P.PR) :
    Integrable (fun q : ((ι → ΞL) × (κ → ΞR)) × (Fin (NC ι κ K + 1) → ℝ) =>
      ‖(P.inst P.fp q.1.1 q.1.2).core.X (θs 1 q.2)‖ ^ 2) (P.PJ ι κ) ∧
    ∫ q : ((ι → ΞL) × (κ → ΞR)) × (Fin (NC ι κ K + 1) → ℝ),
      ‖(P.inst P.fp q.1.1 q.1.2).core.X (θs 1 q.2)‖ ^ 2 ∂(P.PJ ι κ) ≤ Fintype.card ι * P.HS P.fp := by
  have := P.pL
  have := P.pR
  have hr : (Fintype.card ι : ℝ) / (Fintype.card κ : ℝ) = P.α := by rw [← hα]; exact np_ratio Q
  obtain ⟨b1, b2⟩ := P.Bx_moment (ι := ι) (κ := κ) P.fp hα
  set PP := (Measure.pi fun _ : ι => P.PL).prod (Measure.pi fun _ : κ => P.PR) with hPP
  have eL : ∀ i, MeasurePreserving (fun w : (ι → ΞL) × (κ → ΞR) => w.1 i) PP P.PL := fun i =>
    (measurePreserving_eval (fun _ => P.PL) i).comp measurePreserving_fst
  have eR : ∀ j, MeasurePreserving (fun w : (ι → ΞL) × (κ → ΞR) => w.2 j) PP P.PR := fun j =>
    (measurePreserving_eval (fun _ => P.PR) j).comp measurePreserving_snd
  have iL : ∀ i, Integrable (fun w : (ι → ΞL) × (κ → ΞR) => g0sq P.FL (w.1 i)) PP := fun i =>
    (eL i).integrable_comp_of_integrable mL
  have iR : ∀ j, Integrable (fun w : (ι → ΞL) × (κ → ΞR) => g0sq P.FR (w.2 j)) PP := fun j =>
    (eR j).integrable_comp_of_integrable mR
  have vL : ∀ i, ∫ w, g0sq P.FL (w.1 i) ∂PP = ∫ ξ, g0sq P.FL ξ ∂P.PL := fun i => by
    rw [← (eL i).map_eq, integral_map (eL i).measurable.aemeasurable
      (continuous_g0sq _).measurable.aestronglyMeasurable]
  have vR : ∀ j, ∫ w, g0sq P.FR (w.2 j) ∂PP = ∫ ς, g0sq P.FR ς ∂P.PR := fun j => by
    rw [← (eR j).map_eq, integral_map (eR j).measurable.aemeasurable
      (continuous_g0sq _).measurable.aestronglyMeasurable]
  have sL : Integrable (fun w : (ι → ΞL) × (κ → ΞR) => ∑ i, g0sq P.FL (w.1 i)) PP :=
    integrable_finsetSum _ fun i _ => iL i
  have sR : Integrable (fun w : (ι → ΞL) × (κ → ΞR) => ∑ j, g0sq P.FR (w.2 j)) PP :=
    integrable_finsetSum _ fun j _ => iR j
  have hprod := (sL.add sR).mul_prod b1
  have hX : Continuous fun q : ((ι → ΞL) × (κ → ΞR)) × (Fin (NC ι κ K + 1) → ℝ) =>
      ‖(P.inst P.fp q.1.1 q.1.2).core.X (θs 1 q.2)‖ ^ 2 := by
    have e : (fun q : ((ι → ΞL) × (κ → ΞR)) × (Fin (NC ι κ K + 1) → ℝ) =>
        ‖(P.inst P.fp q.1.1 q.1.2).core.X (θs 1 q.2)‖ ^ 2) = fun q => ∑ r, ‖P.rows q r‖ ^ 2 :=
      funext fun q => (sum_norm_rowL_sq _).symm
    rw [e]
    exact continuous_finsetSum _ fun r _ => (P.continuous_rows r).norm.pow 2
  have hle : ∀ q : ((ι → ΞL) × (κ → ΞR)) × (Fin (NC ι κ K + 1) → ℝ),
      ‖(P.inst P.fp q.1.1 q.1.2).core.X (θs 1 q.2)‖ ^ 2 ≤
        (∑ i, g0sq P.FL (q.1.1 i) + ∑ j, g0sq P.FR (q.1.2 j)) * (P.Bx P.fp q.2 ^ (S.YL.m - 1)) ^ 2 := fun q =>
    (P.normX_sq_le P.fp hr q.1.1 q.1.2 q.2).trans (le_of_eq (mul_comm _ _))
  have hi := hprod.mono' hX.measurable.aestronglyMeasurable (ae_of_all _ fun q => by
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]; exact hle q)
  refine ⟨hi, (integral_mono hi hprod hle).trans ?_⟩
  have e0 := integral_prod_mul (μ := PP) (ν := gaussPi (NC ι κ K + 1))
    (fun w => ∑ i, g0sq P.FL (w.1 i) + ∑ j, g0sq P.FR (w.2 j))
    (fun g => (P.Bx (ι := ι) (κ := κ) P.fp g ^ (S.YL.m - 1)) ^ 2)
  refine (le_of_eq e0).trans ?_
  have e1 : ∫ w, (∑ i, g0sq P.FL (w.1 i) + ∑ j, g0sq P.FR (w.2 j)) ∂PP =
      Fintype.card ι * ((∫ ξ, g0sq P.FL ξ ∂P.PL) + P.α⁻¹ * ∫ ς, g0sq P.FR ς ∂P.PR) := by
    rw [integral_add sL sR, integral_finsetSum _ fun i _ => iL i, integral_finsetSum _ fun j _ => iR j]
    simp only [vL, vR, sum_const, card_univ, nsmul_eq_mul]
    have hp : (Fintype.card κ : ℝ) = Fintype.card ι * P.α⁻¹ := by
      rw [Q.hnp, ← hα]; have := Q.hα; field_simp
    rw [hp]; ring
  rw [e1]
  have h0 : 0 ≤ (Fintype.card ι : ℝ) * ((∫ ξ, g0sq P.FL ξ ∂P.PL) + P.α⁻¹ * ∫ ς, g0sq P.FR ς ∂P.PR) := by
    have a1 := integral_nonneg (μ := P.PL) fun ξ => g0sq_nonneg P.FL ξ
    have a2 := integral_nonneg (μ := P.PR) fun ξ => g0sq_nonneg P.FR ξ
    have a3 : 0 < P.α := hα ▸ Q.hα
    positivity
  refine (mul_le_mul_of_nonneg_left b2 h0).trans (le_of_eq ?_)
  unfold HS; ring

/-- **Second moment of one `L`-row**, over the row inputs and `X`. -/
theorem rowL_sq [Nonempty ι] {Q : Consts ι κ} (hα : Q.α = P.α) (mL : Integrable (g0sq P.FL) P.PL)
    (mR : Integrable (g0sq P.FR) P.PR) (i : ι) :
    Integrable (fun q => ‖P.rows q (Sum.inl i : ι ⊕ κ)‖ ^ 2) (P.PJ ι κ) ∧
      ∫ q, ‖P.rows q (Sum.inl i : ι ⊕ κ)‖ ^ 2 ∂(P.PJ ι κ) ≤ P.HS P.fp := by
  obtain ⟨hI, hM⟩ := P.row_sq_total hα mL mR
  have hc : (0:ℝ) < Fintype.card ι := Nat.cast_pos.2 Fintype.card_pos
  have hm : ∀ i : ι, Measurable fun q : ((ι → ΞL) × (κ → ΞR)) × (Fin (NC ι κ K + 1) → ℝ) =>
      P.rows q (Sum.inl i : ι ⊕ κ) := fun i => (P.continuous_rows _).measurable
  have hpt : ∀ q : ((ι → ΞL) × (κ → ΞR)) × (Fin (NC ι κ K + 1) → ℝ),
      ∑ i, ‖P.rows q (Sum.inl i : ι ⊕ κ)‖ ^ 2 ≤ ‖(P.inst P.fp q.1.1 q.1.2).core.X (θs 1 q.2)‖ ^ 2 := fun q => by
    rw [← sum_norm_rowL_sq, Fintype.sum_sum_type]
    exact le_add_of_nonneg_right (sum_nonneg fun _ _ => sq_nonneg _)
  have hi : ∀ i : ι, Integrable (fun q => ‖P.rows q (Sum.inl i : ι ⊕ κ)‖ ^ 2) (P.PJ ι κ) := fun i =>
    hI.mono' ((hm i).norm.pow_const 2).aestronglyMeasurable (ae_of_all _ fun q => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact (single_le_sum (f := fun i => ‖P.rows q (Sum.inl i : ι ⊕ κ)‖ ^ 2)
        (fun _ _ => sq_nonneg _) (mem_univ i)).trans (hpt q))
  refine ⟨hi i, ?_⟩
  rw [exch_avg hm P.exchL (h := fun a => ‖a‖ ^ 2) (by fun_prop) hi i, integral_const_mul]
  have h1 := (integral_mono (integrable_finsetSum _ fun i _ => hi i) hI hpt).trans hM
  exact (mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 hc.le)).trans (le_of_eq
    (by rw [← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul]))

/-- **Second moment of one `R`-row**, over the row inputs and `X`. -/
theorem rowR_sq [Nonempty κ] {Q : Consts ι κ} (hα : Q.α = P.α) (mL : Integrable (g0sq P.FL) P.PL)
    (mR : Integrable (g0sq P.FR) P.PR) (i : κ) :
    Integrable (fun q => ‖P.rows q (Sum.inr i : ι ⊕ κ)‖ ^ 2) (P.PJ ι κ) ∧
      ∫ q, ‖P.rows q (Sum.inr i : ι ⊕ κ)‖ ^ 2 ∂(P.PJ ι κ) ≤ P.α * P.HS P.fp := by
  obtain ⟨hI, hM⟩ := P.row_sq_total hα mL mR
  have hc : (0:ℝ) < Fintype.card κ := Nat.cast_pos.2 Fintype.card_pos
  have hm : ∀ i : κ, Measurable fun q : ((ι → ΞL) × (κ → ΞR)) × (Fin (NC ι κ K + 1) → ℝ) =>
      P.rows q (Sum.inr i : ι ⊕ κ) := fun i => (P.continuous_rows _).measurable
  have hpt : ∀ q : ((ι → ΞL) × (κ → ΞR)) × (Fin (NC ι κ K + 1) → ℝ),
      ∑ i, ‖P.rows q (Sum.inr i : ι ⊕ κ)‖ ^ 2 ≤ ‖(P.inst P.fp q.1.1 q.1.2).core.X (θs 1 q.2)‖ ^ 2 := fun q => by
    rw [← sum_norm_rowL_sq, Fintype.sum_sum_type]
    exact le_add_of_nonneg_left (sum_nonneg fun _ _ => sq_nonneg _)
  have hi : ∀ i : κ, Integrable (fun q => ‖P.rows q (Sum.inr i : ι ⊕ κ)‖ ^ 2) (P.PJ ι κ) := fun i =>
    hI.mono' ((hm i).norm.pow_const 2).aestronglyMeasurable (ae_of_all _ fun q => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact (single_le_sum (f := fun i => ‖P.rows q (Sum.inr i : ι ⊕ κ)‖ ^ 2)
        (fun _ _ => sq_nonneg _) (mem_univ i)).trans (hpt q))
  refine ⟨hi i, ?_⟩
  rw [exch_avg hm P.exchR (h := fun a => ‖a‖ ^ 2) (by fun_prop) hi i, integral_const_mul]
  have h1 := (integral_mono (integrable_finsetSum _ fun i _ => hi i) hI hpt).trans hM
  exact (mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 hc.le)).trans (le_of_eq
    (by rw [Q.hnp, hα]; field_simp))

/-- **Joint exchangeability of the `L`- and the `R`-rows.** -/
lemma exch2_rows : Exch2 (P.PJ ι κ) (fun q (i : ι) => P.rows q (Sum.inl i))
    (fun q (j : κ) => P.rows q (Sum.inr j)) := fun σ ρ =>
  exch2_of_mp (P.mp_permΩ σ ρ) (measurable_pi_iff.2 fun i => (P.continuous_rows _).measurable)
    (measurable_pi_iff.2 fun j => (P.continuous_rows _).measurable) σ ρ
    (fun q => funext fun i => P.rows_perm σ ρ q (Sum.inl i))
    (fun q => funext fun j => P.rows_perm σ ρ q (Sum.inr j))

end Mom

/-! ### Chaos -/

section Chaos2

variable {P}
variable {ι κ : ℕ → Type*} [∀ n, Fintype (ι n)] [∀ n, Fintype (κ n)]
  [∀ n, DecidableEq (ι n)] [∀ n, DecidableEq (κ n)] [∀ n, Nonempty (ι n)] [∀ n, Nonempty (κ n)]

/-- `chaos2_weak` with explicit instances. -/
lemma chaos2_aux {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    [MeasurableSpace E₁] [BorelSpace E₁] [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂]
    [FiniteDimensional ℝ E₂] [MeasurableSpace E₂] [BorelSpace E₂]
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {Pr : ∀ n, Measure (Ω n)}
    (hP : ∀ n, IsProbabilityMeasure (Pr n)) (Y : ∀ n, Ω n → ι n → E₁) (Z : ∀ n, Ω n → κ n → E₂)
    (hY : ∀ n i, Measurable fun ω => Y n ω i) (hZ : ∀ n j, Measurable fun ω => Z n ω j)
    (hex : ∀ n, Exch2 (Pr n) (Y n) (Z n))
    (hn : Tendsto (fun n => (Fintype.card (ι n) : ℝ)) atTop atTop)
    (hp : Tendsto (fun n => (Fintype.card (κ n) : ℝ)) atTop atTop)
    {μ : Measure E₁} [IsProbabilityMeasure μ] {ν : Measure E₂} [IsProbabilityMeasure ν]
    (hY' : ∀ (g : E₁ → ℝ) (M : ℝ), Continuous g → (∀ x, |g x| ≤ M) → ConvP Pr (fun n ω => empM (Y n ω)) μ g)
    (hZ' : ∀ (g : E₂ → ℝ) (M : ℝ), Continuous g → (∀ x, |g x| ≤ M) → ConvP Pr (fun n ω => empM (Z n ω)) ν g)
    {m m' : ℕ} (e : ∀ n, Fin m → ι n) (he : ∀ n, Function.Injective (e n))
    (e' : ∀ n, Fin m' → κ n) (he' : ∀ n, Function.Injective (e' n)) :
    Tendsto (fun n => W2.tup2PM (Pr n) (fun ω j => Y n ω (e n j)) (fun ω k => Z n ω (e' n k))) atTop
      (𝓝 (W2.pi2PM μ ν m m')) :=
  W2.chaos2_weak hP Y Z hY hZ hex hn hp hY' hZ' e he e' he'

/-- **`cor:chaos` for an MSR action, jointly for `L`- and `R`-rows, weak convergence.** -/
theorem chaosLR_weak (Z : P.Sizes ι κ)  {m m' : ℕ} (e : ∀ n, Fin m → ι n)
    (he : ∀ n, Function.Injective (e n)) (e' : ∀ n, Fin m' → κ n) (he' : ∀ n, Function.Injective (e' n)) :
    haveI : ∀ n, IsProbabilityMeasure (P.PJ (ι n) (κ n)) := fun n => P.PJ_prob
    Tendsto (fun n => W2.tup2PM (P.PJ (ι n) (κ n)) (fun q i => P.rows q (Sum.inl (e n i)))
      (fun q k => P.rows q (Sum.inr (e' n k)))) atTop (𝓝 (W2.pi2PM P.limL P.limR m m')) := by
  have hP : ∀ n, IsProbabilityMeasure (P.PJ (ι n) (κ n)) := fun n => P.PJ_prob
  have hwL := (weakL Z).1
  have hwR := (weakR Z).1
  have hmL : ∀ n (i : ι n), Measurable fun q : ((ι n → ΞL) × (κ n → ΞR)) × (Fin (NC (ι n) (κ n) K + 1) → ℝ) =>
    P.rows q (Sum.inl i) := fun n i => (P.continuous_rows _).measurable
  have hmR : ∀ n (j : κ n), Measurable fun q : ((ι n → ΞL) × (κ n → ΞR)) × (Fin (NC (ι n) (κ n) K + 1) → ℝ) =>
    P.rows q (Sum.inr j) := fun n j => (P.continuous_rows _).measurable
  have hex : ∀ n, Exch2 (P.PJ (ι n) (κ n)) (fun q (i : ι n) => P.rows q (Sum.inl i))
    (fun q (j : κ n) => P.rows q (Sum.inr j)) := fun n => P.exch2_rows
  exact chaos2_aux hP _ _ hmL hmR hex Z.hn Z.hp hwL hwR e he e' he'

/-- **`cor:chaos` for an MSR action, jointly for `L`- and `R`-rows: bounded test functions, continuous a.e.** -/
theorem chaosLR_aecont (Z : P.Sizes ι κ)  {m m' : ℕ} (e : ∀ n, Fin m → ι n)
    (he : ∀ n, Function.Injective (e n)) (e' : ∀ n, Fin m' → κ n) (he' : ∀ n, Function.Injective (e' n))
    (Φ : WithLp 2 ((PiLp 2 fun _ : Fin m => EuclideanSpace ℝ K) × (PiLp 2 fun _ : Fin m' => EuclideanSpace ℝ K)) → ℝ)
    (hΦm : Measurable Φ) {M : ℝ} (hM : ∀ x, |Φ x| ≤ M)
    (hc : ∀ᵐ x ∂(pi2Law P.limL P.limR m m'), ContinuousAt Φ x) :
    Tendsto (fun n => ∫ q, Φ (toLp 2 (toLp 2 fun i => P.rows q (Sum.inl (e n i)), toLp 2 fun k => P.rows q (Sum.inr (e' n k)))) ∂(P.PJ (ι n) (κ n)))
      atTop (𝓝 (∫ x, Φ x ∂(pi2Law P.limL P.limR m m'))) := by
  have hP : ∀ n, IsProbabilityMeasure (P.PJ (ι n) (κ n)) := fun n => P.PJ_prob
  have hwL := (weakL Z).1
  have hwR := (weakR Z).1
  have hmL : ∀ n (i : ι n), Measurable fun q : ((ι n → ΞL) × (κ n → ΞR)) × (Fin (NC (ι n) (κ n) K + 1) → ℝ) =>
    P.rows q (Sum.inl i) := fun n i => (P.continuous_rows _).measurable
  have hmR : ∀ n (j : κ n), Measurable fun q : ((ι n → ΞL) × (κ n → ΞR)) × (Fin (NC (ι n) (κ n) K + 1) → ℝ) =>
    P.rows q (Sum.inr j) := fun n j => (P.continuous_rows _).measurable
  have hex : ∀ n, Exch2 (P.PJ (ι n) (κ n)) (fun q (i : ι n) => P.rows q (Sum.inl i))
    (fun q (j : κ n) => P.rows q (Sum.inr j)) := fun n => P.exch2_rows
  exact W2.chaos2_aecont hP _ _ hmL hmR hex Z.hn Z.hp hwL hwR e he e' he' Φ hΦm hM hc

/-- **`cor:chaos` for an MSR action, jointly for `L`- and `R`-rows: continuous test functions of subquadratic growth**, `|Φ| ≤ C_ε + ε‖x‖²` for every `ε > 0`. -/
theorem chaosLR_subquad (Z : P.Sizes ι κ)  {m m' : ℕ} (e : ∀ n, Fin m → ι n)
    (he : ∀ n, Function.Injective (e n)) (e' : ∀ n, Fin m' → κ n) (he' : ∀ n, Function.Injective (e' n))
    (Φ : WithLp 2 ((PiLp 2 fun _ : Fin m => EuclideanSpace ℝ K) × (PiLp 2 fun _ : Fin m' => EuclideanSpace ℝ K)) → ℝ)
    (hΦ : Continuous Φ) (hsq : ∀ ε > 0, ∃ C, ∀ x, |Φ x| ≤ C + ε * ‖x‖ ^ 2) :
    Tendsto (fun n => ∫ q, Φ (toLp 2 (toLp 2 fun i => P.rows q (Sum.inl (e n i)), toLp 2 fun k => P.rows q (Sum.inr (e' n k)))) ∂(P.PJ (ι n) (κ n)))
      atTop (𝓝 (∫ x, Φ x ∂(pi2Law P.limL P.limR m m'))) := by
  have hP : ∀ n, IsProbabilityMeasure (P.PJ (ι n) (κ n)) := fun n => P.PJ_prob
  have := P.pL
  have := P.pR
  have hwL := (weakL Z).1
  have hwR := (weakR Z).1
  have hmL : ∀ n (i : ι n), Measurable fun q : ((ι n → ΞL) × (κ n → ΞR)) × (Fin (NC (ι n) (κ n) K + 1) → ℝ) =>
    P.rows q (Sum.inl i) := fun n i => (P.continuous_rows _).measurable
  have hmR : ∀ n (j : κ n), Measurable fun q : ((ι n → ΞL) × (κ n → ΞR)) × (Fin (NC (ι n) (κ n) K + 1) → ℝ) =>
    P.rows q (Sum.inr j) := fun n j => (P.continuous_rows _).measurable
  have hex : ∀ n, Exch2 (P.PJ (ι n) (κ n)) (fun q (i : ι n) => P.rows q (Sum.inl i))
    (fun q (j : κ n) => P.rows q (Sum.inr j)) := fun n => P.exch2_rows
  exact chaos2_subquad (Pr := fun n => P.PJ (ι n) (κ n))
    (y := fun n q i => P.rows q (Sum.inl (e n i))) (z := fun n q k => P.rows q (Sum.inr (e' n k)))
    (fun n => measurable_pi_iff.2 fun i => hmL n _) (fun n => measurable_pi_iff.2 fun k => hmR n _)
    (chaos2_aux hP _ _ hmL hmR hex Z.hn Z.hp hwL hwR e he e' he')
    (fun n i => P.rowL_sq (Q := P.cst Z.hα 0 (Z.hnp n) (one_le_card (ι n))) rfl
      (Z.mL.integrable one_le_two) (Z.mR.integrable one_le_two) _)
    (fun n k => P.rowR_sq (Q := P.cst Z.hα 0 (Z.hnp n) (one_le_card (ι n))) rfl
      (Z.mL.integrable one_le_two) (Z.mR.integrable one_le_two) _)
    (sq_of_one (integrable_sq_lawF P.FL P.fp.QR P.PL P.fp.sokL Z.mL))
    (sq_of_one (integrable_sq_lawF P.FR (P.α • P.fp.QL) P.PR (P.fp.sokR P.α) Z.mR)) Φ hΦ hsq

/-! ### With the row inputs -/

variable {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  [MeasurableSpace E₁] [BorelSpace E₁] [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂]
  [FiniteDimensional ℝ E₂] [MeasurableSpace E₂] [BorelSpace E₂]

variable (P) in
/-- The pairs `(j(input), row)` in the Euclidean space `E × ℝ^k`, `L`-rows. -/
noncomputable def pairEL (j : ΞL → E₁) {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (q : ((ι → ΞL) × (κ → ΞR)) × (Fin (NC ι κ K + 1) → ℝ)) (i : ι) : WithLp 2 (E₁ × EuclideanSpace ℝ K) :=
  toLp 2 (P.pairJL j q i)

variable (P) in
/-- The limit law of `pairEL`. -/
noncomputable def limEL (j : ΞL → E₁) : Measure (WithLp 2 (E₁ × EuclideanSpace ℝ K)) :=
  (P.limJLj j).map (toLp 2)

lemma limEL_prob {j : ΞL → E₁} (hj : Continuous j) : IsProbabilityMeasure (P.limEL j) := by
  have := limJLj_prob (P := P) hj
  unfold limEL
  exact (Measure.isProbabilityMeasure_map_iff (WithLp.measurable_toLp 2 _).aemeasurable).2 inferInstance

lemma measurable_pairEL {j : ΞL → E₁} (hj : Continuous j) {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (i : ι) :
    Measurable fun q : ((ι → ΞL) × (κ → ΞR)) × (Fin (NC ι κ K + 1) → ℝ) => P.pairEL j q i :=
  (WithLp.measurable_toLp 2 _).comp ((cont_jL hj).comp (continuous_pairL i)).measurable

lemma convEL (Z : P.Sizes ι κ) {j : ΞL → E₁} (hj : Continuous j)
    (g : WithLp 2 (E₁ × EuclideanSpace ℝ K) → ℝ) (M : ℝ) (hg : Continuous g) (hM : ∀ x, |g x| ≤ M) :
    ConvP (fun n => P.PJ (ι n) (κ n)) (fun n q => empM (P.pairEL j q)) (P.limEL j) g := by
  have hgc : Continuous (g ∘ toLp 2) := hg.comp (WithLp.prod_continuous_toLp 2 _ _)
  refine convP_congr (f := g ∘ toLp 2) (fun n q => ?_) ?_ ((weakJL Z hj).1 _ M hgc.measurable
    (fun q => hM _) (ae_of_all _ fun q => hgc.continuousAt))
  · rw [integral_empM, integral_empM]; rfl
  · rw [limEL, integral_map (WithLp.measurable_toLp 2 _).aemeasurable hg.aestronglyMeasurable]; rfl

lemma pairEL_sq (Z : P.Sizes ι κ) {j : ΞL → E₁} (hj : Continuous j)
    (h2 : Integrable (fun x => ‖j x‖ ^ 2) P.PL) (n : ℕ) (i : ι n) :
    Integrable (fun q => ‖P.pairEL j q i‖ ^ 2) (P.PJ (ι n) (κ n)) ∧
      ∫ q, ‖P.pairEL j q i‖ ^ 2 ∂(P.PJ (ι n) (κ n)) ≤ ∫ x, ‖j x‖ ^ 2 ∂P.PL + P.HS P.fp := by
  have := P.pL
  have := P.pR
  have e : (fun q : ((ι n → ΞL) × (κ n → ΞR)) × (Fin (NC (ι n) (κ n) K + 1) → ℝ) => ‖P.pairEL j q i‖ ^ 2) =
      fun q => ‖j (q.1.1 i)‖ ^ 2 + ‖P.rows q (Sum.inl i)‖ ^ 2 :=
    funext fun q => by rw [pairEL, WithLp.prod_norm_sq_eq_of_L2]; rfl
  have hmp : MeasurePreserving (fun q : ((ι n → ΞL) × (κ n → ΞR)) × (Fin (NC (ι n) (κ n) K + 1) → ℝ) =>
      q.1.1 i) (P.PJ (ι n) (κ n)) P.PL :=
    (measurePreserving_eval (fun _ => P.PL) i).comp (measurePreserving_fst.comp measurePreserving_fst)
  have h1 : Integrable (fun q : ((ι n → ΞL) × (κ n → ΞR)) × (Fin (NC (ι n) (κ n) K + 1) → ℝ) =>
      ‖j (q.1.1 i)‖ ^ 2) (P.PJ (ι n) (κ n)) := hmp.integrable_comp_of_integrable h2
  have h1e : ∫ q : ((ι n → ΞL) × (κ n → ΞR)) × (Fin (NC (ι n) (κ n) K + 1) → ℝ), ‖j (q.1.1 i)‖ ^ 2
      ∂(P.PJ (ι n) (κ n)) = ∫ x, ‖j x‖ ^ 2 ∂P.PL :=
    (integral_map hmp.measurable.aemeasurable (f := fun x => ‖j x‖ ^ 2)
      (by fun_prop : Continuous fun x => ‖j x‖ ^ 2).measurable.aestronglyMeasurable).symm.trans
      (congrArg (fun ν => ∫ x, ‖j x‖ ^ 2 ∂ν) hmp.map_eq)
  obtain ⟨h3, h3e⟩ := P.rowL_sq (Q := P.cst Z.hα 0 (Z.hnp n) (one_le_card (ι n))) rfl
    (Z.mL.integrable one_le_two) (Z.mR.integrable one_le_two) i
  rw [e]
  refine ⟨h1.add h3, ?_⟩
  rw [integral_add h1 h3, h1e]; linarith

lemma integrable_sq_limEL (Z : P.Sizes ι κ) {j : ΞL → E₁} (hj : Continuous j)
    (h2 : Integrable (fun x => ‖j x‖ ^ 2) P.PL) : Integrable (fun x => ‖x‖ ^ 2) (P.limEL j) := by
  have := P.pL
  have := limJLj_prob (P := P) hj
  have hc : Continuous fun x : WithLp 2 (E₁ × EuclideanSpace ℝ K) => ‖x‖ ^ 2 := by fun_prop
  refine (integrable_map_measure hc.aestronglyMeasurable (WithLp.measurable_toLp 2 _).aemeasurable).2 ?_
  obtain ⟨i1, i2⟩ := integrable_pairSq (J := P.limJLj j)
    (by rw [limJLj_fst hj]
        exact (integrable_map_measure (cont_nsq _).aestronglyMeasurable hj.measurable.aemeasurable).2 h2)
    (by rw [limJLj_snd hj]
        exact sq_of_one (integrable_sq_lawF P.FL P.fp.QR P.PL P.fp.sokL Z.mL))
  refine (i1.add i2).congr (Filter.Eventually.of_forall fun q => ?_)
  simp only [Function.comp, WithLp.prod_norm_sq_eq_of_L2]; rfl

variable (P) in
/-- The pairs `(j(input), row)` in the Euclidean space `E × ℝ^k`, `R`-rows. -/
noncomputable def pairER (j : ΞR → E₂) {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (q : ((ι → ΞL) × (κ → ΞR)) × (Fin (NC ι κ K + 1) → ℝ)) (i : κ) : WithLp 2 (E₂ × EuclideanSpace ℝ K) :=
  toLp 2 (P.pairJR j q i)

variable (P) in
/-- The limit law of `pairER`. -/
noncomputable def limER (j : ΞR → E₂) : Measure (WithLp 2 (E₂ × EuclideanSpace ℝ K)) :=
  (P.limJRj j).map (toLp 2)

lemma limER_prob {j : ΞR → E₂} (hj : Continuous j) : IsProbabilityMeasure (P.limER j) := by
  have := limJRj_prob (P := P) hj
  unfold limER
  exact (Measure.isProbabilityMeasure_map_iff (WithLp.measurable_toLp 2 _).aemeasurable).2 inferInstance

lemma measurable_pairER {j : ΞR → E₂} (hj : Continuous j) {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (i : κ) :
    Measurable fun q : ((ι → ΞL) × (κ → ΞR)) × (Fin (NC ι κ K + 1) → ℝ) => P.pairER j q i :=
  (WithLp.measurable_toLp 2 _).comp ((cont_jR hj).comp (continuous_pairR i)).measurable

lemma convER (Z : P.Sizes ι κ) {j : ΞR → E₂} (hj : Continuous j)
    (g : WithLp 2 (E₂ × EuclideanSpace ℝ K) → ℝ) (M : ℝ) (hg : Continuous g) (hM : ∀ x, |g x| ≤ M) :
    ConvP (fun n => P.PJ (ι n) (κ n)) (fun n q => empM (P.pairER j q)) (P.limER j) g := by
  have hgc : Continuous (g ∘ toLp 2) := hg.comp (WithLp.prod_continuous_toLp 2 _ _)
  refine convP_congr (f := g ∘ toLp 2) (fun n q => ?_) ?_ ((weakJR Z hj).1 _ M hgc.measurable
    (fun q => hM _) (ae_of_all _ fun q => hgc.continuousAt))
  · rw [integral_empM, integral_empM]; rfl
  · rw [limER, integral_map (WithLp.measurable_toLp 2 _).aemeasurable hg.aestronglyMeasurable]; rfl

lemma pairER_sq (Z : P.Sizes ι κ) {j : ΞR → E₂} (hj : Continuous j)
    (h2 : Integrable (fun x => ‖j x‖ ^ 2) P.PR) (n : ℕ) (i : κ n) :
    Integrable (fun q => ‖P.pairER j q i‖ ^ 2) (P.PJ (ι n) (κ n)) ∧
      ∫ q, ‖P.pairER j q i‖ ^ 2 ∂(P.PJ (ι n) (κ n)) ≤ ∫ x, ‖j x‖ ^ 2 ∂P.PR + P.α * P.HS P.fp := by
  have := P.pL
  have := P.pR
  have e : (fun q : ((ι n → ΞL) × (κ n → ΞR)) × (Fin (NC (ι n) (κ n) K + 1) → ℝ) => ‖P.pairER j q i‖ ^ 2) =
      fun q => ‖j (q.1.2 i)‖ ^ 2 + ‖P.rows q (Sum.inr i)‖ ^ 2 :=
    funext fun q => by rw [pairER, WithLp.prod_norm_sq_eq_of_L2]; rfl
  have hmp : MeasurePreserving (fun q : ((ι n → ΞL) × (κ n → ΞR)) × (Fin (NC (ι n) (κ n) K + 1) → ℝ) =>
      q.1.2 i) (P.PJ (ι n) (κ n)) P.PR :=
    (measurePreserving_eval (fun _ => P.PR) i).comp (measurePreserving_snd.comp measurePreserving_fst)
  have h1 : Integrable (fun q : ((ι n → ΞL) × (κ n → ΞR)) × (Fin (NC (ι n) (κ n) K + 1) → ℝ) =>
      ‖j (q.1.2 i)‖ ^ 2) (P.PJ (ι n) (κ n)) := hmp.integrable_comp_of_integrable h2
  have h1e : ∫ q : ((ι n → ΞL) × (κ n → ΞR)) × (Fin (NC (ι n) (κ n) K + 1) → ℝ), ‖j (q.1.2 i)‖ ^ 2
      ∂(P.PJ (ι n) (κ n)) = ∫ x, ‖j x‖ ^ 2 ∂P.PR :=
    (integral_map hmp.measurable.aemeasurable (f := fun x => ‖j x‖ ^ 2)
      (by fun_prop : Continuous fun x => ‖j x‖ ^ 2).measurable.aestronglyMeasurable).symm.trans
      (congrArg (fun ν => ∫ x, ‖j x‖ ^ 2 ∂ν) hmp.map_eq)
  obtain ⟨h3, h3e⟩ := P.rowR_sq (Q := P.cst Z.hα 0 (Z.hnp n) (one_le_card (ι n))) rfl
    (Z.mL.integrable one_le_two) (Z.mR.integrable one_le_two) i
  rw [e]
  refine ⟨h1.add h3, ?_⟩
  rw [integral_add h1 h3, h1e]; linarith

lemma integrable_sq_limER (Z : P.Sizes ι κ) {j : ΞR → E₂} (hj : Continuous j)
    (h2 : Integrable (fun x => ‖j x‖ ^ 2) P.PR) : Integrable (fun x => ‖x‖ ^ 2) (P.limER j) := by
  have := P.pR
  have := limJRj_prob (P := P) hj
  have hc : Continuous fun x : WithLp 2 (E₂ × EuclideanSpace ℝ K) => ‖x‖ ^ 2 := by fun_prop
  refine (integrable_map_measure hc.aestronglyMeasurable (WithLp.measurable_toLp 2 _).aemeasurable).2 ?_
  obtain ⟨i1, i2⟩ := integrable_pairSq (J := P.limJRj j)
    (by rw [limJRj_fst hj]
        exact (integrable_map_measure (cont_nsq _).aestronglyMeasurable hj.measurable.aemeasurable).2 h2)
    (by rw [limJRj_snd hj]
        exact sq_of_one (integrable_sq_lawF P.FR (P.α • P.fp.QL) P.PR (P.fp.sokR P.α) Z.mR))
  refine (i1.add i2).congr (Filter.Eventually.of_forall fun q => ?_)
  simp only [Function.comp, WithLp.prod_norm_sq_eq_of_L2]; rfl

lemma exch2_pairE {j : ΞL → E₁} (hj : Continuous j) {j' : ΞR → E₂} (hj' : Continuous j') {ι κ : Type*}
    [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] :
    Exch2 (P.PJ ι κ) (P.pairEL j) (P.pairER j') := fun σ ρ =>
  exch2_of_mp (P.mp_permΩ σ ρ) (measurable_pi_iff.2 fun i => measurable_pairEL hj i)
    (measurable_pi_iff.2 fun k => measurable_pairER hj' k) σ ρ
    (fun q => funext fun i => by
      simp only [pairEL, pairJL, pairL, P.rows_perm σ ρ q, Function.comp]; rfl)
    (fun q => funext fun k => by
      simp only [pairER, pairJR, pairR, P.rows_perm σ ρ q, Function.comp]; rfl)

/-- **`cor:chaos` for an MSR action with the row inputs, jointly for `L`- and `R`-rows, weak convergence.** -/
theorem chaosJ_weak (Z : P.Sizes ι κ) {j : ΞL → E₁} (hj : Continuous j) {j' : ΞR → E₂} (hj' : Continuous j') {m m' : ℕ} (e : ∀ n, Fin m → ι n)
    (he : ∀ n, Function.Injective (e n)) (e' : ∀ n, Fin m' → κ n) (he' : ∀ n, Function.Injective (e' n)) :
    haveI : ∀ n, IsProbabilityMeasure (P.PJ (ι n) (κ n)) := fun n => P.PJ_prob
    haveI := limEL_prob (P := P) hj
    haveI := limER_prob (P := P) hj'
    Tendsto (fun n => W2.tup2PM (P.PJ (ι n) (κ n)) (fun q i => P.pairEL j q (e n i))
      (fun q k => P.pairER j' q (e' n k))) atTop (𝓝 (W2.pi2PM (P.limEL j) (P.limER j') m m')) := by
  have hP : ∀ n, IsProbabilityMeasure (P.PJ (ι n) (κ n)) := fun n => P.PJ_prob
  have := limEL_prob (P := P) hj
  have := limER_prob (P := P) hj'
  have hwL := convEL Z hj
  have hwR := convER Z hj'
  have hmL : ∀ n (i : ι n), Measurable fun q : ((ι n → ΞL) × (κ n → ΞR)) × (Fin (NC (ι n) (κ n) K + 1) → ℝ) =>
    P.pairEL j q i := fun n i => measurable_pairEL hj i
  have hmR : ∀ n (k : κ n), Measurable fun q : ((ι n → ΞL) × (κ n → ΞR)) × (Fin (NC (ι n) (κ n) K + 1) → ℝ) =>
    P.pairER j' q k := fun n k => measurable_pairER hj' k
  have hex : ∀ n, Exch2 (P.PJ (ι n) (κ n)) (P.pairEL j) (P.pairER j') := fun n => exch2_pairE hj hj'
  exact chaos2_aux hP _ _ hmL hmR hex Z.hn Z.hp hwL hwR e he e' he'

/-- **`cor:chaos` for an MSR action with the row inputs, jointly for `L`- and `R`-rows: bounded test functions, continuous a.e.** -/
theorem chaosJ_aecont (Z : P.Sizes ι κ) {j : ΞL → E₁} (hj : Continuous j) {j' : ΞR → E₂} (hj' : Continuous j') {m m' : ℕ} (e : ∀ n, Fin m → ι n)
    (he : ∀ n, Function.Injective (e n)) (e' : ∀ n, Fin m' → κ n) (he' : ∀ n, Function.Injective (e' n))
    (Φ : WithLp 2 ((PiLp 2 fun _ : Fin m => WithLp 2 (E₁ × EuclideanSpace ℝ K)) × (PiLp 2 fun _ : Fin m' => WithLp 2 (E₂ × EuclideanSpace ℝ K))) → ℝ)
    (hΦm : Measurable Φ) {M : ℝ} (hM : ∀ x, |Φ x| ≤ M)
    (hc : ∀ᵐ x ∂(pi2Law (P.limEL j) (P.limER j') m m'), ContinuousAt Φ x) :
    Tendsto (fun n => ∫ q, Φ (toLp 2 (toLp 2 fun i => P.pairEL j q (e n i), toLp 2 fun k => P.pairER j' q (e' n k))) ∂(P.PJ (ι n) (κ n)))
      atTop (𝓝 (∫ x, Φ x ∂(pi2Law (P.limEL j) (P.limER j') m m'))) := by
  have hP : ∀ n, IsProbabilityMeasure (P.PJ (ι n) (κ n)) := fun n => P.PJ_prob
  have := limEL_prob (P := P) hj
  have := limER_prob (P := P) hj'
  have hwL := convEL Z hj
  have hwR := convER Z hj'
  have hmL : ∀ n (i : ι n), Measurable fun q : ((ι n → ΞL) × (κ n → ΞR)) × (Fin (NC (ι n) (κ n) K + 1) → ℝ) =>
    P.pairEL j q i := fun n i => measurable_pairEL hj i
  have hmR : ∀ n (k : κ n), Measurable fun q : ((ι n → ΞL) × (κ n → ΞR)) × (Fin (NC (ι n) (κ n) K + 1) → ℝ) =>
    P.pairER j' q k := fun n k => measurable_pairER hj' k
  have hex : ∀ n, Exch2 (P.PJ (ι n) (κ n)) (P.pairEL j) (P.pairER j') := fun n => exch2_pairE hj hj'
  exact W2.chaos2_aecont hP _ _ hmL hmR hex Z.hn Z.hp hwL hwR e he e' he' Φ hΦm hM hc

/-- **`cor:chaos` for an MSR action with the row inputs, jointly for `L`- and `R`-rows: continuous test functions of subquadratic growth**, `|Φ| ≤ C_ε + ε‖x‖²` for every `ε > 0`, if the readouts have second moments. -/
theorem chaosJ_subquad (Z : P.Sizes ι κ) {j : ΞL → E₁} (hj : Continuous j) {j' : ΞR → E₂} (hj' : Continuous j')
    (h2 : Integrable (fun x => ‖j x‖ ^ 2) P.PL) (h2' : Integrable (fun x => ‖j' x‖ ^ 2) P.PR) {m m' : ℕ} (e : ∀ n, Fin m → ι n)
    (he : ∀ n, Function.Injective (e n)) (e' : ∀ n, Fin m' → κ n) (he' : ∀ n, Function.Injective (e' n))
    (Φ : WithLp 2 ((PiLp 2 fun _ : Fin m => WithLp 2 (E₁ × EuclideanSpace ℝ K)) × (PiLp 2 fun _ : Fin m' => WithLp 2 (E₂ × EuclideanSpace ℝ K))) → ℝ)
    (hΦ : Continuous Φ) (hsq : ∀ ε > 0, ∃ C, ∀ x, |Φ x| ≤ C + ε * ‖x‖ ^ 2) :
    Tendsto (fun n => ∫ q, Φ (toLp 2 (toLp 2 fun i => P.pairEL j q (e n i), toLp 2 fun k => P.pairER j' q (e' n k))) ∂(P.PJ (ι n) (κ n)))
      atTop (𝓝 (∫ x, Φ x ∂(pi2Law (P.limEL j) (P.limER j') m m'))) := by
  have hP : ∀ n, IsProbabilityMeasure (P.PJ (ι n) (κ n)) := fun n => P.PJ_prob
  have := P.pL
  have := P.pR
  have := limEL_prob (P := P) hj
  have := limER_prob (P := P) hj'
  have hwL := convEL Z hj
  have hwR := convER Z hj'
  have hmL : ∀ n (i : ι n), Measurable fun q : ((ι n → ΞL) × (κ n → ΞR)) × (Fin (NC (ι n) (κ n) K + 1) → ℝ) =>
    P.pairEL j q i := fun n i => measurable_pairEL hj i
  have hmR : ∀ n (k : κ n), Measurable fun q : ((ι n → ΞL) × (κ n → ΞR)) × (Fin (NC (ι n) (κ n) K + 1) → ℝ) =>
    P.pairER j' q k := fun n k => measurable_pairER hj' k
  have hex : ∀ n, Exch2 (P.PJ (ι n) (κ n)) (P.pairEL j) (P.pairER j') := fun n => exch2_pairE hj hj'
  exact chaos2_subquad (Pr := fun n => P.PJ (ι n) (κ n))
    (y := fun n q i => P.pairEL j q (e n i)) (z := fun n q k => P.pairER j' q (e' n k))
    (fun n => measurable_pi_iff.2 fun i => hmL n _) (fun n => measurable_pi_iff.2 fun k => hmR n _)
    (chaos2_aux hP _ _ hmL hmR hex Z.hn Z.hp hwL hwR e he e' he')
    (fun n i => pairEL_sq Z hj h2 n _) (fun n k => pairER_sq Z hj' h2' n _)
    (integrable_sq_limEL Z hj h2) (integrable_sq_limER Z hj' h2') Φ hΦ hsq

end Chaos2

end PopProb

end FrozenCGMT.MSR
