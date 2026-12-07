/-
**Annealed `lem:var` for general smooth observables, by Efron–Stein over (row input, row noise) blocks.**

`MSR/ObsVarES` proves `Var_w(E_g ζ(x_0)) ≤ V₀/n` when the row solutions are Lipschitz in the row input uniformly in the
noise (`RowFamC1`). That excludes SGD: the masks enter the row solution through `c_t ℓ'(x_t; y)`, whose dependence on the
mask grows with the noise. Here the same bound is proved for **every** `PopProb`, with no regularity in the row input,
using only moments of `‖∇f(0; ξ)‖`.

At `s = 0` the rows of `x_0` are `sol_r(w_r, z_r)` where the row noises `z = (z_r)_r` are independent `N(0, Q_R)`
(`L`-rows) and `N(0, αQ_L)` (`R`-rows) (`map_asm`, `integral_X0_eq`). So `E_g ζ(x_0(w)) = E_z ζ(X̃(w, z))` with
`X̃(w, z) = Σ_r e_r sol_r(w_r, z_r)`. Efron–Stein in `w`, with `c_r(w) = E_z ζ(X̃(w^{(r)}, z^{(r)}))` (row `r`'s input and
noise both replaced by `0`), and Jensen in `z` give

  `Var_w(E_z ζ(X̃)) ≤ Σ_r E_{w,z}(ζ(X̃(w, z)) − ζ(X̃(w^{(r)}, z^{(r)})))²`.

Replacing a block moves `X̃` by `e_r δ_r` with `‖δ_r‖ ≤ κ (‖z_r‖ + ‖∇f(0; w_r)‖ + ‖∇f(0; 0)‖)` (`RowFam.norm_sol_le`), and
`X̃(w^{(r)}, z^{(r)})` does not depend on `(w_r, z_r)`, so the gradient term factorises as in `MSR/ObsVarES`.

* **`map_asm`**: `⊗_i N(0, A) ⊗ ⊗_j N(0, B)` assembled row by row is `N(0, bd A B)`.
* **`PopProb.var0_le_block`**: `Var_w(E_g ζ(x_0)) ≤ V₀/n` for every `PopProb` and arbitrary row-input laws.
* **`PopProb.obs_var_tail_ann_block`**: unconditional annealed `L²`, variance and Chebyshev bounds at every `s ∈ [0, 1]`.
* **`SGDPop.obs_var_tail_ann_sgd`**, **`GDPop.obs_var_tail_ann_gd_block`**: SGD (any i.i.d. masks) and gradient descent with
  arbitrary losses `ℓ(z; y)` (no `C¹` condition in `y`).
-/
import FrozenCGMT.MSR.ObsVarES
import FrozenCGMT.MSR.ObsAnnGD

open Matrix Finset RealInnerProductSpace FrozenCGMT.Gauss MeasureTheory WithLp ProbabilityTheory Complex
open FrozenCGMT.Bridge FrozenCGMT.Annealed
open FrozenCGMT.Est (Consts bd)
open scoped ENNReal

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option linter.style.longLine false
set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 2000000

namespace FrozenCGMT.MSR

/-! ### 1. The joint law of the row noises -/

section Law

variable {ι κ K : Type*} [Fintype ι] [Fintype κ] [Fintype K] [DecidableEq ι] [DecidableEq κ] [DecidableEq K]

/-- The rows of a pair `(z_L, z_R)`. -/
def zrow (z : (ι → EuclideanSpace ℝ K) × (κ → EuclideanSpace ℝ K)) : ι ⊕ κ → EuclideanSpace ℝ K :=
  Sum.elim z.1 z.2

/-- Assemble row vectors into a vector of `ℝ^{(n+p)k}`. -/
noncomputable def asm (z : (ι → EuclideanSpace ℝ K) × (κ → EuclideanSpace ℝ K)) :
    EuclideanSpace ℝ ((ι ⊕ κ) × K) :=
  ∑ r, embL r (zrow z r)

lemma continuous_zrow (r : ι ⊕ κ) :
    Continuous fun z : (ι → EuclideanSpace ℝ K) × (κ → EuclideanSpace ℝ K) => zrow z r := by
  cases r with
  | inl i => exact (continuous_apply i).comp continuous_fst
  | inr j => exact (continuous_apply j).comp continuous_snd

lemma continuous_asm : Continuous (asm (ι := ι) (κ := κ) (K := K)) := by
  unfold asm
  have h : ∀ r : ι ⊕ κ, Continuous fun z : (ι → EuclideanSpace ℝ K) × (κ → EuclideanSpace ℝ K) => embL r (zrow z r) :=
    fun r => (embL r).continuous.comp (continuous_zrow r)
  fun_prop

lemma rowL_asm (z : (ι → EuclideanSpace ℝ K) × (κ → EuclideanSpace ℝ K)) (r : ι ⊕ κ) :
    rowL r (asm z) = zrow z r :=
  rowL_sum_embL _ r

lemma quad_bd (A B : Matrix K K ℝ) (t : EuclideanSpace ℝ ((ι ⊕ κ) × K)) :
    ofLp t ⬝ᵥ bd (ι := ι) (κ := κ) A B *ᵥ ofLp t =
      (∑ i, ofLp (rowL (Sum.inl i) t) ⬝ᵥ A *ᵥ ofLp (rowL (Sum.inl i) t)) +
        ∑ j, ofLp (rowL (Sum.inr j) t) ⬝ᵥ B *ᵥ ofLp (rowL (Sum.inr j) t) := by
  simp only [dotProduct, mulVec, Fintype.sum_prod_type, Fintype.sum_sum_type, bd, rowL_apply]
  simp [Finset.mul_sum, ite_mul, mul_ite]

/-- **The row noises are independent**: the assembled product of `N(0, A)` (`L`-rows) and `N(0, B)` (`R`-rows) is
`N(0, bd A B)`. -/
theorem map_asm {A B : Matrix K K ℝ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    ((Measure.pi fun _ : ι => multivariateGaussian 0 A).prod (Measure.pi fun _ : κ => multivariateGaussian 0 B)).map asm =
      multivariateGaussian 0 (bd (ι := ι) (κ := κ) A B) := by
  apply Measure.ext_of_charFun
  ext t
  rw [charFun_multivariateGaussian (bd_posSemidef hA hB) t, charFun_apply,
    integral_map continuous_asm.measurable.aemeasurable
      (by fun_prop : Continuous fun x : EuclideanSpace ℝ ((ι ⊕ κ) × K) => exp (⟪x, t⟫ * I)).aestronglyMeasurable]
  have e : ∀ z : (ι → EuclideanSpace ℝ K) × (κ → EuclideanSpace ℝ K), exp (⟪asm z, t⟫ * I) =
      (∏ i, exp (⟪z.1 i, rowL (Sum.inl i) t⟫ * I)) * ∏ j, exp (⟪z.2 j, rowL (Sum.inr j) t⟫ * I) := fun z => by
    rw [asm, sum_inner, Fintype.sum_sum_type]
    simp only [inner_embL, zrow, Sum.elim_inl, Sum.elim_inr, ofReal_add, ofReal_sum, add_mul, Finset.sum_mul, exp_add,
      exp_sum]
  simp_rw [e]
  rw [integral_prod_mul (f := fun x : ι → EuclideanSpace ℝ K => ∏ i, exp (⟪x i, rowL (Sum.inl i) t⟫ * I))
    (g := fun y : κ → EuclideanSpace ℝ K => ∏ j, exp (⟪y j, rowL (Sum.inr j) t⟫ * I)),
    integral_fintype_prod_eq_prod (f := fun i x => exp (⟪x, rowL (Sum.inl i) t⟫ * I)),
    integral_fintype_prod_eq_prod (f := fun j x => exp (⟪x, rowL (Sum.inr j) t⟫ * I))]
  simp_rw [← charFun_apply, charFun_multivariateGaussian hA, charFun_multivariateGaussian hB, inner_zero_right,
    ofReal_zero, zero_mul, zero_sub, ← exp_sum, ← exp_add, quad_bd]
  congr 1
  push_cast
  rw [Finset.sum_neg_distrib, Finset.sum_neg_distrib, ← Finset.sum_div, ← Finset.sum_div]
  ring

end Law

/-! ### Factorisation over one row of a two-sided product -/

section Factor2

variable {E1 E2 : Type*} [MeasurableSpace E1] [MeasurableSpace E2] (μ1 : Measure E1) (μ2 : Measure E2)
  [IsProbabilityMeasure μ1] [IsProbabilityMeasure μ2]
  {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

lemma lint_upd_two_L (i : ι) (a₀ : E1) {h : (ι → E1) × (κ → E2) → ℝ≥0∞} (hh : Measurable h)
    {B : E1 → ℝ≥0∞} (hB : Measurable B) :
    ∫⁻ w, h (Function.update w.1 i a₀, w.2) * B (w.1 i) ∂((Measure.pi fun _ : ι => μ1).prod (Measure.pi fun _ : κ => μ2)) =
      (∫⁻ w, h (Function.update w.1 i a₀, w.2) ∂((Measure.pi fun _ : ι => μ1).prod (Measure.pi fun _ : κ => μ2))) *
        ∫⁻ a, B a ∂μ1 := by
  have hu : Measurable fun w : (ι → E1) × (κ → E2) => (Function.update w.1 i a₀, w.2) :=
    (measurable_update_left.comp measurable_fst).prodMk measurable_snd
  have hhu : Measurable fun w : (ι → E1) × (κ → E2) => h (Function.update w.1 i a₀, w.2) := hh.comp hu
  have hm2 : Measurable fun w : (ι → E1) × (κ → E2) => h (Function.update w.1 i a₀, w.2) * B (w.1 i) :=
    hhu.mul (hB.comp ((measurable_pi_apply i).comp measurable_fst))
  rw [lintegral_prod _ hm2.aemeasurable, lintegral_prod _ hhu.aemeasurable]
  have hH : Measurable fun v : ι → E1 => ∫⁻ w2, h (v, w2) ∂(Measure.pi fun _ : κ => μ2) := hh.lintegral_prod_right'
  have e : ∀ v : ι → E1, ∫⁻ w2, h (Function.update v i a₀, w2) * B ((v, w2).1 i) ∂(Measure.pi fun _ : κ => μ2) =
      (∫⁻ w2, h (Function.update v i a₀, w2) ∂(Measure.pi fun _ : κ => μ2)) * B (v i) := fun v =>
    lintegral_mul_const (B (v i)) (f := fun w2 => h (Function.update v i a₀, w2)) (hh.comp measurable_prodMk_left)
  simp_rw [e]
  exact lintegral_upd_mul μ1 i a₀ hH hB

lemma lint_upd_two_R (j : κ) (a₀ : E2) {h : (ι → E1) × (κ → E2) → ℝ≥0∞} (hh : Measurable h)
    {B : E2 → ℝ≥0∞} (hB : Measurable B) :
    ∫⁻ w, h (w.1, Function.update w.2 j a₀) * B (w.2 j) ∂((Measure.pi fun _ : ι => μ1).prod (Measure.pi fun _ : κ => μ2)) =
      (∫⁻ w, h (w.1, Function.update w.2 j a₀) ∂((Measure.pi fun _ : ι => μ1).prod (Measure.pi fun _ : κ => μ2))) *
        ∫⁻ a, B a ∂μ2 := by
  have hu : Measurable fun w : (ι → E1) × (κ → E2) => (w.1, Function.update w.2 j a₀) :=
    measurable_fst.prodMk (measurable_update_left.comp measurable_snd)
  have hhu : Measurable fun w : (ι → E1) × (κ → E2) => h (w.1, Function.update w.2 j a₀) := hh.comp hu
  have hm2 : Measurable fun w : (ι → E1) × (κ → E2) => h (w.1, Function.update w.2 j a₀) * B (w.2 j) :=
    hhu.mul (hB.comp ((measurable_pi_apply j).comp measurable_snd))
  rw [lintegral_prod_symm _ hm2.aemeasurable, lintegral_prod_symm _ hhu.aemeasurable]
  have hH : Measurable fun v : κ → E2 => ∫⁻ w1, h (w1, v) ∂(Measure.pi fun _ : ι => μ1) :=
    (hh.comp measurable_swap).lintegral_prod_right'
  have e : ∀ v : κ → E2, ∫⁻ w1, h (w1, Function.update v j a₀) * B ((w1, v).2 j) ∂(Measure.pi fun _ : ι => μ1) =
      (∫⁻ w1, h (w1, Function.update v j a₀) ∂(Measure.pi fun _ : ι => μ1)) * B (v j) := fun v =>
    lintegral_mul_const (B (v j)) (f := fun w1 => h (w1, Function.update v j a₀)) (hh.comp measurable_prodMk_right)
  simp_rw [e]
  exact lintegral_upd_mul μ2 j a₀ hH hB

end Factor2

/-! ### Moments of one block -/

section SideMom

variable {K τ Ξ : Type*} [Fintype K] [Fintype τ] [DecidableEq K] [TopologicalSpace Ξ] [MeasurableSpace Ξ]
  [OpensMeasurableSpace Ξ] [SecondCountableTopology Ξ] {Y : Lay K} (F : RowFam Ξ Y τ)

lemma RowFam.continuous_gr0 : Continuous fun ξ : Ξ => (F.R ξ).gr 0 := by
  have h1 := Continuous.comp (g := fun q : Ξ × EuclideanSpace ℝ K => (F.R q.1).gr (Y.Pr q.2))
    (f := fun x : Ξ => (x, (0 : EuclideanSpace ℝ K))) F.cont_gr (continuous_id.prodMk continuous_const)
  have e : ∀ x : Ξ, (F.R x).gr 0 = (F.R x).gr (Y.Pr 0) := fun x => by rw [map_zero]
  simp_rw [e]
  exact h1

lemma pow_three_le {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (n : ℕ) :
    (a + b + c) ^ n ≤ 3 ^ n * (a ^ n + b ^ n + c ^ n) := by
  set M := max (max a b) c
  have hM : a + b + c ≤ 3 * M := by
    have := le_max_left (max a b) c; have := le_max_right (max a b) c
    have := le_max_left a b; have := le_max_right a b
    simp only [M] at *; linarith
  have hM0 : 0 ≤ M := le_trans ha (le_trans (le_max_left a b) (le_max_left _ c))
  have hMn : M ^ n ≤ a ^ n + b ^ n + c ^ n := by
    have := pow_nonneg ha n; have := pow_nonneg hb n; have := pow_nonneg hc n
    rcases max_choice (max a b) c with h | h <;> rw [show M = _ from h]
    · rcases max_choice a b with h' | h' <;> rw [h'] <;> linarith
    · linarith
  calc (a + b + c) ^ n ≤ (3 * M) ^ n := pow_le_pow_left₀ (by positivity) hM n
    _ = 3 ^ n * M ^ n := mul_pow _ _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left hMn (by positivity)

/-- The moment of one block. -/
noncomputable def sideMom (μ : Measure Ξ) (N : Measure (EuclideanSpace ℝ K)) (k : ℕ) (c : ℝ) : ℝ :=
  3 ^ (2 * k) * ((1 + c) ^ (2 * k) + (∫ z, ‖z‖ ^ (2 * k) ∂N) + ∫ ξ, g0sq F ξ ^ k ∂μ)

lemma sideMom_nonneg (μ : Measure Ξ) (N : Measure (EuclideanSpace ℝ K)) (k : ℕ) {c : ℝ} (hc : 0 ≤ c) :
    0 ≤ sideMom F μ N k c := by
  unfold sideMom
  have := integral_nonneg (μ := N) fun z : EuclideanSpace ℝ K => pow_nonneg (norm_nonneg z) (2 * k)
  have := integral_nonneg (μ := μ) fun ξ => pow_nonneg (g0sq_nonneg F ξ) k
  positivity

/-- `E(1 + ‖z‖ + ‖∇f(0; ξ)‖ + c)^{2k} ≤ sideMom` over `μ ⊗ N`. -/
lemma lint_side_le (μ : Measure Ξ) [IsProbabilityMeasure μ] (N : Measure (EuclideanSpace ℝ K))
    [IsProbabilityMeasure N] (k : ℕ) {c : ℝ} (hc : 0 ≤ c)
    (hN : Integrable (fun z : EuclideanSpace ℝ K => ‖z‖ ^ (2 * k)) N)
    (hG : Integrable (fun ξ => g0sq F ξ ^ k) μ) :
    ∫⁻ p, ENNReal.ofReal ((1 + (‖p.2‖ + ‖(F.R p.1).gr 0‖ + c)) ^ (2 * k)) ∂(μ.prod N) ≤
      ENNReal.ofReal (sideMom F μ N k c) := by
  have hgc := F.continuous_gr0
  have hpt : ∀ p : Ξ × EuclideanSpace ℝ K, (1 + (‖p.2‖ + ‖(F.R p.1).gr 0‖ + c)) ^ (2 * k) ≤
      3 ^ (2 * k) * ((1 + c) ^ (2 * k) + ‖p.2‖ ^ (2 * k) + g0sq F p.1 ^ k) := fun p => by
    have e : 1 + (‖p.2‖ + ‖(F.R p.1).gr 0‖ + c) = (1 + c) + ‖p.2‖ + ‖(F.R p.1).gr 0‖ := by ring
    have e2 : ‖(F.R p.1).gr 0‖ ^ (2 * k) = g0sq F p.1 ^ k := by rw [g0sq, pow_mul]
    rw [e, ← e2]
    exact pow_three_le (by linarith) (norm_nonneg _) (norm_nonneg _) _
  refine (lintegral_mono fun p => ENNReal.ofReal_le_ofReal (hpt p)).trans ?_
  have hi1 : Integrable (fun p : Ξ × EuclideanSpace ℝ K => ‖p.2‖ ^ (2 * k)) (μ.prod N) := hN.comp_snd μ
  have hi2 : Integrable (fun p : Ξ × EuclideanSpace ℝ K => g0sq F p.1 ^ k) (μ.prod N) := hG.comp_fst N
  have hi : Integrable (fun p : Ξ × EuclideanSpace ℝ K =>
      3 ^ (2 * k) * ((1 + c) ^ (2 * k) + ‖p.2‖ ^ (2 * k) + g0sq F p.1 ^ k)) (μ.prod N) :=
    (((integrable_const _).add hi1).add hi2).const_mul _
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun p => by
    have := g0sq_nonneg F p.1; positivity)]
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  have j1 : Integrable (fun p : Ξ × EuclideanSpace ℝ K => (1 + c) ^ (2 * k) + ‖p.2‖ ^ (2 * k)) (μ.prod N) :=
    (integrable_const _).add hi1
  rw [integral_const_mul, integral_add j1 hi2, integral_add (integrable_const _) hi1, integral_const,
    integral_prod _ hi1, integral_prod _ hi2]
  simp [sideMom, integral_const]

end SideMom

/-! ### 2. `x_0` in terms of independent row noises -/

section Block

variable {ι κ K τ EL ER : Type*} [Fintype ι] [Fintype κ] [Fintype K] [Fintype τ]
  [DecidableEq ι] [DecidableEq κ] [DecidableEq K]
  [TopologicalSpace EL] [MeasurableSpace EL] [OpensMeasurableSpace EL] [SecondCountableTopology EL]
  [TopologicalSpace ER] [MeasurableSpace ER] [OpensMeasurableSpace ER] [SecondCountableTopology ER]
  {S : Cols K} (P : PopProb S τ EL ER) (V : KP S)

local notation "Sp" => EuclideanSpace ℝ ((ι ⊕ κ) × K)
local notation "EK" => EuclideanSpace ℝ K
local notation "nR" => (Fintype.card ι : ℝ)
local notation "pR" => (Fintype.card κ : ℝ)
local notation "θs" => Frozen.Core.thS
local notation "W" => (ι → EL) × (κ → ER)
local notation "Zs" => (ι → EuclideanSpace ℝ K) × (κ → EuclideanSpace ℝ K)

/-- The law of the row noises: `N(0, Q_R)` on the `L`-rows and `N(0, (n/p)Q_L)` on the `R`-rows, independent. -/
noncomputable def piN (ι κ : Type*) [Fintype ι] [Fintype κ] (V : KP S) :
    Measure ((ι → EuclideanSpace ℝ K) × (κ → EuclideanSpace ℝ K)) :=
  (Measure.pi fun _ : ι => multivariateGaussian 0 V.QR).prod
    (Measure.pi fun _ : κ => multivariateGaussian 0 (((Fintype.card ι : ℝ) / (Fintype.card κ : ℝ)) • V.QL))

instance (V : KP S) : IsProbabilityMeasure (piN (K := K) ι κ V) := by
  unfold piN; infer_instance

/-- The row solutions for inputs `w` and noises `z`. -/
noncomputable def PopProb.solr (w : W) (z : Zs) : ι ⊕ κ → EK
  | Sum.inl i => P.FL.sol (w.1 i) (-V.χR) (z.1 i)
  | Sum.inr j => P.FR.sol (w.2 j) (-(P.α • V.χL)) (z.2 j)

/-- `X̃(w, z) = Σ_r e_r sol_r(w_r, z_r)`. -/
noncomputable def PopProb.Xt (w : W) (z : Zs) : Sp := ∑ r, embL r (P.solr V w z r)

lemma PopProb.continuous_solr (r : ι ⊕ κ) : Continuous fun x : W × Zs => P.solr V x.1 x.2 r := by
  cases r with
  | inl i =>
    have h1 : Continuous fun x : W × Zs => (x.1.1 i, x.2.1 i) :=
      (((continuous_apply i).comp continuous_fst).comp continuous_fst).prodMk
        (((continuous_apply i).comp continuous_fst).comp continuous_snd)
    have h2 : Continuous fun p : EL × EK => P.FL.sol p.1 (-V.χR) p.2 := P.FL.continuous_sol (-V.χR)
    have h3 := h2.comp h1
    exact h3
  | inr j =>
    have h1 : Continuous fun x : W × Zs => (x.1.2 j, x.2.2 j) :=
      (((continuous_apply j).comp continuous_snd).comp continuous_fst).prodMk
        (((continuous_apply j).comp continuous_snd).comp continuous_snd)
    have h2 : Continuous fun p : ER × EK => P.FR.sol p.1 (-(P.α • V.χL)) p.2 := P.FR.continuous_sol _
    have h3 := h2.comp h1
    exact h3

lemma PopProb.continuous_Xt : Continuous fun x : W × Zs => P.Xt V x.1 x.2 := by
  unfold PopProb.Xt
  have h : ∀ r : ι ⊕ κ, Continuous fun x : W × Zs => embL r (P.solr V x.1 x.2 r) :=
    fun r => (embL r).continuous.comp (P.continuous_solr V r)
  fun_prop

lemma PopProb.rowL_Xt (w : W) (z : Zs) (r : ι ⊕ κ) : rowL r (P.Xt V w z) = P.solr V w z r :=
  rowL_sum_embL _ r

/-- The rows of a vector, as a pair. -/
noncomputable def splitZ (Z : Sp) : Zs := (fun i => rowL (Sum.inl i) Z, fun j => rowL (Sum.inr j) Z)

lemma splitZ_asm (z : Zs) : splitZ (asm z) = z := by
  ext i a
  · simp [splitZ, rowL_asm, zrow]
  · simp [splitZ, rowL_asm, zrow]

lemma continuous_splitZ : Continuous (splitZ (ι := ι) (κ := κ) (K := K)) :=
  (continuous_pi fun i => (rowL _).continuous).prodMk (continuous_pi fun j => (rowL _).continuous)

/-- **`x_0 = X̃(w, z(g))`**, with `z(g)` the rows of `Σ_c g_c n_c`. -/
lemma PopProb.X0_eq_Xt [Nonempty ι] [Nonempty κ] {Q : Consts ι κ} (H : P.QHyps Q) (w : W)
    (g : Fin (NC ι κ K + 1) → ℝ) :
    (P.inst V w.1 w.2).core.X (θs 0 g) = P.Xt V w (splitZ (noiseMap (P.inst V w.1 w.2).nc g)) := by
  have hα : (Fintype.card ι : ℝ) / (Fintype.card κ : ℝ) = P.α := by rw [np_ratio Q, H.hα]
  rw [← sum_embL_rowL ((P.inst V w.1 w.2).core.X (θs 0 g))]
  unfold PopProb.Xt
  refine Finset.sum_congr rfl fun r _ => ?_
  congr 1
  cases r with
  | inl i =>
    rw [P.xL_eq V w.1 w.2 i g, ← MProb.rowL_psi]
    rfl
  | inr j =>
    rw [P.xR_eq V w.1 w.2 hα j g, ← MProb.rowL_psi]
    rfl

/-- The covariance of `Σ_c g_c n_c` is `bd Q_R ((n/p) Q_L)`. -/
lemma MProb.noiseCov_nc (M : MProb ι κ K τ) : noiseCov M.nc = bd M.V.QR ((nR / pR) • M.V.QL) := by
  ext x y
  have h := congrFun (congrFun M.hw x) y
  simp only [Matrix.sum_apply, vecMulVec_apply] at h
  rw [← h]
  simp only [noiseCov, Matrix.sum_apply, vecMulVec_apply]
  rw [← Equiv.sum_comp eC.symm, Fintype.sum_sum_type]
  simp [MProb.nc]

/-- **`E_g ζ(x_0(w, g)) = E_z ζ(X̃(w, z))`** with independent row noises `z ~ piN`. -/
lemma PopProb.integral_X0_eq [Nonempty ι] [Nonempty κ] {Q : Consts ι κ} (H : P.QHyps Q) (w : W)
    {h : Sp → ℝ} (hh : Continuous h) :
    ∫ g, h ((P.inst V w.1 w.2).core.X (θs 0 g)) ∂(gaussPi (NC ι κ K + 1)) = ∫ z, h (P.Xt V w z) ∂(piN ι κ V) := by
  simp_rw [P.X0_eq_Xt V H w]
  have hc0 : Continuous fun Z : Sp => (w, splitZ Z) := continuous_const.prodMk continuous_splitZ
  have hc1 : Continuous fun Z : Sp => P.Xt V w (splitZ Z) := by
    have := (P.continuous_Xt V).comp hc0
    exact this
  have hc : Continuous fun Z : Sp => h (P.Xt V w (splitZ Z)) := hh.comp hc1
  rw [show (fun g => h (P.Xt V w (splitZ (noiseMap (P.inst V w.1 w.2).nc g)))) =
      fun g => (fun Z => h (P.Xt V w (splitZ Z))) (noiseMap (P.inst V w.1 w.2).nc g) from rfl,
    integral_noise _ hc.aestronglyMeasurable, MProb.noiseCov_nc]
  have hpsd : (((Fintype.card ι : ℝ) / (Fintype.card κ : ℝ)) • V.QL).PosSemidef := V.psdL.smul (by positivity)
  rw [show (P.inst V w.1 w.2).V = V from rfl, ← map_asm V.psdR hpsd,
    integral_map continuous_asm.measurable.aemeasurable (by rw [map_asm V.psdR hpsd]; exact hc.aestronglyMeasurable)]
  simp_rw [splitZ_asm]
  rfl

/-- The `lintegral` form of `integral_X0_eq`. -/
lemma PopProb.lintegral_X0_eq [Nonempty ι] [Nonempty κ] {Q : Consts ι κ} (H : P.QHyps Q) (w : W)
    {h : Sp → ℝ≥0∞} (hh : Measurable h) :
    ∫⁻ g, h ((P.inst V w.1 w.2).core.X (θs 0 g)) ∂(gaussPi (NC ι κ K + 1)) = ∫⁻ z, h (P.Xt V w z) ∂(piN ι κ V) := by
  simp_rw [P.X0_eq_Xt V H w]
  have hc0 : Continuous fun Z : Sp => (w, splitZ Z) := continuous_const.prodMk continuous_splitZ
  have hc1 : Continuous fun Z : Sp => P.Xt V w (splitZ Z) := by
    have := (P.continuous_Xt V).comp hc0
    exact this
  have hm : Measurable fun Z : Sp => h (P.Xt V w (splitZ Z)) := hh.comp hc1.measurable
  have hpsd : (((Fintype.card ι : ℝ) / (Fintype.card κ : ℝ)) • V.QL).PosSemidef := V.psdL.smul (by positivity)
  rw [show (fun g => h (P.Xt V w (splitZ (noiseMap (P.inst V w.1 w.2).nc g)))) =
      fun g => (fun Z => h (P.Xt V w (splitZ Z))) (noiseMap (P.inst V w.1 w.2).nc g) from rfl,
    ← lintegral_map hm (continuous_noiseMap _).measurable, map_noise, MProb.noiseCov_nc,
    show (P.inst V w.1 w.2).V = V from rfl, ← map_asm V.psdR hpsd, lintegral_map hm continuous_asm.measurable]
  simp_rw [splitZ_asm]
  rfl

/-- The joint `lintegral` form: `E_{w,g} h(x_0) = E_{w,z} h(X̃)`. -/
lemma PopProb.lintegral_PJ_eq [Nonempty ι] [Nonempty κ] {Q : Consts ι κ} (H : P.QHyps Q)
    {h : Sp → ℝ≥0∞} (hh : Measurable h) :
    ∫⁻ x, h ((P.inst V x.1.1 x.1.2).core.X (θs 0 x.2)) ∂(P.PJ ι κ) =
      ∫⁻ x, h (P.Xt V x.1 x.2) ∂((PW ι κ P.PL P.PR).prod (piN ι κ V)) := by
  have := P.pL
  have := P.pR
  have hX := P.continuous_Xs V (ι := ι) (κ := κ) 0
  have hm1 : Measurable fun x : W × (Fin (NC ι κ K + 1) → ℝ) => h ((P.inst V x.1.1 x.1.2).core.X (θs 0 x.2)) :=
    hh.comp hX.measurable
  have hm2 : Measurable fun x : W × Zs => h (P.Xt V x.1 x.2) := hh.comp (P.continuous_Xt V).measurable
  rw [lintegral_prod _ hm1.aemeasurable, lintegral_prod _ hm2.aemeasurable]
  exact lintegral_congr fun w => P.lintegral_X0_eq V H w hh

/-! ### 3. Replacing one block -/

/-- A base point of the `L`-row inputs. -/
noncomputable def PopProb.bL : EL := @Classical.choice _ (@nonempty_of_isProbabilityMeasure _ _ P.PL P.pL)

/-- A base point of the `R`-row inputs. -/
noncomputable def PopProb.bR : ER := @Classical.choice _ (@nonempty_of_isProbabilityMeasure _ _ P.PR P.pR)

/-- Replace the input of row `r` by the base point. -/
noncomputable def PopProb.updV : ι ⊕ κ → W → W
  | Sum.inl i, w => (Function.update w.1 i P.bL, w.2)
  | Sum.inr j, w => (w.1, Function.update w.2 j P.bR)

lemma PopProb.continuous_updV (r : ι ⊕ κ) : Continuous fun w : W => P.updV r w := by
  cases r with
  | inl i => exact (continuous_fst.update i continuous_const).prodMk continuous_snd
  | inr j => exact continuous_fst.prodMk (continuous_snd.update j continuous_const)

/-- Replace the noise of row `r` by `0`. -/
def updZ : ι ⊕ κ → Zs → Zs
  | Sum.inl i, z => (Function.update z.1 i 0, z.2)
  | Sum.inr j, z => (z.1, Function.update z.2 j 0)

/-- Replace the input and the noise of row `r` by the base point and `0`. -/
noncomputable def PopProb.updB (r : ι ⊕ κ) (x : W × Zs) : W × Zs := (P.updV r x.1, updZ r x.2)

lemma continuous_updZ (r : ι ⊕ κ) : Continuous (updZ (ι := ι) (κ := κ) (K := K) r) := by
  cases r with
  | inl i => exact (continuous_fst.update i continuous_const).prodMk continuous_snd
  | inr j => exact continuous_fst.prodMk (continuous_snd.update j continuous_const)

lemma PopProb.continuous_updB (r : ι ⊕ κ) : Continuous fun x : W × Zs => P.updB r x :=
  ((P.continuous_updV r).comp continuous_fst).prodMk ((continuous_updZ r).comp continuous_snd)

lemma PopProb.measurable_updV (r : ι ⊕ κ) : Measurable fun w : W => P.updV r w := by
  cases r with
  | inl i => exact (measurable_update_left.comp measurable_fst).prodMk measurable_snd
  | inr j => exact measurable_fst.prodMk (measurable_update_left.comp measurable_snd)

lemma measurable_updZ (r : ι ⊕ κ) : Measurable (updZ (ι := ι) (κ := κ) (K := K) r) := by
  cases r with
  | inl i => exact (measurable_update_left.comp measurable_fst).prodMk measurable_snd
  | inr j => exact measurable_fst.prodMk (measurable_update_left.comp measurable_snd)

lemma PopProb.measurable_updB (r : ι ⊕ κ) : Measurable fun x : W × Zs => P.updB r x :=
  ((P.measurable_updV r).comp measurable_fst).prodMk ((measurable_updZ r).comp measurable_snd)

/-- The size of block `r`: `‖z_r‖ + ‖∇f(0; w_r)‖ + ‖∇f_L(0; 0)‖ + ‖∇f_R(0; 0)‖`. -/
noncomputable def PopProb.Tb : ι ⊕ κ → W × Zs → ℝ
  | Sum.inl i, x => ‖x.2.1 i‖ + ‖(P.FL.R (x.1.1 i)).gr 0‖ + (‖(P.FL.R P.bL).gr 0‖ + ‖(P.FR.R P.bR).gr 0‖)
  | Sum.inr j, x => ‖x.2.2 j‖ + ‖(P.FR.R (x.1.2 j)).gr 0‖ + (‖(P.FL.R P.bL).gr 0‖ + ‖(P.FR.R P.bR).gr 0‖)

lemma PopProb.Tb_nonneg (r : ι ⊕ κ) (x : W × Zs) : 0 ≤ P.Tb r x := by
  cases r <;> (simp only [PopProb.Tb]; positivity)

/-- The constant `κ` of the row solutions. -/
noncomputable def PopProb.Kb : ℝ := max (P.FL.κr (-V.χR)) (P.FR.κr (-(P.α • V.χL)))

lemma PopProb.Kb_nonneg : 0 ≤ P.Kb V := (P.FL.κr_nonneg _).trans (le_max_left _ _)

/-- **Block update**: `X̃(P.updB r x) = X̃(x) − e_r δ` with `‖δ‖ ≤ κ T_r(x)`. -/
lemma PopProb.Xt_updB (r : ι ⊕ κ) (x : W × Zs) :
    ∃ δ : EK, P.Xt V (P.updB r x).1 (P.updB r x).2 = P.Xt V x.1 x.2 - embL r δ ∧ ‖δ‖ ≤ P.Kb V * P.Tb r x := by
  have hother : ∀ r', r' ≠ r → P.solr V (P.updB r x).1 (P.updB r x).2 r' = P.solr V x.1 x.2 r' := fun r' hne => by
    cases r with
    | inl i =>
      cases r' with
      | inl i' =>
        have : i' ≠ i := fun h => hne (by rw [h])
        simp [PopProb.solr, PopProb.updB, PopProb.updV, updZ, Function.update_of_ne this]
      | inr j' => simp [PopProb.solr, PopProb.updB, PopProb.updV, updZ]
    | inr j =>
      cases r' with
      | inl i' => simp [PopProb.solr, PopProb.updB, PopProb.updV, updZ]
      | inr j' =>
        have : j' ≠ j := fun h => hne (by rw [h])
        simp [PopProb.solr, PopProb.updB, PopProb.updV, updZ, Function.update_of_ne this]
  refine ⟨P.solr V x.1 x.2 r - P.solr V (P.updB r x).1 (P.updB r x).2 r, ?_, ?_⟩
  · unfold PopProb.Xt
    rw [eq_sub_iff_add_eq, ← Finset.sum_erase_add _ _ (Finset.mem_univ r),
      ← Finset.sum_erase_add _ _ (Finset.mem_univ r), add_assoc, ← map_add]
    congr 1
    · exact Finset.sum_congr rfl fun r' hr' => by rw [hother r' (Finset.ne_of_mem_erase hr')]
    · congr 1; abel
  · have hK := P.Kb_nonneg V
    cases r with
    | inl i =>
      have h1 := P.FL.norm_sol_le V.sokL (x.1.1 i) (x.2.1 i)
      have h2 := P.FL.norm_sol_le V.sokL P.bL (0 : EK)
      have hk : P.FL.κr (-V.χR) ≤ P.Kb V := le_max_left _ _
      have hk0 := P.FL.κr_nonneg (-V.χR)
      simp only [PopProb.solr, PopProb.updB, PopProb.updV, updZ, Function.update_self, PopProb.Tb] at h1 h2 ⊢
      rw [norm_zero, zero_add] at h2
      have := norm_sub_le (P.FL.sol (x.1.1 i) (-V.χR) (x.2.1 i)) (P.FL.sol P.bL (-V.χR) 0)
      have hR := norm_nonneg ((P.FR.R P.bR).gr 0)
      have e1 : P.FL.κr (-V.χR) * (‖x.2.1 i‖ + ‖(P.FL.R (x.1.1 i)).gr 0‖) ≤ P.Kb V * (‖x.2.1 i‖ + ‖(P.FL.R (x.1.1 i)).gr 0‖) :=
        mul_le_mul_of_nonneg_right hk (by positivity)
      have e2 : P.FL.κr (-V.χR) * ‖(P.FL.R P.bL).gr 0‖ ≤ P.Kb V * ‖(P.FL.R P.bL).gr 0‖ :=
        mul_le_mul_of_nonneg_right hk (by positivity)
      nlinarith
    | inr j =>
      have h1 := P.FR.norm_sol_le (V.sokR P.α) (x.1.2 j) (x.2.2 j)
      have h2 := P.FR.norm_sol_le (V.sokR P.α) P.bR (0 : EK)
      have hk : P.FR.κr (-(P.α • V.χL)) ≤ P.Kb V := le_max_right _ _
      simp only [PopProb.solr, PopProb.updB, PopProb.updV, updZ, Function.update_self, PopProb.Tb] at h1 h2 ⊢
      rw [norm_zero, zero_add] at h2
      have := norm_sub_le (P.FR.sol (x.1.2 j) (-(P.α • V.χL)) (x.2.2 j)) (P.FR.sol P.bR (-(P.α • V.χL)) 0)
      have hL := norm_nonneg ((P.FL.R P.bL).gr 0)
      have e1 : P.FR.κr (-(P.α • V.χL)) * (‖x.2.2 j‖ + ‖(P.FR.R (x.1.2 j)).gr 0‖) ≤
          P.Kb V * (‖x.2.2 j‖ + ‖(P.FR.R (x.1.2 j)).gr 0‖) :=
        mul_le_mul_of_nonneg_right hk (by positivity)
      have e2 : P.FR.κr (-(P.α • V.χL)) * ‖(P.FR.R P.bR).gr 0‖ ≤ P.Kb V * ‖(P.FR.R P.bR).gr 0‖ :=
        mul_le_mul_of_nonneg_right hk (by positivity)
      nlinarith

/-- **Factorisation over an `L`-block**: `h(P.updB r x)` does not depend on `(w_r, z_r)`. -/
lemma PopProb.lint_updB_mul_L (i : ι) {h : W × Zs → ℝ≥0∞} (hh : Measurable h) {B : EL × EK → ℝ≥0∞}
    (hB : Measurable B) :
    ∫⁻ x, h (P.updB (Sum.inl i) x) * B (x.1.1 i, x.2.1 i) ∂((PW ι κ P.PL P.PR).prod (piN ι κ V)) =
      (∫⁻ x, h (P.updB (Sum.inl i) x) ∂((PW ι κ P.PL P.PR).prod (piN ι κ V))) *
        ∫⁻ p, B p ∂(P.PL.prod (multivariateGaussian 0 V.QR)) := by
  have := P.pL
  have := P.pR
  set NL : Measure EK := multivariateGaussian 0 V.QR
  set NR : Measure EK := multivariateGaussian 0 (((Fintype.card ι : ℝ) / (Fintype.card κ : ℝ)) • V.QL)
  have hmh : Measurable fun x : W × Zs => h (P.updB (Sum.inl i) x) := hh.comp (P.measurable_updB _)
  have hmB : Measurable fun x : W × Zs => B (x.1.1 i, x.2.1 i) :=
    hB.comp ((((measurable_pi_apply i).comp measurable_fst).comp measurable_fst).prodMk
      (((measurable_pi_apply i).comp measurable_fst).comp measurable_snd))
  have hm2 : Measurable fun x : W × Zs => h (P.updB (Sum.inl i) x) * B (x.1.1 i, x.2.1 i) := hmh.mul hmB
  rw [lintegral_prod _ hm2.aemeasurable, lintegral_prod _ hmh.aemeasurable]
  have inner : ∀ w : W, ∫⁻ z, h (P.updB (Sum.inl i) (w, z)) * B ((w, z).1.1 i, (w, z).2.1 i) ∂(piN ι κ V) =
      (∫⁻ z, h (P.updB (Sum.inl i) (w, z)) ∂(piN ι κ V)) * ∫⁻ a, B (w.1 i, a) ∂NL := fun w => by
    have := lint_upd_two_L NL NR i 0 (h := fun z : Zs => h (P.updV (Sum.inl i) w, z))
      (hh.comp measurable_prodMk_left) (B := fun a => B (w.1 i, a)) (hB.comp measurable_prodMk_left)
    exact this
  rw [lintegral_congr inner]
  set A : W → ℝ≥0∞ := fun w' => ∫⁻ z, h (w', updZ (Sum.inl i) z) ∂(piN ι κ V)
  have hA : Measurable A :=
    (hh.comp (measurable_fst.prodMk ((measurable_updZ _).comp measurable_snd))).lintegral_prod_right'
  have e : ∀ w : W, ∫⁻ z, h (P.updB (Sum.inl i) (w, z)) ∂(piN ι κ V) = A (Function.update w.1 i P.bL, w.2) := fun w => rfl
  simp_rw [e]
  rw [lint_upd_two_L P.PL P.PR i P.bL hA (hB.lintegral_prod_right'), lintegral_prod _ hB.aemeasurable]

/-- **Factorisation over an `R`-block.** -/
lemma PopProb.lint_updB_mul_R (j : κ) {h : W × Zs → ℝ≥0∞} (hh : Measurable h) {B : ER × EK → ℝ≥0∞}
    (hB : Measurable B) :
    ∫⁻ x, h (P.updB (Sum.inr j) x) * B (x.1.2 j, x.2.2 j) ∂((PW ι κ P.PL P.PR).prod (piN ι κ V)) =
      (∫⁻ x, h (P.updB (Sum.inr j) x) ∂((PW ι κ P.PL P.PR).prod (piN ι κ V))) *
        ∫⁻ p, B p ∂(P.PR.prod (multivariateGaussian 0 (((Fintype.card ι : ℝ) / (Fintype.card κ : ℝ)) • V.QL))) := by
  have := P.pL
  have := P.pR
  set NL : Measure EK := multivariateGaussian 0 V.QR
  set NR : Measure EK := multivariateGaussian 0 (((Fintype.card ι : ℝ) / (Fintype.card κ : ℝ)) • V.QL)
  have hmh : Measurable fun x : W × Zs => h (P.updB (Sum.inr j) x) := hh.comp (P.measurable_updB _)
  have hmB : Measurable fun x : W × Zs => B (x.1.2 j, x.2.2 j) :=
    hB.comp ((((measurable_pi_apply j).comp measurable_snd).comp measurable_fst).prodMk
      (((measurable_pi_apply j).comp measurable_snd).comp measurable_snd))
  have hm2 : Measurable fun x : W × Zs => h (P.updB (Sum.inr j) x) * B (x.1.2 j, x.2.2 j) := hmh.mul hmB
  rw [lintegral_prod _ hm2.aemeasurable, lintegral_prod _ hmh.aemeasurable]
  have inner : ∀ w : W, ∫⁻ z, h (P.updB (Sum.inr j) (w, z)) * B ((w, z).1.2 j, (w, z).2.2 j) ∂(piN ι κ V) =
      (∫⁻ z, h (P.updB (Sum.inr j) (w, z)) ∂(piN ι κ V)) * ∫⁻ a, B (w.2 j, a) ∂NR := fun w => by
    have := lint_upd_two_R NL NR j 0 (h := fun z : Zs => h (P.updV (Sum.inr j) w, z))
      (hh.comp measurable_prodMk_left) (B := fun a => B (w.2 j, a)) (hB.comp measurable_prodMk_left)
    exact this
  rw [lintegral_congr inner]
  set A : W → ℝ≥0∞ := fun w' => ∫⁻ z, h (w', updZ (Sum.inr j) z) ∂(piN ι κ V)
  have hA : Measurable A :=
    (hh.comp (measurable_fst.prodMk ((measurable_updZ _).comp measurable_snd))).lintegral_prod_right'
  have e : ∀ w : W, ∫⁻ z, h (P.updB (Sum.inr j) (w, z)) ∂(piN ι κ V) = A (w.1, Function.update w.2 j P.bR) := fun w => rfl
  simp_rw [e]
  rw [lint_upd_two_R P.PL P.PR j P.bR hA (hB.lintegral_prod_right'), lintegral_prod _ hB.aemeasurable]

/-! ### 4. Integrability in the noise -/

/-- `‖∇f(0; w_r)‖`. -/
noncomputable def PopProb.grn : ι ⊕ κ → W → ℝ
  | Sum.inl i, w => ‖(P.FL.R (w.1 i)).gr 0‖
  | Sum.inr j, w => ‖(P.FR.R (w.2 j)).gr 0‖

lemma PopProb.norm_solr_le (w : W) (z : Zs) (r : ι ⊕ κ) :
    ‖P.solr V w z r‖ ≤ P.Kb V * (‖zrow z r‖ + P.grn r w) := by
  cases r with
  | inl i =>
    have h := P.FL.norm_sol_le V.sokL (w.1 i) (z.1 i)
    have hk : P.FL.κr (-V.χR) ≤ P.Kb V := le_max_left _ _
    exact h.trans (mul_le_mul_of_nonneg_right hk (by positivity))
  | inr j =>
    have h := P.FR.norm_sol_le (V.sokR P.α) (w.2 j) (z.2 j)
    have hk : P.FR.κr (-(P.α • V.χL)) ≤ P.Kb V := le_max_right _ _
    exact h.trans (mul_le_mul_of_nonneg_right hk (by positivity))

lemma PopProb.norm_Xt_le (w : W) (z' z : Zs) (hle : ∀ r, ‖zrow z' r‖ ≤ ‖zrow z r‖) :
    ‖P.Xt V w z'‖ ≤ P.Kb V * ((Fintype.card (ι ⊕ κ) : ℝ) * ‖asm z‖ + ∑ r, P.grn r w) := by
  have hK := P.Kb_nonneg V
  unfold PopProb.Xt
  refine (norm_sum_le _ _).trans ?_
  simp_rw [norm_embL]
  have h1 : ∀ r, ‖P.solr V w z' r‖ ≤ P.Kb V * (‖asm z‖ + P.grn r w) := fun r => by
    refine (P.norm_solr_le V w z' r).trans (mul_le_mul_of_nonneg_left ?_ hK)
    have := (hle r).trans (le_of_eq (by rw [rowL_asm]) : ‖zrow z r‖ ≤ ‖rowL r (asm z)‖)
    have := norm_rowL_le r (asm z)
    linarith
  refine (Finset.sum_le_sum fun r _ => h1 r).trans (le_of_eq ?_)
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- `z ↦ ζ(X̃(w, u(z)))` is integrable under the noise law when `u` does not increase the rows. -/
lemma PopProb.integrable_obs_Xt [Nonempty ι] [Nonempty κ] {Q : Consts ι κ} (o : Frozen.Obs Sp) {Cζ : ℝ} (hC : 0 ≤ Cζ)
    (q : ℕ) (h1 : ∀ z, ‖o.gΦ z‖ ≤ Cζ / Q.s * (1 + ‖z‖ / Q.s) ^ q) (w : W) {u : Zs → Zs} (hu : Continuous u)
    (hle : ∀ z r, ‖zrow (u z) r‖ ≤ ‖zrow z r‖) :
    Integrable (fun z => o.Φ (P.Xt V w (u z))) (piN ι κ V) := by
  have hs0 := Q.s_pos
  have hK := P.Kb_nonneg V
  set a : ℝ := 1 + P.Kb V * (∑ r, P.grn r w) / Q.s
  set b : ℝ := P.Kb V * (Fintype.card (ι ⊕ κ) : ℝ) / Q.s
  have hgr : 0 ≤ ∑ r, P.grn r w := Finset.sum_nonneg fun r _ => by cases r <;> exact norm_nonneg _
  have ha : 0 ≤ a := by positivity
  have hb : 0 ≤ b := by positivity
  set g : Sp → ℝ := fun y => |o.Φ 0| + Cζ * (a + b * ‖y‖) ^ (q + 1)
  have hpsd : (((Fintype.card ι : ℝ) / (Fintype.card κ : ℝ)) • V.QL).PosSemidef := V.psdL.smul (by positivity)
  have hgi : Integrable g (multivariateGaussian 0 (bd (ι := ι) (κ := κ) V.QR
      (((Fintype.card ι : ℝ) / (Fintype.card κ : ℝ)) • V.QL))) := by
    have hm : MemLp (fun y : Sp => a + b * ‖y‖) (q + 1 : ℕ) (multivariateGaussian 0 (bd (ι := ι) (κ := κ) V.QR
        (((Fintype.card ι : ℝ) / (Fintype.card κ : ℝ)) • V.QL))) :=
      (memLp_const a).add ((IsGaussian.memLp_id _ _ (by simp)).norm.const_mul b)
    have hi := hm.integrable_norm_pow (by omega)
    refine (integrable_const _).add (hi.const_mul Cζ |>.congr (ae_of_all _ fun y => ?_))
    have hy : 0 ≤ a + b * ‖y‖ := add_nonneg ha (mul_nonneg hb (norm_nonneg _))
    show Cζ * ‖a + b * ‖y‖‖ ^ (q + 1) = Cζ * (a + b * ‖y‖) ^ (q + 1)
    rw [Real.norm_eq_abs, abs_of_nonneg hy]
  rw [← map_asm V.psdR hpsd] at hgi
  have hgi' : Integrable (fun z => g (asm z)) (piN ι κ V) :=
    (integrable_map_measure hgi.aestronglyMeasurable continuous_asm.measurable.aemeasurable).1 hgi
  have hΦc : Continuous o.Φ := continuous_iff_continuousAt.2 fun z => (o.hΦ z).continuousAt
  have hc : Continuous fun z => P.Xt V w (u z) := by
    have h := (P.continuous_Xt V).comp (continuous_const.prodMk hu : Continuous fun z => (w, u z))
    exact h
  refine hgi'.mono' (hΦc.comp hc).aestronglyMeasurable (ae_of_all _ fun z => ?_)
  rw [Real.norm_eq_abs]
  refine (abs_obs_le o hC q h1 _).trans ?_
  have hX := P.norm_Xt_le V w (u z) z (hle z)
  have hX' : 1 + ‖P.Xt V w (u z)‖ / Q.s ≤ a + b * ‖asm z‖ := by
    have e : a + b * ‖asm z‖ = 1 + P.Kb V * ((Fintype.card (ι ⊕ κ) : ℝ) * ‖asm z‖ + ∑ r, P.grn r w) / Q.s := by
      simp only [a, b]; field_simp; ring
    rw [e]
    gcongr
  have h0 : 0 ≤ 1 + ‖P.Xt V w (u z)‖ / Q.s := by positivity
  have hp := pow_le_pow_left₀ h0 hX' (q + 1)
  show |o.Φ 0| + Cζ * (1 + ‖P.Xt V w (u z)‖ / Q.s) ^ (q + 1) ≤ |o.Φ 0| + Cζ * (a + b * ‖asm z‖) ^ (q + 1)
  nlinarith

lemma norm_zrow_updZ_le (r : ι ⊕ κ) (z : Zs) (r' : ι ⊕ κ) : ‖zrow (updZ r z) r'‖ ≤ ‖zrow z r'‖ := by
  cases r with
  | inl i =>
    cases r' with
    | inl i' =>
      by_cases h : i' = i
      · subst h; simp [zrow, updZ]
      · simp [zrow, updZ, Function.update_of_ne h]
    | inr j' => simp [zrow, updZ]
  | inr j =>
    cases r' with
    | inl i' => simp [zrow, updZ]
    | inr j' =>
      by_cases h : j' = j
      · subst h; simp [zrow, updZ]
      · simp [zrow, updZ, Function.update_of_ne h]

/-! ### 5. The block moments -/

/-- `‖∇f_L(0; 0)‖ + ‖∇f_R(0; 0)‖`. -/
noncomputable def PopProb.c00 : ℝ := ‖(P.FL.R P.bL).gr 0‖ + ‖(P.FR.R P.bR).gr 0‖

lemma PopProb.c00_nonneg : 0 ≤ P.c00 := by unfold PopProb.c00; positivity

/-- The block moment `E(1 + T_r)^{4q+8}`, bounded by Gaussian moments and `E‖∇f(0; ξ)‖^{4q+8}`. -/
noncomputable def PopProb.MiB (q : ℕ) : ℝ :=
  sideMom P.FL P.PL (multivariateGaussian 0 V.QR) (2 * q + 4) P.c00 +
    sideMom P.FR P.PR (multivariateGaussian 0 (P.α • V.QL)) (2 * q + 4) P.c00

lemma PopProb.MiB_nonneg (q : ℕ) : 0 ≤ P.MiB V q :=
  add_nonneg (sideMom_nonneg _ _ _ _ P.c00_nonneg) (sideMom_nonneg _ _ _ _ P.c00_nonneg)

lemma gauss_mom (A : Matrix K K ℝ) (n : ℕ) :
    Integrable (fun z : EK => ‖z‖ ^ n) (multivariateGaussian 0 A) := by
  rcases Nat.eq_zero_or_pos n with h | h
  · subst h; simp
  · exact (IsGaussian.memLp_id _ (n : ℝ≥0∞) (by simp)).integrable_norm_pow (by omega)

/-- **Block factorisation with moments**: for `φ(t) ≤ (1 + t)^{4q+8}`,
`E[h(updB_r x) φ(T_r(x))] ≤ E[h(updB_r x)] · MiB`. -/
lemma PopProb.lint_Tb_le [Nonempty ι] [Nonempty κ] {Q : Consts ι κ} (H : P.QHyps Q) (q : ℕ)
    (mNL : Integrable (fun ξ => g0sq P.FL ξ ^ (8 * (q + 1))) P.PL)
    (mNR : Integrable (fun ς => g0sq P.FR ς ^ (8 * (q + 1))) P.PR)
    (r : ι ⊕ κ) {h : W × Zs → ℝ≥0∞} (hh : Measurable h) {φ : ℝ → ℝ} (hφ : Continuous φ)
    (hφle : ∀ t, 0 ≤ t → φ t ≤ (1 + t) ^ (4 * q + 8)) :
    ∫⁻ x, h (P.updB r x) * ENNReal.ofReal (φ (P.Tb r x)) ∂((PW ι κ P.PL P.PR).prod (piN ι κ V)) ≤
      (∫⁻ x, h (P.updB r x) ∂((PW ι κ P.PL P.PR).prod (piN ι κ V))) * ENNReal.ofReal (P.MiB V q) := by
  have := P.pL
  have := P.pR
  have hα : (Fintype.card ι : ℝ) / (Fintype.card κ : ℝ) = P.α := by rw [np_ratio Q, H.hα]
  have e48 : 4 * q + 8 = 2 * (2 * q + 4) := by ring
  have hq : 2 * q + 4 ≤ 8 * (q + 1) := by omega
  have hGL := integrable_pow_of_le (continuous_g0sq P.FL).aestronglyMeasurable (g0sq_nonneg P.FL) hq mNL
  have hGR := integrable_pow_of_le (continuous_g0sq P.FR).aestronglyMeasurable (g0sq_nonneg P.FR) hq mNR
  have hc0 := P.c00_nonneg
  have hMi := P.MiB_nonneg V q
  cases r with
  | inl i =>
    set B : EL × EK → ℝ≥0∞ := fun p => ENNReal.ofReal (φ (‖p.2‖ + ‖(P.FL.R p.1).gr 0‖ + P.c00))
    have hB : Measurable B := (ENNReal.continuous_ofReal.comp (hφ.comp ((continuous_snd.norm.add
      (P.FL.continuous_gr0.comp continuous_fst).norm).add continuous_const))).measurable
    have e := P.lint_updB_mul_L V i hh hB
    have e' : ∫⁻ x, h (P.updB (Sum.inl i) x) * ENNReal.ofReal (φ (P.Tb (Sum.inl i) x))
        ∂((PW ι κ P.PL P.PR).prod (piN ι κ V)) =
        ∫⁻ x, h (P.updB (Sum.inl i) x) * B (x.1.1 i, x.2.1 i) ∂((PW ι κ P.PL P.PR).prod (piN ι κ V)) := rfl
    rw [e', e]
    gcongr
    have hs := lint_side_le P.FL P.PL (multivariateGaussian 0 V.QR) (2 * q + 4) hc0 (gauss_mom _ _) hGL
    refine (lintegral_mono fun p => ENNReal.ofReal_le_ofReal ?_).trans (hs.trans (ENNReal.ofReal_le_ofReal ?_))
    · rw [← e48]
      have : 0 ≤ ‖p.2‖ + ‖(P.FL.R p.1).gr 0‖ + P.c00 := by positivity
      exact hφle _ this
    · have := sideMom_nonneg P.FR P.PR (multivariateGaussian 0 (P.α • V.QL)) (2 * q + 4) hc0
      unfold PopProb.MiB; linarith
  | inr j =>
    set B : ER × EK → ℝ≥0∞ := fun p => ENNReal.ofReal (φ (‖p.2‖ + ‖(P.FR.R p.1).gr 0‖ + P.c00))
    have hB : Measurable B := (ENNReal.continuous_ofReal.comp (hφ.comp ((continuous_snd.norm.add
      (P.FR.continuous_gr0.comp continuous_fst).norm).add continuous_const))).measurable
    have e := P.lint_updB_mul_R V j hh hB
    rw [hα] at e
    have e' : ∫⁻ x, h (P.updB (Sum.inr j) x) * ENNReal.ofReal (φ (P.Tb (Sum.inr j) x))
        ∂((PW ι κ P.PL P.PR).prod (piN ι κ V)) =
        ∫⁻ x, h (P.updB (Sum.inr j) x) * B (x.1.2 j, x.2.2 j) ∂((PW ι κ P.PL P.PR).prod (piN ι κ V)) := rfl
    rw [e', e]
    gcongr
    have hs := lint_side_le P.FR P.PR (multivariateGaussian 0 (P.α • V.QL)) (2 * q + 4) hc0 (gauss_mom _ _) hGR
    refine (lintegral_mono fun p => ENNReal.ofReal_le_ofReal ?_).trans (hs.trans (ENNReal.ofReal_le_ofReal ?_))
    · rw [← e48]
      have : 0 ≤ ‖p.2‖ + ‖(P.FR.R p.1).gr 0‖ + P.c00 := by positivity
      exact hφle _ this
    · have := sideMom_nonneg P.FL P.PL (multivariateGaussian 0 V.QR) (2 * q + 4) hc0
      unfold PopProb.MiB; linarith

/-! ### 6. The variance bound at `s = 0` -/

/-- The constant `V₀` of `var0_le_block`. -/
noncomputable def PopProb.V0B (Q : Consts ι κ) (Cζ : ℝ) (q : ℕ) : ℝ :=
  4 * P.Kb V ^ 2 * P.MiB V q * Cζ ^ 2 * P.MwAnn V Q q +
    (1 + Q.α⁻¹) * Cζ ^ 2 * (4 * P.Kb V ^ 4 * P.MiB V q + 2 * P.Kb V ^ 4) *
      ((P.MwAnn V Q q + (1 + P.Kb V) ^ (4 * q) * P.MiB V q) / 2)

/-- **Efron–Stein over (row input, row noise) blocks**: for **every** `PopProb` (no regularity of the row problems in
the row input) and arbitrary laws of the row inputs, `Var_w(E_g ζ(x_0)) ≤ V₀/n`, with `V₀` independent of `n`, given
`E‖∇f(0; ξ)‖^{16(q+1)} < ∞`. -/
theorem PopProb.var0_le_block [Nonempty ι] [Nonempty κ] {Q : Consts ι κ} (H : P.QHyps Q)
    (o : Frozen.Obs Sp) {Cζ : ℝ} (hC : 0 ≤ Cζ) (q : ℕ)
    (h1 : ∀ z, ‖o.gΦ z‖ ≤ Cζ / Q.s * (1 + ‖z‖ / Q.s) ^ q)
    (h2 : ∀ z, ‖fderiv ℝ o.gΦ z‖ ≤ Cζ / nR * (1 + ‖z‖ / Q.s) ^ q)
    (mNL : Integrable (fun ξ => g0sq P.FL ξ ^ (8 * (q + 1))) P.PL)
    (mNR : Integrable (fun ς => g0sq P.FR ς ^ (8 * (q + 1))) P.PR) :
    variance (fun w : W => ∫ g, o.Φ ((P.inst V w.1 w.2).core.X (θs 0 g)) ∂(gaussPi (NC ι κ K + 1)))
      (PW ι κ P.PL P.PR) ≤ P.V0B V Q Cζ q / nR := by
  have := P.pL
  have := P.pR
  set γ := gaussPi (NC ι κ K + 1)
  set μW := PW ι κ P.PL P.PR
  set μN := piN ι κ V
  set μB := μW.prod μN
  set Xf : W × Zs → Sp := fun x => P.Xt V x.1 x.2 with hXf
  set F : W × Zs → ℝ := fun x => o.Φ (Xf x) with hFdef
  set F0 : W × (Fin (NC ι κ K + 1) → ℝ) → ℝ := fun x => o.Φ ((P.inst V x.1.1 x.1.2).core.X (θs 0 x.2)) with hF0
  set μ0 : W → ℝ := fun w => ∫ g, F0 (w, g) ∂γ with hμ0
  set cB : ι ⊕ κ → W → ℝ := fun r w => ∫ z, F (P.updB r (w, z)) ∂μN with hcB
  have hXc : Continuous Xf := P.continuous_Xt V
  have hΦc : Continuous o.Φ := continuous_iff_continuousAt.2 fun z => (o.hΦ z).continuousAt
  have hgc : Continuous o.gΦ := o.hgΦ.continuous
  have hFc : Continuous F := hΦc.comp hXc
  have hF0c : Continuous F0 := hΦc.comp (P.continuous_Xs V 0)
  have hμ0z : ∀ w, μ0 w = ∫ z, F (w, z) ∂μN := fun w => P.integral_X0_eq V H w hΦc
  have hm4L := PopProb.m4_of_m8 q (continuous_g0sq P.FL) (fun _ => sq_nonneg _) mNL
  have hm4R := PopProb.m4_of_m8 q (continuous_g0sq P.FR) (fun _ => sq_nonneg _) mNR
  set KC := P.Kb V
  have hKC0 : 0 ≤ KC := P.Kb_nonneg V
  set Mb := P.MwAnn V Q q
  set Mi := P.MiB V q
  have hMi0 : 0 ≤ Mi := P.MiB_nonneg V q
  have hMb0 : 0 ≤ Mb := (integral_nonneg fun w => P.Mw_nonneg V H q w).trans (P.integral_Mw_le V H q hm4L hm4R)
  set Z := (Mb + (1 + KC) ^ (4 * q) * Mi) / 2
  have hZ0 : 0 ≤ Z := by positivity
  have hn0 : 0 < nR := nR_pos Q
  set c := Cζ / nR
  have hc0 : 0 ≤ c := div_nonneg hC hn0.le
  have hs0 := Q.s_pos
  set U : W × Zs → ℝ := fun x => 1 + ‖Xf x‖ / Q.s
  have hU1 : ∀ x, 1 ≤ U x := fun x => by
    have : 0 ≤ ‖Xf x‖ / Q.s := by positivity
    simp only [U]; linarith
  have hUc : Continuous U := continuous_const.add (hXc.norm.div_const _)
  have hU4 : ∫⁻ x, ENNReal.ofReal (U x ^ (4 * q)) ∂μB ≤ ENNReal.ofReal Mb := by
    have hm : Measurable fun y : Sp => ENNReal.ofReal ((1 + ‖y‖ / Q.s) ^ (4 * q)) :=
      (ENNReal.continuous_ofReal.comp ((continuous_const.add (continuous_norm.div_const _)).pow _)).measurable
    have e := P.lintegral_PJ_eq V H hm
    refine le_of_eq_of_le ?_ (P.lint_U_le V H q hm4L hm4R)
    rw [e]
  have hupc : ∀ r : ι ⊕ κ, Continuous fun x : W × Zs => P.updB r x := P.continuous_updB
  have htnc : ∀ r : ι ⊕ κ, Continuous fun x : W × Zs => P.Tb r x := fun r => by
    cases r with
    | inl i =>
      exact (((continuous_apply i).comp (continuous_fst.comp continuous_snd)).norm.add
        (P.FL.continuous_gr0.comp ((continuous_apply i).comp (continuous_fst.comp continuous_fst))).norm).add
          continuous_const
    | inr j =>
      exact (((continuous_apply j).comp (continuous_snd.comp continuous_snd)).norm.add
        (P.FR.continuous_gr0.comp ((continuous_apply j).comp (continuous_snd.comp continuous_fst))).norm).add
          continuous_const
  have hTb0 : ∀ (r : ι ⊕ κ) (x : W × Zs), 0 ≤ P.Tb r x := fun r x => P.Tb_nonneg r x
  -- per-row quantities
  set L : ι ⊕ κ → ℝ≥0∞ := fun r => ∫⁻ x, ENNReal.ofReal ((F x - F (P.updB r x)) ^ 2) ∂μB
  set Ap : ι ⊕ κ → W × Zs → ℝ := fun r x => ‖rowL r (o.gΦ (Xf (P.updB r x)))‖ ^ 2
  set G0 : ι ⊕ κ → W × Zs → ℝ := fun r x => ‖rowL r (o.gΦ (Xf x))‖ ^ 2
  set Bt : ℕ → ι ⊕ κ → W × Zs → ℝ := fun a r x =>
    (c * (U x * (1 + KC * P.Tb r x)) ^ q) ^ 2 * (KC * P.Tb r x) ^ a
  have mo : ∀ {f : W × Zs → ℝ}, Continuous f → Measurable fun x => ENNReal.ofReal (f x) := fun hf =>
    (ENNReal.continuous_ofReal.comp hf).measurable
  -- integrability in the noise
  have hiz : ∀ w, Integrable (fun z => F (w, z)) μN := fun w =>
    P.integrable_obs_Xt V o hC q h1 w continuous_id (fun _ _ => le_rfl)
  have hizr : ∀ r w, Integrable (fun z => F (P.updB r (w, z))) μN := fun r w =>
    P.integrable_obs_Xt V o hC q h1 (P.updV r w) (continuous_updZ r) (fun z r' => norm_zrow_updZ_le r z r')
  -- Step A: Jensen in `z`
  have hA : ∀ r, ∫⁻ w, ENNReal.ofReal ((μ0 w - cB r w) ^ 2) ∂μW ≤ L r := fun r => by
    have hm : Measurable fun x : W × Zs => ENNReal.ofReal ((F x - F (P.updB r x)) ^ 2) :=
      (ENNReal.continuous_ofReal.comp ((hFc.sub (hFc.comp (hupc r))).pow 2)).measurable
    simp only [L, μB]
    rw [lintegral_prod _ hm.aemeasurable]
    refine lintegral_mono fun w => ?_
    have e : μ0 w - cB r w = ∫ z, (F (w, z) - F (P.updB r (w, z))) ∂μN := by
      rw [hμ0z w, integral_sub (hiz w) (hizr r w)]
    rw [e]
    have hD : AEStronglyMeasurable (fun z => F (w, z) - F (P.updB r (w, z))) μN :=
      ((hFc.comp (continuous_const.prodMk continuous_id)).sub
        (hFc.comp ((hupc r).comp (continuous_const.prodMk continuous_id)))).aestronglyMeasurable
    have hJ := sq_int_le μN hD
    have eo : ∀ a : ℝ, ENNReal.ofReal (a ^ 2) = ‖a‖ₑ ^ 2 := fun a => by
      rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
    simp_rw [eo]; exact hJ
  -- Step B: pointwise bounds
  have hpt : ∀ r x, (F x - F (P.updB r x)) ^ 2 ≤ 2 * KC ^ 2 * (Ap r x * P.Tb r x ^ 2) + 2 * Bt 4 r x ∧
      Ap r x ≤ 2 * G0 r x + 2 * Bt 2 r x := fun r x => by
    obtain ⟨δ, hδ, hδn⟩ := P.Xt_updB V r x
    have hX' : Xf (P.updB r x) = Xf x - embL r δ := hδ
    obtain ⟨d1, d2⟩ := obs_row_diff o Q hC q h2 (Xf x) r δ hδn
    simp only [Ap, G0, Bt, F, hX']
    constructor
    · refine d1.trans (le_of_eq ?_); simp only [U, c]; ring
    · refine d2.trans (le_of_eq ?_); simp only [U, c]; ring
  have hApc : ∀ r, Continuous (Ap r) := fun r => ((continuous_norm.comp ((rowL r).continuous.comp
    (hgc.comp (hXc.comp (hupc r))))).pow 2)
  have hG0c : ∀ r, Continuous (G0 r) := fun r => ((continuous_norm.comp ((rowL r).continuous.comp
    (hgc.comp hXc))).pow 2)
  have hBtc : ∀ a r, Continuous (Bt a r) := fun a r =>
    ((continuous_const.mul ((hUc.mul (continuous_const.add (continuous_const.mul (htnc r)))).pow q)).pow 2).mul
      ((continuous_const.mul (htnc r)).pow a)
  have hAp0 : ∀ r x, 0 ≤ Ap r x := fun r x => sq_nonneg _
  have hG00 : ∀ r x, 0 ≤ G0 r x := fun r x => sq_nonneg _
  have hBt0 : ∀ a r x, 0 ≤ Bt a r x := fun a r x => by
    have := hTb0 r x; simp only [Bt]; positivity
  -- block moments
  have hTm : ∀ r, ∫⁻ x, ENNReal.ofReal ((1 + P.Tb r x) ^ (4 * q + 8)) ∂μB ≤ ENNReal.ofReal Mi := fun r => by
    have h := P.lint_Tb_le V H q mNL mNR r (h := fun _ => 1) measurable_const
      (φ := fun t => (1 + t) ^ (4 * q + 8)) (by fun_prop) (fun t _ => le_rfl)
    simp only [one_mul, lintegral_const, measure_univ] at h
    simpa using h
  -- Step C: the `B`-terms
  have hBt : ∀ a, a ≤ 4 → ∀ r, ∫⁻ x, ENNReal.ofReal (Bt a r x) ∂μB ≤ ENNReal.ofReal (c ^ 2 * KC ^ a * Z) := by
    intro a ha r
    have hpt' : ∀ x, Bt a r x ≤ c ^ 2 * KC ^ a / 2 * (U x ^ (4 * q) +
        (1 + KC) ^ (4 * q) * (1 + P.Tb r x) ^ (4 * q + 8)) := fun x =>
      bterm_le q a ha (hU1 x) (hTb0 r x) hKC0 hc0
    have hc2 : 0 ≤ c ^ 2 * KC ^ a / 2 := by positivity
    refine (lintegral_mono fun x => ENNReal.ofReal_le_ofReal (hpt' x)).trans ?_
    simp_rw [ENNReal.ofReal_mul hc2]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have hsplit : ∫⁻ x, ENNReal.ofReal (U x ^ (4 * q) + (1 + KC) ^ (4 * q) * (1 + P.Tb r x) ^ (4 * q + 8)) ∂μB =
        ∫⁻ x, ENNReal.ofReal (U x ^ (4 * q)) ∂μB +
          ENNReal.ofReal ((1 + KC) ^ (4 * q)) * ∫⁻ x, ENNReal.ofReal ((1 + P.Tb r x) ^ (4 * q + 8)) ∂μB := by
      have e : ∀ x, ENNReal.ofReal (U x ^ (4 * q) + (1 + KC) ^ (4 * q) * (1 + P.Tb r x) ^ (4 * q + 8)) =
          ENNReal.ofReal (U x ^ (4 * q)) + ENNReal.ofReal ((1 + KC) ^ (4 * q)) *
            ENNReal.ofReal ((1 + P.Tb r x) ^ (4 * q + 8)) := fun x => by
        have := hTb0 r x
        rw [ENNReal.ofReal_add (pow_nonneg (by linarith [hU1 x]) _) (by positivity), ENNReal.ofReal_mul (by positivity)]
      simp_rw [e]
      rw [lintegral_add_left (mo (f := fun x => U x ^ (4 * q)) (hUc.pow _)), lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    rw [hsplit]
    calc ENNReal.ofReal (c ^ 2 * KC ^ a / 2) * (∫⁻ x, ENNReal.ofReal (U x ^ (4 * q)) ∂μB +
          ENNReal.ofReal ((1 + KC) ^ (4 * q)) * ∫⁻ x, ENNReal.ofReal ((1 + P.Tb r x) ^ (4 * q + 8)) ∂μB)
        ≤ ENNReal.ofReal (c ^ 2 * KC ^ a / 2) * (ENNReal.ofReal Mb + ENNReal.ofReal ((1 + KC) ^ (4 * q)) * ENNReal.ofReal Mi) := by
          gcongr
          exact hTm r
      _ = ENNReal.ofReal (c ^ 2 * KC ^ a * Z) := by
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add hMb0 (by positivity),
            ← ENNReal.ofReal_mul hc2]
          congr 1; simp only [Z]; ring
  -- Step D: the gradient terms
  set Gr : ι ⊕ κ → ℝ≥0∞ := fun r => ∫⁻ x, ENNReal.ofReal (G0 r x) ∂μB
  have hGsum : ∑ r, Gr r ≤ ENNReal.ofReal (Cζ ^ 2 / nR * Mb) := by
    simp only [Gr]
    rw [← lintegral_finsetSum _ fun r _ => mo (hG0c r)]
    have hpt' : ∀ x, ∑ r, ENNReal.ofReal (G0 r x) ≤ ENNReal.ofReal (Cζ ^ 2 / nR * U x ^ (4 * q)) := fun x => by
      rw [← ENNReal.ofReal_sum_of_nonneg fun r _ => hG00 r x]
      refine ENNReal.ofReal_le_ofReal ?_
      simp only [G0]
      rw [sum_norm_rowL_sq]
      have hg := pow_le_pow_left₀ (norm_nonneg _) (h1 (Xf x)) 2
      have e : (Cζ / Q.s * (1 + ‖Xf x‖ / Q.s) ^ q) ^ 2 = Cζ ^ 2 / nR * U x ^ (2 * q) := by
        rw [mul_pow, div_pow, Q.s_sq, ← pow_mul, mul_comm q 2]
      rw [e] at hg
      refine hg.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (hU1 x) (by omega)) (by positivity))
    refine (lintegral_mono hpt').trans ?_
    simp_rw [ENNReal.ofReal_mul (by positivity : (0:ℝ) ≤ Cζ ^ 2 / nR)]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    gcongr
  have hGfin : ∀ r, Gr r ≠ ⊤ := fun r =>
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top ((Finset.single_le_sum (fun r _ => bot_le) (Finset.mem_univ r)).trans hGsum)
  -- Step E: per-row bound
  set ρ : ι ⊕ κ → ℝ := fun r => 2 * KC ^ 2 * ((2 * (Gr r).toReal + 2 * (c ^ 2 * KC ^ 2 * Z)) * Mi) +
    2 * (c ^ 2 * KC ^ 4 * Z)
  have hL : ∀ r, L r ≤ ENNReal.ofReal (ρ r) := fun r => by
    have hfac : ∫⁻ x, ENNReal.ofReal (Ap r x) * ENNReal.ofReal (P.Tb r x ^ 2) ∂μB ≤
        (∫⁻ x, ENNReal.ofReal (Ap r x) ∂μB) * ENNReal.ofReal Mi := by
      set a : W × Zs → ℝ≥0∞ := fun y => ENNReal.ofReal (‖rowL r (o.gΦ (Xf y))‖ ^ 2)
      have ha : Measurable a := mo ((continuous_norm.comp ((rowL r).continuous.comp (hgc.comp hXc))).pow 2)
      have hφle : ∀ t : ℝ, 0 ≤ t → t ^ 2 ≤ (1 + t) ^ (4 * q + 8) := fun t ht =>
        (pow_le_pow_left₀ ht (by linarith) 2).trans (pow_le_pow_right₀ (by linarith) (by omega))
      have h := P.lint_Tb_le V H q mNL mNR r ha (φ := fun t => t ^ 2) (continuous_pow 2) hφle
      exact h
    have hApb : ∫⁻ x, ENNReal.ofReal (Ap r x) ∂μB ≤
        ENNReal.ofReal 2 * Gr r + ENNReal.ofReal (2 * (c ^ 2 * KC ^ 2 * Z)) := by
      refine (lintegral_mono fun x => ENNReal.ofReal_le_ofReal (hpt r x).2).trans ?_
      have e : ∀ x, ENNReal.ofReal (2 * G0 r x + 2 * Bt 2 r x) =
          ENNReal.ofReal 2 * ENNReal.ofReal (G0 r x) + ENNReal.ofReal 2 * ENNReal.ofReal (Bt 2 r x) := fun x => by
        rw [ENNReal.ofReal_add (by linarith [hG00 r x]) (by linarith [hBt0 2 r x]),
          ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_mul zero_le_two]
      simp_rw [e]
      rw [lintegral_add_left ((mo (hG0c r)).const_mul _), lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      have := hBt 2 (by norm_num) r
      calc ENNReal.ofReal 2 * Gr r + ENNReal.ofReal 2 * ∫⁻ x, ENNReal.ofReal (Bt 2 r x) ∂μB
          ≤ ENNReal.ofReal 2 * Gr r + ENNReal.ofReal 2 * ENNReal.ofReal (c ^ 2 * KC ^ 2 * Z) := by gcongr
        _ = _ := by rw [ENNReal.ofReal_mul zero_le_two]
    have step1 : L r ≤ ENNReal.ofReal (2 * KC ^ 2) * ∫⁻ x, ENNReal.ofReal (Ap r x) * ENNReal.ofReal (P.Tb r x ^ 2) ∂μB +
        ENNReal.ofReal 2 * ∫⁻ x, ENNReal.ofReal (Bt 4 r x) ∂μB := by
      refine (lintegral_mono fun x => ENNReal.ofReal_le_ofReal (hpt r x).1).trans (le_of_eq ?_)
      have e : ∀ x, ENNReal.ofReal (2 * KC ^ 2 * (Ap r x * P.Tb r x ^ 2) + 2 * Bt 4 r x) =
          ENNReal.ofReal (2 * KC ^ 2) * (ENNReal.ofReal (Ap r x) * ENNReal.ofReal (P.Tb r x ^ 2)) +
            ENNReal.ofReal 2 * ENNReal.ofReal (Bt 4 r x) := fun x => by
        have := hAp0 r x; have := hBt0 4 r x
        rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (q := Bt 4 r x) zero_le_two,
          ENNReal.ofReal_mul (q := Ap r x * P.Tb r x ^ 2) (by positivity : (0:ℝ) ≤ 2 * KC ^ 2),
          ENNReal.ofReal_mul (hAp0 r x)]
      simp_rw [e]
      have hmt : Measurable fun x : W × Zs =>
          ENNReal.ofReal (2 * KC ^ 2) * (ENNReal.ofReal (Ap r x) * ENNReal.ofReal (P.Tb r x ^ 2)) :=
        ((mo (hApc r)).mul (mo (f := fun x => P.Tb r x ^ 2) ((htnc r).pow 2))).const_mul _
      rw [lintegral_add_left hmt,
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine step1.trans ?_
    have hG : Gr r = ENNReal.ofReal (Gr r).toReal := (ENNReal.ofReal_toReal (hGfin r)).symm
    have hGr0 : 0 ≤ (Gr r).toReal := ENNReal.toReal_nonneg
    calc ENNReal.ofReal (2 * KC ^ 2) * ∫⁻ x, ENNReal.ofReal (Ap r x) * ENNReal.ofReal (P.Tb r x ^ 2) ∂μB +
          ENNReal.ofReal 2 * ∫⁻ x, ENNReal.ofReal (Bt 4 r x) ∂μB
        ≤ ENNReal.ofReal (2 * KC ^ 2) * ((ENNReal.ofReal 2 * Gr r + ENNReal.ofReal (2 * (c ^ 2 * KC ^ 2 * Z))) *
            ENNReal.ofReal Mi) + ENNReal.ofReal 2 * ENNReal.ofReal (c ^ 2 * KC ^ 4 * Z) := by
          gcongr
          · exact hfac.trans (by gcongr)
          · exact hBt 4 le_rfl r
      _ = ENNReal.ofReal (ρ r) := by
          rw [hG, ← ENNReal.ofReal_mul zero_le_two, ← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul zero_le_two, ← ENNReal.ofReal_add (by positivity) (by positivity)]
  -- Step F: Efron–Stein
  have hμ0m : Measurable μ0 := (hF0c.stronglyMeasurable.integral_prod_right' (ν := γ)).measurable
  have hcBm : ∀ r, Measurable (cB r) := fun r =>
    ((hFc.comp (hupc r)).stronglyMeasurable.integral_prod_right' (ν := μN)).measurable
  have hsqw : ∀ w : W, MemLp (fun g => F0 (w, g)) 2 γ := fun w =>
    (memLp_two_iff_integrable_sq (hF0c.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable).2
      ((((P.inst V w.1 w.2).core.pg_comp_X (Real.sqrt 0) (Real.sqrt (1 - 0)) o.p0).pow 2).integrable
        (((hF0c.comp (continuous_const.prodMk continuous_id)).pow 2).aestronglyMeasurable))
  have hMwi := P.integrable_Mw V H q hm4L hm4R
  have hμ0L2 : MemLp μ0 2 μW := by
    refine (memLp_two_iff_integrable_sq hμ0m.aestronglyMeasurable).2 ?_
    refine ((integrable_const (2 * |o.Φ 0| ^ 2)).add (hMwi.const_mul (2 * Cζ ^ 2))).mono'
      (hμ0m.pow_const 2).aestronglyMeasurable (ae_of_all _ fun w => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have hJ := ES.sq_integral_le (hsqw w)
    have hsq := P.int_sq_obs_w V H w o hC q h1 ⟨le_rfl, zero_le_one⟩
    simp only [Pi.add_apply]
    have : (μ0 w) ^ 2 ≤ ∫ g, F0 (w, g) ^ 2 ∂γ := hJ
    linarith
  have hDr : ∀ r, MemLp (fun w => μ0 w - cB r w) 2 μW ∧
      ∫ w, (μ0 w - cB r w) ^ 2 ∂μW ≤ ρ r := fun r => by
    have hDm : Measurable fun w => μ0 w - cB r w := hμ0m.sub (hcBm r)
    have hlint := (hA r).trans (hL r)
    have hint : Integrable (fun w => (μ0 w - cB r w) ^ 2) μW := by
      refine ⟨(hDm.pow_const 2).aestronglyMeasurable, ?_⟩
      unfold HasFiniteIntegral
      have e : ∀ w, ‖(μ0 w - cB r w) ^ 2‖ₑ = ENNReal.ofReal ((μ0 w - cB r w) ^ 2) := fun w =>
        Real.enorm_of_nonneg (sq_nonneg _)
      simp_rw [e]
      exact lt_of_le_of_lt hlint ENNReal.ofReal_lt_top
    refine ⟨(memLp_two_iff_integrable_sq hDm.aestronglyMeasurable).2 hint, ?_⟩
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun w => sq_nonneg _) (hDm.pow_const 2).aestronglyMeasurable]
    have hρ0 : 0 ≤ ρ r := by
      have := ENNReal.toReal_nonneg (a := Gr r); simp only [ρ]; positivity
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hlint).trans (le_of_eq (ENNReal.toReal_ofReal hρ0))
  have hcL2 : ∀ r, MemLp (cB r) 2 μW := fun r => by
    have h := hμ0L2.sub (hDr r).1
    convert h using 1
    funext w; simp
  have hES := ES.efron_stein_two P.PL P.PR μ0 (fun i w => cB (Sum.inl i) w) (fun j w => cB (Sum.inr j) w)
    hμ0L2 (fun i => hcL2 (Sum.inl i)) (fun j => hcL2 (Sum.inr j))
    (fun i w t => by simp only [cB, PopProb.updB, PopProb.updV, Function.update_idem])
    (fun j w t => by simp only [cB, PopProb.updB, PopProb.updV, Function.update_idem])
  have hvar : variance μ0 μW = ES.V μW μ0 := variance_eq_integral hμ0m.aemeasurable
  rw [hvar]
  refine hES.trans ?_
  have hsumρ : (∑ i : ι, ρ (Sum.inl i)) + ∑ j : κ, ρ (Sum.inr j) ≤ P.V0B V Q Cζ q / nR := by
    rw [← Fintype.sum_sum_type (f := ρ)]
    have hGs : ∑ r, (Gr r).toReal ≤ Cζ ^ 2 / nR * Mb := by
      rw [← ENNReal.toReal_sum fun r _ => hGfin r]
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hGsum).trans (le_of_eq (ENNReal.toReal_ofReal (by positivity)))
    have hcard : (Fintype.card (ι ⊕ κ) : ℝ) * c ^ 2 = Cζ ^ 2 * (1 + Q.α⁻¹) / nR := by
      rw [Fintype.card_sum, Nat.cast_add]
      have hp : (Fintype.card κ : ℝ) = nR / Q.α := by rw [Q.hnp]; field_simp [Q.hα.ne']
      simp only [c]; rw [hp]; field_simp
    have e : ∑ r, ρ r = 2 * KC ^ 2 * (2 * (∑ r, (Gr r).toReal) * Mi) +
        (Fintype.card (ι ⊕ κ) : ℝ) * c ^ 2 * (4 * KC ^ 4 * Z * Mi + 2 * KC ^ 4 * Z) := by
      simp only [ρ, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum,
        ← Finset.sum_mul]
      ring
    rw [e, hcard]
    have hb := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hGs zero_le_two) hMi0)
      (by positivity : (0:ℝ) ≤ 2 * KC ^ 2)
    refine (add_le_add hb le_rfl).trans (le_of_eq ?_)
    simp only [PopProb.V0B, KC, Mb, Mi, Z]
    field_simp
    ring
  refine le_trans ?_ hsumρ
  exact add_le_add (Finset.sum_le_sum fun i _ => (hDr (Sum.inl i)).2) (Finset.sum_le_sum fun j _ => (hDr (Sum.inr j)).2)

/-- **Unconditional annealed `lem:var` and `cor:obs-smooth` (`L²`, variance and Chebyshev tail) for general smooth
observables `ζ`, for every non-convex MSR action and arbitrary row-input laws**, at every `s ∈ [0, 1]`, given
`E‖∇f(0; ξ)‖^{16(q+1)} < ∞`. No regularity in the row input is needed. -/
theorem PopProb.obs_var_tail_ann_block [Nonempty ι] [Nonempty κ]
    {Q : Consts ι κ} (H : P.QHyps Q) (hA : S.A.Nonempty) (hV : P.Φ V = V)
    (o : Frozen.Obs Sp) {Cζ : ℝ} (hC : 0 ≤ Cζ) (q : ℕ)
    (h1 : ∀ z, ‖o.gΦ z‖ ≤ Cζ / Q.s * (1 + ‖z‖ / Q.s) ^ q)
    (h2 : ∀ z, ‖fderiv ℝ o.gΦ z‖ ≤ Cζ / nR * (1 + ‖z‖ / Q.s) ^ q)
    (mNL : Integrable (fun ξ => g0sq P.FL ξ ^ (8 * (q + 1))) P.PL)
    (mNR : Integrable (fun ς => g0sq P.FR ς ^ (8 * (q + 1))) P.PR)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    let c0 := ∫ x, o.Φ ((P.inst V x.1.1 x.1.2).core.X (θs 0 x.2)) ∂(P.PJ ι κ)
    let C := 2 * P.CObsL2 V Q o Cζ q + 2 * P.V0B V Q Cζ q
    Integrable (fun x => (o.Φ ((P.inst V x.1.1 x.1.2).core.X (θs s x.2)) - c0) ^ 2) (P.PJ ι κ) ∧
    ∫ x, (o.Φ ((P.inst V x.1.1 x.1.2).core.X (θs s x.2)) - c0) ^ 2 ∂(P.PJ ι κ) ≤ C / nR ∧
    variance (fun x => o.Φ ((P.inst V x.1.1 x.1.2).core.X (θs s x.2))) (P.PJ ι κ) ≤ C / nR ∧
    ∀ t : ℝ, 0 < t →
      (P.PJ ι κ) {x | t / Q.s ≤ |o.Φ ((P.inst V x.1.1 x.1.2).core.X (θs s x.2)) - c0|} ≤
        ENNReal.ofReal (C / t ^ 2) :=
  P.obs_L2_var_tail_ann V H hA hV o hC q h1 h2 mNL mNR hs (P.var0_le_block V H o hC q h1 h2 mNL mNR)

end Block

/-! ### 7. Gradient descent and SGD -/

section Instances

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

/-- **Unconditional annealed `lem:var` and `cor:obs-smooth` for SGD (`thm:sgd`)**, with arbitrary laws of the row
inputs (labels and masks on the `L`-side, initial weights on the `R`-side), given `E|ℓ'(0; y)|^{16(q+1)} < ∞` and
`E|w₀|^{16(q+1)} < ∞`: `E(ζ(x_s) − Eζ(x_0))² ≤ C/n`, `Var ζ(x_s) ≤ C/n` and the Chebyshev tail, for every `s ∈ [0, 1]`. -/
theorem SGDPop.obs_var_tail_ann_sgd {M : ℕ} (D : SGDPop M) (hM : 0 < M)
    [Nonempty ι] [Nonempty κ] {Q : Consts ι κ} (H : D.pop.QHyps Q)
    (o : Frozen.Obs (EuclideanSpace ℝ ((ι ⊕ κ) × SK M))) {Cζ : ℝ} (hC : 0 ≤ Cζ) (q : ℕ)
    (h1 : ∀ z, ‖o.gΦ z‖ ≤ Cζ / Q.s * (1 + ‖z‖ / Q.s) ^ q)
    (h2 : ∀ z, ‖fderiv ℝ o.gΦ z‖ ≤ Cζ / (Fintype.card ι : ℝ) * (1 + ‖z‖ / Q.s) ^ q)
    (mL : Integrable (fun x => |D.G.lp x.1 0| ^ (2 * (8 * (q + 1)))) D.PL)
    (mR : Integrable (fun x => |x.1| ^ (2 * (8 * (q + 1)))) D.PR)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    let P := D.pop
    let V := D.pop.fp
    let c0 := ∫ x, o.Φ ((P.inst V x.1.1 x.1.2).core.X (Frozen.Core.thS 0 x.2)) ∂(P.PJ ι κ)
    let C := 2 * P.CObsL2 V Q o Cζ q + 2 * P.V0B V Q Cζ q
    Integrable (fun x => (o.Φ ((P.inst V x.1.1 x.1.2).core.X (Frozen.Core.thS s x.2)) - c0) ^ 2) (P.PJ ι κ) ∧
    ∫ x, (o.Φ ((P.inst V x.1.1 x.1.2).core.X (Frozen.Core.thS s x.2)) - c0) ^ 2 ∂(P.PJ ι κ) ≤
      C / (Fintype.card ι : ℝ) ∧
    variance (fun x => o.Φ ((P.inst V x.1.1 x.1.2).core.X (Frozen.Core.thS s x.2))) (P.PJ ι κ) ≤
      C / (Fintype.card ι : ℝ) ∧
    ∀ t : ℝ, 0 < t →
      (P.PJ ι κ) {x | t / Q.s ≤ |o.Φ ((P.inst V x.1.1 x.1.2).core.X (Frozen.Core.thS s x.2)) - c0|} ≤
        ENNReal.ofReal (C / t ^ 2) := by
  have := D.pL
  have := D.pR
  have := D.cm_nonneg
  exact D.pop.obs_var_tail_ann_block D.pop.fp H ⟨_, memS_U ⟨0, hM⟩⟩ D.pop.fp_spec o hC q h1 h2
    (int_g0sqN D.famL D.PL mL (by positivity) (by positivity) D.norm_grL)
    (int_g0sqN D.famR D.PR (h := fun x => x.1) mR zero_le_one (by positivity) D.norm_grR) hs

/-- **Unconditional annealed `lem:var` and `cor:obs-smooth` for non-convex gradient descent (`thm:nonconvex`)** with
arbitrary laws of the labels and of the initial weights, and an arbitrary loss `ℓ(z; y)` (no condition on its
dependence on `y`), given `E|ℓ'(0; y)|^{16(q+1)} < ∞` and `E|w₀|^{16(q+1)} < ∞`. -/
theorem GDPop.obs_var_tail_ann_gd_block (D : GDPop) {M : ℕ} (hM : 0 < M)
    [Nonempty ι] [Nonempty κ] {Q : Consts ι κ} (H : (D.pop M).QHyps Q)
    (o : Frozen.Obs (EuclideanSpace ℝ ((ι ⊕ κ) × GK M))) {Cζ : ℝ} (hC : 0 ≤ Cζ) (q : ℕ)
    (h1 : ∀ z, ‖o.gΦ z‖ ≤ Cζ / Q.s * (1 + ‖z‖ / Q.s) ^ q)
    (h2 : ∀ z, ‖fderiv ℝ o.gΦ z‖ ≤ Cζ / (Fintype.card ι : ℝ) * (1 + ‖z‖ / Q.s) ^ q)
    (mL : Integrable (fun y => |D.G.lp y 0| ^ (2 * (8 * (q + 1)))) D.PL)
    (mR : Integrable (fun w : ℝ => |w| ^ (2 * (8 * (q + 1)))) D.PR)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    let P := D.pop M
    let V := D.fp M
    let c0 := ∫ x, o.Φ ((P.inst V x.1.1 x.1.2).core.X (Frozen.Core.thS 0 x.2)) ∂(P.PJ ι κ)
    let C := 2 * P.CObsL2 V Q o Cζ q + 2 * P.V0B V Q Cζ q
    Integrable (fun x => (o.Φ ((P.inst V x.1.1 x.1.2).core.X (Frozen.Core.thS s x.2)) - c0) ^ 2) (P.PJ ι κ) ∧
    ∫ x, (o.Φ ((P.inst V x.1.1 x.1.2).core.X (Frozen.Core.thS s x.2)) - c0) ^ 2 ∂(P.PJ ι κ) ≤
      C / (Fintype.card ι : ℝ) ∧
    variance (fun x => o.Φ ((P.inst V x.1.1 x.1.2).core.X (Frozen.Core.thS s x.2))) (P.PJ ι κ) ≤
      C / (Fintype.card ι : ℝ) ∧
    ∀ t : ℝ, 0 < t →
      (P.PJ ι κ) {x | t / Q.s ≤ |o.Φ ((P.inst V x.1.1 x.1.2).core.X (Frozen.Core.thS s x.2)) - c0|} ≤
        ENNReal.ofReal (C / t ^ 2) := by
  have := D.pL
  have := D.pR
  exact (D.pop M).obs_var_tail_ann_block (D.fp M) H ⟨_, mem_U ⟨0, hM⟩⟩ (D.pop M).fp_spec o hC q h1 h2
    (int_g0sqN (D.famL M) D.PL mL (by positivity) le_rfl (D.norm_grL M))
    (int_g0sqN (D.famR M) D.PR (h := fun w => w) mR zero_le_one (by positivity) (D.norm_grR M)) hs

end Instances

end FrozenCGMT.MSR
