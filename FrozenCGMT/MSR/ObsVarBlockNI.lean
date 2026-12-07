/-
**`thm:sgd` conditionally on the masks: `Var_w(E_g ζ(x_0)) ≤ V₀/n` for independent row inputs that are not identically
distributed**, by Efron–Stein over (row input, row noise) blocks.

This is `MSR/ObsVarBlock` with the row `i` of `L` drawn from `ν_i` and the row `j` of `R` from `ν'_j`, the population
problem being that of the mixtures (`P.PL = mixM νL`, `P.PR = mixM νR`). Each block moment is bounded uniformly in the
row (`GmL`, `GmR`); `E Mw` is a mixture moment (`integrable_Mw_ni`).

* **`PopProb.var0_le_block_ni`**: `Var_w(E_g ζ(x_0)) ≤ V0BN/n`.
-/
import FrozenCGMT.MSR.ObsVarNI
import FrozenCGMT.Annealed.EfronSteinNI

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

section FactorNI

variable {E : Type*} [MeasurableSpace E] {ι : Type*} [Fintype ι] [DecidableEq ι]
  (ν : ι → Measure E) [∀ i, IsProbabilityMeasure (ν i)]

/-- `E[h(w with w_i := a₀) B(w_i)] = E[h(w with w_i := a₀)] E_{ν_i}[B]` under `⊗_i ν_i`. -/
lemma lintegral_upd_mul_ni (i : ι) (a₀ : E) {h : (ι → E) → ℝ≥0∞} (hh : Measurable h) {B : E → ℝ≥0∞}
    (hB : Measurable B) :
    ∫⁻ w, h (Function.update w i a₀) * B (w i) ∂(Measure.pi ν) =
      (∫⁻ w, h (Function.update w i a₀) ∂(Measure.pi ν)) * ∫⁻ a, B a ∂(ν i) := by
  set S : Finset ι := Finset.univ.erase i
  set T : Finset ι := {i}
  have hST : Disjoint S T := by simp [S, T]
  have hind : iIndepFun (fun j (w : ι → E) => w j) (Measure.pi ν) :=
    iIndepFun_pi (X := fun _ (a : E) => a) fun _ => measurable_id.aemeasurable
  have hI := hind.indepFun_finset S T hST fun j => measurable_pi_apply j
  set ext : (S → E) → (ι → E) := fun v k => if hk : k ∈ S then v ⟨k, hk⟩ else a₀
  have hext : Measurable ext := measurable_pi_iff.2 fun k => by
    by_cases hk : k ∈ S
    · simp only [ext, hk, dif_pos]; exact measurable_pi_apply _
    · simp only [ext, hk, dif_neg, not_false_eq_true]; exact measurable_const
  have e1 : ∀ w : ι → E, Function.update w i a₀ = ext (fun j : S => w j) := fun w => by
    funext k
    by_cases hk : k = i
    · subst hk; simp [ext, S]
    · have : k ∈ S := by simp [S, hk]
      simp [ext, this, Function.update_of_ne hk]
  have hI' := hI.comp (hh.comp hext) (hB.comp (measurable_pi_apply (⟨i, by simp [T]⟩ : T)))
  have := lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun
    ((hh.comp hext).comp (measurable_pi_iff.2 fun j : S => measurable_pi_apply (j : ι)))
    ((hB.comp (measurable_pi_apply (⟨i, by simp [T]⟩ : T))).comp
      (measurable_pi_iff.2 fun j : T => measurable_pi_apply (j : ι))) hI'
  simp only [Function.comp_def, Pi.mul_apply] at this
  simp_rw [e1]
  rw [this]
  congr 1
  exact (measurePreserving_eval ν i).lintegral_comp hB

end FactorNI

section Factor2NI

variable {E1 E2 : Type*} [MeasurableSpace E1] [MeasurableSpace E2]
  {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  (μ1 : ι → Measure E1) (μ2 : κ → Measure E2) [∀ i, IsProbabilityMeasure (μ1 i)] [∀ j, IsProbabilityMeasure (μ2 j)]

lemma lint_upd_two_L_ni (i : ι) (a₀ : E1) {h : (ι → E1) × (κ → E2) → ℝ≥0∞} (hh : Measurable h)
    {B : E1 → ℝ≥0∞} (hB : Measurable B) :
    ∫⁻ w, h (Function.update w.1 i a₀, w.2) * B (w.1 i) ∂((Measure.pi μ1).prod (Measure.pi μ2)) =
      (∫⁻ w, h (Function.update w.1 i a₀, w.2) ∂((Measure.pi μ1).prod (Measure.pi μ2))) *
        ∫⁻ a, B a ∂(μ1 i) := by
  have hu : Measurable fun w : (ι → E1) × (κ → E2) => (Function.update w.1 i a₀, w.2) :=
    (measurable_update_left.comp measurable_fst).prodMk measurable_snd
  have hhu : Measurable fun w : (ι → E1) × (κ → E2) => h (Function.update w.1 i a₀, w.2) := hh.comp hu
  have hm2 : Measurable fun w : (ι → E1) × (κ → E2) => h (Function.update w.1 i a₀, w.2) * B (w.1 i) :=
    hhu.mul (hB.comp ((measurable_pi_apply i).comp measurable_fst))
  rw [lintegral_prod _ hm2.aemeasurable, lintegral_prod _ hhu.aemeasurable]
  have hH : Measurable fun v : ι → E1 => ∫⁻ w2, h (v, w2) ∂(Measure.pi μ2) := hh.lintegral_prod_right'
  have e : ∀ v : ι → E1, ∫⁻ w2, h (Function.update v i a₀, w2) * B ((v, w2).1 i) ∂(Measure.pi μ2) =
      (∫⁻ w2, h (Function.update v i a₀, w2) ∂(Measure.pi μ2)) * B (v i) := fun v =>
    lintegral_mul_const (B (v i)) (f := fun w2 => h (Function.update v i a₀, w2)) (hh.comp measurable_prodMk_left)
  simp_rw [e]
  exact lintegral_upd_mul_ni μ1 i a₀ hH hB

lemma lint_upd_two_R_ni (j : κ) (a₀ : E2) {h : (ι → E1) × (κ → E2) → ℝ≥0∞} (hh : Measurable h)
    {B : E2 → ℝ≥0∞} (hB : Measurable B) :
    ∫⁻ w, h (w.1, Function.update w.2 j a₀) * B (w.2 j) ∂((Measure.pi μ1).prod (Measure.pi μ2)) =
      (∫⁻ w, h (w.1, Function.update w.2 j a₀) ∂((Measure.pi μ1).prod (Measure.pi μ2))) *
        ∫⁻ a, B a ∂(μ2 j) := by
  have hu : Measurable fun w : (ι → E1) × (κ → E2) => (w.1, Function.update w.2 j a₀) :=
    measurable_fst.prodMk (measurable_update_left.comp measurable_snd)
  have hhu : Measurable fun w : (ι → E1) × (κ → E2) => h (w.1, Function.update w.2 j a₀) := hh.comp hu
  have hm2 : Measurable fun w : (ι → E1) × (κ → E2) => h (w.1, Function.update w.2 j a₀) * B (w.2 j) :=
    hhu.mul (hB.comp ((measurable_pi_apply j).comp measurable_snd))
  rw [lintegral_prod_symm _ hm2.aemeasurable, lintegral_prod_symm _ hhu.aemeasurable]
  have hH : Measurable fun v : κ → E2 => ∫⁻ w1, h (w1, v) ∂(Measure.pi μ1) :=
    (hh.comp measurable_swap).lintegral_prod_right'
  have e : ∀ v : κ → E2, ∫⁻ w1, h (w1, Function.update v j a₀) * B ((w1, v).2 j) ∂(Measure.pi μ1) =
      (∫⁻ w1, h (w1, Function.update v j a₀) ∂(Measure.pi μ1)) * B (v j) := fun v =>
    lintegral_mul_const (B (v j)) (f := fun w1 => h (w1, Function.update v j a₀)) (hh.comp measurable_prodMk_right)
  simp_rw [e]
  exact lintegral_upd_mul_ni μ2 j a₀ hH hB

end Factor2NI

section BlockNI

variable {ι κ K τ EL ER : Type*} [Fintype ι] [Fintype κ] [Fintype K] [Fintype τ]
  [DecidableEq ι] [DecidableEq κ] [DecidableEq K]
  [TopologicalSpace EL] [MeasurableSpace EL] [OpensMeasurableSpace EL] [SecondCountableTopology EL]
  [TopologicalSpace ER] [MeasurableSpace ER] [OpensMeasurableSpace ER] [SecondCountableTopology ER]
  {S : Cols K} (P : PopProb S τ EL ER) (V : KP S) (νL : ι → Measure EL) (νR : κ → Measure ER)
  [∀ i, IsProbabilityMeasure (νL i)] [∀ j, IsProbabilityMeasure (νR j)]

local notation "Sp" => EuclideanSpace ℝ ((ι ⊕ κ) × K)
local notation "EK" => EuclideanSpace ℝ K
local notation "nR" => (Fintype.card ι : ℝ)
local notation "pR" => (Fintype.card κ : ℝ)
local notation "θs" => Frozen.Core.thS
local notation "W" => (ι → EL) × (κ → ER)
local notation "Zs" => (ι → EuclideanSpace ℝ K) × (κ → EuclideanSpace ℝ K)

/-- The joint `lintegral` form: `E_{w,g} h(x_0) = E_{w,z} h(X̃)`. -/
lemma PopProb.lintegral_PJ_eq_ni [Nonempty ι] [Nonempty κ] {Q : Consts ι κ} (H : P.QHyps Q)
    {h : Sp → ℝ≥0∞} (hh : Measurable h) :
    ∫⁻ x, h ((P.inst V x.1.1 x.1.2).core.X (θs 0 x.2)) ∂(((Measure.pi νL).prod (Measure.pi νR)).prod (gaussPi (NC ι κ K + 1))) =
      ∫⁻ x, h (P.Xt V x.1 x.2) ∂(((Measure.pi νL).prod (Measure.pi νR)).prod (piN ι κ V)) := by
  have hX := P.continuous_Xs V (ι := ι) (κ := κ) 0
  have hm1 : Measurable fun x : W × (Fin (NC ι κ K + 1) → ℝ) => h ((P.inst V x.1.1 x.1.2).core.X (θs 0 x.2)) :=
    hh.comp hX.measurable
  have hm2 : Measurable fun x : W × Zs => h (P.Xt V x.1 x.2) := hh.comp (P.continuous_Xt V).measurable
  rw [lintegral_prod _ hm1.aemeasurable, lintegral_prod _ hm2.aemeasurable]
  exact lintegral_congr fun w => P.lintegral_X0_eq V H w hh

/-- **Factorisation over an `L`-block**: `h(P.updB r x)` does not depend on `(w_r, z_r)`. -/
lemma PopProb.lint_updB_mul_L_ni (i : ι) {h : W × Zs → ℝ≥0∞} (hh : Measurable h) {B : EL × EK → ℝ≥0∞}
    (hB : Measurable B) :
    ∫⁻ x, h (P.updB (Sum.inl i) x) * B (x.1.1 i, x.2.1 i) ∂(((Measure.pi νL).prod (Measure.pi νR)).prod (piN ι κ V)) =
      (∫⁻ x, h (P.updB (Sum.inl i) x) ∂(((Measure.pi νL).prod (Measure.pi νR)).prod (piN ι κ V))) *
        ∫⁻ p, B p ∂((νL i).prod (multivariateGaussian 0 V.QR)) := by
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
    have := lint_upd_two_L_ni (fun _ : ι => NL) (fun _ : κ => NR) i 0 (h := fun z : Zs => h (P.updV (Sum.inl i) w, z))
      (hh.comp measurable_prodMk_left) (B := fun a => B (w.1 i, a)) (hB.comp measurable_prodMk_left)
    exact this
  rw [lintegral_congr inner]
  set A : W → ℝ≥0∞ := fun w' => ∫⁻ z, h (w', updZ (Sum.inl i) z) ∂(piN ι κ V)
  have hA : Measurable A :=
    (hh.comp (measurable_fst.prodMk ((measurable_updZ _).comp measurable_snd))).lintegral_prod_right'
  have e : ∀ w : W, ∫⁻ z, h (P.updB (Sum.inl i) (w, z)) ∂(piN ι κ V) = A (Function.update w.1 i P.bL, w.2) := fun w => rfl
  simp_rw [e]
  rw [lint_upd_two_L_ni νL νR i P.bL hA (hB.lintegral_prod_right'), lintegral_prod _ hB.aemeasurable]

/-- **Factorisation over an `R`-block.** -/
lemma PopProb.lint_updB_mul_R_ni (j : κ) {h : W × Zs → ℝ≥0∞} (hh : Measurable h) {B : ER × EK → ℝ≥0∞}
    (hB : Measurable B) :
    ∫⁻ x, h (P.updB (Sum.inr j) x) * B (x.1.2 j, x.2.2 j) ∂(((Measure.pi νL).prod (Measure.pi νR)).prod (piN ι κ V)) =
      (∫⁻ x, h (P.updB (Sum.inr j) x) ∂(((Measure.pi νL).prod (Measure.pi νR)).prod (piN ι κ V))) *
        ∫⁻ p, B p ∂((νR j).prod (multivariateGaussian 0 (((Fintype.card ι : ℝ) / (Fintype.card κ : ℝ)) • V.QL))) := by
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
    have := lint_upd_two_R_ni (fun _ : ι => NL) (fun _ : κ => NR) j 0 (h := fun z : Zs => h (P.updV (Sum.inr j) w, z))
      (hh.comp measurable_prodMk_left) (B := fun a => B (w.2 j, a)) (hB.comp measurable_prodMk_left)
    exact this
  rw [lintegral_congr inner]
  set A : W → ℝ≥0∞ := fun w' => ∫⁻ z, h (w', updZ (Sum.inr j) z) ∂(piN ι κ V)
  have hA : Measurable A :=
    (hh.comp (measurable_fst.prodMk ((measurable_updZ _).comp measurable_snd))).lintegral_prod_right'
  have e : ∀ w : W, ∫⁻ z, h (P.updB (Sum.inr j) (w, z)) ∂(piN ι κ V) = A (w.1, Function.update w.2 j P.bR) := fun w => rfl
  simp_rw [e]
  rw [lint_upd_two_R_ni νL νR j P.bR hA (hB.lintegral_prod_right'), lintegral_prod _ hB.aemeasurable]

/-- The block moment with the row-input moments replaced by uniform bounds `GmL`, `GmR`. -/
noncomputable def PopProb.MiBN (q : ℕ) (GmL GmR : ℝ) : ℝ :=
  3 ^ (2 * (2 * q + 4)) * ((1 + P.c00) ^ (2 * (2 * q + 4)) +
      (∫ z, ‖z‖ ^ (2 * (2 * q + 4)) ∂(multivariateGaussian 0 V.QR)) + GmL) +
    3 ^ (2 * (2 * q + 4)) * ((1 + P.c00) ^ (2 * (2 * q + 4)) +
      (∫ z, ‖z‖ ^ (2 * (2 * q + 4)) ∂(multivariateGaussian 0 (P.α • V.QL))) + GmR)

lemma PopProb.sideN_nonneg_L [Nonempty ι] (q : ℕ) {GmL : ℝ}
    (gL : ∀ i, Integrable (fun ξ => g0sq P.FL ξ ^ (2 * q + 4)) (νL i))
    (GLb : ∀ i, ∫ ξ, g0sq P.FL ξ ^ (2 * q + 4) ∂(νL i) ≤ GmL) :
    0 ≤ 3 ^ (2 * (2 * q + 4)) * ((1 + P.c00) ^ (2 * (2 * q + 4)) +
      (∫ z, ‖z‖ ^ (2 * (2 * q + 4)) ∂(multivariateGaussian 0 V.QR)) + GmL) := by
  have h0 : 0 ≤ GmL := (integral_nonneg fun ξ => pow_nonneg (g0sq_nonneg P.FL ξ) _).trans
    (GLb (Classical.arbitrary ι))
  have := integral_nonneg (μ := multivariateGaussian 0 V.QR) fun z : EK => pow_nonneg (norm_nonneg z) (2 * (2 * q + 4))
  have := P.c00_nonneg
  positivity

lemma PopProb.sideN_nonneg_R [Nonempty κ] (q : ℕ) {GmR : ℝ}
    (gR : ∀ j, Integrable (fun ς => g0sq P.FR ς ^ (2 * q + 4)) (νR j))
    (GRb : ∀ j, ∫ ς, g0sq P.FR ς ^ (2 * q + 4) ∂(νR j) ≤ GmR) :
    0 ≤ 3 ^ (2 * (2 * q + 4)) * ((1 + P.c00) ^ (2 * (2 * q + 4)) +
      (∫ z, ‖z‖ ^ (2 * (2 * q + 4)) ∂(multivariateGaussian 0 (P.α • V.QL))) + GmR) := by
  have h0 : 0 ≤ GmR := (integral_nonneg fun ξ => pow_nonneg (g0sq_nonneg P.FR ξ) _).trans
    (GRb (Classical.arbitrary κ))
  have := integral_nonneg (μ := multivariateGaussian 0 (P.α • V.QL)) fun z : EK =>
    pow_nonneg (norm_nonneg z) (2 * (2 * q + 4))
  have := P.c00_nonneg
  positivity

lemma PopProb.MiBN_nonneg [Nonempty ι] [Nonempty κ] (q : ℕ) {GmL GmR : ℝ}
    (gL : ∀ i, Integrable (fun ξ => g0sq P.FL ξ ^ (2 * q + 4)) (νL i))
    (gR : ∀ j, Integrable (fun ς => g0sq P.FR ς ^ (2 * q + 4)) (νR j))
    (GLb : ∀ i, ∫ ξ, g0sq P.FL ξ ^ (2 * q + 4) ∂(νL i) ≤ GmL)
    (GRb : ∀ j, ∫ ς, g0sq P.FR ς ^ (2 * q + 4) ∂(νR j) ≤ GmR) : 0 ≤ P.MiBN V q GmL GmR :=
  add_nonneg (P.sideN_nonneg_L V νL q gL GLb) (P.sideN_nonneg_R V νR q gR GRb)

lemma PopProb.sideMom_le_L [Nonempty ι] [Nonempty κ] (q : ℕ) {GmL GmR : ℝ}
    (gL : ∀ i, Integrable (fun ξ => g0sq P.FL ξ ^ (2 * q + 4)) (νL i))
    (gR : ∀ j, Integrable (fun ς => g0sq P.FR ς ^ (2 * q + 4)) (νR j))
    (GLb : ∀ i, ∫ ξ, g0sq P.FL ξ ^ (2 * q + 4) ∂(νL i) ≤ GmL)
    (GRb : ∀ j, ∫ ς, g0sq P.FR ς ^ (2 * q + 4) ∂(νR j) ≤ GmR) (i : ι) :
    sideMom P.FL (νL i) (multivariateGaussian 0 V.QR) (2 * q + 4) P.c00 ≤
      3 ^ (2 * (2 * q + 4)) * ((1 + P.c00) ^ (2 * (2 * q + 4)) +
        (∫ z, ‖z‖ ^ (2 * (2 * q + 4)) ∂(multivariateGaussian 0 V.QR)) + GmL) := by
  unfold sideMom
  have := GLb i
  gcongr

lemma PopProb.sideMom_le_R [Nonempty ι] [Nonempty κ] (q : ℕ) {GmL GmR : ℝ}
    (gL : ∀ i, Integrable (fun ξ => g0sq P.FL ξ ^ (2 * q + 4)) (νL i))
    (gR : ∀ j, Integrable (fun ς => g0sq P.FR ς ^ (2 * q + 4)) (νR j))
    (GLb : ∀ i, ∫ ξ, g0sq P.FL ξ ^ (2 * q + 4) ∂(νL i) ≤ GmL)
    (GRb : ∀ j, ∫ ς, g0sq P.FR ς ^ (2 * q + 4) ∂(νR j) ≤ GmR) (j : κ) :
    sideMom P.FR (νR j) (multivariateGaussian 0 (P.α • V.QL)) (2 * q + 4) P.c00 ≤
      3 ^ (2 * (2 * q + 4)) * ((1 + P.c00) ^ (2 * (2 * q + 4)) +
        (∫ z, ‖z‖ ^ (2 * (2 * q + 4)) ∂(multivariateGaussian 0 (P.α • V.QL))) + GmR) := by
  unfold sideMom
  have := GRb j
  gcongr

/-- **Block factorisation with moments**: for `φ(t) ≤ (1 + t)^{4q+8}`,
`E[h(updB_r x) φ(T_r(x))] ≤ E[h(updB_r x)] · MiB`. -/
lemma PopProb.lint_Tb_le_ni [Nonempty ι] [Nonempty κ] {Q : Consts ι κ} (H : P.QHyps Q) (q : ℕ)
    {GmL GmR : ℝ} (gL : ∀ i, Integrable (fun ξ => g0sq P.FL ξ ^ (2 * q + 4)) (νL i))
    (gR : ∀ j, Integrable (fun ς => g0sq P.FR ς ^ (2 * q + 4)) (νR j))
    (GLb : ∀ i, ∫ ξ, g0sq P.FL ξ ^ (2 * q + 4) ∂(νL i) ≤ GmL)
    (GRb : ∀ j, ∫ ς, g0sq P.FR ς ^ (2 * q + 4) ∂(νR j) ≤ GmR)
    (r : ι ⊕ κ) {h : W × Zs → ℝ≥0∞} (hh : Measurable h) {φ : ℝ → ℝ} (hφ : Continuous φ)
    (hφle : ∀ t, 0 ≤ t → φ t ≤ (1 + t) ^ (4 * q + 8)) :
    ∫⁻ x, h (P.updB r x) * ENNReal.ofReal (φ (P.Tb r x)) ∂(((Measure.pi νL).prod (Measure.pi νR)).prod (piN ι κ V)) ≤
      (∫⁻ x, h (P.updB r x) ∂(((Measure.pi νL).prod (Measure.pi νR)).prod (piN ι κ V))) * ENNReal.ofReal (P.MiBN V q GmL GmR) := by
  have hα : (Fintype.card ι : ℝ) / (Fintype.card κ : ℝ) = P.α := by rw [np_ratio Q, H.hα]
  have e48 : 4 * q + 8 = 2 * (2 * q + 4) := by ring
  have hc0 := P.c00_nonneg
  have hMi := P.MiBN_nonneg V νL νR q gL gR GLb GRb
  cases r with
  | inl i =>
    set B : EL × EK → ℝ≥0∞ := fun p => ENNReal.ofReal (φ (‖p.2‖ + ‖(P.FL.R p.1).gr 0‖ + P.c00))
    have hB : Measurable B := (ENNReal.continuous_ofReal.comp (hφ.comp ((continuous_snd.norm.add
      (P.FL.continuous_gr0.comp continuous_fst).norm).add continuous_const))).measurable
    have e := P.lint_updB_mul_L_ni V νL νR i hh hB
    have e' : ∫⁻ x, h (P.updB (Sum.inl i) x) * ENNReal.ofReal (φ (P.Tb (Sum.inl i) x))
        ∂(((Measure.pi νL).prod (Measure.pi νR)).prod (piN ι κ V)) =
        ∫⁻ x, h (P.updB (Sum.inl i) x) * B (x.1.1 i, x.2.1 i) ∂(((Measure.pi νL).prod (Measure.pi νR)).prod (piN ι κ V)) := rfl
    rw [e', e]
    gcongr
    have hs := lint_side_le P.FL (νL i) (multivariateGaussian 0 V.QR) (2 * q + 4) hc0 (gauss_mom _ _) (gL i)
    refine (lintegral_mono fun p => ENNReal.ofReal_le_ofReal ?_).trans (hs.trans (ENNReal.ofReal_le_ofReal ?_))
    · rw [← e48]
      have : 0 ≤ ‖p.2‖ + ‖(P.FL.R p.1).gr 0‖ + P.c00 := by positivity
      exact hφle _ this
    · have := P.sideMom_le_L V νL νR q gL gR GLb GRb i
      unfold PopProb.MiBN; linarith [P.sideN_nonneg_R V νR q gR GRb]
  | inr j =>
    set B : ER × EK → ℝ≥0∞ := fun p => ENNReal.ofReal (φ (‖p.2‖ + ‖(P.FR.R p.1).gr 0‖ + P.c00))
    have hB : Measurable B := (ENNReal.continuous_ofReal.comp (hφ.comp ((continuous_snd.norm.add
      (P.FR.continuous_gr0.comp continuous_fst).norm).add continuous_const))).measurable
    have e := P.lint_updB_mul_R_ni V νL νR j hh hB
    rw [hα] at e
    have e' : ∫⁻ x, h (P.updB (Sum.inr j) x) * ENNReal.ofReal (φ (P.Tb (Sum.inr j) x))
        ∂(((Measure.pi νL).prod (Measure.pi νR)).prod (piN ι κ V)) =
        ∫⁻ x, h (P.updB (Sum.inr j) x) * B (x.1.2 j, x.2.2 j) ∂(((Measure.pi νL).prod (Measure.pi νR)).prod (piN ι κ V)) := rfl
    rw [e', e]
    gcongr
    have hs := lint_side_le P.FR (νR j) (multivariateGaussian 0 (P.α • V.QL)) (2 * q + 4) hc0 (gauss_mom _ _) (gR j)
    refine (lintegral_mono fun p => ENNReal.ofReal_le_ofReal ?_).trans (hs.trans (ENNReal.ofReal_le_ofReal ?_))
    · rw [← e48]
      have : 0 ≤ ‖p.2‖ + ‖(P.FR.R p.1).gr 0‖ + P.c00 := by positivity
      exact hφle _ this
    · have := P.sideMom_le_R V νL νR q gL gR GLb GRb j
      unfold PopProb.MiBN; linarith [P.sideN_nonneg_L V νL q gL GLb]

/-- `E_{w,g}(1 + ‖x_0‖/√n)^{4q} ≤ MwAnn`. -/
lemma PopProb.lint_U_le_ni [Nonempty ι] [Nonempty κ] {Q : Consts ι κ} (H : P.QHyps Q) (q : ℕ)
    (hm4L : Integrable (fun ξ => g0sq P.FL ξ ^ (4 * (q + 1))) P.PL)
    (hm4R : Integrable (fun ς => g0sq P.FR ς ^ (4 * (q + 1))) P.PR)
    (hL : P.PL = mixM νL) (hR : P.PR = mixM νR) :
    ∫⁻ x, ENNReal.ofReal ((1 + ‖(P.inst V x.1.1 x.1.2).core.X (θs 0 x.2)‖ / Q.s) ^ (4 * q)) ∂(((Measure.pi νL).prod (Measure.pi νR)).prod (gaussPi (NC ι κ K + 1))) ≤
      ENNReal.ofReal (P.MwAnn V Q q) := by
  have hXc := P.continuous_Xs V (ι := ι) (κ := κ) 0
  have hm : Measurable fun x : W × (Fin (NC ι κ K + 1) → ℝ) =>
      ENNReal.ofReal ((1 + ‖(P.inst V x.1.1 x.1.2).core.X (θs 0 x.2)‖ / Q.s) ^ (4 * q)) :=
    (ENNReal.continuous_ofReal.comp ((continuous_const.add (hXc.norm.div_const _)).pow _)).measurable
  rw [lintegral_prod _ hm.aemeasurable]
  have hinner : ∀ w : W, ∫⁻ g, ENNReal.ofReal ((1 + ‖(P.inst V w.1 w.2).core.X (θs 0 g)‖ / Q.s) ^ (4 * q))
      ∂(gaussPi (NC ι κ K + 1)) ≤ ENNReal.ofReal (P.Mw V q w) := fun w => by
    have hi := (Mask.pg_Wt_s (P.inst V w.1 w.2).core 0 (4 * (q + 1))).integrable
      (Mask.continuous_Wt_s (P.inst V w.1 w.2).core 0 (4 * (q + 1))).aestronglyMeasurable
    have hB := (P.inst V w.1 w.2).bhyps H.h3 H.h4 H.hQ
    have h0 : ∀ g, 0 ≤ Mask.Wt (P.inst V w.1 w.2).core (θs 0 g) ^ (4 * (q + 1)) := fun g =>
      pow_nonneg (by have := Mask.one_le_Wt hB (θs 0 g); linarith) _
    have hpt : ∀ g, (1 + ‖(P.inst V w.1 w.2).core.X (θs 0 g)‖ / Q.s) ^ (4 * q) ≤
        Mask.Wt (P.inst V w.1 w.2).core (θs 0 g) ^ (4 * (q + 1)) := fun g => by
      have hk : 1 ≤ (P.inst V w.1 w.2).core.κb (θs 0 g) ^ 5 := one_le_pow₀ (hB.hκ _)
      have hZ0 : 1 ≤ 1 + ‖(P.inst V w.1 w.2).core.X (θs 0 g)‖ / Q.s := by
        have := Q.s_pos; have : 0 ≤ ‖(P.inst V w.1 w.2).core.X (θs 0 g)‖ / Q.s := by positivity
        linarith
      have hZ : 1 + ‖(P.inst V w.1 w.2).core.X (θs 0 g)‖ / Q.s ≤ Mask.Wt (P.inst V w.1 w.2).core (θs 0 g) :=
        le_mul_of_one_le_left (by linarith) hk
      exact (pow_le_pow_right₀ hZ0 (by omega)).trans (pow_le_pow_left₀ (by linarith) hZ _)
    refine (lintegral_mono fun g => ENNReal.ofReal_le_ofReal (hpt g)).trans ?_
    rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ h0)]
    exact ENNReal.ofReal_le_ofReal (P.moments_w V H.hα w q ⟨le_rfl, zero_le_one⟩)
  refine (lintegral_mono hinner).trans ?_
  have hMwi := (P.integrable_Mw_ni V νL νR H hL hR q hm4L hm4R).1
  rw [← ofReal_integral_eq_lintegral_ofReal hMwi (ae_of_all _ fun w => P.Mw_nonneg V H q w)]
  exact ENNReal.ofReal_le_ofReal (P.integrable_Mw_ni V νL νR H hL hR q hm4L hm4R).2

/-- The constant `V₀` of `var0_le_block`. -/
noncomputable def PopProb.V0BN (Q : Consts ι κ) (Cζ : ℝ) (q : ℕ) (GmL GmR : ℝ) : ℝ :=
  4 * P.Kb V ^ 2 * P.MiBN V q GmL GmR * Cζ ^ 2 * P.MwAnn V Q q +
    (1 + Q.α⁻¹) * Cζ ^ 2 * (4 * P.Kb V ^ 4 * P.MiBN V q GmL GmR + 2 * P.Kb V ^ 4) *
      ((P.MwAnn V Q q + (1 + P.Kb V) ^ (4 * q) * P.MiBN V q GmL GmR) / 2)

/-- **Efron–Stein over (row input, row noise) blocks**: for **every** `PopProb` (no regularity of the row problems in
the row input) and arbitrary laws of the row inputs, `Var_w(E_g ζ(x_0)) ≤ V₀/n`, with `V₀` independent of `n`, given
`E‖∇f(0; ξ)‖^{16(q+1)} < ∞`. -/
theorem PopProb.var0_le_block_ni [Nonempty ι] [Nonempty κ] {Q : Consts ι κ} (H : P.QHyps Q)
    (o : Frozen.Obs Sp) {Cζ : ℝ} (hC : 0 ≤ Cζ) (q : ℕ)
    (h1 : ∀ z, ‖o.gΦ z‖ ≤ Cζ / Q.s * (1 + ‖z‖ / Q.s) ^ q)
    (h2 : ∀ z, ‖fderiv ℝ o.gΦ z‖ ≤ Cζ / nR * (1 + ‖z‖ / Q.s) ^ q)
    (mNL : Integrable (fun ξ => g0sq P.FL ξ ^ (8 * (q + 1))) P.PL)
    (mNR : Integrable (fun ς => g0sq P.FR ς ^ (8 * (q + 1))) P.PR)
    (hmixL : P.PL = mixM νL) (hmixR : P.PR = mixM νR)
    {GmL GmR : ℝ} (gL : ∀ i, Integrable (fun ξ => g0sq P.FL ξ ^ (2 * q + 4)) (νL i))
    (gR : ∀ j, Integrable (fun ς => g0sq P.FR ς ^ (2 * q + 4)) (νR j))
    (GLb : ∀ i, ∫ ξ, g0sq P.FL ξ ^ (2 * q + 4) ∂(νL i) ≤ GmL)
    (GRb : ∀ j, ∫ ς, g0sq P.FR ς ^ (2 * q + 4) ∂(νR j) ≤ GmR) :
    variance (fun w : W => ∫ g, o.Φ ((P.inst V w.1 w.2).core.X (θs 0 g)) ∂(gaussPi (NC ι κ K + 1)))
      ((Measure.pi νL).prod (Measure.pi νR)) ≤ P.V0BN V Q Cζ q GmL GmR / nR := by
  have := P.pL
  have := P.pR
  set γ := gaussPi (NC ι κ K + 1)
  set μW := (Measure.pi νL).prod (Measure.pi νR)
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
  set Mi := P.MiBN V q GmL GmR
  have hMi0 : 0 ≤ Mi := P.MiBN_nonneg V νL νR q gL gR GLb GRb
  have hMb0 : 0 ≤ Mb := (integral_nonneg fun w => P.Mw_nonneg V H q w).trans (P.integrable_Mw_ni V νL νR H hmixL hmixR q hm4L hm4R).2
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
    have e := P.lintegral_PJ_eq_ni V νL νR H hm
    refine le_of_eq_of_le ?_ (P.lint_U_le_ni V νL νR H q hm4L hm4R hmixL hmixR)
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
    have h := P.lint_Tb_le_ni V νL νR H q gL gR GLb GRb r (h := fun _ => 1) measurable_const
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
      have h := P.lint_Tb_le_ni V νL νR H q gL gR GLb GRb r ha (φ := fun t => t ^ 2) (continuous_pow 2) hφle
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
  have hMwi := (P.integrable_Mw_ni V νL νR H hmixL hmixR q hm4L hm4R).1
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
  have hES := ES.efron_stein_two_ni νL νR μ0 (fun i w => cB (Sum.inl i) w) (fun j w => cB (Sum.inr j) w)
    hμ0L2 (fun i => hcL2 (Sum.inl i)) (fun j => hcL2 (Sum.inr j))
    (fun i w t => by simp only [cB, PopProb.updB, PopProb.updV, Function.update_idem])
    (fun j w t => by simp only [cB, PopProb.updB, PopProb.updV, Function.update_idem])
  have hvar : variance μ0 μW = ES.V μW μ0 := variance_eq_integral hμ0m.aemeasurable
  rw [hvar]
  refine hES.trans ?_
  have hsumρ : (∑ i : ι, ρ (Sum.inl i)) + ∑ j : κ, ρ (Sum.inr j) ≤ P.V0BN V Q Cζ q GmL GmR / nR := by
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
    simp only [PopProb.V0BN, KC, Mb, Mi, Z]
    field_simp
    ring
  refine le_trans ?_ hsumρ
  exact add_le_add (Finset.sum_le_sum fun i _ => (hDr (Sum.inl i)).2) (Finset.sum_le_sum fun j _ => (hDr (Sum.inr j)).2)

end BlockNI

end FrozenCGMT.MSR
