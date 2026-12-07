/-
**`thm:sgd` conditionally on the masks: annealed `lem:var` and `cor:obs-smooth` for SGD with arbitrary fixed masks.**

Fix patterns `s_i` (rows of `L`) and `c_j` (rows of `R`), with no assumption on how they were chosen. Conditionally on
them, the row inputs `(y_i, s_i)` and `(w_{0,j}, c_j)` are independent with laws `μ_y ⊗ δ_{s_i}` and `μ_w ⊗ δ_{c_j}`;
they are not identically distributed. The fixed point is that of `thm:sgd`(i) for the **empirical pattern laws**
`π_n = n⁻¹ Σ_i δ_{s_i}`, `π'_p = p⁻¹ Σ_j δ_{c_j}`: the population problem is `D.sgd π_n π'_p`, whose row laws are the
mixtures of the conditional row laws (`prod_mixM`).

* `prod_mixM`: `μ ⊗ (n⁻¹ Σ_i ν_i) = n⁻¹ Σ_i μ ⊗ ν_i`;
* `row_g0sq_le`: moments of `‖∇f(0; ξ)‖²` from a bound `‖∇f(0; ξ)‖ ≤ a|h(ξ)| + b`;
* **`MaskPop.obs_var_tail_ann_masks`**: for every `s ∈ [0, 1]`, `E(ζ(x_s) − Eζ(x_0))² ≤ C/n`, `Var ζ(x_s) ≤ C/n` and
  the Chebyshev tail, with `E` over the labels, the initial weights and the Gaussian variables **given the masks**, and
  `C` depending on the masks only through `n`, `p` and the fixed point. Assumed: `E|ℓ'(0; y)|^{16(q+1)} < ∞`,
  `E|w₀|^{16(q+1)} < ∞`.
-/
import FrozenCGMT.MSR.ObsVarBlockNI
import FrozenCGMT.MSR.Masks

open Matrix Finset MeasureTheory ProbabilityTheory
open FrozenCGMT.Bridge FrozenCGMT.Annealed FrozenCGMT.Gauss
open FrozenCGMT.Est (Consts)
open scoped ENNReal

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1600000

namespace FrozenCGMT.MSR

/-- `μ ⊗ (n⁻¹ Σ_i ν_i) = n⁻¹ Σ_i μ ⊗ ν_i`. -/
lemma prod_mixM {α β σ : Type*} [MeasurableSpace α] [MeasurableSpace β] [Fintype σ] [Nonempty σ]
    (μ : Measure α) [IsProbabilityMeasure μ] (ν : σ → Measure β) [∀ i, IsProbabilityMeasure (ν i)] :
    μ.prod (mixM ν) = mixM (fun i => μ.prod (ν i)) := by
  refine Measure.prod_eq fun s t hs ht => ?_
  simp only [mixM, Measure.smul_apply, Measure.finsetSum_apply, Measure.prod_prod, smul_eq_mul]
  rw [← Finset.mul_sum]
  ring

/-- Moments of `‖∇f(0; ξ)‖²` from `‖∇f(0; ξ)‖ ≤ a|h(ξ)| + b`. -/
lemma row_g0sq_le {K τ Ξ : Type*} [Fintype K] [Fintype τ] [DecidableEq K] [TopologicalSpace Ξ] [MeasurableSpace Ξ]
    [OpensMeasurableSpace Ξ] [SecondCountableTopology Ξ] {Y : Lay K} (F : RowFam Ξ Y τ) (ν : Measure Ξ)
    {h : Ξ → ℝ} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hle : ∀ x, ‖(F.R x).gr 0‖ ≤ a * |h x| + b) (k : ℕ)
    (hi : Integrable (fun x => (a * |h x| + b) ^ (2 * k)) ν) :
    Integrable (fun x => g0sq F x ^ k) ν ∧ ∫ x, g0sq F x ^ k ∂ν ≤ ∫ x, (a * |h x| + b) ^ (2 * k) ∂ν := by
  have hpt : ∀ x, g0sq F x ^ k ≤ (a * |h x| + b) ^ (2 * k) := fun x => by
    have e : g0sq F x ^ k = ‖(F.R x).gr 0‖ ^ (2 * k) := by unfold g0sq; rw [← pow_mul]
    rw [e]
    exact pow_le_pow_left₀ (norm_nonneg _) (hle x) _
  have hint : Integrable (fun x => g0sq F x ^ k) ν :=
    hi.mono' ((continuous_g0sq F).pow k).aestronglyMeasurable (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (g0sq_nonneg F x) _)]; exact hpt x)
  exact ⟨hint, integral_mono hint hi hpt⟩

/-- `(a|u| + b)^m` is integrable if `|u|^N` is, for `m ≤ N`. -/
lemma integrable_affine_pow {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {u : Ω → ℝ}
    (hu : AEStronglyMeasurable u μ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) {m N : ℕ} (hmN : m ≤ N)
    (h : Integrable (fun x => |u x| ^ N) μ) : Integrable (fun x => (a * |u x| + b) ^ m) μ := by
  have hN : Integrable (fun x => (a * |u x| + b) ^ N) μ := by
    refine ((h.const_mul (2 ^ N * a ^ N)).add (integrable_const (2 ^ N * b ^ N))).mono'
      ((hu.norm.const_mul a |>.add aestronglyMeasurable_const).pow N) (ae_of_all _ fun x => ?_)
    have h0 : 0 ≤ a * |u x| + b := add_nonneg (mul_nonneg ha (abs_nonneg _)) hb
    rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg h0 _)]
    refine (add_pow_le_two (mul_nonneg ha (abs_nonneg _)) hb N).trans (le_of_eq ?_)
    rw [mul_pow]; simp only [Pi.add_apply]; ring
  exact integrable_pow_of_le ((hu.norm.const_mul a).add aestronglyMeasurable_const)
    (fun x => add_nonneg (mul_nonneg ha (abs_nonneg _)) hb) hmN hN

lemma sub_pow_four_le (u m : ℝ) : (u - m) ^ 4 ≤ 8 * u ^ 4 + 8 * m ^ 4 := by
  nlinarith [sq_nonneg (u + m), sq_nonneg (u - m), sq_nonneg (u ^ 2 - m ^ 2), sq_nonneg u, sq_nonneg m,
    mul_self_nonneg (u * m), sq_nonneg (u ^ 2 + m ^ 2 - 2 * u * m)]

namespace MaskPop

variable {M : ℕ} (D : MaskPop) {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

/-- The empirical law of patterns. -/
noncomputable def emp {σ : Type*} [Fintype σ] (s : σ → Pat M) : Measure (Pat M) := mixM fun i => Measure.dirac (s i)

instance {σ : Type*} [Fintype σ] [Nonempty σ] (s : σ → Pat M) : IsProbabilityMeasure (emp s) := by
  unfold emp; infer_instance

/-- **Annealed `lem:var` and `cor:obs-smooth` for SGD conditionally on arbitrary fixed masks (`thm:sgd`).** The row
inputs are `(y_i, s_i)` and `(w_{0,j}, c_j)` with `y_i ~ μ_y`, `w_{0,j} ~ μ_w` i.i.d. and the patterns `s`, `c` fixed;
the fixed point is that of the empirical pattern laws. For every `s ∈ [0, 1]`: the `L²` bound, the variance bound and the
Chebyshev tail, with a constant `C` that does not depend on `n` (only on the fixed point and the moments of `μ_y`,
`μ_w`). -/
theorem obs_var_tail_ann_masks (hM : 0 < M) [Nonempty ι] [Nonempty κ] (sL : ι → Pat M) (sR : κ → Pat M)
    {Q : Consts ι κ} (H : (D.sgd (emp sL) (emp sR)).pop.QHyps Q)
    (o : Frozen.Obs (EuclideanSpace ℝ ((ι ⊕ κ) × SK M))) {Cζ : ℝ} (hC : 0 ≤ Cζ) (q : ℕ)
    (h1 : ∀ z, ‖o.gΦ z‖ ≤ Cζ / Q.s * (1 + ‖z‖ / Q.s) ^ q)
    (h2 : ∀ z, ‖fderiv ℝ o.gΦ z‖ ≤ Cζ / (Fintype.card ι : ℝ) * (1 + ‖z‖ / Q.s) ^ q)
    (mL : Integrable (fun y => |D.G.lp y 0| ^ (16 * (q + 1))) D.μy)
    (mR : Integrable (fun w => |w| ^ (16 * (q + 1))) D.μw)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    let E := D.sgd (emp sL) (emp sR)
    let P := E.pop
    let V := P.fp
    let μ := ((Measure.pi fun i => D.μy.prod (Measure.dirac (sL i))).prod
      (Measure.pi fun j => D.μw.prod (Measure.dirac (sR j)))).prod (gaussPi (NC ι κ (SK M) + 1))
    ∃ C : ℝ,
    let c0 := ∫ x, o.Φ ((P.inst V x.1.1 x.1.2).core.X (Frozen.Core.thS 0 x.2)) ∂μ
    Integrable (fun x => (o.Φ ((P.inst V x.1.1 x.1.2).core.X (Frozen.Core.thS s x.2)) - c0) ^ 2) μ ∧
    ∫ x, (o.Φ ((P.inst V x.1.1 x.1.2).core.X (Frozen.Core.thS s x.2)) - c0) ^ 2 ∂μ ≤ C / (Fintype.card ι : ℝ) ∧
    variance (fun x => o.Φ ((P.inst V x.1.1 x.1.2).core.X (Frozen.Core.thS s x.2))) μ ≤ C / (Fintype.card ι : ℝ) ∧
    ∀ t : ℝ, 0 < t →
      μ {x | t / Q.s ≤ |o.Φ ((P.inst V x.1.1 x.1.2).core.X (Frozen.Core.thS s x.2)) - c0|} ≤
        ENNReal.ofReal (C / t ^ 2) := by
  intro E P V μ
  set νL : ι → Measure (Inp M) := fun i => D.μy.prod (Measure.dirac (sL i))
  set νR : κ → Measure (Inp M) := fun j => D.μw.prod (Measure.dirac (sR j))
  have hmixL : P.PL = mixM νL := prod_mixM D.μy _
  have hmixR : P.PR = mixM νR := prod_mixM D.μw _
  have := E.pL
  have := E.pR
  have := P.pL
  have := P.pR
  have hcm := E.cm_nonneg
  set aL : ℝ := 3 * (M : ℝ) * E.cm
  set bL : ℝ := (M : ℝ)
  set aR : ℝ := 1
  set bR : ℝ := (M : ℝ) + 3 * (M : ℝ) * (E.cm * |E.G.rp 0|)
  have haL : 0 ≤ aL := by positivity
  have hbL : 0 ≤ bL := by positivity
  have haR : 0 ≤ aR := zero_le_one
  have hbR : 0 ≤ bR := by positivity
  have hleL : ∀ x, ‖(P.FL.R x).gr 0‖ ≤ aL * |E.G.lp x.1 0| + bL := E.norm_grL
  have hleR : ∀ x, ‖(P.FR.R x).gr 0‖ ≤ aR * |x.1| + bR := E.norm_grR
  have hlpc : Continuous fun y : ℝ => D.G.lp y 0 := D.hl0.comp (continuous_id.prodMk continuous_const)
  -- moments on `μ_y`, `μ_w`
  have iyL : ∀ m, m ≤ 16 * (q + 1) → Integrable (fun y => (aL * |D.G.lp y 0| + bL) ^ m) D.μy := fun m hm =>
    integrable_affine_pow hlpc.aestronglyMeasurable haL hbL hm mL
  have iwR : ∀ m, m ≤ 16 * (q + 1) → Integrable (fun w : ℝ => (aR * |w| + bR) ^ m) D.μw := fun m hm =>
    integrable_affine_pow continuous_id.aestronglyMeasurable haR hbR hm mR
  -- moments of the conditional row laws: they depend on the row only through the label/weight
  have rowL : ∀ m, m ≤ 16 * (q + 1) → ∀ i, Integrable (fun x : Inp M => (aL * |E.G.lp x.1 0| + bL) ^ m) (νL i) ∧
      ∫ x : Inp M, (aL * |E.G.lp x.1 0| + bL) ^ m ∂(νL i) = ∫ y, (aL * |D.G.lp y 0| + bL) ^ m ∂D.μy :=
    fun m hm i => int_comp_eval_fst D.μy (Measure.dirac (sL i)) (iyL m hm)
  have rowR : ∀ m, m ≤ 16 * (q + 1) → ∀ j, Integrable (fun x : Inp M => (aR * |x.1| + bR) ^ m) (νR j) ∧
      ∫ x : Inp M, (aR * |x.1| + bR) ^ m ∂(νR j) = ∫ w, (aR * |w| + bR) ^ m ∂D.μw :=
    fun m hm j => int_comp_eval_fst D.μw (Measure.dirac (sR j)) (iwR m hm)
  have gLk : ∀ k, 2 * k ≤ 16 * (q + 1) → ∀ i, Integrable (fun x => g0sq P.FL x ^ k) (νL i) ∧
      ∫ x, g0sq P.FL x ^ k ∂(νL i) ≤ ∫ y, (aL * |D.G.lp y 0| + bL) ^ (2 * k) ∂D.μy := fun k hk i => by
    obtain ⟨a, b⟩ := row_g0sq_le P.FL (νL i) haL hbL hleL k (rowL _ hk i).1
    exact ⟨a, b.trans (le_of_eq (rowL _ hk i).2)⟩
  have gRk : ∀ k, 2 * k ≤ 16 * (q + 1) → ∀ j, Integrable (fun x => g0sq P.FR x ^ k) (νR j) ∧
      ∫ x, g0sq P.FR x ^ k ∂(νR j) ≤ ∫ w, (aR * |w| + bR) ^ (2 * k) ∂D.μw := fun k hk j => by
    obtain ⟨a, b⟩ := row_g0sq_le P.FR (νR j) haR hbR hleR k (rowR _ hk j).1
    exact ⟨a, b.trans (le_of_eq (rowR _ hk j).2)⟩
  -- mixture moments
  have mNL : Integrable (fun ξ => g0sq P.FL ξ ^ (8 * (q + 1))) P.PL :=
    int_g0sqN P.FL P.PL (h := fun x : Inp M => E.G.lp x.1 0) (N := 8 * (q + 1))
      (by rw [show 2 * (8 * (q + 1)) = 16 * (q + 1) by ring]; exact mL.comp_fst (emp sL))
      haL hbL hleL
  have mNR : Integrable (fun ς => g0sq P.FR ς ^ (8 * (q + 1))) P.PR :=
    int_g0sqN P.FR P.PR (h := fun x : Inp M => x.1) (N := 8 * (q + 1))
      (by rw [show 2 * (8 * (q + 1)) = 16 * (q + 1) by ring]; exact mR.comp_fst (emp sR))
      haR hbR hleR
  -- fourth central moments, row by row
  set mL0 := ∫ y, g0sq P.FL y ∂P.PL
  set mR0 := ∫ y, g0sq P.FR y ∂P.PR
  have h4 : 2 * 4 ≤ 16 * (q + 1) := by omega
  have h4L : ∀ i, ∫ x, (g0sq P.FL x - mL0) ^ 4 ∂(νL i) ≤
      8 * ∫ y, (aL * |D.G.lp y 0| + bL) ^ (2 * 4) ∂D.μy + 8 * mL0 ^ 4 := fun i => by
    obtain ⟨gi, gb⟩ := gLk 4 h4 i
    have hi2 : Integrable (fun x => 8 * g0sq P.FL x ^ 4 + 8 * mL0 ^ 4) (νL i) := (gi.const_mul 8).add (integrable_const _)
    refine (integral_mono_of_nonneg (ae_of_all _ fun x => (even_two_mul 2).pow_nonneg _) hi2
      (ae_of_all _ fun x => sub_pow_four_le _ _)).trans ?_
    rw [integral_add (gi.const_mul 8) (integrable_const _), integral_const_mul, integral_const]
    simp only [probReal_univ, one_smul]
    linarith
  have h4R : ∀ j, ∫ x, (g0sq P.FR x - mR0) ^ 4 ∂(νR j) ≤
      8 * ∫ w, (aR * |w| + bR) ^ (2 * 4) ∂D.μw + 8 * mR0 ^ 4 := fun j => by
    obtain ⟨gi, gb⟩ := gRk 4 h4 j
    have hi2 : Integrable (fun x => 8 * g0sq P.FR x ^ 4 + 8 * mR0 ^ 4) (νR j) := (gi.const_mul 8).add (integrable_const _)
    refine (integral_mono_of_nonneg (ae_of_all _ fun x => (even_two_mul 2).pow_nonneg _) hi2
      (ae_of_all _ fun x => sub_pow_four_le _ _)).trans ?_
    rw [integral_add (gi.const_mul 8) (integrable_const _), integral_const_mul, integral_const]
    simp only [probReal_univ, one_smul]
    linarith
  -- block moments
  have hk : 2 * (2 * q + 4) ≤ 16 * (q + 1) := by omega
  have hvar0 := P.var0_le_block_ni V νL νR H o hC q h1 h2 mNL mNR hmixL hmixR
    (fun i => (gLk _ hk i).1) (fun j => (gRk _ hk j).1) (fun i => (gLk _ hk i).2) (fun j => (gRk _ hk j).2)
  have hoc : Continuous fun p : ((ι → Inp M) × (κ → Inp M)) × EuclideanSpace ℝ ((ι ⊕ κ) × SK M) => o.Φ p.2 :=
    (continuous_iff_continuousAt.2 fun z => (o.hΦ z).continuousAt).comp continuous_snd
  have := P.obs_L2_var_tail_ann_fam_ni V νL νR H hmixL hmixR ⟨_, memS_U ⟨0, hM⟩⟩ P.fp_spec (fun _ => o) hoc hC q
    (fun _ => h1) (fun _ => h2) (integrable_const _) mNL mNR h4L h4R hs hvar0
  exact ⟨_, this⟩

end MaskPop

end FrozenCGMT.MSR
