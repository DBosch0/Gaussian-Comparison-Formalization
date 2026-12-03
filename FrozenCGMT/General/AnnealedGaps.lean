/-
Annealed general-theory gaps from Paper I (`thm:main` and `lem:var`):
* `mean_ent_ann`: **`thm:main`, annealed order-parameter means**,
  `|E[entry(s)] - target| ≤ √(CE i) / √n` for all `s ∈ [0,1]`, with `CE` independent of `n` (`CE_congr`).
* `var_ent_ann`: **`lem:var`, annealed variance of entries of `Γ`, `χ`**,
  `Var(entry(s)) ≤ CE i / n` for all `s ∈ [0,1]`.
* `var_lin_ann`: **`lem:var`, annealed variance of `tr(Θᵀ Γ_{L,R})` and `tr(Θᵀ χ_{L,R})`** for any
  matrix `Θ : Matrix K K ℝ`.
* `joint_v0_fluct`: **`thm:main`, `V(0)/n → v₀` in probability** with random row inputs.
* `var_V_ann`: **`lem:var`, annealed value variance `Var V(s) ≤ C_V n`** for Gaussian row inputs,
  combining `evar_prod_le`, `var_V_le` (in `g`), and `row_poincare` + the envelope theorem in `w`.
-/
import FrozenCGMT.Annealed.Paper
import FrozenCGMT.Frozen.VarV

open Matrix Finset RealInnerProductSpace FrozenCGMT.Gauss MeasureTheory WithLp ProbabilityTheory
open FrozenCGMT.Bridge
open FrozenCGMT.Est (Consts fro)
open scoped ENNReal

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxSynthPendingDepth 3

namespace FrozenCGMT.Annealed

section OrderParams

variable {ι κ K : Type*} [Fintype ι] [Fintype κ] [Fintype K]
  [DecidableEq ι] [DecidableEq κ] [DecidableEq K]
  {N : ℕ} {Λ : Type*} [Fintype Λ]
  {ΞL ΞR : Type*} [TopologicalSpace ΞL] [TopologicalSpace ΞR] [MeasurableSpace ΞL] [MeasurableSpace ΞR]
  [OpensMeasurableSpace ΞL] [OpensMeasurableSpace ΞR]
  [SecondCountableTopology ΞL] [SecondCountableTopology ΞR]
  {Q : Consts ι κ} {FL : RowSide ΞL K} {FR : RowSide ΞR K}
  (PL : Measure ΞL) (PR : Measure ΞR) [IsProbabilityMeasure PL] [IsProbabilityMeasure PR]

local notation "nR" => (Fintype.card ι : ℝ)
local notation "pR" => (Fintype.card κ : ℝ)
local notation "W" => (ι → ΞL) × (κ → ΞR)
local notation "θs" => Frozen.Core.thS

/-- Helper: `|∫ f| ≤ √(∫ f²)` for an `L²` function on a probability space. -/
lemma abs_integral_le_sqrt_integral_sq {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {f : Ω → ℝ} (hf : Integrable f μ) (hf2 : Integrable (fun x => f x ^ 2) μ) :
    |∫ x, f x ∂μ| ≤ Real.sqrt (∫ x, f x ^ 2 ∂μ) := by
  have h1 : (∫ x, f x ∂μ) ^ 2 ≤ ∫ x, f x ^ 2 ∂μ := by
    have hnn : 0 ≤ ∫ x, (f x - ∫ y, f y ∂μ) ^ 2 ∂μ := integral_nonneg fun _ => sq_nonneg _
    have hexp : (fun x => (f x - ∫ y, f y ∂μ) ^ 2) =
        fun x => (f x ^ 2 - (2 * ∫ y, f y ∂μ) * f x) + (∫ y, f y ∂μ) ^ 2 := by
      funext x; ring
    have ha : Integrable (fun x => f x ^ 2 - (2 * ∫ y, f y ∂μ) * f x) μ :=
      hf2.sub (hf.const_mul _)
    rw [hexp, integral_add ha (integrable_const _), integral_sub hf2 (hf.const_mul _),
      integral_const_mul, integral_const, probReal_univ, one_smul] at hnn
    linarith
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt h1

/-- Helper: `variance X μ ≤ ∫ (X - c)² ∂μ` for any `c : ℝ`. -/
lemma variance_le_integral_sq_sub {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX : MemLp X 2 μ) (c : ℝ) :
    variance X μ ≤ ∫ x, (X x - c) ^ 2 ∂μ := by
  have hXi : Integrable X μ := hX.integrable one_le_two
  have hX2 : Integrable (fun x => X x ^ 2) μ := hX.integrable_sq
  have hm : Integrable (fun x => (X x - ∫ y, X y ∂μ) ^ 2) μ :=
    (hX.sub (memLp_const _)).integrable_sq
  have hc : Integrable (fun x => (X x - c) ^ 2) μ := (hX.sub (memLp_const c)).integrable_sq
  rw [variance_eq_integral hX.aestronglyMeasurable.aemeasurable]
  have hdiff : ∫ x, (X x - c) ^ 2 ∂μ - ∫ x, (X x - ∫ y, X y ∂μ) ^ 2 ∂μ =
      (∫ y, X y ∂μ - c) ^ 2 := by
    rw [← integral_sub hc hm]
    have e : (fun x => (X x - c) ^ 2 - (X x - ∫ y, X y ∂μ) ^ 2) =
        fun x => 2 * (∫ y, X y ∂μ - c) * X x + (c ^ 2 - (∫ y, X y ∂μ) ^ 2) := by
      funext x; ring
    rw [e, integral_add (hXi.const_mul _) (integrable_const _), integral_const_mul,
      integral_const, probReal_univ, one_smul]
    ring
  linarith [sq_nonneg (∫ y, X y ∂μ - c)]

/-- **`thm:main`, annealed order-parameter means**: for every `s ∈ [0,1]` and every entry `i` of
`Γ_L, Γ_R, χ_L, χ_R`, `|E[entry(s)] - target| ≤ √(CE i) / √n`, with `CE` independent of `n` (`CE_congr`). -/
theorem mean_ent_ann [Nonempty K] [Nonempty ι] [Nonempty κ] (F : IIDFam Q FL FR Λ N)
    (fp : PopFP F.C₀ Q FL FR PL PR)
    (hg4L : Integrable (fun ξ => ‖FL.g ξ 0‖ ^ 4) PL) (hg4R : Integrable (fun ς => ‖FR.g ς 0‖ ^ 4) PR)
    (i : Fin 4 × K × K) {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) :
    |∫ p, ent (F.m p.1) i (θs s p.2) ∂(PA ι κ PL PR N) - tgt F.C₀ i| ≤
      Real.sqrt (CE PL PR F i) / Q.s := by
  have hn := nR_pos Q
  obtain ⟨hi2, hbd⟩ := dev_ann PL PR F fp hg4L hg4R i hs
  have hm : MemLp (fun p : W × (Fin (N + 1) → ℝ) => ent (F.m p.1) i (θs s p.2) - tgt F.C₀ i) 2
      (PA ι κ PL PR N) :=
    (memLp_two_iff_integrable_sq ((cont_entS F i s).sub continuous_const).aestronglyMeasurable).2 hi2
  have hi1 : Integrable (fun p : W × (Fin (N + 1) → ℝ) => ent (F.m p.1) i (θs s p.2) - tgt F.C₀ i)
      (PA ι κ PL PR N) := hm.integrable one_le_two
  have hsub : ∫ p, (ent (F.m p.1) i (θs s p.2) - tgt F.C₀ i) ∂(PA ι κ PL PR N) =
      ∫ p, ent (F.m p.1) i (θs s p.2) ∂(PA ι κ PL PR N) - tgt F.C₀ i := by
    have hX : Integrable (fun p : W × (Fin (N + 1) → ℝ) => ent (F.m p.1) i (θs s p.2)) (PA ι κ PL PR N) :=
      (hi1.add (integrable_const (tgt F.C₀ i))).congr (Filter.Eventually.of_forall fun p => by simp)
    rw [integral_sub hX (integrable_const _), integral_const, probReal_univ, one_smul]
  have hCE : 0 ≤ CE PL PR F i := by
    have hnn : 0 ≤ CE PL PR F i / nR := (integral_nonneg fun _ => sq_nonneg _).trans hbd
    exact (div_nonneg_iff.mp hnn).elim (fun h => h.1) (fun h => by linarith)
  rw [← hsub]
  calc |∫ p, (ent (F.m p.1) i (θs s p.2) - tgt F.C₀ i) ∂(PA ι κ PL PR N)|
      ≤ Real.sqrt (∫ p, (ent (F.m p.1) i (θs s p.2) - tgt F.C₀ i) ^ 2 ∂(PA ι κ PL PR N)) :=
        abs_integral_le_sqrt_integral_sq (PA ι κ PL PR N) hi1 hi2
    _ ≤ Real.sqrt (CE PL PR F i / nR) := Real.sqrt_le_sqrt hbd
    _ = Real.sqrt (CE PL PR F i) / Q.s := by rw [Real.sqrt_div hCE]; rfl

/-- **`lem:var`, annealed variance of entries of `Γ_{L,R}` and `χ_{L,R}`**:
`Var(entry(s)) ≤ CE i / n` for all `s ∈ [0,1]`, with `CE` independent of `n`. -/
theorem var_ent_ann [Nonempty K] [Nonempty ι] [Nonempty κ] (F : IIDFam Q FL FR Λ N)
    (fp : PopFP F.C₀ Q FL FR PL PR)
    (hg4L : Integrable (fun ξ => ‖FL.g ξ 0‖ ^ 4) PL) (hg4R : Integrable (fun ς => ‖FR.g ς 0‖ ^ 4) PR)
    (i : Fin 4 × K × K) {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) :
    variance (fun p : W × (Fin (N + 1) → ℝ) => ent (F.m p.1) i (θs s p.2)) (PA ι κ PL PR N) ≤
      CE PL PR F i / nR := by
  obtain ⟨hi2, hbd⟩ := dev_ann PL PR F fp hg4L hg4R i hs
  have hm : MemLp (fun p : W × (Fin (N + 1) → ℝ) => ent (F.m p.1) i (θs s p.2) - tgt F.C₀ i) 2
      (PA ι κ PL PR N) :=
    (memLp_two_iff_integrable_sq ((cont_entS F i s).sub continuous_const).aestronglyMeasurable).2 hi2
  have hX : MemLp (fun p : W × (Fin (N + 1) → ℝ) => ent (F.m p.1) i (θs s p.2)) 2 (PA ι κ PL PR N) :=
    (hm.add (memLp_const (tgt F.C₀ i))).ae_eq (Filter.Eventually.of_forall fun p => by simp)
  exact (variance_le_integral_sq_sub (PA ι κ PL PR N) hX (tgt F.C₀ i)).trans hbd

private lemma memLp_sum {α β : Type*} [MeasurableSpace β] (μ : Measure β) (t : Finset α)
    (f : α → β → ℝ) (hf : ∀ a ∈ t, MemLp (f a) 2 μ) :
    MemLp (fun p => ∑ a ∈ t, f a p) 2 μ := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [memLp_const]
  | insert a t ha ih =>
    have e : (fun p => ∑ x ∈ insert a t, f x p) = fun p => f a p + ∑ x ∈ t, f x p :=
      funext fun p => Finset.sum_insert ha
    rw [e]
    exact (hf a (Finset.mem_insert_self a t)).add (ih fun x hx => hf x (Finset.mem_insert_of_mem hx))

/-- **`lem:var`, annealed variance of general linear functionals `tr(Θᵀ Γ_{L,R})` and `tr(Θᵀ χ_{L,R})`**:
for any `j : Fin 4` and `Θ : Matrix K K ℝ`,
`Var(∑_{a,b} Θ_{ab} entry_{j,a,b}(s)) ≤ ‖Θ‖_F² (∑_{a,b} CE(j,a,b)) / n`. -/
theorem var_lin_ann [Nonempty K] [Nonempty ι] [Nonempty κ] (F : IIDFam Q FL FR Λ N)
    (fp : PopFP F.C₀ Q FL FR PL PR)
    (hg4L : Integrable (fun ξ => ‖FL.g ξ 0‖ ^ 4) PL) (hg4R : Integrable (fun ς => ‖FR.g ς 0‖ ^ 4) PR)
    (j : Fin 4) (Θ : Matrix K K ℝ) {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) :
    variance (fun p : W × (Fin (N + 1) → ℝ) => ∑ a : K, ∑ b : K, Θ a b * ent (F.m p.1) (j, a, b) (θs s p.2))
        (PA ι κ PL PR N) ≤
      (∑ a : K, ∑ b : K, Θ a b ^ 2) * (∑ a : K, ∑ b : K, CE PL PR F (j, a, b)) / nR := by
  have hi := fun a b => dev_ann PL PR F fp hg4L hg4R (j, a, b) hs
  have hXm : ∀ a b, MemLp (fun p : W × (Fin (N + 1) → ℝ) => ent (F.m p.1) (j, a, b) (θs s p.2)) 2
      (PA ι κ PL PR N) := fun a b => by
    have hm := (memLp_two_iff_integrable_sq
      ((cont_entS F (j, a, b) s).sub continuous_const).aestronglyMeasurable).2 (hi a b).1
    exact (hm.add (memLp_const (tgt F.C₀ (j, a, b)))).ae_eq (Filter.Eventually.of_forall fun p => by simp)
  have hsumM : MemLp (fun p : W × (Fin (N + 1) → ℝ) =>
      ∑ a : K, ∑ b : K, Θ a b * ent (F.m p.1) (j, a, b) (θs s p.2)) 2 (PA ι κ PL PR N) :=
    memLp_sum (PA ι κ PL PR N) Finset.univ
      (fun a (p : W × (Fin (N + 1) → ℝ)) => ∑ b : K, Θ a b * ent (F.m p.1) (j, a, b) (θs s p.2))
      fun a _ => memLp_sum (PA ι κ PL PR N) Finset.univ
        (fun b (p : W × (Fin (N + 1) → ℝ)) => Θ a b * ent (F.m p.1) (j, a, b) (θs s p.2))
        fun b _ => (hXm a b).const_mul (Θ a b)
  set c : ℝ := ∑ a : K, ∑ b : K, Θ a b * tgt F.C₀ (j, a, b)
  refine (variance_le_integral_sq_sub (PA ι κ PL PR N) hsumM c).trans ?_
  have hpt : ∀ p : W × (Fin (N + 1) → ℝ),
      (∑ a : K, ∑ b : K, Θ a b * ent (F.m p.1) (j, a, b) (θs s p.2) - c) ^ 2 ≤
        (∑ a : K, ∑ b : K, Θ a b ^ 2) *
          ∑ a : K, ∑ b : K, (ent (F.m p.1) (j, a, b) (θs s p.2) - tgt F.C₀ (j, a, b)) ^ 2 := fun p => by
    have hsub : ∑ a : K, ∑ b : K, Θ a b * ent (F.m p.1) (j, a, b) (θs s p.2) - c =
        ∑ q : K × K, Θ q.1 q.2 * (ent (F.m p.1) (j, q.1, q.2) (θs s p.2) - tgt F.C₀ (j, q.1, q.2)) := by
      simp only [c, Fintype.sum_prod_type, ← Finset.sum_sub_distrib, ← mul_sub]
    rw [hsub]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun q : K × K => Θ q.1 q.2)
      (fun q : K × K => ent (F.m p.1) (j, q.1, q.2) (θs s p.2) - tgt F.C₀ (j, q.1, q.2))
    simpa only [Fintype.sum_prod_type] using hcs
  have hint_rhs : Integrable (fun p : W × (Fin (N + 1) → ℝ) =>
      (∑ a : K, ∑ b : K, Θ a b ^ 2) *
        ∑ a : K, ∑ b : K, (ent (F.m p.1) (j, a, b) (θs s p.2) - tgt F.C₀ (j, a, b)) ^ 2)
      (PA ι κ PL PR N) :=
    (integrable_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => (hi a b).1).const_mul _
  refine (integral_mono ((hsumM.sub (memLp_const c)).integrable_sq) hint_rhs hpt).trans ?_
  rw [integral_const_mul, integral_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => (hi a b).1]
  simp_rw [integral_finsetSum _ fun b _ => (hi _ b).1]
  rw [mul_div_assoc, Finset.sum_div]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ => ?_) (by positivity)
  rw [Finset.sum_div]
  exact Finset.sum_le_sum fun b _ => (hi a b).2

/-- **`thm:main`, `V(0)/n → v₀` with random row inputs (non-asymptotic joint tail bound)**:
under the quadratic growth bound on `f` and `E‖∇f(0;ξ)‖⁴ < ∞`,
`P(|V(0)/n - v₀| ≥ ((1 + α⁻¹) d' + t) / √n) ≤ E‖∇f^L(0)‖²/c_L² + E‖∇f^R(0)‖²/c_R² + Var(ω_L)/d'² + α Var(ω_R)/d'² + KV M₄ / t²`. -/
theorem joint_v0_fluct [Nonempty K] [Nonempty ι] [Nonempty κ] (F : IIDFam Q FL FR Λ N)
    (hg4L : Integrable (fun ξ => ‖FL.g ξ 0‖ ^ 4) PL) (hg4R : Integrable (fun ς => ‖FR.g ς 0‖ ^ 4) PR)
    {cfL cfR : ℝ} (hcfL : 0 ≤ cfL) (hcfR : 0 ≤ cfR) {hfL : ΞL → ℝ} {hfR : ΞR → ℝ}
    (hhfL : MemLp hfL 2 PL) (hhfR : MemLp hfR 2 PR)
    (hfbL : ∀ ξ y, |FL.f ξ y| ≤ cfL * (‖y‖ ^ 2 + hfL ξ))
    (hfbR : ∀ ς y, |FR.f ς y| ≤ cfR * (‖y‖ ^ 2 + hfR ς))
    {cL cR d' t : ℝ} (hcL : 0 < cL) (hcR : 0 < cR) (hd' : 0 < d') (ht : 0 < t) :
    (PA ι κ PL PR N)
      {p | ((1 + Q.α⁻¹) * d' + t) / Q.s ≤
        |(F.m p.1).Ω (fsum (F.R p.1)) (θs 0 p.2) ((F.m p.1).X (θs 0 p.2)) / nR -
          v0 F.C₀ Q FL FR PL PR|} ≤
      ((ENNReal.ofReal ((∫ x, ‖FL.g x 0‖ ^ 2 ∂PL) / cL ^ 2) +
        ENNReal.ofReal ((∫ x, ‖FR.g x 0‖ ^ 2 ∂PR) / cR ^ 2)) +
        ENNReal.ofReal (variance (ωL FL F.C₀.QR) PL / d' ^ 2) +
        ENNReal.ofReal (Q.α * variance (ωL FR (Q.α • F.C₀.QL)) PR / d' ^ 2)) +
      ENNReal.ofReal (KV F.C₀ Q (Frozen.Model.M4 F.m₀.μ (Real.sqrt (cL ^ 2 + cR ^ 2 / Q.α))
        (trace F.C₀.QR + trace F.C₀.QL)) / t ^ 2) := by
  have hn := nR_pos Q
  have hs := Q.s_pos
  have hc₀ : 0 ≤ Real.sqrt (cL ^ 2 + cR ^ 2 / Q.α) := Real.sqrt_nonneg _
  have hcont := F.continuous_value 0
  have hA : MeasurableSet {p : W × (Fin (N + 1) → ℝ) | ((1 + Q.α⁻¹) * d' + t) / Q.s ≤
      |(F.m p.1).Ω (fsum (F.R p.1)) (θs 0 p.2) ((F.m p.1).X (θs 0 p.2)) / nR -
        v0 F.C₀ Q FL FR PL PR|} :=
    measurableSet_le measurable_const (((hcont.div_const _).sub continuous_const).abs).measurable
  set gL : (ι → ΞL) → Prop := fun ξ => ∑ i, ‖FL.g (ξ i) 0‖ ^ 2 < cL ^ 2 * nR
  set gR : (κ → ΞR) → Prop := fun ς => ∑ j, ‖FR.g (ς j) 0‖ ^ 2 < cR ^ 2 * pR
  set qL : (ι → ΞL) → Prop := fun ξ =>
    |nR⁻¹ * ∑ i, ωL FL F.C₀.QR (ξ i) - ∫ x, ωL FL F.C₀.QR x ∂PL| ≤ d' * Q.s⁻¹
  set qR : (κ → ΞR) → Prop := fun ς =>
    |pR⁻¹ * ∑ j, ωL FR (Q.α • F.C₀.QL) (ς j) - ∫ x, ωL FR (Q.α • F.C₀.QL) x ∂PR| ≤ d' * Q.s⁻¹
  have hg2L : Integrable (fun ξ => ‖FL.g ξ 0‖ ^ 2) PL :=
    ((memLp_two_iff_integrable_sq (continuous_g0sq FL).aestronglyMeasurable).2 (by
      simpa [g0sq, ← pow_mul] using hg4L)).integrable one_le_two
  have hg2R : Integrable (fun ς => ‖FR.g ς 0‖ ^ 2) PR :=
    ((memLp_two_iff_integrable_sq (continuous_g0sq FR).aestronglyMeasurable).2 (by
      simpa [g0sq, ← pow_mul] using hg4R)).integrable one_le_two
  set G : Set W := {w | ((gL w.1 ∧ gR w.2) ∧ qL w.1) ∧ qR w.2}
  have hbad : (PW ι κ PL PR) Gᶜ ≤
      (ENNReal.ofReal ((∫ x, ‖FL.g x 0‖ ^ 2 ∂PL) / cL ^ 2) +
        ENNReal.ofReal ((∫ x, ‖FR.g x 0‖ ^ 2 ∂PR) / cR ^ 2)) +
      ENNReal.ofReal (variance (ωL FL F.C₀.QR) PL / d' ^ 2) +
      ENNReal.ofReal (Q.α * variance (ωL FR (Q.α • F.C₀.QL)) PR / d' ^ 2) := by
    have h1 : (PW ι κ PL PR) {w : W | gL w.1 ∧ gR w.2}ᶜ ≤
        ENNReal.ofReal ((∫ x, ‖FL.g x 0‖ ^ 2 ∂PL) / cL ^ 2) +
        ENNReal.ofReal ((∫ x, ‖FR.g x 0‖ ^ 2 ∂PR) / cR ^ 2) := by
      have hsub : {w : W | gL w.1 ∧ gR w.2}ᶜ ⊆ {w : W | ¬gL w.1} ∪ {w : W | ¬gR w.2} := by
        intro w hw; simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_and_or] at hw; exact hw
      refine (measure_mono hsub).trans ((measure_union_le _ _).trans (add_le_add ?_ ?_))
      · have : {w : W | ¬gL w.1} = {ξ | ¬gL ξ} ×ˢ Set.univ := by ext ⟨ξ, ς⟩; simp
        rw [this, PW, Measure.prod_prod, measure_univ, mul_one]
        change (Measure.pi fun _ : ι => PL) {ξ | ¬∑ i, ‖FL.g (ξ i) 0‖ ^ 2 < cL ^ 2 * nR} ≤ _
        exact grad_prob FL PL hg4L hcL
      · have : {w : W | ¬gR w.2} = Set.univ ×ˢ {ς | ¬gR ς} := by ext ⟨ξ, ς⟩; simp
        rw [this, PW, Measure.prod_prod, measure_univ, one_mul]
        change (Measure.pi fun _ : κ => PR) {ς | ¬∑ j, ‖FR.g (ς j) 0‖ ^ 2 < cR ^ 2 * pR} ≤ _
        exact grad_prob FR PR hg4R hcR
    have h2 : (PW ι κ PL PR) {w : W | (gL w.1 ∧ gR w.2) ∧ qL w.1}ᶜ ≤
        (ENNReal.ofReal ((∫ x, ‖FL.g x 0‖ ^ 2 ∂PL) / cL ^ 2) +
          ENNReal.ofReal ((∫ x, ‖FR.g x 0‖ ^ 2 ∂PR) / cR ^ 2)) +
        ENNReal.ofReal (variance (ωL FL F.C₀.QR) PL / d' ^ 2) := by
      have hsub : {w : W | (gL w.1 ∧ gR w.2) ∧ qL w.1}ᶜ ⊆
          {w : W | gL w.1 ∧ gR w.2}ᶜ ∪ {w : W | ¬qL w.1} := by
        intro w hw
        by_cases h : gL w.1 ∧ gR w.2
        · right; intro hq; exact hw ⟨h, hq⟩
        · left; exact h
      refine (measure_mono hsub).trans ((measure_union_le _ _).trans (add_le_add h1 ?_))
      have : {w : W | ¬qL w.1} = {ξ | ¬qL ξ} ×ˢ Set.univ := by ext ⟨ξ, ς⟩; simp
      rw [this, PW, Measure.prod_prod, measure_univ, mul_one]
      exact avg_prob_L Q PL (memLp_ωL FL _ PL hg4L hcfL hhfL hfbL) hd'
    have hsub : Gᶜ ⊆ {w : W | (gL w.1 ∧ gR w.2) ∧ qL w.1}ᶜ ∪ {w : W | ¬qR w.2} := by
      intro w hw
      by_cases h : (gL w.1 ∧ gR w.2) ∧ qL w.1
      · right; intro hq; exact hw ⟨h, hq⟩
      · left; exact h
    refine (measure_mono hsub).trans ((measure_union_le _ _).trans (add_le_add h2 ?_))
    have : {w : W | ¬qR w.2} = Set.univ ×ˢ {ς | ¬qR ς} := by ext ⟨ξ, ς⟩; simp
    rw [this, PW, Measure.prod_prod, measure_univ, one_mul]
    exact avg_prob_R Q PR (memLp_ωL FR _ PR hg4R hcfR hhfR hfbR) hd'
  refine (prod_le_of_sections (PW ι κ PL PR) (gaussPi (N + 1)) hA G fun w hw => ?_).trans
    (add_le_add hbad le_rfl)
  obtain ⟨⟨⟨hgL, hgR⟩, hqL⟩, hqR⟩ := hw
  have hqL' : |nR⁻¹ * ∑ i, ωL FL (F.C w).QR (w.1 i) - ∫ x, ωL FL (F.C w).QR x ∂PL| ≤ d' * Q.s⁻¹ := by
    rw [F.hQR w]; exact hqL
  have hqR' : |pR⁻¹ * ∑ j, ωL FR (Q.α • (F.C w).QL) (w.2 j) - ∫ x, ωL FR (Q.α • (F.C w).QL) x ∂PR| ≤
      d' * Q.s⁻¹ := by rw [F.hQL w]; exact hqR
  have hvbar := vbar_sub_v0 Q (F.RI w) hqL' hqR'
  rw [F.v0_eq w PL PR] at hvbar
  set γ := gaussPi (N + 1)
  set V0 : (Fin (N + 1) → ℝ) → ℝ := fun g => (F.m w).Ω (fsum (F.R w)) (θs 0 g) ((F.m w).X (θs 0 g))
  have hEV0 : ∫ g, V0 g ∂γ = nR * vbar (F.R w) := EV0_eq (F.R w) Q
  have hvar := var_V_le (F.H w) hc₀ (gf0_of_rows Q (F.RI w) hc₀ (hg0_of (Q := Q) hgL hgR))
    (hasFDerivAt_fsum (F.R w)) (pg_fsum (F.R w)) ⟨le_rfl, zero_le_one⟩
  rw [F.KV_eq w, F.M4_eq w] at hvar
  set K0 := KV F.C₀ Q (Frozen.Model.M4 F.m₀.μ (Real.sqrt (cL ^ 2 + cR ^ 2 / Q.α))
    (trace F.C₀.QR + trace F.C₀.QL))
  have hsub : {g | ((1 + Q.α⁻¹) * d' + t) / Q.s ≤ |V0 g / nR - v0 F.C₀ Q FL FR PL PR|} ⊆
      {g | t / Q.s ≤ |V0 g / nR - vbar (F.R w)|} := by
    intro g hg
    simp only [Set.mem_ofPred_eq] at hg ⊢
    have htri : |V0 g / nR - v0 F.C₀ Q FL FR PL PR| ≤
        |V0 g / nR - vbar (F.R w)| + |vbar (F.R w) - v0 F.C₀ Q FL FR PL PR| := by
      simpa using abs_sub_le (V0 g / nR) (vbar (F.R w)) (v0 F.C₀ Q FL FR PL PR)
    have hdiv : ((1 + Q.α⁻¹) * d' + t) / Q.s = (1 + Q.α⁻¹) * (d' * Q.s⁻¹) + t / Q.s := by
      field_simp
    linarith
  refine (measure_mono hsub).trans ?_
  have hV0c : Continuous V0 :=
    ((F.m w).contDiff_FV (Real.sqrt 0) (Real.sqrt (1 - 0)) (hasFDerivAt_fsum (F.R w))).continuous
  have hV0i : Integrable V0 γ :=
    ((F.m w).pg_FV (Real.sqrt 0) (Real.sqrt (1 - 0)) (pg_fsum (F.R w))).integrable hV0c.aestronglyMeasurable
  have hV0i2 : Integrable (fun g => V0 g ^ 2) γ :=
    (((F.m w).pg_FV (Real.sqrt 0) (Real.sqrt (1 - 0)) (pg_fsum (F.R w))).pow 2).integrable
      (hV0c.pow 2).aestronglyMeasurable
  have hsub2 : {g | t / Q.s ≤ |V0 g / nR - vbar (F.R w)|} ⊆
      {g | (t / Q.s) ^ 2 ≤ (V0 g / nR - vbar (F.R w)) ^ 2} := by
    intro g hg
    simp only [Set.mem_ofPred_eq] at hg ⊢
    rw [← sq_abs (V0 g / nR - vbar (F.R w))]
    exact pow_le_pow_left₀ (by positivity) hg 2
  refine (measure_mono hsub2).trans ?_
  have hsqi : Integrable (fun g => (V0 g / nR - vbar (F.R w)) ^ 2) γ := by
    have e : (fun g => (V0 g / nR - vbar (F.R w)) ^ 2) =
        fun g => (V0 g ^ 2 / nR ^ 2 - (2 * vbar (F.R w) / nR) * V0 g) + vbar (F.R w) ^ 2 := by
      funext g; ring
    rw [e]
    exact ((hV0i2.div_const _).sub (hV0i.const_mul _)).add (integrable_const _)
  have hint_sq : ∫ g, (V0 g / nR - vbar (F.R w)) ^ 2 ∂γ ≤ K0 / nR := by
    have e : (fun g => (V0 g / nR - vbar (F.R w)) ^ 2) =
        fun g => ((V0 g ^ 2 - (2 * (nR * vbar (F.R w))) * V0 g) + (nR * vbar (F.R w)) ^ 2) / nR ^ 2 := by
      funext g; field_simp; ring
    have ha : Integrable (fun g => V0 g ^ 2 - (2 * (nR * vbar (F.R w))) * V0 g) γ :=
      hV0i2.sub (hV0i.const_mul _)
    rw [e, integral_div, integral_add ha (integrable_const _),
      integral_sub hV0i2 (hV0i.const_mul _), integral_const_mul, integral_const, probReal_univ,
      one_smul, ← hEV0]
    have hnum : ∫ g, V0 g ^ 2 ∂γ - (2 * ∫ g, V0 g ∂γ) * ∫ g, V0 g ∂γ + (∫ g, V0 g ∂γ) ^ 2 =
        ∫ g, V0 g ^ 2 ∂γ - (∫ g, V0 g ∂γ) ^ 2 := by ring
    rw [hnum]
    calc (∫ g, V0 g ^ 2 ∂γ - (∫ g, V0 g ∂γ) ^ 2) / nR ^ 2
        ≤ (K0 * nR) / nR ^ 2 := div_le_div_of_nonneg_right hvar (sq_nonneg _)
      _ = K0 / nR := by field_simp
  have hcheb := mul_meas_ge_le_integral_of_nonneg (μ := γ) (Filter.Eventually.of_forall fun g => sq_nonneg _)
    hsqi ((t / Q.s) ^ 2)
  have ht2 : (0 : ℝ) < (t / Q.s) ^ 2 := by positivity
  have hle_real : γ.real {g | (t / Q.s) ^ 2 ≤ (V0 g / nR - vbar (F.R w)) ^ 2} ≤ K0 / t ^ 2 := by
    have h1 : (t / Q.s) ^ 2 * γ.real {g | (t / Q.s) ^ 2 ≤ (V0 g / nR - vbar (F.R w)) ^ 2} ≤ K0 / nR :=
      hcheb.trans hint_sq
    have h2 : γ.real {g | (t / Q.s) ^ 2 ≤ (V0 g / nR - vbar (F.R w)) ^ 2} ≤ (K0 / nR) / (t / Q.s) ^ 2 :=
      (le_div_iff₀' ht2).2 h1
    refine h2.trans (le_of_eq ?_)
    rw [div_pow, show Q.s ^ 2 = nR from Real.sq_sqrt hn.le]
    field_simp
  rw [← ENNReal.ofReal_toReal (measure_ne_top γ _)]
  exact ENNReal.ofReal_le_ofReal hle_real

end OrderParams

/-! ### `lem:var`: annealed `Var V(s) ≤ C n` via Gaussian Poincaré in `(w, g)` -/

section VarVAnn

variable {ι κ K : Type*} [Fintype ι] [Fintype κ] [Fintype K]
  [DecidableEq ι] [DecidableEq κ] [DecidableEq K]
  {N : ℕ} {Λ : Type*} [Fintype Λ]
  {EL ER : Type*} [NormedAddCommGroup EL] [NormedSpace ℝ EL] [FiniteDimensional ℝ EL] [MeasurableSpace EL]
  [BorelSpace EL] [SecondCountableTopology EL] [CompleteSpace EL]
  [NormedAddCommGroup ER] [NormedSpace ℝ ER] [FiniteDimensional ℝ ER] [MeasurableSpace ER]
  [BorelSpace ER] [SecondCountableTopology ER] [CompleteSpace ER]
  {Q : Consts ι κ} {FL : RowSide EL K} {FR : RowSide ER K}

local notation "Sp" => EuclideanSpace ℝ ((ι ⊕ κ) × K)
local notation "EK" => EuclideanSpace ℝ K
local notation "nR" => (Fintype.card ι : ℝ)
local notation "pR" => (Fintype.card κ : ℝ)
local notation "W" => (ι → EL) × (κ → ER)
local notation "θs" => Frozen.Core.thS

/-- Regularity of the row potential `f(ℓ; ξ)` in `(ξ, ℓ)` for the envelope theorem in `w`:
`f` is `C¹` in `(ξ, ℓ)` with `‖∂_ξ f(ℓ; ξ)‖ ≤ b(ξ) + C ‖ℓ‖`. -/
structure RowFC1 {Ξ : Type*} [NormedAddCommGroup Ξ] [NormedSpace ℝ Ξ] (G : RowSide Ξ K)
    (b : Ξ → ℝ) (C : ℝ) : Prop where
  hC1 : ContDiff ℝ 1 fun p : Ξ × EK => G.f p.1 p.2
  hξ : ∀ ξ y, ‖fderiv ℝ (fun ξ' => G.f ξ' y) ξ‖ ≤ b ξ + C * ‖y‖

/-- Constant in `Var V(s) ≤ C_V n`. -/
noncomputable def cVarV (PL : Measure EL) (PR : Measure ER) (F : IIDFam Q FL FR Λ N)
    (bL : EL → ℝ) (bR : ER → ℝ) (Cf : ℝ) : ℝ :=
  2 * (Q.α / 2 + G0 F.C₀) * MZ PL PR F 2 +
    Real.pi ^ 2 / 2 * (rowVar PL + rowVar PR) *
      (2 * (∫ ξ, bL ξ ^ 2 ∂PL) + 2 * Q.α⁻¹ * (∫ ς, bR ς ^ 2 ∂PR) + 2 * Cf ^ 2 * MZ PL PR F 1)

/-- Part 1 of `var_V_ann`: `E_w Var_g V(s) ≤ (α/2 + G₀) MZ₂ n`. -/
private lemma evar_V_g_le [Nonempty K] [Nonempty ι] [Nonempty κ]
    (PL : Measure EL) (PR : Measure ER) [IsProbabilityMeasure PL] [IsProbabilityMeasure PR]
    (F : IIDFam Q FL FR Λ N)
    (hg4L : Integrable (fun ξ => ‖FL.g ξ 0‖ ^ 4) PL) (hg4R : Integrable (fun ς => ‖FR.g ς 0‖ ^ 4) PR)
    {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) :
    ∫⁻ w, evariance (fun g =>
        (F.m w).Ω (fsum (F.R w)) (θs s g) ((F.m w).X (θs s g))) (gaussPi (N + 1)) ∂(PW ι κ PL PR) ≤
      ENNReal.ofReal ((Q.α / 2 + G0 F.C₀) * MZ PL PR F 2 * nR) := by
  have hn := nR_pos Q
  have hα := Q.hα
  have hG0 := G0_nonneg F.C₀
  set γ := gaussPi (N + 1)
  set V : W × (Fin (N + 1) → ℝ) → ℝ :=
    fun p => (F.m p.1).Ω (fsum (F.R p.1)) (θs s p.2) ((F.m p.1).X (θs s p.2))
  have hVc : Continuous V := F.continuous_value s
  have hpt1 : ∀ w, evariance (fun g => V (w, g)) γ ≤
      ENNReal.ofReal ((Q.α / 2 + G0 F.C₀) * nR) *
        ∫⁻ g, ENNReal.ofReal ((1 + ‖(F.m w).X (θs s g)‖ / Q.s) ^ 4) ∂γ := fun w => by
    have hv_g := (F.m w).var_V (Real.sqrt s) (Real.sqrt (1 - s))
      (hasFDerivAt_fsum (F.R w)) (pg_fsum (F.R w))
    have hV2 : Integrable (fun g => V (w, g) ^ 2) γ :=
      (((F.m w).pg_FV (Real.sqrt s) (Real.sqrt (1 - s)) (pg_fsum (F.R w))).pow 2).integrable
        ((hVc.comp (continuous_const.prodMk continuous_id)).pow 2).aestronglyMeasurable
    have hmV : MemLp (fun g => V (w, g)) 2 γ :=
      (memLp_two_iff_integrable_sq (hVc.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable).2 hV2
    have hvar_eq : evariance (fun g => V (w, g)) γ =
        ENNReal.ofReal (∫ g, V (w, g) ^ 2 ∂γ - (∫ g, V (w, g) ∂γ) ^ 2) := by
      rw [← ofReal_variance hmV, variance_eq_sub hmV]; rfl
    have hZ : Integrable (fun g => (1 + ‖(F.m w).X (θs s g)‖ / Q.s) ^ 4) γ := int_Z4 (F.m w) s nR
    rw [hvar_eq, ← ofReal_integral_eq_lintegral_ofReal hZ (Filter.Eventually.of_forall fun _ => by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    obtain ⟨h1, h2⟩ := sqrt_s_le hs
    have hint : ∀ c, Integrable (fun g => (F.m w).Gc (Real.sqrt s) (Real.sqrt (1 - s))
        (Real.sqrt s) (Real.sqrt (1 - s)) c g ^ 2) γ := fun c =>
      (((F.m w).pg_Gc _ _ _ _ c).pow 2).integrable
        (((F.m w).contDiff_Gc _ _ _ _ c).continuous.pow 2).aestronglyMeasurable
    have hG0w : G0 (F.C w) = G0 F.C₀ := by
      rw [G0_eq (F.C w) Q, G0_eq F.C₀ Q, F.hQL w, F.hQR w]
    have hgc : ∀ g, ∑ c, (F.m w).Gc (Real.sqrt s) (Real.sqrt (1 - s))
        (Real.sqrt s) (Real.sqrt (1 - s)) c g ^ 2 ≤
        (Q.α / 2 + G0 F.C₀) * nR * (1 + ‖(F.m w).X (θs s g)‖ / Q.s) ^ 4 := fun g => by
      have h := gradV_sum (F.C w) Q h1 h2 ((F.m w).X (θs s g))
      rw [hG0w] at h
      obtain ⟨-, e2, hZ1⟩ := Z_facts Q ‖(F.m w).X (θs s g)‖ (norm_nonneg _)
      have hQs : Real.sqrt nR = Q.s := by rw [← Q.s_sq, Real.sqrt_sq Q.s_pos.le]
      rw [hQs] at e2 hZ1
      set Z := 1 + ‖(F.m w).X (θs s g)‖ / Q.s
      set r := ‖(F.m w).X (θs s g)‖
      have hZ24 : Z ^ 2 ≤ Z ^ 4 := pow_le_pow_right₀ hZ1 (by norm_num)
      have hr4 : r ^ 4 ≤ nR ^ 2 * Z ^ 4 := by
        have : r ^ 4 = (r ^ 2) ^ 2 := by ring
        rw [this, show nR ^ 2 * Z ^ 4 = (nR * Z ^ 2) ^ 2 by ring]
        exact pow_le_pow_left₀ (sq_nonneg _) e2 2
      have hpinv : pR⁻¹ = Q.α / nR := pinv_eq Q
      refine h.trans ?_
      rw [hpinv]
      have t1 : Q.α / nR / 2 * r ^ 4 ≤ Q.α / 2 * nR * Z ^ 4 := by
        calc Q.α / nR / 2 * r ^ 4 ≤ Q.α / nR / 2 * (nR ^ 2 * Z ^ 4) := by gcongr
          _ = Q.α / 2 * nR * Z ^ 4 := by field_simp
      have t2 : G0 F.C₀ * r ^ 2 ≤ G0 F.C₀ * nR * Z ^ 4 := by
        calc G0 F.C₀ * r ^ 2 ≤ G0 F.C₀ * (nR * Z ^ 2) := by gcongr
          _ ≤ G0 F.C₀ * (nR * Z ^ 4) := by gcongr
          _ = G0 F.C₀ * nR * Z ^ 4 := by ring
      linarith
    refine hv_g.trans ?_
    rw [← integral_finsetSum _ fun c _ => hint c, ← integral_const_mul]
    exact integral_mono (integrable_finsetSum _ fun c _ => hint c) (hZ.const_mul _) hgc
  have hZ2 := Zk_ann PL PR F 2
    (hg4L.congr (Filter.Eventually.of_forall fun ξ => by simp only [g0sq]; ring))
    (hg4R.congr (Filter.Eventually.of_forall fun ς => by simp only [g0sq]; ring)) hs
  refine (lintegral_mono hpt1).trans ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have hprod : ∫⁻ w, (∫⁻ g, ENNReal.ofReal ((1 + ‖(F.m w).X (θs s g)‖ / Q.s) ^ 4) ∂γ) ∂(PW ι κ PL PR) =
      ∫⁻ p, ENNReal.ofReal ((1 + ‖(F.m p.1).X (θs s p.2)‖ / Q.s) ^ 4) ∂(PA ι κ PL PR N) :=
    (lintegral_prod _ hZ2.1.aestronglyMeasurable.aemeasurable.ennreal_ofReal).symm
  have hZnn : ∀ p : W × (Fin (N + 1) → ℝ), 0 ≤ (1 + ‖(F.m p.1).X (θs s p.2)‖ / Q.s) ^ 4 := fun _ =>
    pow_nonneg (add_nonneg zero_le_one (div_nonneg (norm_nonneg _) Q.s_pos.le)) 4
  rw [hprod, ← ofReal_integral_eq_lintegral_ofReal hZ2.1 (Filter.Eventually.of_forall hZnn),
    ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  calc (Q.α / 2 + G0 F.C₀) * nR * ∫ p, (1 + ‖(F.m p.1).X (θs s p.2)‖ / Q.s) ^ 4 ∂(PA ι κ PL PR N)
      ≤ (Q.α / 2 + G0 F.C₀) * nR * MZ PL PR F 2 := mul_le_mul_of_nonneg_left hZ2.2 (by positivity)
    _ = (Q.α / 2 + G0 F.C₀) * MZ PL PR F 2 * nR := by ring

/-- Smoothness of `(w, x) ↦ Ω_w(θ, x)` in `C¹`. -/
private lemma contDiff_Psi [Nonempty K] (F : IIDFam Q FL FR Λ N)
    {bL : EL → ℝ} {bR : ER → ℝ} {Cf : ℝ} (hfL : RowFC1 FL bL Cf) (hfR : RowFC1 FR bR Cf)
    (θ : Frozen.Par N) :
    ContDiff ℝ 1 (fun p : W × Sp => (F.m p.1).Ω (fsum (F.R p.1)) θ p.2) := by
  have hΨ_eq : (fun p : W × Sp => (F.m p.1).Ω (fsum (F.R p.1)) θ p.2) = fun p : W × Sp =>
      (∑ c, (θ.1 * θ.2.2 c) * (⟪F.m₀.M c p.2, p.2⟫ / 2)) +
      (∑ c, (θ.2.1 * θ.2.2 c) * ⟪F.m₀.nv c, p.2⟫) +
      (∑ i, FL.f (p.1.1 i) (rowL (Sum.inl i) p.2) + ∑ j, FR.f (p.1.2 j) (rowL (Sum.inr j) p.2)) +
      θ.2.1 ^ 2 * (⟪F.m₀.S0 p.2, p.2⟫ / 2) := funext fun p => by
    simp only [Frozen.Core.Ω, fsum, F.lin.hM p.1, F.lin.hnv p.1, F.lin.hS0 p.1,
      Fintype.sum_sum_type]
    congr 2; congr 1
    · exact Finset.sum_congr rfl fun i _ => congrFun ((F.RI p.1).hfL i) _
    · exact Finset.sum_congr rfl fun j _ => congrFun ((F.RI p.1).hfR j) _
  rw [hΨ_eq]
  have h1 : ContDiff ℝ 1 fun p : W × Sp => ∑ c, (θ.1 * θ.2.2 c) * (⟪F.m₀.M c p.2, p.2⟫ / 2) :=
    ContDiff.sum fun c _ => contDiff_const.mul
      ((((F.m₀.M c).contDiff.comp contDiff_snd).inner ℝ contDiff_snd).div_const 2)
  have h2 : ContDiff ℝ 1 fun p : W × Sp => ∑ c, (θ.2.1 * θ.2.2 c) * ⟪F.m₀.nv c, p.2⟫ :=
    ContDiff.sum fun c _ => contDiff_const.mul (contDiff_const.inner ℝ contDiff_snd)
  have h3L : ContDiff ℝ 1 fun p : W × Sp => ∑ i, FL.f (p.1.1 i) (rowL (Sum.inl i) p.2) :=
    ContDiff.sum fun i _ =>
      hfL.hC1.comp (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => EL) i).contDiff.comp
        (contDiff_fst.comp contDiff_fst)).prodMk
        ((rowL (ι := ι) (κ := κ) (K := K) (Sum.inl i)).contDiff.comp contDiff_snd))
  have h3R : ContDiff ℝ 1 fun p : W × Sp => ∑ j, FR.f (p.1.2 j) (rowL (Sum.inr j) p.2) :=
    ContDiff.sum fun j _ =>
      hfR.hC1.comp (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : κ => ER) j).contDiff.comp
        (contDiff_snd.comp contDiff_fst)).prodMk
        ((rowL (ι := ι) (κ := κ) (K := K) (Sum.inr j)).contDiff.comp contDiff_snd))
  have h4 : ContDiff ℝ 1 fun p : W × Sp => θ.2.1 ^ 2 * (⟪F.m₀.S0 p.2, p.2⟫ / 2) :=
    contDiff_const.mul (((F.m₀.S0.contDiff.comp contDiff_snd).inner ℝ contDiff_snd).div_const 2)
  exact ((h1.add h2).add (h3L.add h3R)).add h4

/-- Abstract directional derivative of `w ↦ Ψ(w, X(w))` along a coordinate inclusion `inc` when
`D_2 Ψ(w, X(w)) = 0` and `ξ ↦ Ψ(w + inc(ξ - ξ₀), x)` differs from `f_row(ξ)` by a constant. -/
private lemma fderiv_comp_inc {W' S' E' : Type*}
    [NormedAddCommGroup W'] [NormedSpace ℝ W']
    [NormedAddCommGroup S'] [NormedSpace ℝ S']
    [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {Ψ : W' × S' → ℝ} {X : W' → S'} (hΨ : ContDiff ℝ 1 Ψ) (hX : ContDiff ℝ 1 X)
    (w : W') (hH0 : HasFDerivAt (fun z => Ψ (w, z)) (0 : S' →L[ℝ] ℝ) (X w))
    (inc : E' →L[ℝ] W') (ξ₀ : E') (f_row : E' → ℝ) (hf : DifferentiableAt ℝ f_row ξ₀)
    (hdiff : ∀ ξ, Ψ (w + inc (ξ - ξ₀), X w) = f_row ξ + (Ψ (w, X w) - f_row ξ₀)) :
    fderiv ℝ (fun w' => Ψ (w', X w')) w ∘L inc = fderiv ℝ f_row ξ₀ := by
  ext u
  rw [ContinuousLinearMap.comp_apply]
  have hchain : fderiv ℝ (fun w' => Ψ (w', X w')) w (inc u) =
      fderiv ℝ (fun w' => Ψ (w', X w)) w (inc u) := by
    have := chain_deriv (hΨ.differentiable one_ne_zero (w, X w))
      ((hX.differentiable one_ne_zero) w).hasFDerivAt hH0 (inc u)
    simpa using this
  rw [hchain]
  have hΨw : DifferentiableAt ℝ (fun w' => Ψ (w', X w)) w :=
    (hΨ.comp (contDiff_id.prodMk contDiff_const)).differentiable one_ne_zero w
  have haff : HasFDerivAt (fun ξ => w + inc (ξ - ξ₀)) inc ξ₀ := by
    have := inc.hasFDerivAt.comp ξ₀ ((hasFDerivAt_id ξ₀).sub_const ξ₀)
    simpa using this.const_add w
  have h1 : HasFDerivAt (fun ξ => Ψ (w + inc (ξ - ξ₀), X w))
      ((fderiv ℝ (fun w' => Ψ (w', X w)) w).comp inc) ξ₀ := by
    have hΨw' : HasFDerivAt (fun w' => Ψ (w', X w)) (fderiv ℝ (fun w' => Ψ (w', X w)) w)
        (w + inc (ξ₀ - ξ₀)) := by
      simpa [sub_self, map_zero, add_zero] using hΨw.hasFDerivAt
    exact hΨw'.comp ξ₀ haff
  have h3 : HasFDerivAt (fun ξ => f_row ξ + (Ψ (w, X w) - f_row ξ₀)) (fderiv ℝ f_row ξ₀) ξ₀ :=
    hf.hasFDerivAt.add_const _
  rw [show (fun ξ => Ψ (w + inc (ξ - ξ₀), X w)) =
      fun ξ => f_row ξ + (Ψ (w, X w) - f_row ξ₀) from funext hdiff] at h1
  exact congrArg (fun L : E' →L[ℝ] ℝ => L u) (h1.unique h3)

private noncomputable def PsiVal (F : IIDFam Q FL FR Λ N) (θ : Frozen.Par N) (p : W × Sp) : ℝ :=
  (F.m p.1).Ω (fsum (F.R p.1)) θ p.2

private lemma PsiVal_eq (F : IIDFam Q FL FR Λ N) (θ : Frozen.Par N) (p : W × Sp) :
    PsiVal F θ p =
      (∑ c, (θ.1 * θ.2.2 c) * (⟪F.m₀.M c p.2, p.2⟫ / 2)) +
      (∑ c, (θ.2.1 * θ.2.2 c) * ⟪F.m₀.nv c, p.2⟫) +
      (∑ i, FL.f (p.1.1 i) (rowL (Sum.inl i) p.2) + ∑ j, FR.f (p.1.2 j) (rowL (Sum.inr j) p.2)) +
      θ.2.1 ^ 2 * (⟪F.m₀.S0 p.2, p.2⟫ / 2) := by
  simp only [PsiVal, Frozen.Core.Ω, fsum, F.lin.hM p.1, F.lin.hnv p.1, F.lin.hS0 p.1,
    Fintype.sum_sum_type]
  congr 2; congr 1
  · exact Finset.sum_congr rfl fun i _ => congrFun ((F.RI p.1).hfL i) _
  · exact Finset.sum_congr rfl fun j _ => congrFun ((F.RI p.1).hfR j) _

private lemma PsiVal_incL (F : IIDFam Q FL FR Λ N) (θ : Frozen.Par N) (w : W) (x : Sp)
    (i : ι) (ξ : EL) :
    PsiVal F θ (w + incL κ ER i (ξ - w.1 i), x) =
      FL.f ξ (rowL (Sum.inl i) x) + (PsiVal F θ (w, x) - FL.f (w.1 i) (rowL (Sum.inl i) x)) := by
  rw [PsiVal_eq, PsiVal_eq]
  have hR_same : (w + incL κ ER i (ξ - w.1 i)).2 = w.2 := by ext j; simp [incL]
  have hL_at : ∀ i', (w + incL κ ER i (ξ - w.1 i)).1 i' = if i' = i then ξ else w.1 i' := fun i' => by
    simp only [Prod.fst_add, Pi.add_apply, incL, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.inl_apply, ContinuousLinearMap.single_apply, Pi.single_apply]
    split_ifs with h
    · subst h; abel
    · simp
  simp_rw [hR_same, hL_at]
  have hsum_diff : ∑ i', FL.f (if i' = i then ξ else w.1 i') (rowL (Sum.inl i') x) =
      FL.f ξ (rowL (Sum.inl i) x) +
        (∑ i', FL.f (w.1 i') (rowL (Sum.inl i') x) - FL.f (w.1 i) (rowL (Sum.inl i) x)) := by
    have h0 : ∑ i', FL.f (if i' = i then ξ else w.1 i') (rowL (Sum.inl i') x) -
        ∑ i', FL.f (w.1 i') (rowL (Sum.inl i') x) =
        FL.f ξ (rowL (Sum.inl i) x) - FL.f (w.1 i) (rowL (Sum.inl i) x) := by
      rw [← Finset.sum_sub_distrib,
        Finset.sum_eq_single i (fun i' _ hi' => by simp [hi']) (by simp)]
      simp
    linarith
  rw [hsum_diff]; abel

private lemma PsiVal_incR (F : IIDFam Q FL FR Λ N) (θ : Frozen.Par N) (w : W) (x : Sp)
    (j : κ) (ς : ER) :
    PsiVal F θ (w + incR ι EL j (ς - w.2 j), x) =
      FR.f ς (rowL (Sum.inr j) x) + (PsiVal F θ (w, x) - FR.f (w.2 j) (rowL (Sum.inr j) x)) := by
  rw [PsiVal_eq, PsiVal_eq]
  have hL_same : (w + incR ι EL j (ς - w.2 j)).1 = w.1 := by ext i; simp [incR]
  have hR_at : ∀ j', (w + incR ι EL j (ς - w.2 j)).2 j' = if j' = j then ς else w.2 j' := fun j' => by
    simp only [Prod.snd_add, Pi.add_apply, incR, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.inr_apply, ContinuousLinearMap.single_apply, Pi.single_apply]
    split_ifs with h
    · subst h; abel
    · simp
  simp_rw [hL_same, hR_at]
  have hsum_diff : ∑ j', FR.f (if j' = j then ς else w.2 j') (rowL (Sum.inr j') x) =
      FR.f ς (rowL (Sum.inr j) x) +
        (∑ j', FR.f (w.2 j') (rowL (Sum.inr j') x) - FR.f (w.2 j) (rowL (Sum.inr j) x)) := by
    have h0 : ∑ j', FR.f (if j' = j then ς else w.2 j') (rowL (Sum.inr j') x) -
        ∑ j', FR.f (w.2 j') (rowL (Sum.inr j') x) =
        FR.f ς (rowL (Sum.inr j) x) - FR.f (w.2 j) (rowL (Sum.inr j) x) := by
      rw [← Finset.sum_sub_distrib,
        Finset.sum_eq_single j (fun j' _ hj' => by simp [hj']) (by simp)]
      simp
    linarith
  rw [hsum_diff]; abel

/-- Envelope-theorem row gradient bound for `w ↦ V(w, g)` at fixed `g`. -/
private lemma rowNormSq_V_le [Nonempty K] (F : IIDFam Q FL FR Λ N) {Cξ Cf : ℝ} (hCf : 0 ≤ Cf)
    (hL : RowC1 FL Cξ) (hR : RowC1 FR Cξ)
    {bL : EL → ℝ} {bR : ER → ℝ} (hfL : RowFC1 FL bL Cf) (hfR : RowFC1 FR bR Cf)
    (θ : Frozen.Par N) :
    ContDiff ℝ 1 (fun w : W => (F.m w).Ω (fsum (F.R w)) θ ((F.m w).X θ)) ∧
      ∀ w : W, rowNormSq (fderiv ℝ (fun w' : W => (F.m w').Ω (fsum (F.R w')) θ ((F.m w').X θ)) w) ≤
        2 * ∑ i, bL (w.1 i) ^ 2 + 2 * ∑ j, bR (w.2 j) ^ 2 + 2 * Cf ^ 2 * ‖(F.m w).X θ‖ ^ 2 := by
  have hD_eq : (fun w' : W => (F.m w').Ω (fsum (F.R w')) θ ((F.m w').X θ)) =
      fun w' => PsiVal F θ (w', (F.m w').X θ) := funext fun _ => rfl
  rw [hD_eq]
  have hΨC1 : ContDiff ℝ 1 (PsiVal F θ) := contDiff_Psi F hfL hfR θ
  have hXw := X_w_C1 F hL hR θ
  refine ⟨hΨC1.comp (contDiff_id.prodMk hXw), fun w => ?_⟩
  set x := (F.m w).X θ
  set D := fderiv ℝ (fun w' => PsiVal F θ (w', (F.m w').X θ)) w
  have hH0 : HasFDerivAt (fun z => PsiVal F θ (w, z)) (0 : Sp →L[ℝ] ℝ) x := by
    have hq : ∀ (T : Sp →L[ℝ] Sp), (∀ u v, ⟪T u, v⟫ = ⟪u, T v⟫) →
        HasFDerivAt (fun z => ⟪T z, z⟫ / 2) (innerSL ℝ (T x)) x := fun T hsym => by
      have h := ((T.hasFDerivAt (x := x)).inner ℝ (hasFDerivAt_id x)).mul_const (2⁻¹ : ℝ)
      have heq : (fun z => ⟪T z, z⟫ / 2) = fun z => ⟪T z, z⟫ * (2⁻¹ : ℝ) := funext fun z => div_eq_mul_inv _ _
      rw [heq, show innerSL ℝ (T x) =
          (2⁻¹ : ℝ) • (fderivInnerCLM ℝ (T x, id x) ∘L T.prod (ContinuousLinearMap.id ℝ Sp)) from by
        ext v; simp [fderivInnerCLM_apply]; rw [hsym v x, real_inner_comm v (T x)]; ring]
      exact h
    have h1 := HasFDerivAt.fun_sum (u := Finset.univ) fun c _ =>
      (hq ((F.m w).M c) ((F.m w).symM c)).const_mul (θ.1 * θ.2.2 c)
    have h2 := HasFDerivAt.fun_sum (u := Finset.univ) fun c _ =>
      ((hasFDerivAt_const ((F.m w).nv c) x).inner ℝ (hasFDerivAt_id x)).const_mul (θ.2.1 * θ.2.2 c)
    have h3 := hasFDerivAt_fsum (F.R w) x
    have h4 := (hq (F.m w).S0 (F.m w).symS).const_mul (θ.2.1 ^ 2)
    have htot := ((h1.add h2).add h3).add h4
    have hgrad : (F.m w).gradΩ θ x = 0 := ((F.m w).X_spec θ).1
    have hfun : (fun z => PsiVal F θ (w, z)) =
        (((fun a => ∑ c, θ.1 * θ.2.2 c * (⟪((F.m w).M c) a, a⟫ / 2)) +
          fun a => ∑ c, θ.2.1 * θ.2.2 c * ⟪(F.m w).nv c, id a⟫) +
          fsum (F.R w)) + fun y => θ.2.1 ^ 2 * (⟪(F.m w).S0 y, y⟫ / 2) := rfl
    rw [hfun, show (0 : Sp →L[ℝ] ℝ) =
        (∑ i, (θ.1 * θ.2.2 i) • innerSL ℝ (((F.m w).M i) x)) +
        (∑ i, (θ.2.1 * θ.2.2 i) • (fderivInnerCLM ℝ ((F.m w).nv i, id x) ∘L
          ContinuousLinearMap.prod 0 (ContinuousLinearMap.id ℝ Sp))) +
        innerSL ℝ ((F.m w).gf x) + θ.2.1 ^ 2 • innerSL ℝ ((F.m w).S0 x) from by
      ext v
      have hv := congrArg (fun u => ⟪u, v⟫) hgrad
      simp only [inner_zero_left, Frozen.Data.gradΩ, inner_add_left, sum_inner, inner_smul_left,
        RCLike.conj_to_real] at hv
      simp [fderivInnerCLM_apply]
      linarith]
    exact htot
  have hL_inc : ∀ i : ι, ‖D ∘L incL κ ER i‖ ≤ bL (w.1 i) + Cf * ‖rowL (Sum.inl i) x‖ := fun i => by
    have heq := fderiv_comp_inc hΨC1 hXw w hH0 (incL κ ER i) (w.1 i)
      (fun ξ => FL.f ξ (rowL (Sum.inl i) x))
      (((hfL.hC1.comp (contDiff_id.prodMk contDiff_const)).differentiable one_ne_zero) (w.1 i))
      (PsiVal_incL F θ w x i)
    rw [show D ∘L incL κ ER i = fderiv ℝ (fun ξ => FL.f ξ (rowL (Sum.inl i) x)) (w.1 i) from heq]
    exact hfL.hξ (w.1 i) (rowL (Sum.inl i) x)
  have hR_inc : ∀ j : κ, ‖D ∘L incR ι EL j‖ ≤ bR (w.2 j) + Cf * ‖rowL (Sum.inr j) x‖ := fun j => by
    have heq := fderiv_comp_inc hΨC1 hXw w hH0 (incR ι EL j) (w.2 j)
      (fun ς => FR.f ς (rowL (Sum.inr j) x))
      (((hfR.hC1.comp (contDiff_id.prodMk contDiff_const)).differentiable one_ne_zero) (w.2 j))
      (PsiVal_incR F θ w x j)
    rw [show D ∘L incR ι EL j = fderiv ℝ (fun ς => FR.f ς (rowL (Sum.inr j) x)) (w.2 j) from heq]
    exact hfR.hξ (w.2 j) (rowL (Sum.inr j) x)
  unfold rowNormSq
  have hsL : ∑ i, ‖D ∘L incL κ ER i‖ ^ 2 ≤
      2 * ∑ i, bL (w.1 i) ^ 2 + 2 * Cf ^ 2 * ∑ i, ‖rowL (Sum.inl i) x‖ ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    have h1 := pow_le_pow_left₀ (norm_nonneg _) (hL_inc i) 2
    nlinarith [sq_nonneg (bL (w.1 i) - Cf * ‖rowL (Sum.inl i) x‖)]
  have hsR : ∑ j, ‖D ∘L incR ι EL j‖ ^ 2 ≤
      2 * ∑ j, bR (w.2 j) ^ 2 + 2 * Cf ^ 2 * ∑ j, ‖rowL (Sum.inr j) x‖ ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    have h1 := pow_le_pow_left₀ (norm_nonneg _) (hR_inc j) 2
    nlinarith [sq_nonneg (bR (w.2 j) - Cf * ‖rowL (Sum.inr j) x‖)]
  have hnorm_sum : ∑ i, ‖rowL (Sum.inl i) x‖ ^ 2 + ∑ j, ‖rowL (Sum.inr j) x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [← Fintype.sum_sum_type (f := fun r : ι ⊕ κ => ‖rowL r x‖ ^ 2), sum_norm_rowL_sq x]
  refine (add_le_add hsL hsR).trans ?_
  have hfac : 2 * Cf ^ 2 * ∑ i, ‖rowL (Sum.inl i) x‖ ^ 2 + 2 * Cf ^ 2 * ∑ j, ‖rowL (Sum.inr j) x‖ ^ 2 =
      2 * Cf ^ 2 * ‖x‖ ^ 2 := by rw [← mul_add, hnorm_sum]
  linarith

/-- **`lem:var`, annealed variance of the value**: for Gaussian row inputs satisfying `RowC1` and
`RowFC1` (part of (A1)), `Var V(s) ≤ cVarV * n` for every `s ∈ [0,1]`, with `cVarV` independent of `n`. -/
theorem var_V_ann [Nonempty K] [Nonempty ι] [Nonempty κ]
    (PL : Measure EL) (PR : Measure ER) [IsGaussian PL] [IsGaussian PR]
    (F : IIDFam Q FL FR Λ N) {Cξ Cf : ℝ} (hCf : 0 ≤ Cf)
    (hL : RowC1 FL Cξ) (hR : RowC1 FR Cξ)
    {bL : EL → ℝ} {bR : ER → ℝ} (hbL : ∀ ξ, 0 ≤ bL ξ) (hbR : ∀ ς, 0 ≤ bR ς)
    (hfL : RowFC1 FL bL Cf) (hfR : RowFC1 FR bR Cf)
    (hbL2 : Integrable (fun ξ => bL ξ ^ 2) PL) (hbR2 : Integrable (fun ς => bR ς ^ 2) PR)
    (hVint : ∀ s ∈ Set.Icc (0:ℝ) 1,
      Integrable (fun p : W × (Fin (N + 1) → ℝ) =>
        (F.m p.1).Ω (fsum (F.R p.1)) (θs s p.2) ((F.m p.1).X (θs s p.2))) (PA ι κ PL PR N))
    {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) :
    evariance (fun p : W × (Fin (N + 1) → ℝ) =>
        (F.m p.1).Ω (fsum (F.R p.1)) (θs s p.2) ((F.m p.1).X (θs s p.2))) (PA ι κ PL PR N) ≤
      ENNReal.ofReal (cVarV PL PR F bL bR Cf * nR) := by
  have hn := nR_pos Q
  have hα := Q.hα
  have hG0 := G0_nonneg F.C₀
  have hrv : 0 ≤ rowVar PL + rowVar PR := add_nonneg (rowVar_nonneg _) (rowVar_nonneg _)
  set γ := gaussPi (N + 1)
  set V : W × (Fin (N + 1) → ℝ) → ℝ :=
    fun p => (F.m p.1).Ω (fsum (F.R p.1)) (θs s p.2) ((F.m p.1).X (θs s p.2))
  have hg4L : Integrable (fun ξ => ‖FL.g ξ 0‖ ^ 4) PL := by
    refine integrable_growth PL ((FL.hcont.comp (continuous_id.prodMk continuous_const)).norm.pow 4).aestronglyMeasurable
      (c := (‖FL.g 0 0‖ + Cξ) ^ 4) (m := 4) fun ξ => ?_
    rw [abs_of_nonneg (by positivity), ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hL.growth ξ) 4
  have hg4R : Integrable (fun ς => ‖FR.g ς 0‖ ^ 4) PR := by
    refine integrable_growth PR ((FR.hcont.comp (continuous_id.prodMk continuous_const)).norm.pow 4).aestronglyMeasurable
      (c := (‖FR.g 0 0‖ + Cξ) ^ 4) (m := 4) fun ς => ?_
    rw [abs_of_nonneg (by positivity), ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hR.growth ς) 4
  have hVc : Continuous V := F.continuous_value s
  have hVs : ∀ w, Integrable (fun g => V (w, g)) γ := fun w =>
    ((F.m w).pg_FV (Real.sqrt s) (Real.sqrt (1 - s)) (pg_fsum (F.R w))).integrable
      (hVc.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  have htot := evar_prod_le (PW ι κ PL PR) γ hVc.measurable (hVint s hs) hVs
  have hpart1 := evar_V_g_le PL PR F hg4L hg4R hs
  have hpart2 : ∫⁻ g, evariance (fun w => V (w, g)) (PW ι κ PL PR) ∂γ ≤
      ENNReal.ofReal (Real.pi ^ 2 / 4 * (rowVar PL + rowVar PR) *
        (2 * (∫ ξ, bL ξ ^ 2 ∂PL) + 2 * Q.α⁻¹ * (∫ ς, bR ς ^ 2 ∂PR) + 2 * Cf ^ 2 * MZ PL PR F 1) * nR) := by
    have hae_int : ∀ᵐ g ∂γ, Integrable (fun w => V (w, g)) (PW ι κ PL PR) :=
      (hVint s hs).prod_left_ae
    have hVw_le : ∀ᵐ g ∂γ, evariance (fun w => V (w, g)) (PW ι κ PL PR) ≤
        ENNReal.ofReal (Real.pi ^ 2 / 4 * (rowVar PL + rowVar PR)) *
          ∫⁻ w, ENNReal.ofReal (2 * ∑ i, bL (w.1 i) ^ 2 + 2 * ∑ j, bR (w.2 j) ^ 2 +
            2 * Cf ^ 2 * ‖(F.m w).X (θs s g)‖ ^ 2) ∂(PW ι κ PL PR) := by
      filter_upwards [hae_int] with g hVw_int
      obtain ⟨hVC1, hrow⟩ := rowNormSq_V_le F hCf hL hR hfL hfR (θs s g)
      exact (evar_le_double (PW ι κ PL PR) hVw_int).trans (row_poincare PL PR hVC1 hrow)
    have hg2L : Integrable (fun ξ => g0sq FL ξ ^ 1) PL := by
      have h1 := ((memLp_two_iff_integrable_sq (continuous_g0sq FL).aestronglyMeasurable).2
        (hg4L.congr (Filter.Eventually.of_forall fun ξ => by simp only [g0sq]; ring))).integrable one_le_two
      simpa only [pow_one] using h1
    have hg2R : Integrable (fun ς => g0sq FR ς ^ 1) PR := by
      have h1 := ((memLp_two_iff_integrable_sq (continuous_g0sq FR).aestronglyMeasurable).2
        (hg4R.congr (Filter.Eventually.of_forall fun ς => by simp only [g0sq]; ring))).integrable one_le_two
      simpa only [pow_one] using h1
    have hZ1 := Zk_ann PL PR F 1 hg2L hg2R hs
    have hX2_int : Integrable (fun p : W × (Fin (N + 1) → ℝ) => ‖(F.m p.1).X (θs s p.2)‖ ^ 2)
        (PA ι κ PL PR N) := by
      refine (hZ1.1.const_mul nR).mono' (((cont_XS F s).norm.pow 2).aestronglyMeasurable)
        (Filter.Eventually.of_forall fun p => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact (Z_facts Q ‖(F.m p.1).X (θs s p.2)‖ (norm_nonneg _)).2.1
    have hX2_le : ∫ p, ‖(F.m p.1).X (θs s p.2)‖ ^ 2 ∂(PA ι κ PL PR N) ≤ nR * MZ PL PR F 1 := by
      calc ∫ p, ‖(F.m p.1).X (θs s p.2)‖ ^ 2 ∂(PA ι κ PL PR N)
          ≤ ∫ p, nR * (1 + ‖(F.m p.1).X (θs s p.2)‖ / Q.s) ^ 2 ∂(PA ι κ PL PR N) :=
            integral_mono hX2_int (hZ1.1.const_mul nR) fun p =>
              (Z_facts Q ‖(F.m p.1).X (θs s p.2)‖ (norm_nonneg _)).2.1
        _ = nR * ∫ p, (1 + ‖(F.m p.1).X (θs s p.2)‖ / Q.s) ^ 2 ∂(PA ι κ PL PR N) :=
            integral_const_mul _ _
        _ ≤ nR * MZ PL PR F 1 := mul_le_mul_of_nonneg_left hZ1.2 hn.le
    have hbL_i : ∀ i : ι, Integrable (fun w : W => bL (w.1 i) ^ 2) (PW ι κ PL PR) := fun i =>
      ((measurePreserving_eval (fun _ : ι => PL) i).integrable_comp_of_integrable hbL2).comp_fst _
    have hbR_j : ∀ j : κ, Integrable (fun w : W => bR (w.2 j) ^ 2) (PW ι κ PL PR) := fun j =>
      ((measurePreserving_eval (fun _ : κ => PR) j).integrable_comp_of_integrable hbR2).comp_snd _
    have hbL_pw : Integrable (fun w : W => ∑ i : ι, bL (w.1 i) ^ 2) (PW ι κ PL PR) :=
      integrable_finsetSum _ fun i _ => hbL_i i
    have hbR_pw : Integrable (fun w : W => ∑ j : κ, bR (w.2 j) ^ 2) (PW ι κ PL PR) :=
      integrable_finsetSum _ fun j _ => hbR_j j
    have hbL_eq : ∫ w, (∑ i : ι, bL (w.1 i) ^ 2) ∂(PW ι κ PL PR) = nR * ∫ ξ, bL ξ ^ 2 ∂PL := by
      rw [integral_finsetSum _ fun i _ => hbL_i i]
      have hi : ∀ i : ι, ∫ w : W, bL (w.1 i) ^ 2 ∂(PW ι κ PL PR) = ∫ ξ, bL ξ ^ 2 ∂PL := fun i => by
        rw [PW, integral_fun_fst (f := fun ξ : ι → EL => bL (ξ i) ^ 2), probReal_univ, one_smul]
        have hmp := (measurePreserving_eval (fun _ : ι => PL) i).map_eq
        have him := integral_map (f := fun ξ : EL => bL ξ ^ 2) (measurable_pi_apply i).aemeasurable
          (by rw [hmp]; exact hbL2.aestronglyMeasurable)
        rw [hmp] at him; exact him.symm
      simp_rw [hi]; simp
    have hbR_eq : ∫ w, (∑ j : κ, bR (w.2 j) ^ 2) ∂(PW ι κ PL PR) = pR * ∫ ς, bR ς ^ 2 ∂PR := by
      rw [integral_finsetSum _ fun j _ => hbR_j j]
      have hj : ∀ j : κ, ∫ w : W, bR (w.2 j) ^ 2 ∂(PW ι κ PL PR) = ∫ ς, bR ς ^ 2 ∂PR := fun j => by
        rw [PW, integral_fun_snd (f := fun ς : κ → ER => bR (ς j) ^ 2), probReal_univ, one_smul]
        have hmp := (measurePreserving_eval (fun _ : κ => PR) j).map_eq
        have him := integral_map (f := fun ς : ER => bR ς ^ 2) (measurable_pi_apply j).aemeasurable
          (by rw [hmp]; exact hbR2.aestronglyMeasurable)
        rw [hmp] at him; exact him.symm
      simp_rw [hj]; simp
    set B : W × (Fin (N + 1) → ℝ) → ℝ := fun p =>
      2 * ∑ i, bL (p.1.1 i) ^ 2 + 2 * ∑ j, bR (p.1.2 j) ^ 2 + 2 * Cf ^ 2 * ‖(F.m p.1).X (θs s p.2)‖ ^ 2
    have hB_int : Integrable B (PA ι κ PL PR N) :=
      (((hbL_pw.const_mul 2).comp_fst γ).add ((hbR_pw.const_mul 2).comp_fst γ)).add (hX2_int.const_mul _)
    have hB_nn : ∀ p, 0 ≤ B p := fun p => by
      have : 0 ≤ ∑ i, bL (p.1.1 i) ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
      have : 0 ≤ ∑ j, bR (p.1.2 j) ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
      positivity
    refine (lintegral_mono_ae hVw_le).trans ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have hswap : ∫⁻ g, (∫⁻ w, ENNReal.ofReal (B (w, g)) ∂(PW ι κ PL PR)) ∂γ =
        ∫⁻ p, ENNReal.ofReal (B p) ∂(PA ι κ PL PR N) := by
      rw [lintegral_prod_symm _ hB_int.aestronglyMeasurable.aemeasurable.ennreal_ofReal]
    rw [hswap, ← ofReal_integral_eq_lintegral_ofReal hB_int (Filter.Eventually.of_forall hB_nn),
      ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have hB_le : ∫ p, B p ∂(PA ι κ PL PR N) ≤
        (2 * (∫ ξ, bL ξ ^ 2 ∂PL) + 2 * Q.α⁻¹ * (∫ ς, bR ς ^ 2 ∂PR) + 2 * Cf ^ 2 * MZ PL PR F 1) * nR := by
      have hB1 : Integrable (fun p : W × (Fin (N + 1) → ℝ) =>
          2 * ∑ i, bL (p.1.1 i) ^ 2 + 2 * ∑ j, bR (p.1.2 j) ^ 2) (PA ι κ PL PR N) :=
        ((hbL_pw.const_mul 2).comp_fst γ).add ((hbR_pw.const_mul 2).comp_fst γ)
      change ∫ p, ((2 * ∑ i, bL (p.1.1 i) ^ 2 + 2 * ∑ j, bR (p.1.2 j) ^ 2) +
          2 * Cf ^ 2 * ‖(F.m p.1).X (θs s p.2)‖ ^ 2) ∂(PA ι κ PL PR N) ≤ _
      rw [integral_add hB1 (hX2_int.const_mul _),
        integral_add ((hbL_pw.const_mul 2).comp_fst γ) ((hbR_pw.const_mul 2).comp_fst γ),
        PA, integral_fun_fst (f := fun w : W => 2 * ∑ i, bL (w.1 i) ^ 2),
        integral_fun_fst (f := fun w : W => 2 * ∑ j, bR (w.2 j) ^ 2),
        integral_const_mul, integral_const_mul, integral_const_mul,
        probReal_univ, one_smul, one_smul, hbL_eq, hbR_eq]
      have hp_eq : pR = Q.α⁻¹ * nR := by rw [Q.hnp]; field_simp [Q.hα.ne']
      rw [hp_eq]
      have := mul_le_mul_of_nonneg_left hX2_le (by positivity : 0 ≤ 2 * Cf ^ 2)
      linarith
    calc Real.pi ^ 2 / 4 * (rowVar PL + rowVar PR) * ∫ p, B p ∂(PA ι κ PL PR N)
        ≤ Real.pi ^ 2 / 4 * (rowVar PL + rowVar PR) *
            ((2 * (∫ ξ, bL ξ ^ 2 ∂PL) + 2 * Q.α⁻¹ * (∫ ς, bR ς ^ 2 ∂PR) + 2 * Cf ^ 2 * MZ PL PR F 1) * nR) :=
          mul_le_mul_of_nonneg_left hB_le (by positivity)
      _ = _ := by ring
  refine htot.trans ?_
  have h2 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by simp
  have hMZ_nn : ∀ k, 0 ≤ MZ PL PR F k := fun k => by
    unfold MZ RSk RSm
    have hc := cZ_nonneg F k
    have hL0 : 0 ≤ ∫ ξ, g0sq FL ξ ^ k ∂PL := integral_nonneg fun _ => pow_nonneg (g0sq_nonneg FL _) _
    have hR0 : 0 ≤ ∫ ς, g0sq FR ς ^ k ∂PR := integral_nonneg fun _ => pow_nonneg (g0sq_nonneg FR _) _
    positivity
  refine (add_le_add (mul_le_mul_right hpart1 2) (mul_le_mul_right hpart2 2)).trans ?_
  rw [h2, ← ENNReal.ofReal_mul zero_le_two, ← ENNReal.ofReal_mul zero_le_two,
    ← ENNReal.ofReal_add (by have := hMZ_nn 2; positivity)
      (by
        have : 0 ≤ ∫ ξ, bL ξ ^ 2 ∂PL := integral_nonneg fun _ => sq_nonneg _
        have : 0 ≤ ∫ ς, bR ς ^ 2 ∂PR := integral_nonneg fun _ => sq_nonneg _
        have := hMZ_nn 1; positivity)]
  apply ENNReal.ofReal_le_ofReal
  unfold cVarV; ring_nf; rfl

end VarVAnn

end FrozenCGMT.Annealed
