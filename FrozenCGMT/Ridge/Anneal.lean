/-
**Annealed convergence of the order parameters, for every `s ∈ [0,1]`.**

`thm:main` is quenched in the row inputs `w` (on the event `good0`). Here the bad event is integrated out
(`anneal_bound`): `|E_g ent_i(s)| ≤ C(1 + n⁻¹Σ_r ‖∇f_r(0)‖²)` for every `w` (`abs_int_ent_le`), and
`1_B y ≤ δ y² + 1_B/δ` row by row, so fourth moments of `∇f(0)` are enough. Result (`annealed_tendsto`):
`E_w E_g ent_i(s) → target_i` along every sequence of sizes with the same scalars.
-/
import FrozenCGMT.Ridge.MP

open MeasureTheory RealInnerProductSpace Matrix Finset FrozenCGMT.Bridge FrozenCGMT.Gauss WithLp Filter Topology
  ProbabilityTheory
open scoped NNReal ENNReal

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxSynthPendingDepth 3

namespace FrozenCGMT.Ridge

/-- **Integrating out a bad event.** -/
lemma anneal_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {e h4 : Ω → ℝ}
    {T c C k δ : ℝ} (hc : 0 ≤ c) (hC : 0 ≤ C) (hδ : 0 < δ) (hk : 0 ≤ k) (he : Integrable e P)
    (h4i : Integrable h4 P) (h40 : ∀ ω, 0 ≤ h4 ω) {B : Set Ω} (hB : MeasurableSet B)
    (hgood : ∀ ω ∉ B, |e ω - T| ≤ c) (hbad : ∀ ω, |e ω - T| ≤ C * (1 + (δ * h4 ω + k / δ))) :
    |∫ ω, e ω ∂P - T| ≤ c + C * (1 + k / δ) * P.real B + C * δ * ∫ ω, h4 ω ∂P := by
  have hpt : ∀ ω, |e ω - T| ≤ c + C * (1 + k / δ) * B.indicator (fun _ => (1:ℝ)) ω + C * δ * h4 ω := fun ω => by
    have h0 := mul_nonneg (mul_nonneg hC hδ.le) (h40 ω)
    by_cases hω : ω ∈ B
    · rw [Set.indicator_of_mem hω]
      have := hbad ω
      linarith
    · rw [Set.indicator_of_notMem hω]
      have := hgood ω hω
      linarith
  have hi1 : Integrable (B.indicator fun _ => (1:ℝ)) P := (integrable_const 1).indicator hB
  have hi : Integrable (fun ω => c + C * (1 + k / δ) * B.indicator (fun _ => (1:ℝ)) ω + C * δ * h4 ω) P :=
    ((integrable_const c).add (hi1.const_mul _)).add (h4i.const_mul _)
  have e1 : ∫ ω, e ω ∂P - T = ∫ ω, (e ω - T) ∂P := by
    rw [integral_sub he (integrable_const T), integral_const, probReal_univ, one_smul]
  rw [e1]
  refine (abs_integral_le_integral_abs).trans ((integral_mono (he.sub (integrable_const T)).abs hi hpt).trans
    (le_of_eq ?_))
  have hi2 : Integrable (fun ω => c + C * (1 + k / δ) * B.indicator (fun _ => (1:ℝ)) ω) P :=
    (integrable_const c).add (hi1.const_mul _)
  rw [integral_add hi2 (h4i.const_mul _),
    integral_add (integrable_const c) (hi1.const_mul _), integral_const_mul, integral_const_mul, integral_const,
    probReal_univ, one_smul, integral_indicator_const _ hB, smul_eq_mul, mul_one]

/-! ### The bound for every row input -/

section Bound

variable {ι κ K : Type*} [Fintype ι] [Fintype κ] [Fintype K] [DecidableEq ι] [DecidableEq κ] [DecidableEq K]
  {N : ℕ} {Λ : Type*} [Fintype Λ]

local notation "Sp" => EuclideanSpace ℝ ((ι ⊕ κ) × K)
local notation "nR" => (Fintype.card ι : ℝ)

/-- `E ‖Σ_c g_c v_c‖² = Σ_c ‖v_c‖²`. -/
lemma int_linL_sq (v : Fin (N + 1) → Sp) :
    Integrable (fun g => ‖linL v g‖ ^ 2) (gaussPi (N + 1)) ∧
      ∫ g, ‖linL v g‖ ^ 2 ∂(gaussPi (N + 1)) = Tv v := by
  have hprod : ∀ c d : Fin (N + 1), Integrable (fun g : Fin (N + 1) → ℝ => g c * g d) (gaussPi (N + 1)) ∧
      ∫ g, g c * g d ∂(gaussPi (N + 1)) = if c = d then 1 else 0 := fun c d => by
    have hL : ∀ c, MemLp (fun g : Fin (N + 1) → ℝ => g c) 2 (gaussPi (N + 1)) := fun c =>
      (memLp_id_gaussianReal (μ := 0) (v := 1) 2).comp_measurePreserving
        (measurePreserving_eval (fun _ : Fin (N + 1) => gaussianReal 0 1) c)
    refine ⟨(hL c).integrable_mul (hL d), ?_⟩
    by_cases h : c = d
    · subst h; simp only [ite_true]
      rw [← integral_coord_sq c]; simp only [sq]
    · rw [ite_eq_right h]
      have hind : IndepFun (fun g : Fin (N + 1) → ℝ => g c) (fun g => g d) (gaussPi (N + 1)) :=
        (iIndepFun_pi (μ := fun _ : Fin (N + 1) => gaussianReal 0 1) (X := fun _ x => x)
          fun _ => aemeasurable_id).indepFun h
      have h0 : ∀ c : Fin (N + 1), ∫ g, g c ∂(gaussPi (N + 1)) = 0 := fun c => by
        have hmp := measurePreserving_eval (fun _ : Fin (N + 1) => gaussianReal 0 1) c
        have := integral_map (μ := gaussPi (N + 1)) hmp.measurable.aemeasurable (f := fun t : ℝ => t)
          aestronglyMeasurable_id
        rw [hmp.map_eq, integral_id_gaussianReal] at this
        exact this.symm
      rw [hind.integral_fun_mul_eq_mul_integral (hL c).aestronglyMeasurable (hL d).aestronglyMeasurable, h0, zero_mul]
  have e : ∀ g, ‖linL v g‖ ^ 2 = ∑ c, ∑ d, ⟪v c, v d⟫ * (g c * g d) := fun g => by
    rw [← real_inner_self_eq_norm_sq, linL_apply, sum_inner]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [inner_sum]
    exact Finset.sum_congr rfl fun d _ => by rw [real_inner_smul_left, real_inner_smul_right]; ring
  simp only [e]
  refine ⟨integrable_finsetSum _ fun c _ => integrable_finsetSum _ fun d _ => (hprod c d).1.const_mul _, ?_⟩
  rw [integral_finsetSum _ fun c _ => integrable_finsetSum _ fun d _ => (hprod c d).1.const_mul _]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [integral_finsetSum _ fun d _ => (hprod c d).1.const_mul _]
  simp only [integral_const_mul, (hprod _ _).2]
  simp

/-- The Gram sum over one side of the rows. -/
lemma side_le {τ : Type*} [Fintype τ] (z : Sp) (a b : K) (f : τ → ι ⊕ κ) (hf : Function.Injective f) :
    |∑ t, ofLp z (f t, a) * ofLp z (f t, b)| ≤ ‖z‖ ^ 2 := by
  have hr : ‖z‖ ^ 2 = ∑ r, ‖rowL r z‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun r _ => by rw [EuclideanSpace.norm_sq_eq]; rfl
  rw [hr]
  calc |∑ t, ofLp z (f t, a) * ofLp z (f t, b)|
      ≤ ∑ t, |ofLp z (f t, a) * ofLp z (f t, b)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ t, ‖rowL (f t) z‖ ^ 2 := Finset.sum_le_sum fun t _ => by
        rw [abs_mul, sq]
        exact mul_le_mul (PiLp.norm_apply_le (rowL (f t) z) a) (PiLp.norm_apply_le (rowL (f t) z) b)
          (abs_nonneg _) (norm_nonneg _)
    _ = ∑ r ∈ univ.map ⟨f, hf⟩, ‖rowL r z‖ ^ 2 := by rw [Finset.sum_map]; rfl
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _

/-- The order parameters are bounded by the *normalised* `‖x‖²`. -/
lemma abs_ent_le' {m : Frozen.Model Sp N} (Q : Est.Consts ι κ) (i : Fin 4 × K × K) (θ : Frozen.Par N) :
    |ent m i θ| ≤ (1 + Q.α) * (nR⁻¹ * ‖m.X θ‖ ^ 2) + m.μ⁻¹ := by
  obtain ⟨j, a, b⟩ := i
  have hn : 0 < nR := nR_pos Q
  have hp : 0 < (Fintype.card κ : ℝ) := pR_pos Q
  have hα := Q.hα
  have hG : Est.OpLe (Gm m θ) m.μ⁻¹ := opLe_mat (m.norm_HiX_le θ)
  have hc : 0 ≤ m.μ⁻¹ := inv_nonneg.2 m.hμ.le
  have hy : 0 ≤ nR⁻¹ * ‖m.X θ‖ ^ 2 := by positivity
  have hαy := mul_nonneg hα.le hy
  fin_cases j
  · show |nR⁻¹ * ∑ i, ofLp (m.X θ) (Sum.inl i, a) * ofLp (m.X θ) (Sum.inl i, b)| ≤ _
    rw [abs_mul, abs_of_pos (inv_pos.2 hn)]
    have := mul_le_mul_of_nonneg_left (side_le (m.X θ) a b Sum.inl Sum.inl_injective) (inv_pos.2 hn).le
    linarith
  · show |(Fintype.card κ : ℝ)⁻¹ * ∑ i, ofLp (m.X θ) (Sum.inr i, a) * ofLp (m.X θ) (Sum.inr i, b)| ≤ _
    rw [abs_mul, abs_of_pos (inv_pos.2 hp)]
    have := mul_le_mul_of_nonneg_left (side_le (m.X θ) a b Sum.inr Sum.inr_injective) (inv_pos.2 hp).le
    have e : (Fintype.card κ : ℝ)⁻¹ = Q.α * nR⁻¹ := by rw [Q.hnp]; field_simp
    rw [e] at this ⊢
    linarith [mul_assoc Q.α nR⁻¹ (‖m.X θ‖ ^ 2)]
  · have h := abs_χL_le hc hG a b
    show |Est.χL (Gm m θ) a b| ≤ _
    nlinarith
  · have h := abs_χR_le hc hG a b
    show |Est.χR (Gm m θ) a b| ≤ _
    nlinarith

/-- The constant of `abs_int_ent_le`. -/
noncomputable def Kent (μ α t₀ : ℝ) : ℝ := (1 + α) * (2 / μ ^ 2 * (t₀ + 1)) + μ⁻¹

lemma Kent_nonneg {μ α t₀ : ℝ} (hμ : 0 < μ) (hα : 0 < α) (ht : 0 ≤ t₀) : 0 ≤ Kent μ α t₀ := by
  unfold Kent; positivity

/-- **For every row input**: `|E_g ent_i(s)| ≤ C (1 + n⁻¹‖∇f(0)‖²)`. -/
theorem abs_int_ent_le {m : Frozen.Model Sp N} (C : Coords m Λ) (Q : Est.Consts ι κ) {s : ℝ}
    (hs : s ∈ Set.Icc (0:ℝ) 1) (i : Fin 4 × K × K) (ht : 0 ≤ trace C.QR + trace C.QL) :
    |∫ g, ent m i (Frozen.Core.thS s g) ∂(gaussPi (N + 1))| ≤
      Kent m.μ Q.α (trace C.QR + trace C.QL) * (1 + nR⁻¹ * ‖m.gf 0‖ ^ 2) := by
  have hn : 0 < nR := nR_pos Q
  have hα := Q.hα
  have hμ := m.hμ
  set t₀ := trace C.QR + trace C.QL
  obtain ⟨hi, hI⟩ := int_linL_sq (N := N) m.nv
  rw [Tv_eq C (Q := Q)] at hI
  have hb : |√(1 - s)| ≤ 1 := by
    rw [abs_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_le_one]; linarith [hs.1]
  have hpt : ∀ g, |ent m i (Frozen.Core.thS s g)| ≤
      (1 + Q.α) * (2 / m.μ ^ 2 * (nR⁻¹ * ‖linL m.nv g‖ ^ 2 + nR⁻¹ * ‖m.gf 0‖ ^ 2)) + m.μ⁻¹ := fun g => by
    refine (abs_ent_le' Q i _).trans ?_
    have hx := m.norm_X_le_psi (Frozen.Core.thS s g)
    have hx' : ‖m.X (Frozen.Core.thS s g)‖ ≤ (‖linL m.nv g‖ + ‖m.gf 0‖) / m.μ := by
      refine hx.trans (div_le_div_of_nonneg_right ?_ hμ.le)
      have := mul_le_mul_of_nonneg_right hb (norm_nonneg (linL m.nv g))
      simp only [Frozen.Core.thS, Frozen.Core.th]
      linarith
    have hsq : ‖m.X (Frozen.Core.thS s g)‖ ^ 2 ≤ 2 / m.μ ^ 2 * (‖linL m.nv g‖ ^ 2 + ‖m.gf 0‖ ^ 2) := by
      refine (pow_le_pow_left₀ (norm_nonneg _) hx' 2).trans ?_
      rw [div_pow, div_mul_eq_mul_div]
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      nlinarith [sq_nonneg (‖linL m.nv g‖ - ‖m.gf 0‖)]
    have h1 := mul_le_mul_of_nonneg_left hsq (inv_pos.2 hn).le
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0:ℝ) ≤ 1 + Q.α)
    refine add_le_add (h2.trans (le_of_eq ?_)) le_rfl
    ring
  have hi2 : Integrable (fun g => (1 + Q.α) * (2 / m.μ ^ 2 *
      (nR⁻¹ * ‖linL m.nv g‖ ^ 2 + nR⁻¹ * ‖m.gf 0‖ ^ 2)) + m.μ⁻¹) (gaussPi (N + 1)) :=
    ((((hi.const_mul _).add (integrable_const _)).const_mul _).const_mul _).add (integrable_const _)
  refine abs_integral_le_integral_abs.trans ((integral_mono (int_ent s i).abs hi2 hpt).trans ?_)
  have hi3 : Integrable (fun g => (1 + Q.α) * (2 / m.μ ^ 2 *
      (nR⁻¹ * ‖linL m.nv g‖ ^ 2 + nR⁻¹ * ‖m.gf 0‖ ^ 2))) (gaussPi (N + 1)) :=
    (((hi.const_mul _).add (integrable_const _)).const_mul _).const_mul _
  rw [integral_add hi3 (integrable_const _),
    integral_const_mul, integral_const_mul, integral_add (hi.const_mul _) (integrable_const _),
    integral_const_mul, hI, integral_const, integral_const, probReal_univ, one_smul, one_smul,
    ← mul_assoc nR⁻¹ nR, inv_mul_cancel₀ hn.ne', one_mul, Kent]
  set y := nR⁻¹ * ‖m.gf 0‖ ^ 2
  have hy : 0 ≤ y := by positivity
  have hA : 0 ≤ (1 + Q.α) * (2 / m.μ ^ 2) := by positivity
  have hi' : 0 ≤ m.μ⁻¹ := by positivity
  nlinarith [mul_nonneg hA (mul_nonneg ht hy), mul_nonneg hi' hy]

end Bound

/-! ### The annealed limit -/

section Seq

variable {ι κ K : Type*} [Fintype ι] [Fintype κ] [Fintype K] [DecidableEq ι] [DecidableEq κ] [DecidableEq K]
  [Nonempty K] {ΞL ΞR : Type*} [TopologicalSpace ΞL] [TopologicalSpace ΞR] [MeasurableSpace ΞL]
  [MeasurableSpace ΞR] [OpensMeasurableSpace ΞL] [OpensMeasurableSpace ΞR]
  [SecondCountableTopology ΞL] [SecondCountableTopology ΞR]
  {FL : RowSide ΞL K} {FR : RowSide ΞR K} {PL : Measure ΞL} {PR : Measure ΞR} {Q : Est.Consts ι κ}

/-- Integrals of a function of one `L`-row input. -/
lemma row_int_L {a b : Type*} [Fintype a] [Fintype b] [IsProbabilityMeasure PL] [IsProbabilityMeasure PR]
    {f : ΞL → ℝ} (hf : Integrable f PL) (i : a) :
    Integrable (fun w : (a → ΞL) × (b → ΞR) => f (w.1 i))
      ((Measure.pi fun _ : a => PL).prod (Measure.pi fun _ : b => PR)) ∧
    ∫ w, f (w.1 i) ∂((Measure.pi fun _ : a => PL).prod (Measure.pi fun _ : b => PR)) = ∫ ξ, f ξ ∂PL := by
  have hmp : MeasurePreserving (fun w : (a → ΞL) × (b → ΞR) => w.1 i)
      ((Measure.pi fun _ : a => PL).prod (Measure.pi fun _ : b => PR)) PL :=
    (measurePreserving_eval (fun _ : a => PL) i).comp measurePreserving_fst
  refine ⟨hmp.integrable_comp_of_integrable hf, ?_⟩
  have h := integral_map hmp.measurable.aemeasurable (f := f) (by rw [hmp.map_eq]; exact hf.aestronglyMeasurable)
  rw [hmp.map_eq] at h
  exact h.symm

/-- Integrals of a function of one `R`-row input. -/
lemma row_int_R {a b : Type*} [Fintype a] [Fintype b] [IsProbabilityMeasure PL] [IsProbabilityMeasure PR]
    {f : ΞR → ℝ} (hf : Integrable f PR) (j : b) :
    Integrable (fun w : (a → ΞL) × (b → ΞR) => f (w.2 j))
      ((Measure.pi fun _ : a => PL).prod (Measure.pi fun _ : b => PR)) ∧
    ∫ w, f (w.2 j) ∂((Measure.pi fun _ : a => PL).prod (Measure.pi fun _ : b => PR)) = ∫ ς, f ς ∂PR := by
  have hmp : MeasurePreserving (fun w : (a → ΞL) × (b → ΞR) => w.2 j)
      ((Measure.pi fun _ : a => PL).prod (Measure.pi fun _ : b => PR)) PR :=
    (measurePreserving_eval (fun _ : b => PR) j).comp measurePreserving_snd
  refine ⟨hmp.integrable_comp_of_integrable hf, ?_⟩
  have h := integral_map hmp.measurable.aemeasurable (f := f) (by rw [hmp.map_eq]; exact hf.aestronglyMeasurable)
  rw [hmp.map_eq] at h
  exact h.symm

/-- `y ≤ δy² + 1/δ`. -/
lemma le_trunc {y δ : ℝ} (hδ : 0 < δ) : y ≤ δ * y ^ 2 + 1 / δ := by
  have h : 0 ≤ δ * (y - 1 / (2 * δ)) ^ 2 := by positivity
  have e : δ * (y - 1 / (2 * δ)) ^ 2 = δ * y ^ 2 - y + 1 / (4 * δ) := by field_simp; ring
  have h2 : 1 / (4 * δ) ≤ 1 / δ := one_div_le_one_div_of_le hδ (by linarith)
  linarith

/-- `‖∇f(0)‖²` in rows. -/
lemma gf0_sq (Sol : PopSol Q FL FR PL PR) (H : PopHyp Q FL FR PL PR) (ξ : ι → ΞL) (ς : κ → ΞR) :
    ‖(Sol.mdl H ξ ς).gf 0‖ ^ 2 = ∑ i, ‖FL.g (ξ i) 0‖ ^ 2 + ∑ j, ‖FR.g (ς j) 0‖ ^ 2 := by
  have e : (Sol.mdl H ξ ς).gf 0 = ∑ r, embL r ((Sol.rsp H ξ ς).gr r 0) := by
    rw [(Sol.rsp H ξ ς).hgf 0]; simp
  rw [e, norm_sum_embL_sq, Fintype.sum_sum_type]
  rfl

/-- The average of the fourth powers of `‖∇f_r(0)‖`. -/
noncomputable def h4 (FL : RowSide ΞL K) (FR : RowSide ΞR K) (w : (ι → ΞL) × (κ → ΞR)) : ℝ :=
  (Fintype.card ι : ℝ)⁻¹ * (∑ i, ‖FL.g (w.1 i) 0‖ ^ 4 + ∑ j, ‖FR.g (w.2 j) 0‖ ^ 4)

lemma h4_nonneg (w : (ι → ΞL) × (κ → ΞR)) : 0 ≤ h4 FL FR w := by unfold h4; positivity

lemma card_ratio (Q : Est.Consts ι κ) : (Fintype.card ι : ℝ)⁻¹ * Fintype.card κ = Q.α⁻¹ := by
  have := pR_pos Q
  have := Q.hα
  rw [Q.hnp]; field_simp

lemma h4_int [IsProbabilityMeasure PL] [IsProbabilityMeasure PR] (Q : Est.Consts ι κ)
    (hg4L : Integrable (fun ξ => ‖FL.g ξ 0‖ ^ 4) PL) (hg4R : Integrable (fun ς => ‖FR.g ς 0‖ ^ 4) PR) :
    Integrable (h4 (ι := ι) (κ := κ) FL FR) ((Measure.pi fun _ : ι => PL).prod (Measure.pi fun _ : κ => PR)) ∧
    ∫ w, h4 (ι := ι) (κ := κ) FL FR w ∂((Measure.pi fun _ : ι => PL).prod (Measure.pi fun _ : κ => PR)) =
      (∫ ξ, ‖FL.g ξ 0‖ ^ 4 ∂PL) + Q.α⁻¹ * ∫ ς, ‖FR.g ς 0‖ ^ 4 ∂PR := by
  have hnpos : 0 < (Fintype.card ι : ℝ) := nR_pos Q
  have hL := fun i : ι => row_int_L (b := κ) (PR := PR) hg4L i
  have hR := fun j : κ => row_int_R (a := ι) (PL := PL) hg4R j
  have sL := integrable_finsetSum univ fun i _ => (hL i).1
  have sR := integrable_finsetSum univ fun j _ => (hR j).1
  refine ⟨(sL.add sR).const_mul _, ?_⟩
  simp only [h4]
  rw [integral_const_mul, integral_add sL sR, integral_finsetSum _ fun i _ => (hL i).1,
    integral_finsetSum _ fun j _ => (hR j).1]
  simp only [(hL _).2, (hR _).2, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [mul_add, ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hnpos.ne', card_ratio Q, one_mul]

/-- `n⁻¹‖∇f(0)‖² ≤ δ h₄ + (1 + α⁻¹)/δ`. -/
lemma gf0_trunc (Sol : PopSol Q FL FR PL PR) (H : PopHyp Q FL FR PL PR) (w : (ι → ΞL) × (κ → ΞR)) {δ : ℝ}
    (hδ : 0 < δ) :
    (Fintype.card ι : ℝ)⁻¹ * ‖(Sol.mdl H w.1 w.2).gf 0‖ ^ 2 ≤ δ * h4 FL FR w + (1 + Q.α⁻¹) / δ := by
  have hnpos : 0 < (Fintype.card ι : ℝ) := nR_pos Q
  rw [gf0_sq]
  have hl : ∑ i, ‖FL.g (w.1 i) 0‖ ^ 2 ≤ δ * ∑ i, ‖FL.g (w.1 i) 0‖ ^ 4 + Fintype.card ι * (1 / δ) := by
    rw [Finset.mul_sum, ← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ => (le_trunc hδ).trans (le_of_eq (by rw [← pow_mul]))
  have hr : ∑ j, ‖FR.g (w.2 j) 0‖ ^ 2 ≤ δ * ∑ j, ‖FR.g (w.2 j) 0‖ ^ 4 + Fintype.card κ * (1 / δ) := by
    rw [Finset.mul_sum, ← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ => (le_trunc hδ).trans (le_of_eq (by rw [← pow_mul]))
  refine (mul_le_mul_of_nonneg_left (add_le_add hl hr) (inv_pos.2 hnpos).le).trans (le_of_eq ?_)
  have e4 : (Fintype.card ι : ℝ)⁻¹ * Fintype.card ι = 1 := inv_mul_cancel₀ hnpos.ne'
  simp only [h4]
  linear_combination (1 / δ) * e4 + (1 / δ) * card_ratio Q

/-- The conditional mean of an order parameter given the row inputs. -/
noncomputable def cm (Sol : PopSol Q FL FR PL PR) (H : PopHyp Q FL FR PL PR) (i : Fin 4 × K × K) (s : ℝ)
    (w : (ι → ΞL) × (κ → ΞR)) : ℝ :=
  ∫ g, ent (Sol.mdl H w.1 w.2) i (Frozen.Core.thS s g) ∂(gaussPi (NC ι κ K + 1))

/-- `C = Kent + |target|`. -/
noncomputable def Can (Sol : PopSol Q FL FR PL PR) (i : Fin 4 × K × K) : ℝ :=
  Kent Q.μ Q.α (trace Sol.QR + trace Sol.QL) + |Sol.target i|

lemma t0_nonneg (Sol : PopSol Q FL FR PL PR) : 0 ≤ trace Sol.QR + trace Sol.QL :=
  add_nonneg Sol.hQR.trace_nonneg Sol.hQL.trace_nonneg

lemma Can_nonneg (Sol : PopSol Q FL FR PL PR) (i : Fin 4 × K × K) : 0 ≤ Can Sol i :=
  add_nonneg (Kent_nonneg Q.hμ Q.hα (t0_nonneg Sol)) (abs_nonneg _)

lemma abs_cm_le (Sol : PopSol Q FL FR PL PR) (H : PopHyp Q FL FR PL PR) (i : Fin 4 × K × K) {s : ℝ}
    (hs : s ∈ Set.Icc (0:ℝ) 1) (w : (ι → ΞL) × (κ → ΞR)) {δ : ℝ} (hδ : 0 < δ) :
    |cm Sol H i s w| ≤ Kent Q.μ Q.α (trace Sol.QR + trace Sol.QL) *
      (1 + (δ * h4 FL FR w + (1 + Q.α⁻¹) / δ)) := by
  have h := abs_int_ent_le (Sol.crd H w.1 w.2) Q hs i (t0_nonneg Sol)
  exact h.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl (gf0_trunc Sol H w hδ))
    (Kent_nonneg Q.hμ Q.hα (t0_nonneg Sol)))

/-- **The annealed bound at one size**, for every `s ∈ [0,1]`. -/
theorem annealed_bound [Nonempty ι] [Nonempty κ] (Sol : PopSol Q FL FR PL PR) (H : PopHyp Q FL FR PL PR)
    (hg4L : Integrable (fun ξ => ‖FL.g ξ 0‖ ^ 4) PL) (hg4R : Integrable (fun ς => ‖FR.g ς 0‖ ^ 4) PR)
    (w₀ : (ι → ΞL) × (κ → ΞR)) (i : Fin 4 × K × K) {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) {δ R ε : ℝ}
    (hδ : 0 < δ) (hR : 0 < R) (hε : 0 ≤ ε) (herr : err0 (Sol.family H w₀) PL PR R R R ≤ ENNReal.ofReal ε) :
    |∫ w, cm Sol H i s w ∂((Measure.pi fun _ : ι => PL).prod (Measure.pi fun _ : κ => PR)) - Sol.target i| ≤
      Q.s⁻¹ * |Ebof (Sol.family H w₀) R R R - 1| + Can Sol i * (1 + (1 + Q.α⁻¹) / δ) * ε +
        Can Sol i * δ * ((∫ ξ, ‖FL.g ξ 0‖ ^ 4 ∂PL) + Q.α⁻¹ * ∫ ς, ‖FR.g ς 0‖ ^ 4 ∂PR) := by
  have := H.probL; have := H.probR
  have hα := Q.hα
  have hsn : 0 ≤ Q.s⁻¹ := inv_nonneg.2 (Real.sqrt_nonneg _)
  obtain ⟨h4i, h4I⟩ := h4_int (PL := PL) (PR := PR) Q hg4L hg4R
  have hcont : Continuous fun p : ((ι → ΞL) × (κ → ΞR)) × (Fin (NC ι κ K + 1) → ℝ) =>
      ent ((Sol.family H w₀).m p.1) i (Frozen.Core.thS s p.2) := by
    have h1 : Continuous fun p : ((ι → ΞL) × (κ → ΞR)) × (Fin (NC ι κ K + 1) → ℝ) =>
        (p.1, (Frozen.Core.thS s p.2 : Frozen.Par (NC ι κ K))) :=
      continuous_fst.prodMk ((continuous_thS s).comp continuous_snd)
    have h2 := ((Sol.family H w₀).continuous_ent i).comp h1
    exact h2
  have hem : AEStronglyMeasurable (cm Sol H i s)
      ((Measure.pi fun _ : ι => PL).prod (Measure.pi fun _ : κ => PR)) :=
    (hcont.stronglyMeasurable.integral_prod_right (ν := gaussPi (NC ι κ K + 1))).aestronglyMeasurable
  have hei : Integrable (cm Sol H i s) ((Measure.pi fun _ : ι => PL).prod (Measure.pi fun _ : κ => PR)) :=
    Integrable.mono' (((integrable_const 1).add ((h4i.const_mul δ).add (integrable_const _))).const_mul _) hem
      (Eventually.of_forall fun w => abs_cm_le Sol H i hs w hδ)
  have hbad : ∀ w, |cm Sol H i s w - Sol.target i| ≤
      Can Sol i * (1 + (δ * h4 FL FR w + (1 + Q.α⁻¹) / δ)) := fun w => by
    have h0 := h4_nonneg (FL := FL) (FR := FR) w
    have h1 : 0 ≤ δ * h4 FL FR w + (1 + Q.α⁻¹) / δ := by positivity
    have h2 := abs_cm_le Sol H i hs w hδ
    have h3 := abs_sub (cm Sol H i s w) (Sol.target i)
    have h5 := mul_nonneg (abs_nonneg (Sol.target i)) h1
    unfold Can
    linarith
  have hgood : ∀ w ∉ toMeasurable ((Measure.pi fun _ : ι => PL).prod (Measure.pi fun _ : κ => PR))
      (good0 (Sol.family H w₀) PL PR R R R)ᶜ,
      |cm Sol H i s w - Sol.target i| ≤ Q.s⁻¹ * |Ebof (Sol.family H w₀) R R R - 1| := fun w hw => by
    have hw' : w ∈ good0 (Sol.family H w₀) PL PR R R R := by
      by_contra h; exact hw (subset_toMeasurable _ _ h)
    obtain ⟨⟨hL, hgL⟩, hR', hgR⟩ := hw'
    have h := Sol.first H (Real.sqrt_nonneg _) (hg0_of (Q := Q) hgL hgR) hR.le
      (goodL_of (F := Sol.family H w₀) w hL) (goodR_of (F := Sol.family H w₀) w hR') s hs
    have h2 := (norm_le_pi_norm (βv (Sol.crd H w.1 w.2) s) i).trans h
    rw [βv_ent, Real.norm_eq_abs] at h2
    have e : Kbc (Sol.crd H w.1 w.2) Q K = Kbc (Sol.family H w₀).C₀ Q K :=
      funext fun c => (Sol.family H w₀).Kbc_eq w c
    rw [e] at h2
    exact h2.trans (mul_le_mul_of_nonneg_left (le_abs_self _) hsn)
  have hPB : ((Measure.pi fun _ : ι => PL).prod (Measure.pi fun _ : κ => PR)).real
      (toMeasurable ((Measure.pi fun _ : ι => PL).prod (Measure.pi fun _ : κ => PR))
        (good0 (Sol.family H w₀) PL PR R R R)ᶜ) ≤ ε := by
    refine ENNReal.toReal_le_of_le_ofReal hε ?_
    rw [measure_toMeasurable]
    exact (bad_first (Sol.family H w₀) PL PR hg4L hg4R hR hR hR).trans herr
  have hfin := anneal_bound (mul_nonneg hsn (abs_nonneg _)) (Can_nonneg Sol i) hδ
    (by positivity : (0:ℝ) ≤ 1 + Q.α⁻¹) hei h4i h4_nonneg (measurableSet_toMeasurable _ _) hgood hbad
  rw [h4I] at hfin
  refine hfin.trans (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left hPB ?_)) le_rfl)
  exact mul_nonneg (Can_nonneg Sol i) (by positivity)

variable {a b : ℕ → Type} [∀ n, Fintype (a n)] [∀ n, Fintype (b n)] [∀ n, DecidableEq (a n)]
  [∀ n, DecidableEq (b n)] [∀ n, Nonempty (a n)] [∀ n, Nonempty (b n)]

/-- **Annealed convergence for every `s ∈ [0,1]`**: `E_w E_g ent_i(s) → target_i`. -/
theorem annealed_tendsto (Sol : PopSol Q FL FR PL PR) (H : PopHyp Q FL FR PL PR)
    (hg4L : Integrable (fun ξ => ‖FL.g ξ 0‖ ^ 4) PL) (hg4R : Integrable (fun ς => ‖FR.g ς 0‖ ^ 4) PR)
    (Qn : ∀ n, Est.Consts (a n) (b n)) (hs : ∀ n, SameScalars (Qn n) Q)
    (hn : Tendsto (fun n => (Fintype.card (a n) : ℝ)) atTop atTop) (i : Fin 4 × K × K) {s : ℝ}
    (hs01 : s ∈ Set.Icc (0:ℝ) 1) :
    Tendsto (fun m => ∫ w, cm (Sol.transfer (Qn m) (hs m)) (H.transfer (hs m)) i s w
        ∂((Measure.pi fun _ : a m => PL).prod (Measure.pi fun _ : b m => PR))) atTop (𝓝 (Sol.target i)) := by
  have := H.probL; have := H.probR
  obtain ⟨x⟩ : Nonempty ΞL := PL.nonempty_of_neZero
  obtain ⟨y⟩ : Nonempty ΞR := PR.nonempty_of_neZero
  have hsc : ∀ m, SameScalars (Qn m) (Qn 0) := fun m =>
    ⟨(hs m).hμ.trans (hs 0).hμ.symm, (hs m).hc₃.trans (hs 0).hc₃.symm, (hs m).hc₄.trans (hs 0).hc₄.symm,
      (hs m).hπ₀.trans (hs 0).hπ₀.symm, (hs m).hφ₁.trans (hs 0).hφ₁.symm, (hs m).hφ₂.trans (hs 0).hφ₂.symm,
      (hs m).hα.trans (hs 0).hα.symm⟩
  have hα := Q.hα
  have hC := Can_nonneg Sol i
  have hA : 0 ≤ (∫ ξ, ‖FL.g ξ 0‖ ^ 4 ∂PL) + Q.α⁻¹ * ∫ ς, ‖FR.g ς 0‖ ^ 4 ∂PR :=
    add_nonneg (integral_nonneg fun _ => by positivity)
      (mul_nonneg (by positivity) (integral_nonneg fun _ => by positivity))
  have hb := fun m (δ R ε : ℝ) => annealed_bound (Sol.transfer (Qn m) (hs m)) (H.transfer (hs m)) hg4L hg4R
    (fun _ => x, fun _ => y) i hs01 (δ := δ) (R := R) (ε := ε)
  have hCan : ∀ m, Can (Sol.transfer (Qn m) (hs m)) i = Can Sol i := fun m => by
    have e1 : (Sol.transfer (Qn m) (hs m)).QL = Sol.QL := rfl
    have e2 : (Sol.transfer (Qn m) (hs m)).QR = Sol.QR := rfl
    rw [Can, Can, transfer_target, e1, e2, (hs m).hμ, (hs m).hα]
  simp only [hCan, transfer_target, (hs _).hα] at hb
  have herr := fun m R => err0_congr (Sol.seqFam H Qn hs x y) PL PR hsc (fun _ => rfl) (fun _ => rfl) m R R R
  have hEb : ∀ m R, Ebof (Sol.seqFam H Qn hs x y m) R R R = Ebof (Sol.seqFam H Qn hs x y 0) R R R := fun m R => by
    unfold Ebof c0of
    rw [Kbc_congr (K := K) (Sol.seqFam H Qn hs x y m).C₀ (Sol.seqFam H Qn hs x y 0).C₀ (hsc m) rfl rfl
      (hsc m).hμ, (hsc m).hα]
  have hlimR := tendsto_err0 (Sol.seqFam H Qn hs x y) PL PR
  have hsq : Tendsto (fun m => (Qn m).s) atTop atTop := by
    simp only [Est.Consts.s]; exact Real.tendsto_sqrt_atTop.comp hn
  generalize (∫ ξ, ‖FL.g ξ 0‖ ^ 4 ∂PL) + Q.α⁻¹ * ∫ ς, ‖FR.g ς 0‖ ^ 4 ∂PR = A at hA hb
  generalize Can Sol i = C at hC hb
  rw [Metric.tendsto_nhds]
  intro ε hε
  -- the parameters: first `δ`, then the radius `R`
  obtain ⟨δ, hδ, hδA⟩ : ∃ δ : ℝ, 0 < δ ∧ C * δ * A ≤ ε / 4 := by
    refine ⟨ε / (4 * (C + 1) * (A + 1)), by positivity, ?_⟩
    calc C * (ε / (4 * (C + 1) * (A + 1))) * A ≤ (C + 1) * (ε / (4 * (C + 1) * (A + 1))) * (A + 1) :=
          mul_le_mul (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) (by linarith) hA (by positivity)
      _ = ε / 4 := by field_simp
  have hD : 0 ≤ C * (1 + (1 + Q.α⁻¹) / δ) := mul_nonneg hC (by positivity)
  obtain ⟨ε', hε', hεD⟩ : ∃ ε' : ℝ, 0 < ε' ∧ C * (1 + (1 + Q.α⁻¹) / δ) * ε' ≤ ε / 4 := by
    generalize C * (1 + (1 + Q.α⁻¹) / δ) = D at hD
    refine ⟨ε / (4 * (D + 1)), by positivity, ?_⟩
    calc D * (ε / (4 * (D + 1))) ≤ (D + 1) * (ε / (4 * (D + 1))) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = ε / 4 := by field_simp
  obtain ⟨R, hR1, hR2⟩ := ((hlimR.eventually (ge_mem_nhds (ENNReal.ofReal_pos.2 hε'))).and
    (eventually_gt_atTop 0)).exists
  have hlim : Tendsto (fun m => (Qn m).s⁻¹ * |Ebof (Sol.seqFam H Qn hs x y 0) R R R - 1|) atTop (𝓝 0) := by
    simpa using hsq.inv_tendsto_atTop.mul_const |Ebof (Sol.seqFam H Qn hs x y 0) R R R - 1|
  filter_upwards [hlim.eventually (gt_mem_nhds (by positivity : 0 < ε / 4))] with m hm
  have h := hb m δ R ε' hδ hR2 hε'.le ((herr m R).le.trans hR1)
  have e := hEb m R
  rw [← e] at hm
  rw [Real.dist_eq]
  have hm' : (Qn m).s⁻¹ * |Ebof ((Sol.transfer (Qn m) (hs m)).family (H.transfer (hs m))
      (fun _ => x, fun _ => y)) R R R - 1| < ε / 4 := hm
  linarith

end Seq

end FrozenCGMT.Ridge
