/-
**`thm:obs-w2`(iii), the mean error with random row inputs, general test functions** (annealed over `w = (ξ, ς)`
and `g`).

`joint_gen_L` is a reduction: for a per-row test function `Φ(ξ, a)` with `|Φ(ξ, a)| ≤ A(ξ) + B‖a‖²`, `A ∈ L²`, if a
quenched bound `|E_g ζ(x₁) − E_g ζ(x₀)| ≤ U(w)` holds on a row-input event `G` with `P(Gᶜ) ≤ ε`, then
`|E ζ(x₁) − E Φ(ξ, ℓ*)| ≤ E U + √n ε + (2E A² + 2B² M_G)/√n`. Off `G` it uses `1_T|Δ| ≤ √n 1_T + |Δ|²/(4√n)` and the
a-priori fourth moment (`lem:apriori`), which is integrable over `w` when `E‖∇f(0;ξ)‖⁴ < ∞` (`M4_le_G4`). No
boundedness of `Φ` is needed. Instances: the first case for every row function (`joint_mean_L'`) and the
pseudo-Lipschitz class with dependence on `ξ_i` (`joint_plip_L`), and their `R`-row versions.
-/
import FrozenCGMT.W2.RatesIID
import FrozenCGMT.W2.RatesFam

open Matrix Finset RealInnerProductSpace FrozenCGMT.Gauss MeasureTheory WithLp ProbabilityTheory

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxSynthPendingDepth 3

namespace FrozenCGMT.Bridge

/-- `E W² ≤ (E W⁴)^{1/2}`. -/
lemma int_sq_le_sqrt {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ] {W : α → ℝ}
    (hm : AEStronglyMeasurable W μ) (h4 : Integrable (fun x => W x ^ 4) μ) :
    ∫ x, W x ^ 2 ∂μ ≤ Real.sqrt (∫ x, W x ^ 4 ∂μ) := by
  have hf : MemLp (fun x => W x ^ 2) 2 μ := by
    refine (memLp_two_iff_integrable_sq (hm.pow 2)).2 ?_
    refine h4.congr (Filter.Eventually.of_forall fun x => ?_); simp only [Pi.pow_apply]; ring
  have h1 := variance_eq_sub hf
  have hnn := variance_nonneg (fun x => W x ^ 2) μ
  rw [h1] at hnn
  simp only [Pi.pow_apply] at hnn
  have e : ∫ x, (W x ^ 2) ^ 2 ∂μ = ∫ x, W x ^ 4 ∂μ :=
    integral_congr_ae (Filter.Eventually.of_forall fun x => by simp only; ring)
  rw [e] at hnn
  exact (le_abs_self _).trans (Real.abs_le_sqrt (by linarith))

lemma pg_of_quad {E : Type*} [SeminormedAddCommGroup E] {f : E → ℝ} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : ∀ x, |f x| ≤ a + b * ‖x‖ ^ 2) : PolyGrowth f :=
  ⟨a + b, 2, fun x => by have := norm_nonneg x; nlinarith [h x, mul_nonneg hb this, mul_nonneg ha this]⟩

lemma sqrt_le_one_add {x : ℝ} (hx : 0 ≤ x) : Real.sqrt x ≤ 1 + x := by
  have h := Real.sq_sqrt hx
  nlinarith [Real.sqrt_nonneg x, sq_nonneg (Real.sqrt x - 1)]

/-- `(τ⁻¹Σ_i a_i)² ≤ τ⁻¹Σ_i a_i²`. -/
lemma avg_sq_le {τ : Type*} [Fintype τ] [Nonempty τ] (a : τ → ℝ) :
    ((Fintype.card τ : ℝ)⁻¹ * ∑ i, a i) ^ 2 ≤ (Fintype.card τ : ℝ)⁻¹ * ∑ i, a i ^ 2 := by
  have hm : (0 : ℝ) < Fintype.card τ := by exact_mod_cast Fintype.card_pos
  have h := sq_sum_le_card_mul_sum_sq (s := univ) (f := a)
  rw [card_univ] at h
  rw [show ((Fintype.card τ : ℝ)⁻¹ * ∑ i, a i) ^ 2 =
    (Fintype.card τ : ℝ)⁻¹ * ((∑ i, a i) ^ 2 / Fintype.card τ) by field_simp]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hm.le)
  rw [div_le_iff₀ hm]; linarith

open FrozenCGMT.Est (bd vn OpLe Consts)

variable {ι κ K : Type*} [Fintype ι] [Fintype κ] [Fintype K]
  [DecidableEq ι] [DecidableEq κ] [DecidableEq K]

local notation "Sp" => EuclideanSpace ℝ ((ι ⊕ κ) × K)
local notation "EK" => EuclideanSpace ℝ K
local notation "nR" => (Fintype.card ι : ℝ)
local notation "pR" => (Fintype.card κ : ℝ)

variable {N : ℕ} {Λ : Type*} [Fintype Λ]

local notation "γ" => gaussPi (N + 1)
local notation "θs" => Frozen.Core.thS

/-- `E_g(1 + ‖X‖/√n)² ≤ M₄^{1/2}` (`lem:apriori`). -/
lemma W2_bd {m : Frozen.Model Sp N} (C : Coords m Λ) (Q : Consts ι κ) {c₀ : ℝ} (hc₀ : 0 ≤ c₀)
    (hf0 : ‖m.gf 0‖ ≤ c₀ * Real.sqrt nR) {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) :
    Integrable (fun g => (1 + ‖m.X (θs s g)‖ / Q.s) ^ 2) γ ∧
      ∫ g, (1 + ‖m.X (θs s g)‖ / Q.s) ^ 2 ∂γ ≤ Real.sqrt (M4c C c₀) := by
  have hn := nR_pos Q
  have hsp := Q.s_pos
  have hpg : PolyGrowth (fun z : Sp => 1 + ‖z‖ / Q.s) := polyGrowth_of_linear (K := 1 + Q.s⁻¹) fun z => by
    have := norm_nonneg z; have := inv_pos.2 hsp
    rw [abs_of_nonneg (by positivity), div_eq_mul_inv]; nlinarith
  have hc : Continuous fun g => 1 + ‖m.X (θs s g)‖ / Q.s := by
    have : Continuous fun g => ‖m.X (θs s g)‖ := (continuous_X_s (m := m) s).norm
    exact continuous_const.add (this.div_const _)
  have hI2 : Integrable (fun g => (1 + ‖m.X (θs s g)‖ / Q.s) ^ 2) γ :=
    ((m.pg_comp_X (Real.sqrt s) (Real.sqrt (1 - s)) hpg).pow 2).integrable (hc.pow 2).aestronglyMeasurable
  have hI4 : Integrable (fun g => (1 + ‖m.X (θs s g)‖ / Q.s) ^ 4) γ :=
    ((m.pg_comp_X (Real.sqrt s) (Real.sqrt (1 - s)) hpg).pow 4).integrable (hc.pow 4).aestronglyMeasurable
  refine ⟨hI2, ?_⟩
  have hT : Tv m.nv ≤ (trace C.QR + trace C.QL) * nR := by rw [Tv_eq C (Q := Q), mul_comm]
  refine (int_sq_le_sqrt hc.aestronglyMeasurable hI4).trans (Real.sqrt_le_sqrt ?_)
  exact m.apriori4 hn hc₀ hf0 hT hs

/-- `|n⁻¹Σ_i Φ_i(ℓ_i(z))| ≤ n⁻¹Σ_i A_i + B(1 + ‖z‖/√n)²`. -/
lemma zeta_le (Q : Consts ι κ) {Φ : ι → EK → ℝ} {A : ι → ℝ} {Bc : ℝ} (hBc : 0 ≤ Bc)
    (hgr : ∀ i a, |Φ i a| ≤ A i + Bc * ‖a‖ ^ 2) (z : Sp) :
    |nR⁻¹ * ∑ i, Φ i (rowL (Sum.inl i) z)| ≤ nR⁻¹ * ∑ i, A i + Bc * (1 + ‖z‖ / Q.s) ^ 2 := by
  have hn := nR_pos Q
  have hs := Q.s_pos
  rw [abs_mul, abs_of_pos (inv_pos.2 hn)]
  have h1 : |∑ i, Φ i (rowL (Sum.inl i) z)| ≤ ∑ i, A i + Bc * ∑ i, ‖rowL (κ := κ) (Sum.inl i) z‖ ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => hgr i _)
  have h2 : ∑ i, ‖rowL (κ := κ) (Sum.inl i) z‖ ^ 2 ≤ ‖z‖ ^ 2 := by
    rw [← sum_norm_rowL_sq z, Fintype.sum_sum_type]
    have : 0 ≤ ∑ j : κ, ‖rowL (ι := ι) (Sum.inr j) z‖ ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
    linarith
  have h3 : nR⁻¹ * ‖z‖ ^ 2 ≤ (1 + ‖z‖ / Q.s) ^ 2 := by
    have e : nR⁻¹ * ‖z‖ ^ 2 = (‖z‖ / Q.s) ^ 2 := by rw [div_pow, Q.s_sq]; ring
    rw [e]; have := div_nonneg (norm_nonneg z) hs.le; nlinarith
  calc nR⁻¹ * |∑ i, Φ i (rowL (Sum.inl i) z)| ≤
        nR⁻¹ * (∑ i, A i + Bc * ∑ i, ‖rowL (κ := κ) (Sum.inl i) z‖ ^ 2) :=
        mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 hn.le)
    _ ≤ nR⁻¹ * (∑ i, A i + Bc * ‖z‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (by nlinarith [mul_le_mul_of_nonneg_left h2 hBc]) (inv_nonneg.2 hn.le)
    _ = nR⁻¹ * ∑ i, A i + Bc * (nR⁻¹ * ‖z‖ ^ 2) := by ring
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left h3 hBc]


/-- `|p⁻¹Σ_j Φ_j(ρ_j(z))| ≤ p⁻¹Σ_j A_j + αB(1 + ‖z‖/√n)²`. -/
lemma zeta_leR (Q : Consts ι κ) {Φ : κ → EK → ℝ} {A : κ → ℝ} {Bc : ℝ} (hBc : 0 ≤ Bc)
    (hgr : ∀ j a, |Φ j a| ≤ A j + Bc * ‖a‖ ^ 2) (z : Sp) :
    |pR⁻¹ * ∑ j, Φ j (rowL (Sum.inr j) z)| ≤ pR⁻¹ * ∑ j, A j + Q.α * Bc * (1 + ‖z‖ / Q.s) ^ 2 := by
  have hp := pR_pos Q
  have hn := nR_pos Q
  have hs := Q.s_pos
  rw [abs_mul, abs_of_pos (inv_pos.2 hp)]
  have h1 : |∑ j, Φ j (rowL (Sum.inr j) z)| ≤ ∑ j, A j + Bc * ∑ j, ‖rowL (ι := ι) (Sum.inr j) z‖ ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => hgr j _)
  have h2 : ∑ j, ‖rowL (ι := ι) (Sum.inr j) z‖ ^ 2 ≤ ‖z‖ ^ 2 := by
    rw [← sum_norm_rowL_sq z, Fintype.sum_sum_type]
    have : 0 ≤ ∑ i : ι, ‖rowL (κ := κ) (Sum.inl i) z‖ ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
    linarith
  have h3 : pR⁻¹ * ‖z‖ ^ 2 ≤ Q.α * (1 + ‖z‖ / Q.s) ^ 2 := by
    have e : pR⁻¹ * ‖z‖ ^ 2 = Q.α * (‖z‖ / Q.s) ^ 2 := by rw [pinv_eq Q, div_pow, Q.s_sq]; ring
    rw [e]; have := div_nonneg (norm_nonneg z) hs.le
    exact mul_le_mul_of_nonneg_left (by nlinarith) Q.hα.le
  calc pR⁻¹ * |∑ j, Φ j (rowL (Sum.inr j) z)| ≤
        pR⁻¹ * (∑ j, A j + Bc * ∑ j, ‖rowL (ι := ι) (Sum.inr j) z‖ ^ 2) :=
        mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 hp.le)
    _ ≤ pR⁻¹ * (∑ j, A j + Bc * ‖z‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (by nlinarith [mul_le_mul_of_nonneg_left h2 hBc]) (inv_nonneg.2 hp.le)
    _ = pR⁻¹ * ∑ j, A j + Bc * (pR⁻¹ * ‖z‖ ^ 2) := by ring
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left h3 hBc]

variable {ΞL ΞR : Type*} [TopologicalSpace ΞL] [TopologicalSpace ΞR]
  [MeasurableSpace ΞL] [MeasurableSpace ΞR] [OpensMeasurableSpace ΞL] [OpensMeasurableSpace ΞR]
  [SecondCountableTopology ΞL] [SecondCountableTopology ΞR]

variable {Q : Consts ι κ} {FL : RowSide ΞL K} {FR : RowSide ΞR K}

lemma gf0_sq (F : IIDFam Q FL FR Λ N) (w : (ι → ΞL) × (κ → ΞR)) :
    ‖(F.m w).gf 0‖ ^ 2 = ∑ i, ‖FL.g (w.1 i) 0‖ ^ 2 + ∑ j, ‖FR.g (w.2 j) 0‖ ^ 2 := by
  have e : (F.m w).gf 0 = ∑ r, embL r ((F.R w).gr r 0) := by rw [(F.R w).hgf 0]; simp
  rw [e, norm_sum_embL_sq, Fintype.sum_sum_type]
  simp only [(F.RI w).hgL, (F.RI w).hgR]

/-- The `w`-dependent bound on `M₄`: `M_G(w) = K₀ + K₁ n⁻¹Σ‖g_L(ξ_i,0)‖⁴ + K₂ p⁻¹Σ‖g_R(ς_j,0)‖⁴`. -/
noncomputable def G4 (F : IIDFam Q FL FR Λ N) (w : (ι → ΞL) × (κ → ΞR)) : ℝ :=
  (128 + 40 * (trace F.C₀.QR + trace F.C₀.QL) ^ 2 / F.m₀.μ ^ 4) +
    256 / F.m₀.μ ^ 4 * (nR⁻¹ * ∑ i, ‖FL.g (w.1 i) 0‖ ^ 4) +
    256 * Q.α⁻¹ ^ 2 / F.m₀.μ ^ 4 * (pR⁻¹ * ∑ j, ‖FR.g (w.2 j) 0‖ ^ 4)

/-- Its mean: `M_G = K₀ + K₁ E‖g_L(ξ,0)‖⁴ + K₂ E‖g_R(ς,0)‖⁴`. -/
noncomputable def MG (F : IIDFam Q FL FR Λ N) (PL : Measure ΞL) (PR : Measure ΞR) : ℝ :=
  (128 + 40 * (trace F.C₀.QR + trace F.C₀.QL) ^ 2 / F.m₀.μ ^ 4) +
    256 / F.m₀.μ ^ 4 * ∫ x, ‖FL.g x 0‖ ^ 4 ∂PL + 256 * Q.α⁻¹ ^ 2 / F.m₀.μ ^ 4 * ∫ x, ‖FR.g x 0‖ ^ 4 ∂PR

lemma G4_nonneg (F : IIDFam Q FL FR Λ N) (w : (ι → ΞL) × (κ → ΞR)) : 0 ≤ G4 F w := by
  have := F.m₀.hμ; have := nR_pos Q; have := pR_pos Q
  unfold G4; positivity

/-- **`M₄(c₀(w)) ≤ M_G(w)`** with `c₀(w) = ‖∇f_w(0)‖/√n`. -/
lemma M4_le_G4 (F : IIDFam Q FL FR Λ N) (w : (ι → ΞL) × (κ → ΞR)) :
    M4c (F.C w) (‖(F.m w).gf 0‖ / Q.s) ≤ G4 F w := by
  have hn := nR_pos Q
  have hp := pR_pos Q
  have hs := Q.s_pos
  have hα := Q.hα
  have hμ := F.m₀.hμ
  rw [F.M4c_eq w]
  set c := ‖(F.m w).gf 0‖ / Q.s
  have hc : 0 ≤ c := div_nonneg (norm_nonneg _) hs.le
  set SL := ∑ i, ‖FL.g (w.1 i) 0‖ ^ 2
  set SR := ∑ j, ‖FR.g (w.2 j) 0‖ ^ 2
  set aL := nR⁻¹ * ∑ i, ‖FL.g (w.1 i) 0‖ ^ 4
  set aR := pR⁻¹ * ∑ j, ‖FR.g (w.2 j) 0‖ ^ 4
  have hc2 : c ^ 2 = (SL + SR) / nR := by
    simp only [c]; rw [div_pow, Q.s_sq, gf0_sq F w]
  have hL : SL ^ 2 ≤ nR * ∑ i, ‖FL.g (w.1 i) 0‖ ^ 4 := by
    have h := sq_sum_le_card_mul_sum_sq (s := univ) (f := fun i => ‖FL.g (w.1 i) 0‖ ^ 2)
    rw [card_univ] at h
    simpa only [← pow_mul] using h
  have hR : SR ^ 2 ≤ pR * ∑ j, ‖FR.g (w.2 j) 0‖ ^ 4 := by
    have h := sq_sum_le_card_mul_sum_sq (s := univ) (f := fun j => ‖FR.g (w.2 j) 0‖ ^ 2)
    rw [card_univ] at h
    simpa only [← pow_mul] using h
  have hpn : pR / nR = Q.α⁻¹ := by rw [← np_ratio Q]; field_simp
  have hSL : (SL / nR) ^ 2 ≤ aL := by
    simp only [aL]; rw [div_pow, div_le_iff₀ (by positivity)]
    calc SL ^ 2 ≤ nR * ∑ i, ‖FL.g (w.1 i) 0‖ ^ 4 := hL
      _ = (nR⁻¹ * ∑ i, ‖FL.g (w.1 i) 0‖ ^ 4) * nR ^ 2 := by field_simp
  have hSR : (SR / nR) ^ 2 ≤ Q.α⁻¹ ^ 2 * aR := by
    have e : SR / nR = (pR / nR) * (SR / pR) := by field_simp
    rw [e, hpn, mul_pow]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    simp only [aR]; rw [div_pow, div_le_iff₀ (by positivity)]
    calc SR ^ 2 ≤ pR * ∑ j, ‖FR.g (w.2 j) 0‖ ^ 4 := hR
      _ = (pR⁻¹ * ∑ j, ‖FR.g (w.2 j) 0‖ ^ 4) * pR ^ 2 := by field_simp
  have hc4 : c ^ 4 ≤ 2 * aL + 2 * (Q.α⁻¹ ^ 2 * aR) := by
    have e : c ^ 4 = (SL / nR + SR / nR) ^ 2 := by rw [show c ^ 4 = (c ^ 2) ^ 2 by ring, hc2, add_div]
    rw [e]; nlinarith [sq_nonneg (SL / nR - SR / nR)]
  have h16 : (1 + c / F.m₀.μ) ^ 4 ≤ 16 * (1 + c ^ 4 / F.m₀.μ ^ 4) := by
    have := one_add_pow_le (c / F.m₀.μ) (div_nonneg hc hμ.le) 4
    rw [div_pow] at this; norm_num at this ⊢; linarith
  simp only [M4c, Frozen.Model.M4, G4]
  have hμ4 : 0 < F.m₀.μ ^ 4 := by positivity
  have : c ^ 4 / F.m₀.μ ^ 4 ≤ (2 * aL + 2 * (Q.α⁻¹ ^ 2 * aR)) / F.m₀.μ ^ 4 :=
    div_le_div_of_nonneg_right hc4 hμ4.le
  have e2 : 256 / F.m₀.μ ^ 4 * aL + 256 * Q.α⁻¹ ^ 2 / F.m₀.μ ^ 4 * aR =
      128 * ((2 * aL + 2 * (Q.α⁻¹ ^ 2 * aR)) / F.m₀.μ ^ 4) := by ring
  nlinarith

/-! ### Averages over the row inputs -/

section Avg

variable [Nonempty ι] [Nonempty κ] (PL : Measure ΞL) (PR : Measure ΞR)
  [IsProbabilityMeasure PL] [IsProbabilityMeasure PR]

lemma avgL_int {Y : ΞL → ℝ} (hY : Integrable Y PL) :
    Integrable (fun w : (ι → ΞL) × (κ → ΞR) => nR⁻¹ * ∑ i, Y (w.1 i))
      ((Measure.pi fun _ : ι => PL).prod (Measure.pi fun _ : κ => PR)) ∧
    ∫ w, nR⁻¹ * ∑ i, Y (w.1 i) ∂((Measure.pi fun _ : ι => PL).prod (Measure.pi fun _ : κ => PR)) =
      ∫ x, Y x ∂PL := by
  have mp : ∀ i, MeasurePreserving (Function.eval i) (Measure.pi fun _ : ι => PL) PL := fun i =>
    measurePreserving_eval _ i
  have hX : Integrable (fun ξ : ι → ΞL => nR⁻¹ * ∑ i, Y (ξ i)) (Measure.pi fun _ : ι => PL) :=
    (integrable_finsetSum _ fun i _ => ((mp i).integrable_comp hY.aestronglyMeasurable).2 hY).const_mul _
  refine ⟨hX.comp_fst _, ?_⟩
  have := integral_fun_fst (μ := Measure.pi fun _ : ι => PL) (ν := Measure.pi fun _ : κ => PR)
    (fun ξ : ι → ΞL => nR⁻¹ * ∑ i, Y (ξ i))
  simp only [probReal_univ, one_smul] at this
  rw [this]; exact int_avg PL hY

lemma avgR_int {Y : ΞR → ℝ} (hY : Integrable Y PR) :
    Integrable (fun w : (ι → ΞL) × (κ → ΞR) => pR⁻¹ * ∑ j, Y (w.2 j))
      ((Measure.pi fun _ : ι => PL).prod (Measure.pi fun _ : κ => PR)) ∧
    ∫ w, pR⁻¹ * ∑ j, Y (w.2 j) ∂((Measure.pi fun _ : ι => PL).prod (Measure.pi fun _ : κ => PR)) =
      ∫ x, Y x ∂PR := by
  have mp : ∀ j, MeasurePreserving (Function.eval j) (Measure.pi fun _ : κ => PR) PR := fun j =>
    measurePreserving_eval _ j
  have hX : Integrable (fun ς : κ → ΞR => pR⁻¹ * ∑ j, Y (ς j)) (Measure.pi fun _ : κ => PR) :=
    (integrable_finsetSum _ fun j _ => ((mp j).integrable_comp hY.aestronglyMeasurable).2 hY).const_mul _
  refine ⟨hX.comp_snd _, ?_⟩
  have := integral_fun_snd (μ := Measure.pi fun _ : ι => PL) (ν := Measure.pi fun _ : κ => PR)
    (fun ς : κ → ΞR => pR⁻¹ * ∑ j, Y (ς j))
  simp only [probReal_univ, one_smul] at this
  rw [this]; exact int_avg PR hY

lemma G4_int (F : IIDFam Q FL FR Λ N)
    (hg4L : Integrable (fun ξ => ‖FL.g ξ 0‖ ^ 4) PL) (hg4R : Integrable (fun ς => ‖FR.g ς 0‖ ^ 4) PR) :
    Integrable (G4 F) ((Measure.pi fun _ : ι => PL).prod (Measure.pi fun _ : κ => PR)) ∧
      ∫ w, G4 F w ∂((Measure.pi fun _ : ι => PL).prod (Measure.pi fun _ : κ => PR)) = MG F PL PR := by
  obtain ⟨iL, eL⟩ := avgL_int (ι := ι) (κ := κ) PL PR hg4L
  obtain ⟨iR, eR⟩ := avgR_int (ι := ι) (κ := κ) PL PR hg4R
  set μW := (Measure.pi fun _ : ι => PL).prod (Measure.pi fun _ : κ => PR)
  have j1 : Integrable (fun w : (ι → ΞL) × (κ → ΞR) =>
      256 / F.m₀.μ ^ 4 * (nR⁻¹ * ∑ i, ‖FL.g (w.1 i) 0‖ ^ 4)) μW := iL.const_mul _
  have j2 : Integrable (fun w : (ι → ΞL) × (κ → ΞR) =>
      256 * Q.α⁻¹ ^ 2 / F.m₀.μ ^ 4 * (pR⁻¹ * ∑ j, ‖FR.g (w.2 j) 0‖ ^ 4)) μW := iR.const_mul _
  have j0 : Integrable (fun w : (ι → ΞL) × (κ → ΞR) => (128 + 40 * (trace F.C₀.QR + trace F.C₀.QL) ^ 2 /
      F.m₀.μ ^ 4) + 256 / F.m₀.μ ^ 4 * (nR⁻¹ * ∑ i, ‖FL.g (w.1 i) 0‖ ^ 4)) μW :=
    (integrable_const _).add j1
  refine ⟨j0.add j2, ?_⟩
  unfold G4 MG
  rw [integral_add j0 j2, integral_add (integrable_const _) j1, integral_const,
    integral_const_mul (256 / F.m₀.μ ^ 4), integral_const_mul (256 * Q.α⁻¹ ^ 2 / F.m₀.μ ^ 4), eL, eR]
  simp

end Avg


/-! ### Carathéodory test functions -/

/-- A function continuous in `a` and measurable in `ξ` is jointly measurable. -/
lemma measurable_carath {Ξ : Type*} [MeasurableSpace Ξ] {Φ : Ξ → EK → ℝ} (hc : ∀ ξ, Continuous (Φ ξ))
    (hm : ∀ a, Measurable fun ξ => Φ ξ a) : Measurable fun p : Ξ × EK => Φ p.1 p.2 :=
  (measurable_uncurry_of_continuous_of_measurable (u := fun (a : EK) (ξ : Ξ) => Φ ξ a)
    (fun ξ => hc ξ) hm).comp measurable_swap

/-- `memLp_rE` for a jointly measurable integrand. -/
lemma memLp_rE' {Ξ : Type*} [MeasurableSpace Ξ] (Sg : Matrix K K ℝ) (P : Measure Ξ) [IsProbabilityMeasure P]
    {Φ : Ξ → EK → ℝ} (hΦ : Measurable (fun p : Ξ × EK => Φ p.1 p.2)) {h : Ξ → ℝ} (hh : MemLp h 2 P) {c₁ c₂ : ℝ}
    (hc₂ : 0 ≤ c₂) (hb : ∀ ξ z, |Φ ξ z| ≤ c₁ + c₂ * ‖z‖ ^ 2 + h ξ) : MemLp (rE Sg Φ) 2 P := by
  set G := multivariateGaussian (0 : EK) Sg
  set m2 := ∫ z, ‖z‖ ^ 2 ∂G
  have hmeas : StronglyMeasurable (rE Sg Φ) :=
    StronglyMeasurable.integral_prod_right' (f := fun p : Ξ × EK => Φ p.1 p.2) hΦ.stronglyMeasurable
  have hbd : ∀ ξ, ‖rE Sg Φ ξ‖ ≤ (c₁ + c₂ * m2) + h ξ := fun ξ => by
    have hq : Integrable (fun z : EK => c₂ * ‖z‖ ^ 2) G := (integrable_normSq_gauss Sg).const_mul _
    have hi : Integrable (fun z : EK => (c₁ + c₂ * ‖z‖ ^ 2) + h ξ) G :=
      ((integrable_const _).add hq).add (integrable_const _)
    refine (norm_integral_le_of_norm_le hi (Filter.Eventually.of_forall fun z => ?_)).trans
      (le_of_eq ?_)
    · rw [Real.norm_eq_abs]; exact hb ξ z
    · have hi1 : Integrable (fun z : EK => c₁ + c₂ * ‖z‖ ^ 2) G := (integrable_const c₁).add hq
      rw [integral_add (f := fun z : EK => c₁ + c₂ * ‖z‖ ^ 2) (g := fun _ => h ξ) hi1
        (integrable_const (h ξ)), integral_add (f := fun _ => c₁) (g := fun z : EK => c₂ * ‖z‖ ^ 2)
        (integrable_const c₁) hq, integral_const_mul]
      simp [m2, G]
  have hg : MemLp (fun ξ => (c₁ + c₂ * m2) + h ξ) 2 P := (memLp_const _).add hh
  refine hg.mono hmeas.aestronglyMeasurable (Filter.Eventually.of_forall fun ξ => ?_)
  exact (hbd ξ).trans (Real.le_norm_self _)

/-! ### The general reduction, `L`-rows -/

/-- The row-level target `Φ̄(ξ) = E_z Φ(ξ, sol(ξ, z))`, `z ∼ N(0, Q_R)`. -/
noncomputable def PhiL (F : IIDFam Q FL FR Λ N) (Φ : ΞL → EK → ℝ) : ΞL → ℝ :=
  rE F.C₀.QR (fun x z => Φ x (FL.sol x z))

/-- For each `w`: the `g`-integrand is integrable and `E_g|ζ_s| ≤ n⁻¹Σ_i A(ξ_i) + B M_G(w)^{1/2}`. -/
lemma zeta_w (F : IIDFam Q FL FR Λ N) {Φ : ΞL → EK → ℝ} (hΦc : ∀ ξ, Continuous (Φ ξ))
    {A : ΞL → ℝ} {Bc : ℝ} (hBc : 0 ≤ Bc) (hgr : ∀ ξ a, |Φ ξ a| ≤ A ξ + Bc * ‖a‖ ^ 2)
    (w : (ι → ΞL) × (κ → ΞR)) {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) :
    Integrable (fun g => nR⁻¹ * ∑ i, Φ (w.1 i) (rowL (Sum.inl i) ((F.m w).X (θs s g)))) γ ∧
      ∫ g, |nR⁻¹ * ∑ i, Φ (w.1 i) (rowL (Sum.inl i) ((F.m w).X (θs s g)))| ∂γ ≤
        nR⁻¹ * ∑ i, A (w.1 i) + Bc * Real.sqrt (G4 F w) := by
  have hsp := Q.s_pos
  set c := ‖(F.m w).gf 0‖ / Q.s
  have hc : 0 ≤ c := div_nonneg (norm_nonneg _) hsp.le
  have hf0 : ‖(F.m w).gf 0‖ ≤ c * Real.sqrt nR := le_of_eq (by
    simp only [c]; change _ = _ / Q.s * Q.s; field_simp)
  obtain ⟨hI2, hM2⟩ := W2_bd (F.C w) Q hc hf0 hs
  have hcz : Continuous fun g => nR⁻¹ * ∑ i, Φ (w.1 i) (rowL (Sum.inl i) ((F.m w).X (θs s g))) :=
    continuous_const.mul (continuous_finsetSum _ fun i _ =>
      (hΦc _).comp ((rowL _).continuous.comp (continuous_X_s (m := F.m w) s)))
  have hb := fun g => zeta_le (Q := Q) (Φ := fun i => Φ (w.1 i)) (A := fun i => A (w.1 i)) hBc
    (fun i a => hgr _ a) ((F.m w).X (θs s g))
  have hdom : Integrable (fun g => nR⁻¹ * ∑ i, A (w.1 i) + Bc * (1 + ‖(F.m w).X (θs s g)‖ / Q.s) ^ 2) γ :=
    (integrable_const _).add (hI2.const_mul Bc)
  have hI : Integrable (fun g => nR⁻¹ * ∑ i, Φ (w.1 i) (rowL (Sum.inl i) ((F.m w).X (θs s g)))) γ :=
    Integrable.mono' hdom hcz.aestronglyMeasurable
      (Filter.Eventually.of_forall fun g => by rw [Real.norm_eq_abs]; exact hb g)
  refine ⟨hI, ?_⟩
  calc ∫ g, |nR⁻¹ * ∑ i, Φ (w.1 i) (rowL (Sum.inl i) ((F.m w).X (θs s g)))| ∂γ ≤
        ∫ g, (nR⁻¹ * ∑ i, A (w.1 i) + Bc * (1 + ‖(F.m w).X (θs s g)‖ / Q.s) ^ 2) ∂γ :=
        integral_mono hI.abs hdom hb
    _ = nR⁻¹ * ∑ i, A (w.1 i) + Bc * ∫ g, (1 + ‖(F.m w).X (θs s g)‖ / Q.s) ^ 2 ∂γ := by
        rw [integral_add (integrable_const _) (hI2.const_mul Bc), integral_const, integral_const_mul]
        simp
    _ ≤ nR⁻¹ * ∑ i, A (w.1 i) + Bc * Real.sqrt (G4 F w) := by
        have := hM2.trans (Real.sqrt_le_sqrt (M4_le_G4 F w))
        nlinarith [mul_le_mul_of_nonneg_left this hBc]

/-- **`E_g ζ(x₀) = n⁻¹Σ_i Φ̄(ξ_i)`**. -/
lemma E0_eq (F : IIDFam Q FL FR Λ N) {Φ : ΞL → EK → ℝ} (hΦc : ∀ ξ, Continuous (Φ ξ))
    (hpg : ∀ ξ, PolyGrowth (Φ ξ)) (w : (ι → ΞL) × (κ → ΞR)) :
    ∫ g, nR⁻¹ * ∑ i, Φ (w.1 i) (rowL (Sum.inl i) ((F.m w).X (θs 0 g))) ∂γ =
      nR⁻¹ * ∑ i, PhiL F Φ (w.1 i) := by
  have hc : ∀ ξ, Continuous (Φ ξ) := hΦc
  simp_rw [rowL_X (F.R w) _ (thS0_fst _)]
  rw [integral_const_mul, integral_finsetSum _ fun i _ =>
    int_X_comp ((F.R w).rowModel (Sum.inl i)) (hpg (w.1 i)) (hc _) ⟨le_rfl, zero_le_one⟩]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  have e : ∫ g, Φ (w.1 i) (((F.R w).rowModel (Sum.inl i)).X (θs 0 g)) ∂γ =
      ∫ g, Φ (w.1 i) (xr (F.R w) (Sum.inl i) g) ∂γ := rfl
  rw [e]
  simp_rw [xr_L (F.RI w)]
  refine (integral_noise _ (F := fun z => Φ (w.1 i) (FL.sol (w.1 i) z))
    ((hΦc _).comp (FL.continuous_sol.comp (continuous_const.prodMk continuous_id))).aestronglyMeasurable).trans ?_
  rw [noiseCov_L (F.C w), F.hQR w]; rfl

lemma memLp_PhiL (F : IIDFam Q FL FR Λ N) (PL : Measure ΞL) [IsProbabilityMeasure PL]
    (hg4L : Integrable (fun ξ => ‖FL.g ξ 0‖ ^ 4) PL) {Φ : ΞL → EK → ℝ}
    (hΦm : Measurable fun p : ΞL × EK => Φ p.1 p.2) {A : ΞL → ℝ} (hA2 : MemLp A 2 PL) {Bc : ℝ}
    (hBc : 0 ≤ Bc) (hgr : ∀ ξ a, |Φ ξ a| ≤ A ξ + Bc * ‖a‖ ^ 2) : MemLp (PhiL F Φ) 2 PL := by
  have hμ := FL.hμ
  refine memLp_rE' F.C₀.QR PL (hΦm.comp (measurable_fst.prodMk FL.continuous_sol.measurable))
    (hA2.add ((memLp_gsq FL PL hg4L).const_mul (Bc * (2 / FL.μ ^ 2)))) (c₁ := 0)
    (c₂ := Bc * (2 / FL.μ ^ 2)) (by positivity) fun ξ z => ?_
  have h1 := hgr ξ (FL.sol ξ z)
  have h2 := mul_le_mul_of_nonneg_left (sol_sq_le FL ξ z) hBc
  simp only [Pi.add_apply]
  nlinarith

/-- **`thm:obs-w2`(iii), mean error with random row inputs: the general reduction (`L`-rows).** -/
theorem joint_gen_L [Nonempty K] [Nonempty ι] [Nonempty κ] (F : IIDFam Q FL FR Λ N)
    (PL : Measure ΞL) (PR : Measure ΞR) [IsProbabilityMeasure PL] [IsProbabilityMeasure PR]
    (hg4L : Integrable (fun ξ => ‖FL.g ξ 0‖ ^ 4) PL) (hg4R : Integrable (fun ς => ‖FR.g ς 0‖ ^ 4) PR)
    (Φ : ΞL → EK → ℝ) (hΦm : Measurable fun p : ΞL × EK => Φ p.1 p.2) (hΦc : ∀ ξ, Continuous (Φ ξ))
    {A : ΞL → ℝ} (hA0 : ∀ ξ, 0 ≤ A ξ) (hA2 : MemLp A 2 PL) {Bc : ℝ} (hBc : 0 ≤ Bc)
    (hgr : ∀ ξ a, |Φ ξ a| ≤ A ξ + Bc * ‖a‖ ^ 2)
    {U : (ι → ΞL) × (κ → ΞR) → ℝ}
    (hUi : Integrable U ((Measure.pi fun _ : ι => PL).prod (Measure.pi fun _ : κ => PR)))
    (hU0 : ∀ w, 0 ≤ U w) (G : Set ((ι → ΞL) × (κ → ΞR))) {ε : ℝ} (hε0 : 0 ≤ ε)
    (hε : ((Measure.pi fun _ : ι => PL).prod (Measure.pi fun _ : κ => PR)) Gᶜ ≤ ENNReal.ofReal ε)
    (hq : ∀ w ∈ G, |∫ g, nR⁻¹ * ∑ i, Φ (w.1 i) (rowL (Sum.inl i) ((F.m w).X (θs 1 g))) ∂γ -
        ∫ g, nR⁻¹ * ∑ i, Φ (w.1 i) (rowL (Sum.inl i) ((F.m w).X (θs 0 g))) ∂γ| ≤ U w) :
    |∫ p, nR⁻¹ * ∑ i, Φ (p.1.1 i) (rowL (Sum.inl i) ((F.m p.1).X (θs 1 p.2)))
        ∂(((Measure.pi fun _ : ι => PL).prod (Measure.pi fun _ : κ => PR)).prod γ) -
        ∫ x, PhiL F Φ x ∂PL| ≤
      ∫ w, U w ∂((Measure.pi fun _ : ι => PL).prod (Measure.pi fun _ : κ => PR)) + Q.s * ε +
        (2 * ∫ x, A x ^ 2 ∂PL + 2 * Bc ^ 2 * MG F PL PR) / Q.s := by
  set μL := Measure.pi fun _ : ι => PL
  set μR := Measure.pi fun _ : κ => PR
  set μW := μL.prod μR
  have hs := Q.s_pos
  have hn := nR_pos Q
  have hpg : ∀ ξ, PolyGrowth (Φ ξ) := fun ξ => pg_of_quad (hA0 ξ) hBc (hgr ξ)
  set ζ : ℝ → ((ι → ΞL) × (κ → ΞR)) × (Fin (N + 1) → ℝ) → ℝ := fun s p =>
    nR⁻¹ * ∑ i, Φ (p.1.1 i) (rowL (Sum.inl i) ((F.m p.1).X (θs s p.2))) with hζ
  have hζc : ∀ s, Measurable (ζ s) := fun s => by
    have hX : Continuous fun p : ((ι → ΞL) × (κ → ΞR)) × (Fin (N + 1) → ℝ) => (F.m p.1).X (θs s p.2) :=
      F.continuous_X.comp (continuous_fst.prodMk ((continuous_thS (N := N) s).comp continuous_snd))
    exact measurable_const.mul (Finset.measurable_sum _ fun i _ =>
      hΦm.comp (((measurable_pi_apply i).comp (measurable_fst.comp measurable_fst)).prodMk
        ((rowL _).continuous.comp hX).measurable))
  set Ab : (ι → ΞL) × (κ → ΞR) → ℝ := fun w => nR⁻¹ * ∑ i, A (w.1 i)
  set A2 : (ι → ΞL) × (κ → ΞR) → ℝ := fun w => nR⁻¹ * ∑ i, A (w.1 i) ^ 2
  obtain ⟨hAbi, -⟩ := avgL_int (ι := ι) (κ := κ) PL PR (hA2.integrable one_le_two)
  obtain ⟨hA2i, hA2e⟩ := avgL_int (ι := ι) (κ := κ) PL PR hA2.integrable_sq
  obtain ⟨hGi, hGe⟩ := G4_int (ι := ι) (κ := κ) PL PR F hg4L hg4R
  have hzw := fun s (hs : s ∈ Set.Icc (0:ℝ) 1) w => zeta_w F hΦc hBc hgr w hs
  have hs0 : (0:ℝ) ∈ Set.Icc (0:ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hs1 : (1:ℝ) ∈ Set.Icc (0:ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hζi : ∀ s ∈ Set.Icc (0:ℝ) 1, Integrable (ζ s) (μW.prod γ) := fun s hs' => by
    refine (integrable_prod_iff (hζc s).aestronglyMeasurable).2
      ⟨Filter.Eventually.of_forall fun w => (hzw s hs' w).1, ?_⟩
    refine Integrable.mono' (hAbi.add ((integrable_const 1).add hGi |>.const_mul Bc))
      (hζc s).aestronglyMeasurable.norm.integral_prod_right' (Filter.Eventually.of_forall fun w => ?_)
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    simp_rw [Real.norm_eq_abs]
    refine (hzw s hs' w).2.trans ?_
    have := sqrt_le_one_add (G4_nonneg F w)
    simp only [Ab, Pi.add_apply]
    nlinarith [mul_le_mul_of_nonneg_left this hBc]
  set E : ℝ → (ι → ΞL) × (κ → ΞR) → ℝ := fun s w => ∫ g, ζ s (w, g) ∂γ with hE
  have hEi : ∀ s ∈ Set.Icc (0:ℝ) 1, Integrable (E s) μW := fun s hs' => (hζi s hs').integral_prod_left
  have hEb : ∀ s ∈ Set.Icc (0:ℝ) 1, ∀ w, |E s w| ≤ Ab w + Bc * Real.sqrt (G4 F w) := fun s hs' w =>
    (abs_integral_le_integral_abs).trans (hzw s hs' w).2
  have hI1 : ∫ p, ζ 1 p ∂(μW.prod γ) = ∫ w, E 1 w ∂μW := integral_prod _ (hζi 1 hs1)
  have hΦi : Integrable (PhiL F Φ) PL :=
    (memLp_PhiL F PL hg4L hΦm hA2 hBc hgr).integrable one_le_two
  have hI0 : ∫ w, E 0 w ∂μW = ∫ x, PhiL F Φ x ∂PL := by
    rw [integral_congr_ae (Filter.Eventually.of_forall fun w => E0_eq F hΦc hpg w)]
    exact (avgL_int (ι := ι) (κ := κ) PL PR hΦi).2
  set T := toMeasurable μW Gᶜ
  have hT : MeasurableSet T := measurableSet_toMeasurable _ _
  set H : (ι → ΞL) × (κ → ΞR) → ℝ := fun w => U w + Q.s * T.indicator (fun _ => (1:ℝ)) w +
    (8 * A2 w + 8 * Bc ^ 2 * G4 F w) / (4 * Q.s)
  have hpt : ∀ w, |E 1 w - E 0 w| ≤ H w := by
    intro w
    have hind0 : 0 ≤ T.indicator (fun _ => (1:ℝ)) w := Set.indicator_nonneg (fun _ _ => zero_le_one) _
    have hA20 : 0 ≤ A2 w := by
      simp only [A2]; exact mul_nonneg (inv_nonneg.2 hn.le) (sum_nonneg fun _ _ => sq_nonneg _)
    have hG0 := G4_nonneg F w
    have hlast : 0 ≤ (8 * A2 w + 8 * Bc ^ 2 * G4 F w) / (4 * Q.s) := by positivity
    by_cases hw : w ∈ G
    · have := hq w hw
      simp only [H]
      have : 0 ≤ Q.s * T.indicator (fun _ => (1:ℝ)) w := mul_nonneg hs.le hind0
      linarith
    · have hwT : w ∈ T := subset_toMeasurable _ _ hw
      have hi : T.indicator (fun _ => (1:ℝ)) w = 1 := Set.indicator_of_mem hwT _
      set d := |E 1 w - E 0 w|
      have hd0 : 0 ≤ d := abs_nonneg _
      have hd : d ≤ 2 * (Ab w + Bc * Real.sqrt (G4 F w)) := by
        have := abs_sub (E 1 w) (E 0 w)
        linarith [hEb 1 hs1 w, hEb 0 hs0 w]
      have hAb : Ab w ^ 2 ≤ A2 w := avg_sq_le (fun i => A (w.1 i))
      have hAb0 : 0 ≤ Ab w := mul_nonneg (inv_nonneg.2 hn.le) (sum_nonneg fun i _ => hA0 _)
      have hsq : (Bc * Real.sqrt (G4 F w)) ^ 2 = Bc ^ 2 * G4 F w := by
        rw [mul_pow, Real.sq_sqrt hG0]
      have hd2 : d ^ 2 ≤ 8 * A2 w + 8 * Bc ^ 2 * G4 F w := by
        have h0 : 0 ≤ Bc * Real.sqrt (G4 F w) := mul_nonneg hBc (Real.sqrt_nonneg _)
        have : d ^ 2 ≤ (2 * (Ab w + Bc * Real.sqrt (G4 F w))) ^ 2 := pow_le_pow_left₀ hd0 hd 2
        nlinarith [sq_nonneg (Ab w - Bc * Real.sqrt (G4 F w))]
      have ham : d ≤ Q.s + d ^ 2 / (4 * Q.s) := by
        rw [← sub_nonneg]
        have e : Q.s + d ^ 2 / (4 * Q.s) - d = (d - 2 * Q.s) ^ 2 / (4 * Q.s) := by field_simp; ring
        rw [e]; positivity
      have : d ^ 2 / (4 * Q.s) ≤ (8 * A2 w + 8 * Bc ^ 2 * G4 F w) / (4 * Q.s) :=
        div_le_div_of_nonneg_right hd2 (by positivity)
      simp only [H, hi, mul_one]
      linarith [hU0 w]
  have hindi : Integrable (T.indicator fun _ => (1:ℝ)) μW := (integrable_const (1:ℝ)).indicator hT
  have j1 : Integrable (fun w => U w + Q.s * T.indicator (fun _ => (1:ℝ)) w) μW :=
    hUi.add (hindi.const_mul _)
  have j2 : Integrable (fun w => (8 * A2 w + 8 * Bc ^ 2 * G4 F w) / (4 * Q.s)) μW :=
    ((hA2i.const_mul 8).add (hGi.const_mul _)).div_const _
  have hHi : Integrable H μW := j1.add j2
  have hint : ∫ w, H w ∂μW = ∫ w, U w ∂μW + Q.s * μW.real T +
      (8 * ∫ x, A x ^ 2 ∂PL + 8 * Bc ^ 2 * MG F PL PR) / (4 * Q.s) := by
    simp only [H]
    have k1 : ∫ w, 8 * A2 w ∂μW = 8 * ∫ x, A x ^ 2 ∂PL := by
      rw [integral_const_mul]; simp only [A2]; rw [hA2e]
    have k2 : ∫ w, 8 * Bc ^ 2 * G4 F w ∂μW = 8 * Bc ^ 2 * MG F PL PR := by
      rw [integral_const_mul, hGe]
    rw [integral_add j1 j2, integral_add hUi (hindi.const_mul _), integral_const_mul (Q.s),
      integral_indicator_const _ hT, integral_div,
      integral_add (hA2i.const_mul 8) (hGi.const_mul _), k1, k2]
    simp
  have hbad : μW.real T ≤ ε := by
    rw [measureReal_def, measure_toMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal hε0 hε
  have hmain : |∫ w, E 1 w ∂μW - ∫ w, E 0 w ∂μW| ≤ ∫ w, H w ∂μW := by
    rw [← integral_sub (hEi 1 hs1) (hEi 0 hs0)]
    exact (abs_integral_le_integral_abs).trans
      (integral_mono ((hEi 1 hs1).sub (hEi 0 hs0)).abs hHi hpt)
  rw [← hI0]
  change |∫ p, ζ 1 p ∂(μW.prod γ) - _| ≤ _
  rw [hI1]
  refine hmain.trans ?_
  rw [hint]
  have := mul_le_mul_of_nonneg_left hbad hs.le
  have e : (8 * ∫ x, A x ^ 2 ∂PL + 8 * Bc ^ 2 * MG F PL PR) / (4 * Q.s) =
      (2 * ∫ x, A x ^ 2 ∂PL + 2 * Bc ^ 2 * MG F PL PR) / Q.s := by field_simp; ring
  linarith


/-- The `R`-row target `Φ̄_R(ς) = E_z Φ(ς, sol(ς, z))`, `z ∼ N(0, αQ_L)`. -/
noncomputable def PhiR (F : IIDFam Q FL FR Λ N) (Φ : ΞR → EK → ℝ) : ΞR → ℝ :=
  rE (Q.α • F.C₀.QL) (fun x z => Φ x (FR.sol x z))

/-- For each `w`: the `g`-integrand is integrable and `E_g|ζ_s| ≤ n⁻¹Σ_i A(ξ_i) + B M_G(w)^{1/2}`. -/
lemma zeta_wR (F : IIDFam Q FL FR Λ N) {Φ : ΞR → EK → ℝ} (hΦc : ∀ ξ, Continuous (Φ ξ))
    {A : ΞR → ℝ} {Bc : ℝ} (hBc : 0 ≤ Bc) (hgr : ∀ ξ a, |Φ ξ a| ≤ A ξ + Bc * ‖a‖ ^ 2)
    (w : (ι → ΞL) × (κ → ΞR)) {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) :
    Integrable (fun g => pR⁻¹ * ∑ j, Φ (w.2 j) (rowL (Sum.inr j) ((F.m w).X (θs s g)))) γ ∧
      ∫ g, |pR⁻¹ * ∑ j, Φ (w.2 j) (rowL (Sum.inr j) ((F.m w).X (θs s g)))| ∂γ ≤
        pR⁻¹ * ∑ j, A (w.2 j) + Q.α * Bc * Real.sqrt (G4 F w) := by
  have hsp := Q.s_pos
  set c := ‖(F.m w).gf 0‖ / Q.s
  have hc : 0 ≤ c := div_nonneg (norm_nonneg _) hsp.le
  have hf0 : ‖(F.m w).gf 0‖ ≤ c * Real.sqrt nR := le_of_eq (by
    simp only [c]; change _ = _ / Q.s * Q.s; field_simp)
  obtain ⟨hI2, hM2⟩ := W2_bd (F.C w) Q hc hf0 hs
  have hcz : Continuous fun g => pR⁻¹ * ∑ j, Φ (w.2 j) (rowL (Sum.inr j) ((F.m w).X (θs s g))) :=
    continuous_const.mul (continuous_finsetSum _ fun j _ =>
      (hΦc _).comp ((rowL _).continuous.comp (continuous_X_s (m := F.m w) s)))
  have hb := fun g => zeta_leR (Q := Q) (Φ := fun j => Φ (w.2 j)) (A := fun j => A (w.2 j)) hBc
    (fun j a => hgr _ a) ((F.m w).X (θs s g))
  have hdom : Integrable (fun g => pR⁻¹ * ∑ j, A (w.2 j) + Q.α * Bc * (1 + ‖(F.m w).X (θs s g)‖ / Q.s) ^ 2) γ :=
    (integrable_const _).add (hI2.const_mul (Q.α * Bc))
  have hI : Integrable (fun g => pR⁻¹ * ∑ j, Φ (w.2 j) (rowL (Sum.inr j) ((F.m w).X (θs s g)))) γ :=
    Integrable.mono' hdom hcz.aestronglyMeasurable
      (Filter.Eventually.of_forall fun g => by rw [Real.norm_eq_abs]; exact hb g)
  refine ⟨hI, ?_⟩
  calc ∫ g, |pR⁻¹ * ∑ j, Φ (w.2 j) (rowL (Sum.inr j) ((F.m w).X (θs s g)))| ∂γ ≤
        ∫ g, (pR⁻¹ * ∑ j, A (w.2 j) + Q.α * Bc * (1 + ‖(F.m w).X (θs s g)‖ / Q.s) ^ 2) ∂γ :=
        integral_mono hI.abs hdom hb
    _ = pR⁻¹ * ∑ j, A (w.2 j) + Q.α * Bc * ∫ g, (1 + ‖(F.m w).X (θs s g)‖ / Q.s) ^ 2 ∂γ := by
        rw [integral_add (integrable_const _) (hI2.const_mul (Q.α * Bc)), integral_const, integral_const_mul]
        simp
    _ ≤ pR⁻¹ * ∑ j, A (w.2 j) + Q.α * Bc * Real.sqrt (G4 F w) := by
        have := hM2.trans (Real.sqrt_le_sqrt (M4_le_G4 F w))
        nlinarith [mul_le_mul_of_nonneg_left this (mul_nonneg Q.hα.le hBc)]

/-- **`E_g ζ(x₀) = p⁻¹Σ_j Φ̄_R(ς_j)`**. -/
lemma E0_eqR (F : IIDFam Q FL FR Λ N) {Φ : ΞR → EK → ℝ} (hΦc : ∀ ξ, Continuous (Φ ξ))
    (hpg : ∀ ξ, PolyGrowth (Φ ξ)) (w : (ι → ΞL) × (κ → ΞR)) :
    ∫ g, pR⁻¹ * ∑ j, Φ (w.2 j) (rowL (Sum.inr j) ((F.m w).X (θs 0 g))) ∂γ =
      pR⁻¹ * ∑ j, PhiR F Φ (w.2 j) := by
  have hc : ∀ ξ, Continuous (Φ ξ) := hΦc
  simp_rw [rowL_X (F.R w) _ (thS0_fst _)]
  rw [integral_const_mul, integral_finsetSum _ fun j _ =>
    int_X_comp ((F.R w).rowModel (Sum.inr j)) (hpg (w.2 j)) (hc _) ⟨le_rfl, zero_le_one⟩]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  have e : ∫ g, Φ (w.2 j) (((F.R w).rowModel (Sum.inr j)).X (θs 0 g)) ∂γ =
      ∫ g, Φ (w.2 j) (xr (F.R w) (Sum.inr j) g) ∂γ := rfl
  rw [e]
  simp_rw [xr_R (F.RI w)]
  refine (integral_noise _ (F := fun z => Φ (w.2 j) (FR.sol (w.2 j) z))
    ((hΦc _).comp (FR.continuous_sol.comp (continuous_const.prodMk continuous_id))).aestronglyMeasurable).trans ?_
  rw [noiseCov_R (F.C w), np_ratio Q, F.hQL w]; rfl

lemma memLp_PhiR (F : IIDFam Q FL FR Λ N) (PR : Measure ΞR) [IsProbabilityMeasure PR]
    (hg4R : Integrable (fun ξ => ‖FR.g ξ 0‖ ^ 4) PR) {Φ : ΞR → EK → ℝ}
    (hΦm : Measurable fun p : ΞR × EK => Φ p.1 p.2) {A : ΞR → ℝ} (hA2 : MemLp A 2 PR) {Bc : ℝ}
    (hBc : 0 ≤ Bc) (hgr : ∀ ξ a, |Φ ξ a| ≤ A ξ + Bc * ‖a‖ ^ 2) : MemLp (PhiR F Φ) 2 PR := by
  have hμ := FR.hμ
  refine memLp_rE' (Q.α • F.C₀.QL) PR (hΦm.comp (measurable_fst.prodMk FR.continuous_sol.measurable))
    (hA2.add ((memLp_gsq FR PR hg4R).const_mul (Bc * (2 / FR.μ ^ 2)))) (c₁ := 0)
    (c₂ := Bc * (2 / FR.μ ^ 2)) (by positivity) fun ξ z => ?_
  have h1 := hgr ξ (FR.sol ξ z)
  have h2 := mul_le_mul_of_nonneg_left (sol_sq_le FR ξ z) hBc
  simp only [Pi.add_apply]
  nlinarith

/-- **`thm:obs-w2`(iii), mean error with random row inputs: the general reduction (`R`-rows).** -/
theorem joint_gen_R [Nonempty K] [Nonempty ι] [Nonempty κ] (F : IIDFam Q FL FR Λ N)
    (PL : Measure ΞL) (PR : Measure ΞR) [IsProbabilityMeasure PL] [IsProbabilityMeasure PR]
    (hg4L : Integrable (fun ξ => ‖FL.g ξ 0‖ ^ 4) PL) (hg4R : Integrable (fun ς => ‖FR.g ς 0‖ ^ 4) PR)
    (Φ : ΞR → EK → ℝ) (hΦm : Measurable fun p : ΞR × EK => Φ p.1 p.2) (hΦc : ∀ ξ, Continuous (Φ ξ))
    {A : ΞR → ℝ} (hA0 : ∀ ξ, 0 ≤ A ξ) (hA2 : MemLp A 2 PR) {Bc : ℝ} (hBc : 0 ≤ Bc)
    (hgr : ∀ ξ a, |Φ ξ a| ≤ A ξ + Bc * ‖a‖ ^ 2)
    {U : (ι → ΞL) × (κ → ΞR) → ℝ}
    (hUi : Integrable U ((Measure.pi fun _ : ι => PL).prod (Measure.pi fun _ : κ => PR)))
    (hU0 : ∀ w, 0 ≤ U w) (G : Set ((ι → ΞL) × (κ → ΞR))) {ε : ℝ} (hε0 : 0 ≤ ε)
    (hε : ((Measure.pi fun _ : ι => PL).prod (Measure.pi fun _ : κ => PR)) Gᶜ ≤ ENNReal.ofReal ε)
    (hq : ∀ w ∈ G, |∫ g, pR⁻¹ * ∑ j, Φ (w.2 j) (rowL (Sum.inr j) ((F.m w).X (θs 1 g))) ∂γ -
        ∫ g, pR⁻¹ * ∑ j, Φ (w.2 j) (rowL (Sum.inr j) ((F.m w).X (θs 0 g))) ∂γ| ≤ U w) :
    |∫ p, pR⁻¹ * ∑ j, Φ (p.1.2 j) (rowL (Sum.inr j) ((F.m p.1).X (θs 1 p.2)))
        ∂(((Measure.pi fun _ : ι => PL).prod (Measure.pi fun _ : κ => PR)).prod γ) -
        ∫ x, PhiR F Φ x ∂PR| ≤
      ∫ w, U w ∂((Measure.pi fun _ : ι => PL).prod (Measure.pi fun _ : κ => PR)) + Q.s * ε +
        (2 * ∫ x, A x ^ 2 ∂PR + 2 * (Q.α * Bc) ^ 2 * MG F PL PR) / Q.s := by
  set μL := Measure.pi fun _ : ι => PL
  set μR := Measure.pi fun _ : κ => PR
  set μW := μL.prod μR
  have hs := Q.s_pos
  have hn := nR_pos Q
  have hpg : ∀ ξ, PolyGrowth (Φ ξ) := fun ξ => pg_of_quad (hA0 ξ) hBc (hgr ξ)
  set Bα := Q.α * Bc with hBα_def
  have hBα : 0 ≤ Bα := mul_nonneg Q.hα.le hBc
  set ζ : ℝ → ((ι → ΞL) × (κ → ΞR)) × (Fin (N + 1) → ℝ) → ℝ := fun s p =>
    pR⁻¹ * ∑ j, Φ (p.1.2 j) (rowL (Sum.inr j) ((F.m p.1).X (θs s p.2))) with hζ
  have hζc : ∀ s, Measurable (ζ s) := fun s => by
    have hX : Continuous fun p : ((ι → ΞL) × (κ → ΞR)) × (Fin (N + 1) → ℝ) => (F.m p.1).X (θs s p.2) :=
      F.continuous_X.comp (continuous_fst.prodMk ((continuous_thS (N := N) s).comp continuous_snd))
    exact measurable_const.mul (Finset.measurable_sum _ fun j _ =>
      hΦm.comp (((measurable_pi_apply j).comp (measurable_snd.comp measurable_fst)).prodMk
        ((rowL _).continuous.comp hX).measurable))
  set Ab : (ι → ΞL) × (κ → ΞR) → ℝ := fun w => pR⁻¹ * ∑ j, A (w.2 j)
  set A2 : (ι → ΞL) × (κ → ΞR) → ℝ := fun w => pR⁻¹ * ∑ j, A (w.2 j) ^ 2
  obtain ⟨hAbi, -⟩ := avgR_int (ι := ι) (κ := κ) PL PR (hA2.integrable one_le_two)
  obtain ⟨hA2i, hA2e⟩ := avgR_int (ι := ι) (κ := κ) PL PR hA2.integrable_sq
  obtain ⟨hGi, hGe⟩ := G4_int (ι := ι) (κ := κ) PL PR F hg4L hg4R
  have hzw := fun s (hs : s ∈ Set.Icc (0:ℝ) 1) w => zeta_wR F hΦc hBc hgr w hs
  have hs0 : (0:ℝ) ∈ Set.Icc (0:ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hs1 : (1:ℝ) ∈ Set.Icc (0:ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hζi : ∀ s ∈ Set.Icc (0:ℝ) 1, Integrable (ζ s) (μW.prod γ) := fun s hs' => by
    refine (integrable_prod_iff (hζc s).aestronglyMeasurable).2
      ⟨Filter.Eventually.of_forall fun w => (hzw s hs' w).1, ?_⟩
    refine Integrable.mono' (hAbi.add ((integrable_const 1).add hGi |>.const_mul Bα))
      (hζc s).aestronglyMeasurable.norm.integral_prod_right' (Filter.Eventually.of_forall fun w => ?_)
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    simp_rw [Real.norm_eq_abs]
    refine (hzw s hs' w).2.trans ?_
    have := sqrt_le_one_add (G4_nonneg F w)
    simp only [Ab, Pi.add_apply]
    nlinarith [mul_le_mul_of_nonneg_left this hBα]
  set E : ℝ → (ι → ΞL) × (κ → ΞR) → ℝ := fun s w => ∫ g, ζ s (w, g) ∂γ with hE
  have hEi : ∀ s ∈ Set.Icc (0:ℝ) 1, Integrable (E s) μW := fun s hs' => (hζi s hs').integral_prod_left
  have hEb : ∀ s ∈ Set.Icc (0:ℝ) 1, ∀ w, |E s w| ≤ Ab w + Bα * Real.sqrt (G4 F w) := fun s hs' w =>
    (abs_integral_le_integral_abs).trans (hzw s hs' w).2
  have hI1 : ∫ p, ζ 1 p ∂(μW.prod γ) = ∫ w, E 1 w ∂μW := integral_prod _ (hζi 1 hs1)
  have hΦi : Integrable (PhiR F Φ) PR :=
    (memLp_PhiR F PR hg4R hΦm hA2 hBc hgr).integrable one_le_two
  have hI0 : ∫ w, E 0 w ∂μW = ∫ x, PhiR F Φ x ∂PR := by
    rw [integral_congr_ae (Filter.Eventually.of_forall fun w => E0_eqR F hΦc hpg w)]
    exact (avgR_int (ι := ι) (κ := κ) PL PR hΦi).2
  set T := toMeasurable μW Gᶜ
  have hT : MeasurableSet T := measurableSet_toMeasurable _ _
  set H : (ι → ΞL) × (κ → ΞR) → ℝ := fun w => U w + Q.s * T.indicator (fun _ => (1:ℝ)) w +
    (8 * A2 w + 8 * Bα ^ 2 * G4 F w) / (4 * Q.s)
  have hpt : ∀ w, |E 1 w - E 0 w| ≤ H w := by
    intro w
    have hind0 : 0 ≤ T.indicator (fun _ => (1:ℝ)) w := Set.indicator_nonneg (fun _ _ => zero_le_one) _
    have hA20 : 0 ≤ A2 w := by
      simp only [A2]; exact mul_nonneg (inv_nonneg.2 (pR_pos Q).le) (sum_nonneg fun _ _ => sq_nonneg _)
    have hG0 := G4_nonneg F w
    have hlast : 0 ≤ (8 * A2 w + 8 * Bα ^ 2 * G4 F w) / (4 * Q.s) := by positivity
    by_cases hw : w ∈ G
    · have := hq w hw
      simp only [H]
      have : 0 ≤ Q.s * T.indicator (fun _ => (1:ℝ)) w := mul_nonneg hs.le hind0
      linarith
    · have hwT : w ∈ T := subset_toMeasurable _ _ hw
      have hi : T.indicator (fun _ => (1:ℝ)) w = 1 := Set.indicator_of_mem hwT _
      set d := |E 1 w - E 0 w|
      have hd0 : 0 ≤ d := abs_nonneg _
      have hd : d ≤ 2 * (Ab w + Bα * Real.sqrt (G4 F w)) := by
        have := abs_sub (E 1 w) (E 0 w)
        linarith [hEb 1 hs1 w, hEb 0 hs0 w]
      have hAb : Ab w ^ 2 ≤ A2 w := avg_sq_le (fun j => A (w.2 j))
      have hAb0 : 0 ≤ Ab w := mul_nonneg (inv_nonneg.2 (pR_pos Q).le) (sum_nonneg fun i _ => hA0 _)
      have hsq : (Bα * Real.sqrt (G4 F w)) ^ 2 = Bα ^ 2 * G4 F w := by
        rw [mul_pow, Real.sq_sqrt hG0]
      have hd2 : d ^ 2 ≤ 8 * A2 w + 8 * Bα ^ 2 * G4 F w := by
        have h0 : 0 ≤ Bα * Real.sqrt (G4 F w) := mul_nonneg hBα (Real.sqrt_nonneg _)
        have : d ^ 2 ≤ (2 * (Ab w + Bα * Real.sqrt (G4 F w))) ^ 2 := pow_le_pow_left₀ hd0 hd 2
        nlinarith [sq_nonneg (Ab w - Bα * Real.sqrt (G4 F w))]
      have ham : d ≤ Q.s + d ^ 2 / (4 * Q.s) := by
        rw [← sub_nonneg]
        have e : Q.s + d ^ 2 / (4 * Q.s) - d = (d - 2 * Q.s) ^ 2 / (4 * Q.s) := by field_simp; ring
        rw [e]; positivity
      have : d ^ 2 / (4 * Q.s) ≤ (8 * A2 w + 8 * Bα ^ 2 * G4 F w) / (4 * Q.s) :=
        div_le_div_of_nonneg_right hd2 (by positivity)
      simp only [H, hi, mul_one]
      linarith [hU0 w]
  have hindi : Integrable (T.indicator fun _ => (1:ℝ)) μW := (integrable_const (1:ℝ)).indicator hT
  have j1 : Integrable (fun w => U w + Q.s * T.indicator (fun _ => (1:ℝ)) w) μW :=
    hUi.add (hindi.const_mul _)
  have j2 : Integrable (fun w => (8 * A2 w + 8 * Bα ^ 2 * G4 F w) / (4 * Q.s)) μW :=
    ((hA2i.const_mul 8).add (hGi.const_mul _)).div_const _
  have hHi : Integrable H μW := j1.add j2
  have hint : ∫ w, H w ∂μW = ∫ w, U w ∂μW + Q.s * μW.real T +
      (8 * ∫ x, A x ^ 2 ∂PR + 8 * Bα ^ 2 * MG F PL PR) / (4 * Q.s) := by
    simp only [H]
    have k1 : ∫ w, 8 * A2 w ∂μW = 8 * ∫ x, A x ^ 2 ∂PR := by
      rw [integral_const_mul]; simp only [A2]; rw [hA2e]
    have k2 : ∫ w, 8 * Bα ^ 2 * G4 F w ∂μW = 8 * Bα ^ 2 * MG F PL PR := by
      rw [integral_const_mul, hGe]
    rw [integral_add j1 j2, integral_add hUi (hindi.const_mul _), integral_const_mul (Q.s),
      integral_indicator_const _ hT, integral_div,
      integral_add (hA2i.const_mul 8) (hGi.const_mul _), k1, k2]
    simp
  have hbad : μW.real T ≤ ε := by
    rw [measureReal_def, measure_toMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal hε0 hε
  have hmain : |∫ w, E 1 w ∂μW - ∫ w, E 0 w ∂μW| ≤ ∫ w, H w ∂μW := by
    rw [← integral_sub (hEi 1 hs1) (hEi 0 hs0)]
    exact (abs_integral_le_integral_abs).trans
      (integral_mono ((hEi 1 hs1).sub (hEi 0 hs0)).abs hHi hpt)
  rw [← hI0]
  change |∫ p, ζ 1 p ∂(μW.prod γ) - _| ≤ _
  rw [hI1]
  refine hmain.trans ?_
  rw [hint]
  have := mul_le_mul_of_nonneg_left hbad hs.le
  have e : (8 * ∫ x, A x ^ 2 ∂PR + 8 * Bα ^ 2 * MG F PL PR) / (4 * Q.s) =
      (2 * ∫ x, A x ^ 2 ∂PR + 2 * Bα ^ 2 * MG F PL PR) / Q.s := by field_simp; ring
  linarith


/-! ### The good gradient event and the quenched inputs -/

/-- `n⁻¹Σ‖∇f_L(0;ξ_i)‖² < E‖∇f_L(0;ξ)‖² + 1` and the same for the `R`-rows. -/
def Ggood (Q : Consts ι κ) (FL : RowSide ΞL K) (FR : RowSide ΞR K) (PL : Measure ΞL) (PR : Measure ΞR) :
    Set ((ι → ΞL) × (κ → ΞR)) :=
  {w | ∑ i, ‖FL.g (w.1 i) 0‖ ^ 2 < Real.sqrt (∫ x, ‖FL.g x 0‖ ^ 2 ∂PL + 1) ^ 2 * nR ∧
    ∑ j, ‖FR.g (w.2 j) 0‖ ^ 2 < Real.sqrt (∫ x, ‖FR.g x 0‖ ^ 2 ∂PR + 1) ^ 2 * pR}

lemma Ggood_bad [Nonempty ι] [Nonempty κ] (PL : Measure ΞL) (PR : Measure ΞR) [IsProbabilityMeasure PL]
    [IsProbabilityMeasure PR]
    (hg4L : Integrable (fun ξ => ‖FL.g ξ 0‖ ^ 4) PL) (hg4R : Integrable (fun ς => ‖FR.g ς 0‖ ^ 4) PR) :
    ((Measure.pi fun _ : ι => PL).prod (Measure.pi fun _ : κ => PR)) (Ggood Q FL FR PL PR)ᶜ ≤
      ENNReal.ofReal (VG (ι := ι) (κ := κ) FL FR PL PR) := by
  have h1 := (prod_bad_le (Measure.pi fun _ : ι => PL) (Measure.pi fun _ : κ => PR)
    (fun ξ => ∑ i, ‖FL.g (ξ i) 0‖ ^ 2 < Real.sqrt (∫ x, ‖FL.g x 0‖ ^ 2 ∂PL + 1) ^ 2 * nR)
    (fun ς => ∑ j, ‖FR.g (ς j) 0‖ ^ 2 < Real.sqrt (∫ x, ‖FR.g x 0‖ ^ 2 ∂PR + 1) ^ 2 * pR)).trans
    (add_le_add (grad_cheb (τ := ι) FL PL hg4L) (grad_cheb (τ := κ) FR PR hg4R))
  rw [← ENNReal.ofReal_add (div_nonneg (variance_nonneg _ _) (Nat.cast_nonneg _))
    (div_nonneg (variance_nonneg _ _) (Nat.cast_nonneg _))] at h1
  exact h1

lemma Ggood_hyps [Nonempty K] (F : IIDFam Q FL FR Λ N) (PL : Measure ΞL) (PR : Measure ΞR)
    {w : (ι → ΞL) × (κ → ΞR)} (hw : w ∈ Ggood Q FL FR PL PR) :
    ‖(F.m w).gf 0‖ ≤ cG Q FL FR PL PR * Real.sqrt nR ∧
      ∀ s ∈ Set.Icc (0:ℝ) 1, ‖βv (F.C w) s‖ + Q.s⁻¹ ≤
        ((1 + Q.s * ‖βv (F.C w) 0‖) * Real.exp (Kbc F.C₀ Q K (cG Q FL FR PL PR))) * Q.s⁻¹ := by
  obtain ⟨hgL, hgR⟩ := hw
  have hc₀ : 0 ≤ cG Q FL FR PL PR := Real.sqrt_nonneg _
  have hf0 := gf0_of_rows Q (F.RI w) hc₀ (hg0_of (Q := Q) hgL hgR)
  have hs := Q.s_pos
  have hD : 0 ≤ Q.s * ‖βv (F.C w) 0‖ := by positivity
  have h0 : ‖βv (F.C w) 0‖ ≤ (Q.s * ‖βv (F.C w) 0‖) * Q.s⁻¹ := le_of_eq (by field_simp)
  have hB := hB_of_start (F.H w) hc₀ hf0 hD h0
  rw [F.Kbc_eq] at hB
  exact ⟨hf0, hB⟩

lemma sVG (Q : Consts ι κ) (VL VR V : ℝ) :
    Q.s * (VL / nR + VR / pR + V / nR) = (VL + Q.α * VR + V) / Q.s := by
  have hn := nR_pos Q; have hp := pR_pos Q; have hs := Q.s_pos
  have h2 : Q.s ^ 2 = nR := Q.s_sq
  have hr : nR / pR = Q.α := np_ratio Q
  rw [← hr]; field_simp; rw [h2]

/-! ### Instance 1: the first case, unbounded test functions -/

/-- **`thm:obs-w2`(iii), mean error with random row inputs, first case, `L`-rows** (annealed), for every row
function `φ` (no boundedness): `|E n⁻¹Σ_i φ(ℓ_i(x₁)) − E φ(ℓ*)| ≤ K/√n` with
`K = K_O(c₀, e^K(1+V_β)) + V_L + αV_R + 2(|φ(0)|+h₁)² + 2(h₁+h₂)² M_G`. -/
theorem joint_mean_L' [Nonempty K] [Nonempty ι] [Nonempty κ] (F : IIDFam Q FL FR Λ N)
    (PL : Measure ΞL) (PR : Measure ΞR) [IsProbabilityMeasure PL] [IsProbabilityMeasure PR]
    (fp : PopFP F.C₀ Q FL FR PL PR)
    (hg4L : Integrable (fun ξ => ‖FL.g ξ 0‖ ^ 4) PL) (hg4R : Integrable (fun ς => ‖FR.g ς 0‖ ^ 4) PR)
    (φ : RowFn K) (hF1 : Real.sqrt 2 * φ.h₁ ≤ Q.φ₁) (hF2 : Real.sqrt 2 * φ.h₂ ≤ Q.φ₁)
    (hF3 : φ.h₂ ≤ Q.φ₂) :
    |∫ p, nR⁻¹ * ∑ i, φ.φ (rowL (Sum.inl i) ((F.m p.1).X (θs 1 p.2)))
        ∂(((Measure.pi fun _ : ι => PL).prod (Measure.pi fun _ : κ => PR)).prod γ) -
        ∫ x, Φbar FL F.C₀.QR φ x ∂PL| ≤
      (KOE F.C₀ Q K (cG Q FL FR PL PR) (Real.exp (Kbc F.C₀ Q K (cG Q FL FR PL PR)) * (1 + Vβ F PL PR)) +
        variance (fun x => ‖FL.g x 0‖ ^ 2) PL + Q.α * variance (fun x => ‖FR.g x 0‖ ^ 2) PR +
        2 * (|φ.φ 0| + φ.h₁) ^ 2 + 2 * (φ.h₁ + φ.h₂) ^ 2 * MG F PL PR) / Q.s := by
  set μW := (Measure.pi fun _ : ι => PL).prod (Measure.pi fun _ : κ => PR)
  set c₀ := cG Q FL FR PL PR
  have hc₀ : 0 ≤ c₀ := Real.sqrt_nonneg _
  have hs := Q.s_pos
  set Kb := Kbc F.C₀ Q K c₀
  obtain ⟨hA0, hB0⟩ := AO_BO_nonneg (K := K) F.C₀ Q hc₀
  set A := AO F.C₀ Q K c₀
  set B := BO F.C₀ Q K c₀
  have heK := Real.exp_pos Kb
  have h1 := φ.h₁_nonneg; have h2 := φ.h₂_nonneg
  set U : (ι → ΞL) × (κ → ΞR) → ℝ := fun w => (A + B * Real.exp Kb) / Q.s + B * Real.exp Kb * Sβ F PL PR w
  have hSi := Sβ_int F PL PR hg4L hg4R
  have hUi : Integrable U μW := (integrable_const _).add (hSi.const_mul _)
  have hU0 : ∀ w, 0 ≤ U w := fun w => by have := Sβ_nonneg F PL PR w; positivity
  have hq : ∀ w ∈ Ggood Q FL FR PL PR,
      |∫ g, nR⁻¹ * ∑ i, (fun (_ : ΞL) a => φ.φ a) (w.1 i) (rowL (Sum.inl i) ((F.m w).X (θs 1 g))) ∂γ -
        ∫ g, nR⁻¹ * ∑ i, (fun (_ : ΞL) a => φ.φ a) (w.1 i) (rowL (Sum.inl i) ((F.m w).X (θs 0 g))) ∂γ| ≤
        U w := by
    intro w hw
    obtain ⟨hf0, hB⟩ := Ggood_hyps F PL PR hw
    have hm := rowmean_LE (F.H w) hc₀ hf0 hB φ hF1 hF2 hF3
    rw [F.KOE_eq, KOE_affine] at hm
    have hβ := beta0_Sβ F fp w
    calc _ ≤ (A + B * ((1 + Q.s * ‖βv (F.C w) 0‖) * Real.exp Kb)) / Q.s := hm
      _ ≤ (A + B * ((1 + Q.s * Sβ F PL PR w) * Real.exp Kb)) / Q.s := by gcongr
      _ = U w := by simp only [U]; field_simp; ring
  have hcφ : Continuous fun p : ΞL × EK => (fun (_ : ΞL) a => φ.φ a) p.1 p.2 :=
    (continuous_rowFn φ).comp continuous_snd
  have main := joint_gen_L F PL PR hg4L hg4R (fun _ a => φ.φ a) hcφ.measurable
    (fun ξ => (continuous_rowFn φ))
    (A := fun _ => |φ.φ 0| + φ.h₁) (fun _ => by positivity) (memLp_const _) (Bc := φ.h₁ + φ.h₂)
    (by positivity) (fun _ a => φ.abs_le a) hUi hU0 (Ggood Q FL FR PL PR)
    (ε := VG (ι := ι) (κ := κ) FL FR PL PR)
    (add_nonneg (div_nonneg (variance_nonneg _ _) (Nat.cast_nonneg _))
      (div_nonneg (variance_nonneg _ _) (Nat.cast_nonneg _))) (Ggood_bad PL PR hg4L hg4R) hq
  have eΦ : PhiL F (fun _ a => φ.φ a) = Φbar FL F.C₀.QR φ := rfl
  rw [eΦ] at main
  refine main.trans (le_of_eq_of_le rfl ?_)
  have hSm := Sβ_mean F PL PR hg4L hg4R
  have hint : ∫ w, U w ∂μW = (A + B * Real.exp Kb) / Q.s + B * Real.exp Kb * ∫ w, Sβ F PL PR w ∂μW := by
    simp only [U]
    rw [integral_add (integrable_const _) (hSi.const_mul _), integral_const, integral_const_mul]
    simp [μW]
  have hA2 : ∫ x : ΞL, (|φ.φ 0| + φ.h₁) ^ 2 ∂PL = (|φ.φ 0| + φ.h₁) ^ 2 := by simp
  rw [hint, hA2]
  have e1 : Q.s * VG (ι := ι) (κ := κ) FL FR PL PR = (variance (fun x => ‖FL.g x 0‖ ^ 2) PL +
      Q.α * variance (fun x => ‖FR.g x 0‖ ^ 2) PR + 0) / Q.s := by
    rw [← sVG Q]; unfold VG; ring
  rw [e1, KOE_affine]
  have : B * Real.exp Kb * ∫ w, Sβ F PL PR w ∂μW ≤ B * Real.exp Kb * Vβ F PL PR / Q.s := by
    rw [le_div_iff₀ hs]
    have := mul_le_mul_of_nonneg_left hSm (by positivity : (0:ℝ) ≤ B * Real.exp Kb)
    linarith
  have e2 : (A + B * (Real.exp Kb * (1 + Vβ F PL PR)) + variance (fun x => ‖FL.g x 0‖ ^ 2) PL +
      Q.α * variance (fun x => ‖FR.g x 0‖ ^ 2) PR + 2 * (|φ.φ 0| + φ.h₁) ^ 2 +
      2 * (φ.h₁ + φ.h₂) ^ 2 * MG F PL PR) / Q.s =
      (A + B * Real.exp Kb) / Q.s + B * Real.exp Kb * Vβ F PL PR / Q.s +
      (variance (fun x => ‖FL.g x 0‖ ^ 2) PL + Q.α * variance (fun x => ‖FR.g x 0‖ ^ 2) PR + 0) / Q.s +
      (2 * (|φ.φ 0| + φ.h₁) ^ 2 + 2 * (φ.h₁ + φ.h₂) ^ 2 * MG F PL PR) / Q.s := by ring
  rw [e2]
  linarith


/-! ### Instance 2: the pseudo-Lipschitz class with dependence on `ξ_i` -/

/-- The slope of `E_Fam` in `E_b`. -/
noncomputable def slopeF {m : Frozen.Model Sp N} (C : Coords m Λ) (Q : Consts ι κ) (K : Type*) [Fintype K]
    [DecidableEq K] (c₀ : ℝ) {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) : ℝ :=
  Real.sqrt (M4c C c₀) *
    (Est.Frozen.B1 (Q := wObs Q (Q.φ₁ + A) (Q.φ₂ + B) (by have := Q.hφ₁; positivity)
      (by have := Q.hφ₂; positivity)) +
     Est.Frozen.C1' (K := K) (Q := wObs Q (Q.φ₁ + A) (Q.φ₂ + B) (by have := Q.hφ₁; positivity)
      (by have := Q.hφ₂; positivity))) * Cvar Q K (Vc C Q c₀)

lemma slopeF_nonneg {m : Frozen.Model Sp N} (C : Coords m Λ) (Q : Consts ι κ) {c₀ : ℝ} (hc₀ : 0 ≤ c₀)
    {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) : 0 ≤ slopeF C Q K c₀ hA hB := by
  obtain ⟨a1, b1, c1, -, -, -⟩ := Est.Frozen.consts_nonneg (K := K)
    (Q := wObs Q (Q.φ₁ + A) (Q.φ₂ + B) (by have := Q.hφ₁; positivity) (by have := Q.hφ₂; positivity))
  have : 0 ≤ Cvar Q K (Vc C Q c₀) := by unfold Cvar; positivity
  unfold slopeF; have := Real.sqrt_nonneg (M4c C c₀); positivity

/-- **`E_Fam` is affine in `E_b ≥ 0`.** -/
lemma EFam_affine {m : Frozen.Model Sp N} (C : Coords m Λ) (Q : Consts ι κ) {c₀ : ℝ} (hc₀ : 0 ≤ c₀)
    {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) {Eb : ℝ} (hEb : 0 ≤ Eb) :
    EFam C Q K c₀ Eb hA hB = EFam C Q K c₀ 0 hA hB + slopeF C Q K c₀ hA hB * Eb := by
  obtain ⟨a1, b1, c1, -, -, -⟩ := Est.Frozen.consts_nonneg (K := K)
    (Q := wObs Q (Q.φ₁ + A) (Q.φ₂ + B) (by have := Q.hφ₁; positivity) (by have := Q.hφ₂; positivity))
  have hM := M4c_nonneg C hc₀
  have : 0 ≤ Cvar Q K (Vc C Q c₀) := by unfold Cvar; positivity
  have := Real.sqrt_nonneg (M4c C c₀)
  unfold EFam slopeF KOE2
  rw [max_eq_left (by positivity), max_eq_left (by positivity)]
  ring

lemma EFam_eq (F : IIDFam Q FL FR Λ N) (w : (ι → ΞL) × (κ → ΞR)) (c₀ Eb : ℝ) {A B : ℝ} (hA : 0 ≤ A)
    (hB : 0 ≤ B) : EFam (F.C w) Q K c₀ Eb hA hB = EFam F.C₀ Q K c₀ Eb hA hB := by
  have e : ∀ Q' : Consts ι κ, KΦ (F.C w) Q' = KΦ F.C₀ Q' := fun Q' => by
    simp only [KΦ, G0, F.hQL w, F.hQR w]
  unfold EFam KOE2
  rw [F.Vc_eq w, F.M4c_eq w, e]

/-- `B_β(ξ) ≤ S_β` with `S_β = (E(β+3)² + 1)^{1/2}`, outside probability `Var (β+3)²/n`. -/
lemma Bβ_bad [Nonempty ι] (PL : Measure ΞL) [IsProbabilityMeasure PL] {β : ΞL → ℝ}
    (hY : MemLp (fun x => (β x + 3) ^ 2) 2 PL) :
    (Measure.pi fun _ : ι => PL) {ξ | ¬ Bβ (fun i => β (ξ i)) ≤ Real.sqrt (∫ x, (β x + 3) ^ 2 ∂PL + 1)} ≤
      ENNReal.ofReal (variance (fun x => (β x + 3) ^ 2) PL / nR) := by
  have h := lln_cheb (τ := ι) PL hY one_pos
  simp only [one_pow, mul_one] at h
  refine (measure_mono fun ξ hξ => ?_).trans h
  simp only [Set.mem_ofPred_eq] at hξ ⊢
  have hlt : ∫ x, (β x + 3) ^ 2 ∂PL + 1 < ∑ i, (β (ξ i) + 3) ^ 2 / nR := by
    by_contra hc; push Not at hc
    exact hξ (Real.sqrt_le_sqrt hc)
  rw [← Finset.sum_div, ← inv_mul_eq_div] at hlt
  exact le_trans (by linarith) (le_abs_self _)

/-- **`thm:obs-w2`(iii), mean error with random row inputs, pseudo-Lipschitz `φ` depending on `ξ_i`, `L`-rows**
(annealed). If `|Φ(ξ,a) − Φ(ξ,a')| ≤ L(β(ξ) + ‖a‖ + ‖a'‖)‖a − a'‖` with `β ≥ 0` continuous, `E(β+3)⁴ < ∞` and
`Φ(·,0) ∈ L²`, then `|E n⁻¹Σ_i Φ(ξ_i, ℓ_i(x₁)) − E Φ(ξ, ℓ*)| ≤ K₁/n^{1/4} + K₂/√n`, with `K₁, K₂` independent of `n`
given the shared data. -/
theorem joint_plip_L [Nonempty K] [Nonempty ι] [Nonempty κ] (F : IIDFam Q FL FR Λ N)
    (PL : Measure ΞL) (PR : Measure ΞR) [IsProbabilityMeasure PL] [IsProbabilityMeasure PR]
    (fp : PopFP F.C₀ Q FL FR PL PR)
    (hg4L : Integrable (fun ξ => ‖FL.g ξ 0‖ ^ 4) PL) (hg4R : Integrable (fun ς => ‖FR.g ς 0‖ ^ 4) PR)
    (Φ : ΞL → EK → ℝ) (hΦm' : ∀ a, Measurable fun ξ => Φ ξ a)
    {β : ΞL → ℝ} (hβm : Measurable β) (hβ0 : ∀ ξ, 0 ≤ β ξ) (hβ4 : Integrable (fun ξ => (β ξ + 3) ^ 4) PL)
    {L : ℝ} (hL0 : 0 ≤ L) (hPL : ∀ ξ, IsPLip (Φ ξ) L (β ξ)) (hΦ0 : MemLp (fun ξ => Φ ξ 0) 2 PL) :
    |∫ p, nR⁻¹ * ∑ i, Φ (p.1.1 i) (rowL (Sum.inl i) ((F.m p.1).X (θs 1 p.2)))
        ∂(((Measure.pi fun _ : ι => PL).prod (Measure.pi fun _ : κ => PR)).prod γ) -
        ∫ x, PhiL F Φ x ∂PL| ≤
      (2 * (L * (Real.sqrt (∫ x, (β x + 3) ^ 2 ∂PL + 1) + 2) * M4c F.C₀ (cG Q FL FR PL PR)) +
        EPLS F.C₀ Q K (cG Q FL FR PL PR) (Real.exp (Kbc F.C₀ Q K (cG Q FL FR PL PR)) * (1 + Vβ F PL PR))
          (Real.sqrt_nonneg (∫ x, (β x + 3) ^ 2 ∂PL + 1)) hL0) / Real.sqrt Q.s +
      (variance (fun x => ‖FL.g x 0‖ ^ 2) PL + Q.α * variance (fun x => ‖FR.g x 0‖ ^ 2) PR +
        variance (fun x => (β x + 3) ^ 2) PL +
        2 * ∫ x, (|Φ x 0| + L / 2 * β x ^ 2) ^ 2 ∂PL + 2 * (3 * L / 2) ^ 2 * MG F PL PR) / Q.s := by
  have hΦc : ∀ ξ, Continuous (Φ ξ) := fun ξ => (hPL ξ).cont hL0 (hβ0 ξ)
  have hΦm : Measurable fun p : ΞL × EK => Φ p.1 p.2 := measurable_carath hΦc hΦm'
  set μW := (Measure.pi fun _ : ι => PL).prod (Measure.pi fun _ : κ => PR)
  set c₀ := cG Q FL FR PL PR
  have hc₀ : 0 ≤ c₀ := Real.sqrt_nonneg _
  have hs := Q.s_pos
  set Kb := Kbc F.C₀ Q K c₀
  have heK := Real.exp_pos Kb
  set Sb := Real.sqrt (∫ x, (β x + 3) ^ 2 ∂PL + 1)
  have hS0 : 0 ≤ Sb := Real.sqrt_nonneg _
  have hq0 : 0 < Real.sqrt Q.s := Real.sqrt_pos.2 hs
  have hq1 : 1 ≤ Real.sqrt Q.s := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt Q.s_one
  set δ := (Real.sqrt Q.s)⁻¹
  have hδ : 0 < δ := inv_pos.2 hq0
  have hδ1 : δ ≤ 1 := inv_le_one_of_one_le₀ hq1
  have hcK := cK_nonneg (K := K)
  have hA' : 0 ≤ Real.sqrt 2 * L * (Sb + 2) := by positivity
  have hB' : 0 ≤ cK K * L * (Sb + 2) := by positivity
  set E0 := EFam F.C₀ Q K c₀ 0 hA' hB'
  set sl := slopeF F.C₀ Q K c₀ hA' hB'
  have hsl := slopeF_nonneg F.C₀ Q hc₀ hA' hB'
  have hE0 : 0 ≤ E0 := by
    have := EFam_affine (K := K) F.C₀ Q hc₀ hA' hB' (le_refl (0:ℝ))
    unfold E0 EFam; positivity
  have hM4 := M4c_nonneg F.C₀ hc₀
  -- the test-function growth
  set A : ΞL → ℝ := fun ξ => |Φ ξ 0| + L / 2 * β ξ ^ 2
  set Bc := 3 * L / 2
  have hA0 : ∀ ξ, 0 ≤ A ξ := fun ξ => by simp only [A]; positivity
  have hBc : 0 ≤ Bc := by simp only [Bc]; positivity
  have hgr : ∀ ξ a, |Φ ξ a| ≤ A ξ + Bc * ‖a‖ ^ 2 := fun ξ a => by
    have h := hPL ξ a 0
    simp only [norm_zero, add_zero, sub_zero] at h
    have := abs_sub_abs_le_abs_sub (Φ ξ a) (Φ ξ 0)
    have hb := hβ0 ξ
    have hna := norm_nonneg a
    simp only [A, Bc]
    nlinarith [sq_nonneg (β ξ - ‖a‖), mul_nonneg hL0 (sq_nonneg (β ξ - ‖a‖))]
  have hβ2 : MemLp (fun ξ => β ξ ^ 2) 2 PL := by
    refine (memLp_two_iff_integrable_sq (hβm.pow_const 2).aestronglyMeasurable).2 ?_
    refine Integrable.mono' hβ4 ((hβm.pow_const 2).pow_const 2).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ξ => ?_)
    have := hβ0 ξ
    show ‖(β ξ ^ 2) ^ 2‖ ≤ (β ξ + 3) ^ 4
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), ← pow_mul]
    exact pow_le_pow_left₀ this (by linarith) 4
  have hA2 : MemLp A 2 PL := hΦ0.abs.add (hβ2.const_mul (L / 2))
  have hY : MemLp (fun x => (β x + 3) ^ 2) 2 PL := by
    refine (memLp_two_iff_integrable_sq ((hβm.add_const 3).pow_const 2).aestronglyMeasurable).2 ?_
    refine hβ4.congr (Filter.Eventually.of_forall fun x => ?_)
    show (β x + 3) ^ 4 = ((β x + 3) ^ 2) ^ 2; ring
  -- the good event
  set G2 : Set ((ι → ΞL) × (κ → ΞR)) :=
    {w | w ∈ Ggood Q FL FR PL PR ∧ Bβ (fun i => β (w.1 i)) ≤ Sb}
  have hε : μW G2ᶜ ≤ ENNReal.ofReal (VG (ι := ι) (κ := κ) FL FR PL PR +
      variance (fun x => (β x + 3) ^ 2) PL / nR) := by
    refine (add_L_le _ _ (Ggood Q FL FR PL PR) (fun ξ => Bβ (fun i => β (ξ i)) ≤ Sb)).trans ?_
    have hVG : 0 ≤ VG (ι := ι) (κ := κ) FL FR PL PR := by
      unfold VG; exact add_nonneg (div_nonneg (variance_nonneg _ _) (Nat.cast_nonneg _))
        (div_nonneg (variance_nonneg _ _) (Nat.cast_nonneg _))
    rw [ENNReal.ofReal_add hVG (div_nonneg (variance_nonneg _ _) (Nat.cast_nonneg _))]
    exact add_le_add (Ggood_bad PL PR hg4L hg4R) (Bβ_bad PL hY)
  -- the quenched bound on `G2`
  have hδs0 : 0 < δ * Q.s := by positivity
  set C1 := 2 * (L * δ * (Sb + 2) * M4c F.C₀ c₀) + (E0 + sl * Real.exp Kb) / (δ * Q.s)
  set C2 := sl * Real.exp Kb * Q.s / (δ * Q.s)
  have hC1 : 0 ≤ C1 := by positivity
  have hC2 : 0 ≤ C2 := by positivity
  set U : (ι → ΞL) × (κ → ΞR) → ℝ := fun w => C1 + C2 * Sβ F PL PR w
  have hSi := Sβ_int F PL PR hg4L hg4R
  have hUi : Integrable U μW := (integrable_const _).add (hSi.const_mul _)
  have hU0 : ∀ w, 0 ≤ U w := fun w => by have := Sβ_nonneg F PL PR w; positivity
  have hs1 : (1:ℝ) ∈ Set.Icc (0:ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hq : ∀ w ∈ G2,
      |∫ g, nR⁻¹ * ∑ i, Φ (w.1 i) (rowL (Sum.inl i) ((F.m w).X (θs 1 g))) ∂γ -
        ∫ g, nR⁻¹ * ∑ i, Φ (w.1 i) (rowL (Sum.inl i) ((F.m w).X (θs 0 g))) ∂γ| ≤ U w := by
    rintro w ⟨hw, hbw⟩
    obtain ⟨hf0, hB⟩ := Ggood_hyps F PL PR hw
    have hr := rate_plip_LS (F.H w) hc₀ hf0 hB hL0 (φ := fun i => Φ (w.1 i)) (β := fun i => β (w.1 i))
      (fun i => hβ0 _) (fun i => hPL _) hS0 hbw hδ hδ1
    have hI1 := (zeta_w F hΦc hBc hgr w hs1).1
    set c := ∫ g, nR⁻¹ * ∑ i, Φ (w.1 i) (rowL (Sum.inl i) ((F.m w).X (θs 0 g))) ∂γ
    have hD : 0 ≤ Q.s * ‖βv (F.C w) 0‖ := by positivity
    have hEb : 0 ≤ (1 + Q.s * ‖βv (F.C w) 0‖) * Real.exp Kb := by positivity
    unfold EPLS at hr
    rw [F.M4c_eq w, EFam_eq F w, EFam_affine F.C₀ Q hc₀ _ _ hEb] at hr
    have hβ := beta0_Sβ F fp w
    have h1 : |∫ g, nR⁻¹ * ∑ i, Φ (w.1 i) (rowL (Sum.inl i) ((F.m w).X (θs 1 g))) ∂γ - c| ≤
        ∫ g, |nR⁻¹ * ∑ i, Φ (w.1 i) (rowL (Sum.inl i) ((F.m w).X (θs 1 g))) - c| ∂γ := by
      have e : ∫ g, nR⁻¹ * ∑ i, Φ (w.1 i) (rowL (Sum.inl i) ((F.m w).X (θs 1 g))) ∂γ - c =
          ∫ g, (nR⁻¹ * ∑ i, Φ (w.1 i) (rowL (Sum.inl i) ((F.m w).X (θs 1 g))) - c) ∂γ := by
        rw [integral_sub hI1 (integrable_const c), integral_const]; simp
      rw [e]; exact abs_integral_le_integral_abs
    refine h1.trans (hr.trans ?_)
    simp only [U, C1, C2]
    have hDle : Q.s * ‖βv (F.C w) 0‖ ≤ Q.s * Sβ F PL PR w := mul_le_mul_of_nonneg_left hβ hs.le
    have key : E0 + sl * ((1 + Q.s * ‖βv (F.C w) 0‖) * Real.exp Kb) ≤
        (E0 + sl * Real.exp Kb) + sl * Real.exp Kb * Q.s * Sβ F PL PR w := by
      nlinarith [mul_le_mul_of_nonneg_left hDle (mul_nonneg hsl heK.le)]
    have := div_le_div_of_nonneg_right key hδs0.le
    have e : ((E0 + sl * Real.exp Kb) + sl * Real.exp Kb * Q.s * Sβ F PL PR w) / (δ * Q.s) =
        (E0 + sl * Real.exp Kb) / (δ * Q.s) + sl * Real.exp Kb * Q.s / (δ * Q.s) * Sβ F PL PR w := by ring
    linarith
  have main := joint_gen_L F PL PR hg4L hg4R Φ hΦm hΦc hA0 hA2 hBc hgr hUi hU0 G2
    (add_nonneg (add_nonneg (div_nonneg (variance_nonneg _ _) (Nat.cast_nonneg _))
      (div_nonneg (variance_nonneg _ _) (Nat.cast_nonneg _)))
      (div_nonneg (variance_nonneg _ _) (Nat.cast_nonneg _))) hε hq
  refine main.trans ?_
  have hSm := Sβ_mean F PL PR hg4L hg4R
  have hint : ∫ w, U w ∂μW = C1 + C2 * ∫ w, Sβ F PL PR w ∂μW := by
    simp only [U]
    rw [integral_add (integrable_const _) (hSi.const_mul _), integral_const, integral_const_mul]
    simp [μW]
  rw [hint]
  have hEP : EPLS F.C₀ Q K c₀ (Real.exp Kb * (1 + Vβ F PL PR)) hS0 hL0 =
      E0 + sl * (Real.exp Kb * (1 + Vβ F PL PR)) := by
    unfold EPLS
    exact EFam_affine F.C₀ Q hc₀ hA' hB' (by have := Vβ_nonneg F PL PR; positivity)
  rw [hEP]
  have hδs : δ * Q.s = Real.sqrt Q.s := by
    simp only [δ]; nth_rewrite 2 [← Real.mul_self_sqrt hs.le]; field_simp
  have hmono : (E0 + sl * Real.exp Kb) / (δ * Q.s) + C2 * ∫ w, Sβ F PL PR w ∂μW ≤
      (E0 + sl * (Real.exp Kb * (1 + Vβ F PL PR))) / Real.sqrt Q.s := by
    simp only [C2]
    rw [hδs]
    have e : (E0 + sl * Real.exp Kb) / Real.sqrt Q.s + sl * Real.exp Kb * Q.s / Real.sqrt Q.s *
        ∫ w, Sβ F PL PR w ∂μW = (E0 + sl * Real.exp Kb + sl * Real.exp Kb * (Q.s * ∫ w, Sβ F PL PR w ∂μW)) /
          Real.sqrt Q.s := by ring
    rw [e]
    refine div_le_div_of_nonneg_right ?_ hq0.le
    nlinarith [mul_le_mul_of_nonneg_left hSm (mul_nonneg hsl heK.le)]
  have hfirst : 2 * (L * δ * (Sb + 2) * M4c F.C₀ c₀) = 2 * (L * (Sb + 2) * M4c F.C₀ c₀) / Real.sqrt Q.s := by
    simp only [δ]; field_simp
  rw [sVG Q]
  have hC1 : C1 = 2 * (L * (Sb + 2) * M4c F.C₀ c₀) / Real.sqrt Q.s + (E0 + sl * Real.exp Kb) / (δ * Q.s) := by
    simp only [C1]; rw [hfirst]
  have e3 : (2 * (L * (Sb + 2) * M4c F.C₀ c₀) + (E0 + sl * (Real.exp Kb * (1 + Vβ F PL PR)))) /
      Real.sqrt Q.s = 2 * (L * (Sb + 2) * M4c F.C₀ c₀) / Real.sqrt Q.s +
        (E0 + sl * (Real.exp Kb * (1 + Vβ F PL PR))) / Real.sqrt Q.s := by ring
  have e4 : (variance (fun x => ‖FL.g x 0‖ ^ 2) PL + Q.α * variance (fun x => ‖FR.g x 0‖ ^ 2) PR +
      variance (fun x => (β x + 3) ^ 2) PL + 2 * ∫ x, (|Φ x 0| + L / 2 * β x ^ 2) ^ 2 ∂PL +
      2 * Bc ^ 2 * MG F PL PR) / Q.s =
      (variance (fun x => ‖FL.g x 0‖ ^ 2) PL + Q.α * variance (fun x => ‖FR.g x 0‖ ^ 2) PR +
        variance (fun x => (β x + 3) ^ 2) PL) / Q.s +
      (2 * ∫ x, A x ^ 2 ∂PL + 2 * Bc ^ 2 * MG F PL PR) / Q.s := by simp only [A]; ring
  linarith


/-! ### Instance 3: the first case with dependence on `ξ_i`, rate `n^{-1/2}` -/

lemma RowFn2.abs_le2 (G : RowFn2 K) (y : EK) :
    |G.φ y| ≤ |G.φ 0| + G.g₁ ^ 2 / 2 + (1 / 2 + G.g₂) * ‖y‖ ^ 2 := by
  have hd : ∀ z, fderiv ℝ G.φ z = innerSL ℝ (G.gφ z) := fun z => (G.hφ z).fderiv
  have h := (convex_closedBall (0 : EK) ‖y‖).norm_image_sub_le_of_norm_fderiv_le (f := G.φ)
    (x := 0) (y := y) (C := G.g₁ + G.g₂ * ‖y‖) (fun z _ => (G.hφ z).differentiableAt)
    (fun z hz => by
      rw [hd, innerSL_apply_norm]
      have : ‖z‖ ≤ ‖y‖ := by simpa using hz
      have := G.hg z
      nlinarith [G.hg₂])
    (Metric.mem_closedBall_self (norm_nonneg y)) (by simp)
  rw [sub_zero, Real.norm_eq_abs] at h
  have := abs_sub_abs_le_abs_sub (G.φ y) (G.φ 0)
  nlinarith [sq_nonneg (G.g₁ - ‖y‖)]

/-- `n⁻¹Σ_i b(ξ_i)² ≤ E b² + 1` outside probability `Var b²/n`. -/
lemma sq_bad {τ : Type*} [Fintype τ] [Nonempty τ] {Ξ : Type*} [MeasurableSpace Ξ] (P : Measure Ξ)
    [IsProbabilityMeasure P] {b : Ξ → ℝ} (hY : MemLp (fun x => b x ^ 2) 2 P) :
    (Measure.pi fun _ : τ => P) {ξ | ¬ ∑ i, b (ξ i) ^ 2 / (Fintype.card τ : ℝ) ≤ ∫ x, b x ^ 2 ∂P + 1} ≤
      ENNReal.ofReal (variance (fun x => b x ^ 2) P / (Fintype.card τ : ℝ)) := by
  have h := lln_cheb (τ := τ) P hY one_pos
  simp only [one_pow, mul_one] at h
  refine (measure_mono fun ξ hξ => ?_).trans h
  simp only [Set.mem_ofPred_eq, not_le] at hξ ⊢
  rw [← Finset.sum_div, ← inv_mul_eq_div] at hξ
  exact le_trans (by linarith) (le_abs_self _)

lemma memLp_sq_of_four {Ξ : Type*} [MeasurableSpace Ξ] [TopologicalSpace Ξ] [OpensMeasurableSpace Ξ]
    (P : Measure Ξ) [IsProbabilityMeasure P] {b : Ξ → ℝ} (hbc : Measurable b)
    (hb4 : Integrable (fun ξ => b ξ ^ 4) P) : MemLp (fun ξ => b ξ ^ 2) 2 P := by
  refine (memLp_two_iff_integrable_sq (hbc.pow_const 2).aestronglyMeasurable).2 ?_
  refine hb4.congr (Filter.Eventually.of_forall fun x => ?_)
  show b x ^ 4 = (b x ^ 2) ^ 2; ring

/-- **`thm:obs-w2`(iii), first case with dependence on `ξ_i`, mean error with random row inputs, `L`-rows**
(annealed). For a family `G(ξ)` of first-case row functions with `‖∇_aφ(0;ξ)‖ ≤ b(ξ)` (`b` continuous,
`E b⁴ < ∞`), uniform constants `g₂, k₁, k₂` for the linear growth of the gradient and the Hessian, and
`φ(0;·) ∈ L²`: `|E n⁻¹Σ_iφ(ξ_i, ℓ_i(x₁)) − E φ(ξ, ℓ*)| ≤ K/√n`, with `K` independent of `n`. -/
theorem joint_fam_L [Nonempty K] [Nonempty ι] [Nonempty κ] (F : IIDFam Q FL FR Λ N)
    (PL : Measure ΞL) (PR : Measure ΞR) [IsProbabilityMeasure PL] [IsProbabilityMeasure PR]
    (fp : PopFP F.C₀ Q FL FR PL PR)
    (hg4L : Integrable (fun ξ => ‖FL.g ξ 0‖ ^ 4) PL) (hg4R : Integrable (fun ς => ‖FR.g ς 0‖ ^ 4) PR)
    (G : ΞL → RowFn2 K) (hGm : ∀ a, Measurable fun ξ => (G ξ).φ a)
    {b : ΞL → ℝ} (hbc : Measurable b) (hb : ∀ ξ, (G ξ).g₁ ≤ b ξ) (hb4 : Integrable (fun ξ => b ξ ^ 4) PL)
    {g2 k1 k2 : ℝ} (hg20 : 0 ≤ g2) (hk10 : 0 ≤ k1) (hk20 : 0 ≤ k2)
    (hg2 : ∀ ξ, (G ξ).g₂ ≤ g2) (hk1 : ∀ ξ, (G ξ).k₁ ≤ k1) (hk2 : ∀ ξ, (G ξ).k₂ ≤ k2)
    (hΦ0 : MemLp (fun ξ => (G ξ).φ 0) 2 PL) :
    |∫ p, nR⁻¹ * ∑ i, (G (p.1.1 i)).φ (rowL (Sum.inl i) ((F.m p.1).X (θs 1 p.2)))
        ∂(((Measure.pi fun _ : ι => PL).prod (Measure.pi fun _ : κ => PR)).prod γ) -
        ∫ x, PhiL F (fun ξ a => (G ξ).φ a) x ∂PL| ≤
      (EFam F.C₀ Q K (cG Q FL FR PL PR) (Real.exp (Kbc F.C₀ Q K (cG Q FL FR PL PR)) * (1 + Vβ F PL PR))
          (A := Real.sqrt 2 * (Real.sqrt (∫ x, b x ^ 2 ∂PL + 1) + g2)) (B := k1 + k2)
          (by positivity) (by positivity) +
        variance (fun x => ‖FL.g x 0‖ ^ 2) PL + Q.α * variance (fun x => ‖FR.g x 0‖ ^ 2) PR +
        variance (fun x => b x ^ 2) PL +
        2 * ∫ x, (|(G x).φ 0| + b x ^ 2 / 2) ^ 2 ∂PL + 2 * (1 / 2 + g2) ^ 2 * MG F PL PR) / Q.s := by
  set μW := (Measure.pi fun _ : ι => PL).prod (Measure.pi fun _ : κ => PR)
  set c₀ := cG Q FL FR PL PR
  have hc₀ : 0 ≤ c₀ := Real.sqrt_nonneg _
  have hs := Q.s_pos
  have hn := nR_pos Q
  set Kb := Kbc F.C₀ Q K c₀
  have heK := Real.exp_pos Kb
  set Sb := Real.sqrt (∫ x, b x ^ 2 ∂PL + 1)
  have hA' : 0 ≤ Real.sqrt 2 * (Sb + g2) := by positivity
  have hB' : 0 ≤ k1 + k2 := by positivity
  set E0 := EFam F.C₀ Q K c₀ 0 hA' hB'
  set sl := slopeF F.C₀ Q K c₀ hA' hB'
  have hsl := slopeF_nonneg F.C₀ Q hc₀ hA' hB'
  have hE0 : 0 ≤ E0 := by unfold E0 EFam; positivity
  set Φ : ΞL → EK → ℝ := fun ξ a => (G ξ).φ a
  set A : ΞL → ℝ := fun ξ => |(G ξ).φ 0| + b ξ ^ 2 / 2
  set Bc := 1 / 2 + g2
  have hA0 : ∀ ξ, 0 ≤ A ξ := fun ξ => by simp only [A]; positivity
  have hBc : 0 ≤ Bc := by simp only [Bc]; positivity
  have hgr : ∀ ξ a, |Φ ξ a| ≤ A ξ + Bc * ‖a‖ ^ 2 := fun ξ a => by
    have h := (G ξ).abs_le2 a
    have h1 := (G ξ).g₁_nonneg
    have hb' := hb ξ
    have : (G ξ).g₁ ^ 2 ≤ b ξ ^ 2 := pow_le_pow_left₀ h1 hb' 2
    have := mul_le_mul_of_nonneg_right (add_le_add_left (hg2 ξ) (1 / 2 : ℝ)) (sq_nonneg ‖a‖)
    simp only [Φ, A, Bc]; linarith
  have hY := memLp_sq_of_four PL hbc hb4
  have hA2 : MemLp A 2 PL := MemLp.ae_eq (Filter.Eventually.of_forall fun x => by
      show |(G x).φ 0| + 1 / 2 * b x ^ 2 = A x
      simp only [A]; ring) (hΦ0.abs.add (hY.const_mul (1 / 2)))
  -- the good event
  set G2 : Set ((ι → ΞL) × (κ → ΞR)) :=
    {w | w ∈ Ggood Q FL FR PL PR ∧ ∑ i, b (w.1 i) ^ 2 / nR ≤ ∫ x, b x ^ 2 ∂PL + 1}
  have hVG : 0 ≤ VG (ι := ι) (κ := κ) FL FR PL PR := by
    unfold VG; exact add_nonneg (div_nonneg (variance_nonneg _ _) (Nat.cast_nonneg _))
      (div_nonneg (variance_nonneg _ _) (Nat.cast_nonneg _))
  have hε : μW G2ᶜ ≤ ENNReal.ofReal (VG (ι := ι) (κ := κ) FL FR PL PR +
      variance (fun x => b x ^ 2) PL / nR) := by
    refine (add_L_le _ _ (Ggood Q FL FR PL PR)
      (fun ξ => ∑ i, b (ξ i) ^ 2 / nR ≤ ∫ x, b x ^ 2 ∂PL + 1)).trans ?_
    rw [ENNReal.ofReal_add hVG (div_nonneg (variance_nonneg _ _) (Nat.cast_nonneg _))]
    exact add_le_add (Ggood_bad PL PR hg4L hg4R) (sq_bad (τ := ι) PL hY)
  -- the quenched bound on `G2`
  set C1 := (E0 + sl * Real.exp Kb) / Q.s
  set C2 := sl * Real.exp Kb
  have hC1 : 0 ≤ C1 := by positivity
  have hC2 : 0 ≤ C2 := by positivity
  set U : (ι → ΞL) × (κ → ΞR) → ℝ := fun w => C1 + C2 * Sβ F PL PR w
  have hSi := Sβ_int F PL PR hg4L hg4R
  have hUi : Integrable U μW := (integrable_const _).add (hSi.const_mul _)
  have hU0 : ∀ w, 0 ≤ U w := fun w => by have := Sβ_nonneg F PL PR w; positivity
  have hs1 : (1:ℝ) ∈ Set.Icc (0:ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hcΦ : ∀ ξ, Continuous (Φ ξ) := fun ξ => continuous_iff_continuousAt.2 fun y => ((G ξ).hφ y).continuousAt
  have hmΦ : Measurable fun p : ΞL × EK => Φ p.1 p.2 := measurable_carath hcΦ hGm
  have hq : ∀ w ∈ G2,
      |∫ g, nR⁻¹ * ∑ i, Φ (w.1 i) (rowL (Sum.inl i) ((F.m w).X (θs 1 g))) ∂γ -
        ∫ g, nR⁻¹ * ∑ i, Φ (w.1 i) (rowL (Sum.inl i) ((F.m w).X (θs 0 g))) ∂γ| ≤ U w := by
    rintro w ⟨hw, hbw⟩
    obtain ⟨hf0, hB⟩ := Ggood_hyps F PL PR hw
    have h1 : Real.sqrt 2 * Real.sqrt (∑ i, (G (w.1 i)).g₁ ^ 2 / nR) ≤ Real.sqrt 2 * (Sb + g2) := by
      refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
      have : ∑ i, (G (w.1 i)).g₁ ^ 2 / nR ≤ ∑ i, b (w.1 i) ^ 2 / nR := sum_le_sum fun i _ =>
        div_le_div_of_nonneg_right (pow_le_pow_left₀ (G _).g₁_nonneg (hb _) 2) hn.le
      have := Real.sqrt_le_sqrt (this.trans hbw)
      linarith
    have h2 : ∀ i, Real.sqrt 2 * (G (w.1 i)).g₂ ≤ Real.sqrt 2 * (Sb + g2) := fun i =>
      mul_le_mul_of_nonneg_left (by linarith [hg2 (w.1 i), Real.sqrt_nonneg (∫ x, b x ^ 2 ∂PL + 1)])
        (Real.sqrt_nonneg _)
    have h3 : ∀ i, (G (w.1 i)).k₁ ≤ (k1 + k2) * Q.s := fun i => by
      have := hk1 (w.1 i); nlinarith [Q.s_one]
    have h4 : ∀ i, (G (w.1 i)).k₂ ≤ k1 + k2 := fun i => by linarith [hk2 (w.1 i)]
    have h5 : ∑ i, (G (w.1 i)).k₁ / nR ≤ k1 + k2 := by
      calc ∑ i, (G (w.1 i)).k₁ / nR ≤ ∑ _i : ι, k1 / nR :=
            sum_le_sum fun i _ => div_le_div_of_nonneg_right (hk1 _) hn.le
        _ = k1 := by rw [sum_const, card_univ, nsmul_eq_mul, mul_div_cancel₀ _ hn.ne']
        _ ≤ _ := by linarith
    have h6 : Real.sqrt (∑ i, (G (w.1 i)).k₂ ^ 2 / nR) ≤ k1 + k2 := by
      have : ∑ i, (G (w.1 i)).k₂ ^ 2 / nR ≤ k2 ^ 2 := by
        calc ∑ i, (G (w.1 i)).k₂ ^ 2 / nR ≤ ∑ _i : ι, k2 ^ 2 / nR :=
              sum_le_sum fun i _ => div_le_div_of_nonneg_right
                (pow_le_pow_left₀ (G _).hk₂ (hk2 _) 2) hn.le
          _ = k2 ^ 2 := by rw [sum_const, card_univ, nsmul_eq_mul, mul_div_cancel₀ _ hn.ne']
      calc _ ≤ Real.sqrt (k2 ^ 2) := Real.sqrt_le_sqrt this
        _ = k2 := Real.sqrt_sq hk20
        _ ≤ _ := by linarith
    have hr := rate_fam_L (F.H w) hc₀ hf0 hB (fun i => G (w.1 i)) hA' hB' h1 h2 h3 h4 h5 h6
    have hI1 := (zeta_w F hcΦ hBc hgr w hs1).1
    set c := ∫ g, nR⁻¹ * ∑ i, Φ (w.1 i) (rowL (Sum.inl i) ((F.m w).X (θs 0 g))) ∂γ
    have hD : 0 ≤ Q.s * ‖βv (F.C w) 0‖ := by positivity
    have hEb : 0 ≤ (1 + Q.s * ‖βv (F.C w) 0‖) * Real.exp Kb := by positivity
    rw [EFam_eq F w, EFam_affine F.C₀ Q hc₀ _ _ hEb] at hr
    have hβ := beta0_Sβ F fp w
    have hh1 : |∫ g, nR⁻¹ * ∑ i, Φ (w.1 i) (rowL (Sum.inl i) ((F.m w).X (θs 1 g))) ∂γ - c| ≤
        ∫ g, |nR⁻¹ * ∑ i, Φ (w.1 i) (rowL (Sum.inl i) ((F.m w).X (θs 1 g))) - c| ∂γ := by
      have e : ∫ g, nR⁻¹ * ∑ i, Φ (w.1 i) (rowL (Sum.inl i) ((F.m w).X (θs 1 g))) ∂γ - c =
          ∫ g, (nR⁻¹ * ∑ i, Φ (w.1 i) (rowL (Sum.inl i) ((F.m w).X (θs 1 g))) - c) ∂γ := by
        rw [integral_sub hI1 (integrable_const c), integral_const]; simp
      rw [e]; exact abs_integral_le_integral_abs
    refine hh1.trans (hr.trans ?_)
    simp only [U, C1, C2]
    have hDle : Q.s * ‖βv (F.C w) 0‖ ≤ Q.s * Sβ F PL PR w := mul_le_mul_of_nonneg_left hβ hs.le
    have key : E0 + sl * ((1 + Q.s * ‖βv (F.C w) 0‖) * Real.exp Kb) ≤
        (E0 + sl * Real.exp Kb) + sl * Real.exp Kb * Q.s * Sβ F PL PR w := by
      nlinarith [mul_le_mul_of_nonneg_left hDle (mul_nonneg hsl heK.le)]
    have := div_le_div_of_nonneg_right key hs.le
    have e : ((E0 + sl * Real.exp Kb) + sl * Real.exp Kb * Q.s * Sβ F PL PR w) / Q.s =
        (E0 + sl * Real.exp Kb) / Q.s + sl * Real.exp Kb * Sβ F PL PR w := by field_simp
    linarith
  have main := joint_gen_L F PL PR hg4L hg4R Φ hmΦ hcΦ hA0 hA2 hBc hgr hUi hU0 G2
    (add_nonneg hVG (div_nonneg (variance_nonneg _ _) (Nat.cast_nonneg _))) hε hq
  refine main.trans ?_
  have hSm := Sβ_mean F PL PR hg4L hg4R
  have hint : ∫ w, U w ∂μW = C1 + C2 * ∫ w, Sβ F PL PR w ∂μW := by
    simp only [U]
    rw [integral_add (integrable_const _) (hSi.const_mul _), integral_const, integral_const_mul]
    simp [μW]
  rw [hint]
  have hEP : EFam F.C₀ Q K c₀ (Real.exp Kb * (1 + Vβ F PL PR)) hA' hB' =
      E0 + sl * (Real.exp Kb * (1 + Vβ F PL PR)) :=
    EFam_affine F.C₀ Q hc₀ hA' hB' (by have := Vβ_nonneg F PL PR; positivity)
  rw [hEP]
  have hmono : C1 + C2 * ∫ w, Sβ F PL PR w ∂μW ≤ (E0 + sl * (Real.exp Kb * (1 + Vβ F PL PR))) / Q.s := by
    simp only [C1, C2]
    rw [div_add' _ _ _ hs.ne', div_le_div_iff_of_pos_right hs]
    nlinarith [mul_le_mul_of_nonneg_left hSm (mul_nonneg hsl heK.le)]
  have hlast : Q.s * (VG (ι := ι) (κ := κ) FL FR PL PR + variance (fun x => b x ^ 2) PL / nR) =
      (variance (fun x => ‖FL.g x 0‖ ^ 2) PL + Q.α * variance (fun x => ‖FR.g x 0‖ ^ 2) PR +
        variance (fun x => b x ^ 2) PL) / Q.s := by
    rw [← sVG Q]; unfold VG; ring
  rw [hlast]
  have e4 : (E0 + sl * (Real.exp Kb * (1 + Vβ F PL PR)) + variance (fun x => ‖FL.g x 0‖ ^ 2) PL +
      Q.α * variance (fun x => ‖FR.g x 0‖ ^ 2) PR + variance (fun x => b x ^ 2) PL +
      2 * ∫ x, (|(G x).φ 0| + b x ^ 2 / 2) ^ 2 ∂PL + 2 * (1 / 2 + g2) ^ 2 * MG F PL PR) / Q.s =
      (E0 + sl * (Real.exp Kb * (1 + Vβ F PL PR))) / Q.s +
      (variance (fun x => ‖FL.g x 0‖ ^ 2) PL + Q.α * variance (fun x => ‖FR.g x 0‖ ^ 2) PR +
        variance (fun x => b x ^ 2) PL) / Q.s +
      (2 * ∫ x, A x ^ 2 ∂PL + 2 * Bc ^ 2 * MG F PL PR) / Q.s := by simp only [A, Bc]; ring
  rw [e4]
  linarith

/-! ### `R`-row instances -/

/-- **`thm:obs-w2`(iii), mean error with random row inputs, first case, `R`-rows** (annealed), for every row
function `φ` (no boundedness): `|E p⁻¹Σ_j φ(ρ_j(x₁)) − E φ(ρ*)| ≤ K/√n` with
`K = K_O(c₀, e^K(1+V_β)) + V_L + αV_R + 2(|φ(0)|+h₁)² + 2α²(h₁+h₂)² M_G`. -/
theorem joint_mean_R' [Nonempty K] [Nonempty ι] [Nonempty κ] (F : IIDFam Q FL FR Λ N)
    (PL : Measure ΞL) (PR : Measure ΞR) [IsProbabilityMeasure PL] [IsProbabilityMeasure PR]
    (fp : PopFP F.C₀ Q FL FR PL PR)
    (hg4L : Integrable (fun ξ => ‖FL.g ξ 0‖ ^ 4) PL) (hg4R : Integrable (fun ς => ‖FR.g ς 0‖ ^ 4) PR)
    (φ : RowFn K) (hF1 : Real.sqrt 2 * Real.sqrt Q.α * φ.h₁ ≤ Q.φ₁)
    (hF2 : Real.sqrt 2 * Q.α * φ.h₂ ≤ Q.φ₁) (hF3 : Q.α * φ.h₂ ≤ Q.φ₂) :
    |∫ p, pR⁻¹ * ∑ j, φ.φ (rowL (Sum.inr j) ((F.m p.1).X (θs 1 p.2)))
        ∂(((Measure.pi fun _ : ι => PL).prod (Measure.pi fun _ : κ => PR)).prod γ) -
        ∫ x, Φbar FR (Q.α • F.C₀.QL) φ x ∂PR| ≤
      (KOE F.C₀ Q K (cG Q FL FR PL PR) (Real.exp (Kbc F.C₀ Q K (cG Q FL FR PL PR)) * (1 + Vβ F PL PR)) +
        variance (fun x => ‖FL.g x 0‖ ^ 2) PL + Q.α * variance (fun x => ‖FR.g x 0‖ ^ 2) PR +
        2 * (|φ.φ 0| + φ.h₁) ^ 2 + 2 * (Q.α * (φ.h₁ + φ.h₂)) ^ 2 * MG F PL PR) / Q.s := by
  set μW := (Measure.pi fun _ : ι => PL).prod (Measure.pi fun _ : κ => PR)
  set c₀ := cG Q FL FR PL PR
  have hc₀ : 0 ≤ c₀ := Real.sqrt_nonneg _
  have hs := Q.s_pos
  set Kb := Kbc F.C₀ Q K c₀
  obtain ⟨hA0, hB0⟩ := AO_BO_nonneg (K := K) F.C₀ Q hc₀
  set A := AO F.C₀ Q K c₀
  set B := BO F.C₀ Q K c₀
  have heK := Real.exp_pos Kb
  have h1 := φ.h₁_nonneg; have h2 := φ.h₂_nonneg
  set U : (ι → ΞL) × (κ → ΞR) → ℝ := fun w => (A + B * Real.exp Kb) / Q.s + B * Real.exp Kb * Sβ F PL PR w
  have hSi := Sβ_int F PL PR hg4L hg4R
  have hUi : Integrable U μW := (integrable_const _).add (hSi.const_mul _)
  have hU0 : ∀ w, 0 ≤ U w := fun w => by have := Sβ_nonneg F PL PR w; positivity
  have hq : ∀ w ∈ Ggood Q FL FR PL PR,
      |∫ g, pR⁻¹ * ∑ j, (fun (_ : ΞR) a => φ.φ a) (w.2 j) (rowL (Sum.inr j) ((F.m w).X (θs 1 g))) ∂γ -
        ∫ g, pR⁻¹ * ∑ j, (fun (_ : ΞR) a => φ.φ a) (w.2 j) (rowL (Sum.inr j) ((F.m w).X (θs 0 g))) ∂γ| ≤
        U w := by
    intro w hw
    obtain ⟨hf0, hB⟩ := Ggood_hyps F PL PR hw
    have hm := rowmean_RE (F.H w) hc₀ hf0 hB φ hF1 hF2 hF3
    rw [F.KOE_eq, KOE_affine] at hm
    have hβ := beta0_Sβ F fp w
    calc _ ≤ (A + B * ((1 + Q.s * ‖βv (F.C w) 0‖) * Real.exp Kb)) / Q.s := hm
      _ ≤ (A + B * ((1 + Q.s * Sβ F PL PR w) * Real.exp Kb)) / Q.s := by gcongr
      _ = U w := by simp only [U]; field_simp; ring
  have hcφ : Continuous fun p : ΞR × EK => (fun (_ : ΞR) a => φ.φ a) p.1 p.2 :=
    (continuous_rowFn φ).comp continuous_snd
  have main := joint_gen_R F PL PR hg4L hg4R (fun _ a => φ.φ a) hcφ.measurable
    (fun ξ => (continuous_rowFn φ))
    (A := fun _ => |φ.φ 0| + φ.h₁) (fun _ => by positivity) (memLp_const _) (Bc := φ.h₁ + φ.h₂)
    (by positivity) (fun _ a => φ.abs_le a) hUi hU0 (Ggood Q FL FR PL PR)
    (ε := VG (ι := ι) (κ := κ) FL FR PL PR)
    (add_nonneg (div_nonneg (variance_nonneg _ _) (Nat.cast_nonneg _))
      (div_nonneg (variance_nonneg _ _) (Nat.cast_nonneg _))) (Ggood_bad PL PR hg4L hg4R) hq
  have eΦ : PhiR F (fun _ a => φ.φ a) = Φbar FR (Q.α • F.C₀.QL) φ := rfl
  rw [eΦ] at main
  refine main.trans (le_of_eq_of_le rfl ?_)
  have hSm := Sβ_mean F PL PR hg4L hg4R
  have hint : ∫ w, U w ∂μW = (A + B * Real.exp Kb) / Q.s + B * Real.exp Kb * ∫ w, Sβ F PL PR w ∂μW := by
    simp only [U]
    rw [integral_add (integrable_const _) (hSi.const_mul _), integral_const, integral_const_mul]
    simp [μW]
  have hA2 : ∫ x : ΞR, (|φ.φ 0| + φ.h₁) ^ 2 ∂PR = (|φ.φ 0| + φ.h₁) ^ 2 := by simp
  rw [hint, hA2]
  have e1 : Q.s * VG (ι := ι) (κ := κ) FL FR PL PR = (variance (fun x => ‖FL.g x 0‖ ^ 2) PL +
      Q.α * variance (fun x => ‖FR.g x 0‖ ^ 2) PR + 0) / Q.s := by
    rw [← sVG Q]; unfold VG; ring
  rw [e1, KOE_affine]
  have : B * Real.exp Kb * ∫ w, Sβ F PL PR w ∂μW ≤ B * Real.exp Kb * Vβ F PL PR / Q.s := by
    rw [le_div_iff₀ hs]
    have := mul_le_mul_of_nonneg_left hSm (by positivity : (0:ℝ) ≤ B * Real.exp Kb)
    linarith
  have e2 : (A + B * (Real.exp Kb * (1 + Vβ F PL PR)) + variance (fun x => ‖FL.g x 0‖ ^ 2) PL +
      Q.α * variance (fun x => ‖FR.g x 0‖ ^ 2) PR + 2 * (|φ.φ 0| + φ.h₁) ^ 2 +
      2 * (Q.α * (φ.h₁ + φ.h₂)) ^ 2 * MG F PL PR) / Q.s =
      (A + B * Real.exp Kb) / Q.s + B * Real.exp Kb * Vβ F PL PR / Q.s +
      (variance (fun x => ‖FL.g x 0‖ ^ 2) PL + Q.α * variance (fun x => ‖FR.g x 0‖ ^ 2) PR + 0) / Q.s +
      (2 * (|φ.φ 0| + φ.h₁) ^ 2 + 2 * (Q.α * (φ.h₁ + φ.h₂)) ^ 2 * MG F PL PR) / Q.s := by ring
  rw [e2]
  linarith


/-- `B_β^R(ς) ≤ S_β` outside probability `Var (β+3)²/p`. -/
lemma BβR_bad [Nonempty κ] (PR : Measure ΞR) [IsProbabilityMeasure PR] {β : ΞR → ℝ}
    (hY : MemLp (fun x => (β x + 3) ^ 2) 2 PR) :
    (Measure.pi fun _ : κ => PR) {ξ | ¬ BβR (fun j => β (ξ j)) ≤ Real.sqrt (∫ x, (β x + 3) ^ 2 ∂PR + 1)} ≤
      ENNReal.ofReal (variance (fun x => (β x + 3) ^ 2) PR / pR) := by
  have h := lln_cheb (τ := κ) PR hY one_pos
  simp only [one_pow, mul_one] at h
  refine (measure_mono fun ξ hξ => ?_).trans h
  simp only [Set.mem_ofPred_eq] at hξ ⊢
  have hlt : ∫ x, (β x + 3) ^ 2 ∂PR + 1 < ∑ j, (β (ξ j) + 3) ^ 2 / pR := by
    by_contra hc; push Not at hc
    exact hξ (Real.sqrt_le_sqrt hc)
  rw [← Finset.sum_div, ← inv_mul_eq_div] at hlt
  exact le_trans (by linarith) (le_abs_self _)

lemma sVGR (Q : Consts ι κ) (VL VR V : ℝ) :
    Q.s * (VL / nR + VR / pR + V / pR) = (VL + Q.α * VR + Q.α * V) / Q.s := by
  have h := sVG Q VL (VR + V) 0
  rw [zero_div, add_zero, add_zero] at h
  rw [add_assoc, ← add_div, h]; ring

/-- **`thm:obs-w2`(iii), mean error with random row inputs, pseudo-Lipschitz `φ` depending on `ς_j`, `R`-rows**
(annealed). If `|Φ(ξ,a) − Φ(ξ,a')| ≤ L(β(ξ) + ‖a‖ + ‖a'‖)‖a − a'‖` with `β ≥ 0` continuous, `E(β+3)⁴ < ∞` and
`Φ(·,0) ∈ L²`, then `|E n⁻¹Σ_i Φ(ξ_i, ℓ_i(x₁)) − E Φ(ξ, ℓ*)| ≤ K₁/n^{1/4} + K₂/√n`, with `K₁, K₂` independent of `n`
given the shared data. -/
theorem joint_plip_R [Nonempty K] [Nonempty ι] [Nonempty κ] (F : IIDFam Q FL FR Λ N)
    (PL : Measure ΞL) (PR : Measure ΞR) [IsProbabilityMeasure PL] [IsProbabilityMeasure PR]
    (fp : PopFP F.C₀ Q FL FR PL PR)
    (hg4L : Integrable (fun ξ => ‖FL.g ξ 0‖ ^ 4) PL) (hg4R : Integrable (fun ς => ‖FR.g ς 0‖ ^ 4) PR)
    (Φ : ΞR → EK → ℝ) (hΦm' : ∀ a, Measurable fun ξ => Φ ξ a)
    {β : ΞR → ℝ} (hβm : Measurable β) (hβ0 : ∀ ξ, 0 ≤ β ξ) (hβ4 : Integrable (fun ξ => (β ξ + 3) ^ 4) PR)
    {L : ℝ} (hL0 : 0 ≤ L) (hPL : ∀ ξ, IsPLip (Φ ξ) L (β ξ)) (hΦ0 : MemLp (fun ξ => Φ ξ 0) 2 PR) :
    |∫ p, pR⁻¹ * ∑ j, Φ (p.1.2 j) (rowL (Sum.inr j) ((F.m p.1).X (θs 1 p.2)))
        ∂(((Measure.pi fun _ : ι => PL).prod (Measure.pi fun _ : κ => PR)).prod γ) -
        ∫ x, PhiR F Φ x ∂PR| ≤
      (2 * (L * (Real.sqrt (∫ x, (β x + 3) ^ 2 ∂PR + 1) + 2 * Real.sqrt Q.α) * M4c F.C₀ (cG Q FL FR PL PR)) +
        EPLRS F.C₀ Q K (cG Q FL FR PL PR) (Real.exp (Kbc F.C₀ Q K (cG Q FL FR PL PR)) * (1 + Vβ F PL PR))
          (Real.sqrt_nonneg (∫ x, (β x + 3) ^ 2 ∂PR + 1)) hL0) / Real.sqrt Q.s +
      (variance (fun x => ‖FL.g x 0‖ ^ 2) PL + Q.α * variance (fun x => ‖FR.g x 0‖ ^ 2) PR +
        Q.α * variance (fun x => (β x + 3) ^ 2) PR +
        2 * ∫ x, (|Φ x 0| + L / 2 * β x ^ 2) ^ 2 ∂PR + 2 * (Q.α * (3 * L / 2)) ^ 2 * MG F PL PR) / Q.s := by
  have hΦc : ∀ ξ, Continuous (Φ ξ) := fun ξ => (hPL ξ).cont hL0 (hβ0 ξ)
  have hΦm : Measurable fun p : ΞR × EK => Φ p.1 p.2 := measurable_carath hΦc hΦm'
  set μW := (Measure.pi fun _ : ι => PL).prod (Measure.pi fun _ : κ => PR)
  set c₀ := cG Q FL FR PL PR
  have hc₀ : 0 ≤ c₀ := Real.sqrt_nonneg _
  have hs := Q.s_pos
  set Kb := Kbc F.C₀ Q K c₀
  have heK := Real.exp_pos Kb
  set Sb := Real.sqrt (∫ x, (β x + 3) ^ 2 ∂PR + 1)
  have hS0 : 0 ≤ Sb := Real.sqrt_nonneg _
  have hq0 : 0 < Real.sqrt Q.s := Real.sqrt_pos.2 hs
  have hq1 : 1 ≤ Real.sqrt Q.s := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt Q.s_one
  set δ := (Real.sqrt Q.s)⁻¹
  have hδ : 0 < δ := inv_pos.2 hq0
  have hδ1 : δ ≤ 1 := inv_le_one_of_one_le₀ hq1
  have hcK := cK_nonneg (K := K)
  have hα := Q.hα
  have hA' : 0 ≤ Real.sqrt 2 * L * ((Real.sqrt Q.α + Q.α) * (Sb + 2)) := by positivity
  have hB' : 0 ≤ cK K * L * ((1 + Real.sqrt Q.α + Q.α) * (Sb + 2)) := by positivity
  set E0 := EFam F.C₀ Q K c₀ 0 hA' hB'
  set sl := slopeF F.C₀ Q K c₀ hA' hB'
  have hsl := slopeF_nonneg F.C₀ Q hc₀ hA' hB'
  have hE0 : 0 ≤ E0 := by
    have := EFam_affine (K := K) F.C₀ Q hc₀ hA' hB' (le_refl (0:ℝ))
    unfold E0 EFam; positivity
  have hM4 := M4c_nonneg F.C₀ hc₀
  -- the test-function growth
  set A : ΞR → ℝ := fun ξ => |Φ ξ 0| + L / 2 * β ξ ^ 2
  set Bc := 3 * L / 2
  have hA0 : ∀ ξ, 0 ≤ A ξ := fun ξ => by simp only [A]; positivity
  have hBc : 0 ≤ Bc := by simp only [Bc]; positivity
  have hgr : ∀ ξ a, |Φ ξ a| ≤ A ξ + Bc * ‖a‖ ^ 2 := fun ξ a => by
    have h := hPL ξ a 0
    simp only [norm_zero, add_zero, sub_zero] at h
    have := abs_sub_abs_le_abs_sub (Φ ξ a) (Φ ξ 0)
    have hb := hβ0 ξ
    have hna := norm_nonneg a
    simp only [A, Bc]
    nlinarith [sq_nonneg (β ξ - ‖a‖), mul_nonneg hL0 (sq_nonneg (β ξ - ‖a‖))]
  have hβ2 : MemLp (fun ξ => β ξ ^ 2) 2 PR := by
    refine (memLp_two_iff_integrable_sq (hβm.pow_const 2).aestronglyMeasurable).2 ?_
    refine Integrable.mono' hβ4 ((hβm.pow_const 2).pow_const 2).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ξ => ?_)
    have := hβ0 ξ
    show ‖(β ξ ^ 2) ^ 2‖ ≤ (β ξ + 3) ^ 4
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), ← pow_mul]
    exact pow_le_pow_left₀ this (by linarith) 4
  have hA2 : MemLp A 2 PR := hΦ0.abs.add (hβ2.const_mul (L / 2))
  have hY : MemLp (fun x => (β x + 3) ^ 2) 2 PR := by
    refine (memLp_two_iff_integrable_sq ((hβm.add_const 3).pow_const 2).aestronglyMeasurable).2 ?_
    refine hβ4.congr (Filter.Eventually.of_forall fun x => ?_)
    show (β x + 3) ^ 4 = ((β x + 3) ^ 2) ^ 2; ring
  -- the good event
  set G2 : Set ((ι → ΞL) × (κ → ΞR)) :=
    {w | w ∈ Ggood Q FL FR PL PR ∧ BβR (fun j => β (w.2 j)) ≤ Sb}
  have hε : μW G2ᶜ ≤ ENNReal.ofReal (VG (ι := ι) (κ := κ) FL FR PL PR +
      variance (fun x => (β x + 3) ^ 2) PR / pR) := by
    refine (add_R_le _ _ (Ggood Q FL FR PL PR) (fun ξ => BβR (fun j => β (ξ j)) ≤ Sb)).trans ?_
    have hVG : 0 ≤ VG (ι := ι) (κ := κ) FL FR PL PR := by
      unfold VG; exact add_nonneg (div_nonneg (variance_nonneg _ _) (Nat.cast_nonneg _))
        (div_nonneg (variance_nonneg _ _) (Nat.cast_nonneg _))
    rw [ENNReal.ofReal_add hVG (div_nonneg (variance_nonneg _ _) (Nat.cast_nonneg _))]
    exact add_le_add (Ggood_bad PL PR hg4L hg4R) (BβR_bad PR hY)
  -- the quenched bound on `G2`
  have hδs0 : 0 < δ * Q.s := by positivity
  set C1 := 2 * (L * δ * (Sb + 2 * Real.sqrt Q.α) * M4c F.C₀ c₀) + (E0 + sl * Real.exp Kb) / (δ * Q.s)
  set C2 := sl * Real.exp Kb * Q.s / (δ * Q.s)
  have hC1 : 0 ≤ C1 := by positivity
  have hC2 : 0 ≤ C2 := by positivity
  set U : (ι → ΞL) × (κ → ΞR) → ℝ := fun w => C1 + C2 * Sβ F PL PR w
  have hSi := Sβ_int F PL PR hg4L hg4R
  have hUi : Integrable U μW := (integrable_const _).add (hSi.const_mul _)
  have hU0 : ∀ w, 0 ≤ U w := fun w => by have := Sβ_nonneg F PL PR w; positivity
  have hs1 : (1:ℝ) ∈ Set.Icc (0:ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hq : ∀ w ∈ G2,
      |∫ g, pR⁻¹ * ∑ j, Φ (w.2 j) (rowL (Sum.inr j) ((F.m w).X (θs 1 g))) ∂γ -
        ∫ g, pR⁻¹ * ∑ j, Φ (w.2 j) (rowL (Sum.inr j) ((F.m w).X (θs 0 g))) ∂γ| ≤ U w := by
    rintro w ⟨hw, hbw⟩
    obtain ⟨hf0, hB⟩ := Ggood_hyps F PL PR hw
    have hr := rate_plip_RS (F.H w) hc₀ hf0 hB hL0 (φ := fun j => Φ (w.2 j)) (β := fun j => β (w.2 j))
      (fun j => hβ0 _) (fun j => hPL _) hS0 hbw hδ hδ1
    have hI1 := (zeta_wR F hΦc hBc hgr w hs1).1
    set c := ∫ g, pR⁻¹ * ∑ j, Φ (w.2 j) (rowL (Sum.inr j) ((F.m w).X (θs 0 g))) ∂γ
    have hD : 0 ≤ Q.s * ‖βv (F.C w) 0‖ := by positivity
    have hEb : 0 ≤ (1 + Q.s * ‖βv (F.C w) 0‖) * Real.exp Kb := by positivity
    unfold EPLRS at hr
    rw [F.M4c_eq w, EFam_eq F w, EFam_affine F.C₀ Q hc₀ _ _ hEb] at hr
    have hβ := beta0_Sβ F fp w
    have h1 : |∫ g, pR⁻¹ * ∑ j, Φ (w.2 j) (rowL (Sum.inr j) ((F.m w).X (θs 1 g))) ∂γ - c| ≤
        ∫ g, |pR⁻¹ * ∑ j, Φ (w.2 j) (rowL (Sum.inr j) ((F.m w).X (θs 1 g))) - c| ∂γ := by
      have e : ∫ g, pR⁻¹ * ∑ j, Φ (w.2 j) (rowL (Sum.inr j) ((F.m w).X (θs 1 g))) ∂γ - c =
          ∫ g, (pR⁻¹ * ∑ j, Φ (w.2 j) (rowL (Sum.inr j) ((F.m w).X (θs 1 g))) - c) ∂γ := by
        rw [integral_sub hI1 (integrable_const c), integral_const]; simp
      rw [e]; exact abs_integral_le_integral_abs
    refine h1.trans (hr.trans ?_)
    simp only [U, C1, C2]
    have hDle : Q.s * ‖βv (F.C w) 0‖ ≤ Q.s * Sβ F PL PR w := mul_le_mul_of_nonneg_left hβ hs.le
    have key : E0 + sl * ((1 + Q.s * ‖βv (F.C w) 0‖) * Real.exp Kb) ≤
        (E0 + sl * Real.exp Kb) + sl * Real.exp Kb * Q.s * Sβ F PL PR w := by
      nlinarith [mul_le_mul_of_nonneg_left hDle (mul_nonneg hsl heK.le)]
    have := div_le_div_of_nonneg_right key hδs0.le
    have e : ((E0 + sl * Real.exp Kb) + sl * Real.exp Kb * Q.s * Sβ F PL PR w) / (δ * Q.s) =
        (E0 + sl * Real.exp Kb) / (δ * Q.s) + sl * Real.exp Kb * Q.s / (δ * Q.s) * Sβ F PL PR w := by ring
    linarith
  have main := joint_gen_R F PL PR hg4L hg4R Φ hΦm hΦc hA0 hA2 hBc hgr hUi hU0 G2
    (add_nonneg (add_nonneg (div_nonneg (variance_nonneg _ _) (Nat.cast_nonneg _))
      (div_nonneg (variance_nonneg _ _) (Nat.cast_nonneg _)))
      (div_nonneg (variance_nonneg _ _) (Nat.cast_nonneg _))) hε hq
  refine main.trans ?_
  have hSm := Sβ_mean F PL PR hg4L hg4R
  have hint : ∫ w, U w ∂μW = C1 + C2 * ∫ w, Sβ F PL PR w ∂μW := by
    simp only [U]
    rw [integral_add (integrable_const _) (hSi.const_mul _), integral_const, integral_const_mul]
    simp [μW]
  rw [hint]
  have hEP : EPLRS F.C₀ Q K c₀ (Real.exp Kb * (1 + Vβ F PL PR)) hS0 hL0 =
      E0 + sl * (Real.exp Kb * (1 + Vβ F PL PR)) := by
    unfold EPLRS
    exact EFam_affine F.C₀ Q hc₀ hA' hB' (by have := Vβ_nonneg F PL PR; positivity)
  rw [hEP]
  have hδs : δ * Q.s = Real.sqrt Q.s := by
    simp only [δ]; nth_rewrite 2 [← Real.mul_self_sqrt hs.le]; field_simp
  have hmono : (E0 + sl * Real.exp Kb) / (δ * Q.s) + C2 * ∫ w, Sβ F PL PR w ∂μW ≤
      (E0 + sl * (Real.exp Kb * (1 + Vβ F PL PR))) / Real.sqrt Q.s := by
    simp only [C2]
    rw [hδs]
    have e : (E0 + sl * Real.exp Kb) / Real.sqrt Q.s + sl * Real.exp Kb * Q.s / Real.sqrt Q.s *
        ∫ w, Sβ F PL PR w ∂μW = (E0 + sl * Real.exp Kb + sl * Real.exp Kb * (Q.s * ∫ w, Sβ F PL PR w ∂μW)) /
          Real.sqrt Q.s := by ring
    rw [e]
    refine div_le_div_of_nonneg_right ?_ hq0.le
    nlinarith [mul_le_mul_of_nonneg_left hSm (mul_nonneg hsl heK.le)]
  have hfirst : 2 * (L * δ * (Sb + 2 * Real.sqrt Q.α) * M4c F.C₀ c₀) = 2 * (L * (Sb + 2 * Real.sqrt Q.α) * M4c F.C₀ c₀) / Real.sqrt Q.s := by
    simp only [δ]; field_simp
  rw [sVGR Q]
  have hC1 : C1 = 2 * (L * (Sb + 2 * Real.sqrt Q.α) * M4c F.C₀ c₀) / Real.sqrt Q.s + (E0 + sl * Real.exp Kb) / (δ * Q.s) := by
    simp only [C1]; rw [hfirst]
  have e3 : (2 * (L * (Sb + 2 * Real.sqrt Q.α) * M4c F.C₀ c₀) + (E0 + sl * (Real.exp Kb * (1 + Vβ F PL PR)))) /
      Real.sqrt Q.s = 2 * (L * (Sb + 2 * Real.sqrt Q.α) * M4c F.C₀ c₀) / Real.sqrt Q.s +
        (E0 + sl * (Real.exp Kb * (1 + Vβ F PL PR))) / Real.sqrt Q.s := by ring
  have e4 : (variance (fun x => ‖FL.g x 0‖ ^ 2) PL + Q.α * variance (fun x => ‖FR.g x 0‖ ^ 2) PR +
      Q.α * variance (fun x => (β x + 3) ^ 2) PR + 2 * ∫ x, (|Φ x 0| + L / 2 * β x ^ 2) ^ 2 ∂PR +
      2 * (Q.α * Bc) ^ 2 * MG F PL PR) / Q.s =
      (variance (fun x => ‖FL.g x 0‖ ^ 2) PL + Q.α * variance (fun x => ‖FR.g x 0‖ ^ 2) PR +
        Q.α * variance (fun x => (β x + 3) ^ 2) PR) / Q.s +
      (2 * ∫ x, A x ^ 2 ∂PR + 2 * (Q.α * Bc) ^ 2 * MG F PL PR) / Q.s := by simp only [A]; ring
  linarith

/-- **`thm:obs-w2`(iii), first case with dependence on `ξ_i`, mean error with random row inputs, `R`-rows**
(annealed). For a family `G(ξ)` of first-case row functions with `‖∇_aφ(0;ξ)‖ ≤ b(ξ)` (`b` continuous,
`E b⁴ < ∞`), uniform constants `g₂, k₁, k₂` for the linear growth of the gradient and the Hessian, and
`φ(0;·) ∈ L²`: `|E p⁻¹Σ_jφ(ς_j, ρ_j(x₁)) − E φ(ς, ρ*)| ≤ K/√n`, with `K` independent of `n`. -/
theorem joint_fam_R [Nonempty K] [Nonempty ι] [Nonempty κ] (F : IIDFam Q FL FR Λ N)
    (PL : Measure ΞL) (PR : Measure ΞR) [IsProbabilityMeasure PL] [IsProbabilityMeasure PR]
    (fp : PopFP F.C₀ Q FL FR PL PR)
    (hg4L : Integrable (fun ξ => ‖FL.g ξ 0‖ ^ 4) PL) (hg4R : Integrable (fun ς => ‖FR.g ς 0‖ ^ 4) PR)
    (G : ΞR → RowFn2 K) (hGm : ∀ a, Measurable fun ξ => (G ξ).φ a)
    {b : ΞR → ℝ} (hbc : Measurable b) (hb : ∀ ξ, (G ξ).g₁ ≤ b ξ) (hb4 : Integrable (fun ξ => b ξ ^ 4) PR)
    {g2 k1 k2 : ℝ} (hg20 : 0 ≤ g2) (hk10 : 0 ≤ k1) (hk20 : 0 ≤ k2)
    (hg2 : ∀ ξ, (G ξ).g₂ ≤ g2) (hk1 : ∀ ξ, (G ξ).k₁ ≤ k1) (hk2 : ∀ ξ, (G ξ).k₂ ≤ k2)
    (hΦ0 : MemLp (fun ξ => (G ξ).φ 0) 2 PR) :
    |∫ p, pR⁻¹ * ∑ j, (G (p.1.2 j)).φ (rowL (Sum.inr j) ((F.m p.1).X (θs 1 p.2)))
        ∂(((Measure.pi fun _ : ι => PL).prod (Measure.pi fun _ : κ => PR)).prod γ) -
        ∫ x, PhiR F (fun ξ a => (G ξ).φ a) x ∂PR| ≤
      (EFam F.C₀ Q K (cG Q FL FR PL PR) (Real.exp (Kbc F.C₀ Q K (cG Q FL FR PL PR)) * (1 + Vβ F PL PR))
          (A := Real.sqrt 2 * (Real.sqrt Q.α * Real.sqrt (∫ x, b x ^ 2 ∂PR + 1) + Q.α * g2))
          (B := (1 + Q.α) * (k1 + k2)) (by have := Q.hα; positivity) (by have := Q.hα; positivity) +
        variance (fun x => ‖FL.g x 0‖ ^ 2) PL + Q.α * variance (fun x => ‖FR.g x 0‖ ^ 2) PR +
        Q.α * variance (fun x => b x ^ 2) PR +
        2 * ∫ x, (|(G x).φ 0| + b x ^ 2 / 2) ^ 2 ∂PR + 2 * (Q.α * (1 / 2 + g2)) ^ 2 * MG F PL PR) / Q.s := by
  set μW := (Measure.pi fun _ : ι => PL).prod (Measure.pi fun _ : κ => PR)
  set c₀ := cG Q FL FR PL PR
  have hc₀ : 0 ≤ c₀ := Real.sqrt_nonneg _
  have hs := Q.s_pos
  have hn := pR_pos Q
  have hα := Q.hα
  set Kb := Kbc F.C₀ Q K c₀
  have heK := Real.exp_pos Kb
  set Sb := Real.sqrt (∫ x, b x ^ 2 ∂PR + 1)
  have hA' : 0 ≤ Real.sqrt 2 * (Real.sqrt Q.α * Sb + Q.α * g2) := by positivity
  have hB' : 0 ≤ (1 + Q.α) * (k1 + k2) := by positivity
  set E0 := EFam F.C₀ Q K c₀ 0 hA' hB'
  set sl := slopeF F.C₀ Q K c₀ hA' hB'
  have hsl := slopeF_nonneg F.C₀ Q hc₀ hA' hB'
  have hE0 : 0 ≤ E0 := by unfold E0 EFam; positivity
  set Φ : ΞR → EK → ℝ := fun ξ a => (G ξ).φ a
  set A : ΞR → ℝ := fun ξ => |(G ξ).φ 0| + b ξ ^ 2 / 2
  set Bc := 1 / 2 + g2
  have hA0 : ∀ ξ, 0 ≤ A ξ := fun ξ => by simp only [A]; positivity
  have hBc : 0 ≤ Bc := by simp only [Bc]; positivity
  have hgr : ∀ ξ a, |Φ ξ a| ≤ A ξ + Bc * ‖a‖ ^ 2 := fun ξ a => by
    have h := (G ξ).abs_le2 a
    have h1 := (G ξ).g₁_nonneg
    have hb' := hb ξ
    have : (G ξ).g₁ ^ 2 ≤ b ξ ^ 2 := pow_le_pow_left₀ h1 hb' 2
    have := mul_le_mul_of_nonneg_right (add_le_add_left (hg2 ξ) (1 / 2 : ℝ)) (sq_nonneg ‖a‖)
    simp only [Φ, A, Bc]; linarith
  have hY := memLp_sq_of_four PR hbc hb4
  have hA2 : MemLp A 2 PR := MemLp.ae_eq (Filter.Eventually.of_forall fun x => by
      show |(G x).φ 0| + 1 / 2 * b x ^ 2 = A x
      simp only [A]; ring) (hΦ0.abs.add (hY.const_mul (1 / 2)))
  -- the good event
  set G2 : Set ((ι → ΞL) × (κ → ΞR)) :=
    {w | w ∈ Ggood Q FL FR PL PR ∧ ∑ j, b (w.2 j) ^ 2 / pR ≤ ∫ x, b x ^ 2 ∂PR + 1}
  have hVG : 0 ≤ VG (ι := ι) (κ := κ) FL FR PL PR := by
    unfold VG; exact add_nonneg (div_nonneg (variance_nonneg _ _) (Nat.cast_nonneg _))
      (div_nonneg (variance_nonneg _ _) (Nat.cast_nonneg _))
  have hε : μW G2ᶜ ≤ ENNReal.ofReal (VG (ι := ι) (κ := κ) FL FR PL PR +
      variance (fun x => b x ^ 2) PR / pR) := by
    refine (add_R_le _ _ (Ggood Q FL FR PL PR)
      (fun ξ => ∑ j, b (ξ j) ^ 2 / pR ≤ ∫ x, b x ^ 2 ∂PR + 1)).trans ?_
    rw [ENNReal.ofReal_add hVG (div_nonneg (variance_nonneg _ _) (Nat.cast_nonneg _))]
    exact add_le_add (Ggood_bad PL PR hg4L hg4R) (sq_bad (τ := κ) PR hY)
  -- the quenched bound on `G2`
  set C1 := (E0 + sl * Real.exp Kb) / Q.s
  set C2 := sl * Real.exp Kb
  have hC1 : 0 ≤ C1 := by positivity
  have hC2 : 0 ≤ C2 := by positivity
  set U : (ι → ΞL) × (κ → ΞR) → ℝ := fun w => C1 + C2 * Sβ F PL PR w
  have hSi := Sβ_int F PL PR hg4L hg4R
  have hUi : Integrable U μW := (integrable_const _).add (hSi.const_mul _)
  have hU0 : ∀ w, 0 ≤ U w := fun w => by have := Sβ_nonneg F PL PR w; positivity
  have hs1 : (1:ℝ) ∈ Set.Icc (0:ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hcΦ : ∀ ξ, Continuous (Φ ξ) := fun ξ => continuous_iff_continuousAt.2 fun y => ((G ξ).hφ y).continuousAt
  have hmΦ : Measurable fun p : ΞR × EK => Φ p.1 p.2 := measurable_carath hcΦ hGm
  have hq : ∀ w ∈ G2,
      |∫ g, pR⁻¹ * ∑ j, Φ (w.2 j) (rowL (Sum.inr j) ((F.m w).X (θs 1 g))) ∂γ -
        ∫ g, pR⁻¹ * ∑ j, Φ (w.2 j) (rowL (Sum.inr j) ((F.m w).X (θs 0 g))) ∂γ| ≤ U w := by
    rintro w ⟨hw, hbw⟩
    obtain ⟨hf0, hB⟩ := Ggood_hyps F PL PR hw
    have hsa := Real.sqrt_nonneg Q.α
    have hsα : Real.sqrt Q.α ≤ 1 + Q.α := by nlinarith [Real.sq_sqrt hα.le, sq_nonneg (Real.sqrt Q.α - 1)]
    have h1 : Real.sqrt 2 * Real.sqrt Q.α * Real.sqrt (∑ j, (G (w.2 j)).g₁ ^ 2 / pR) ≤
        Real.sqrt 2 * (Real.sqrt Q.α * Sb + Q.α * g2) := by
      have : ∑ j, (G (w.2 j)).g₁ ^ 2 / pR ≤ ∑ j, b (w.2 j) ^ 2 / pR := sum_le_sum fun j _ =>
        div_le_div_of_nonneg_right (pow_le_pow_left₀ (G _).g₁_nonneg (hb _) 2) hn.le
      have h := Real.sqrt_le_sqrt (this.trans hbw)
      have := mul_le_mul_of_nonneg_left h hsa
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
      nlinarith [mul_nonneg hα.le hg20]
    have h2 : ∀ j, Real.sqrt 2 * (Q.α * (G (w.2 j)).g₂) ≤ Real.sqrt 2 * (Real.sqrt Q.α * Sb + Q.α * g2) :=
      fun j => mul_le_mul_of_nonneg_left (by
        nlinarith [mul_le_mul_of_nonneg_left (hg2 (w.2 j)) hα.le, mul_nonneg hsa
          (Real.sqrt_nonneg (∫ x, b x ^ 2 ∂PR + 1))]) (Real.sqrt_nonneg _)
    have hk12 : 0 ≤ k1 + k2 := by positivity
    have h3 : ∀ j, Q.α * (G (w.2 j)).k₁ ≤ (1 + Q.α) * (k1 + k2) * Q.s := fun j => by
      have h := mul_le_mul_of_nonneg_left (hk1 (w.2 j)) hα.le
      have : (1 + Q.α) * (k1 + k2) ≤ (1 + Q.α) * (k1 + k2) * Q.s :=
        le_mul_of_one_le_right (by positivity) Q.s_one
      nlinarith
    have h4 : ∀ j, Q.α * (G (w.2 j)).k₂ ≤ (1 + Q.α) * (k1 + k2) := fun j => by
      have := mul_le_mul_of_nonneg_left (hk2 (w.2 j)) hα.le
      nlinarith
    have h5 : ∑ j, (G (w.2 j)).k₁ / pR ≤ (1 + Q.α) * (k1 + k2) := by
      calc ∑ j, (G (w.2 j)).k₁ / pR ≤ ∑ _j : κ, k1 / pR :=
            sum_le_sum fun j _ => div_le_div_of_nonneg_right (hk1 _) hn.le
        _ = k1 := by rw [sum_const, card_univ, nsmul_eq_mul, mul_div_cancel₀ _ hn.ne']
        _ ≤ _ := by nlinarith
    have h6 : Real.sqrt Q.α * Real.sqrt (∑ j, (G (w.2 j)).k₂ ^ 2 / pR) ≤ (1 + Q.α) * (k1 + k2) := by
      have : ∑ j, (G (w.2 j)).k₂ ^ 2 / pR ≤ k2 ^ 2 := by
        calc ∑ j, (G (w.2 j)).k₂ ^ 2 / pR ≤ ∑ _j : κ, k2 ^ 2 / pR :=
              sum_le_sum fun j _ => div_le_div_of_nonneg_right
                (pow_le_pow_left₀ (G _).hk₂ (hk2 _) 2) hn.le
          _ = k2 ^ 2 := by rw [sum_const, card_univ, nsmul_eq_mul, mul_div_cancel₀ _ hn.ne']
      have h : Real.sqrt (∑ j, (G (w.2 j)).k₂ ^ 2 / pR) ≤ k2 :=
        (Real.sqrt_le_sqrt this).trans (Real.sqrt_sq hk20).le
      calc _ ≤ Real.sqrt Q.α * k2 := mul_le_mul_of_nonneg_left h hsa
        _ ≤ (1 + Q.α) * k2 := mul_le_mul_of_nonneg_right hsα hk20
        _ ≤ _ := by nlinarith
    have hr := rate_fam_R (F.H w) hc₀ hf0 hB (fun j => G (w.2 j)) hA' hB' h1 h2 h3 h4 h5 h6
    have hI1 := (zeta_wR F hcΦ hBc hgr w hs1).1
    set c := ∫ g, pR⁻¹ * ∑ j, Φ (w.2 j) (rowL (Sum.inr j) ((F.m w).X (θs 0 g))) ∂γ
    have hD : 0 ≤ Q.s * ‖βv (F.C w) 0‖ := by positivity
    have hEb : 0 ≤ (1 + Q.s * ‖βv (F.C w) 0‖) * Real.exp Kb := by positivity
    rw [EFam_eq F w, EFam_affine F.C₀ Q hc₀ _ _ hEb] at hr
    have hβ := beta0_Sβ F fp w
    have hh1 : |∫ g, pR⁻¹ * ∑ j, Φ (w.2 j) (rowL (Sum.inr j) ((F.m w).X (θs 1 g))) ∂γ - c| ≤
        ∫ g, |pR⁻¹ * ∑ j, Φ (w.2 j) (rowL (Sum.inr j) ((F.m w).X (θs 1 g))) - c| ∂γ := by
      have e : ∫ g, pR⁻¹ * ∑ j, Φ (w.2 j) (rowL (Sum.inr j) ((F.m w).X (θs 1 g))) ∂γ - c =
          ∫ g, (pR⁻¹ * ∑ j, Φ (w.2 j) (rowL (Sum.inr j) ((F.m w).X (θs 1 g))) - c) ∂γ := by
        rw [integral_sub hI1 (integrable_const c), integral_const]; simp
      rw [e]; exact abs_integral_le_integral_abs
    refine hh1.trans (hr.trans ?_)
    simp only [U, C1, C2]
    have hDle : Q.s * ‖βv (F.C w) 0‖ ≤ Q.s * Sβ F PL PR w := mul_le_mul_of_nonneg_left hβ hs.le
    have key : E0 + sl * ((1 + Q.s * ‖βv (F.C w) 0‖) * Real.exp Kb) ≤
        (E0 + sl * Real.exp Kb) + sl * Real.exp Kb * Q.s * Sβ F PL PR w := by
      nlinarith [mul_le_mul_of_nonneg_left hDle (mul_nonneg hsl heK.le)]
    have := div_le_div_of_nonneg_right key hs.le
    have e : ((E0 + sl * Real.exp Kb) + sl * Real.exp Kb * Q.s * Sβ F PL PR w) / Q.s =
        (E0 + sl * Real.exp Kb) / Q.s + sl * Real.exp Kb * Sβ F PL PR w := by field_simp
    linarith
  have main := joint_gen_R F PL PR hg4L hg4R Φ hmΦ hcΦ hA0 hA2 hBc hgr hUi hU0 G2
    (add_nonneg hVG (div_nonneg (variance_nonneg _ _) (Nat.cast_nonneg _))) hε hq
  refine main.trans ?_
  have hSm := Sβ_mean F PL PR hg4L hg4R
  have hint : ∫ w, U w ∂μW = C1 + C2 * ∫ w, Sβ F PL PR w ∂μW := by
    simp only [U]
    rw [integral_add (integrable_const _) (hSi.const_mul _), integral_const, integral_const_mul]
    simp [μW]
  rw [hint]
  have hEP : EFam F.C₀ Q K c₀ (Real.exp Kb * (1 + Vβ F PL PR)) hA' hB' =
      E0 + sl * (Real.exp Kb * (1 + Vβ F PL PR)) :=
    EFam_affine F.C₀ Q hc₀ hA' hB' (by have := Vβ_nonneg F PL PR; positivity)
  rw [hEP]
  have hmono : C1 + C2 * ∫ w, Sβ F PL PR w ∂μW ≤ (E0 + sl * (Real.exp Kb * (1 + Vβ F PL PR))) / Q.s := by
    simp only [C1, C2]
    rw [div_add' _ _ _ hs.ne', div_le_div_iff_of_pos_right hs]
    nlinarith [mul_le_mul_of_nonneg_left hSm (mul_nonneg hsl heK.le)]
  have hlast : Q.s * (VG (ι := ι) (κ := κ) FL FR PL PR + variance (fun x => b x ^ 2) PR / pR) =
      (variance (fun x => ‖FL.g x 0‖ ^ 2) PL + Q.α * variance (fun x => ‖FR.g x 0‖ ^ 2) PR +
        Q.α * variance (fun x => b x ^ 2) PR) / Q.s := by
    rw [← sVGR Q]; unfold VG; ring
  rw [hlast]
  have e4 : (E0 + sl * (Real.exp Kb * (1 + Vβ F PL PR)) + variance (fun x => ‖FL.g x 0‖ ^ 2) PL +
      Q.α * variance (fun x => ‖FR.g x 0‖ ^ 2) PR + Q.α * variance (fun x => b x ^ 2) PR +
      2 * ∫ x, (|(G x).φ 0| + b x ^ 2 / 2) ^ 2 ∂PR + 2 * (Q.α * (1 / 2 + g2)) ^ 2 * MG F PL PR) / Q.s =
      (E0 + sl * (Real.exp Kb * (1 + Vβ F PL PR))) / Q.s +
      (variance (fun x => ‖FL.g x 0‖ ^ 2) PL + Q.α * variance (fun x => ‖FR.g x 0‖ ^ 2) PR +
        Q.α * variance (fun x => b x ^ 2) PR) / Q.s +
      (2 * ∫ x, A x ^ 2 ∂PR + 2 * (Q.α * Bc) ^ 2 * MG F PL PR) / Q.s := by simp only [A, Bc]; ring
  rw [e4]
  linarith

/-! ### The second moment of the rows, jointly over the row inputs and `g` -/

lemma rowsL_sq_le (Q : Consts ι κ) (z : Sp) :
    nR⁻¹ * ∑ i, ‖rowL (κ := κ) (Sum.inl i) z‖ ^ 2 ≤ (1 + ‖z‖ / Q.s) ^ 2 := by
  have hn := nR_pos Q
  have hs := Q.s_pos
  have h2 : ∑ i, ‖rowL (κ := κ) (Sum.inl i) z‖ ^ 2 ≤ ‖z‖ ^ 2 := by
    rw [← sum_norm_rowL_sq z, Fintype.sum_sum_type]
    have : 0 ≤ ∑ j : κ, ‖rowL (ι := ι) (Sum.inr j) z‖ ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
    linarith
  have e : nR⁻¹ * ‖z‖ ^ 2 = (‖z‖ / Q.s) ^ 2 := by rw [div_pow, Q.s_sq]; ring
  have := div_nonneg (norm_nonneg z) hs.le
  calc _ ≤ nR⁻¹ * ‖z‖ ^ 2 := mul_le_mul_of_nonneg_left h2 (inv_nonneg.2 hn.le)
    _ ≤ _ := by rw [e]; nlinarith

lemma rowsR_sq_le (Q : Consts ι κ) (z : Sp) :
    pR⁻¹ * ∑ j, ‖rowL (ι := ι) (Sum.inr j) z‖ ^ 2 ≤ Q.α * (1 + ‖z‖ / Q.s) ^ 2 := by
  have h := zeta_leR (K := K) (Q := Q) (Φ := fun _ a => ‖a‖ ^ 2) (A := fun _ => 0) zero_le_one
    (fun j a => by simp) z
  simp only [sum_const_zero, mul_zero, zero_add, one_mul, abs_of_nonneg (mul_nonneg
    (inv_nonneg.2 (pR_pos Q).le) (sum_nonneg fun j _ => sq_nonneg _))] at h
  simpa [mul_comm] using h

variable [Nonempty ι] [Nonempty κ] in
/-- **`E(1 + ‖x₁‖/√n)² ≤ 1 + M_G`**, jointly over the row inputs and `g`. -/
lemma sqX_int [Nonempty K] (F : IIDFam Q FL FR Λ N) (PL : Measure ΞL) (PR : Measure ΞR)
    [IsProbabilityMeasure PL] [IsProbabilityMeasure PR]
    (hg4L : Integrable (fun ξ => ‖FL.g ξ 0‖ ^ 4) PL) (hg4R : Integrable (fun ς => ‖FR.g ς 0‖ ^ 4) PR) :
    Integrable (fun p : ((ι → ΞL) × (κ → ΞR)) × (Fin (N + 1) → ℝ) =>
        (1 + ‖(F.m p.1).X (θs 1 p.2)‖ / Q.s) ^ 2)
      (((Measure.pi fun _ : ι => PL).prod (Measure.pi fun _ : κ => PR)).prod γ) ∧
    ∫ p, (1 + ‖(F.m p.1).X (θs 1 p.2)‖ / Q.s) ^ 2
      ∂(((Measure.pi fun _ : ι => PL).prod (Measure.pi fun _ : κ => PR)).prod γ) ≤ 1 + MG F PL PR := by
  set μW := (Measure.pi fun _ : ι => PL).prod (Measure.pi fun _ : κ => PR)
  have hs := Q.s_pos
  have hs1 : (1:ℝ) ∈ Set.Icc (0:ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  obtain ⟨hGi, hGe⟩ := G4_int (ι := ι) (κ := κ) PL PR F hg4L hg4R
  have hX : Continuous fun p : ((ι → ΞL) × (κ → ΞR)) × (Fin (N + 1) → ℝ) => (F.m p.1).X (θs 1 p.2) :=
    F.continuous_X.comp (continuous_fst.prodMk ((continuous_thS (N := N) 1).comp continuous_snd))
  have hc : Continuous fun p : ((ι → ΞL) × (κ → ΞR)) × (Fin (N + 1) → ℝ) =>
      (1 + ‖(F.m p.1).X (θs 1 p.2)‖ / Q.s) ^ 2 := by
    exact ((continuous_const.add (hX.norm.div_const _)).pow 2)
  have hw : ∀ w, Integrable (fun g => (1 + ‖(F.m w).X (θs 1 g)‖ / Q.s) ^ 2) γ ∧
      ∫ g, (1 + ‖(F.m w).X (θs 1 g)‖ / Q.s) ^ 2 ∂γ ≤ 1 + G4 F w := fun w => by
    set c := ‖(F.m w).gf 0‖ / Q.s
    have hc0 : 0 ≤ c := div_nonneg (norm_nonneg _) hs.le
    have hf0 : ‖(F.m w).gf 0‖ ≤ c * Real.sqrt nR := le_of_eq (by
      simp only [c]; change _ = _ / Q.s * Q.s; field_simp)
    obtain ⟨hI, hM⟩ := W2_bd (F.C w) Q hc0 hf0 hs1
    exact ⟨hI, (hM.trans (Real.sqrt_le_sqrt (M4_le_G4 F w))).trans (sqrt_le_one_add (G4_nonneg F w))⟩
  have hI : Integrable (fun p : ((ι → ΞL) × (κ → ΞR)) × (Fin (N + 1) → ℝ) =>
      (1 + ‖(F.m p.1).X (θs 1 p.2)‖ / Q.s) ^ 2) (μW.prod γ) := by
    refine (integrable_prod_iff hc.aestronglyMeasurable).2
      ⟨Filter.Eventually.of_forall fun w => (hw w).1, ?_⟩
    refine Integrable.mono' ((integrable_const 1).add hGi) hc.aestronglyMeasurable.norm.integral_prod_right'
      (Filter.Eventually.of_forall fun w => ?_)
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    have e : ∫ g, ‖(1 + ‖(F.m w).X (θs 1 g)‖ / Q.s) ^ 2‖ ∂γ =
        ∫ g, (1 + ‖(F.m w).X (θs 1 g)‖ / Q.s) ^ 2 ∂γ :=
      integral_congr_ae (Filter.Eventually.of_forall fun g => Real.norm_of_nonneg (sq_nonneg _))
    rw [e]; exact (hw w).2
  refine ⟨hI, ?_⟩
  rw [integral_prod _ hI]
  calc ∫ w, ∫ g, (1 + ‖(F.m w).X (θs 1 g)‖ / Q.s) ^ 2 ∂γ ∂μW ≤ ∫ w, (1 + G4 F w) ∂μW :=
        integral_mono (hI.integral_prod_left) ((integrable_const 1).add hGi) fun w => (hw w).2
    _ = 1 + MG F PL PR := by
        rw [integral_add (integrable_const 1) hGi, hGe]; simp [μW]

end FrozenCGMT.Bridge
