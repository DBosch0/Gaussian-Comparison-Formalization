/-
**`thm:nonconvex`, `thm:sgd`: `cor:obs-smooth` with the row-input factor `‖ξ‖/√n`** (annealed, every `s₁ ∈ [0, 1]`).

The paper's hypothesis of `cor:obs-smooth` is

  `‖∇_x ζ(x; ξ)‖ ≤ C_ζ n^{-1/2} (1 + ‖x‖/√n + ‖ξ‖/√n)^q`,   `‖∇²_x ζ(x; ξ)‖ ≤ C_ζ n^{-1} (1 + ‖x‖/√n + ‖ξ‖/√n)^q`.

`MSR/ObsAnn` proves the conclusion for bounds uniform in the row inputs. Here the bounds may contain any nonnegative
measurable function `λ(w)` of the row inputs with `E λ^{4(q+1)} ≤ Λ` (`PopProb.obs_smooth_lam_ann`); for GD and SGD,
`λ(w) = ‖w‖/√n` with `‖w‖² = Σ_i y_i² + Σ_j w_{0,j}²` (`GDPop.obs_smooth_xi_gd`, `SGDPop.obs_smooth_xi_sgd`), and
`E λ^{4(q+1)}` is bounded independently of `n` by the moments of the row inputs (`lamGD_moment`).

The proof bounds `M₁, M₂` of `thm:obs` (`obs_gen_ann`) through
* `Wt_LN_ann`: `E_{w,g} W^{4(q+1)} ≤ MWN` (independent of `n` and `s`), with `1 + ‖x‖/√n ≤ W`;
* `(1 + a + λ)^m ≤ 2^m (W^m + λ^m)` and `x^m ≤ 1 + x^N` for `m ≤ N`.
-/
import FrozenCGMT.MSR.ObsGenAnn
import FrozenCGMT.MSR.ObsAnnGD

open Matrix Finset RealInnerProductSpace FrozenCGMT.Gauss MeasureTheory WithLp ProbabilityTheory

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1200000

namespace FrozenCGMT.MSR

open FrozenCGMT.Bridge
open FrozenCGMT.Est (fro Consts)

/-- `x^m ≤ 1 + x^N` for `x ≥ 0` and `m ≤ N`. -/
lemma pow_le_one_add_pow {x : ℝ} (hx : 0 ≤ x) {m N : ℕ} (h : m ≤ N) : x ^ m ≤ 1 + x ^ N := by
  rcases le_total x 1 with h1 | h1
  · have := pow_le_one₀ hx h1 (n := m); have := pow_nonneg hx N; linarith
  · have := pow_le_pow_right₀ h1 h; linarith

/-- `x^m ≤ x^N` for `x ≥ 1` and `m ≤ N`. -/
lemma pow_le_pow_of_one_le {x : ℝ} (hx : 1 ≤ x) {m N : ℕ} (h : m ≤ N) : x ^ m ≤ x ^ N :=
  pow_le_pow_right₀ hx h

/-- `(1 + a + λ)^m ≤ 2^m (1 + W^N + λ^N)` when `1 + a ≤ W`, `W ≥ 1`, `λ ≥ 0`, `m ≤ N`. -/
lemma growth_pow_le {a W l : ℝ} (ha : 0 ≤ a) (hW : 1 + a ≤ W) (hl : 0 ≤ l) {m N : ℕ} (h : m ≤ N) :
    (1 + a + l) ^ m ≤ 2 ^ m * (1 + W ^ N + l ^ N) := by
  have hW1 : 1 ≤ W := by linarith
  have h1 : (1 + a + l) ^ m ≤ (W + l) ^ m := pow_le_pow_left₀ (by positivity) (by linarith) m
  have h2 := add_pow_le_two (by linarith : (0:ℝ) ≤ W) hl m
  have h3 := pow_le_pow_of_one_le hW1 h
  have h4 := pow_le_one_add_pow hl h
  have : W ^ m + l ^ m ≤ 1 + W ^ N + l ^ N := by linarith
  calc _ ≤ _ := h1
    _ ≤ _ := h2
    _ ≤ _ := mul_le_mul_of_nonneg_left this (by positivity)

variable {ι κ K τ : Type*} [Fintype ι] [Fintype κ] [Fintype K] [Fintype τ]
  [DecidableEq ι] [DecidableEq κ] [DecidableEq K]

local notation "nR" => (Fintype.card ι : ℝ)
local notation "pR" => (Fintype.card κ : ℝ)
local notation "kR" => (Fintype.card K : ℝ)
local notation "θs" => Frozen.Core.thS
local notation "Sp" => EuclideanSpace ℝ ((ι ⊕ κ) × K)

variable {ΞL ΞR : Type*} [TopologicalSpace ΞL] [MeasurableSpace ΞL] [OpensMeasurableSpace ΞL]
  [SecondCountableTopology ΞL] [TopologicalSpace ΞR] [MeasurableSpace ΞR] [OpensMeasurableSpace ΞR]
  [SecondCountableTopology ΞR]

namespace PopProb

variable {S : Cols K} (P : PopProb S τ ΞL ΞR) (V : KP S)

/-! ### Annealed `L^{4(q+1)}` bound on `W` -/

/-- Constant for `E_{w,g} W^{4(q+1)} ≤ MWN` (independent of `n` and `s`). -/
noncomputable def MWN (Q : Consts ι κ) (q : ℕ) : ℝ :=
  P.aM V q + bM q * 2 ^ (4 * (q + 1)) *
    ((∫ ξ, g0sq P.FL ξ ^ (4 * (q + 1)) ∂P.PL) + Q.α⁻¹ ^ (4 * (q + 1)) * ∫ ς, g0sq P.FR ς ^ (4 * (q + 1)) ∂P.PR)

/-- **Annealed moment of `W`**: `E_{w,g} W^{4(q+1)} ≤ MWN` for every `s ∈ [0, 1]`. -/
theorem Wt_LN_ann [Nonempty ι] [Nonempty κ] {Q : Consts ι κ} (H : P.QHyps Q) (q : ℕ)
    (mNL : Integrable (fun ξ => g0sq P.FL ξ ^ (4 * (q + 1))) P.PL)
    (mNR : Integrable (fun ς => g0sq P.FR ς ^ (4 * (q + 1))) P.PR) {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) :
    Integrable (fun x => Mask.Wt (P.inst V x.1.1 x.1.2).core (θs s x.2) ^ (4 * (q + 1))) (P.PJ ι κ) ∧
      ∫ x, Mask.Wt (P.inst V x.1.1 x.1.2).core (θs s x.2) ^ (4 * (q + 1)) ∂(P.PJ ι κ) ≤ P.MWN V Q q := by
  have := P.pL; have := P.pR
  set N := 4 * (q + 1) with hN
  set μL := Measure.pi fun _ : ι => P.PL
  set μR := Measure.pi fun _ : κ => P.PR
  set μW := μL.prod μR
  set γ := gaussPi (NC ι κ K + 1)
  have hWc : Continuous fun x : ((ι → ΞL) × (κ → ΞR)) × (Fin (NC ι κ K + 1) → ℝ) =>
      Mask.Wt (P.inst V x.1.1 x.1.2).core (θs s x.2) ^ N :=
    ((P.continuous_WtJ V).comp (continuous_const.prodMk continuous_id)).pow N
  have iDL : Integrable (fun ξ : ι → ΞL => nR⁻¹ * ∑ i, g0sq P.FL (ξ i) ^ N) μL := by
    have mp : ∀ i, MeasurePreserving (Function.eval i) μL P.PL := fun i => measurePreserving_eval _ i
    exact (integrable_finsetSum _ fun i _ => ((mp i).integrable_comp mNL.aestronglyMeasurable).2 mNL).const_mul _
  have iDR : Integrable (fun ς : κ → ΞR => pR⁻¹ * ∑ j, g0sq P.FR (ς j) ^ N) μR := by
    have mp : ∀ j, MeasurePreserving (Function.eval j) μR P.PR := fun j => measurePreserving_eval _ j
    exact (integrable_finsetSum _ fun j _ => ((mp j).integrable_comp mNR.aestronglyMeasurable).2 mNR).const_mul _
  obtain ⟨jL, eL⟩ := int_comp_eval_fst μL μR iDL
  obtain ⟨jR, eR⟩ := int_comp_eval_snd μL μR iDR
  set fL : (ι → ΞL) × (κ → ΞR) → ℝ := fun w => nR⁻¹ * ∑ i, g0sq P.FL (w.1 i) ^ N
  set fR : (ι → ΞL) × (κ → ΞR) → ℝ := fun w => pR⁻¹ * ∑ j, g0sq P.FR (w.2 j) ^ N
  set a0 := P.aM V q
  set b0 := bM q * 2 ^ N
  set D : (ι → ΞL) × (κ → ΞR) → ℝ := fun w => a0 + b0 * (fL w + Q.α⁻¹ ^ N * fR w)
  have i1 : Integrable (fun w => fL w + Q.α⁻¹ ^ N * fR w) μW := jL.add (jR.const_mul _)
  have i2 : Integrable (fun w => b0 * (fL w + Q.α⁻¹ ^ N * fR w)) μW := i1.const_mul b0
  have iD : Integrable D μW := (integrable_const a0).add i2
  have eD : ∫ w, D w ∂μW = P.MWN V Q q := by
    simp only [D]
    rw [integral_add (integrable_const a0) i2, integral_const_mul b0,
      integral_add jL (jR.const_mul _), integral_const_mul (Q.α⁻¹ ^ N)]
    simp only [fL, fR]
    rw [eL, eR, int_avg (τ := ι) P.PL mNL, int_avg (τ := κ) P.PR mNR]
    simp only [MWN, a0, b0, probReal_univ, integral_const, smul_eq_mul, one_mul, hN]
  have hpt : ∀ w, ∫ g, Mask.Wt (P.inst V w.1 w.2).core (θs s g) ^ N ∂γ ≤ D w := fun w => by
    have h1 := P.moments_w V H.hα w q hs
    have h2 := P.Mw_le V (Q := Q) q w
    have h3 := P.c0w_pow_le V (Q := Q) N w
    have e : P.c0w V w ^ (8 * (q + 1)) = P.c0w V w ^ (2 * N) := by rw [hN]; ring_nf
    rw [e] at h2
    have hb : 0 ≤ bM q := by unfold bM; positivity
    have := mul_le_mul_of_nonneg_left h3 hb
    simp only [D, a0, b0, fL, fR]
    nlinarith
  have hi : Integrable (fun x => Mask.Wt (P.inst V x.1.1 x.1.2).core (θs s x.2) ^ N) (P.PJ ι κ) := by
    refine (integrable_prod_iff hWc.aestronglyMeasurable).2 ⟨Filter.Eventually.of_forall fun w =>
      (Mask.pg_Wt_s (P.inst V w.1 w.2).core s N).integrable
        (Mask.continuous_Wt_s (P.inst V w.1 w.2).core s N).aestronglyMeasurable, ?_⟩
    refine iD.mono' hWc.norm.aestronglyMeasurable.integral_prod_right' (Filter.Eventually.of_forall fun w => ?_)
    have hnn : ∀ g, 0 ≤ Mask.Wt (P.inst V w.1 w.2).core (θs s g) ^ N := fun _ =>
      pow_nonneg (zero_le_one.trans (Mask.one_le_Wt ((P.inst V w.1 w.2).bhyps H.h3 H.h4 H.hQ) _)) _
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun g => norm_nonneg _)]
    have e1 : ∀ g, ‖Mask.Wt (P.inst V w.1 w.2).core (θs s g) ^ N‖ =
        Mask.Wt (P.inst V w.1 w.2).core (θs s g) ^ N := fun g => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hnn g)]
    simp_rw [e1]
    exact hpt w
  refine ⟨hi, ?_⟩
  rw [show P.PJ ι κ = μW.prod γ from rfl, integral_prod _ hi, ← eD]
  exact integral_mono hi.integral_prod_left iD hpt

lemma MWN_nonneg {Q : Consts ι κ} (H : P.QHyps Q) (q : ℕ) : 0 ≤ P.MWN V Q q := by
  have hα : (0:ℝ) ≤ P.α := by rw [← H.hα]; exact Q.hα.le
  have h1 := momR_nonneg (P.A0 V) (P.G0 V) P.α (Fintype.card K) S.YL.m (q + 1) hα (Nat.cast_nonneg _)
  have h2 : 0 ≤ ∫ ξ, g0sq P.FL ξ ^ (4 * (q + 1)) ∂P.PL := integral_nonneg fun _ => pow_nonneg (sq_nonneg _) _
  have h3 : 0 ≤ ∫ ς, g0sq P.FR ς ^ (4 * (q + 1)) ∂P.PR := integral_nonneg fun _ => pow_nonneg (sq_nonneg _) _
  have h4 := Q.hα.le
  have hb : 0 ≤ bM q := by unfold bM; positivity
  unfold MWN aM; positivity

/-! ### `cor:obs-smooth` with a row-input factor -/

/-- `B = 1 + MWN + Λ`, and the constant `C · C_ζ 2^q (B^{1/4} + B^{1/2})`. -/
noncomputable def CObsLam (Q : Consts ι κ) (q : ℕ) (Cζ Λ : ℝ) : ℝ :=
  P.CObsGenAnn V Q * (Cζ * 2 ^ q * (Real.sqrt (Real.sqrt (1 + P.MWN V Q q + Λ)) +
    Real.sqrt (1 + P.MWN V Q q + Λ)))

/-- **`cor:obs-smooth` for MSR actions with a row-input factor in the bounds**, annealed, for every `s₁ ∈ [0, 1]`:
if `‖∇ζ_w(z)‖ ≤ C_ζ n^{-1/2}(1 + ‖z‖/√n + λ(w))^q` and `‖∇²ζ_w(z)‖ ≤ C_ζ n⁻¹(1 + ‖z‖/√n + λ(w))^q` with
`E λ^{4(q+1)} ≤ Λ` and `ζ_w(0)` integrable, then `|E ζ(x_{s₁}) − E ζ(x₀)| ≤ C n^{-1/2}`, `C = CObsLam` independent of
`n`. -/
theorem obs_smooth_lam_ann [Nonempty ι] [Nonempty κ] {Q : Consts ι κ} (H : P.QHyps Q) (hA : S.A.Nonempty)
    (hV : P.Φ V = V) (q : ℕ)
    (m16L : Integrable (fun ξ => g0sq P.FL ξ ^ 16) P.PL)
    (m16R : Integrable (fun ς => g0sq P.FR ς ^ 16) P.PR)
    (mNL : Integrable (fun ξ => g0sq P.FL ξ ^ (4 * (q + 1))) P.PL)
    (mNR : Integrable (fun ς => g0sq P.FR ς ^ (4 * (q + 1))) P.PR)
    {o : ((ι → ΞL) × (κ → ΞR)) → Frozen.Obs Sp} (ho : Annealed.MeasObs o)
    {lam : ((ι → ΞL) × (κ → ΞR)) → ℝ} (hlm : Measurable lam) (hl0 : ∀ w, 0 ≤ lam w)
    (hli : Integrable (fun w => lam w ^ (4 * (q + 1))) ((Measure.pi fun _ : ι => P.PL).prod
      (Measure.pi fun _ : κ => P.PR)))
    {Λ : ℝ} (hΛ : ∫ w, lam w ^ (4 * (q + 1)) ∂((Measure.pi fun _ : ι => P.PL).prod
      (Measure.pi fun _ : κ => P.PR)) ≤ Λ)
    (i0 : Integrable (fun w => (o w).Φ 0) ((Measure.pi fun _ : ι => P.PL).prod (Measure.pi fun _ : κ => P.PR)))
    {Cζ : ℝ} (hC : 0 ≤ Cζ)
    (h1 : ∀ w z, ‖(o w).gΦ z‖ ≤ Cζ / Q.s * (1 + ‖z‖ / Q.s + lam w) ^ q)
    (h2 : ∀ w z, ‖fderiv ℝ (o w).gΦ z‖ ≤ Cζ / nR * (1 + ‖z‖ / Q.s + lam w) ^ q)
    {s₁ : ℝ} (hs₁ : s₁ ∈ Set.Icc (0:ℝ) 1) :
    |∫ x, (o x.1).Φ ((P.inst V x.1.1 x.1.2).core.X (θs s₁ x.2)) ∂(P.PJ ι κ) -
      ∫ x, (o x.1).Φ ((P.inst V x.1.1 x.1.2).core.X (θs 0 x.2)) ∂(P.PJ ι κ)| ≤ P.CObsLam V Q q Cζ Λ * Q.s⁻¹ := by
  have := P.pL; have := P.pR
  have hn := nR_pos Q
  have hs0 := Q.s_pos
  set N := 4 * (q + 1) with hN
  set μW := (Measure.pi fun _ : ι => P.PL).prod (Measure.pi fun _ : κ => P.PR)
  set γ := gaussPi (NC ι κ K + 1)
  have hPJ : P.PJ ι κ = μW.prod γ := rfl
  set B := 1 + P.MWN V Q q + Λ with hB
  have hΛ0 : 0 ≤ Λ := (integral_nonneg fun w => pow_nonneg (hl0 w) _).trans hΛ
  have hB0 : 0 ≤ B := by have := P.MWN_nonneg V H q; positivity
  -- `1 + ‖x‖/√n ≤ W`
  have hWge : ∀ (w : (ι → ΞL) × (κ → ΞR)) (θ : Frozen.Par (NC ι κ K)),
      1 + ‖(P.inst V w.1 w.2).core.X θ‖ / Q.s ≤ Mask.Wt (P.inst V w.1 w.2).core θ := fun w θ => by
    have hκ := ((P.inst V w.1 w.2).bhyps H.h3 H.h4 H.hQ).hκ θ
    have h5 : 1 ≤ (P.inst V w.1 w.2).core.κb θ ^ 5 := one_le_pow₀ hκ
    have h0 : 0 ≤ ‖(P.inst V w.1 w.2).core.X θ‖ / Q.s := by positivity
    unfold Mask.Wt
    show 1 + ‖(P.inst V w.1 w.2).core.X θ‖ / Q.s ≤
      (P.inst V w.1 w.2).core.κb θ ^ 5 * (1 + ‖(P.inst V w.1 w.2).core.X θ‖ / Q.s)
    nlinarith
  -- the dominating function `1 + W^N + λ^N`
  set G : ℝ → ((ι → ΞL) × (κ → ΞR)) × (Fin (NC ι κ K + 1) → ℝ) → ℝ := fun t x =>
    1 + Mask.Wt (P.inst V x.1.1 x.1.2).core (θs t x.2) ^ N + lam x.1 ^ N
  have hlJ := (int_comp_eval_fst μW γ hli)
  have iG : ∀ t ∈ Set.Icc (0:ℝ) 1, Integrable (G t) (P.PJ ι κ) ∧ ∫ x, G t x ∂(P.PJ ι κ) ≤ B := fun t ht => by
    obtain ⟨iW, eW⟩ := P.Wt_LN_ann V H q mNL mNR ht
    have i1 : Integrable (fun x : ((ι → ΞL) × (κ → ΞR)) × (Fin (NC ι κ K + 1) → ℝ) => lam x.1 ^ N)
        (P.PJ ι κ) := hlJ.1
    have i01 : Integrable (fun x : ((ι → ΞL) × (κ → ΞR)) × (Fin (NC ι κ K + 1) → ℝ) =>
        1 + Mask.Wt (P.inst V x.1.1 x.1.2).core (θs t x.2) ^ N) (P.PJ ι κ) := (integrable_const 1).add iW
    refine ⟨i01.add i1, ?_⟩
    have a1 := integral_add i01 i1
    have a2 := integral_add (integrable_const (1:ℝ)) iW
    have a3 : ∫ x, lam x.1 ^ N ∂(P.PJ ι κ) = ∫ w, lam w ^ N ∂μW := by rw [hPJ]; exact hlJ.2
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul] at a2
    change ∫ x, (1 + Mask.Wt (P.inst V x.1.1 x.1.2).core (θs t x.2) ^ N + lam x.1 ^ N) ∂(P.PJ ι κ) ≤ B
    rw [a1, a2, a3]; linarith
  have hG0 : ∀ t x, 0 ≤ G t x := fun t x => by
    have := zero_le_one.trans (Mask.one_le_Wt ((P.inst V x.1.1 x.1.2).bhyps H.h3 H.h4 H.hQ) (θs t x.2))
    have := hl0 x.1; simp only [G]; positivity
  -- pointwise bounds
  have pg : ∀ t x, ‖(o x.1).gΦ ((P.inst V x.1.1 x.1.2).core.X (θs t x.2))‖ ^ 4 ≤
      (Cζ / Q.s * 2 ^ q) ^ 4 * G t x := fun t x => by
    have hb := h1 x.1 ((P.inst V x.1.1 x.1.2).core.X (θs t x.2))
    have hg := growth_pow_le (div_nonneg (norm_nonneg _) hs0.le)
      (hWge x.1 (θs t x.2)) (hl0 x.1) (m := 4 * q) (N := N) (by omega)
    have e : (Cζ / Q.s * (1 + ‖(P.inst V x.1.1 x.1.2).core.X (θs t x.2)‖ / Q.s + lam x.1) ^ q) ^ 4 =
        (Cζ / Q.s) ^ 4 * (1 + ‖(P.inst V x.1.1 x.1.2).core.X (θs t x.2)‖ / Q.s + lam x.1) ^ (4 * q) := by ring
    calc _ ≤ (Cζ / Q.s * (1 + ‖(P.inst V x.1.1 x.1.2).core.X (θs t x.2)‖ / Q.s + lam x.1) ^ q) ^ 4 :=
          pow_le_pow_left₀ (norm_nonneg _) hb 4
      _ = _ := e
      _ ≤ (Cζ / Q.s) ^ 4 * (2 ^ (4 * q) * G t x) := mul_le_mul_of_nonneg_left hg (by positivity)
      _ = _ := by ring
  have ph : ∀ t x, ‖fderiv ℝ (o x.1).gΦ ((P.inst V x.1.1 x.1.2).core.X (θs t x.2))‖ ^ 2 ≤
      (Cζ / nR * 2 ^ q) ^ 2 * G t x := fun t x => by
    have hb := h2 x.1 ((P.inst V x.1.1 x.1.2).core.X (θs t x.2))
    have hg := growth_pow_le (div_nonneg (norm_nonneg _) hs0.le)
      (hWge x.1 (θs t x.2)) (hl0 x.1) (m := 2 * q) (N := N) (by omega)
    have e : (Cζ / nR * (1 + ‖(P.inst V x.1.1 x.1.2).core.X (θs t x.2)‖ / Q.s + lam x.1) ^ q) ^ 2 =
        (Cζ / nR) ^ 2 * (1 + ‖(P.inst V x.1.1 x.1.2).core.X (θs t x.2)‖ / Q.s + lam x.1) ^ (2 * q) := by ring
    calc _ ≤ (Cζ / nR * (1 + ‖(P.inst V x.1.1 x.1.2).core.X (θs t x.2)‖ / Q.s + lam x.1) ^ q) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hb 2
      _ = _ := e
      _ ≤ (Cζ / nR) ^ 2 * (2 ^ (2 * q) * G t x) := mul_le_mul_of_nonneg_left hg (by positivity)
      _ = _ := by ring
  -- `|ζ(z)| ≤ |ζ(0)| + C_ζ (1 + ‖z‖/√n + λ)^{q+1}`
  have pΦ : ∀ w (z : Sp), |(o w).Φ z| ≤ |(o w).Φ 0| + Cζ * (1 + ‖z‖ / Q.s + lam w) ^ (q + 1) := fun w z => by
    have hball : ∀ y ∈ Metric.closedBall (0:Sp) ‖z‖, ‖innerSL ℝ ((o w).gΦ y)‖ ≤
        Cζ / Q.s * (1 + ‖z‖ / Q.s + lam w) ^ q := by
      intro y hy
      rw [mem_closedBall_zero_iff] at hy
      rw [innerSL_apply_norm]
      refine (h1 w y).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by have := hl0 w; positivity) ?_ q)
        (by positivity))
      have := div_le_div_of_nonneg_right hy hs0.le
      linarith
    have hmv := (convex_closedBall (0:Sp) ‖z‖).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun y _ => ((o w).hΦ y).hasFDerivWithinAt) hball (Metric.mem_closedBall_self (norm_nonneg z))
      (by simp : z ∈ Metric.closedBall (0:Sp) ‖z‖)
    rw [sub_zero] at hmv
    have hl := hl0 w
    have e : Cζ / Q.s * (1 + ‖z‖ / Q.s + lam w) ^ q * ‖z‖ ≤ Cζ * (1 + ‖z‖ / Q.s + lam w) ^ (q + 1) := by
      rw [pow_succ]
      have h1 : ‖z‖ / Q.s ≤ 1 + ‖z‖ / Q.s + lam w := by linarith
      calc Cζ / Q.s * (1 + ‖z‖ / Q.s + lam w) ^ q * ‖z‖ =
            Cζ * (1 + ‖z‖ / Q.s + lam w) ^ q * (‖z‖ / Q.s) := by field_simp
        _ ≤ Cζ * (1 + ‖z‖ / Q.s + lam w) ^ q * (1 + ‖z‖ / Q.s + lam w) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = _ := by ring
    have := abs_sub_abs_le_abs_sub ((o w).Φ z) ((o w).Φ 0)
    rw [← Real.norm_eq_abs ((o w).Φ z - (o w).Φ 0)] at this
    linarith
  have mwx : ∀ t, Measurable fun x : ((ι → ΞL) × (κ → ΞR)) × (Fin (NC ι κ K + 1) → ℝ) =>
      (x.1, (P.inst V x.1.1 x.1.2).core.X (θs t x.2)) := fun t =>
    measurable_fst.prodMk ((P.continuous_XJ V).comp (continuous_const.prodMk continuous_id)).measurable
  have i0J := (int_comp_eval_fst μW γ i0.abs).1
  have iΦ : ∀ t ∈ Set.Icc (0:ℝ) 1, Integrable (fun x => (o x.1).Φ ((P.inst V x.1.1 x.1.2).core.X (θs t x.2)))
      (P.PJ ι κ) := fun t ht => by
    have m : AEStronglyMeasurable (fun x : ((ι → ΞL) × (κ → ΞR)) × (Fin (NC ι κ K + 1) → ℝ) =>
        (o x.1).Φ ((P.inst V x.1.1 x.1.2).core.X (θs t x.2))) (P.PJ ι κ) :=
      (ho.mΦ.comp (mwx t)).aestronglyMeasurable
    refine (i0J.add ((iG t ht).1.const_mul (Cζ * 2 ^ (q + 1)))).mono' m (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs]
    have hp := pΦ x.1 ((P.inst V x.1.1 x.1.2).core.X (θs t x.2))
    have hg := growth_pow_le (div_nonneg (norm_nonneg _) hs0.le)
      (hWge x.1 (θs t x.2)) (hl0 x.1) (m := q + 1) (N := N) (by omega)
    have := mul_le_mul_of_nonneg_left hg hC
    show _ ≤ |(o x.1).Φ 0| + Cζ * 2 ^ (q + 1) *
      (1 + Mask.Wt (P.inst V x.1.1 x.1.2).core (θs t x.2) ^ N + lam x.1 ^ N)
    linarith
  have mg : ∀ t, AEStronglyMeasurable (fun x : ((ι → ΞL) × (κ → ΞR)) × (Fin (NC ι κ K + 1) → ℝ) =>
      ‖(o x.1).gΦ ((P.inst V x.1.1 x.1.2).core.X (θs t x.2))‖ ^ 4) (P.PJ ι κ) := fun t =>
    ((ho.mg.comp (mwx t)).pow_const 4).aestronglyMeasurable
  have mh : ∀ t, AEStronglyMeasurable (fun x : ((ι → ΞL) × (κ → ΞR)) × (Fin (NC ι κ K + 1) → ℝ) =>
      ‖fderiv ℝ (o x.1).gΦ ((P.inst V x.1.1 x.1.2).core.X (θs t x.2))‖ ^ 2) (P.PJ ι κ) := fun t =>
    ((ho.mH.comp (mwx t)).pow_const 2).aestronglyMeasurable
  have ig : ∀ t ∈ Set.Ioo (0:ℝ) 1, Integrable (fun x =>
      ‖(o x.1).gΦ ((P.inst V x.1.1 x.1.2).core.X (θs t x.2))‖ ^ 4) (P.PJ ι κ) := fun t ht =>
    ((iG t (Set.Ioo_subset_Icc_self ht)).1.const_mul _).mono' (mg t) (Filter.Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]; exact pg t x)
  have ih : ∀ t ∈ Set.Ioo (0:ℝ) 1, Integrable (fun x =>
      ‖fderiv ℝ (o x.1).gΦ ((P.inst V x.1.1 x.1.2).core.X (θs t x.2))‖ ^ 2) (P.PJ ι κ) := fun t ht =>
    ((iG t (Set.Ioo_subset_Icc_self ht)).1.const_mul _).mono' (mh t) (Filter.Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]; exact ph t x)
  set M₁ := Cζ / Q.s * 2 ^ q * Real.sqrt (Real.sqrt B)
  set M₂ := Cζ / nR * 2 ^ q * Real.sqrt B
  have q4 : Real.sqrt (Real.sqrt B) ^ 4 = B := by
    rw [show (4:ℕ) = 2 * 2 from rfl, pow_mul, Real.sq_sqrt (Real.sqrt_nonneg _), Real.sq_sqrt hB0]
  have e1 : ∀ t ∈ Set.Ioo (0:ℝ) 1, ∫ x, ‖(o x.1).gΦ ((P.inst V x.1.1 x.1.2).core.X (θs t x.2))‖ ^ 4
      ∂(P.PJ ι κ) ≤ M₁ ^ 4 := fun t ht => by
    have ht' := Set.Ioo_subset_Icc_self ht
    refine (integral_mono (ig t ht) ((iG t ht').1.const_mul _) (pg t)).trans ?_
    rw [integral_const_mul]
    have : M₁ ^ 4 = (Cζ / Q.s * 2 ^ q) ^ 4 * B := by simp only [M₁]; rw [mul_pow, q4]
    rw [this]
    exact mul_le_mul_of_nonneg_left (iG t ht').2 (by positivity)
  have e2 : ∀ t ∈ Set.Ioo (0:ℝ) 1, ∫ x, ‖fderiv ℝ (o x.1).gΦ ((P.inst V x.1.1 x.1.2).core.X (θs t x.2))‖ ^ 2
      ∂(P.PJ ι κ) ≤ M₂ ^ 2 := fun t ht => by
    have ht' := Set.Ioo_subset_Icc_self ht
    refine (integral_mono (ih t ht) ((iG t ht').1.const_mul _) (ph t)).trans ?_
    rw [integral_const_mul]
    have : M₂ ^ 2 = (Cζ / nR * 2 ^ q) ^ 2 * B := by simp only [M₂]; rw [mul_pow, Real.sq_sqrt hB0]
    rw [this]
    exact mul_le_mul_of_nonneg_left (iG t ht').2 (by positivity)
  have hM1 : 0 ≤ M₁ := by positivity
  have hM2 : 0 ≤ M₂ := by positivity
  have h := P.obs_gen_ann V H hA hV m16L m16R ho hs₁ hM1 hM2 (iΦ s₁ hs₁) (iΦ 0 ⟨le_rfl, zero_le_one⟩)
    ig ih e1 e2
  refine h.trans (le_of_eq ?_)
  have hsn : Q.s * (Cζ / nR) = Cζ / Q.s := by rw [← Q.s_sq]; field_simp
  simp only [CObsLam, M₁, M₂]
  rw [← hB]
  rw [show Q.s * (Cζ / nR * 2 ^ q * Real.sqrt B) = (Q.s * (Cζ / nR)) * 2 ^ q * Real.sqrt B by ring, hsn]
  field_simp

end PopProb

/-! ### The row-input norm `λ(w) = ‖w‖/√n` and its moments -/

section LamNorm

variable {ΞL ΞR : Type*} [MeasurableSpace ΞL] [MeasurableSpace ΞR]

/-- `λ(w) = (n⁻¹(Σ_i h_L(w_i)² + Σ_j h_R(w_j)²))^{1/2}`; with `h_L = h_R = |·|` this is `‖w‖/√n`. -/
noncomputable def lamH (hL : ΞL → ℝ) (hR : ΞR → ℝ) (w : (ι → ΞL) × (κ → ΞR)) : ℝ :=
  Real.sqrt (nR⁻¹ * (∑ i, hL (w.1 i) ^ 2 + ∑ j, hR (w.2 j) ^ 2))

lemma lamH_nonneg (hL : ΞL → ℝ) (hR : ΞR → ℝ) (w : (ι → ΞL) × (κ → ΞR)) : 0 ≤ lamH hL hR w :=
  Real.sqrt_nonneg _

lemma measurable_lamH {hL : ΞL → ℝ} {hR : ΞR → ℝ} (mL : Measurable hL) (mR : Measurable hR) :
    Measurable (lamH (ι := ι) (κ := κ) hL hR) := by
  unfold lamH
  refine Measurable.sqrt (Measurable.const_mul ?_ _)
  exact (Finset.measurable_sum _ fun i _ => ((mL.comp ((measurable_pi_apply i).comp measurable_fst)).pow_const 2)).add
    (Finset.measurable_sum _ fun j _ => ((mR.comp ((measurable_pi_apply j).comp measurable_snd)).pow_const 2))

/-- `λ(w)^{2m} ≤ 2^m (n⁻¹Σ h_L^{2m} + α^{-m} p⁻¹Σ h_R^{2m})`. -/
lemma lamH_pow_le (Q : Consts ι κ) (hL : ΞL → ℝ) (hR : ΞR → ℝ) (m : ℕ) (w : (ι → ΞL) × (κ → ΞR)) :
    lamH hL hR w ^ (2 * m) ≤ 2 ^ m * (nR⁻¹ * ∑ i, hL (w.1 i) ^ (2 * m) +
      Q.α⁻¹ ^ m * (pR⁻¹ * ∑ j, hR (w.2 j) ^ (2 * m))) := by
  have hn := nR_pos Q
  have hp := pR_pos Q
  have hα := Q.hα
  have hsq : lamH hL hR w ^ 2 = nR⁻¹ * (∑ i, hL (w.1 i) ^ 2 + ∑ j, hR (w.2 j) ^ 2) := by
    unfold lamH
    rw [Real.sq_sqrt (mul_nonneg (inv_nonneg.2 hn.le) (add_nonneg (sum_nonneg fun _ _ => sq_nonneg _)
      (sum_nonneg fun _ _ => sq_nonneg _)))]
  rw [pow_mul, hsq, mul_add]
  set a := nR⁻¹ * ∑ i, hL (w.1 i) ^ 2
  have hb : nR⁻¹ * ∑ j, hR (w.2 j) ^ 2 = Q.α⁻¹ * (pR⁻¹ * ∑ j, hR (w.2 j) ^ 2) := by
    rw [Q.hnp]; field_simp
  rw [hb]
  set b := pR⁻¹ * ∑ j, hR (w.2 j) ^ 2
  have ha0 : 0 ≤ a := mul_nonneg (inv_nonneg.2 hn.le) (sum_nonneg fun _ _ => sq_nonneg _)
  have hb0 : 0 ≤ b := mul_nonneg (inv_nonneg.2 hp.le) (sum_nonneg fun _ _ => sq_nonneg _)
  have pmL : a ^ m ≤ nR⁻¹ * ∑ i, hL (w.1 i) ^ (2 * m) := by
    have h := Real.pow_arith_mean_le_arith_mean_pow univ (fun _ : ι => nR⁻¹) (fun i => hL (w.1 i) ^ 2)
      (fun _ _ => inv_nonneg.2 (Nat.cast_nonneg _)) (by simp [card_univ]; field_simp) (fun i _ => sq_nonneg _) m
    simpa [a, mul_sum, ← pow_mul] using h
  have pmR : b ^ m ≤ pR⁻¹ * ∑ j, hR (w.2 j) ^ (2 * m) := by
    have h := Real.pow_arith_mean_le_arith_mean_pow univ (fun _ : κ => pR⁻¹) (fun j => hR (w.2 j) ^ 2)
      (fun _ _ => inv_nonneg.2 (Nat.cast_nonneg _)) (by simp [card_univ]; field_simp) (fun i _ => sq_nonneg _) m
    simpa [b, mul_sum, ← pow_mul] using h
  have h4 := add_pow_le_two ha0 (mul_nonneg (inv_nonneg.2 hα.le) hb0) m
  rw [mul_pow Q.α⁻¹ b] at h4
  have hq : 0 ≤ Q.α⁻¹ ^ m := by positivity
  have := mul_le_mul_of_nonneg_left pmR hq
  have h2 : (0:ℝ) ≤ 2 ^ m := by positivity
  have := mul_le_mul_of_nonneg_left (add_le_add pmL this) h2
  linarith

/-- **Moments of `λ`**: `E λ^{2m} ≤ 2^m (E h_L^{2m} + α^{-m} E h_R^{2m})`, independently of `n`. -/
theorem lamH_moment [Nonempty ι] [Nonempty κ] (Q : Consts ι κ) (PL : Measure ΞL) (PR : Measure ΞR)
    [IsProbabilityMeasure PL] [IsProbabilityMeasure PR] {hL : ΞL → ℝ} {hR : ΞR → ℝ}
    (mL : Measurable hL) (mR : Measurable hR) (m : ℕ)
    (iL : Integrable (fun x => hL x ^ (2 * m)) PL) (iR : Integrable (fun x => hR x ^ (2 * m)) PR) :
    Integrable (fun w => lamH hL hR w ^ (2 * m))
        ((Measure.pi fun _ : ι => PL).prod (Measure.pi fun _ : κ => PR)) ∧
      ∫ w, lamH hL hR w ^ (2 * m) ∂((Measure.pi fun _ : ι => PL).prod (Measure.pi fun _ : κ => PR)) ≤
        2 ^ m * ((∫ x, hL x ^ (2 * m) ∂PL) + Q.α⁻¹ ^ m * ∫ x, hR x ^ (2 * m) ∂PR) := by
  set μL := Measure.pi fun _ : ι => PL
  set μR := Measure.pi fun _ : κ => PR
  set μW := μL.prod μR
  have iDL : Integrable (fun ξ : ι → ΞL => nR⁻¹ * ∑ i, hL (ξ i) ^ (2 * m)) μL := by
    have mp : ∀ i, MeasurePreserving (Function.eval i) μL PL := fun i => measurePreserving_eval _ i
    exact (integrable_finsetSum _ fun i _ => ((mp i).integrable_comp iL.aestronglyMeasurable).2 iL).const_mul _
  have iDR : Integrable (fun ς : κ → ΞR => pR⁻¹ * ∑ j, hR (ς j) ^ (2 * m)) μR := by
    have mp : ∀ j, MeasurePreserving (Function.eval j) μR PR := fun j => measurePreserving_eval _ j
    exact (integrable_finsetSum _ fun j _ => ((mp j).integrable_comp iR.aestronglyMeasurable).2 iR).const_mul _
  obtain ⟨jL, eL⟩ := int_comp_eval_fst μL μR iDL
  obtain ⟨jR, eR⟩ := int_comp_eval_snd μL μR iDR
  set D : (ι → ΞL) × (κ → ΞR) → ℝ := fun w => 2 ^ m * (nR⁻¹ * ∑ i, hL (w.1 i) ^ (2 * m) +
      Q.α⁻¹ ^ m * (pR⁻¹ * ∑ j, hR (w.2 j) ^ (2 * m)))
  have iD : Integrable D μW := (jL.add (jR.const_mul _)).const_mul _
  have mlam : Measurable fun w => lamH (ι := ι) (κ := κ) hL hR w ^ (2 * m) := (measurable_lamH mL mR).pow_const _
  have hi : Integrable (fun w => lamH hL hR w ^ (2 * m)) μW :=
    iD.mono' mlam.aestronglyMeasurable (Filter.Eventually.of_forall fun w => by
      rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (lamH_nonneg _ _ _) _)]
      exact lamH_pow_le Q hL hR m w)
  refine ⟨hi, (integral_mono hi iD fun w => lamH_pow_le Q hL hR m w).trans (le_of_eq ?_)⟩
  simp only [D]
  rw [integral_const_mul, integral_add jL (jR.const_mul _), integral_const_mul (Q.α⁻¹ ^ m), eL, eR,
    int_avg (τ := ι) PL iL, int_avg (τ := κ) PR iR]

end LamNorm

/-! ### Gradient descent and SGD -/

section GDSGD

open Fld PopProb

namespace GDPop

variable (D : GDPop) (M : ℕ)

/-- **`thm:nonconvex`: `cor:obs-smooth` in the paper's form, with the factor `‖ξ‖/√n`** (annealed, every
`s₁ ∈ [0, 1]`). For an observable `ζ_w` of the trajectory that may depend on the row inputs `w = (y, w₀)`, with
`‖∇ζ_w(z)‖ ≤ C_ζ n^{-1/2}(1 + ‖z‖/√n + λ(w))^q` and `‖∇²ζ_w(z)‖ ≤ C_ζ n⁻¹(1 + ‖z‖/√n + λ(w))^q`, where
`λ(w) = (n⁻¹(Σ_i h_L(y_i)² + Σ_j h_R(w_{0,j})²))^{1/2}` (for `h_L = h_R = |·|`, `λ(w) = ‖w‖/√n`),
`|E ζ(x_{s₁}) − E ζ(x₀)| ≤ C n^{-1/2}` with `C` independent of `n`. -/
theorem obs_smooth_xi_gd [Nonempty ι] [Nonempty κ] (hM : 0 < M) {Q : Consts ι κ} (H : (D.pop M).QHyps Q) (q : ℕ)
    (mL : Integrable (fun y => |D.G.lp y 0| ^ 32) D.PL) (mR : Integrable (fun w => |w| ^ 32) D.PR)
    (mLN : Integrable (fun y => |D.G.lp y 0| ^ (2 * (4 * (q + 1)))) D.PL)
    (mRN : Integrable (fun w => |w| ^ (2 * (4 * (q + 1)))) D.PR)
    {hL hR : ℝ → ℝ} (hLm : Measurable hL) (hRm : Measurable hR)
    (iL : Integrable (fun y => hL y ^ (4 * (q + 1))) D.PL)
    (iR : Integrable (fun w => hR w ^ (4 * (q + 1))) D.PR)
    {o : ((ι → ℝ) × (κ → ℝ)) → Frozen.Obs (EuclideanSpace ℝ ((ι ⊕ κ) × GK M))} (ho : Annealed.MeasObs o)
    (i0 : Integrable (fun w => (o w).Φ 0) ((Measure.pi fun _ : ι => D.PL).prod (Measure.pi fun _ : κ => D.PR)))
    {Cζ : ℝ} (hC : 0 ≤ Cζ)
    (h1 : ∀ w z, ‖(o w).gΦ z‖ ≤ Cζ / Q.s * (1 + ‖z‖ / Q.s + lamH hL hR w) ^ q)
    (h2 : ∀ w z, ‖fderiv ℝ (o w).gΦ z‖ ≤ Cζ / (Fintype.card ι : ℝ) * (1 + ‖z‖ / Q.s + lamH hL hR w) ^ q)
    {s₁ : ℝ} (hs₁ : s₁ ∈ Set.Icc (0:ℝ) 1) :
    |∫ x, (o x.1).Φ ((D.path M x.1.1 x.1.2).core.X (θs s₁ x.2)) ∂((D.pop M).PJ ι κ) -
      ∫ x, (o x.1).Φ ((D.path M x.1.1 x.1.2).core.X (θs 0 x.2)) ∂((D.pop M).PJ ι κ)| ≤
      (D.pop M).CObsLam (D.fp M) Q q Cζ
        (2 ^ (2 * (q + 1)) * ((∫ y, hL y ^ (4 * (q + 1)) ∂D.PL) +
          Q.α⁻¹ ^ (2 * (q + 1)) * ∫ w, hR w ^ (4 * (q + 1)) ∂D.PR)) * Q.s⁻¹ := by
  have := D.pL; have := D.pR
  have e : 2 * (2 * (q + 1)) = 4 * (q + 1) := by ring
  obtain ⟨li, le⟩ := lamH_moment (ι := ι) (κ := κ) Q D.PL D.PR hLm hRm (2 * (q + 1)) (by rw [e]; exact iL)
    (by rw [e]; exact iR)
  rw [e] at li le
  exact (D.pop M).obs_smooth_lam_ann (D.fp M) H ⟨_, mem_U ⟨0, hM⟩⟩ (D.pop M).fp_spec q
    (int_g0sqN (D.famL M) D.PL (N := 16) mL (by positivity) le_rfl (D.norm_grL M))
    (int_g0sqN (D.famR M) D.PR (h := fun w => w) (N := 16) mR zero_le_one (by positivity) (D.norm_grR M))
    (int_g0sqN (D.famL M) D.PL mLN (by positivity) le_rfl (D.norm_grL M))
    (int_g0sqN (D.famR M) D.PR (h := fun w => w) mRN zero_le_one (by positivity) (D.norm_grR M))
    ho (measurable_lamH hLm hRm) (lamH_nonneg hL hR) li le i0 hC h1 h2 hs₁

end GDPop

namespace SGDPop

variable {M : ℕ} (D : SGDPop M)

/-- **`thm:sgd`: `cor:obs-smooth` in the paper's form, with the factor `‖ξ‖/√n`** (annealed over `X` and the i.i.d.
row inputs, masks included, every `s₁ ∈ [0, 1]`). `λ(w) = (n⁻¹(Σ_i h_L(ξ_i)² + Σ_j h_R(ς_j)²))^{1/2}` for any
measurable `h_L, h_R` of the row inputs with moments (e.g. the Euclidean norm of the label and the pattern). -/
theorem obs_smooth_xi_sgd [Nonempty ι] [Nonempty κ] (hM : 0 < M) {Q : Consts ι κ} (H : D.pop.QHyps Q) (q : ℕ)
    (mL : Integrable (fun x => |D.G.lp x.1 0| ^ 32) D.PL) (mR : Integrable (fun x => |x.1| ^ 32) D.PR)
    (mLN : Integrable (fun x => |D.G.lp x.1 0| ^ (2 * (4 * (q + 1)))) D.PL)
    (mRN : Integrable (fun x => |x.1| ^ (2 * (4 * (q + 1)))) D.PR)
    {hL : Inp M → ℝ} {hR : Inp M → ℝ} (hLm : Measurable hL) (hRm : Measurable hR)
    (iL : Integrable (fun y => hL y ^ (4 * (q + 1))) D.PL)
    (iR : Integrable (fun w => hR w ^ (4 * (q + 1))) D.PR)
    {o : ((ι → Inp M) × (κ → Inp M)) → Frozen.Obs (EuclideanSpace ℝ ((ι ⊕ κ) × SK M))} (ho : Annealed.MeasObs o)
    (i0 : Integrable (fun w => (o w).Φ 0) ((Measure.pi fun _ : ι => D.PL).prod (Measure.pi fun _ : κ => D.PR)))
    {Cζ : ℝ} (hC : 0 ≤ Cζ)
    (h1 : ∀ w z, ‖(o w).gΦ z‖ ≤ Cζ / Q.s * (1 + ‖z‖ / Q.s + lamH hL hR w) ^ q)
    (h2 : ∀ w z, ‖fderiv ℝ (o w).gΦ z‖ ≤ Cζ / (Fintype.card ι : ℝ) * (1 + ‖z‖ / Q.s + lamH hL hR w) ^ q)
    {s₁ : ℝ} (hs₁ : s₁ ∈ Set.Icc (0:ℝ) 1) :
    |∫ x, (o x.1).Φ ((D.path D.pop.fp x.1.1 x.1.2).core.X (θs s₁ x.2)) ∂(D.pop.PJ ι κ) -
      ∫ x, (o x.1).Φ ((D.path D.pop.fp x.1.1 x.1.2).core.X (θs 0 x.2)) ∂(D.pop.PJ ι κ)| ≤
      D.pop.CObsLam D.pop.fp Q q Cζ
        (2 ^ (2 * (q + 1)) * ((∫ y, hL y ^ (4 * (q + 1)) ∂D.PL) +
          Q.α⁻¹ ^ (2 * (q + 1)) * ∫ w, hR w ^ (4 * (q + 1)) ∂D.PR)) * Q.s⁻¹ := by
  have := D.pL; have := D.pR; have := D.cm_nonneg
  have e : 2 * (2 * (q + 1)) = 4 * (q + 1) := by ring
  obtain ⟨li, le⟩ := lamH_moment (ι := ι) (κ := κ) Q D.PL D.PR hLm hRm (2 * (q + 1)) (by rw [e]; exact iL)
    (by rw [e]; exact iR)
  rw [e] at li le
  exact D.pop.obs_smooth_lam_ann D.pop.fp H ⟨_, memS_U ⟨0, hM⟩⟩ D.pop.fp_spec q
    (int_g0sqN D.famL D.PL (N := 16) mL (by positivity) (by positivity) D.norm_grL)
    (int_g0sqN D.famR D.PR (h := fun x => x.1) (N := 16) mR zero_le_one (by positivity) D.norm_grR)
    (int_g0sqN D.famL D.PL mLN (by positivity) (by positivity) D.norm_grL)
    (int_g0sqN D.famR D.PR (h := fun x => x.1) mRN zero_le_one (by positivity) D.norm_grR)
    ho (measurable_lamH hLm hRm) (lamH_nonneg hL hR) li le i0 hC h1 h2 hs₁

end SGDPop

end GDSGD

end FrozenCGMT.MSR
