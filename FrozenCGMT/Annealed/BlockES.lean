/-
**Variance part of `cor:obs-smooth` for general block-definite objectives and arbitrary row-input laws
(no Poincaré inequality and no `RowC1` regularity in the row inputs), via Efron–Stein over
`(row input, row noise)` blocks.**

This extends `Annealed/PoincareGen` beyond Poincaré laws to arbitrary probability laws (including
discrete/binary labels, sparse priors, and multimodal distributions) by combining:
1. Quenched Gaussian variance `E_w Var_g ζ_w(x_s) ≤ C₁ / n` (`evar_g_ann_gen` in `Annealed/PoincareGen`);
2. Annealed `L²` transfer `E_w[(E_g ζ_w(x_s) − E_g ζ_w(x_0))²] ≤ KL2 / n` (`obs_L2_transfer_ann` in `Annealed/TransferL2`);
3. Block Efron–Stein at `s = 0`: `Var_w(E_g ζ_w(x_0)) ≤ V0BG / n` (`var0_le_block`), under bounded
   differences of `ζ` and `∇ζ` in one row's input (`ObsBD`).

Main results:
* **`ObsBD`**: bounded-difference hypothesis for `ζ_w` and `∇ζ_w` in one row's input (trivially satisfied
  for row-input-independent observables via `ObsBD.of_const`).
* **`var0_le_block`**: `Var_w(E_g ζ_w(x_0)) ≤ V0BG / n` for arbitrary row-input laws.
* **`obs_smooth_L2_block`**, **`obs_smooth_var_ann_block`**, **`obs_smooth_prob_block`**:
  unconditional annealed `L²`, variance, and Chebyshev tail bounds at every `s ∈ [0, 1]`.
* **`PopSol.obs_smooth_paper_block`**: uniform-in-`n` `cor:obs-smooth` at the population fixed point
  for arbitrary row-input laws with finite polynomial moments (no `HasPoincare`, no `RowC1`).
-/
import FrozenCGMT.Annealed.TransferL2
import FrozenCGMT.MSR.ObsVarBlockXi

open Matrix Finset RealInnerProductSpace FrozenCGMT.Gauss MeasureTheory WithLp ProbabilityTheory
open FrozenCGMT.Bridge
open FrozenCGMT.Est (Consts fro bd)
open scoped ENNReal

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1600000

namespace FrozenCGMT.Annealed

section BlockDef

variable {ι κ K : Type*} [Fintype ι] [Fintype κ] [Fintype K]
  [DecidableEq ι] [DecidableEq κ] [DecidableEq K]
  {N : ℕ} {Λ : Type*} [Fintype Λ]
  {ΞL ΞR : Type*} [TopologicalSpace ΞL] [TopologicalSpace ΞR] [MeasurableSpace ΞL] [MeasurableSpace ΞR]
  [OpensMeasurableSpace ΞL] [OpensMeasurableSpace ΞR]
  [SecondCountableTopology ΞL] [SecondCountableTopology ΞR]

local notation "Sp" => EuclideanSpace ℝ ((ι ⊕ κ) × K)
local notation "EK" => EuclideanSpace ℝ K
local notation "nR" => (Fintype.card ι : ℝ)
local notation "pR" => (Fintype.card κ : ℝ)
local notation "W" => (ι → ΞL) × (κ → ΞR)
local notation "Zs" => (ι → EK) × (κ → EK)
local notation "θs" => Frozen.Core.thS

/-- **Bounded-difference hypothesis in one row's input**: replacing row `r`'s input by the reference value
`x₀` or `y₀` changes `ζ_w(z)` and `∇ζ_w(z)` by at most `cζ / n · Vw(w, z)^q · (1 + √a(w_r) + √a(x₀))`.
No differentiability in the row inputs is required (applies to discrete labels, masks, etc.). -/
structure ObsBD (o : W → Frozen.Obs Sp) (Q : Consts ι κ) (aL : ΞL → ℝ) (aR : ΞR → ℝ)
    (cζ : ℝ) (q : ℕ) (x₀ : ΞL) (y₀ : ΞR) : Prop where
  hΦL : ∀ w i z, |(o w).Φ z - (o (Function.update w.1 i x₀, w.2)).Φ z| ≤
    cζ / nR * Vw Q aL aR w z ^ q * (1 + Real.sqrt (aL (w.1 i)) + Real.sqrt (aL x₀))
  hΦR : ∀ w j z, |(o w).Φ z - (o (w.1, Function.update w.2 j y₀)).Φ z| ≤
    cζ / nR * Vw Q aL aR w z ^ q * (1 + Real.sqrt (aR (w.2 j)) + Real.sqrt (aR y₀))
  hgL : ∀ w i z, ‖(o w).gΦ z - (o (Function.update w.1 i x₀, w.2)).gΦ z‖ ≤
    cζ / nR * Vw Q aL aR w z ^ q * (1 + Real.sqrt (aL (w.1 i)) + Real.sqrt (aL x₀))
  hgR : ∀ w j z, ‖(o w).gΦ z - (o (w.1, Function.update w.2 j y₀)).gΦ z‖ ≤
    cζ / nR * Vw Q aL aR w z ^ q * (1 + Real.sqrt (aR (w.2 j)) + Real.sqrt (aR y₀))

/-- An observable independent of the row inputs satisfies `ObsBD` trivially. -/
lemma ObsBD.of_const (o₀ : Frozen.Obs Sp) (Q : Consts ι κ) {aL : ΞL → ℝ} {aR : ΞR → ℝ}
    {cζ : ℝ} (hcζ : 0 ≤ cζ) (q : ℕ) (x₀ : ΞL) (y₀ : ΞR) :
    ObsBD (fun _ : W => o₀) Q aL aR cζ q x₀ y₀ := by
  have hn : 0 ≤ (Fintype.card ι : ℝ) := Nat.cast_nonneg _
  have hnn : ∀ (w : W) (z : Sp) (a b : ℝ), 0 ≤ a → 0 ≤ b → 0 ≤ cζ / nR * Vw Q aL aR w z ^ q * (1 + a + b) :=
    fun w z a b ha hb => by
      have : 0 ≤ Vw Q aL aR w z := zero_le_one.trans (one_le_Vw aL aR w z)
      positivity
  exact ⟨fun w i z => by simp only [sub_self, abs_zero]; exact hnn w z _ _ (Real.sqrt_nonneg _) (Real.sqrt_nonneg _),
    fun w j z => by simp only [sub_self, abs_zero]; exact hnn w z _ _ (Real.sqrt_nonneg _) (Real.sqrt_nonneg _),
    fun w i z => by simp only [sub_self, norm_zero]; exact hnn w z _ _ (Real.sqrt_nonneg _) (Real.sqrt_nonneg _),
    fun w j z => by simp only [sub_self, norm_zero]; exact hnn w z _ _ (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)⟩

private lemma sqrt_add_le' {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt (a + b) ≤ Real.sqrt a + Real.sqrt b := by
  rw [Real.sqrt_le_left (by positivity)]
  nlinarith [Real.sq_sqrt ha, Real.sq_sqrt hb, Real.sqrt_nonneg a, Real.sqrt_nonneg b]

/-! ### 1. Decoupled `s = 0` representation -/

/-- Assembled `s = 0` saddle point as a function of the row inputs `w` and independent row noises `z`. -/
noncomputable def XtG (FL : RowSide ΞL K) (FR : RowSide ΞR K) (w : W) (z : Zs) : Sp :=
  (∑ i : ι, embL (Sum.inl i) (FL.sol (w.1 i) (z.1 i))) +
    ∑ j : κ, embL (Sum.inr j) (FR.sol (w.2 j) (z.2 j))

lemma continuous_XtG (FL : RowSide ΞL K) (FR : RowSide ΞR K) :
    Continuous fun p : W × Zs => XtG FL FR p.1 p.2 := by
  have h1 : ∀ i : ι, Continuous fun p : W × Zs => embL (ι := ι) (κ := κ) (Sum.inl i) (FL.sol (p.1.1 i) (p.2.1 i)) := by
    intro i
    have a1 : Continuous fun p : W × Zs => (p.1.1 i, p.2.1 i) :=
      (((continuous_apply i).comp continuous_fst).comp continuous_fst).prodMk
        (((continuous_apply i).comp continuous_fst).comp continuous_snd)
    have a2 : Continuous fun p : ΞL × EK => FL.sol p.1 p.2 := FL.continuous_sol
    have a3 := a2.comp a1
    exact (embL (ι := ι) (κ := κ) (Sum.inl i)).continuous.comp a3
  have h2 : ∀ j : κ, Continuous fun p : W × Zs => embL (ι := ι) (κ := κ) (Sum.inr j) (FR.sol (p.1.2 j) (p.2.2 j)) := by
    intro j
    have a1 : Continuous fun p : W × Zs => (p.1.2 j, p.2.2 j) :=
      (((continuous_apply j).comp continuous_snd).comp continuous_fst).prodMk
        (((continuous_apply j).comp continuous_snd).comp continuous_snd)
    have a2 : Continuous fun p : ΞR × EK => FR.sol p.1 p.2 := FR.continuous_sol
    have a3 := a2.comp a1
    exact (embL (ι := ι) (κ := κ) (Sum.inr j)).continuous.comp a3
  have e : (fun p : W × Zs => XtG FL FR p.1 p.2) = fun p =>
      (∑ i : ι, embL (ι := ι) (κ := κ) (Sum.inl i) (FL.sol (p.1.1 i) (p.2.1 i))) +
        ∑ j : κ, embL (ι := ι) (κ := κ) (Sum.inr j) (FR.sol (p.1.2 j) (p.2.2 j)) := rfl
  rw [e]
  exact (continuous_finsetSum _ fun i _ => h1 i).add (continuous_finsetSum _ fun j _ => h2 j)

/-- Product measure of the independent row noises `⊗_i N(0, Q_R) ⊗ ⊗_j N(0, α Q_L)`. -/
noncomputable def piNG (Q : Consts ι κ) {FL : RowSide ΞL K} {FR : RowSide ΞR K}
    (F : IIDFam Q FL FR Λ N) : Measure Zs :=
  (Measure.pi fun _ : ι => multivariateGaussian (0 : EK) F.C₀.QR).prod
    (Measure.pi fun _ : κ => multivariateGaussian (0 : EK) (Q.α • F.C₀.QL))

instance isProb_piNG (Q : Consts ι κ) {FL : RowSide ΞL K} {FR : RowSide ΞR K} (F : IIDFam Q FL FR Λ N) :
    IsProbabilityMeasure (piNG Q F) := by unfold piNG; infer_instance

lemma posSemidef_QR [Nonempty ι] {Q : Consts ι κ} {FL : RowSide ΞL K} {FR : RowSide ΞR K}
    (F : IIDFam Q FL FR Λ N) : F.C₀.QR.PosSemidef := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  rw [← noiseCov_L F.C₀ i]
  exact noiseCov_posSemidef (un F.m₀ (Sum.inl i))

lemma posSemidef_αQL [Nonempty κ] {Q : Consts ι κ} {FL : RowSide ΞL K} {FR : RowSide ΞR K}
    (F : IIDFam Q FL FR Λ N) : (Q.α • F.C₀.QL).PosSemidef := by
  obtain ⟨j⟩ := ‹Nonempty κ›
  rw [← np_eq Q, ← noiseCov_R F.C₀ j]
  exact noiseCov_posSemidef (un F.m₀ (Sum.inr j))

lemma noiseCov_full {Q : Consts ι κ} {FL : RowSide ΞL K} {FR : RowSide ΞR K}
    (F : IIDFam Q FL FR Λ N) (w : W) :
    noiseCov (F.m w).nv = bd (ι := ι) (κ := κ) F.C₀.QR (Q.α • F.C₀.QL) := by
  ext ⟨r₁, a⟩ ⟨r₂, b⟩
  have hw := congrFun (congrFun (F.C w).hw (r₁, a)) (r₂, b)
  simp only [noiseCov, Matrix.sum_apply, vecMulVec_apply]
  rw [← Equiv.sum_comp (F.C w).e.symm, Fintype.sum_sum_type]
  simp only [(F.C w).hnX, (F.C w).hnψ, show ofLp (0 : Sp) = 0 from rfl, Pi.zero_apply, mul_zero,
    Finset.sum_const_zero, zero_add]
  rw [F.hQR w, F.hQL w, np_eq Q] at hw
  simpa [Matrix.sum_apply, vecMulVec_apply] using hw

/-- Rows of a vector of `Sp`, as a pair. -/
noncomputable def decG (y : Sp) : Zs := (fun i => rowL (Sum.inl i) y, fun j => rowL (Sum.inr j) y)

lemma continuous_decG : Continuous (decG (ι := ι) (κ := κ) (K := K)) :=
  (continuous_pi fun i => (rowL (Sum.inl i)).continuous).prodMk
    (continuous_pi fun j => (rowL (Sum.inr j)).continuous)

lemma decG_asm (z : Zs) : decG (MSR.asm z) = z := by
  ext i a
  · simp [decG, MSR.rowL_asm, MSR.zrow]
  · simp [decG, MSR.rowL_asm, MSR.zrow]

lemma rowL_noiseMapG (m : Frozen.Model Sp N) (r : ι ⊕ κ) (g : Fin (N + 1) → ℝ) :
    rowL r (noiseMap m.nv g) = noiseMap (un m r) g := by
  simp only [noiseMap, un, map_sum, map_smul]

lemma X0_eq_XtG {Q : Consts ι κ} {FL : RowSide ΞL K} {FR : RowSide ΞR K}
    (F : IIDFam Q FL FR Λ N) (w : W) (g : Fin (N + 1) → ℝ) :
    (F.m w).X (θs 0 g) = XtG FL FR w (decG (noiseMap (F.m w).nv g)) := by
  have h1 := X_rows (F.R w) (θs 0 g) (by simp [Frozen.Core.thS, Frozen.Core.th])
  rw [h1, Fintype.sum_sum_type]
  unfold XtG decG
  congr 1
  · refine Finset.sum_congr rfl fun i _ => congrArg (embL (Sum.inl i)) ?_
    have hxr : xr (F.R w) (Sum.inl i) g = _ := xr_L (F.RI w) i g
    refine hxr.trans (congrArg (FL.sol (w.1 i)) ?_)
    exact (rowL_noiseMapG (F.m w) (Sum.inl i) g).symm
  · refine Finset.sum_congr rfl fun j _ => congrArg (embL (Sum.inr j)) ?_
    have hxr : xr (F.R w) (Sum.inr j) g = _ := xr_R (F.RI w) j g
    refine hxr.trans (congrArg (FR.sol (w.2 j)) ?_)
    exact (rowL_noiseMapG (F.m w) (Sum.inr j) g).symm

/-- At `s = 0`, `E_g Φ(X_w(0, 1, g)) = E_z Φ(XtG w z)` under the independent row noises `piNG Q F`. -/
theorem integral_X0_eq_G [Nonempty ι] [Nonempty κ] {Q : Consts ι κ} {FL : RowSide ΞL K} {FR : RowSide ΞR K}
    (F : IIDFam Q FL FR Λ N) (w : W) {Φ : Sp → ℝ} (hΦ : Continuous Φ) :
    ∫ g, Φ ((F.m w).X (θs 0 g)) ∂(gaussPi (N + 1)) = ∫ z, Φ (XtG FL FR w z) ∂(piNG Q F) := by
  have hcomp : Continuous fun y : Sp => Φ (XtG FL FR w (decG y)) := by
    have a1 : Continuous fun y : Sp => (w, decG y) := continuous_const.prodMk continuous_decG
    have a2 := (continuous_XtG FL FR).comp a1
    exact hΦ.comp a2
  have hXeq : (fun g => Φ ((F.m w).X (θs 0 g))) =
      fun g => (fun y : Sp => Φ (XtG FL FR w (decG y))) (noiseMap (F.m w).nv g) :=
    funext fun g => by rw [X0_eq_XtG F w g]
  have hcov : noiseCov (F.m w).nv = bd (ι := ι) (κ := κ) F.C₀.QR (Q.α • F.C₀.QL) := noiseCov_full F w
  have hmap2 : (piNG Q F).map MSR.asm = multivariateGaussian 0 (bd (ι := ι) (κ := κ) F.C₀.QR (Q.α • F.C₀.QL)) :=
    MSR.map_asm (posSemidef_QR F) (posSemidef_αQL F)
  rw [hXeq, integral_noise _ hcomp.aestronglyMeasurable, hcov, ← hmap2,
    integral_map MSR.continuous_asm.measurable.aemeasurable (by rw [hmap2, ← hcov]; exact hcomp.aestronglyMeasurable)]
  simp_rw [decG_asm]

/-! ### 2. Block updates, row-perturbation bounds, and moments -/

/-- Replace row `r`'s input by `x₀`/`y₀` and row `r`'s noise by `0`. -/
def updW (x₀ : ΞL) (y₀ : ΞR) (r : ι ⊕ κ) (w : W) : W :=
  match r with
  | Sum.inl i => (Function.update w.1 i x₀, w.2)
  | Sum.inr j => (w.1, Function.update w.2 j y₀)

def updZ (r : ι ⊕ κ) (z : Zs) : Zs :=
  match r with
  | Sum.inl i => (Function.update z.1 i 0, z.2)
  | Sum.inr j => (z.1, Function.update z.2 j 0)

def updBG (x₀ : ΞL) (y₀ : ΞR) (r : ι ⊕ κ) (x : W × Zs) : W × Zs :=
  (updW x₀ y₀ r x.1, updZ r x.2)

lemma continuous_updW (x₀ : ΞL) (y₀ : ΞR) (r : ι ⊕ κ) : Continuous (updW x₀ y₀ r) := by
  cases r with
  | inl i =>
    refine (continuous_pi fun i' => ?_).prodMk continuous_snd
    by_cases h : i' = i
    · subst h; simp only [Function.update_self]; exact continuous_const
    · simp only [Function.update_of_ne h]; exact (continuous_apply i').comp continuous_fst
  | inr j =>
    refine continuous_fst.prodMk (continuous_pi fun j' => ?_)
    by_cases h : j' = j
    · subst h; simp only [Function.update_self]; exact continuous_const
    · simp only [Function.update_of_ne h]; exact (continuous_apply j').comp continuous_snd

lemma continuous_updZ (r : ι ⊕ κ) : Continuous (updZ (ι := ι) (κ := κ) (K := K) r) := by
  cases r with
  | inl i =>
    refine (continuous_pi fun i' => ?_).prodMk continuous_snd
    by_cases h : i' = i
    · subst h; simp only [Function.update_self]; exact continuous_const
    · simp only [Function.update_of_ne h]; exact (continuous_apply i').comp continuous_fst
  | inr j =>
    refine continuous_fst.prodMk (continuous_pi fun j' => ?_)
    by_cases h : j' = j
    · subst h; simp only [Function.update_self]; exact continuous_const
    · simp only [Function.update_of_ne h]; exact (continuous_apply j').comp continuous_snd

lemma continuous_updBG (x₀ : ΞL) (y₀ : ΞR) (r : ι ⊕ κ) :
    Continuous (updBG (K := K) x₀ y₀ r) :=
  ((continuous_updW x₀ y₀ r).comp continuous_fst).prodMk ((continuous_updZ (K := K) r).comp continuous_snd)

lemma measurable_updW (x₀ : ΞL) (y₀ : ΞR) (r : ι ⊕ κ) : Measurable (updW x₀ y₀ r) := by
  cases r with
  | inl i => exact (measurable_update_left.comp measurable_fst).prodMk measurable_snd
  | inr j => exact measurable_fst.prodMk (measurable_update_left.comp measurable_snd)

lemma measurable_updZG (r : ι ⊕ κ) : Measurable (updZ (ι := ι) (κ := κ) (K := K) r) := by
  cases r with
  | inl i => exact (measurable_update_left.comp measurable_fst).prodMk measurable_snd
  | inr j => exact measurable_fst.prodMk (measurable_update_left.comp measurable_snd)

lemma measurable_updBG (x₀ : ΞL) (y₀ : ΞR) (r : ι ⊕ κ) :
    Measurable (updBG (K := K) x₀ y₀ r) :=
  ((measurable_updW x₀ y₀ r).comp measurable_fst).prodMk ((measurable_updZG (K := K) r).comp measurable_snd)

/-- Row-`r` difference `δ_r(w, z) = sol_r(w_r, z_r) − sol_r(x₀, 0)`. -/
noncomputable def diffR (FL : RowSide ΞL K) (FR : RowSide ΞR K) (x₀ : ΞL) (y₀ : ΞR)
    (r : ι ⊕ κ) (x : W × Zs) : EK :=
  match r with
  | Sum.inl i => FL.sol (x.1.1 i) (x.2.1 i) - FL.sol x₀ 0
  | Sum.inr j => FR.sol (x.1.2 j) (x.2.2 j) - FR.sol y₀ 0

lemma XtG_sub_upd (FL : RowSide ΞL K) (FR : RowSide ΞR K) (x₀ : ΞL) (y₀ : ΞR)
    (r : ι ⊕ κ) (x : W × Zs) :
    XtG FL FR x.1 x.2 - XtG FL FR (updW x₀ y₀ r x.1) (updZ r x.2) =
      embL r (diffR FL FR x₀ y₀ r x) := by
  cases r with
  | inl i =>
    simp only [XtG, updW, updZ, diffR, map_sub]
    have h2 : (∑ j : κ, embL (ι := ι) (κ := κ) (Sum.inr j) (FR.sol (x.1.2 j) (x.2.2 j))) -
        (∑ j : κ, embL (ι := ι) (κ := κ) (Sum.inr j) (FR.sol (x.1.2 j) (x.2.2 j))) = 0 := sub_self _
    have h1 : (∑ i' : ι, embL (ι := ι) (κ := κ) (Sum.inl i') (FL.sol (x.1.1 i') (x.2.1 i'))) -
        ∑ i' : ι, embL (ι := ι) (κ := κ) (Sum.inl i') (FL.sol (Function.update x.1.1 i x₀ i') (Function.update x.2.1 i 0 i')) =
        embL (ι := ι) (κ := κ) (Sum.inl i) (FL.sol (x.1.1 i) (x.2.1 i)) - embL (ι := ι) (κ := κ) (Sum.inl i) (FL.sol x₀ 0) := by
      rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i]
      · simp [Function.update_self]
      · intro i' _ hi'; simp [Function.update_of_ne hi']
      · intro hi; exact absurd (Finset.mem_univ i) hi
    calc _ = ((∑ i' : ι, embL (ι := ι) (κ := κ) (Sum.inl i') (FL.sol (x.1.1 i') (x.2.1 i'))) -
            ∑ i' : ι, embL (ι := ι) (κ := κ) (Sum.inl i') (FL.sol (Function.update x.1.1 i x₀ i') (Function.update x.2.1 i 0 i'))) +
          ((∑ j : κ, embL (ι := ι) (κ := κ) (Sum.inr j) (FR.sol (x.1.2 j) (x.2.2 j))) -
            ∑ j : κ, embL (ι := ι) (κ := κ) (Sum.inr j) (FR.sol (x.1.2 j) (x.2.2 j))) := by abel
      _ = _ := by rw [h1, h2, add_zero]
  | inr j =>
    simp only [XtG, updW, updZ, diffR, map_sub]
    have h1 : (∑ i : ι, embL (ι := ι) (κ := κ) (Sum.inl i) (FL.sol (x.1.1 i) (x.2.1 i))) -
        (∑ i : ι, embL (ι := ι) (κ := κ) (Sum.inl i) (FL.sol (x.1.1 i) (x.2.1 i))) = 0 := sub_self _
    have h2 : (∑ j' : κ, embL (ι := ι) (κ := κ) (Sum.inr j') (FR.sol (x.1.2 j') (x.2.2 j'))) -
        ∑ j' : κ, embL (ι := ι) (κ := κ) (Sum.inr j') (FR.sol (Function.update x.1.2 j y₀ j') (Function.update x.2.2 j 0 j')) =
        embL (ι := ι) (κ := κ) (Sum.inr j) (FR.sol (x.1.2 j) (x.2.2 j)) - embL (ι := ι) (κ := κ) (Sum.inr j) (FR.sol y₀ 0) := by
      rw [← Finset.sum_sub_distrib, Finset.sum_eq_single j]
      · simp [Function.update_self]
      · intro j' _ hj'; simp [Function.update_of_ne hj']
      · intro hj; exact absurd (Finset.mem_univ j) hj
    calc _ = ((∑ i : ι, embL (ι := ι) (κ := κ) (Sum.inl i) (FL.sol (x.1.1 i) (x.2.1 i))) -
            ∑ i : ι, embL (ι := ι) (κ := κ) (Sum.inl i) (FL.sol (x.1.1 i) (x.2.1 i))) +
          ((∑ j' : κ, embL (ι := ι) (κ := κ) (Sum.inr j') (FR.sol (x.1.2 j') (x.2.2 j'))) -
            ∑ j' : κ, embL (ι := ι) (κ := κ) (Sum.inr j') (FR.sol (Function.update x.1.2 j y₀ j') (Function.update x.2.2 j 0 j'))) := by
          abel
      _ = _ := by rw [h1, h2, zero_add]

/-- The input weight `a(w_r)` of row `r`. -/
def aRow (aL : ΞL → ℝ) (aR : ΞR → ℝ) (r : ι ⊕ κ) (w : W) : ℝ :=
  match r with
  | Sum.inl i => aL (w.1 i)
  | Sum.inr j => aR (w.2 j)

lemma aRow_nonneg {aL : ΞL → ℝ} {aR : ΞR → ℝ} (haL : ∀ ξ, 0 ≤ aL ξ) (haR : ∀ ς, 0 ≤ aR ς)
    (r : ι ⊕ κ) (w : W) : 0 ≤ aRow aL aR r w := by
  cases r with
  | inl i => exact haL _
  | inr j => exact haR _

/-- Single-row size bound `TbG r (w, z)` controlling both `‖δ_r‖` and `√a(w_r)`. -/
noncomputable def TbG (FL : RowSide ΞL K) (FR : RowSide ΞR K) (aL : ΞL → ℝ) (aR : ΞR → ℝ)
    (x₀ : ΞL) (y₀ : ΞR) (r : ι ⊕ κ) (x : W × Zs) : ℝ :=
  match r with
  | Sum.inl i => (FL.μ⁻¹ * (‖x.2.1 i‖ + ‖FL.g (x.1.1 i) 0‖ + ‖FL.g x₀ 0‖)) +
      Real.sqrt (aL (x.1.1 i)) + Real.sqrt (aL x₀)
  | Sum.inr j => (FR.μ⁻¹ * (‖x.2.2 j‖ + ‖FR.g (x.1.2 j) 0‖ + ‖FR.g y₀ 0‖)) +
      Real.sqrt (aR (x.1.2 j)) + Real.sqrt (aR y₀)

lemma TbG_nonneg (FL : RowSide ΞL K) (FR : RowSide ΞR K) (aL : ΞL → ℝ) (aR : ΞR → ℝ)
    (x₀ : ΞL) (y₀ : ΞR) (r : ι ⊕ κ) (x : W × Zs) : 0 ≤ TbG FL FR aL aR x₀ y₀ r x := by
  have := FL.hμ; have := FR.hμ
  cases r with
  | inl i => unfold TbG; positivity
  | inr j => unfold TbG; positivity

lemma norm_diffR_le (FL : RowSide ΞL K) (FR : RowSide ΞR K) (aL : ΞL → ℝ) (aR : ΞR → ℝ)
    (x₀ : ΞL) (y₀ : ΞR) (r : ι ⊕ κ) (x : W × Zs) :
    ‖diffR FL FR x₀ y₀ r x‖ ≤ TbG FL FR aL aR x₀ y₀ r x := by
  have hL := FL.hμ; have hR := FR.hμ
  cases r with
  | inl i =>
    have h1 := FL.norm_sol_le (x.1.1 i) (x.2.1 i)
    have h2 := FL.norm_sol_le x₀ 0
    simp only [norm_zero, zero_add] at h2
    have h3 : ‖FL.sol (x.1.1 i) (x.2.1 i) - FL.sol x₀ 0‖ ≤ ‖FL.sol (x.1.1 i) (x.2.1 i)‖ + ‖FL.sol x₀ 0‖ :=
      norm_sub_le _ _
    have h4 : (‖x.2.1 i‖ + ‖FL.g (x.1.1 i) 0‖) / FL.μ + ‖FL.g x₀ 0‖ / FL.μ =
        FL.μ⁻¹ * (‖x.2.1 i‖ + ‖FL.g (x.1.1 i) 0‖ + ‖FL.g x₀ 0‖) := by ring
    unfold diffR TbG
    linarith [Real.sqrt_nonneg (aL (x.1.1 i)), Real.sqrt_nonneg (aL x₀)]
  | inr j =>
    have h1 := FR.norm_sol_le (x.1.2 j) (x.2.2 j)
    have h2 := FR.norm_sol_le y₀ 0
    simp only [norm_zero, zero_add] at h2
    have h3 : ‖FR.sol (x.1.2 j) (x.2.2 j) - FR.sol y₀ 0‖ ≤ ‖FR.sol (x.1.2 j) (x.2.2 j)‖ + ‖FR.sol y₀ 0‖ :=
      norm_sub_le _ _
    have h4 : (‖x.2.2 j‖ + ‖FR.g (x.1.2 j) 0‖) / FR.μ + ‖FR.g y₀ 0‖ / FR.μ =
        FR.μ⁻¹ * (‖x.2.2 j‖ + ‖FR.g (x.1.2 j) 0‖ + ‖FR.g y₀ 0‖) := by ring
    unfold diffR TbG
    linarith [Real.sqrt_nonneg (aR (x.1.2 j)), Real.sqrt_nonneg (aR y₀)]

lemma Vw_le_upd [Nonempty ι] {Q : Consts ι κ} (FL : RowSide ΞL K) (FR : RowSide ΞR K)
    {aL : ΞL → ℝ} {aR : ΞR → ℝ} (haL : ∀ ξ, 0 ≤ aL ξ) (haR : ∀ ς, 0 ≤ aR ς)
    (x₀ : ΞL) (y₀ : ΞR) (r : ι ⊕ κ) (x : W × Zs) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    Vw Q aL aR x.1 (XtG FL FR (updW x₀ y₀ r x.1) (updZ r x.2) + t • embL r (diffR FL FR x₀ y₀ r x)) ≤
      Vw Q aL aR (updW x₀ y₀ r x.1) (XtG FL FR (updW x₀ y₀ r x.1) (updZ r x.2)) *
        (1 + TbG FL FR aL aR x₀ y₀ r x) := by
  have hs0 := Q.s_pos
  have hn := nR_pos Q
  have hs1 : 1 ≤ Q.s := by
    have : (1 : ℝ) ≤ nR := by exact_mod_cast Fintype.card_pos (α := ι)
    simpa [Consts.s] using Real.one_le_sqrt.2 this
  have h1 : ‖XtG FL FR (updW x₀ y₀ r x.1) (updZ r x.2) + t • embL r (diffR FL FR x₀ y₀ r x)‖ / Q.s ≤
      ‖XtG FL FR (updW x₀ y₀ r x.1) (updZ r x.2)‖ / Q.s + ‖diffR FL FR x₀ y₀ r x‖ := by
    have ha : ‖XtG FL FR (updW x₀ y₀ r x.1) (updZ r x.2) + t • embL r (diffR FL FR x₀ y₀ r x)‖ ≤
        ‖XtG FL FR (updW x₀ y₀ r x.1) (updZ r x.2)‖ + ‖diffR FL FR x₀ y₀ r x‖ := by
      refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
      rw [norm_smul, Real.norm_of_nonneg ht0, norm_embL]
      exact mul_le_of_le_one_left (norm_nonneg _) ht1
    have hb : ‖diffR FL FR x₀ y₀ r x‖ / Q.s ≤ ‖diffR FL FR x₀ y₀ r x‖ :=
      div_le_self (norm_nonneg _) hs1
    have hc := div_le_div_of_nonneg_right ha hs0.le
    rw [add_div] at hc
    linarith
  have h2 : Real.sqrt (RS aL aR x.1) ≤ Real.sqrt (RS aL aR (updW x₀ y₀ r x.1)) +
      Real.sqrt (aRow aL aR r x.1) := by
    have hRS : RS aL aR x.1 ≤ RS aL aR (updW x₀ y₀ r x.1) +
        aRow aL aR r x.1 := by
      cases r with
      | inl i =>
        simp only [RS, updW, aRow]
        have hsum : ∑ i' : ι, aL (x.1.1 i') ≤ (∑ i' : ι, aL (Function.update x.1.1 i x₀ i')) + aL (x.1.1 i) := by
          have e := Finset.add_sum_erase Finset.univ (fun i' => aL (x.1.1 i')) (Finset.mem_univ i)
          have e' := Finset.add_sum_erase Finset.univ (fun i' => aL (Function.update x.1.1 i x₀ i')) (Finset.mem_univ i)
          simp only [Function.update_self] at e'
          have hrest : ∑ i' ∈ Finset.univ.erase i, aL (x.1.1 i') =
              ∑ i' ∈ Finset.univ.erase i, aL (Function.update x.1.1 i x₀ i') :=
            Finset.sum_congr rfl fun i' hi' => by simp [Function.update_of_ne (Finset.ne_of_mem_erase hi')]
          have := haL x₀
          linarith
        have hinv : nR⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast Fintype.card_pos (α := ι))
        have hnn : 0 ≤ aL (x.1.1 i) := haL _
        nlinarith [inv_nonneg.2 hn.le]
      | inr j =>
        simp only [RS, updW, aRow]
        have hsum : ∑ j' : κ, aR (x.1.2 j') ≤ (∑ j' : κ, aR (Function.update x.1.2 j y₀ j')) + aR (x.1.2 j) := by
          have e := Finset.add_sum_erase Finset.univ (fun j' => aR (x.1.2 j')) (Finset.mem_univ j)
          have e' := Finset.add_sum_erase Finset.univ (fun j' => aR (Function.update x.1.2 j y₀ j')) (Finset.mem_univ j)
          simp only [Function.update_self] at e'
          have hrest : ∑ j' ∈ Finset.univ.erase j, aR (x.1.2 j') =
              ∑ j' ∈ Finset.univ.erase j, aR (Function.update x.1.2 j y₀ j') :=
            Finset.sum_congr rfl fun j' hj' => by simp [Function.update_of_ne (Finset.ne_of_mem_erase hj')]
          have := haR y₀
          linarith
        have hinv : nR⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast Fintype.card_pos (α := ι))
        have hnn : 0 ≤ aR (x.1.2 j) := haR _
        nlinarith [inv_nonneg.2 hn.le]
    have hsq := Real.sqrt_le_sqrt hRS
    exact hsq.trans (sqrt_add_le' (RS_nonneg haL haR _) (aRow_nonneg haL haR r x.1))
  have h3' : ‖diffR FL FR x₀ y₀ r x‖ +
      Real.sqrt (aRow aL aR r x.1) ≤
      TbG FL FR aL aR x₀ y₀ r x := by
    have hL := FL.hμ; have hR := FR.hμ
    cases r with
    | inl i =>
      have d1 := FL.norm_sol_le (x.1.1 i) (x.2.1 i)
      have d2 := FL.norm_sol_le x₀ 0; simp only [norm_zero, zero_add] at d2
      have d3 : ‖FL.sol (x.1.1 i) (x.2.1 i) - FL.sol x₀ 0‖ ≤ FL.μ⁻¹ * (‖x.2.1 i‖ + ‖FL.g (x.1.1 i) 0‖ + ‖FL.g x₀ 0‖) := by
        have := norm_sub_le (FL.sol (x.1.1 i) (x.2.1 i)) (FL.sol x₀ 0)
        linarith [show (‖x.2.1 i‖ + ‖FL.g (x.1.1 i) 0‖) / FL.μ + ‖FL.g x₀ 0‖ / FL.μ =
          FL.μ⁻¹ * (‖x.2.1 i‖ + ‖FL.g (x.1.1 i) 0‖ + ‖FL.g x₀ 0‖) by ring]
      unfold diffR TbG aRow; linarith [Real.sqrt_nonneg (aL x₀)]
    | inr j =>
      have d1 := FR.norm_sol_le (x.1.2 j) (x.2.2 j)
      have d2 := FR.norm_sol_le y₀ 0; simp only [norm_zero, zero_add] at d2
      have d3 : ‖FR.sol (x.1.2 j) (x.2.2 j) - FR.sol y₀ 0‖ ≤ FR.μ⁻¹ * (‖x.2.2 j‖ + ‖FR.g (x.1.2 j) 0‖ + ‖FR.g y₀ 0‖) := by
        have := norm_sub_le (FR.sol (x.1.2 j) (x.2.2 j)) (FR.sol y₀ 0)
        linarith [show (‖x.2.2 j‖ + ‖FR.g (x.1.2 j) 0‖) / FR.μ + ‖FR.g y₀ 0‖ / FR.μ =
          FR.μ⁻¹ * (‖x.2.2 j‖ + ‖FR.g (x.1.2 j) 0‖ + ‖FR.g y₀ 0‖) by ring]
      unfold diffR TbG aRow; linarith [Real.sqrt_nonneg (aR y₀)]
  have hU1 : 1 ≤ Vw Q aL aR (updW x₀ y₀ r x.1) (XtG FL FR (updW x₀ y₀ r x.1) (updZ r x.2)) :=
    one_le_Vw aL aR _ _
  have hTb0 := TbG_nonneg FL FR aL aR x₀ y₀ r x
  have hsum_le : Vw Q aL aR x.1 (XtG FL FR (updW x₀ y₀ r x.1) (updZ r x.2) + t • embL r (diffR FL FR x₀ y₀ r x)) ≤
      Vw Q aL aR (updW x₀ y₀ r x.1) (XtG FL FR (updW x₀ y₀ r x.1) (updZ r x.2)) + TbG FL FR aL aR x₀ y₀ r x := by
    unfold Vw; linarith
  nlinarith

/-- Pointwise per-row bound on `((o w).Φ (XtG w z) − (o w^{(r)}).Φ (XtG w^{(r)} z^{(r)}))²`. -/
lemma block_diff_sq [Nonempty ι] {Q : Consts ι κ} (FL : RowSide ΞL K) (FR : RowSide ΞR K)
    {aL : ΞL → ℝ} {aR : ΞR → ℝ} (haL : ∀ ξ, 0 ≤ aL ξ) (haR : ∀ ς, 0 ≤ aR ς)
    {o : W → Frozen.Obs Sp} {cζ : ℝ} (hcζ : 0 ≤ cζ) {q : ℕ} {x₀ : ΞL} {y₀ : ΞR}
    (hN : ObsNormA o Q aL aR cζ q) (hB : ObsBD o Q aL aR cζ q x₀ y₀)
    (r : ι ⊕ κ) (x : W × Zs) :
    let xr := updBG x₀ y₀ r x
    let U := Vw Q aL aR xr.1 (XtG FL FR xr.1 xr.2)
    let T := TbG FL FR aL aR x₀ y₀ r x
    ((o x.1).Φ (XtG FL FR x.1 x.2) - (o xr.1).Φ (XtG FL FR xr.1 xr.2)) ^ 2 ≤
      2 * ‖rowL r ((o xr.1).gΦ (XtG FL FR xr.1 xr.2))‖ ^ 2 * T ^ 2 +
        8 * (cζ / nR * (U * (1 + T)) ^ q) ^ 2 * (1 + T) ^ 4 ∧
    ‖rowL r ((o xr.1).gΦ (XtG FL FR xr.1 xr.2))‖ ^ 2 ≤
      2 * ‖rowL r ((o x.1).gΦ (XtG FL FR x.1 x.2))‖ ^ 2 +
        8 * (cζ / nR * (U * (1 + T)) ^ q) ^ 2 * (1 + T) ^ 2 := by
  intro xr U T
  set X0 := XtG FL FR xr.1 xr.2
  set d := diffR FL FR x₀ y₀ r x
  have hXeq : XtG FL FR x.1 x.2 = X0 + embL r d := by
    have h := XtG_sub_upd FL FR x₀ y₀ r x
    exact (eq_add_of_sub_eq h).trans (add_comm _ _)
  have hT0 : 0 ≤ T := TbG_nonneg FL FR aL aR x₀ y₀ r x
  have hU1 : 1 ≤ U := one_le_Vw aL aR _ _
  have hd_le : ‖d‖ ≤ T := norm_diffR_le FL FR aL aR x₀ y₀ r x
  have hVw_t : ∀ t ∈ Set.Icc (0 : ℝ) 1, Vw Q aL aR x.1 (X0 + t • embL r d) ≤ U * (1 + T) := fun t ht =>
    Vw_le_upd FL FR haL haR x₀ y₀ r x ht.1 ht.2
  have hH_t : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖fderiv ℝ (o x.1).gΦ (X0 + t • embL r d)‖ ≤
      cζ / nR * (U * (1 + T)) ^ q := fun t ht => by
    refine (hN.hH x.1 _).trans ?_
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (zero_le_one.trans (one_le_Vw aL aR _ _)) (hVw_t t ht) q)
      (by positivity)
  set sA : ℝ := match r with
    | Sum.inl i => Real.sqrt (aL (x.1.1 i)) + Real.sqrt (aL x₀)
    | Sum.inr j => Real.sqrt (aR (x.1.2 j)) + Real.sqrt (aR y₀)
  have h1a : 1 + sA ≤ 1 + T := by
    have := FL.hμ; have := FR.hμ
    cases r with
    | inl i => simp only [sA, T, TbG]; linarith [show 0 ≤ FL.μ⁻¹ * (‖x.2.1 i‖ + ‖FL.g (x.1.1 i) 0‖ + ‖FL.g x₀ 0‖) by positivity]
    | inr j => simp only [sA, T, TbG]; linarith [show 0 ≤ FR.μ⁻¹ * (‖x.2.2 j‖ + ‖FR.g (x.1.2 j) 0‖ + ‖FR.g y₀ 0‖) by positivity]
  have hBD_Φ : |(o x.1).Φ X0 - (o xr.1).Φ X0| ≤ cζ / nR * (U * (1 + T)) ^ q * (1 + T) := by
    have hV0 : Vw Q aL aR x.1 X0 ≤ U * (1 + T) := by simpa using hVw_t 0 ⟨le_rfl, zero_le_one⟩
    have hpow : Vw Q aL aR x.1 X0 ^ q ≤ (U * (1 + T)) ^ q :=
      pow_le_pow_left₀ (zero_le_one.trans (one_le_Vw aL aR _ _)) hV0 q
    have h1a' : 0 ≤ 1 + sA := by
      cases r <;> simp only [sA] <;> positivity
    cases r with
    | inl i =>
      refine (hB.hΦL x.1 i X0).trans ?_
      have h1 : 1 + Real.sqrt (aL (x.1.1 i)) + Real.sqrt (aL x₀) = 1 + sA := by simp [sA, add_assoc]
      rw [h1]
      exact mul_le_mul (mul_le_mul_of_nonneg_left hpow (by positivity)) h1a h1a' (by positivity)
    | inr j =>
      refine (hB.hΦR x.1 j X0).trans ?_
      have h1 : 1 + Real.sqrt (aR (x.1.2 j)) + Real.sqrt (aR y₀) = 1 + sA := by simp [sA, add_assoc]
      rw [h1]
      exact mul_le_mul (mul_le_mul_of_nonneg_left hpow (by positivity)) h1a h1a' (by positivity)
  have hBD_g : ‖(o x.1).gΦ X0 - (o xr.1).gΦ X0‖ ≤ cζ / nR * (U * (1 + T)) ^ q * (1 + T) := by
    have hV0 : Vw Q aL aR x.1 X0 ≤ U * (1 + T) := by simpa using hVw_t 0 ⟨le_rfl, zero_le_one⟩
    have hpow : Vw Q aL aR x.1 X0 ^ q ≤ (U * (1 + T)) ^ q :=
      pow_le_pow_left₀ (zero_le_one.trans (one_le_Vw aL aR _ _)) hV0 q
    have h1a' : 0 ≤ 1 + sA := by
      cases r <;> simp only [sA] <;> positivity
    cases r with
    | inl i =>
      refine (hB.hgL x.1 i X0).trans ?_
      have h1 : 1 + Real.sqrt (aL (x.1.1 i)) + Real.sqrt (aL x₀) = 1 + sA := by simp [sA, add_assoc]
      rw [h1]
      exact mul_le_mul (mul_le_mul_of_nonneg_left hpow (by positivity)) h1a h1a' (by positivity)
    | inr j =>
      refine (hB.hgR x.1 j X0).trans ?_
      have h1 : 1 + Real.sqrt (aR (x.1.2 j)) + Real.sqrt (aR y₀) = 1 + sA := by simp [sA, add_assoc]
      rw [h1]
      exact mul_le_mul (mul_le_mul_of_nonneg_left hpow (by positivity)) h1a h1a' (by positivity)
  -- Lipschitz bound on `(o x.1).gΦ` along `t ↦ X0 + t • embL r d`
  have hg_lip : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ‖(o x.1).gΦ (X0 + t • embL r d) - (o x.1).gΦ X0‖ ≤ cζ / nR * (U * (1 + T)) ^ q * T := fun t ht => by
    have hline : ∀ u ∈ Set.Icc (0 : ℝ) t,
        HasDerivAt (fun s => (o x.1).gΦ (X0 + s • embL r d))
          (fderiv ℝ (o x.1).gΦ (X0 + u • embL r d) (embL r d)) u := fun u _ => by
      have hd1 : HasDerivAt (fun s : ℝ => X0 + s • embL r d) (embL r d) u := by
        simpa using ((hasDerivAt_id u).smul_const (embL r d)).const_add X0
      exact (((o x.1).hgΦ.differentiable one_ne_zero _).hasFDerivAt).comp_hasDerivAt u hd1
    have hftc : (o x.1).gΦ (X0 + t • embL r d) - (o x.1).gΦ X0 =
        ∫ u in (0 : ℝ)..t, fderiv ℝ (o x.1).gΦ (X0 + u • embL r d) (embL r d) := by
      have hc : Continuous fun u : ℝ => fderiv ℝ (o x.1).gΦ (X0 + u • embL r d) (embL r d) :=
        (((o x.1).hgΦ.continuous_fderiv one_ne_zero).comp
          (continuous_const.add (continuous_id.smul continuous_const))).clm_apply continuous_const
      have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u hu => hline u (by
        rw [Set.uIcc_of_le ht.1] at hu; exact hu)) (hc.intervalIntegrable _ _)
      rw [zero_smul, add_zero] at h
      exact h.symm
    rw [hftc]
    have hM := intervalIntegral.norm_integral_le_of_norm_le_const (C := cζ / nR * (U * (1 + T)) ^ q * T) fun u hu => by
      rw [Set.uIoc_of_le ht.1] at hu
      have hu' : u ∈ Set.Icc (0 : ℝ) 1 := ⟨hu.1.le, hu.2.trans ht.2⟩
      calc ‖fderiv ℝ (o x.1).gΦ (X0 + u • embL r d) (embL r d)‖
          ≤ ‖fderiv ℝ (o x.1).gΦ (X0 + u • embL r d)‖ * ‖embL r d‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ (cζ / nR * (U * (1 + T)) ^ q) * T := by
            rw [norm_embL]; exact mul_le_mul (hH_t u hu') hd_le (norm_nonneg _) (by positivity)
    refine hM.trans ?_
    rw [abs_of_nonneg (sub_nonneg.2 ht.1), sub_zero]
    exact mul_le_of_le_one_right (by positivity) ht.2
  -- FTC for `(o x.1).Φ (X0 + embL r d) − (o x.1).Φ X0`
  have hΦ_diff : |(o x.1).Φ (X0 + embL r d) - (o x.1).Φ X0 - ⟪(o xr.1).gΦ X0, embL r d⟫| ≤
      cζ / nR * (U * (1 + T)) ^ q * ((1 + T) * T + T ^ 2) := by
    have hftc : (o x.1).Φ (X0 + embL r d) - (o x.1).Φ X0 =
        ∫ t in (0 : ℝ)..1, ⟪(o x.1).gΦ (X0 + t • embL r d), embL r d⟫ := by
      have hd1 : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
          HasDerivAt (fun s => (o x.1).Φ (X0 + s • embL r d)) ⟪(o x.1).gΦ (X0 + t • embL r d), embL r d⟫ t := fun t _ => by
        have h1 : HasDerivAt (fun s : ℝ => X0 + s • embL r d) (embL r d) t := by
          simpa using ((hasDerivAt_id t).smul_const (embL r d)).const_add X0
        have h2 := ((o x.1).hΦ (X0 + t • embL r d)).comp_hasDerivAt t h1
        exact h2
      have hc : Continuous fun t : ℝ => ⟪(o x.1).gΦ (X0 + t • embL r d), embL r d⟫ :=
        ((o x.1).hgΦ.continuous.comp (continuous_const.add (continuous_id.smul continuous_const))).inner continuous_const
      have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hd1 (hc.intervalIntegrable _ _)
      rw [zero_smul, add_zero, one_smul] at h
      exact h.symm
    rw [hftc]
    have econst : ⟪(o xr.1).gΦ X0, embL r d⟫ = ∫ _ in (0 : ℝ)..1, ⟪(o xr.1).gΦ X0, embL r d⟫ := by simp
    rw [econst, ← intervalIntegral.integral_sub
      ((((o x.1).hgΦ.continuous.comp (continuous_const.add (continuous_id.smul continuous_const))).inner
        continuous_const).intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _)]
    have hM := intervalIntegral.norm_integral_le_of_norm_le_const
      (f := fun t => ⟪(o x.1).gΦ (X0 + t • embL r d), embL r d⟫ - ⟪(o xr.1).gΦ X0, embL r d⟫)
      (C := cζ / nR * (U * (1 + T)) ^ q * ((1 + T) * T + T ^ 2)) fun t ht => by
      show ‖⟪(o x.1).gΦ (X0 + t • embL r d), embL r d⟫ - ⟪(o xr.1).gΦ X0, embL r d⟫‖ ≤ _
      rw [Set.uIoc_of_le zero_le_one] at ht
      have ht' : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2⟩
      rw [← inner_sub_left, Real.norm_eq_abs]
      refine (abs_real_inner_le_norm _ _).trans ?_
      rw [norm_embL]
      have htri : ‖(o x.1).gΦ (X0 + t • embL r d) - (o xr.1).gΦ X0‖ ≤
          cζ / nR * (U * (1 + T)) ^ q * (1 + T) + cζ / nR * (U * (1 + T)) ^ q * T := by
        have := norm_sub_le_norm_sub_add_norm_sub ((o x.1).gΦ (X0 + t • embL r d)) ((o x.1).gΦ X0) ((o xr.1).gΦ X0)
        linarith [hg_lip t ht', hBD_g]
      have hmul := mul_le_mul htri hd_le (norm_nonneg _) (by positivity)
      refine hmul.trans (le_of_eq ?_); ring
    simpa [Real.norm_eq_abs] using hM
  set M := cζ / nR * (U * (1 + T)) ^ q
  have hM0 : 0 ≤ M := by have := nR_pos Q; positivity
  refine ⟨?_, ?_⟩
  · -- First bound: total squared difference
    have htot : |(o x.1).Φ (X0 + embL r d) - (o xr.1).Φ X0| ≤
        ‖rowL r ((o xr.1).gΦ X0)‖ * T + 2 * M * (1 + T) ^ 2 := by
      have h1 : (o x.1).Φ (X0 + embL r d) - (o xr.1).Φ X0 =
          ⟪(o xr.1).gΦ X0, embL r d⟫ +
            ((o x.1).Φ (X0 + embL r d) - (o x.1).Φ X0 - ⟪(o xr.1).gΦ X0, embL r d⟫) +
            ((o x.1).Φ X0 - (o xr.1).Φ X0) := by ring
      have h2 : |⟪(o xr.1).gΦ X0, embL r d⟫| ≤ ‖rowL r ((o xr.1).gΦ X0)‖ * T := by
        rw [real_inner_comm, inner_embL]
        refine (abs_real_inner_le_norm _ _).trans ?_
        rw [mul_comm]; exact mul_le_mul_of_nonneg_left hd_le (norm_nonneg _)
      have h3 : (1 + T) * T + T ^ 2 + (1 + T) ≤ 2 * (1 + T) ^ 2 := by nlinarith
      have h4 : M * ((1 + T) * T + T ^ 2) + M * (1 + T) ≤ 2 * M * (1 + T) ^ 2 := by
        have := mul_le_mul_of_nonneg_left h3 hM0; linarith
      rw [h1]
      have htri := (abs_add_le (⟪(o xr.1).gΦ X0, embL r d⟫ +
            ((o x.1).Φ (X0 + embL r d) - (o x.1).Φ X0 - ⟪(o xr.1).gΦ X0, embL r d⟫))
          ((o x.1).Φ X0 - (o xr.1).Φ X0)).trans (add_le_add (abs_add_le _ _) le_rfl)
      linarith [hΦ_diff, hBD_Φ]
    rw [hXeq, ← sq_abs]
    have hsq := pow_le_pow_left₀ (abs_nonneg _) htot 2
    refine hsq.trans ?_
    nlinarith [sq_nonneg (‖rowL r ((o xr.1).gΦ X0)‖ * T - 2 * M * (1 + T) ^ 2)]
  · -- Second bound: `‖rowL r (gΦ xr X0)‖² ≤ 2 ‖rowL r (gΦ x (X0 + embL r d))‖² + 8 M² (1 + T)²`
    have htri : ‖rowL r ((o xr.1).gΦ X0)‖ ≤ ‖rowL r ((o x.1).gΦ (X0 + embL r d))‖ +
        ‖(o x.1).gΦ (X0 + embL r d) - (o xr.1).gΦ X0‖ := by
      have e : rowL r ((o xr.1).gΦ X0) =
          rowL r ((o x.1).gΦ (X0 + embL r d)) - rowL r ((o x.1).gΦ (X0 + embL r d) - (o xr.1).gΦ X0) := by
        rw [map_sub]; abel
      rw [e]
      refine (norm_sub_le _ _).trans (add_le_add le_rfl ?_)
      have := Finset.single_le_sum (f := fun r' : ι ⊕ κ => ‖rowL r' ((o x.1).gΦ (X0 + embL r d) - (o xr.1).gΦ X0)‖ ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ r)
      rw [sum_norm_rowL_sq] at this
      exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 this
    have hdiff : ‖(o x.1).gΦ (X0 + embL r d) - (o xr.1).gΦ X0‖ ≤ M * (1 + 2 * T) := by
      have := norm_sub_le_norm_sub_add_norm_sub ((o x.1).gΦ (X0 + embL r d)) ((o x.1).gΦ X0) ((o xr.1).gΦ X0)
      have h1 := hg_lip 1 ⟨zero_le_one, le_rfl⟩; simp only [one_smul] at h1
      linarith [hBD_g]
    have h12 : 1 + 2 * T ≤ 2 * (1 + T) := by linarith
    have hsq := pow_le_pow_left₀ (norm_nonneg _) (htri.trans (add_le_add le_rfl
      (hdiff.trans (mul_le_mul_of_nonneg_left h12 hM0)))) 2
    rw [hXeq]
    nlinarith [sq_nonneg (‖rowL r ((o x.1).gΦ (X0 + embL r d))‖ - M * (2 * (1 + T)))]

end BlockDef

/-! ### 3. Block factorization and Efron–Stein variance bound at `s = 0` -/

section Var0Block

variable {ι κ K : Type*} [Fintype ι] [Fintype κ] [Fintype K]
  [DecidableEq ι] [DecidableEq κ] [DecidableEq K]
  {N : ℕ} {Λ : Type*} [Fintype Λ]
  {ΞL ΞR : Type*} [TopologicalSpace ΞL] [TopologicalSpace ΞR] [MeasurableSpace ΞL] [MeasurableSpace ΞR]
  [OpensMeasurableSpace ΞL] [OpensMeasurableSpace ΞR]
  [SecondCountableTopology ΞL] [SecondCountableTopology ΞR]
  {Q : Consts ι κ} {FL : RowSide ΞL K} {FR : RowSide ΞR K}
  (PL : Measure ΞL) (PR : Measure ΞR) [IsProbabilityMeasure PL] [IsProbabilityMeasure PR]

local notation "Sp" => EuclideanSpace ℝ ((ι ⊕ κ) × K)
local notation "EK" => EuclideanSpace ℝ K
local notation "nR" => (Fintype.card ι : ℝ)
local notation "pR" => (Fintype.card κ : ℝ)
local notation "W" => (ι → ΞL) × (κ → ΞR)
local notation "Zs" => (ι → EK) × (κ → EK)
local notation "θs" => Frozen.Core.thS

/-- Single-side moment constant for `(1 + TbG)^{4q + 8}` (depends only on `RowSide`, `P`, `Sg`, `a`, `x₀`). -/
noncomputable def sideMomG {Ξ : Type*} [TopologicalSpace Ξ] [MeasurableSpace Ξ]
    (G : RowSide Ξ K) (P : Measure Ξ) (Sg : Matrix K K ℝ) (a : Ξ → ℝ) (x₀ : Ξ) (q : ℕ) : ℝ :=
  ∫ p : Ξ × EK, (1 + G.μ⁻¹ * (‖p.2‖ + ‖G.g p.1 0‖ + ‖G.g x₀ 0‖) +
    Real.sqrt (a p.1) + Real.sqrt (a x₀)) ^ (4 * q + 8) ∂(P.prod (multivariateGaussian (0 : EK) Sg))

lemma sideMomG_nonneg {Ξ : Type*} [TopologicalSpace Ξ] [MeasurableSpace Ξ]
    (G : RowSide Ξ K) (P : Measure Ξ) (Sg : Matrix K K ℝ) (a : Ξ → ℝ) (x₀ : Ξ) (q : ℕ) :
    0 ≤ sideMomG G P Sg a x₀ q :=
  integral_nonneg fun _ => by have := G.hμ; positivity

/-- Integrability of `(1 + TbG_L)^{4q + 8}` under `PL ⊗ N(0, Sg)` from `RowMom`. -/
lemma integrable_sideMomG {Ξ : Type*} [TopologicalSpace Ξ] [MeasurableSpace Ξ]
    [OpensMeasurableSpace Ξ] [SecondCountableTopology Ξ]
    (G : RowSide Ξ K) (P : Measure Ξ) [IsProbabilityMeasure P] (Sg : Matrix K K ℝ)
    {a : Ξ → ℝ} (ha : Continuous a) (ha0 : ∀ ξ, 0 ≤ a ξ)
    (ha_int : ∀ k : ℕ, Integrable (fun ξ => a ξ ^ k) P)
    (hg_int : ∀ k : ℕ, Integrable (fun ξ => g0sq G ξ ^ k) P) (x₀ : Ξ) (q : ℕ) :
    Integrable (fun p : Ξ × EK => (1 + G.μ⁻¹ * (‖p.2‖ + ‖G.g p.1 0‖ + ‖G.g x₀ 0‖) +
      Real.sqrt (a p.1) + Real.sqrt (a x₀)) ^ (4 * q + 8)) (P.prod (multivariateGaussian (0 : EK) Sg)) := by
  set M := 4 * q + 8
  set m := 2 * q + 4
  have hM : M = 2 * m := by omega
  have hμ := G.hμ
  have hcont : Continuous fun p : Ξ × EK => (1 + G.μ⁻¹ * (‖p.2‖ + ‖G.g p.1 0‖ + ‖G.g x₀ 0‖) +
      Real.sqrt (a p.1) + Real.sqrt (a x₀)) ^ M := by
    have hg : Continuous fun p : Ξ × EK => ‖G.g p.1 0‖ :=
      (G.hcont.comp (continuous_fst.prodMk continuous_const)).norm
    have h1 : Continuous fun p : Ξ × EK => 1 + G.μ⁻¹ * (‖p.2‖ + ‖G.g p.1 0‖ + ‖G.g x₀ 0‖) +
        Real.sqrt (a p.1) + Real.sqrt (a x₀) :=
      (((continuous_const.add (continuous_const.mul ((continuous_snd.norm.add hg).add continuous_const))).add
        ((ha.comp continuous_fst).sqrt)).add continuous_const)
    exact h1.pow M
  -- Dominate by `C * (1 + ‖p.2‖^M + g0sq(p.1)^m + a(p.1)^m)`
  set c0 : ℝ := 1 + G.μ⁻¹ * ‖G.g x₀ 0‖ + Real.sqrt (a x₀)
  have hc0 : 0 ≤ c0 := by positivity
  have hdom_pt : ∀ p : Ξ × EK, (1 + G.μ⁻¹ * (‖p.2‖ + ‖G.g p.1 0‖ + ‖G.g x₀ 0‖) +
      Real.sqrt (a p.1) + Real.sqrt (a x₀)) ^ M ≤
      4 ^ M * (c0 ^ M + (G.μ⁻¹ ^ M * ‖p.2‖ ^ M + (G.μ⁻¹ ^ M * g0sq G p.1 ^ m + a p.1 ^ m))) := fun p => by
    have e : 1 + G.μ⁻¹ * (‖p.2‖ + ‖G.g p.1 0‖ + ‖G.g x₀ 0‖) + Real.sqrt (a p.1) + Real.sqrt (a x₀) =
        (c0 + G.μ⁻¹ * ‖p.2‖) + (G.μ⁻¹ * ‖G.g p.1 0‖ + Real.sqrt (a p.1)) := by simp only [c0]; ring
    rw [e]
    have h1 := add_pow_even_le (by positivity : 0 ≤ c0 + G.μ⁻¹ * ‖p.2‖)
      (by positivity : 0 ≤ G.μ⁻¹ * ‖G.g p.1 0‖ + Real.sqrt (a p.1)) M
    have h2 := add_pow_even_le hc0 (by positivity : 0 ≤ G.μ⁻¹ * ‖p.2‖) M
    have h3 := add_pow_even_le (by positivity : 0 ≤ G.μ⁻¹ * ‖G.g p.1 0‖) (Real.sqrt_nonneg (a p.1)) M
    have e4 : 2 ^ M * (2 ^ M : ℝ) = 4 ^ M := by rw [← mul_pow]; norm_num
    have eg : (G.μ⁻¹ * ‖G.g p.1 0‖) ^ M = G.μ⁻¹ ^ M * g0sq G p.1 ^ m := by
      rw [mul_pow, hM, pow_mul, pow_mul, g0sq]
    have ea : Real.sqrt (a p.1) ^ M = a p.1 ^ m := by
      rw [hM, pow_mul, Real.sq_sqrt (ha0 p.1)]
    have ez : (G.μ⁻¹ * ‖p.2‖) ^ M = G.μ⁻¹ ^ M * ‖p.2‖ ^ M := mul_pow _ _ _
    rw [eg, ea] at h3
    rw [ez] at h2
    calc _ ≤ 2 ^ M * ((2 ^ M * (c0 ^ M + G.μ⁻¹ ^ M * ‖p.2‖ ^ M)) +
            2 ^ M * (G.μ⁻¹ ^ M * g0sq G p.1 ^ m + a p.1 ^ m)) :=
          h1.trans (mul_le_mul_of_nonneg_left (add_le_add h2 h3) (by positivity))
      _ = 4 ^ M * (c0 ^ M + (G.μ⁻¹ ^ M * ‖p.2‖ ^ M + (G.μ⁻¹ ^ M * g0sq G p.1 ^ m + a p.1 ^ m))) := by
          rw [← mul_add, ← mul_assoc, e4]; ring
  have iz : Integrable (fun p : Ξ × EK => ‖p.2‖ ^ M) (P.prod (multivariateGaussian (0 : EK) Sg)) :=
    (MSR.gauss_mom Sg M).comp_snd P
  have ig : Integrable (fun p : Ξ × EK => g0sq G p.1 ^ m) (P.prod (multivariateGaussian (0 : EK) Sg)) :=
    (hg_int m).comp_fst _
  have ia : Integrable (fun p : Ξ × EK => a p.1 ^ m) (P.prod (multivariateGaussian (0 : EK) Sg)) :=
    (ha_int m).comp_fst _
  have hdom : Integrable (fun p : Ξ × EK => 4 ^ M * (c0 ^ M + (G.μ⁻¹ ^ M * ‖p.2‖ ^ M +
      (G.μ⁻¹ ^ M * g0sq G p.1 ^ m + a p.1 ^ m)))) (P.prod (multivariateGaussian (0 : EK) Sg)) :=
    ((integrable_const _).add ((iz.const_mul _).add ((ig.const_mul _).add ia))).const_mul _
  exact hdom.mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun p => by
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]; exact hdom_pt p)

/-- Combined block moment constant `MiBG = sideMomG_L + sideMomG_R`. -/
noncomputable def MiBG (F : IIDFam Q FL FR Λ N) (aL : ΞL → ℝ) (aR : ΞR → ℝ) (x₀ : ΞL) (y₀ : ΞR) (q : ℕ) : ℝ :=
  sideMomG FL PL F.C₀.QR aL x₀ q + sideMomG FR PR (Q.α • F.C₀.QL) aR y₀ q

lemma MiBG_nonneg (F : IIDFam Q FL FR Λ N) (aL : ΞL → ℝ) (aR : ΞR → ℝ) (x₀ : ΞL) (y₀ : ΞR) (q : ℕ) :
    0 ≤ MiBG PL PR F aL aR x₀ y₀ q :=
  add_nonneg (sideMomG_nonneg _ _ _ _ _ _) (sideMomG_nonneg _ _ _ _ _ _)

/-- Block factorization on `(PW ι κ PL PR).prod (piNG Q F)`:
`E[h(updBG_r x) · φ(TbG_r x)] ≤ E[h(updBG_r x)] · MiBG` whenever `0 ≤ φ(t) ≤ (1 + t)^{4q + 8}`. -/
lemma lint_TbG_le [Nonempty ι] [Nonempty κ] (F : IIDFam Q FL FR Λ N)
    {aL : ΞL → ℝ} {aR : ΞR → ℝ} (h : RowMom FL FR PL PR aL aR) (x₀ : ΞL) (y₀ : ΞR) (q : ℕ)
    (r : ι ⊕ κ) {hf : W × Zs → ℝ≥0∞} (hh : Measurable hf)
    {φ : ℝ → ℝ} (hφ : Continuous φ) (hφle : ∀ t, 0 ≤ t → φ t ≤ (1 + t) ^ (4 * q + 8)) :
    ∫⁻ x, hf (updBG x₀ y₀ r x) * ENNReal.ofReal (φ (TbG FL FR aL aR x₀ y₀ r x))
      ∂((PW ι κ PL PR).prod (piNG Q F)) ≤
    (∫⁻ x, hf (updBG x₀ y₀ r x) ∂((PW ι κ PL PR).prod (piNG Q F))) *
      ENNReal.ofReal (MiBG PL PR F aL aR x₀ y₀ q) := by
  set μB := (PW ι κ PL PR).prod (piNG Q F)
  set μL := Measure.pi fun _ : ι => PL
  set μR := Measure.pi fun _ : κ => PR
  set νL := Measure.pi fun _ : ι => multivariateGaussian (0 : EK) F.C₀.QR
  set νR := Measure.pi fun _ : κ => multivariateGaussian (0 : EK) (Q.α • F.C₀.QL)
  cases r with
  | inl i =>
    set B : ΞL × EK → ℝ≥0∞ := fun p => ENNReal.ofReal (φ (FL.μ⁻¹ * (‖p.2‖ + ‖FL.g p.1 0‖ + ‖FL.g x₀ 0‖) +
      Real.sqrt (aL p.1) + Real.sqrt (aL x₀)))
    have hB : Measurable B := by
      have hg : Continuous fun p : ΞL × EK => ‖FL.g p.1 0‖ :=
        (FL.hcont.comp (continuous_fst.prodMk continuous_const)).norm
      exact (ENNReal.continuous_ofReal.comp (hφ.comp (((continuous_const.mul ((continuous_snd.norm.add hg).add
        continuous_const)).add ((h.cL.comp continuous_fst).sqrt)).add continuous_const))).measurable
    -- Factorize over coordinate `(w.1 i, z.1 i)` using `MSR.lint_upd_two_L` twice (Fubini)
    have hfac : ∫⁻ x, hf (updBG x₀ y₀ (Sum.inl i) x) * B (x.1.1 i, x.2.1 i) ∂μB =
        (∫⁻ x, hf (updBG x₀ y₀ (Sum.inl i) x) ∂μB) *
          ∫⁻ p, B p ∂(PL.prod (multivariateGaussian (0 : EK) F.C₀.QR)) := by
      have hm1 : Measurable fun x : W × Zs => hf (updBG x₀ y₀ (Sum.inl i) x) * B (x.1.1 i, x.2.1 i) :=
        (hh.comp (measurable_updBG x₀ y₀ (Sum.inl i))).mul
          (hB.comp (((measurable_pi_apply i).comp (measurable_fst.comp measurable_fst)).prodMk
            ((measurable_pi_apply i).comp (measurable_fst.comp measurable_snd))))
      rw [lintegral_prod _ hm1.aemeasurable,
        lintegral_prod (f := fun x : W × Zs => hf (updBG x₀ y₀ (Sum.inl i) x))
          (hh.comp (measurable_updBG x₀ y₀ (Sum.inl i))).aemeasurable]
      have hinner : ∀ w : W, ∫⁻ z, hf (updW x₀ y₀ (Sum.inl i) w, updZ (Sum.inl i) z) * B (w.1 i, z.1 i) ∂(piNG Q F) =
          (∫⁻ z, hf (updW x₀ y₀ (Sum.inl i) w, updZ (Sum.inl i) z) ∂(piNG Q F)) *
            ∫⁻ y, B (w.1 i, y) ∂(multivariateGaussian (0 : EK) F.C₀.QR) := fun w => by
        exact MSR.lint_upd_two_L (multivariateGaussian (0 : EK) F.C₀.QR)
          (multivariateGaussian (0 : EK) (Q.α • F.C₀.QL)) i 0
          (h := fun z => hf (updW x₀ y₀ (Sum.inl i) w, z))
          (hh.comp (measurable_const.prodMk measurable_id))
          (B := fun y => B (w.1 i, y)) (hB.comp (measurable_const.prodMk measurable_id))
      have houter := MSR.lint_upd_two_L PL PR i x₀
        (h := fun w => ∫⁻ z, hf (w, updZ (Sum.inl i) z) ∂(piNG Q F))
        ((hh.comp (measurable_fst.prodMk ((measurable_updZG (Sum.inl i)).comp measurable_snd))).lintegral_prod_right')
        (B := fun ξ => ∫⁻ y, B (ξ, y) ∂(multivariateGaussian (0 : EK) F.C₀.QR))
        (hB.lintegral_prod_right')
      rw [lintegral_prod _ hB.aemeasurable]
      calc _ = ∫⁻ w, (∫⁻ z, hf (updW x₀ y₀ (Sum.inl i) w, updZ (Sum.inl i) z) ∂(piNG Q F)) *
              ∫⁻ y, B (w.1 i, y) ∂(multivariateGaussian (0 : EK) F.C₀.QR) ∂(PW ι κ PL PR) := lintegral_congr fun w => hinner w
        _ = _ := houter
    change ∫⁻ x, hf (updBG x₀ y₀ (Sum.inl i) x) * B (x.1.1 i, x.2.1 i) ∂μB ≤ _
    rw [hfac]
    gcongr
    have hi := integrable_sideMomG FL PL F.C₀.QR h.cL h.posL h.iL h.gL x₀ q
    have hnn : ∀ p : ΞL × EK, 0 ≤ (1 + FL.μ⁻¹ * (‖p.2‖ + ‖FL.g p.1 0‖ + ‖FL.g x₀ 0‖) +
        Real.sqrt (aL p.1) + Real.sqrt (aL x₀)) ^ (4 * q + 8) := fun _ => by have := FL.hμ; positivity
    refine (lintegral_mono (g := fun p : ΞL × EK => ENNReal.ofReal ((1 + FL.μ⁻¹ * (‖p.2‖ + ‖FL.g p.1 0‖ + ‖FL.g x₀ 0‖) +
        Real.sqrt (aL p.1) + Real.sqrt (aL x₀)) ^ (4 * q + 8))) fun p => ENNReal.ofReal_le_ofReal ?_).trans ?_
    · have ht0 : 0 ≤ FL.μ⁻¹ * (‖p.2‖ + ‖FL.g p.1 0‖ + ‖FL.g x₀ 0‖) + Real.sqrt (aL p.1) + Real.sqrt (aL x₀) := by
        have := FL.hμ; positivity
      refine (hφle _ ht0).trans (le_of_eq ?_); ring
    · rw [← ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall hnn)]
      refine ENNReal.ofReal_le_ofReal ?_
      have := sideMomG_nonneg FR PR (Q.α • F.C₀.QL) aR y₀ q
      exact le_add_of_nonneg_right this
  | inr j =>
    set B : ΞR × EK → ℝ≥0∞ := fun p => ENNReal.ofReal (φ (FR.μ⁻¹ * (‖p.2‖ + ‖FR.g p.1 0‖ + ‖FR.g y₀ 0‖) +
      Real.sqrt (aR p.1) + Real.sqrt (aR y₀)))
    have hB : Measurable B := by
      have hg : Continuous fun p : ΞR × EK => ‖FR.g p.1 0‖ :=
        (FR.hcont.comp (continuous_fst.prodMk continuous_const)).norm
      exact (ENNReal.continuous_ofReal.comp (hφ.comp (((continuous_const.mul ((continuous_snd.norm.add hg).add
        continuous_const)).add ((h.cR.comp continuous_fst).sqrt)).add continuous_const))).measurable
    have hfac : ∫⁻ x, hf (updBG x₀ y₀ (Sum.inr j) x) * B (x.1.2 j, x.2.2 j) ∂μB =
        (∫⁻ x, hf (updBG x₀ y₀ (Sum.inr j) x) ∂μB) *
          ∫⁻ p, B p ∂(PR.prod (multivariateGaussian (0 : EK) (Q.α • F.C₀.QL))) := by
      have hm1 : Measurable fun x : W × Zs => hf (updBG x₀ y₀ (Sum.inr j) x) * B (x.1.2 j, x.2.2 j) :=
        (hh.comp (measurable_updBG x₀ y₀ (Sum.inr j))).mul
          (hB.comp (((measurable_pi_apply j).comp (measurable_snd.comp measurable_fst)).prodMk
            ((measurable_pi_apply j).comp (measurable_snd.comp measurable_snd))))
      rw [lintegral_prod _ hm1.aemeasurable,
        lintegral_prod (f := fun x : W × Zs => hf (updBG x₀ y₀ (Sum.inr j) x))
          (hh.comp (measurable_updBG x₀ y₀ (Sum.inr j))).aemeasurable]
      have hinner : ∀ w : W, ∫⁻ z, hf (updW x₀ y₀ (Sum.inr j) w, updZ (Sum.inr j) z) * B (w.2 j, z.2 j) ∂(piNG Q F) =
          (∫⁻ z, hf (updW x₀ y₀ (Sum.inr j) w, updZ (Sum.inr j) z) ∂(piNG Q F)) *
            ∫⁻ y, B (w.2 j, y) ∂(multivariateGaussian (0 : EK) (Q.α • F.C₀.QL)) := fun w => by
        exact MSR.lint_upd_two_R (multivariateGaussian (0 : EK) F.C₀.QR)
          (multivariateGaussian (0 : EK) (Q.α • F.C₀.QL)) j 0
          (h := fun z => hf (updW x₀ y₀ (Sum.inr j) w, z))
          (hh.comp (measurable_const.prodMk measurable_id))
          (B := fun y => B (w.2 j, y)) (hB.comp (measurable_const.prodMk measurable_id))
      have houter := MSR.lint_upd_two_R PL PR j y₀
        (h := fun w => ∫⁻ z, hf (w, updZ (Sum.inr j) z) ∂(piNG Q F))
        ((hh.comp (measurable_fst.prodMk ((measurable_updZG (Sum.inr j)).comp measurable_snd))).lintegral_prod_right')
        (B := fun ς => ∫⁻ y, B (ς, y) ∂(multivariateGaussian (0 : EK) (Q.α • F.C₀.QL)))
        (hB.lintegral_prod_right')
      rw [lintegral_prod _ hB.aemeasurable]
      calc _ = ∫⁻ w, (∫⁻ z, hf (updW x₀ y₀ (Sum.inr j) w, updZ (Sum.inr j) z) ∂(piNG Q F)) *
              ∫⁻ y, B (w.2 j, y) ∂(multivariateGaussian (0 : EK) (Q.α • F.C₀.QL)) ∂(PW ι κ PL PR) := lintegral_congr fun w => hinner w
        _ = _ := houter
    change ∫⁻ x, hf (updBG x₀ y₀ (Sum.inr j) x) * B (x.1.2 j, x.2.2 j) ∂μB ≤ _
    rw [hfac]
    gcongr
    have hi := integrable_sideMomG FR PR (Q.α • F.C₀.QL) h.cR h.posR h.iR h.gR y₀ q
    have hnn : ∀ p : ΞR × EK, 0 ≤ (1 + FR.μ⁻¹ * (‖p.2‖ + ‖FR.g p.1 0‖ + ‖FR.g y₀ 0‖) +
        Real.sqrt (aR p.1) + Real.sqrt (aR y₀)) ^ (4 * q + 8) := fun _ => by have := FR.hμ; positivity
    refine (lintegral_mono (g := fun p : ΞR × EK => ENNReal.ofReal ((1 + FR.μ⁻¹ * (‖p.2‖ + ‖FR.g p.1 0‖ + ‖FR.g y₀ 0‖) +
        Real.sqrt (aR p.1) + Real.sqrt (aR y₀)) ^ (4 * q + 8))) fun p => ENNReal.ofReal_le_ofReal ?_).trans ?_
    · have ht0 : 0 ≤ FR.μ⁻¹ * (‖p.2‖ + ‖FR.g p.1 0‖ + ‖FR.g y₀ 0‖) + Real.sqrt (aR p.1) + Real.sqrt (aR y₀) := by
        have := FR.hμ; positivity
      refine (hφle _ ht0).trans (le_of_eq ?_); ring
    · rw [← ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall hnn)]
      refine ENNReal.ofReal_le_ofReal ?_
      have := sideMomG_nonneg FL PL F.C₀.QR aL x₀ q
      exact le_add_of_nonneg_left this

/-- Moment of `Vw(w, XtG w z)^{4q}` under `(PW ι κ PL PR).prod (piNG Q F)` equals `E_{PA} Vw(w, X(θs 0 g))^{4q} ≤ MV(2q)`. -/
lemma lint_Vw_XtG [Nonempty ι] [Nonempty κ] (F : IIDFam Q FL FR Λ N)
    {aL : ΞL → ℝ} {aR : ΞR → ℝ} (h : RowMom FL FR PL PR aL aR) (q : ℕ) :
    ∫⁻ x : W × Zs, ENNReal.ofReal (Vw Q aL aR x.1 (XtG FL FR x.1 x.2) ^ (4 * q))
      ∂((PW ι κ PL PR).prod (piNG Q F)) ≤ ENNReal.ofReal (MV PL PR F aL aR (2 * q)) := by
  have hV := V_ann PL PR F h (2 * q) ⟨le_rfl, zero_le_one⟩
  have e4 : 2 * (2 * q) = 4 * q := by ring
  rw [e4] at hV
  have hcont : Continuous fun x : W × Zs => Vw Q aL aR x.1 (XtG FL FR x.1 x.2) ^ (4 * q) := by
    unfold Vw
    exact ((continuous_const.add ((continuous_XtG FL FR).norm.div_const _)).add
      (((cont_RS h.cL h.cR).comp continuous_fst).sqrt)).pow _
  have hnn : ∀ x : W × Zs, 0 ≤ Vw Q aL aR x.1 (XtG FL FR x.1 x.2) ^ (4 * q) := fun x =>
    pow_nonneg (zero_le_one.trans (one_le_Vw aL aR x.1 _)) _
  -- Slice-by-slice equality via `integral_X0_eq_G`
  have hslice : ∀ w : W, ∫⁻ z : Zs, ENNReal.ofReal (Vw Q aL aR w (XtG FL FR w z) ^ (4 * q)) ∂(piNG Q F) =
      ∫⁻ g, ENNReal.ofReal (Vw Q aL aR w ((F.m w).X (θs 0 g)) ^ (4 * q)) ∂(gaussPi (N + 1)) := fun w => by
    have hΦc : Continuous fun y : Sp => Vw Q aL aR w y ^ (4 * q) := by
      unfold Vw; exact ((continuous_const.add (continuous_norm.div_const _)).add continuous_const).pow _
    have hIg : Integrable (fun g => Vw Q aL aR w ((F.m w).X (θs 0 g)) ^ (4 * q)) (gaussPi (N + 1)) := by
      have h0 := Vw_int_g PL PR F h 0 (2 * q) w
      rw [e4] at h0
      exact h0
    have hIz : Integrable (fun z : Zs => Vw Q aL aR w (XtG FL FR w z) ^ (4 * q)) (piNG Q F) := by
      have hcomp : Continuous fun y : Sp => Vw Q aL aR w (XtG FL FR w (decG y)) ^ (4 * q) := by
        have a1 : Continuous fun y : Sp => (w, decG y) := continuous_const.prodMk continuous_decG
        have a2 := (continuous_XtG FL FR).comp a1
        exact hΦc.comp a2
      have hcov : noiseCov (F.m w).nv = bd (ι := ι) (κ := κ) F.C₀.QR (Q.α • F.C₀.QL) := noiseCov_full F w
      have hmap1 : (gaussPi (N + 1)).map (noiseMap (F.m w).nv) =
          multivariateGaussian 0 (bd (ι := ι) (κ := κ) F.C₀.QR (Q.α • F.C₀.QL)) := by
        rw [map_noise, hcov]
      have hmap2 : (piNG Q F).map MSR.asm = multivariateGaussian 0 (bd (ι := ι) (κ := κ) F.C₀.QR (Q.α • F.C₀.QL)) :=
        MSR.map_asm (posSemidef_QR F) (posSemidef_αQL F)
      have hIg' : Integrable (fun g => (fun y : Sp => Vw Q aL aR w (XtG FL FR w (decG y)) ^ (4 * q))
          (noiseMap (F.m w).nv g)) (gaussPi (N + 1)) := by
        refine hIg.congr (Filter.Eventually.of_forall fun g => ?_)
        show Vw Q aL aR w ((F.m w).X (θs 0 g)) ^ (4 * q) = Vw Q aL aR w (XtG FL FR w (decG (noiseMap (F.m w).nv g))) ^ (4 * q)
        rw [X0_eq_XtG F w g]
      have h1 : Integrable (fun y : Sp => Vw Q aL aR w (XtG FL FR w (decG y)) ^ (4 * q)) ((gaussPi (N + 1)).map
          (noiseMap (F.m w).nv)) :=
        (integrable_map_measure hcomp.aestronglyMeasurable (continuous_noiseMap _).measurable.aemeasurable).2 hIg'
      rw [hmap1, ← hmap2] at h1
      have h2 := (integrable_map_measure hcomp.aestronglyMeasurable MSR.continuous_asm.measurable.aemeasurable).1 h1
      refine h2.congr (Filter.Eventually.of_forall fun z => ?_)
      show Vw Q aL aR w (XtG FL FR w (decG (MSR.asm z))) ^ (4 * q) = _
      rw [decG_asm]
    rw [← ofReal_integral_eq_lintegral_ofReal hIz (Filter.Eventually.of_forall fun z => hnn (w, z)),
      ← ofReal_integral_eq_lintegral_ofReal hIg (Filter.Eventually.of_forall fun g =>
        pow_nonneg (zero_le_one.trans (one_le_Vw aL aR w _)) _),
      ← integral_X0_eq_G F w hΦc]
  rw [lintegral_prod (fun x : W × Zs => ENNReal.ofReal (Vw Q aL aR x.1 (XtG FL FR x.1 x.2) ^ (4 * q)))
    (ENNReal.continuous_ofReal.comp hcont).measurable.aemeasurable]
  simp_rw [hslice]
  rw [← lintegral_prod (fun p : W × (Fin (N + 1) → ℝ) => ENNReal.ofReal (Vw Q aL aR p.1 ((F.m p.1).X (θs 0 p.2)) ^ (4 * q)))
    (ENNReal.continuous_ofReal.comp ((cont_VS F h.cL h.cR 0).pow _)).measurable.aemeasurable,
    ← ofReal_integral_eq_lintegral_ofReal hV.1 (Filter.Eventually.of_forall fun p =>
      pow_nonneg (zero_le_one.trans (one_le_Vw aL aR p.1 _)) _)]
  exact ENNReal.ofReal_le_ofReal hV.2

/-- The input weight `a(x₀)` or `a(y₀)` of the reference input of row `r`. -/
def aRef (aL : ΞL → ℝ) (aR : ΞR → ℝ) (x₀ : ΞL) (y₀ : ΞR) (r : ι ⊕ κ) : ℝ :=
  match r with
  | Sum.inl _ => aL x₀
  | Sum.inr _ => aR y₀

lemma aRef_nonneg {aL : ΞL → ℝ} {aR : ΞR → ℝ} (haL : ∀ ξ, 0 ≤ aL ξ) (haR : ∀ ς, 0 ≤ aR ς)
    (x₀ : ΞL) (y₀ : ΞR) (r : ι ⊕ κ) : 0 ≤ aRef aL aR x₀ y₀ r := by
  cases r with
  | inl i => exact haL _
  | inr j => exact haR _

/-- Symmetric bound: `Vw(w^{(r)}, XtG^{(r)}) ≤ Vw(w, XtG) + TbG_r`. -/
lemma Vw_upd_le [Nonempty ι] {Q : Consts ι κ} (FL : RowSide ΞL K) (FR : RowSide ΞR K)
    {aL : ΞL → ℝ} {aR : ΞR → ℝ} (haL : ∀ ξ, 0 ≤ aL ξ) (haR : ∀ ς, 0 ≤ aR ς)
    (x₀ : ΞL) (y₀ : ΞR) (r : ι ⊕ κ) (x : W × Zs) :
    Vw Q aL aR (updW x₀ y₀ r x.1) (XtG FL FR (updW x₀ y₀ r x.1) (updZ r x.2)) ≤
      Vw Q aL aR x.1 (XtG FL FR x.1 x.2) + TbG FL FR aL aR x₀ y₀ r x := by
  have hs0 := Q.s_pos
  have hn := nR_pos Q
  have hs1 : 1 ≤ Q.s := by
    have : (1 : ℝ) ≤ nR := by exact_mod_cast Fintype.card_pos (α := ι)
    simpa [Consts.s] using Real.one_le_sqrt.2 this
  have h1 : ‖XtG FL FR (updW x₀ y₀ r x.1) (updZ r x.2)‖ / Q.s ≤
      ‖XtG FL FR x.1 x.2‖ / Q.s + ‖diffR FL FR x₀ y₀ r x‖ := by
    have e : XtG FL FR (updW x₀ y₀ r x.1) (updZ r x.2) =
        XtG FL FR x.1 x.2 - embL r (diffR FL FR x₀ y₀ r x) := by
      have := XtG_sub_upd FL FR x₀ y₀ r x; exact eq_sub_of_add_eq' (eq_add_of_sub_eq this).symm
    have ha : ‖XtG FL FR (updW x₀ y₀ r x.1) (updZ r x.2)‖ ≤ ‖XtG FL FR x.1 x.2‖ + ‖diffR FL FR x₀ y₀ r x‖ := by
      rw [e]; refine (norm_sub_le _ _).trans (by rw [norm_embL])
    have hb : ‖diffR FL FR x₀ y₀ r x‖ / Q.s ≤ ‖diffR FL FR x₀ y₀ r x‖ := div_le_self (norm_nonneg _) hs1
    have hc := div_le_div_of_nonneg_right ha hs0.le
    rw [add_div] at hc; linarith
  have h2 : Real.sqrt (RS aL aR (updW x₀ y₀ r x.1)) ≤ Real.sqrt (RS aL aR x.1) +
      Real.sqrt (aRef aL aR x₀ y₀ r) := by
    have hRS : RS aL aR (updW x₀ y₀ r x.1) ≤ RS aL aR x.1 +
        aRef aL aR x₀ y₀ r := by
      cases r with
      | inl i =>
        simp only [RS, updW, aRef]
        have hsum : ∑ i' : ι, aL (Function.update x.1.1 i x₀ i') ≤ (∑ i' : ι, aL (x.1.1 i')) + aL x₀ := by
          have e := Finset.add_sum_erase Finset.univ (fun i' => aL (x.1.1 i')) (Finset.mem_univ i)
          have e' := Finset.add_sum_erase Finset.univ (fun i' => aL (Function.update x.1.1 i x₀ i')) (Finset.mem_univ i)
          simp only [Function.update_self] at e'
          have hrest : ∑ i' ∈ Finset.univ.erase i, aL (x.1.1 i') =
              ∑ i' ∈ Finset.univ.erase i, aL (Function.update x.1.1 i x₀ i') :=
            Finset.sum_congr rfl fun i' hi' => by simp [Function.update_of_ne (Finset.ne_of_mem_erase hi')]
          have := haL (x.1.1 i)
          linarith
        have hinv : nR⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast Fintype.card_pos (α := ι))
        have hnn : 0 ≤ aL x₀ := haL _
        nlinarith [inv_nonneg.2 hn.le]
      | inr j =>
        simp only [RS, updW, aRef]
        have hsum : ∑ j' : κ, aR (Function.update x.1.2 j y₀ j') ≤ (∑ j' : κ, aR (x.1.2 j')) + aR y₀ := by
          have e := Finset.add_sum_erase Finset.univ (fun j' => aR (x.1.2 j')) (Finset.mem_univ j)
          have e' := Finset.add_sum_erase Finset.univ (fun j' => aR (Function.update x.1.2 j y₀ j')) (Finset.mem_univ j)
          simp only [Function.update_self] at e'
          have hrest : ∑ j' ∈ Finset.univ.erase j, aR (x.1.2 j') =
              ∑ j' ∈ Finset.univ.erase j, aR (Function.update x.1.2 j y₀ j') :=
            Finset.sum_congr rfl fun j' hj' => by simp [Function.update_of_ne (Finset.ne_of_mem_erase hj')]
          have := haR (x.1.2 j)
          linarith
        have hinv : nR⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast Fintype.card_pos (α := ι))
        have hnn : 0 ≤ aR y₀ := haR _
        nlinarith [inv_nonneg.2 hn.le]
    exact (Real.sqrt_le_sqrt hRS).trans (sqrt_add_le' (RS_nonneg haL haR _) (aRef_nonneg haL haR x₀ y₀ r))
  have h3 : ‖diffR FL FR x₀ y₀ r x‖ +
      Real.sqrt (aRef aL aR x₀ y₀ r) ≤
      TbG FL FR aL aR x₀ y₀ r x := by
    have hL := FL.hμ; have hR := FR.hμ
    cases r with
    | inl i =>
      have d1 := FL.norm_sol_le (x.1.1 i) (x.2.1 i)
      have d2 := FL.norm_sol_le x₀ 0; simp only [norm_zero, zero_add] at d2
      have d3 : ‖FL.sol (x.1.1 i) (x.2.1 i) - FL.sol x₀ 0‖ ≤ FL.μ⁻¹ * (‖x.2.1 i‖ + ‖FL.g (x.1.1 i) 0‖ + ‖FL.g x₀ 0‖) := by
        have := norm_sub_le (FL.sol (x.1.1 i) (x.2.1 i)) (FL.sol x₀ 0)
        linarith [show (‖x.2.1 i‖ + ‖FL.g (x.1.1 i) 0‖) / FL.μ + ‖FL.g x₀ 0‖ / FL.μ =
          FL.μ⁻¹ * (‖x.2.1 i‖ + ‖FL.g (x.1.1 i) 0‖ + ‖FL.g x₀ 0‖) by ring]
      unfold diffR TbG aRef; linarith [Real.sqrt_nonneg (aL (x.1.1 i))]
    | inr j =>
      have d1 := FR.norm_sol_le (x.1.2 j) (x.2.2 j)
      have d2 := FR.norm_sol_le y₀ 0; simp only [norm_zero, zero_add] at d2
      have d3 : ‖FR.sol (x.1.2 j) (x.2.2 j) - FR.sol y₀ 0‖ ≤ FR.μ⁻¹ * (‖x.2.2 j‖ + ‖FR.g (x.1.2 j) 0‖ + ‖FR.g y₀ 0‖) := by
        have := norm_sub_le (FR.sol (x.1.2 j) (x.2.2 j)) (FR.sol y₀ 0)
        linarith [show (‖x.2.2 j‖ + ‖FR.g (x.1.2 j) 0‖) / FR.μ + ‖FR.g y₀ 0‖ / FR.μ =
          FR.μ⁻¹ * (‖x.2.2 j‖ + ‖FR.g (x.1.2 j) 0‖ + ‖FR.g y₀ 0‖) by ring]
      unfold diffR TbG aRef; linarith [Real.sqrt_nonneg (aR (x.1.2 j))]
  unfold Vw at h1 ⊢; linarith

/-- Joint measurability of the gradient `gΦ` follows from that of `Φ` (difference quotients along the
coordinate directions, then the orthonormal basis expansion). -/
lemma measurable_gΦ_of {α : Type*} [MeasurableSpace α] {o : α → Frozen.Obs Sp}
    (hm : Measurable fun p : α × Sp => (o p.1).Φ p.2) :
    Measurable fun p : α × Sp => (o p.1).gΦ p.2 := by
  set b := EuclideanSpace.basisFun ((ι ⊕ κ) × K) ℝ
  have hc : ∀ c, Measurable fun p : α × Sp => ⟪b c, (o p.1).gΦ p.2⟫ := by
    intro c
    have hlim : ∀ p : α × Sp, Filter.Tendsto
        (fun n : ℕ => ((n : ℝ) + 1) * ((o p.1).Φ (p.2 + ((n : ℝ) + 1)⁻¹ • b c) - (o p.1).Φ p.2))
        Filter.atTop (nhds ⟪b c, (o p.1).gΦ p.2⟫) := by
      intro p
      have h1 : HasDerivAt (fun t : ℝ => p.2 + t • b c) (b c) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (b c)).const_add p.2
      have h2 : HasDerivAt (fun t : ℝ => (o p.1).Φ (p.2 + t • b c)) ⟪(o p.1).gΦ p.2, b c⟫ 0 := by
        have h3 := ((o p.1).hΦ (p.2 + (0 : ℝ) • b c)).comp_hasDerivAt (0 : ℝ) h1
        rw [zero_smul, add_zero] at h3
        exact h3
      have hs := h2.tendsto_slope_zero
      have hseq : Filter.Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) Filter.atTop (nhdsWithin 0 {0}ᶜ) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, Filter.Eventually.of_forall fun n => ?_⟩
        · have h5 : Filter.Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) Filter.atTop (nhds 0) :=
            tendsto_one_div_add_atTop_nhds_zero_nat
          simpa [one_div] using h5
        · simp only [Set.mem_compl_iff, Set.mem_singleton_iff, inv_eq_zero]; positivity
      have h4 := hs.comp hseq
      rw [real_inner_comm]
      refine h4.congr fun n => ?_
      simp only [Function.comp_apply, zero_smul, add_zero, zero_add, smul_eq_mul, inv_inv]
    refine measurable_of_tendsto_metrizable (fun n => ?_) (tendsto_pi_nhds.2 hlim)
    have ha : Measurable fun p : α × Sp => (p.1, p.2 + ((n : ℝ) + 1)⁻¹ • b c) :=
      measurable_fst.prodMk (measurable_snd.add_const _)
    exact ((hm.comp ha).sub hm).const_mul _
  have e : (fun p : α × Sp => (o p.1).gΦ p.2) = fun p => ∑ c, ⟪b c, (o p.1).gΦ p.2⟫ • b c :=
    funext fun p => (b.sum_repr' _).symm
  rw [e]
  exact Finset.measurable_sum _ fun c _ => (hc c).smul_const _

/-- `Y(w, g) = (o w).Φ (X(w, g))` is in `L²(PA)` under `ObsNormA`, `RowMom`, and `Φ(0) ∈ L²(PW)`. -/
lemma memLp_Φ_annG [Nonempty ι]
    (F : IIDFam Q FL FR Λ N) {aL : ΞL → ℝ} {aR : ΞR → ℝ} (h : RowMom FL FR PL PR aL aR)
    {o : W → Frozen.Obs Sp} (ho : MeasObs o) {cζ : ℝ} (hcζ : 0 ≤ cζ) {q : ℕ}
    (hN : ObsNormA o Q aL aR cζ q) (h0 : MemLp (fun w => (o w).Φ 0) 2 (PW ι κ PL PR))
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    MemLp (fun p : W × (Fin (N + 1) → ℝ) => (o p.1).Φ ((F.m p.1).X (θs s p.2))) 2 (PA ι κ PL PR N) := by
  have sec : Measurable fun p : W × (Fin (N + 1) → ℝ) => (s, p) := measurable_prodMk_left
  have hYm : Measurable fun p : W × (Fin (N + 1) → ℝ) => (o p.1).Φ ((F.m p.1).X (θs s p.2)) :=
    (meas_ΦJ ho F).comp sec
  refine (memLp_two_iff_integrable_sq hYm.aestronglyMeasurable).2 ?_
  have h0sq : Integrable (fun p : W × (Fin (N + 1) → ℝ) => (o p.1).Φ 0 ^ 2) (PA ι κ PL PR N) :=
    h0.integrable_sq.comp_fst (gaussPi (N + 1))
  have hV := (V_ann PL PR F h (q + 1) hs).1
  have hdom : Integrable (fun p : W × (Fin (N + 1) → ℝ) =>
      2 * (o p.1).Φ 0 ^ 2 + 2 * cζ ^ 2 * Vw Q aL aR p.1 ((F.m p.1).X (θs s p.2)) ^ (2 * (q + 1)))
      (PA ι κ PL PR N) :=
    (h0sq.const_mul 2).add (hV.const_mul (2 * cζ ^ 2))
  refine hdom.mono' (hYm.pow_const 2).aestronglyMeasurable (Filter.Eventually.of_forall fun p => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  set x := (F.m p.1).X (θs s p.2)
  have hdiff : |(o p.1).Φ x - (o p.1).Φ 0| ≤ cζ * Vw Q aL aR p.1 x ^ (q + 1) := by
    have hgrad : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖(o p.1).gΦ (t • x)‖ ≤ cζ * Q.s⁻¹ * Vw Q aL aR p.1 x ^ q := by
      intro t ht
      have hs0 := Q.s_pos
      refine (hN.hg p.1 (t • x)).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      refine pow_le_pow_left₀ (zero_le_one.trans (one_le_Vw aL aR _ _)) ?_ q
      simp only [Vw, norm_smul, Real.norm_of_nonneg ht.1]
      have : t * ‖x‖ ≤ ‖x‖ := mul_le_of_le_one_left (norm_nonneg _) ht.2
      have := div_le_div_of_nonneg_right this Q.s_pos.le
      linarith
    have hftc : (o p.1).Φ x - (o p.1).Φ 0 = ∫ t in (0 : ℝ)..1, ⟪(o p.1).gΦ (t • x), x⟫ := by
      have hd : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
          HasDerivAt (fun u : ℝ => (o p.1).Φ (u • x)) ⟪(o p.1).gΦ (t • x), x⟫ t := fun t _ => by
        have h1 : HasDerivAt (fun u : ℝ => u • x) x t := by simpa using (hasDerivAt_id t).smul_const x
        have h2 := ((o p.1).hΦ (t • x)).comp_hasDerivAt t h1
        simpa [Function.comp_def, innerSL_apply_apply] using h2
      have hc : Continuous (fun t : ℝ => ⟪(o p.1).gΦ (t • x), x⟫) :=
        ((o p.1).hgΦ.continuous.comp (continuous_id.smul continuous_const)).inner continuous_const
      simpa using (intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable _ _)).symm
    rw [hftc]
    have h1 : |∫ t in (0 : ℝ)..1, ⟪(o p.1).gΦ (t • x), x⟫| ≤
        ∫ t in (0 : ℝ)..1, cζ * Q.s⁻¹ * Vw Q aL aR p.1 x ^ q * ‖x‖ := by
      refine (intervalIntegral.abs_integral_le_integral_abs zero_le_one).trans ?_
      have hc : Continuous (fun t : ℝ => |⟪(o p.1).gΦ (t • x), x⟫|) :=
        (((o p.1).hgΦ.continuous.comp (continuous_id.smul continuous_const)).inner continuous_const).abs
      refine intervalIntegral.integral_mono_on zero_le_one (hc.intervalIntegrable _ _)
        (continuous_const.intervalIntegrable _ _) fun t ht => ?_
      exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hgrad t ht) (norm_nonneg _))
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, one_mul] at h1
    refine h1.trans ?_
    have hVx : ‖x‖ / Q.s ≤ Vw Q aL aR p.1 x := by
      simp only [Vw]; linarith [Real.sqrt_nonneg (RS aL aR p.1)]
    calc cζ * Q.s⁻¹ * Vw Q aL aR p.1 x ^ q * ‖x‖
        = cζ * (Vw Q aL aR p.1 x ^ q * (‖x‖ / Q.s)) := by rw [div_eq_mul_inv]; ring
      _ ≤ cζ * (Vw Q aL aR p.1 x ^ q * Vw Q aL aR p.1 x) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hVx
            (pow_nonneg (zero_le_one.trans (one_le_Vw aL aR _ _)) _)) hcζ
      _ = cζ * Vw Q aL aR p.1 x ^ (q + 1) := by rw [pow_succ]
  have habs : |(o p.1).Φ x| ≤ |(o p.1).Φ 0| + cζ * Vw Q aL aR p.1 x ^ (q + 1) := by
    have := abs_sub_abs_le_abs_sub ((o p.1).Φ x) ((o p.1).Φ 0)
    linarith
  have hsq1 : (o p.1).Φ x ^ 2 ≤ (|(o p.1).Φ 0| + cζ * Vw Q aL aR p.1 x ^ (q + 1)) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) habs 2
  have hsq2 : (|(o p.1).Φ 0| + cζ * Vw Q aL aR p.1 x ^ (q + 1)) ^ 2 ≤
      2 * (o p.1).Φ 0 ^ 2 + 2 * cζ ^ 2 * Vw Q aL aR p.1 x ^ (2 * (q + 1)) := by
    have hpow : (cζ * Vw Q aL aR p.1 x ^ (q + 1)) ^ 2 = cζ ^ 2 * Vw Q aL aR p.1 x ^ (2 * (q + 1)) := by
      rw [mul_pow, ← pow_mul, mul_comm (q + 1) 2]
    nlinarith [sq_nonneg (|(o p.1).Φ 0| - cζ * Vw Q aL aR p.1 x ^ (q + 1)), sq_abs ((o p.1).Φ 0), hpow]
  exact hsq1.trans hsq2

lemma continuous_TbG (FL : RowSide ΞL K) (FR : RowSide ΞR K) {aL : ΞL → ℝ} {aR : ΞR → ℝ}
    (hL : Continuous aL) (hR : Continuous aR) (x₀ : ΞL) (y₀ : ΞR) (r : ι ⊕ κ) :
    Continuous (TbG (ι := ι) (κ := κ) FL FR aL aR x₀ y₀ r) := by
  cases r with
  | inl i =>
    have a1 : Continuous fun x : W × Zs => x.1.1 i := (continuous_apply i).comp (continuous_fst.comp continuous_fst)
    have a2 : Continuous fun x : W × Zs => x.2.1 i := (continuous_apply i).comp (continuous_fst.comp continuous_snd)
    have a3 : Continuous fun x : W × Zs => ‖FL.g (x.1.1 i) 0‖ := (FL.hcont.comp (a1.prodMk continuous_const)).norm
    have a4 : Continuous fun x : W × Zs => Real.sqrt (aL (x.1.1 i)) := (hL.comp a1).sqrt
    show Continuous fun x : W × Zs => FL.μ⁻¹ * (‖x.2.1 i‖ + ‖FL.g (x.1.1 i) 0‖ + ‖FL.g x₀ 0‖) +
      Real.sqrt (aL (x.1.1 i)) + Real.sqrt (aL x₀)
    exact ((continuous_const.mul ((a2.norm.add a3).add continuous_const)).add a4).add continuous_const
  | inr j =>
    have a1 : Continuous fun x : W × Zs => x.1.2 j := (continuous_apply j).comp (continuous_snd.comp continuous_fst)
    have a2 : Continuous fun x : W × Zs => x.2.2 j := (continuous_apply j).comp (continuous_snd.comp continuous_snd)
    have a3 : Continuous fun x : W × Zs => ‖FR.g (x.1.2 j) 0‖ := (FR.hcont.comp (a1.prodMk continuous_const)).norm
    have a4 : Continuous fun x : W × Zs => Real.sqrt (aR (x.1.2 j)) := (hR.comp a1).sqrt
    show Continuous fun x : W × Zs => FR.μ⁻¹ * (‖x.2.2 j‖ + ‖FR.g (x.1.2 j) 0‖ + ‖FR.g y₀ 0‖) +
      Real.sqrt (aR (x.1.2 j)) + Real.sqrt (aR y₀)
    exact ((continuous_const.mul ((a2.norm.add a3).add continuous_const)).add a4).add continuous_const

/-- Constant `V0BG` for `var0_le_block`: `Var_w(E_g ζ_w(x_0)) ≤ V0BG / n`. -/
noncomputable def V0BG (F : IIDFam Q FL FR Λ N) (aL : ΞL → ℝ) (aR : ΞR → ℝ)
    (cζ : ℝ) (q : ℕ) (x₀ : ΞL) (y₀ : ΞR) : ℝ :=
  let Mb := MV PL PR F aL aR (2 * q)
  let Mi := MiBG PL PR F aL aR x₀ y₀ q
  let Z := 2 ^ (4 * q - 1) * (Mb + 2 * Mi)
  4 * Mi * cζ ^ 2 * Mb + (1 + Q.α⁻¹) * cζ ^ 2 * (16 * Mi * Z + 8 * Z)

lemma V0BG_nonneg (F : IIDFam Q FL FR Λ N) {aL : ΞL → ℝ} {aR : ΞR → ℝ} (h : RowMom FL FR PL PR aL aR)
    (cζ : ℝ) (q : ℕ) (x₀ : ΞL) (y₀ : ΞR) : 0 ≤ V0BG PL PR F aL aR cζ q x₀ y₀ := by
  have hMb := MV_nonneg' PL PR F h (2 * q)
  have hMi := MiBG_nonneg PL PR F aL aR x₀ y₀ q
  have hα := Q.hα
  unfold V0BG; positivity

/-- **Block Efron–Stein at `s = 0` for general block-definite objectives**:
for arbitrary row-input laws satisfying `RowMom` (no Poincaré inequality and no `RowC1`),
and any observable satisfying `ObsNormA` and `ObsBD`,
`Var_w(E_g ζ_w(x_0)) ≤ V0BG / n`. -/
theorem var0_le_block [Nonempty ι] [Nonempty κ] (F : IIDFam Q FL FR Λ N)
    {aL : ΞL → ℝ} {aR : ΞR → ℝ} (h : RowMom FL FR PL PR aL aR)
    {o : W → Frozen.Obs Sp} (ho : MeasObs o) {cζ : ℝ} (hcζ : 0 ≤ cζ) {q : ℕ} {x₀ : ΞL} {y₀ : ΞR}
    (hN : ObsNormA o Q aL aR cζ q) (hB : ObsBD o Q aL aR cζ q x₀ y₀)
    (h0 : MemLp (fun w => (o w).Φ 0) 2 (PW ι κ PL PR)) :
    variance (fun w : W => ∫ g, (o w).Φ ((F.m w).X (θs 0 g)) ∂(gaussPi (N + 1))) (PW ι κ PL PR) ≤
      V0BG PL PR F aL aR cζ q x₀ y₀ / nR := by
  have hn := nR_pos Q
  set γ := gaussPi (N + 1)
  set μW := PW ι κ PL PR
  set μN := piNG Q F
  set μB := μW.prod μN
  set Xf : W × Zs → Sp := fun x => XtG FL FR x.1 x.2
  have hXc : Continuous Xf := continuous_XtG FL FR
  have hΦm : Measurable fun x : W × Zs => (o x.1).Φ (Xf x) := ho.mΦ.comp (measurable_fst.prodMk hXc.measurable)
  have hgm : ∀ r : ι ⊕ κ, Measurable fun x : W × Zs => ‖rowL r ((o x.1).gΦ (Xf x))‖ ^ 2 := fun r =>
    ((rowL r).continuous.measurable.comp ((measurable_gΦ_of ho.mΦ).comp
      (measurable_fst.prodMk hXc.measurable))).norm.pow_const 2
  set μ0 : W → ℝ := fun w => ∫ g, (o w).Φ ((F.m w).X (θs 0 g)) ∂γ
  have hμ0_eq : ∀ w, μ0 w = ∫ z, (o w).Φ (XtG FL FR w z) ∂μN := fun w =>
    integral_X0_eq_G F w (continuous_iff_continuousAt.2 fun z => ((o w).hΦ z).continuousAt)
  have hYLp := memLp_Φ_annG PL PR F h ho hcζ hN h0 ⟨le_rfl, zero_le_one⟩
  have hμ0L2 : MemLp μ0 2 μW := by
    have hsw : MemLp (fun p : (Fin (N + 1) → ℝ) × W => (o p.2).Φ ((F.m p.2).X (θs 0 p.1))) 2 (γ.prod μW) :=
      hYLp.comp_measurePreserving Measure.measurePreserving_swap
    exact (ES.memLp_integral_fst hsw).1
  set U : W × Zs → ℝ := fun x => Vw Q aL aR x.1 (Xf x)
  have hU1 : ∀ x, 1 ≤ U x := fun x => one_le_Vw aL aR x.1 (Xf x)
  have hUm : Measurable U := by
    unfold U Vw
    exact ((continuous_const.add (hXc.norm.div_const _)).add (((cont_RS h.cL h.cR).comp continuous_fst).sqrt)).measurable
  set Mb := MV PL PR F aL aR (2 * q)
  set Mi := MiBG PL PR F aL aR x₀ y₀ q
  set Z := 2 ^ (4 * q - 1) * (Mb + 2 * Mi)
  have hMb0 : 0 ≤ Mb := MV_nonneg' PL PR F h (2 * q)
  have hMi0 : 0 ≤ Mi := MiBG_nonneg PL PR F aL aR x₀ y₀ q
  have hZ0 : 0 ≤ Z := by positivity
  have hU4 : ∫⁻ x, ENNReal.ofReal (U x ^ (4 * q)) ∂μB ≤ ENNReal.ofReal Mb := lint_Vw_XtG PL PR F h q
  have hTm : ∀ r, ∫⁻ x, ENNReal.ofReal ((1 + TbG FL FR aL aR x₀ y₀ r x) ^ (4 * q + 8)) ∂μB ≤
      ENNReal.ofReal Mi := fun r => by
    have h1 := lint_TbG_le PL PR F h x₀ y₀ q r (hf := fun _ => 1) measurable_const
      (φ := fun t => (1 + t) ^ (4 * q + 8)) (by fun_prop) (fun _ _ => le_rfl)
    simpa [one_mul, lintegral_const, measure_univ] using h1
  -- Step A: `∫⁻ x, U(updBG_r x)^{4q} ∂μB ≤ 2^{4q} * (Mb + Mi)`
  have hUr4 : ∀ r, ∫⁻ x, ENNReal.ofReal (U (updBG x₀ y₀ r x) ^ (4 * q)) ∂μB ≤
      ENNReal.ofReal (2 ^ (4 * q) * (Mb + Mi)) := fun r => by
    have hpt : ∀ x, U (updBG x₀ y₀ r x) ^ (4 * q) ≤
        2 ^ (4 * q) * (U x ^ (4 * q) + (1 + TbG FL FR aL aR x₀ y₀ r x) ^ (4 * q + 8)) := fun x => by
      have e1 : U (updBG x₀ y₀ r x) =
          Vw Q aL aR (updW x₀ y₀ r x.1) (XtG FL FR (updW x₀ y₀ r x.1) (updZ r x.2)) := rfl
      have e2 : U x = Vw Q aL aR x.1 (XtG FL FR x.1 x.2) := rfl
      rw [e1, e2]
      have h1 := Vw_upd_le (Q := Q) FL FR h.posL h.posR x₀ y₀ r x
      have hT0 := TbG_nonneg FL FR aL aR x₀ y₀ r x
      have hA : 0 ≤ Vw Q aL aR (updW x₀ y₀ r x.1) (XtG FL FR (updW x₀ y₀ r x.1) (updZ r x.2)) :=
        zero_le_one.trans (one_le_Vw aL aR _ _)
      have hB0 : 0 ≤ Vw Q aL aR x.1 (XtG FL FR x.1 x.2) := zero_le_one.trans (one_le_Vw aL aR _ _)
      have h2 := (pow_le_pow_left₀ hA h1 (4 * q)).trans (add_pow_even_le hB0 hT0 (4 * q))
      have h3 : TbG FL FR aL aR x₀ y₀ r x ^ (4 * q) ≤ (1 + TbG FL FR aL aR x₀ y₀ r x) ^ (4 * q + 8) :=
        (pow_le_pow_left₀ hT0 (by linarith) _).trans (pow_le_pow_right₀ (by linarith) (by omega))
      exact h2.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl h3) (by positivity))
    refine (lintegral_mono fun x => ENNReal.ofReal_le_ofReal (hpt x)).trans ?_
    have hTbm : Measurable fun x : W × Zs => TbG FL FR aL aR x₀ y₀ r x :=
      (continuous_TbG FL FR h.cL h.cR x₀ y₀ r).measurable
    have e : ∀ x, ENNReal.ofReal (2 ^ (4 * q) * (U x ^ (4 * q) + (1 + TbG FL FR aL aR x₀ y₀ r x) ^ (4 * q + 8))) =
        ENNReal.ofReal (2 ^ (4 * q)) * (ENNReal.ofReal (U x ^ (4 * q)) +
          ENNReal.ofReal ((1 + TbG FL FR aL aR x₀ y₀ r x) ^ (4 * q + 8))) := fun x => by
      have := hU1 x; have := TbG_nonneg FL FR aL aR x₀ y₀ r x
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_add (by positivity) (by positivity)]
    simp_rw [e]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_add_left ((hUm.pow_const _).ennreal_ofReal),
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_add hMb0 hMi0]
    gcongr
    exact hTm r
  -- Step B: `Bt a r x := (cζ / nR * (U (updBG_r x) * (1 + TbG_r x))^q)^2 * (1 + TbG_r x)^a ≤ (cζ/n)^2 * Z`
  have hBt : ∀ (a : ℕ), a ≤ 4 → ∀ r,
      ∫⁻ x, ENNReal.ofReal ((cζ / nR * (U (updBG x₀ y₀ r x) * (1 + TbG FL FR aL aR x₀ y₀ r x)) ^ q) ^ 2 *
        (1 + TbG FL FR aL aR x₀ y₀ r x) ^ a) ∂μB ≤ ENNReal.ofReal ((cζ / nR) ^ 2 * Z) := by
    intro a ha r
    have hpt : ∀ x, (cζ / nR * (U (updBG x₀ y₀ r x) * (1 + TbG FL FR aL aR x₀ y₀ r x)) ^ q) ^ 2 *
        (1 + TbG FL FR aL aR x₀ y₀ r x) ^ a ≤
        (cζ / nR) ^ 2 / 2 * (U (updBG x₀ y₀ r x) ^ (4 * q) +
          2 ^ (4 * q) * (1 + TbG FL FR aL aR x₀ y₀ r x) ^ (4 * q + 8)) := fun x => by
      set u := U (updBG x₀ y₀ r x)
      set t := TbG FL FR aL aR x₀ y₀ r x
      have hu1 : 1 ≤ u := hU1 _
      have ht0 : 0 ≤ t := TbG_nonneg FL FR aL aR x₀ y₀ r x
      have h1 : (1 + t) ^ a ≤ (1 + t) ^ 4 := pow_le_pow_right₀ (by linarith) ha
      have h2 : (1 + t) ^ (2 * q) * (1 + t) ^ a ≤ (1 + t) ^ (2 * q + 4) := by
        rw [pow_add]; exact mul_le_mul_of_nonneg_left h1 (by positivity)
      set Y := 2 ^ (2 * q) * (1 + t) ^ (2 * q + 4)
      have hY2 : Y ^ 2 = 2 ^ (4 * q) * (1 + t) ^ (4 * q + 8) := by
        simp only [Y, mul_pow, ← pow_mul]; congr 1
        · rw [show 2 * q * 2 = 4 * q by ring]
        · congr 1; ring
      have hY1 : (1 + t) ^ (2 * q) * (1 + t) ^ a ≤ Y :=
        h2.trans (le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num)))
      have hamgm : u ^ (2 * q) * Y ≤ (u ^ (4 * q) + Y ^ 2) / 2 := by
        have hu2 : (u ^ (2 * q)) ^ 2 = u ^ (4 * q) := by rw [← pow_mul]; ring_nf
        nlinarith [sq_nonneg (u ^ (2 * q) - Y)]
      have e : (cζ / nR * (u * (1 + t)) ^ q) ^ 2 * (1 + t) ^ a =
          (cζ / nR) ^ 2 * (u ^ (2 * q) * ((1 + t) ^ (2 * q) * (1 + t) ^ a)) := by
        rw [mul_pow, mul_pow, mul_pow, ← pow_mul, ← pow_mul]; ring
      rw [e]
      have hmul := mul_le_mul_of_nonneg_left
        ((mul_le_mul_of_nonneg_left hY1 (pow_nonneg (zero_le_one.trans hu1) (2 * q))).trans hamgm)
        (sq_nonneg (cζ / nR))
      rw [hY2] at hmul
      refine hmul.trans (le_of_eq ?_); ring
    refine (lintegral_mono fun x => ENNReal.ofReal_le_ofReal (hpt x)).trans ?_
    have e : ∀ x, ENNReal.ofReal ((cζ / nR) ^ 2 / 2 * (U (updBG x₀ y₀ r x) ^ (4 * q) +
          2 ^ (4 * q) * (1 + TbG FL FR aL aR x₀ y₀ r x) ^ (4 * q + 8))) =
        ENNReal.ofReal ((cζ / nR) ^ 2 / 2) * (ENNReal.ofReal (U (updBG x₀ y₀ r x) ^ (4 * q)) +
          ENNReal.ofReal (2 ^ (4 * q)) * ENNReal.ofReal ((1 + TbG FL FR aL aR x₀ y₀ r x) ^ (4 * q + 8))) := fun x => by
      have := hU1 (updBG x₀ y₀ r x); have := TbG_nonneg FL FR aL aR x₀ y₀ r x
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_add (by positivity) (by positivity),
        ENNReal.ofReal_mul (by positivity)]
    simp_rw [e]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_add_left (f := fun x => ENNReal.ofReal (U (updBG x₀ y₀ r x) ^ (4 * q)))
        (((hUm.comp (measurable_updBG x₀ y₀ r)).pow_const _).ennreal_ofReal),
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have h1 := hUr4 r
    have h2 := hTm r
    calc ENNReal.ofReal ((cζ / nR) ^ 2 / 2) * (∫⁻ x, ENNReal.ofReal (U (updBG x₀ y₀ r x) ^ (4 * q)) ∂μB +
            ENNReal.ofReal (2 ^ (4 * q)) * ∫⁻ x, ENNReal.ofReal ((1 + TbG FL FR aL aR x₀ y₀ r x) ^ (4 * q + 8)) ∂μB)
        ≤ ENNReal.ofReal ((cζ / nR) ^ 2 / 2) * (ENNReal.ofReal (2 ^ (4 * q) * (Mb + Mi)) +
            ENNReal.ofReal (2 ^ (4 * q)) * ENNReal.ofReal Mi) := by gcongr
      _ = ENNReal.ofReal ((cζ / nR) ^ 2 / 2 * (2 ^ (4 * q) * (Mb + 2 * Mi))) := by
            rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity),
              ← ENNReal.ofReal_mul (by positivity)]
            congr 1; ring
      _ ≤ ENNReal.ofReal ((cζ / nR) ^ 2 * Z) := by
            refine ENNReal.ofReal_le_ofReal ?_
            have hpow : (2 : ℝ) ^ (4 * q) / 2 ≤ 2 ^ (4 * q - 1) := by
              rcases q with _ | q'
              · norm_num
              · have e : (2 : ℝ) ^ (4 * (q' + 1)) = 2 ^ (4 * (q' + 1) - 1) * 2 := by
                  rw [← pow_succ]; congr 1
                rw [e, mul_div_assoc, div_self two_ne_zero, mul_one]
            have h0 : 0 ≤ (cζ / nR) ^ 2 * (Mb + 2 * Mi) := by positivity
            have : (cζ / nR) ^ 2 / 2 * (2 ^ (4 * q) * (Mb + 2 * Mi)) =
                (2 ^ (4 * q) / 2) * ((cζ / nR) ^ 2 * (Mb + 2 * Mi)) := by ring
            rw [this]
            calc _ ≤ 2 ^ (4 * q - 1) * ((cζ / nR) ^ 2 * (Mb + 2 * Mi)) := mul_le_mul_of_nonneg_right hpow h0
              _ = (cζ / nR) ^ 2 * Z := by simp only [Z]; ring
  -- Step C: sum of gradient row norms
  set Gr : ι ⊕ κ → ℝ≥0∞ := fun r => ∫⁻ x, ENNReal.ofReal (‖rowL r ((o x.1).gΦ (Xf x))‖ ^ 2) ∂μB
  have hGsum : ∑ r, Gr r ≤ ENNReal.ofReal (cζ ^ 2 / nR * Mb) := by
    simp only [Gr]
    rw [← lintegral_finsetSum _ fun r _ => (hgm r).ennreal_ofReal]
    have hpt : ∀ x, ∑ r, ENNReal.ofReal (‖rowL r ((o x.1).gΦ (Xf x))‖ ^ 2) ≤
        ENNReal.ofReal (cζ ^ 2 / nR * U x ^ (4 * q)) := fun x => by
      rw [← ENNReal.ofReal_sum_of_nonneg fun r _ => sq_nonneg _]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [sum_norm_rowL_sq]
      have hg := pow_le_pow_left₀ (norm_nonneg _) (hN.hg x.1 (Xf x)) 2
      have e : (cζ * Q.s⁻¹ * U x ^ q) ^ 2 = cζ ^ 2 / nR * U x ^ (2 * q) := by
        rw [mul_pow, mul_pow, inv_pow, Q.s_sq, ← pow_mul, mul_comm q 2]; ring
      rw [e] at hg
      exact hg.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (hU1 x) (by omega)) (by positivity))
    refine (lintegral_mono hpt).trans ?_
    simp_rw [ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ cζ ^ 2 / nR)]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    gcongr
  have hGfin : ∀ r, Gr r ≠ ⊤ := fun r =>
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top ((Finset.single_le_sum (fun _ _ => bot_le) (Finset.mem_univ r)).trans hGsum)
  -- Step D: per-row bound on `∫⁻ x, ((o w).Φ (Xf x) − (o w^{(r)}).Φ (Xf x^{(r)}))² ∂μB`
  set ρ : ι ⊕ κ → ℝ := fun r =>
    2 * (2 * (Gr r).toReal + 8 * ((cζ / nR) ^ 2 * Z)) * Mi + 8 * ((cζ / nR) ^ 2 * Z)
  have hL : ∀ r, ∫⁻ x, ENNReal.ofReal (((o x.1).Φ (Xf x) - (o (updBG x₀ y₀ r x).1).Φ (Xf (updBG x₀ y₀ r x))) ^ 2) ∂μB ≤
      ENNReal.ofReal (ρ r) := fun r => by
    have hfac : ∫⁻ x, ENNReal.ofReal (‖rowL r ((o (updBG x₀ y₀ r x).1).gΦ (Xf (updBG x₀ y₀ r x)))‖ ^ 2) *
          ENNReal.ofReal (TbG FL FR aL aR x₀ y₀ r x ^ 2) ∂μB ≤
        (∫⁻ x, ENNReal.ofReal (‖rowL r ((o (updBG x₀ y₀ r x).1).gΦ (Xf (updBG x₀ y₀ r x)))‖ ^ 2) ∂μB) *
          ENNReal.ofReal Mi :=
      lint_TbG_le PL PR F h x₀ y₀ q r (hf := fun y => ENNReal.ofReal (‖rowL r ((o y.1).gΦ (Xf y))‖ ^ 2))
        (φ := fun t => t ^ 2) (hgm r).ennreal_ofReal (continuous_pow 2) fun t ht =>
          (pow_le_pow_left₀ ht (by linarith) 2).trans (pow_le_pow_right₀ (by linarith) (by omega))
    have hAp : ∫⁻ x, ENNReal.ofReal (‖rowL r ((o (updBG x₀ y₀ r x).1).gΦ (Xf (updBG x₀ y₀ r x)))‖ ^ 2) ∂μB ≤
        ENNReal.ofReal 2 * Gr r + ENNReal.ofReal (8 * ((cζ / nR) ^ 2 * Z)) := by
      refine (lintegral_mono fun x => ENNReal.ofReal_le_ofReal (block_diff_sq FL FR h.posL h.posR hcζ hN hB r x).2).trans ?_
      have e : ∀ x, ENNReal.ofReal (2 * ‖rowL r ((o x.1).gΦ (Xf x))‖ ^ 2 +
            8 * (cζ / nR * (U (updBG x₀ y₀ r x) * (1 + TbG FL FR aL aR x₀ y₀ r x)) ^ q) ^ 2 *
              (1 + TbG FL FR aL aR x₀ y₀ r x) ^ 2) =
          ENNReal.ofReal 2 * ENNReal.ofReal (‖rowL r ((o x.1).gΦ (Xf x))‖ ^ 2) +
            ENNReal.ofReal 8 * ENNReal.ofReal ((cζ / nR * (U (updBG x₀ y₀ r x) *
              (1 + TbG FL FR aL aR x₀ y₀ r x)) ^ q) ^ 2 * (1 + TbG FL FR aL aR x₀ y₀ r x) ^ 2) := fun x => by
        rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul zero_le_two,
          mul_assoc 8, ENNReal.ofReal_mul (by norm_num)]
      refine (le_of_eq (lintegral_congr fun x => e x)).trans ?_
      rw [lintegral_add_left (((hgm r).ennreal_ofReal).const_mul _),
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      have h2 := hBt 2 (by norm_num) r
      rw [ENNReal.ofReal_mul (by norm_num)]
      gcongr
    refine (lintegral_mono fun x => ENNReal.ofReal_le_ofReal (block_diff_sq FL FR h.posL h.posR hcζ hN hB r x).1).trans ?_
    have e : ∀ x, ENNReal.ofReal (2 * ‖rowL r ((o (updBG x₀ y₀ r x).1).gΦ (Xf (updBG x₀ y₀ r x)))‖ ^ 2 *
            TbG FL FR aL aR x₀ y₀ r x ^ 2 +
          8 * (cζ / nR * (U (updBG x₀ y₀ r x) * (1 + TbG FL FR aL aR x₀ y₀ r x)) ^ q) ^ 2 *
            (1 + TbG FL FR aL aR x₀ y₀ r x) ^ 4) =
        ENNReal.ofReal 2 * (ENNReal.ofReal (‖rowL r ((o (updBG x₀ y₀ r x).1).gΦ (Xf (updBG x₀ y₀ r x)))‖ ^ 2) *
            ENNReal.ofReal (TbG FL FR aL aR x₀ y₀ r x ^ 2)) +
          ENNReal.ofReal 8 * ENNReal.ofReal ((cζ / nR * (U (updBG x₀ y₀ r x) *
            (1 + TbG FL FR aL aR x₀ y₀ r x)) ^ q) ^ 2 * (1 + TbG FL FR aL aR x₀ y₀ r x) ^ 4) := fun x => by
      rw [ENNReal.ofReal_add (by positivity) (by positivity), mul_assoc 2, ENNReal.ofReal_mul zero_le_two,
        ENNReal.ofReal_mul (sq_nonneg _), mul_assoc 8, ENNReal.ofReal_mul (by norm_num)]
    refine (le_of_eq (lintegral_congr fun x => e x)).trans ?_
    have hTbm : Measurable fun x : W × Zs => TbG FL FR aL aR x₀ y₀ r x :=
      (continuous_TbG FL FR h.cL h.cR x₀ y₀ r).measurable
    rw [lintegral_add_left (f := fun x => ENNReal.ofReal 2 *
          (ENNReal.ofReal (‖rowL r ((o (updBG x₀ y₀ r x).1).gΦ (Xf (updBG x₀ y₀ r x)))‖ ^ 2) *
            ENNReal.ofReal (TbG FL FR aL aR x₀ y₀ r x ^ 2)))
        ((((hgm r).comp (measurable_updBG x₀ y₀ r)).ennreal_ofReal.mul
        ((hTbm.pow_const 2).ennreal_ofReal)).const_mul _),
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have h4 := hBt 4 le_rfl r
    calc ENNReal.ofReal 2 * ∫⁻ x, ENNReal.ofReal (‖rowL r ((o (updBG x₀ y₀ r x).1).gΦ (Xf (updBG x₀ y₀ r x)))‖ ^ 2) *
            ENNReal.ofReal (TbG FL FR aL aR x₀ y₀ r x ^ 2) ∂μB +
          ENNReal.ofReal 8 * ∫⁻ x, ENNReal.ofReal ((cζ / nR * (U (updBG x₀ y₀ r x) *
            (1 + TbG FL FR aL aR x₀ y₀ r x)) ^ q) ^ 2 * (1 + TbG FL FR aL aR x₀ y₀ r x) ^ 4) ∂μB
        ≤ ENNReal.ofReal 2 * ((ENNReal.ofReal 2 * Gr r + ENNReal.ofReal (8 * ((cζ / nR) ^ 2 * Z))) * ENNReal.ofReal Mi) +
          ENNReal.ofReal 8 * ENNReal.ofReal ((cζ / nR) ^ 2 * Z) := by
            gcongr; exact hfac.trans (mul_le_mul_left hAp _)
      _ = ENNReal.ofReal (ρ r) := by
            rw [← ENNReal.ofReal_toReal (hGfin r), ← ENNReal.ofReal_mul zero_le_two,
              ← ENNReal.ofReal_add (by positivity) (by positivity),
              ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul zero_le_two,
              ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by positivity) (by positivity)]
            congr 1; simp only [ρ]; ring
  -- Step E: Efron–Stein with `cB r w = ∫ z, (o (updW r w)).Φ (XtG (updW r w) (updZ r z)) ∂μN`
  set cB : ι ⊕ κ → W → ℝ := fun r w => ∫ z, (o (updW x₀ y₀ r w)).Φ (XtG FL FR (updW x₀ y₀ r w) (updZ r z)) ∂μN
  have hDr : ∀ r, Integrable (fun w => (μ0 w - cB r w) ^ 2) μW ∧
      ∫ w, (μ0 w - cB r w) ^ 2 ∂μW ≤ ρ r := fun r => by
    have hD2 : ∫⁻ w, ENNReal.ofReal ((μ0 w - cB r w) ^ 2) ∂μW ≤ ENNReal.ofReal (ρ r) := by
      have hfin : ∫⁻ x, ENNReal.ofReal (((o x.1).Φ (Xf x) - (o (updBG x₀ y₀ r x).1).Φ (Xf (updBG x₀ y₀ r x))) ^ 2) ∂μB < ⊤ :=
        lt_of_le_of_lt (hL r) ENNReal.ofReal_lt_top
      have hD_m : Measurable fun x : W × Zs => (o x.1).Φ (Xf x) - (o (updBG x₀ y₀ r x).1).Φ (Xf (updBG x₀ y₀ r x)) :=
        hΦm.sub (hΦm.comp (measurable_updBG x₀ y₀ r))
      have hD_L2 : MemLp (fun x : W × Zs => (o x.1).Φ (Xf x) - (o (updBG x₀ y₀ r x).1).Φ (Xf (updBG x₀ y₀ r x))) 2 μB := by
        refine (memLp_two_iff_integrable_sq hD_m.aestronglyMeasurable).2 ⟨(hD_m.pow_const 2).aestronglyMeasurable, ?_⟩
        rw [HasFiniteIntegral]
        refine lt_of_le_of_lt (lintegral_mono fun x => ?_) hfin
        rw [Real.eNorm_eq_ofReal (sq_nonneg _)]
      have hD_int := hD_L2.integrable one_le_two
      have hμ0_ae : ∀ᵐ w ∂μW, Integrable (fun z => (o w).Φ (XtG FL FR w z)) μN := by
        refine Filter.Eventually.of_forall fun w => ?_
        have hΦc : Continuous (o w).Φ := continuous_iff_continuousAt.2 fun z => ((o w).hΦ z).continuousAt
        have hIg : Integrable (fun g => (o w).Φ ((F.m w).X (θs 0 g))) γ :=
          (memLp_of_pg (hΦc.comp (continuous_X_s (m := F.m w) 0))
            ((F.m w).pg_comp_X (Real.sqrt 0) (Real.sqrt (1 - 0)) (o w).p0)).integrable one_le_two
        have hcomp : Continuous fun y : Sp => (o w).Φ (XtG FL FR w (decG y)) := by
          have a1 : Continuous fun y : Sp => (w, decG y) := continuous_const.prodMk continuous_decG
          have a2 := (continuous_XtG FL FR).comp a1
          exact hΦc.comp a2
        have hcov : noiseCov (F.m w).nv = bd (ι := ι) (κ := κ) F.C₀.QR (Q.α • F.C₀.QL) := noiseCov_full F w
        have hmap1 : γ.map (noiseMap (F.m w).nv) =
            multivariateGaussian 0 (bd (ι := ι) (κ := κ) F.C₀.QR (Q.α • F.C₀.QL)) := by
          rw [map_noise, hcov]
        have hmap2 : μN.map MSR.asm = multivariateGaussian 0 (bd (ι := ι) (κ := κ) F.C₀.QR (Q.α • F.C₀.QL)) :=
          MSR.map_asm (posSemidef_QR F) (posSemidef_αQL F)
        have hIg' : Integrable (fun g => (fun y : Sp => (o w).Φ (XtG FL FR w (decG y)))
            (noiseMap (F.m w).nv g)) γ := by
          refine hIg.congr (Filter.Eventually.of_forall fun g => ?_)
          show (o w).Φ ((F.m w).X (θs 0 g)) = (o w).Φ (XtG FL FR w (decG (noiseMap (F.m w).nv g)))
          rw [X0_eq_XtG F w g]
        have h1 : Integrable (fun y : Sp => (o w).Φ (XtG FL FR w (decG y))) (γ.map (noiseMap (F.m w).nv)) :=
          (integrable_map_measure hcomp.aestronglyMeasurable (continuous_noiseMap _).measurable.aemeasurable).2 hIg'
        rw [hmap1, ← hmap2] at h1
        have h2 := (integrable_map_measure hcomp.aestronglyMeasurable MSR.continuous_asm.measurable.aemeasurable).1 h1
        refine h2.congr (Filter.Eventually.of_forall fun z => ?_)
        show (o w).Φ (XtG FL FR w (decG (MSR.asm z))) = _
        rw [decG_asm]
      have hpt_ae : ∀ᵐ w ∂μW, ENNReal.ofReal ((μ0 w - cB r w) ^ 2) ≤
          ∫⁻ z, ENNReal.ofReal (((o w).Φ (XtG FL FR w z) -
            (o (updW x₀ y₀ r w)).Φ (XtG FL FR (updW x₀ y₀ r w) (updZ r z))) ^ 2) ∂μN := by
        filter_upwards [hμ0_ae, (integrable_prod_iff hD_int.aestronglyMeasurable).1 hD_int |>.1] with w hw1 hwd
        have hw2 : Integrable (fun z => (o (updW x₀ y₀ r w)).Φ (XtG FL FR (updW x₀ y₀ r w) (updZ r z))) μN := by
          refine (hw1.sub hwd).congr (Filter.Eventually.of_forall fun z => ?_)
          show (o w).Φ (XtG FL FR w z) - ((o w).Φ (XtG FL FR w z) -
            (o (updW x₀ y₀ r w)).Φ (XtG FL FR (updW x₀ y₀ r w) (updZ r z))) = _
          ring
        have e : μ0 w - cB r w = ∫ z, ((o w).Φ (XtG FL FR w z) -
            (o (updW x₀ y₀ r w)).Φ (XtG FL FR (updW x₀ y₀ r w) (updZ r z))) ∂μN := by
          rw [hμ0_eq w]; exact (integral_sub hw1 hw2).symm
        have hsq : ‖∫ z, ((o w).Φ (XtG FL FR w z) -
            (o (updW x₀ y₀ r w)).Φ (XtG FL FR (updW x₀ y₀ r w) (updZ r z))) ∂μN‖ₑ ^ 2 ≤
            ∫⁻ z, ‖(o w).Φ (XtG FL FR w z) -
              (o (updW x₀ y₀ r w)).Φ (XtG FL FR (updW x₀ y₀ r w) (updZ r z))‖ₑ ^ 2 ∂μN :=
          sq_int_le μN hwd.aestronglyMeasurable
        rw [← e, Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs] at hsq
        refine hsq.trans (lintegral_mono fun z => ?_)
        rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
      calc ∫⁻ w, ENNReal.ofReal ((μ0 w - cB r w) ^ 2) ∂μW
          ≤ ∫⁻ w, ∫⁻ z, ENNReal.ofReal (((o w).Φ (XtG FL FR w z) -
              (o (updW x₀ y₀ r w)).Φ (XtG FL FR (updW x₀ y₀ r w) (updZ r z))) ^ 2) ∂μN ∂μW :=
            lintegral_mono_ae hpt_ae
        _ = ∫⁻ x, ENNReal.ofReal (((o x.1).Φ (Xf x) -
              (o (updBG x₀ y₀ r x).1).Φ (Xf (updBG x₀ y₀ r x))) ^ 2) ∂μB :=
            (lintegral_prod _ ((hD_m.pow_const 2).ennreal_ofReal).aemeasurable).symm
        _ ≤ ENNReal.ofReal (ρ r) := hL r
    have hcm : Measurable (cB r) :=
      ((hΦm.comp (measurable_updBG x₀ y₀ r)).stronglyMeasurable.integral_prod_right').measurable
    have hμ0m : Measurable μ0 :=
      ((ho.mΦ.comp (measurable_fst.prodMk (cont_XS F 0).measurable)).stronglyMeasurable.integral_prod_right').measurable
    have hρ0 : 0 ≤ ρ r := by
      have : 0 ≤ (Gr r).toReal := ENNReal.toReal_nonneg
      positivity
    have hi : Integrable (fun w => (μ0 w - cB r w) ^ 2) μW := by
      refine ⟨((hμ0m.sub hcm).pow_const 2).aestronglyMeasurable, ?_⟩
      rw [HasFiniteIntegral]
      refine lt_of_le_of_lt (lintegral_mono fun w => ?_) (lt_of_le_of_lt hD2 ENNReal.ofReal_lt_top)
      rw [Real.eNorm_eq_ofReal (sq_nonneg _)]
    refine ⟨hi, ?_⟩
    rw [← ENNReal.ofReal_le_ofReal_iff hρ0,
      ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall fun _ => sq_nonneg _)]
    exact hD2
  have hcL2 : ∀ r, MemLp (cB r) 2 μW := fun r => by
    have hcm : Measurable (cB r) :=
      ((hΦm.comp (measurable_updBG x₀ y₀ r)).stronglyMeasurable.integral_prod_right').measurable
    have hdL2 : MemLp (fun w => μ0 w - cB r w) 2 μW :=
      (memLp_two_iff_integrable_sq (hμ0L2.aestronglyMeasurable.sub hcm.aestronglyMeasurable)).2 (hDr r).1
    have := hμ0L2.sub hdL2
    exact MemLp.ae_eq (Filter.Eventually.of_forall fun w => by simp only [Pi.sub_apply]; ring) this
  have hES := ES.efron_stein_two PL PR μ0 (fun i w => cB (Sum.inl i) w) (fun j w => cB (Sum.inr j) w)
    hμ0L2 (fun i => hcL2 (Sum.inl i)) (fun j => hcL2 (Sum.inr j))
    (fun i w t => by simp only [cB, updW, Function.update_idem])
    (fun j w t => by simp only [cB, updW, Function.update_idem])
  have hμ0m : Measurable μ0 :=
    ((ho.mΦ.comp (measurable_fst.prodMk (cont_XS F 0).measurable)).stronglyMeasurable.integral_prod_right').measurable
  rw [variance_eq_integral hμ0m.aemeasurable]
  refine hES.trans ?_
  have hsumρ : (∑ i : ι, ρ (Sum.inl i)) + ∑ j : κ, ρ (Sum.inr j) ≤ V0BG PL PR F aL aR cζ q x₀ y₀ / nR := by
    rw [← Fintype.sum_sum_type (f := ρ)]
    have hGs : ∑ r, (Gr r).toReal ≤ cζ ^ 2 / nR * Mb := by
      rw [← ENNReal.toReal_sum fun r _ => hGfin r]
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hGsum).trans (le_of_eq (ENNReal.toReal_ofReal (by positivity)))
    have hcard : (Fintype.card (ι ⊕ κ) : ℝ) * (cζ / nR) ^ 2 = cζ ^ 2 * (1 + Q.α⁻¹) / nR := by
      rw [Fintype.card_sum, Nat.cast_add]
      have hp : (Fintype.card κ : ℝ) = nR / Q.α := by rw [Q.hnp]; field_simp [Q.hα.ne']
      rw [hp]; field_simp [hn.ne', Q.hα.ne']
    have e : ∑ r, ρ r = 4 * Mi * (∑ r, (Gr r).toReal) +
        (Fintype.card (ι ⊕ κ) : ℝ) * (cζ / nR) ^ 2 * (16 * Mi * Z + 8 * Z) := by
      simp only [ρ, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum,
        ← Finset.sum_mul]
      ring
    rw [e, hcard]
    have hb := mul_le_mul_of_nonneg_left hGs (by positivity : (0 : ℝ) ≤ 4 * Mi)
    refine (add_le_add hb le_rfl).trans (le_of_eq ?_)
    simp only [V0BG, Mb, Mi, Z]; ring
  exact (add_le_add (Finset.sum_le_sum fun i _ => (hDr (Sum.inl i)).2)
    (Finset.sum_le_sum fun j _ => (hDr (Sum.inr j)).2)).trans hsumρ

end Var0Block

/-! ### 4. Full `cor:obs-smooth` (L², variance, tail, and `PopSol.obs_smooth_paper_block`) -/

section SmoothBlock

variable {ι κ K : Type*} [Fintype ι] [Fintype κ] [Fintype K]
  [DecidableEq ι] [DecidableEq κ] [DecidableEq K]
  {N : ℕ} {Λ : Type*} [Fintype Λ]
  {ΞL ΞR : Type*} [TopologicalSpace ΞL] [TopologicalSpace ΞR] [MeasurableSpace ΞL] [MeasurableSpace ΞR]
  [OpensMeasurableSpace ΞL] [OpensMeasurableSpace ΞR]
  [SecondCountableTopology ΞL] [SecondCountableTopology ΞR]
  {Q : Consts ι κ} {FL : RowSide ΞL K} {FR : RowSide ΞR K}
  (PL : Measure ΞL) (PR : Measure ΞR) [IsProbabilityMeasure PL] [IsProbabilityMeasure PR]

local notation "Sp" => EuclideanSpace ℝ ((ι ⊕ κ) × K)
local notation "nR" => (Fintype.card ι : ℝ)
local notation "W" => (ι → ΞL) × (κ → ΞR)
local notation "θs" => Frozen.Core.thS

lemma KVg_nonnegG (F : IIDFam Q FL FR Λ N) (cζ : ℝ) : 0 ≤ KVg F cζ := by
  have := Q.hα; have := G0_nonneg F.C₀
  unfold KVg; positivity

lemma memLp_Φ_gG (F : IIDFam Q FL FR Λ N) (o : W → Frozen.Obs Sp) (s : ℝ) (w : W) :
    MemLp (fun g : Fin (N + 1) → ℝ => (o w).Φ ((F.m w).X (θs s g))) 2 (gaussPi (N + 1)) := by
  have cΦ : Continuous (o w).Φ := continuous_iff_continuousAt.2 fun z => ((o w).hΦ z).continuousAt
  exact memLp_of_pg (cΦ.comp (continuous_X_s (m := F.m w) s))
    ((F.m w).pg_comp_X (Real.sqrt s) (Real.sqrt (1 - s)) (o w).p0)

lemma meas_V_genG (F : IIDFam Q FL FR Λ N) {aL : ΞL → ℝ} {aR : ΞR → ℝ} (h : RowMom FL FR PL PR aL aR)
    (s : ℝ) (k : ℕ) (c : ℝ) :
    Measurable fun p : W × (Fin (N + 1) → ℝ) =>
      ENNReal.ofReal (c * Vw Q aL aR p.1 ((F.m p.1).X (θs s p.2)) ^ (2 * k)) := by
  have hc : Continuous fun p : W × (Fin (N + 1) → ℝ) =>
      c * Vw Q aL aR p.1 ((F.m p.1).X (θs s p.2)) ^ (2 * k) :=
    continuous_const.mul (((continuous_const.add ((cont_XS F s).norm.div_const _)).add
      ((cont_RS h.cL h.cR).comp continuous_fst).sqrt).pow _)
  exact (ENNReal.continuous_ofReal.comp hc).measurable

lemma ofReal_int_V_genG (F : IIDFam Q FL FR Λ N) {aL : ΞL → ℝ} {aR : ΞR → ℝ} (h : RowMom FL FR PL PR aL aR)
    (k : ℕ) {s c : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) (hc : 0 ≤ c) :
    ∫⁻ p, ENNReal.ofReal (c * Vw Q aL aR p.1 ((F.m p.1).X (θs s p.2)) ^ (2 * k)) ∂(PA ι κ PL PR N) ≤
      ENNReal.ofReal (c * MV PL PR F aL aR k) := by
  obtain ⟨hi, hle⟩ := V_ann PL PR F h k hs
  rw [← ofReal_integral_eq_lintegral_ofReal (hi.const_mul c)
      (Filter.Eventually.of_forall fun _ => mul_nonneg hc (pow_nonneg (zero_le_one.trans (one_le_Vw aL aR _ _)) _)),
    MeasureTheory.integral_const_mul]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hle hc)

lemma evar_g_annG (F : IIDFam Q FL FR Λ N) {aL : ΞL → ℝ} {aR : ΞR → ℝ} (h : RowMom FL FR PL PR aL aR)
    {o : W → Frozen.Obs Sp} {cζ : ℝ} (hcζ : 0 ≤ cζ) {q : ℕ} (hN : ObsNormA o Q aL aR cζ q)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    ∫⁻ w, evariance (fun g => (o w).Φ ((F.m w).X (θs s g))) (gaussPi (N + 1)) ∂(PW ι κ PL PR) ≤
      ENNReal.ofReal (KVg F cζ / nR * MV PL PR F aL aR (q + 1)) := by
  have hn := nR_pos Q
  have hc1 : 0 ≤ KVg F cζ / nR := div_nonneg (KVg_nonnegG F cζ) hn.le
  refine le_trans ?_ (ofReal_int_V_genG PL PR F h (q + 1) hs hc1)
  rw [lintegral_prod _ (meas_V_genG PL PR F h s (q + 1) _).aemeasurable]
  refine lintegral_mono_ae ?_
  filter_upwards [(V_ann PL PR F h (q + 1) hs).1.prod_right_ae] with w hw
  rw [← ofReal_variance (memLp_Φ_gG F o s w), ← ofReal_integral_eq_lintegral_ofReal (hw.const_mul _)
    (Filter.Eventually.of_forall fun g => mul_nonneg hc1 (pow_nonneg
      (zero_le_one.trans (one_le_Vw aL aR _ _)) _)), MeasureTheory.integral_const_mul]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [variance_eq_sub (memLp_Φ_gG F o s w)]
  exact var_g F hcζ hN w hs hw

/-- Combined `L²` / variance constant for `cor:obs-smooth` without Poincaré. -/
noncomputable def KSVAB (F : IIDFam Q FL FR Λ N) (aL : ΞL → ℝ) (aR : ΞR → ℝ)
    (cζ : ℝ) (q : ℕ) (x₀ : ΞL) (y₀ : ΞR) : ℝ :=
  3 * (KVg F cζ * MV PL PR F aL aR (q + 1) + KL2 PL PR F aL aR cζ q + V0BG PL PR F aL aR cζ q x₀ y₀)

lemma KSVAB_nonneg (F : IIDFam Q FL FR Λ N) {aL : ΞL → ℝ} {aR : ΞR → ℝ} (h : RowMom FL FR PL PR aL aR)
    (cζ : ℝ) (q : ℕ) (x₀ : ΞL) (y₀ : ΞR) : 0 ≤ KSVAB PL PR F aL aR cζ q x₀ y₀ := by
  have := KVg_nonnegG F cζ
  have := MV_nonneg' PL PR F h (q + 1)
  have := KL2_nonneg PL PR F h cζ q
  have := V0BG_nonneg PL PR F h cζ q x₀ y₀
  unfold KSVAB; positivity

/-- **`cor:obs-smooth` (`L²` and variance), without a Poincaré inequality and without `RowC1`**:
for arbitrary row-input laws satisfying `RowMom`, and any observable satisfying `ObsNormA` and `ObsBD`,
`E[(ζ_w(x_s) − E ζ_w(x_0))²] ≤ KSVAB / n` and `Var(ζ_w(x_s)) ≤ KSVAB / n` for every `s ∈ [0, 1]`. -/
theorem obs_smooth_L2_var_block [Nonempty K] [Nonempty ι] [Nonempty κ]
    (F : IIDFam Q FL FR Λ N) (fp : PopFP F.C₀ Q FL FR PL PR)
    {aL : ΞL → ℝ} {aR : ΞR → ℝ} (h : RowMom FL FR PL PR aL aR)
    {o : W → Frozen.Obs Sp} (ho : MeasObs o) {cζ : ℝ} (hcζ : 0 ≤ cζ) {q : ℕ} {x₀ : ΞL} {y₀ : ΞR}
    (hN : ObsNormA o Q aL aR cζ q) (hB : ObsBD o Q aL aR cζ q x₀ y₀)
    (h0 : MemLp (fun w => (o w).Φ 0) 2 (PW ι κ PL PR))
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    let Y : W × (Fin (N + 1) → ℝ) → ℝ := fun p => (o p.1).Φ ((F.m p.1).X (θs s p.2))
    let m0 := ∫ p, (o p.1).Φ ((F.m p.1).X (θs 0 p.2)) ∂(PA ι κ PL PR N)
    MemLp Y 2 (PA ι κ PL PR N) ∧
    ∫ p, (Y p - m0) ^ 2 ∂(PA ι κ PL PR N) ≤ KSVAB PL PR F aL aR cζ q x₀ y₀ / nR ∧
    variance Y (PA ι κ PL PR N) ≤ KSVAB PL PR F aL aR cζ q x₀ y₀ / nR := by
  intro Y m0
  have hn := nR_pos Q
  set γ := gaussPi (N + 1)
  set μW := PW ι κ PL PR
  set μA := PA ι κ PL PR N
  have hYLp : MemLp Y 2 μA := memLp_Φ_annG PL PR F h ho hcζ hN h0 hs
  have hY0Lp : MemLp (fun p : W × (Fin (N + 1) → ℝ) => (o p.1).Φ ((F.m p.1).X (θs 0 p.2))) 2 μA :=
    memLp_Φ_annG PL PR F h ho hcζ hN h0 ⟨le_rfl, zero_le_one⟩
  set μs : W → ℝ := fun w => ∫ g, (o w).Φ ((F.m w).X (θs s g)) ∂γ
  set μ0 : W → ℝ := fun w => ∫ g, (o w).Φ ((F.m w).X (θs 0 g)) ∂γ
  have hm0_eq : m0 = ∫ w, μ0 w ∂μW := integral_prod _ (hY0Lp.integrable one_le_two)
  -- Three-term decomposition `Y(w, g) − m0 = (Y(w, g) − μs w) + (μs w − μ0 w) + (μ0 w − m0)`
  have hA := evar_g_annG PL PR F h hcζ hN hs
  have hB' := obs_L2_transfer_ann PL PR F fp h ho hcζ hN hs
  have hC := var0_le_block PL PR F h ho hcζ hN hB h0
  have hμ0L2 : MemLp μ0 2 μW :=
    (ES.memLp_integral_fst (hY0Lp.comp_measurePreserving Measure.measurePreserving_swap)).1
  have hC_en : ∫⁻ w, ‖μ0 w - m0‖ₑ ^ 2 ∂μW ≤ ENNReal.ofReal (V0BG PL PR F aL aR cζ q x₀ y₀ / nR) := by
    rw [hm0_eq]
    have hV : ENNReal.ofReal (variance μ0 μW) = ∫⁻ w, ‖μ0 w - ∫ w', μ0 w' ∂μW‖ₑ ^ 2 ∂μW := by
      have hi : Integrable (fun w => (μ0 w - ∫ w', μ0 w' ∂μW) ^ 2) μW :=
        (hμ0L2.sub (memLp_const _)).integrable_sq
      rw [variance_eq_integral hμ0L2.aestronglyMeasurable.aemeasurable,
        ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall fun _ => sq_nonneg _)]
      refine lintegral_congr fun w => ?_
      rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
    rw [← hV]
    exact ENNReal.ofReal_le_ofReal hC
  have hYm : Measurable Y := (meas_ΦJ ho F).comp measurable_prodMk_left
  have hμsm : Measurable μs := (hYm.stronglyMeasurable.integral_prod_right').measurable
  have hμ0m : Measurable μ0 :=
    (((meas_ΦJ ho F).comp measurable_prodMk_left).stronglyMeasurable.integral_prod_right').measurable
  have h3_en : ∀ a b c : ℝ, ‖a + b + c‖ₑ ^ 2 ≤ 3 * ‖a‖ₑ ^ 2 + 3 * ‖b‖ₑ ^ 2 + 3 * ‖c‖ₑ ^ 2 := fun a b c => by
    have e : ∀ x : ℝ, ‖x‖ₑ ^ 2 = ENNReal.ofReal (x ^ 2) := fun x => by
      rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
    have e3 : (3 : ℝ≥0∞) = ENNReal.ofReal 3 := by simp
    rw [e, e, e, e, e3, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (sq_add3_le a b c)
  have hL2_en : ∫⁻ p, ‖Y p - m0‖ₑ ^ 2 ∂μA ≤ ENNReal.ofReal (KSVAB PL PR F aL aR cζ q x₀ y₀ / nR) := by
    have hm1 : Measurable fun p : W × (Fin (N + 1) → ℝ) => ‖Y p - μs p.1‖ₑ ^ 2 :=
      (hYm.sub (hμsm.comp measurable_fst)).eNorm.pow_const 2
    have hm2 : Measurable fun p : W × (Fin (N + 1) → ℝ) => ‖μs p.1 - μ0 p.1‖ₑ ^ 2 :=
      ((hμsm.comp measurable_fst).sub (hμ0m.comp measurable_fst)).eNorm.pow_const 2
    have hm3 : Measurable fun p : W × (Fin (N + 1) → ℝ) => ‖μ0 p.1 - m0‖ₑ ^ 2 :=
      ((hμ0m.comp measurable_fst).sub_const _).eNorm.pow_const 2
    have hpt : ∀ p : W × (Fin (N + 1) → ℝ), ‖Y p - m0‖ₑ ^ 2 ≤
        3 * ‖Y p - μs p.1‖ₑ ^ 2 + 3 * ‖μs p.1 - μ0 p.1‖ₑ ^ 2 + 3 * ‖μ0 p.1 - m0‖ₑ ^ 2 := fun p => by
      have e : Y p - m0 = (Y p - μs p.1) + (μs p.1 - μ0 p.1) + (μ0 p.1 - m0) := by ring
      rw [e]; exact h3_en _ _ _
    refine (lintegral_mono hpt).trans ?_
    rw [lintegral_add_left (f := fun p => 3 * ‖Y p - μs p.1‖ₑ ^ 2 + 3 * ‖μs p.1 - μ0 p.1‖ₑ ^ 2)
        ((hm1.const_mul 3).add (hm2.const_mul 3)),
      lintegral_add_left (hm1.const_mul 3), lintegral_const_mul _ hm1, lintegral_const_mul _ hm2,
      lintegral_const_mul _ hm3]
    have i1 : ∫⁻ p, ‖Y p - μs p.1‖ₑ ^ 2 ∂μA = ∫⁻ w, evariance (fun g => Y (w, g)) γ ∂μW := by
      rw [lintegral_prod _ hm1.aemeasurable]; rfl
    have i2 : ∫⁻ p, ‖μs p.1 - μ0 p.1‖ₑ ^ 2 ∂μA = ∫⁻ w, ‖μs w - μ0 w‖ₑ ^ 2 ∂μW := by
      rw [lintegral_prod _ hm2.aemeasurable]; simp [lintegral_const, measure_univ]; rfl
    have i3 : ∫⁻ p, ‖μ0 p.1 - m0‖ₑ ^ 2 ∂μA = ∫⁻ w, ‖μ0 w - m0‖ₑ ^ 2 ∂μW := by
      rw [lintegral_prod _ hm3.aemeasurable]; simp [lintegral_const, measure_univ]; rfl
    rw [i1, i2, i3]
    have h1 := mul_le_mul_right hA 3
    have h2 := mul_le_mul_right hB' 3
    have h3 := mul_le_mul_right hC_en 3
    calc _ ≤ 3 * ENNReal.ofReal (KVg F cζ / nR * MV PL PR F aL aR (q + 1)) +
            3 * ENNReal.ofReal (KL2 PL PR F aL aR cζ q / nR) +
            3 * ENNReal.ofReal (V0BG PL PR F aL aR cζ q x₀ y₀ / nR) := add_le_add (add_le_add h1 h2) h3
      _ = ENNReal.ofReal (KSVAB PL PR F aL aR cζ q x₀ y₀ / nR) := by
            have e3 : (3 : ℝ≥0∞) = ENNReal.ofReal 3 := by simp
            have := KVg_nonnegG F cζ; have := MV_nonneg' PL PR F h (q + 1)
            have := KL2_nonneg PL PR F h cζ q; have := V0BG_nonneg PL PR F h cζ q x₀ y₀
            rw [e3, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
              ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by positivity) (by positivity),
              ← ENNReal.ofReal_add (by positivity) (by positivity)]
            congr 1; unfold KSVAB; ring
  have hL2 : ∫ p, (Y p - m0) ^ 2 ∂μA ≤ KSVAB PL PR F aL aR cζ q x₀ y₀ / nR := by
    have hnn := div_nonneg (KSVAB_nonneg PL PR F h cζ q x₀ y₀) hn.le
    have hi : Integrable (fun p => (Y p - m0) ^ 2) μA := (hYLp.sub (memLp_const m0)).integrable_sq
    rw [← ENNReal.ofReal_le_ofReal_iff hnn,
      ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall fun _ => sq_nonneg _)]
    refine (lintegral_mono fun p => ?_).trans hL2_en
    rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
  have hvar : variance Y μA ≤ KSVAB PL PR F aL aR cζ q x₀ y₀ / nR := by
    rw [variance_eq_integral hYm.aemeasurable]
    exact (ES.V_le_sub_const hYLp m0).trans hL2
  exact ⟨hYLp, hL2, hvar⟩

/-- **`cor:obs-smooth`, last display, without a Poincaré inequality and without `RowC1`**. -/
theorem obs_smooth_prob_block [Nonempty K] [Nonempty ι] [Nonempty κ]
    (F : IIDFam Q FL FR Λ N) (fp : PopFP F.C₀ Q FL FR PL PR)
    {aL : ΞL → ℝ} {aR : ΞR → ℝ} (h : RowMom FL FR PL PR aL aR)
    {o : W → Frozen.Obs Sp} (ho : MeasObs o) {cζ : ℝ} (hcζ : 0 ≤ cζ) {q : ℕ} {x₀ : ΞL} {y₀ : ΞR}
    (hN : ObsNormA o Q aL aR cζ q) (hB : ObsBD o Q aL aR cζ q x₀ y₀)
    (h0 : MemLp (fun w => (o w).Φ 0) 2 (PW ι κ PL PR))
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) {t : ℝ} (ht : 0 < t) :
    (PA ι κ PL PR N) {p | t / Q.s ≤ |(o p.1).Φ ((F.m p.1).X (θs s p.2)) -
        ∫ p, (o p.1).Φ ((F.m p.1).X (θs 0 p.2)) ∂(PA ι κ PL PR N)|} ≤
      ENNReal.ofReal (KSVAB PL PR F aL aR cζ q x₀ y₀ / t ^ 2) := by
  have hs0 := Q.s_pos
  have hn := nR_pos Q
  obtain ⟨hLp, hL2, _⟩ := obs_smooth_L2_var_block PL PR F fp h ho hcζ hN hB h0 hs
  set Y : W × (Fin (N + 1) → ℝ) → ℝ := fun p => (o p.1).Φ ((F.m p.1).X (θs s p.2))
  set m0 := ∫ p, (o p.1).Φ ((F.m p.1).X (θs 0 p.2)) ∂(PA ι κ PL PR N)
  have hts : 0 < (t / Q.s) ^ 2 := by positivity
  have hmarkov := mul_meas_ge_le_integral_of_nonneg (μ := PA ι κ PL PR N)
    (f := fun p => (Y p - m0) ^ 2) (Filter.Eventually.of_forall fun _ => sq_nonneg _)
    ((hLp.sub (memLp_const m0)).integrable_sq) ((t / Q.s) ^ 2)
  have hsub : {p | t / Q.s ≤ |Y p - m0|} ⊆ {p | (t / Q.s) ^ 2 ≤ (Y p - m0) ^ 2} := fun p hp => by
    have := pow_le_pow_left₀ (div_nonneg ht.le hs0.le) hp 2
    rwa [sq_abs] at this
  have hreal : (PA ι κ PL PR N).real {p | t / Q.s ≤ |Y p - m0|} ≤
      KSVAB PL PR F aL aR cζ q x₀ y₀ / t ^ 2 := by
    have h1 := (measureReal_mono hsub).trans ((le_div_iff₀' hts).2 hmarkov)
    refine h1.trans ((div_le_div_of_nonneg_right hL2 hts.le).trans (le_of_eq ?_))
    rw [div_pow, Q.s_sq]; field_simp [hn.ne', ht.ne']
  rw [← ofReal_measureReal]
  exact ENNReal.ofReal_le_ofReal hreal

end SmoothBlock

/-! ### 5. Congruence and `PopSol.obs_smooth_paper_block` -/

section SeqBlock

variable {ι κ ι' κ' K : Type*} [Fintype ι] [Fintype κ] [Fintype ι'] [Fintype κ'] [Fintype K]
  [DecidableEq ι] [DecidableEq κ] [DecidableEq ι'] [DecidableEq κ'] [DecidableEq K]
  {N N' : ℕ} {Λ Λ' : Type*} [Fintype Λ] [Fintype Λ']
  {ΞL ΞR : Type*} [TopologicalSpace ΞL] [TopologicalSpace ΞR] [MeasurableSpace ΞL] [MeasurableSpace ΞR]
  [OpensMeasurableSpace ΞL] [OpensMeasurableSpace ΞR]
  [SecondCountableTopology ΞL] [SecondCountableTopology ΞR]
  {FL : RowSide ΞL K} {FR : RowSide ΞR K} {Q : Consts ι κ} {Q' : Consts ι' κ'}

lemma MiBG_congr {F : IIDFam Q FL FR Λ N} {F' : IIDFam Q' FL FR Λ' N'} (h : SameData F F')
    (PL : Measure ΞL) (PR : Measure ΞR) (aL : ΞL → ℝ) (aR : ΞR → ℝ) (x₀ : ΞL) (y₀ : ΞR) (q : ℕ) :
    MiBG PL PR F aL aR x₀ y₀ q = MiBG PL PR F' aL aR x₀ y₀ q := by
  simp only [MiBG, h.hL, h.hR, h.hQ.hα]

lemma V0BG_congr {F : IIDFam Q FL FR Λ N} {F' : IIDFam Q' FL FR Λ' N'} (h : SameData F F')
    (PL : Measure ΞL) (PR : Measure ΞR) [IsProbabilityMeasure PL] [IsProbabilityMeasure PR]
    (aL : ΞL → ℝ) (aR : ΞR → ℝ) (cζ : ℝ) (q : ℕ) (x₀ : ΞL) (y₀ : ΞR) :
    V0BG PL PR F aL aR cζ q x₀ y₀ = V0BG PL PR F' aL aR cζ q x₀ y₀ := by
  simp only [V0BG, MV_congr h, MiBG_congr h, h.hQ.hα]

lemma KSVAB_congr {F : IIDFam Q FL FR Λ N} {F' : IIDFam Q' FL FR Λ' N'} (h : SameData F F')
    (PL : Measure ΞL) (PR : Measure ΞR) [IsProbabilityMeasure PL] [IsProbabilityMeasure PR]
    (aL : ΞL → ℝ) (aR : ΞR → ℝ) (cζ : ℝ) (q : ℕ) (x₀ : ΞL) (y₀ : ΞR) :
    KSVAB PL PR F aL aR cζ q x₀ y₀ = KSVAB PL PR F' aL aR cζ q x₀ y₀ := by
  simp only [KSVAB, KVg, G0_eq F.C₀ Q, G0_eq F'.C₀ Q', MV_congr h, KL2_congr h, V0BG_congr h, h.hL, h.hR,
    h.hQ.hα, h.hQ.hμ]

end SeqBlock

section PaperBlock

variable {K : Type*} [Fintype K] [DecidableEq K] [Nonempty K]
  {ι₀ κ₀ : Type*} [Fintype ι₀] [Fintype κ₀] [DecidableEq ι₀] [DecidableEq κ₀]
  {EL ER : Type*} [NormedAddCommGroup EL] [NormedSpace ℝ EL] [FiniteDimensional ℝ EL]
  [MeasurableSpace EL] [BorelSpace EL] [SecondCountableTopology EL] [CompleteSpace EL]
  [NormedAddCommGroup ER] [NormedSpace ℝ ER] [FiniteDimensional ℝ ER]
  [MeasurableSpace ER] [BorelSpace ER] [SecondCountableTopology ER] [CompleteSpace ER]
  {Q : Consts ι₀ κ₀} {FL : RowSide EL K} {FR : RowSide ER K}
  {PL : Measure EL} {PR : Measure ER} [IsProbabilityMeasure PL] [IsProbabilityMeasure PR]
  {a b : ℕ → Type} [∀ n, Fintype (a n)] [∀ n, Fintype (b n)] [∀ n, DecidableEq (a n)] [∀ n, DecidableEq (b n)]
  [∀ n, Nonempty (a n)] [∀ n, Nonempty (b n)]

/-- **`cor:obs-smooth` at the population fixed point for arbitrary row-input laws (no Poincaré inequality
and no `RowC1` differentiability in the row inputs)**: requires only finite polynomial moments of `PL, PR`
and `‖∇f(0; ξ)‖`, and bounded differences `ObsBD` in one row's input. -/
theorem PopSol.obs_smooth_paper_block (S : PopSol Q FL FR PL PR) (H : PopHyp Q FL FR PL PR)
    (mL : ∀ k : ℕ, Integrable (fun ξ => ‖ξ‖ ^ k) PL)
    (mR : ∀ k : ℕ, Integrable (fun ς => ‖ς‖ ^ k) PR)
    (gL : ∀ k : ℕ, Integrable (fun ξ => g0sq (FL.withT S.tL) ξ ^ k) PL)
    (gR : ∀ k : ℕ, Integrable (fun ς => g0sq (FR.withT S.tR) ς ^ k) PR)
    (Qn : ∀ n, Consts (a n) (b n)) (hs : ∀ n, SameScalars (Qn n) Q)
    (x₀ : EL) (y₀ : ER) {cζ : ℝ} (hcζ : 0 ≤ cζ) (q : ℕ) :
    ∃ C : ℝ, ∀ n (o : (a n → EL) × (b n → ER) → Frozen.Obs (EuclideanSpace ℝ ((a n ⊕ b n) × K))), MeasObs o →
      ObsNormA o (Qn n) (fun ξ => ‖ξ‖ ^ 2) (fun ς => ‖ς‖ ^ 2) cζ q →
      (∃ (c : ℝ) (m : ℕ), ∀ w, |(o w).Φ 0| ≤ c * (1 + ‖w‖) ^ m) →
      ∀ s ∈ Set.Icc (0 : ℝ) 1,
        |∫ p, (o p.1).Φ (((S.seqFam H Qn hs x₀ y₀ n).m p.1).X (Frozen.Core.thS s p.2)) ∂(PA (a n) (b n) PL PR _) -
          ∫ p, (o p.1).Φ (((S.seqFam H Qn hs x₀ y₀ n).m p.1).X (Frozen.Core.thS 0 p.2))
            ∂(PA (a n) (b n) PL PR _)| ≤ C / Real.sqrt (Fintype.card (a n)) ∧
        (ObsBD o (Qn n) (fun ξ => ‖ξ‖ ^ 2) (fun ς => ‖ς‖ ^ 2) cζ q x₀ y₀ →
          MemLp (fun p : ((a n → EL) × (b n → ER)) × (Fin (NC (a n) (b n) K + 1) → ℝ) =>
            (o p.1).Φ (((S.seqFam H Qn hs x₀ y₀ n).m p.1).X (Frozen.Core.thS s p.2))) 2 (PA (a n) (b n) PL PR _) ∧
          variance (fun p : ((a n → EL) × (b n → ER)) × (Fin (NC (a n) (b n) K + 1) → ℝ) =>
            (o p.1).Φ (((S.seqFam H Qn hs x₀ y₀ n).m p.1).X (Frozen.Core.thS s p.2))) (PA (a n) (b n) PL PR _) ≤
              C / Fintype.card (a n) ∧
          ∀ t : ℝ, 0 < t → (PA (a n) (b n) PL PR _) {p | t / Real.sqrt (Fintype.card (a n)) ≤
            |(o p.1).Φ (((S.seqFam H Qn hs x₀ y₀ n).m p.1).X (Frozen.Core.thS s p.2)) -
              ∫ p, (o p.1).Φ (((S.seqFam H Qn hs x₀ y₀ n).m p.1).X (Frozen.Core.thS 0 p.2))
                ∂(PA (a n) (b n) PL PR _)|} ≤ ENNReal.ofReal (C / t ^ 2)) := by
  have hm : RowMom (FL.withT S.tL) (FR.withT S.tR) PL PR (fun ξ => ‖ξ‖ ^ 2) (fun ς => ‖ς‖ ^ 2) :=
    { cL := continuous_norm.pow 2
      cR := continuous_norm.pow 2
      posL := fun _ => sq_nonneg _
      posR := fun _ => sq_nonneg _
      iL := fun k => (mL (2 * k)).congr (Filter.Eventually.of_forall fun ξ => by
        show ‖ξ‖ ^ (2 * k) = (‖ξ‖ ^ 2) ^ k
        rw [pow_mul])
      iR := fun k => (mR (2 * k)).congr (Filter.Eventually.of_forall fun ς => by
        show ‖ς‖ ^ (2 * k) = (‖ς‖ ^ 2) ^ k
        rw [pow_mul])
      gL := gL
      gR := gR }
  set A := KSA PL PR (S.seqFam H Qn hs x₀ y₀ 0) (fun ξ => ‖ξ‖ ^ 2) (fun ς => ‖ς‖ ^ 2) cζ q
  set B := KSVAB PL PR (S.seqFam H Qn hs x₀ y₀ 0) (fun ξ => ‖ξ‖ ^ 2) (fun ς => ‖ς‖ ^ 2) cζ q x₀ y₀
  refine ⟨max A B, fun n o ho hN ⟨c, m, h0⟩ s hs' => ?_⟩
  have hn := nR_pos (Qn n)
  have hsn := (Qn n).s_pos
  have eA := KSA_congr (seqFam_same S H Qn hs x₀ y₀ n) PL PR (fun ξ => ‖ξ‖ ^ 2) (fun ς => ‖ς‖ ^ 2) cζ q
  have eB := KSVAB_congr (seqFam_same S H Qn hs x₀ y₀ n) PL PR (fun ξ => ‖ξ‖ ^ 2) (fun ς => ‖ς‖ ^ 2) cζ q x₀ y₀
  have mz : Measurable fun w : (a n → EL) × (b n → ER) => (o w).Φ 0 :=
    ho.mΦ.comp (measurable_id.prodMk measurable_const)
  have h0Lp := memLp_zero_of_mom PL PR mL mR mz h0
  have fp := (S.transfer (Qn n) (hs n)).popFP (H.transfer (hs n)) (fun _ : a n => x₀) (fun _ : b n => y₀)
  refine ⟨?_, fun hB => ?_⟩
  · have h := obs_smooth_ann PL PR (S.seqFam H Qn hs x₀ y₀ n) fp hm ho hcζ hN (h0Lp.integrable one_le_two) hs'
    rw [eA] at h
    exact h.trans (div_le_div_of_nonneg_right (le_max_left _ _) hsn.le)
  · obtain ⟨h1, _, h2⟩ := obs_smooth_L2_var_block PL PR (S.seqFam H Qn hs x₀ y₀ n) fp hm ho hcζ hN hB h0Lp hs'
    rw [eB] at h2
    refine ⟨h1, h2.trans (div_le_div_of_nonneg_right (le_max_right _ _) hn.le), fun t ht => ?_⟩
    have h3 := obs_smooth_prob_block PL PR (S.seqFam H Qn hs x₀ y₀ n) fp hm ho hcζ hN hB h0Lp hs' ht
    rw [eB] at h3
    exact h3.trans (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right (le_max_right _ _) (by positivity)))

end PaperBlock

end FrozenCGMT.Annealed


