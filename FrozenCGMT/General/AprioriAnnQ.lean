/-
**`lem:apriori`, annealed, for every real `q ≥ 0`.**

From `Zk_ann` (even orders `2k`), taking `k = ⌈q / 2⌉₊` gives:
* `apriori_ann_q`: `E (1 + ‖x_s‖ / √n)^q ≤ MZ F ⌈q / 2⌉₊` jointly over row inputs and `g`,
  uniformly in `s ∈ [0, 1]`.
* `apriori_ann_norm_q`: `E ‖x_s‖^q ≤ MZ F ⌈q / 2⌉₊ * n^(q / 2)` jointly over row inputs and `g`,
  uniformly in `s ∈ [0, 1]`.
-/
import FrozenCGMT.Annealed.Dev

open Matrix Finset RealInnerProductSpace FrozenCGMT.Gauss MeasureTheory WithLp ProbabilityTheory
open FrozenCGMT.Bridge
open FrozenCGMT.Est (Consts)

set_option linter.unusedSectionVars false
set_option maxSynthPendingDepth 3

namespace FrozenCGMT.Annealed

section AprioriAnnQ

variable {ι κ K : Type*} [Fintype ι] [Fintype κ] [Fintype K]
  [DecidableEq ι] [DecidableEq κ] [DecidableEq K]
  {N : ℕ} {Λ : Type*} [Fintype Λ]
  {ΞL ΞR : Type*} [TopologicalSpace ΞL] [TopologicalSpace ΞR] [MeasurableSpace ΞL] [MeasurableSpace ΞR]
  [OpensMeasurableSpace ΞL] [OpensMeasurableSpace ΞR]
  [SecondCountableTopology ΞL] [SecondCountableTopology ΞR]
  {Q : Consts ι κ} {FL : RowSide ΞL K} {FR : RowSide ΞR K}
  (PL : Measure ΞL) (PR : Measure ΞR) [IsProbabilityMeasure PL] [IsProbabilityMeasure PR]

local notation "nR" => (Fintype.card ι : ℝ)
local notation "W" => (ι → ΞL) × (κ → ΞR)
local notation "θs" => Frozen.Core.thS

/-- **`lem:apriori`, annealed, every real `q ≥ 0`**: `E (1 + ‖x_s‖ / √n)^q ≤ MZ F ⌈q / 2⌉₊`
uniformly in `s ∈ [0, 1]`. -/
theorem apriori_ann_q (F : IIDFam Q FL FR Λ N) {q : ℝ} (_hq : 0 ≤ q)
    (hL : Integrable (fun ξ => g0sq FL ξ ^ ⌈q / 2⌉₊) PL)
    (hR : Integrable (fun ς => g0sq FR ς ^ ⌈q / 2⌉₊) PR)
    {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) :
    Integrable (fun p : W × (Fin (N + 1) → ℝ) => (1 + ‖(F.m p.1).X (θs s p.2)‖ / Q.s) ^ q)
        (PA ι κ PL PR N) ∧
      ∫ p, (1 + ‖(F.m p.1).X (θs s p.2)‖ / Q.s) ^ q ∂(PA ι κ PL PR N) ≤
        MZ PL PR F ⌈q / 2⌉₊ := by
  set k := ⌈q / 2⌉₊
  have hs0 := Q.s_pos
  have hqk : q ≤ ((2 * k : ℕ) : ℝ) := by
    have := Nat.le_ceil (q / 2); push_cast; linarith
  have hZ1 : ∀ p : W × (Fin (N + 1) → ℝ), 1 ≤ 1 + ‖(F.m p.1).X (θs s p.2)‖ / Q.s := fun p => by
    have : 0 ≤ ‖(F.m p.1).X (θs s p.2)‖ / Q.s := by positivity
    linarith
  have hpt : ∀ p : W × (Fin (N + 1) → ℝ),
      (1 + ‖(F.m p.1).X (θs s p.2)‖ / Q.s) ^ q ≤
        (1 + ‖(F.m p.1).X (θs s p.2)‖ / Q.s) ^ (2 * k) := fun p => by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (hZ1 p) hqk
  obtain ⟨hint2, hbd2⟩ := Zk_ann PL PR F k hL hR hs
  have hcontZ : Continuous fun p : W × (Fin (N + 1) → ℝ) => 1 + ‖(F.m p.1).X (θs s p.2)‖ / Q.s :=
    continuous_const.add ((cont_XS F s).norm.div_const _)
  have hmeas : AEStronglyMeasurable
      (fun p : W × (Fin (N + 1) → ℝ) => (1 + ‖(F.m p.1).X (θs s p.2)‖ / Q.s) ^ q)
      (PA ι κ PL PR N) :=
    (hcontZ.rpow_const fun p => Or.inl (by linarith [hZ1 p])).aestronglyMeasurable
  have hint1 : Integrable
      (fun p : W × (Fin (N + 1) → ℝ) => (1 + ‖(F.m p.1).X (θs s p.2)‖ / Q.s) ^ q)
      (PA ι κ PL PR N) :=
    hint2.mono' hmeas (ae_of_all _ fun p => by
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (by linarith [hZ1 p]) _)]
      exact hpt p)
  exact ⟨hint1, (integral_mono hint1 hint2 hpt).trans hbd2⟩

/-- **`lem:apriori`, annealed, every real `q ≥ 0`**: `E ‖x_s‖^q ≤ MZ F ⌈q / 2⌉₊ * n^(q / 2)`
uniformly in `s ∈ [0, 1]`. -/
theorem apriori_ann_norm_q (F : IIDFam Q FL FR Λ N) {q : ℝ} (hq : 0 ≤ q)
    (hL : Integrable (fun ξ => g0sq FL ξ ^ ⌈q / 2⌉₊) PL)
    (hR : Integrable (fun ς => g0sq FR ς ^ ⌈q / 2⌉₊) PR)
    {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) :
    Integrable (fun p : W × (Fin (N + 1) → ℝ) => ‖(F.m p.1).X (θs s p.2)‖ ^ q)
        (PA ι κ PL PR N) ∧
      ∫ p, ‖(F.m p.1).X (θs s p.2)‖ ^ q ∂(PA ι κ PL PR N) ≤
        MZ PL PR F ⌈q / 2⌉₊ * nR ^ (q / 2) := by
  have hn := nR_pos Q
  have hsq : 0 < Q.s := Q.s_pos
  have hsqq : Q.s ^ q = nR ^ (q / 2) := by
    show Real.sqrt nR ^ q = nR ^ (q / 2)
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hn.le]; ring_nf
  have hpt : ∀ p : W × (Fin (N + 1) → ℝ),
      ‖(F.m p.1).X (θs s p.2)‖ ^ q ≤
        nR ^ (q / 2) * (1 + ‖(F.m p.1).X (θs s p.2)‖ / Q.s) ^ q := fun p => by
    have h1 : ‖(F.m p.1).X (θs s p.2)‖ ≤ Q.s * (1 + ‖(F.m p.1).X (θs s p.2)‖ / Q.s) := by
      rw [mul_add, mul_div_cancel₀ _ hsq.ne']; linarith
    calc ‖(F.m p.1).X (θs s p.2)‖ ^ q
        ≤ (Q.s * (1 + ‖(F.m p.1).X (θs s p.2)‖ / Q.s)) ^ q :=
          Real.rpow_le_rpow (norm_nonneg _) h1 hq
      _ = _ := by rw [Real.mul_rpow hsq.le (by positivity), hsqq]
  obtain ⟨hintZ, hbdZ⟩ := apriori_ann_q PL PR F hq hL hR hs
  have hmeas : AEStronglyMeasurable
      (fun p : W × (Fin (N + 1) → ℝ) => ‖(F.m p.1).X (θs s p.2)‖ ^ q)
      (PA ι κ PL PR N) :=
    ((cont_XS F s).norm.rpow_const fun _ => Or.inr hq).aestronglyMeasurable
  have hint1 : Integrable
      (fun p : W × (Fin (N + 1) → ℝ) => ‖(F.m p.1).X (θs s p.2)‖ ^ q)
      (PA ι κ PL PR N) :=
    (hintZ.const_mul (nR ^ (q / 2))).mono' hmeas (ae_of_all _ fun p => by
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
      exact hpt p)
  refine ⟨hint1, ?_⟩
  calc ∫ p, ‖(F.m p.1).X (θs s p.2)‖ ^ q ∂(PA ι κ PL PR N)
      ≤ ∫ p, nR ^ (q / 2) * (1 + ‖(F.m p.1).X (θs s p.2)‖ / Q.s) ^ q ∂(PA ι κ PL PR N) :=
        integral_mono hint1 (hintZ.const_mul _) hpt
    _ = nR ^ (q / 2) * ∫ p, (1 + ‖(F.m p.1).X (θs s p.2)‖ / Q.s) ^ q ∂(PA ι κ PL PR N) :=
        MeasureTheory.integral_const_mul _ _
    _ ≤ nR ^ (q / 2) * MZ PL PR F ⌈q / 2⌉₊ :=
        mul_le_mul_of_nonneg_left hbdZ (by positivity)
    _ = MZ PL PR F ⌈q / 2⌉₊ * nR ^ (q / 2) := mul_comm _ _

end AprioriAnnQ

end FrozenCGMT.Annealed
