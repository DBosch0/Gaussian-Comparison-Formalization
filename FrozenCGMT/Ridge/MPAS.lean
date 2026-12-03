/-
**Almost sure Marchenko–Pastur convergence (`prop:mp`) for all `α > 0`.**

For `X = G / √p` (`G ∈ ℝ^{n×p}` i.i.d. standard Gaussian) and `x > 0`, let
`F(G) = S(esd X, x) = p⁻¹ tr((XᵀX + xI)⁻¹)`.
* `sum_pd_stieltjes_le`: deterministically, `∑_{i,j} (∂_{ij} F(G))² ≤ 4 / (p² x³)`.
* `var_stieltjes_le`: by `C¹` Gaussian Poincaré (`gpi_lpoincare`),
  `Var(S(esd X, x)) ≤ (π² / 2) / (p² x³)`.
* `stieltjes_tail_eventually`: combining `marchenko_pastur` / `marchenko_pastur_lt_one` (for `E[S] → S(μ)`)
  with Chebyshev gives `P(|S(esd X_n, x) − S(μ, x)| ≥ τ) ≤ C / (M n)²` for large `n`.
* `moment_tail_le`: `P(esd X ∉ mom (α + 1)) ≤ 4 α / p²` (from `chi_conc`).
* **`marchenko_pastur_ae`**: on ANY probability space `(Ω, P)` carrying Gaussian matrices `G_n` with
  `n = α p` (`α > 0`) and `∑_n (M n)⁻² < ∞`, for `P`-a.e. `ω`, simultaneously for EVERY bounded
  continuous `f : ℝ≥0 →ᵇ ℝ`, `∫ f d(esd (Xc (G_n ω))) → ∫ f d(mpMeasure α)`.
-/
import FrozenCGMT.Ridge.MPIdentLow
import FrozenCGMT.Annealed.VarC1
import FrozenCGMT.Gaussian.GedgeLimit

open MeasureTheory RealInnerProductSpace Matrix Finset FrozenCGMT.Bridge FrozenCGMT.Gauss
  FrozenCGMT.Stieltjes FrozenCGMT.Annealed WithLp Filter Topology ProbabilityTheory
open scoped NNReal ENNReal BoundedContinuousFunction

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxSynthPendingDepth 3

namespace FrozenCGMT.Ridge

/-! ### `C¹` regularity and gradient norm bound for the Stieltjes transform -/

section StieltjesPoincare

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

/-- `A(G) = XᵀX + xI` for `X = Xc G`. -/
private noncomputable def resMat (x : ℝ) (G : ι × κ → ℝ) : Matrix κ κ ℝ :=
  (Xc G)ᵀ * (Xc G) + x • (1 : Matrix κ κ ℝ)

private lemma resMat_posDef {x : ℝ} (hx : 0 < x) (G : ι × κ → ℝ) : (resMat x G).PosDef := by
  have h1 : ((Xc G)ᵀ * (Xc G)).PosSemidef := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_conjTranspose_mul_self (Xc G)
  have h2 : (x • (1 : Matrix κ κ ℝ)).PosDef := Matrix.PosDef.one.smul hx
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨h1.isHermitian.add h2.isHermitian, fun v hv => ?_⟩
  have ha : 0 ≤ star v ⬝ᵥ (((Xc G)ᵀ * (Xc G)) *ᵥ v) :=
    (Matrix.posSemidef_iff_dotProduct_mulVec.1 h1).2 v
  have hb : 0 < star v ⬝ᵥ ((x • (1 : Matrix κ κ ℝ)) *ᵥ v) :=
    (Matrix.posDef_iff_dotProduct_mulVec.1 h2).2 hv
  simp only [resMat, Matrix.add_mulVec, dotProduct_add]
  exact add_pos_of_nonneg_of_pos ha hb

private lemma resMat_symm (x : ℝ) (G : ι × κ → ℝ) : (resMat x G)ᵀ = resMat x G := by
  simp [resMat, Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_smul, Matrix.transpose_one]

private lemma resMat_inv_symm (x : ℝ) (G : ι × κ → ℝ) :
    (resMat x G)⁻¹ᵀ = (resMat x G)⁻¹ := by
  rw [Matrix.transpose_nonsing_inv, resMat_symm]

private lemma contDiff_Xc (i : ι) (j : κ) : ContDiff ℝ 1 (fun G : ι × κ → ℝ => Xc G i j) := by
  unfold Xc
  exact contDiff_const.mul (contDiff_apply ℝ (fun _ : ι × κ => ℝ) (i, j))

private lemma contDiff_resMat_entry (x : ℝ) (a b : κ) :
    ContDiff ℝ 1 (fun G : ι × κ → ℝ => resMat x G a b) := by
  have heq : (fun G : ι × κ → ℝ => resMat x G a b) =
      fun G => (∑ i : ι, Xc G i a * Xc G i b) + (x • (1 : Matrix κ κ ℝ)) a b := by
    ext G; simp [resMat, Matrix.mul_apply]
  rw [heq]
  exact (ContDiff.sum fun i _ => (contDiff_Xc i a).mul (contDiff_Xc i b)).add contDiff_const

private lemma contDiff_det_of_entries {α : Type*} [Fintype α] [DecidableEq α]
    (M : (ι × κ → ℝ) → Matrix α α ℝ) (hM : ∀ a b, ContDiff ℝ 1 (fun G => M G a b)) :
    ContDiff ℝ 1 (fun G => (M G).det) := by
  have heq : (fun G => (M G).det) =
      fun G => ∑ σ : Equiv.Perm α, (Equiv.Perm.sign σ : ℝ) * ∏ a : α, M G (σ a) a := by
    ext G; simp [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
  rw [heq]
  refine ContDiff.sum fun σ _ => contDiff_const.mul ?_
  refine Finset.induction_on (Finset.univ : Finset α) ?_ ?_
  · simp only [Finset.prod_empty]; exact contDiff_const
  · intro a s ha ih
    simp only [Finset.prod_insert ha]
    exact (hM (σ a) a).mul ih

private lemma contDiff_resMat_inv_entry {x : ℝ} (hx : 0 < x) (a b : κ) :
    ContDiff ℝ 1 (fun G : ι × κ → ℝ => (resMat x G)⁻¹ a b) := by
  have heq : (fun G : ι × κ → ℝ => (resMat x G)⁻¹ a b) =
      fun G => (resMat x G).det⁻¹ * (resMat x G).adjugate a b := by
    ext G
    rw [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul]
  rw [heq]
  have hdet : ContDiff ℝ 1 (fun G : ι × κ → ℝ => (resMat x G).det) :=
    contDiff_det_of_entries (resMat x) (contDiff_resMat_entry x)
  have hdet_inv : ContDiff ℝ 1 (fun G : ι × κ → ℝ => (resMat x G).det⁻¹) :=
    hdet.inv fun G => (resMat_posDef hx G).det_pos.ne'
  have hadj : ContDiff ℝ 1 (fun G : ι × κ → ℝ => (resMat x G).adjugate a b) := by
    have heq2 : (fun G : ι × κ → ℝ => (resMat x G).adjugate a b) =
        fun G => ((resMat x G).updateRow b (Pi.single a 1)).det := by
      ext G; exact Matrix.adjugate_apply (resMat x G) a b
    rw [heq2]
    refine contDiff_det_of_entries (fun G => (resMat x G).updateRow b (Pi.single a 1)) fun r c => ?_
    by_cases hr : r = b
    · subst hr; simp [Matrix.updateRow_self]; exact contDiff_const
    · simp [Matrix.updateRow_ne hr]; exact contDiff_resMat_entry x r c
  exact hdet_inv.mul hadj

/-- `F(G) = S (esd (Xc G)) x` as a function of `G : ι × κ → ℝ`. -/
private noncomputable def stieltjesFn [Nonempty κ] (x : ℝ) (G : ι × κ → ℝ) : ℝ :=
  S (esd (Xc G) : Measure ℝ≥0) x

private lemma stieltjesFn_eq_trace [Nonempty ι] [Nonempty κ] {x : ℝ} (hx : 0 < x) (G : ι × κ → ℝ) :
    stieltjesFn x G = (Fintype.card κ : ℝ)⁻¹ * trace (resMat x G)⁻¹ :=
  stieltjes_esd_eq_trace (Xc G) hx

private lemma contDiff_stieltjesFn [Nonempty ι] [Nonempty κ] {x : ℝ} (hx : 0 < x) :
    ContDiff ℝ 1 (stieltjesFn (ι := ι) (κ := κ) x) := by
  have heq : stieltjesFn (ι := ι) (κ := κ) x =
      fun G => (Fintype.card κ : ℝ)⁻¹ * ∑ a : κ, (resMat x G)⁻¹ a a := by
    ext G; rw [stieltjesFn_eq_trace hx]; rfl
  rw [heq]
  exact contDiff_const.mul (ContDiff.sum fun a _ => contDiff_resMat_inv_entry hx a a)

private lemma hasDerivAt_Xc_line (G H : ι × κ → ℝ) (i : ι) (j : κ) :
    HasDerivAt (fun t : ℝ => Xc (G + t • H) i j) (Xc H i j) 0 := by
  have heq : (fun t : ℝ => Xc (G + t • H) i j) = fun t => Xc G i j + t * Xc H i j := by
    ext t; simp [Xc, mul_add]; ring
  rw [heq]
  simpa using (hasDerivAt_const (0 : ℝ) (Xc G i j)).fun_add ((hasDerivAt_id (0 : ℝ)).mul_const (Xc H i j))

private lemma hasDerivAt_resMat_line (x : ℝ) (G H : ι × κ → ℝ) (a b : κ) :
    HasDerivAt (fun t : ℝ => resMat x (G + t • H) a b)
      (((Xc H)ᵀ * (Xc G) + (Xc G)ᵀ * (Xc H)) a b) 0 := by
  have heq : (fun t : ℝ => resMat x (G + t • H) a b) =
      fun t => (∑ i : ι, Xc (G + t • H) i a * Xc (G + t • H) i b) + (x • (1 : Matrix κ κ ℝ)) a b := by
    ext t; simp [resMat, Matrix.mul_apply]
  rw [heq]
  have hsum : HasDerivAt (fun t : ℝ => ∑ i : ι, Xc (G + t • H) i a * Xc (G + t • H) i b)
      (∑ i : ι, (Xc H i a * Xc G i b + Xc G i a * Xc H i b)) 0 := by
    refine HasDerivAt.fun_sum fun i _ => ?_
    simpa [zero_smul, add_zero] using (hasDerivAt_Xc_line G H i a).fun_mul (hasDerivAt_Xc_line G H i b)
  convert hsum.fun_add (hasDerivAt_const (0 : ℝ) ((x • (1 : Matrix κ κ ℝ)) a b)) using 1
  simp [Matrix.add_apply, Matrix.mul_apply, Finset.sum_add_distrib]

private lemma fderiv_resMat_inv {x : ℝ} (hx : 0 < x) (G H : ι × κ → ℝ) :
    (fun a b => fderiv ℝ (fun G' => (resMat x G')⁻¹ a b) G H) =
      -((resMat x G)⁻¹ * ((Xc H)ᵀ * (Xc G) + (Xc G)ᵀ * (Xc H)) * (resMat x G)⁻¹) := by
  set A := resMat x G
  set Ai := A⁻¹
  set dA := (Xc H)ᵀ * (Xc G) + (Xc G)ᵀ * (Xc H)
  set D : Matrix κ κ ℝ := fun a b => fderiv ℝ (fun G' => (resMat x G')⁻¹ a b) G H
  have hAiA : Ai * A = 1 := Matrix.nonsing_inv_mul A (resMat_posDef hx G).det_pos.ne'.isUnit
  have hline : ∀ a b, HasDerivAt (fun t : ℝ => (resMat x (G + t • H))⁻¹ a b) (D a b) 0 := fun a b => by
    have hG0 : G + (0 : ℝ) • H = G := by simp
    have hdiff : HasFDerivAt (fun G' => (resMat x G')⁻¹ a b)
        (fderiv ℝ (fun G' => (resMat x G')⁻¹ a b) G) (G + (0 : ℝ) • H) := by
      rw [hG0]
      exact ((contDiff_resMat_inv_entry hx a b).differentiable one_ne_zero G).hasFDerivAt
    have hpath : HasDerivAt (fun t : ℝ => G + t • H) H 0 := by
      simpa using (hasDerivAt_const (0 : ℝ) G).fun_add ((hasDerivAt_id (0 : ℝ)).smul_const H)
    exact hdiff.comp_hasDerivAt 0 hpath
  have hprod0 : dA * Ai + A * D = 0 := by
    ext a b
    have hconst : (fun t : ℝ => ∑ k : κ, resMat x (G + t • H) a k * (resMat x (G + t • H))⁻¹ k b) =
        fun _ => (1 : Matrix κ κ ℝ) a b := by
      ext t
      change (resMat x (G + t • H) * (resMat x (G + t • H))⁻¹) a b = (1 : Matrix κ κ ℝ) a b
      rw [Matrix.mul_nonsing_inv _ (resMat_posDef hx _).det_pos.ne'.isUnit]
    have hd1 : HasDerivAt
        (fun t : ℝ => ∑ k : κ, resMat x (G + t • H) a k * (resMat x (G + t • H))⁻¹ k b)
        (∑ k : κ, (dA a k * Ai k b + A a k * D k b)) 0 := by
      refine HasDerivAt.fun_sum fun k _ => ?_
      convert (hasDerivAt_resMat_line x G H a k).fun_mul (hline k b) using 1
      simp [A, Ai, dA]
    have hd2 : HasDerivAt
        (fun t : ℝ => ∑ k : κ, resMat x (G + t • H) a k * (resMat x (G + t • H))⁻¹ k b) 0 0 := by
      rw [hconst]; exact hasDerivAt_const (0 : ℝ) _
    have h0 := hd1.unique hd2
    simpa [Matrix.add_apply, Matrix.mul_apply, Finset.sum_add_distrib] using h0
  have h1 : Ai * (dA * Ai + A * D) = 0 := by rw [hprod0, Matrix.mul_zero]
  rw [Matrix.mul_add, ← Matrix.mul_assoc Ai A D, hAiA, Matrix.one_mul] at h1
  calc D = -(Ai * (dA * Ai)) := eq_neg_of_add_eq_zero_right h1
    _ = -(Ai * dA * Ai) := by rw [Matrix.mul_assoc]

private lemma fderiv_stieltjesFn [Nonempty ι] [Nonempty κ] {x : ℝ} (hx : 0 < x) (G H : ι × κ → ℝ) :
    fderiv ℝ (stieltjesFn x) G H =
      -2 * (Fintype.card κ : ℝ)⁻¹ * trace ((Xc H)ᵀ * (Xc G) * (resMat x G)⁻¹ * (resMat x G)⁻¹) := by
  set Ai := (resMat x G)⁻¹
  have hAiT : Aiᵀ = Ai := resMat_inv_symm x G
  have heq : stieltjesFn (ι := ι) (κ := κ) x =
      fun G' => (Fintype.card κ : ℝ)⁻¹ * ∑ a : κ, (resMat x G')⁻¹ a a := by
    ext G'; rw [stieltjesFn_eq_trace hx]; rfl
  have hdiff : ∀ a : κ, DifferentiableAt ℝ (fun G' => (resMat x G')⁻¹ a a) G := fun a =>
    (contDiff_resMat_inv_entry hx a a).differentiable one_ne_zero G
  have hf : fderiv ℝ (stieltjesFn x) G H =
      (Fintype.card κ : ℝ)⁻¹ * ∑ a : κ, fderiv ℝ (fun G' => (resMat x G')⁻¹ a a) G H := by
    rw [heq, fderiv_const_mul (DifferentiableAt.fun_sum fun a _ => hdiff a),
      fderiv_fun_sum fun a _ => hdiff a]
    simp [smul_eq_mul]
  rw [hf]
  have hD := fderiv_resMat_inv hx G H
  have htr : ∑ a : κ, fderiv ℝ (fun G' => (resMat x G')⁻¹ a a) G H =
      -trace (Ai * ((Xc H)ᵀ * (Xc G) + (Xc G)ᵀ * (Xc H)) * Ai) := by
    have h1 : ∀ a : κ, fderiv ℝ (fun G' => (resMat x G')⁻¹ a a) G H =
        -(Ai * ((Xc H)ᵀ * (Xc G) + (Xc G)ᵀ * (Xc H)) * Ai) a a := fun a =>
      congrFun (congrFun hD a) a
    simp_rw [h1, Finset.sum_neg_distrib]; rfl
  rw [htr]
  have htr1 : trace (Ai * ((Xc H)ᵀ * (Xc G)) * Ai) =
      trace ((Xc H)ᵀ * (Xc G) * Ai * Ai) := by
    calc trace (Ai * ((Xc H)ᵀ * (Xc G)) * Ai)
        = trace (Ai * (Ai * ((Xc H)ᵀ * (Xc G)))) := Matrix.trace_mul_comm _ _
      _ = trace ((Ai * Ai) * ((Xc H)ᵀ * (Xc G))) := by rw [Matrix.mul_assoc]
      _ = trace (((Xc H)ᵀ * (Xc G)) * (Ai * Ai)) := Matrix.trace_mul_comm _ _
      _ = trace ((Xc H)ᵀ * (Xc G) * Ai * Ai) := by simp only [Matrix.mul_assoc]
  have htr2 : trace (Ai * ((Xc G)ᵀ * (Xc H)) * Ai) =
      trace ((Xc H)ᵀ * (Xc G) * Ai * Ai) := by
    rw [← Matrix.trace_transpose]
    have hsym : (Ai * ((Xc G)ᵀ * (Xc H)) * Ai)ᵀ = Ai * ((Xc H)ᵀ * (Xc G)) * Ai := by
      simp only [Matrix.transpose_mul, hAiT, Matrix.transpose_transpose, Matrix.mul_assoc]
    rw [hsym, htr1]
  rw [Matrix.mul_add, Matrix.add_mul, Matrix.trace_add, htr1, htr2]
  ring

private lemma fderiv_stieltjesFn_single [Nonempty ι] [Nonempty κ] {x : ℝ} (hx : 0 < x)
    (G : ι × κ → ℝ) (i : ι) (j : κ) :
    fderiv ℝ (stieltjesFn x) G (Pi.single (i, j) 1) =
      -2 * ((Fintype.card κ : ℝ) * Real.sqrt (Fintype.card κ : ℝ))⁻¹ *
        ((Xc G) * (resMat x G)⁻¹ * (resMat x G)⁻¹) i j := by
  rw [fderiv_stieltjesFn hx]
  set B : Matrix ι κ ℝ := (Xc G) * (resMat x G)⁻¹ * (resMat x G)⁻¹
  have htr : trace ((Xc (Pi.single (i, j) 1))ᵀ * B) =
      (Real.sqrt (Fintype.card κ : ℝ))⁻¹ * B i j := by
    simp only [trace, Matrix.diag_apply, Matrix.mul_apply, transpose_apply, Xc]
    rw [Finset.sum_eq_single j]
    · rw [Finset.sum_eq_single i]
      · simp [Pi.single_eq_same]
      · intro i' _ hi'
        simp [Pi.single_eq_of_ne (show (i', j) ≠ (i, j) from fun h => hi' (Prod.mk.inj h).1)]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    · intro j' _ hj'
      refine Finset.sum_eq_zero fun i' _ => ?_
      simp [Pi.single_eq_of_ne (show (i', j') ≠ (i, j) from fun h => hj' (Prod.mk.inj h).2)]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  have hassoc : (Xc (Pi.single (i, j) 1))ᵀ * Xc G * (resMat x G)⁻¹ * (resMat x G)⁻¹ =
      (Xc (Pi.single (i, j) 1))ᵀ * B := by
    simp only [B, Matrix.mul_assoc]
  rw [hassoc, htr]
  ring

/-- Deterministic gradient bound: `∑_{i,j} (∂_{ij} S(esd(Xc G), x))² ≤ 4 / (p² x³)`. -/
theorem sum_pd_stieltjes_le [Nonempty ι] [Nonempty κ] {x : ℝ} (hx : 0 < x) (G : ι × κ → ℝ) :
    ∑ c : ι × κ, (fderiv ℝ (stieltjesFn x) G (Pi.single c 1)) ^ 2 ≤
      4 / ((Fintype.card κ : ℝ) ^ 2 * x ^ 3) := by
  have hp : (0 : ℝ) < Fintype.card κ := Nat.cast_pos.2 Fintype.card_pos
  set X := Xc G
  set A := resMat x G
  set Ai := A⁻¹
  have hAiT : Aiᵀ = Ai := resMat_inv_symm x G
  set B : Matrix ι κ ℝ := X * Ai * Ai
  have hsum : ∑ c : ι × κ, (fderiv ℝ (stieltjesFn x) G (Pi.single c 1)) ^ 2 =
      4 / (Fintype.card κ : ℝ) ^ 3 * trace (Bᵀ * B) := by
    rw [Fintype.sum_prod_type]
    have hterm : ∀ i j, (fderiv ℝ (stieltjesFn x) G (Pi.single (i, j) 1)) ^ 2 =
        4 / (Fintype.card κ : ℝ) ^ 3 * (B i j) ^ 2 := fun i j => by
      rw [fderiv_stieltjesFn_single hx]
      have hsq : Real.sqrt (Fintype.card κ : ℝ) ^ 2 = (Fintype.card κ : ℝ) := Real.sq_sqrt hp.le
      rw [mul_pow, mul_pow, inv_pow, mul_pow, hsq]
      ring
    simp_rw [hterm, ← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    simp [trace, Matrix.mul_apply, sq]
  rw [hsum]
  -- Spectral decomposition of `Xᵀ * X` to bound `trace (Bᵀ * B) ≤ p / x³`
  have htrB : trace (Bᵀ * B) ≤ (Fintype.card κ : ℝ) / x ^ 3 := by
    set h := isHermitian_conjTranspose_mul_self X
    set U : Matrix κ κ ℝ := (h.eigenvectorUnitary : Matrix κ κ ℝ)
    have hU_mul : U * Uᵀ = 1 := by
      have := Matrix.mem_unitaryGroup_iff.1 h.eigenvectorUnitary.2
      simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using this
    have hU_tmul : Uᵀ * U = 1 := by
      have := Matrix.mem_unitaryGroup_iff'.1 h.eigenvectorUnitary.2
      simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using this
    have hdiag : Xᵀ * X = U * diagonal (eig X) * Uᵀ := by
      have hspec : Uᵀ * (Xᵀ * X * U) = diagonal (eig X) := by
        ext i j
        have hv := h.mulVec_eigenvectorBasis j
        have hcol : ∀ k, (Xᵀ * X * U) k j = eig X j * U k j := fun k => by
          have := congrFun hv k
          simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply, U,
            Matrix.IsHermitian.eigenvectorUnitary_apply, eig] using this
        simp only [Matrix.mul_apply, transpose_apply, diagonal_apply]
        calc ∑ k, U k i * (Xᵀ * X * U) k j
            = ∑ k, U k i * (eig X j * U k j) := by simp_rw [hcol]
          _ = eig X j * ∑ k, U k i * U k j := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
          _ = eig X j * (Uᵀ * U) i j := rfl
          _ = _ := by rw [hU_tmul, Matrix.one_apply]; split_ifs with hij <;> simp [hij]
      calc Xᵀ * X = (U * Uᵀ) * (Xᵀ * X) * (U * Uᵀ) := by rw [hU_mul, Matrix.one_mul, Matrix.mul_one]
        _ = U * (Uᵀ * (Xᵀ * X * U)) * Uᵀ := by simp only [Matrix.mul_assoc]
        _ = U * diagonal (eig X) * Uᵀ := by rw [hspec]
    have hA_diag : A = U * diagonal (fun j => eig X j + x) * Uᵀ := by
      simp only [A, resMat, X, hdiag]
      have h1 : x • (1 : Matrix κ κ ℝ) = U * diagonal (fun _ => x) * Uᵀ := by
        rw [show diagonal (fun _ : κ => x) = x • (1 : Matrix κ κ ℝ) by
          ext i j; simp [diagonal_apply, Matrix.one_apply],
          Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hU_mul]
      rw [h1, ← Matrix.add_mul, ← Matrix.mul_add, ← diagonal_add]
    have hAi_diag : Ai = U * diagonal (fun j => (eig X j + x)⁻¹) * Uᵀ := by
      have hprod : A * (U * diagonal (fun j => (eig X j + x)⁻¹) * Uᵀ) = 1 := by
        rw [hA_diag]
        calc U * diagonal (fun j => eig X j + x) * Uᵀ * (U * diagonal (fun j => (eig X j + x)⁻¹) * Uᵀ)
            = U * diagonal (fun j => eig X j + x) * (Uᵀ * U) * diagonal (fun j => (eig X j + x)⁻¹) * Uᵀ := by
              simp only [Matrix.mul_assoc]
          _ = U * (diagonal (fun j => eig X j + x) * diagonal (fun j => (eig X j + x)⁻¹)) * Uᵀ := by
              rw [hU_tmul, Matrix.mul_one]; simp only [Matrix.mul_assoc]
          _ = U * 1 * Uᵀ := by
              congr 2; ext i j
              simp only [diagonal_mul_diagonal, Matrix.one_apply, diagonal_apply]
              split_ifs with hij
              · subst hij; exact mul_inv_cancel₀ (add_pos_of_nonneg_of_pos (eig_nonneg X i) hx).ne'
              · rfl
          _ = 1 := by rw [Matrix.mul_one, hU_mul]
      have hAiA : Ai * A = 1 := Matrix.nonsing_inv_mul A (resMat_posDef hx G).det_pos.ne'.isUnit
      calc Ai = Ai * 1 := (Matrix.mul_one _).symm
        _ = Ai * (A * (U * diagonal (fun j => (eig X j + x)⁻¹) * Uᵀ)) := by rw [hprod]
        _ = (Ai * A) * (U * diagonal (fun j => (eig X j + x)⁻¹) * Uᵀ) := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [hAiA, Matrix.one_mul]
    have hBB : Bᵀ * B = U * diagonal (fun j => eig X j * (eig X j + x)⁻¹ ^ 4) * Uᵀ := by
      have hBtB : Bᵀ * B = Ai * Ai * (Xᵀ * X) * Ai * Ai := by
        simp only [B, Matrix.transpose_mul, hAiT, Matrix.mul_assoc]
      have hUconj : ∀ f g : κ → ℝ,
          (U * diagonal f * Uᵀ) * (U * diagonal g * Uᵀ) = U * diagonal (fun j => f j * g j) * Uᵀ :=
        fun f g => by
          calc (U * diagonal f * Uᵀ) * (U * diagonal g * Uᵀ)
              = U * diagonal f * (Uᵀ * U) * diagonal g * Uᵀ := by simp only [Matrix.mul_assoc]
            _ = U * (diagonal f * diagonal g) * Uᵀ := by
                rw [hU_tmul, Matrix.mul_one]; simp only [Matrix.mul_assoc]
            _ = _ := by rw [diagonal_mul_diagonal]
      rw [hBtB, hAi_diag, hdiag, hUconj, hUconj, hUconj, hUconj]
      congr 2; congr 1; ext j; ring
    have htr_eq : trace (Bᵀ * B) = ∑ j : κ, eig X j * (eig X j + x)⁻¹ ^ 4 := by
      rw [hBB, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hU_tmul, Matrix.one_mul]
      simp [trace]
    rw [htr_eq]
    calc ∑ j : κ, eig X j * (eig X j + x)⁻¹ ^ 4
        ≤ ∑ _j : κ, x⁻¹ ^ 3 := by
          refine Finset.sum_le_sum fun j _ => ?_
          have hl : 0 ≤ eig X j := eig_nonneg X j
          have hpos : 0 < eig X j + x := by linarith
          have h1 : eig X j ≤ eig X j + x := by linarith
          have h2 : (eig X j + x)⁻¹ ≤ x⁻¹ := inv_anti₀ hx (by linarith)
          calc eig X j * (eig X j + x)⁻¹ ^ 4
              ≤ (eig X j + x) * (eig X j + x)⁻¹ ^ 4 := by gcongr
            _ = (eig X j + x)⁻¹ ^ 3 := by field_simp [hpos.ne']
            _ ≤ x⁻¹ ^ 3 := pow_le_pow_left₀ (by positivity) h2 3
      _ = (Fintype.card κ : ℝ) / x ^ 3 := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, inv_pow, div_eq_mul_inv]
  calc 4 / (Fintype.card κ : ℝ) ^ 3 * trace (Bᵀ * B)
      ≤ 4 / (Fintype.card κ : ℝ) ^ 3 * ((Fintype.card κ : ℝ) / x ^ 3) := by gcongr
    _ = 4 / ((Fintype.card κ : ℝ) ^ 2 * x ^ 3) := by field_simp [hp.ne', hx.ne']

/-- Helper: reindexing `gaussPi (M + 1)` to `Pg ι κ` via `e : ι × κ ≃ Fin (M + 1)` is measure-preserving. -/
private lemma mp_reindex {M : ℕ} (e : (ι × κ) ≃ Fin (M + 1)) :
    MeasurePreserving (fun g : Fin (M + 1) → ℝ => g ∘ e) (gaussPi (M + 1)) (Pg ι κ) := by
  have h := MeasureTheory.measurePreserving_piCongrLeft (fun _ : ι × κ => gaussianReal 0 1) e.symm
  have heq : (⇑(MeasurableEquiv.piCongrLeft (fun _ : ι × κ => ℝ) e.symm)) =
      fun g : Fin (M + 1) → ℝ => g ∘ e := by
    ext g c
    simp [MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft_apply_eq_cast]
  rwa [heq] at h

/-- **Variance bound for the Stieltjes transform** via `C¹` Gaussian Poincaré (`gpi_lpoincare`):
`Var(S(esd(Xc G), x)) ≤ (π² / 2) / (p² x³)`. -/
theorem var_stieltjes_le [Nonempty ι] [Nonempty κ] {x : ℝ} (hx : 0 < x) :
    variance (stieltjesFn (ι := ι) (κ := κ) x) (Pg ι κ) ≤
      (Real.pi ^ 2 / 2) / ((Fintype.card κ : ℝ) ^ 2 * x ^ 3) := by
  have hcard : 0 < Fintype.card (ι × κ) := Fintype.card_pos
  set M := Fintype.card (ι × κ) - 1
  have hM : M + 1 = Fintype.card (ι × κ) := Nat.sub_add_cancel hcard
  let e : (ι × κ) ≃ Fin (M + 1) := (Fintype.equivFin (ι × κ)).trans (finCongr hM.symm)
  let F : (Fin (M + 1) → ℝ) → ℝ := fun g => stieltjesFn x (g ∘ e)
  have hmp : MeasurePreserving (fun g : Fin (M + 1) → ℝ => g ∘ e) (gaussPi (M + 1)) (Pg ι κ) :=
    mp_reindex e
  let L : (Fin (M + 1) → ℝ) →L[ℝ] (ι × κ → ℝ) :=
    ContinuousLinearMap.pi fun c : ι × κ => ContinuousLinearMap.proj (R := ℝ) (e c)
  have hL_apply : ∀ g, L g = g ∘ e := fun g => rfl
  have hF_eq : F = stieltjesFn x ∘ L := rfl
  have hF_cd : ContDiff ℝ 1 F := by rw [hF_eq]; exact (contDiff_stieltjesFn hx).comp L.contDiff
  have hF_bdd : ∀ g, |F g| ≤ x⁻¹ := fun g => by
    have h0 : 0 ≤ F g := S_nonneg _ hx
    have h1 : F g ≤ x⁻¹ := by
      show ∫ l, res x l ∂(esd (Xc (g ∘ e)) : Measure ℝ≥0) ≤ x⁻¹
      calc ∫ l, res x l ∂(esd (Xc (g ∘ e)) : Measure ℝ≥0)
          ≤ ∫ _, x⁻¹ ∂(esd (Xc (g ∘ e)) : Measure ℝ≥0) :=
            integral_mono_of_nonneg (ae_of_all _ fun l => (res_pos hx l).le) (integrable_const _)
              (ae_of_all _ fun l => res_le hx l)
        _ = x⁻¹ := by simp
    rwa [abs_of_nonneg h0]
  have hF_mem : MemLp F 2 (gaussPi (M + 1)) :=
    MemLp.of_bound hF_cd.continuous.aestronglyMeasurable x⁻¹ (ae_of_all _ fun g => by
      rw [Real.norm_eq_abs]; exact hF_bdd g)
  have hvar_eq : variance (stieltjesFn x) (Pg ι κ) = variance F (gaussPi (M + 1)) := by
    rw [← hmp.map_eq, variance_map ((contDiff_stieltjesFn hx).continuous.aemeasurable)
      hmp.measurable.aemeasurable]
    rfl
  rw [hvar_eq]
  set μ := gaussPi (M + 1)
  have hvar_dbl : 2 * variance F μ = ∫ g, (∫ g', (F g' - F g) ^ 2 ∂μ) ∂μ := by
    have hFi : Integrable F μ := hF_mem.integrable one_le_two
    have hF2 : Integrable (fun g => F g ^ 2) μ := hF_mem.integrable_sq
    rw [variance_eq_integral hF_mem.aestronglyMeasurable.aemeasurable]
    have hinner : ∀ g, ∫ g', (F g' - F g) ^ 2 ∂μ =
        (∫ g', F g' ^ 2 ∂μ) - 2 * F g * (∫ g', F g' ∂μ) + F g ^ 2 := fun g => by
      have he : (fun g' => (F g' - F g) ^ 2) = fun g' => (F g' ^ 2 - 2 * F g * F g') + F g ^ 2 := by
        ext g'; ring
      have h1 : Integrable (fun g' => F g' ^ 2 - 2 * F g * F g') μ :=
        hF2.sub (hFi.const_mul (2 * F g))
      rw [he, integral_add h1 (integrable_const (F g ^ 2)), integral_sub hF2 (hFi.const_mul (2 * F g)),
        MeasureTheory.integral_const_mul, integral_const, probReal_univ, one_smul]
    simp_rw [hinner]
    have h2 : Integrable (fun g => (∫ g', F g' ^ 2 ∂μ) - 2 * F g * (∫ g', F g' ∂μ)) μ := by
      have hmul : Integrable (fun g => 2 * F g * ∫ g', F g' ∂μ) μ :=
        (hFi.const_mul 2).mul_const (∫ g', F g' ∂μ)
      exact (integrable_const _).sub hmul
    rw [integral_add h2 hF2, integral_sub (integrable_const _) ((hFi.const_mul 2).mul_const _),
      integral_const, probReal_univ, one_smul, integral_mul_const, MeasureTheory.integral_const_mul]
    have hvar_exp : ∫ g, (F g - ∫ y, F y ∂μ) ^ 2 ∂μ =
        (∫ g, F g ^ 2 ∂μ) - (∫ g, F g ∂μ) ^ 2 := by
      have he : (fun g => (F g - ∫ y, F y ∂μ) ^ 2) =
          fun g => (F g ^ 2 - (2 * ∫ y, F y ∂μ) * F g) + (∫ y, F y ∂μ) ^ 2 := by
        ext g; ring
      have h3 : Integrable (fun g => F g ^ 2 - (2 * ∫ y, F y ∂μ) * F g) μ :=
        hF2.sub (hFi.const_mul (2 * ∫ y, F y ∂μ))
      rw [he, integral_add h3 (integrable_const _), integral_sub hF2 (hFi.const_mul _),
        MeasureTheory.integral_const_mul, integral_const, probReal_univ, one_smul]
      ring
    rw [hvar_exp]; ring
  have hpd_sum : ∀ g : Fin (M + 1) → ℝ,
      ∑ c : Fin (M + 1), pd F c g ^ 2 ≤ 4 / ((Fintype.card κ : ℝ) ^ 2 * x ^ 3) := fun g => by
    have hpd_eq : ∀ c : Fin (M + 1), pd F c g =
        fderiv ℝ (stieltjesFn x) (g ∘ e) (Pi.single (e.symm c) 1) := fun c => by
      unfold pd
      have hfd : fderiv ℝ F g = (fderiv ℝ (stieltjesFn x) (L g)).comp L := by
        rw [hF_eq]
        exact (((contDiff_stieltjesFn hx).differentiable one_ne_zero (L g)).hasFDerivAt.comp g
          L.hasFDerivAt).fderiv
      rw [hfd, ContinuousLinearMap.comp_apply, hL_apply]
      congr 1
      ext a
      change (Pi.single c (1 : ℝ) : Fin (M + 1) → ℝ) (e a) = (Pi.single (e.symm c) (1 : ℝ) : ι × κ → ℝ) a
      simp only [Pi.single_apply]
      by_cases h : e a = c
      · have : a = e.symm c := by rw [← h, Equiv.symm_apply_apply]
        simp [h, this]
      · have : a ≠ e.symm c := fun ha => h (by rw [ha, Equiv.apply_symm_apply])
        simp [h, this]
    simp_rw [hpd_eq]
    rw [Equiv.sum_comp e.symm (fun a => (fderiv ℝ (stieltjesFn x) (g ∘ e) (Pi.single a 1)) ^ 2)]
    exact sum_pd_stieltjes_le hx (g ∘ e)
  have hpoinc := gpi_lpoincare hF_cd
  set B := 4 / ((Fintype.card κ : ℝ) ^ 2 * x ^ 3)
  have hB : 0 ≤ B := by positivity
  have hle_enn : ∫⁻ g, (∫⁻ g', ‖F g' - F g‖ₑ ^ 2 ∂μ) ∂μ ≤
      ENNReal.ofReal (Real.pi ^ 2 / 4 * B) := by
    refine hpoinc.trans ?_
    have hrhs : ∫⁻ g, ENNReal.ofReal (∑ c, pd F c g ^ 2) ∂μ ≤ ENNReal.ofReal B := by
      calc ∫⁻ g, ENNReal.ofReal (∑ c, pd F c g ^ 2) ∂μ
          ≤ ∫⁻ _, ENNReal.ofReal B ∂μ := lintegral_mono fun g => ENNReal.ofReal_le_ofReal (hpd_sum g)
        _ = ENNReal.ofReal B := by simp
    rw [ENNReal.ofReal_mul (by positivity)]
    gcongr
  have hdbl_eq : ENNReal.ofReal (∫ g, (∫ g', (F g' - F g) ^ 2 ∂μ) ∂μ) =
      ∫⁻ g, (∫⁻ g', ‖F g' - F g‖ₑ ^ 2 ∂μ) ∂μ := by
    have hinner_eq : ∀ g, ENNReal.ofReal (∫ g', (F g' - F g) ^ 2 ∂μ) =
        ∫⁻ g', ‖F g' - F g‖ₑ ^ 2 ∂μ := fun g => by
      have hi : Integrable (fun g' => (F g' - F g) ^ 2) μ :=
        (hF_mem.sub (memLp_const (F g))).integrable_sq
      rw [ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun g' => sq_nonneg _)]
      refine lintegral_congr fun g' => ?_
      rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
    have houter_int : Integrable (fun g => ∫ g', (F g' - F g) ^ 2 ∂μ) μ := by
      refine Integrable.of_bound ?_ ((2 * x⁻¹) ^ 2) (ae_of_all _ fun g => ?_)
      · have hmeas : Measurable (fun p : (Fin (M + 1) → ℝ) × (Fin (M + 1) → ℝ) => (F p.2 - F p.1) ^ 2) :=
          ((hF_cd.continuous.comp continuous_snd).sub (hF_cd.continuous.comp continuous_fst)).pow 2
            |>.measurable
        exact hmeas.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
      · rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ => sq_nonneg _)]
        calc ∫ g', (F g' - F g) ^ 2 ∂μ
            ≤ ∫ _, (2 * x⁻¹) ^ 2 ∂μ := by
              refine integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _) (integrable_const _)
                (ae_of_all _ fun g' => ?_)
              have hsub : |F g' - F g| ≤ 2 * x⁻¹ := by
                calc |F g' - F g| ≤ |F g'| + |F g| := abs_sub _ _
                  _ ≤ x⁻¹ + x⁻¹ := add_le_add (hF_bdd g') (hF_bdd g)
                  _ = 2 * x⁻¹ := by ring
              change (F g' - F g) ^ 2 ≤ (2 * x⁻¹) ^ 2
              rw [← sq_abs (F g' - F g)]
              exact pow_le_pow_left₀ (abs_nonneg _) hsub 2
          _ = (2 * x⁻¹) ^ 2 := by simp
    rw [ofReal_integral_eq_lintegral_ofReal houter_int
      (ae_of_all _ fun g => integral_nonneg fun _ => sq_nonneg _)]
    exact lintegral_congr hinner_eq
  rw [← hdbl_eq] at hle_enn
  have hreal : ∫ g, (∫ g', (F g' - F g) ^ 2 ∂μ) ∂μ ≤ Real.pi ^ 2 / 4 * B :=
    (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hle_enn
  rw [← hvar_dbl] at hreal
  have : variance F μ ≤ Real.pi ^ 2 / 8 * B := by linarith
  calc variance F μ ≤ Real.pi ^ 2 / 8 * B := this
    _ = (Real.pi ^ 2 / 2) / ((Fintype.card κ : ℝ) ^ 2 * x ^ 3) := by simp only [B]; ring

end StieltjesPoincare

/-! ### `O(1/p²)` tail bounds for the first moment and the Stieltjes transform -/

section Tails

/-- Moment tail bound: `P(esd (Xc G) ∉ mom (α + 1)) ≤ 4 α / p²`. -/
theorem moment_tail_le {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    [Nonempty ι] [Nonempty κ] {α : ℝ} (hα : 0 < α) (hcard : (Fintype.card ι : ℝ) = α * Fintype.card κ) :
    Pg ι κ {G | esd (Xc G) ∉ mom (Real.toNNReal (α + 1))} ≤
      ENNReal.ofReal (4 * α / (Fintype.card κ : ℝ) ^ 2) := by
  have hp : (0 : ℝ) < Fintype.card κ := Nat.cast_pos.2 Fintype.card_pos
  have hcard_prod : 0 < Fintype.card (ι × κ) := Fintype.card_pos
  set M := Fintype.card (ι × κ) - 1
  have hM : M + 1 = Fintype.card (ι × κ) := Nat.sub_add_cancel hcard_prod
  let e : (ι × κ) ≃ Fin (M + 1) := (Fintype.equivFin (ι × κ)).trans (finCongr hM.symm)
  have hmp : MeasurePreserving (fun g : Fin (M + 1) → ℝ => g ∘ e) (gaussPi (M + 1)) (Pg ι κ) :=
    mp_reindex e
  have hmom_iff : ∀ G : ι × κ → ℝ,
      esd (Xc G) ∉ mom (Real.toNNReal (α + 1)) →
      (Fintype.card κ : ℝ) ^ 2 ≤ |∑ c : ι × κ, G c ^ 2 - (Fintype.card (ι × κ) : ℝ)| := fun G hG => by
    have hnot : ¬ (∫⁻ l, (l : ℝ≥0∞) ∂(esd (Xc G) : Measure ℝ≥0) ≤
        (Real.toNNReal (α + 1) : ℝ≥0∞)) := hG
    rw [lintegral_esd] at hnot
    have hgt : α + 1 < (Fintype.card κ : ℝ)⁻¹ * ∑ i : ι, ∑ j : κ, Xc G i j ^ 2 := by
      by_contra hle
      push Not at hle
      apply hnot
      have hcoe : (Real.toNNReal (α + 1) : ℝ≥0∞) = ENNReal.ofReal (α + 1) := rfl
      rw [hcoe]
      exact ENNReal.ofReal_le_ofReal hle
    have hsum_eq : (Fintype.card κ : ℝ)⁻¹ * ∑ i : ι, ∑ j : κ, Xc G i j ^ 2 =
        ((Fintype.card κ : ℝ) ^ 2)⁻¹ * ∑ c : ι × κ, G c ^ 2 := by
      rw [Fintype.sum_prod_type]
      simp only [Xc, mul_pow, inv_pow, Real.sq_sqrt hp.le, ← Finset.mul_sum]
      ring
    rw [hsum_eq] at hgt
    have hprod_card : (Fintype.card (ι × κ) : ℝ) = α * (Fintype.card κ : ℝ) ^ 2 := by
      rw [Fintype.card_prod, Nat.cast_mul, hcard]; ring
    have hgt2 : (α + 1) * (Fintype.card κ : ℝ) ^ 2 < ∑ c : ι × κ, G c ^ 2 := by
      have := mul_lt_mul_of_pos_right hgt (sq_pos_of_pos hp)
      rwa [mul_comm (((Fintype.card κ : ℝ) ^ 2)⁻¹), mul_assoc, inv_mul_cancel₀ (sq_pos_of_pos hp).ne',
        mul_one] at this
    rw [hprod_card]
    have : (Fintype.card κ : ℝ) ^ 2 ≤ ∑ c : ι × κ, G c ^ 2 - α * (Fintype.card κ : ℝ) ^ 2 := by linarith
    exact this.trans (le_abs_self _)
  have hchi := chi_conc (N := M) (id : Fin (M + 1) → Fin (M + 1)) Function.injective_id
    (c := (Fintype.card κ : ℝ) ^ 2) (sq_pos_of_pos hp)
  have hchi_enn : gaussPi (M + 1)
      {g | (Fintype.card κ : ℝ) ^ 2 ≤ |∑ c : Fin (M + 1), g c ^ 2 - ((M + 1 : ℕ) : ℝ)|} ≤
      ENNReal.ofReal (4 * α / (Fintype.card κ : ℝ) ^ 2) := by
    have h1 : (gaussPi (M + 1)).real
        {g | (Fintype.card κ : ℝ) ^ 2 ≤ |∑ c : Fin (M + 1), g c ^ 2 - ((M + 1 : ℕ) : ℝ)|} ≤
        4 * α / (Fintype.card κ : ℝ) ^ 2 := by
      have hcard_eq : ((M + 1 : ℕ) : ℝ) = α * (Fintype.card κ : ℝ) ^ 2 := by
        rw [hM, Fintype.card_prod, Nat.cast_mul, hcard]; ring
      have heq_set : {x : Fin (M + 1) → ℝ | (Fintype.card κ : ℝ) ^ 2 ≤ |chi id x - ((M + 1 : ℕ) : ℝ)|} =
          {g : Fin (M + 1) → ℝ | (Fintype.card κ : ℝ) ^ 2 ≤ |∑ c : Fin (M + 1), g c ^ 2 - ((M + 1 : ℕ) : ℝ)|} := by
        ext g; simp [chi]
      rw [heq_set] at hchi
      refine hchi.trans (le_of_eq ?_)
      rw [hcard_eq]; field_simp [hp.ne']
    rw [← ENNReal.ofReal_toReal (measure_ne_top (gaussPi (M + 1)) _)]
    exact ENNReal.ofReal_le_ofReal h1
  have hmeas_mom : MeasurableSet {G : ι × κ → ℝ | esd (Xc G) ∉ mom (Real.toNNReal (α + 1))} := by
    have hcont : Continuous fun G : ι × κ → ℝ => (Fintype.card κ : ℝ)⁻¹ * ∑ i : ι, ∑ j : κ, Xc G i j ^ 2 :=
      continuous_const.mul (continuous_finsetSum (Finset.univ : Finset ι) fun i _ =>
        continuous_finsetSum (Finset.univ : Finset κ) fun j _ => ((contDiff_Xc i j).continuous).pow 2)
    have heq : {G : ι × κ → ℝ | esd (Xc G) ∉ mom (Real.toNNReal (α + 1))} =
        {G : ι × κ → ℝ | α + 1 < (Fintype.card κ : ℝ)⁻¹ * ∑ i : ι, ∑ j : κ, Xc G i j ^ 2} := by
      ext G
      simp only [Set.mem_ofPred_eq, mom, lintegral_esd]
      have hcoe : (Real.toNNReal (α + 1) : ℝ≥0∞) = ENNReal.ofReal (α + 1) := rfl
      rw [hcoe, ENNReal.ofReal_le_ofReal_iff (by positivity)]
      exact not_le
    rw [heq]
    exact (isOpen_lt continuous_const hcont).measurableSet
  rw [← hmp.measure_preimage hmeas_mom.nullMeasurableSet]
  refine (measure_mono fun g hg => ?_).trans hchi_enn
  have h1 := hmom_iff (g ∘ e) hg
  have hsum : ∑ c : ι × κ, (g (e c)) ^ 2 = ∑ c : Fin (M + 1), g c ^ 2 :=
    Equiv.sum_comp e (fun c => g c ^ 2)
  have hcardM : (Fintype.card (ι × κ) : ℝ) = ((M + 1 : ℕ) : ℝ) := by exact_mod_cast hM.symm
  change (Fintype.card κ : ℝ) ^ 2 ≤ |∑ c : Fin (M + 1), g c ^ 2 - ((M + 1 : ℕ) : ℝ)|
  rw [← hsum, ← hcardM]
  exact h1

/-- Unified Marchenko–Pastur convergence in probability for all `α > 0`. -/
theorem marchenko_pastur_all {α : ℝ} (hα : 0 < α) {N M : ℕ → ℕ} (hN : ∀ n, 1 ≤ N n)
    (hNM : ∀ n, (N n : ℝ) = α * M n) (hlim : Tendsto N atTop atTop) (f : ℝ≥0 →ᵇ ℝ) {τ : ℝ}
    (hτ : 0 < τ) :
    Tendsto (fun n =>
      have : Nonempty (Fin (M n)) := ⟨⟨0, by
        by_contra h
        have h0 : M n = 0 := Nat.eq_zero_of_not_pos h
        have := hNM n
        rw [h0, Nat.cast_zero, mul_zero] at this
        exact (Nat.cast_pos.2 (Nat.lt_of_lt_of_le Nat.zero_lt_one (hN n))).ne' this⟩⟩
      Pg (Fin (N n)) (Fin (M n))
        {G | τ ≤ |∫ l, f l ∂(esd (Xc G) : Measure ℝ≥0) - ∫ l, f l ∂(mpMeasure α)|})
      atTop (𝓝 0) := by
  by_cases hα1 : 1 ≤ α
  · let μ : ProbabilityMeasure ℝ≥0 := ⟨mpMeasure α, mpMeasure_isProbability hα⟩
    exact marchenko_pastur hα1 hN hNM hlim (μ := μ) (isMP_mpMeasure hα) f hτ
  · have hMlim : Tendsto M atTop atTop := by
      rw [tendsto_atTop_atTop] at hlim ⊢
      intro b
      obtain ⟨N₀, hN₀⟩ := hlim (Nat.ceil (α * b))
      refine ⟨N₀, fun n hn => ?_⟩
      have h1 : (Nat.ceil (α * b) : ℝ) ≤ (N n : ℝ) := Nat.cast_le.2 (hN₀ n hn)
      have h2 : α * (b : ℝ) ≤ α * (M n : ℝ) := (Nat.le_ceil _).trans (h1.trans (hNM n).le)
      exact Nat.cast_le.1 (le_of_mul_le_mul_left h2 hα)
    exact marchenko_pastur_lt_one hα (not_le.1 hα1) hN hNM hMlim f hτ

/-- Mean convergence of the Stieltjes transform for all `α > 0`. -/
lemma stieltjes_mean_tendsto {α : ℝ} (hα : 0 < α) {N M : ℕ → ℕ} (hN : ∀ n, 1 ≤ N n)
    (hNM : ∀ n, (N n : ℝ) = α * M n) (hlim : Tendsto N atTop atTop) {x : ℝ} (hx : 0 < x) :
    Tendsto (fun n =>
      have : Nonempty (Fin (M n)) := ⟨⟨0, by
        by_contra h
        have h0 : M n = 0 := Nat.eq_zero_of_not_pos h
        have := hNM n
        rw [h0, Nat.cast_zero, mul_zero] at this
        exact (Nat.cast_pos.2 (Nat.lt_of_lt_of_le Nat.zero_lt_one (hN n))).ne' this⟩⟩
      ∫ G, stieltjesFn (ι := Fin (N n)) (κ := Fin (M n)) x G ∂(Pg (Fin (N n)) (Fin (M n))))
      atTop (𝓝 (S (mpMeasure α) x)) := by
  have hMpos : ∀ n, 0 < M n := fun n => by
    by_contra h
    have h0 : M n = 0 := Nat.eq_zero_of_not_pos h
    have := hNM n
    rw [h0, Nat.cast_zero, mul_zero] at this
    exact (Nat.cast_pos.2 (Nat.lt_of_lt_of_le Nat.zero_lt_one (hN n))).ne' this
  have : IsProbabilityMeasure (mpMeasure α) := mpMeasure_isProbability hα
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hprob := marchenko_pastur_all hα hN hNM hlim (resB x hx) (τ := ε / 3) (by linarith)
  have hδ : (0 : ℝ≥0∞) < ENNReal.ofReal (ε / 3 * x) := ENNReal.ofReal_pos.2 (by positivity)
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.1 ((ENNReal.tendsto_nhds_zero.1 hprob) _ hδ)
  refine ⟨N₀, fun n hn => ?_⟩
  have : Nonempty (Fin (N n)) := ⟨⟨0, hN n⟩⟩
  have : Nonempty (Fin (M n)) := ⟨⟨0, hMpos n⟩⟩
  rw [Real.dist_eq]
  set μn := Pg (Fin (N n)) (Fin (M n))
  set F := stieltjesFn (ι := Fin (N n)) (κ := Fin (M n)) x
  set m := S (mpMeasure α) x
  have hm0 : 0 ≤ m := S_nonneg _ hx
  have hm1 : m ≤ x⁻¹ := by
    calc ∫ l, res x l ∂(mpMeasure α) ≤ ∫ _, x⁻¹ ∂(mpMeasure α) :=
          integral_mono_of_nonneg (ae_of_all _ fun l => (res_pos hx l).le) (integrable_const _)
            (ae_of_all _ fun l => res_le hx l)
      _ = x⁻¹ := by simp
  have hF_bdd : ∀ G, 0 ≤ F G ∧ F G ≤ x⁻¹ := fun G =>
    ⟨S_nonneg _ hx, by
      calc ∫ l, res x l ∂(esd (Xc G) : Measure ℝ≥0) ≤ ∫ _, x⁻¹ ∂(esd (Xc G) : Measure ℝ≥0) :=
            integral_mono_of_nonneg (ae_of_all _ fun l => (res_pos hx l).le) (integrable_const _)
              (ae_of_all _ fun l => res_le hx l)
        _ = x⁻¹ := by simp⟩
  have hF_int : Integrable F μn :=
    Integrable.of_bound (contDiff_stieltjesFn hx).continuous.aestronglyMeasurable x⁻¹
      (ae_of_all _ fun G => by rw [Real.norm_eq_abs, abs_of_nonneg (hF_bdd G).1]; exact (hF_bdd G).2)
  set E := {G : Fin (N n) × Fin (M n) → ℝ | ε / 3 ≤ |F G - m|}
  have hE_meas : MeasurableSet E :=
    measurableSet_le measurable_const (((contDiff_stieltjesFn hx).continuous.sub continuous_const).abs).measurable
  have hE_le : μn E ≤ ENNReal.ofReal (ε / 3 * x) := hN₀ n hn
  have hdiff_le : ∀ G, |F G - m| ≤ ε / 3 + x⁻¹ * E.indicator (fun _ => (1 : ℝ)) G := fun G => by
    by_cases hG : G ∈ E
    · rw [Set.indicator_of_mem hG, mul_one]
      have h1 : |F G - m| ≤ x⁻¹ := by
        rw [abs_le]; constructor <;> linarith [(hF_bdd G).1, (hF_bdd G).2]
      linarith
    · rw [Set.indicator_of_notMem hG, mul_zero, add_zero]
      exact (not_le.1 hG).le
  have h1 : |∫ G, F G ∂μn - m| ≤ ∫ G, |F G - m| ∂μn := by
    have : ∫ G, F G ∂μn - m = ∫ G, (F G - m) ∂μn := by
      rw [integral_sub hF_int (integrable_const _), integral_const, probReal_univ, one_smul]
    rw [this]
    exact abs_integral_le_integral_abs
  have h2 : ∫ G, |F G - m| ∂μn ≤ ε / 3 + x⁻¹ * μn.real E := by
    have hind_int : Integrable (fun G => x⁻¹ * E.indicator (fun _ => (1 : ℝ)) G) μn :=
      ((integrable_const (1 : ℝ)).indicator hE_meas).const_mul _
    calc ∫ G, |F G - m| ∂μn
        ≤ ∫ G, (ε / 3 + x⁻¹ * E.indicator (fun _ => (1 : ℝ)) G) ∂μn :=
          integral_mono (hF_int.sub (integrable_const _)).abs ((integrable_const _).add hind_int) hdiff_le
      _ = ε / 3 + x⁻¹ * μn.real E := by
          rw [integral_add (integrable_const _) hind_int, integral_const, probReal_univ, one_smul,
            MeasureTheory.integral_const_mul, MeasureTheory.integral_indicator hE_meas,
            setIntegral_const, smul_eq_mul, mul_one]
  have h3 : μn.real E ≤ ε / 3 * x := by
    rw [measureReal_def]
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) hE_le
  have h4 : x⁻¹ * μn.real E ≤ ε / 3 := by
    calc x⁻¹ * μn.real E ≤ x⁻¹ * (ε / 3 * x) := by gcongr
      _ = ε / 3 := by field_simp [hx.ne']
  linarith [hε]

/-- Eventually `P(|S(esd(Xc G_n), x) - S(mpMeasure α, x)| ≥ τ) ≤ (2 π² / (x³ τ²)) / (M n)²`. -/
lemma stieltjes_tail_eventually {α : ℝ} (hα : 0 < α) {N M : ℕ → ℕ} (hN : ∀ n, 1 ≤ N n)
    (hNM : ∀ n, (N n : ℝ) = α * M n) (hlim : Tendsto N atTop atTop)
    {x : ℝ} (hx : 0 < x) {τ : ℝ} (hτ : 0 < τ) :
    ∀ᶠ n in atTop,
      have : Nonempty (Fin (M n)) := ⟨⟨0, by
        by_contra h
        have h0 : M n = 0 := Nat.eq_zero_of_not_pos h
        have := hNM n
        rw [h0, Nat.cast_zero, mul_zero] at this
        exact (Nat.cast_pos.2 (Nat.lt_of_lt_of_le Nat.zero_lt_one (hN n))).ne' this⟩⟩
      Pg (Fin (N n)) (Fin (M n))
        {G | τ ≤ |S (esd (Xc G) : Measure ℝ≥0) x - S (mpMeasure α) x|} ≤
      ENNReal.ofReal ((2 * Real.pi ^ 2 / (x ^ 3 * τ ^ 2)) * ((M n : ℝ) ^ 2)⁻¹) := by
  have hMpos : ∀ n, 0 < M n := fun n => by
    by_contra h
    have h0 : M n = 0 := Nat.eq_zero_of_not_pos h
    have := hNM n
    rw [h0, Nat.cast_zero, mul_zero] at this
    exact (Nat.cast_pos.2 (Nat.lt_of_lt_of_le Nat.zero_lt_one (hN n))).ne' this
  have hmean := stieltjes_mean_tendsto hα hN hNM hlim hx
  have hev := Filter.eventually_atTop.2 ((Metric.tendsto_atTop.1 hmean) (τ / 2) (by linarith))
  filter_upwards [hev] with n hn
  have : Nonempty (Fin (N n)) := ⟨⟨0, hN n⟩⟩
  have : Nonempty (Fin (M n)) := ⟨⟨0, hMpos n⟩⟩
  rw [Real.dist_eq] at hn
  set μn := Pg (Fin (N n)) (Fin (M n))
  set F := stieltjesFn (ι := Fin (N n)) (κ := Fin (M n)) x
  have hn' : |∫ G', F G' ∂μn - S (mpMeasure α) x| < τ / 2 := hn
  have hsub : {G : Fin (N n) × Fin (M n) → ℝ | τ ≤ |F G - S (mpMeasure α) x|} ⊆
      {G : Fin (N n) × Fin (M n) → ℝ | τ / 2 ≤ |F G - ∫ G', F G' ∂μn|} := fun G hG => by
    have hG' : τ ≤ |F G - S (mpMeasure α) x| := hG
    have htri : |F G - S (mpMeasure α) x| ≤ |F G - ∫ G', F G' ∂μn| + |∫ G', F G' ∂μn - S (mpMeasure α) x| :=
      abs_sub_le _ _ _
    show τ / 2 ≤ |F G - ∫ G', F G' ∂μn|
    linarith
  have hF_bdd : ∀ G, 0 ≤ F G ∧ F G ≤ x⁻¹ := fun G =>
    ⟨S_nonneg _ hx, by
      calc ∫ l, res x l ∂(esd (Xc G) : Measure ℝ≥0) ≤ ∫ _, x⁻¹ ∂(esd (Xc G) : Measure ℝ≥0) :=
            integral_mono_of_nonneg (ae_of_all _ fun l => (res_pos hx l).le) (integrable_const _)
              (ae_of_all _ fun l => res_le hx l)
        _ = x⁻¹ := by simp⟩
  have hF_mem : MemLp F 2 μn :=
    MemLp.of_bound (contDiff_stieltjesFn hx).continuous.aestronglyMeasurable x⁻¹
      (ae_of_all _ fun G => by rw [Real.norm_eq_abs, abs_of_nonneg (hF_bdd G).1]; exact (hF_bdd G).2)
  have hcheb : μn {G | τ / 2 ≤ |F G - ∫ G', F G' ∂μn|} ≤
      ENNReal.ofReal ((4 / τ ^ 2) * variance F μn) := by
    have hsq_mem : Integrable (fun G => (F G - ∫ G', F G' ∂μn) ^ 2) μn :=
      (hF_mem.sub (memLp_const _)).integrable_sq
    have h1 := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun G => sq_nonneg (F G - ∫ G', F G' ∂μn))
      hsq_mem ((τ / 2) ^ 2)
    have hset : {G : Fin (N n) × Fin (M n) → ℝ | τ / 2 ≤ |F G - ∫ G', F G' ∂μn|} ⊆
        {G | (τ / 2) ^ 2 ≤ (F G - ∫ G', F G' ∂μn) ^ 2} := fun G hG => by
      show (τ / 2) ^ 2 ≤ (F G - ∫ G', F G' ∂μn) ^ 2
      rw [← sq_abs (F G - ∫ G', F G' ∂μn)]
      exact pow_le_pow_left₀ (by positivity) hG 2
    have h2 : μn.real {G | τ / 2 ≤ |F G - ∫ G', F G' ∂μn|} ≤ (4 / τ ^ 2) * variance F μn := by
      have h3 : (τ / 2) ^ 2 * μn.real {G | τ / 2 ≤ |F G - ∫ G', F G' ∂μn|} ≤
          variance F μn := by
        rw [variance_eq_integral hF_mem.aestronglyMeasurable.aemeasurable]
        calc (τ / 2) ^ 2 * μn.real {G | τ / 2 ≤ |F G - ∫ G', F G' ∂μn|}
            ≤ (τ / 2) ^ 2 * μn.real {G | (τ / 2) ^ 2 ≤ (F G - ∫ G', F G' ∂μn) ^ 2} :=
              mul_le_mul_of_nonneg_left (measureReal_mono hset) (sq_nonneg _)
          _ ≤ ∫ G, (F G - ∫ G', F G' ∂μn) ^ 2 ∂μn := h1
      have hpos : 0 < (τ / 2) ^ 2 := by positivity
      calc μn.real {G | τ / 2 ≤ |F G - ∫ G', F G' ∂μn|}
          ≤ variance F μn / (τ / 2) ^ 2 := (le_div_iff₀' hpos).2 h3
        _ = (4 / τ ^ 2) * variance F μn := by ring
    rw [← ENNReal.ofReal_toReal (measure_ne_top μn _)]
    exact ENNReal.ofReal_le_ofReal h2
  refine (measure_mono hsub).trans (hcheb.trans (ENNReal.ofReal_le_ofReal ?_))
  have hvar := var_stieltjes_le (ι := Fin (N n)) (κ := Fin (M n)) hx
  simp only [Fintype.card_fin] at hvar
  calc (4 / τ ^ 2) * variance F μn
      ≤ (4 / τ ^ 2) * ((Real.pi ^ 2 / 2) / ((M n : ℝ) ^ 2 * x ^ 3)) :=
        mul_le_mul_of_nonneg_left hvar (by positivity)
    _ = (2 * Real.pi ^ 2 / (x ^ 3 * τ ^ 2)) * ((M n : ℝ) ^ 2)⁻¹ := by ring

end Tails

/-! ### Almost sure Marchenko–Pastur theorem for all `α > 0` -/

section AlmostSure

/-- Lipschitz continuity of the Stieltjes transform on `[a, ∞)`: `|S ν x - S ν y| ≤ a⁻² |x - y|`. -/
private lemma abs_S_sub_le (ν : Measure ℝ≥0) [IsProbabilityMeasure ν] {a x y : ℝ}
    (ha : 0 < a) (hx : a ≤ x) (hy : a ≤ y) :
    |S ν x - S ν y| ≤ a⁻¹ ^ 2 * |x - y| := by
  have hx0 : 0 < x := ha.trans_le hx
  have hy0 : 0 < y := ha.trans_le hy
  have hi1 : Integrable (res x) ν :=
    Integrable.of_bound (continuous_res hx0).aestronglyMeasurable x⁻¹
      (ae_of_all _ fun l => by rw [Real.norm_eq_abs, abs_of_pos (res_pos hx0 l)]; exact res_le hx0 l)
  have hi2 : Integrable (res y) ν :=
    Integrable.of_bound (continuous_res hy0).aestronglyMeasurable y⁻¹
      (ae_of_all _ fun l => by rw [Real.norm_eq_abs, abs_of_pos (res_pos hy0 l)]; exact res_le hy0 l)
  rw [S, S, ← integral_sub hi1 hi2]
  calc |∫ l, (res x l - res y l) ∂ν|
      ≤ ∫ l, |res x l - res y l| ∂ν := abs_integral_le_integral_abs
    _ ≤ ∫ _, a⁻¹ ^ 2 * |x - y| ∂ν := by
        refine integral_mono (hi1.sub hi2).abs (integrable_const _) fun l => ?_
        have h1 : 0 < (l : ℝ) + x := add_pos_of_nonneg_of_pos l.2 hx0
        have h2 : 0 < (l : ℝ) + y := add_pos_of_nonneg_of_pos l.2 hy0
        have hdiff : res x l - res y l = (y - x) / (((l : ℝ) + x) * ((l : ℝ) + y)) := by
          unfold res; field_simp [h1.ne', h2.ne']; ring
        rw [hdiff, abs_div, abs_sub_comm, abs_of_pos (mul_pos h1 h2), div_eq_mul_inv, mul_comm]
        refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
        have hprod : a * a ≤ ((l : ℝ) + x) * ((l : ℝ) + y) :=
          mul_le_mul (by linarith [l.2]) (by linarith [l.2]) ha.le (by linarith [l.2])
        calc (((l : ℝ) + x) * ((l : ℝ) + y))⁻¹ ≤ (a * a)⁻¹ := inv_anti₀ (mul_pos ha ha) hprod
          _ = a⁻¹ ^ 2 := by rw [mul_inv, sq]
    _ = a⁻¹ ^ 2 * |x - y| := by simp

/-- Deterministic lemma: if `ν_n ∈ mom C` eventually and `S ν_n q → S μ q` for all positive rationals
`q : ℚ`, then `∫ f dν_n → ∫ f dμ` for every bounded continuous `f : ℝ≥0 →ᵇ ℝ`. -/
private lemma tendsto_bcf_of_stieltjes_rat {C : ℝ≥0} {μ : ProbabilityMeasure ℝ≥0}
    {ν : ℕ → ProbabilityMeasure ℝ≥0}
    (hmom : ∀ᶠ n in atTop, ν n ∈ mom C)
    (hS : ∀ q : ℚ, 0 < q → Tendsto (fun n => S (ν n : Measure ℝ≥0) (q : ℝ)) atTop
      (𝓝 (S (μ : Measure ℝ≥0) (q : ℝ)))) :
    ∀ f : ℝ≥0 →ᵇ ℝ,
      Tendsto (fun n => ∫ l, f l ∂(ν n : Measure ℝ≥0)) atTop (𝓝 (∫ l, f l ∂(μ : Measure ℝ≥0))) := by
  have hS_real : ∀ x : ℝ, 0 < x →
      Tendsto (fun n => S (ν n : Measure ℝ≥0) x) atTop (𝓝 (S (μ : Measure ℝ≥0) x)) := by
    intro x hx
    rw [Metric.tendsto_atTop]
    intro ε hε
    set a := x / 2
    have ha : 0 < a := by positivity
    set δ := min (x / 2) (ε / (3 * a⁻¹ ^ 2))
    have hδ : 0 < δ := lt_min (by positivity) (by positivity)
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show x - δ < x by linarith)
    have hqa : a ≤ (q : ℝ) := by
      have hδ1 : δ ≤ x / 2 := min_le_left _ _
      simp only [a]; linarith
    have hq0 : (0 : ℚ) < q := by exact_mod_cast ha.trans_le hqa
    have hxq : |x - (q : ℝ)| < δ := by
      rw [abs_of_pos (by linarith)]; linarith
    have hlip : a⁻¹ ^ 2 * |x - (q : ℝ)| < ε / 3 := by
      have h1 : δ ≤ ε / (3 * a⁻¹ ^ 2) := min_le_right _ _
      have h2 : a⁻¹ ^ 2 * |x - (q : ℝ)| < a⁻¹ ^ 2 * δ :=
        mul_lt_mul_of_pos_left hxq (by positivity)
      calc a⁻¹ ^ 2 * |x - (q : ℝ)| < a⁻¹ ^ 2 * δ := h2
        _ ≤ a⁻¹ ^ 2 * (ε / (3 * a⁻¹ ^ 2)) := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = ε / 3 := by field_simp [ha.ne']
    obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.1 (hS q hq0)) (ε / 3) (by linarith)
    refine ⟨N₀, fun n hn => ?_⟩
    have hqn : |S (ν n : Measure ℝ≥0) (q : ℝ) - S (μ : Measure ℝ≥0) (q : ℝ)| < ε / 3 := by
      simpa [Real.dist_eq] using hN₀ n hn
    rw [Real.dist_eq]
    have h1 := abs_S_sub_le (ν n : Measure ℝ≥0) ha (show a ≤ x by simp only [a]; linarith) hqa
    have h2 := abs_S_sub_le (μ : Measure ℝ≥0) ha (show a ≤ x by simp only [a]; linarith) hqa
    rw [abs_sub_comm (S (μ : Measure ℝ≥0) x)] at h2
    calc |S (ν n : Measure ℝ≥0) x - S (μ : Measure ℝ≥0) x|
        ≤ |S (ν n : Measure ℝ≥0) x - S (ν n : Measure ℝ≥0) (q : ℝ)| +
          |S (ν n : Measure ℝ≥0) (q : ℝ) - S (μ : Measure ℝ≥0) x| := abs_sub_le _ _ _
      _ ≤ |S (ν n : Measure ℝ≥0) x - S (ν n : Measure ℝ≥0) (q : ℝ)| +
          (|S (ν n : Measure ℝ≥0) (q : ℝ) - S (μ : Measure ℝ≥0) (q : ℝ)| +
           |S (μ : Measure ℝ≥0) (q : ℝ) - S (μ : Measure ℝ≥0) x|) :=
          add_le_add le_rfl (abs_sub_le _ _ _)
      _ < ε / 3 + (ε / 3 + ε / 3) := by linarith [h1, h2, hlip, hqn]
      _ = ε := by ring
  intro f
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨F, hF⟩ := stieltjes_close C (μ := μ) f hε
  have hcond : ∀ᶠ n in atTop, ∀ i ∈ F, ν n ∈ cond (S (μ : Measure ℝ≥0)) i := by
    refine Finset.induction_on F (Eventually.of_forall fun _ _ h => (Finset.notMem_empty _ h).elim) ?_
    intro i s _ ih
    have hi : ∀ᶠ n in atTop, ν n ∈ cond (S (μ : Measure ℝ≥0)) i := by
      obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.1 (hS_real i.1 i.1.2)) i.2 i.2.2
      exact Filter.eventually_atTop.2 ⟨N₁, fun n hn => (Real.dist_eq _ _ ▸ hN₁ n hn).le⟩
    filter_upwards [hi, ih] with n hn1 hn2 j hj
    rcases Finset.mem_insert.1 hj with rfl | hj'
    · exact hn1
    · exact hn2 j hj'
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.1 (hmom.and hcond)
  exact ⟨N₀, fun n hn => Real.dist_eq _ _ ▸ hF (ν n) (hN₀ n hn).1 (hN₀ n hn).2⟩

/-- **Almost sure Marchenko–Pastur theorem for all `α > 0`**:
on ANY probability space `(Ω, P)` carrying Gaussian matrices `G_n` with `N n = α M n` and
`∑_n (M n)⁻² < ∞`, for `P`-a.e. `ω`, simultaneously for every bounded continuous `f : ℝ≥0 →ᵇ ℝ`,
`∫ f d(esd (Xc (G_n ω))) → ∫ f d(mpMeasure α)`. -/
theorem marchenko_pastur_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {α : ℝ} (hα : 0 < α) {N M : ℕ → ℕ} (hN : ∀ n, 1 ≤ N n) (hNM : ∀ n, (N n : ℝ) = α * M n)
    (hsum : Summable (fun n => ((M n : ℝ) ^ 2)⁻¹))
    (G : ∀ n, Ω → (Fin (N n) × Fin (M n) → ℝ))
    (hGm : ∀ n, Measurable (G n))
    (hGlaw : ∀ n, Measure.map (G n) P = Pg (Fin (N n)) (Fin (M n))) :
    ∀ᵐ ω ∂P, ∀ f : ℝ≥0 →ᵇ ℝ,
      have : ∀ n, Nonempty (Fin (M n)) := fun n => ⟨⟨0, by
        by_contra h
        have h0 : M n = 0 := Nat.eq_zero_of_not_pos h
        have := hNM n
        rw [h0, Nat.cast_zero, mul_zero] at this
        exact (Nat.cast_pos.2 (Nat.lt_of_lt_of_le Nat.zero_lt_one (hN n))).ne' this⟩⟩
      Tendsto (fun n => ∫ l, f l ∂(esd (Xc (G n ω)) : Measure ℝ≥0)) atTop
        (𝓝 (∫ l, f l ∂(mpMeasure α))) := by
  have hMpos : ∀ n, 0 < M n := fun n => by
    by_contra h
    have h0 : M n = 0 := Nat.eq_zero_of_not_pos h
    have := hNM n
    rw [h0, Nat.cast_zero, mul_zero] at this
    exact (Nat.cast_pos.2 (Nat.lt_of_lt_of_le Nat.zero_lt_one (hN n))).ne' this
  have hneM : ∀ n, Nonempty (Fin (M n)) := fun n => ⟨⟨0, hMpos n⟩⟩
  have hneN : ∀ n, Nonempty (Fin (N n)) := fun n => ⟨⟨0, hN n⟩⟩
  have hlim : Tendsto N atTop atTop := by
    have hM0 : Tendsto (fun n => ((M n : ℝ) ^ 2)⁻¹) atTop (𝓝 0) := hsum.tendsto_atTop_zero
    rw [tendsto_atTop_atTop]
    intro b
    have hmax : (0 : ℝ) < max (b : ℝ) 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    have hε : (0 : ℝ) < (α / max (b : ℝ) 1) ^ 2 := by positivity
    obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.1 hM0) _ hε
    refine ⟨N₀, fun n hn => ?_⟩
    have h1 := hN₀ n hn
    have hMp : (0 : ℝ) < (M n : ℝ) := Nat.cast_pos.2 (hMpos n)
    rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)] at h1
    have hMsq : (max (b : ℝ) 1 / α) ^ 2 < (M n : ℝ) ^ 2 := by
      have hpos : 0 < (M n : ℝ) ^ 2 := sq_pos_of_pos hMp
      have hpos2 : 0 < (α / max (b : ℝ) 1) ^ 2 := hε
      rw [inv_lt_comm₀ hpos hpos2] at h1
      have hinv : ((α / max (b : ℝ) 1) ^ 2)⁻¹ = (max (b : ℝ) 1 / α) ^ 2 := by
        rw [← inv_pow, inv_div]
      rwa [hinv] at h1
    have hMgt : max (b : ℝ) 1 / α < (M n : ℝ) := by
      nlinarith [div_pos hmax hα]
    have hNgt : (b : ℝ) < (N n : ℝ) := by
      rw [hNM n]
      calc (b : ℝ) ≤ max (b : ℝ) 1 := le_max_left _ _
        _ = α * (max (b : ℝ) 1 / α) := by field_simp [hα.ne']
        _ < α * (M n : ℝ) := mul_lt_mul_of_pos_left hMgt hα
    exact Nat.cast_le.1 hNgt.le
  set μ : ProbabilityMeasure ℝ≥0 := ⟨mpMeasure α, mpMeasure_isProbability hα⟩
  set C : ℝ≥0 := Real.toNNReal (α + 1)
  have hBC : ∀ (E : ℕ → Set Ω) (c : ℝ), 0 ≤ c →
      (∀ᶠ n in atTop, P (E n) ≤ ENNReal.ofReal (c * ((M n : ℝ) ^ 2)⁻¹)) →
      ∀ᵐ ω ∂P, ∀ᶠ n in atTop, ω ∉ E n := by
    intro E c hc hle
    have htsum : ∑' n, P (E n) ≠ ⊤ := by
      obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.1 hle
      have hsum_tail : ∑' n, ENNReal.ofReal (c * ((M n : ℝ) ^ 2)⁻¹) ≠ ⊤ := by
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) (hsum.mul_left c)]
        exact ENNReal.ofReal_ne_top
      have hbound : ∀ n, P (E n) ≤ (if n < N₀ then (1 : ℝ≥0∞) else 0) +
          ENNReal.ofReal (c * ((M n : ℝ) ^ 2)⁻¹) := fun n => by
        by_cases hn : n < N₀
        · simp only [hn, ↓reduceIte]
          exact (prob_le_one (μ := P)).trans le_self_add
        · simp only [hn, ↓reduceIte, zero_add]
          exact hN₀ n (not_lt.1 hn)
      have hfin : (∑' n, if n < N₀ then (1 : ℝ≥0∞) else 0) ≠ ⊤ := by
        rw [tsum_eq_sum (s := Finset.range N₀) (fun n hn => by
          simp only [Finset.mem_range, not_lt] at hn; simp [not_lt.2 hn])]
        exact ENNReal.sum_ne_top.2 fun n _ => by split_ifs <;> simp
      refine ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hfin, hsum_tail⟩) ?_
      rw [← tsum_add]
      exact tsum_le_tsum hbound
    exact ae_eventually_notMem htsum
  have hae_mom : ∀ᵐ ω ∂P, ∀ᶠ n in atTop, esd (Xc (G n ω)) ∈ mom C := by
    have hle : ∀ᶠ n in atTop, P {ω | esd (Xc (G n ω)) ∉ mom C} ≤
        ENNReal.ofReal (4 * α * ((M n : ℝ) ^ 2)⁻¹) := Eventually.of_forall fun n => by
      have hmeas_mom : MeasurableSet {H : Fin (N n) × Fin (M n) → ℝ | esd (Xc H) ∉ mom C} := by
        have hcont : Continuous fun H : Fin (N n) × Fin (M n) → ℝ =>
            (Fintype.card (Fin (M n)) : ℝ)⁻¹ * ∑ i : Fin (N n), ∑ j : Fin (M n), Xc H i j ^ 2 :=
          continuous_const.mul (continuous_finsetSum (Finset.univ : Finset (Fin (N n))) fun i _ =>
            continuous_finsetSum (Finset.univ : Finset (Fin (M n))) fun j _ => ((contDiff_Xc i j).continuous).pow 2)
        have heq : {H : Fin (N n) × Fin (M n) → ℝ | esd (Xc H) ∉ mom C} =
            {H : Fin (N n) × Fin (M n) → ℝ |
              α + 1 < (Fintype.card (Fin (M n)) : ℝ)⁻¹ * ∑ i, ∑ j, Xc H i j ^ 2} := by
          ext H
          simp only [Set.mem_ofPred_eq, mom, lintegral_esd, C]
          have hcoe : (Real.toNNReal (α + 1) : ℝ≥0∞) = ENNReal.ofReal (α + 1) := rfl
          rw [hcoe, ENNReal.ofReal_le_ofReal_iff (by positivity)]
          exact not_le
        rw [heq]
        exact (isOpen_lt continuous_const hcont).measurableSet
      have hpre : P {ω | esd (Xc (G n ω)) ∉ mom C} =
          Pg (Fin (N n)) (Fin (M n)) {H | esd (Xc H) ∉ mom C} := by
        rw [← hGlaw n, Measure.map_apply (hGm n) hmeas_mom]; rfl
      rw [hpre]
      have hm := moment_tail_le (ι := Fin (N n)) (κ := Fin (M n)) hα (by simp [hNM n])
      simpa [Fintype.card_fin, div_eq_mul_inv] using hm
    filter_upwards [hBC (fun n => {ω | esd (Xc (G n ω)) ∉ mom C}) (4 * α) (by positivity) hle]
      with ω hω
    filter_upwards [hω] with n hn
    exact of_not_not hn
  have hae_rat : ∀ᵐ ω ∂P, ∀ (q : ℚ), 0 < q →
      Tendsto (fun n => S (esd (Xc (G n ω)) : Measure ℝ≥0) (q : ℝ)) atTop
        (𝓝 (S (μ : Measure ℝ≥0) (q : ℝ))) := by
    have hall : ∀ (q : ℚ) (hq : 0 < q) (k : ℕ),
        ∀ᵐ ω ∂P, ∀ᶠ n in atTop,
          |S (esd (Xc (G n ω)) : Measure ℝ≥0) (q : ℝ) - S (μ : Measure ℝ≥0) (q : ℝ)| < ((k + 1 : ℝ))⁻¹ := by
      intro q hq k
      have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
      have hτ : (0 : ℝ) < ((k + 1 : ℝ))⁻¹ := by positivity
      have htail := stieltjes_tail_eventually hα hN hNM hlim hqR hτ
      have hle : ∀ᶠ n in atTop,
          P {ω | ((k + 1 : ℝ))⁻¹ ≤ |S (esd (Xc (G n ω)) : Measure ℝ≥0) (q : ℝ) - S (μ : Measure ℝ≥0) (q : ℝ)|} ≤
          ENNReal.ofReal ((2 * Real.pi ^ 2 / ((q : ℝ) ^ 3 * (((k + 1 : ℝ))⁻¹) ^ 2)) * ((M n : ℝ) ^ 2)⁻¹) := by
        filter_upwards [htail] with n hn
        have hmeas_s : MeasurableSet
            {H : Fin (N n) × Fin (M n) → ℝ |
              ((k + 1 : ℝ))⁻¹ ≤ |S (esd (Xc H) : Measure ℝ≥0) (q : ℝ) - S (μ : Measure ℝ≥0) (q : ℝ)|} :=
          measurableSet_le measurable_const
            (((contDiff_stieltjesFn hqR).continuous.sub continuous_const).abs).measurable
        have hpre : P {ω | ((k + 1 : ℝ))⁻¹ ≤
              |S (esd (Xc (G n ω)) : Measure ℝ≥0) (q : ℝ) - S (μ : Measure ℝ≥0) (q : ℝ)|} =
            Pg (Fin (N n)) (Fin (M n)) {H | ((k + 1 : ℝ))⁻¹ ≤
              |S (esd (Xc H) : Measure ℝ≥0) (q : ℝ) - S (μ : Measure ℝ≥0) (q : ℝ)|} := by
          rw [← hGlaw n, Measure.map_apply (hGm n) hmeas_s]; rfl
        rw [hpre]; exact hn
      filter_upwards [hBC _ _ (by positivity) hle] with ω hω
      filter_upwards [hω] with n hn
      exact not_le.1 hn
    rw [ae_all_iff]
    intro q
    by_cases hq : 0 < q
    · have hqk : ∀ᵐ ω ∂P, ∀ k : ℕ, ∀ᶠ n in atTop,
          |S (esd (Xc (G n ω)) : Measure ℝ≥0) (q : ℝ) - S (μ : Measure ℝ≥0) (q : ℝ)| < ((k + 1 : ℝ))⁻¹ :=
        ae_all_iff.2 (hall q hq)
      filter_upwards [hqk] with ω hω _
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
      obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.1 (hω k)
      refine ⟨N₀, fun n hn => ?_⟩
      rw [Real.dist_eq]
      exact (hN₀ n hn).trans (by simpa [one_div] using hk)
    · exact ae_of_all _ fun _ h => absurd h hq
  filter_upwards [hae_mom, hae_rat] with ω hmom hrat f
  exact tendsto_bcf_of_stieltjes_rat (ν := fun n => esd (Xc (G n ω))) hmom hrat f

end AlmostSure

end FrozenCGMT.Ridge
