/-
**`thm:convex`, class (b) for vector-valued observables** (in `EuclideanSpace ℝ d` and in any
finite-dimensional real normed space `E`), with Gaussian labels.

Extends `Convex/ClassB.lean` from real-valued observables to observables taking values in any
finite-dimensional real normed space `E` (in particular `EuclideanSpace ℝ d`, `d → ℝ`,
`Matrix (Fin m) (Fin m) ℝ`, etc.):
* **`ClassBVec.fix`**: at fixed `(ε, δ, K)`, if every coordinate of `ζ_n` satisfies `ClassB`, then
  `ζ_n` at the Galerkin saddle converges in probability in `EuclideanSpace ℝ d`.
* **`convex_b_vec`**: `thm:convex` class (b) for `EuclideanSpace ℝ d`-valued observables.
* **`convex_b_finDim`**: `thm:convex` class (b) for observables taking values in any finite-dimensional
  real normed space `E` (via any basis `b : Module.Basis d ℝ E`).
-/
import FrozenCGMT.Convex.ClassB
import Mathlib.Analysis.Normed.Module.FiniteDimension

open MeasureTheory RealInnerProductSpace Filter Topology Set ProbabilityTheory FrozenCGMT.Bridge FrozenCGMT.BENP
open FrozenCGMT.Gauss FrozenCGMT.Annealed

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 400000

namespace FrozenCGMT.BENRow

section Vec

variable {d : Type*} [Fintype d]
variable {ψ r' : ℝ → ℝ} {T α : ℝ} {PL : Measure ℝ} {N M : ℕ → ℕ}

/-- **Vector-valued class (b) at fixed `(ε, δ, K)`**: convergence in probability in
`EuclideanSpace ℝ d` when every coordinate satisfies `ClassB`. -/
theorem ClassBVec.fix [IsGaussian PL] {D : GalFam ψ r' T α PL N M} {hT : 0 < T}
    {ζ : ∀ n, (Fin (N n) → ℝ) → (Fin (N n) → Tr2 T) → (Fin (M n) → Tr2 T) → EuclideanSpace ℝ d}
    {K : ℕ} {L : EuclideanSpace ℝ d}
    (B : ∀ a : d, ClassB D hT (fun n ξ vL vR => ζ n ξ vL vR a) K (L a))
    (hM : Tendsto M atTop atTop) {τ : ℝ} (hτ : 0 < τ) :
    Tendsto (fun n => (Pc (Fin (N n)) (Fin (M n)) PL).real
      {ω | τ < dist (ζ n ω.1 (fun i => rdLL hT (D.yL K n ω i)) fun j => rdRR hT (D.yR K n ω j)) L})
      atTop (𝓝 0) := by
  by_cases hd : IsEmpty d
  · -- Empty `d`: `dist x y = 0`, so `{ω | τ < dist ...} = ∅`.
    have heq : ∀ n, (Pc (Fin (N n)) (Fin (M n)) PL).real
        {ω | τ < dist (ζ n ω.1 (fun i => rdLL hT (D.yL K n ω i)) fun j => rdRR hT (D.yR K n ω j)) L} = 0 :=
      fun n => by
        have hempty : {ω : Ωc (Fin (N n)) (Fin (M n)) |
            τ < dist (ζ n ω.1 (fun i => rdLL hT (D.yL K n ω i)) fun j => rdRR hT (D.yR K n ω j)) L} = ∅ := by
          ext ω
          simp only [Set.mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt]
          have h0 : dist (ζ n ω.1 (fun i => rdLL hT (D.yL K n ω i)) fun j => rdRR hT (D.yR K n ω j)) L = 0 := by
            rw [dist_eq_zero]; ext a; exact (IsEmpty.false a).elim
          linarith
        rw [hempty, measureReal_empty]
    simp_rw [heq]; exact tendsto_const_nhds
  · rw [not_isEmpty_iff] at hd
    have hcard : (0 : ℝ) < Fintype.card d := Nat.cast_pos.2 Fintype.card_pos
    have hsq : 0 < Real.sqrt (Fintype.card d : ℝ) := Real.sqrt_pos.2 hcard
    set τ' : ℝ := τ / Real.sqrt (Fintype.card d : ℝ)
    have hτ' : 0 < τ' := div_pos hτ hsq
    have hcoord : ∀ a : d, Tendsto (fun n => (Pc (Fin (N n)) (Fin (M n)) PL).real
        {ω | τ' < dist (ζ n ω.1 (fun i => rdLL hT (D.yL K n ω i)) (fun j => rdRR hT (D.yR K n ω j)) a) (L a)})
        atTop (𝓝 0) := fun a => (B a).fix hM hτ'
    have hsum : Tendsto (fun n => ∑ a : d, (Pc (Fin (N n)) (Fin (M n)) PL).real
        {ω | τ' < dist (ζ n ω.1 (fun i => rdLL hT (D.yL K n ω i)) (fun j => rdRR hT (D.yR K n ω j)) a) (L a)})
        atTop (𝓝 0) := by
      simpa using tendsto_finsetSum (Finset.univ : Finset d) fun a _ => hcoord a
    refine squeeze_zero (fun _ => measureReal_nonneg) (fun n => ?_) hsum
    have hsub : {ω : Ωc (Fin (N n)) (Fin (M n)) |
        τ < dist (ζ n ω.1 (fun i => rdLL hT (D.yL K n ω i)) fun j => rdRR hT (D.yR K n ω j)) L} ⊆
        ⋃ a : d, {ω | τ' < dist (ζ n ω.1 (fun i => rdLL hT (D.yL K n ω i)) (fun j => rdRR hT (D.yR K n ω j)) a) (L a)} := by
      intro ω hω
      simp only [Set.mem_ofPred_eq, mem_iUnion] at hω ⊢
      by_contra hall
      push Not at hall
      have hsq_le : dist (ζ n ω.1 (fun i => rdLL hT (D.yL K n ω i)) fun j => rdRR hT (D.yR K n ω j)) L ^ 2 ≤ τ ^ 2 := by
        rw [dist_eq_norm, EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
        calc ∑ a : d, ‖(ζ n ω.1 (fun i => rdLL hT (D.yL K n ω i)) (fun j => rdRR hT (D.yR K n ω j)) - L) a‖ ^ 2
            ≤ ∑ _a : d, τ' ^ 2 := Finset.sum_le_sum fun a _ => by
              have ha := hall a
              rw [Real.dist_eq] at ha
              simpa [PiLp.sub_apply, Real.norm_eq_abs] using pow_le_pow_left₀ (abs_nonneg _) ha 2
          _ = (Fintype.card d : ℝ) * τ' ^ 2 := by simp
          _ = τ ^ 2 := by
              simp only [τ', div_pow, Real.sq_sqrt hcard.le]
              field_simp
      nlinarith [dist_nonneg (x := ζ n ω.1 (fun i => rdLL hT (D.yL K n ω i)) fun j => rdRR hT (D.yR K n ω j)) (y := L)]
    exact (measureReal_mono hsub).trans (measureReal_iUnion_fintype_le _)

/-- **`thm:convex`, class (b) for `EuclideanSpace ℝ d`-valued observables**, with Gaussian labels. -/
theorem convex_b_vec {l r : ℝ → ℝ} {A B₃ B₄ L C₃ C₄ : ℝ} (Hl : LossHyp l A B₃ B₄) (Hr : LossHyp r L C₃ C₄)
    [IsGaussian PL] (hT : 0 < T) (hM : Tendsto M atTop atTop) (D : CvxFam (r := r) Hl T α PL N M)
    (ζ : ∀ n, (Fin (N n) → ℝ) → (Fin (N n) → Tr2 T) → (Fin (M n) → Tr2 T) → EuclideanSpace ℝ d)
    (hζ : UCObs ζ) (Lim : Idx → ℕ → EuclideanSpace ℝ d)
    (hB : ∀ e K (a : d), Nonempty (ClassB (D e) hT (fun n ξ vL vR => ζ n ξ vL vR a) K (Lim e K a)))
    (γ : ∀ n, Ωc (Fin (N n)) (Fin (M n)) → ℝ → EuclideanSpace ℝ (Fin (M n)))
    (hγ : ∀ n ω, IsGF (Xm ω) (iteratedDeriv 1 l) (iteratedDeriv 1 r) ω.1 (γ n ω)) :
    ∃ (Le : Idx → EuclideanSpace ℝ d) (ℓ : EuclideanSpace ℝ d),
      (∀ e, Tendsto (Lim e) atTop (𝓝 (Le e))) ∧ Tendsto Le idxF (𝓝 ℓ) ∧
      ∀ τ > 0, Tendsto (fun n => (Pc (Fin (N n)) (Fin (M n)) PL).real
        {ω | τ < dist (ζ n ω.1 (trL hT (cont_dual (X := Xm ω) Hl.cd1 ω.1 (IsGF.cont ω.1 (hγ n ω))))
          (trR hT (IsGF.cont ω.1 (hγ n ω)))) ℓ}) atTop (𝓝 0) := by
  have hm4 : Integrable (fun ξ : ℝ => ξ ^ 4) PL := by
    refine (gauss_four PL).congr (Eventually.of_forall fun ξ => ?_)
    show ‖ξ‖ ^ 4 = ξ ^ 4
    rw [Real.norm_eq_abs]; exact (by decide : Even 4).pow_abs ξ
  exact convex_core Hl Hr hT hM hm4 D ζ hζ Lim
    (fun e K τ hτ => ClassBVec.fix (fun a => (hB e K a).some) hM hτ) γ hγ

/-- **`thm:convex`, class (b) for observables valued in any finite-dimensional real normed space `E`**,
with Gaussian labels: if `ζ` is uniformly continuous on normalised balls and each coordinate in a basis
`b : Module.Basis d ℝ E` satisfies `ClassB`, then `ζ` at the gradient flow converges in probability in `E`
to `lim_{ε,δ→0} lim_{K→∞} Lim e K`, and all limits exist. -/
theorem convex_b_finDim {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (b : Module.Basis d ℝ E)
    {l r : ℝ → ℝ} {A B₃ B₄ L C₃ C₄ : ℝ} (Hl : LossHyp l A B₃ B₄) (Hr : LossHyp r L C₃ C₄)
    [IsGaussian PL] (hT : 0 < T) (hM : Tendsto M atTop atTop) (D : CvxFam (r := r) Hl T α PL N M)
    (ζ : ∀ n, (Fin (N n) → ℝ) → (Fin (N n) → Tr2 T) → (Fin (M n) → Tr2 T) → E)
    (hζ : UCObs ζ) (Lim : Idx → ℕ → E)
    (hB : ∀ e K (a : d), Nonempty (ClassB (D e) hT (fun n ξ vL vR => b.repr (ζ n ξ vL vR) a) K (b.repr (Lim e K) a)))
    (γ : ∀ n, Ωc (Fin (N n)) (Fin (M n)) → ℝ → EuclideanSpace ℝ (Fin (M n)))
    (hγ : ∀ n ω, IsGF (Xm ω) (iteratedDeriv 1 l) (iteratedDeriv 1 r) ω.1 (γ n ω)) :
    ∃ (Le : Idx → E) (ℓ : E),
      (∀ e, Tendsto (Lim e) atTop (𝓝 (Le e))) ∧ Tendsto Le idxF (𝓝 ℓ) ∧
      ∀ τ > 0, Tendsto (fun n => (Pc (Fin (N n)) (Fin (M n)) PL).real
        {ω | τ < dist (ζ n ω.1 (trL hT (cont_dual (X := Xm ω) Hl.cd1 ω.1 (IsGF.cont ω.1 (hγ n ω))))
          (trR hT (IsGF.cont ω.1 (hγ n ω)))) ℓ}) atTop (𝓝 0) := by
  have hm4 : Integrable (fun ξ : ℝ => ξ ^ 4) PL := by
    refine (gauss_four PL).congr (Eventually.of_forall fun ξ => ?_)
    show ‖ξ‖ ^ 4 = ξ ^ 4
    rw [Real.norm_eq_abs]; exact (by decide : Even 4).pow_abs ξ
  -- Continuous linear equivalence `e : E ≃L[ℝ] EuclideanSpace ℝ d` via the basis `b`.
  let eLin : E ≃ₗ[ℝ] EuclideanSpace ℝ d := b.equivFun.trans (WithLp.linearEquiv 2 ℝ (d → ℝ)).symm
  let eCLE : E ≃L[ℝ] EuclideanSpace ℝ d := eLin.toContinuousLinearEquiv
  have hfix : ∀ (e : Idx) (K : ℕ) {τ : ℝ}, 0 < τ →
      Tendsto (fun n => (Pc (Fin (N n)) (Fin (M n)) PL).real
        {ω | τ < dist (ζ n ω.1 (fun i => rdLL hT ((D e).yL K n ω i)) fun j => rdRR hT ((D e).yR K n ω j))
          (Lim e K)}) atTop (𝓝 0) := by
    intro e K τ hτ
    -- Pull back via `eCLE.symm`: `‖x - y‖ ≤ ‖eCLE.symm‖ * ‖eCLE x - eCLE y‖`.
    set C := ‖(eCLE.symm : EuclideanSpace ℝ d →L[ℝ] E)‖ + 1
    have hC : 0 < C := by positivity
    have hτ' : 0 < τ / C := div_pos hτ hC
    have hvec := ClassBVec.fix (D := D e) (hT := hT)
      (ζ := fun n ξ vL vR => eCLE (ζ n ξ vL vR)) (L := eCLE (Lim e K))
      (fun a => (hB e K a).some) hM hτ'
    refine squeeze_zero (fun _ => measureReal_nonneg) (fun n => measureReal_mono fun ω hω => ?_) hvec
    simp only [Set.mem_ofPred_eq] at hω ⊢
    have h1 : dist (ζ n ω.1 (fun i => rdLL hT ((D e).yL K n ω i)) fun j => rdRR hT ((D e).yR K n ω j)) (Lim e K) ≤
        C * dist (eCLE (ζ n ω.1 (fun i => rdLL hT ((D e).yL K n ω i)) fun j => rdRR hT ((D e).yR K n ω j)))
          (eCLE (Lim e K)) := by
      rw [dist_eq_norm, dist_eq_norm, ← map_sub]
      have h2 := (eCLE.symm : EuclideanSpace ℝ d →L[ℝ] E).le_opNorm (eCLE (ζ n ω.1 (fun i => rdLL hT ((D e).yL K n ω i))
        (fun j => rdRR hT ((D e).yR K n ω j)) - Lim e K))
      simp only [ContinuousLinearEquiv.coe_coe, eCLE.symm_apply_apply] at h2
      exact h2.trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
    rw [div_lt_iff₀ hC]
    linarith
  exact convex_core Hl Hr hT hM hm4 D ζ hζ Lim (fun e K τ hτ => hfix e K hτ) γ hγ

end Vec

end FrozenCGMT.BENRow
