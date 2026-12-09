/-
**`thm:convex`, class (b), for label laws without a Poincaré inequality, and for parametric losses with
non-Gaussian labels.**

The variance part of `cor:obs-smooth` used by class (b) at fixed `(ε, δ, K)` is available
* for any label law with a Poincaré inequality (`Annealed/PoincareGen`, `PopSol.obs_smooth_paper_poincare`), and
* for **any** label law with finite polynomial moments (`Annealed/BlockES`, `PopSol.obs_smooth_paper_block`),
  by Efron–Stein over (row input, row noise) blocks; there the gradient bound of the observable in the labels
  (`ObsW`) is replaced by bounded differences in one label (`ObsBD`), and no differentiability in the labels is
  needed (binary or discrete labels are allowed).

Residual losses (`ψ`, `r`):
* `ClassBBlock`, **`ClassBBlock.fix`**: class (b) at fixed `(ε, δ, K)` for any label law with finite moments.
* **`convex_b_block`**, **`convex_b_block_finDim`**: `thm:convex` class (b), real- and vector-valued observables.
* `integrable_pow_of_bdd`, **`convex_b_bdd`**: labels with bounded support (e.g. `±1` labels), with no moment
  hypothesis; `rademacher`, **`convex_b_rademacher`**: the symmetric `±1` law.

Parametric losses `ℓ(z; y)` with labels in a finite-dimensional space `Y` (under `GenLossY`):
* `ClassBGenPoincare`, `ClassBGenPoincare.fix`, **`convexGen_b_poincare`**: Poincaré label laws.
* `ClassBGenBlock`, `ClassBGenBlock.fix`, **`convexGen_b_block`**: any label law with finite moments.
-/
import FrozenCGMT.Convex.ClassBNonGauss
import FrozenCGMT.Convex.ClassBGen
import FrozenCGMT.Annealed.BlockES

open MeasureTheory RealInnerProductSpace Filter Topology Set ProbabilityTheory FrozenCGMT.Bridge FrozenCGMT.BENP
open FrozenCGMT.Gauss FrozenCGMT.Annealed
open scoped ENNReal NNReal

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000

namespace FrozenCGMT.BENRow

/-! ### A common tail-to-probability step -/

/-- If `P_n{t/√n ≤ |Z_n − m_n|} ≤ C/t²` for all `t > 0`, `m_n → L` and `n → ∞`, then the probability that
`|Z_n − L| > τ` tends to `0`. Stated abstractly to be shared by the block versions below. -/
lemma tail_to_zero {r : ℕ → ℝ} (hrt : Tendsto r atTop atTop) {C τ : ℝ} (hτ : 0 < τ) :
    Tendsto (fun n => (ENNReal.ofReal (C / (τ / 2 * r n) ^ 2)).toReal) atTop (𝓝 0) := by
  have hb : Tendsto (fun n => C / (τ / 2 * r n) ^ 2) atTop (𝓝 0) :=
    ((tendsto_pow_atTop two_ne_zero).comp (hrt.const_mul_atTop (half_pos hτ))).const_div_atTop C
  have h := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
    ((ENNReal.continuous_ofReal.tendsto' 0 0 ENNReal.ofReal_zero).comp hb)
  rw [ENNReal.toReal_zero] at h
  exact h

/-! ### Residual losses, arbitrary label laws -/

section FixBlock

variable {ψ r' : ℝ → ℝ} {T α : ℝ} {PL : Measure ℝ} [IsProbabilityMeasure PL] {N M : ℕ → ℕ}

/-- **Class (b) hypotheses at fixed `(ε, δ, K)` for arbitrary label laws**: as `ClassBPoincare`, with the gradient
bound in the labels (`ObsW`) replaced by joint continuity and bounded differences in one label (`ObsBD`, with
reference label `0`). -/
structure ClassBBlock (D : GalFam ψ r' T α PL N M) (hT : 0 < T)
    (ζ : ∀ n, (Fin (N n) → ℝ) → (Fin (N n) → Tr2 T) → (Fin (M n) → Tr2 T) → ℝ) (K : ℕ) (L : ℝ) where
  cζ : ℝ
  hcζ : 0 ≤ cζ
  q : ℕ
  o : ∀ n, (Fin (N n) → ℝ) × (Fin (M n) → Unit) →
    Frozen.Obs (EuclideanSpace ℝ ((Fin (N n) ⊕ Fin (M n)) × (Fin (K + 1) ⊕ Fin (K + 1))))
  comp : ∀ n w x, (o n w).Φ x = ζ n w.1 (fun i => rdLL hT (rowL (Sum.inl i) x))
    (fun j => rdRR hT (rowL (Sum.inr j) x))
  meas : ∀ n, MeasObs (o n)
  norm : ∀ n, ObsNormA (o n) (D.Q K n) (fun ξ => ‖ξ‖ ^ 2) (fun ς => ‖ς‖ ^ 2) cζ q
  cont : ∀ n, Continuous fun p : ((Fin (N n) → ℝ) × (Fin (M n) → Unit)) ×
    EuclideanSpace ℝ ((Fin (N n) ⊕ Fin (M n)) × (Fin (K + 1) ⊕ Fin (K + 1))) => (o n p.1).Φ p.2
  bd : ∀ n, ObsBD (o n) (D.Q K n) (fun ξ => ‖ξ‖ ^ 2) (fun ς => ‖ς‖ ^ 2) cζ q (0 : ℝ) ()
  zero : ∀ n, ∃ (c : ℝ) (m : ℕ), ∀ w, |(o n w).Φ 0| ≤ c * (1 + ‖w‖) ^ m
  lim : Tendsto (fun n => ∫ p, (o n p.1).Φ ((((D.S K).seqFam (D.H K) (D.Q K) (D.same K) (0:ℝ) () n).m p.1).X
    (Frozen.Core.thS 0 p.2)) ∂(PA (Fin (N n)) (Fin (M n)) PL (Measure.dirac ()) _)) atTop (𝓝 L)

/-- **Class (b) at fixed `(ε, δ, K)` for arbitrary label laws** with finite polynomial moments:
convergence in probability to `L`. -/
theorem ClassBBlock.fix {D : GalFam ψ r' T α PL N M} {hT : 0 < T}
    (mL : ∀ k : ℕ, Integrable (fun ξ : ℝ => ‖ξ‖ ^ k) PL)
    {ζ : ∀ n, (Fin (N n) → ℝ) → (Fin (N n) → Tr2 T) → (Fin (M n) → Tr2 T) → ℝ} {K : ℕ} {L : ℝ}
    (B : ClassBBlock D hT ζ K L) (hM : Tendsto M atTop atTop) {τ : ℝ} (hτ : 0 < τ) :
    Tendsto (fun n => (Pc (Fin (N n)) (Fin (M n)) PL).real
      {ω | τ < dist (ζ n ω.1 (fun i => rdLL hT (D.yL K n ω i)) fun j => rdRR hT (D.yR K n ω j)) L})
      atTop (𝓝 0) := by
  have : ∀ n, Nonempty (Fin (N n)) := fun n => ⟨⟨0, D.N_pos n⟩⟩
  have : ∀ n, Nonempty (Fin (M n)) := fun n => ⟨⟨0, D.M_pos n⟩⟩
  have hL : RowC1 (D.FL K) ‖cL (Kg := K + 1) T‖ := rowC1_L (D.hgL K) ((D.H K).regL.hc 0)
  have hR : RowC1 (D.FR K) ‖cL (Kg := K + 1) T‖ := rowC1_unit ((D.H K).regR.hc ()) (norm_nonneg _)
  have mR : ∀ k : ℕ, Integrable (fun ς : Unit => ‖ς‖ ^ k) (Measure.dirac ()) := fun k =>
    integrable_dirac (by simp)
  have hm := rowMom_of_mom PL (Measure.dirac ()) (hL.withT (D.S K).tL) (hR.withT (D.S K).tR) mL mR
  obtain ⟨C, hC⟩ := PopSol.obs_smooth_paper_block (D.S K) (D.H K) mL mR hm.gL hm.gR
    (D.Q K) (D.same K) (0:ℝ) () B.hcζ B.q
  set F := (D.S K).seqFam (D.H K) (D.Q K) (D.same K) (0:ℝ) () with hF
  set m0 : ℕ → ℝ := fun n => ∫ p, (B.o n p.1).Φ (((F n).m p.1).X (Frozen.Core.thS 0 p.2))
    ∂(PA (Fin (N n)) (Fin (M n)) PL (Measure.dirac ()) _) with hm0
  have hlim : Tendsto m0 atTop (𝓝 L) := B.lim
  set r : ℕ → ℝ := fun n => Real.sqrt (Fintype.card (Fin (N n))) with hr
  have hrt : Tendsto r atTop atTop := Real.tendsto_sqrt_atTop.comp (D.card_tendsto hM)
  refine squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) ?_ (tail_to_zero hrt (C := C) hτ)
  filter_upwards [hrt.eventually (eventually_gt_atTop 0),
    (Metric.tendsto_nhds.1 hlim) (τ / 2) (half_pos hτ)] with n hrn hmn
  have htn : 0 < τ / 2 * r n := mul_pos (half_pos hτ) hrn
  have h3 := ((hC n (B.o n) (B.meas n) (B.norm n) (B.zero n) 1 ⟨zero_le_one, le_rfl⟩).2 (B.bd n)).2.2 _ htn
  set Z : ((Fin (N n) → ℝ) × (Fin (M n) → Unit)) ×
      (Fin (NC (Fin (N n)) (Fin (M n)) (Fin (K + 1) ⊕ Fin (K + 1)) + 1) → ℝ) → ℝ :=
    fun ω => (B.o n ω.1).Φ (sad ((D.S K).transfer (D.Q K n) (D.same K n)) ((D.H K).transfer (D.same K n)) ω) with hZd
  have hZ : Continuous Z := (B.cont n).comp (continuous_fst.prodMk (GalFam.continuous_sad _ _))
  have hinv : ∀ ω, Z (Sm (Tm ω)) = Z ω := fun ω => by
    have e1 : (Sm (Tm (K := Fin (K + 1) ⊕ Fin (K + 1)) ω)).1 = ω.1 := Prod.ext rfl (funext fun _ => rfl)
    simp only [hZd, sad_inv, e1]
  have htr := transfer PL hZ hinv (m0 n) (τ / 2)
  have er : τ / 2 * r n / r n = τ / 2 := by field_simp
  have h3' : (PA (Fin (N n)) (Fin (M n)) PL (Measure.dirac ())
      (NC (Fin (N n)) (Fin (M n)) (Fin (K + 1) ⊕ Fin (K + 1)))) {ω | τ / 2 ≤ |Z ω - m0 n|} ≤
      ENNReal.ofReal (C / (τ / 2 * r n) ^ 2) := by
    have h4 : (PA (Fin (N n)) (Fin (M n)) PL (Measure.dirac ())
      (NC (Fin (N n)) (Fin (M n)) (Fin (K + 1) ⊕ Fin (K + 1))))
        {ω | τ / 2 * r n / r n ≤ |Z ω - m0 n|} ≤ ENNReal.ofReal (C / (τ / 2 * r n) ^ 2) := h3
    rwa [er] at h4
  refine ENNReal.toReal_mono ENNReal.ofReal_ne_top ((measure_mono fun ω hω => ?_).trans (htr.trans_le h3'))
  have hω' : τ < |Z (Sm ω) - L| := by
    have h : τ < dist (ζ n ω.1 (fun i => rdLL hT (D.yL K n ω i)) fun j => rdRR hT (D.yR K n ω j)) L := hω
    have eZ : Z (Sm ω) = ζ n ω.1 (fun i => rdLL hT (D.yL K n ω i)) fun j => rdRR hT (D.yR K n ω j) :=
      B.comp n _ _
    rwa [Real.dist_eq, ← eZ] at h
  show τ / 2 ≤ |Z (Sm ω) - m0 n|
  have h1 := abs_sub_le (Z (Sm ω)) (m0 n) L
  rw [Real.dist_eq] at hmn
  linarith

end FixBlock

section MainBlock

variable {l r : ℝ → ℝ} {A B₃ B₄ L C₃ C₄ : ℝ} (Hl : LossHyp l A B₃ B₄) (Hr : LossHyp r L C₃ C₄)
  {T α : ℝ} {PL : Measure ℝ} [IsProbabilityMeasure PL] {N M : ℕ → ℕ}

lemma integrable_pow4_of_mom (mL : ∀ k : ℕ, Integrable (fun ξ : ℝ => ‖ξ‖ ^ k) PL) :
    Integrable (fun ξ : ℝ => ξ ^ 4) PL := by
  refine (mL 4).congr (Eventually.of_forall fun ξ => ?_)
  show ‖ξ‖ ^ 4 = ξ ^ 4
  rw [Real.norm_eq_abs]; exact (by decide : Even 4).pow_abs ξ

include Hr in
/-- **`thm:convex`, class (b), for any label law with finite polynomial moments** (no Poincaré inequality; e.g.
binary or discrete labels), for real-valued observables with bounded differences in one label. -/
theorem convex_b_block (mL : ∀ k : ℕ, Integrable (fun ξ : ℝ => ‖ξ‖ ^ k) PL)
    (hT : 0 < T) (hM : Tendsto M atTop atTop) (D : CvxFam (r := r) Hl T α PL N M)
    (ζ : ∀ n, (Fin (N n) → ℝ) → (Fin (N n) → Tr2 T) → (Fin (M n) → Tr2 T) → ℝ) (hζ : UCObs ζ)
    (Lim : Idx → ℕ → ℝ) (hB : ∀ e K, Nonempty (ClassBBlock (D e) hT ζ K (Lim e K)))
    (γ : ∀ n, Ωc (Fin (N n)) (Fin (M n)) → ℝ → EuclideanSpace ℝ (Fin (M n)))
    (hγ : ∀ n ω, IsGF (Xm ω) (iteratedDeriv 1 l) (iteratedDeriv 1 r) ω.1 (γ n ω)) :
    ∃ (Le : Idx → ℝ) (ℓ : ℝ), (∀ e, Tendsto (Lim e) atTop (𝓝 (Le e))) ∧ Tendsto Le idxF (𝓝 ℓ) ∧
      ∀ τ > 0, Tendsto (fun n => (Pc (Fin (N n)) (Fin (M n)) PL).real
        {ω | τ < dist (ζ n ω.1 (trL hT (cont_dual (X := Xm ω) Hl.cd1 ω.1 (IsGF.cont ω.1 (hγ n ω))))
          (trR hT (IsGF.cont ω.1 (hγ n ω)))) ℓ}) atTop (𝓝 0) :=
  convex_core Hl Hr hT hM (integrable_pow4_of_mom mL) D ζ hζ Lim
    (fun e K τ hτ => (hB e K).some.fix mL hM hτ) γ hγ

include Hr in
/-- **`thm:convex`, class (b), for any label law with finite polynomial moments and observables valued in any
finite-dimensional real normed space `E`** (coordinates in a basis `b`). -/
theorem convex_b_block_finDim {d : Type*} [Fintype d]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (b : Module.Basis d ℝ E) (mL : ∀ k : ℕ, Integrable (fun ξ : ℝ => ‖ξ‖ ^ k) PL)
    (hT : 0 < T) (hM : Tendsto M atTop atTop) (D : CvxFam (r := r) Hl T α PL N M)
    (ζ : ∀ n, (Fin (N n) → ℝ) → (Fin (N n) → Tr2 T) → (Fin (M n) → Tr2 T) → E)
    (hζ : UCObs ζ) (Lim : Idx → ℕ → E)
    (hB : ∀ e K (a : d), Nonempty (ClassBBlock (D e) hT
      (fun n ξ vL vR => b.repr (ζ n ξ vL vR) a) K (b.repr (Lim e K) a)))
    (γ : ∀ n, Ωc (Fin (N n)) (Fin (M n)) → ℝ → EuclideanSpace ℝ (Fin (M n)))
    (hγ : ∀ n ω, IsGF (Xm ω) (iteratedDeriv 1 l) (iteratedDeriv 1 r) ω.1 (γ n ω)) :
    ∃ (Le : Idx → E) (ℓ : E), (∀ e, Tendsto (Lim e) atTop (𝓝 (Le e))) ∧ Tendsto Le idxF (𝓝 ℓ) ∧
      ∀ τ > 0, Tendsto (fun n => (Pc (Fin (N n)) (Fin (M n)) PL).real
        {ω | τ < dist (ζ n ω.1 (trL hT (cont_dual (X := Xm ω) Hl.cd1 ω.1 (IsGF.cont ω.1 (hγ n ω))))
          (trR hT (IsGF.cont ω.1 (hγ n ω)))) ℓ}) atTop (𝓝 0) := by
  let eLin : E ≃ₗ[ℝ] EuclideanSpace ℝ d := b.equivFun.trans (WithLp.linearEquiv 2 ℝ (d → ℝ)).symm
  let eCLE : E ≃L[ℝ] EuclideanSpace ℝ d := eLin.toContinuousLinearEquiv
  have hfix : ∀ (e : Idx) (K : ℕ) {τ : ℝ}, 0 < τ →
      Tendsto (fun n => (Pc (Fin (N n)) (Fin (M n)) PL).real
        {ω | τ < dist (ζ n ω.1 (fun i => rdLL hT ((D e).yL K n ω i)) fun j => rdRR hT ((D e).yR K n ω j))
          (Lim e K)}) atTop (𝓝 0) := by
    intro e K τ hτ
    by_cases hd : IsEmpty d
    · have heq : ∀ n, (Pc (Fin (N n)) (Fin (M n)) PL).real
          {ω | τ < dist (ζ n ω.1 (fun i => rdLL hT ((D e).yL K n ω i)) fun j => rdRR hT ((D e).yR K n ω j))
            (Lim e K)} = 0 := fun n => by
        have hempty : {ω : Ωc (Fin (N n)) (Fin (M n)) |
            τ < dist (ζ n ω.1 (fun i => rdLL hT ((D e).yL K n ω i)) fun j => rdRR hT ((D e).yR K n ω j))
              (Lim e K)} = ∅ := by
          ext ω
          simp only [Set.mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt]
          have h0 : ζ n ω.1 (fun i => rdLL hT ((D e).yL K n ω i)) (fun j => rdRR hT ((D e).yR K n ω j)) = Lim e K :=
            eCLE.injective (by ext a; exact (IsEmpty.false a).elim)
          rw [h0, dist_self]; exact hτ.le
        rw [hempty, measureReal_empty]
      simp_rw [heq]; exact tendsto_const_nhds
    · rw [not_isEmpty_iff] at hd
      have hcard : (0 : ℝ) < Fintype.card d := Nat.cast_pos.2 Fintype.card_pos
      set C := (‖(eCLE.symm : EuclideanSpace ℝ d →L[ℝ] E)‖ + 1) * Real.sqrt (Fintype.card d : ℝ)
      have hC : 0 < C := by positivity
      set τ' : ℝ := τ / C
      have hτ' : 0 < τ' := div_pos hτ hC
      have hcoord : ∀ a : d, Tendsto (fun n => (Pc (Fin (N n)) (Fin (M n)) PL).real
          {ω | τ' < dist (b.repr (ζ n ω.1 (fun i => rdLL hT ((D e).yL K n ω i))
            (fun j => rdRR hT ((D e).yR K n ω j))) a) (b.repr (Lim e K) a)})
          atTop (𝓝 0) := fun a => (hB e K a).some.fix mL hM hτ'
      have hsum : Tendsto (fun n => ∑ a : d, (Pc (Fin (N n)) (Fin (M n)) PL).real
          {ω | τ' < dist (b.repr (ζ n ω.1 (fun i => rdLL hT ((D e).yL K n ω i))
            (fun j => rdRR hT ((D e).yR K n ω j))) a) (b.repr (Lim e K) a)})
          atTop (𝓝 0) := by
        simpa using tendsto_finsetSum (Finset.univ : Finset d) fun a _ => hcoord a
      refine squeeze_zero (fun _ => measureReal_nonneg) (fun n => ?_) hsum
      have hsub : {ω : Ωc (Fin (N n)) (Fin (M n)) |
          τ < dist (ζ n ω.1 (fun i => rdLL hT ((D e).yL K n ω i)) fun j => rdRR hT ((D e).yR K n ω j)) (Lim e K)} ⊆
          ⋃ a : d, {ω | τ' < dist (b.repr (ζ n ω.1 (fun i => rdLL hT ((D e).yL K n ω i))
            (fun j => rdRR hT ((D e).yR K n ω j))) a) (b.repr (Lim e K) a)} := by
        intro ω hω
        simp only [Set.mem_ofPred_eq, mem_iUnion] at hω ⊢
        by_contra hall
        push Not at hall
        set x := ζ n ω.1 (fun i => rdLL hT ((D e).yL K n ω i)) fun j => rdRR hT ((D e).yR K n ω j)
        have hnorm_e : ‖eCLE (x - Lim e K)‖ ≤ Real.sqrt (Fintype.card d : ℝ) * τ' := by
          rw [EuclideanSpace.norm_eq]
          have hsum_le : ∑ a : d, ‖(eCLE (x - Lim e K)) a‖ ^ 2 ≤ (Fintype.card d : ℝ) * τ' ^ 2 := by
            calc ∑ a : d, ‖(eCLE (x - Lim e K)) a‖ ^ 2
                ≤ ∑ _a : d, τ' ^ 2 := Finset.sum_le_sum fun a _ => by
                  have ha := hall a
                  rw [Real.dist_eq] at ha
                  have he : (eCLE (x - Lim e K)) a = b.repr x a - b.repr (Lim e K) a := by
                    simp [eCLE, eLin, map_sub]
                  rw [he, Real.norm_eq_abs]
                  exact pow_le_pow_left₀ (abs_nonneg _) ha 2
              _ = (Fintype.card d : ℝ) * τ' ^ 2 := by simp
          calc Real.sqrt (∑ a : d, ‖(eCLE (x - Lim e K)) a‖ ^ 2)
              ≤ Real.sqrt ((Fintype.card d : ℝ) * τ' ^ 2) := Real.sqrt_le_sqrt hsum_le
            _ = Real.sqrt (Fintype.card d : ℝ) * τ' := by
                rw [Real.sqrt_mul hcard.le, Real.sqrt_sq hτ'.le]
        have hdist_le : dist x (Lim e K) ≤ τ := by
          rw [dist_eq_norm]
          have h2 := (eCLE.symm : EuclideanSpace ℝ d →L[ℝ] E).le_opNorm (eCLE (x - Lim e K))
          simp only [ContinuousLinearEquiv.coe_coe, eCLE.symm_apply_apply] at h2
          calc ‖x - Lim e K‖ ≤ ‖(eCLE.symm : EuclideanSpace ℝ d →L[ℝ] E)‖ * ‖eCLE (x - Lim e K)‖ := h2
            _ ≤ (‖(eCLE.symm : EuclideanSpace ℝ d →L[ℝ] E)‖ + 1) * (Real.sqrt (Fintype.card d : ℝ) * τ') :=
                mul_le_mul (by linarith) hnorm_e (norm_nonneg _) (by positivity)
            _ = C * τ' := by simp only [C]; ring
            _ = τ := mul_div_cancel₀ τ hC.ne'
        linarith
      exact (measureReal_mono hsub).trans (measureReal_iUnion_fintype_le _)
  exact convex_core Hl Hr hT hM (integrable_pow4_of_mom mL) D ζ hζ Lim (fun e K τ hτ => hfix e K hτ) γ hγ

/-- A probability law on `ℝ` with bounded support has finite moments of every order. -/
lemma integrable_pow_of_bdd {P : Measure ℝ} [IsProbabilityMeasure P] {R : ℝ} (hR : ∀ᵐ ξ ∂P, |ξ| ≤ R)
    (k : ℕ) : Integrable (fun ξ : ℝ => ‖ξ‖ ^ k) P := by
  refine Integrable.of_bound (C := |R| ^ k) (continuous_norm.pow k).aestronglyMeasurable ?_
  filter_upwards [hR] with ξ hξ
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), Real.norm_eq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (hξ.trans (le_abs_self R)) k

include Hr in
/-- **`thm:convex`, class (b), for labels with bounded support** (e.g. binary labels), with no moment or
Poincaré hypothesis. -/
theorem convex_b_bdd {R : ℝ} (hR : ∀ᵐ ξ ∂PL, |ξ| ≤ R)
    (hT : 0 < T) (hM : Tendsto M atTop atTop) (D : CvxFam (r := r) Hl T α PL N M)
    (ζ : ∀ n, (Fin (N n) → ℝ) → (Fin (N n) → Tr2 T) → (Fin (M n) → Tr2 T) → ℝ) (hζ : UCObs ζ)
    (Lim : Idx → ℕ → ℝ) (hB : ∀ e K, Nonempty (ClassBBlock (D e) hT ζ K (Lim e K)))
    (γ : ∀ n, Ωc (Fin (N n)) (Fin (M n)) → ℝ → EuclideanSpace ℝ (Fin (M n)))
    (hγ : ∀ n ω, IsGF (Xm ω) (iteratedDeriv 1 l) (iteratedDeriv 1 r) ω.1 (γ n ω)) :
    ∃ (Le : Idx → ℝ) (ℓ : ℝ), (∀ e, Tendsto (Lim e) atTop (𝓝 (Le e))) ∧ Tendsto Le idxF (𝓝 ℓ) ∧
      ∀ τ > 0, Tendsto (fun n => (Pc (Fin (N n)) (Fin (M n)) PL).real
        {ω | τ < dist (ζ n ω.1 (trL hT (cont_dual (X := Xm ω) Hl.cd1 ω.1 (IsGF.cont ω.1 (hγ n ω))))
          (trR hT (IsGF.cont ω.1 (hγ n ω)))) ℓ}) atTop (𝓝 0) :=
  convex_b_block Hl Hr (integrable_pow_of_bdd hR) hT hM D ζ hζ Lim hB γ hγ

end MainBlock

/-- The symmetric `±1` (Rademacher) law on `ℝ`. -/
noncomputable def rademacher : Measure ℝ :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac 1 + (1 / 2 : ℝ≥0∞) • Measure.dirac (-1)

instance isProbabilityMeasure_rademacher : IsProbabilityMeasure rademacher := by
  constructor
  simp only [rademacher, Measure.add_apply, Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [ENNReal.add_halves]

lemma rademacher_bdd : ∀ᵐ ξ ∂rademacher, |ξ| ≤ 1 := by
  rw [rademacher, ae_add_measure_iff]
  refine ⟨Measure.ae_smul_measure ?_ _, Measure.ae_smul_measure ?_ _⟩ <;>
    · rw [ae_dirac_iff (measurableSet_le (by fun_prop) measurable_const)]; norm_num

section Rademacher

variable {l r : ℝ → ℝ} {A B₃ B₄ L C₃ C₄ : ℝ} (Hl : LossHyp l A B₃ B₄) (Hr : LossHyp r L C₃ C₄)
  {T α : ℝ} {N M : ℕ → ℕ}

include Hr in
/-- **Concrete instance: `thm:convex`, class (b), for `±1` labels**, which satisfy no Poincaré inequality. -/
theorem convex_b_rademacher
    (hT : 0 < T) (hM : Tendsto M atTop atTop) (D : CvxFam (r := r) Hl T α rademacher N M)
    (ζ : ∀ n, (Fin (N n) → ℝ) → (Fin (N n) → Tr2 T) → (Fin (M n) → Tr2 T) → ℝ) (hζ : UCObs ζ)
    (Lim : Idx → ℕ → ℝ) (hB : ∀ e K, Nonempty (ClassBBlock (D e) hT ζ K (Lim e K)))
    (γ : ∀ n, Ωc (Fin (N n)) (Fin (M n)) → ℝ → EuclideanSpace ℝ (Fin (M n)))
    (hγ : ∀ n ω, IsGF (Xm ω) (iteratedDeriv 1 l) (iteratedDeriv 1 r) ω.1 (γ n ω)) :
    ∃ (Le : Idx → ℝ) (ℓ : ℝ), (∀ e, Tendsto (Lim e) atTop (𝓝 (Le e))) ∧ Tendsto Le idxF (𝓝 ℓ) ∧
      ∀ τ > 0, Tendsto (fun n => (Pc (Fin (N n)) (Fin (M n)) rademacher).real
        {ω | τ < dist (ζ n ω.1 (trL hT (cont_dual (X := Xm ω) Hl.cd1 ω.1 (IsGF.cont ω.1 (hγ n ω))))
          (trR hT (IsGF.cont ω.1 (hγ n ω)))) ℓ}) atTop (𝓝 0) :=
  convex_b_bdd Hl Hr rademacher_bdd hT hM D ζ hζ Lim hB γ hγ

end Rademacher

/-! ### Parametric losses `ℓ(z; y)` with non-Gaussian labels -/

section FixGen

variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
  [MeasurableSpace Y] [BorelSpace Y]
variable {ψ : Y → ℝ → ℝ} {r' : ℝ → ℝ} {T α : ℝ} {PL : Measure Y} [IsProbabilityMeasure PL] {N M : ℕ → ℕ}

/-- **Class (b) hypotheses at fixed `(ε, δ, K)`, parametric losses, Poincaré label laws**: `ClassBGen` without
`[IsGaussian PL]`. -/
structure ClassBGenPoincare (D : GalFamGen ψ r' T α PL N M) (hT : 0 < T)
    (ζ : ∀ n, (Fin (N n) → Y) → (Fin (N n) → Tr2 T) → (Fin (M n) → Tr2 T) → ℝ) (K : ℕ) (L : ℝ) where
  cζ : ℝ
  hcζ : 0 ≤ cζ
  q : ℕ
  o : ∀ n, (Fin (N n) → Y) × (Fin (M n) → Unit) →
    Frozen.Obs (EuclideanSpace ℝ ((Fin (N n) ⊕ Fin (M n)) × (Fin (K + 1) ⊕ Fin (K + 1))))
  comp : ∀ n w x, (o n w).Φ x = ζ n w.1 (fun i => rdLL hT (rowL (Sum.inl i) x))
    (fun j => rdRR hT (rowL (Sum.inr j) x))
  meas : ∀ n, MeasObs (o n)
  norm : ∀ n, ObsNormA (o n) (D.Q K n) (fun ξ => ‖ξ‖ ^ 2) (fun ς => ‖ς‖ ^ 2) cζ q
  normW : ∀ n, ObsW (o n) (D.Q K n) (fun ξ => ‖ξ‖ ^ 2) (fun ς => ‖ς‖ ^ 2) cζ q
  zero : ∀ n, ∃ (c : ℝ) (m : ℕ), ∀ w, |(o n w).Φ 0| ≤ c * (1 + ‖w‖) ^ m
  lim : Tendsto (fun n => ∫ p, (o n p.1).Φ ((((D.S K).seqFam (D.H K) (D.Q K) (D.same K) (0 : Y) () n).m p.1).X
    (Frozen.Core.thS 0 p.2)) ∂(PA (Fin (N n)) (Fin (M n)) PL (Measure.dirac ()) _)) atTop (𝓝 L)

/-- **Class (b) at fixed `(ε, δ, K)`, parametric losses, Poincaré label laws.** -/
theorem ClassBGenPoincare.fix {D : GalFamGen ψ r' T α PL N M} {hT : 0 < T}
    {CL : ℝ} (hPL : HasPoincare PL CL) (mL : ∀ k : ℕ, Integrable (fun ξ : Y => ‖ξ‖ ^ k) PL)
    {ζ : ∀ n, (Fin (N n) → Y) → (Fin (N n) → Tr2 T) → (Fin (M n) → Tr2 T) → ℝ} {K : ℕ} {L : ℝ}
    (B : ClassBGenPoincare D hT ζ K L) {Cξ : ℝ} (hL : RowC1 (D.FL K) Cξ) (hCξ : 0 ≤ Cξ)
    (hM : Tendsto M atTop atTop) {τ : ℝ} (hτ : 0 < τ) :
    Tendsto (fun n => (Pc (Fin (N n)) (Fin (M n)) PL).real
      {ω | τ < dist (ζ n ω.1 (fun i => rdLL hT (D.yL K n ω i)) fun j => rdRR hT (D.yR K n ω j)) L})
      atTop (𝓝 0) := by
  have : ∀ n, Nonempty (Fin (N n)) := fun n => ⟨⟨0, D.N_pos n⟩⟩
  have : ∀ n, Nonempty (Fin (M n)) := fun n => ⟨⟨0, D.M_pos n⟩⟩
  have hR : RowC1 (D.FR K) Cξ := rowC1_unit ((D.H K).regR.hc ()) hCξ
  have hPR : HasPoincare (Measure.dirac ()) 0 := hasPoincare_dirac ()
  have mR : ∀ k : ℕ, Integrable (fun ς : Unit => ‖ς‖ ^ k) (Measure.dirac ()) := fun k =>
    integrable_dirac (by simp)
  obtain ⟨C, hC⟩ := PopSol.obs_smooth_paper_poincare (D.S K) (D.H K) hPL hPR mL mR hL hR
    (D.Q K) (D.same K) (0 : Y) () B.hcζ B.q
  set F := (D.S K).seqFam (D.H K) (D.Q K) (D.same K) (0 : Y) () with hF
  set m0 : ℕ → ℝ := fun n => ∫ p, (B.o n p.1).Φ (((F n).m p.1).X (Frozen.Core.thS 0 p.2))
    ∂(PA (Fin (N n)) (Fin (M n)) PL (Measure.dirac ()) _) with hm0
  have hlim : Tendsto m0 atTop (𝓝 L) := B.lim
  set r : ℕ → ℝ := fun n => Real.sqrt (Fintype.card (Fin (N n))) with hr
  have hrt : Tendsto r atTop atTop := Real.tendsto_sqrt_atTop.comp (D.card_tendsto hM)
  have ht : Tendsto (fun n => τ / 2 * r n - C) atTop atTop :=
    tendsto_atTop_add_const_right _ (-C) (hrt.const_mul_atTop (half_pos hτ))
  have hb : Tendsto (fun n => C / (τ / 2 * r n - C) ^ 2) atTop (𝓝 0) :=
    ((tendsto_pow_atTop two_ne_zero).comp ht).const_div_atTop C
  have hb' : Tendsto (fun n => (ENNReal.ofReal (C / (τ / 2 * r n - C) ^ 2)).toReal) atTop (𝓝 0) := by
    have h := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
      ((ENNReal.continuous_ofReal.tendsto' 0 0 ENNReal.ofReal_zero).comp hb)
    rw [ENNReal.toReal_zero] at h
    exact h
  refine squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) ?_ hb'
  filter_upwards [ht.eventually (eventually_gt_atTop 0), hrt.eventually (eventually_gt_atTop 0),
    (Metric.tendsto_nhds.1 hlim) (τ / 2) (half_pos hτ)] with n htn hrn hmn
  have h3 := ((hC n (B.o n) (B.meas n) (B.norm n) (B.zero n) 1 ⟨zero_le_one, le_rfl⟩).2 (B.normW n)).2.2 _ htn
  set Z : ((Fin (N n) → Y) × (Fin (M n) → Unit)) ×
      (Fin (NC (Fin (N n)) (Fin (M n)) (Fin (K + 1) ⊕ Fin (K + 1)) + 1) → ℝ) → ℝ :=
    fun ω => (B.o n ω.1).Φ (sad ((D.S K).transfer (D.Q K n) (D.same K n)) ((D.H K).transfer (D.same K n)) ω) with hZd
  have hZ : Continuous Z :=
    (B.normW n).hC1.continuous.comp (continuous_fst.prodMk (GalFam.continuous_sad _ _))
  have hinv : ∀ ω, Z (Sm (Tm ω)) = Z ω := fun ω => by
    have e1 : (Sm (Tm (K := Fin (K + 1) ⊕ Fin (K + 1)) ω)).1 = ω.1 := Prod.ext rfl (funext fun _ => rfl)
    simp only [hZd, sad_inv, e1]
  have htr := transfer PL hZ hinv (m0 n) (τ / 2)
  have er : (C + (τ / 2 * r n - C)) / r n = τ / 2 := by field_simp; ring
  have h3' : (PA (Fin (N n)) (Fin (M n)) PL (Measure.dirac ())
      (NC (Fin (N n)) (Fin (M n)) (Fin (K + 1) ⊕ Fin (K + 1)))) {ω | τ / 2 ≤ |Z ω - m0 n|} ≤
      ENNReal.ofReal (C / (τ / 2 * r n - C) ^ 2) := by
    have h4 : (PA (Fin (N n)) (Fin (M n)) PL (Measure.dirac ())
      (NC (Fin (N n)) (Fin (M n)) (Fin (K + 1) ⊕ Fin (K + 1))))
        {ω | (C + (τ / 2 * r n - C)) / r n ≤ |Z ω - m0 n|} ≤ ENNReal.ofReal (C / (τ / 2 * r n - C) ^ 2) := h3
    rwa [er] at h4
  refine ENNReal.toReal_mono ENNReal.ofReal_ne_top ((measure_mono fun ω hω => ?_).trans (htr.trans_le h3'))
  have hω' : τ < |Z (Sm ω) - L| := by
    have h : τ < dist (ζ n ω.1 (fun i => rdLL hT (D.yL K n ω i)) fun j => rdRR hT (D.yR K n ω j)) L := hω
    have eZ : Z (Sm ω) = ζ n ω.1 (fun i => rdLL hT (D.yL K n ω i)) fun j => rdRR hT (D.yR K n ω j) :=
      B.comp n _ _
    rwa [Real.dist_eq, ← eZ] at h
  show τ / 2 ≤ |Z (Sm ω) - m0 n|
  have h1 := abs_sub_le (Z (Sm ω)) (m0 n) L
  rw [Real.dist_eq] at hmn
  linarith

/-- **Class (b) hypotheses at fixed `(ε, δ, K)`, parametric losses, arbitrary label laws**: `ObsW` replaced by
joint continuity and bounded differences `ObsBD` in one label (reference label `0`). -/
structure ClassBGenBlock (D : GalFamGen ψ r' T α PL N M) (hT : 0 < T)
    (ζ : ∀ n, (Fin (N n) → Y) → (Fin (N n) → Tr2 T) → (Fin (M n) → Tr2 T) → ℝ) (K : ℕ) (L : ℝ) where
  cζ : ℝ
  hcζ : 0 ≤ cζ
  q : ℕ
  o : ∀ n, (Fin (N n) → Y) × (Fin (M n) → Unit) →
    Frozen.Obs (EuclideanSpace ℝ ((Fin (N n) ⊕ Fin (M n)) × (Fin (K + 1) ⊕ Fin (K + 1))))
  comp : ∀ n w x, (o n w).Φ x = ζ n w.1 (fun i => rdLL hT (rowL (Sum.inl i) x))
    (fun j => rdRR hT (rowL (Sum.inr j) x))
  meas : ∀ n, MeasObs (o n)
  norm : ∀ n, ObsNormA (o n) (D.Q K n) (fun ξ => ‖ξ‖ ^ 2) (fun ς => ‖ς‖ ^ 2) cζ q
  cont : ∀ n, Continuous fun p : ((Fin (N n) → Y) × (Fin (M n) → Unit)) ×
    EuclideanSpace ℝ ((Fin (N n) ⊕ Fin (M n)) × (Fin (K + 1) ⊕ Fin (K + 1))) => (o n p.1).Φ p.2
  bd : ∀ n, ObsBD (o n) (D.Q K n) (fun ξ => ‖ξ‖ ^ 2) (fun ς => ‖ς‖ ^ 2) cζ q (0 : Y) ()
  zero : ∀ n, ∃ (c : ℝ) (m : ℕ), ∀ w, |(o n w).Φ 0| ≤ c * (1 + ‖w‖) ^ m
  lim : Tendsto (fun n => ∫ p, (o n p.1).Φ ((((D.S K).seqFam (D.H K) (D.Q K) (D.same K) (0 : Y) () n).m p.1).X
    (Frozen.Core.thS 0 p.2)) ∂(PA (Fin (N n)) (Fin (M n)) PL (Measure.dirac ()) _)) atTop (𝓝 L)

/-- **Class (b) at fixed `(ε, δ, K)`, parametric losses, arbitrary label laws** with finite polynomial moments.
`RowC1` of the `L`-rows is used only to bound the moments of `‖∇f(0; y)‖`. -/
theorem ClassBGenBlock.fix {D : GalFamGen ψ r' T α PL N M} {hT : 0 < T}
    (mL : ∀ k : ℕ, Integrable (fun ξ : Y => ‖ξ‖ ^ k) PL)
    {ζ : ∀ n, (Fin (N n) → Y) → (Fin (N n) → Tr2 T) → (Fin (M n) → Tr2 T) → ℝ} {K : ℕ} {L : ℝ}
    (B : ClassBGenBlock D hT ζ K L) {Cξ : ℝ} (hL : RowC1 (D.FL K) Cξ) (hCξ : 0 ≤ Cξ)
    (hM : Tendsto M atTop atTop) {τ : ℝ} (hτ : 0 < τ) :
    Tendsto (fun n => (Pc (Fin (N n)) (Fin (M n)) PL).real
      {ω | τ < dist (ζ n ω.1 (fun i => rdLL hT (D.yL K n ω i)) fun j => rdRR hT (D.yR K n ω j)) L})
      atTop (𝓝 0) := by
  have : ∀ n, Nonempty (Fin (N n)) := fun n => ⟨⟨0, D.N_pos n⟩⟩
  have : ∀ n, Nonempty (Fin (M n)) := fun n => ⟨⟨0, D.M_pos n⟩⟩
  have hR : RowC1 (D.FR K) Cξ := rowC1_unit ((D.H K).regR.hc ()) hCξ
  have mR : ∀ k : ℕ, Integrable (fun ς : Unit => ‖ς‖ ^ k) (Measure.dirac ()) := fun k =>
    integrable_dirac (by simp)
  have hm := rowMom_of_mom PL (Measure.dirac ()) (hL.withT (D.S K).tL) (hR.withT (D.S K).tR) mL mR
  obtain ⟨C, hC⟩ := PopSol.obs_smooth_paper_block (D.S K) (D.H K) mL mR hm.gL hm.gR
    (D.Q K) (D.same K) (0 : Y) () B.hcζ B.q
  set F := (D.S K).seqFam (D.H K) (D.Q K) (D.same K) (0 : Y) () with hF
  set m0 : ℕ → ℝ := fun n => ∫ p, (B.o n p.1).Φ (((F n).m p.1).X (Frozen.Core.thS 0 p.2))
    ∂(PA (Fin (N n)) (Fin (M n)) PL (Measure.dirac ()) _) with hm0
  have hlim : Tendsto m0 atTop (𝓝 L) := B.lim
  set r : ℕ → ℝ := fun n => Real.sqrt (Fintype.card (Fin (N n))) with hr
  have hrt : Tendsto r atTop atTop := Real.tendsto_sqrt_atTop.comp (D.card_tendsto hM)
  refine squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) ?_ (tail_to_zero hrt (C := C) hτ)
  filter_upwards [hrt.eventually (eventually_gt_atTop 0),
    (Metric.tendsto_nhds.1 hlim) (τ / 2) (half_pos hτ)] with n hrn hmn
  have htn : 0 < τ / 2 * r n := mul_pos (half_pos hτ) hrn
  have h3 := ((hC n (B.o n) (B.meas n) (B.norm n) (B.zero n) 1 ⟨zero_le_one, le_rfl⟩).2 (B.bd n)).2.2 _ htn
  set Z : ((Fin (N n) → Y) × (Fin (M n) → Unit)) ×
      (Fin (NC (Fin (N n)) (Fin (M n)) (Fin (K + 1) ⊕ Fin (K + 1)) + 1) → ℝ) → ℝ :=
    fun ω => (B.o n ω.1).Φ (sad ((D.S K).transfer (D.Q K n) (D.same K n)) ((D.H K).transfer (D.same K n)) ω) with hZd
  have hZ : Continuous Z := (B.cont n).comp (continuous_fst.prodMk (GalFam.continuous_sad _ _))
  have hinv : ∀ ω, Z (Sm (Tm ω)) = Z ω := fun ω => by
    have e1 : (Sm (Tm (K := Fin (K + 1) ⊕ Fin (K + 1)) ω)).1 = ω.1 := Prod.ext rfl (funext fun _ => rfl)
    simp only [hZd, sad_inv, e1]
  have htr := transfer PL hZ hinv (m0 n) (τ / 2)
  have er : τ / 2 * r n / r n = τ / 2 := by field_simp
  have h3' : (PA (Fin (N n)) (Fin (M n)) PL (Measure.dirac ())
      (NC (Fin (N n)) (Fin (M n)) (Fin (K + 1) ⊕ Fin (K + 1)))) {ω | τ / 2 ≤ |Z ω - m0 n|} ≤
      ENNReal.ofReal (C / (τ / 2 * r n) ^ 2) := by
    have h4 : (PA (Fin (N n)) (Fin (M n)) PL (Measure.dirac ())
      (NC (Fin (N n)) (Fin (M n)) (Fin (K + 1) ⊕ Fin (K + 1))))
        {ω | τ / 2 * r n / r n ≤ |Z ω - m0 n|} ≤ ENNReal.ofReal (C / (τ / 2 * r n) ^ 2) := h3
    rwa [er] at h4
  refine ENNReal.toReal_mono ENNReal.ofReal_ne_top ((measure_mono fun ω hω => ?_).trans (htr.trans_le h3'))
  have hω' : τ < |Z (Sm ω) - L| := by
    have h : τ < dist (ζ n ω.1 (fun i => rdLL hT (D.yL K n ω i)) fun j => rdRR hT (D.yR K n ω j)) L := hω
    have eZ : Z (Sm ω) = ζ n ω.1 (fun i => rdLL hT (D.yL K n ω i)) fun j => rdRR hT (D.yR K n ω j) :=
      B.comp n _ _
    rwa [Real.dist_eq, ← eZ] at h
  show τ / 2 ≤ |Z (Sm ω) - m0 n|
  have h1 := abs_sub_le (Z (Sm ω)) (m0 n) L
  rw [Real.dist_eq] at hmn
  linarith

end FixGen

section MainGen

variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
  [MeasurableSpace Y] [BorelSpace Y]
variable {ℓ : Y → ℝ → ℝ} {r : ℝ → ℝ} {A B₃ B₄ L C₃ C₄ Cy : ℝ} (Hl : GenLossHyp ℓ A B₃ B₄) (Hr : LossHyp r L C₃ C₄)
  {T α : ℝ} {PL : Measure Y} [IsProbabilityMeasure PL] {N M : ℕ → ℕ}

include Hr in
/-- **`thm:convex`, class (b), for parametric losses `ℓ(z; y)` and Poincaré label laws** in a finite-dimensional
space `Y`, under `GenLossY`. -/
theorem convexGen_b_poincare (Hy : GenLossY ℓ Cy) {CL : ℝ} (hPL : HasPoincare PL CL)
    (mL : ∀ k : ℕ, Integrable (fun ξ : Y => ‖ξ‖ ^ k) PL) (hT : 0 < T) (hM : Tendsto M atTop atTop)
    (hgp4 : Integrable (fun ξ : Y => (iteratedDeriv 1 (ℓ ξ) 0) ^ 4) PL)
    (D : CvxFamGen Hl r T α PL N M)
    (ζ : ∀ n, (Fin (N n) → Y) → (Fin (N n) → Tr2 T) → (Fin (M n) → Tr2 T) → ℝ) (hζ : UCObs ζ)
    (Lim : Idx → ℕ → ℝ) (hB : ∀ e K, Nonempty (ClassBGenPoincare (D e) hT ζ K (Lim e K)))
    (γ : ∀ n, ΩcY (Fin (N n)) (Fin (M n)) Y → ℝ → EuclideanSpace ℝ (Fin (M n)))
    (hγ : ∀ n ω, IsGFGen ℓ r (Xm ω) ω.1 (γ n ω)) :
    ∃ (Le : Idx → ℝ) (ℓ0 : ℝ), (∀ e, Tendsto (Lim e) atTop (𝓝 (Le e))) ∧ Tendsto Le idxF (𝓝 ℓ0) ∧
      ∀ τ > 0, Tendsto (fun n => (Pc (Fin (N n)) (Fin (M n)) PL).real
        {ω | τ < dist (ζ n ω.1 (trL hT (cont_vGen Hl (X := Xm ω) ω.1
            (continuous_iff_continuousAt.2 fun t => (hγ n ω).2 t |>.continuousAt)))
          (trR hT (continuous_iff_continuousAt.2 fun t => (hγ n ω).2 t |>.continuousAt))) ℓ0}) atTop (𝓝 0) := by
  refine convexGen_core Hl Hr hT hM (mL 4) hgp4 D ζ hζ Lim (fun e K τ hτ => ?_) γ hγ
  obtain ⟨C, hC0, hC⟩ := rowC1_gen Hl Hy e.hδ T hT.le (Kg := K + 1)
  exact (hB e K).some.fix hPL mL (hC _ ((D e).hgL K)) hC0 hM hτ

include Hr in
/-- **`thm:convex`, class (b), for parametric losses `ℓ(z; y)` and any label law with finite polynomial moments**
(no Poincaré inequality: e.g. discrete labels), under `GenLossY`. -/
theorem convexGen_b_block (Hy : GenLossY ℓ Cy)
    (mL : ∀ k : ℕ, Integrable (fun ξ : Y => ‖ξ‖ ^ k) PL) (hT : 0 < T) (hM : Tendsto M atTop atTop)
    (hgp4 : Integrable (fun ξ : Y => (iteratedDeriv 1 (ℓ ξ) 0) ^ 4) PL)
    (D : CvxFamGen Hl r T α PL N M)
    (ζ : ∀ n, (Fin (N n) → Y) → (Fin (N n) → Tr2 T) → (Fin (M n) → Tr2 T) → ℝ) (hζ : UCObs ζ)
    (Lim : Idx → ℕ → ℝ) (hB : ∀ e K, Nonempty (ClassBGenBlock (D e) hT ζ K (Lim e K)))
    (γ : ∀ n, ΩcY (Fin (N n)) (Fin (M n)) Y → ℝ → EuclideanSpace ℝ (Fin (M n)))
    (hγ : ∀ n ω, IsGFGen ℓ r (Xm ω) ω.1 (γ n ω)) :
    ∃ (Le : Idx → ℝ) (ℓ0 : ℝ), (∀ e, Tendsto (Lim e) atTop (𝓝 (Le e))) ∧ Tendsto Le idxF (𝓝 ℓ0) ∧
      ∀ τ > 0, Tendsto (fun n => (Pc (Fin (N n)) (Fin (M n)) PL).real
        {ω | τ < dist (ζ n ω.1 (trL hT (cont_vGen Hl (X := Xm ω) ω.1
            (continuous_iff_continuousAt.2 fun t => (hγ n ω).2 t |>.continuousAt)))
          (trR hT (continuous_iff_continuousAt.2 fun t => (hγ n ω).2 t |>.continuousAt))) ℓ0}) atTop (𝓝 0) := by
  refine convexGen_core Hl Hr hT hM (mL 4) hgp4 D ζ hζ Lim (fun e K τ hτ => ?_) γ hγ
  obtain ⟨C, hC0, hC⟩ := rowC1_gen Hl Hy e.hδ T hT.le (Kg := K + 1)
  exact (hB e K).some.fix mL (hC _ ((D e).hgL K)) hC0 hM hτ

end MainGen

end FrozenCGMT.BENRow
