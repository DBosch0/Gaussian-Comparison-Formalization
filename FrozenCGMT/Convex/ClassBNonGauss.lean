/-
**`thm:convex`, class (b) for non-Gaussian labels** (satisfying any Poincaré inequality `HasPoincare PL CL`
and finite polynomial moments), for both real-valued and finite-dimensional vector-valued observables.

Uses `Annealed/PoincareGen` (`PopSol.obs_smooth_paper_poincare` + `hasPoincare_dirac`) in place of
Gaussian Poincaré (`PopSol.obs_smooth_paper`):
* `ClassBPoincare`, **`ClassBPoincare.fix`**: at fixed `(ε, δ, K)`, convergence in probability to the
  decoupled limit for any label law `PL` satisfying `HasPoincare PL CL` and finite polynomial moments.
* **`convex_b_poincare`**: `thm:convex` class (b) for real-valued observables and non-Gaussian labels.
* **`convex_b_poincare_finDim`**: `thm:convex` class (b) for observables valued in any finite-dimensional
  real normed space `E` and non-Gaussian labels.
* **`convex_b_uniform`**: concrete non-Gaussian instantiation for uniform labels `unifIcc a b` on `[a, b]`.
-/
import FrozenCGMT.Convex.ClassBVec
import FrozenCGMT.Annealed.PoincareGen

open MeasureTheory RealInnerProductSpace Filter Topology Set ProbabilityTheory FrozenCGMT.Bridge FrozenCGMT.BENP
open FrozenCGMT.Gauss FrozenCGMT.Annealed

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 400000

namespace FrozenCGMT.BENRow

section FixNonGauss

variable {ψ r' : ℝ → ℝ} {T α : ℝ} {PL : Measure ℝ} [IsProbabilityMeasure PL] {N M : ℕ → ℕ}

/-- **Class (b) hypotheses at fixed `(ε, δ, K)` for non-Gaussian labels**: identical to `ClassB`,
without `[IsGaussian PL]`. -/
structure ClassBPoincare (D : GalFam ψ r' T α PL N M) (hT : 0 < T)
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
  normW : ∀ n, ObsW (o n) (D.Q K n) (fun ξ => ‖ξ‖ ^ 2) (fun ς => ‖ς‖ ^ 2) cζ q
  zero : ∀ n, ∃ (c : ℝ) (m : ℕ), ∀ w, |(o n w).Φ 0| ≤ c * (1 + ‖w‖) ^ m
  lim : Tendsto (fun n => ∫ p, (o n p.1).Φ ((((D.S K).seqFam (D.H K) (D.Q K) (D.same K) (0:ℝ) () n).m p.1).X
    (Frozen.Core.thS 0 p.2)) ∂(PA (Fin (N n)) (Fin (M n)) PL (Measure.dirac ()) _)) atTop (𝓝 L)

/-- **Class (b) at fixed `(ε, δ, K)` for non-Gaussian labels**: convergence in probability to `L`
under `HasPoincare PL CL` and finite polynomial moments of `PL`. -/
theorem ClassBPoincare.fix {D : GalFam ψ r' T α PL N M} {hT : 0 < T}
    {CL : ℝ} (hPL : HasPoincare PL CL) (mL : ∀ k : ℕ, Integrable (fun ξ : ℝ => ‖ξ‖ ^ k) PL)
    {ζ : ∀ n, (Fin (N n) → ℝ) → (Fin (N n) → Tr2 T) → (Fin (M n) → Tr2 T) → ℝ} {K : ℕ} {L : ℝ}
    (B : ClassBPoincare D hT ζ K L) (hM : Tendsto M atTop atTop) {τ : ℝ} (hτ : 0 < τ) :
    Tendsto (fun n => (Pc (Fin (N n)) (Fin (M n)) PL).real
      {ω | τ < dist (ζ n ω.1 (fun i => rdLL hT (D.yL K n ω i)) fun j => rdRR hT (D.yR K n ω j)) L})
      atTop (𝓝 0) := by
  have : ∀ n, Nonempty (Fin (N n)) := fun n => ⟨⟨0, D.N_pos n⟩⟩
  have : ∀ n, Nonempty (Fin (M n)) := fun n => ⟨⟨0, D.M_pos n⟩⟩
  have hL : RowC1 (D.FL K) ‖cL (Kg := K + 1) T‖ := rowC1_L (D.hgL K) ((D.H K).regL.hc 0)
  have hR : RowC1 (D.FR K) ‖cL (Kg := K + 1) T‖ := rowC1_unit ((D.H K).regR.hc ()) (norm_nonneg _)
  have hPR : HasPoincare (Measure.dirac ()) 0 := hasPoincare_dirac ()
  have mR : ∀ k : ℕ, Integrable (fun ς : Unit => ‖ς‖ ^ k) (Measure.dirac ()) := fun k =>
    integrable_dirac (by simp)
  obtain ⟨C, hC⟩ := PopSol.obs_smooth_paper_poincare (D.S K) (D.H K) hPL hPR mL mR hL hR
    (D.Q K) (D.same K) (0:ℝ) () B.hcζ B.q
  set F := (D.S K).seqFam (D.H K) (D.Q K) (D.same K) (0:ℝ) () with hF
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
  set Z : ((Fin (N n) → ℝ) × (Fin (M n) → Unit)) ×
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

end FixNonGauss

section MainNonGauss

variable {l r : ℝ → ℝ} {A B₃ B₄ L C₃ C₄ : ℝ} (Hl : LossHyp l A B₃ B₄) (Hr : LossHyp r L C₃ C₄)
  {T α : ℝ} {PL : Measure ℝ} [IsProbabilityMeasure PL] {N M : ℕ → ℕ}

include Hr in
/-- **`thm:convex`, class (b) for non-Gaussian labels** satisfying any Poincaré inequality
`HasPoincare PL CL` and finite polynomial moments. -/
theorem convex_b_poincare {CL : ℝ} (hPL : HasPoincare PL CL)
    (mL : ∀ k : ℕ, Integrable (fun ξ : ℝ => ‖ξ‖ ^ k) PL)
    (hT : 0 < T) (hM : Tendsto M atTop atTop) (D : CvxFam (r := r) Hl T α PL N M)
    (ζ : ∀ n, (Fin (N n) → ℝ) → (Fin (N n) → Tr2 T) → (Fin (M n) → Tr2 T) → ℝ) (hζ : UCObs ζ)
    (Lim : Idx → ℕ → ℝ) (hB : ∀ e K, Nonempty (ClassBPoincare (D e) hT ζ K (Lim e K)))
    (γ : ∀ n, Ωc (Fin (N n)) (Fin (M n)) → ℝ → EuclideanSpace ℝ (Fin (M n)))
    (hγ : ∀ n ω, IsGF (Xm ω) (iteratedDeriv 1 l) (iteratedDeriv 1 r) ω.1 (γ n ω)) :
    ∃ (Le : Idx → ℝ) (ℓ : ℝ), (∀ e, Tendsto (Lim e) atTop (𝓝 (Le e))) ∧ Tendsto Le idxF (𝓝 ℓ) ∧
      ∀ τ > 0, Tendsto (fun n => (Pc (Fin (N n)) (Fin (M n)) PL).real
        {ω | τ < dist (ζ n ω.1 (trL hT (cont_dual (X := Xm ω) Hl.cd1 ω.1 (IsGF.cont ω.1 (hγ n ω))))
          (trR hT (IsGF.cont ω.1 (hγ n ω)))) ℓ}) atTop (𝓝 0) := by
  have hm4 : Integrable (fun ξ : ℝ => ξ ^ 4) PL := by
    refine (mL 4).congr (Eventually.of_forall fun ξ => ?_)
    show ‖ξ‖ ^ 4 = ξ ^ 4
    rw [Real.norm_eq_abs]; exact (by decide : Even 4).pow_abs ξ
  exact convex_core Hl Hr hT hM hm4 D ζ hζ Lim (fun e K τ hτ => (hB e K).some.fix hPL mL hM hτ) γ hγ

include Hr in
/-- **`thm:convex`, class (b) for non-Gaussian labels and observables valued in any finite-dimensional
real normed space `E`** (via any basis `b : Module.Basis d ℝ E`). -/
theorem convex_b_poincare_finDim {d : Type*} [Fintype d]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (b : Module.Basis d ℝ E)
    {CL : ℝ} (hPL : HasPoincare PL CL) (mL : ∀ k : ℕ, Integrable (fun ξ : ℝ => ‖ξ‖ ^ k) PL)
    (hT : 0 < T) (hM : Tendsto M atTop atTop) (D : CvxFam (r := r) Hl T α PL N M)
    (ζ : ∀ n, (Fin (N n) → ℝ) → (Fin (N n) → Tr2 T) → (Fin (M n) → Tr2 T) → E)
    (hζ : UCObs ζ) (Lim : Idx → ℕ → E)
    (hB : ∀ e K (a : d), Nonempty (ClassBPoincare (D e) hT
      (fun n ξ vL vR => b.repr (ζ n ξ vL vR) a) K (b.repr (Lim e K) a)))
    (γ : ∀ n, Ωc (Fin (N n)) (Fin (M n)) → ℝ → EuclideanSpace ℝ (Fin (M n)))
    (hγ : ∀ n ω, IsGF (Xm ω) (iteratedDeriv 1 l) (iteratedDeriv 1 r) ω.1 (γ n ω)) :
    ∃ (Le : Idx → E) (ℓ : E), (∀ e, Tendsto (Lim e) atTop (𝓝 (Le e))) ∧ Tendsto Le idxF (𝓝 ℓ) ∧
      ∀ τ > 0, Tendsto (fun n => (Pc (Fin (N n)) (Fin (M n)) PL).real
        {ω | τ < dist (ζ n ω.1 (trL hT (cont_dual (X := Xm ω) Hl.cd1 ω.1 (IsGF.cont ω.1 (hγ n ω))))
          (trR hT (IsGF.cont ω.1 (hγ n ω)))) ℓ}) atTop (𝓝 0) := by
  have hm4 : Integrable (fun ξ : ℝ => ξ ^ 4) PL := by
    refine (mL 4).congr (Eventually.of_forall fun ξ => ?_)
    show ‖ξ‖ ^ 4 = ξ ^ 4
    rw [Real.norm_eq_abs]; exact (by decide : Even 4).pow_abs ξ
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
          atTop (𝓝 0) := fun a => (hB e K a).some.fix hPL mL hM hτ'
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
  exact convex_core Hl Hr hT hM hm4 D ζ hζ Lim (fun e K τ hτ => hfix e K hτ) γ hγ

include Hr in
/-- **Concrete non-Gaussian instantiation**: `thm:convex` class (b) for uniform labels on `[a, b]`
(`a < b`), for real-valued observables. -/
theorem convex_b_uniform {a b : ℝ} (hab : a < b)
    (hT : 0 < T) (hM : Tendsto M atTop atTop)
    (D : @CvxFam l r A B₃ B₄ Hl T α (unifIcc a b) N M)
    (ζ : ∀ n, (Fin (N n) → ℝ) → (Fin (N n) → Tr2 T) → (Fin (M n) → Tr2 T) → ℝ) (hζ : UCObs ζ)
    (Lim : Idx → ℕ → ℝ) (hB : ∀ e K, Nonempty (ClassBPoincare (D e) hT ζ K (Lim e K)))
    (γ : ∀ n, Ωc (Fin (N n)) (Fin (M n)) → ℝ → EuclideanSpace ℝ (Fin (M n)))
    (hγ : ∀ n ω, IsGF (Xm ω) (iteratedDeriv 1 l) (iteratedDeriv 1 r) ω.1 (γ n ω)) :
    ∃ (Le : Idx → ℝ) (ℓ : ℝ), (∀ e, Tendsto (Lim e) atTop (𝓝 (Le e))) ∧ Tendsto Le idxF (𝓝 ℓ) ∧
      ∀ τ > 0, Tendsto (fun n => (Pc (Fin (N n)) (Fin (M n)) (unifIcc a b)).real
        {ω | τ < dist (ζ n ω.1 (trL hT (cont_dual (X := Xm ω) Hl.cd1 ω.1 (IsGF.cont ω.1 (hγ n ω))))
          (trR hT (IsGF.cont ω.1 (hγ n ω)))) ℓ}) atTop (𝓝 0) := by
  have : IsProbabilityMeasure (unifIcc a b) := isProbabilityMeasure_unifIcc hab
  exact convex_b_poincare Hl Hr (hasPoincare_uniform hab) (integrable_pow_unifIcc hab) hT hM D ζ hζ Lim hB γ hγ

end MainNonGauss

end FrozenCGMT.BENRow
