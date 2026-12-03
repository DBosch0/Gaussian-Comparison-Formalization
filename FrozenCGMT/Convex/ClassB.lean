/-
**`thm:convex`, class (b)**, for Gaussian labels.

Let `ζ_n` be uniformly continuous on normalised balls (`UCObs`, as in the theorem). Suppose that at every fixed
`(ε, δ, K)` its composition with the Galerkin parametrisation satisfies the hypotheses of `cor:obs-smooth`, including
the gradient bound in the labels, and that its decoupled expectation converges as `n → ∞` (`ClassB`). Then
* `ClassB.fix`: at fixed `(ε, δ, K)`, `ζ_n` at the Galerkin saddle point converges in probability to that limit
  (`cor:obs-smooth` at the population fixed point, `Annealed/Paper`);
* **`convex_b`**: `ζ_n` at the gradient flow of the merely convex problem converges in probability to
  `lim_{ε,δ→0} lim_{K→∞}` of these limits, and all the limits exist.
-/
import FrozenCGMT.Convex.Core
import FrozenCGMT.Annealed.Paper

open MeasureTheory RealInnerProductSpace Filter Topology Set ProbabilityTheory FrozenCGMT.Bridge FrozenCGMT.BENP
open FrozenCGMT.Gauss FrozenCGMT.Annealed

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 400000

namespace FrozenCGMT.BENRow

/-- Smoothness in the label: `g^L(y; ξ) = g^L(y; 0) + ξ c`. -/
lemma rowC1_L {Kg : ℕ} {ψ : ℝ → ℝ} {T : ℝ} {G : RowSide ℝ (Fin Kg ⊕ Fin Kg)} (hg : G.g = gL ψ T)
    (hd : ContDiff ℝ 3 (G.g 0)) : RowC1 G ‖cL (Kg := Kg) T‖ := by
  have e : ∀ ξ y, G.g ξ y = G.g 0 y + ξ • cL T := fun ξ y => by rw [hg]; simp [gL]
  refine ⟨?_, fun ξ y => ?_⟩
  · have h : ContDiff ℝ 1 fun p : ℝ × EuclideanSpace ℝ (Fin Kg ⊕ Fin Kg) => G.g 0 p.2 + p.1 • cL T :=
      ((hd.of_le (by norm_num)).comp contDiff_snd).add (contDiff_fst.smul contDiff_const)
    have e' : (fun p : ℝ × EuclideanSpace ℝ (Fin Kg ⊕ Fin Kg) => G.g p.1 p.2) =
        fun p => G.g 0 p.2 + p.1 • cL T := funext fun p => e p.1 p.2
    rw [e']; exact h
  · have h : HasDerivAt (fun ξ => G.g ξ y) (cL T) ξ := by
      have e' : (fun ξ => G.g ξ y) = fun ξ => G.g 0 y + ξ • cL T := funext fun ξ => e ξ y
      rw [e']
      simpa using ((hasDerivAt_id ξ).smul_const (cL (Kg := Kg) T)).const_add (G.g 0 y)
    rw [h.hasFDerivAt.fderiv]
    simp

/-- Nothing to check for a trivial row input. -/
lemma rowC1_unit {Kg : ℕ} {G : RowSide Unit (Fin Kg ⊕ Fin Kg)} (hd : ContDiff ℝ 3 (G.g ())) {C : ℝ}
    (hC : 0 ≤ C) : RowC1 G C := by
  refine ⟨?_, fun ξ y => ?_⟩
  · have h : ContDiff ℝ 1 fun p : Unit × EuclideanSpace ℝ (Fin Kg ⊕ Fin Kg) => G.g () p.2 :=
      (hd.of_le (by norm_num)).comp contDiff_snd
    exact h
  · rw [Subsingleton.elim (fderiv ℝ (fun ξ => G.g ξ y) ξ) 0, norm_zero]; exact hC

section Fix

variable {ψ r' : ℝ → ℝ} {T α : ℝ} {PL : Measure ℝ} {N M : ℕ → ℕ}

/-- **The hypotheses of class (b) at fixed `(ε, δ, K)`**, for the Galerkin problems `D` at dimension `K + 1`: the
composition of `ζ` with the Galerkin parametrisation satisfies the hypotheses of `cor:obs-smooth`, and its decoupled
expectation converges to `L`. -/
structure ClassB [IsGaussian PL] (D : GalFam ψ r' T α PL N M) (hT : 0 < T)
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

/-- **Class (b) at fixed `(ε, δ, K)`**: convergence in probability to the limit of the decoupled expectations. -/
theorem ClassB.fix [IsGaussian PL] {D : GalFam ψ r' T α PL N M} {hT : 0 < T}
    {ζ : ∀ n, (Fin (N n) → ℝ) → (Fin (N n) → Tr2 T) → (Fin (M n) → Tr2 T) → ℝ} {K : ℕ} {L : ℝ}
    (B : ClassB D hT ζ K L) (hM : Tendsto M atTop atTop) {τ : ℝ} (hτ : 0 < τ) :
    Tendsto (fun n => (Pc (Fin (N n)) (Fin (M n)) PL).real
      {ω | τ < dist (ζ n ω.1 (fun i => rdLL hT (D.yL K n ω i)) fun j => rdRR hT (D.yR K n ω j)) L})
      atTop (𝓝 0) := by
  have : ∀ n, Nonempty (Fin (N n)) := fun n => ⟨⟨0, D.N_pos n⟩⟩
  have : ∀ n, Nonempty (Fin (M n)) := fun n => ⟨⟨0, D.M_pos n⟩⟩
  have hL : RowC1 (D.FL K) ‖cL (Kg := K + 1) T‖ := rowC1_L (D.hgL K) ((D.H K).regL.hc 0)
  have hR : RowC1 (D.FR K) ‖cL (Kg := K + 1) T‖ := rowC1_unit ((D.H K).regR.hc ()) (norm_nonneg _)
  obtain ⟨C, hC⟩ := PopSol.obs_smooth_paper (D.S K) (D.H K) hL hR (D.Q K) (D.same K) (0:ℝ) () B.hcζ B.q
  set F := (D.S K).seqFam (D.H K) (D.Q K) (D.same K) (0:ℝ) () with hF
  set m0 : ℕ → ℝ := fun n => ∫ p, (B.o n p.1).Φ (((F n).m p.1).X (Frozen.Core.thS 0 p.2))
    ∂(PA (Fin (N n)) (Fin (M n)) PL (Measure.dirac ()) _) with hm0
  have hlim : Tendsto m0 atTop (𝓝 L) := B.lim
  set r : ℕ → ℝ := fun n => Real.sqrt (Fintype.card (Fin (N n))) with hr
  have hrt : Tendsto r atTop atTop := Real.tendsto_sqrt_atTop.comp (D.card_tendsto hM)
  -- `t_n = τ√n/2 − C → ∞`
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

end Fix

section Main

variable {l r : ℝ → ℝ} {A B₃ B₄ L C₃ C₄ : ℝ} (Hl : LossHyp l A B₃ B₄) (Hr : LossHyp r L C₃ C₄)
  {T α : ℝ} {PL : Measure ℝ} [IsGaussian PL] {N M : ℕ → ℕ}

include Hr in
/-- **`thm:convex`, class (b)**, with Gaussian labels. -/
theorem convex_b (hT : 0 < T) (hM : Tendsto M atTop atTop) (D : CvxFam (r := r) Hl T α PL N M)
    (ζ : ∀ n, (Fin (N n) → ℝ) → (Fin (N n) → Tr2 T) → (Fin (M n) → Tr2 T) → ℝ) (hζ : UCObs ζ)
    (Lim : Idx → ℕ → ℝ) (hB : ∀ e K, Nonempty (ClassB (D e) hT ζ K (Lim e K)))
    (γ : ∀ n, Ωc (Fin (N n)) (Fin (M n)) → ℝ → EuclideanSpace ℝ (Fin (M n)))
    (hγ : ∀ n ω, IsGF (Xm ω) (iteratedDeriv 1 l) (iteratedDeriv 1 r) ω.1 (γ n ω)) :
    ∃ (Le : Idx → ℝ) (ℓ : ℝ), (∀ e, Tendsto (Lim e) atTop (𝓝 (Le e))) ∧ Tendsto Le idxF (𝓝 ℓ) ∧
      ∀ τ > 0, Tendsto (fun n => (Pc (Fin (N n)) (Fin (M n)) PL).real
        {ω | τ < dist (ζ n ω.1 (trL hT (cont_dual (X := Xm ω) Hl.cd1 ω.1 (IsGF.cont ω.1 (hγ n ω))))
          (trR hT (IsGF.cont ω.1 (hγ n ω)))) ℓ}) atTop (𝓝 0) := by
  have hm4 : Integrable (fun ξ : ℝ => ξ ^ 4) PL := by
    refine (gauss_four PL).congr (Eventually.of_forall fun ξ => ?_)
    show ‖ξ‖ ^ 4 = ξ ^ 4
    rw [Real.norm_eq_abs]; exact (by decide : Even 4).pow_abs ξ
  exact convex_core Hl Hr hT hM hm4 D ζ hζ Lim (fun e K τ hτ => (hB e K).some.fix hM hτ) γ hγ

end Main

end FrozenCGMT.BENRow
