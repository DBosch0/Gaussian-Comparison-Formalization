/-
**`thm:convex`: the three-index limit for uniformly continuous observables.**

`l` and `r` are convex and `C⁴` with bounded second to fourth derivatives (`LossHyp`); no strong convexity is assumed.
For `e = (ε, δ) ∈ (0,1]²` the regularised problem has loss `l_δ` and regulariser `r_ε`, `ψ_δ = psiD` is the conjugate of
`l_δ`, and `GalFam` contains its Galerkin problems for all `K` with their fixed points (`convexFam_exists`).

**`convex_core`**: let `ζ_n` be a function of the labels and of the trajectories `(v₁, v₂)_i`, `(w, ρ)_j`, uniformly
continuous on balls of the normalised norm with a modulus that does not depend on `n` (`UCObs`). If at every fixed
`(ε, δ, K)` its value at the Galerkin saddle point converges in probability to a constant `L_{ε,δ,K}`, then the limits
`lim_{ε,δ→0} lim_{K→∞} L_{ε,δ,K}` exist and `ζ_n` at the gradient flow of the *unregularised* problem converges to this
iterated limit in probability.
-/
import FrozenCGMT.Convex.Tools

open MeasureTheory RealInnerProductSpace Filter Topology Set FrozenCGMT.Bridge FrozenCGMT.BENP

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option linter.style.haveILetI false
set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000

namespace FrozenCGMT.BENRow

/-! ### Regularisation parameters -/

/-- `(ε, δ) ∈ (0, 1]²`. -/
structure Idx where
  ε : ℝ
  δ : ℝ
  hε : 0 < ε
  hε1 : ε ≤ 1
  hδ : 0 < δ
  hδ1 : δ ≤ 1

/-- `(ε, δ) → (0, 0)`. -/
def idxF : Filter Idx := comap (fun e => (e.ε, e.δ)) (𝓝 ((0:ℝ), (0:ℝ)))

instance : idxF.NeBot := by
  refine comap_neBot fun t ht => ?_
  have h1 : Tendsto (fun n : ℕ => (1 / ((n:ℝ) + 1), 1 / ((n:ℝ) + 1))) atTop (𝓝 ((0:ℝ), (0:ℝ))) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.prodMk_nhds tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨n, hn⟩ := (h1.eventually ht).exists
  have hp : (0:ℝ) < 1 / ((n:ℝ) + 1) := by positivity
  have h2 : 1 / ((n:ℝ) + 1) ≤ 1 := (div_le_one (by positivity)).2 (by linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)])
  exact ⟨⟨_, _, hp, h2, hp, h2⟩, hn⟩

lemma idxF_sum : Tendsto (fun e : Idx => (e.ε + e.δ) ^ 2) idxF (𝓝 0) := by
  have h : Tendsto (fun x : ℝ × ℝ => (x.1 + x.2) ^ 2) (𝓝 ((0:ℝ), (0:ℝ))) (𝓝 0) := by
    have hc : Continuous fun x : ℝ × ℝ => (x.1 + x.2) ^ 2 := by fun_prop
    simpa using hc.tendsto ((0:ℝ), (0:ℝ))
  exact h.comp tendsto_comap

section Problem

variable {l r : ℝ → ℝ} {A B₃ B₄ L C₃ C₄ : ℝ} (Hl : LossHyp l A B₃ B₄) (Hr : LossHyp r L C₃ C₄)

/-- `ψ_δ = l_δ*`. -/
noncomputable def psiD {δ : ℝ} (hδ : 0 < δ) : ℝ → ℝ := (conj_psiHyp (Hl.reg hδ)).choose

/-- **`ψ_δ` satisfies `ass:reg`**, with the bounds of the paper. -/
theorem psiD_hyp {δ : ℝ} (hδ : 0 < δ) : PsiHyp (psiD Hl hδ) (A + δ) (1 / δ) (B₃ * (1 / δ) ^ 3)
    (B₄ * (1 / δ) ^ 4 + 3 * B₃ ^ 2 * (1 / δ) ^ 5) := (conj_psiHyp (Hl.reg hδ)).choose_spec.1

/-- `l_δ'` is the inverse of `ψ_δ'`. -/
theorem psiD_inv {δ : ℝ} (hδ : 0 < δ) (u : ℝ) : iteratedDeriv 1 (psiD Hl hδ) (iteratedDeriv 1 (regl l δ) u) = u :=
  (conj_psiHyp (Hl.reg hδ)).choose_spec.2.1 u

/-- The Galerkin problems of the regularised problems, at all `(ε, δ, K, n)`. -/
abbrev CvxFam (T α : ℝ) (PL : Measure ℝ) (N M : ℕ → ℕ) : Type _ :=
  ∀ e : Idx, GalFam (psiD Hl e.hδ) (iteratedDeriv 1 (regl r e.ε)) T α PL N M

/-- **The fixed points exist for every `(ε, δ, K)`.** -/
theorem convexFam_exists {T : ℝ} (hT : 0 < T) {α : ℝ} (hα : 0 < α) {N M : ℕ → ℕ} (hN : ∀ n, 1 ≤ N n)
    (hNM : ∀ n, (N n : ℝ) = α * M n) (PL : Measure ℝ) [IsProbabilityMeasure PL]
    (h2 : Integrable (fun ξ : ℝ => ξ ^ 2) PL) (hm4 : Integrable (fun ξ : ℝ => ξ ^ 4) PL) :
    ∃ D : CvxFam (r := r) Hl T α PL N M, ∀ e K,
      (D e).FL K = sideL (psiD_hyp Hl e.hδ) hT (Hr.reg e.hε).inv_pos (Kg := K + 1) ∧
      (D e).FR K = sideRreg (Hr.reg e.hε) T (psiD_hyp Hl e.hδ).hA hT (Kg := K + 1) := by
  have h := fun e : Idx => regFam_exists (psiD_hyp Hl e.hδ) hT hα hN hNM PL h2 hm4 (Hr.reg e.hε)
  exact ⟨fun e => (h e).choose, fun e K => ⟨(h e).choose_spec.1 K, (h e).choose_spec.2 K⟩⟩

end Problem

/-! ### Trajectories -/

section Traj

variable {τ : Type*} [Fintype τ] [Nonempty τ] {T : ℝ} (hT : 0 < T) {γ γ' : ℝ → EuclideanSpace ℝ τ}
  (hγ : Continuous γ) (hγ' : Continuous γ')

lemma norm_trL (i : τ) : ‖trL hT hγ i‖ = ‖trW hT hγ i‖ := by simp [trL, Prod.norm_def]

lemma norm_trR (i : τ) : ‖trR hT hγ i‖ = ‖trW hT hγ i‖ := by simp [trR, Prod.norm_def]

lemma norm_trL_sub (i : τ) : ‖trL hT hγ i - trL hT hγ' i‖ = ‖trW hT hγ i - trW hT hγ' i‖ := by
  simp [trL, Prod.norm_def]

lemma norm_trR_sub (i : τ) : ‖trR hT hγ i - trR hT hγ' i‖ = ‖trW hT hγ i - trW hT hγ' i‖ := by
  have e : -trW hT hγ i - -trW hT hγ' i = -(trW hT hγ i - trW hT hγ' i) := by abel
  simp only [trR, Prod.norm_def, Prod.fst_sub, Prod.snd_sub, e, norm_neg, max_self]

lemma avg_trW {B : ℝ} (h : ∀ t ∈ Icc 0 T, ‖γ t‖ ^ 2 ≤ B * Fintype.card τ) :
    avg (fun i => ‖trW hT hγ i‖ ^ 2) ≤ T * B := by
  have cγ : ∀ i, Continuous fun t => γ t i := fun i => (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp hγ
  refine avg_le _ ?_
  have := sum_int_le hT (fun i t => γ t i) cγ fun t ht => by rw [← nsq]; exact h t ht
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_)) (this.trans (le_of_eq (by ring)))
  exact norm_toLp hT (memLp_cont hT (cγ i).continuousOn)

lemma avg_trW_sub {B : ℝ} (h : ∀ t ∈ Icc 0 T, ‖γ t - γ' t‖ ^ 2 ≤ B * Fintype.card τ) :
    avg (fun i => ‖trW hT hγ i - trW hT hγ' i‖ ^ 2) ≤ T * B := by
  have cγ : ∀ i, Continuous fun t => γ t i := fun i => (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp hγ
  have cγ' : ∀ i, Continuous fun t => γ' t i := fun i => (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp hγ'
  refine avg_le _ ?_
  have := sum_int_le hT (fun i t => γ t i - γ' t i) (fun i => (cγ i).sub (cγ' i)) fun t ht => by
    have h1 := h t ht
    rw [nsq] at h1
    exact h1
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_)) (this.trans (le_of_eq (by ring)))
  exact norm_sub_toLp hT (memLp_cont hT (cγ i).continuousOn) (memLp_cont hT (cγ' i).continuousOn)

end Traj

/-- **Uniform continuity on normalised balls**, with a modulus that does not depend on `n`. -/
def UCObs {A : Type*} [PseudoMetricSpace A] {T : ℝ} {N M : ℕ → ℕ} {Y : Type*} [Norm Y]
    (ζ : ∀ n, (Fin (N n) → Y) → (Fin (N n) → Tr2 T) → (Fin (M n) → Tr2 T) → A) : Prop :=
  ∀ m τ : ℝ, 0 < τ → ∃ d : ℝ, 0 < d ∧ ∀ n (ξ : Fin (N n) → Y) (x x' : Fin (N n) → Tr2 T) (y y' : Fin (M n) → Tr2 T),
    avg (fun i => ‖ξ i‖ ^ 2) ≤ m → avg (fun i => ‖x i‖ ^ 2) ≤ m → avg (fun i => ‖x' i‖ ^ 2) ≤ m →
    avg (fun j => ‖y j‖ ^ 2) ≤ m → avg (fun j => ‖y' j‖ ^ 2) ≤ m →
    avg (fun i => ‖x i - x' i‖ ^ 2) ≤ d → avg (fun j => ‖y j - y' j‖ ^ 2) ≤ d →
    dist (ζ n ξ x y) (ζ n ξ x' y') ≤ τ

section Main

variable {l r : ℝ → ℝ} {A B₃ B₄ L C₃ C₄ : ℝ} (Hl : LossHyp l A B₃ B₄) (Hr : LossHyp r L C₃ C₄)
  {T α : ℝ} {PL : Measure ℝ} [IsProbabilityMeasure PL] {N M : ℕ → ℕ}

/-- The dual variable `v = l'(Xw − ξ)` of a continuous path is continuous. -/
lemma cont_dual {ι κ : Type*} [Fintype ι] [Fintype κ] {X : ι → κ → ℝ} {lp : ℝ → ℝ} (hlp : ContDiff ℝ 1 lp)
    (ξ : ι → ℝ) {γ : ℝ → EuclideanSpace ℝ κ} (hγ : Continuous γ) : Continuous fun t => dualV X lp ξ (γ t) :=
  (dualV_contDiff (X := X) ξ hlp).continuous.comp hγ

include Hr in
/-- **`thm:convex`, for uniformly continuous observables with limits at fixed `(ε, δ, K)`.** -/
theorem convex_core (hT : 0 < T) (hM : Tendsto M atTop atTop) (hm4 : Integrable (fun ξ : ℝ => ξ ^ 4) PL)
    (D : CvxFam (r := r) Hl T α PL N M) {𝒜 : Type*} [MetricSpace 𝒜] [CompleteSpace 𝒜]
    (ζ : ∀ n, (Fin (N n) → ℝ) → (Fin (N n) → Tr2 T) → (Fin (M n) → Tr2 T) → 𝒜) (hζ : UCObs ζ)
    (Lim : Idx → ℕ → 𝒜)
    (hfix : ∀ e K, ∀ τ > 0, Tendsto (fun n => (Pc (Fin (N n)) (Fin (M n)) PL).real
      {ω | τ < dist (ζ n ω.1 (fun i => rdLL hT ((D e).yL K n ω i)) fun j => rdRR hT ((D e).yR K n ω j))
        (Lim e K)}) atTop (𝓝 0))
    (γ : ∀ n, Ωc (Fin (N n)) (Fin (M n)) → ℝ → EuclideanSpace ℝ (Fin (M n)))
    (hγ : ∀ n ω, IsGF (Xm ω) (iteratedDeriv 1 l) (iteratedDeriv 1 r) ω.1 (γ n ω)) :
    ∃ (Le : Idx → 𝒜) (ℓ : 𝒜), (∀ e, Tendsto (Lim e) atTop (𝓝 (Le e))) ∧ Tendsto Le idxF (𝓝 ℓ) ∧
      ∀ τ > 0, Tendsto (fun n => (Pc (Fin (N n)) (Fin (M n)) PL).real
        {ω | τ < dist (ζ n ω.1 (trL hT (cont_dual (X := Xm ω) Hl.cd1 ω.1 (IsGF.cont ω.1 (hγ n ω))))
          (trR hT (IsGF.cont ω.1 (hγ n ω)))) ℓ}) atTop (𝓝 0) := by
  let e₁ : Idx := ⟨1, 1, one_pos, le_rfl, one_pos, le_rfl⟩
  haveI : ∀ n, Nonempty (Fin (N n)) := fun n => ⟨⟨0, (D e₁).N_pos n⟩⟩
  haveI : ∀ n, Nonempty (Fin (M n)) := fun n => ⟨⟨0, (D e₁).M_pos n⟩⟩
  have hα := (D e₁).α_pos
  have hA := Hl.hA
  set s : ℝ := √α + 2
  have hs : 0 ≤ s := by positivity
  set m : ℝ := (∫ ξ, ξ ^ 2 ∂PL) + 1
  have hm : 0 ≤ m := add_nonneg (integral_nonneg fun _ => sq_nonneg _) zero_le_one
  have hnp : ∀ n, (Fintype.card (Fin (N n)) : ℝ) = α * Fintype.card (Fin (M n)) := fun n => by
    rw [Fintype.card_fin, Fintype.card_fin]; exact (D e₁).hNM n
  have hpn : ∀ (n : ℕ) (B : ℝ), B * Fintype.card (Fin (M n)) = B / α * Fintype.card (Fin (N n)) := fun n B => by
    rw [hnp]; field_simp
  set G : ∀ n, Set (Ωc (Fin (N n)) (Fin (M n))) := fun n => GalFam.good α PL (N n) (M n)
  have hG : Tendsto (fun n => (Pc (Fin (N n)) (Fin (M n)) PL).real (G n)ᶜ) atTop (𝓝 0) :=
    (D e₁).good_tendsto hM (norm4 hm4)
  have hξ : ∀ n, ∀ ω ∈ G n, ∑ i, ω.1 i ^ 2 ≤ m * Fintype.card (Fin (N n)) := fun n ω hω => by
    rw [Fintype.card_fin]; exact hω.2
  -- the flows of the regularised problems
  have hex : ∀ (e : Idx) n (ω : Ωc (Fin (N n)) (Fin (M n))),
      ∃ g, IsGF (Xm ω) (iteratedDeriv 1 (regl l e.δ)) (iteratedDeriv 1 (regl r e.ε)) ω.1 g := fun e n ω =>
    gf_exists' (psiD_hyp Hl e.hδ) (psiD_inv Hl e.hδ) ω.1 (add_nonneg Hr.hA e.hε.le) (Hr.reg e.hε).ml
      ((Hr.reg e.hε).cd1.of_le (by norm_num))
  choose g hg using hex
  have clp : ∀ e : Idx, ContDiff ℝ 1 (iteratedDeriv 1 (regl l e.δ)) := fun e =>
    (Hl.reg e.hδ).cd1.of_le (by norm_num)
  have cg : ∀ e n ω, Continuous (g e n ω) := fun e n ω => IsGF.cont ω.1 (hg e n ω)
  have cgv : ∀ (e : Idx) n (ω : Ωc (Fin (N n)) (Fin (M n))),
      Continuous fun t => dualV (Xm ω) (iteratedDeriv 1 (regl l e.δ)) ω.1 (g e n ω t) :=
    fun e n ω => cont_dual (clp e) ω.1 (cg e n ω)
  have c0 : ∀ n ω, Continuous (γ n ω) := fun n ω => IsGF.cont ω.1 (hγ n ω)
  have c0v : ∀ n (ω : Ωc (Fin (N n)) (Fin (M n))),
      Continuous fun t => dualV (Xm ω) (iteratedDeriv 1 l) ω.1 (γ n ω t) := fun n ω => cont_dual Hl.cd1 ω.1 (c0 n ω)
  -- constants
  set cw := Cw2 α m A (iteratedDeriv 1 l 0) s (iteratedDeriv 1 r 0) T
  set cv := Cv2 α m A (iteratedDeriv 1 l 0) s (iteratedDeriv 1 r 0) T
  obtain ⟨hcw, hcv, -, -⟩ : 0 ≤ cw ∧ 0 ≤ cv ∧ _ ∧ _ := consts_mono hα.le hm hA hs zero_le_one le_rfl
  set dw := (Dw α m cw s T) ^ 2
  set dv := (Dv α m cw s T A) ^ 2
  have hdw : 0 ≤ dw := sq_nonneg _
  have hdv : 0 ≤ dv := sq_nonneg _
  set mm := T * cw + T * (cv / α)
  have p1 : 0 ≤ T * cw := by positivity
  have p2 : 0 ≤ T * (cv / α) := by positivity
  set DD := T * dw + T * (dv / α)
  have p3 : 0 ≤ T * dw := by positivity
  have p4 : 0 ≤ T * (dv / α) := by positivity
  -- bounds on the good event
  have bR : ∀ e n, ∀ ω ∈ G n, avg (fun j => ‖trR hT (cg e n ω) j‖ ^ 2) ≤ mm := fun e n ω hω => by
    simp only [norm_trR]
    refine (avg_trW hT (cg e n ω) (B := cw) fun t ht => (reg_bounds Hl Hr hs hω.1 hα.le hm (hnp n) (hξ n ω hω)
      e.hε e.hδ e.hδ1 (hg e n ω) ht).1).trans ?_
    simp only [mm]; linarith
  have bL : ∀ e n, ∀ ω ∈ G n, avg (fun i => ‖trL hT (cgv e n ω) i‖ ^ 2) ≤ mm := fun e n ω hω => by
    simp only [norm_trL]
    refine (avg_trW hT (cgv e n ω) (B := cv / α) fun t ht => ((reg_bounds Hl Hr hs hω.1 hα.le hm (hnp n)
      (hξ n ω hω) e.hε e.hδ e.hδ1 (hg e n ω) ht).2).trans (le_of_eq (hpn n cv))).trans ?_
    simp only [mm]; linarith
  have dR : ∀ (e : Idx) n, ∀ ω ∈ G n, avg (fun j => ‖trR hT (cg e n ω) j - trR hT (c0 n ω) j‖ ^ 2) ≤
      DD * (e.ε + e.δ) ^ 2 := fun e n ω hω => by
    simp only [norm_trR_sub]
    refine (avg_trW_sub hT (cg e n ω) (c0 n ω) (B := dw * (e.ε + e.δ) ^ 2) fun t ht => (stab Hl Hr hs hω.1 hα.le hm
      (hnp n) (hξ n ω hω) e.hε e.hδ e.hδ1 hT (hγ n ω) (hg e n ω) ht).1).trans ?_
    have := mul_nonneg p4 (sq_nonneg (e.ε + e.δ))
    simp only [DD]; linarith
  have dL : ∀ (e : Idx) n, ∀ ω ∈ G n, avg (fun i => ‖trL hT (cgv e n ω) i - trL hT (c0v n ω) i‖ ^ 2) ≤
      DD * (e.ε + e.δ) ^ 2 := fun e n ω hω => by
    simp only [norm_trL_sub]
    refine (avg_trW_sub hT (cgv e n ω) (c0v n ω) (B := dv * (e.ε + e.δ) ^ 2 / α) fun t ht =>
      ((stab Hl Hr hs hω.1 hα.le hm (hnp n) (hξ n ω hω) e.hε e.hδ e.hδ1 hT (hγ n ω) (hg e n ω) ht).2).trans
        (le_of_eq (hpn n _))).trans ?_
    have h1 := mul_nonneg p3 (sq_nonneg (e.ε + e.δ))
    have h2 : T * (dv * (e.ε + e.δ) ^ 2 / α) = T * (dv / α) * (e.ε + e.δ) ^ 2 := by ring
    rw [h2]; simp only [DD]; linarith
  -- one bound for all the continuous-time trajectories and the labels
  set m₁ := 2 * mm + 8 * DD + m
  have hmm : 0 ≤ mm := add_nonneg p1 p2
  have hDD : 0 ≤ DD := add_nonneg p3 p4
  have hξm : ∀ n, ∀ ω ∈ G n, avg (fun i => ‖ω.1 i‖ ^ 2) ≤ m₁ := fun n ω hω => by
    refine (avg_le _ (B := m) ?_).trans (by simp only [m₁]; linarith)
    simpa only [Real.norm_eq_abs, sq_abs] using hξ n ω hω
  have b0R : ∀ n, ∀ ω ∈ G n, avg (fun j => ‖trR hT (c0 n ω) j‖ ^ 2) ≤ m₁ := fun n ω hω => by
    have h1 := avg_sq_tri (trR hT (c0 n ω)) (trR hT (cg e₁ n ω))
    have h2 := bR e₁ n ω hω
    have h3 := dR e₁ n ω hω
    simp only [norm_sub_rev (trR hT (cg e₁ n ω) _)] at h3
    have e4 : (e₁.ε + e₁.δ) ^ 2 = 4 := by norm_num [e₁]
    rw [e4] at h3
    simp only [m₁]; linarith
  have b0L : ∀ n, ∀ ω ∈ G n, avg (fun i => ‖trL hT (c0v n ω) i‖ ^ 2) ≤ m₁ := fun n ω hω => by
    have h1 := avg_sq_tri (trL hT (c0v n ω)) (trL hT (cgv e₁ n ω))
    have h2 := bL e₁ n ω hω
    have h3 := dL e₁ n ω hω
    simp only [norm_sub_rev (trL hT (cgv e₁ n ω) _)] at h3
    have e4 : (e₁.ε + e₁.δ) ^ 2 = 4 := by norm_num [e₁]
    rw [e4] at h3
    simp only [m₁]; linarith
  have hmm1 : mm ≤ m₁ := by simp only [m₁]; linarith
  have hm1 : 0 ≤ m₁ := hmm.trans hmm1
  have hbad : ∀ {S : ∀ n, Set (Ωc (Fin (N n)) (Fin (M n)))}, (∀ n, ∀ ω ∈ G n, ω ∉ S n) →
      Tendsto (fun n => (Pc (Fin (N n)) (Fin (M n)) PL).real (S n)) atTop (𝓝 0) := fun {S} h =>
    squeeze_zero (fun _ => measureReal_nonneg)
      (fun n => measureReal_mono (show S n ⊆ (G n)ᶜ from fun ω hω hω' => h n ω hω' hω)) hG
  -- `K → ∞` at fixed `(ε, δ)`
  have inner : ∀ e : Idx, ∃ Linf : 𝒜, Tendsto (Lim e) atTop (𝓝 Linf) ∧
      ∀ τ > 0, Tendsto (fun n => (Pc (Fin (N n)) (Fin (M n)) PL).real
        {ω | τ < dist (ζ n ω.1 (trL hT (cgv e n ω)) (trR hT (cg e n ω))) Linf}) atTop (𝓝 0) := by
    intro e
    obtain ⟨c, hc, hrate⟩ := (D e).rate4 hT (psiD_hyp Hl e.hδ) (psiD_inv Hl e.hδ)
      (μ := min (1 / (1 / e.ε)) (1 / (A + e.δ))) (L := max (L + e.ε) (1 / e.δ))
      (lt_min (Hr.reg e.hε).inv_pos (one_div_pos.2 (psiD_hyp Hl e.hδ).hA))
      (lt_max_of_lt_left (Hr.reg e.hε).κ_pos)
      ((psiD_hyp Hl e.hδ).ml.weaken (min_le_right _ _) (le_max_right _ _))
      ((Hr.reg e.hε).ml.weaken (min_le_left _ _) (le_max_left _ _)) ((Hr.reg e.hε).cd1.of_le (by norm_num))
      (clp e).continuous (g e) (hg e) (cgv e)
    refine mo_unif (fun n => Pc (Fin (N n)) (Fin (M n)) PL) atTop
      (fun K n ω => ζ n ω.1 (fun i => rdLL hT ((D e).yL K n ω i)) fun j => rdRR hT ((D e).yR K n ω j))
      (fun n ω => ζ n ω.1 (trL hT (cgv e n ω)) (trR hT (cg e n ω))) (Lim e) (fun τ hτ => ?_) (hfix e)
    obtain ⟨d, hd, hu⟩ := hζ (2 * m₁ + 2) τ hτ
    filter_upwards [hc.eventually (gt_mem_nhds (lt_min hd one_pos))] with K hK
    have hK1 : c K ≤ d := hK.le.trans (min_le_left _ _)
    have hK2 : c K ≤ 1 := hK.le.trans (min_le_right _ _)
    refine hbad fun n ω hω hn => hn ?_
    obtain ⟨r1, r2⟩ := hrate K n ω hω
    have t1 := avg_sq_tri (fun i => rdLL hT ((D e).yL K n ω i)) (trL hT (cgv e n ω))
    have t2 := avg_sq_tri (fun j => rdRR hT ((D e).yR K n ω j)) (trR hT (cg e n ω))
    have u1 := bL e n ω hω
    have u2 := bR e n ω hω
    exact hu n ω.1 _ _ _ _ ((hξm n ω hω).trans (by linarith)) (by linarith) (by linarith) (by linarith)
      (by linarith) (r1.trans hK1) (r2.trans hK1)
  choose Le hLe hYe using inner
  -- `(ε, δ) → 0`
  obtain ⟨ℓ, h1, h2⟩ := mo_unif (fun n => Pc (Fin (N n)) (Fin (M n)) PL) idxF
    (fun e n ω => ζ n ω.1 (trL hT (cgv e n ω)) (trR hT (cg e n ω)))
    (fun n ω => ζ n ω.1 (trL hT (c0v n ω)) (trR hT (c0 n ω))) Le (fun τ hτ => by
      obtain ⟨d, hd, hu⟩ := hζ m₁ τ hτ
      have hlim : Tendsto (fun e : Idx => DD * (e.ε + e.δ) ^ 2) idxF (𝓝 0) := by
        simpa using idxF_sum.const_mul DD
      filter_upwards [hlim.eventually (gt_mem_nhds hd)] with e he
      refine hbad fun n ω hω hn => hn ?_
      exact hu n ω.1 _ _ _ _ (hξm n ω hω) ((bL e n ω hω).trans hmm1) (b0L n ω hω)
        ((bR e n ω hω).trans hmm1) (b0R n ω hω) ((dL e n ω hω).trans he.le) ((dR e n ω hω).trans he.le)) hYe
  exact ⟨Le, ℓ, hLe, h1, h2⟩

end Main

end FrozenCGMT.BENRow
