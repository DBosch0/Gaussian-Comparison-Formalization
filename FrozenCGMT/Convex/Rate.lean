/-
**The Galerkin rate for the whole saddle point, and joint convergence of (label, row)** (inputs of `thm:convex`).

* `rdV1`: the path `v₁` of an `L`-row; `rdLL = (v₁, v₂)` and `rdRR = (w, ρ)`: the trajectories of the Galerkin rows.
* `trL = (v, v)` and `trR = (w, −w)`: the trajectories of the gradient flow.
* `GalFam.rate4`: on the good event, the normalised distance of all four trajectories to those of the gradient flow is
  at most `c_K → 0` (the constants do not depend on `n`).
* `GalFam.convLJ`: the averages of `f(ξ_i, row_i)` converge in probability on the common space, for continuous `f` of
  quadratic growth.
-/
import FrozenCGMT.Convex.Stab

open MeasureTheory RealInnerProductSpace Filter Topology ProbabilityTheory Set FrozenCGMT.Bridge FrozenCGMT.Gauss
  FrozenCGMT.BENP

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000

namespace FrozenCGMT.BENRow

/-- Pairs of trajectories. -/
abbrev Tr2 (T : ℝ) := L2T T × L2T T

section Read

variable {Kg : ℕ} {T : ℝ} (hT : 0 < T)
include hT

lemma memV1 (y : EuclideanSpace ℝ (Fin Kg ⊕ Fin Kg)) : MemLp (ser T (Lc y)) 2 (μT T) :=
  memLp_cont hT (continuous_ser _ _).continuousOn

/-- **The path `v₁ ∈ L²(0, T)` of an `L`-row.** -/
noncomputable def rdV1 : EuclideanSpace ℝ (Fin Kg ⊕ Fin Kg) →ₗ[ℝ] L2T T where
  toFun y := (memV1 hT y).toLp _
  map_add' y y' := by
    rw [← MemLp.toLp_add]
    exact MemLp.toLp_congr _ _ (Filter.Eventually.of_forall fun t => ser_add T (Lc y) (Lc y') t)
  map_smul' c y := by
    rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
    exact MemLp.toLp_congr _ _ (Filter.Eventually.of_forall fun t => ser_smul T c (Lc y) t)

/-- The trajectories `(v₁, v₂)` of an `L`-row. -/
noncomputable def rdLL : EuclideanSpace ℝ (Fin Kg ⊕ Fin Kg) →L[ℝ] Tr2 T :=
  LinearMap.toContinuousLinearMap ((rdV1 hT).prod (rdV hT))

/-- The trajectories `(w, ρ)` of an `R`-row. -/
noncomputable def rdRR : EuclideanSpace ℝ (Fin Kg ⊕ Fin Kg) →L[ℝ] Tr2 T :=
  LinearMap.toContinuousLinearMap ((rdW hT).prod (rdV hT))

/-- `∫|e|²` is the sum of the squared norms of the components. -/
lemma int_sq_eq {ι κ : Type*} [Fintype ι] [Fintype κ] {z : Path ι κ} (hw : ∀ j, Continuous (z.w j))
    (h2 : ∀ i, Continuous (z.v2 i)) (h1 : ∀ i, Continuous (z.v1 i)) (hρ : ∀ j, Continuous (z.ρ j)) :
    ∫ t in (0:ℝ)..T, z.sq t = (∑ j, ∫ t in (0:ℝ)..T, z.w j t ^ 2) + (∑ i, ∫ t in (0:ℝ)..T, z.v2 i t ^ 2) +
      (∑ i, ∫ t in (0:ℝ)..T, z.v1 i t ^ 2) + ∑ j, ∫ t in (0:ℝ)..T, z.ρ j t ^ 2 := by
  have cw : Continuous fun t => ∑ j, z.w j t ^ 2 := continuous_finsetSum _ fun j _ => (hw j).pow 2
  have c2 : Continuous fun t => ∑ i, z.v2 i t ^ 2 := continuous_finsetSum _ fun i _ => (h2 i).pow 2
  have c1 : Continuous fun t => ∑ i, z.v1 i t ^ 2 := continuous_finsetSum _ fun i _ => (h1 i).pow 2
  have cρ : Continuous fun t => ∑ j, z.ρ j t ^ 2 := continuous_finsetSum _ fun j _ => (hρ j).pow 2
  have key : ∀ {τ : Type _} [Fintype τ] (f : τ → ℝ → ℝ), (∀ j, Continuous (f j)) →
      ∫ t in (0:ℝ)..T, ∑ j, f j t ^ 2 = ∑ j, ∫ t in (0:ℝ)..T, f j t ^ 2 := fun f hf =>
    intervalIntegral.integral_finsetSum (f := fun j t => f j t ^ 2)
      fun j _ => ((hf j).pow 2).intervalIntegrable _ _
  have k' : ∀ {τ : Type _} [Fintype τ] (f : τ → ℝ → ℝ), (∀ j, Continuous (f j)) →
      ∫ t in (0:ℝ)..T, ∑ j, f j t ^ 2 = ∑ j, ∫ t in (0:ℝ)..T, f j t ^ 2 := fun f hf =>
    intervalIntegral.integral_finsetSum (f := fun j t => f j t ^ 2)
      fun j _ => ((hf j).pow 2).intervalIntegrable _ _
  have e1 := int_add ((cw.add c2).add c1) cρ 0 T
  have e2 := int_add (cw.add c2) c1 0 T
  have e3 := int_add cw c2 0 T
  rw [← key _ hw, ← k' _ h2, ← k' _ h1, ← key _ hρ]
  refine e1.trans ?_
  congr 1
  refine e2.trans ?_
  congr 1

end Read

/-- `‖(a, b)‖² ≤ ‖a‖² + ‖b‖²` for the maximum norm. -/
lemma prod_sq_le {V W : Type*} [NormedAddCommGroup V] [NormedAddCommGroup W] (x : V × W) :
    ‖x‖ ^ 2 ≤ ‖x.1‖ ^ 2 + ‖x.2‖ ^ 2 := by
  rw [Prod.norm_def]
  rcases le_total ‖x.1‖ ‖x.2‖ with h | h
  · rw [max_eq_right h]; nlinarith [sq_nonneg ‖x.1‖]
  · rw [max_eq_left h]; nlinarith [sq_nonneg ‖x.2‖]

/-- The trajectories `(v, v)` of the gradient flow. -/
noncomputable def trL {ι : Type*} [Fintype ι] {T : ℝ} (hT : 0 < T) {v : ℝ → EuclideanSpace ℝ ι}
    (hv : Continuous v) (i : ι) : Tr2 T := (trW hT hv i, trW hT hv i)

/-- The trajectories `(w, −w)` of the gradient flow. -/
noncomputable def trR {κ : Type*} [Fintype κ] {T : ℝ} (hT : 0 < T) {γ : ℝ → EuclideanSpace ℝ κ}
    (hγ : Continuous γ) (j : κ) : Tr2 T := (trW hT hγ j, -trW hT hγ j)

lemma trW_neg {κ : Type*} [Fintype κ] {T : ℝ} (hT : 0 < T) {γ : ℝ → EuclideanSpace ℝ κ}
    (hγ : Continuous γ) (j : κ) : -trW hT hγ j = trW hT hγ.neg j := by
  have hf : MemLp (fun t => γ t j) 2 (μT T) :=
    memLp_cont hT ((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp hγ).continuousOn
  have h : -hf.toLp (fun t => γ t j) = hf.neg.toLp (-fun t => γ t j) := (MemLp.toLp_neg hf).symm
  exact h

namespace GalFam

variable {ψ r' : ℝ → ℝ} {T α : ℝ} {PL : Measure ℝ} [IsProbabilityMeasure PL] {N M : ℕ → ℕ}
  (D : GalFam ψ r' T α PL N M)

/-- The limit law of (label, `L`-row). -/
noncomputable def νJ (K : ℕ) : Measure (ℝ × EKg K) := jointLaw ((D.FL K).withT (D.S K).tL) (D.S K).QR PL

/-- **Joint convergence of (label, `L`-row) on the common space.** -/
theorem convLJ (hM : Tendsto M atTop atTop) (hm4 : Integrable (fun ξ : ℝ => ‖ξ‖ ^ 4) PL) (K : ℕ) :
    RowConv (fun n => Pc (Fin (N n)) (Fin (M n)) PL) (fun n ω i => (ω.1 i, D.yL K n ω i)) (D.νJ K) := by
  intro f C hf hC hb t ht
  haveI : ∀ n, Nonempty (Fin (N n)) := fun n => ⟨⟨0, D.N_pos n⟩⟩
  haveI : ∀ n, Nonempty (Fin (M n)) := fun n => ⟨⟨0, D.M_pos n⟩⟩
  have hS := (D.S K).seqHyp (D.H K) (D.h4L K) (D.h4R K) (D.Q K) (D.same K) (0:ℝ) () (D.card_tendsto hM)
  have h := (seq_joint_weak hS).2 hm4 f C hf hC (fun q => (hb q).trans
      (mul_le_mul_of_nonneg_left (by linarith [prod_sq_le q]) hC)) t ht
  have h' := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h
  refine h'.congr fun n => ?_
  set S' := (D.S K).transfer (D.Q K n) (D.same K n)
  set H' := (D.H K).transfer (D.same K n)
  let Z : ((Fin (N n) → ℝ) × (Fin (M n) → Unit)) ×
      (Fin (NC (Fin (N n)) (Fin (M n)) (Fin (K + 1) ⊕ Fin (K + 1)) + 1) → ℝ) → ℝ :=
    fun ω => avg fun i => f (ω.1.1 i, rowL (Sum.inl i) (sad S' H' ω))
  have hZ : Continuous Z := by
    have h1 : ∀ i, Continuous fun ω : ((Fin (N n) → ℝ) × (Fin (M n) → Unit)) ×
        (Fin (NC (Fin (N n)) (Fin (M n)) (Fin (K + 1) ⊕ Fin (K + 1)) + 1) → ℝ) =>
        f (ω.1.1 i, rowL (Sum.inl i) (sad S' H' ω)) := fun i =>
      hf.comp (((continuous_apply i).comp continuous_fst.fst).prodMk
        ((rowL (Sum.inl i)).continuous.comp (continuous_sad S' H')))
    exact continuous_avg h1
  have htr := transfer PL hZ (fun ω => by simp only [Z, sad_inv]; rfl) (∫ y, f y ∂(D.νJ K)) t
  have hl : Pc (Fin (N n)) (Fin (M n)) PL
      {ω | t ≤ |avg (fun i => f (ω.1 i, D.yL K n ω i)) - ∫ y, f y ∂(D.νJ K)|} =
    Pn (ι := fun n => Fin (N n)) (κ := fun n => Fin (M n))
      (N := fun n => NC (Fin (N n)) (Fin (M n)) (Fin (K + 1) ⊕ Fin (K + 1))) PL (Measure.dirac ()) n
      {ω | t ≤ |Z ω - ∫ y, f y ∂(D.νJ K)|} := htr
  show (_ : ENNReal).toReal = (_ : Measure _).real _
  rw [measureReal_def, hl]
  refine congrArg (fun B => ENNReal.toReal ((Pn (ι := fun n => Fin (N n)) (κ := fun n => Fin (M n))
      (N := fun n => NC (Fin (N n)) (Fin (M n)) (Fin (K + 1) ⊕ Fin (K + 1))) PL (Measure.dirac ()) n) B)) ?_
  ext ω
  have e1 := integral_empJ (F := (D.S K).seqFam (D.H K) (D.Q K) (D.same K) (0:ℝ) ()) n ω
    (f := f) hf.measurable
  simp only [Set.mem_setOf_eq]
  rw [e1]
  exact Iff.rfl

/-- **`lem:galerkin` for the whole saddle point, uniformly in `n`.** -/
theorem rate4 {lp : ℝ → ℝ} {A κ' B₃ B₄ μ L : ℝ} (hT : 0 < T)
    (H : PsiHyp ψ A κ' B₃ B₄) (hlp : ∀ u, iteratedDeriv 1 ψ (lp u) = u) (hμ : 0 < μ) (hL : 0 < L)
    (hψ : ML (iteratedDeriv 1 ψ) μ L) (hr : ML r' μ L) (hr1 : ContDiff ℝ 1 r') (hlc : Continuous lp)
    (γ : ∀ n, Ωc (Fin (N n)) (Fin (M n)) → ℝ → EuclideanSpace ℝ (Fin (M n)))
    (hγ : ∀ n ω, IsGF (Xm ω) lp r' ω.1 (γ n ω))
    (cv : ∀ n (ω : Ωc (Fin (N n)) (Fin (M n))), Continuous fun t => dualV (Xm ω) lp ω.1 (γ n ω t)) :
    ∃ c : ℕ → ℝ, Tendsto c atTop (𝓝 0) ∧ ∀ K n, ∀ ω ∈ good α PL (N n) (M n),
      avg (fun i => ‖rdLL hT (D.yL K n ω i) - trL hT (cv n ω) i‖ ^ 2) ≤ c K ∧
      avg (fun j => ‖rdRR hT (D.yR K n ω j) - trR hT (IsGF.cont ω.1 (hγ n ω)) j‖ ^ 2) ≤ c K := by
  haveI : ∀ n, Nonempty (Fin (N n)) := fun n => ⟨⟨0, D.N_pos n⟩⟩
  haveI : ∀ n, Nonempty (Fin (M n)) := fun n => ⟨⟨0, D.M_pos n⟩⟩
  have hα := D.α_pos
  set s : ℝ := √α + 2
  have hs : 0 ≤ s := by positivity
  set m : ℝ := (∫ ξ, ξ ^ 2 ∂PL) + 1
  have hm : 0 ≤ m := add_nonneg (integral_nonneg fun _ => sq_nonneg _) zero_le_one
  have hA := H.hA
  set B₀ : ℝ := B0c α m A (lp 0) s (r' 0)
  have hB₀ : 0 ≤ B₀ := by simp only [B₀]; unfold B0c V0c; positivity
  set cd : ℝ := T * (T ^ 2 * (A * s ^ 2 + L) ^ 2 + 2 * (A * s) ^ 2 + 1)
  have hcd : 0 ≤ cd := by positivity
  set dK : ℕ → ℝ := fun K => T ^ 2 * (cd * B₀) / ((2 * ((K + 1 : ℕ) : ℝ) - 1) * (2 * ((K + 1 : ℕ) : ℝ) + 1))
  have hden : ∀ K : ℕ, ((K:ℝ) + 1) ≤ (2 * ((K + 1 : ℕ) : ℝ) - 1) * (2 * ((K + 1 : ℕ) : ℝ) + 1) := fun K => by
    push_cast
    nlinarith [(Nat.cast_nonneg K : (0:ℝ) ≤ K)]
  have hden0 : ∀ K : ℕ, (0:ℝ) < (2 * ((K + 1 : ℕ) : ℝ) - 1) * (2 * ((K + 1 : ℕ) : ℝ) + 1) := fun K =>
    lt_of_lt_of_le (by positivity) (hden K)
  have hdK : Tendsto dK atTop (𝓝 0) := by
    have h1 : Tendsto (fun K : ℕ => ((K:ℝ) + 1)) atTop atTop :=
      tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
    exact (tendsto_atTop_mono hden h1).const_div_atTop _
  have hdK0 : ∀ K, 0 ≤ dK K := fun K => div_nonneg (by positivity) (hden0 K).le
  set c1 : ℝ := 2 * ((L + s) ^ 2 / μ ^ 2) + 2
  have hc1 : 0 ≤ c1 := by positivity
  have hnp : ∀ n, (Fintype.card (Fin (N n)) : ℝ) = α * Fintype.card (Fin (M n)) := fun n => by
    rw [Fintype.card_fin, Fintype.card_fin]; exact D.hNM n
  refine ⟨fun K => (1 + α⁻¹) * (c1 * dK K), by simpa using (hdK.const_mul c1).const_mul (1 + α⁻¹),
    fun K n ω hω => ?_⟩
  have hX : OpB (Xm ω) s := hω.1
  have hξ : ∑ i, ω.1 i ^ 2 ≤ m * Fintype.card (Fin (N n)) := by rw [Fintype.card_fin]; exact hω.2
  have hsm := gf_smooth H hlp ω.1 hr1 (hγ n ω)
  have hfl := gf_flow H hlp ω.1 hr1 (hγ n ω) hT
  obtain ⟨g1, -⟩ := galerkin_rate_path (Kg := K + 1) hμ hL hs hT (by omega) hX ω.1 hψ hr (D.hgR K)
    (D.crit K n ω) hfl hsm
  set z := gfPath (Xm ω) lp r' ω.1 (γ n ω)
  set d := gfD (Xm ω) lp r' ω.1 (γ n ω)
  have hD : Dapp (K + 1) T d ≤ dK K * Fintype.card (Fin (M n)) := by
    have e1 := gf_dsq H hlp ω.1 hs hX hμ.le hL.le hr hr1 (hγ n ω) hT
    have e2 := mul_le_mul_of_nonneg_left
      (gradF0_le (r' := r') H hlp ω.1 hs hX (hnp n) hξ) hcd
    have e3 : dsq T d ≤ cd * B₀ * Fintype.card (Fin (M n)) := by
      refine e1.trans (e2.trans (le_of_eq ?_)); ring
    calc Dapp (K + 1) T d = T ^ 2 * dsq T d /
          ((2 * ((K + 1 : ℕ) : ℝ) - 1) * (2 * ((K + 1 : ℕ) : ℝ) + 1)) := rfl
      _ ≤ T ^ 2 * (cd * B₀ * Fintype.card (Fin (M n))) /
          ((2 * ((K + 1 : ℕ) : ℝ) - 1) * (2 * ((K + 1 : ℕ) : ℝ) + 1)) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left e3 (sq_nonneg T)) (hden0 K).le
      _ = _ := by simp only [dK]; ring
  set zK := cpath T (D.yL K n ω) (D.yR K n ω)
  have hb : ∫ t in (0:ℝ)..T, (zK.sub z).sq t ≤ c1 * dK K * Fintype.card (Fin (M n)) :=
    g1.trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hD hc1)
  have hw : ∀ j t, (zK.sub z).w j t = wpath T (Ac T (D.yR K n ω j)) t - γ n ω t j := fun j t => by
    rw [← gf_w H hlp ω.1 hr1 (hγ n ω) j t]
    exact int_sub (continuous_ser _ _) (cont_of_deriv (hsm.a j)) 0 t
  have hc := IsGF.cont ω.1 (hγ n ω)
  have cγ : ∀ j, Continuous fun t => γ n ω t j := fun j =>
    (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp hc
  have cvi : ∀ i, Continuous fun t => dualV (Xm ω) lp ω.1 (γ n ω t) i := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp (cv n ω)
  have hsum := int_sq_eq hT (z := zK.sub z)
    (fun j => by rw [show (zK.sub z).w j = _ from funext (hw j)]; exact (continuous_wpath hT _).sub (cγ j))
    (fun i => (continuous_ser _ _).sub (cont_of_deriv (hsm.v2 i)))
    (fun i => (continuous_ser _ _).sub (cont_of_deriv (hsm.v1 i)))
    (fun j => (continuous_ser _ _).sub (cont_of_deriv (hsm.ρ j)))
  rw [hsum] at hb
  simp only [hw] at hb
  -- the four components as norms in `L²(0, T)`
  have n1 : ∀ j, ‖rdW hT (D.yR K n ω j) - trW hT hc j‖ ^ 2 =
      ∫ t in (0:ℝ)..T, (wpath T (Ac T (D.yR K n ω j)) t - γ n ω t j) ^ 2 := fun j =>
    norm_sub_toLp hT (memW hT _) (memLp_cont hT (cγ j).continuousOn)
  have n2 : ∀ j, ‖rdV hT (D.yR K n ω j) - -trW hT hc j‖ ^ 2 =
      ∫ t in (0:ℝ)..T, (zK.sub z).ρ j t ^ 2 := fun j => by
    rw [trW_neg]
    exact norm_sub_toLp hT (memV hT _) (memLp_cont hT (cγ j).neg.continuousOn)
  have n3 : ∀ i, ‖rdV1 hT (D.yL K n ω i) - trW hT (cv n ω) i‖ ^ 2 =
      ∫ t in (0:ℝ)..T, (zK.sub z).v1 i t ^ 2 := fun i =>
    norm_sub_toLp hT (memV1 hT _) (memLp_cont hT (cvi i).continuousOn)
  have n4 : ∀ i, ‖rdV hT (D.yL K n ω i) - trW hT (cv n ω) i‖ ^ 2 =
      ∫ t in (0:ℝ)..T, (zK.sub z).v2 i t ^ 2 := fun i =>
    norm_sub_toLp hT (memV hT _) (memLp_cont hT (cvi i).continuousOn)
  simp only [← n1, ← n2, ← n3, ← n4] at hb
  have q1 : 0 ≤ ∑ j, ‖rdW hT (D.yR K n ω j) - trW hT hc j‖ ^ 2 := by positivity
  have q2 : 0 ≤ ∑ j, ‖rdV hT (D.yR K n ω j) - -trW hT hc j‖ ^ 2 := by positivity
  have q3 : 0 ≤ ∑ i, ‖rdV1 hT (D.yL K n ω i) - trW hT (cv n ω) i‖ ^ 2 := by positivity
  have q4 : 0 ≤ ∑ i, ‖rdV hT (D.yL K n ω i) - trW hT (cv n ω) i‖ ^ 2 := by positivity
  have hcK : 0 ≤ c1 * dK K := mul_nonneg hc1 (hdK0 K)
  have hαi : 0 ≤ α⁻¹ := (inv_pos.2 hα).le
  constructor
  · refine avg_le _ ?_
    have hle : ∑ i, ‖rdLL hT (D.yL K n ω i) - trL hT (cv n ω) i‖ ^ 2 ≤
        (∑ i, ‖rdV1 hT (D.yL K n ω i) - trW hT (cv n ω) i‖ ^ 2) +
          ∑ i, ‖rdV hT (D.yL K n ω i) - trW hT (cv n ω) i‖ ^ 2 := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun i _ => prod_sq_le _
    have e : (1 + α⁻¹) * (c1 * dK K) * Fintype.card (Fin (N n)) =
        c1 * dK K * Fintype.card (Fin (N n)) + c1 * dK K * Fintype.card (Fin (M n)) := by
      rw [hnp]; field_simp
    have : 0 ≤ c1 * dK K * Fintype.card (Fin (N n)) := mul_nonneg hcK (Nat.cast_nonneg _)
    rw [e]; linarith
  · refine avg_le _ ?_
    have hle : ∑ j, ‖rdRR hT (D.yR K n ω j) - trR hT hc j‖ ^ 2 ≤
        (∑ j, ‖rdW hT (D.yR K n ω j) - trW hT hc j‖ ^ 2) +
          ∑ j, ‖rdV hT (D.yR K n ω j) - -trW hT hc j‖ ^ 2 := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun j _ => prod_sq_le _
    have : 0 ≤ α⁻¹ * (c1 * dK K) * Fintype.card (Fin (M n)) :=
      mul_nonneg (mul_nonneg hαi hcK) (Nat.cast_nonneg _)
    have e : (1 + α⁻¹) * (c1 * dK K) * Fintype.card (Fin (M n)) =
        c1 * dK K * Fintype.card (Fin (M n)) + α⁻¹ * (c1 * dK K) * Fintype.card (Fin (M n)) := by ring
    rw [e]; linarith

end GalFam

end FrozenCGMT.BENRow
