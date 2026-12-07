/-
**`thm:ben-ct` and the continuous-time part of `thm:reg` with a linear teacher** (`rem:ridge-noreg`, `sec:convex`).

Labels `y = Xθ + ε` with `θ_j` i.i.d. (law `PR`) and `ε_i` i.i.d. (law `PL`), independent of `X`. The gradient flow `w` of
`Σ_i ℓ((Xw)_i − y_i) + Σ_j r(w_j)` from `w(0) = 0` is, after the shift `u = w − θ`, the flow of
`Σ_i ℓ((Xu)_i − ε_i) + Σ_j r(u_j + θ_j)` from `u(0) = −θ`: a row-separable problem with labels independent of `X` and
`R`-row inputs `θ_j`, whose Galerkin rows are those of `sideRregT` (`BEN/RegShift`).
* `cL_eq`: `c_L = c_ρ − c_W`. Hence `shift_crit`: if `(y^L, y^R)` solves the Galerkin row equations of the shifted problem,
  then `(y^L, y^R − θ c_L)` solves those of the unshifted problem with labels `ε + Xθ`, so `lem:galerkin` applies to `w`;
* `GalFamT`, `GalFamT.ct`: in probability, as `n → ∞`, the correlations of `w` and `v` in `L²((0,T)²)`, `p⁻¹|w(T)|²` and the
  empirical laws of the trajectories `w_j`, `v_i` (pseudo-Lipschitz test functionals) converge to the limits `K → ∞` of
  the Galerkin values, computed with the laws of `y^R − θ c_L` and `y^L` at the fixed points.
-/
import FrozenCGMT.BEN.CommonT
import FrozenCGMT.BEN.Continuous
import FrozenCGMT.BEN.RegShift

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

/-! ### The teacher shift on the Galerkin rows -/

section Shift

open FrozenCGMT.Legendre

variable {Kg : ℕ}

local notation "Ib" => Fin Kg ⊕ Fin Kg
local notation "EB" => EuclideanSpace ℝ (Fin Kg ⊕ Fin Kg)

lemma int_phi01 (l : ℕ) : ∫ s in (0:ℝ)..1, (phi l).eval s = if l = 0 then 1 else 0 := by
  have := orthonormal l 0
  simp only [phi_zero_eval, mul_one] at this
  rw [this]

lemma int_Phi {T : ℝ} (h : 0 < Kg) (ι : Fin Kg → Ib) :
    ∫ s in (0:ℝ)..1, Phi T ι s = (√T)⁻¹ • EuclideanSpace.single (ι ⟨0, h⟩) (1:ℝ) := by
  unfold Phi
  rw [intervalIntegral.integral_smul, intervalIntegral.integral_finsetSum (f := fun (l : Fin Kg) (x : ℝ) =>
    (phi (l : ℕ)).eval x • EuclideanSpace.single (ι l) (1:ℝ)) (fun l _ =>
    ((Polynomial.continuous _).smul continuous_const).intervalIntegrable _ _)]
  simp_rw [intervalIntegral.integral_smul_const, int_phi01]
  congr 1
  rw [Finset.sum_eq_single ⟨0, h⟩ (fun l _ hl => by
    rw [if_neg (fun e => hl (Fin.ext e)), zero_smul]) (by simp)]
  simp

/-- **`c_L = c_ρ − c_W`**: the label enters the `L`-rows as the teacher shift enters the `R`-rows. -/
theorem cL_eq {T : ℝ} (hT : 0 < T) (h : 0 < Kg) : cL (Kg := Kg) T = cR T h - cW T h := by
  unfold cL
  rw [intervalIntegral.integral_sub
    ((continuous_Phi (Kg := Kg) T _).intervalIntegrable _ _) ((continuous_Phi T _).intervalIntegrable _ _),
    int_Phi h, int_Phi h, ← smul_sub, smul_smul]
  have hs : T * (√T)⁻¹ = √T := by
    rw [← Real.sq_sqrt hT.le, Real.sqrt_sq (Real.sqrt_nonneg _)]
    field_simp [(Real.sqrt_pos.2 hT).ne']
  rw [hs, smul_sub, cR, cW]
  congr 1 <;> ext a <;> simp [PiLp.single_apply]

/-- **The teacher shift on the Galerkin row equations**: if `(y^L, y^R)` solves the row equations with labels `ε` and
`R`-gradients `g^R(· − θ_j c_L)`, then `(y^L, y^R − θ c_L)` solves those with labels `ε + Xθ` and `R`-gradient `g^R`. -/
theorem shift_crit {ι κ : Type*} [Fintype ι] [Fintype κ] {ψ : ℝ → ℝ} {T : ℝ} {X : ι → κ → ℝ} {gR : EB → EB}
    (ε : ι → ℝ) (θ : κ → ℝ) {yL : ι → EB} {yR : κ → EB}
    (hc : CritT X (fun i => gL ψ T (ε i)) (fun j y => gR (y - θ j • cL T)) yL yR) :
    Crit X (fun i => gL ψ T (ε i + ∑ j, X i j * θ j)) gR yL (fun j => yR j - θ j • cL T) := by
  have eg : ∀ a b (y : EB), gL ψ T (a + b) y = gL ψ T a y + b • cL T := fun a b y => by
    simp only [gL, add_smul]; abel
  constructor
  · intro i
    have h := hc.l i
    rw [eg]
    have e2 : ∑ j, X i j • (yR j - θ j • cL T) = ∑ j, X i j • yR j - (∑ j, X i j * θ j) • cL T := by
      simp_rw [smul_sub, smul_smul]
      rw [Finset.sum_sub_distrib, Finset.sum_smul]
    rw [e2]
    calc _ = (∑ j, X i j • yR j + gL ψ T (ε i) (yL i)) := by abel
      _ = 0 := h
  · intro j
    exact hc.r j

end Shift

/-! ### The good event -/

theorem good_tendsto_gen {α : ℝ} {PL : Measure ℝ} [IsProbabilityMeasure PL] {N M : ℕ → ℕ} (hα : 0 < α)
    (hNM : ∀ n, (N n : ℝ) = α * M n) (hNp : ∀ n, 0 < N n) (hM : Tendsto M atTop atTop)
    (hm4 : Integrable (fun ξ : ℝ => ‖ξ‖ ^ 4) PL) :
    Tendsto (fun n => (Pc (Fin (N n)) (Fin (M n)) PL).real (GalFam.good α PL (N n) (M n))ᶜ) atTop (𝓝 0) := by
  have hNt : Tendsto (fun n => (N n : ℝ)) atTop atTop := by
    simp_rw [hNM]; exact (tendsto_natCast_atTop_atTop.comp hM).const_mul_atTop hα
  have h1 := opB_tendsto hα N M hNM hM PL
  set v := variance (fun ξ : ℝ => ξ ^ 2) PL
  have hY : MemLp (fun ξ : ℝ => ξ ^ 2) 2 PL := by
    refine (memLp_two_iff_integrable_sq (continuous_id.pow 2).aestronglyMeasurable).2 ?_
    refine hm4.congr (Eventually.of_forall fun ξ => ?_)
    show ‖ξ‖ ^ 4 = (ξ ^ 2) ^ 2
    rw [Real.norm_eq_abs, ← sq_abs ξ]; ring
  have h2 : Tendsto (fun n => v / N n) atTop (𝓝 0) := hNt.const_div_atTop v
  have h3 := h1.add h2
  rw [add_zero] at h3
  refine squeeze_zero (fun _ => measureReal_nonneg) (fun n => ?_) h3
  haveI : Nonempty (Fin (N n)) := ⟨⟨0, hNp n⟩⟩
  have hN : (0:ℝ) < N n := by exact_mod_cast hNp n
  set B : Set (Fin (N n) → ℝ) :=
    {ξ | (1:ℝ) ≤ |(Fintype.card (Fin (N n)) : ℝ)⁻¹ * ∑ i, ξ i ^ 2 - ∫ x, x ^ 2 ∂PL|}
  have hsub : (GalFam.good α PL (N n) (M n))ᶜ ⊆ {ω | ¬ OpB (Xm ω) (√α + 2)} ∪ B ×ˢ univ := by
    intro ω hω
    by_cases ho : OpB (Xm ω) (√α + 2)
    · right
      refine ⟨?_, mem_univ _⟩
      have hn : ¬ ∑ i, ω.1 i ^ 2 ≤ ((∫ ξ, ξ ^ 2 ∂PL) + 1) * N n := fun h => hω ⟨ho, h⟩
      rw [not_le] at hn
      have : (∫ ξ, ξ ^ 2 ∂PL) + 1 < (N n : ℝ)⁻¹ * ∑ i, ω.1 i ^ 2 := by
        rw [lt_inv_mul_iff₀ hN]; linarith
      show (1:ℝ) ≤ |_|
      rw [Fintype.card_fin]
      exact le_trans (by linarith) (le_abs_self _)
    · exact Or.inl ho
  refine (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans (add_le_add le_rfl ?_))
  have hch := lln_cheb (τ := Fin (N n)) PL hY one_pos
  rw [measureReal_def, Measure.prod_prod, measure_univ, mul_one]
  have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hch
  rw [ENNReal.toReal_ofReal (by have := variance_nonneg (fun ξ : ℝ => ξ ^ 2) PL; positivity)] at this
  rw [Fintype.card_fin, one_pow, mul_one] at this
  simpa [B] using this


/-- The good event with the teacher: also `Σθ_j² ≤ (Eθ² + 1) p`. -/
def goodT (α : ℝ) (PL PR : Measure ℝ) (n p : ℕ) : Set (Ωt (Fin n) (Fin p)) :=
  prC ⁻¹' GalFam.good α PL n p ∩ {ω | ∑ j, ω.1.2 j ^ 2 ≤ ((∫ θ, θ ^ 2 ∂PR) + 1) * p}

lemma real_preimage_le {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {μ : Measure Ω} {ν : Measure Ω'}
    [IsFiniteMeasure ν] {f : Ω → Ω'} (hf : MeasurePreserving f μ ν) (A : Set Ω') :
    μ.real (f ⁻¹' A) ≤ ν.real A := by
  have : IsFiniteMeasure μ := ⟨by
    rw [← Set.preimage_univ (f := f), hf.measure_preimage MeasurableSet.univ.nullMeasurableSet]
    exact measure_lt_top _ _⟩
  rw [measureReal_def, measureReal_def]
  refine ENNReal.toReal_mono (measure_ne_top _ _) ?_
  have := Measure.le_map_apply (μ := μ) hf.measurable.aemeasurable A
  rwa [hf.map_eq] at this

/-- **The good event has probability `→ 1`.** -/
theorem goodT_tendsto {α : ℝ} {PL PR : Measure ℝ} [IsProbabilityMeasure PL] [IsProbabilityMeasure PR] {N M : ℕ → ℕ}
    (hα : 0 < α) (hNM : ∀ n, (N n : ℝ) = α * M n) (hNp : ∀ n, 0 < N n) (hMp : ∀ n, 0 < M n)
    (hM : Tendsto M atTop atTop) (hm4 : Integrable (fun ξ : ℝ => ‖ξ‖ ^ 4) PL)
    (hθ4 : Integrable (fun θ : ℝ => ‖θ‖ ^ 4) PR) :
    Tendsto (fun n => (Pt (Fin (N n)) (Fin (M n)) PL PR).real (goodT α PL PR (N n) (M n))ᶜ) atTop (𝓝 0) := by
  have h1 := good_tendsto_gen hα hNM hNp hM hm4
  set v := variance (fun θ : ℝ => θ ^ 2) PR
  have hY : MemLp (fun θ : ℝ => θ ^ 2) 2 PR := by
    refine (memLp_two_iff_integrable_sq (continuous_id.pow 2).aestronglyMeasurable).2 ?_
    refine hθ4.congr (Eventually.of_forall fun θ => ?_)
    show ‖θ‖ ^ 4 = (θ ^ 2) ^ 2
    rw [Real.norm_eq_abs, ← sq_abs θ]; ring
  have hMt : Tendsto (fun n => (M n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hM
  have h2 : Tendsto (fun n => v / M n) atTop (𝓝 0) := hMt.const_div_atTop v
  have h3 := h1.add h2
  rw [add_zero] at h3
  refine squeeze_zero (fun _ => measureReal_nonneg) (fun n => ?_) h3
  have : Nonempty (Fin (M n)) := ⟨⟨0, hMp n⟩⟩
  have hMn : (0:ℝ) < M n := by exact_mod_cast hMp n
  set B : Set (Fin (M n) → ℝ) :=
    {θ | (1:ℝ) ≤ |(Fintype.card (Fin (M n)) : ℝ)⁻¹ * ∑ j, θ j ^ 2 - ∫ x, x ^ 2 ∂PR|}
  have hsub : (goodT α PL PR (N n) (M n))ᶜ ⊆ prC ⁻¹' (GalFam.good α PL (N n) (M n))ᶜ ∪
      (fun ω : Ωt (Fin (N n)) (Fin (M n)) => ω.1.2) ⁻¹' B := by
    intro ω hω
    by_cases hg : prC ω ∈ GalFam.good α PL (N n) (M n)
    · right
      have hn : ¬ ∑ j, ω.1.2 j ^ 2 ≤ ((∫ θ, θ ^ 2 ∂PR) + 1) * M n := fun h => hω ⟨hg, h⟩
      rw [not_le] at hn
      have : (∫ θ, θ ^ 2 ∂PR) + 1 < (M n : ℝ)⁻¹ * ∑ j, ω.1.2 j ^ 2 := by
        rw [lt_inv_mul_iff₀ hMn]; linarith
      show (1:ℝ) ≤ |_|
      rw [Fintype.card_fin]
      exact le_trans (by linarith) (le_abs_self _)
    · exact Or.inl hg
  refine (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans (add_le_add
    (real_preimage_le (mp_prC PL PR) _) ((real_preimage_le (mp_thC PL PR) _).trans ?_)))
  have hch := lln_cheb (τ := Fin (M n)) PR hY one_pos
  rw [measureReal_def]
  have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hch
  rw [ENNReal.toReal_ofReal (by have := variance_nonneg (fun θ : ℝ => θ ^ 2) PR; positivity)] at this
  rw [Fintype.card_fin, one_pow, mul_one] at this
  simpa [B] using this

/-! ### The Galerkin problems with the teacher -/

/-- **The Galerkin problems at all dimensions and sizes, with the teacher shift**: `R`-row inputs `θ_j` (law `PR`), and
`R`-gradients `g^R(y − θ c_L)` with `g^R` the gradient of the unshifted `R`-rows. -/
structure GalFamT (ψ r' : ℝ → ℝ) (T α : ℝ) (PL PR : Measure ℝ) (N M : ℕ → ℕ) where
  Q : ℕ → ∀ n, Est.Consts (Fin (N n)) (Fin (M n))
  same : ∀ K n, SameScalars (Q K n) (Q K 0)
  hα : ∀ K, (Q K 0).α = α
  FL : ∀ K, RowSide ℝ (Fin (K + 1) ⊕ Fin (K + 1))
  FR : ∀ K, RowSide ℝ (Fin (K + 1) ⊕ Fin (K + 1))
  gR : ∀ K, EKg K → EKg K
  H : ∀ K, PopHyp (Q K 0) (FL K) (FR K) PL PR
  S : ∀ K, PopSol (Q K 0) (FL K) (FR K) PL PR
  hgL : ∀ K, (FL K).g = gL ψ T
  hgR : ∀ K, RPair T (gR K) r'
  hsh : ∀ K θ y, (FR K).g θ y = gR K (y - θ • cL T)
  h4L : ∀ K, Integrable (fun ξ => ‖(FL K).g ξ 0‖ ^ 4) PL
  h4R : ∀ K, Integrable (fun θ => ‖(FR K).g θ 0‖ ^ 4) PR

/-- The labels `ε + Xθ` of the unshifted problem. -/
noncomputable def labT {ι κ : Type*} [Fintype ι] [Fintype κ] (ω : Ωt ι κ) (i : ι) : ℝ :=
  ω.1.1 i + ∑ j, Xm (prC ω) i j * ω.1.2 j

namespace GalFamT

variable {ψ r' : ℝ → ℝ} {T α : ℝ} {PL PR : Measure ℝ} [IsProbabilityMeasure PL] [IsProbabilityMeasure PR]
  {N M : ℕ → ℕ} (D : GalFamT ψ r' T α PL PR N M)

/-- The limit law of the `L`-rows. -/
noncomputable def νL (K : ℕ) : Measure (EKg K) := rowLaw ((D.FL K).withT (D.S K).tL) (D.S K).QR PL
/-- The limit law of the shifted `R`-rows `y^R − θ c_L`. -/
noncomputable def νR (K : ℕ) : Measure (EKg K) :=
  (jointLaw ((D.FR K).withT (D.S K).tR) (α • (D.S K).QL) PR).map fun q => q.2 - q.1 • cL T

include D

lemma N_pos (n : ℕ) : 0 < N n := by
  have := (D.Q 0 n).hn
  rw [Fintype.card_fin] at this
  exact_mod_cast lt_of_lt_of_le one_pos this

lemma hNM (n : ℕ) : (N n : ℝ) = α * M n := by
  have := (D.Q 0 n).hnp
  rwa [Fintype.card_fin, Fintype.card_fin, (D.same 0 n).hα, D.hα] at this

lemma α_pos : 0 < α := by rw [← D.hα 0]; exact (D.Q 0 0).hα

lemma M_pos (n : ℕ) : 0 < M n := by
  rcases Nat.eq_zero_or_pos (M n) with h | h
  · have h1 := D.hNM n
    have h2 : (0:ℝ) < N n := by exact_mod_cast D.N_pos n
    rw [h] at h1; simp at h1; rw [h1] at h2; simp at h2
  · exact h

/-- The saddle point at Galerkin dimension `K + 1`, on the common space. -/
noncomputable def sd (K n : ℕ) (ω : Ωt (Fin (N n)) (Fin (M n))) :=
  sadT ((D.S K).transfer (D.Q K n) (D.same K n)) ((D.H K).transfer (D.same K n)) (SmT ω)

/-- Its `L`-rows and its shifted `R`-rows `y^R_j − θ_j c_L`. -/
noncomputable def yL (K n : ℕ) (ω : Ωt (Fin (N n)) (Fin (M n))) (i : Fin (N n)) : EKg K :=
  rowL (Sum.inl i) (D.sd K n ω)
noncomputable def yR (K n : ℕ) (ω : Ωt (Fin (N n)) (Fin (M n))) (j : Fin (M n)) : EKg K :=
  rowL (Sum.inr j) (D.sd K n ω) - ω.1.2 j • cL T

/-- **The rows solve the Galerkin equations of the unshifted problem with labels `ε + Xθ`.** -/
theorem crit (K n : ℕ) (ω : Ωt (Fin (N n)) (Fin (M n))) :
    Crit (Xm (prC ω)) (fun i => gL ψ T (labT ω i)) (D.gR K) (D.yL K n ω) (D.yR K n ω) := by
  have h := crit_modelT ((D.S K).transfer (D.Q K n) (D.same K n)) ((D.H K).transfer (D.same K n)) (SmT ω)
  rw [TmT_eq, TT_SmT, D.hgL] at h
  have e : (fun j => (D.FR K).g ((SmT (K := Fin (K + 1) ⊕ Fin (K + 1)) ω).1.2 j)) =
      fun j y => D.gR K (y - ω.1.2 j • cL T) := funext fun j => funext fun y => D.hsh K _ y
  rw [e] at h
  exact shift_crit (ψ := ψ) (T := T) ω.1.1 ω.1.2 h

variable (hM : Tendsto M atTop atTop)
include hM

lemma card_tendsto : Tendsto (fun n => (Fintype.card (Fin (N n)) : ℝ)) atTop atTop := by
  simp_rw [Fintype.card_fin, D.hNM]
  exact (tendsto_natCast_atTop_atTop.comp hM).const_mul_atTop D.α_pos

/-- **Convergence of the `L`-rows on the common space, for every `K`.** -/
theorem convL (hm4 : Integrable (fun ξ : ℝ => ‖ξ‖ ^ 4) PL) (K : ℕ) :
    RowConv (fun n => Pt (Fin (N n)) (Fin (M n)) PL PR) (D.yL K) (D.νL K) := by
  intro f C hf hC hb t ht
  haveI : ∀ n, Nonempty (Fin (N n)) := fun n => ⟨⟨0, D.N_pos n⟩⟩
  haveI : ∀ n, Nonempty (Fin (M n)) := fun n => ⟨⟨0, D.M_pos n⟩⟩
  have hS := (D.S K).seqHyp (D.H K) (D.h4L K) (D.h4R K) (D.Q K) (D.same K) (0:ℝ) (0:ℝ) (D.card_tendsto hM)
  have h := (seq_joint_weak hS).2 hm4 (fun q => f q.2) C
    (hf.comp continuous_snd) hC (fun q => (hb q.2).trans
      (mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg ‖q.1‖]) hC)) t ht
  have h' := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h
  refine h'.congr fun n => ?_
  set S' := (D.S K).transfer (D.Q K n) (D.same K n)
  set H' := (D.H K).transfer (D.same K n)
  let Z : ((Fin (N n) → ℝ) × (Fin (M n) → ℝ)) ×
      (Fin (NC (Fin (N n)) (Fin (M n)) (Fin (K + 1) ⊕ Fin (K + 1)) + 1) → ℝ) → ℝ :=
    fun ω => avg fun i => f (rowL (Sum.inl i) (sadT S' H' ω))
  have hZ : Continuous Z := by
    have h1 : ∀ j, Continuous fun ω => f (rowL (Sum.inl j) (sadT S' H' ω)) := fun j =>
      hf.comp ((rowL (Sum.inl j)).continuous.comp (continuous_sadT S' H'))
    exact continuous_avg h1
  have htr := transferT PL PR hZ (fun ω => by simp only [Z, sadT_inv]) (∫ y, f y ∂(D.νL K)) t
  have hl : Pt (Fin (N n)) (Fin (M n)) PL PR {ω | t ≤ |avg (fun j => f (D.yL K n ω j)) - ∫ y, f y ∂(D.νL K)|} =
    Pn (ι := fun n => Fin (N n)) (κ := fun n => Fin (M n))
      (N := fun n => NC (Fin (N n)) (Fin (M n)) (Fin (K + 1) ⊕ Fin (K + 1))) PL PR n
      {ω | t ≤ |Z ω - ∫ y, f y ∂(D.νL K)|} := htr
  show (_ : ENNReal).toReal = (_ : Measure _).real _
  rw [measureReal_def, hl]
  refine congrArg (fun B => ENNReal.toReal ((Pn (ι := fun n => Fin (N n)) (κ := fun n => Fin (M n))
      (N := fun n => NC (Fin (N n)) (Fin (M n)) (Fin (K + 1) ⊕ Fin (K + 1))) PL PR n) B)) ?_
  ext ω
  have e1 := integral_empJ (F := (D.S K).seqFam (D.H K) (D.Q K) (D.same K) (0:ℝ) (0:ℝ)) n ω
    (f := fun q => f q.2) (hf.measurable.comp measurable_snd)
  have e2 : ∫ q, f q.2 ∂(jointLaw ((D.FL K).withT (D.S K).tL) (D.S K).QR PL) =
      ∫ y, f y ∂(D.νL K) := by
    rw [νL, ← jointLaw_snd, integral_map measurable_snd.aemeasurable hf.aestronglyMeasurable]
  simp only [Set.mem_setOf_eq]
  rw [e1]
  refine iff_of_eq (congrArg₂ (fun u v : ℝ => t ≤ |u - v|) rfl e2)

/-- **Convergence of the shifted `R`-rows on the common space, for every `K`.** -/
theorem convR (hθ4 : Integrable (fun θ : ℝ => ‖θ‖ ^ 4) PR) (K : ℕ) :
    RowConv (fun n => Pt (Fin (N n)) (Fin (M n)) PL PR) (D.yR K) (D.νR K) := by
  intro f C hf hC hb t ht
  haveI : ∀ n, Nonempty (Fin (N n)) := fun n => ⟨⟨0, D.N_pos n⟩⟩
  haveI : ∀ n, Nonempty (Fin (M n)) := fun n => ⟨⟨0, D.M_pos n⟩⟩
  set c : EKg K := cL T
  have hS := (D.S K).seqHyp (D.H K) (D.h4L K) (D.h4R K) (D.Q K) (D.same K) (0:ℝ) (0:ℝ) (D.card_tendsto hM)
  have hfc : Continuous fun q : ℝ × EKg K => f (q.2 - q.1 • c) := by fun_prop
  have hbd : ∀ q : ℝ × EKg K, |f (q.2 - q.1 • c)| ≤ (C * (2 + 2 * ‖c‖ ^ 2)) * (1 + ‖q.1‖ ^ 2 + ‖q.2‖ ^ 2) := by
    intro q
    refine (hb _).trans ?_
    have h1 : ‖q.2 - q.1 • c‖ ≤ ‖q.2‖ + ‖q.1‖ * ‖c‖ := by
      refine (norm_sub_le _ _).trans ?_; rw [norm_smul]
    have h2 : ‖q.2 - q.1 • c‖ ^ 2 ≤ 2 * ‖q.2‖ ^ 2 + 2 * (‖q.1‖ ^ 2 * ‖c‖ ^ 2) := by
      have := pow_le_pow_left₀ (norm_nonneg _) h1 2
      nlinarith [sq_nonneg (‖q.2‖ - ‖q.1‖ * ‖c‖)]
    have hq1 := sq_nonneg ‖q.1‖
    have hq2 := sq_nonneg ‖q.2‖
    have hc2 := sq_nonneg ‖c‖
    have : 1 + ‖q.2 - q.1 • c‖ ^ 2 ≤ (2 + 2 * ‖c‖ ^ 2) * (1 + ‖q.1‖ ^ 2 + ‖q.2‖ ^ 2) := by
      nlinarith [mul_nonneg hq1 hc2, mul_nonneg hq2 hc2]
    calc C * (1 + ‖q.2 - q.1 • c‖ ^ 2) ≤ C * ((2 + 2 * ‖c‖ ^ 2) * (1 + ‖q.1‖ ^ 2 + ‖q.2‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left this hC
      _ = _ := by ring
  have h := (seqR_joint_weak hS).2 hθ4 (fun q => f (q.2 - q.1 • c)) (C * (2 + 2 * ‖c‖ ^ 2)) hfc
    (by positivity) hbd t ht
  have h' := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h
  refine h'.congr fun n => ?_
  set S' := (D.S K).transfer (D.Q K n) (D.same K n)
  set H' := (D.H K).transfer (D.same K n)
  let Z : ((Fin (N n) → ℝ) × (Fin (M n) → ℝ)) ×
      (Fin (NC (Fin (N n)) (Fin (M n)) (Fin (K + 1) ⊕ Fin (K + 1)) + 1) → ℝ) → ℝ :=
    fun ω => avg fun j => f (rowL (Sum.inr j) (sadT S' H' ω) - ω.1.2 j • c)
  have hZ : Continuous Z := by
    have h1 : ∀ j, Continuous fun ω : ((Fin (N n) → ℝ) × (Fin (M n) → ℝ)) ×
        (Fin (NC (Fin (N n)) (Fin (M n)) (Fin (K + 1) ⊕ Fin (K + 1)) + 1) → ℝ) =>
        f (rowL (Sum.inr j) (sadT S' H' ω) - ω.1.2 j • c) := fun j =>
      hf.comp ((((rowL (Sum.inr j)).continuous.comp (continuous_sadT S' H'))).sub
        (((continuous_apply j).comp (continuous_snd.comp continuous_fst)).smul continuous_const))
    exact continuous_avg h1
  have htr := transferT PL PR hZ (fun ω => by simp only [Z, sadT_inv]; rfl) (∫ y, f y ∂(D.νR K)) t
  have hl : Pt (Fin (N n)) (Fin (M n)) PL PR {ω | t ≤ |avg (fun j => f (D.yR K n ω j)) - ∫ y, f y ∂(D.νR K)|} =
    Pn (ι := fun n => Fin (N n)) (κ := fun n => Fin (M n))
      (N := fun n => NC (Fin (N n)) (Fin (M n)) (Fin (K + 1) ⊕ Fin (K + 1))) PL PR n
      {ω | t ≤ |Z ω - ∫ y, f y ∂(D.νR K)|} := htr
  show (_ : ENNReal).toReal = (_ : Measure _).real _
  rw [measureReal_def, hl]
  refine congrArg (fun B => ENNReal.toReal ((Pn (ι := fun n => Fin (N n)) (κ := fun n => Fin (M n))
      (N := fun n => NC (Fin (N n)) (Fin (M n)) (Fin (K + 1) ⊕ Fin (K + 1))) PL PR n) B)) ?_
  ext ω
  have e1 := integral_empJRR (F := (D.S K).seqFam (D.H K) (D.Q K) (D.same K) (0:ℝ) (0:ℝ)) n ω
    (f := fun q => f (q.2 - q.1 • c)) hfc.measurable
  have e2 : ∫ q, f (q.2 - q.1 • c) ∂(jointLaw ((D.FR K).withT (D.S K).tR) ((D.Q K 0).α • (D.S K).QL) PR) =
      ∫ y, f y ∂(D.νR K) := by
    rw [D.hα K, νR, integral_map (by fun_prop) hf.aestronglyMeasurable]
  simp only [Set.mem_setOf_eq]
  rw [e1]
  refine iff_of_eq (congrArg₂ (fun u v : ℝ => t ≤ |u - v|) rfl e2)

end GalFamT

/-! ### The theorem -/

/-- The second moments of a law on `ℝ^{2(K+1)}`. -/
noncomputable def momM {K : ℕ} (ν : Measure (EKg K)) : Matrix (Fin (K + 1) ⊕ Fin (K + 1)) (Fin (K + 1) ⊕ Fin (K + 1)) ℝ :=
  Matrix.of fun a b => ∫ y, y a * y b ∂ν

/-- **The conclusions of `thm:ben-ct` with the teacher**, with limits computed from the laws `ν_L`, `ν_R` of the rows. -/
structure CtConclT {T : ℝ} (hT : 0 < T) {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] (P : ∀ n, Measure (Ω n))
    {τL τR : ℕ → Type*} [∀ n, Fintype (τL n)] [∀ n, Fintype (τR n)] (νL νR : ∀ K, Measure (EKg K))
    (w : ∀ n, Ω n → τR n → L2T T) (v : ∀ n, Ω n → τL n → L2T T) (wT : ∀ n, Ω n → τR n → ℝ) : Prop where
  /-- `p⁻¹ w(t)·w(t')` in `L²((0,T)²)`. -/
  corrW : ∃ ℓ, CtLim P (fun n ω => avg fun j => tens (μT T) (w n ω j) (w n ω j))
    (fun K => bilLim (tens (μT T)) (rdW hT) (momM (νR K))) ℓ
  /-- `n⁻¹ v(t)·v(t')` in `L²((0,T)²)`. -/
  corrV : ∃ ℓ, CtLim P (fun n ω => avg fun i => tens (μT T) (v n ω i) (v n ω i))
    (fun K => bilLim (tens (μT T)) (rdV hT) (momM (νL K))) ℓ
  /-- `p⁻¹ |w(T)|²`. -/
  terminal : ∃ ℓ, CtLim P (fun n ω => avg fun j => wT n ω j * wT n ω j)
    (fun K => bilLim (ContinuousLinearMap.mul ℝ ℝ) (rdT T) (momM (νR K))) ℓ
  /-- The empirical law of the trajectories `w_j`. -/
  lawW : ∀ (Θ : L2T T → ℝ) (C : ℝ), 0 ≤ C → PLip Θ C → ∃ ℓ, CtLim P
    (fun n ω => avg fun j => Θ (w n ω j)) (fun K => ∫ y, Θ (rdW hT y) ∂(νR K)) ℓ
  /-- The empirical law of the trajectories `v_i`. -/
  lawV : ∀ (Θ : L2T T → ℝ) (C : ℝ), 0 ≤ C → PLip Θ C → ∃ ℓ, CtLim P
    (fun n ω => avg fun i => Θ (v n ω i)) (fun K => ∫ y, Θ (rdV hT y) ∂(νL K)) ℓ

/-- **The labels `ε + Xθ` on the good event**: `Σ(ε + Xθ)_i² ≤ (2m_ε + 2s²m_θ/α) n`. -/
lemma labT_sq {α s mε mθ : ℝ} (hα : 0 < α) (hs : 0 ≤ s) {n p : ℕ} (hnp : (n : ℝ) = α * p)
    {ω : Ωt (Fin n) (Fin p)} (hX : OpB (Xm (prC ω)) s) (hε : ∑ i, ω.1.1 i ^ 2 ≤ mε * n)
    (hθ : ∑ j, ω.1.2 j ^ 2 ≤ mθ * p) :
    ∑ i, labT ω i ^ 2 ≤ (2 * mε + 2 * s ^ 2 * (mθ / α)) * n := by
  set u : Fin n → ℝ := fun i => ∑ j, Xm (prC ω) i j * ω.1.2 j
  have hu : ∑ i, u i ^ 2 ≤ s ^ 2 * ∑ j, ω.1.2 j ^ 2 := by
    have h := hX u ω.1.2
    have hb : BENP.bil (Xm (prC ω)) u ω.1.2 = ∑ i, u i ^ 2 := by
      unfold BENP.bil; exact Finset.sum_congr rfl fun i _ => by simp only [u]; ring
    rw [hb] at h
    set P := ∑ i, u i ^ 2
    have hP : 0 ≤ P := by positivity
    rcases hP.eq_or_lt with h0 | h0
    · rw [← h0]; positivity
    · have : P * P ≤ P * (s ^ 2 * ∑ j, ω.1.2 j ^ 2) := by nlinarith
      exact le_of_mul_le_mul_left this h0
  have hθ' : ∑ j, ω.1.2 j ^ 2 ≤ mθ / α * n := by
    rw [hnp, div_mul_eq_mul_div, mul_comm α, ← mul_assoc, mul_div_assoc, div_self hα.ne', mul_one]; exact hθ
  have e : ∀ i, labT ω i ^ 2 ≤ 2 * ω.1.1 i ^ 2 + 2 * u i ^ 2 := fun i => by
    simp only [labT, u]; nlinarith [sq_nonneg (ω.1.1 i - ∑ j, Xm (prC ω) i j * ω.1.2 j)]
  calc ∑ i, labT ω i ^ 2 ≤ ∑ i, (2 * ω.1.1 i ^ 2 + 2 * u i ^ 2) := Finset.sum_le_sum fun i _ => e i
    _ = 2 * ∑ i, ω.1.1 i ^ 2 + 2 * ∑ i, u i ^ 2 := by rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    _ ≤ 2 * (mε * n) + 2 * (s ^ 2 * (mθ / α * n)) := by
        have := mul_le_mul_of_nonneg_left hθ' (sq_nonneg s)
        nlinarith
    _ = _ := by ring

/-- **`thm:ben-ct` and the continuous-time part of `thm:reg` with a linear teacher** (`rem:ridge-noreg`): for the
gradient flow `w` from `0` with labels `ε + Xθ`, in probability as `n → ∞`, the correlations of `w` and `v`, `p⁻¹|w(T)|²`
and the empirical laws of the trajectories converge to the limits `K → ∞` of the Galerkin values. -/
theorem GalFamT.ct {ψ lp r' : ℝ → ℝ} {T α A κ' B₃ B₄ μ L : ℝ} {PL PR : Measure ℝ} [IsProbabilityMeasure PL]
    [IsProbabilityMeasure PR] {N M : ℕ → ℕ} (D : GalFamT ψ r' T α PL PR N M) (hM : Tendsto M atTop atTop)
    (hT : 0 < T) (H : PsiHyp ψ A κ' B₃ B₄) (hlp : ∀ u, iteratedDeriv 1 ψ (lp u) = u) (hμ : 0 < μ) (hL : 0 < L)
    (hψ : ML (iteratedDeriv 1 ψ) μ L) (hr : ML r' μ L) (hr1 : ContDiff ℝ 1 r')
    (hm4 : Integrable (fun ξ : ℝ => ‖ξ‖ ^ 4) PL) (hθ4 : Integrable (fun θ : ℝ => ‖θ‖ ^ 4) PR)
    (γ : ∀ n, Ωt (Fin (N n)) (Fin (M n)) → ℝ → EuclideanSpace ℝ (Fin (M n)))
    (hγ : ∀ n ω, IsGF (Xm (prC ω)) lp r' (labT ω) (γ n ω)) :
    CtConclT hT (fun n => Pt (Fin (N n)) (Fin (M n)) PL PR) D.νL D.νR
      (fun n ω => trW hT (IsGF.cont (labT ω) (hγ n ω)))
      (fun n ω => trW hT ((dualV_contDiff (X := Xm (prC ω)) (labT ω) (H.lp_contDiff hlp)).continuous.comp
        (IsGF.cont (labT ω) (hγ n ω)))) (fun n ω j => γ n ω T j) := by
  haveI : ∀ n, Nonempty (Fin (N n)) := fun n => ⟨⟨0, D.N_pos n⟩⟩
  haveI : ∀ n, Nonempty (Fin (M n)) := fun n => ⟨⟨0, D.M_pos n⟩⟩
  have hα := D.α_pos
  set s : ℝ := √α + 2
  have hs : 0 ≤ s := by positivity
  set m : ℝ := 2 * ((∫ ξ, ξ ^ 2 ∂PL) + 1) + 2 * s ^ 2 * (((∫ θ, θ ^ 2 ∂PR) + 1) / α)
  have hm : 0 ≤ m := by
    have h1 := integral_nonneg (μ := PL) fun ξ : ℝ => sq_nonneg ξ
    have h2 := integral_nonneg (μ := PR) fun θ : ℝ => sq_nonneg θ
    simp only [m]; positivity
  have hA := H.hA
  have hV0 : 0 ≤ V0c α m A (lp 0) := by unfold V0c; positivity
  set B₀ : ℝ := B0c α m A (lp 0) s (r' 0)
  have hB₀ : 0 ≤ B₀ := by simp only [B₀]; unfold B0c; positivity
  set B₁ : ℝ := B1c α m A (lp 0) s (r' 0) T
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
  set c1 : ℝ := 2 * ((L + s) ^ 2 / μ ^ 2) + 2
  set c2 : ℝ := (L + s) ^ 2 / (2 * μ)
  have hc1 : 0 ≤ c1 := by positivity
  have hc2 : 0 ≤ c2 := by positivity
  set G : ∀ n, Set (Ωt (Fin (N n)) (Fin (M n))) := fun n => goodT α PL PR (N n) (M n)
  have hG : Tendsto (fun n => (Pt (Fin (N n)) (Fin (M n)) PL PR).real (G n)ᶜ) atTop (𝓝 0) :=
    goodT_tendsto D.α_pos D.hNM D.N_pos D.M_pos hM hm4 hθ4
  have hnp : ∀ n, (Fintype.card (Fin (N n)) : ℝ) = α * Fintype.card (Fin (M n)) := fun n => by
    rw [Fintype.card_fin, Fintype.card_fin]; exact D.hNM n
  have hξ : ∀ n, ∀ ω ∈ G n, ∑ i, (labT ω) i ^ 2 ≤ m * Fintype.card (Fin (N n)) := fun n ω hω => by
    rw [Fintype.card_fin]
    exact labT_sq hα hs (D.hNM n) hω.1.1 hω.1.2 hω.2
  -- the constant `p = α⁻¹ n`
  have hpn : ∀ (n : ℕ) (B : ℝ), B * Fintype.card (Fin (M n)) = B / α * Fintype.card (Fin (N n)) := fun n B => by
    rw [hnp]; field_simp
  -- the Galerkin rate on the good event
  have rate : ∀ K n, ∀ ω ∈ G n,
      (∑ j, ∫ t in (0:ℝ)..T, (wpath T (Ac T (D.yR K n ω j)) t - γ n ω t j) ^ 2 ≤
        c1 * dK K * Fintype.card (Fin (M n))) ∧
      (∑ i, ∫ t in (0:ℝ)..T, (ser T (Rc (D.yL K n ω i)) t - dualV (Xm (prC ω)) lp (labT ω) (γ n ω t) i) ^ 2 ≤
        c1 * dK K * Fintype.card (Fin (M n))) ∧
      ∑ j, (wpath T (Ac T (D.yR K n ω j)) T - γ n ω T j) ^ 2 ≤ c2 * dK K * Fintype.card (Fin (M n)) := by
    intro K n ω hω
    have hX : OpB (Xm (prC ω)) s := hω.1.1
    have hsm := gf_smooth H hlp (labT ω) hr1 (hγ n ω)
    have hfl := gf_flow H hlp (labT ω) hr1 (hγ n ω) hT
    obtain ⟨g1, g2⟩ := galerkin_rate_path (Kg := K + 1) hμ hL hs hT (by omega) hX (labT ω) hψ hr (D.hgR K)
      (D.crit K n ω) hfl hsm
    set z := gfPath (Xm (prC ω)) lp r' (labT ω) (γ n ω)
    set d := gfD (Xm (prC ω)) lp r' (labT ω) (γ n ω)
    have hD : Dapp (K + 1) T d ≤ dK K * Fintype.card (Fin (M n)) := by
      have e1 := gf_dsq H hlp (labT ω) hs hX hμ.le hL.le hr hr1 (hγ n ω) hT
      have e2 := mul_le_mul_of_nonneg_left
        (gradF0_le (r' := r') H hlp (labT ω) hs hX (hnp n) (hξ n ω hω)) hcd
      have e3 : dsq T d ≤ cd * B₀ * Fintype.card (Fin (M n)) := by
        refine e1.trans (e2.trans (le_of_eq ?_)); ring
      calc Dapp (K + 1) T d = T ^ 2 * dsq T d /
            ((2 * ((K + 1 : ℕ) : ℝ) - 1) * (2 * ((K + 1 : ℕ) : ℝ) + 1)) := rfl
        _ ≤ T ^ 2 * (cd * B₀ * Fintype.card (Fin (M n))) /
            ((2 * ((K + 1 : ℕ) : ℝ) - 1) * (2 * ((K + 1 : ℕ) : ℝ) + 1)) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left e3 (sq_nonneg T)) (hden0 K).le
        _ = _ := by simp only [dK]; ring
    have b1 : c1 * Dapp (K + 1) T d ≤ c1 * dK K * Fintype.card (Fin (M n)) := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hD hc1
    have b2 : c2 * Dapp (K + 1) T d ≤ c2 * dK K * Fintype.card (Fin (M n)) := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hD hc2
    set zK := cpath T (D.yL K n ω) (D.yR K n ω)
    have hw : ∀ j t, (zK.sub z).w j t = wpath T (Ac T (D.yR K n ω j)) t - γ n ω t j := fun j t => by
      rw [← gf_w H hlp (labT ω) hr1 (hγ n ω) j t]
      exact int_sub (continuous_ser _ _) (cont_of_deriv (hsm.a j)) 0 t
    have cγ : ∀ j, Continuous fun t => γ n ω t j := fun j =>
      (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp (IsGF.cont (labT ω) (hγ n ω))
    obtain ⟨p1, p2⟩ := int_sq_parts hT (z := zK.sub z)
      (fun j => by rw [show (zK.sub z).w j = _ from funext (hw j)]; exact (continuous_wpath hT _).sub (cγ j))
      (fun i => (continuous_ser _ _).sub (cont_of_deriv (hsm.v2 i)))
      (fun i => (continuous_ser _ _).sub (cont_of_deriv (hsm.v1 i)))
      (fun j => (continuous_ser _ _).sub (cont_of_deriv (hsm.ρ j)))
    refine ⟨?_, ?_, ?_⟩
    · simp only [hw] at p1
      exact p1.trans (g1.trans b1)
    · exact p2.trans (g1.trans b1)
    · have hz : ∀ j, z.w j T = γ n ω T j := fun j => gf_w H hlp (labT ω) hr1 (hγ n ω) j T
      simp only [hz] at g2
      exact g2.trans b2
  -- the three families of rows
  have cγ : ∀ n ω j, Continuous fun t => γ n ω t j := fun n ω j =>
    (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp (IsGF.cont (labT ω) (hγ n ω))
  have cv : ∀ n (ω : Ωt (Fin (N n)) (Fin (M n))) i, Continuous fun t => dualV (Xm (prC ω)) lp (labT ω) (γ n ω t) i :=
    fun n ω i => (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp
      ((dualV_contDiff (X := Xm (prC ω)) (labT ω) (H.lp_contDiff hlp)).continuous.comp (IsGF.cont (labT ω) (hγ n ω)))
  have RW := readout_limit (fun n => Pt (Fin (N n)) (Fin (M n)) PL PR) D.yR D.νR (D.convR hM hθ4)
    (fun K => rdW (Kg := K + 1) hT) (fun n ω => trW hT (IsGF.cont (labT ω) (hγ n ω))) (fun K => c1 * dK K)
    (by simpa using hdK.const_mul c1) (m := T * (T ^ 2 * B₀)) G hG
    (fun K n ω hω => avg_le _ (by
      refine le_trans (le_of_eq (Finset.sum_congr rfl fun j _ => ?_)) (rate K n ω hω).1
      exact norm_sub_toLp hT (memW hT _) (memLp_cont hT (cγ n ω j).continuousOn)))
    (fun n ω hω => avg_le _ (by
      have := sum_int_le hT (fun j t => γ n ω t j) (cγ n ω) fun t ht =>
        gf_sq_le H hlp (labT ω) hs hω.1.1 (hnp n) (hξ n ω hω) hμ.le hr (hγ n ω) ht
      refine le_trans (le_of_eq (Finset.sum_congr rfl fun j _ => ?_)) (this.trans (le_of_eq (by ring)))
      exact norm_toLp hT (memLp_cont hT (cγ n ω j).continuousOn)))
  have RV := readout_limit (fun n => Pt (Fin (N n)) (Fin (M n)) PL PR) D.yL D.νL (D.convL hM hm4)
    (fun K => rdV (Kg := K + 1) hT) (fun n ω => trW hT ((dualV_contDiff (X := Xm (prC ω)) (labT ω)
      (H.lp_contDiff hlp)).continuous.comp (IsGF.cont (labT ω) (hγ n ω)))) (fun K => c1 / α * dK K)
    (by simpa using hdK.const_mul (c1 / α)) (m := T * (B₁ / α)) G hG
    (fun K n ω hω => avg_le _ (by
      refine le_trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_)) ((rate K n ω hω).2.1.trans
        (le_of_eq ((hpn n _).trans (by ring))))
      exact norm_sub_toLp hT (memV hT _) (memLp_cont hT (cv n ω i).continuousOn)))
    (fun n ω hω => avg_le _ (by
      have := sum_int_le hT (fun i t => dualV (Xm (prC ω)) lp (labT ω) (γ n ω t) i) (cv n ω) fun t ht =>
        (gf_v_sq_le H hlp (labT ω) hs hω.1.1 (hnp n) (hξ n ω hω) hμ.le hr (hγ n ω) ht).trans (le_of_eq (hpn n _))
      refine le_trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_)) (this.trans (le_of_eq (by ring)))
      exact norm_toLp hT (memLp_cont hT (cv n ω i).continuousOn)))
  have RT := readout_limit (V := ℝ) (fun n => Pt (Fin (N n)) (Fin (M n)) PL PR) D.yR D.νR (D.convR hM hθ4)
    (fun K => rdT (Kg := K + 1) T) (fun n ω j => γ n ω T j) (fun K => c2 * dK K)
    (by simpa using hdK.const_mul c2) (m := T ^ 2 * B₀) G hG
    (fun K n ω hω => avg_le _ (by
      refine le_trans (le_of_eq (Finset.sum_congr rfl fun j _ => ?_)) (rate K n ω hω).2.2
      rw [Real.norm_eq_abs, sq_abs]; rfl))
    (fun n ω hω => avg_le _ (by
      refine le_trans (le_of_eq (Finset.sum_congr rfl fun j _ => ?_))
        (gf_sq_le H hlp (labT ω) hs hω.1.1 (hnp n) (hξ n ω hω) hμ.le hr (hγ n ω) (right_mem_Icc.2 hT.le))
      rw [Real.norm_eq_abs, sq_abs]))
  refine ⟨?_, ?_, ?_, RW.1, RV.1⟩
  · obtain ⟨ℓ, h1, -, h2⟩ := RW.2 (tens (μT T))
    exact ⟨ℓ, h1, h2⟩
  · obtain ⟨ℓ, h1, -, h2⟩ := RV.2 (tens (μT T))
    exact ⟨ℓ, h1, h2⟩
  · obtain ⟨ℓ, h1, -, h2⟩ := RT.2 (ContinuousLinearMap.mul ℝ ℝ)
    exact ⟨ℓ, h1, h2⟩

end FrozenCGMT.BENRow
