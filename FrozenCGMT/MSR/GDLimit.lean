/-
**Non-convex gradient descent: `W₂` convergence of the trajectories and propagation of chaos** (`thm:nonconvex`).

Everything is stated for the gradient descent trajectory itself, on the space `Ωg = (y, w₀, G)` with i.i.d. labels
`y_i ∼ P_L`, i.i.d. `w_{0,j} ∼ P_R`, i.i.d. `G_ij ∼ N(0,1)`, and `X = G/√p`. The sizes are `n = αp → ∞`, and `M`, `η` are
fixed. Nothing is assumed about convexity.

* `GDPop.tv`: the trajectory `(w_{0,j}, …, w_{M,j}) ∈ ℝ^{M+1}` of a coordinate.
* `GDPop.eff`: the effective process. `eff_succ`, `eff_zero`: **it is the recursion of `lem:causal` at `s = 0`**,
  `w_{t+1} = w_t - ηr'(w_t) - z_t + αΣ_{t' ≤ t} χ_L[ũ_t, ẑ_{t'}]w_{t'}`, `w_0 ∼ P_R`, `z ∼ N(0, αQ_L)`.
* `GDPop.dmft`: the law of `eff`, the DMFT law. It has a finite second moment (`integrable_sq_dmft`).
* **`GDPop.traj_weak`, `GDPop.traj_w2`**: the empirical law of the trajectories converges to the DMFT law, weakly, for
  test functions of quadratic growth, and in `W₂`, in probability.
* **`GDPop.traj_chaos`**: `m` fixed coordinates are asymptotically independent, each with the DMFT law.
-/
import FrozenCGMT.MSR.NonConvex
import FrozenCGMT.MSR.Limit
import FrozenCGMT.BEN.Common

open Matrix Finset RealInnerProductSpace FrozenCGMT.Gauss MeasureTheory WithLp ProbabilityTheory Filter Topology

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000

namespace FrozenCGMT.MSR

open FrozenCGMT.Bridge
open FrozenCGMT.Est (Consts)
open Fld

/-- A sum over the columns is a sum over the coupled time steps of one field. -/
lemma sum_colsM {M : ℕ} (F : GK M → ℝ) (f : Fld) (p : Fin M → Prop) [DecidablePred p]
    (h : ∀ b, F b ≠ 0 → ∃ t : Fin M, b = (t.castSucc, f) ∧ p t) :
    ∑ b, F b = ∑ t ∈ univ.filter p, F (t.castSucc, f) := GD.sum_cols F f p h

/-- The solution solves the equation. -/
lemma RowFam.T_sol {Ξ K τ : Type*} [Fintype K] [Fintype τ] [DecidableEq K] [TopologicalSpace Ξ] {Y : Lay K}
    (F : RowFam Ξ Y τ) {S : Matrix K K ℝ} (hS : SOk Y S) (ξ : Ξ) (z : EuclideanSpace ℝ K) :
    (z - Y.Pr z) + (F.R ξ).gr (F.sol ξ S z) + mclm S (F.sol ξ S z) = 0 := by
  have h := (F.cdata ξ hS z).gradΩ_X RowFam.θ1
  rw [F.X_data hS, F.grad_data] at h
  simpa [RowFam.θ1] using h

namespace GDPop

variable (D : GDPop) (M : ℕ)

/-! ### The effective process -/

/-- The solution of the `R`-row problem of the DMFT fixed point. -/
noncomputable def solR (w : ℝ) (z : EuclideanSpace ℝ (GK M)) : EuclideanSpace ℝ (GK M) :=
  (D.famR M).sol w (-(D.α • (D.fp M).χL)) z

/-- **The effective single-coordinate process**, driven by the noise `z`. -/
noncomputable def eff (w : ℝ) (z : EuclideanSpace ℝ (GK M)) (t : Fin (M + 1)) : ℝ := D.solR M w z (t, Zh)

/-- The equation of the effective process at an equation column. -/
lemma solR_eq (w : ℝ) (z : EuclideanSpace ℝ (GK M)) (t : Fin (M + 1)) :
    z (t, U) + (D.solR M w z (t + 1, Zh) + (if (t, U) = ((Fin.last M, U) : GK M) then -w else 0) +
      ∑ t' : Fin M, if ((t, U) : GK M) = (t'.castSucc, U) then
        D.G.η * D.G.rp (D.solR M w z (t'.castSucc, Zh)) - 1 * D.solR M w z (t'.castSucc, Zh) else 0) -
      ∑ b, D.α * (D.fp M).χL (t, U) b * D.solR M w z b = 0 := by
  set y := D.solR M w z with hy
  have hS := (D.fp M).sokR D.α
  have hp : (gdCols M).YR.Pr y = y := (D.famR M).Pr_sol hS w z
  have h : (z - (gdCols M).YR.Pr z) + ((D.famR M).R w).gr y + mclm (-(D.α • (D.fp M).χL)) y = 0 :=
    (D.famR M).T_sol hS w z
  have h1 := congrArg (fun x : EuclideanSpace ℝ (GK M) => x (t, U)) h
  simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.zero_apply] at h1
  have hz : (gdCols M).YR.Pr z (t, U) = 0 := rfl
  have hd : ∀ t' : Fin M, y (((D.famR M).R w).d t') = 0 := fun t' => by
    rw [← hp, Lay.Pr_apply]
    have : (gdCols M).YR.prim (((D.famR M).R w).d t') = false := rfl
    simp [this]
  have hg : ((D.famR M).R w).gr y (t, U) = y (t + 1, Zh) + (if (t, U) = ((Fin.last M, U) : GK M) then -w else 0) +
      ∑ t' : Fin M, if ((t, U) : GK M) = (t'.castSucc, U) then
        D.G.η * D.G.rp (y (t'.castSucc, Zh)) - 1 * y (t'.castSucc, Zh) else 0 := by
    rw [RowN.gr_apply' _ hd]
    have hB : ((D.famR M).R w).B y (t, U) = y (t + 1, Zh) := by
      show (1 : ℝ) * y (t + 1, Zh) = _
      rw [one_mul]
    have hc : ((D.famR M).R w).c (t, U) = if (t, U) = ((Fin.last M, U) : GK M) then -w else 0 := by
      show (-(D.G.w0 w) • ev (Fin.last M, U) : EuclideanSpace ℝ (GK M)) (t, U) = _
      rw [PiLp.smul_apply, ev_apply, smul_eq_mul, D.hw0]
      split_ifs <;> simp
    rw [hB, hc]
    rfl
  have hA : mclm (-(D.α • (D.fp M).χL)) y (t, U) = -∑ b, D.α * (D.fp M).χL (t, U) b * y b := by
    rw [mclm_apply, ← sum_neg_distrib]
    refine sum_congr rfl fun b _ => ?_
    simp only [Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  rw [hz, hg, hA] at h1
  linarith

/-- **The recursion of the effective process** (`lem:causal` at `s = 0`). -/
theorem eff_succ (w : ℝ) (z : EuclideanSpace ℝ (GK M)) (t : Fin M) :
    D.eff M w z t.succ = D.eff M w z t.castSucc - D.G.η * D.G.rp (D.eff M w z t.castSucc) - z (t.castSucc, U) +
      D.α * ∑ t' ∈ univ.filter (· ≤ t), (D.fp M).χL (t.castSucc, U) (t'.castSucc, Zh) *
        D.eff M w z t'.castSucc := by
  have h := D.solR_eq M w z t.castSucc
  have hne : ((t.castSucc, U) : GK M) ≠ (Fin.last M, U) := fun e =>
    absurd (Prod.ext_iff.1 e).1 (Fin.castSucc_lt_last t).ne
  rw [if_neg hne, sum_eq_single t (fun t' _ hne => if_neg fun e =>
      hne (Fin.castSucc_injective _ (Prod.ext_iff.1 e).1).symm) (by simp), if_pos rfl, Fin.coeSucc_eq_succ,
    sum_colsM (fun b => D.α * (D.fp M).χL (t.castSucc, U) b * D.solR M w z b) Zh (· ≤ t)
      fun b hb => GD.suppL (D.fp M) t b (right_ne_zero_of_mul (left_ne_zero_of_mul hb))] at h
  simp only [eff]
  rw [mul_sum]
  have e : ∀ t' : Fin M, D.α * ((D.fp M).χL (t.castSucc, U) (t'.castSucc, Zh) * D.solR M w z (t'.castSucc, Zh)) =
      D.α * (D.fp M).χL (t.castSucc, U) (t'.castSucc, Zh) * D.solR M w z (t'.castSucc, Zh) := fun t' => by ring
  simp_rw [e]
  linarith

/-- The start of the effective process. The last column carries no noise (`noise_last`). -/
theorem eff_zero (w : ℝ) (z : EuclideanSpace ℝ (GK M)) : D.eff M w z 0 = w - z (Fin.last M, U) := by
  have h := D.solR_eq M w z (Fin.last M)
  have hnA : ((Fin.last M, U) : GK M) ∉ (gdCols M).A := by simp [gdCols]
  have hχ : ∀ b, (D.fp M).χL (Fin.last M, U) b = 0 := fun b => by
    by_contra hne; exact hnA ((D.fp M).cL _ _ hne).1
  rw [if_pos rfl, Fin.last_add_one, sum_eq_zero (f := fun t' : Fin M => if ((Fin.last M, U) : GK M) =
      (t'.castSucc, U) then D.G.η * D.G.rp (D.solR M w z (t'.castSucc, Zh)) -
        1 * D.solR M w z (t'.castSucc, Zh) else 0) (fun t' _ => if_neg fun e =>
      absurd (Prod.ext_iff.1 e).1.symm (Fin.castSucc_lt_last t').ne)] at h
  simp only [hχ, mul_zero, zero_mul, sum_const_zero] at h
  show D.solR M w z (0, Zh) = _
  linarith

/-- The last column carries no noise. -/
theorem noise_last : ∀ᵐ z ∂(multivariateGaussian (0 : EuclideanSpace ℝ (GK M)) (D.α • (D.fp M).QL)),
    z (Fin.last M, U) = 0 := by
  have hnA : ((Fin.last M, U) : GK M) ∉ (gdCols M).A := by simp [gdCols]
  have hQ : (D.fp M).QL (Fin.last M, U) (Fin.last M, U) = 0 := by
    by_contra hne; exact hnA ((D.fp M).sL _ _ hne).1
  have hpsd : (D.α • (D.fp M).QL).PosSemidef := (D.fp M).psdL.smul D.hα
  have hmp := measurePreserving_eval_multivariateGaussian (μ := (0 : EuclideanSpace ℝ (GK M))) hpsd
    (i := ((Fin.last M, U) : GK M))
  have hv : (D.α • (D.fp M).QL) (Fin.last M, U) (Fin.last M, U) = 0 := by
    rw [Matrix.smul_apply, hQ, smul_zero]
  rw [hv] at hmp
  have hd : ∀ᵐ x ∂(Measure.dirac (0 : ℝ)), x = 0 := by
    rw [ae_dirac_eq]; rfl
  have h0 : gaussianReal ((0 : EuclideanSpace ℝ (GK M)) (Fin.last M, U)) (Real.toNNReal 0) = Measure.dirac 0 := by
    simp
  rw [h0] at hmp
  exact hmp.quasiMeasurePreserving.ae hd

/-! ### The DMFT law -/

/-- The trajectory coordinates `(w_0, …, w_M)` of a padded `R`-row. -/
noncomputable def πw : EuclideanSpace ℝ (GK M) →L[ℝ] EuclideanSpace ℝ (Fin (M + 1)) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => WithLp.toLp 2 fun t => x (t, Zh)
      map_add' := fun x y => by ext t; simp
      map_smul' := fun c x => by ext t; simp }

lemma πw_apply (x : EuclideanSpace ℝ (GK M)) (t : Fin (M + 1)) : πw M x t = x (t, Zh) := rfl

lemma norm_πw_le (x : EuclideanSpace ℝ (GK M)) : ‖πw M x‖ ≤ ‖x‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  refine Real.sqrt_le_sqrt ?_
  rw [Fintype.sum_prod_type]
  exact sum_le_sum fun t _ => single_le_sum (f := fun f : Fld => ‖x (t, f)‖ ^ 2) (fun _ _ => sq_nonneg _)
    (mem_univ Zh)

/-- **The DMFT law of a coordinate trajectory**: the law of `eff M w z` with `w ∼ P_R` and `z ∼ N(0, αQ_L)`
independent (`dmft_eq`). -/
noncomputable def dmft : Measure (EuclideanSpace ℝ (Fin (M + 1))) := (D.pop M).limR.map (πw M)

instance dmft_prob : IsProbabilityMeasure (D.dmft M) := by
  unfold dmft
  exact (Measure.isProbabilityMeasure_map_iff (πw M).continuous.measurable.aemeasurable).2 inferInstance

theorem dmft_eq : D.dmft M = (D.PR.prod (multivariateGaussian 0 (D.α • (D.fp M).QL))).map
    fun p : ℝ × EuclideanSpace ℝ (GK M) => WithLp.toLp 2 (D.eff M p.1 p.2) := by
  unfold dmft PopProb.limR lawF
  rw [Measure.map_map (πw M).continuous.measurable
    ((D.pop M).FR.continuous_sol (-((D.pop M).α • (D.pop M).fp.χL))).measurable]
  rfl

/-- The DMFT law has a finite second moment. -/
theorem integrable_sq_dmft : Integrable (fun y => ‖y‖ ^ 2) (D.dmft M) := by
  have := D.pR
  have hi : Integrable (fun y => 1 + ‖y‖ ^ 2) (D.pop M).limR :=
    integrable_sq_lawF (D.famR M) (D.α • (D.fp M).QL) D.PR ((D.fp M).sokR D.α) (D.memR M)
  unfold dmft
  rw [integrable_map_measure (by fun_prop) (πw M).continuous.measurable.aemeasurable]
  have hc : Continuous fun y : EuclideanSpace ℝ (GK M) => ‖πw M y‖ ^ 2 := (πw M).continuous.norm.pow 2
  refine hi.mono' hc.aestronglyMeasurable (ae_of_all _ fun y => ?_)
  rw [Function.comp_apply, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have := pow_le_pow_left₀ (norm_nonneg _) (norm_πw_le M y) 2
  linarith

/-! ### The trajectories on the space `(y, w₀, G)` -/

section Space

variable (ι κ : Type*) [Fintype ι] [Fintype κ]

/-- Labels, starts and Gaussian matrix. -/
abbrev Ωg := ((ι → ℝ) × (κ → ℝ)) × (ι × κ → ℝ)

/-- Their law. -/
noncomputable abbrev Pg : Measure (Ωg ι κ) :=
  ((Measure.pi fun _ : ι => D.PL).prod (Measure.pi fun _ : κ => D.PR)).prod
    (Measure.pi fun _ : ι × κ => gaussianReal 0 1)

instance Pg_prob : IsProbabilityMeasure (D.Pg ι κ) := by
  have := D.pL
  have := D.pR
  infer_instance

variable {ι κ} [DecidableEq ι] [DecidableEq κ]

/-- `X = G/√p`. -/
noncomputable def Xg (ω : Ωg ι κ) (i : ι) (j : κ) : ℝ := (Real.sqrt (Fintype.card κ))⁻¹ * ω.2 (i, j)

/-- **Gradient descent**, `w_{t,j}`. -/
noncomputable def wt (ω : Ωg ι κ) (t : ℕ) (j : κ) : ℝ := (D.at_ ω.1.1 ω.1.2).traj (Xg ω) t j

/-- The trajectory `(w_{0,j}, …, w_{M,j})`. -/
noncomputable def tv (ω : Ωg ι κ) (j : κ) : EuclideanSpace ℝ (Fin (M + 1)) := WithLp.toLp 2 fun t => D.wt ω t.val j

@[simp] lemma wt_zero (ω : Ωg ι κ) (j : κ) : D.wt ω 0 j = ω.1.2 j := rfl

/-- **The gradient descent recursion** `w_{t+1} = w_t - ηr'(w_t) - ηXᵀℓ'(Xw_t; y)`. -/
lemma wt_succ (ω : Ωg ι κ) (t : ℕ) (j : κ) : D.wt ω (t + 1) j = D.wt ω t j - D.G.η * D.G.rp (D.wt ω t j) -
    D.G.η * ∑ i, Xg ω i j * D.G.lp (ω.1.1 i) (∑ k, Xg ω i k * D.wt ω t k) := rfl

lemma continuous_Xg (i : ι) (j : κ) : Continuous fun ω : Ωg ι κ => Xg ω i j :=
  continuous_const.mul ((continuous_apply (i, j)).comp continuous_snd)

lemma continuous_wt (t : ℕ) (j : κ) : Continuous fun ω : Ωg ι κ => D.wt ω t j := by
  induction t generalizing j with
  | zero => exact (continuous_apply j).comp (continuous_snd.comp continuous_fst)
  | succ t ih =>
    simp_rw [wt_succ]
    have hl : ∀ i, Continuous fun ω : Ωg ι κ => D.G.lp (ω.1.1 i) (∑ k, Xg ω i k * D.wt ω t k) := fun i =>
      Continuous.comp (g := fun q : ℝ × ℝ => D.G.lp q.1 q.2)
        (f := fun ω : Ωg ι κ => (ω.1.1 i, ∑ k, Xg ω i k * D.wt ω t k)) D.hl0
        (((continuous_apply i).comp (continuous_fst.comp continuous_fst)).prodMk
          (continuous_finsetSum _ fun k _ => (continuous_Xg i k).mul (ih k)))
    exact ((ih j).sub (continuous_const.mul (D.G.hrp.continuous.comp (ih j)))).sub
      (continuous_const.mul (continuous_finsetSum _ fun i _ => (continuous_Xg i j).mul (hl i)))

lemma continuous_tv (j : κ) : Continuous fun ω : Ωg ι κ => D.tv M ω j :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi fun t => D.continuous_wt t.val j)

/-- Forgetting the sources. -/
noncomputable def Tg (q : ((ι → ℝ) × (κ → ℝ)) × (Fin (NC ι κ (GK M) + 1) → ℝ)) : Ωg ι κ :=
  (q.1, fun ij => q.2 (eC.symm (Sum.inl ij)))

lemma mp_Tg : MeasurePreserving (Tg M) ((D.pop M).PJ ι κ) (D.Pg ι κ) := by
  have := D.pL
  have := D.pR
  have h2 := BENRow.mp_comp (e := fun ij : ι × κ => (eC (ι := ι) (κ := κ) (K := GK M)).symm (Sum.inl ij))
    (fun a b h => Sum.inl_injective ((eC (ι := ι) (κ := κ) (K := GK M)).symm.injective h))
  exact (MeasurePreserving.id ((Measure.pi fun _ : ι => D.PL).prod (Measure.pi fun _ : κ => D.PR))).prod h2

/-- **The trajectory is the readout of the padded `R`-row.** -/
lemma tv_Tg (q : ((ι → ℝ) × (κ → ℝ)) × (Fin (NC ι κ (GK M) + 1) → ℝ)) (j : κ) :
    D.tv M (Tg M q) j = πw M ((D.pop M).rows q (Sum.inr j)) := by
  ext t
  rw [πw_apply]
  exact (D.w_path M q.1.1 q.1.2 q.2 t j).symm

/-- **The coordinates are exchangeable.** -/
theorem exch_tv : W2.Exch (D.Pg ι κ) fun ω (j : κ) => D.tv M ω j := fun σ => by
  have hm : Measurable fun ω : Ωg ι κ => fun j => D.tv M ω j :=
    measurable_pi_iff.2 fun j => (D.continuous_tv M j).measurable
  have hmσ : Measurable fun ω : Ωg ι κ => (fun j => D.tv M ω j) ∘ σ :=
    measurable_pi_iff.2 fun j => (D.continuous_tv M (σ j)).measurable
  have h := W2.exch_comp (measurable_pi_iff.2 fun j => ((D.pop M).continuous_rows (Sum.inr j)).measurable)
    ((D.pop M).exchR (ι := ι) (κ := κ)) (πw M).continuous.measurable σ
  rw [← (D.mp_Tg M).map_eq, Measure.map_map hmσ (D.mp_Tg M).measurable,
    Measure.map_map hm (D.mp_Tg M).measurable]
  have e : (fun ω : Ωg ι κ => fun j => D.tv M ω j) ∘ Tg M =
      fun q => πw M ∘ fun j : κ => (D.pop M).rows q (Sum.inr j) := funext fun q => funext fun j => D.tv_Tg M q j
  have e' : (fun ω : Ωg ι κ => (fun j => D.tv M ω j) ∘ σ) ∘ Tg M =
      fun q => (πw M ∘ fun j : κ => (D.pop M).rows q (Sum.inr j)) ∘ σ :=
    funext fun q => funext fun j => D.tv_Tg M q (σ j)
  rw [e, e']
  exact h

end Space

/-! ### The limit -/

section Limit

variable {ι κ : ℕ → Type*} [∀ n, Fintype (ι n)] [∀ n, Fintype (κ n)]
  [∀ n, DecidableEq (ι n)] [∀ n, DecidableEq (κ n)] [∀ n, Nonempty (ι n)] [∀ n, Nonempty (κ n)]

/-- The sizes: `n = αp → ∞`. -/
structure Grow (ι κ : ℕ → Type*) [∀ n, Fintype (ι n)] [∀ n, Fintype (κ n)] : Prop where
  hα : 0 < D.α
  hnp : ∀ n, (Fintype.card (ι n) : ℝ) = D.α * Fintype.card (κ n)
  hn : Tendsto (fun n => (Fintype.card (ι n) : ℝ)) atTop atTop

variable {D}

lemma Grow.sizes (Z : D.Grow ι κ) {M : ℕ} (hM : 0 < M) : (D.pop M).Sizes ι κ where
  hα := Z.hα
  hnp := Z.hnp
  hn := Z.hn
  hA := ⟨_, mem_U ⟨0, hM⟩⟩
  mL := D.memL M
  mR := D.memR M

variable {M}

/-- Test functions on the two spaces. -/
lemma conv_transfer (f : EuclideanSpace ℝ (Fin (M + 1)) → ℝ) (hf : Measurable f)
    (h : W2.ConvP (fun n => (D.pop M).PJ (ι n) (κ n))
      (fun n q => empM fun j : κ n => (D.pop M).rows q (Sum.inr j)) (D.pop M).limR fun x => f (πw M x)) :
    W2.ConvP (fun n => D.Pg (ι n) (κ n)) (fun n ω => empM fun j : κ n => D.tv M ω j) (D.dmft M) f := by
  intro t ht
  refine (h t ht).congr fun n => ?_
  have hm : MeasurableSet {ω : Ωg (ι n) (κ n) | t ≤ |∫ x, f x ∂(empM fun j : κ n => D.tv M ω j) -
      ∫ x, f x ∂(D.dmft M)|} := by
    simp_rw [integral_empM]
    exact measurableSet_le measurable_const
      ((((Finset.measurable_sum _ fun j _ => hf.comp (D.continuous_tv M j).measurable).const_mul _).sub
        measurable_const).abs)
  rw [← (D.mp_Tg M).measure_preimage hm.nullMeasurableSet]
  congr 1
  ext q
  simp only [Set.mem_preimage, Set.mem_setOf_eq, integral_empM, tv_Tg]
  have e : ∫ x, f x ∂(D.dmft M) = ∫ x, f (πw M x) ∂(D.pop M).limR :=
    integral_map (πw M).continuous.measurable.aemeasurable hf.aestronglyMeasurable
  rw [e]

/-- **`thm:nonconvex`: the empirical law of the coordinate trajectories converges to the DMFT law** in probability,
for bounded a.e.-continuous test functions and for continuous test functions of quadratic growth. -/
theorem traj_weak (Z : D.Grow ι κ) (hM : 0 < M) :
    (∀ (f : EuclideanSpace ℝ (Fin (M + 1)) → ℝ) (B : ℝ), Measurable f → (∀ x, |f x| ≤ B) →
      (∀ᵐ x ∂(D.dmft M), ContinuousAt f x) →
      W2.ConvP (fun n => D.Pg (ι n) (κ n)) (fun n ω => empM fun j : κ n => D.tv M ω j) (D.dmft M) f) ∧
    (∀ (f : EuclideanSpace ℝ (Fin (M + 1)) → ℝ) (C : ℝ), Continuous f → 0 ≤ C →
      (∀ x, |f x| ≤ C * (1 + ‖x‖ ^ 2)) →
      W2.ConvP (fun n => D.Pg (ι n) (κ n)) (fun n ω => empM fun j : κ n => D.tv M ω j) (D.dmft M) f) := by
  have hw := PopProb.weakR (Z.sizes hM)
  refine ⟨fun f B hf hB hc => ?_, fun f C hf hC hb => ?_⟩
  · refine conv_transfer f hf (hw.2.2.1 _ B (hf.comp (πw M).continuous.measurable) (fun x => hB _) ?_)
    have h := ae_of_ae_map (πw M).continuous.measurable.aemeasurable hc
    filter_upwards [h] with x hx
    exact ContinuousAt.comp hx (πw M).continuous.continuousAt
  · refine conv_transfer f hf.measurable (hw.2.2.2 _ C (hf.comp (πw M).continuous) hC fun x => ?_)
    have h := pow_le_pow_left₀ (norm_nonneg _) (norm_πw_le M x) 2
    exact (hb _).trans (mul_le_mul_of_nonneg_left (by linarith) hC)

/-- **`thm:nonconvex`: the empirical law of `(w_{0,j}, …, w_{M,j})` converges in `W₂` to the DMFT law**, in
probability. -/
theorem traj_w2 (Z : D.Grow ι κ) (hM : 0 < M) : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => D.Pg (ι n) (κ n)
    {ω | ENNReal.ofReal ε ≤ W2.W2sq (empM fun j : κ n => D.tv M ω j) (D.dmft M)}) atTop (𝓝 0) :=
  W2.w2_of_convP (fun n ω => empM_prob _) (fun n ω => integrable_empM _ _) (D.integrable_sq_dmft M)
    fun f hf hb => (traj_weak Z hM).2 f 1 hf zero_le_one fun x => by rw [one_mul]; exact hb x

/-- **`thm:nonconvex`: propagation of chaos.** The joint law of the trajectories of `m` fixed coordinates converges
weakly to the `m`-fold product of the DMFT law. -/
theorem traj_chaos (Z : D.Grow ι κ) (hM : 0 < M) {m : ℕ} (e : ∀ n, Fin m → κ n)
    (he : ∀ n, Function.Injective (e n)) :
    Tendsto (fun n => W2.tupPM (D.Pg (ι n) (κ n)) (fun ω j => D.tv M ω (e n j))) atTop
      (𝓝 (W2.piPM (D.dmft M) m)) := by
  have hP : ∀ n, IsProbabilityMeasure (D.Pg (ι n) (κ n)) := fun n => D.Pg_prob (ι n) (κ n)
  have hm : ∀ n (j : κ n), Measurable fun ω : Ωg (ι n) (κ n) => D.tv M ω j := fun n j =>
    (D.continuous_tv M j).measurable
  have hex : ∀ n, W2.Exch (D.Pg (ι n) (κ n)) fun ω (j : κ n) => D.tv M ω j := fun n => D.exch_tv M
  have hw : ∀ (g : EuclideanSpace ℝ (Fin (M + 1)) → ℝ) (B : ℝ), Continuous g → (∀ x, |g x| ≤ B) →
      W2.ConvP (fun n => D.Pg (ι n) (κ n)) (fun n ω => empM fun j : κ n => D.tv M ω j) (D.dmft M) g :=
    fun g B hg hB => (traj_weak Z hM).1 g B hg.measurable hB (ae_of_all _ fun x => hg.continuousAt)
  exact PopProb.chaos_aux hP _ hm hex (Z.sizes hM).hp hw e he

end Limit

end GDPop

end FrozenCGMT.MSR
