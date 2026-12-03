/-
**SGD with rank-one masks: the DMFT process and the limits of the trajectories** (`thm:sgd`(ii)–(iii)).

* `SGDPop.effL`, `SGDPop.effR`: the effective processes. `eff_z`, `eff_u`, `eff_g`, `eff_v`, `eff_w0`, `eff_w`, `eff_P`: **they
  solve the masked DMFT recursion**. `noise_off`: there is no noise on the uncoupled columns.
* `SGDPop.trv`: `(c_{0..M-1,j}, w_{0..M,j})` for the SGD trajectory `eq:sgd`, on the space of the row inputs and `G`, with
  `X = G/√p`. `SGDPop.dmft`: its limit law, the law of `(c, w)` in the DMFT process.
* **`SGDPop.traj_weak`, `traj_w2`**: convergence of the empirical law, for any law of the row inputs with
  `PopProb.Inputs`. **`traj_chaos`**: propagation of chaos, if the inputs are exchangeable over `j`.
-/
import FrozenCGMT.MSR.SGD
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

/-- **The equation of a row problem at a dual column.** -/
lemma RowFam.sol_eqn {Ξ K τ : Type*} [Fintype K] [Fintype τ] [DecidableEq K] [TopologicalSpace Ξ] {Y : Lay K}
    (F : RowFam Ξ Y τ) {S : Matrix K K ℝ} (hS : SOk Y S) (ξ : Ξ) (z : EuclideanSpace ℝ K) {a : K}
    (ha : Y.prim a = false) :
    z a + ((F.R ξ).B (F.sol ξ S z) a + (F.R ξ).c a +
      ∑ t, if a = (F.R ξ).d t then (F.R ξ).φ t (F.sol ξ S z ((F.R ξ).p t)) else 0) +
      ∑ b, S a b * F.sol ξ S z b = 0 := by
  set y := F.sol ξ S z with hy
  have hp : Y.Pr y = y := F.Pr_sol hS ξ z
  have h : (z - Y.Pr z) + (F.R ξ).gr y + mclm S y = 0 := by
    have h := (F.cdata ξ hS z).gradΩ_X RowFam.θ1
    rw [F.X_data hS, F.grad_data] at h
    simpa [RowFam.θ1] using h
  have hd : ∀ t, y ((F.R ξ).d t) = 0 := fun t => by
    rw [← hp, Lay.Pr_apply]
    simp [(F.ok ξ).hd t]
  have h1 := congrArg (fun x : EuclideanSpace ℝ K => x a) h
  simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.zero_apply, Lay.Pr_apply, ha, mclm_apply] at h1
  rw [RowN.gr_apply' _ hd] at h1
  simpa using h1

/-- A Gaussian vector vanishes where its covariance does. -/
theorem gauss_off {K : Type*} [Fintype K] [DecidableEq K] {Q : Matrix K K ℝ} (hQ : Q.PosSemidef) :
    ∀ᵐ z ∂(multivariateGaussian (0 : EuclideanSpace ℝ K) Q), ∀ a, Q a a = 0 → z a = 0 := by
  rw [ae_all_iff]
  intro a
  by_cases hv : Q a a = 0
  · have hmp := measurePreserving_eval_multivariateGaussian (μ := (0 : EuclideanSpace ℝ K)) hQ (i := a)
    rw [hv] at hmp
    have hd : ∀ᵐ x ∂(Measure.dirac (0 : ℝ)), x = 0 := by
      rw [ae_dirac_eq]; rfl
    have h0 : gaussianReal ((0 : EuclideanSpace ℝ K) a) (Real.toNNReal 0) = Measure.dirac 0 := by simp
    rw [h0] at hmp
    filter_upwards [hmp.quasiMeasurePreserving.ae hd] with z hz _
    exact hz
  · exact ae_of_all _ fun z h => absurd h hv

namespace SGDPop

variable {M : ℕ} (D : SGDPop M)

/-! ### The effective processes -/

/-- The solution of the `L`-row problem. The input is `x = (y, s)`. -/
noncomputable def effL (x : Inp M) (z : EuclideanSpace ℝ (SK M)) : EuclideanSpace ℝ (SK M) :=
  D.famL.sol x (-D.pop.fp.χR) z

/-- The solution of the `R`-row problem. The input is `x = (w₀, c)`. -/
noncomputable def effR (x : Inp M) (z : EuclideanSpace ℝ (SK M)) : EuclideanSpace ℝ (SK M) :=
  D.famR.sol x (-(D.α • D.pop.fp.χL)) z

/-- **There is no noise on the uncoupled columns.** -/
theorem noise_off :
    (∀ᵐ z ∂(multivariateGaussian (0 : EuclideanSpace ℝ (SK M)) D.pop.fp.QR), ∀ a ∉ (sgdCols M).A, z a = 0) ∧
    ∀ᵐ z ∂(multivariateGaussian (0 : EuclideanSpace ℝ (SK M)) (D.α • D.pop.fp.QL)),
      ∀ a ∉ (sgdCols M).A, z a = 0 := by
  constructor
  · filter_upwards [gauss_off D.pop.fp.psdR] with z hz a ha
    exact hz a (by by_contra h; exact ha (D.pop.fp.sR _ _ h).1)
  · filter_upwards [gauss_off (D.pop.fp.psdL.smul D.hα)] with z hz a ha
    refine hz a ?_
    have : D.pop.fp.QL a a = 0 := by by_contra h; exact ha (D.pop.fp.sL _ _ h).1
    rw [Matrix.smul_apply, this, smul_zero]

lemma effL_eq (x : Inp M) (z : EuclideanSpace ℝ (SK M)) {a : SK M} (ha : (sgdL M).prim a = false) :
    z a + (-D.effL x z (a.1, a.2.pr) + pat x.2 a + ∑ t : Fin M, if a = (t.castSucc, Fs.V) then
      D.G.η / D.b * bv (x.2 t) * D.G.lp x.1 (D.effL x z (t.castSucc, Fs.Z)) else 0) -
      ∑ b, D.pop.fp.χR a b * D.effL x z b = 0 := by
  have h := D.famL.sol_eqn D.pop.fp.sokL x z ha
  have h' := D.rowL_eq x (D.effL x z) a
  rw [← h']
  refine Eq.trans ?_ h
  rw [sub_eq_add_neg, ← sum_neg_distrib]
  congr 1
  exact sum_congr rfl fun b _ => by rw [Matrix.neg_apply, neg_mul]; rfl

lemma effR_eq (x : Inp M) (z : EuclideanSpace ℝ (SK M)) {a : SK M} (ha : (sgdR M).prim a = false) :
    z a + ((sgdR M).ε a * D.effR x z (a.1, a.2.pr) +
      ((if a = (0, Fs.Wh) then -x.1 else 0) - pat x.2 a) + ∑ t : Fin M,
      ((if a = (t.succ, Fs.Wh) then D.G.η * D.G.rp (D.effR x z (t.castSucc, Fs.W)) - D.effR x z (t.castSucc, Fs.W) +
        bv (x.2 t) * D.effR x z (t.castSucc, Fs.V) else 0) +
        if a = (t.castSucc, Fs.Z) then -(bv (x.2 t) * D.effR x z (t.castSucc, Fs.W)) else 0)) -
      ∑ b, D.α * D.pop.fp.χL a b * D.effR x z b = 0 := by
  have h := D.famR.sol_eqn (D.pop.fp.sokR D.α) x z ha
  have h' := D.rowR_eq x (D.effR x z) a
  rw [← h']
  refine Eq.trans ?_ h
  rw [sub_eq_add_neg, ← sum_neg_distrib]
  congr 1
  exact sum_congr rfl fun b _ => by
    rw [Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul, neg_mul]; rfl

section Rec

variable (x : Inp M) {z : EuclideanSpace ℝ (SK M)}

/-- `z_t = γ_t - Σ_{t'<t} χ_R[v_t, ĝ_{t'}] ũ_{t'}`, with `γ ∼ N(0, Q_R)`. -/
theorem eff_z (z : EuclideanSpace ℝ (SK M)) (t : Fin M) : D.effL x z (t.castSucc, Fs.Z) =
    z (t.castSucc, Fs.Zh) - ∑ t' ∈ univ.filter (· < t), D.pop.fp.χR (t.castSucc, Fs.Zh) (t'.castSucc, Fs.U) *
      D.effL x z (t'.castSucc, Fs.U) := by
  have h := D.effL_eq x z (a := (t.castSucc, Fs.Zh)) rfl
  rw [pat_ne _ _ (by decide), sum_eq_zero (s := (univ : Finset (Fin M))) (fun t' _ => if_neg (neF (by decide))),
    sum_colsS (fun b => D.pop.fp.χR (t.castSucc, Fs.Zh) b * D.effL x z b) Fs.U (· < t)
      fun b hb => suppRS D.pop.fp t b (left_ne_zero_of_mul hb)] at h
  simp only [Fs.pr] at h
  linarith

/-- `ũ_t = (η/b) s_t ℓ'(z_t; y)`. -/
theorem eff_u (hz : ∀ a ∉ (sgdCols M).A, z a = 0) (t : Fin M) : D.effL x z (t.castSucc, Fs.U) =
    D.G.η / D.b * bv (x.2 t) * D.G.lp x.1 (D.effL x z (t.castSucc, Fs.Z)) := by
  have hA : ((t.castSucc, Fs.V) : SK M) ∉ (sgdCols M).A := not_mem_A _ (by decide) (by decide)
  have h := D.effL_eq x z (a := (t.castSucc, Fs.V)) rfl
  have hχ : ∀ b, D.pop.fp.χR (t.castSucc, Fs.V) b = 0 := fun b => by
    by_contra hne; exact hA (D.pop.fp.cR _ _ hne).1
  rw [hz _ hA, pat_ne _ _ (by decide), sum_eq_single t (fun t' _ hne => if_neg fun e =>
    hne (Fin.castSucc_injective _ (Prod.ext_iff.1 e).1).symm) (by simp), if_pos rfl] at h
  simp only [Fs.pr, hχ, zero_mul, sum_const_zero] at h
  linarith

/-- `g_t = γ_t - αΣ_{t'≤t} χ_L[ũ_t, ẑ_{t'}] v_{t'}`, with `γ ∼ N(0, αQ_L)`. -/
theorem eff_g (z : EuclideanSpace ℝ (SK M)) (t : Fin M) : D.effR x z (t.castSucc, Fs.V) =
    z (t.castSucc, Fs.U) - D.α * ∑ t' ∈ univ.filter (· ≤ t),
      D.pop.fp.χL (t.castSucc, Fs.U) (t'.castSucc, Fs.Zh) * D.effR x z (t'.castSucc, Fs.Zh) := by
  have h := D.effR_eq x z (a := (t.castSucc, Fs.U)) rfl
  rw [pat_ne _ _ (by decide), if_neg (neF (by decide)),
    sum_eq_zero (s := (univ : Finset (Fin M))) (fun t' _ => by
      rw [if_neg (neF (by decide)), if_neg (neF (by decide)), add_zero]),
    sum_colsS (fun b => D.α * D.pop.fp.χL (t.castSucc, Fs.U) b * D.effR x z b) Fs.Zh (· ≤ t)
      fun b hb => suppLS D.pop.fp t b (right_ne_zero_of_mul (left_ne_zero_of_mul hb))] at h
  have hε : (sgdR M).ε (t.castSucc, Fs.U) = -1 := rfl
  rw [hε] at h
  simp only [Fs.pr] at h
  rw [mul_sum]
  have e : ∀ t' : Fin M, D.α * (D.pop.fp.χL (t.castSucc, Fs.U) (t'.castSucc, Fs.Zh) *
      D.effR x z (t'.castSucc, Fs.Zh)) = D.α * D.pop.fp.χL (t.castSucc, Fs.U) (t'.castSucc, Fs.Zh) *
      D.effR x z (t'.castSucc, Fs.Zh) := fun t' => by ring
  simp_rw [e]
  linarith

lemma offR (hz : ∀ a ∉ (sgdCols M).A, z a = 0) {a : SK M} (hA : a ∉ (sgdCols M).A) :
    z a = 0 ∧ ∑ b, D.α * D.pop.fp.χL a b * D.effR x z b = 0 := by
  refine ⟨hz _ hA, sum_eq_zero fun b _ => ?_⟩
  have : D.pop.fp.χL a b = 0 := by by_contra hne; exact hA (D.pop.fp.cL _ _ hne).1
  rw [this]; ring

/-- `v_t = c_t w_t`. -/
theorem eff_v (hz : ∀ a ∉ (sgdCols M).A, z a = 0) (t : Fin M) : D.effR x z (t.castSucc, Fs.Zh) =
    bv (x.2 t) * D.effR x z (t.castSucc, Fs.W) := by
  have h := D.effR_eq x z (a := (t.castSucc, Fs.Z)) rfl
  obtain ⟨h1, h2⟩ := D.offR x hz (a := (t.castSucc, Fs.Z)) (not_mem_A _ (by decide) (by decide))
  rw [h1, h2, pat_ne _ _ (by decide), if_neg (neF (by decide)), sum_eq_single t (fun t' _ hne => by
      rw [if_neg (neF (by decide)),
        if_neg (fun e => hne (Fin.castSucc_injective _ (Prod.ext_iff.1 e).1).symm), add_zero]) (by simp),
    if_neg (neF (by decide)), if_pos rfl] at h
  have hε : (sgdR M).ε (t.castSucc, Fs.Z) = 1 := rfl
  rw [hε] at h
  simp only [Fs.pr] at h
  linarith

/-- The pattern. -/
theorem eff_P (hz : ∀ a ∉ (sgdCols M).A, z a = 0) (t : Fin M) : D.effR x z (t.castSucc, Fs.P) = bv (x.2 t) := by
  have h := D.effR_eq x z (a := (t.castSucc, Fs.Ph)) rfl
  obtain ⟨h1, h2⟩ := D.offR x hz (a := (t.castSucc, Fs.Ph)) (not_mem_A _ (by decide) (by decide))
  rw [h1, h2, pat_Ph, if_neg (neF (by decide)), sum_eq_zero (s := (univ : Finset (Fin M))) (fun t' _ => by
      rw [if_neg (neF (by decide)), if_neg (neF (by decide)), add_zero])] at h
  have hε : (sgdR M).ε (t.castSucc, Fs.Ph) = 1 := rfl
  rw [hε] at h
  simp only [Fs.pr] at h
  linarith

/-- The start. -/
theorem eff_w0 (hz : ∀ a ∉ (sgdCols M).A, z a = 0) : D.effR x z (0, Fs.W) = x.1 := by
  have h := D.effR_eq x z (a := (0, Fs.Wh)) rfl
  obtain ⟨h1, h2⟩ := D.offR x hz (a := (0, Fs.Wh)) (not_mem_A _ (by decide) (by decide))
  rw [h1, h2, pat_ne _ _ (by decide), if_pos rfl, sum_eq_zero (s := (univ : Finset (Fin M))) (fun t' _ => by
      rw [if_neg (fun e => absurd (Prod.ext_iff.1 e).1 (Fin.succ_ne_zero t').symm),
        if_neg (neF (by decide)), add_zero])] at h
  have hε : (sgdR M).ε (0, Fs.Wh) = 1 := rfl
  rw [hε] at h
  simp only [Fs.pr] at h
  linarith

/-- **`w_{t+1} = w_t - ηr'(w_t) - c_t g_t`.** -/
theorem eff_w (hz : ∀ a ∉ (sgdCols M).A, z a = 0) (t : Fin M) : D.effR x z (t.succ, Fs.W) =
    D.effR x z (t.castSucc, Fs.W) - D.G.η * D.G.rp (D.effR x z (t.castSucc, Fs.W)) -
      bv (x.2 t) * D.effR x z (t.castSucc, Fs.V) := by
  have h := D.effR_eq x z (a := (t.succ, Fs.Wh)) rfl
  obtain ⟨h1, h2⟩ := D.offR x hz (a := (t.succ, Fs.Wh)) (not_mem_A _ (by decide) (by decide))
  rw [h1, h2, pat_ne _ _ (by decide),
    if_neg (show ((t.succ, Fs.Wh) : SK M) ≠ (0, Fs.Wh) from fun e => Fin.succ_ne_zero t (Prod.ext_iff.1 e).1),
    sum_eq_single t (fun t' _ hne => by
      rw [if_neg (fun e => hne (Fin.succ_injective _ (Prod.ext_iff.1 e).1).symm),
        if_neg (neF (by decide)), add_zero]) (by simp),
    if_pos rfl, if_neg (neF (by decide))] at h
  have hε : (sgdR M).ε (t.succ, Fs.Wh) = 1 := rfl
  rw [hε] at h
  simp only [Fs.pr] at h
  linarith

end Rec

/-! ### The limit law -/

/-- The indices of `(c_0, …, c_{M-1}, w_0, …, w_M)`. -/
abbrev TI (M : ℕ) := Fin M ⊕ Fin (M + 1)

/-- The column of each index. -/
def ti : TI M → SK M
  | Sum.inl t => (t.castSucc, Fs.P)
  | Sum.inr t => (t, Fs.W)

lemma ti_inj : Function.Injective (ti (M := M)) := by
  rintro (t | t) (t' | t') h
  · exact congrArg _ (Fin.castSucc_injective _ (Prod.ext_iff.1 h).1)
  · exact absurd (Prod.ext_iff.1 h).2 (by simp [ti])
  · exact absurd (Prod.ext_iff.1 h).2 (by simp [ti])
  · exact congrArg _ (Prod.ext_iff.1 h).1

/-- The coordinates `(c, w)` of an `R`-row. -/
noncomputable def πs (M : ℕ) : EuclideanSpace ℝ (SK M) →L[ℝ] EuclideanSpace ℝ (TI M) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => WithLp.toLp 2 fun t => x (ti t)
      map_add' := fun x y => by ext t; simp
      map_smul' := fun c x => by ext t; simp }

lemma πs_apply (x : EuclideanSpace ℝ (SK M)) (t : TI M) : πs M x t = x (ti t) := rfl

lemma norm_πs_le (x : EuclideanSpace ℝ (SK M)) : ‖πs M x‖ ≤ ‖x‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  refine Real.sqrt_le_sqrt ?_
  have h : ∑ t : TI M, ‖πs M x t‖ ^ 2 = ∑ a ∈ univ.map ⟨ti, ti_inj⟩, ‖x a‖ ^ 2 := by
    rw [sum_map]; rfl
  rw [h]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _

/-- **The DMFT law of `(c, w_0, …, w_M)`.** -/
noncomputable def dmft : Measure (EuclideanSpace ℝ (TI M)) := D.pop.limR.map (πs M)

instance dmft_prob : IsProbabilityMeasure D.dmft := by
  unfold dmft
  exact (Measure.isProbabilityMeasure_map_iff (πs M).continuous.measurable.aemeasurable).2 inferInstance

/-- It is the law of `(c, w)` for `(w₀, c) ∼ P_R` and an independent `γ ∼ N(0, αQ_L)`. -/
theorem dmft_eq : D.dmft = (D.PR.prod (multivariateGaussian 0 (D.α • D.pop.fp.QL))).map
    fun p : Inp M × EuclideanSpace ℝ (SK M) => πs M (D.effR p.1 p.2) := by
  unfold dmft PopProb.limR lawF
  rw [Measure.map_map (πs M).continuous.measurable
    (D.pop.FR.continuous_sol (-(D.pop.α • D.pop.fp.χL))).measurable]
  rfl

theorem integrable_sq_dmft : Integrable (fun y => ‖y‖ ^ 2) D.dmft := by
  have := D.pR
  have hi : Integrable (fun y => 1 + ‖y‖ ^ 2) D.pop.limR :=
    integrable_sq_lawF D.famR (D.α • D.pop.fp.QL) D.PR (D.pop.fp.sokR D.α) D.memR
  unfold dmft
  rw [integrable_map_measure (by fun_prop) (πs M).continuous.measurable.aemeasurable]
  have hc : Continuous fun y : EuclideanSpace ℝ (SK M) => ‖πs M y‖ ^ 2 := (πs M).continuous.norm.pow 2
  refine hi.mono' hc.aestronglyMeasurable (ae_of_all _ fun y => ?_)
  rw [Function.comp_apply, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have := pow_le_pow_left₀ (norm_nonneg _) (norm_πs_le y) 2
  linarith

/-! ### The trajectories -/

section Space

variable (ι κ : Type*) [Fintype ι] [Fintype κ]

/-- The row inputs `(y_i, s_i)`, `(w_{0,j}, c_j)`, and the Gaussian matrix. -/
abbrev Ωs (M : ℕ) := ((ι → Inp M) × (κ → Inp M)) × (ι × κ → ℝ)

instance oms_inp : OpensMeasurableSpace (Inp M) := inferInstance

instance oms_rows {σ : Type*} [Fintype σ] : OpensMeasurableSpace (σ → Inp M) := Pi.opensMeasurableSpace

instance oms_pair : OpensMeasurableSpace ((ι → Inp M) × (κ → Inp M)) := Prod.opensMeasurableSpace

instance oms_Ωs : OpensMeasurableSpace (Ωs ι κ M) := Prod.opensMeasurableSpace

instance oms_PR {N : ℕ} : OpensMeasurableSpace (((ι → Inp M) × (κ → Inp M)) × (Fin N → ℝ)) :=
  Prod.opensMeasurableSpace

/-- Their law. `G` is independent of the inputs. -/
noncomputable abbrev Ps (R : Measure ((ι → Inp M) × (κ → Inp M))) : Measure (Ωs ι κ M) :=
  R.prod (Measure.pi fun _ : ι × κ => gaussianReal 0 1)

variable {ι κ} [DecidableEq ι] [DecidableEq κ]

/-- `X = G/√p`. -/
noncomputable def Xs (ω : Ωs ι κ M) (i : ι) (j : κ) : ℝ := (Real.sqrt (Fintype.card κ))⁻¹ * ω.2 (i, j)

/-- **The trajectory of SGD.** -/
noncomputable def wt (ω : Ωs ι κ M) (t : ℕ) (j : κ) : ℝ := D.traj ω.1.1 ω.1.2 (Xs ω) t j

/-- **`eq:sgd`**, with the mask `s_t c_tᵀ`. -/
lemma wt_succ (ω : Ωs ι κ M) (t : Fin M) (j : κ) : D.wt ω (t.val + 1) j =
    D.wt ω t.val j - D.G.η * D.G.rp (D.wt ω t.val j) - D.G.η / D.b *
      ∑ i, mask ω.1.1 ω.1.2 t i j * Xs ω i j * D.G.lp (ω.1.1 i).1
        (∑ k, mask ω.1.1 ω.1.2 t i k * Xs ω i k * D.wt ω t.val k) := by
  unfold wt
  rw [traj_succ]
  rfl

@[simp] lemma wt_zero (ω : Ωs ι κ M) (j : κ) : D.wt ω 0 j = (ω.1.2 j).1 := rfl

/-- `(c_{0,j}, …, c_{M-1,j}, w_{0,j}, …, w_{M,j})`. -/
noncomputable def trv (ω : Ωs ι κ M) (j : κ) : EuclideanSpace ℝ (TI M) :=
  WithLp.toLp 2 (Sum.elim (fun t => bv ((ω.1.2 j).2 t)) fun t => D.wt ω t.val j)

lemma continuous_Xs (i : ι) (j : κ) : Continuous fun ω : Ωs ι κ M => Xs ω i j :=
  continuous_const.mul ((continuous_apply (i, j)).comp continuous_snd)

lemma continuous_mask (t : Fin M) (i : ι) (j : κ) : Continuous fun ω : Ωs ι κ M => mask ω.1.1 ω.1.2 t i j := by
  have h1 : Continuous fun ω : Ωs ι κ M => ω.1.1 i := (continuous_apply i).comp (continuous_fst.comp continuous_fst)
  have h2 : Continuous fun ω : Ωs ι κ M => ω.1.2 j := (continuous_apply j).comp (continuous_snd.comp continuous_fst)
  exact ((continuous_bv_snd t).comp h1).mul ((continuous_bv_snd t).comp h2)

lemma continuous_wt (t : ℕ) (j : κ) : Continuous fun ω : Ωs ι κ M => D.wt ω t j := by
  induction t generalizing j with
  | zero => exact continuous_fst.comp ((continuous_apply j).comp (continuous_snd.comp continuous_fst))
  | succ t ih =>
    by_cases ht : t < M
    · have e := fun ω : Ωs ι κ M => D.wt_succ ω ⟨t, ht⟩ j
      simp only at e
      simp_rw [e]
      have hl : ∀ i, Continuous fun ω : Ωs ι κ M => D.G.lp (ω.1.1 i).1
          (∑ k, mask ω.1.1 ω.1.2 ⟨t, ht⟩ i k * Xs ω i k * D.wt ω t k) := fun i =>
        Continuous.comp (g := fun q : ℝ × ℝ => D.G.lp q.1 q.2)
          (f := fun ω : Ωs ι κ M => ((ω.1.1 i).1, ∑ k, mask ω.1.1 ω.1.2 ⟨t, ht⟩ i k * Xs ω i k * D.wt ω t k)) D.hl0
          ((continuous_fst.comp ((continuous_apply i).comp (continuous_fst.comp continuous_fst))).prodMk
            (continuous_finsetSum _ fun k _ => ((continuous_mask _ i k).mul (continuous_Xs i k)).mul (ih k)))
      exact ((ih j).sub (continuous_const.mul (D.G.hrp.continuous.comp (ih j)))).sub
        (continuous_const.mul (continuous_finsetSum _ fun i _ =>
          ((continuous_mask _ i j).mul (continuous_Xs i j)).mul (hl i)))
    · have e : ∀ ω : Ωs ι κ M, D.wt ω (t + 1) j = D.wt ω t j := fun ω => by
        unfold wt
        rw [traj, dif_neg ht]
      simp_rw [e]
      exact ih j

lemma continuous_trv (j : κ) : Continuous fun ω : Ωs ι κ M => D.trv ω j := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun t => ?_)
  rcases t with t | t
  · exact (continuous_bv_snd t).comp ((continuous_apply j).comp (continuous_snd.comp continuous_fst))
  · exact D.continuous_wt t.val j

/-- Forgetting the sources. -/
noncomputable def Ts (q : ((ι → Inp M) × (κ → Inp M)) × (Fin (NC ι κ (SK M) + 1) → ℝ)) : Ωs ι κ M :=
  (q.1, fun ij => q.2 (eC.symm (Sum.inl ij)))

lemma mp_Ts (R : Measure ((ι → Inp M) × (κ → Inp M))) [IsProbabilityMeasure R] :
    MeasurePreserving Ts (R.prod (gaussPi (NC ι κ (SK M) + 1))) (Ps ι κ R) := by
  have h2 := BENRow.mp_comp (e := fun ij : ι × κ => (eC (ι := ι) (κ := κ) (K := SK M)).symm (Sum.inl ij))
    (fun a b h => Sum.inl_injective ((eC (ι := ι) (κ := κ) (K := SK M)).symm.injective h))
  exact (MeasurePreserving.id R).prod h2

/-- **The trajectory is the readout of the padded `R`-row.** -/
lemma trv_Ts (q : ((ι → Inp M) × (κ → Inp M)) × (Fin (NC ι κ (SK M) + 1) → ℝ)) (j : κ) :
    D.trv (Ts q) j = πs M (D.pop.rows q (Sum.inr j)) := by
  ext t
  rw [πs_apply]
  rcases t with t | t
  · exact (D.p_path D.pop.fp q.1.1 q.1.2 q.2 t j).symm
  · exact (D.w_path D.pop.fp q.1.1 q.1.2 q.2 t j).symm

end Space

/-! ### The limits -/

section Limit

variable {ι κ : ℕ → Type*} [∀ n, Fintype (ι n)] [∀ n, Fintype (κ n)]
  [∀ n, DecidableEq (ι n)] [∀ n, DecidableEq (κ n)] [∀ n, Nonempty (ι n)] [∀ n, Nonempty (κ n)]

/-- The sizes: `n = αp → ∞`. -/
structure Grow (α : ℝ) (ι κ : ℕ → Type*) [∀ n, Fintype (ι n)] [∀ n, Fintype (κ n)] : Prop where
  hα : 0 < α
  hnp : ∀ n, (Fintype.card (ι n) : ℝ) = α * Fintype.card (κ n)
  hn : Tendsto (fun n => (Fintype.card (ι n) : ℝ)) atTop atTop

variable {D}

lemma Grow.sizes (Z : Grow D.α ι κ) (hM : 0 < M) : D.pop.Sizes ι κ where
  hα := Z.hα
  hnp := Z.hnp
  hn := Z.hn
  hA := ⟨_, memS_U ⟨0, hM⟩⟩
  mL := D.memL
  mR := D.memR

variable {R : ∀ n, Measure ((ι n → Inp M) × (κ n → Inp M))} [∀ n, IsProbabilityMeasure (R n)]

lemma conv_transfer (f : EuclideanSpace ℝ (TI M) → ℝ) (hf : Measurable f)
    (h : W2.ConvP (PopProb.PR' (K := SK M) R)
      (fun n q => empM fun j : κ n => D.pop.rows q (Sum.inr j)) D.pop.limR fun x => f (πs M x)) :
    W2.ConvP (fun n => Ps (ι n) (κ n) (R n)) (fun n ω => empM fun j : κ n => D.trv ω j) D.dmft f := by
  intro t ht
  refine (h t ht).congr fun n => ?_
  have hm : MeasurableSet {ω : Ωs (ι n) (κ n) M | t ≤ |∫ x, f x ∂(empM fun j : κ n => D.trv ω j) -
      ∫ x, f x ∂D.dmft|} := by
    simp_rw [integral_empM]
    exact measurableSet_le measurable_const
      ((((Finset.measurable_sum _ fun j _ => hf.comp (D.continuous_trv j).measurable).const_mul _).sub
        measurable_const).abs)
  rw [← (mp_Ts (R n)).measure_preimage hm.nullMeasurableSet]
  congr 1
  ext q
  simp only [Set.mem_preimage, Set.mem_setOf_eq, integral_empM, trv_Ts]
  have e : ∫ x, f x ∂D.dmft = ∫ x, f (πs M x) ∂D.pop.limR :=
    integral_map (πs M).continuous.measurable.aemeasurable hf.aestronglyMeasurable
  rw [e]

/-- **The empirical law of `(c_j, w_{0,j}, …, w_{M,j})` converges to the DMFT law** in probability, for bounded
a.e.-continuous test functions and for continuous ones of quadratic growth. -/
theorem traj_weak (Z : Grow D.α ι κ) (hM : 0 < M) (I : D.pop.Inputs R) :
    (∀ (f : EuclideanSpace ℝ (TI M) → ℝ) (B : ℝ), Measurable f → (∀ x, |f x| ≤ B) →
      (∀ᵐ x ∂D.dmft, ContinuousAt f x) →
      W2.ConvP (fun n => Ps (ι n) (κ n) (R n)) (fun n ω => empM fun j : κ n => D.trv ω j) D.dmft f) ∧
    (∀ (f : EuclideanSpace ℝ (TI M) → ℝ) (C : ℝ), Continuous f → 0 ≤ C → (∀ x, |f x| ≤ C * (1 + ‖x‖ ^ 2)) →
      W2.ConvP (fun n => Ps (ι n) (κ n) (R n)) (fun n ω => empM fun j : κ n => D.trv ω j) D.dmft f) := by
  have hw := PopProb.weakR' (Z.sizes hM) I
  refine ⟨fun f B hf hB hc => ?_, fun f C hf hC hb => ?_⟩
  · refine conv_transfer f hf (hw.2.2.1 _ B (hf.comp (πs M).continuous.measurable) (fun x => hB _) ?_)
    have h := ae_of_ae_map (πs M).continuous.measurable.aemeasurable hc
    filter_upwards [h] with x hx
    exact ContinuousAt.comp hx (πs M).continuous.continuousAt
  · refine conv_transfer f hf.measurable (hw.2.2.2 _ C (hf.comp (πs M).continuous) hC fun x => ?_)
    have h := pow_le_pow_left₀ (norm_nonneg _) (norm_πs_le x) 2
    exact (hb _).trans (mul_le_mul_of_nonneg_left (by linarith) hC)

/-- **`thm:sgd`: the empirical law of `(c_j, w_{0,j}, …, w_{M,j})` converges in `W₂` to the DMFT law**, in
probability. -/
theorem traj_w2 (Z : Grow D.α ι κ) (hM : 0 < M) (I : D.pop.Inputs R) : ∀ ε : ℝ, 0 < ε →
    Tendsto (fun n => Ps (ι n) (κ n) (R n)
      {ω | ENNReal.ofReal ε ≤ W2.W2sq (empM fun j : κ n => D.trv ω j) D.dmft}) atTop (𝓝 0) :=
  W2.w2_of_convP (fun n ω => empM_prob _) (fun n ω => integrable_empM _ _) D.integrable_sq_dmft
    fun f hf hb => (traj_weak Z hM I).2 f 1 hf zero_le_one fun x => by rw [one_mul]; exact hb x

/-- If the inputs are exchangeable over `j`, so are the trajectories. -/
theorem exch_trv (I : D.pop.Inputs R) (hR : PopProb.InvR R) (n : ℕ) :
    W2.Exch (Ps (ι n) (κ n) (R n)) fun ω (j : κ n) => D.trv ω j := fun σ => by
  have hm : Measurable fun ω : Ωs (ι n) (κ n) M => fun j => D.trv ω j :=
    measurable_pi_iff.2 fun j => (D.continuous_trv j).measurable
  have hmσ : Measurable fun ω : Ωs (ι n) (κ n) M => (fun j => D.trv ω j) ∘ σ :=
    measurable_pi_iff.2 fun j => (D.continuous_trv (σ j)).measurable
  have h := W2.exch_comp (measurable_pi_iff.2 fun j => (D.pop.continuous_rows (Sum.inr j)).measurable)
    (PopProb.exchR' I hR n) (πs M).continuous.measurable σ
  rw [← (mp_Ts (R n)).map_eq, Measure.map_map hmσ (mp_Ts (R n)).measurable,
    Measure.map_map hm (mp_Ts (R n)).measurable]
  have e : (fun ω : Ωs (ι n) (κ n) M => fun j => D.trv ω j) ∘ Ts =
      fun q => πs M ∘ fun j : κ n => D.pop.rows q (Sum.inr j) := funext fun q => funext fun j => D.trv_Ts q j
  have e' : (fun ω : Ωs (ι n) (κ n) M => (fun j => D.trv ω j) ∘ σ) ∘ Ts =
      fun q => (πs M ∘ fun j : κ n => D.pop.rows q (Sum.inr j)) ∘ σ :=
    funext fun q => funext fun j => D.trv_Ts q (σ j)
  rw [e, e']
  exact h

/-- **`thm:sgd`: propagation of chaos**, if the inputs are exchangeable over `j`. -/
theorem traj_chaos (Z : Grow D.α ι κ) (hM : 0 < M) (I : D.pop.Inputs R) (hR : PopProb.InvR R) {m : ℕ}
    (e : ∀ n, Fin m → κ n) (he : ∀ n, Function.Injective (e n)) :
    Tendsto (fun n => W2.tupPM (Ps (ι n) (κ n) (R n)) (fun ω j => D.trv ω (e n j))) atTop
      (𝓝 (W2.piPM D.dmft m)) := by
  have hP : ∀ n, IsProbabilityMeasure (Ps (ι n) (κ n) (R n)) := fun n => inferInstance
  have hm : ∀ n (j : κ n), Measurable fun ω : Ωs (ι n) (κ n) M => D.trv ω j := fun n j =>
    (D.continuous_trv j).measurable
  have hex : ∀ n, W2.Exch (Ps (ι n) (κ n) (R n)) fun ω (j : κ n) => D.trv ω j := fun n => exch_trv I hR n
  have hw : ∀ (g : EuclideanSpace ℝ (TI M) → ℝ) (B : ℝ), Continuous g → (∀ x, |g x| ≤ B) →
      W2.ConvP (fun n => Ps (ι n) (κ n) (R n)) (fun n ω => empM fun j : κ n => D.trv ω j) D.dmft g :=
    fun g B hg hB => (traj_weak Z hM I).1 g B hg.measurable hB (ae_of_all _ fun x => hg.continuousAt)
  exact PopProb.chaos_aux hP _ hm hex (Z.sizes hM).hp hw e he

end Limit

end SGDPop

end FrozenCGMT.MSR
