/-
**Constants that are uniform in the masks** (`thm:sgd`(ii)–(iii)).

By `MaskPop.sz_bdd` the fixed points are bounded, uniformly in the laws of the patterns. So are all the constants.

* `MaskPop.unif`: `B_L, B_R, V_L, V_R, K ≤ C` for all `(πL, πR)`.
* **`MaskPop.fp_lipschitz`**: the fixed point is Lipschitz in `(πL, πR)` in total variation.
* **`MaskPop.masks_order`**: for all masks, all order parameters of the path, and the correlations of `c_t ⊙ w_t` for the SGD
  trajectory, are within `C(1 + d)n^{-1/2}` of the fixed point for the empirical patterns, with probability at least
  `1 - C/d²` over `(y, w₀)`. `C` does not depend on the masks or on `n`.
-/
import FrozenCGMT.MSR.MaskLip

open Matrix Finset RealInnerProductSpace FrozenCGMT.Gauss MeasureTheory WithLp ProbabilityTheory Filter Topology

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 400000

namespace FrozenCGMT.MSR

open FrozenCGMT.Bridge
open FrozenCGMT.Est (Consts fro froSq)

variable {M : ℕ}

/-! ### Bounds by the entries -/

section Entries

variable {K : Type*} [Fintype K] [DecidableEq K]

/-- The sum of the absolute values of the entries. -/
def e1 (A : Matrix K K ℝ) : ℝ := ∑ a, ∑ b, |A a b|

lemma e1_nonneg (A : Matrix K K ℝ) : 0 ≤ e1 A := sum_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _

lemma e1_le {A : Matrix K K ℝ} {R : ℝ} (h : ∀ a b, |A a b| ≤ R) : e1 A ≤ (Fintype.card K : ℝ) ^ 2 * R := by
  refine (sum_le_sum fun a _ => sum_le_sum fun b _ => h a b).trans (le_of_eq ?_)
  simp only [sum_const, card_univ, nsmul_eq_mul]
  ring

lemma sum_sq_le_sq {σ : Type*} [Fintype σ] (f : σ → ℝ) (hf : ∀ i, 0 ≤ f i) : ∑ i, f i ^ 2 ≤ (∑ i, f i) ^ 2 := by
  rw [sq (∑ i, f i), sum_mul]
  refine sum_le_sum fun i _ => ?_
  rw [sq]
  exact mul_le_mul_of_nonneg_left (single_le_sum (fun j _ => hf j) (mem_univ i)) (hf i)

lemma fro_le_e1 (A : Matrix K K ℝ) : fro A ≤ e1 A := by
  unfold fro
  refine Real.sqrt_le_iff.2 ⟨e1_nonneg A, ?_⟩
  have h := sum_sq_le_sq (fun p : K × K => |A p.1 p.2|) fun _ => abs_nonneg _
  simp only [sq_abs, Fintype.sum_prod_type] at h
  exact h

lemma norm_mclm_le_e1 (A : Matrix K K ℝ) :
    ‖(mclm A : EuclideanSpace ℝ K →L[ℝ] EuclideanSpace ℝ K)‖ ≤ e1 A := by
  refine ContinuousLinearMap.opNorm_le_bound _ (e1_nonneg A) fun x => ?_
  have h1 : ‖(mclm A) x‖ ≤ ∑ a, |(mclm A) x a| := by
    rw [EuclideanSpace.norm_eq]
    refine Real.sqrt_le_iff.2 ⟨sum_nonneg fun _ _ => abs_nonneg _, ?_⟩
    exact sum_sq_le_sq (fun a => ‖(mclm A) x a‖) fun _ => norm_nonneg _
  refine h1.trans ?_
  unfold e1
  rw [sum_mul]
  refine sum_le_sum fun a _ => ?_
  rw [mclm_apply, sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun b _ => ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (PiLp.norm_apply_le x b) (abs_nonneg _)

lemma int_norm_sq {S : Matrix K K ℝ} (hS : S.PosSemidef) :
    ∫ z, ‖z‖ ^ 2 ∂(multivariateGaussian (0 : EuclideanSpace ℝ K) S) ≤ e1 S := by
  have hm : ∀ a : K, MemLp (fun z : EuclideanSpace ℝ K => z a) 2 (multivariateGaussian 0 S) := fun a =>
    (IsGaussian.memLp_two_id (μ := multivariateGaussian (0 : EuclideanSpace ℝ K) S)).mono
      (by fun_prop) (ae_of_all _ fun z => PiLp.norm_apply_le z a)
  have h : ∀ a : K, ∫ z : EuclideanSpace ℝ K, (z a) ^ 2 ∂(multivariateGaussian 0 S) = S a a := fun a => by
    have hmp := measurePreserving_eval_multivariateGaussian (μ := (0 : EuclideanSpace ℝ K)) hS (i := a)
    have h0 : ∫ z : EuclideanSpace ℝ K, z a ∂(multivariateGaussian 0 S) = 0 := by
      have h1 := integral_map (μ := multivariateGaussian (0 : EuclideanSpace ℝ K) S)
        hmp.measurable.aemeasurable (f := fun x : ℝ => x) (by fun_prop)
      rw [hmp.map_eq, integral_id_gaussianReal] at h1
      exact h1.symm
    have hv := variance_eval_multivariateGaussian (μ := (0 : EuclideanSpace ℝ K)) hS a
    rw [variance_of_integral_eq_zero (hm a).aestronglyMeasurable.aemeasurable h0] at hv
    exact hv
  have e : ∀ z : EuclideanSpace ℝ K, ‖z‖ ^ 2 = ∑ a, (z a) ^ 2 := fun z => by
    rw [EuclideanSpace.norm_sq_eq]
    exact sum_congr rfl fun a _ => by rw [Real.norm_eq_abs, sq_abs]
  simp_rw [e]
  rw [integral_finsetSum _ fun a _ => (hm a).integrable_sq]
  refine sum_le_sum fun a _ => ?_
  rw [h a]
  exact (le_abs_self _).trans (single_le_sum (f := fun b => |S a b|) (fun _ _ => abs_nonneg _) (mem_univ a))

end Entries

/-! ### The constants of the good event -/

section Good

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {h : ℝ → ℝ}

lemma Bf_le (hh : MemLp h 2 μ) {f : Inp M → ℝ} {C : ℝ} (hb : ∀ x, |f x| ≤ C * (1 + h x.1)) :
    Bf μ f ≤ Fintype.card (Pat M) * (C * ∫ y, (1 + h y) ∂μ) := by
  have hi : Integrable (fun y => C * (1 + h y)) μ :=
    (((memLp_const (1:ℝ)).add hh).integrable one_le_two).const_mul C
  unfold Bf
  refine (sum_le_sum (g := fun _ => C * ∫ y, (1 + h y) ∂μ) fun q _ => ?_).trans (le_of_eq ?_)
  · rw [← integral_const_mul, ← Real.norm_eq_abs]
    exact norm_integral_le_of_norm_le hi (ae_of_all _ fun y => by rw [Real.norm_eq_abs]; exact hb (y, q))
  · rw [sum_const, card_univ, nsmul_eq_mul]

lemma Vf_le (hh : MemLp h 2 μ) {f : Inp M → ℝ} (hf : Continuous f) {C : ℝ}
    (hb : ∀ x, |f x| ≤ C * (1 + h x.1)) :
    Vf μ f ≤ Fintype.card (Pat M) * (C ^ 2 * ∫ y, (1 + h y) ^ 2 ∂μ) := by
  have hi : Integrable (fun y => C ^ 2 * (1 + h y) ^ 2) μ :=
    (((memLp_const (1:ℝ)).add hh).integrable_sq).const_mul _
  unfold Vf
  refine (sum_le_sum (g := fun _ => C ^ 2 * ∫ y, (1 + h y) ^ 2 ∂μ) fun q _ => ?_).trans (le_of_eq ?_)
  · have hc : Continuous fun y : ℝ => f (y, q) :=
      Continuous.comp (g := f) (f := fun y : ℝ => (y, q)) hf (continuous_id.prodMk continuous_const)
    refine (variance_le_expectation_sq hc.aestronglyMeasurable).trans ?_
    rw [← integral_const_mul]
    refine integral_mono_of_nonneg (ae_of_all _ fun y => sq_nonneg _) hi (ae_of_all _ fun y => ?_)
    have h1 := pow_le_pow_left₀ (abs_nonneg _) (hb (y, q)) 2
    rw [sq_abs, mul_pow] at h1
    exact h1
  · rw [sum_const, card_univ, nsmul_eq_mul]

variable {K τ : Type*} [Fintype K] [Fintype τ] [DecidableEq K] {Y : Lay K} {F : RowFam (Inp M) Y τ}

lemma rE_bd (Sg : Matrix K K ℝ) {Φ : Inp M → EuclideanSpace ℝ K → ℝ} {a b c : ℝ} {ξ : Inp M} (g : ℝ)
    (hb : ∀ z, |Φ ξ z| ≤ a + b * ‖z‖ ^ 2 + c * g) :
    |Bridge.rE Sg Φ ξ| ≤ a + b * ∫ z, ‖z‖ ^ 2 ∂(multivariateGaussian (0 : EuclideanSpace ℝ K) Sg) + c * g := by
  have hg := (integrable_normSq_gauss Sg).const_mul b
  have i1 : Integrable (fun z : EuclideanSpace ℝ K => a + b * ‖z‖ ^ 2) (multivariateGaussian 0 Sg) :=
    (integrable_const a).add hg
  have h1 : |Bridge.rE Sg Φ ξ| ≤ ∫ z, (a + b * ‖z‖ ^ 2 + c * g) ∂(multivariateGaussian 0 Sg) := by
    unfold Bridge.rE
    rw [← Real.norm_eq_abs]
    exact norm_integral_le_of_norm_le (i1.add (integrable_const _))
      (ae_of_all _ fun z => by rw [Real.norm_eq_abs]; exact hb z)
  rw [integral_add i1 (integrable_const _), integral_add (integrable_const a) hg, integral_const_mul] at h1
  simpa using h1

/-- The growth constant of the row averages. -/
def Cg (k t : ℝ) : ℝ := 2 * k ^ 2 * (t + 1) + k + 1

/-- **`B` and `V` depend only on bounds for `‖∇f(0)‖²`, for the response and for the covariance.** -/
theorem BG_VG_le (hh : MemLp h 2 μ) (h0 : ∀ y, 0 ≤ h y) (hg : ∀ x, g0sq F x ≤ h x.1) {Sg T : Matrix K K ℝ}
    (hT : SOk Y T) {k t : ℝ} (hk : F.κr T ≤ k)
    (ht : ∫ z, ‖z‖ ^ 2 ∂(multivariateGaussian (0 : EuclideanSpace ℝ K) Sg) ≤ t) :
    BG F μ Sg T ≤ (2 * (Fintype.card K : ℝ) ^ 2 + 1) *
      (Fintype.card (Pat M) * (Cg k t * ∫ y, (1 + h y) ∂μ)) ∧
    VG F μ Sg T ≤ (2 * (Fintype.card K : ℝ) ^ 2 + 1) *
      (Fintype.card (Pat M) * (Cg k t ^ 2 * ∫ y, (1 + h y) ^ 2 ∂μ)) := by
  have hκ := F.κr_nonneg T
  have hk0 : 0 ≤ k := hκ.trans hk
  have hm0 : 0 ≤ ∫ z, ‖z‖ ^ 2 ∂(multivariateGaussian (0 : EuclideanSpace ℝ K) Sg) :=
    integral_nonneg fun z => by positivity
  have ht0 : 0 ≤ t := hm0.trans ht
  have hκ2 : F.κr T ^ 2 ≤ k ^ 2 := pow_le_pow_left₀ hκ hk 2
  have b1 : ∀ (a b : K) (x : Inp M), |F.yQ Sg T a b x| ≤ Cg k t * (1 + h x.1) := fun a b x => by
    have hz : ∀ z : EuclideanSpace ℝ K, |F.sol x T z a * F.sol x T z b| ≤
        0 + 2 * F.κr T ^ 2 * ‖z‖ ^ 2 + 2 * F.κr T ^ 2 * g0sq F x := fun z => F.abs_mul_le hT x z a b
    have h1 := rE_bd Sg (Φ := fun ξ z => F.sol ξ T z a * F.sol ξ T z b) (a := 0)
      (b := 2 * F.κr T ^ 2) (c := 2 * F.κr T ^ 2) (ξ := x) (g0sq F x) hz
    have hx := h0 x.1
    have hgx := hg x
    have hgn := g0sq_nonneg F x
    have m1 : 2 * F.κr T ^ 2 * ∫ z, ‖z‖ ^ 2 ∂(multivariateGaussian (0 : EuclideanSpace ℝ K) Sg) ≤ 2 * k ^ 2 * t := by
      gcongr
    have m2 : 2 * F.κr T ^ 2 * g0sq F x ≤ 2 * k ^ 2 * h x.1 := by gcongr
    have n1 : 0 ≤ 2 * k ^ 2 * t * h x.1 := by positivity
    have n2 : 0 ≤ k * h x.1 := by positivity
    have n3 : 0 ≤ k ^ 2 := by positivity
    have h2 : |F.yQ Sg T a b x| ≤ _ := h1
    unfold Cg
    nlinarith
  have b2 : ∀ (a b : K) (x : Inp M), |F.yχ Sg T a b x| ≤ Cg k t * (1 + h x.1) := fun a b x => by
    have hz : ∀ z : EuclideanSpace ℝ K, |F.rE x T z a b| ≤ F.κr T + 0 * ‖z‖ ^ 2 + 0 * 0 := fun z => by
      have := F.abs_rE_le hT x z a b
      linarith
    have h1 := rE_bd Sg (Φ := fun ξ z => F.rE ξ T z a b) (a := F.κr T) (b := 0) (c := 0) (ξ := x) 0 hz
    have hx := h0 x.1
    have n1 : 0 ≤ 2 * k ^ 2 * (t + 1) * (1 + h x.1) := by positivity
    have n2 : 0 ≤ k * h x.1 := by positivity
    have h2 : |F.yχ Sg T a b x| ≤ _ := h1
    unfold Cg
    nlinarith
  have b3 : ∀ x : Inp M, |g0sq F x| ≤ Cg k t * (1 + h x.1) := fun x => by
    rw [abs_of_nonneg (g0sq_nonneg F x)]
    have hx := h0 x.1
    have hgx := hg x
    have n1 : 0 ≤ 2 * k ^ 2 * (t + 1) * (1 + h x.1) := by positivity
    have n2 : 0 ≤ k * (1 + h x.1) := by positivity
    unfold Cg
    nlinarith
  constructor
  · set c := Fintype.card (Pat M) * (Cg k t * ∫ y, (1 + h y) ∂μ)
    unfold BG
    refine (add_le_add (sum_le_sum (g := fun _ => c + c) fun ab _ =>
      add_le_add (Bf_le hh (b1 ab.1 ab.2)) (Bf_le hh (b2 ab.1 ab.2))) (Bf_le hh b3)).trans (le_of_eq ?_)
    rw [sum_const, card_univ, Fintype.card_prod, nsmul_eq_mul]
    push_cast
    ring
  · set c := Fintype.card (Pat M) * (Cg k t ^ 2 * ∫ y, (1 + h y) ^ 2 ∂μ)
    have c1 : ∀ a b : K, Continuous (F.yQ Sg T a b) := fun a b => (test_yQ F Sg hT a b).cont
    have c2 : ∀ a b : K, Continuous (F.yχ Sg T a b) := fun a b => (test_yχ F Sg hT a b).cont
    have v1 : ∀ a b : K, Vf μ (F.yQ Sg T a b) ≤ c := fun a b => Vf_le hh (c1 a b) (b1 a b)
    have v2 : ∀ a b : K, Vf μ (F.yχ Sg T a b) ≤ c := fun a b => Vf_le hh (c2 a b) (b2 a b)
    have v3 : Vf μ (g0sq F) ≤ c := Vf_le hh (continuous_g0sq F) b3
    unfold VG
    refine (add_le_add (sum_le_sum (g := fun _ => c + c) fun ab _ =>
      add_le_add (v1 ab.1 ab.2) (v2 ab.1 ab.2)) v3).trans (le_of_eq ?_)
    rw [sum_const, card_univ, Fintype.card_prod, nsmul_eq_mul]
    push_cast
    ring

end Good

/-! ### The rate of the comparison -/

section Rate

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] (K : Type*) [Fintype K] [DecidableEq K]

/-- The rate as a function of `(A₀, G₀, c₀)`. -/
noncomputable def Kf (Q : Consts ι κ) (α : ℝ) (m : ℕ) (q : ℝ × ℝ × ℝ) : ℝ :=
  Kc Q.base K (momC q.1 q.2.1 q.2.2 α (Fintype.card K) m) (momC q.1 q.2.1 q.2.2 α (Fintype.card K) m) (Cvar Q K
    (((4 * Q.α + q.2.1) * Q.φ₁ ^ 2 + (8 * (Fintype.card K : ℝ) ^ 2 * (1 + Q.α) * Q.π₀ ^ 2 +
      (4 * Q.α + q.2.1) * (Q.c₃ ^ 2 * (Fintype.card K : ℝ) ^ 2 * Q.π₀ ^ 2 * (1 + Q.α⁻¹)))) *
      momC q.1 q.2.1 q.2.2 α (Fintype.card K) m))

lemma Kf_bdd (Q : Consts ι κ) (α : ℝ) (m : ℕ) (R : ℝ) :
    ∃ B : ℝ, ∀ a g c : ℝ, 0 ≤ a → a ≤ R → 0 ≤ g → g ≤ R → 0 ≤ c → c ≤ R → Kf K Q α m (a, g, c) ≤ B := by
  have hc : Continuous (Kf K Q α m) := by
    unfold Kf Kc Cvar momC
    fun_prop
  have hK : IsCompact (Set.Icc (0:ℝ) R ×ˢ Set.Icc (0:ℝ) R ×ˢ Set.Icc (0:ℝ) R) :=
    isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  obtain ⟨B, hB⟩ := hK.bddAbove_image hc.continuousOn
  exact ⟨B, fun a g c h1 h2 h3 h4 h5 h6 => hB ⟨(a, g, c), ⟨⟨h1, h2⟩, ⟨h3, h4⟩, ⟨h5, h6⟩⟩, rfl⟩⟩

end Rate

/-! ### Uniform constants -/

namespace MaskPop

variable {D : MaskPop}

section Unif

variable (D) in
/-- The bound on `‖∇f^L(0)‖²`. -/
noncomputable def hL (M : ℕ) (y : ℝ) : ℝ := (3 * M * D.cm * |D.G.lp y 0| + M) ^ 2

variable (D) in
/-- The bound on `‖∇f^R(0)‖²`. -/
noncomputable def hR (M : ℕ) (w : ℝ) : ℝ := (1 * |w| + (M + 3 * M * (D.cm * |D.G.rp 0|))) ^ 2

lemma sq_memLp {μ : Measure ℝ} [IsProbabilityMeasure μ] {h : ℝ → ℝ} (hc : Continuous h)
    (hh : Integrable (fun y => |h y| ^ 4) μ) {a b : ℝ} : MemLp (fun y => (a * |h y| + b) ^ 2) 2 μ := by
  have hcc : Continuous fun y => (a * |h y| + b) ^ 2 := ((continuous_const.mul hc.abs).add continuous_const).pow 2
  refine (memLp_two_iff_integrable_sq hcc.aestronglyMeasurable).2 ?_
  refine ((hh.const_mul (8 * a ^ 4)).add (integrable_const (8 * b ^ 4))).mono' (hcc.pow 2).aestronglyMeasurable
    (ae_of_all _ fun y => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  simp only [Pi.add_apply]
  set x := a * |h y| with hx
  have e : a ^ 4 * |h y| ^ 4 = x ^ 4 := by rw [hx]; ring
  have h1 : (x + b) ^ 2 ≤ 2 * (x ^ 2 + b ^ 2) := by nlinarith [sq_nonneg (x - b)]
  have h2 := pow_le_pow_left₀ (sq_nonneg (x + b)) h1 2
  nlinarith [sq_nonneg (x ^ 2 - b ^ 2)]

lemma hL_mem : MemLp (D.hL M) 2 D.μy := by
  have hc : Continuous fun y => D.G.lp y 0 :=
    Continuous.comp (g := fun q : ℝ × ℝ => D.G.lp q.1 q.2) (f := fun y : ℝ => (y, (0:ℝ))) D.hl0
      (continuous_id.prodMk continuous_const)
  exact sq_memLp hc D.my

lemma hR_mem : MemLp (D.hR M) 2 D.μw := sq_memLp (h := fun w => w) continuous_id D.mw

variable (πL πR : Measure (Pat M)) [IsProbabilityMeasure πL] [IsProbabilityMeasure πR]

lemma g_le_L (x : Inp M) : g0sq (D.sgd πL πR).famL x ≤ D.hL M x.1 :=
  pow_le_pow_left₀ (norm_nonneg _) ((D.sgd πL πR).norm_grL x) 2

lemma g_le_R (x : Inp M) : g0sq (D.sgd πL πR).famR x ≤ D.hR M x.1 :=
  pow_le_pow_left₀ (norm_nonneg _) ((D.sgd πL πR).norm_grR x) 2

variable (D) in
/-- `c_H` of the rows. -/
noncomputable def cH (M : ℕ) : ℝ := 1 + Fintype.card (Fin M × Fin 3) * ((D.cm * D.G.C + 1) * 2)

lemma cH_nonneg : 0 ≤ D.cH M := by
  have := D.G.C_nonneg
  unfold cH cm
  positivity

lemma cH_L : (D.sgd πL πR).famL.cH = D.cH M := rfl
lemma cH_R : (D.sgd πL πR).famR.cH = D.cH M := rfl

lemma A0_eq : (D.sgd πL πR).pop.A0 (D.sgd πL πR).pop.fp = 2 + D.cH M +
    (‖(mclm (D.sgd πL πR).pop.fp.χR : EuclideanSpace ℝ (SK M) →L[ℝ] EuclideanSpace ℝ (SK M))‖ +
    D.α * ‖(mclm (D.sgd πL πR).pop.fp.χL : EuclideanSpace ℝ (SK M) →L[ℝ] EuclideanSpace ℝ (SK M))‖) := by
  unfold PopProb.A0
  rw [C1_eq]
  have h : max (D.sgd πL πR).pop.FL.cB (D.sgd πL πR).pop.FR.cB = 1 := max_self _
  rw [h]
  rfl

lemma int_g_le {K τ : Type*} [Fintype K] [Fintype τ] [DecidableEq K] {Y : Lay K} (F : RowFam (Inp M) Y τ)
    {μ : Measure ℝ} [IsProbabilityMeasure μ] (π : Measure (Pat M)) [IsProbabilityMeasure π] {h : ℝ → ℝ}
    (hh : MemLp h 2 μ) (hg : ∀ x, g0sq F x ≤ h x.1) : ∫ x, g0sq F x ∂(μ.prod π) ≤ ∫ y, h y ∂μ := by
  have h1 : ∫ x : Inp M, h x.1 ∂(μ.prod π) = ∫ y, h y ∂μ := by
    rw [integral_fun_fst]; simp
  rw [← h1]
  exact integral_mono_of_nonneg (ae_of_all _ fun x => g0sq_nonneg F x)
    ((hh.integrable one_le_two).comp_fst π) (ae_of_all _ hg)

variable {ι κ : ℕ → Type*} [∀ n, Fintype (ι n)] [∀ n, Fintype (κ n)]
  [∀ n, DecidableEq (ι n)] [∀ n, DecidableEq (κ n)] [∀ n, Nonempty (ι n)] [∀ n, Nonempty (κ n)]

omit πL πR [IsProbabilityMeasure πL] [IsProbabilityMeasure πR] in
/-- **All the constants are bounded, uniformly in the laws of the patterns.** -/
theorem unif (Z : SGDPop.Grow D.α ι κ) (hM : 0 < M) : ∃ C : ℝ, 1 ≤ C ∧
    ∀ (πL πR : Measure (Pat M)) [IsProbabilityMeasure πL] [IsProbabilityMeasure πR],
      D.bL πL πR ≤ C ∧ D.bR πL πR ≤ C ∧ D.vL πL πR ≤ C ∧ D.vR πL πR ≤ C ∧ kK Z πL πR ≤ C := by
  obtain ⟨R, hR0, hR⟩ := sz_bdd (M := M) Z hM
  have hα := Z.hα
  have hcH := cH_nonneg (D := D) (M := M)
  set S := (Fintype.card (SK M) : ℝ) ^ 2 * R with hS
  have hS0 : 0 ≤ S := by positivity
  set k := (2 + D.cH M + (1 + D.α) * S) ^ (5 * M) with hk
  set t := (1 + D.α) * S with ht
  set IL := ∫ y, D.hL M y ∂D.μy with hIL
  set IR := ∫ w, D.hR M w ∂D.μw with hIR
  set c := Real.sqrt (IL + 1 + D.α⁻¹ * (IR + 1)) with hc
  set R' := 2 + D.cH M + (1 + D.α) * S + c with hR'
  obtain ⟨Bk, hBk⟩ := Kf_bdd (SK M) (Qs M Z 0) D.α (5 * M + 1) R'
  set m := 2 * (Fintype.card (SK M) : ℝ) ^ 2 + 1 with hm
  set C1 := m * (Fintype.card (Pat M) * (Cg k t * ∫ y, (1 + D.hL M y) ∂D.μy)) with hC1
  set C2 := m * (Fintype.card (Pat M) * (Cg k t * ∫ y, (1 + D.hR M y) ∂D.μw)) with hC2
  set C3 := m * (Fintype.card (Pat M) * (Cg k t ^ 2 * ∫ y, (1 + D.hL M y) ^ 2 ∂D.μy)) with hC3
  set C4 := m * (Fintype.card (Pat M) * (Cg k t ^ 2 * ∫ y, (1 + D.hR M y) ^ 2 ∂D.μw)) with hC4
  have hfin : ∀ (πL πR : Measure (Pat M)) [IsProbabilityMeasure πL] [IsProbabilityMeasure πR],
      (D.bL πL πR ≤ C1 ∧ D.vL πL πR ≤ C3) ∧ (D.bR πL πR ≤ C2 ∧ D.vR πL πR ≤ C4) ∧ kK Z πL πR ≤ Bk := by
    intro πL πR _ _
    set V := (D.sgd πL πR).pop.fp with hV
    have q0 : e1 V.QL ≤ S := e1_le fun a b => hR πL πR (0, a, b)
    have q1 : e1 V.QR ≤ S := e1_le fun a b => hR πL πR (1, a, b)
    have q2 : e1 V.χL ≤ S := e1_le fun a b => hR πL πR (2, a, b)
    have q3 : e1 V.χR ≤ S := e1_le fun a b => hR πL πR (3, a, b)
    have n2 := (norm_mclm_le_e1 V.χL).trans q2
    have n3 := (norm_mclm_le_e1 V.χR).trans q3
    have hαS : 0 ≤ D.α * S := by positivity
    have nα : ‖(mclm (-(D.α • V.χL)) : EuclideanSpace ℝ (SK M) →L[ℝ] EuclideanSpace ℝ (SK M))‖ ≤ D.α * S := by
      refine (norm_mclm_le_e1 _).trans ?_
      have e : e1 (-(D.α • V.χL)) = D.α * e1 V.χL := by
        unfold e1
        simp only [Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul, abs_neg, abs_mul, abs_of_pos hα, mul_sum]
      rw [e]
      exact mul_le_mul_of_nonneg_left q2 hα.le
    have nm : ‖(mclm (-V.χR) : EuclideanSpace ℝ (SK M) →L[ℝ] EuclideanSpace ℝ (SK M))‖ ≤ S := by
      refine (norm_mclm_le_e1 _).trans ?_
      have e : e1 (-V.χR) = e1 V.χR := by
        unfold e1
        simp only [Matrix.neg_apply, abs_neg]
      rw [e]
      exact q3
    have kL : (D.sgd πL πR).famL.κr (-V.χR) ≤ k := by
      unfold RowFam.κr
      rw [cH_L]
      refine pow_le_pow_left₀ (by positivity) ?_ _
      rw [add_mul, one_mul]
      linarith
    have kR : (D.sgd πL πR).famR.κr (-(D.α • V.χL)) ≤ k := by
      unfold RowFam.κr
      rw [cH_R]
      refine pow_le_pow_left₀ (by positivity) ?_ _
      rw [add_mul, one_mul]
      linarith
    have tL : ∫ z, ‖z‖ ^ 2 ∂(multivariateGaussian (0 : EuclideanSpace ℝ (SK M)) V.QR) ≤ t :=
      (int_norm_sq V.psdR).trans (by rw [ht, add_mul, one_mul]; linarith)
    have tR : ∫ z, ‖z‖ ^ 2 ∂(multivariateGaussian (0 : EuclideanSpace ℝ (SK M)) (D.α • V.QL)) ≤ t := by
      refine (int_norm_sq (V.psdL.smul hα.le)).trans ?_
      have e : e1 (D.α • V.QL) = D.α * e1 V.QL := by
        unfold e1
        simp only [Matrix.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hα, mul_sum]
      rw [e, ht]
      have := mul_le_mul_of_nonneg_left q0 hα.le
      linarith
    refine ⟨BG_VG_le hL_mem (fun y => sq_nonneg _) (g_le_L πL πR) V.sokL kL tL,
      BG_VG_le hR_mem (fun y => sq_nonneg _) (g_le_R πL πR) (V.sokR D.α) kR tR, ?_⟩
    have hA : 0 ≤ (D.sgd πL πR).pop.A0 V ∧ (D.sgd πL πR).pop.A0 V ≤ R' := by
      have e : (D.sgd πL πR).pop.A0 V = _ := A0_eq πL πR
      rw [e]
      have hc0 : 0 ≤ c := Real.sqrt_nonneg _
      refine ⟨by positivity, ?_⟩
      have h1 := mul_le_mul_of_nonneg_left n2 hα.le
      rw [hR']
      linarith
    have hG : 0 ≤ (D.sgd πL πR).pop.G0 V ∧ (D.sgd πL πR).pop.G0 V ≤ R' := by
      have e : (D.sgd πL πR).pop.G0 V = fro V.QR + D.α * fro V.QL := rfl
      rw [e]
      have hc0 : 0 ≤ c := Real.sqrt_nonneg _
      refine ⟨add_nonneg (Est.fro_nonneg _) (mul_nonneg hα.le (Est.fro_nonneg _)), ?_⟩
      have h1 := mul_le_mul_of_nonneg_left ((fro_le_e1 V.QL).trans q0) hα.le
      have h2 := (fro_le_e1 V.QR).trans q1
      rw [hR']
      linarith
    have hc' : 0 ≤ (D.sgd πL πR).pop.c0 1 ∧ (D.sgd πL πR).pop.c0 1 ≤ R' := by
      refine ⟨Real.sqrt_nonneg _, ?_⟩
      have h1 := int_g_le (D.sgd πL πR).famL πL hL_mem (g_le_L πL πR)
      have h2 := int_g_le (D.sgd πL πR).famR πR hR_mem (g_le_R πL πR)
      have h3 : (D.sgd πL πR).pop.c0 1 ≤ c := by
        refine Real.sqrt_le_sqrt ?_
        have h4 := mul_le_mul_of_nonneg_left h2 (inv_nonneg.2 hα.le)
        have h5 : D.α⁻¹ * ((∫ x, g0sq (D.sgd πL πR).famR x ∂(D.μw.prod πR)) + 1) ≤ D.α⁻¹ * (IR + 1) := by
          rw [mul_add, mul_add]; linarith
        exact add_le_add (add_le_add h1 le_rfl) h5
      have : 0 ≤ (1 + D.α) * S := by positivity
      rw [hR']
      linarith
    exact hBk _ _ _ hA.1 hA.2 hG.1 hG.2 hc'.1 hc'.2
  refine ⟨1 + |C1| + |C2| + |C3| + |C4| + |Bk|, ?_, fun πL πR _ _ => ?_⟩
  · have := abs_nonneg C1; have := abs_nonneg C2; have := abs_nonneg C3; have := abs_nonneg C4
    have := abs_nonneg Bk
    linarith
  · obtain ⟨⟨h1, h3⟩, ⟨h2, h4⟩, h5⟩ := hfin πL πR
    have := abs_nonneg C1; have := abs_nonneg C2; have := abs_nonneg C3; have := abs_nonneg C4
    have := abs_nonneg Bk
    have := le_abs_self C1; have := le_abs_self C2; have := le_abs_self C3; have := le_abs_self C4
    have := le_abs_self Bk
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> linarith

omit πL πR [IsProbabilityMeasure πL] [IsProbabilityMeasure πR] in
/-- **`thm:sgd`(iii): the fixed point is Lipschitz in the laws of the patterns, in total variation.** -/
theorem fp_lipschitz (Z : SGDPop.Grow D.α ι κ) (hM : 0 < M) : ∃ Λ : ℝ, 0 ≤ Λ ∧
    ∀ (πL πR πL' πR' : Measure (Pat M)) [IsProbabilityMeasure πL] [IsProbabilityMeasure πR]
      [IsProbabilityMeasure πL'] [IsProbabilityMeasure πR'] (i : Fin 4 × SK M × SK M),
      |D.fpe πL' πR' i - D.fpe πL πR i| ≤ Λ * (l1 πL' πL + l1 πR' πR) := by
  obtain ⟨R, hR0, hR⟩ := sz_bdd (M := M) Z hM
  obtain ⟨C, hC1, hC⟩ := unif (M := M) Z hM
  have hC0 : 0 ≤ C := zero_le_one.trans hC1
  refine ⟨Real.exp C * C + 2 * R * C, by positivity, fun πL πR πL' πR' _ _ _ _ i => ?_⟩
  obtain ⟨h1, h2, -, -, h5⟩ := hC πL πR
  have l0 : 0 ≤ l1 πL' πL := sum_nonneg fun _ _ => abs_nonneg _
  have l0' : 0 ≤ l1 πR' πR := sum_nonneg fun _ _ => abs_nonneg _
  set l := l1 πL' πL + l1 πR' πR with hl
  have hl0 : 0 ≤ l := add_nonneg l0 l0'
  have hL : D.bL πL πR * l1 πL' πL + D.bR πL πR * l1 πR' πR ≤ C * l := by
    rw [hl, mul_add]
    exact add_le_add (mul_le_mul_of_nonneg_right h1 l0) (mul_le_mul_of_nonneg_right h2 l0')
  have n1 : 0 ≤ Real.exp C * C * l := by positivity
  have n2 : 0 ≤ 2 * R * C * l := by positivity
  rw [add_mul]
  by_cases hs : C * l < 1
  · have h := fp_close πL πR πL' πR' Z hM (hL.trans_lt hs) i
    have h' : Real.exp (kK Z πL πR) * (D.bL πL πR * l1 πL' πL + D.bR πL πR * l1 πR' πR) ≤ Real.exp C * (C * l) :=
      mul_le_mul (Real.exp_le_exp.2 h5) hL
        (add_nonneg (mul_nonneg (BG_nonneg _ _) l0) (mul_nonneg (BG_nonneg _ _) l0')) (Real.exp_pos _).le
    nlinarith
  · have a1 := hR πL πR i
    have a2 := hR πL' πR' i
    have a3 := abs_sub (D.fpe πL' πR' i) (D.fpe πL πR i)
    have a4 : 2 * R * 1 ≤ 2 * R * (C * l) := mul_le_mul_of_nonneg_left (not_lt.1 hs) (by positivity)
    nlinarith

omit πL πR [IsProbabilityMeasure πL] [IsProbabilityMeasure πR] in
/-- **`thm:sgd`(ii), order parameters: rate `n^{-1/2}` with a constant that does not depend on the masks.** The fixed
point is that for the empirical patterns. The good event has probability at least `1 - C/d²` over `(y, w₀)`. On it, all
coupled Gram matrices and responses along the path, and the correlations of `c_t ⊙ w_t` for the SGD trajectory, are within
`C(1 + d)n^{-1/2}` of the fixed point. -/
theorem masks_order (Z : SGDPop.Grow D.α ι κ) (hM : 0 < M) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (n : ℕ) (s : ι n → Pat M) (c : κ n → Pat M) (d : ℝ), 0 < d → d ≤ Real.sqrt (Fintype.card (ι n)) →
    ((Measure.pi fun _ : ι n => D.μy).prod (Measure.pi fun _ : κ n => D.μw))
      {q | ¬ D.GoodM (emp s) (emp c) s c (d / Real.sqrt (Fintype.card (ι n))) q.1 q.2} ≤ ENNReal.ofReal (C / d ^ 2) ∧
    ∀ (y : ι n → ℝ) (w : κ n → ℝ),
      D.GoodM (emp s) (emp c) s c (d / Real.sqrt (Fintype.card (ι n))) y w →
      (∀ t ∈ Set.Icc (0:ℝ) 1, ‖Mask.βC ((D.sgd (emp s) (emp c)).path (D.sgd (emp s) (emp c)).pop.fp
        (fun i => (y i, s i)) fun j => (w j, c j)).coords t‖ ≤
        C * (1 + d) / Real.sqrt (Fintype.card (ι n))) ∧
      ∀ t t' : Fin M, |(∫ g : Fin (NC (ι n) (κ n) (SK M) + 1) → ℝ, (Fintype.card (κ n) : ℝ)⁻¹ * ∑ j,
        (bv (c j t) * (D.sgd (emp s) (emp c)).traj (fun i => (y i, s i)) (fun j => (w j, c j))
          (MProb.Xm g) t.val j) *
        (bv (c j t') * (D.sgd (emp s) (emp c)).traj (fun i => (y i, s i)) (fun j => (w j, c j))
          (MProb.Xm g) t'.val j) ∂(gaussPi (NC (ι n) (κ n) (SK M) + 1))) -
        (D.sgd (emp s) (emp c)).pop.fp.QR (t.castSucc, Fs.Zh) (t'.castSucc, Fs.Zh)| ≤
        C * (1 + d) / Real.sqrt (Fintype.card (ι n)) := by
  obtain ⟨C, hC1, hC⟩ := unif (M := M) Z hM
  have hC0 : 0 ≤ C := zero_le_one.trans hC1
  have hα := Z.hα
  have hE := Real.exp_pos C
  refine ⟨Real.exp C + (1 + D.α) * C, by positivity, fun n s c d hd hdn => ?_⟩
  obtain ⟨-, -, h3, h4, h5⟩ := hC (emp s) (emp c)
  have hn : (0 : ℝ) < Fintype.card (ι n) := by exact_mod_cast Fintype.card_pos
  have hp : (0 : ℝ) < Fintype.card (κ n) := by exact_mod_cast Fintype.card_pos
  have hsq : 0 < Real.sqrt (Fintype.card (ι n)) := Real.sqrt_pos.2 hn
  set r := Real.sqrt (Fintype.card (ι n)) with hr
  have hu : 0 < d / r := by positivity
  have hr2 : r ^ 2 = Fintype.card (ι n) := Real.sq_sqrt hn.le
  constructor
  · refine (D.prob_good (emp s) (emp c) s c hu).trans ?_
    have v1 : 0 ≤ D.vL (emp s) (emp c) := VG_nonneg _ _
    have v2 : 0 ≤ D.vR (emp s) (emp c) := VG_nonneg _ _
    have e1 : D.vL (emp s) (emp c) / (Fintype.card (ι n) * (d / r) ^ 2) = D.vL (emp s) (emp c) / d ^ 2 := by
      rw [div_pow, hr2]; field_simp
    have e2 : D.vR (emp s) (emp c) / (Fintype.card (κ n) * (d / r) ^ 2) =
        D.α * D.vR (emp s) (emp c) / d ^ 2 := by
      rw [div_pow, hr2, Z.hnp n]; field_simp
    have hb : ENNReal.ofReal (D.vL (emp s) (emp c) / (Fintype.card (ι n) * (d / r) ^ 2)) +
        ENNReal.ofReal (D.vR (emp s) (emp c) / (Fintype.card (κ n) * (d / r) ^ 2)) ≤
        ENNReal.ofReal ((Real.exp C + (1 + D.α) * C) / d ^ 2) := by
      rw [e1, e2, ← ENNReal.ofReal_add (by positivity) (by positivity), ← add_div]
      refine ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right ?_ (by positivity))
      have := mul_le_mul_of_nonneg_left h4 hα.le
      linarith
    exact hb
  · intro y w hG
    have hδ : D.δ (emp s) (emp c) s c (d / r) = d / r := by
      unfold δ
      rw [tvd_emp, tvd_emp]
      ring
    have hδ1 : D.δ (emp s) (emp c) s c (d / r) ≤ 1 := by rw [hδ, div_le_one hsq]; exact hdn
    have hQ : (Qs M Z n).s = r := rfl
    have H := D.cs_hyps (emp s) (emp c) Z.hα (Z.hnp n) (PopProb.one_le_card (ι n))
    have hfin : (D.δ (emp s) (emp c) s c (d / r) + (Qs M Z n).s⁻¹) *
        Real.exp ((D.sgd (emp s) (emp c)).pop.Ko (D.sgd (emp s) (emp c)).pop.fp (Qs M Z n) 1) - (Qs M Z n).s⁻¹ ≤
        (Real.exp C + (1 + D.α) * C) * (1 + d) / r := by
      rw [kK_eq, hδ, hQ]
      have m1 : (d / r + r⁻¹) * Real.exp (kK Z (emp s) (emp c)) ≤ (d / r + r⁻¹) * Real.exp C :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 h5) (by positivity)
      have e : (d / r + r⁻¹) * Real.exp C = Real.exp C * (1 + d) / r := by field_simp; ring
      have m2 : Real.exp C * (1 + d) / r ≤ (Real.exp C + (1 + D.α) * C) * (1 + d) / r := by
        gcongr
        have : 0 ≤ (1 + D.α) * C := by positivity
        linarith
      have : 0 ≤ r⁻¹ := by positivity
      linarith
    have h0 : 0 ≤ D.δ (emp s) (emp c) s c (d / r) := by rw [hδ]; positivity
    refine ⟨fun t ht => ?_, fun t t' => ?_⟩
    · exact (D.rate (emp s) (emp c) hM (Q := Qs M Z n) H s c hu.le hδ1 hG t ht).trans hfin
    · exact ((D.sgd (emp s) (emp c)).sgd_corr (Q := Qs M Z n) H hM h0 hδ1 hG.L hG.R t t').trans hfin

end Unif

end MaskPop

end FrozenCGMT.MSR
