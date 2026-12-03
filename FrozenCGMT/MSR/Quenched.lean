/-
**The limits of an MSR action for arbitrary row inputs.**

`MSR/Limit` takes i.i.d. row inputs. The comparison step only uses the row averages of a few continuous functions of the
inputs. So the limits hold for **any law `R_n` of the row inputs `(ξ, ς)`, independent of `X`**, if the empirical averages of
continuous functions `f` with `|f| ≤ C(1 + ‖∇f_ξ(0)‖²)` converge in probability to their means under `P_L`, `P_R`
(`Inputs`). The rows need not be independent or identically distributed, `ξ` and `ς` may depend on each other, and no rate is
asked for. Deterministic masks, sampling without replacement and random reshuffling are covered.

* `fluctδ`: the bound for observables if the row averages are within `δ ≤ 1` of their means.
* **`convL'`, `convR'`, `weakL'`, `weakR'`, `w2L'`, `w2R'`**: convergence of the empirical laws of the rows.
* **`chaosL'`, `chaosR'`**: propagation of chaos, if the law of the inputs is invariant under permutations of the rows.
* `cheb_indep`: Chebyshev's inequality for independent row inputs that need not be identically distributed.
  `avgConv_iid`: i.i.d. row inputs satisfy `AvgConv`.
-/
import FrozenCGMT.MSR.Limit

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
open FrozenCGMT.Est (Emat Pm Consts fro)

variable {K τ : Type*} [Fintype K] [Fintype τ] [DecidableEq K]

local notation "θs" => Frozen.Core.thS

/-! ### The row expectations are continuous -/

section Cont

variable {Ξ : Type*} [TopologicalSpace Ξ] [MeasurableSpace Ξ] [OpensMeasurableSpace Ξ] [SecondCountableTopology Ξ]
variable {Y : Lay K} (F : RowFam Ξ Y τ) (Sg : Matrix K K ℝ)

lemma continuous_g0sq : Continuous (g0sq F) := by
  have h1 := Continuous.comp (g := fun q : Ξ × EuclideanSpace ℝ K => (F.R q.1).gr (Y.Pr q.2))
    (f := fun x : Ξ => (x, (0 : EuclideanSpace ℝ K))) F.cont_gr (continuous_id.prodMk continuous_const)
  have h2 : Continuous fun x : Ξ => (F.R x).gr 0 := by
    have e : ∀ x : Ξ, (F.R x).gr 0 = (F.R x).gr (Y.Pr 0) := fun x => by rw [map_zero]
    simp_rw [e]
    exact h1
  exact h2.norm.pow 2

lemma g0sq_nonneg (ξ : Ξ) : 0 ≤ g0sq F ξ := sq_nonneg _

/-- Continuous functions on the row inputs with the growth of `‖∇f_ξ(0)‖²`. -/
structure Test (f : Ξ → ℝ) : Prop where
  cont : Continuous f
  bd : ∃ C : ℝ, 0 ≤ C ∧ ∀ ξ, |f ξ| ≤ C * (1 + g0sq F ξ)

lemma test_rE {Φ : Ξ → EuclideanSpace ℝ K → ℝ} (hΦ : Continuous fun p : Ξ × EuclideanSpace ℝ K => Φ p.1 p.2)
    {a b c : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c) (h : ∀ ξ z, |Φ ξ z| ≤ a + b * ‖z‖ ^ 2 + c * g0sq F ξ) :
    Test F (Bridge.rE Sg Φ) := by
  have hg := integrable_normSq_gauss Sg
  have hi : ∀ m : ℝ, Integrable (fun z : EuclideanSpace ℝ K => a + b * ‖z‖ ^ 2 + c * m)
      (multivariateGaussian 0 Sg) := fun m =>
    ((integrable_const a).add (hg.const_mul b)).add (integrable_const _)
  refine ⟨continuous_iff_continuousAt.2 fun ξ0 => ?_,
    |a| + b * ∫ z, ‖z‖ ^ 2 ∂(multivariateGaussian 0 Sg) + c, ?_, fun ξ => ?_⟩
  · refine continuousAt_of_dominated (bound := fun z => a + b * ‖z‖ ^ 2 + c * (g0sq F ξ0 + 1))
      (Eventually.of_forall fun ξ => (cont_fix hΦ ξ).aestronglyMeasurable) ?_ (hi _) (ae_of_all _ fun z => ?_)
    · have he : ∀ᶠ ξ in 𝓝 ξ0, g0sq F ξ < g0sq F ξ0 + 1 :=
        (continuous_g0sq F).continuousAt.eventually (gt_mem_nhds (by linarith))
      filter_upwards [he] with ξ hξ
      refine ae_of_all _ fun z => ?_
      rw [Real.norm_eq_abs]
      exact (h ξ z).trans (by linarith [mul_le_mul_of_nonneg_left hξ.le hc])
    · exact (Continuous.comp (g := fun p : Ξ × EuclideanSpace ℝ K => Φ p.1 p.2) (f := fun ξ => (ξ, z)) hΦ
        (continuous_id.prodMk continuous_const)).continuousAt
  · have : 0 ≤ ∫ z, ‖z‖ ^ 2 ∂(multivariateGaussian (0 : EuclideanSpace ℝ K) Sg) :=
      integral_nonneg fun z => by positivity
    positivity
  · have h0 : 0 ≤ ∫ z, ‖z‖ ^ 2 ∂(multivariateGaussian (0 : EuclideanSpace ℝ K) Sg) :=
      integral_nonneg fun z => by positivity
    have h1 : |Bridge.rE Sg Φ ξ| ≤ ∫ z, (a + b * ‖z‖ ^ 2 + c * g0sq F ξ) ∂(multivariateGaussian 0 Sg) := by
      unfold Bridge.rE
      rw [← Real.norm_eq_abs]
      exact norm_integral_le_of_norm_le (hi _) (ae_of_all _ fun z => by rw [Real.norm_eq_abs]; exact h ξ z)
    have i1 : Integrable (fun z : EuclideanSpace ℝ K => a + b * ‖z‖ ^ 2) (multivariateGaussian 0 Sg) :=
      (integrable_const a).add (hg.const_mul b)
    rw [integral_add i1 (integrable_const _), integral_add (integrable_const a) (hg.const_mul b),
      integral_const_mul] at h1
    simp only [integral_const, probReal_univ, one_smul] at h1
    have hgn := g0sq_nonneg F ξ
    have h2 := le_abs_self a
    have m1 : 0 ≤ |a| * g0sq F ξ := by positivity
    have m2 : 0 ≤ b * (∫ z, ‖z‖ ^ 2 ∂(multivariateGaussian (0 : EuclideanSpace ℝ K) Sg)) * g0sq F ξ := by positivity
    nlinarith

variable {T : Matrix K K ℝ}

lemma test_yQ (hT : SOk Y T) (a b : K) : Test F (F.yQ Sg T a b) :=
  test_rE F Sg (F.cont_mul T a b) (a := 0) (b := 2 * F.κr T ^ 2) (c := 2 * F.κr T ^ 2) (by positivity)
    (by positivity) fun ξ z => F.abs_mul_le hT ξ z a b

lemma test_yχ (hT : SOk Y T) (a b : K) : Test F (F.yχ Sg T a b) :=
  test_rE F Sg (F.continuous_rE hT a b) (a := F.κr T) (b := 0) (c := 0) le_rfl le_rfl
    fun ξ z => by simpa using F.abs_rE_le hT ξ z a b

lemma test_barF (hT : SOk Y T) (φ : RowFn K) : Test F (barF F Sg T φ) := by
  have h1 := φ.h₁_nonneg
  have h2 := φ.h₂_nonneg
  exact test_rE F Sg (cont_φsol F T φ) (a := |φ.φ 0| + φ.h₁) (b := (φ.h₁ + φ.h₂) * (2 * F.κr T ^ 2))
    (c := (φ.h₁ + φ.h₂) * (2 * F.κr T ^ 2)) (by positivity) (by positivity) fun ξ z => abs_φsol F hT φ ξ z

lemma test_g0sq : Test F (g0sq F) :=
  ⟨continuous_g0sq F, 1, zero_le_one, fun ξ => by
    rw [abs_of_nonneg (g0sq_nonneg F ξ)]; linarith⟩

/-- **The empirical averages of the row inputs converge in probability.** -/
def AvgConv (P : Measure Ξ) {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] (R : ∀ n, Measure (Ω n))
    {σ : ℕ → Type*} [∀ n, Fintype (σ n)] (x : ∀ n, Ω n → σ n → Ξ) : Prop :=
  ∀ f : Ξ → ℝ, Test F f → ∀ t : ℝ, 0 < t → Tendsto (fun n => R n {w | t ≤ |dev P f (x n w)|}) atTop (𝓝 0)

/-- The bad row inputs have small probability. -/
lemma good_of_avg {P : Measure Ξ} {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {R : ∀ n, Measure (Ω n)}
    {σ : ℕ → Type*} [∀ n, Fintype (σ n)] {x : ∀ n, Ω n → σ n → Ξ} (h : AvgConv F P R x) (hT : SOk Y T)
    {δ : ℝ} (hδ : 0 < δ) : Tendsto (fun n => R n {w | ¬ Good F P Sg T δ (x n w)}) atTop (𝓝 0) := by
  have h1 := (tendsto_finsetSum (univ : Finset (K × K)) fun ab _ =>
    (h _ (test_yQ F Sg hT ab.1 ab.2) δ hδ).add (h _ (test_yχ F Sg hT ab.1 ab.2) δ hδ)).add
      (h _ (test_g0sq F) δ hδ)
  simp only [add_zero, sum_const_zero] at h1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun _ => bot_le) fun n => ?_
  set B := fun f : Ξ → ℝ => {w : Ω n | δ ≤ |dev P f (x n w)|} with hB
  have hsub : {w | ¬ Good F P Sg T δ (x n w)} ⊆
      (⋃ ab : K × K, (B (F.yQ Sg T ab.1 ab.2) ∪ B (F.yχ Sg T ab.1 ab.2))) ∪ B (g0sq F) := by
    intro w hw
    by_contra hno
    simp only [Set.mem_union, Set.mem_iUnion, not_or, not_exists, B, Set.mem_setOf_eq, not_le] at hno
    exact hw ⟨fun a b => (hno.1 (a, b)).1.le, fun a b => (hno.1 (a, b)).2.le, hno.2.le⟩
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans (add_le_add ?_ le_rfl))
  exact (measure_iUnion_fintype_le _ _).trans (sum_le_sum fun ab _ => measure_union_le _ _)

end Cont

/-- **Chebyshev for averages over independent inputs**, with a different function for each row. -/
theorem cheb_indep {σ Ξ : Type*} [Fintype σ] [Nonempty σ] [MeasurableSpace Ξ] (P : Measure Ξ) [IsProbabilityMeasure P]
    {f : σ → Ξ → ℝ} (hf : ∀ i, MemLp (f i) 2 P) {c : ℝ} (hc : 0 < c) :
    (Measure.pi fun _ : σ => P) {ξ | c ≤ |(Fintype.card σ : ℝ)⁻¹ * ∑ i, f i (ξ i) -
      (Fintype.card σ : ℝ)⁻¹ * ∑ i, ∫ x, f i x ∂P|} ≤
      ENNReal.ofReal ((Fintype.card σ : ℝ)⁻¹ * ((Fintype.card σ : ℝ)⁻¹ * ∑ i, variance (f i) P) / c ^ 2) := by
  set μ := Measure.pi fun _ : σ => P
  have mp : ∀ i, MeasurePreserving (Function.eval i) μ P := fun i => measurePreserving_eval _ i
  have hX : ∀ i, MemLp (fun ξ : σ → Ξ => f i (ξ i)) 2 μ := fun i => (hf i).comp_measurePreserving (mp i)
  have hZ : MemLp (fun ξ : σ → Ξ => (Fintype.card σ : ℝ)⁻¹ * ∑ i, f i (ξ i)) 2 μ :=
    (memLp_finsetSum univ fun i _ => hX i).const_mul _
  have hmean : μ[fun ξ : σ → Ξ => (Fintype.card σ : ℝ)⁻¹ * ∑ i, f i (ξ i)] =
      (Fintype.card σ : ℝ)⁻¹ * ∑ i, ∫ x, f i x ∂P := by
    rw [integral_const_mul, integral_finsetSum _ fun i _ => (hX i).integrable one_le_two]
    congr 1
    refine sum_congr rfl fun i _ => ?_
    have h := integral_map (μ := μ) (mp i).measurable.aemeasurable (f := f i)
      (by rw [(mp i).map_eq]; exact (hf i).aestronglyMeasurable)
    rw [(mp i).map_eq] at h
    exact h.symm
  have hind : iIndepFun (fun i (ξ : σ → Ξ) => f i (ξ i)) μ :=
    iIndepFun_pi (X := f) fun i => (hf i).aestronglyMeasurable.aemeasurable
  have hvar : variance (fun ξ : σ → Ξ => (Fintype.card σ : ℝ)⁻¹ * ∑ i, f i (ξ i)) μ =
      (Fintype.card σ : ℝ)⁻¹ * ((Fintype.card σ : ℝ)⁻¹ * ∑ i, variance (f i) P) := by
    rw [variance_const_mul]
    have e : (fun ξ : σ → Ξ => ∑ i, f i (ξ i)) = ∑ i, fun ξ : σ → Ξ => f i (ξ i) := by
      ext ξ; simp [Finset.sum_apply]
    rw [e, IndepFun.variance_sum (fun i _ => hX i) (fun i _ j _ hij => hind.indepFun hij)]
    simp_rw [fun i => (mp i).variance_fun_comp (f := f i) (hf i).aestronglyMeasurable.aemeasurable]
    ring
  have h := meas_ge_le_variance_div_sq hZ hc
  rwa [hmean, hvar] at h

/-- I.i.d. row inputs, as one factor of a product space. -/
theorem avgConv_iid {Ξ : Type*} [TopologicalSpace Ξ] [MeasurableSpace Ξ] [OpensMeasurableSpace Ξ]
    [SecondCountableTopology Ξ] {Y : Lay K} (F : RowFam Ξ Y τ) (P : Measure Ξ) [IsProbabilityMeasure P]
    (h4 : MemLp (g0sq F) 2 P) {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {R : ∀ n, Measure (Ω n)}
    {σ : ℕ → Type*} [∀ n, Fintype (σ n)] [∀ n, Nonempty (σ n)]
    (hn : Tendsto (fun n => (Fintype.card (σ n) : ℝ)) atTop atTop) {x : ∀ n, Ω n → σ n → Ξ}
    (hx : ∀ n, MeasurePreserving (x n) (R n) (Measure.pi fun _ : σ n => P)) : AvgConv F P R x := by
  intro f hf t ht
  obtain ⟨C, hC, hb⟩ := hf.bd
  have hL : MemLp f 2 P := (((memLp_const (1:ℝ)).add h4).const_mul C).mono' hf.cont.aestronglyMeasurable
    (ae_of_all _ fun ξ => by rw [Real.norm_eq_abs]; exact hb ξ)
  have hlim : Tendsto (fun n => ENNReal.ofReal (variance f P / (Fintype.card (σ n) * t ^ 2))) atTop (𝓝 0) := by
    rw [← ENNReal.ofReal_zero]
    exact ENNReal.tendsto_ofReal (tendsto_const_nhds.div_atTop (hn.atTop_mul_const (by positivity)))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ => bot_le) fun n => ?_
  refine le_trans ?_ (lln_cheb (τ := σ n) P hL ht)
  have h1 := Measure.le_map_apply (μ := R n) (hx n).measurable.aemeasurable {ξ : σ n → Ξ | t ≤ |dev P f ξ|}
  rw [(hx n).map_eq] at h1
  exact h1

/-! ### Observables when the row averages are within `δ` of their means -/

variable {ΞL ΞR : Type*} [TopologicalSpace ΞL] [MeasurableSpace ΞL] [OpensMeasurableSpace ΞL]
  [SecondCountableTopology ΞL] [TopologicalSpace ΞR] [MeasurableSpace ΞR] [OpensMeasurableSpace ΞR]
  [SecondCountableTopology ΞR]

namespace PopProb

variable {S : Cols K} (P : PopProb S τ ΞL ΞR) (V : KP S)

section Fluct

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

/-- The part of the transfer constant that does not see the order parameters. -/
noncomputable def KA (Q : Consts ι κ) : ℝ := Est.Frozen.A1 (K := K) (Q := Q.base) * P.Mo V 1

/-- The part of the transfer constant that multiplies the deviation of the order parameters. -/
noncomputable def KB (Q : Consts ι κ) : ℝ :=
  Real.sqrt (P.Mo V 1) * ((Est.Frozen.B1 (Q := Q.base) + Est.Frozen.C1' (K := K) (Q := Q.base)) *
    (Cvar Q K (P.Vb V Q 1) * Real.exp (P.Ko V Q 1)))

lemma KA_congr {ι' κ' : Type*} [Fintype ι'] [Fintype κ'] [DecidableEq ι'] [DecidableEq κ'] {Q : Consts ι κ}
    {Q' : Consts ι' κ'} (h : SameScalars Q Q') : P.KA V Q = P.KA V Q' := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := consts_congr (K := K) (base_congr h)
  simp only [KA, h1, h2, h3, h4, h5, h6]

lemma KB_congr {ι' κ' : Type*} [Fintype ι'] [Fintype κ'] [DecidableEq ι'] [DecidableEq κ'] {Q : Consts ι κ}
    {Q' : Consts ι' κ'} (h : SameScalars Q Q') : P.KB V Q = P.KB V Q' := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := consts_congr (K := K) (base_congr h)
  simp only [KB, h1, h3, h5, P.Vb_congr V h, Cvar_congr h, P.Ko_congr V h]

/-- The fourth moments are bounded on the good events, with `δ ≤ 1`. -/
lemma momδ {Q : Consts ι κ} (H : P.QHyps Q) {ξ : ι → ΞL} {ς : κ → ΞR}
    (hL : |dev P.PL (g0sq P.FL) ξ| ≤ 1) (hR : |dev P.PR (g0sq P.FR) ς| ≤ 1) :
    ∀ s ∈ Set.Icc (0:ℝ) 1, ∫ g, Mask.Wt (P.inst V ξ ς).core (θs s g) ^ 4
      ∂(gaussPi (NC ι κ K + 1)) ≤ P.Mo V 1 := fun s hs => by
  have hr : (Fintype.card ι : ℝ) / (Fintype.card κ : ℝ) = P.α := by rw [← H.hα]; exact np_ratio Q
  have hc0 : 0 ≤ P.c0 1 := Real.sqrt_nonneg _
  have hf0 := P.gf0_le V H.hα ξ ς hL hR
  have hG : Mask.G0C (P.inst V ξ ς).coords = P.G0 V := by
    show fro V.QR + (Fintype.card ι : ℝ) / (Fintype.card κ : ℝ) * fro V.QL = _
    rw [hr]; rfl
  have hAc : (P.inst V ξ ς).Ac ≤ P.A0 V := by
    have h := (P.inst V ξ ς).norm_S0_le
    rw [hr] at h
    have h' : ‖(clm (P.inst V ξ ς).S0m : EuclideanSpace ℝ ((ι ⊕ κ) × K) →L[ℝ] _)‖ ≤
      ‖(mclm V.χR : EuclideanSpace ℝ K →L[ℝ] EuclideanSpace ℝ K)‖ +
      P.α * ‖(mclm V.χL : EuclideanSpace ℝ K →L[ℝ] EuclideanSpace ℝ K)‖ := h
    exact add_le_add_right h' _
  refine ((P.inst V ξ ς).moment Q hc0 hf0 hs).trans ?_
  rw [hG, H.hα]
  exact MProb.momC_mono (zero_le_one.trans (P.inst V ξ ς).one_le_Ac) hAc

/-- **The order parameters, for any `δ ≤ 1`**: `‖β(s)‖ + n^{-1/2} ≤ (δ + n^{-1/2})e^K` on the good events. -/
theorem orderδ {Q : Consts ι κ} (H : P.QHyps Q) (hA : S.A.Nonempty) (hV : P.Φ V = V)
    {ξ : ι → ΞL} {ς : κ → ΞR} {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hL : Good P.FL P.PL V.QR (-V.χR) δ ξ)
    (hR : Good P.FR P.PR (P.α • V.QL) (-(P.α • V.χL)) δ ς) :
    ∀ s ∈ Set.Icc (0:ℝ) 1, ‖Mask.βC (P.inst V ξ ς).coords s‖ + Q.s⁻¹ ≤
      (δ + Q.s⁻¹) * Real.exp (P.Ko V Q 1) := by
  have hr : (Fintype.card ι : ℝ) / (Fintype.card κ : ℝ) = P.α := by rw [← H.hα]; exact np_ratio Q
  have hsi : 0 ≤ Q.s⁻¹ := inv_nonneg.2 Q.s_pos.le
  have hβ := P.beta0_le V ξ ς hr hV hδ0 hL hR
  have hM := P.momδ V H (hL.h0.trans hδ1) (hR.h0.trans hδ1)
  have hM' : ∀ s ∈ Set.Ioo (0:ℝ) 1, ∫ g, Mask.Wt (P.inst V ξ ς).core (θs s g) ^ 4
      ∂(gaussPi (NC ι κ K + 1)) ≤ P.Mo V 1 := fun s hs => hM s (Set.Ioo_subset_Icc_self hs)
  have hB := (P.inst V ξ ς).bhyps H.h3 H.h4 H.hQ
  have hG : Mask.G0C (P.inst V ξ ς).coords = P.G0 V := by
    show fro V.QR + (Fintype.card ι : ℝ) / (Fintype.card κ : ℝ) * fro V.QL = _
    rw [hr]; rfl
  have hK : Mask.KcC (P.inst V ξ ς).coords Q (P.Mo V 1) = P.Ko V Q 1 := by
    unfold Mask.KcC Mask.KΦC Mask.KΨC Ko
    rw [hG]
  have hpos := (Mask.mask_deriv hB hA (P.inst V ξ ς).g4 hM').1
  intro s hs
  have h := Mask.mask_comparison_start hB hA (P.inst V ξ ς).g4 hM' s hs
  rw [hK] at h hpos
  refine h.trans (mul_le_mul (by linarith) (Real.exp_le_exp.2 (mul_le_of_le_one_right hpos.le hs.2))
    (Real.exp_pos _).le (by positivity))

/-- **Observables, for any `δ ≤ 1`.** -/
theorem fluctδ {Q : Consts ι κ} (H : P.QHyps Q) (hA : S.A.Nonempty) (hV : P.Φ V = V)
    {ξ : ι → ΞL} {ς : κ → ΞR} {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hL : Good P.FL P.PL V.QR (-V.χR) δ ξ)
    (hR : Good P.FR P.PR (P.α • V.QL) (-(P.α • V.χL)) δ ς)
    {o : Frozen.Obs (EuclideanSpace ℝ ((ι ⊕ κ) × K))} (O : Mask.OHyps Q o) {c : ℝ}
    (hc : |∫ g, o.Φ ((P.inst V ξ ς).core.X (θs 0 g)) ∂(gaussPi (NC ι κ K + 1)) - c| ≤ δ)
    {t : ℝ} (ht : 0 < t) :
    gaussPi (NC ι κ K + 1) {g | (P.KA V Q + P.KB V Q + t) / Q.s + δ * (1 + P.KB V Q) ≤
      |o.Φ ((P.inst V ξ ς).core.X (θs 1 g)) - c|} ≤ ENNReal.ofReal (P.KFb V Q 1 / t ^ 2) := by
  have hr : (Fintype.card ι : ℝ) / (Fintype.card κ : ℝ) = P.α := by rw [← H.hα]; exact np_ratio Q
  have hs := Q.s_pos
  have hG : Mask.G0C (P.inst V ξ ς).coords = P.G0 V := by
    show fro V.QR + (Fintype.card ι : ℝ) / (Fintype.card κ : ℝ) * fro V.QL = _
    rw [hr]; rfl
  have hM := P.momδ V H (hL.h0.trans hδ1) (hR.h0.trans hδ1)
  have hB := (P.inst V ξ ς).bhyps H.h3 H.h4 H.hQ
  have hO : ∀ s ∈ Set.Ioo (0:ℝ) 1, ‖Mask.βC (P.inst V ξ ς).coords s‖ + Q.s⁻¹ ≤
      ((1 + δ * Q.s) * Real.exp (P.Ko V Q 1)) * Q.s⁻¹ := fun s hs' => by
    refine (P.orderδ V H hA hV hδ0 hδ1 hL hR s (Set.Ioo_subset_Icc_self hs')).trans (le_of_eq ?_)
    field_simp
    ring
  have e1 : Mask.KOC (P.inst V ξ ς).coords Q (P.Mo V 1) ((1 + δ * Q.s) * Real.exp (P.Ko V Q 1)) =
      P.KA V Q + (1 + δ * Q.s) * P.KB V Q := by
    unfold Mask.KOC Mask.KΦC Mask.KΨC KA KB Vb
    rw [hG]
    ring
  have e2 : Mask.KΦC (P.inst V ξ ς).coords Q * P.Mo V 1 = P.KFb V Q 1 := by
    unfold Mask.KΦC KFb
    rw [hG]
  have h := Mask.obsC_fluct hB (P.inst V ξ ς).g4 hM hO O ht
  rw [e1, e2] at h
  refine le_trans (measure_mono fun g hg => ?_) h
  simp only [Set.mem_setOf_eq] at hg ⊢
  have e3 : (P.KA V Q + P.KB V Q + t) / Q.s + δ * (1 + P.KB V Q) =
      (P.KA V Q + (1 + δ * Q.s) * P.KB V Q + t) / Q.s + δ := by
    field_simp
    ring
  rw [e3] at hg
  have h3 := abs_sub_le (o.Φ ((P.inst V ξ ς).core.X (θs 1 g)))
    (∫ g, o.Φ ((P.inst V ξ ς).core.X (θs 0 g)) ∂(gaussPi (NC ι κ K + 1))) c
  linarith

end Fluct

/-! ### Convergence -/

section Seq

variable {ι κ : ℕ → Type*} [∀ n, Fintype (ι n)] [∀ n, Fintype (κ n)]
  [∀ n, DecidableEq (ι n)] [∀ n, DecidableEq (κ n)] [∀ n, Nonempty (ι n)] [∀ n, Nonempty (κ n)]

/-- **The hypothesis on the row inputs**: `R n` is the joint law of `(ξ, ς)`. -/
structure Inputs (R : ∀ n, Measure ((ι n → ΞL) × (κ n → ΞR))) : Prop where
  hL : AvgConv P.FL P.PL R fun n w => w.1
  hR : AvgConv P.FR P.PR R fun n w => w.2

/-- The joint law of the row inputs and the Gaussian variables. -/
noncomputable abbrev PR' (R : ∀ n, Measure ((ι n → ΞL) × (κ n → ΞR))) (n : ℕ) :
    Measure (((ι n → ΞL) × (κ n → ΞR)) × (Fin (NC (ι n) (κ n) K + 1) → ℝ)) :=
  (R n).prod (gaussPi (NC (ι n) (κ n) K + 1))

variable {P} {R : ∀ n, Measure ((ι n → ΞL) × (κ n → ΞR))} [∀ n, IsProbabilityMeasure (R n)]

/-- Convergence of an observable whose mean at `s = 0` is close to `c`. -/
lemma conv_obs (Z : P.Sizes ι κ) (I : P.Inputs R) (D c : ℝ)
    (o : ∀ n, Frozen.Obs (EuclideanSpace ℝ ((ι n ⊕ κ n) × K)))
    (O : ∀ n, Mask.OHyps (P.cst Z.hα D (Z.hnp n) (one_le_card (ι n))) (o n))
    (hc : ∀ δ : ℝ, 0 < δ → Tendsto (fun n => R n {w | ¬ |∫ g, (o n).Φ ((P.inst P.fp w.1 w.2).core.X (θs 0 g))
      ∂(gaussPi (NC (ι n) (κ n) K + 1)) - c| ≤ δ}) atTop (𝓝 0)) {t : ℝ} (ht : 0 < t) :
    Tendsto (fun n => PR' (K := K) R n {q | t ≤ |(o n).Φ ((P.inst P.fp q.1.1 q.1.2).core.X (θs 1 q.2)) - c|})
      atTop (𝓝 0) := by
  set Q := fun n => P.cst Z.hα D (Z.hnp n) (one_le_card (ι n)) with hQ
  have hsc : ∀ n, SameScalars (Q n) (Q 0) := fun n => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hs : Tendsto (fun n => (Q n).s) atTop atTop := by
    simp only [Est.Consts.s]; exact Real.tendsto_sqrt_atTop.comp Z.hn
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  have hε2 : 0 < ε / 2 := ENNReal.half_pos hε.ne'
  -- the fluctuation scale
  obtain ⟨u, hu1, hu0⟩ := (((tendsto_ofReal_div_sq (P.KFb P.fp (Q 0) 1)).eventually
    (ge_mem_nhds hε2)).and (eventually_gt_atTop 0)).exists
  -- the deviation of the inputs
  obtain ⟨δ, hδ0, hδ1, hδ2⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ δ * (1 + P.KB P.fp (Q 0)) ≤ t / 2 := by
    set b := |1 + P.KB P.fp (Q 0)| + 1 with hb
    have hb0 : 0 < b := by positivity
    refine ⟨min 1 (t / 2 / b), lt_min one_pos (by positivity), min_le_left _ _, ?_⟩
    have h1 : 1 + P.KB P.fp (Q 0) ≤ b := by rw [hb]; linarith [le_abs_self (1 + P.KB P.fp (Q 0))]
    have h0 : 0 ≤ min 1 (t / 2 / b) := le_min zero_le_one (by positivity)
    calc min 1 (t / 2 / b) * (1 + P.KB P.fp (Q 0)) ≤ min 1 (t / 2 / b) * b := mul_le_mul_of_nonneg_left h1 h0
      _ ≤ t / 2 / b * b := mul_le_mul_of_nonneg_right (min_le_right _ _) hb0.le
      _ = t / 2 := by field_simp
  have hbad := ((good_of_avg P.FL P.fp.QR I.hL P.fp.sokL hδ0).add
    (good_of_avg P.FR (P.α • P.fp.QL) I.hR (P.fp.sokR P.α) hδ0)).add (hc δ hδ0)
  simp only [add_zero] at hbad
  have hlim : Tendsto (fun n => (P.KA P.fp (Q 0) + P.KB P.fp (Q 0) + u) / (Q n).s) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hs
  filter_upwards [hbad.eventually (ge_mem_nhds hε2), hlim.eventually (gt_mem_nhds (half_pos ht))] with n h1 h2
  have hm : MeasurableSet {q : ((ι n → ΞL) × (κ n → ΞR)) × (Fin (NC (ι n) (κ n) K + 1) → ℝ) |
      t ≤ |(o n).Φ ((P.inst P.fp q.1.1 q.1.2).core.X (θs 1 q.2)) - c|} := by
    have ho : Continuous (o n).Φ := continuous_iff_continuousAt.2 fun z => ((o n).hΦ z).continuousAt
    exact measurableSet_le measurable_const (((ho.comp (P.continuous_X P.fp)).sub continuous_const).abs).measurable
  set BL : Set ((ι n → ΞL) × (κ n → ΞR)) := {w | ¬ Good P.FL P.PL P.fp.QR (-P.fp.χR) δ w.1} with hBL
  set BR : Set ((ι n → ΞL) × (κ n → ΞR)) :=
    {w | ¬ Good P.FR P.PR (P.α • P.fp.QL) (-(P.α • P.fp.χL)) δ w.2} with hBR
  set BC : Set ((ι n → ΞL) × (κ n → ΞR)) := {w | ¬ |∫ g, (o n).Φ ((P.inst P.fp w.1 w.2).core.X (θs 0 g))
      ∂(gaussPi (NC (ι n) (κ n) K + 1)) - c| ≤ δ} with hBC
  refine (prod_le_of_sections (R n) (gaussPi (NC (ι n) (κ n) K + 1)) hm ((BL ∪ BR) ∪ BC)ᶜ
    (ε := ε / 2) fun w hw => ?_).trans ?_
  · simp only [Set.mem_compl_iff, Set.mem_union, not_or, hBL, hBR, hBC, Set.mem_setOf_eq, not_not] at hw
    refine le_trans (measure_mono fun g hg => ?_) ((P.fluctδ P.fp (P.cst_hyps Z.hα D (Z.hnp n)
      (one_le_card (ι n))) Z.hA P.fp_spec hδ0.le hδ1 hw.1.1 hw.1.2 (O n) hw.2 hu0).trans ?_)
    · simp only [Set.mem_setOf_eq] at hg ⊢
      have hg' : t ≤ |(o n).Φ ((P.inst P.fp w.1 w.2).core.X (θs 1 g)) - c| := hg
      refine le_trans ?_ hg'
      have e1 := P.KA_congr P.fp (hsc n)
      have e2 := P.KB_congr P.fp (hsc n)
      simp only [hQ] at e1 e2 h2 hδ2 ⊢
      rw [e1, e2]
      linarith
    · have e3 := P.KFb_congr P.fp (hsc n) 1
      simp only [hQ] at e3 hu1 ⊢
      rw [e3]
      exact hu1
  · rw [compl_compl]
    calc _ ≤ ε / 2 + ε / 2 := by
          refine add_le_add ?_ le_rfl
          exact ((measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl)).trans h1
      _ = ε := ENNReal.add_halves ε

/-- **The `L`-row averages converge in probability.** -/
theorem convL' (Z : P.Sizes ι κ) (I : P.Inputs R) (φ : RowFn K) : W2.ConvP (PR' (K := K) R)
    (fun n q => empM fun i : ι n => P.rows q (Sum.inl i)) P.limL φ.φ := by
  intro t ht
  have := P.pL
  have h1 := φ.h₁_nonneg
  have h2 := φ.h₂_nonneg
  set D := Real.sqrt 2 * (φ.h₁ + φ.h₂) + φ.h₂ with hD
  have hs2 := Real.sqrt_nonneg 2
  have hDa : D ≤ |D| := le_abs_self D
  have hα := Z.hα
  have m1 := mul_nonneg hs2 h1
  have m2 := mul_nonneg hs2 h2
  have hl : ∫ y, φ.φ y ∂P.limL = ∫ x, barF P.FL P.fp.QR (-P.fp.χR) φ x ∂P.PL :=
    integral_lawF P.FL P.fp.QR P.PL P.fp.sokL Z.mL φ
  refine (conv_obs Z I D (∫ y, φ.φ y ∂P.limL) (fun n => rowObs φ (wL (ι := ι n) (κ := κ n)))
    (fun n => Mask.ohyps_L _ φ ?_ ?_ ?_) (fun δ hδ => ?_) ht).congr fun n => ?_
  · simp only [cst]; nlinarith
  · simp only [cst]; nlinarith
  · simp only [cst]; nlinarith
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (I.hL _ (test_barF P.FL P.fp.QR P.fp.sokL φ) δ hδ) (fun _ => bot_le) fun n => measure_mono fun w hw => ?_
    simp only [Set.mem_setOf_eq, not_le] at hw ⊢
    rw [P.mean_L P.fp w.1 w.2 φ, hl] at hw
    exact hw.le
  · simp only [integral_empM, rowObs, rΦ_wL]
    rfl

/-- **The `R`-row averages converge in probability.** -/
theorem convR' (Z : P.Sizes ι κ) (I : P.Inputs R) (φ : RowFn K) : W2.ConvP (PR' (K := K) R)
    (fun n q => empM fun j : κ n => P.rows q (Sum.inr j)) P.limR φ.φ := by
  intro t ht
  have := P.pR
  have h1 := φ.h₁_nonneg
  have h2 := φ.h₂_nonneg
  have hα := Z.hα
  set D := Real.sqrt 2 * Real.sqrt P.α * φ.h₁ + Real.sqrt 2 * P.α * φ.h₂ + P.α * φ.h₂ with hD
  have hDa : D ≤ |D| := le_abs_self D
  have m1 : 0 ≤ Real.sqrt 2 * Real.sqrt P.α * φ.h₁ := by positivity
  have m2 : 0 ≤ Real.sqrt 2 * P.α * φ.h₂ := by positivity
  have m3 : 0 ≤ P.α * φ.h₂ := by positivity
  have hl : ∫ y, φ.φ y ∂P.limR = ∫ x, barF P.FR (P.α • P.fp.QL) (-(P.α • P.fp.χL)) φ x ∂P.PR :=
    integral_lawF P.FR (P.α • P.fp.QL) P.PR (P.fp.sokR P.α) Z.mR φ
  refine (conv_obs Z I D (∫ y, φ.φ y ∂P.limR) (fun n => rowObs φ (wR (ι := ι n) (κ := κ n)))
    (fun n => Mask.ohyps_R _ φ ?_ ?_ ?_) (fun δ hδ => ?_) ht).congr fun n => ?_
  · simp only [cst]; linarith
  · simp only [cst]; linarith
  · simp only [cst]; linarith
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (I.hR _ (test_barF P.FR (P.α • P.fp.QL) (P.fp.sokR P.α) φ) δ hδ) (fun _ => bot_le)
      fun n => measure_mono fun w hw => ?_
    have hr : (Fintype.card (ι n) : ℝ) / (Fintype.card (κ n) : ℝ) = P.α := by
      have := one_le_card (κ n)
      rw [Z.hnp n]; field_simp
    simp only [Set.mem_setOf_eq, not_le] at hw ⊢
    rw [P.mean_R P.fp w.1 w.2 hr φ, hl] at hw
    exact hw.le
  · simp only [integral_empM, rowObs, rΦ_wR]
    rfl

/-- **`thm:obs-w2`(i)–(ii), `L`-rows, for any row inputs with `Inputs`.** -/
theorem weakL' (Z : P.Sizes ι κ) (I : P.Inputs R) :
    (∀ (g : EuclideanSpace ℝ K → ℝ) (B : ℝ), Continuous g → (∀ x, |g x| ≤ B) →
      W2.ConvP (PR' (K := K) R) (fun n q => empM fun i : ι n => P.rows q (Sum.inl i)) P.limL g) ∧
    W2.ConvP (PR' (K := K) R) (fun n q => empM fun i : ι n => P.rows q (Sum.inl i)) P.limL (fun y => ‖y‖ ^ 2) ∧
    (∀ (f : EuclideanSpace ℝ K → ℝ) (B : ℝ), Measurable f → (∀ x, |f x| ≤ B) →
      (∀ᵐ x ∂P.limL, ContinuousAt f x) →
      W2.ConvP (PR' (K := K) R) (fun n q => empM fun i : ι n => P.rows q (Sum.inl i)) P.limL f) ∧
    (∀ (f : EuclideanSpace ℝ K → ℝ) (C : ℝ), Continuous f → 0 ≤ C → (∀ x, |f x| ≤ C * (1 + ‖x‖ ^ 2)) →
      W2.ConvP (PR' (K := K) R) (fun n q => empM fun i : ι n => P.rows q (Sum.inl i)) P.limL f) := by
  have := P.pL
  exact W2.rowlaw_weak (fun n q => empM_prob _) (integrable_sq_lawF P.FL P.fp.QR P.PL P.fp.sokL Z.mL)
    (fun n q => integrable_empM _ _) fun φ => convL' Z I φ

/-- **`thm:obs-w2`(i)–(ii), `R`-rows, for any row inputs with `Inputs`.** -/
theorem weakR' (Z : P.Sizes ι κ) (I : P.Inputs R) :
    (∀ (g : EuclideanSpace ℝ K → ℝ) (B : ℝ), Continuous g → (∀ x, |g x| ≤ B) →
      W2.ConvP (PR' (K := K) R) (fun n q => empM fun j : κ n => P.rows q (Sum.inr j)) P.limR g) ∧
    W2.ConvP (PR' (K := K) R) (fun n q => empM fun j : κ n => P.rows q (Sum.inr j)) P.limR (fun y => ‖y‖ ^ 2) ∧
    (∀ (f : EuclideanSpace ℝ K → ℝ) (B : ℝ), Measurable f → (∀ x, |f x| ≤ B) →
      (∀ᵐ x ∂P.limR, ContinuousAt f x) →
      W2.ConvP (PR' (K := K) R) (fun n q => empM fun j : κ n => P.rows q (Sum.inr j)) P.limR f) ∧
    (∀ (f : EuclideanSpace ℝ K → ℝ) (C : ℝ), Continuous f → 0 ≤ C → (∀ x, |f x| ≤ C * (1 + ‖x‖ ^ 2)) →
      W2.ConvP (PR' (K := K) R) (fun n q => empM fun j : κ n => P.rows q (Sum.inr j)) P.limR f) := by
  have := P.pR
  exact W2.rowlaw_weak (fun n q => empM_prob _)
    (integrable_sq_lawF P.FR (P.α • P.fp.QL) P.PR (P.fp.sokR P.α) Z.mR)
    (fun n q => integrable_empM _ _) fun φ => convR' Z I φ

/-- **`W₂` convergence of the empirical law of the `L`-rows.** -/
theorem w2L' (Z : P.Sizes ι κ) (I : P.Inputs R) : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => PR' (K := K) R n
    {q | ENNReal.ofReal ε ≤ W2.W2sq (empM fun i : ι n => P.rows q (Sum.inl i)) P.limL}) atTop (𝓝 0) := by
  have := P.pL
  exact W2.w2_of_convP (fun n q => empM_prob _) (fun n q => integrable_empM _ _)
    (sq_of_one (integrable_sq_lawF P.FL P.fp.QR P.PL P.fp.sokL Z.mL))
    fun f hf hb => (weakL' Z I).2.2.2 f 1 hf zero_le_one fun x => by rw [one_mul]; exact hb x

/-- **`W₂` convergence of the empirical law of the `R`-rows.** -/
theorem w2R' (Z : P.Sizes ι κ) (I : P.Inputs R) : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => PR' (K := K) R n
    {q | ENNReal.ofReal ε ≤ W2.W2sq (empM fun j : κ n => P.rows q (Sum.inr j)) P.limR}) atTop (𝓝 0) := by
  have := P.pR
  exact W2.w2_of_convP (fun n q => empM_prob _) (fun n q => integrable_empM _ _)
    (sq_of_one (integrable_sq_lawF P.FR (P.α • P.fp.QL) P.PR (P.fp.sokR P.α) Z.mR))
    fun f hf hb => (weakR' Z I).2.2.2 f 1 hf zero_le_one fun x => by rw [one_mul]; exact hb x

/-! ### Exchangeable inputs -/

/-- The law of the inputs is invariant under permutations of the `L`-rows. -/
def InvL (R : ∀ n, Measure ((ι n → ΞL) × (κ n → ΞR))) : Prop :=
  ∀ n (σ : Equiv.Perm (ι n)), MeasurePreserving
    (fun w : (ι n → ΞL) × (κ n → ΞR) => (w.1 ∘ σ, w.2)) (R n) (R n)

/-- The law of the inputs is invariant under permutations of the `R`-rows. -/
def InvR (R : ∀ n, Measure ((ι n → ΞL) × (κ n → ΞR))) : Prop :=
  ∀ n (ρ : Equiv.Perm (κ n)), MeasurePreserving
    (fun w : (ι n → ΞL) × (κ n → ΞR) => (w.1, w.2 ∘ ρ)) (R n) (R n)

theorem exchL' (I : P.Inputs R) (h : InvL R) (n : ℕ) :
    W2.Exch (PR' (K := K) R n) fun q (i : ι n) => P.rows q (Sum.inl i) := fun σ => by
  have hmp : MeasurePreserving (permΩ (K := K) σ (1 : Equiv.Perm (κ n))) (PR' (K := K) R n) (PR' (K := K) R n) :=
    (h n σ).prod (mp_comp_perm _ (permC σ 1))
  exact map_comp_eq_of_mp hmp
    (measurable_pi_iff.2 fun i => (P.continuous_rows (Sum.inl i)).measurable) σ
    fun q => funext fun i => P.rows_perm σ 1 q (Sum.inl i)

theorem exchR' (I : P.Inputs R) (h : InvR R) (n : ℕ) :
    W2.Exch (PR' (K := K) R n) fun q (j : κ n) => P.rows q (Sum.inr j) := fun ρ => by
  have hmp : MeasurePreserving (permΩ (K := K) (1 : Equiv.Perm (ι n)) ρ) (PR' (K := K) R n) (PR' (K := K) R n) :=
    (h n ρ).prod (mp_comp_perm _ (permC 1 ρ))
  exact map_comp_eq_of_mp hmp
    (measurable_pi_iff.2 fun j => (P.continuous_rows (Sum.inr j)).measurable) ρ
    fun q => funext fun j => P.rows_perm 1 ρ q (Sum.inr j)

/-- **Propagation of chaos for the `L`-rows, for exchangeable inputs.** -/
theorem chaosL' (Z : P.Sizes ι κ) (I : P.Inputs R) (h : InvL R) {m : ℕ} (e : ∀ n, Fin m → ι n)
    (he : ∀ n, Function.Injective (e n)) :
    Tendsto (fun n => W2.tupPM (PR' (K := K) R n) (fun q j => P.rows q (Sum.inl (e n j)))) atTop
      (𝓝 (W2.piPM P.limL m)) := by
  have hP : ∀ n, IsProbabilityMeasure (PR' (K := K) R n) := fun n => inferInstance
  have hw := (weakL' Z I).1
  have hm : ∀ n (i : ι n), Measurable fun q : ((ι n → ΞL) × (κ n → ΞR)) × (Fin (NC (ι n) (κ n) K + 1) → ℝ) =>
    P.rows q (Sum.inl i) := fun n i => (P.continuous_rows (Sum.inl i)).measurable
  have hex := exchL' I h
  exact chaos_aux hP _ hm hex Z.hn hw e he

/-- **Propagation of chaos for the `R`-rows, for exchangeable inputs.** -/
theorem chaosR' (Z : P.Sizes ι κ) (I : P.Inputs R) (h : InvR R) {m : ℕ} (e : ∀ n, Fin m → κ n)
    (he : ∀ n, Function.Injective (e n)) :
    Tendsto (fun n => W2.tupPM (PR' (K := K) R n) (fun q j => P.rows q (Sum.inr (e n j)))) atTop
      (𝓝 (W2.piPM P.limR m)) := by
  have hP : ∀ n, IsProbabilityMeasure (PR' (K := K) R n) := fun n => inferInstance
  have hw := (weakR' Z I).1
  have hm : ∀ n (j : κ n), Measurable fun q : ((ι n → ΞL) × (κ n → ΞR)) × (Fin (NC (ι n) (κ n) K + 1) → ℝ) =>
    P.rows q (Sum.inr j) := fun n j => (P.continuous_rows (Sum.inr j)).measurable
  have hex := exchR' I h
  exact chaos_aux hP _ hm hex Z.hp hw e he

end Seq

end PopProb

end FrozenCGMT.MSR
