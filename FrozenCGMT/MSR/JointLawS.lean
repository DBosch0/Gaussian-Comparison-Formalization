/-
**`thm:obs-w2`(i)–(ii) for an MSR action, at every `s ∈ [0,1]` and in `L¹`.**

I.i.d. row inputs, sizes `|ι_n| = α|κ_n| → ∞`, and the fixed point `V = P.fp`, as in `MSR/Limit` and `MSR/JointLaw`.
The limit law does not depend on `s`.

* `continuous_Xs`: the stationary point at `s` is jointly continuous in the row inputs and the Gaussian variables.
* `convSL`, `convSR`: convergence in probability for `g(ξ, a)` continuous, with `g(ξ, 0)` bounded and `g(ξ, ·)`
  pseudo-Lipschitz uniformly in `ξ`. This includes bounded Lipschitz functions and `‖a‖²`.
* `X4_total`: `E(‖x_s‖²/n)² ≤ H` over the row inputs and the Gaussian variables, without a good event.
* **`rowConvL`, `rowConvR`**: the hypotheses of `RowConv`, so all its conclusions hold at every `s`: bounded a.e. continuous
  test functions and continuous ones of quadratic growth, each in probability and in `L¹`, and `W₂`.
-/
import FrozenCGMT.W2.ConvGood
import FrozenCGMT.MSR.ChaosJoint

open Matrix Finset RealInnerProductSpace FrozenCGMT.Gauss MeasureTheory WithLp ProbabilityTheory Filter Topology

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000

namespace FrozenCGMT.MSR

open FrozenCGMT.Bridge
open FrozenCGMT.Est (Consts)

variable {K τ : Type*} [Fintype K] [Fintype τ] [DecidableEq K]

local notation "θs" => Frozen.Core.thS

section LawQ

variable {Ξ : Type*} [TopologicalSpace Ξ] [MeasurableSpace Ξ] [OpensMeasurableSpace Ξ]
  [SecondCountableTopology Ξ] {Y : Lay K} (F : RowFam Ξ Y τ) (Sg : Matrix K K ℝ) {T : Matrix K K ℝ} (P : Measure Ξ)
  (hT : SOk Y T) {g : Ξ × EuclideanSpace ℝ K → ℝ} (hg : Continuous g) {a b : ℝ} (hb : 0 ≤ b)
  (hgb : ∀ ξ v, |g (ξ, v)| ≤ a + b * ‖v‖ ^ 2)

include hT hb hgb

lemma abs_gsol (ξ : Ξ) (z : EuclideanSpace ℝ K) : |g (ξ, F.sol ξ T z)| ≤
    a + b * (2 * F.κr T ^ 2) * ‖z‖ ^ 2 + b * (2 * F.κr T ^ 2) * g0sq F ξ := by
  have h := mul_le_mul_of_nonneg_left (sol_sq F hT ξ z) hb
  have := hgb ξ (F.sol ξ T z)
  nlinarith

include hg

lemma memLp_barQ [IsProbabilityMeasure P] (h4 : MemLp (g0sq F) 2 P) : MemLp (barJ F Sg T g) 2 P :=
  memLp_rE Sg P (Φ := fun ξ z => g (ξ, F.sol ξ T z)) (cont_gsol F T hg) (h4.const_mul (b * (2 * F.κr T ^ 2)))
    (by positivity) fun ξ z => abs_gsol F hT hb hgb ξ z

lemma integral_lawQ [IsProbabilityMeasure P] (h4 : MemLp (g0sq F) 2 P) :
    ∫ q, g q ∂(lawJ F Sg T P) = ∫ x, barJ F Sg T g x ∂P := by
  have hi : Integrable (fun p : Ξ × EuclideanSpace ℝ K => g (p.1, F.sol p.1 T p.2))
      (P.prod (multivariateGaussian 0 Sg)) :=
    (int_bound F Sg P hT h4 a (b * (2 * F.κr T ^ 2))).mono' (cont_gsol F T hg).aestronglyMeasurable
      (ae_of_all _ fun p => by rw [Real.norm_eq_abs]; exact abs_gsol F hT hb hgb p.1 p.2)
  rw [lawJ, integral_map (measurable_jsolM F T).aemeasurable hg.aestronglyMeasurable, integral_prod _ hi]
  rfl

/-- The average of `g(ξ_i, ·)` at `s = 0`, for `g` of quadratic growth. -/
lemma mean_sideQ {ι κ σ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] [Fintype σ]
    (x : σ → Ξ) (Q : MProb ι κ K τ) (e : σ → ι ⊕ κ) (hS : ∀ i, noiseCov (Q.ur (e i)) = Sg) :
    ∫ w, (Fintype.card σ : ℝ)⁻¹ * ∑ i, g (x i, F.sol (x i) T (noiseMap (Q.ur (e i)) w))
      ∂(gaussPi (NC ι κ K + 1)) = (Fintype.card σ : ℝ)⁻¹ * ∑ i, barJ F Sg T g (x i) := by
  have hc : ∀ i, Continuous fun z => g (x i, F.sol (x i) T z) := fun i =>
    cont_fix (f := fun x z => g (x, F.sol x T z)) (cont_gsol F T hg) (x i)
  have hi : ∀ i, Integrable (fun w => g (x i, F.sol (x i) T (noiseMap (Q.ur (e i)) w)))
      (gaussPi (NC ι κ K + 1)) := fun i =>
    PopProb.int_row Q (e i) (f := fun z => g (x i, F.sol (x i) T z)) (hc i)
      (c₁ := a + b * (2 * F.κr T ^ 2) * g0sq F (x i)) (c₂ := b * (2 * F.κr T ^ 2))
      fun z => (abs_gsol F hT hb hgb (x i) z).trans (le_of_eq (by ring))
  rw [integral_const_mul, integral_finsetSum _ fun i _ => hi i]
  congr 1
  exact sum_congr rfl fun i _ => PopProb.law_row Q (e i) (hS i) (f := fun z => g (x i, F.sol (x i) T z)) (hc i)

end LawQ

namespace PopProb

variable {ΞL ΞR : Type*} [TopologicalSpace ΞL] [MeasurableSpace ΞL] [OpensMeasurableSpace ΞL]
  [SecondCountableTopology ΞL] [TopologicalSpace ΞR] [MeasurableSpace ΞR] [OpensMeasurableSpace ΞR]
  [SecondCountableTopology ΞR]
variable {S : Cols K} (P : PopProb S τ ΞL ΞR)

section One

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

/-- **The stationary point at `s` is jointly continuous in the row inputs and the Gaussian variables.** -/
theorem continuous_Xs (V : KP S) (s : ℝ) : Continuous fun q : ((ι → ΞL) × (κ → ΞR)) × (Fin (NC ι κ K + 1) → ℝ) =>
    (P.inst V q.1.1 q.1.2).core.X (θs s q.2) := by
  rcases isEmpty_or_nonempty ((ι → ΞL) × (κ → ΞR)) with h | ⟨⟨w⟩⟩
  · exact continuous_of_const fun x => (h.false x.1).elim
  set D := (P.inst V w.1 w.2).data with hD
  -- the gradient of `f` at a primal point
  have hgf : Continuous fun q : ((ι → ΞL) × (κ → ΞR)) × EuclideanSpace ℝ ((ι ⊕ κ) × K) =>
      (P.inst V q.1.1 q.1.2).base.gf ((S.glay ι κ).Pr q.2) := by
    have e : ∀ q : ((ι → ΞL) × (κ → ΞR)) × EuclideanSpace ℝ ((ι ⊕ κ) × K),
        (P.inst V q.1.1 q.1.2).base.gf ((S.glay ι κ).Pr q.2) =
          ∑ r, embL r (((P.inst V q.1.1 q.1.2).rw r).gr ((S.side r).Pr (rowL r q.2))) := fun q => by
      rw [← sum_embL_rowL ((P.inst V q.1.1 q.1.2).base.gf ((S.glay ι κ).Pr q.2))]
      refine sum_congr rfl fun r _ => ?_
      rw [RowBase.rowL_gf, S.rowL_Pr]; rfl
    simp_rw [e]
    refine continuous_finsetSum _ fun r _ => (embL r).continuous.comp ?_
    rcases r with i | j
    · exact Continuous.comp (g := fun p : ΞL × EuclideanSpace ℝ K => (P.FL.R p.1).gr (S.YL.Pr p.2))
        (f := fun q : ((ι → ΞL) × (κ → ΞR)) × EuclideanSpace ℝ ((ι ⊕ κ) × K) =>
          (q.1.1 i, rowL (Sum.inl i) q.2)) P.FL.cont_gr
        (((continuous_apply i).comp (continuous_fst.comp continuous_fst)).prodMk
          ((rowL (Sum.inl i)).continuous.comp continuous_snd))
    · exact Continuous.comp (g := fun p : ΞR × EuclideanSpace ℝ K => (P.FR.R p.1).gr (S.YR.Pr p.2))
        (f := fun q : ((ι → ΞL) × (κ → ΞR)) × EuclideanSpace ℝ ((ι ⊕ κ) × K) =>
          (q.1.2 j, rowL (Sum.inr j) q.2)) P.FR.cont_gr
        (((continuous_apply j).comp (continuous_snd.comp continuous_fst)).prodMk
          ((rowL (Sum.inr j)).continuous.comp continuous_snd))
  have hT : Continuous fun q : (((ι → ΞL) × (κ → ΞR)) × (Fin (NC ι κ K + 1) → ℝ)) ×
      EuclideanSpace ℝ ((ι ⊕ κ) × K) =>
      Tm (S.glay ι κ) (P.inst V q.1.1.1 q.1.1.2).data (θs s q.1.2) q.2 := by
    have e : ∀ q : (((ι → ΞL) × (κ → ΞR)) × (Fin (NC ι κ K + 1) → ℝ)) ×
        EuclideanSpace ℝ ((ι ⊕ κ) × K),
        Tm (S.glay ι κ) (P.inst V q.1.1.1 q.1.1.2).data (θs s q.1.2) q.2 =
        (S.glay ι κ).Pr q.2 - (S.glay ι κ).Js ((∑ c, (Real.sqrt s * q.1.2 c) • D.M c ((S.glay ι κ).Pr q.2)) +
          (∑ c, (Real.sqrt (1 - s) * q.1.2 c) • D.nv c) +
          (P.inst V q.1.1.1 q.1.1.2).base.gf ((S.glay ι κ).Pr q.2) +
          Real.sqrt (1 - s) ^ 2 • D.S0 ((S.glay ι κ).Pr q.2)) := fun q => rfl
    simp_rw [e]
    have hx : Continuous fun q : (((ι → ΞL) × (κ → ΞR)) × (Fin (NC ι κ K + 1) → ℝ)) ×
        EuclideanSpace ℝ ((ι ⊕ κ) × K) => (S.glay ι κ).Pr q.2 := (S.glay ι κ).Pr.continuous.comp continuous_snd
    have hb : Continuous fun q : (((ι → ΞL) × (κ → ΞR)) × (Fin (NC ι κ K + 1) → ℝ)) ×
        EuclideanSpace ℝ ((ι ⊕ κ) × K) =>
        (P.inst V q.1.1.1 q.1.1.2).base.gf ((S.glay ι κ).Pr q.2) :=
      Continuous.comp (g := fun q : ((ι → ΞL) × (κ → ΞR)) × EuclideanSpace ℝ ((ι ⊕ κ) × K) =>
        (P.inst V q.1.1 q.1.2).base.gf ((S.glay ι κ).Pr q.2))
        (f := fun q : (((ι → ΞL) × (κ → ΞR)) × (Fin (NC ι κ K + 1) → ℝ)) ×
          EuclideanSpace ℝ ((ι ⊕ κ) × K) => (q.1.1, q.2)) hgf
        ((continuous_fst.comp continuous_fst).prodMk continuous_snd)
    have hs : Continuous fun q : (((ι → ΞL) × (κ → ΞR)) × (Fin (NC ι κ K + 1) → ℝ)) ×
        EuclideanSpace ℝ ((ι ⊕ κ) × K) => ∑ c, (Real.sqrt s * q.1.2 c) • D.M c ((S.glay ι κ).Pr q.2) :=
      continuous_finsetSum _ fun c _ => (continuous_const.mul
        ((continuous_apply c).comp (continuous_snd.comp continuous_fst))).smul ((D.M c).continuous.comp hx)
    have hn : Continuous fun q : (((ι → ΞL) × (κ → ΞR)) × (Fin (NC ι κ K + 1) → ℝ)) ×
        EuclideanSpace ℝ ((ι ⊕ κ) × K) => ∑ c, (Real.sqrt (1 - s) * q.1.2 c) • D.nv c :=
      continuous_finsetSum _ fun c _ => (continuous_const.mul
        ((continuous_apply c).comp (continuous_snd.comp continuous_fst))).smul continuous_const
    have hS1 : Continuous fun q : (((ι → ΞL) × (κ → ΞR)) × (Fin (NC ι κ K + 1) → ℝ)) ×
        EuclideanSpace ℝ ((ι ⊕ κ) × K) => D.S0 ((S.glay ι κ).Pr q.2) := D.S0.continuous.comp hx
    have hS : Continuous fun q : (((ι → ΞL) × (κ → ΞR)) × (Fin (NC ι κ K + 1) → ℝ)) ×
        EuclideanSpace ℝ ((ι ⊕ κ) × K) => Real.sqrt (1 - s) ^ 2 • D.S0 ((S.glay ι κ).Pr q.2) :=
      hS1.const_smul (Real.sqrt (1 - s) ^ 2)
    exact hx.sub ((S.glay ι κ).Js.continuous.comp (((hs.add hn).add hb).add hS))
  exact continuous_iter_of (T := fun q : ((ι → ΞL) × (κ → ΞR)) × (Fin (NC ι κ K + 1) → ℝ) =>
    Tm (S.glay ι κ) (P.inst V q.1.1 q.1.2).data (θs s q.2)) hT (S.glay ι κ).m

/-- The pairs `(ξ_i, ℓ_i(x_s))`. -/
noncomputable def pairLs (s : ℝ) (q : ((ι → ΞL) × (κ → ΞR)) × (Fin (NC ι κ K + 1) → ℝ)) (i : ι) :
    ΞL × EuclideanSpace ℝ K :=
  (q.1.1 i, rowL (Sum.inl i) ((P.inst P.fp q.1.1 q.1.2).core.X (θs s q.2)))

/-- The pairs `(ς_j, ρ_j(x_s))`. -/
noncomputable def pairRs (s : ℝ) (q : ((ι → ΞL) × (κ → ΞR)) × (Fin (NC ι κ K + 1) → ℝ)) (j : κ) :
    ΞR × EuclideanSpace ℝ K :=
  (q.1.2 j, rowL (Sum.inr j) ((P.inst P.fp q.1.1 q.1.2).core.X (θs s q.2)))

lemma continuous_pairLs (s : ℝ) (i : ι) :
    Continuous fun q : ((ι → ΞL) × (κ → ΞR)) × (Fin (NC ι κ K + 1) → ℝ) => P.pairLs s q i :=
  ((continuous_apply i).comp (continuous_fst.comp continuous_fst)).prodMk
    ((rowL _).continuous.comp (P.continuous_Xs P.fp s))

lemma continuous_pairRs (s : ℝ) (j : κ) :
    Continuous fun q : ((ι → ΞL) × (κ → ΞR)) × (Fin (NC ι κ K + 1) → ℝ) => P.pairRs s q j :=
  ((continuous_apply j).comp (continuous_snd.comp continuous_fst)).prodMk
    ((rowL _).continuous.comp (P.continuous_Xs P.fp s))

/-! ### The fourth moment, without a good event -/

lemma one_le_A0 (V : KP S) (h0 : 0 ≤ P.α) : 1 ≤ P.A0 V := by
  have h1 : 0 ≤ max P.FL.cB P.FR.cB + Fintype.card τ * (P.C1 * 2) := by
    have a1 : 0 ≤ max P.FL.cB P.FR.cB := le_max_of_le_left P.FL.hcB
    have a2 : 0 ≤ P.C1 := le_max_of_le_left P.FL.hc₁
    positivity
  have h2 := norm_nonneg (mclm V.χR : EuclideanSpace ℝ K →L[ℝ] EuclideanSpace ℝ K)
  have h3 := mul_nonneg h0 (norm_nonneg (mclm V.χL : EuclideanSpace ℝ K →L[ℝ] EuclideanSpace ℝ K))
  unfold A0; linarith

/-- `T(X) = B(X)^{m-1}`. -/
noncomputable def Tx (V : KP S) (g : Fin (NC ι κ K + 1) → ℝ) : ℝ := P.Bx (ι := ι) (κ := κ) V g ^ (S.YL.m - 1)

/-- `R(g) = (G₀‖g_ψ‖²/n)^{1/2}`. -/
noncomputable def Rx (V : KP S) (g : Fin (NC ι κ K + 1) → ℝ) : ℝ :=
  Real.sqrt (P.G0 V) * Real.sqrt (gψ (ι := ι) (κ := κ) g / Fintype.card ι)

/-- `‖x_s‖/√n ≤ T(X)(c₀ + R(g))`, with `c₀ = ‖∇f(0)‖/√n`. -/
lemma normXs_le (V : KP S) {Q : Consts ι κ} (hα : Q.α = P.α) (ξ : ι → ΞL) (ς : κ → ΞR) {s : ℝ}
    (hs : s ∈ Set.Icc (0:ℝ) 1) (g : Fin (NC ι κ K + 1) → ℝ) :
    ‖(P.inst V ξ ς).core.X (θs s g)‖ / Real.sqrt (Fintype.card ι) ≤
      P.Tx V g * (‖(P.inst V ξ ς).base.gf 0‖ / Real.sqrt (Fintype.card ι) + P.Rx V g) := by
  set I := P.inst V ξ ς
  have hn := nR_pos Q
  have hsn : 0 < Real.sqrt (Fintype.card ι : ℝ) := Real.sqrt_pos.2 hn
  have hr : (Fintype.card ι : ℝ) / (Fintype.card κ : ℝ) = P.α := by rw [← hα]; exact np_ratio Q
  have hAc : I.Ac ≤ P.A0 V := by
    have h := I.norm_S0_le
    rw [hr] at h
    have h' : ‖(clm I.S0m : EuclideanSpace ℝ ((ι ⊕ κ) × K) →L[ℝ] _)‖ ≤
      ‖(mclm V.χR : EuclideanSpace ℝ K →L[ℝ] EuclideanSpace ℝ K)‖ +
      P.α * ‖(mclm V.χL : EuclideanSpace ℝ K →L[ℝ] EuclideanSpace ℝ K)‖ := h
    exact add_le_add_right h' _
  have hh := hX_nonneg g
  have hA1 := I.one_le_Ac
  have hκ : I.core.κb (θs s g) ≤ P.Tx V g := by
    refine (I.κ_le hs g).trans ?_
    refine pow_le_pow_left₀ (add_nonneg (zero_le_one.trans hA1) (by positivity)) ?_ _
    unfold Bx; linarith
  have h1 : ‖I.core.X (θs s g)‖ ≤ I.core.κb (θs s g) * ‖I.data.gradΩ (θs s g) 0‖ :=
    I.cdata.norm_X_le I.cH_nonneg I.fderiv_le (θs s g)
  have hG : Mask.G0C I.coords = P.G0 V := P.G0C_inst hα
  obtain ⟨-, h2⟩ := sqrt_s_le hs
  have h3 : ‖I.data.gradΩ (θs s g) 0‖ ≤
      (‖I.base.gf 0‖ / Real.sqrt (Fintype.card ι) + P.Rx V g) * Real.sqrt (Fintype.card ι) := by
    rw [CData.gradΩ_zero]
    have e1 : ‖(θs s g).2.1 • ∑ c, (θs s g).2.2 c • I.data.nv c‖ ≤
        Real.sqrt (P.G0 V) * Real.sqrt (gψ (ι := ι) (κ := κ) g) := by
      rw [norm_smul, Real.norm_eq_abs, ← hG]
      have hb : |(θs s g).2.1| ≤ 1 := h2
      calc _ ≤ 1 * ‖∑ c, (θs s g).2.2 c • I.data.nv c‖ := mul_le_mul_of_nonneg_right hb (norm_nonneg _)
        _ ≤ _ := by rw [one_mul]; exact I.norm_psi g
    have e2 : Real.sqrt (gψ (ι := ι) (κ := κ) g) =
        Real.sqrt (gψ (ι := ι) (κ := κ) g / Fintype.card ι) * Real.sqrt (Fintype.card ι) := by
      rw [Real.sqrt_div' _ hn.le]; field_simp
    have e3 : ‖I.base.gf 0‖ / Real.sqrt (Fintype.card ι) * Real.sqrt (Fintype.card ι) = ‖I.base.gf 0‖ :=
      div_mul_cancel₀ _ hsn.ne'
    refine (norm_add_le _ _).trans ((add_le_add e1 (le_refl ‖I.base.gf 0‖)).trans (le_of_eq ?_))
    rw [add_mul, e3, e2]; unfold Rx; ring
  rw [div_le_iff₀ hsn, mul_assoc]
  exact h1.trans (mul_le_mul hκ h3 (norm_nonneg _) ((I.core.κb_nonneg _).trans hκ))

/-- `U(g) = 8(2T⁸ + R⁸ + 1)`. -/
noncomputable def Ux (V : KP S) (g : Fin (NC ι κ K + 1) → ℝ) : ℝ := 8 * (2 * P.Tx V g ^ 8 + P.Rx V g ^ 8 + 1)

/-- `(‖x_s‖²/n)² ≤ (1 + c₀⁴) U(g)`: the factors depend on the row inputs only and on the Gaussian variables only. -/
lemma X4_le (V : KP S) {Q : Consts ι κ} (hα : Q.α = P.α) (ξ : ι → ΞL) (ς : κ → ΞR) {s : ℝ}
    (hs : s ∈ Set.Icc (0:ℝ) 1) (g : Fin (NC ι κ K + 1) → ℝ) :
    (‖(P.inst V ξ ς).core.X (θs s g)‖ ^ 2 / Fintype.card ι) ^ 2 ≤
      (1 + (‖(P.inst V ξ ς).base.gf 0‖ ^ 2 / Fintype.card ι) ^ 2) * P.Ux V g := by
  have hn := nR_pos Q
  have hq : ∀ x : ℝ, (x ^ 2 / (Fintype.card ι : ℝ)) ^ 2 = (x / Real.sqrt (Fintype.card ι)) ^ 4 := fun x => by
    rw [show 4 = 2 * 2 from rfl, pow_mul, div_pow x, Real.sq_sqrt hn.le]
  have h := pow_le_pow_left₀ (by positivity) (P.normXs_le V hα ξ ς hs g) 4
  rw [hq, hq]
  refine h.trans ?_
  set c := ‖(P.inst V ξ ς).base.gf 0‖ / Real.sqrt (Fintype.card ι)
  set T := P.Tx V g
  set R := P.Rx V g
  have hc4 : 0 ≤ c ^ 4 := by positivity
  have h1 : (c + R) ^ 4 ≤ 8 * (c ^ 4 + R ^ 4) := by
    have a1 : (c + R) ^ 2 ≤ 2 * (c ^ 2 + R ^ 2) := by nlinarith [sq_nonneg (c - R)]
    have a2 := pow_le_pow_left₀ (sq_nonneg _) a1 2
    nlinarith [sq_nonneg (c ^ 2 - R ^ 2)]
  have h2 : T ^ 4 ≤ T ^ 8 + 1 := by nlinarith [sq_nonneg (T ^ 4 - 1), sq_nonneg (T ^ 4)]
  have h3 : T ^ 4 * R ^ 4 ≤ T ^ 8 + R ^ 8 := by
    nlinarith [sq_nonneg (T ^ 4 - R ^ 4), sq_nonneg (T ^ 4), sq_nonneg (R ^ 4)]
  have hT4 : 0 ≤ T ^ 4 := by positivity
  have hT8 : 0 ≤ T ^ 8 := by positivity
  have hR8 : 0 ≤ R ^ 8 := by positivity
  rw [mul_pow]
  unfold Ux
  calc T ^ 4 * (c + R) ^ 4 ≤ T ^ 4 * (8 * (c ^ 4 + R ^ 4)) := mul_le_mul_of_nonneg_left h1 hT4
    _ = 8 * (T ^ 4 * c ^ 4 + T ^ 4 * R ^ 4) := by ring
    _ ≤ 8 * ((T ^ 8 + 1) * c ^ 4 + (T ^ 8 + R ^ 8)) := by
        have := mul_le_mul_of_nonneg_right h2 hc4
        linarith
    _ ≤ _ := by nlinarith [mul_nonneg hT8 hc4, mul_nonneg hR8 hc4]

/-- The exponent of `‖X‖`. -/
def qT (S : Cols K) : ℕ := 4 * (S.YL.m - 1) + 1

/-- The bound on `E U`. -/
noncomputable def UC (V : KP S) : ℝ :=
  8 * (2 * (2 ^ (2 * qT S) * (P.A0 V ^ (2 * qT S) + (2 * (Fintype.card K : ℝ)) ^ (2 * qT S) *
    (2 * 16 ^ qT S * Gauss.gm (qT S) * (P.α ^ qT S + 1)))) +
    Real.sqrt (P.G0 V) ^ 8 * ((1 + (1 + P.α⁻¹) * (Fintype.card K : ℝ)) ^ 4 * Gauss.gm 4) + 1)

lemma continuous_Tx (V : KP S) : Continuous (P.Tx (ι := ι) (κ := κ) V) :=
  (continuous_const.add (continuous_const.mul continuous_hX)).pow _

/-- `E U(g) ≤ UC`, independent of `n`. -/
lemma Ux_moment (V : KP S) {Q : Consts ι κ} (hα : Q.α = P.α) :
    Integrable (P.Ux (ι := ι) (κ := κ) V) (gaussPi (NC ι κ K + 1)) ∧
    ∫ g, P.Ux (ι := ι) (κ := κ) V g ∂(gaussPi (NC ι κ K + 1)) ≤ P.UC V := by
  set q := qT S with hq
  have hq0 : 0 < q := by rw [hq]; unfold qT; omega
  obtain ⟨i1, m1⟩ := MProb.hX_moment (K := K) Q hq0
  obtain ⟨i2, m2⟩ := MProb.gψ_moment (K := K) Q
  rw [hα] at m1 m2
  have hA1 := P.one_le_A0 V (hα ▸ Q.hα.le)
  have hb : ∀ g : Fin (NC ι κ K + 1) → ℝ, P.Tx (ι := ι) (κ := κ) V g ^ 8 ≤
      2 ^ (2 * q) * (P.A0 V ^ (2 * q) + (2 * (Fintype.card K : ℝ)) ^ (2 * q) *
        hX (ι := ι) (κ := κ) g ^ (2 * q)) := fun g => by
    have hh := hX_nonneg (ι := ι) (κ := κ) (K := K) g
    have hB : 1 ≤ P.Bx (ι := ι) (κ := κ) V g := by
      have : 0 ≤ 2 * (Fintype.card K : ℝ) * hX (ι := ι) (κ := κ) g := by positivity
      unfold Bx; linarith
    unfold Tx
    rw [← pow_mul]
    refine (pow_le_pow_right₀ hB (show (S.YL.m - 1) * 8 ≤ 2 * q by rw [hq]; unfold qT; omega)).trans ?_
    exact add_pow_le' (zero_le_one.trans hA1) (by positivity) hh _
  have j1 : Integrable (fun g : Fin (NC ι κ K + 1) → ℝ => 2 ^ (2 * q) * (P.A0 V ^ (2 * q) +
      (2 * (Fintype.card K : ℝ)) ^ (2 * q) * hX (ι := ι) (κ := κ) g ^ (2 * q))) (gaussPi (NC ι κ K + 1)) :=
    ((integrable_const _).add (i1.const_mul _)).const_mul _
  have hT : Integrable (fun g => P.Tx (ι := ι) (κ := κ) V g ^ 8) (gaussPi (NC ι κ K + 1)) :=
    j1.mono' ((P.continuous_Tx V).pow 8).aestronglyMeasurable (ae_of_all _ fun g => by
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]; exact hb g)
  have hR : Integrable (fun g => P.Rx (ι := ι) (κ := κ) V g ^ 8) (gaussPi (NC ι κ K + 1)) :=
    (i2.const_mul (Real.sqrt (P.G0 V) ^ 8)).congr (ae_of_all _ fun g => by simp only [Rx, mul_pow])
  have hTI : ∫ g, P.Tx (ι := ι) (κ := κ) V g ^ 8 ∂(gaussPi (NC ι κ K + 1)) ≤
      2 ^ (2 * q) * (P.A0 V ^ (2 * q) + (2 * (Fintype.card K : ℝ)) ^ (2 * q) *
        (2 * 16 ^ q * Gauss.gm q * (P.α ^ q + 1))) := by
    refine (integral_mono hT j1 hb).trans ?_
    rw [integral_const_mul, integral_add (integrable_const _) (i1.const_mul _), integral_const_mul]
    simp only [integral_const, probReal_univ, one_smul]
    gcongr
  have hRI : ∫ g, P.Rx (ι := ι) (κ := κ) V g ^ 8 ∂(gaussPi (NC ι κ K + 1)) ≤
      Real.sqrt (P.G0 V) ^ 8 * ((1 + (1 + P.α⁻¹) * (Fintype.card K : ℝ)) ^ 4 * Gauss.gm 4) := by
    have e : ∀ g : Fin (NC ι κ K + 1) → ℝ, P.Rx (ι := ι) (κ := κ) V g ^ 8 =
        Real.sqrt (P.G0 V) ^ 8 * Real.sqrt (gψ (ι := ι) (κ := κ) g / Fintype.card ι) ^ 8 := fun g => by
      unfold Rx; rw [mul_pow]
    simp_rw [e]
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left m2 (by positivity)
  have k1 : Integrable (fun g => 2 * P.Tx (ι := ι) (κ := κ) V g ^ 8 + P.Rx (ι := ι) (κ := κ) V g ^ 8)
    (gaussPi (NC ι κ K + 1)) := (hT.const_mul 2).add hR
  refine ⟨(k1.add (integrable_const 1)).const_mul 8, ?_⟩
  unfold Ux UC
  rw [← hq, integral_const_mul, integral_add k1 (integrable_const 1), integral_add (hT.const_mul 2) hR,
    integral_const_mul]
  simp only [integral_const, probReal_univ, one_smul]
  linarith

/-- The bound on `E(‖x_s‖²/n)²`. -/
noncomputable def H4 (V : KP S) : ℝ :=
  (1 + (2 * ∫ ξ, g0sq P.FL ξ ^ 2 ∂P.PL + 2 * P.α⁻¹ ^ 2 * ∫ ς, g0sq P.FR ς ^ 2 ∂P.PR)) * P.UC V

/-- **`E(‖x_s‖²/n)² ≤ H₄` over the row inputs and the Gaussian variables**, for every `s ∈ [0,1]`. -/
theorem X4_total [Nonempty ι] [Nonempty κ] {Q : Consts ι κ} (hα : Q.α = P.α) (mL : MemLp (g0sq P.FL) 2 P.PL)
    (mR : MemLp (g0sq P.FR) 2 P.PR) {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) :
    Integrable (fun q : ((ι → ΞL) × (κ → ΞR)) × (Fin (NC ι κ K + 1) → ℝ) =>
      (‖(P.inst P.fp q.1.1 q.1.2).core.X (θs s q.2)‖ ^ 2 / Fintype.card ι) ^ 2) (P.PJ ι κ) ∧
    ∫ q : ((ι → ΞL) × (κ → ΞR)) × (Fin (NC ι κ K + 1) → ℝ),
      (‖(P.inst P.fp q.1.1 q.1.2).core.X (θs s q.2)‖ ^ 2 / Fintype.card ι) ^ 2 ∂(P.PJ ι κ) ≤ P.H4 P.fp := by
  have := P.pL
  have := P.pR
  have hn := nR_pos Q
  have hp := pR_pos Q
  have hα0 : 0 < P.α := hα ▸ Q.hα
  obtain ⟨u1, u2⟩ := P.Ux_moment (ι := ι) (κ := κ) P.fp hα
  set PP := (Measure.pi fun _ : ι => P.PL).prod (Measure.pi fun _ : κ => P.PR) with hPP
  obtain ⟨iL, vL⟩ := avg_input_sq (Pr := PP) (ξ := fun w : (ι → ΞL) × (κ → ΞR) => w.1)
    (fun i => (measurePreserving_eval (fun _ => P.PL) i).comp measurePreserving_fst)
    (continuous_g0sq P.FL).measurable mL
  obtain ⟨iR, vR⟩ := avg_input_sq (Pr := PP) (ξ := fun w : (ι → ΞL) × (κ → ΞR) => w.2)
    (fun j => (measurePreserving_eval (fun _ => P.PR) j).comp measurePreserving_snd)
    (continuous_g0sq P.FR).measurable mR
  set aL : (ι → ΞL) × (κ → ΞR) → ℝ := fun w => (Fintype.card ι : ℝ)⁻¹ * ∑ i, g0sq P.FL (w.1 i) with haL
  set aR : (ι → ΞL) × (κ → ΞR) → ℝ := fun w => (Fintype.card κ : ℝ)⁻¹ * ∑ j, g0sq P.FR (w.2 j) with haR
  have iL2 : Integrable (fun w => 2 * aL w ^ 2) PP := iL.const_mul 2
  have iR2 : Integrable (fun w => 2 * P.α⁻¹ ^ 2 * aR w ^ 2) PP := iR.const_mul _
  have iS : Integrable (fun w => 2 * aL w ^ 2 + 2 * P.α⁻¹ ^ 2 * aR w ^ 2) PP := iL2.add iR2
  have iB : Integrable (fun w => 1 + (2 * aL w ^ 2 + 2 * P.α⁻¹ ^ 2 * aR w ^ 2)) PP := (integrable_const 1).add iS
  have hprod := iB.mul_prod u1
  have hle : ∀ q : ((ι → ΞL) × (κ → ΞR)) × (Fin (NC ι κ K + 1) → ℝ),
      (‖(P.inst P.fp q.1.1 q.1.2).core.X (θs s q.2)‖ ^ 2 / Fintype.card ι) ^ 2 ≤
        (1 + (2 * aL q.1 ^ 2 + 2 * P.α⁻¹ ^ 2 * aR q.1 ^ 2)) * P.Ux P.fp q.2 := fun q => by
    refine (P.X4_le P.fp hα q.1.1 q.1.2 hs q.2).trans (mul_le_mul_of_nonneg_right ?_ (by unfold Ux; positivity))
    have e : ‖(P.inst P.fp q.1.1 q.1.2).base.gf 0‖ ^ 2 / Fintype.card ι = aL q.1 + P.α⁻¹ * aR q.1 := by
      rw [P.gf0_sq]
      simp only [haL, haR]
      rw [Q.hnp, hα]
      field_simp
    rw [e]
    nlinarith [sq_nonneg (aL q.1 - P.α⁻¹ * aR q.1)]
  have hc : Continuous fun q : ((ι → ΞL) × (κ → ΞR)) × (Fin (NC ι κ K + 1) → ℝ) =>
      (‖(P.inst P.fp q.1.1 q.1.2).core.X (θs s q.2)‖ ^ 2 / Fintype.card ι) ^ 2 := by
    have := (P.continuous_Xs (ι := ι) (κ := κ) P.fp s).norm
    exact ((this.pow 2).div_const _).pow 2
  have hi := hprod.mono' hc.measurable.aestronglyMeasurable (ae_of_all _ fun q => by
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]; exact hle q)
  refine ⟨hi, (integral_mono hi hprod hle).trans ?_⟩
  have e0 := integral_prod_mul (μ := PP) (ν := gaussPi (NC ι κ K + 1))
    (fun w => 1 + (2 * aL w ^ 2 + 2 * P.α⁻¹ ^ 2 * aR w ^ 2)) (P.Ux (ι := ι) (κ := κ) P.fp)
  refine (le_of_eq e0).trans ?_
  have e1 : ∫ w, (1 + (2 * aL w ^ 2 + 2 * P.α⁻¹ ^ 2 * aR w ^ 2)) ∂PP =
      1 + (2 * ∫ w, aL w ^ 2 ∂PP + 2 * P.α⁻¹ ^ 2 * ∫ w, aR w ^ 2 ∂PP) := by
    rw [integral_add (integrable_const 1) iS, integral_add iL2 iR2, integral_const_mul, integral_const_mul]
    simp
  rw [e1]
  have hU0 : 0 ≤ ∫ g, P.Ux (ι := ι) (κ := κ) P.fp g ∂(gaussPi (NC ι κ K + 1)) :=
    integral_nonneg fun g => by unfold Ux; positivity
  have hb0 : 0 ≤ 2 * ∫ ξ, g0sq P.FL ξ ^ 2 ∂P.PL + 2 * P.α⁻¹ ^ 2 * ∫ ς, g0sq P.FR ς ^ 2 ∂P.PR := by
    have a1 := integral_nonneg (μ := P.PL) fun ξ => sq_nonneg (g0sq P.FL ξ)
    have a2 := integral_nonneg (μ := P.PR) fun ξ => sq_nonneg (g0sq P.FR ξ)
    positivity
  unfold H4
  refine mul_le_mul ?_ u2 hU0 (by linarith)
  have := mul_le_mul_of_nonneg_left vR (show 0 ≤ 2 * P.α⁻¹ ^ 2 by positivity)
  linarith

end One

section Seq

variable {P}
variable {ι κ : ℕ → Type*} [∀ n, Fintype (ι n)] [∀ n, Fintype (κ n)]
  [∀ n, DecidableEq (ι n)] [∀ n, DecidableEq (κ n)] [∀ n, Nonempty (ι n)] [∀ n, Nonempty (κ n)]

/-- **Joint row averages at `s`, `L`-rows**: `g` is continuous, `g(ξ, 0)` is bounded, and `g(ξ, ·)` is
pseudo-Lipschitz uniformly in `ξ`. -/
theorem convSL (Z : P.Sizes ι κ) {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) {g : ΞL × EuclideanSpace ℝ K → ℝ}
    (hg : Continuous g) {B L : ℝ} (hL0 : 0 ≤ L) (hB : ∀ ξ, |g (ξ, 0)| ≤ B)
    (hL : ∀ ξ, IsPLip (fun a => g (ξ, a)) L 1) :
    W2.ConvP (fun n => P.PJ (ι n) (κ n)) (fun n q => empM (P.pairLs s q)) P.limJL g := by
  have := P.pL
  have := P.pR
  intro t ht
  set Sg := P.fp.QR with hSg
  set T := -P.fp.χR with hT
  have hok : SOk S.YL T := P.fp.sokL
  have hgb : ∀ ξ v, |g (ξ, v)| ≤ (B + L) + 2 * L * ‖v‖ ^ 2 := fun ξ v => plip_growth hL0 (hB ξ) (hL ξ) v
  have hL2 : 0 ≤ 2 * L := by positivity
  have hm := memLp_barQ P.FL Sg P.PL hok hg hL2 hgb Z.mL
  have hbm : Measurable (barJ P.FL Sg T g) :=
    (RowSide.stronglyMeasurable_rowE Sg (cont_gsol P.FL T hg)).measurable
  set Q := fun n => P.cst Z.hα 0 (Z.hnp n) (one_le_card (ι n)) with hQ
  have hsc : ∀ n, SameScalars (Q n) (Q 0) := fun n => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hsq : Tendsto (fun n => Real.sqrt (Q n).s) atTop atTop := by
    simp only [Est.Consts.s]
    exact Real.tendsto_sqrt_atTop.comp (Real.tendsto_sqrt_atTop.comp Z.hn)
  have : Nonempty K := Z.hA.to_type
  refine (conv_good (PW := fun n => (Measure.pi fun _ : ι n => P.PL).prod (Measure.pi fun _ : κ n => P.PR))
    (PG := fun n => gaussPi (NC (ι n) (κ n) K + 1))
    (X := fun n q => (Fintype.card (ι n) : ℝ)⁻¹ * ∑ i, g (P.pairLs s q i))
    (Y := fun n w => (Fintype.card (ι n) : ℝ)⁻¹ * ∑ i, barJ P.FL Sg T g (w.1 i))
    (c := ∫ x, barJ P.FL Sg T g x ∂P.PL)
    (fun n => ?_) (fun n => ?_) (fun n w => ?_) (fun ε hε => ?_) (fun t ht => lln_inL Z hm t ht) ht).congr
    fun n => ?_
  · exact (continuous_const.mul (continuous_finsetSum _ fun i _ =>
      hg.comp (P.continuous_pairLs s i))).measurable
  · exact (Finset.measurable_sum _ fun i _ =>
      hbm.comp ((measurable_pi_apply i).comp measurable_fst)).const_mul _
  · have hc : Continuous fun z => (Fintype.card (ι n) : ℝ)⁻¹ * ∑ i, g (P.pairLs s (w, z) i) :=
      continuous_const.mul (continuous_finsetSum _ fun i _ =>
        hg.comp ((P.continuous_pairLs s i).comp (continuous_const.prodMk continuous_id)))
    exact ((P.inst P.fp w.1 w.2).core.pg_comp_X (Real.sqrt s) (Real.sqrt (1 - s))
      (pg_rowavg w.1 (Sum.inl : ι n → ι n ⊕ κ n) hL2 hgb)).integrable hc.aestronglyMeasurable
  · obtain ⟨d, hd1, hd⟩ := (((P.tendsto_errG P.fp 0).eventually (ge_mem_nhds hε)).and
      (eventually_gt_atTop 0)).exists
    set C := 2 * (L * (4 + 2) * P.Mo P.fp d) + P.rateE P.fp (Q 0) d _ _ (plA_L hL0 (by norm_num : (0:ℝ) ≤ 4)) 
      (plB_L (K := K) hL0 (by norm_num : (0:ℝ) ≤ 4)) with hC
    refine ⟨fun n => {w | P.GoodS P.fp (Q n) d w}, fun n => C / Real.sqrt (Q n).s,
      tendsto_const_nhds.div_atTop hsq,
      Eventually.of_forall fun n => (P.goodS_prob P.fp (Q n) rfl Z.mL Z.mR hd).trans
        (le_trans le_self_add hd1), fun n w hw => ?_⟩
    have h := (P.rates_msr (P.cst_hyps Z.hα 0 (Z.hnp n) (one_le_card (ι n))) Z.hA P.fp_spec hd.le
      (ξ := w.1) (ς := w.2) hw).plipL s hs (fun i a => g (w.1 i, a)) (fun _ => 1) L 4 hL0 (by norm_num)
      (fun _ => zero_le_one) (fun i => hL (w.1 i)) rms_one
    rw [P.rateE_congr P.fp (hsc n)] at h
    have e : ∫ z, (Fintype.card (ι n) : ℝ)⁻¹ * ∑ i, g (w.1 i,
        rowL (Sum.inl i) ((P.inst P.fp w.1 w.2).core.X (θs 0 z))) ∂(gaussPi (NC (ι n) (κ n) K + 1)) =
        (Fintype.card (ι n) : ℝ)⁻¹ * ∑ i, barJ P.FL Sg T g (w.1 i) := by
      simp_rw [P.xL_eq P.fp w.1 w.2]
      exact mean_sideQ P.FL Sg hok hg hL2 hgb w.1 (P.inst P.fp w.1 w.2) Sum.inl
        (fun i => (P.inst P.fp w.1 w.2).noiseCov_ur (Sum.inl i))
    rw [e] at h
    exact h
  · have eI : ∫ q, g q ∂P.limJL = ∫ x, barJ P.FL Sg T g x ∂P.PL :=
      integral_lawQ P.FL Sg P.PL hok hg hL2 hgb Z.mL
    simp only [integral_empM' _ hg.measurable, eI]

/-- **`thm:obs-w2`(i)–(ii) for an MSR action at `s ∈ [0,1]`, `L`-rows, jointly with the row inputs.** -/
theorem rowConvL (Z : P.Sizes ι κ) {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) :
    RowConv (fun n => P.PJ (ι n) (κ n)) (fun n q => P.pairLs s q) P.limJL P.PL (1 * P.H4 P.fp) := by
  have := P.pL
  have := P.pR
  have hα := Z.hα
  have key : ∀ n, Integrable (fun q => ((Fintype.card (ι n) : ℝ)⁻¹ * ∑ i, ‖(P.pairLs s q i).2‖ ^ 2) ^ 2)
      (P.PJ (ι n) (κ n)) ∧
      ∫ q, ((Fintype.card (ι n) : ℝ)⁻¹ * ∑ i, ‖(P.pairLs s q i).2‖ ^ 2) ^ 2 ∂(P.PJ (ι n) (κ n)) ≤
        1 * P.H4 P.fp := fun n => by
    set Q := P.cst Z.hα 0 (Z.hnp n) (one_le_card (ι n)) with hQ
    have hn : (0:ℝ) < Fintype.card (ι n) := nR_pos Q
    have hp : (0:ℝ) < Fintype.card (κ n) := pR_pos Q
    obtain ⟨hI, hM⟩ := P.X4_total (Q := Q) rfl Z.mL Z.mR hs
    have hpt : ∀ q : ((ι n → ΞL) × (κ n → ΞR)) × (Fin (NC (ι n) (κ n) K + 1) → ℝ),
        ((Fintype.card (ι n) : ℝ)⁻¹ * ∑ i, ‖(P.pairLs s q i).2‖ ^ 2) ^ 2 ≤
        1 * (‖(P.inst P.fp q.1.1 q.1.2).core.X (θs s q.2)‖ ^ 2 / Fintype.card (ι n)) ^ 2 := fun q => by
      have h1 : ∑ i, ‖(P.pairLs s q i).2‖ ^ 2 ≤ ‖(P.inst P.fp q.1.1 q.1.2).core.X (θs s q.2)‖ ^ 2 := by
        rw [← sum_norm_rowL_sq, Fintype.sum_sum_type]
        exact le_add_of_nonneg_right (sum_nonneg fun _ _ => sq_nonneg _)
      have h2 := pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left h1
        (inv_nonneg.2 (Nat.cast_nonneg (Fintype.card (ι n))))) 2
      refine h2.trans (le_of_eq ?_)
      rw [one_mul]; congr 1; ring
    have hc : Continuous fun q : ((ι n → ΞL) × (κ n → ΞR)) × (Fin (NC (ι n) (κ n) K + 1) → ℝ) =>
        ((Fintype.card (ι n) : ℝ)⁻¹ * ∑ i, ‖(P.pairLs s q i).2‖ ^ 2) ^ 2 :=
      (continuous_const.mul (continuous_finsetSum _ fun i _ =>
        (continuous_snd.comp (P.continuous_pairLs s i)).norm.pow 2)).pow 2
    have hi := (hI.const_mul (1)).mono' hc.measurable.aestronglyMeasurable (ae_of_all _ fun q => by
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]; exact hpt q)
    refine ⟨hi, (integral_mono hi (hI.const_mul (1)) hpt).trans ?_⟩
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left hM (by positivity)
  have hsq : Integrable (fun a => ‖a‖ ^ 2) (P.limJL.map Prod.snd) := by
    have e : P.limJL.map Prod.snd = P.limL := lawJ_snd P.FL _ _ P.PL
    rw [e]
    exact sq_of_one (integrable_sq_lawF P.FL (P.fp.QR) P.PL P.fp.sokL Z.mL)
  have hmeas : ∀ n i, Measurable fun q : ((ι n → ΞL) × (κ n → ΞR)) × (Fin (NC (ι n) (κ n) K + 1) → ℝ) =>
      P.pairLs s q i := fun n i =>
    ((measurable_pi_apply i).comp (measurable_fst.comp measurable_fst)).prodMk
      ((rowL _).continuous.comp (P.continuous_Xs P.fp s)).measurable
  have hinp : ∀ n i, MeasurePreserving (fun q : ((ι n → ΞL) × (κ n → ΞR)) ×
      (Fin (NC (ι n) (κ n) K + 1) → ℝ) => q.1.1 i) (P.PJ (ι n) (κ n)) P.PL := fun n i =>
    (((measurePreserving_eval (fun _ : ι n => P.PL) i).comp
      (measurePreserving_fst (μ := Measure.pi fun _ : ι n => P.PL) (ν := Measure.pi fun _ : κ n => P.PR)))).comp
      (measurePreserving_fst (ν := gaussPi (NC (ι n) (κ n) K + 1)))
  have hlln : ∀ Y : ΞL → ℝ, MemLp Y 2 P.PL → ∀ t : ℝ, 0 < t → Tendsto (fun n => P.PJ (ι n) (κ n)
      {q | t ≤ |(Fintype.card (ι n) : ℝ)⁻¹ * ∑ i, Y (q.1.1 i) - ∫ x, Y x ∂P.PL|}) atTop (𝓝 0) :=
    fun Y hY t ht => tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (lln_inL Z hY t ht)
      (fun _ => bot_le) fun n => prod_fst_le ((Measure.pi fun _ : ι n => P.PL).prod
        (Measure.pi fun _ : κ n => P.PR)) (gaussPi (NC (ι n) (κ n) K + 1))
        {w | t ≤ |(Fintype.card (ι n) : ℝ)⁻¹ * ∑ i, Y (w.1 i) - ∫ x, Y x ∂P.PL|}
  exact
  { pr := fun n => P.PJ_prob
    pJ := inferInstance
    fst := lawJ_fst P.FL _ _ P.PL
    sq := hsq
    meas := hmeas
    inp := hinp
    lln := hlln
    conv := fun g B L hg hL0 hB hL => convSL Z hs hg hL0 hB hL
    int4 := fun n => (key n).1
    mom4 := fun n => (key n).2 }

/-- **Joint row averages at `s`, `R`-rows**: `g` is continuous, `g(ξ, 0)` is bounded, and `g(ξ, ·)` is
pseudo-Lipschitz uniformly in `ξ`. -/
theorem convSR (Z : P.Sizes ι κ) {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) {g : ΞR × EuclideanSpace ℝ K → ℝ}
    (hg : Continuous g) {B L : ℝ} (hL0 : 0 ≤ L) (hB : ∀ ξ, |g (ξ, 0)| ≤ B)
    (hL : ∀ ξ, IsPLip (fun a => g (ξ, a)) L 1) :
    W2.ConvP (fun n => P.PJ (ι n) (κ n)) (fun n q => empM (P.pairRs s q)) P.limJR g := by
  have := P.pL
  have := P.pR
  intro t ht
  set Sg := P.α • P.fp.QL with hSg
  set T := -(P.α • P.fp.χL) with hT
  have hok : SOk S.YR T := P.fp.sokR P.α
  have hgb : ∀ ξ v, |g (ξ, v)| ≤ (B + L) + 2 * L * ‖v‖ ^ 2 := fun ξ v => plip_growth hL0 (hB ξ) (hL ξ) v
  have hL2 : 0 ≤ 2 * L := by positivity
  have hm := memLp_barQ P.FR Sg P.PR hok hg hL2 hgb Z.mR
  have hbm : Measurable (barJ P.FR Sg T g) :=
    (RowSide.stronglyMeasurable_rowE Sg (cont_gsol P.FR T hg)).measurable
  set Q := fun n => P.cst Z.hα 0 (Z.hnp n) (one_le_card (ι n)) with hQ
  have hsc : ∀ n, SameScalars (Q n) (Q 0) := fun n => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hsq : Tendsto (fun n => Real.sqrt (Q n).s) atTop atTop := by
    simp only [Est.Consts.s]
    exact Real.tendsto_sqrt_atTop.comp (Real.tendsto_sqrt_atTop.comp Z.hn)
  have : Nonempty K := Z.hA.to_type
  refine (conv_good (PW := fun n => (Measure.pi fun _ : ι n => P.PL).prod (Measure.pi fun _ : κ n => P.PR))
    (PG := fun n => gaussPi (NC (ι n) (κ n) K + 1))
    (X := fun n q => (Fintype.card (κ n) : ℝ)⁻¹ * ∑ i, g (P.pairRs s q i))
    (Y := fun n w => (Fintype.card (κ n) : ℝ)⁻¹ * ∑ i, barJ P.FR Sg T g (w.2 i))
    (c := ∫ x, barJ P.FR Sg T g x ∂P.PR)
    (fun n => ?_) (fun n => ?_) (fun n w => ?_) (fun ε hε => ?_) (fun t ht => lln_inR Z hm t ht) ht).congr
    fun n => ?_
  · exact (continuous_const.mul (continuous_finsetSum _ fun i _ =>
      hg.comp (P.continuous_pairRs s i))).measurable
  · exact (Finset.measurable_sum _ fun i _ =>
      hbm.comp ((measurable_pi_apply i).comp measurable_snd)).const_mul _
  · have hc : Continuous fun z => (Fintype.card (κ n) : ℝ)⁻¹ * ∑ i, g (P.pairRs s (w, z) i) :=
      continuous_const.mul (continuous_finsetSum _ fun i _ =>
        hg.comp ((P.continuous_pairRs s i).comp (continuous_const.prodMk continuous_id)))
    exact ((P.inst P.fp w.1 w.2).core.pg_comp_X (Real.sqrt s) (Real.sqrt (1 - s))
      (pg_rowavg w.2 (Sum.inr : κ n → ι n ⊕ κ n) hL2 hgb)).integrable hc.aestronglyMeasurable
  · obtain ⟨d, hd1, hd⟩ := (((P.tendsto_errG P.fp 0).eventually (ge_mem_nhds hε)).and
      (eventually_gt_atTop 0)).exists
    set C := 2 * (L * (4 + 2 * Real.sqrt P.α) * P.Mo P.fp d) + P.rateE P.fp (Q 0) d _ _ (plA_R Z.hα.le hL0 (by norm_num : (0:ℝ) ≤ 4)) 
      (plB_R (K := K) Z.hα.le hL0 (by norm_num : (0:ℝ) ≤ 4)) with hC
    refine ⟨fun n => {w | P.GoodS P.fp (Q n) d w}, fun n => C / Real.sqrt (Q n).s,
      tendsto_const_nhds.div_atTop hsq,
      Eventually.of_forall fun n => (P.goodS_prob P.fp (Q n) rfl Z.mL Z.mR hd).trans
        (le_trans le_self_add hd1), fun n w hw => ?_⟩
    have hα : (Fintype.card (ι n) : ℝ) / (Fintype.card (κ n) : ℝ) = P.α := np_ratio (Q n)
    have h := (P.rates_msr (P.cst_hyps Z.hα 0 (Z.hnp n) (one_le_card (ι n))) Z.hA P.fp_spec hd.le
      (ξ := w.1) (ς := w.2) hw).plipR s hs (fun i a => g (w.2 i, a)) (fun _ => 1) L 4 hL0 (by norm_num)
      (fun _ => zero_le_one) (fun i => hL (w.2 i)) rms_one
    rw [P.rateE_congr P.fp (hsc n)] at h
    have e : ∫ z, (Fintype.card (κ n) : ℝ)⁻¹ * ∑ i, g (w.2 i,
        rowL (Sum.inr i) ((P.inst P.fp w.1 w.2).core.X (θs 0 z))) ∂(gaussPi (NC (ι n) (κ n) K + 1)) =
        (Fintype.card (κ n) : ℝ)⁻¹ * ∑ i, barJ P.FR Sg T g (w.2 i) := by
      simp_rw [P.xR_eq P.fp w.1 w.2 hα]
      exact mean_sideQ P.FR Sg hok hg hL2 hgb w.2 (P.inst P.fp w.1 w.2) Sum.inr
        (fun i => by rw [hSg, ← hα]; exact (P.inst P.fp w.1 w.2).noiseCov_ur (Sum.inr i))
    rw [e] at h
    exact h
  · have eI : ∫ q, g q ∂P.limJR = ∫ x, barJ P.FR Sg T g x ∂P.PR :=
      integral_lawQ P.FR Sg P.PR hok hg hL2 hgb Z.mR
    simp only [integral_empM' _ hg.measurable, eI]

/-- **`thm:obs-w2`(i)–(ii) for an MSR action at `s ∈ [0,1]`, `R`-rows, jointly with the row inputs.** -/
theorem rowConvR (Z : P.Sizes ι κ) {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) :
    RowConv (fun n => P.PJ (ι n) (κ n)) (fun n q => P.pairRs s q) P.limJR P.PR (P.α ^ 2 * P.H4 P.fp) := by
  have := P.pL
  have := P.pR
  have hα := Z.hα
  have key : ∀ n, Integrable (fun q => ((Fintype.card (κ n) : ℝ)⁻¹ * ∑ i, ‖(P.pairRs s q i).2‖ ^ 2) ^ 2)
      (P.PJ (ι n) (κ n)) ∧
      ∫ q, ((Fintype.card (κ n) : ℝ)⁻¹ * ∑ i, ‖(P.pairRs s q i).2‖ ^ 2) ^ 2 ∂(P.PJ (ι n) (κ n)) ≤
        P.α ^ 2 * P.H4 P.fp := fun n => by
    set Q := P.cst Z.hα 0 (Z.hnp n) (one_le_card (ι n)) with hQ
    have hn : (0:ℝ) < Fintype.card (ι n) := nR_pos Q
    have hp : (0:ℝ) < Fintype.card (κ n) := pR_pos Q
    obtain ⟨hI, hM⟩ := P.X4_total (Q := Q) rfl Z.mL Z.mR hs
    have hpt : ∀ q : ((ι n → ΞL) × (κ n → ΞR)) × (Fin (NC (ι n) (κ n) K + 1) → ℝ),
        ((Fintype.card (κ n) : ℝ)⁻¹ * ∑ i, ‖(P.pairRs s q i).2‖ ^ 2) ^ 2 ≤
        P.α ^ 2 * (‖(P.inst P.fp q.1.1 q.1.2).core.X (θs s q.2)‖ ^ 2 / Fintype.card (ι n)) ^ 2 := fun q => by
      have h1 : ∑ i, ‖(P.pairRs s q i).2‖ ^ 2 ≤ ‖(P.inst P.fp q.1.1 q.1.2).core.X (θs s q.2)‖ ^ 2 := by
        rw [← sum_norm_rowL_sq, Fintype.sum_sum_type]
        exact le_add_of_nonneg_left (sum_nonneg fun _ _ => sq_nonneg _)
      have h2 := pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left h1
        (inv_nonneg.2 (Nat.cast_nonneg (Fintype.card (κ n))))) 2
      refine h2.trans (le_of_eq ?_)
      rw [Z.hnp n]; field_simp
    have hc : Continuous fun q : ((ι n → ΞL) × (κ n → ΞR)) × (Fin (NC (ι n) (κ n) K + 1) → ℝ) =>
        ((Fintype.card (κ n) : ℝ)⁻¹ * ∑ i, ‖(P.pairRs s q i).2‖ ^ 2) ^ 2 :=
      (continuous_const.mul (continuous_finsetSum _ fun i _ =>
        (continuous_snd.comp (P.continuous_pairRs s i)).norm.pow 2)).pow 2
    have hi := (hI.const_mul (P.α ^ 2)).mono' hc.measurable.aestronglyMeasurable (ae_of_all _ fun q => by
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]; exact hpt q)
    refine ⟨hi, (integral_mono hi (hI.const_mul (P.α ^ 2)) hpt).trans ?_⟩
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left hM (by positivity)
  have hsq : Integrable (fun a => ‖a‖ ^ 2) (P.limJR.map Prod.snd) := by
    have e : P.limJR.map Prod.snd = P.limR := lawJ_snd P.FR _ _ P.PR
    rw [e]
    exact sq_of_one (integrable_sq_lawF P.FR (P.α • P.fp.QL) P.PR (P.fp.sokR P.α) Z.mR)
  have hmeas : ∀ n i, Measurable fun q : ((ι n → ΞL) × (κ n → ΞR)) × (Fin (NC (ι n) (κ n) K + 1) → ℝ) =>
      P.pairRs s q i := fun n i =>
    ((measurable_pi_apply i).comp (measurable_snd.comp measurable_fst)).prodMk
      ((rowL _).continuous.comp (P.continuous_Xs P.fp s)).measurable
  have hinp : ∀ n i, MeasurePreserving (fun q : ((ι n → ΞL) × (κ n → ΞR)) ×
      (Fin (NC (ι n) (κ n) K + 1) → ℝ) => q.1.2 i) (P.PJ (ι n) (κ n)) P.PR := fun n i =>
    (((measurePreserving_eval (fun _ : κ n => P.PR) i).comp
      (measurePreserving_snd (μ := Measure.pi fun _ : ι n => P.PL) (ν := Measure.pi fun _ : κ n => P.PR)))).comp
      (measurePreserving_fst (ν := gaussPi (NC (ι n) (κ n) K + 1)))
  have hlln : ∀ Y : ΞR → ℝ, MemLp Y 2 P.PR → ∀ t : ℝ, 0 < t → Tendsto (fun n => P.PJ (ι n) (κ n)
      {q | t ≤ |(Fintype.card (κ n) : ℝ)⁻¹ * ∑ i, Y (q.1.2 i) - ∫ x, Y x ∂P.PR|}) atTop (𝓝 0) :=
    fun Y hY t ht => tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (lln_inR Z hY t ht)
      (fun _ => bot_le) fun n => prod_fst_le ((Measure.pi fun _ : ι n => P.PL).prod
        (Measure.pi fun _ : κ n => P.PR)) (gaussPi (NC (ι n) (κ n) K + 1))
        {w | t ≤ |(Fintype.card (κ n) : ℝ)⁻¹ * ∑ i, Y (w.2 i) - ∫ x, Y x ∂P.PR|}
  exact
  { pr := fun n => P.PJ_prob
    pJ := inferInstance
    fst := lawJ_fst P.FR _ _ P.PR
    sq := hsq
    meas := hmeas
    inp := hinp
    lln := hlln
    conv := fun g B L hg hL0 hB hL => convSR Z hs hg hL0 hB hL
    int4 := fun n => (key n).1
    mom4 := fun n => (key n).2 }

end Seq

end PopProb

end FrozenCGMT.MSR
