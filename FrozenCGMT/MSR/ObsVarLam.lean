/-
**`cor:obs-smooth`, variance part, in the paper's form: the factor `‖ξ‖/√n` inside the `x`-bounds.**

`MSR/ObsVarXi` proves the `L²` transfer `E_{w,g}[(ζ_w(x_s) − E_g ζ_w(x_0))²] ≤ C/n` for observables `ζ_w` whose bounds
on `∇_xζ_w`, `∇²_xζ_w` are uniform in the row inputs `w`. Here the bounds are those of `cor:obs-smooth`:

  `‖∇ζ_w(z)‖ ≤ C_ζ/√n (1 + ‖z‖/√n + λ(w))^q`,  `‖∇²ζ_w(z)‖ ≤ C_ζ/n (1 + ‖z‖/√n + λ(w))^q`,

for a row-input function `λ ≥ 0` with `E(1 + λ)^{8q} < ∞` (`λ = ‖ξ‖/√n` in the paper; see `MSR/ObsXiNorm`, `lamH`).
For fixed `w`, `ζ_w` has the uniform bounds with `C_ζ(1 + λ(w))^q`, since `1 + a + λ ≤ (1 + a)(1 + λ)`. The quenched
bounds are then multiplied by `Λ(w) = (1 + λ(w))^{2q}`, and Hölder's inequality is applied term by term. This needs a
fourth-moment bound on the deviations of the row averages, `E δ⁴ ≤ C/n²` (`int_devSum_four`), and `E‖∇f(0;ξ)‖^{32(q+1)}`.

* `memLp_rE_p`, `memLp_rows4`: the row functions `y_Q`, `y_χ` are in `L⁴` if `‖∇f(0;ξ)‖² ∈ L⁴`.
* `int_devSum_four`: `E δ⁴ ≤ v_{S,4}/n²` for i.i.d. rows.
* **`PopProb.obs_L2_transfer_ann_lam`**: the annealed `L²` transfer, for every `s ∈ [0, 1]`.
* **`PopProb.obs_L2_var_tail_ann_lam`**: given `Var_w(E_g ζ_w(x_0)) ≤ V₀/n`, the variance bound and the Chebyshev tail.
-/
import FrozenCGMT.MSR.ObsVarXi
import FrozenCGMT.MSR.MasksAnn
import FrozenCGMT.MSR.ObsXiNorm

open Matrix Finset RealInnerProductSpace FrozenCGMT.Gauss MeasureTheory WithLp ProbabilityTheory
open FrozenCGMT.Bridge FrozenCGMT.Annealed
open FrozenCGMT.Est (Consts)
open scoped ENNReal

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1600000

namespace FrozenCGMT.MSR

/-! ### Row functions in `L⁴` and the fourth moment of the deviations -/

section Four

variable {K τ : Type*} [Fintype K] [DecidableEq K] [Fintype τ]
variable {Ξ : Type*} [TopologicalSpace Ξ] [MeasurableSpace Ξ] [OpensMeasurableSpace Ξ] [SecondCountableTopology Ξ]

/-- `memLp_rE` for every exponent. -/
lemma memLp_rE_p (Sg : Matrix K K ℝ) (P : Measure Ξ) [IsProbabilityMeasure P] {Φ : Ξ → EuclideanSpace ℝ K → ℝ}
    (hΦ : Continuous (fun p : Ξ × EuclideanSpace ℝ K => Φ p.1 p.2)) {h : Ξ → ℝ} {p : ℝ≥0∞} (hh : MemLp h p P)
    {c₁ c₂ : ℝ} (hc₂ : 0 ≤ c₂) (hb : ∀ ξ z, |Φ ξ z| ≤ c₁ + c₂ * ‖z‖ ^ 2 + h ξ) : MemLp (rE Sg Φ) p P := by
  set G := multivariateGaussian (0 : EuclideanSpace ℝ K) Sg
  set m2 := ∫ z, ‖z‖ ^ 2 ∂G
  have hmeas : StronglyMeasurable (rE Sg Φ) := RowSide.stronglyMeasurable_rowE Sg hΦ
  have hbd : ∀ ξ, ‖rE Sg Φ ξ‖ ≤ (c₁ + c₂ * m2) + h ξ := fun ξ => by
    have hq : Integrable (fun z : EuclideanSpace ℝ K => c₂ * ‖z‖ ^ 2) G := (integrable_normSq_gauss Sg).const_mul _
    have hi : Integrable (fun z : EuclideanSpace ℝ K => (c₁ + c₂ * ‖z‖ ^ 2) + h ξ) G :=
      ((integrable_const _).add hq).add (integrable_const _)
    refine (norm_integral_le_of_norm_le hi (Filter.Eventually.of_forall fun z => ?_)).trans
      (le_of_eq ?_)
    · rw [Real.norm_eq_abs]; exact hb ξ z
    · have hi1 : Integrable (fun z : EuclideanSpace ℝ K => c₁ + c₂ * ‖z‖ ^ 2) G := (integrable_const c₁).add hq
      rw [integral_add (f := fun z : EuclideanSpace ℝ K => c₁ + c₂ * ‖z‖ ^ 2) (g := fun _ => h ξ) hi1
        (integrable_const (h ξ)), integral_add (f := fun _ => c₁) (g := fun z : EuclideanSpace ℝ K => c₂ * ‖z‖ ^ 2)
        (integrable_const c₁) hq, integral_const_mul]
      simp [m2, G]
  have hg : MemLp (fun ξ => (c₁ + c₂ * m2) + h ξ) p P := (memLp_const _).add hh
  refine hg.mono hmeas.aestronglyMeasurable (Filter.Eventually.of_forall fun ξ => ?_)
  exact (hbd ξ).trans (Real.le_norm_self _)

variable {Y : Lay K} (F : RowFam Ξ Y τ) (P : Measure Ξ) (Sg T : Matrix K K ℝ)

/-- The row functions are in `L⁴` if `‖∇f(0;ξ)‖² ∈ L⁴`. -/
lemma memLp_rows4 [IsProbabilityMeasure P] (hT : SOk Y T) (h4 : MemLp (g0sq F) 4 P) :
    (∀ a b, MemLp (F.yQ Sg T a b) 4 P) ∧ ∀ a b, MemLp (F.yχ Sg T a b) 4 P := by
  refine ⟨fun a b => ?_, fun a b => ?_⟩
  · exact memLp_rE_p Sg P (F.cont_mul T a b) (h4.const_mul (2 * F.κr T ^ 2)) (c₁ := 0) (c₂ := 2 * F.κr T ^ 2)
      (by positivity) fun ξ z => F.abs_mul_le hT ξ z a b
  · exact memLp_rE_p Sg P (F.continuous_rE hT a b) (memLp_const (0:ℝ)) (c₁ := F.κr T) (c₂ := 0) le_rfl
      fun ξ z => by simpa using F.abs_rE_le hT ξ z a b

/-- The central fourth moment. -/
noncomputable def c4 (f : Ξ → ℝ) : ℝ := ∫ x, (f x - ∫ y, f y ∂P) ^ 4 ∂P

/-- The constant of `int_devSum_four`. -/
noncomputable def vS4 : ℝ :=
  64 * (Fintype.card K : ℝ) ^ 6 * (∑ ab : K × K, 3 * (c4 P (F.yQ Sg T ab.1 ab.2) + c4 P (F.yχ Sg T ab.1 ab.2))) +
    24 * c4 P (g0sq F)

lemma sum_pow4_le {α : Type*} {s : Finset α} {u : α → ℝ} (hu : ∀ a ∈ s, 0 ≤ u a) :
    (∑ a ∈ s, u a) ^ 4 ≤ (s.card : ℝ) ^ 3 * ∑ a ∈ s, u a ^ 4 := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  have h := pow_sum_div_card_le_sum_pow hu 3
  have hc : (0:ℝ) < s.card := by exact_mod_cast hs.card_pos
  rw [div_le_iff₀ (by positivity), show (3:ℕ) + 1 = 4 from rfl] at h
  linarith [h, mul_comm (∑ a ∈ s, u a ^ 4) ((s.card : ℝ) ^ 3)]

lemma pow_four_add_le (x y : ℝ) : (x + y) ^ 4 ≤ 8 * x ^ 4 + 8 * y ^ 4 := by
  have h := sub_pow_four_le x (-y)
  rw [sub_neg_eq_add] at h
  have e : (-y) ^ 4 = y ^ 4 := by ring
  linarith

/-- **`E δ⁴ ≤ v_{S,4}/n²`** for i.i.d. rows. -/
theorem int_devSum_four {σ : Type*} [Fintype σ] [Nonempty σ] [IsProbabilityMeasure P] (hT : SOk Y T)
    (h4 : MemLp (g0sq F) 4 P) :
    Integrable (fun ξ => devSum F P Sg T ξ ^ 4) (Measure.pi fun _ : σ => P) ∧
      ∫ ξ, devSum F P Sg T ξ ^ 4 ∂(Measure.pi fun _ : σ => P) ≤ vS4 F P Sg T / (Fintype.card σ : ℝ) ^ 2 := by
  obtain ⟨hQ, hχ⟩ := memLp_rows4 F P Sg T hT h4
  have h2 : MemLp (g0sq F) 2 P := h4.mono_exponent (by norm_num)
  set μ := Measure.pi fun _ : σ => P
  have hn : (0 : ℝ) < Fintype.card σ := by exact_mod_cast Fintype.card_pos
  have mQ : ∀ ab : K × K, Measurable (F.yQ Sg T ab.1 ab.2) := fun ab =>
    (RowSide.stronglyMeasurable_rowE Sg (F.cont_mul T ab.1 ab.2)).measurable
  have mχ : ∀ ab : K × K, Measurable (F.yχ Sg T ab.1 ab.2) := fun ab =>
    (RowSide.stronglyMeasurable_rowE Sg (F.continuous_rE hT ab.1 ab.2)).measurable
  have iQ : ∀ ab : K × K, Integrable (fun ξ : σ → Ξ => dev P (F.yQ Sg T ab.1 ab.2) ξ ^ 4) μ := fun ab =>
    Frozen.integrable_pow4 (PopProb.memLp_dev4 P (hQ ab.1 ab.2))
  have iχ : ∀ ab : K × K, Integrable (fun ξ : σ → Ξ => dev P (F.yχ Sg T ab.1 ab.2) ξ ^ 4) μ := fun ab =>
    Frozen.integrable_pow4 (PopProb.memLp_dev4 P (hχ ab.1 ab.2))
  have i0 : Integrable (fun ξ : σ → Ξ => dev P (g0sq F) ξ ^ 4) μ :=
    Frozen.integrable_pow4 (PopProb.memLp_dev4 P h4)
  have fQ : ∀ ab : K × K, ∫ ξ, dev P (F.yQ Sg T ab.1 ab.2) ξ ^ 4 ∂μ ≤ 3 * c4 P (F.yQ Sg T ab.1 ab.2) / (Fintype.card σ : ℝ) ^ 2 :=
    fun ab => Frozen.dev_four_le P (mQ ab) (hQ ab.1 ab.2)
  have fχ : ∀ ab : K × K, ∫ ξ, dev P (F.yχ Sg T ab.1 ab.2) ξ ^ 4 ∂μ ≤ 3 * c4 P (F.yχ Sg T ab.1 ab.2) / (Fintype.card σ : ℝ) ^ 2 :=
    fun ab => Frozen.dev_four_le P (mχ ab) (hχ ab.1 ab.2)
  have f0 : ∫ ξ, dev P (g0sq F) ξ ^ 4 ∂μ ≤ 3 * c4 P (g0sq F) / (Fintype.card σ : ℝ) ^ 2 :=
    Frozen.dev_four_le P (continuous_g0sq F).measurable h4
  set kk : ℝ := (Fintype.card K : ℝ)
  set U : (σ → Ξ) → ℝ := fun ξ => 64 * kk ^ 6 * (∑ ab : K × K, (dev P (F.yQ Sg T ab.1 ab.2) ξ ^ 4 +
    dev P (F.yχ Sg T ab.1 ab.2) ξ ^ 4)) + 8 * dev P (g0sq F) ξ ^ 4
  have iS : Integrable (fun ξ : σ → Ξ => ∑ ab : K × K, (dev P (F.yQ Sg T ab.1 ab.2) ξ ^ 4 +
      dev P (F.yχ Sg T ab.1 ab.2) ξ ^ 4)) μ := integrable_finsetSum _ fun ab _ => (iQ ab).add (iχ ab)
  have iU : Integrable U μ := (iS.const_mul _).add (i0.const_mul 8)
  have hpt : ∀ ξ, devSum F P Sg T ξ ^ 4 ≤ U ξ := fun ξ => by
    set u : K × K → ℝ := fun ab => |dev P (F.yQ Sg T ab.1 ab.2) ξ| + |dev P (F.yχ Sg T ab.1 ab.2) ξ|
    have hu0 : ∀ ab ∈ (univ : Finset (K × K)), 0 ≤ u ab := fun ab _ => by positivity
    have hpm := sum_pow4_le (s := (univ : Finset (K × K))) hu0
    have hc : ((univ : Finset (K × K)).card : ℝ) = kk ^ 2 := by
      rw [card_univ, Fintype.card_prod]; push_cast; ring
    rw [hc] at hpm
    have hu4 : ∀ ab, u ab ^ 4 ≤ 8 * dev P (F.yQ Sg T ab.1 ab.2) ξ ^ 4 + 8 * dev P (F.yχ Sg T ab.1 ab.2) ξ ^ 4 :=
      fun ab => by
        have h := pow_four_add_le |dev P (F.yQ Sg T ab.1 ab.2) ξ| |dev P (F.yχ Sg T ab.1 ab.2) ξ|
        rwa [(by decide : Even 4).pow_abs, (by decide : Even 4).pow_abs] at h
    have hsum : ∑ ab, u ab ^ 4 ≤ 8 * ∑ ab : K × K, (dev P (F.yQ Sg T ab.1 ab.2) ξ ^ 4 +
        dev P (F.yχ Sg T ab.1 ab.2) ξ ^ 4) := by
      rw [mul_sum]; exact sum_le_sum fun ab _ => by linarith [hu4 ab]
    have hd := pow_four_add_le (∑ ab, u ab) |dev P (g0sq F) ξ|
    rw [(by decide : Even 4).pow_abs] at hd
    have e : devSum F P Sg T ξ = ∑ ab, u ab + |dev P (g0sq F) ξ| := rfl
    rw [e]
    have hk6 : (kk ^ 2) ^ 3 = kk ^ 6 := by ring
    rw [hk6] at hpm
    have hk0 : 0 ≤ kk ^ 6 := by positivity
    have h8 := mul_le_mul_of_nonneg_left hsum hk0
    simp only [U]
    linarith
  have hDm : AEStronglyMeasurable (fun ξ => devSum F P Sg T ξ ^ 4) μ :=
    (int_devSum F P Sg T (σ := σ) hT h2).1.aestronglyMeasurable.pow 4
  have iD : Integrable (fun ξ => devSum F P Sg T ξ ^ 4) μ :=
    iU.mono' hDm (Filter.Eventually.of_forall fun ξ => by
      rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (devSum_nonneg F P Sg T ξ) 4)]; exact hpt ξ)
  refine ⟨iD, (integral_mono iD iU hpt).trans ?_⟩
  set n2 : ℝ := (Fintype.card σ : ℝ) ^ 2
  have hn2 : 0 < n2 := by positivity
  have hS : ∀ ab : K × K, ∫ ξ, (dev P (F.yQ Sg T ab.1 ab.2) ξ ^ 4 + dev P (F.yχ Sg T ab.1 ab.2) ξ ^ 4) ∂μ ≤
      3 * (c4 P (F.yQ Sg T ab.1 ab.2) + c4 P (F.yχ Sg T ab.1 ab.2)) / n2 := fun ab => by
    rw [integral_add (iQ ab) (iχ ab)]
    have h1 := fQ ab; have h2 := fχ ab
    rw [mul_add, add_div]
    exact add_le_add h1 h2
  have eU : ∫ ξ, U ξ ∂μ = 64 * kk ^ 6 * ∑ ab : K × K, ∫ ξ, (dev P (F.yQ Sg T ab.1 ab.2) ξ ^ 4 +
      dev P (F.yχ Sg T ab.1 ab.2) ξ ^ 4) ∂μ + 8 * ∫ ξ, dev P (g0sq F) ξ ^ 4 ∂μ := by
    show ∫ ξ, (64 * kk ^ 6 * (∑ ab : K × K, (dev P (F.yQ Sg T ab.1 ab.2) ξ ^ 4 +
      dev P (F.yχ Sg T ab.1 ab.2) ξ ^ 4)) + 8 * dev P (g0sq F) ξ ^ 4) ∂μ = _
    have iab : ∀ ab ∈ (univ : Finset (K × K)), Integrable (fun ξ => dev P (F.yQ Sg T ab.1 ab.2) ξ ^ 4 +
        dev P (F.yχ Sg T ab.1 ab.2) ξ ^ 4) μ := fun ab _ => (iQ ab).add (iχ ab)
    rw [integral_add (iS.const_mul _) (i0.const_mul 8), integral_const_mul, integral_const_mul,
      integral_finsetSum _ iab]
  rw [eU]
  have hsum := sum_le_sum fun ab (_ : ab ∈ (univ : Finset (K × K))) => hS ab
  have hk0 : 0 ≤ 64 * kk ^ 6 := by positivity
  have h1 := mul_le_mul_of_nonneg_left hsum hk0
  have h3 := mul_le_mul_of_nonneg_left f0 (by norm_num : (0:ℝ) ≤ 8)
  have e : vS4 F P Sg T / n2 = 64 * kk ^ 6 * ∑ ab : K × K,
      3 * (c4 P (F.yQ Sg T ab.1 ab.2) + c4 P (F.yχ Sg T ab.1 ab.2)) / n2 +
        8 * (3 * c4 P (g0sq F) / n2) := by
    unfold vS4; rw [← sum_div]; ring
  rw [e]
  linarith

end Four

/-! ### Moments from a fourth moment -/

section Chain

lemma mom_chain {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {f : Ω → ℝ}
    (mf : AEStronglyMeasurable f μ) (f0 : ∀ x, 0 ≤ f x) (h4 : Integrable (fun x => f x ^ 4) μ) {M : ℝ}
    (hM : ∫ x, f x ^ 4 ∂μ ≤ M) :
    Integrable (fun x => f x ^ 2) μ ∧ ∫ x, f x ^ 2 ∂μ ≤ Real.sqrt M ∧
    Integrable f μ ∧ ∫ x, f x ∂μ ≤ Real.sqrt (Real.sqrt M) := by
  have hM0 : 0 ≤ M := (integral_nonneg fun x => by have := f0 x; positivity).trans hM
  have one2 : Integrable (fun _ : Ω => (1:ℝ) ^ 2) μ := integrable_const _
  have e4 : ∀ x, (f x ^ 2) ^ 2 = f x ^ 4 := fun x => by ring
  have c1 : ∫ _x, (1:ℝ) ^ 2 ∂μ ≤ 1 ^ 2 := by simp
  obtain ⟨i2, b2⟩ := cs_int (μ := μ) (f := fun x => f x ^ 2) (g := fun _ => 1) (mf.pow 2) aestronglyMeasurable_const (fun x => sq_nonneg (f x))
    (fun _ => zero_le_one) (h4.congr (ae_of_all _ fun x => (e4 x).symm)) one2 (Real.sqrt_nonneg M) zero_le_one
    (by simp_rw [e4]; rw [Real.sq_sqrt hM0]; exact hM) c1
  simp only [mul_one] at i2 b2
  obtain ⟨i1, b1⟩ := cs_int (μ := μ) (f := f) (g := fun _ => 1) mf aestronglyMeasurable_const f0 (fun _ => zero_le_one) i2 one2
    (Real.sqrt_nonneg (Real.sqrt M)) zero_le_one (by rw [Real.sq_sqrt (Real.sqrt_nonneg M)]; exact b2) c1
  simp only [mul_one] at i1 b1
  exact ⟨i2, b2, i1, b1⟩

lemma one_add_pow_le (a l : ℝ) (ha : 0 ≤ a) (hl : 0 ≤ l) (q : ℕ) :
    (1 + a + l) ^ q ≤ (1 + l) ^ q * (1 + a) ^ q := by
  rw [← mul_pow]
  exact pow_le_pow_left₀ (by positivity) (by nlinarith [mul_nonneg ha hl]) q

end Chain

/-! ### The `L²` transfer with the factor `λ(w)` -/

section Transfer

variable {ι κ K τ : Type*} [Fintype ι] [Fintype κ] [Fintype K] [Fintype τ]
  [DecidableEq ι] [DecidableEq κ] [DecidableEq K]
variable {ΞL ΞR : Type*} [TopologicalSpace ΞL] [MeasurableSpace ΞL] [OpensMeasurableSpace ΞL]
  [SecondCountableTopology ΞL] [TopologicalSpace ΞR] [MeasurableSpace ΞR] [OpensMeasurableSpace ΞR]
  [SecondCountableTopology ΞR]

local notation "nR" => (Fintype.card ι : ℝ)
local notation "pR" => (Fintype.card κ : ℝ)
local notation "θs" => Frozen.Core.thS
local notation "Sp" => EuclideanSpace ℝ ((ι ⊕ κ) × K)
local notation "W" => (ι → ΞL) × (κ → ΞR)

namespace PopProb

variable {S : Cols K} (P : PopProb S τ ΞL ΞR) (V : KP S)

/-- The good-event constant in `1/n`, for `C_ζ = 1`. -/
noncomputable def LamA (Q : Consts ι κ) (q : ℕ) : ℝ :=
  P.KVar V Q 1 * Real.sqrt (Real.sqrt (P.MoR V 1 (q + 1))) ^ 2 +
    2 * ((P.L0E V Q + P.L1E V Q * (Real.exp (P.Ko V Q 1) + 1)) * (2 * Real.sqrt (Real.sqrt (P.MoR V 1 (q + 1))))) ^ 2

/-- The good-event constant in `δ²`, for `C_ζ = 1`. -/
noncomputable def LamB (Q : Consts ι κ) (q : ℕ) : ℝ :=
  2 * (P.L1E V Q * (Real.exp (P.Ko V Q 1) + 1) * (2 * Real.sqrt (Real.sqrt (P.MoR V 1 (q + 1))))) ^ 2

/-- The bound on `E M_w⁴`. -/
noncomputable def DMw4 (Q : Consts ι κ) (q : ℕ) : ℝ :=
  8 * P.aM V q ^ 4 + 8 * bM q ^ 4 * 2 ^ (16 * (q + 1)) *
    ((∫ ξ, g0sq P.FL ξ ^ (16 * (q + 1)) ∂P.PL) + Q.α⁻¹ ^ (16 * (q + 1)) * ∫ ς, g0sq P.FR ς ^ (16 * (q + 1)) ∂P.PR)

/-- **The constant of `obs_L2_transfer_ann_lam`.** -/
noncomputable def CObsLamV (Q : Consts ι κ) (Cζ : ℝ) (q : ℕ) (Λ4 : ℝ) : ℝ :=
  Cζ ^ 2 * (Real.sqrt (Real.sqrt Λ4) * P.LamA V Q q +
    P.LamB V Q q * (Real.sqrt (Real.sqrt Λ4) * Real.sqrt (8 * (vS4 P.FL P.PL V.QR (-V.χR) +
      Q.α ^ 2 * vS4 P.FR P.PR (P.α • V.QL) (-(P.α • V.χL))))) +
    8 * (Real.sqrt (3 * (c4 P.PL (g0sq P.FL) + Q.α ^ 2 * c4 P.PR (g0sq P.FR))) *
      (Real.sqrt (Real.sqrt Λ4) * Real.sqrt (Real.sqrt (P.DMw4 V Q q)))))

/-- `E M_w⁴ ≤ DMw4`. -/
lemma Mw4_int [Nonempty ι] [Nonempty κ] {Q : Consts ι κ} (H : P.QHyps Q) (q : ℕ)
    (mNL : Integrable (fun ξ => g0sq P.FL ξ ^ (16 * (q + 1))) P.PL)
    (mNR : Integrable (fun ς => g0sq P.FR ς ^ (16 * (q + 1))) P.PR) :
    let μW := (Measure.pi fun _ : ι => P.PL).prod (Measure.pi fun _ : κ => P.PR)
    Integrable (fun w => P.Mw V q w ^ 4) μW ∧ ∫ w, P.Mw V q w ^ 4 ∂μW ≤ P.DMw4 V Q q := by
  intro μW
  have := P.pL
  have := P.pR
  set N := 16 * (q + 1) with hN
  set μL := Measure.pi fun _ : ι => P.PL
  set μR := Measure.pi fun _ : κ => P.PR
  have iDL : Integrable (fun ξ : ι → ΞL => nR⁻¹ * ∑ i, g0sq P.FL (ξ i) ^ N) μL := by
    have mp : ∀ i, MeasurePreserving (Function.eval i) μL P.PL := fun i => measurePreserving_eval _ i
    exact (integrable_finsetSum _ fun i _ => ((mp i).integrable_comp mNL.aestronglyMeasurable).2 mNL).const_mul _
  have iDR : Integrable (fun ς : κ → ΞR => pR⁻¹ * ∑ j, g0sq P.FR (ς j) ^ N) μR := by
    have mp : ∀ j, MeasurePreserving (Function.eval j) μR P.PR := fun j => measurePreserving_eval _ j
    exact (integrable_finsetSum _ fun j _ => ((mp j).integrable_comp mNR.aestronglyMeasurable).2 mNR).const_mul _
  obtain ⟨jL, eL⟩ := int_comp_eval_fst μL μR iDL
  obtain ⟨jR, eR⟩ := int_comp_eval_snd μL μR iDR
  have eL' : ∫ ξ, nR⁻¹ * ∑ i, g0sq P.FL (ξ i) ^ N ∂μL = ∫ ξ, g0sq P.FL ξ ^ N ∂P.PL :=
    int_avg (τ := ι) P.PL (Y := fun ξ => g0sq P.FL ξ ^ N) mNL
  have eR' : ∫ ς, pR⁻¹ * ∑ j, g0sq P.FR (ς j) ^ N ∂μR = ∫ ς, g0sq P.FR ς ^ N ∂P.PR :=
    int_avg (τ := κ) P.PR (Y := fun ς => g0sq P.FR ς ^ N) mNR
  set a0 := 8 * P.aM V q ^ 4
  set b0 := 8 * bM q ^ 4 * 2 ^ N
  set fL : W → ℝ := fun w => nR⁻¹ * ∑ i, g0sq P.FL (w.1 i) ^ N
  set fR : W → ℝ := fun w => pR⁻¹ * ∑ j, g0sq P.FR (w.2 j) ^ N
  set D : W → ℝ := fun w => a0 + b0 * (fL w + Q.α⁻¹ ^ N * fR w)
  have i2 : Integrable (fun w => b0 * (fL w + Q.α⁻¹ ^ N * fR w)) μW := (jL.add (jR.const_mul _)).const_mul b0
  have iD : Integrable D μW := (integrable_const a0).add i2
  have eD : ∫ w, D w ∂μW = P.DMw4 V Q q := by
    simp only [D]
    rw [integral_add (integrable_const _) i2, integral_const_mul b0, integral_add jL (jR.const_mul _),
      integral_const_mul (Q.α⁻¹ ^ N)]
    simp only [fL, fR]
    rw [eL, eR, eL', eR']
    simp only [DMw4, a0, b0, probReal_univ, integral_const, smul_eq_mul, one_mul, hN]
  have hpt : ∀ w, P.Mw V q w ^ 4 ≤ D w := fun w => by
    have hM := P.Mw_le V (Q := Q) q w
    have hM0 := P.Mw_nonneg V H q w
    have hc := P.c0w_pow_le V (Q := Q) N w
    set c := P.c0w V w ^ (8 * (q + 1))
    have hM2 : P.Mw V q w ^ 2 ≤ 2 * P.aM V q ^ 2 + 2 * bM q ^ 2 * c ^ 2 := by
      have h := pow_le_pow_left₀ hM0 hM 2
      nlinarith [sq_nonneg (P.aM V q - bM q * c)]
    have hM4 : P.Mw V q w ^ 4 ≤ 8 * P.aM V q ^ 4 + 8 * bM q ^ 4 * (c ^ 2) ^ 2 := by
      have h := pow_le_pow_left₀ (sq_nonneg _) hM2 2
      have e : (P.Mw V q w ^ 2) ^ 2 = P.Mw V q w ^ 4 := by ring
      rw [e] at h
      nlinarith [sq_nonneg (P.aM V q ^ 2 - bM q ^ 2 * c ^ 2)]
    have hc4 : (c ^ 2) ^ 2 = P.c0w V w ^ (2 * N) := by simp only [c, hN]; rw [← pow_mul, ← pow_mul]; ring_nf
    rw [hc4] at hM4
    have := mul_le_mul_of_nonneg_left hc (by positivity : (0:ℝ) ≤ 8 * bM q ^ 4)
    simp only [D, a0, b0, fL, fR]
    nlinarith
  have hMc : Continuous fun w => P.Mw (ι := ι) (κ := κ) V q w ^ 4 := (P.continuous_Mw V q).pow 4
  have hi : Integrable (fun w => P.Mw V q w ^ 4) μW :=
    iD.mono' hMc.aestronglyMeasurable (ae_of_all _ fun w => by
      rw [Real.norm_eq_abs, abs_of_nonneg (by have := P.Mw_nonneg V H q w; positivity)]; exact hpt w)
  exact ⟨hi, (integral_mono hi iD hpt).trans eD.le⟩

/-- **`cor:obs-smooth`, `L²` transfer with the factor `λ(w)`**: if
`‖∇ζ_w(z)‖ ≤ C_ζ/√n (1 + ‖z‖/√n + λ(w))^q` and `‖∇²ζ_w(z)‖ ≤ C_ζ/n (1 + ‖z‖/√n + λ(w))^q` with `λ ≥ 0` measurable and
`E(1 + λ)^{8q} ≤ Λ₄`, then `E_{w,g}[(ζ_w(x_s) − E_g ζ_w(x_0))²] ≤ C/n` for every `s ∈ [0, 1]`, with `C = CObsLamV`
independent of `n`. Nothing is assumed on `ζ_w(0)`. -/
theorem obs_L2_transfer_ann_lam [Nonempty ι] [Nonempty κ] {Q : Consts ι κ} (H : P.QHyps Q)
    (hA : S.A.Nonempty) (hV : P.Φ V = V) (o : W → Frozen.Obs Sp)
    (hoc : Continuous fun p : W × Sp => (o p.1).Φ p.2) {Cζ : ℝ} (hC : 0 ≤ Cζ) (q : ℕ)
    {lam : W → ℝ} (hlm : Measurable lam) (hl0 : ∀ w, 0 ≤ lam w)
    (h1 : ∀ w z, ‖(o w).gΦ z‖ ≤ Cζ / Q.s * (1 + ‖z‖ / Q.s + lam w) ^ q)
    (h2 : ∀ w z, ‖fderiv ℝ (o w).gΦ z‖ ≤ Cζ / nR * (1 + ‖z‖ / Q.s + lam w) ^ q)
    (mNL : Integrable (fun ξ => g0sq P.FL ξ ^ (16 * (q + 1))) P.PL)
    (mNR : Integrable (fun ς => g0sq P.FR ς ^ (16 * (q + 1))) P.PR)
    {Λ4 : ℝ} (il : Integrable (fun w => (1 + lam w) ^ (8 * q))
      ((Measure.pi fun _ : ι => P.PL).prod (Measure.pi fun _ : κ => P.PR)))
    (hΛ : ∫ w, (1 + lam w) ^ (8 * q) ∂((Measure.pi fun _ : ι => P.PL).prod (Measure.pi fun _ : κ => P.PR)) ≤ Λ4)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    let γ := gaussPi (NC ι κ K + 1)
    let μ0 : W → ℝ := fun w => ∫ g, (o w).Φ ((P.inst V w.1 w.2).core.X (θs 0 g)) ∂γ
    Integrable (fun x => ((o x.1).Φ ((P.inst V x.1.1 x.1.2).core.X (θs s x.2)) - μ0 x.1) ^ 2) (P.PJ ι κ) ∧
    ∫ x, ((o x.1).Φ ((P.inst V x.1.1 x.1.2).core.X (θs s x.2)) - μ0 x.1) ^ 2 ∂(P.PJ ι κ) ≤
      P.CObsLamV V Q Cζ q Λ4 / nR := by
  intro γ μ0
  have := P.pL
  have := P.pR
  have hn := nR_pos Q
  have hp := pR_pos Q
  have hα := Q.hα
  have hs0 := Q.s_pos
  have hpn : pR = nR / Q.α := by rw [← np_ratio Q]; field_simp
  set μL := Measure.pi fun _ : ι => P.PL
  set μR := Measure.pi fun _ : κ => P.PR
  set μW := μL.prod μR
  set F : ℝ → W × (Fin (NC ι κ K + 1) → ℝ) → ℝ :=
    fun t x => (o x.1).Φ ((P.inst V x.1.1 x.1.2).core.X (θs t x.2))
  have hFc : ∀ t, Continuous (F t) := fun t => hoc.comp (continuous_fst.prodMk (P.continuous_Xs V t))
  -- moments of `g0sq`
  have g0L : ∀ ξ, 0 ≤ g0sq P.FL ξ := fun ξ => sq_nonneg _
  have g0R : ∀ ς, 0 ≤ g0sq P.FR ς := fun ς => sq_nonneg _
  have cL := (continuous_g0sq P.FL).aestronglyMeasurable (μ := P.PL)
  have cR := (continuous_g0sq P.FR).aestronglyMeasurable (μ := P.PR)
  have mL2 : MemLp (g0sq P.FL) 2 P.PL := memLp_two_of_pow cL g0L (by omega) mNL
  have mR2 : MemLp (g0sq P.FR) 2 P.PR := memLp_two_of_pow cR g0R (by omega) mNR
  have mL4 : MemLp (g0sq P.FL) 4 P.PL := memLp_four_of cL (integrable_pow_of_le cL g0L (by omega) mNL)
  have mR4 : MemLp (g0sq P.FR) 4 P.PR := memLp_four_of cR (integrable_pow_of_le cR g0R (by omega) mNR)
  -- the weights
  set Λ : W → ℝ := fun w => (1 + lam w) ^ (2 * q)
  have hΛ0 : ∀ w : W, 0 ≤ Λ w := fun w => by have := hl0 w; positivity
  have hΛm : Measurable Λ := (measurable_const.add hlm).pow_const _
  have eΛ4 : ∀ w : W, Λ w ^ 4 = (1 + lam w) ^ (8 * q) := fun w => by simp only [Λ]; rw [← pow_mul]; ring_nf
  obtain ⟨iΛ2, bΛ2, iΛ1, bΛ1⟩ := mom_chain hΛm.aestronglyMeasurable hΛ0
    (il.congr (ae_of_all _ fun w => (eΛ4 w).symm)) (by simp_rw [eΛ4]; exact hΛ)
  have hΛ4_0 : 0 ≤ Λ4 := (integral_nonneg fun w => by have := hl0 w; positivity).trans hΛ
  -- the deviations
  obtain ⟨dL4, dL4'⟩ := int_devSum_four P.FL P.PL V.QR (-V.χR) (σ := ι) V.sokL mL4
  obtain ⟨dR4, dR4'⟩ := int_devSum_four P.FR P.PR (P.α • V.QL) (-(P.α • V.χL)) (σ := κ) (V.sokR P.α) mR4
  obtain ⟨dL1, _⟩ := int_devSum P.FL P.PL V.QR (-V.χR) (σ := ι) V.sokL mL2
  obtain ⟨dR1, _⟩ := int_devSum P.FR P.PR (P.α • V.QL) (-(P.α • V.χL)) (σ := κ) (V.sokR P.α) mR2
  obtain ⟨k1, k1'⟩ := int_comp_eval_fst μL μR dL4
  obtain ⟨k2, k2'⟩ := int_comp_eval_snd μL μR dR4
  obtain ⟨k1L, _⟩ := int_comp_eval_fst μL μR dL1
  obtain ⟨k2R, _⟩ := int_comp_eval_snd μL μR dR1
  have hδm : AEStronglyMeasurable (P.δw V) μW := (k1L.add k2R).aestronglyMeasurable
  set vL := vS4 P.FL P.PL V.QR (-V.χR)
  set vR := vS4 P.FR P.PR (P.α • V.QL) (-(P.α • V.χL))
  set D4 := 8 * (vL + Q.α ^ 2 * vR)
  have hδ4b : ∀ w : W, (P.δw V w ^ 2) ^ 2 ≤ 8 * devSum P.FL P.PL V.QR (-V.χR) w.1 ^ 4 +
      8 * devSum P.FR P.PR (P.α • V.QL) (-(P.α • V.χL)) w.2 ^ 4 := fun w => by
    rw [← pow_mul]; exact pow_four_add_le _ _
  have i8 : Integrable (fun w : W => 8 * devSum P.FL P.PL V.QR (-V.χR) w.1 ^ 4 +
      8 * devSum P.FR P.PR (P.α • V.QL) (-(P.α • V.χL)) w.2 ^ 4) μW := (k1.const_mul 8).add (k2.const_mul 8)
  have iδ4 : Integrable (fun w => (P.δw V w ^ 2) ^ 2) μW :=
    i8.mono' ((hδm.pow 2).pow 2) (ae_of_all _ fun w => by
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]; exact hδ4b w)
  have hD40 : 0 ≤ D4 := by
    have := (integral_nonneg fun w => by positivity).trans (integral_mono iδ4 i8 hδ4b)
    rw [integral_add (k1.const_mul 8) (k2.const_mul 8), integral_const_mul, integral_const_mul, k1', k2'] at this
    have hvL : 0 ≤ vL := by
      have := (integral_nonneg fun ξ => by positivity).trans dL4'
      exact (div_nonneg_iff.1 this).elim (fun h => h.1) (fun h => absurd h.2 (not_le.2 (by positivity)))
    have hvR : 0 ≤ vR := by
      have := (integral_nonneg fun ξ => by positivity).trans dR4'
      exact (div_nonneg_iff.1 this).elim (fun h => h.1) (fun h => absurd h.2 (not_le.2 (by positivity)))
    simp only [D4]; positivity
  have hδ4 : ∫ w, (P.δw V w ^ 2) ^ 2 ∂μW ≤ (Real.sqrt D4 / nR) ^ 2 := by
    refine (integral_mono iδ4 i8 hδ4b).trans ?_
    rw [integral_add (k1.const_mul 8) (k2.const_mul 8), integral_const_mul, integral_const_mul, k1', k2',
      div_pow, Real.sq_sqrt hD40]
    have hvR : vR / pR ^ 2 = Q.α ^ 2 * vR / nR ^ 2 := by rw [hpn]; field_simp
    rw [hvR] at dR4'
    have : 8 * (vL / nR ^ 2) + 8 * (Q.α ^ 2 * vR / nR ^ 2) = D4 / nR ^ 2 := by simp only [D4]; ring
    nlinarith
  obtain ⟨iΛδ, bΛδ⟩ := cs_int (μ := μW) (f := Λ) (g := fun w : W => P.δw V w ^ 2) hΛm.aestronglyMeasurable
    (hδm.pow 2) hΛ0 (fun w => sq_nonneg _) iΛ2 iδ4 (Real.sqrt_nonneg (Real.sqrt Λ4)) (by positivity)
    (by rw [Real.sq_sqrt (Real.sqrt_nonneg _)]; exact bΛ2) hδ4
  -- `M_w`
  obtain ⟨iM4, bM4⟩ := P.Mw4_int V H q mNL mNR
  have hMc := P.continuous_Mw (ι := ι) (κ := κ) V q
  have hM0 : ∀ w, 0 ≤ P.Mw V q w := P.Mw_nonneg V H q
  have hDM0 : 0 ≤ P.DMw4 V Q q := (integral_nonneg fun w => by have := hM0 w; positivity).trans bM4
  have e44 : ∀ w : W, (Λ w ^ 2) ^ 2 = Λ w ^ 4 := fun w => by ring
  have eM44 : ∀ w : W, (P.Mw V q w ^ 2) ^ 2 = P.Mw V q w ^ 4 := fun w => by ring
  obtain ⟨iΛM2, bΛM2⟩ := cs_int (μ := μW) (f := fun w : W => Λ w ^ 2) (g := fun w : W => P.Mw V q w ^ 2)
    (hΛm.pow_const 2).aestronglyMeasurable (hMc.pow 2).aestronglyMeasurable (fun w => sq_nonneg _)
    (fun w => sq_nonneg _) ((il.congr (ae_of_all _ fun w => (eΛ4 w).symm)).congr
      (ae_of_all _ fun w => (e44 w).symm)) (iM4.congr (ae_of_all _ fun w => (eM44 w).symm))
    (Real.sqrt_nonneg Λ4) (Real.sqrt_nonneg _)
    (by simp_rw [e44, eΛ4]; rw [Real.sq_sqrt hΛ4_0]; exact hΛ)
    (by simp_rw [eM44]; rw [Real.sq_sqrt hDM0]; exact bM4)
  set BM : W → ℝ := fun w => Λ w * P.Mw V q w
  have hBM0 : ∀ w : W, 0 ≤ BM w := fun w => mul_nonneg (hΛ0 w) (hM0 w)
  have eBM : ∀ w : W, BM w ^ 2 = Λ w ^ 2 * P.Mw V q w ^ 2 := fun w => by simp only [BM]; ring
  have hBMm : AEStronglyMeasurable BM μW := hΛm.aestronglyMeasurable.mul hMc.aestronglyMeasurable
  have iBM2 : Integrable (fun w => BM w ^ 2) μW := iΛM2.congr (ae_of_all _ fun w => (eBM w).symm)
  have hBM2 : MemLp BM 2 μW := (memLp_two_iff_integrable_sq hBMm).2 iBM2
  have bBM2 : ∫ w, BM w ^ 2 ∂μW ≤ Real.sqrt Λ4 * Real.sqrt (P.DMw4 V Q q) := by simp_rw [eBM]; exact bΛM2
  have iBM : Integrable BM μW := hBM2.integrable one_le_two
  -- the observables, per row input
  set Cw : W → ℝ := fun w => Cζ * (1 + lam w) ^ q
  have hCw0 : ∀ w : W, 0 ≤ Cw w := fun w => by have := hl0 w; positivity
  have eCw : ∀ w : W, Cw w ^ 2 = Cζ ^ 2 * Λ w := fun w => by simp only [Cw, Λ]; rw [mul_pow, ← pow_mul]; ring_nf
  have h1w : ∀ w z, ‖(o w).gΦ z‖ ≤ Cw w / Q.s * (1 + ‖z‖ / Q.s) ^ q := fun w z => by
    refine (h1 w z).trans ?_
    have := one_add_pow_le (‖z‖ / Q.s) (lam w) (by positivity) (hl0 w) q
    have hc : 0 ≤ Cζ / Q.s := by positivity
    calc Cζ / Q.s * (1 + ‖z‖ / Q.s + lam w) ^ q ≤ Cζ / Q.s * ((1 + lam w) ^ q * (1 + ‖z‖ / Q.s) ^ q) :=
          mul_le_mul_of_nonneg_left this hc
      _ = Cw w / Q.s * (1 + ‖z‖ / Q.s) ^ q := by simp only [Cw]; ring
  have h2w : ∀ w z, ‖fderiv ℝ (o w).gΦ z‖ ≤ Cw w / nR * (1 + ‖z‖ / Q.s) ^ q := fun w z => by
    refine (h2 w z).trans ?_
    have := one_add_pow_le (‖z‖ / Q.s) (lam w) (by positivity) (hl0 w) q
    have hc : 0 ≤ Cζ / nR := by positivity
    calc Cζ / nR * (1 + ‖z‖ / Q.s + lam w) ^ q ≤ Cζ / nR * ((1 + lam w) ^ q * (1 + ‖z‖ / Q.s) ^ q) :=
          mul_le_mul_of_nonneg_left this hc
      _ = Cw w / nR * (1 + ‖z‖ / Q.s) ^ q := by simp only [Cw]; ring
  set L : W → ℝ := fun w => ∫ g, (F s (w, g) - μ0 w) ^ 2 ∂γ
  have hcrude : ∀ w : W, L w ≤ 8 * Cζ ^ 2 * BM w := fun w => by
    have h := P.obs_L2_crude V H w hs (obsSh (o w)) (hCw0 w) q (h1w w)
    dsimp only at h
    rw [P.L2_obsSh V w (o w) s, P.BO2_obsSh V (o w) (Cw w) q w] at h
    refine h.trans (le_of_eq ?_)
    simp only [BO2, zeroObs, BM]
    rw [eCw]; simp; ring
  have hμ0_meas : AEStronglyMeasurable μ0 μW := (hFc 0).aestronglyMeasurable.integral_prod_right'
  have hdiff_meas : AEStronglyMeasurable
      (fun x : W × (Fin (NC ι κ K + 1) → ℝ) => (F s x - μ0 x.1) ^ 2) (P.PJ ι κ) :=
    ((hFc s).aestronglyMeasurable.sub hμ0_meas.comp_fst).pow 2
  have hint : Integrable (fun x => (F s x - μ0 x.1) ^ 2) (P.PJ ι κ) := by
    refine (integrable_prod_iff hdiff_meas).2 ⟨ae_of_all _ fun w => ?_, ?_⟩
    · have hi1 := P.integrable_obs_w V w (o w) s
      have hf2 : Integrable (fun g => F s (w, g) ^ 2) γ :=
        (((P.inst V w.1 w.2).core.pg_comp_X (Real.sqrt s) (Real.sqrt (1 - s)) (o w).p0).pow 2).integrable
          ((((hFc s).comp (continuous_const.prodMk continuous_id)).pow 2).aestronglyMeasurable)
      have : (fun g => (F s (w, g) - μ0 w) ^ 2) = fun g => F s (w, g) ^ 2 - 2 * μ0 w * F s (w, g) + μ0 w ^ 2 := by
        ext g; ring
      show Integrable (fun g => (F s (w, g) - μ0 w) ^ 2) γ
      rw [this]
      exact (hf2.sub (hi1.const_mul _)).add (integrable_const _)
    · refine (iBM.const_mul (8 * Cζ ^ 2)).mono' hdiff_meas.norm.integral_prod_right' (ae_of_all _ fun w => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun g => norm_nonneg _)]
      have heq : (∫ g, ‖(F s (w, g) - μ0 w) ^ 2‖ ∂γ) = L w :=
        integral_congr_ae (ae_of_all _ fun g => by dsimp only; rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)])
      rw [heq]; exact hcrude w
  have e0 : ∫ x, (F s x - μ0 x.1) ^ 2 ∂(P.PJ ι κ) = ∫ w, L w ∂μW := integral_prod _ hint
  have hLi : Integrable L μW := hint.integral_prod_left
  -- the bad event
  set E : Set W :=
    {w | 1 ≤ |dev P.PL (g0sq P.FL) w.1|} ∪ {w | 1 ≤ |dev P.PR (g0sq P.FR) w.2|}
  have hEm : MeasurableSet E := by
    have c1 : Continuous fun w : W => |dev P.PL (g0sq P.FL) w.1| := by
      unfold dev
      exact ((continuous_const.mul (continuous_finsetSum _ fun i _ => (continuous_g0sq P.FL).comp
        ((continuous_apply i).comp continuous_fst))).sub continuous_const).abs
    have c2 : Continuous fun w : W => |dev P.PR (g0sq P.FR) w.2| := by
      unfold dev
      exact ((continuous_const.mul (continuous_finsetSum _ fun i _ => (continuous_g0sq P.FR).comp
        ((continuous_apply i).comp continuous_snd))).sub continuous_const).abs
    exact (measurableSet_le measurable_const c1.measurable).union (measurableSet_le measurable_const c2.measurable)
  set m4L := c4 P.PL (g0sq P.FL)
  set m4R := c4 P.PR (g0sq P.FR)
  have hm4L : 0 ≤ m4L := integral_nonneg fun _ => (even_two_mul 2).pow_nonneg _
  have hm4R : 0 ≤ m4R := integral_nonneg fun _ => (even_two_mul 2).pow_nonneg _
  have f4L : ∫ ξ, dev P.PL (g0sq P.FL) ξ ^ 4 ∂μL ≤ 3 * m4L / nR ^ 2 :=
    Frozen.dev_four_le P.PL (continuous_g0sq P.FL).measurable mL4
  have f4R : ∫ ς, dev P.PR (g0sq P.FR) ς ^ 4 ∂μR ≤ 3 * m4R / pR ^ 2 :=
    Frozen.dev_four_le P.PR (continuous_g0sq P.FR).measurable mR4
  have iL4 : Integrable (fun ξ => dev P.PL (g0sq P.FL) ξ ^ 4) μL :=
    Frozen.integrable_pow4 (memLp_dev4 (σ := ι) P.PL mL4)
  have iR4 : Integrable (fun ς => dev P.PR (g0sq P.FR) ς ^ 4) μR :=
    Frozen.integrable_pow4 (memLp_dev4 (σ := κ) P.PR mR4)
  obtain ⟨n1, n1'⟩ := int_comp_eval_fst μL μR iL4
  obtain ⟨n2, n2'⟩ := int_comp_eval_snd μL μR iR4
  have hE : μW.real E ≤ 3 * (m4L + Q.α ^ 2 * m4R) / nR ^ 2 := by
    rw [← integral_indicator_one hEm]
    have hpt : ∀ w : W, E.indicator (fun _ => (1 : ℝ)) w ≤
        dev P.PL (g0sq P.FL) w.1 ^ 4 + dev P.PR (g0sq P.FR) w.2 ^ 4 := fun w => by
      have a : 0 ≤ dev P.PL (g0sq P.FL) w.1 ^ 4 := (even_two_mul 2).pow_nonneg _
      have b : 0 ≤ dev P.PR (g0sq P.FR) w.2 ^ 4 := (even_two_mul 2).pow_nonneg _
      have aa : |dev P.PL (g0sq P.FL) w.1| ^ 4 = dev P.PL (g0sq P.FL) w.1 ^ 4 := (even_two_mul 2).pow_abs _
      have bb : |dev P.PR (g0sq P.FR) w.2| ^ 4 = dev P.PR (g0sq P.FR) w.2 ^ 4 := (even_two_mul 2).pow_abs _
      by_cases hw : w ∈ E
      · rw [Set.indicator_of_mem hw]
        rcases hw with h | h
        · have h' : (1 : ℝ) ≤ |dev P.PL (g0sq P.FL) w.1| ^ 4 := one_le_pow₀ h; linarith
        · have h' : (1 : ℝ) ≤ |dev P.PR (g0sq P.FR) w.2| ^ 4 := one_le_pow₀ h; linarith
      · rw [Set.indicator_of_notMem hw]; linarith
    have n12 : Integrable (fun w : W =>
        dev P.PL (g0sq P.FL) w.1 ^ 4 + dev P.PR (g0sq P.FR) w.2 ^ 4) μW := n1.add n2
    refine (integral_mono ((integrable_const (1 : ℝ)).indicator hEm) n12 hpt).trans ?_
    rw [integral_add n1 n2, n1', n2']
    have : 3 * m4R / pR ^ 2 = 3 * Q.α ^ 2 * m4R / nR ^ 2 := by rw [hpn]; field_simp
    rw [this] at f4R
    have : 3 * m4L / nR ^ 2 + 3 * Q.α ^ 2 * m4R / nR ^ 2 = 3 * (m4L + Q.α ^ 2 * m4R) / nR ^ 2 := by ring
    linarith
  -- pointwise assembly
  set A := P.LamA V Q q
  set B := P.LamB V Q q
  have hKV0 : 0 ≤ P.KVar V Q 1 := by
    have ⟨ξ₀⟩ : Nonempty ΞL := by
      by_contra h; rw [not_nonempty_iff] at h
      have := P.pL.measure_univ; simp [Set.univ_eq_empty_iff.2 h] at this
    have ⟨ς₀⟩ : Nonempty ΞR := by
      by_contra h; rw [not_nonempty_iff] at h
      have := P.pR.measure_univ; simp [Set.univ_eq_empty_iff.2 h] at this
    have : 0 ≤ P.G0 V := by
      rw [← P.G0C_inst (V := V) (ξ := fun _ => ξ₀) (ς := fun _ => ς₀) H.hα]
      exact Mask.G0C_nonneg _
    unfold KVar; positivity
  have hA0 : 0 ≤ A := by simp only [A, LamA]; positivity
  have hB0 : 0 ≤ B := by simp only [B, LamB]; positivity
  set G : W → ℝ := fun w => Cζ ^ 2 * (A / nR * Λ w + B * (Λ w * P.δw V w ^ 2) + 8 * E.indicator BM w)
  have hpt : ∀ w : W, L w ≤ G w := fun w => by
    have t1 : 0 ≤ A / nR * Λ w := mul_nonneg (div_nonneg hA0 hn.le) (hΛ0 w)
    have t2 : 0 ≤ B * (Λ w * P.δw V w ^ 2) := mul_nonneg hB0 (mul_nonneg (hΛ0 w) (sq_nonneg _))
    by_cases hw : w ∈ E
    · simp only [G, Set.indicator_of_mem hw]
      have := hcrude w
      have hC2 : 0 ≤ Cζ ^ 2 := sq_nonneg _
      nlinarith [mul_nonneg hC2 t1, mul_nonneg hC2 t2]
    · simp only [G, Set.indicator_of_notMem hw, mul_zero, add_zero]
      simp only [E, Set.mem_union, Set.mem_ofPred_eq, not_or, not_le] at hw
      have h := P.obs_L2_E1 V H hA hV ⟨hw.1.le, hw.2.le⟩ hs (o w) (hCw0 w) q (h1w w) (h2w w)
      dsimp only at h
      refine h.trans (le_of_eq ?_)
      have eR : (Cw w * Real.sqrt (Real.sqrt (P.MoR V 1 (q + 1)))) ^ 2 =
          Cw w ^ 2 * Real.sqrt (Real.sqrt (P.MoR V 1 (q + 1))) ^ 2 := by ring
      simp only [A, B, LamA, LamB]
      have e2 := eCw w
      field_simp
      rw [e2]
      ring
  have iG1 : Integrable (fun w => A / nR * Λ w) μW := iΛ1.const_mul _
  have iG2 : Integrable (fun w => B * (Λ w * P.δw V w ^ 2)) μW := iΛδ.const_mul _
  have iG3 : Integrable (fun w => 8 * E.indicator BM w) μW := (iBM.indicator hEm).const_mul _
  have iG : Integrable G μW := ((iG1.add iG2).add iG3).const_mul _
  refine ⟨hint, ?_⟩
  rw [e0]
  refine (integral_mono hLi iG hpt).trans ?_
  simp only [G]
  have iG12 : Integrable (fun w => A / nR * Λ w + B * (Λ w * P.δw V w ^ 2)) μW := iG1.add iG2
  rw [integral_const_mul, integral_add iG12 iG3, integral_add iG1 iG2, integral_const_mul,
    integral_const_mul, integral_const_mul]
  have hCS := integral_indicator_le_sqrt μW hEm hBM0 hBM2
  have hE' : Real.sqrt (μW.real E) ≤ Real.sqrt (3 * (m4L + Q.α ^ 2 * m4R)) / nR := by
    have hv : 0 ≤ 3 * (m4L + Q.α ^ 2 * m4R) := by positivity
    rw [← Real.sqrt_sq hn.le, ← Real.sqrt_div hv]
    exact Real.sqrt_le_sqrt hE
  have hB' : Real.sqrt (∫ w, BM w ^ 2 ∂μW) ≤ Real.sqrt (Real.sqrt Λ4) * Real.sqrt (Real.sqrt (P.DMw4 V Q q)) := by
    rw [← Real.sqrt_mul (Real.sqrt_nonneg _)]; exact Real.sqrt_le_sqrt bBM2
  have t3 : ∫ w, E.indicator BM w ∂μW ≤ Real.sqrt (3 * (m4L + Q.α ^ 2 * m4R)) / nR *
      (Real.sqrt (Real.sqrt Λ4) * Real.sqrt (Real.sqrt (P.DMw4 V Q q))) :=
    hCS.trans (mul_le_mul hE' hB' (Real.sqrt_nonneg _) (by positivity))
  have t1 : A / nR * ∫ w, Λ w ∂μW ≤ A / nR * Real.sqrt (Real.sqrt Λ4) :=
    mul_le_mul_of_nonneg_left bΛ1 (div_nonneg hA0 hn.le)
  have t2 : B * ∫ w, Λ w * P.δw V w ^ 2 ∂μW ≤ B * (Real.sqrt (Real.sqrt Λ4) * (Real.sqrt D4 / nR)) :=
    mul_le_mul_of_nonneg_left bΛδ hB0
  have hsum := add_le_add (add_le_add t1 t2) (mul_le_mul_of_nonneg_left t3 (by norm_num : (0:ℝ) ≤ 8))
  have hC2 := mul_le_mul_of_nonneg_left hsum (sq_nonneg Cζ)
  refine hC2.trans (le_of_eq ?_)
  simp only [CObsLamV, A, B, D4, vL, vR, m4L, m4R]
  field_simp

/-- `E_w[(1 + λ)^{2q} M_w] < ∞`. -/
lemma integrable_LamMw [Nonempty ι] [Nonempty κ] {Q : Consts ι κ} (H : P.QHyps Q) (q : ℕ)
    {lam : W → ℝ} (hlm : Measurable lam) (hl0 : ∀ w, 0 ≤ lam w)
    (mNL : Integrable (fun ξ => g0sq P.FL ξ ^ (16 * (q + 1))) P.PL)
    (mNR : Integrable (fun ς => g0sq P.FR ς ^ (16 * (q + 1))) P.PR)
    (il : Integrable (fun w => (1 + lam w) ^ (8 * q)) (PW ι κ P.PL P.PR)) :
    Integrable (fun w => (1 + lam w) ^ (2 * q) * P.Mw V q w) (PW ι κ P.PL P.PR) := by
  have := P.pL
  have := P.pR
  set μW := PW ι κ P.PL P.PR
  set Λ : W → ℝ := fun w => (1 + lam w) ^ (2 * q)
  have hΛ0 : ∀ w : W, 0 ≤ Λ w := fun w => by have := hl0 w; positivity
  have hΛm : Measurable Λ := (measurable_const.add hlm).pow_const _
  have eΛ4 : ∀ w : W, (Λ w ^ 2) ^ 2 = (1 + lam w) ^ (8 * q) := fun w => by
    simp only [Λ]; rw [← pow_mul, ← pow_mul]; ring_nf
  obtain ⟨iM4, -⟩ := P.Mw4_int V H q mNL mNR
  have hMc := P.continuous_Mw (ι := ι) (κ := κ) V q
  have eM44 : ∀ w : W, (P.Mw V q w ^ 2) ^ 2 = P.Mw V q w ^ 4 := fun w => by ring
  have iL2 : Integrable (fun w => Λ w ^ 2) μW := by
    have hm : AEStronglyMeasurable (fun w => Λ w ^ 2) μW := (hΛm.pow_const 2).aestronglyMeasurable
    exact ((memLp_two_iff_integrable_sq hm).2 (il.congr (ae_of_all _ fun w => (eΛ4 w).symm))).integrable
      one_le_two
  have iM2 : Integrable (fun w => P.Mw V q w ^ 2) μW := by
    have hm : AEStronglyMeasurable (fun w => P.Mw V q w ^ 2) μW := (hMc.pow 2).aestronglyMeasurable
    exact ((memLp_two_iff_integrable_sq hm).2 (iM4.congr (ae_of_all _ fun w => (eM44 w).symm))).integrable
      one_le_two
  exact ((memLp_two_iff_integrable_sq hΛm.aestronglyMeasurable).2 iL2).integrable_mul
    ((memLp_two_iff_integrable_sq hMc.aestronglyMeasurable).2 iM2)

/-- `x ↦ ζ_w(x_t)²` is integrable, given `E_w ζ_w(0)² < ∞`, with the factor `λ(w)`. -/
lemma integrable_F2_lam [Nonempty ι] [Nonempty κ] {Q : Consts ι κ} (H : P.QHyps Q) (o : W → Frozen.Obs Sp)
    (hoc : Continuous fun p : W × Sp => (o p.1).Φ p.2) {Cζ : ℝ} (hC : 0 ≤ Cζ) (q : ℕ)
    {lam : W → ℝ} (hlm : Measurable lam) (hl0 : ∀ w, 0 ≤ lam w)
    (h1 : ∀ w z, ‖(o w).gΦ z‖ ≤ Cζ / Q.s * (1 + ‖z‖ / Q.s + lam w) ^ q)
    (h00 : Integrable (fun w => (o w).Φ 0 ^ 2) (PW ι κ P.PL P.PR))
    (mNL : Integrable (fun ξ => g0sq P.FL ξ ^ (16 * (q + 1))) P.PL)
    (mNR : Integrable (fun ς => g0sq P.FR ς ^ (16 * (q + 1))) P.PR)
    (il : Integrable (fun w => (1 + lam w) ^ (8 * q)) (PW ι κ P.PL P.PR))
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    Integrable (fun x : W × (Fin (NC ι κ K + 1) → ℝ) =>
      (o x.1).Φ ((P.inst V x.1.1 x.1.2).core.X (θs t x.2)) ^ 2) (P.PJ ι κ) := by
  have := P.pL
  have := P.pR
  have hs0 := Q.s_pos
  set γ := gaussPi (NC ι κ K + 1)
  have hFc2 : Continuous fun x : W × (Fin (NC ι κ K + 1) → ℝ) =>
      (o x.1).Φ ((P.inst V x.1.1 x.1.2).core.X (θs t x.2)) ^ 2 :=
    (hoc.comp (continuous_fst.prodMk (P.continuous_Xs V t))).pow 2
  have hLM := P.integrable_LamMw V H q hlm hl0 mNL mNR il
  refine (integrable_prod_iff hFc2.aestronglyMeasurable).2 ⟨ae_of_all _ fun w => ?_, ?_⟩
  · exact (((P.inst V w.1 w.2).core.pg_comp_X (Real.sqrt t) (Real.sqrt (1 - t)) (o w).p0).pow 2).integrable
      ((hFc2.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
  · have hdom : Integrable (fun w => 2 * (o w).Φ 0 ^ 2 +
        2 * Cζ ^ 2 * ((1 + lam w) ^ (2 * q) * P.Mw V q w)) (PW ι κ P.PL P.PR) :=
      (h00.const_mul 2).add (hLM.const_mul (2 * Cζ ^ 2))
    refine hdom.mono' (hFc2.norm.aestronglyMeasurable.integral_prod_right') (ae_of_all _ fun w => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun g => norm_nonneg _)]
    have heq : (∫ g, ‖(o w).Φ ((P.inst V w.1 w.2).core.X (θs t g)) ^ 2‖ ∂γ) =
        ∫ g, (o w).Φ ((P.inst V w.1 w.2).core.X (θs t g)) ^ 2 ∂γ :=
      integral_congr_ae (ae_of_all _ fun g => by dsimp only; rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)])
    rw [heq]
    have hCw : 0 ≤ Cζ * (1 + lam w) ^ q := by have := hl0 w; positivity
    have h1w : ∀ z, ‖(o w).gΦ z‖ ≤ Cζ * (1 + lam w) ^ q / Q.s * (1 + ‖z‖ / Q.s) ^ q := fun z => by
      refine (h1 w z).trans ?_
      have := one_add_pow_le (‖z‖ / Q.s) (lam w) (by positivity) (hl0 w) q
      calc Cζ / Q.s * (1 + ‖z‖ / Q.s + lam w) ^ q ≤ Cζ / Q.s * ((1 + lam w) ^ q * (1 + ‖z‖ / Q.s) ^ q) :=
            mul_le_mul_of_nonneg_left this (by positivity)
        _ = _ := by ring
    have := P.int_sq_obs_w V H w (o w) hCw q h1w ht
    simp only [sq_abs] at this
    have e : (Cζ * (1 + lam w) ^ q) ^ 2 = Cζ ^ 2 * (1 + lam w) ^ (2 * q) := by rw [mul_pow, ← pow_mul]; ring_nf
    rw [e] at this
    linarith

/-- **Annealed `L²`, variance and Chebyshev tail for observables depending on the row inputs, with the factor `λ(w)`**, given
`Var_w(E_g ζ_w(x_0)) ≤ V₀/n` and `E_w ζ_w(0)² < ∞`, for every `s ∈ [0, 1]`. -/
theorem obs_L2_var_tail_ann_lam [Nonempty ι] [Nonempty κ] {Q : Consts ι κ} (H : P.QHyps Q)
    (hA : S.A.Nonempty) (hV : P.Φ V = V) (o : W → Frozen.Obs Sp)
    (hoc : Continuous fun p : W × Sp => (o p.1).Φ p.2) {Cζ : ℝ} (hC : 0 ≤ Cζ) (q : ℕ)
    {lam : W → ℝ} (hlm : Measurable lam) (hl0 : ∀ w, 0 ≤ lam w)
    (h1 : ∀ w z, ‖(o w).gΦ z‖ ≤ Cζ / Q.s * (1 + ‖z‖ / Q.s + lam w) ^ q)
    (h2 : ∀ w z, ‖fderiv ℝ (o w).gΦ z‖ ≤ Cζ / nR * (1 + ‖z‖ / Q.s + lam w) ^ q)
    (h00 : Integrable (fun w => (o w).Φ 0 ^ 2) (PW ι κ P.PL P.PR))
    (mNL : Integrable (fun ξ => g0sq P.FL ξ ^ (16 * (q + 1))) P.PL)
    (mNR : Integrable (fun ς => g0sq P.FR ς ^ (16 * (q + 1))) P.PR)
    {Λ4 : ℝ} (il : Integrable (fun w => (1 + lam w) ^ (8 * q)) (PW ι κ P.PL P.PR))
    (hΛ : ∫ w, (1 + lam w) ^ (8 * q) ∂(PW ι κ P.PL P.PR) ≤ Λ4)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) {V₀ : ℝ}
    (hvar0 : variance (fun w : W =>
        ∫ g, (o w).Φ ((P.inst V w.1 w.2).core.X (θs 0 g)) ∂(gaussPi (NC ι κ K + 1))) (PW ι κ P.PL P.PR) ≤ V₀ / nR) :
    let c0 := ∫ x, (o x.1).Φ ((P.inst V x.1.1 x.1.2).core.X (θs 0 x.2)) ∂(P.PJ ι κ)
    let C := 2 * P.CObsLamV V Q Cζ q Λ4 + 2 * V₀
    Integrable (fun x => ((o x.1).Φ ((P.inst V x.1.1 x.1.2).core.X (θs s x.2)) - c0) ^ 2) (P.PJ ι κ) ∧
    ∫ x, ((o x.1).Φ ((P.inst V x.1.1 x.1.2).core.X (θs s x.2)) - c0) ^ 2 ∂(P.PJ ι κ) ≤ C / nR ∧
    variance (fun x => (o x.1).Φ ((P.inst V x.1.1 x.1.2).core.X (θs s x.2))) (P.PJ ι κ) ≤ C / nR ∧
    ∀ t : ℝ, 0 < t →
      (P.PJ ι κ) {x | t / Q.s ≤ |(o x.1).Φ ((P.inst V x.1.1 x.1.2).core.X (θs s x.2)) - c0|} ≤
        ENNReal.ofReal (C / t ^ 2) := by
  intro c0 C
  have := P.pL
  have := P.pR
  have hn := nR_pos Q
  have hs0 := Q.s_pos
  set γ := gaussPi (NC ι κ K + 1)
  set μW := (Measure.pi fun _ : ι => P.PL).prod (Measure.pi fun _ : κ => P.PR)
  set F : ℝ → W × (Fin (NC ι κ K + 1) → ℝ) → ℝ :=
    fun t x => (o x.1).Φ ((P.inst V x.1.1 x.1.2).core.X (θs t x.2))
  set μ0 : W → ℝ := fun w => ∫ g, F 0 (w, g) ∂γ
  have hFc : ∀ t, Continuous (F t) := fun t => hoc.comp (continuous_fst.prodMk (P.continuous_Xs V t))
  obtain ⟨htr_int, htr_le⟩ := P.obs_L2_transfer_ann_lam V H hA hV o hoc hC q hlm hl0 h1 h2 mNL mNR il hΛ hs
  have hF02 : Integrable (fun x => F 0 x ^ 2) (P.PJ ι κ) :=
    P.integrable_F2_lam V H o hoc hC q hlm hl0 h1 h00 mNL mNR il ⟨le_rfl, zero_le_one⟩
  have hF0_int : Integrable (F 0) (P.PJ ι κ) :=
    ((memLp_two_iff_integrable_sq (hFc 0).aestronglyMeasurable).2 hF02).integrable one_le_two
  have hc0_eq : c0 = ∫ w, μ0 w ∂μW := integral_prod _ hF0_int
  have hμ0_meas : AEStronglyMeasurable μ0 μW := (hFc 0).aestronglyMeasurable.integral_prod_right'
  have hμ0_2 : Integrable (fun w => μ0 w ^ 2) μW := by
    refine hF02.integral_prod_left.mono' (hμ0_meas.pow 2) (ae_of_all _ fun w => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have hm : MemLp (fun g => F 0 (w, g)) 2 γ :=
      (memLp_two_iff_integrable_sq ((hFc 0).comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable).2
        ((((P.inst V w.1 w.2).core.pg_comp_X (Real.sqrt 0) (Real.sqrt (1 - 0)) (o w).p0).pow 2).integrable
          ((((hFc 0).comp (continuous_const.prodMk continuous_id)).pow 2).aestronglyMeasurable))
    have hv := variance_nonneg (fun g => F 0 (w, g)) γ
    rw [variance_eq_sub hm] at hv
    have heq : ∫ g, ((fun g => F 0 (w, g)) ^ 2) g ∂γ = ∫ g, F 0 (w, g) ^ 2 ∂γ := rfl
    rw [heq] at hv
    linarith
  have hμ0_sq : Integrable (fun w => (μ0 w - c0) ^ 2) μW := by
    have hμ0_1 : Integrable μ0 μW := ((memLp_two_iff_integrable_sq hμ0_meas).2 hμ0_2).integrable one_le_two
    have : (fun w => (μ0 w - c0) ^ 2) = fun w => μ0 w ^ 2 - 2 * c0 * μ0 w + c0 ^ 2 := by ext w; ring
    rw [this]
    exact (hμ0_2.sub (hμ0_1.const_mul _)).add (integrable_const _)
  have hμ0_var_eq : ∫ w, (μ0 w - c0) ^ 2 ∂μW = variance μ0 μW := by
    rw [variance_eq_integral hμ0_meas.aemeasurable, ← hc0_eq]
  have hμ0_prod : Integrable (fun x : W × (Fin (NC ι κ K + 1) → ℝ) =>
      (μ0 x.1 - c0) ^ 2) (P.PJ ι κ) := hμ0_sq.comp_fst γ
  have hμ0_prod_int : ∫ x, (μ0 x.1 - c0) ^ 2 ∂(P.PJ ι κ) = variance μ0 μW := by
    rw [integral_prod _ hμ0_prod]
    simp only [integral_const, probReal_univ, one_smul]
    exact hμ0_var_eq
  have hrhs_sq : Integrable (fun x => 2 * (F s x - μ0 x.1) ^ 2 + 2 * (μ0 x.1 - c0) ^ 2) (P.PJ ι κ) :=
    (htr_int.const_mul 2).add (hμ0_prod.const_mul 2)
  have hsq_int : Integrable (fun x => (F s x - c0) ^ 2) (P.PJ ι κ) :=
    hrhs_sq.mono'
      (((hFc s).sub continuous_const).pow 2).aestronglyMeasurable (ae_of_all _ fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        nlinarith [sq_nonneg ((F s x - μ0 x.1) - (μ0 x.1 - c0))])
  have hsq_le : ∫ x, (F s x - c0) ^ 2 ∂(P.PJ ι κ) ≤ C / nR := by
    refine (integral_mono hsq_int hrhs_sq fun x => by
      nlinarith [sq_nonneg ((F s x - μ0 x.1) - (μ0 x.1 - c0))]).trans ?_
    rw [integral_add (htr_int.const_mul 2) (hμ0_prod.const_mul 2), integral_const_mul,
      integral_const_mul, hμ0_prod_int]
    have : 2 * (P.CObsLamV V Q Cζ q Λ4 / nR) + 2 * (V₀ / nR) = C / nR := by simp only [C]; ring
    have hv : variance μ0 μW ≤ V₀ / nR := hvar0
    linarith
  have hvar_le : variance (F s) (P.PJ ι κ) ≤ C / nR := by
    have hFs2 : Integrable (fun x => F s x ^ 2) (P.PJ ι κ) :=
      P.integrable_F2_lam V H o hoc hC q hlm hl0 h1 h00 mNL mNR il hs
    have hm : MemLp (F s) 2 (P.PJ ι κ) :=
      (memLp_two_iff_integrable_sq (hFc s).aestronglyMeasurable).2 hFs2
    have hFi := hm.integrable one_le_two
    rw [variance_eq_sub hm]
    have hexp : ∫ x, (F s x - c0) ^ 2 ∂(P.PJ ι κ) =
        (∫ x, F s x ^ 2 ∂(P.PJ ι κ) - (∫ x, F s x ∂(P.PJ ι κ)) ^ 2) +
        (∫ x, F s x ∂(P.PJ ι κ) - c0) ^ 2 := by
      have : (fun x => (F s x - c0) ^ 2) = fun x => (F s x ^ 2 - (2 * c0) * F s x) + c0 ^ 2 := by ext x; ring
      have hsub : Integrable (fun x => F s x ^ 2 - (2 * c0) * F s x) (P.PJ ι κ) :=
        hFs2.sub (hFi.const_mul (2 * c0))
      rw [this, integral_add hsub (integrable_const (c0 ^ 2)),
        integral_sub hFs2 (hFi.const_mul (2 * c0)), integral_const_mul, integral_const]
      simp only [probReal_univ, one_smul]; ring
    have heq2 : ∫ x, (F s ^ 2) x ∂(P.PJ ι κ) = ∫ x, F s x ^ 2 ∂(P.PJ ι κ) := rfl
    rw [heq2]
    nlinarith [sq_nonneg (∫ x, F s x ∂(P.PJ ι κ) - c0)]
  refine ⟨hsq_int, hsq_le, hvar_le, fun t ht => ?_⟩
  have hsub : {x | t / Q.s ≤ |F s x - c0|} ⊆ {x | ENNReal.ofReal ((t / Q.s) ^ 2) ≤ ENNReal.ofReal ((F s x - c0) ^ 2)} := by
    intro x hx
    simp only [Set.mem_ofPred_eq] at hx ⊢
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← sq_abs (F s x - c0)]
    exact pow_le_pow_left₀ (by positivity) hx 2
  have hmk := mul_meas_ge_le_lintegral₀ (μ := P.PJ ι κ)
    (f := fun x => ENNReal.ofReal ((F s x - c0) ^ 2))
    (((((hFc s).sub continuous_const).pow 2).measurable.ennreal_ofReal).aemeasurable)
    (ENNReal.ofReal ((t / Q.s) ^ 2))
  have hlint : ∫⁻ x, ENNReal.ofReal ((F s x - c0) ^ 2) ∂(P.PJ ι κ) =
      ENNReal.ofReal (∫ x, (F s x - c0) ^ 2 ∂(P.PJ ι κ)) :=
    (ofReal_integral_eq_lintegral_ofReal hsq_int (ae_of_all _ fun _ => sq_nonneg _)).symm
  have hpos : (0 : ENNReal) < ENNReal.ofReal ((t / Q.s) ^ 2) :=
    ENNReal.ofReal_pos.2 (sq_pos_of_pos (div_pos ht hs0))
  have hne : ENNReal.ofReal ((t / Q.s) ^ 2) ≠ 0 := hpos.ne'
  have htop : ENNReal.ofReal ((t / Q.s) ^ 2) ≠ ⊤ := ENNReal.ofReal_ne_top
  calc (P.PJ ι κ) {x | t / Q.s ≤ |F s x - c0|}
      ≤ (P.PJ ι κ) {x | ENNReal.ofReal ((t / Q.s) ^ 2) ≤ ENNReal.ofReal ((F s x - c0) ^ 2)} :=
        measure_mono hsub
    _ ≤ (∫⁻ x, ENNReal.ofReal ((F s x - c0) ^ 2) ∂(P.PJ ι κ)) / ENNReal.ofReal ((t / Q.s) ^ 2) := by
        rwa [ENNReal.le_div_iff_mul_le (Or.inl hne) (Or.inl htop), mul_comm]
    _ = ENNReal.ofReal (∫ x, (F s x - c0) ^ 2 ∂(P.PJ ι κ)) / ENNReal.ofReal ((t / Q.s) ^ 2) := by rw [hlint]
    _ ≤ ENNReal.ofReal (C / nR) / ENNReal.ofReal ((t / Q.s) ^ 2) :=
        ENNReal.div_le_div_right (ENNReal.ofReal_le_ofReal hsq_le) _
    _ = ENNReal.ofReal ((C / nR) / (t / Q.s) ^ 2) := by
        rw [ENNReal.ofReal_div_of_pos (sq_pos_of_pos (div_pos ht hs0))]
    _ = ENNReal.ofReal (C / t ^ 2) := by
        congr 1; rw [div_pow, Q.s_sq]; field_simp

end PopProb

end Transfer

/-! ### Gaussian row inputs: the Poincaré bound with the factor `λ(w)` -/

section FamGaussLam

variable {ι κ K τ EL ER : Type*} [Fintype ι] [Fintype κ] [Fintype K] [Fintype τ]
  [DecidableEq ι] [DecidableEq κ] [DecidableEq K]
  [NormedAddCommGroup EL] [NormedSpace ℝ EL] [MeasurableSpace EL] [BorelSpace EL]
  [SecondCountableTopology EL] [CompleteSpace EL]
  [NormedAddCommGroup ER] [NormedSpace ℝ ER] [MeasurableSpace ER] [BorelSpace ER]
  [SecondCountableTopology ER] [CompleteSpace ER]
  {S : Cols K} (P : PopProb S τ EL ER) (V : KP S)

local notation "Sp" => EuclideanSpace ℝ ((ι ⊕ κ) × K)
local notation "nR" => (Fintype.card ι : ℝ)
local notation "θs" => Frozen.Core.thS
local notation "W" => (ι → EL) × (κ → ER)

/-- **Poincaré bound at `s = 0` with a weight `Λ(w)`**: if `rowNormSq(∂_w F) ≤ K_f/n · Λ(w) W_t^{4(q+1)}` and
`E_w[Λ M_w] ≤ L_M`, then `Var_w(E_g F) ≤ (π²/4)(v_L + v_R) K_f L_M / n`. -/
theorem PopProb.var0_le_abstract_w [Nonempty ι] [Nonempty κ] [IsGaussian P.PL] [IsGaussian P.PR]
    {Q : Consts ι κ} (H : P.QHyps Q) (q : ℕ) {F : W × (Fin (NC ι κ K + 1) → ℝ) → ℝ}
    (hFc : Continuous F) (hFi : ∀ w, Integrable (fun g => F (w, g)) (gaussPi (NC ι κ K + 1)))
    (hF2 : Integrable (fun x => F x ^ 2) (P.PJ ι κ))
    (hcd : ∀ g, ContDiff ℝ 1 fun w => F (w, g)) {Kf : ℝ} (hKf : 0 ≤ Kf)
    {Λ : W → ℝ} (hΛm : Measurable Λ) (hΛ0 : ∀ w, 0 ≤ Λ w)
    (hbd : ∀ g w, rowNormSq (fderiv ℝ (fun w' => F (w', g)) w) ≤
      Kf / nR * Λ w * Mask.Wt (P.inst V w.1 w.2).core (θs 0 g) ^ (4 * (q + 1)))
    (hLM : Integrable (fun w => Λ w * P.Mw V q w) (PW ι κ P.PL P.PR)) {LM : ℝ}
    (hLMb : ∫ w, Λ w * P.Mw V q w ∂(PW ι κ P.PL P.PR) ≤ LM) :
    variance (fun w : W => ∫ g, F (w, g) ∂(gaussPi (NC ι κ K + 1))) (PW ι κ P.PL P.PR) ≤
      Real.pi ^ 2 / 4 * (rowVar P.PL + rowVar P.PR) * Kf * LM / nR := by
  have := P.pL
  have := P.pR
  set γ := gaussPi (NC ι κ K + 1)
  set μW := PW ι κ P.PL P.PR
  set μ0 : W → ℝ := fun w => ∫ g, F (w, g) ∂γ
  set N := 4 * (q + 1)
  have hF0_int : Integrable F (P.PJ ι κ) :=
    ((memLp_two_iff_integrable_sq hFc.aestronglyMeasurable).2 hF2).integrable one_le_two
  have hμ0_int : Integrable μ0 μW := hF0_int.integral_prod_left
  -- Step 1
  have hevar1 : evariance μ0 μW ≤
      ∫⁻ g, (∫⁻ w, (∫⁻ w', ‖F (w', g) - F (w, g)‖ₑ ^ 2 ∂μW) ∂μW) ∂γ := by
    refine (evar_le_double μW hμ0_int).trans ?_
    have hstep : ∀ w : W,
        ∫⁻ w', ‖μ0 w' - μ0 w‖ₑ ^ 2 ∂μW ≤ ∫⁻ w', (∫⁻ g, ‖F (w', g) - F (w, g)‖ₑ ^ 2 ∂γ) ∂μW := fun w =>
      lintegral_mono fun w' => by
        have e : μ0 w' - μ0 w = ∫ g, (F (w', g) - F (w, g)) ∂γ := (integral_sub (hFi w') (hFi w)).symm
        rw [e]
        exact sq_int_le γ ((hFi w').sub (hFi w)).aestronglyMeasurable
    refine (lintegral_mono hstep).trans (le_of_eq ?_)
    have hm_all : Measurable fun p : (W × W) × (Fin (NC ι κ K + 1) → ℝ) =>
        ‖F (p.1.2, p.2) - F (p.1.1, p.2)‖ₑ ^ 2 := by
      have hc : Continuous fun p : (W × W) × (Fin (NC ι κ K + 1) → ℝ) =>
          F (p.1.2, p.2) - F (p.1.1, p.2) :=
        (hFc.comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd)).sub
          (hFc.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd))
      exact hc.measurable.eNorm.pow_const 2
    have hswap1 : ∫⁻ w, (∫⁻ w', (∫⁻ g, ‖F (w', g) - F (w, g)‖ₑ ^ 2 ∂γ) ∂μW) ∂μW =
        ∫⁻ p : W × W, (∫⁻ g, ‖F (p.2, g) - F (p.1, g)‖ₑ ^ 2 ∂γ) ∂(μW.prod μW) := by
      rw [lintegral_prod _ (hm_all.lintegral_prod_right' (ν := γ)).aemeasurable]
    rw [hswap1, lintegral_lintegral_swap hm_all.aemeasurable]
    refine lintegral_congr fun g => ?_
    have hm_g : Measurable fun p : W × W => ‖F (p.2, g) - F (p.1, g)‖ₑ ^ 2 :=
      ((hFc.comp (continuous_snd.prodMk continuous_const)).sub
        (hFc.comp (continuous_fst.prodMk continuous_const))).measurable.eNorm.pow_const 2
    rw [lintegral_prod _ hm_g.aemeasurable]
  -- Step 2
  set Kfac : ℝ := Kf / nR
  have hKfac0 : 0 ≤ Kfac := div_nonneg hKf (nR_pos Q).le
  set Kpoin : ℝ := Real.pi ^ 2 / 4 * (rowVar P.PL + rowVar P.PR)
  have hKpoin0 : 0 ≤ Kpoin := mul_nonneg (by positivity) (add_nonneg (rowVar_nonneg _) (rowVar_nonneg _))
  set Wf : W × (Fin (NC ι κ K + 1) → ℝ) → ℝ := fun x => Mask.Wt (P.inst V x.1.1 x.1.2).core (θs 0 x.2) ^ N
  have hWf0 : ∀ x, 0 ≤ Wf x := fun x =>
    pow_nonneg (by have := Mask.one_le_Wt ((P.inst V x.1.1 x.1.2).bhyps H.h3 H.h4 H.hQ) (θs 0 x.2); linarith) _
  have hWt_meas : Measurable fun x : W × (Fin (NC ι κ K + 1) → ℝ) => ENNReal.ofReal (Wf x) := by
    have hX_c : Continuous fun x : W × (Fin (NC ι κ K + 1) → ℝ) =>
        (P.inst V x.1.1 x.1.2).core.X (θs 0 x.2) := P.continuous_Xs V 0
    have hκ_c : Continuous fun x : W × (Fin (NC ι κ K + 1) → ℝ) =>
        (P.inst V x.1.1 x.1.2).core.κb (θs 0 x.2) := by
      have e : ∀ x : W × (Fin (NC ι κ K + 1) → ℝ),
          (P.inst V x.1.1 x.1.2).core.κb (θs 0 x.2) =
            (1 + (1 + (P.inst V (fun _ : ι => (0 : EL)) (fun _ : κ => (0 : ER))).cH +
              ‖(P.inst V (fun _ : ι => (0 : EL)) (fun _ : κ => (0 : ER))).data.S0‖)) ^ ((Cols.glay ι κ S).m - 1) :=
        fun x => by
          show CData.κb _ _ _ (θs 0 x.2) = _
          simp only [CData.κb, CData.βb, Frozen.Core.thS, Frozen.Core.th, Real.sqrt_zero, abs_zero, zero_mul,
            add_zero, sub_zero, Real.sqrt_one, one_pow, one_mul]
          rfl
      simp_rw [e]; exact continuous_const
    have hWt_c : Continuous Wf := by
      simp only [Wf]; unfold Mask.Wt
      exact ((hκ_c.pow 5).mul (continuous_const.add (hX_c.norm.div_const _))).pow _
    exact ENNReal.continuous_ofReal.comp hWt_c |>.measurable
  have hevar2 : ∫⁻ g, (∫⁻ w, (∫⁻ w', ‖F (w', g) - F (w, g)‖ₑ ^ 2 ∂μW) ∂μW) ∂γ ≤
      ENNReal.ofReal Kpoin * ENNReal.ofReal Kfac *
        ∫⁻ w, ENNReal.ofReal (Λ w) * (∫⁻ g, ENNReal.ofReal (Wf (w, g)) ∂γ) ∂μW := by
    have hpt_g : ∀ g, ∫⁻ w, (∫⁻ w', ‖F (w', g) - F (w, g)‖ₑ ^ 2 ∂μW) ∂μW ≤
        ENNReal.ofReal Kpoin * ∫⁻ w, ENNReal.ofReal (Kfac * Λ w * Wf (w, g)) ∂μW :=
      fun g => row_poincare P.PL P.PR (hcd g) (hbd g)
    refine (lintegral_mono hpt_g).trans ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have hpull : ∀ g, ∫⁻ w, ENNReal.ofReal (Kfac * Λ w * Wf (w, g)) ∂μW =
        ENNReal.ofReal Kfac * ∫⁻ w, ENNReal.ofReal (Λ w) * ENNReal.ofReal (Wf (w, g)) ∂μW := fun g => by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_congr fun w => ?_
      rw [ENNReal.ofReal_mul (mul_nonneg hKfac0 (hΛ0 w)), ENNReal.ofReal_mul hKfac0, mul_assoc]
    simp_rw [hpull]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, mul_assoc]
    have hj : Measurable fun x : W × (Fin (NC ι κ K + 1) → ℝ) =>
        ENNReal.ofReal (Λ x.1) * ENNReal.ofReal (Wf x) :=
      ((hΛm.comp measurable_fst).ennreal_ofReal).mul hWt_meas
    rw [← lintegral_lintegral_swap hj.aemeasurable]
    refine le_of_eq (congrArg _ (congrArg _ (lintegral_congr fun w => ?_)))
    exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
  -- Step 3
  have hMw_bound : ∫⁻ w, ENNReal.ofReal (Λ w) * (∫⁻ g, ENNReal.ofReal (Wf (w, g)) ∂γ) ∂μW ≤
      ENNReal.ofReal LM := by
    have hinner : ∀ w : W, ENNReal.ofReal (Λ w) * ∫⁻ g, ENNReal.ofReal (Wf (w, g)) ∂γ ≤
        ENNReal.ofReal (Λ w * P.Mw V q w) := fun w => by
      have hi := (Mask.pg_Wt_s (P.inst V w.1 w.2).core 0 N).integrable
        (Mask.continuous_Wt_s (P.inst V w.1 w.2).core 0 N).aestronglyMeasurable
      have h0 : ∀ g, 0 ≤ Wf (w, g) := fun g => hWf0 (w, g)
      rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ h0), ENNReal.ofReal_mul (hΛ0 w)]
      exact mul_le_mul_right (ENNReal.ofReal_le_ofReal (P.moments_w V H.hα w q ⟨le_rfl, zero_le_one⟩)) _
    refine (lintegral_mono hinner).trans ?_
    rw [← ofReal_integral_eq_lintegral_ofReal hLM
      (ae_of_all _ fun w => mul_nonneg (hΛ0 w) (P.Mw_nonneg V H q w))]
    exact ENNReal.ofReal_le_ofReal hLMb
  -- Step 4
  have hLM0 : 0 ≤ LM := (integral_nonneg fun w => mul_nonneg (hΛ0 w) (P.Mw_nonneg V H q w)).trans hLMb
  have hevar_all : evariance μ0 μW ≤
      ENNReal.ofReal (Real.pi ^ 2 / 4 * (rowVar P.PL + rowVar P.PR) * Kf * LM / nR) := by
    refine (hevar1.trans hevar2).trans ?_
    refine (mul_le_mul_right hMw_bound _).trans (le_of_eq ?_)
    rw [← ENNReal.ofReal_mul hKpoin0, ← ENNReal.ofReal_mul (mul_nonneg hKpoin0 hKfac0)]
    congr 1
    simp only [Kpoin, Kfac]
    ring
  rw [variance]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hevar_all).trans
    (le_of_eq (ENNReal.toReal_ofReal (div_nonneg (by
      have := add_nonneg (rowVar_nonneg P.PL) (rowVar_nonneg P.PR); positivity) (nR_pos Q).le)))

/-- The gradient in the row inputs of `w ↦ ζ_w(x_0(w))`, with the factor `λ(w)` in the bounds. -/
lemma PopProb.rowNormSq_dF0_lam [Nonempty ι] [Nonempty κ] {Q : Consts ι κ} (H : P.QHyps Q)
    {CL CR : ℝ} (hCL : RowFamC1 P.FL CL) (hCR : RowFamC1 P.FR CR)
    (o : W → Frozen.Obs Sp) (hoC : ContDiff ℝ 1 fun p : W × Sp => (o p.1).Φ p.2)
    {Cζ Cξ : ℝ} (hC : 0 ≤ Cζ) (q : ℕ) {lam : W → ℝ} (hl0 : ∀ w, 0 ≤ lam w)
    (h1 : ∀ w z, ‖(o w).gΦ z‖ ≤ Cζ / Q.s * (1 + ‖z‖ / Q.s + lam w) ^ q)
    (hξ : ∀ w y, rowNormSq (fderiv ℝ (fun w' => (o w').Φ y) w) ≤
      Cξ ^ 2 / nR * (1 + ‖y‖ / Q.s + lam w) ^ (2 * q))
    (g : Fin (NC ι κ K + 1) → ℝ) :
    ContDiff ℝ 1 (fun w : W => (o w).Φ ((P.inst V w.1 w.2).core.X (θs 0 g))) ∧
    ∀ w : W, rowNormSq (fderiv ℝ (fun w' : W => (o w').Φ ((P.inst V w'.1 w'.2).core.X (θs 0 g))) w) ≤
      (2 * (max (P.FL.κr (-V.χR) * CL) (P.FR.κr (-(P.α • V.χL)) * CR)) ^ 2 * Cζ ^ 2 + 2 * Cξ ^ 2) / nR *
        (1 + lam w) ^ (2 * q) * Mask.Wt (P.inst V w.1 w.2).core (θs 0 g) ^ (4 * (q + 1)) := by
  set X : W → Sp := fun w => (P.inst V w.1 w.2).core.X (θs 0 g)
  have hXcd : ContDiff ℝ 1 X := P.contDiff_X0 V H hCL hCR g
  set Ψ : W × Sp → ℝ := fun p => (o p.1).Φ p.2
  have hcomp : ContDiff ℝ 1 (fun w : W => Ψ (w, X w)) := hoC.comp (contDiff_id.prodMk hXcd)
  refine ⟨hcomp, fun w => ?_⟩
  have hsplit := fderiv_pair_split (hoC.differentiable one_ne_zero) (hXcd.differentiable one_ne_zero) w
  have e : (fun w' : W => (o w').Φ ((P.inst V w'.1 w'.2).core.X (θs 0 g))) = fun w' => Ψ (w', X w') := rfl
  rw [e, hsplit]
  refine (rowNormSq_add_le _ _).trans ?_
  set KC : ℝ := max (P.FL.κr (-V.χR) * CL) (P.FR.κr (-(P.α • V.χL)) * CR)
  set Wt := Mask.Wt (P.inst V w.1 w.2).core (θs 0 g)
  set Λ := (1 + lam w) ^ (2 * q)
  have hB := (P.inst V w.1 w.2).bhyps H.h3 H.h4 H.hQ
  have hW1 : 1 ≤ Wt := Mask.one_le_Wt hB (θs 0 g)
  have hn := nR_pos Q
  have hs0 := Q.s_pos
  have hl := hl0 w
  have hΛ0 : 0 ≤ Λ := by positivity
  -- `x`-part, with `C_ζ(1 + λ)^q`
  have hCw : 0 ≤ Cζ * (1 + lam w) ^ q := by positivity
  have h1w : ∀ z, ‖(o w).gΦ z‖ ≤ Cζ * (1 + lam w) ^ q / Q.s * (1 + ‖z‖ / Q.s) ^ q := fun z => by
    refine (h1 w z).trans ?_
    have := one_add_pow_le (‖z‖ / Q.s) (lam w) (by positivity) hl q
    calc Cζ / Q.s * (1 + ‖z‖ / Q.s + lam w) ^ q ≤ Cζ / Q.s * ((1 + lam w) ^ q * (1 + ‖z‖ / Q.s) ^ q) :=
          mul_le_mul_of_nonneg_left this (by positivity)
      _ = _ := by ring
  have hb2 : rowNormSq (fderiv ℝ (fun w' => Ψ (w, X w')) w) ≤
      KC ^ 2 * (Cζ * (1 + lam w) ^ q) ^ 2 / nR * Wt ^ (4 * (q + 1)) :=
    (P.rowNormSq_dF0 V H hCL hCR (o w) hCw q h1w g).2 w
  have eC : (Cζ * (1 + lam w) ^ q) ^ 2 = Cζ ^ 2 * Λ := by simp only [Λ]; rw [mul_pow, ← pow_mul]; ring_nf
  rw [eC] at hb2
  -- `ξ`-part
  have hb1 : rowNormSq (fderiv ℝ (fun w' => Ψ (w', X w)) w) ≤ Cξ ^ 2 / nR * Λ * Wt ^ (4 * (q + 1)) := by
    refine (hξ w (X w)).trans ?_
    have hk : 1 ≤ (P.inst V w.1 w.2).core.κb (θs 0 g) ^ 5 := one_le_pow₀ (hB.hκ _)
    have hZ0 : 0 ≤ 1 + ‖X w‖ / Q.s := by positivity
    have hZ : 1 + ‖X w‖ / Q.s ≤ Wt := le_mul_of_one_le_left hZ0 hk
    have hsp := one_add_pow_le (‖X w‖ / Q.s) (lam w) (by positivity) hl (2 * q)
    have hZW : (1 + ‖X w‖ / Q.s) ^ (2 * q) ≤ Wt ^ (4 * (q + 1)) :=
      (pow_le_pow_left₀ hZ0 hZ _).trans (pow_le_pow_right₀ hW1 (by omega))
    have hc : 0 ≤ Cξ ^ 2 / nR := div_nonneg (sq_nonneg _) hn.le
    calc Cξ ^ 2 / nR * (1 + ‖X w‖ / Q.s + lam w) ^ (2 * q)
        ≤ Cξ ^ 2 / nR * (Λ * (1 + ‖X w‖ / Q.s) ^ (2 * q)) := mul_le_mul_of_nonneg_left hsp hc
      _ ≤ Cξ ^ 2 / nR * (Λ * Wt ^ (4 * (q + 1))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hZW hΛ0) hc
      _ = _ := by ring
  have e2 : (2 * KC ^ 2 * Cζ ^ 2 + 2 * Cξ ^ 2) / nR * Λ * Wt ^ (4 * (q + 1)) =
      2 * (Cξ ^ 2 / nR * Λ * Wt ^ (4 * (q + 1))) + 2 * (KC ^ 2 * (Cζ ^ 2 * Λ) / nR * Wt ^ (4 * (q + 1))) := by
    ring
  rw [e2]
  linarith

/-- The constant `V₀` of `var0_le_fam_lam`. -/
noncomputable def PopProb.V0Lam (Q : Consts ι κ) (CL CR Cζ Cξ : ℝ) (q : ℕ) (Λ4 : ℝ) : ℝ :=
  Real.pi ^ 2 / 4 * (rowVar P.PL + rowVar P.PR) *
    (2 * (max (P.FL.κr (-V.χR) * CL) (P.FR.κr (-(P.α • V.χL)) * CR)) ^ 2 * Cζ ^ 2 + 2 * Cξ ^ 2) *
      (Real.sqrt (Real.sqrt Λ4) * Real.sqrt (Real.sqrt (P.DMw4 V Q q)))

/-- `E_w[(1 + λ)^{2q} M_w] ≤ Λ₄^{1/4} (E M_w⁴)^{1/4}`. -/
lemma PopProb.int_LamMw_le [Nonempty ι] [Nonempty κ] {Q : Consts ι κ} (H : P.QHyps Q) (q : ℕ)
    {lam : W → ℝ} (hlm : Measurable lam) (hl0 : ∀ w, 0 ≤ lam w)
    (mNL : Integrable (fun ξ => g0sq P.FL ξ ^ (16 * (q + 1))) P.PL)
    (mNR : Integrable (fun ς => g0sq P.FR ς ^ (16 * (q + 1))) P.PR)
    {Λ4 : ℝ} (il : Integrable (fun w => (1 + lam w) ^ (8 * q)) (PW ι κ P.PL P.PR))
    (hΛ : ∫ w, (1 + lam w) ^ (8 * q) ∂(PW ι κ P.PL P.PR) ≤ Λ4) :
    ∫ w, (1 + lam w) ^ (2 * q) * P.Mw V q w ∂(PW ι κ P.PL P.PR) ≤
      Real.sqrt (Real.sqrt Λ4) * Real.sqrt (Real.sqrt (P.DMw4 V Q q)) := by
  have := P.pL
  have := P.pR
  set μW := PW ι κ P.PL P.PR
  set Λ : W → ℝ := fun w => (1 + lam w) ^ (2 * q)
  have hΛ0 : ∀ w : W, 0 ≤ Λ w := fun w => by have := hl0 w; positivity
  have hΛm : Measurable Λ := (measurable_const.add hlm).pow_const _
  have eΛ4 : ∀ w : W, Λ w ^ 4 = (1 + lam w) ^ (8 * q) := fun w => by simp only [Λ]; rw [← pow_mul]; ring_nf
  obtain ⟨iΛ2, bΛ2, -, -⟩ := mom_chain hΛm.aestronglyMeasurable hΛ0
    (il.congr (ae_of_all _ fun w => (eΛ4 w).symm)) (by simp_rw [eΛ4]; exact hΛ)
  obtain ⟨iM4, bM4⟩ := P.Mw4_int V H q mNL mNR
  have hMc := P.continuous_Mw (ι := ι) (κ := κ) V q
  obtain ⟨iM2, bM2, -, -⟩ := mom_chain (μ := μW) hMc.aestronglyMeasurable (P.Mw_nonneg V H q) iM4 bM4
  exact (cs_int (μ := μW) (f := Λ) (g := fun w => P.Mw V q w) hΛm.aestronglyMeasurable
    hMc.aestronglyMeasurable hΛ0 (P.Mw_nonneg V H q) iΛ2 iM2 (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    (by rw [Real.sq_sqrt (Real.sqrt_nonneg _)]; exact bΛ2)
    (by rw [Real.sq_sqrt (Real.sqrt_nonneg _)]; exact bM2)).2

/-- **Gaussian Poincaré bound for observables depending on the row inputs, with the factor `λ(w)`**:
`Var_w(E_g ζ_w(x_0)) ≤ V₀/n`, with `V₀` independent of `n`. -/
theorem PopProb.var0_le_fam_lam [Nonempty ι] [Nonempty κ] [IsGaussian P.PL] [IsGaussian P.PR]
    {Q : Consts ι κ} (H : P.QHyps Q) {CL CR : ℝ} (hCL : RowFamC1 P.FL CL) (hCR : RowFamC1 P.FR CR)
    (o : W → Frozen.Obs Sp) (hoC : ContDiff ℝ 1 fun p : W × Sp => (o p.1).Φ p.2)
    {Cζ Cξ : ℝ} (hC : 0 ≤ Cζ) (q : ℕ) {lam : W → ℝ} (hlm : Measurable lam) (hl0 : ∀ w, 0 ≤ lam w)
    (h1 : ∀ w z, ‖(o w).gΦ z‖ ≤ Cζ / Q.s * (1 + ‖z‖ / Q.s + lam w) ^ q)
    (hξ : ∀ w y, rowNormSq (fderiv ℝ (fun w' => (o w').Φ y) w) ≤
      Cξ ^ 2 / nR * (1 + ‖y‖ / Q.s + lam w) ^ (2 * q))
    (h00 : Integrable (fun w => (o w).Φ 0 ^ 2) (PW ι κ P.PL P.PR))
    (mNL : Integrable (fun ξ => g0sq P.FL ξ ^ (16 * (q + 1))) P.PL)
    (mNR : Integrable (fun ς => g0sq P.FR ς ^ (16 * (q + 1))) P.PR)
    {Λ4 : ℝ} (il : Integrable (fun w => (1 + lam w) ^ (8 * q)) (PW ι κ P.PL P.PR))
    (hΛ : ∫ w, (1 + lam w) ^ (8 * q) ∂(PW ι κ P.PL P.PR) ≤ Λ4) :
    variance (fun w : W => ∫ g, (o w).Φ ((P.inst V w.1 w.2).core.X (θs 0 g)) ∂(gaussPi (NC ι κ K + 1)))
      (PW ι κ P.PL P.PR) ≤ P.V0Lam V Q CL CR Cζ Cξ q Λ4 / nR := by
  have hoc : Continuous fun p : W × Sp => (o p.1).Φ p.2 := hoC.continuous
  have hFc : Continuous fun x : W × (Fin (NC ι κ K + 1) → ℝ) =>
      (o x.1).Φ ((P.inst V x.1.1 x.1.2).core.X (θs 0 x.2)) :=
    hoc.comp (continuous_fst.prodMk (P.continuous_Xs V 0))
  have hF2 := P.integrable_F2_lam V H o hoc hC q hlm hl0 h1 h00 mNL mNR il ⟨le_rfl, zero_le_one⟩
  have hKf : 0 ≤ 2 * (max (P.FL.κr (-V.χR) * CL) (P.FR.κr (-(P.α • V.χL)) * CR)) ^ 2 * Cζ ^ 2 + 2 * Cξ ^ 2 := by
    positivity
  have h := P.var0_le_abstract_w V H q (Λ := fun w => (1 + lam w) ^ (2 * q)) hFc (fun w => P.integrable_obs_w V w (o w) 0) hF2
    (fun g => (P.rowNormSq_dF0_lam V H hCL hCR o hoC hC q hl0 h1 hξ g).1) hKf
    ((measurable_const.add hlm).pow_const (2 * q)) (fun w => by have := hl0 w; positivity)
    (fun g w => (P.rowNormSq_dF0_lam V H hCL hCR o hoC hC q hl0 h1 hξ g).2 w)
    (P.integrable_LamMw V H q hlm hl0 mNL mNR il) (P.int_LamMw_le V H q hlm hl0 mNL mNR il hΛ)
  refine h.trans (le_of_eq ?_)
  simp only [PopProb.V0Lam]

/-- **`cor:obs-smooth`, variance part, in the paper's form, with Gaussian row inputs**: if `ζ_w(y)` is jointly `C¹`,
`‖∇_yζ_w‖ ≤ C_ζ/√n (1 + ‖y‖/√n + λ(w))^q`, `‖∇²_yζ_w‖ ≤ C_ζ/n (1 + ‖y‖/√n + λ(w))^q`,
`rowNormSq(∂_wζ_w(y)) ≤ C_ξ²/n (1 + ‖y‖/√n + λ(w))^{2q}`, `E_w ζ_w(0)² < ∞` and `E(1 + λ)^{8q} ≤ Λ₄`, then for every
`s ∈ [0, 1]`: `E(ζ(x_s) − E ζ(x_0))² ≤ C/n`, `Var ζ(x_s) ≤ C/n` and `P(|ζ(x_s) − E ζ(x_0)| ≥ t/√n) ≤ C/t²`, with `C`
independent of `n`. -/
theorem PopProb.obs_var_tail_ann_fam_lam [Nonempty ι] [Nonempty κ] [IsGaussian P.PL] [IsGaussian P.PR]
    {Q : Consts ι κ} (H : P.QHyps Q) (hA : S.A.Nonempty) (hV : P.Φ V = V)
    {CL CR : ℝ} (hCL : RowFamC1 P.FL CL) (hCR : RowFamC1 P.FR CR)
    (o : W → Frozen.Obs Sp) (hoC : ContDiff ℝ 1 fun p : W × Sp => (o p.1).Φ p.2)
    {Cζ Cξ : ℝ} (hC : 0 ≤ Cζ) (q : ℕ) {lam : W → ℝ} (hlm : Measurable lam) (hl0 : ∀ w, 0 ≤ lam w)
    (h1 : ∀ w z, ‖(o w).gΦ z‖ ≤ Cζ / Q.s * (1 + ‖z‖ / Q.s + lam w) ^ q)
    (h2 : ∀ w z, ‖fderiv ℝ (o w).gΦ z‖ ≤ Cζ / nR * (1 + ‖z‖ / Q.s + lam w) ^ q)
    (hξ : ∀ w y, rowNormSq (fderiv ℝ (fun w' => (o w').Φ y) w) ≤
      Cξ ^ 2 / nR * (1 + ‖y‖ / Q.s + lam w) ^ (2 * q))
    (h00 : Integrable (fun w => (o w).Φ 0 ^ 2) (PW ι κ P.PL P.PR))
    (mNL : Integrable (fun ξ => g0sq P.FL ξ ^ (16 * (q + 1))) P.PL)
    (mNR : Integrable (fun ς => g0sq P.FR ς ^ (16 * (q + 1))) P.PR)
    {Λ4 : ℝ} (il : Integrable (fun w => (1 + lam w) ^ (8 * q)) (PW ι κ P.PL P.PR))
    (hΛ : ∫ w, (1 + lam w) ^ (8 * q) ∂(PW ι κ P.PL P.PR) ≤ Λ4)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    let c0 := ∫ x, (o x.1).Φ ((P.inst V x.1.1 x.1.2).core.X (θs 0 x.2)) ∂(P.PJ ι κ)
    let C := 2 * P.CObsLamV V Q Cζ q Λ4 + 2 * P.V0Lam V Q CL CR Cζ Cξ q Λ4
    Integrable (fun x => ((o x.1).Φ ((P.inst V x.1.1 x.1.2).core.X (θs s x.2)) - c0) ^ 2) (P.PJ ι κ) ∧
    ∫ x, ((o x.1).Φ ((P.inst V x.1.1 x.1.2).core.X (θs s x.2)) - c0) ^ 2 ∂(P.PJ ι κ) ≤ C / nR ∧
    variance (fun x => (o x.1).Φ ((P.inst V x.1.1 x.1.2).core.X (θs s x.2))) (P.PJ ι κ) ≤ C / nR ∧
    ∀ t : ℝ, 0 < t →
      (P.PJ ι κ) {x | t / Q.s ≤ |(o x.1).Φ ((P.inst V x.1.1 x.1.2).core.X (θs s x.2)) - c0|} ≤
        ENNReal.ofReal (C / t ^ 2) :=
  P.obs_L2_var_tail_ann_lam V H hA hV o hoC.continuous hC q hlm hl0 h1 h2 h00 mNL mNR il hΛ hs
    (P.var0_le_fam_lam V H hCL hCR o hoC hC q hlm hl0 h1 hξ h00 mNL mNR il hΛ)

end FamGaussLam

/-- `E(1 + λ)^m ≤ 2^m (1 + E λ^m)`. -/
lemma one_add_pow_moment {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {l : Ω → ℝ}
    (hlm : Measurable l) (hl0 : ∀ x, 0 ≤ l x) (m : ℕ) {L : ℝ} (il : Integrable (fun x => l x ^ m) μ)
    (hL : ∫ x, l x ^ m ∂μ ≤ L) :
    Integrable (fun x => (1 + l x) ^ m) μ ∧ ∫ x, (1 + l x) ^ m ∂μ ≤ 2 ^ m * (1 + L) := by
  have hpt : ∀ x, (1 + l x) ^ m ≤ 2 ^ m * (1 + l x ^ m) := fun x => by
    have := add_pow_le' zero_le_one zero_le_one (hl0 x) m
    simpa using this
  have iD : Integrable (fun x => 2 ^ m * (1 + l x ^ m)) μ := ((integrable_const 1).add il).const_mul _
  have hi : Integrable (fun x => (1 + l x) ^ m) μ :=
    iD.mono' ((measurable_const.add hlm).pow_const m).aestronglyMeasurable (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (by have := hl0 x; positivity)]; exact hpt x)
  refine ⟨hi, (integral_mono hi iD hpt).trans ?_⟩
  rw [integral_const_mul, integral_add (integrable_const 1) il]
  simp only [integral_const, probReal_univ, one_smul]
  have : (0:ℝ) ≤ 2 ^ m := by positivity
  nlinarith

/-! ### Gradient descent with Gaussian labels and initial weights, `λ(w) = ‖ξ‖/√n` -/

section GDLam

open Fld

/-- **`cor:obs-smooth`, variance part, in the paper's form (with the factor `‖ξ‖/√n`), for non-convex gradient
descent** (`thm:nonconvex`) with Gaussian `y` and `w₀`, when `(y, z) ↦ ℓ'(z; y)` is jointly `C¹` with `|∂_y ℓ'| ≤ C_y`.
Here `λ(w) = (n⁻¹(Σ_i h_L(y_i)² + Σ_j h_R(w_{0,j})²))^{1/2}` (`h_L = h_R = |·|` gives `‖(y, w₀)‖/√n`), and the bounds
on `∇_yζ_w`, `∇²_yζ_w` and `∂_wζ_w` carry the factor `(1 + ‖y‖/√n + λ(w))^q`. -/
theorem GDPop.obs_var_tail_ann_gd_lam (D : GDPop) {M : ℕ} (hM : 0 < M)
    [IsGaussian D.PL] [IsGaussian D.PR]
    {Cy : ℝ} (hCy : 0 ≤ Cy)
    (hlp_cd : ContDiff ℝ 1 fun q : ℝ × ℝ => D.G.lp q.1 q.2)
    (hlp_dy : ∀ y u, |deriv (fun y' => D.G.lp y' u) y| ≤ Cy)
    {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] [Nonempty ι] [Nonempty κ]
    {Q : Consts ι κ} (H : (D.pop M).QHyps Q)
    (o : (ι → ℝ) × (κ → ℝ) → Frozen.Obs (EuclideanSpace ℝ ((ι ⊕ κ) × GK M)))
    (hoC : ContDiff ℝ 1 fun p : ((ι → ℝ) × (κ → ℝ)) × EuclideanSpace ℝ ((ι ⊕ κ) × GK M) => (o p.1).Φ p.2)
    {Cζ Cξ : ℝ} (hC : 0 ≤ Cζ) (q : ℕ)
    {hL hR : ℝ → ℝ} (hLm : Measurable hL) (hRm : Measurable hR)
    (iL : Integrable (fun y => hL y ^ (8 * q)) D.PL) (iR : Integrable (fun w => hR w ^ (8 * q)) D.PR)
    (h1 : ∀ w z, ‖(o w).gΦ z‖ ≤ Cζ / Q.s * (1 + ‖z‖ / Q.s + lamH hL hR w) ^ q)
    (h2 : ∀ w z, ‖fderiv ℝ (o w).gΦ z‖ ≤ Cζ / (Fintype.card ι : ℝ) * (1 + ‖z‖ / Q.s + lamH hL hR w) ^ q)
    (hξ : ∀ w y, rowNormSq (fderiv ℝ (fun w' => (o w').Φ y) w) ≤
      Cξ ^ 2 / (Fintype.card ι : ℝ) * (1 + ‖y‖ / Q.s + lamH hL hR w) ^ (2 * q))
    (h00 : Integrable (fun w => (o w).Φ 0 ^ 2) (PW ι κ D.PL D.PR))
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    let P := D.pop M
    let V := D.fp M
    let CL := (M : ℝ) * |D.G.η| * Cy
    let c0 := ∫ x, (o x.1).Φ ((P.inst V x.1.1 x.1.2).core.X (Frozen.Core.thS 0 x.2)) ∂(P.PJ ι κ)
    let Λ4 := 2 ^ (8 * q) * (1 + 2 ^ (4 * q) * ((∫ y, hL y ^ (8 * q) ∂D.PL) +
      Q.α⁻¹ ^ (4 * q) * ∫ w, hR w ^ (8 * q) ∂D.PR))
    let C := 2 * P.CObsLamV V Q Cζ q Λ4 + 2 * P.V0Lam V Q CL 1 Cζ Cξ q Λ4
    Integrable (fun x => ((o x.1).Φ ((P.inst V x.1.1 x.1.2).core.X (Frozen.Core.thS s x.2)) - c0) ^ 2) (P.PJ ι κ) ∧
    ∫ x, ((o x.1).Φ ((P.inst V x.1.1 x.1.2).core.X (Frozen.Core.thS s x.2)) - c0) ^ 2 ∂(P.PJ ι κ) ≤
      C / (Fintype.card ι : ℝ) ∧
    variance (fun x => (o x.1).Φ ((P.inst V x.1.1 x.1.2).core.X (Frozen.Core.thS s x.2))) (P.PJ ι κ) ≤
      C / (Fintype.card ι : ℝ) ∧
    ∀ t : ℝ, 0 < t →
      (P.PJ ι κ) {x | t / Q.s ≤ |(o x.1).Φ ((P.inst V x.1.1 x.1.2).core.X (Frozen.Core.thS s x.2)) - c0|} ≤
        ENNReal.ofReal (C / t ^ 2) := by
  have hmL : Integrable (fun y => |D.G.lp y 0| ^ (32 * (q + 1))) D.PL := by
    have hlip : ∀ y : ℝ, |D.G.lp y 0| ≤ |D.G.lp 0 0| + Cy * |y| := fun y => by
      have hdiff : ∀ x : ℝ, HasDerivAt (fun y' => D.G.lp y' 0) (deriv (fun y' => D.G.lp y' 0) x) x := fun x =>
        ((hlp_cd.comp (contDiff_id.prodMk contDiff_const)).differentiable one_ne_zero x).hasDerivAt
      have hsub : |D.G.lp y 0 - D.G.lp 0 0| ≤ Cy * |y| := by
        rcases lt_trichotomy 0 y with hy | rfl | hy
        · obtain ⟨c, _, hsl⟩ := exists_hasDerivAt_eq_slope (fun y' => D.G.lp y' 0)
            (fun x => deriv (fun y' => D.G.lp y' 0) x) hy
            (fun x _ => (hdiff x).continuousAt.continuousWithinAt) (fun x _ => hdiff x)
          have h1 : D.G.lp y 0 - D.G.lp 0 0 = deriv (fun y' => D.G.lp y' 0) c * y := by
            rw [sub_zero] at hsl; rw [hsl, div_mul_cancel₀ _ hy.ne']
          rw [h1, abs_mul]
          exact mul_le_mul_of_nonneg_right (hlp_dy c 0) (abs_nonneg y)
        · simp
        · obtain ⟨c, _, hsl⟩ := exists_hasDerivAt_eq_slope (fun y' => D.G.lp y' 0)
            (fun x => deriv (fun y' => D.G.lp y' 0) x) hy
            (fun x _ => (hdiff x).continuousAt.continuousWithinAt) (fun x _ => hdiff x)
          have h1 : D.G.lp 0 0 - D.G.lp y 0 = deriv (fun y' => D.G.lp y' 0) c * (-y) := by
            rw [zero_sub] at hsl; rw [hsl, div_mul_cancel₀ _ (neg_pos.2 hy).ne']
          rw [abs_sub_comm, h1, abs_mul, abs_neg]
          exact mul_le_mul_of_nonneg_right (hlp_dy c 0) (abs_nonneg y)
      have := abs_add_le (D.G.lp 0 0) (D.G.lp y 0 - D.G.lp 0 0)
      simp only [add_sub_cancel] at this; linarith
    have hc : Continuous fun y : ℝ => |D.G.lp y 0| ^ (32 * (q + 1)) :=
      ((D.hl0.comp (continuous_id.prodMk continuous_const)).abs).pow _
    have hdom : Integrable (fun y : ℝ =>
        2 ^ (32 * (q + 1)) * |D.G.lp 0 0| ^ (32 * (q + 1)) +
          2 ^ (32 * (q + 1)) * Cy ^ (32 * (q + 1)) * |y| ^ (32 * (q + 1))) D.PL :=
      (integrable_const _).add ((integrable_abs_pow_of_gaussian (μ := D.PL) (32 * (q + 1))).const_mul _)
    refine hdom.mono' hc.aestronglyMeasurable (ae_of_all _ fun y => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (abs_nonneg _) _)]
    have h1' := pow_le_pow_left₀ (abs_nonneg _) (hlip y) (32 * (q + 1))
    have h2' := add_pow_le' (q := 32 * (q + 1)) (abs_nonneg (D.G.lp 0 0)) hCy (abs_nonneg y)
    refine (h1'.trans h2').trans (le_of_eq ?_)
    ring
  have hmR : Integrable (fun w : ℝ => |w| ^ (32 * (q + 1))) D.PR :=
    integrable_abs_pow_of_gaussian (μ := D.PR) (32 * (q + 1))
  have := D.pL
  have := D.pR
  have hmNL := int_g0sqN (N := 16 * (q + 1)) (D.famL M) D.PL
    (by simpa [show 2 * (16 * (q + 1)) = 32 * (q + 1) by omega] using hmL) (by positivity) le_rfl (D.norm_grL M)
  have hmNR := int_g0sqN (N := 16 * (q + 1)) (D.famR M) D.PR (h := fun w => w)
    (by simpa [show 2 * (16 * (q + 1)) = 32 * (q + 1) by omega] using hmR) zero_le_one (by positivity) (D.norm_grR M)
  have e8 : 2 * (4 * q) = 8 * q := by ring
  obtain ⟨li, le⟩ := lamH_moment (ι := ι) (κ := κ) Q D.PL D.PR hLm hRm (4 * q) (by rw [e8]; exact iL)
    (by rw [e8]; exact iR)
  rw [e8] at li le
  obtain ⟨il, hΛ⟩ := one_add_pow_moment (measurable_lamH hLm hRm) (lamH_nonneg hL hR) (8 * q) li le
  have : IsGaussian (D.pop M).PL := ‹IsGaussian D.PL›
  have : IsGaussian (D.pop M).PR := ‹IsGaussian D.PR›
  exact (D.pop M).obs_var_tail_ann_fam_lam (D.fp M) H ⟨_, mem_U ⟨0, hM⟩⟩ (D.pop M).fp_spec
    (D.rowFamC1_L M hCy hlp_cd hlp_dy) (D.rowFamC1_R M) o hoC hC q (measurable_lamH hLm hRm) (lamH_nonneg hL hR)
    h1 h2 hξ h00 hmNL hmNR il hΛ hs

end GDLam

end FrozenCGMT.MSR
