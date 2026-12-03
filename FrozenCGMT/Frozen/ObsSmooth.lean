/-
**`cor:obs-smooth`: normalised smooth observables, any polynomial order `q`.**

* `moment_even`: `E‖ψ‖^{2k} ≤ (1·3⋯(2k−1)) Tᵏ` for a Gaussian vector `ψ` with `E‖ψ‖² = T`.
* `aprioriK`: **`lem:apriori` at every order**: `E Z_s^{2k} ≤ Mk` with `Mk` independent of `n`.
* `obs_smooth`: with `‖∇ζ(x)‖ ≤ C_ζ n^{-1/2} Z^q`, `‖∇²ζ(x)‖ ≤ C_ζ n^{-1} Z^q`,
  `|E ζ(x₁) − E ζ(x₀)| ≤ K/√n` (fixed row inputs), and `obs_smooth_var`: `Var ζ(x_s) ≤ K'/n` over the Gaussian variables.
* `joint_obs_smooth`: jointly over the row inputs, `ζ_w(x₁) = E[ζ_w(x₀) | w] + O_P(n^{-1/2})`.
-/
import FrozenCGMT.Frozen.ObsGen
import FrozenCGMT.Frozen.RowJoint

open Matrix Finset RealInnerProductSpace FrozenCGMT.Gauss MeasureTheory WithLp ProbabilityTheory

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxSynthPendingDepth 3

namespace FrozenCGMT.Gauss

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {N : ℕ}

/-- `1·3⋯(2k−1)`. -/
def oddFact : ℕ → ℝ
  | 0 => 1
  | k + 1 => (2 * k + 1) * oddFact k

lemma oddFact_nonneg : ∀ k, 0 ≤ oddFact k
  | 0 => zero_le_one
  | k + 1 => mul_nonneg (by positivity) (oddFact_nonneg k)

lemma pg_linL_pow (v : Fin (N + 1) → E) (k : ℕ) : PolyGrowth (fun g => (‖linL v g‖ ^ 2) ^ k) :=
  ((polyGrowth_norm.comp (g := linL v) (K := ‖linL v‖) fun g =>
    ((linL v).le_opNorm g).trans (by nlinarith [norm_nonneg g, norm_nonneg (linL v)])).pow 2).pow k

lemma int_linL_pow (v : Fin (N + 1) → E) (k : ℕ) :
    Integrable (fun g => (‖linL v g‖ ^ 2) ^ k) (gaussPi (N + 1)) :=
  (pg_linL_pow v k).integrable (by have := (linL v).continuous; fun_prop)

/-- One step of the moment recursion, by integration by parts. -/
lemma moment_step (v : Fin (N + 1) → E) (k : ℕ) :
    ∫ g, (‖linL v g‖ ^ 2) ^ (k + 1) ∂(gaussPi (N + 1)) ≤
      (2 * k + 1) * Tv v * ∫ g, (‖linL v g‖ ^ 2) ^ k ∂(gaussPi (N + 1)) := by
  set L := linL v with hL
  -- the derivative of `⟪v_c, Lg⟫ ‖Lg‖^{2k}`
  have hF : ∀ c, ∀ g : Fin (N + 1) → ℝ, pd (fun g => ⟪v c, L g⟫ * (‖L g‖ ^ 2) ^ k) c g =
      ‖v c‖ ^ 2 * (‖L g‖ ^ 2) ^ k +
        ⟪v c, L g⟫ * (k * (‖L g‖ ^ 2) ^ (k - 1) * (2 * ⟪L g, v c⟫)) := fun c g => by
    have h1 : HasFDerivAt (fun g => ⟪v c, L g⟫) ((innerSL ℝ (v c)).comp L) g :=
      ((innerSL ℝ (v c)).comp L).hasFDerivAt
    have h2 : HasFDerivAt (fun g => ‖L g‖ ^ 2) ((2 : ℝ) • (innerSL ℝ (L g)).comp L) g := by
      have := L.hasFDerivAt (x := g).norm_sq
      convert this using 1
      ext x; simp
    have h3 : HasFDerivAt (fun g => ⟪v c, L g⟫ * (‖L g‖ ^ 2) ^ k) _ g := h1.mul (h2.pow k)
    unfold pd
    rw [h3.fderiv]
    have e : L (Pi.single c 1) = v c := linL_single v c
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.comp_apply, innerSL_apply_apply, e, smul_eq_mul, real_inner_self_eq_norm_sq]
    simp
    ring
  have cL : Continuous L := L.continuous
  have pv : ∀ c, PolyGrowth (fun g => ⟪v c, L g⟫) := fun c => pg_linear ((innerSL ℝ (v c)).comp L)
  have pv' : ∀ c, PolyGrowth (fun g => ⟪L g, v c⟫) := fun c => by
    simpa only [real_inner_comm] using pv c
  have ibp : ∀ c, ∫ g, g c * (⟪v c, L g⟫ * (‖L g‖ ^ 2) ^ k) ∂(gaussPi (N + 1)) =
      ∫ g, (‖v c‖ ^ 2 * (‖L g‖ ^ 2) ^ k +
        ⟪v c, L g⟫ * (k * (‖L g‖ ^ 2) ^ (k - 1) * (2 * ⟪L g, v c⟫))) ∂(gaussPi (N + 1)) := fun c => by
    rw [gaussian_ibp c (F := fun g => ⟪v c, L g⟫ * (‖L g‖ ^ 2) ^ k)]
    · exact integral_congr_ae (Filter.Eventually.of_forall (hF c))
    · exact ((innerSL ℝ (v c)).comp L).contDiff.mul ((L.contDiff.norm_sq ℝ).pow k)
    · exact (pv c).mul (pg_linL_pow v k)
    · rw [show pd (fun g => ⟪v c, L g⟫ * (‖L g‖ ^ 2) ^ k) c = _ from funext (hF c)]
      exact ((pg_linL_pow v k).const_mul _).add ((pv c).mul
        (((pg_linL_pow v (k - 1)).const_mul _).mul ((pv' c).const_mul _)))
  have hint : ∀ c, Integrable (fun g : Fin (N + 1) → ℝ => g c * (⟪v c, L g⟫ * (‖L g‖ ^ 2) ^ k))
      (gaussPi (N + 1)) := fun c =>
    (((pv c).mul (pg_linL_pow v k)).mul_coord c).integrable (by fun_prop)
  have hsum : ∀ g, (‖L g‖ ^ 2) ^ (k + 1) = ∑ c, g c * (⟪v c, L g⟫ * (‖L g‖ ^ 2) ^ k) := fun g => by
    have : ‖L g‖ ^ 2 = ∑ c, g c * ⟪v c, L g⟫ := by
      rw [← real_inner_self_eq_norm_sq]
      conv_lhs => rw [hL, linL_apply v g]
      rw [sum_inner]
      refine sum_congr rfl fun c _ => ?_
      rw [real_inner_smul_left, ← linL_apply]
    rw [pow_succ']
    conv_lhs => rw [this]
    rw [sum_mul]
    refine sum_congr rfl fun c _ => ?_
    rw [← this]; ring
  simp_rw [hsum]
  rw [integral_finsetSum _ fun c _ => hint c]
  have hc : ∀ c, ∫ g, g c * (⟪v c, L g⟫ * (‖L g‖ ^ 2) ^ k) ∂(gaussPi (N + 1)) ≤
      ‖v c‖ ^ 2 * ((2 * k + 1) * ∫ g, (‖L g‖ ^ 2) ^ k ∂(gaussPi (N + 1))) := fun c => by
    rw [ibp c, ← integral_const_mul, ← integral_const_mul]
    refine integral_mono ?_ (((int_linL_pow v k).const_mul _).const_mul _) fun g => ?_
    · refine PolyGrowth.integrable (((pg_linL_pow v k).const_mul _).add ((pv c).mul
        (((pg_linL_pow v (k - 1)).const_mul _).mul ((pv' c).const_mul _)))) (by fun_prop)
    · have h1 : ⟪v c, L g⟫ * ⟪L g, v c⟫ ≤ ‖v c‖ ^ 2 * ‖L g‖ ^ 2 := by
        rw [real_inner_comm (v c) (L g), ← sq, ← sq_abs, ← mul_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) 2
      rcases k with _ | j
      · simp
      · have hq : 0 ≤ 2 * ((j + 1 : ℕ) : ℝ) * (‖L g‖ ^ 2) ^ j := by positivity
        have := mul_le_mul_of_nonneg_left h1 hq
        simp only [Nat.add_sub_cancel]
        have e : (‖L g‖ ^ 2) ^ (j + 1) = (‖L g‖ ^ 2) ^ j * ‖L g‖ ^ 2 := pow_succ _ _
        rw [e]
        nlinarith [this]
  refine (sum_le_sum fun c _ => hc c).trans (le_of_eq ?_)
  rw [← sum_mul, Tv]; ring

/-- `E‖ψ‖^{2k} ≤ (1·3⋯(2k−1)) Tᵏ`. -/
theorem moment_even (v : Fin (N + 1) → E) : ∀ k : ℕ,
    ∫ g, (‖linL v g‖ ^ 2) ^ k ∂(gaussPi (N + 1)) ≤ oddFact k * Tv v ^ k
  | 0 => by simp [oddFact]
  | k + 1 => by
      refine (moment_step v k).trans ?_
      have h := mul_le_mul_of_nonneg_left (moment_even v k)
        (mul_nonneg (by positivity : (0:ℝ) ≤ 2 * k + 1) (Tv_nonneg v))
      refine h.trans (le_of_eq ?_)
      simp only [oddFact]; ring

end FrozenCGMT.Gauss

namespace FrozenCGMT.Frozen.Model

open FrozenCGMT.Frozen.Core FrozenCGMT.Frozen.Data

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {N : ℕ} (m : Model E N)

/-- The a priori constant of order `2k`. -/
noncomputable def Mk (k : ℕ) (μ c₀ t₀ : ℝ) : ℝ :=
  2 ^ (2 * k) * ((1 + c₀ / μ) ^ (2 * k) + (1 / μ) ^ (2 * k) * (oddFact k * t₀ ^ k))

lemma pg_Zk (nn s : ℝ) (k : ℕ) :
    PolyGrowth (fun g : Fin (N + 1) → ℝ => (1 + ‖m.X (thS s g)‖ / Real.sqrt nn) ^ k) := by
  have : PolyGrowth (fun z : E => (1 + ‖z‖ / Real.sqrt nn) ^ k) := by
    have h := ((polyGrowth_const (E := E) 1).add (polyGrowth_norm.const_mul (Real.sqrt nn)⁻¹)).pow k
    simpa [div_eq_inv_mul] using h
  exact m.pg_comp_X (Real.sqrt s) (Real.sqrt (1 - s)) this

lemma cont_Zk (nn s : ℝ) (k : ℕ) :
    Continuous (fun g : Fin (N + 1) → ℝ => (1 + ‖m.X (thS s g)‖ / Real.sqrt nn) ^ k) := by
  have hc : Continuous (fun g : Fin (N + 1) → ℝ => m.X (th (Real.sqrt s) (Real.sqrt (1 - s)) g)) :=
    m.contDiff_X.continuous.comp (continuous_th _ _)
  exact (continuous_const.add (hc.norm.div_const _)).pow k

/-- **`lem:apriori`, every order.** -/
theorem aprioriK (k : ℕ) {nn c₀ t₀ : ℝ} (hn : 0 < nn) (hc₀ : 0 ≤ c₀) (hf0 : ‖m.gf 0‖ ≤ c₀ * Real.sqrt nn)
    (hT : Tv m.nv ≤ t₀ * nn) {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) :
    ∫ g, (1 + ‖m.X (thS s g)‖ / Real.sqrt nn) ^ (2 * k) ∂(gaussPi (N + 1)) ≤ Mk k m.μ c₀ t₀ := by
  have hμ := m.hμ
  have hsq : 0 < Real.sqrt nn := Real.sqrt_pos.2 hn
  set A := 1 + c₀ / m.μ
  set B := 1 / m.μ
  have hA : 0 ≤ A := by positivity
  have hB : 0 ≤ B := by positivity
  have hb : |Real.sqrt (1 - s)| ≤ 1 := by
    rw [abs_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_le_one]; linarith [hs.1]
  have hadd : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → (a + b) ^ (2 * k) ≤ 2 ^ (2 * k) * (a ^ (2 * k) + b ^ (2 * k)) := by
    intro a b ha hb
    rcases le_total a b with h | h
    · calc (a + b) ^ (2 * k) ≤ (2 * b) ^ (2 * k) := pow_le_pow_left₀ (by positivity) (by linarith) _
        _ = 2 ^ (2 * k) * b ^ (2 * k) := mul_pow _ _ _
        _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) (by positivity)
    · calc (a + b) ^ (2 * k) ≤ (2 * a) ^ (2 * k) := pow_le_pow_left₀ (by positivity) (by linarith) _
        _ = 2 ^ (2 * k) * a ^ (2 * k) := mul_pow _ _ _
        _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (by positivity)
  set c := 2 ^ (2 * k) * (B ^ (2 * k) / nn ^ k) with hcd
  have hpt : ∀ g : Fin (N + 1) → ℝ, (1 + ‖m.X (thS s g)‖ / Real.sqrt nn) ^ (2 * k) ≤
      2 ^ (2 * k) * A ^ (2 * k) + c * (‖linL m.nv g‖ ^ 2) ^ k := fun g => by
    have hx := m.norm_X_le_psi (thS s g)
    simp only [thS, th] at hx
    have hy := norm_nonneg (linL m.nv g)
    have h1 : 1 + ‖m.X (thS s g)‖ / Real.sqrt nn ≤ A + B * (‖linL m.nv g‖ / Real.sqrt nn) := by
      have : ‖m.X (thS s g)‖ ≤ (‖linL m.nv g‖ + c₀ * Real.sqrt nn) / m.μ := by
        refine hx.trans (div_le_div_of_nonneg_right ?_ hμ.le)
        have := mul_le_mul_of_nonneg_right hb hy
        linarith
      have h2 := div_le_div_of_nonneg_right this hsq.le
      have e : (‖linL m.nv g‖ + c₀ * Real.sqrt nn) / m.μ / Real.sqrt nn =
          c₀ / m.μ + B * (‖linL m.nv g‖ / Real.sqrt nn) := by
        simp only [B]; field_simp; ring
      simp only [A]; linarith
    refine (pow_le_pow_left₀ (by positivity) h1 _).trans ((hadd _ _ hA (by positivity)).trans (le_of_eq ?_))
    have : Real.sqrt nn ^ (2 * k) = nn ^ k := by rw [pow_mul, Real.sq_sqrt hn.le]
    rw [mul_pow, div_pow (‖linL m.nv g‖), this, pow_mul ‖linL m.nv g‖, hcd]; ring
  have hc0 : 0 ≤ c := by positivity
  calc _ ≤ ∫ g, (2 ^ (2 * k) * A ^ (2 * k) + c * (‖linL m.nv g‖ ^ 2) ^ k) ∂(gaussPi (N + 1)) :=
        integral_mono ((m.pg_Zk nn s _).integrable (m.cont_Zk nn s _).aestronglyMeasurable)
          ((integrable_const _).add ((int_linL_pow m.nv k).const_mul _)) hpt
    _ = 2 ^ (2 * k) * A ^ (2 * k) + c * ∫ g, (‖linL m.nv g‖ ^ 2) ^ k ∂(gaussPi (N + 1)) := by
        rw [integral_add (integrable_const _) ((int_linL_pow m.nv k).const_mul _),
          integral_const_mul c (fun g => (‖linL m.nv g‖ ^ 2) ^ k)]
        simp
    _ ≤ 2 ^ (2 * k) * A ^ (2 * k) + c * (oddFact k * (t₀ * nn) ^ k) := by
        refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ((moment_even m.nv k).trans ?_) hc0)
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Tv_nonneg _) hT k) (oddFact_nonneg k)
    _ = Mk k m.μ c₀ t₀ := by
        show _ = 2 ^ (2 * k) * (A ^ (2 * k) + B ^ (2 * k) * (oddFact k * t₀ ^ k))
        rw [hcd, mul_pow]; field_simp

end FrozenCGMT.Frozen.Model

namespace FrozenCGMT.Bridge

open FrozenCGMT.Est (vn OpLe Consts)

variable {ι κ K : Type*} [Fintype ι] [Fintype κ] [Fintype K]
  [DecidableEq ι] [DecidableEq κ] [DecidableEq K]

local notation "Sp" => EuclideanSpace ℝ ((ι ⊕ κ) × K)
local notation "nR" => (Fintype.card ι : ℝ)
local notation "pR" => (Fintype.card κ : ℝ)

variable {N : ℕ} {Λ : Type*} [Fintype Λ]

local notation "γ" => gaussPi (N + 1)
local notation "θs" => Frozen.Core.thS

/-- `Mk` at the model's constants. -/
noncomputable def Mkc {m : Frozen.Model Sp N} (C : Coords m Λ) (k : ℕ) (c₀ : ℝ) : ℝ :=
  Frozen.Model.Mk k m.μ c₀ (trace C.QR + trace C.QL)

/-- The normalisation `‖∇ζ‖ ≤ C_ζ n^{-1/2} Z^q`, `‖∇²ζ‖ ≤ C_ζ n^{-1} Z^q` of `cor:obs-smooth`. -/
structure ObsNorm (o : Frozen.Obs Sp) (Q : Consts ι κ) (cζ : ℝ) (q : ℕ) : Prop where
  hg : ∀ z, ‖o.gΦ z‖ ≤ cζ * Q.s⁻¹ * (1 + ‖z‖ / Q.s) ^ q
  hH : ∀ z, ‖fderiv ℝ o.gΦ z‖ ≤ cζ * nR⁻¹ * (1 + ‖z‖ / Q.s) ^ q

/-- The constant of `obs_smooth`. -/
noncomputable def KS {m : Frozen.Model Sp N} (C : Coords m Λ) (Q : Consts ι κ) (K : Type*) [Fintype K]
    [DecidableEq K] (c₀ Eb cζ : ℝ) (q : ℕ) : ℝ :=
  cObs C Q K (Real.sqrt (Real.sqrt (M4c C c₀))) (Cvar Q K (Vc C Q c₀) * Eb) *
    (cζ * (Real.sqrt (Real.sqrt (Mkc C (2 * q) c₀)) + Real.sqrt (Mkc C q c₀)))

/-- **`cor:obs-smooth`, mean** (fixed row inputs): `|E ζ(x₁) − E ζ(x₀)| ≤ K_S/√n`. -/
theorem obs_smooth [Nonempty K] {m : Frozen.Model Sp N} {C : Coords m Λ} {Q : Consts ι κ}
    (H : MHyps C Q) {c₀ : ℝ} (hc₀ : 0 ≤ c₀) (hf0 : ‖m.gf 0‖ ≤ c₀ * Real.sqrt nR) {Eb : ℝ} (hEb : 0 ≤ Eb)
    (hB : ∀ s ∈ Set.Icc (0:ℝ) 1, ‖βv C s‖ + Q.s⁻¹ ≤ Eb * Q.s⁻¹) {o : Frozen.Obs Sp} {cζ : ℝ}
    (hcζ : 0 ≤ cζ) {q : ℕ} (ho : ObsNorm o Q cζ q) :
    |∫ g, o.Φ (m.X (θs 1 g)) ∂γ - ∫ g, o.Φ (m.X (θs 0 g)) ∂γ| ≤ KS C Q K c₀ Eb cζ q / Q.s := by
  have hn := nR_pos Q
  have hs0 := Q.s_pos
  have hT : Tv m.nv ≤ (trace C.QR + trace C.QL) * nR := by rw [Tv_eq C (Q := Q), mul_comm]
  set m1 := Mkc C (2 * q) c₀
  set m2 := Mkc C q c₀
  have pos : ∀ k s, 0 ≤ ∫ g, (1 + ‖m.X (θs s g)‖ / Q.s) ^ k ∂γ := fun k s =>
    integral_nonneg fun g => pow_nonneg (add_nonneg zero_le_one (div_nonneg (norm_nonneg _) hs0.le)) _
  have hm : ∀ k, ∀ s ∈ Set.Ioo (0:ℝ) 1, ∫ g, (1 + ‖m.X (θs s g)‖ / Q.s) ^ (2 * k) ∂γ ≤ Mkc C k c₀ :=
    fun k s hs => m.aprioriK k hn hc₀ hf0 hT (Set.Ioo_subset_Icc_self hs)
  have hhalf : (1/2 : ℝ) ∈ Set.Ioo (0:ℝ) 1 := by constructor <;> norm_num
  have m1n : 0 ≤ m1 := (pos _ _).trans (hm (2 * q) _ hhalf)
  have m2n : 0 ≤ m2 := (pos _ _).trans (hm q _ hhalf)
  have i : ∀ k s, Integrable (fun g => (1 + ‖m.X (θs s g)‖ / Q.s) ^ k) γ := fun k s =>
    (m.pg_Zk nR s k).integrable (m.cont_Zk nR s k).aestronglyMeasurable
  have Z0 : ∀ s (g : Fin (N + 1) → ℝ), 0 ≤ 1 + ‖m.X (θs s g)‖ / Q.s := fun s g =>
    add_nonneg zero_le_one (div_nonneg (norm_nonneg _) hs0.le)
  have h := obs_general H hc₀ hf0 hEb hB o (M₁ := cζ * Q.s⁻¹ * Real.sqrt (Real.sqrt m1))
    (M₂ := cζ * nR⁻¹ * Real.sqrt m2) (by positivity) (by positivity)
    (fun s hs => by
      have e4 : (cζ * Q.s⁻¹ * Real.sqrt (Real.sqrt m1)) ^ 4 = (cζ * Q.s⁻¹) ^ 4 * m1 := by
        rw [mul_pow, show Real.sqrt (Real.sqrt m1) ^ 4 = ((Real.sqrt (Real.sqrt m1)) ^ 2) ^ 2 by ring,
          Real.sq_sqrt (Real.sqrt_nonneg _), Real.sq_sqrt m1n]
      rw [e4]
      refine le_trans (integral_mono_of_nonneg (Filter.Eventually.of_forall fun g => by positivity)
        ((i (2 * (2 * q)) s).const_mul ((cζ * Q.s⁻¹) ^ 4)) (Filter.Eventually.of_forall fun g => ?_)) ?_
      · refine (pow_le_pow_left₀ (norm_nonneg _) (ho.hg _) 4).trans (le_of_eq ?_)
        show _ = (cζ * Q.s⁻¹) ^ 4 * (1 + ‖m.X (θs s g)‖ / Q.s) ^ (2 * (2 * q))
        rw [mul_pow, ← pow_mul]; congr 2; ring
      · rw [integral_const_mul]
        exact mul_le_mul_of_nonneg_left (hm (2 * q) s hs) (by positivity))
    (fun s hs => by
      rw [mul_pow, Real.sq_sqrt m2n]
      refine le_trans (integral_mono_of_nonneg (Filter.Eventually.of_forall fun g => by positivity)
        ((i (2 * q) s).const_mul ((cζ * nR⁻¹) ^ 2)) (Filter.Eventually.of_forall fun g => ?_)) ?_
      · refine (pow_le_pow_left₀ (norm_nonneg _) (ho.hH _) 2).trans (le_of_eq ?_)
        show _ = (cζ * nR⁻¹) ^ 2 * (1 + ‖m.X (θs s g)‖ / Q.s) ^ (2 * q)
        rw [mul_pow, ← pow_mul]; congr 2; ring
      · rw [integral_const_mul]
        exact mul_le_mul_of_nonneg_left (hm q s hs) (by positivity))
  refine h.trans (le_of_eq ?_)
  unfold KS
  rw [← Q.s_sq]
  field_simp
  rfl

/-- The variance constant of `cor:obs-smooth`. -/
noncomputable def KSv {m : Frozen.Model Sp N} (C : Coords m Λ) (Q : Consts ι κ) (c₀ cζ : ℝ) (q : ℕ) : ℝ :=
  (2 * Q.α + G0 C) * (cζ * Q.μ⁻¹) ^ 2 * Mkc C (q + 1) c₀

/-- **`cor:obs-smooth`, variance** (over the Gaussian variables, fixed row inputs): `Var ζ(x_s) ≤ K/n`. -/
theorem obs_smooth_var {m : Frozen.Model Sp N} {C : Coords m Λ} {Q : Consts ι κ}
    (H : MHyps C Q) {c₀ : ℝ} (hc₀ : 0 ≤ c₀) (hf0 : ‖m.gf 0‖ ≤ c₀ * Real.sqrt nR)
    {o : Frozen.Obs Sp} {cζ : ℝ} (hcζ : 0 ≤ cζ) {q : ℕ} (ho : ObsNorm o Q cζ q) {s : ℝ}
    (hs : s ∈ Set.Icc (0:ℝ) 1) :
    ∫ g, o.Φ (m.X (θs s g)) ^ 2 ∂γ - (∫ g, o.Φ (m.X (θs s g)) ∂γ) ^ 2 ≤ KSv C Q c₀ cζ q / nR := by
  have hn := nR_pos Q
  have hs0 := Q.s_pos
  have hμ := Q.hμ
  have hα := Q.hα
  have hG := G0_nonneg C
  have hT : Tv m.nv ≤ (trace C.QR + trace C.QL) * nR := by rw [Tv_eq C (Q := Q), mul_comm]
  obtain ⟨h1, h2⟩ := sqrt_s_le hs
  refine (m.var_Φ o (Real.sqrt s) (Real.sqrt (1 - s))).trans ?_
  have hint : ∀ c, Integrable (fun g => m.FΦd o (Real.sqrt s) (Real.sqrt (1 - s)) c g ^ 2) γ := fun c =>
    ((m.pg_FΦd o _ _ c).pow 2).integrable (((m.contDiff_FΦd o _ _ c).continuous.pow 2).aestronglyMeasurable)
  rw [← integral_finsetSum _ fun c _ => hint c]
  have hpt : ∀ g, ∑ c, m.FΦd o (Real.sqrt s) (Real.sqrt (1 - s)) c g ^ 2 ≤
      (2 * Q.α + G0 C) * (cζ * Q.μ⁻¹) ^ 2 / nR * (1 + ‖m.X (θs s g)‖ / Real.sqrt nR) ^ (2 * (q + 1)) := by
    intro g
    simp_rw [m.FΦd_eq o, neg_sq]
    set θ := Frozen.Core.th (Real.sqrt s) (Real.sqrt (1 - s)) g
    show _ ≤ (2 * Q.α + G0 C) * (cζ * Q.μ⁻¹) ^ 2 / nR * (1 + ‖m.X θ‖ / Real.sqrt nR) ^ (2 * (q + 1))
    set Z := 1 + ‖m.X θ‖ / Real.sqrt nR
    obtain ⟨-, e2, hZ⟩ := Z_facts Q ‖m.X θ‖ (norm_nonneg _)
    have hZ0 : 0 ≤ Z := zero_le_one.trans hZ
    refine (gradΦ_sum C Q θ (m.U o θ) h1 h2).trans ?_
    have hA : 2 * pR⁻¹ * ‖m.X θ‖ ^ 2 + G0 C ≤ (2 * Q.α + G0 C) * Z ^ 2 := by
      rw [pinv_eq Q]
      have hZ2 : 1 ≤ Z ^ 2 := one_le_pow₀ hZ
      have : 2 * (Q.α / nR) * ‖m.X θ‖ ^ 2 ≤ 2 * Q.α * Z ^ 2 := by
        calc 2 * (Q.α / nR) * ‖m.X θ‖ ^ 2 ≤ 2 * (Q.α / nR) * (nR * Z ^ 2) := by gcongr
          _ = 2 * Q.α * Z ^ 2 := by field_simp
      nlinarith
    have hU : ‖m.U o θ‖ ≤ cζ * Q.s⁻¹ * Z ^ q * Q.μ⁻¹ := by
      refine (m.norm_U_le o θ).trans ?_
      rw [← H.hμ, div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right (ho.hg _) (inv_nonneg.2 hμ.le)
    have hU2 := pow_le_pow_left₀ (norm_nonneg _) hU 2
    refine (mul_le_mul hA hU2 (sq_nonneg _) (by positivity)).trans (le_of_eq ?_)
    rw [show (2 * (q + 1)) = 2 + q * 2 by ring, pow_add, pow_mul, ← Q.s_sq]
    field_simp
  refine (integral_mono (integrable_finsetSum _ fun c _ => hint c)
    (((m.pg_Zk nR s _).integrable (m.cont_Zk nR s _).aestronglyMeasurable).const_mul _) hpt).trans ?_
  rw [integral_const_mul]
  refine (mul_le_mul_of_nonneg_left (m.aprioriK (q + 1) hn hc₀ hf0 hT hs) (by positivity)).trans
    (le_of_eq ?_)
  unfold KSv Mkc; ring

/-! ### Joint over the row inputs -/

variable {ΞL ΞR : Type*} [TopologicalSpace ΞL] [TopologicalSpace ΞR] [MeasurableSpace ΞL] [MeasurableSpace ΞR]
  [OpensMeasurableSpace ΞL] [OpensMeasurableSpace ΞR]
  [SecondCountableTopology ΞL] [SecondCountableTopology ΞR]
  {Q : Consts ι κ} {FL : RowSide ΞL K} {FR : RowSide ΞR K}

local notation "W" => (ι → ΞL) × (κ → ΞR)

set_option maxHeartbeats 1000000 in
/-- **`cor:obs-smooth`, joint over the row inputs and the Gaussian variables**: if `ζ_w` is normalised on an event
`G` of row inputs (e.g. `Σ‖ξ_i‖² ≤ c n`, which absorbs the factor `(1 + ‖ξ‖/√n)^q`), then
`ζ_w(x₁) = E[ζ_w(x₀) | w] + O_P(n^{-1/2})`. -/
theorem joint_obs_smooth [Nonempty K] [Nonempty ι] [Nonempty κ] (F : IIDFam Q FL FR Λ N)
    (PL : Measure ΞL) (PR : Measure ΞR) [IsProbabilityMeasure PL] [IsProbabilityMeasure PR]
    (fp : PopFP F.C₀ Q FL FR PL PR)
    (hg4L : Integrable (fun ξ => ‖FL.g ξ 0‖ ^ 4) PL) (hg4R : Integrable (fun ς => ‖FR.g ς 0‖ ^ 4) PR)
    {d cL cR : ℝ} (hd : 0 < d) (hcL : 0 < cL) (hcR : 0 < cR)
    (o : W → Frozen.Obs Sp) (ho : Continuous fun p : W × Sp => (o p.1).Φ p.2) {cζ : ℝ} (hcζ : 0 ≤ cζ) {q : ℕ}
    (G : Set W) (hG : ∀ w ∈ G, ObsNorm (o w) Q cζ q) {t : ℝ} (ht : 0 < t) :
    (((Measure.pi fun _ : ι => PL).prod (Measure.pi fun _ : κ => PR)).prod γ)
      {p | (KS F.C₀ Q K (Real.sqrt (cL ^ 2 + cR ^ 2 / Q.α))
          ((1 + d) * Real.exp (Kbc F.C₀ Q K (Real.sqrt (cL ^ 2 + cR ^ 2 / Q.α)))) cζ q + t) / Q.s ≤
        |(o p.1).Φ ((F.m p.1).X (θs 1 p.2)) - ∫ g, (o p.1).Φ ((F.m p.1).X (θs 0 g)) ∂γ|} ≤
      (err0 F PL PR d cL cR + ((Measure.pi fun _ : ι => PL).prod (Measure.pi fun _ : κ => PR)) Gᶜ) +
      ENNReal.ofReal (KSv F.C₀ Q (Real.sqrt (cL ^ 2 + cR ^ 2 / Q.α)) cζ q / t ^ 2) := by
  set c₀ := Real.sqrt (cL ^ 2 + cR ^ 2 / Q.α)
  have hc₀ : 0 ≤ c₀ := Real.sqrt_nonneg _
  set Eb := (1 + d) * Real.exp (Kbc F.C₀ Q K c₀)
  have hX : ∀ s, Continuous fun p : W × (Fin (N + 1) → ℝ) => (F.m p.1).X (θs s p.2) := fun s =>
    F.continuous_X.comp (continuous_fst.prodMk ((continuous_thS s).comp continuous_snd))
  have hcont : ∀ s, Continuous fun p : W × (Fin (N + 1) → ℝ) => (o p.1).Φ ((F.m p.1).X (θs s p.2)) :=
    fun s => ho.comp (continuous_fst.prodMk (hX s))
  have hm0 : Measurable fun w : W => ∫ g, (o w).Φ ((F.m w).X (θs 0 g)) ∂γ :=
    ((hcont 0).stronglyMeasurable.integral_prod_right (ν := γ)).measurable
  have hA : MeasurableSet {p : W × (Fin (N + 1) → ℝ) | (KS F.C₀ Q K c₀ Eb cζ q + t) / Q.s ≤
        |(o p.1).Φ ((F.m p.1).X (θs 1 p.2)) - ∫ g, (o p.1).Φ ((F.m p.1).X (θs 0 g)) ∂γ|} :=
    measurableSet_le measurable_const ((hcont 1).measurable.sub (hm0.comp measurable_fst)).abs
  refine (prod_le_of_sections _ _ hA (good0 F PL PR d cL cR ∩ G) fun w hw => ?_).trans
    (add_le_add ?_ le_rfl)
  · obtain ⟨⟨⟨hL, hgL⟩, hR, hgR⟩, hwG⟩ := hw
    have hf0 := gf0_of_rows Q (F.RI w) hc₀ (hg0_of (Q := Q) hgL hgR)
    have hB := hB_of_start (F.H w) hc₀ hf0 hd.le
      (beta0_le (F.RI w) (F.popFP w fp) hd.le (goodL_of w hL) (goodR_of w hR))
    have hEb : 0 ≤ (1 + d) * Real.exp (Kbc (F.C w) Q K c₀) := by positivity
    have hmean := obs_smooth (F.H w) hc₀ hf0 hEb hB hcζ (hG w hwG)
    have hvar := obs_smooth_var (F.H w) hc₀ hf0 hcζ (hG w hwG) (s := 1) ⟨zero_le_one, le_rfl⟩
    have eμ : (F.m w).μ = F.m₀.μ := F.lin.hμ w
    have eMk : ∀ k, Mkc (F.C w) k c₀ = Mkc F.C₀ k c₀ := fun k => by
      simp only [Mkc, F.hQL w, F.hQR w, eμ]
    have eG : G0 (F.C w) = G0 F.C₀ := by simp only [G0, F.hQL w, F.hQR w]
    have eKS : KS (F.C w) Q K c₀ ((1 + d) * Real.exp (Kbc (F.C w) Q K c₀)) cζ q =
        KS F.C₀ Q K c₀ Eb cζ q := by
      simp only [KS, cObs, eMk, F.M4c_eq, F.Vc_eq, F.Kbc_eq]; rfl
    have eKSv : KSv (F.C w) Q c₀ cζ q = KSv F.C₀ Q c₀ cζ q := by simp only [KSv, eMk, eG]
    rw [eKS] at hmean
    rw [eKSv, ← Q.s_sq] at hvar
    have cΦ : Continuous (o w).Φ := continuous_iff_continuousAt.2 fun z => ((o w).hΦ z).continuousAt
    have hY : MemLp (fun g : Fin (N + 1) → ℝ => (o w).Φ ((F.m w).X (θs 1 g))) 2 γ :=
      memLp_of_pg (cΦ.comp (continuous_X_s (m := F.m w) 1))
        ((F.m w).pg_comp_X (Real.sqrt 1) (Real.sqrt (1 - 1)) (o w).p0)
    have hfin := cheb_step (c := ∫ g, (o w).Φ ((F.m w).X (θs 0 g)) ∂γ) (A := KS F.C₀ Q K c₀ Eb cζ q)
      (B := KSv F.C₀ Q c₀ cζ q) hY Q.s_pos ht hmean hvar
    exact hfin
  · rw [Set.compl_inter]
    exact (measure_union_le _ _).trans (add_le_add (bad_first F PL PR hg4L hg4R hd hcL hcR) le_rfl)

end FrozenCGMT.Bridge
