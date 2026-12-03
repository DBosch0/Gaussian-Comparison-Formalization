/-
**`thm:nonconvex`, `cor:obs-smooth` in expectation over the row inputs and `X` jointly** (annealed).

For an observable `ζ_w` that may depend on the row inputs, with `‖∇ζ_w(z)‖ ≤ C_ζ n^{-1/2}(1 + ‖z‖/√n)^q` and
`‖∇²ζ_w(z)‖ ≤ C_ζ n⁻¹(1 + ‖z‖/√n)^q`,

  `|E ζ(x₁) − E ζ(x₀)| ≤ K n^{-1/2}`   (`obs_smooth_ann`),

with `E` over the i.i.d. row inputs and the Gaussian variables, and `K` independent of `n`. As in `MSR/OrderAnn`:
* on `E₁ = {|dev g0sq| ≤ 1}`, the quenched bound `obsC_general_s` holds with `E_b(w) = (√n δ(w) + 1)(e^{K₁} + 1)`
  (Grönwall from the start, `beta_start`), and its constant is affine in `E_b` (`cObs_lin`);
* for every `w`, `|E_g ζ_w(x₁) − E_g ζ_w(x₀)| ≤ B(w) = 2|ζ_w(0)| + 2C_ζ M_R(c₀(w))` (`obs_crude`);
* `P(E₁ᶜ) = O(1/n)`, and `E B² < ∞` if `E‖∇f(0;ξ)‖^{16(q+1)} < ∞`; Cauchy–Schwarz.
-/
import FrozenCGMT.MSR.OrderAnn
import FrozenCGMT.MSR.ObsRateS
import FrozenCGMT.MSR.JointLawS

open Matrix Finset RealInnerProductSpace FrozenCGMT.Gauss MeasureTheory WithLp ProbabilityTheory

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000

namespace FrozenCGMT.MSR

open FrozenCGMT.Bridge
open FrozenCGMT.Est (fro Consts)

variable {ι κ K τ : Type*} [Fintype ι] [Fintype κ] [Fintype K] [Fintype τ]
  [DecidableEq ι] [DecidableEq κ] [DecidableEq K]

local notation "nR" => (Fintype.card ι : ℝ)
local notation "pR" => (Fintype.card κ : ℝ)
local notation "θs" => Frozen.Core.thS
local notation "Sp" => EuclideanSpace ℝ ((ι ⊕ κ) × K)

/-! ### The constant of `thm:obs` is affine in `E_b` -/

lemma qroot_le {a c E : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) (hE : 0 ≤ E) :
    Real.sqrt (Real.sqrt (a * (c + E ^ 4))) ≤ Real.sqrt (Real.sqrt a) * (Real.sqrt (Real.sqrt c) + E) := by
  set u := Real.sqrt (Real.sqrt a)
  set v := Real.sqrt (Real.sqrt c)
  have hu : 0 ≤ u := Real.sqrt_nonneg _
  have hv : 0 ≤ v := Real.sqrt_nonneg _
  have q4 : ∀ x : ℝ, 0 ≤ x → Real.sqrt (Real.sqrt x) ^ 4 = x := fun x hx => by
    rw [show (4:ℕ) = 2 * 2 from rfl, pow_mul, Real.sq_sqrt (Real.sqrt_nonneg _), Real.sq_sqrt hx]
  have hle : a * (c + E ^ 4) ≤ (u * (v + E)) ^ 4 := by
    rw [mul_pow, ← q4 a ha, ← q4 c hc]
    have : v ^ 4 + E ^ 4 ≤ (v + E) ^ 4 := by
      nlinarith [pow_nonneg hv 3, pow_nonneg hE 3, mul_nonneg hv hE, pow_nonneg (mul_nonneg hv hE) 2,
        mul_nonneg (pow_nonneg hv 2) (mul_nonneg hv hE), mul_nonneg (pow_nonneg hE 2) (mul_nonneg hv hE)]
    exact mul_le_mul_of_nonneg_left this (by positivity)
  have hy : 0 ≤ u * (v + E) := by positivity
  calc Real.sqrt (Real.sqrt (a * (c + E ^ 4))) ≤ Real.sqrt (Real.sqrt ((u * (v + E)) ^ 4)) :=
        Real.sqrt_le_sqrt (Real.sqrt_le_sqrt hle)
    _ = u * (v + E) := by
        rw [show (4:ℕ) = 2 * 2 from rfl, pow_mul, Real.sqrt_sq (by positivity), Real.sqrt_sq hy]

/-- `L₀` and `L₁` in `cObsC ≤ L₀ + L₁ E_b`. -/
noncomputable def L0c (Q : Consts ι κ) (K : Type*) [Fintype K] [DecidableEq K] (T Cv Kf M₈ : ℝ) : ℝ :=
  cO1 Q.base K * T ^ 2 + cO2 Q.base K * (T * (Real.sqrt (Real.sqrt (64 * Fintype.card K ^ 4 * (1 + Q.α ^ 4))) *
    Real.sqrt (Real.sqrt (18 * (Kf ^ 2 * M₈)))))

noncomputable def L1c (Q : Consts ι κ) (K : Type*) [Fintype K] [DecidableEq K] (T Cv : ℝ) : ℝ :=
  cO2 Q.base K * (T * (2 * Cv + Real.sqrt (Real.sqrt (64 * Fintype.card K ^ 4 * (1 + Q.α ^ 4)))))

lemma cObs_lin (Q : Consts ι κ) {T Cv Kf M₈ E : ℝ} (hT : 0 ≤ T) (hCv : 0 ≤ Cv) (hM : 0 ≤ M₈) (hE : 0 ≤ E) :
    Mask.cObsC Q K T (Cv * E) (Real.sqrt (Real.sqrt (Mask.cΔ4 Q K Kf M₈ E))) ≤
      L0c Q K T Cv Kf M₈ + L1c Q K T Cv * E := by
  have h1 := cO1_nonneg (K := K) Q.base
  have h2 := cO2_nonneg (K := K) Q.base
  set a := 64 * (Fintype.card K : ℝ) ^ 4 * (1 + Q.α ^ 4)
  set c := 18 * (Kf ^ 2 * M₈)
  have ha : 0 ≤ a := by positivity
  have hc : 0 ≤ c := by positivity
  have hq := qroot_le ha hc hE
  have e : Mask.cΔ4 Q K Kf M₈ E = a * (c + E ^ 4) := rfl
  rw [e]
  unfold Mask.cObsC L0c L1c
  have hu := Real.sqrt_nonneg (Real.sqrt a)
  have hv := Real.sqrt_nonneg (Real.sqrt c)
  have k := mul_le_mul_of_nonneg_left (add_le_add_left hq (2 * (Cv * E))) hT
  have k2 := mul_le_mul_of_nonneg_left k h2
  nlinarith

variable {ΞL ΞR : Type*} [TopologicalSpace ΞL] [MeasurableSpace ΞL] [OpensMeasurableSpace ΞL]
  [SecondCountableTopology ΞL] [TopologicalSpace ΞR] [MeasurableSpace ΞR] [OpensMeasurableSpace ΞR]
  [SecondCountableTopology ΞR]

namespace PopProb

variable {S : Cols K} (P : PopProb S τ ΞL ΞR) (V : KP S)

/-- The event `E₁` for one row input. -/
def E1 (w : (ι → ΞL) × (κ → ΞR)) : Prop :=
  |dev P.PL (g0sq P.FL) w.1| ≤ 1 ∧ |dev P.PR (g0sq P.FR) w.2| ≤ 1

/-- `E W^{4r}` on `E₁`. -/
theorem moments_E1 {Q : Consts ι κ} (hα : Q.α = P.α) {w : (ι → ΞL) × (κ → ΞR)} (hw : P.E1 w) {r : ℕ}
    (hr : 0 < r) {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) :
    ∫ g, Mask.Wt (P.inst V w.1 w.2).core (θs s g) ^ (4 * r) ∂(gaussPi (NC ι κ K + 1)) ≤ P.MoR V 1 r := by
  have hf0 := P.gf0_le V hα w.1 w.2 hw.1 hw.2
  refine ((P.inst V w.1 w.2).moments Q (Real.sqrt_nonneg _) hf0 hr hs).trans ?_
  rw [P.G0C_inst (V := V) (ξ := w.1) (ς := w.2) hα, hα]
  exact momR_mono (zero_le_one.trans (P.inst V w.1 w.2).one_le_Ac) (P.Ac_le V hα w.1 w.2)

theorem moment4_E1 {Q : Consts ι κ} (hα : Q.α = P.α) {w : (ι → ΞL) × (κ → ΞR)} (hw : P.E1 w)
    {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) :
    ∫ g, Mask.Wt (P.inst V w.1 w.2).core (θs s g) ^ 4 ∂(gaussPi (NC ι κ K + 1)) ≤ P.Mo V 1 := by
  have hf0 := P.gf0_le V hα w.1 w.2 hw.1 hw.2
  refine ((P.inst V w.1 w.2).moment Q (Real.sqrt_nonneg _) hf0 hs).trans ?_
  rw [P.G0C_inst (V := V) (ξ := w.1) (ς := w.2) hα, hα]
  exact MProb.momC_mono (zero_le_one.trans (P.inst V w.1 w.2).one_le_Ac) (P.Ac_le V hα w.1 w.2)

/-- A power of `1 + ‖x‖/√n` in `L⁴`, on `E₁`. -/
lemma growth_E1 {Q : Consts ι κ} (H : P.QHyps Q) {w : (ι → ΞL) × (κ → ΞR)} (hw : P.E1 w) (q : ℕ)
    {F : Sp → ℝ} {c : ℝ} (hc : 0 ≤ c) (hF0 : ∀ z, 0 ≤ F z) (hb : ∀ z, F z ≤ c * (1 + ‖z‖ / Q.s) ^ q)
    {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) :
    ∫ g, F ((P.inst V w.1 w.2).core.X (θs s g)) ^ 4 ∂(gaussPi (NC ι κ K + 1)) ≤
      (c * Real.sqrt (Real.sqrt (P.MoR V 1 (q + 1)))) ^ 4 := by
  set m := (P.inst V w.1 w.2).core with hm
  have hB := (P.inst V w.1 w.2).bhyps H.h3 H.h4 H.hQ
  have hW := P.moments_E1 V H.hα hw (Nat.succ_pos q) hs
  have hR : 0 ≤ P.MoR V 1 (q + 1) := by
    refine le_trans (integral_nonneg fun g => ?_) hW
    exact pow_nonneg (zero_le_one.trans (Mask.one_le_Wt hB _)) _
  have e : (c * Real.sqrt (Real.sqrt (P.MoR V 1 (q + 1)))) ^ 4 = c ^ 4 * P.MoR V 1 (q + 1) := by
    have e4 : ∀ x : ℝ, x ^ 4 = (x ^ 2) ^ 2 := fun x => by ring
    rw [mul_pow, e4 (Real.sqrt _), Real.sq_sqrt (Real.sqrt_nonneg _), Real.sq_sqrt hR]
  rw [e]
  have hi := (Mask.pg_Wt_s m s (4 * (q + 1))).integrable
    (Mask.continuous_Wt_s m s (4 * (q + 1))).aestronglyMeasurable
  refine (integral_mono_of_nonneg (Filter.Eventually.of_forall fun g => pow_nonneg (hF0 _) 4)
    (hi.const_mul (c ^ 4)) (Filter.Eventually.of_forall fun g => ?_)).trans ?_
  · show F (m.X (θs s g)) ^ 4 ≤ c ^ 4 * Mask.Wt m (θs s g) ^ (4 * (q + 1))
    have hW1 := Mask.one_le_Wt hB (θs s g)
    have hk : 1 ≤ m.κb (θs s g) ^ 5 := one_le_pow₀ (hB.hκ _)
    have hZ0 : 0 ≤ 1 + ‖m.X (θs s g)‖ / Q.s := by
      have := Q.s_pos; positivity
    have hZ : 1 + ‖m.X (θs s g)‖ / Q.s ≤ Mask.Wt m (θs s g) := le_mul_of_one_le_left hZ0 hk
    calc F (m.X (θs s g)) ^ 4 ≤ (c * (1 + ‖m.X (θs s g)‖ / Q.s) ^ q) ^ 4 := pow_le_pow_left₀ (hF0 _) (hb _) 4
      _ ≤ (c * Mask.Wt m (θs s g) ^ q) ^ 4 := by gcongr
      _ = c ^ 4 * Mask.Wt m (θs s g) ^ (q * 4) := by rw [mul_pow, ← pow_mul]
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hW1 (by omega)) (by positivity)
  · rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left hW (by positivity)

/-- `E_b(w) = (√n δ(w) + 1)(e^{K₁} + 1)`. -/
noncomputable def Ebw (Q : Consts ι κ) (w : (ι → ΞL) × (κ → ΞR)) : ℝ :=
  (Q.s * P.δw V w + 1) * (Real.exp (P.Ko V Q 1) + 1)

lemma Ebw_nonneg (Q : Consts ι κ) (w : (ι → ΞL) × (κ → ΞR)) : 0 ≤ P.Ebw V Q w := by
  have := P.δw_nonneg V w; have := Q.s_pos
  unfold Ebw; positivity

lemma beta_E1 {Q : Consts ι κ} (H : P.QHyps Q) (hA : S.A.Nonempty) (hV : P.Φ V = V)
    {w : (ι → ΞL) × (κ → ΞR)} (hw : P.E1 w) {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) :
    ‖Mask.βC (P.inst V w.1 w.2).coords s‖ + Q.s⁻¹ ≤ P.Ebw V Q w * Q.s⁻¹ := by
  have h := P.beta_start V H hA hV w hw.1 hw.2 hs
  have hs0 := Q.s_pos
  have hδ := P.δw_nonneg V w
  have hK := Real.exp_pos (P.Ko V Q 1)
  have e : P.Ebw V Q w * Q.s⁻¹ = (P.δw V w + Q.s⁻¹) * Real.exp (P.Ko V Q 1) + (P.δw V w + Q.s⁻¹) := by
    unfold Ebw; field_simp
  rw [e]
  have : Q.s⁻¹ ≤ P.δw V w + Q.s⁻¹ := by linarith
  linarith

/-- The constants of the quenched bound on `E₁`. -/
noncomputable def TE (_Q : Consts ι κ) : ℝ := Real.sqrt (Real.sqrt (P.Mo V 1))

noncomputable def CvE (Q : Consts ι κ) : ℝ := Cvar Q K (P.Vb V Q 1)

noncomputable def L0E (Q : Consts ι κ) : ℝ :=
  L0c Q K (P.TE V Q) (P.CvE V Q) ((4 * Q.α + P.G0 V) * Q.φ₁ ^ 2) (P.MoR V 1 2)

noncomputable def L1E (Q : Consts ι κ) : ℝ := L1c Q K (P.TE V Q) (P.CvE V Q)

/-- **`cor:obs-smooth` on `E₁`, with the start made explicit**, for every `s₁ ∈ [0, 1]`:
`|E_g ζ(x_{s₁}) − E_g ζ(x₀)| ≤ (L₀ + L₁ E_b(w)) · 2R/√n`, `R = C_ζ M_R^{1/4}`. -/
theorem obs_E1 {Q : Consts ι κ} (H : P.QHyps Q) (hA : S.A.Nonempty) (hV : P.Φ V = V)
    {w : (ι → ΞL) × (κ → ΞR)} (hw : P.E1 w) {s₁ : ℝ} (hs₁ : s₁ ∈ Set.Icc (0:ℝ) 1) (o : Frozen.Obs Sp)
    {Cζ : ℝ} (hC : 0 ≤ Cζ) (q : ℕ)
    (h1 : ∀ z, ‖o.gΦ z‖ ≤ Cζ / Q.s * (1 + ‖z‖ / Q.s) ^ q)
    (h2 : ∀ z, ‖fderiv ℝ o.gΦ z‖ ≤ Cζ / nR * (1 + ‖z‖ / Q.s) ^ q) :
    |∫ g, o.Φ ((P.inst V w.1 w.2).core.X (θs s₁ g)) ∂(gaussPi (NC ι κ K + 1)) -
      ∫ g, o.Φ ((P.inst V w.1 w.2).core.X (θs 0 g)) ∂(gaussPi (NC ι κ K + 1))| ≤
      (P.L0E V Q + P.L1E V Q * P.Ebw V Q w) * (2 * (Cζ * Real.sqrt (Real.sqrt (P.MoR V 1 (q + 1))))) / Q.s := by
  set R := Cζ * Real.sqrt (Real.sqrt (P.MoR V 1 (q + 1)))
  have hs0 := Q.s_pos
  have hn := nR_pos Q
  have hR : 0 ≤ R := mul_nonneg hC (Real.sqrt_nonneg _)
  set ξ := w.1
  set ς := w.2
  have m1 : ∀ s ∈ Set.Icc (0:ℝ) 1, ∫ g, ‖o.gΦ ((P.inst V ξ ς).core.X (θs s g))‖ ^ 4
      ∂(gaussPi (NC ι κ K + 1)) ≤ (R / Q.s) ^ 4 := fun s hs => by
    refine (P.growth_E1 V H hw q (F := fun z => ‖o.gΦ z‖) (div_nonneg hC hs0.le)
      (fun z => norm_nonneg _) h1 hs).trans (le_of_eq ?_)
    simp only [R]; ring
  have m2 : ∀ s ∈ Set.Icc (0:ℝ) 1, ∫ g, ‖fderiv ℝ o.gΦ ((P.inst V ξ ς).core.X (θs s g))‖ ^ 4
      ∂(gaussPi (NC ι κ K + 1)) ≤ (R / nR) ^ 4 := fun s hs => by
    refine (P.growth_E1 V H hw q (F := fun z => ‖fderiv ℝ o.gΦ z‖)
      (div_nonneg hC hn.le) (fun z => norm_nonneg _) h2 hs).trans (le_of_eq ?_)
    simp only [R]; ring
  have m2' : ∀ s ∈ Set.Icc (0:ℝ) 1, ∫ g, ‖fderiv ℝ o.gΦ ((P.inst V ξ ς).core.X (θs s g))‖ ^ 2
      ∂(gaussPi (NC ι κ K + 1)) ≤ (R / nR) ^ 2 := fun s hs => by
    have ch : Continuous fun g => ‖fderiv ℝ o.gΦ ((P.inst V ξ ς).core.X (θs s g))‖ :=
      ((o.hgΦ.continuous_fderiv one_ne_zero).comp
        ((P.inst V ξ ς).core.contDiff_X.continuous.comp (Frozen.Core.continuous_th _ _))).norm
    have ph := (P.inst V ξ ς).core.pg_comp_X (Real.sqrt s) (Real.sqrt (1 - s)) o.p2
    have h := cs_pg (ch.pow 2) (ph.pow 2) (continuous_const (y := (1:ℝ))) (polyGrowth_const 1)
      (fun g => sq_nonneg _) (fun g => zero_le_one) (sq_nonneg (R / nR)) zero_le_one
      (by
        refine le_trans (le_of_eq (integral_congr_ae (Filter.Eventually.of_forall fun g => ?_)))
          ((m2 s hs).trans (le_of_eq (by ring)))
        exact (pow_mul _ 2 2).symm) (by simp)
    simpa using h
  have h := Mask.obsC_general_s ((P.inst V ξ ς).bhyps H.h3 H.h4 H.hQ) (P.inst V ξ ς).g4
    (fun s hs => P.moment4_E1 V H.hα hw (Set.Ioo_subset_Icc_self hs))
    (fun s hs => P.moments_E1 V H.hα hw (r := 2) (by norm_num) (Set.Ioo_subset_Icc_self hs))
    (fun s hs => P.beta_E1 V H hA hV hw (Set.Ioo_subset_Icc_self hs))
    hs₁ o (div_nonneg hR hs0.le) (div_nonneg hR hn.le)
    (fun s hs => m1 s (Set.Ioo_subset_Icc_self hs)) (fun s hs => m2' s (Set.Ioo_subset_Icc_self hs))
  have hK : Mask.KΦC (P.inst V ξ ς).coords Q = (4 * Q.α + P.G0 V) * Q.φ₁ ^ 2 := by
    unfold Mask.KΦC; rw [P.G0C_inst H.hα]
  rw [P.Vb_inst H.hα, hK] at h
  have hMo : 0 ≤ P.Mo V 1 := (integral_nonneg fun g => pow_nonneg (zero_le_one.trans
    (Mask.one_le_Wt ((P.inst V ξ ς).bhyps H.h3 H.h4 H.hQ) _)) 4).trans
    (P.moment4_E1 V H.hα hw (s := 1) ⟨zero_le_one, le_rfl⟩)
  have hM8 : 0 ≤ P.MoR V 1 2 := (integral_nonneg fun g => pow_nonneg (zero_le_one.trans
    (Mask.one_le_Wt ((P.inst V ξ ς).bhyps H.h3 H.h4 H.hQ) _)) _).trans
    (P.moments_E1 V H.hα hw (r := 2) (by norm_num) (s := 1) ⟨zero_le_one, le_rfl⟩)
  have hVb : 0 ≤ P.Vb V Q 1 := by
    rw [← P.Vb_inst (ξ := ξ) (ς := ς) H.hα]
    exact mul_nonneg (add_nonneg (Mask.KΦC_nonneg _ Q) (Mask.KΨC_nonneg _ Q)) hMo
  have hCv : 0 ≤ P.CvE V Q := by unfold CvE Cvar; positivity
  have hlin := cObs_lin (K := K) Q (Real.sqrt_nonneg (Real.sqrt (P.Mo V 1))) hCv hM8 (P.Ebw_nonneg V Q w)
    (Kf := (4 * Q.α + P.G0 V) * Q.φ₁ ^ 2)
  have hsum : R / Q.s + Q.s * (R / nR) = 2 * R / Q.s := by
    rw [← Q.s_sq]; field_simp; ring
  have hfac : 0 ≤ R / Q.s + Q.s * (R / nR) := by positivity
  refine h.trans ?_
  rw [hsum]
  have := mul_le_mul_of_nonneg_right hlin (by positivity : 0 ≤ 2 * R / Q.s)
  refine this.trans (le_of_eq ?_)
  simp only [L0E, L1E, TE, CvE]
  ring

/-! ### The crude bound, for every row input -/

lemma abs_obs_le {Q : Consts ι κ} (o : Frozen.Obs Sp) {Cζ : ℝ} (hC : 0 ≤ Cζ) (q : ℕ)
    (h1 : ∀ z, ‖o.gΦ z‖ ≤ Cζ / Q.s * (1 + ‖z‖ / Q.s) ^ q) (z : Sp) :
    |o.Φ z| ≤ |o.Φ 0| + Cζ * (1 + ‖z‖ / Q.s) ^ (q + 1) := by
  have hs0 := Q.s_pos
  have hball : ∀ y ∈ Metric.closedBall (0:Sp) ‖z‖, ‖innerSL ℝ (o.gΦ y)‖ ≤ Cζ / Q.s * (1 + ‖z‖ / Q.s) ^ q := by
    intro y hy
    rw [mem_closedBall_zero_iff] at hy
    rw [innerSL_apply_norm]
    refine (h1 y).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ q) (by positivity))
    have := div_le_div_of_nonneg_right hy hs0.le
    linarith
  have hmv := (convex_closedBall (0:Sp) ‖z‖).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun y _ => (o.hΦ y).hasFDerivWithinAt) hball (Metric.mem_closedBall_self (norm_nonneg z))
    (by simp : z ∈ Metric.closedBall (0:Sp) ‖z‖)
  rw [sub_zero] at hmv
  have e : Cζ / Q.s * (1 + ‖z‖ / Q.s) ^ q * ‖z‖ ≤ Cζ * (1 + ‖z‖ / Q.s) ^ (q + 1) := by
    rw [pow_succ]
    have h1 : ‖z‖ / Q.s ≤ 1 + ‖z‖ / Q.s := by linarith
    calc Cζ / Q.s * (1 + ‖z‖ / Q.s) ^ q * ‖z‖ = Cζ * (1 + ‖z‖ / Q.s) ^ q * (‖z‖ / Q.s) := by ring
      _ ≤ Cζ * (1 + ‖z‖ / Q.s) ^ q * (1 + ‖z‖ / Q.s) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = _ := by ring
  have := abs_sub_abs_le_abs_sub (o.Φ z) (o.Φ 0)
  rw [← Real.norm_eq_abs (o.Φ z - o.Φ 0)] at this
  linarith

/-- The moment of the crude bound. -/
noncomputable def Mw (q : ℕ) (w : (ι → ΞL) × (κ → ΞR)) : ℝ :=
  momR (P.A0 V) (P.G0 V) (P.c0w V w) P.α (Fintype.card K) S.YL.m (q + 1)

lemma moments_w {Q : Consts ι κ} (hα : Q.α = P.α) (w : (ι → ΞL) × (κ → ΞR)) (q : ℕ) {s : ℝ}
    (hs : s ∈ Set.Icc (0:ℝ) 1) :
    ∫ g, Mask.Wt (P.inst V w.1 w.2).core (θs s g) ^ (4 * (q + 1)) ∂(gaussPi (NC ι κ K + 1)) ≤ P.Mw V q w := by
  have hn := nR_pos Q
  have hsn := Real.sqrt_pos.2 hn
  have h0 : ‖(P.inst V w.1 w.2).base.gf 0‖ ≤ P.c0w V w * Real.sqrt nR := by
    rw [c0w, div_mul_cancel₀ _ hsn.ne']
  refine ((P.inst V w.1 w.2).moments Q (by unfold c0w; positivity) h0 (Nat.succ_pos q) hs).trans ?_
  rw [P.G0C_inst (V := V) (ξ := w.1) (ς := w.2) hα, hα]
  exact momR_mono (zero_le_one.trans (P.inst V w.1 w.2).one_le_Ac) (P.Ac_le V hα w.1 w.2)

lemma integrable_obs_w (w : (ι → ΞL) × (κ → ΞR)) (o : Frozen.Obs Sp) (s : ℝ) :
    Integrable (fun g => o.Φ ((P.inst V w.1 w.2).core.X (θs s g))) (gaussPi (NC ι κ K + 1)) := by
  have hc : Continuous o.Φ := continuous_iff_continuousAt.2 fun z => (o.hΦ z).continuousAt
  exact ((P.inst V w.1 w.2).core.pg_comp_X (Real.sqrt s) (Real.sqrt (1 - s)) o.p0).integrable
    (hc.comp ((P.inst V w.1 w.2).core.contDiff_X.continuous.comp
      (Frozen.Core.continuous_th _ _))).aestronglyMeasurable

lemma int_abs_obs_w {Q : Consts ι κ} (H : P.QHyps Q) (w : (ι → ΞL) × (κ → ΞR)) (o : Frozen.Obs Sp)
    {Cζ : ℝ} (hC : 0 ≤ Cζ) (q : ℕ) (h1 : ∀ z, ‖o.gΦ z‖ ≤ Cζ / Q.s * (1 + ‖z‖ / Q.s) ^ q) {s : ℝ}
    (hs : s ∈ Set.Icc (0:ℝ) 1) :
    ∫ g, |o.Φ ((P.inst V w.1 w.2).core.X (θs s g))| ∂(gaussPi (NC ι κ K + 1)) ≤
      |o.Φ 0| + Cζ * P.Mw V q w := by
  set m := (P.inst V w.1 w.2).core with hm
  have hB := (P.inst V w.1 w.2).bhyps H.h3 H.h4 H.hQ
  have hi := (Mask.pg_Wt_s m s (4 * (q + 1))).integrable
    (Mask.continuous_Wt_s m s (4 * (q + 1))).aestronglyMeasurable
  have hrhs : Integrable (fun g => |o.Φ 0| + Cζ * Mask.Wt m (θs s g) ^ (4 * (q + 1)))
      (gaussPi (NC ι κ K + 1)) := (integrable_const _).add (hi.const_mul Cζ)
  refine (integral_mono (P.integrable_obs_w V w o s).abs hrhs fun g => ?_).trans ?_
  · show |o.Φ (m.X (θs s g))| ≤ |o.Φ 0| + Cζ * Mask.Wt m (θs s g) ^ (4 * (q + 1))
    have hW1 := Mask.one_le_Wt hB (θs s g)
    have hk : 1 ≤ m.κb (θs s g) ^ 5 := one_le_pow₀ (hB.hκ _)
    have hZ0 : 0 ≤ 1 + ‖m.X (θs s g)‖ / Q.s := by
      have := Q.s_pos; positivity
    have hZ : 1 + ‖m.X (θs s g)‖ / Q.s ≤ Mask.Wt m (θs s g) := le_mul_of_one_le_left hZ0 hk
    have a := abs_obs_le o hC q h1 (m.X (θs s g))
    have b : (1 + ‖m.X (θs s g)‖ / Q.s) ^ (q + 1) ≤ Mask.Wt m (θs s g) ^ (4 * (q + 1)) :=
      (pow_le_pow_left₀ hZ0 hZ _).trans (pow_le_pow_right₀ hW1 (by omega))
    have := mul_le_mul_of_nonneg_left b hC
    linarith
  · rw [integral_add (integrable_const _) (hi.const_mul Cζ), integral_const_mul, integral_const]
    simp only [probReal_univ, one_smul]
    have := P.moments_w V H.hα w q hs
    have := mul_le_mul_of_nonneg_left this hC
    linarith

/-- **Crude bound**: `|E_g ζ(x_{s₁}) − E_g ζ(x₀)| ≤ B(w) = 2(|ζ(0)| + C_ζ M_w)` for every row input. -/
lemma obs_crude {Q : Consts ι κ} (H : P.QHyps Q) (w : (ι → ΞL) × (κ → ΞR)) {s₁ : ℝ}
    (hs₁ : s₁ ∈ Set.Icc (0:ℝ) 1) (o : Frozen.Obs Sp) {Cζ : ℝ} (hC : 0 ≤ Cζ) (q : ℕ)
    (h1 : ∀ z, ‖o.gΦ z‖ ≤ Cζ / Q.s * (1 + ‖z‖ / Q.s) ^ q) :
    |∫ g, o.Φ ((P.inst V w.1 w.2).core.X (θs s₁ g)) ∂(gaussPi (NC ι κ K + 1)) -
      ∫ g, o.Φ ((P.inst V w.1 w.2).core.X (θs 0 g)) ∂(gaussPi (NC ι κ K + 1))| ≤
      2 * (|o.Φ 0| + Cζ * P.Mw V q w) := by
  have a1 := P.int_abs_obs_w V H w o hC q h1 hs₁
  have a0 := P.int_abs_obs_w V H w o hC q h1 (s := 0) ⟨le_rfl, zero_le_one⟩
  have b1 := abs_integral_le_integral_abs (f := fun g => o.Φ ((P.inst V w.1 w.2).core.X (θs s₁ g)))
    (μ := gaussPi (NC ι κ K + 1))
  have b0 := abs_integral_le_integral_abs (f := fun g => o.Φ ((P.inst V w.1 w.2).core.X (θs 0 g)))
    (μ := gaussPi (NC ι κ K + 1))
  have := abs_sub (∫ g, o.Φ ((P.inst V w.1 w.2).core.X (θs s₁ g)) ∂(gaussPi (NC ι κ K + 1)))
    (∫ g, o.Φ ((P.inst V w.1 w.2).core.X (θs 0 g)) ∂(gaussPi (NC ι κ K + 1)))
  linarith

end PopProb

/-! ### `E B² < ∞` -/

lemma add_pow_le_two {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (N : ℕ) : (a + b) ^ N ≤ 2 ^ N * (a ^ N + b ^ N) := by
  have hm : a + b ≤ 2 * max a b := by
    have := le_max_left a b; have := le_max_right a b; linarith
  have hM : max a b ^ N ≤ a ^ N + b ^ N := by
    rcases le_total a b with h | h
    · rw [max_eq_right h]; have := pow_nonneg ha N; linarith
    · rw [max_eq_left h]; have := pow_nonneg hb N; linarith
  calc (a + b) ^ N ≤ (2 * max a b) ^ N := pow_le_pow_left₀ (by positivity) hm N
    _ = 2 ^ N * max a b ^ N := mul_pow _ _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left hM (by positivity)

lemma momR_le_c (A G c α k : ℝ) (m r : ℕ) (hc : 0 ≤ c) :
    momR A G c α k m r ≤ momR A G 0 α k m r + 2 ^ r * 2 ^ (8 * r) * (1 + c) ^ (8 * r) := by
  have e : momR A G c α k m r = momR A G 0 α k m r + 2 ^ r * 2 ^ (8 * r) * ((1 + c) ^ (8 * r) - 1) := by
    unfold momR; simp only [add_zero, one_pow]; ring
  rw [e]
  have : (0:ℝ) ≤ 2 ^ r * 2 ^ (8 * r) := by positivity
  nlinarith

lemma momR_nonneg (A G α k : ℝ) (m r : ℕ) (hα : 0 ≤ α) (hk : 0 ≤ k) : 0 ≤ momR A G 0 α k m r := by
  unfold momR
  have a1 := (even_two_mul (qe m * r)).pow_nonneg A
  have a2 := (even_two_mul (qe m * r)).pow_nonneg (2 * k)
  have g1 := Gauss.gm_nonneg (qe m * r)
  have g2 := Gauss.gm_nonneg (4 * r)
  positivity

lemma memLp_two_of_pow {Ξ : Type*} [MeasurableSpace Ξ] {μ : Measure Ξ} [IsProbabilityMeasure μ] {f : Ξ → ℝ}
    (hc : AEStronglyMeasurable f μ) (hf0 : ∀ x, 0 ≤ f x) {N : ℕ} (hN : 2 ≤ N)
    (h : Integrable (fun x => f x ^ N) μ) : MemLp f 2 μ := by
  refine (memLp_two_iff_integrable_sq hc).2 (((integrable_const (1:ℝ)).add h).mono' (hc.pow 2)
    (Filter.Eventually.of_forall fun x => ?_))
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  simp only [Pi.add_apply]
  rcases le_total (f x) 1 with h1 | h1
  · have : f x ^ 2 ≤ 1 := pow_le_one₀ (hf0 x) h1
    have := pow_nonneg (hf0 x) N; linarith
  · have : f x ^ 2 ≤ f x ^ N := pow_le_pow_right₀ h1 hN
    linarith

namespace PopProb

variable {S : Cols K} (P : PopProb S τ ΞL ΞR) (V : KP S)

/-- The constants `a`, `b` of `M_w ≤ a + b c₀(w)^{8(q+1)}`. -/
noncomputable def bM (q : ℕ) : ℝ := 2 ^ (q + 1) * 4 ^ (8 * (q + 1))

noncomputable def aM (q : ℕ) : ℝ :=
  momR (P.A0 V) (P.G0 V) 0 P.α (Fintype.card K) S.YL.m (q + 1) + bM q

lemma Mw_le {Q : Consts ι κ} (q : ℕ) (w : (ι → ΞL) × (κ → ΞR)) :
    P.Mw V q w ≤ P.aM V q + bM q * P.c0w V w ^ (8 * (q + 1)) := by
  have hc0 : 0 ≤ P.c0w V w := by unfold c0w; positivity
  have h1 := momR_le_c (P.A0 V) (P.G0 V) (P.c0w V w) P.α (Fintype.card K) S.YL.m (q + 1) hc0
  have h2 := add_pow_le_two zero_le_one hc0 (8 * (q + 1))
  rw [one_pow] at h2
  have e : (4:ℝ) ^ (8 * (q + 1)) = 2 ^ (8 * (q + 1)) * 2 ^ (8 * (q + 1)) := by
    rw [← mul_pow]; norm_num
  unfold Mw aM bM
  rw [e]
  have := mul_le_mul_of_nonneg_left h2 (by positivity : (0:ℝ) ≤ 2 ^ (q + 1) * 2 ^ (8 * (q + 1)))
  nlinarith

lemma Mw_nonneg {Q : Consts ι κ} (H : P.QHyps Q) (q : ℕ) (w : (ι → ΞL) × (κ → ΞR)) : 0 ≤ P.Mw V q w := by
  have hB := (P.inst V w.1 w.2).bhyps H.h3 H.h4 H.hQ
  refine le_trans (integral_nonneg fun g => ?_) (P.moments_w V H.hα w q (s := 1) ⟨zero_le_one, le_rfl⟩)
  exact pow_nonneg (zero_le_one.trans (Mask.one_le_Wt hB _)) _

/-- `c₀(w)^{2N} ≤ 2^N(n⁻¹Σ g0sq^N + α^{-N} p⁻¹Σ g0sq^N)`. -/
lemma c0w_pow_le {Q : Consts ι κ} (N : ℕ) (w : (ι → ΞL) × (κ → ΞR)) :
    P.c0w V w ^ (2 * N) ≤ 2 ^ N * (nR⁻¹ * ∑ i, g0sq P.FL (w.1 i) ^ N +
      Q.α⁻¹ ^ N * (pR⁻¹ * ∑ j, g0sq P.FR (w.2 j) ^ N)) := by
  have hn := nR_pos Q
  have hp := pR_pos Q
  have hα := Q.hα
  rw [pow_mul, P.c0w_sq V (Q := Q) w, mul_add]
  set a := nR⁻¹ * ∑ i, g0sq P.FL (w.1 i)
  have hb : nR⁻¹ * ∑ j, g0sq P.FR (w.2 j) = Q.α⁻¹ * (pR⁻¹ * ∑ j, g0sq P.FR (w.2 j)) := by
    rw [Q.hnp]; field_simp
  rw [hb]
  set b := pR⁻¹ * ∑ j, g0sq P.FR (w.2 j)
  have ha0 : 0 ≤ a := mul_nonneg (inv_nonneg.2 hn.le) (sum_nonneg fun _ _ => sq_nonneg _)
  have hb0 : 0 ≤ b := mul_nonneg (inv_nonneg.2 hp.le) (sum_nonneg fun _ _ => sq_nonneg _)
  have pmL : a ^ N ≤ nR⁻¹ * ∑ i, g0sq P.FL (w.1 i) ^ N := by
    have h := Real.pow_arith_mean_le_arith_mean_pow univ (fun _ : ι => nR⁻¹) (fun i => g0sq P.FL (w.1 i))
      (fun _ _ => inv_nonneg.2 (Nat.cast_nonneg _)) (by simp [card_univ]; field_simp) (fun i _ => sq_nonneg _) N
    simpa [a, mul_sum] using h
  have pmR : b ^ N ≤ pR⁻¹ * ∑ j, g0sq P.FR (w.2 j) ^ N := by
    have h := Real.pow_arith_mean_le_arith_mean_pow univ (fun _ : κ => pR⁻¹) (fun j => g0sq P.FR (w.2 j))
      (fun _ _ => inv_nonneg.2 (Nat.cast_nonneg _)) (by simp [card_univ]; field_simp) (fun i _ => sq_nonneg _) N
    simpa [b, mul_sum] using h
  have h4 := add_pow_le_two ha0 (mul_nonneg (inv_nonneg.2 hα.le) hb0) N
  rw [mul_pow Q.α⁻¹ b] at h4
  have hq : 0 ≤ Q.α⁻¹ ^ N := by positivity
  have := mul_le_mul_of_nonneg_left pmR hq
  have h2 : (0:ℝ) ≤ 2 ^ N := by positivity
  have := mul_le_mul_of_nonneg_left (add_le_add pmL this) h2
  linarith

/-- The crude bound `B(w)` for observables. -/
noncomputable def BO (o : Frozen.Obs Sp) (Cζ : ℝ) (q : ℕ) (w : (ι → ΞL) × (κ → ΞR)) : ℝ :=
  2 * (|o.Φ 0| + Cζ * P.Mw V q w)

/-- The pointwise bound on `B(w)²`. -/
noncomputable def DO (Q : Consts ι κ) (o : Frozen.Obs Sp) (Cζ : ℝ) (q : ℕ) (w : (ι → ΞL) × (κ → ΞR)) : ℝ :=
  8 * |o.Φ 0| ^ 2 + 16 * Cζ ^ 2 * P.aM V q ^ 2 + 16 * Cζ ^ 2 * bM q ^ 2 * 2 ^ (8 * (q + 1)) *
    (nR⁻¹ * ∑ i, g0sq P.FL (w.1 i) ^ (8 * (q + 1)) +
      Q.α⁻¹ ^ (8 * (q + 1)) * (pR⁻¹ * ∑ j, g0sq P.FR (w.2 j) ^ (8 * (q + 1))))

lemma BO_sq_le {Q : Consts ι κ} (H : P.QHyps Q) (o : Frozen.Obs Sp) {Cζ : ℝ} (hC : 0 ≤ Cζ) (q : ℕ)
    (w : (ι → ΞL) × (κ → ΞR)) : P.BO V o Cζ q w ^ 2 ≤ P.DO V Q o Cζ q w := by
  have hM0 := P.Mw_nonneg V H q w
  have hM := P.Mw_le V (Q := Q) q w
  have hc := P.c0w_pow_le V (Q := Q) (8 * (q + 1)) w
  have e : (P.c0w V w ^ (8 * (q + 1))) ^ 2 = P.c0w V w ^ (2 * (8 * (q + 1))) := by
    rw [← pow_mul, mul_comm]
  set N := 8 * (q + 1)
  set c := P.c0w V w ^ N
  set b : ℝ := bM q
  set F := nR⁻¹ * ∑ i, g0sq P.FL (w.1 i) ^ N + Q.α⁻¹ ^ N * (pR⁻¹ * ∑ j, g0sq P.FR (w.2 j) ^ N)
  have hc0 : 0 ≤ c := by have : 0 ≤ P.c0w V w := by unfold c0w; positivity
                         positivity
  have hb0 : 0 ≤ b := by simp only [b, bM]; positivity
  have ha0 : 0 ≤ P.aM V q := by
    unfold aM
    have : (0:ℝ) ≤ P.α := by rw [← H.hα]; exact Q.hα.le
    have := momR_nonneg (P.A0 V) (P.G0 V) P.α (Fintype.card K) S.YL.m (q + 1) this (Nat.cast_nonneg _)
    positivity
  have hM2 : P.Mw V q w ^ 2 ≤ 2 * P.aM V q ^ 2 + 2 * b ^ 2 * c ^ 2 := by
    have h := pow_le_pow_left₀ hM0 hM 2
    nlinarith [sq_nonneg (P.aM V q - b * c)]
  have hc2 : c ^ 2 ≤ 2 ^ N * F := by rw [← e] at hc; exact hc
  unfold BO DO
  have h1 : (2 * (|o.Φ 0| + Cζ * P.Mw V q w)) ^ 2 ≤ 8 * |o.Φ 0| ^ 2 + 8 * Cζ ^ 2 * P.Mw V q w ^ 2 := by
    nlinarith [sq_nonneg (|o.Φ 0| - Cζ * P.Mw V q w)]
  have h2 := mul_le_mul_of_nonneg_left hM2 (by positivity : 0 ≤ 8 * Cζ ^ 2)
  have h3 := mul_le_mul_of_nonneg_left hc2 (by positivity : 0 ≤ 16 * Cζ ^ 2 * b ^ 2)
  nlinarith

end PopProb

/-! ### The annealed bound -/

namespace PopProb

variable {S : Cols K} (P : PopProb S τ ΞL ΞR) (V : KP S)

lemma L0E_nonneg (Q : Consts ι κ) : 0 ≤ P.L0E V Q := by
  have h1 := cO1_nonneg (K := K) Q.base
  have h2 := cO2_nonneg (K := K) Q.base
  unfold L0E L0c TE; positivity

lemma L1E_nonneg (Q : Consts ι κ) : 0 ≤ P.L1E V Q := by
  have h2 := cO2_nonneg (K := K) Q.base
  unfold L1E L1c TE CvE Cvar; positivity

/-- `∫ D` for observables. -/
noncomputable def DCO (Q : Consts ι κ) (o : Frozen.Obs Sp) (Cζ : ℝ) (q : ℕ) : ℝ :=
  8 * |o.Φ 0| ^ 2 + 16 * Cζ ^ 2 * P.aM V q ^ 2 + 16 * Cζ ^ 2 * bM q ^ 2 * 2 ^ (8 * (q + 1)) *
    ((∫ ξ, g0sq P.FL ξ ^ (8 * (q + 1)) ∂P.PL) + Q.α⁻¹ ^ (8 * (q + 1)) * ∫ ς, g0sq P.FR ς ^ (8 * (q + 1)) ∂P.PR)

/-- **The constant of `obs_smooth_ann`.** It does not depend on `n`. -/
noncomputable def CObsAnn (Q : Consts ι κ) (o : Frozen.Obs Sp) (Cζ : ℝ) (q : ℕ) : ℝ :=
  (P.L0E V Q + P.L1E V Q * (Real.exp (P.Ko V Q 1) + 1) * (vS P.FL P.PL V.QR (-V.χR) + Real.sqrt Q.α *
      vS P.FR P.PR (P.α • V.QL) (-(P.α • V.χL)) + 1)) * (2 * (Cζ * Real.sqrt (Real.sqrt (P.MoR V 1 (q + 1))))) +
    Real.sqrt (variance (g0sq P.FL) P.PL + Q.α * variance (g0sq P.FR) P.PR) * Real.sqrt (P.DCO V Q o Cζ q)

lemma continuous_Mw (q : ℕ) : Continuous (P.Mw (ι := ι) (κ := κ) V q) := by
  have : Continuous fun c => momR (P.A0 V) (P.G0 V) c P.α (Fintype.card K) S.YL.m (q + 1) := by
    unfold momR; fun_prop
  exact this.comp (P.continuous_c0w V)

/-- **`cor:obs-smooth` for MSR actions, in expectation over the row inputs and `X` jointly**, for every `s₁ ∈ [0, 1]`:
for i.i.d. row inputs with `E‖∇f(0;ξ)‖^{16(q+1)} < ∞` on both sides and a smooth observable with
`‖∇ζ(z)‖ ≤ C_ζ n^{-1/2}(1 + ‖z‖/√n)^q`, `‖∇²ζ(z)‖ ≤ C_ζ n⁻¹(1 + ‖z‖/√n)^q`,
`|E ζ(x_{s₁}) − E ζ(x₀)| ≤ C n^{-1/2}`, with `E` over the row inputs and the Gaussian variables and `C = CObsAnn`
independent of `n`. No good event for the row inputs is assumed. -/
theorem obs_smooth_ann [Nonempty ι] [Nonempty κ] {Q : Consts ι κ} (H : P.QHyps Q) (hA : S.A.Nonempty)
    (hV : P.Φ V = V) (o : Frozen.Obs Sp) {Cζ : ℝ} (hC : 0 ≤ Cζ) (q : ℕ)
    (h1 : ∀ z, ‖o.gΦ z‖ ≤ Cζ / Q.s * (1 + ‖z‖ / Q.s) ^ q)
    (h2 : ∀ z, ‖fderiv ℝ o.gΦ z‖ ≤ Cζ / nR * (1 + ‖z‖ / Q.s) ^ q)
    (mNL : Integrable (fun ξ => g0sq P.FL ξ ^ (8 * (q + 1))) P.PL)
    (mNR : Integrable (fun ς => g0sq P.FR ς ^ (8 * (q + 1))) P.PR) {s₁ : ℝ} (hs₁ : s₁ ∈ Set.Icc (0:ℝ) 1) :
    |∫ x, o.Φ ((P.inst V x.1.1 x.1.2).core.X (θs s₁ x.2)) ∂(P.PJ ι κ) -
      ∫ x, o.Φ ((P.inst V x.1.1 x.1.2).core.X (θs 0 x.2)) ∂(P.PJ ι κ)| ≤ P.CObsAnn V Q o Cζ q * Q.s⁻¹ := by
  have := P.pL
  have := P.pR
  have hn := nR_pos Q
  have hp := pR_pos Q
  have hα := Q.hα
  have hs0 := Q.s_pos
  have hsi : 0 ≤ Q.s⁻¹ := inv_nonneg.2 Q.s_pos.le
  have hs00 : (0:ℝ) ∈ Set.Icc (0:ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  set N := 8 * (q + 1) with hN
  set μL := Measure.pi fun _ : ι => P.PL
  set μR := Measure.pi fun _ : κ => P.PR
  set μW := μL.prod μR
  set γ := gaussPi (NC ι κ K + 1)
  have hΦc : Continuous o.Φ := continuous_iff_continuousAt.2 fun z => (o.hΦ z).continuousAt
  set F : ℝ → ((ι → ΞL) × (κ → ΞR)) × (Fin (NC ι κ K + 1) → ℝ) → ℝ :=
    fun t x => o.Φ ((P.inst V x.1.1 x.1.2).core.X (θs t x.2))
  have hFc : ∀ t, Continuous (F t) := fun t => hΦc.comp (P.continuous_Xs V t)
  set K1 := P.Ko V Q 1
  -- row moments
  have g0L : ∀ ξ, 0 ≤ g0sq P.FL ξ := fun ξ => sq_nonneg _
  have g0R : ∀ ς, 0 ≤ g0sq P.FR ς := fun ς => sq_nonneg _
  have mL : MemLp (g0sq P.FL) 2 P.PL :=
    memLp_two_of_pow (continuous_g0sq P.FL).aestronglyMeasurable g0L (by omega) mNL
  have mR : MemLp (g0sq P.FR) 2 P.PR :=
    memLp_two_of_pow (continuous_g0sq P.FR).aestronglyMeasurable g0R (by omega) mNR
  -- `D` and `B`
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
  set fL : (ι → ΞL) × (κ → ΞR) → ℝ := fun w => nR⁻¹ * ∑ i, g0sq P.FL (w.1 i) ^ N
  set fR : (ι → ΞL) × (κ → ΞR) → ℝ := fun w => pR⁻¹ * ∑ j, g0sq P.FR (w.2 j) ^ N
  set a0 := 8 * |o.Φ 0| ^ 2 + 16 * Cζ ^ 2 * P.aM V q ^ 2
  set b0 := 16 * Cζ ^ 2 * bM q ^ 2 * 2 ^ N
  have eDw : ∀ w, P.DO V Q o Cζ q w = a0 + b0 * (fL w + Q.α⁻¹ ^ N * fR w) := fun w => by
    rfl
  have i1 : Integrable (fun w => fL w + Q.α⁻¹ ^ N * fR w) μW := jL.add (jR.const_mul _)
  have i2 : Integrable (fun w => b0 * (fL w + Q.α⁻¹ ^ N * fR w)) μW := i1.const_mul b0
  have i3 : Integrable (fun w => a0 + b0 * (fL w + Q.α⁻¹ ^ N * fR w)) μW := (integrable_const a0).add i2
  have iD : Integrable (P.DO V Q o Cζ q) μW := i3.congr (Filter.Eventually.of_forall fun w => (eDw w).symm)
  have eD : ∫ w, P.DO V Q o Cζ q w ∂μW = P.DCO V Q o Cζ q := by
    rw [integral_congr_ae (Filter.Eventually.of_forall eDw), integral_add (integrable_const _) i2,
      integral_const_mul b0, integral_add jL (jR.const_mul _), integral_const_mul (Q.α⁻¹ ^ N)]
    simp only [fL, fR]
    rw [eL, eR, eL', eR']
    simp only [DCO, a0, b0, probReal_univ, integral_const, smul_eq_mul, one_mul, hN]
  have hBc : Continuous (P.BO V o Cζ q (ι := ι) (κ := κ)) := by
    unfold BO
    exact continuous_const.mul (continuous_const.add (continuous_const.mul (P.continuous_Mw V q)))
  have hB2 : MemLp (P.BO V o Cζ q) 2 μW :=
    (memLp_two_iff_integrable_sq hBc.aestronglyMeasurable).2 (iD.mono' (hBc.pow 2).aestronglyMeasurable
      (Filter.Eventually.of_forall fun w => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact P.BO_sq_le V H o hC q w))
  have hBi : Integrable (P.BO V o Cζ q) μW := hB2.integrable (by norm_num)
  have hBB : ∫ w, P.BO V o Cζ q w ^ 2 ∂μW ≤ P.DCO V Q o Cζ q := by
    rw [← eD]
    exact integral_mono ((memLp_two_iff_integrable_sq hBc.aestronglyMeasurable).1 hB2) iD
      fun w => P.BO_sq_le V H o hC q w
  have hB0 : ∀ w, 0 ≤ P.BO V o Cζ q w := fun w => by
    have := P.Mw_nonneg V H q w; unfold BO; positivity
  -- Fubini
  have hint : ∀ t ∈ Set.Icc (0:ℝ) 1, Integrable (F t) (P.PJ ι κ) := fun t ht => by
    refine (integrable_prod_iff (hFc t).aestronglyMeasurable).2 ⟨Filter.Eventually.of_forall fun w =>
      P.integrable_obs_w V w o t, ?_⟩
    refine hBi.mono' ((hFc t).norm.aestronglyMeasurable.integral_prod_right')
      (Filter.Eventually.of_forall fun w => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun g => norm_nonneg _)]
    have a := P.int_abs_obs_w V H w o hC q h1 ht
    have := P.Mw_nonneg V H q w
    have : 0 ≤ |o.Φ 0| + Cζ * P.Mw V q w := by positivity
    unfold BO
    simp only [Real.norm_eq_abs]
    exact a.trans (by linarith)
  have i1' := hint s₁ hs₁
  have i0' := hint 0 hs00
  set β : (ι → ΞL) × (κ → ΞR) → ℝ := fun w => ∫ g, F s₁ (w, g) ∂γ - ∫ g, F 0 (w, g) ∂γ
  have hβi : Integrable β μW := i1'.integral_prod_left.sub i0'.integral_prod_left
  have e0 : ∫ x, F s₁ x ∂(P.PJ ι κ) - ∫ x, F 0 x ∂(P.PJ ι κ) = ∫ w, β w ∂μW := by
    rw [integral_prod _ i1', integral_prod _ i0', integral_sub i1'.integral_prod_left i0'.integral_prod_left]
  -- the deviations
  obtain ⟨dL, dL'⟩ := int_devSum (σ := ι) P.FL P.PL V.QR (-V.χR) V.sokL mL
  obtain ⟨dR, dR'⟩ := int_devSum (σ := κ) P.FR P.PR (P.α • V.QL) (-(P.α • V.χL)) (V.sokR P.α) mR
  obtain ⟨k1, k1'⟩ := int_comp_eval_fst μL μR dL
  obtain ⟨k2, k2'⟩ := int_comp_eval_snd μL μR dR
  have hδi : Integrable (P.δw V) μW := k1.add k2
  set vsum := vS P.FL P.PL V.QR (-V.χR) + Real.sqrt Q.α * vS P.FR P.PR (P.α • V.QL) (-(P.α • V.χL))
  have hδ : ∫ w, P.δw V w ∂μW ≤ vsum * Q.s⁻¹ := by
    have e : ∫ w, P.δw V w ∂μW = ∫ w, devSum P.FL P.PL V.QR (-V.χR) w.1 ∂μW +
        ∫ w, devSum P.FR P.PR (P.α • V.QL) (-(P.α • V.χL)) w.2 ∂μW := integral_add k1 k2
    rw [e, k1', k2']
    have hsn : (Real.sqrt nR)⁻¹ = Q.s⁻¹ := rfl
    have hsp : (Real.sqrt pR)⁻¹ = Real.sqrt Q.α * Q.s⁻¹ := by
      have : pR = nR / Q.α := by rw [← np_ratio Q]; field_simp
      rw [this, Real.sqrt_div' _ hα.le, inv_div, div_eq_mul_inv]; rfl
    have a1 : vS P.FL P.PL V.QR (-V.χR) / Real.sqrt nR = vS P.FL P.PL V.QR (-V.χR) * Q.s⁻¹ := by
      rw [div_eq_mul_inv, hsn]
    have a2 : vS P.FR P.PR (P.α • V.QL) (-(P.α • V.χL)) / Real.sqrt pR =
        Real.sqrt Q.α * vS P.FR P.PR (P.α • V.QL) (-(P.α • V.χL)) * Q.s⁻¹ := by
      rw [div_eq_mul_inv, hsp]; ring
    have d1 := dL'.trans_eq a1
    have d2 := dR'.trans_eq a2
    simp only [vsum]
    linarith
  -- the bad event
  set E : Set ((ι → ΞL) × (κ → ΞR)) := {w | 1 ≤ |dev P.PL (g0sq P.FL) w.1|} ∪ {w | 1 ≤ |dev P.PR (g0sq P.FR) w.2|}
  have hEm : MeasurableSet E := by
    have c1 : Continuous fun w : (ι → ΞL) × (κ → ΞR) => |dev P.PL (g0sq P.FL) w.1| := by
      unfold dev
      exact ((continuous_const.mul (continuous_finsetSum _ fun i _ => (continuous_g0sq P.FL).comp
        ((continuous_apply i).comp continuous_fst))).sub continuous_const).abs
    have c2 : Continuous fun w : (ι → ΞL) × (κ → ΞR) => |dev P.PR (g0sq P.FR) w.2| := by
      unfold dev
      exact ((continuous_const.mul (continuous_finsetSum _ fun i _ => (continuous_g0sq P.FR).comp
        ((continuous_apply i).comp continuous_snd))).sub continuous_const).abs
    exact (measurableSet_le measurable_const c1.measurable).union (measurableSet_le measurable_const c2.measurable)
  have hE : μW.real E ≤ (variance (g0sq P.FL) P.PL + Q.α * variance (g0sq P.FR) P.PR) * Q.s⁻¹ ^ 2 := by
    have h1 := (prod_fst_le μL μR {ξ | 1 ≤ |dev P.PL (g0sq P.FL) ξ|}).trans
      (lln_cheb (τ := ι) P.PL mL one_pos)
    have h2 := (prod_snd_le μL μR {ς | 1 ≤ |dev P.PR (g0sq P.FR) ς|}).trans
      (lln_cheb (τ := κ) P.PR mR one_pos)
    have hv1 := variance_nonneg (g0sq P.FL) P.PL
    have hv2 := variance_nonneg (g0sq P.FR) P.PR
    have h3 : μW E ≤ ENNReal.ofReal (variance (g0sq P.FL) P.PL / (nR * 1 ^ 2) +
        variance (g0sq P.FR) P.PR / (pR * 1 ^ 2)) := by
      rw [ENNReal.ofReal_add (by positivity) (by positivity)]
      exact (measure_union_le _ _).trans (add_le_add h1 h2)
    have e : variance (g0sq P.FL) P.PL / (nR * 1 ^ 2) + variance (g0sq P.FR) P.PR / (pR * 1 ^ 2) =
        (variance (g0sq P.FL) P.PL + Q.α * variance (g0sq P.FR) P.PR) * Q.s⁻¹ ^ 2 := by
      rw [sq_s_inv Q]
      have : pR = nR / Q.α := by rw [← np_ratio Q]; field_simp
      rw [this]; field_simp
    rw [e] at h3
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) h3
  -- pointwise
  set R := Cζ * Real.sqrt (Real.sqrt (P.MoR V 1 (q + 1)))
  have hR : 0 ≤ R := mul_nonneg hC (Real.sqrt_nonneg _)
  have hL0 := P.L0E_nonneg V Q
  have hL1 := P.L1E_nonneg V Q
  set G : (ι → ΞL) × (κ → ΞR) → ℝ := fun w => (P.L0E V Q + P.L1E V Q * P.Ebw V Q w) * (2 * R) / Q.s
  have hG0 : ∀ w, 0 ≤ G w := fun w => by
    have := P.Ebw_nonneg V Q w; simp only [G]; positivity
  have hpt : ∀ w, |β w| ≤ G w + E.indicator (P.BO V o Cζ q) w := fun w => by
    by_cases hw : w ∈ E
    · rw [Set.indicator_of_mem hw]
      have := hG0 w
      have := P.obs_crude V H w hs₁ o hC q h1
      simp only [β, F]
      unfold BO
      linarith
    · rw [Set.indicator_of_notMem hw, add_zero]
      simp only [E, Set.mem_union, Set.mem_setOf_eq, not_or, not_le] at hw
      exact P.obs_E1 V H hA hV ⟨hw.1.le, hw.2.le⟩ hs₁ o hC q h1 h2
  set c1 := (P.L0E V Q + P.L1E V Q * (Real.exp K1 + 1)) * (2 * R) / Q.s
  set c2 := P.L1E V Q * (Q.s * (Real.exp K1 + 1)) * (2 * R) / Q.s
  have eG : ∀ w, G w = c1 + c2 * P.δw V w := fun w => by
    simp only [G, c1, c2, Ebw]; ring
  have hGi : Integrable G μW :=
    ((integrable_const c1).add (hδi.const_mul c2)).congr (Filter.Eventually.of_forall fun w => (eG w).symm)
  have hind : Integrable (E.indicator (P.BO V o Cζ q)) μW := hBi.indicator hEm
  have hrhs : Integrable (fun w => G w + E.indicator (P.BO V o Cζ q) w) μW := hGi.add hind
  have hCS := integral_indicator_le_sqrt μW hEm hB0 hB2
  have hc2 : 0 ≤ c2 := by
    have := Real.exp_pos K1; simp only [c2]; positivity
  have hGint : ∫ w, G w ∂μW ≤ c1 + c2 * (vsum * Q.s⁻¹) := by
    rw [integral_congr_ae (Filter.Eventually.of_forall eG), integral_add (integrable_const _) (hδi.const_mul c2),
      integral_const_mul, integral_const]
    simp only [probReal_univ, one_smul]
    have := mul_le_mul_of_nonneg_left hδ hc2
    linarith
  show |∫ x, F s₁ x ∂(P.PJ ι κ) - ∫ x, F 0 x ∂(P.PJ ι κ)| ≤ _
  rw [e0]
  refine (abs_integral_le_integral_abs).trans ((integral_mono hβi.abs hrhs hpt).trans ?_)
  rw [integral_add hGi hind]
  have hE' : Real.sqrt (μW.real E) ≤ Real.sqrt (variance (g0sq P.FL) P.PL + Q.α * variance (g0sq P.FR) P.PR) *
      Q.s⁻¹ := by
    have hv := add_nonneg (variance_nonneg (g0sq P.FL) P.PL)
      (mul_nonneg hα.le (variance_nonneg (g0sq P.FR) P.PR))
    rw [← Real.sqrt_sq hsi, ← Real.sqrt_mul hv]
    exact Real.sqrt_le_sqrt hE
  have hD' : Real.sqrt (∫ w, P.BO V o Cζ q w ^ 2 ∂μW) ≤ Real.sqrt (P.DCO V Q o Cζ q) := Real.sqrt_le_sqrt hBB
  have t2 := mul_le_mul hE' hD' (Real.sqrt_nonneg _) (by positivity)
  have eC : c1 + c2 * (vsum * Q.s⁻¹) +
      Real.sqrt (variance (g0sq P.FL) P.PL + Q.α * variance (g0sq P.FR) P.PR) * Q.s⁻¹ *
        Real.sqrt (P.DCO V Q o Cζ q) = P.CObsAnn V Q o Cζ q * Q.s⁻¹ := by
    simp only [c1, c2, CObsAnn, R, K1, vsum]
    field_simp
    ring
  linarith

end PopProb

end FrozenCGMT.MSR
