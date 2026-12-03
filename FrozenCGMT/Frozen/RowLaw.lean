/-
**`cor:rowlaw`** in Paper I's model.

(a) `order_params_fluct`: every entry of `Γ_{L,R}(x₁) − Q_{L,R}` and `χ_{L,R}(H₁⁻¹) − χ⁰_{L,R}` is
`O_P(n^{-1/2})`: the mean is `≤ n^{-1/2}(e^K − 1)` by the first display of `thm:main`, the variance `≤ V/n` by
`lem:var`, and Chebyshev concludes.

(b) `obs_transfer`, `obs_fluct`: for any observable `Φ` with `‖∇Φ(z)‖ ≤ φ₁(√n + ‖z‖)/n` and `‖∇²Φ‖ ≤ φ₂/n`
(the hypotheses `Hyps.hg`, `Hyps.hM`), `|EΦ(x₁) − EΦ(x₀)| ≤ K_O/√n` (`prop:O1` with `lem:crossing`,
`lem:firstorder` and the first display) and `Var Φ(x₁) ≤ K_Φ M₄/n`, so `Φ(x₁) = EΦ(x₀) + O_P(n^{-1/2})`.
The row averages `n⁻¹Σ_i φ(ℓ_i)` of `cor:rowlaw` are such observables (`Frozen/RowObs`); the identification
`EΦ(x₀) = Eφ(ℓ*)` is the row decoupling at `s = 0`, which the abstract model does not record.
-/
import FrozenCGMT.Frozen.VarV

open Matrix Finset RealInnerProductSpace FrozenCGMT.Gauss MeasureTheory WithLp ProbabilityTheory

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxSynthPendingDepth 3

namespace FrozenCGMT.Bridge

open FrozenCGMT.Est (Emat bd Wmat Rmat χL χR ΓL ΓR vn OpLe TriB QuadB fro Consts)

variable {ι κ K : Type*} [Fintype ι] [Fintype κ] [Fintype K]
  [DecidableEq ι] [DecidableEq κ] [DecidableEq K]

local notation "Ix" => (ι ⊕ κ) × K
local notation "Sp" => EuclideanSpace ℝ ((ι ⊕ κ) × K)
local notation "nR" => (Fintype.card ι : ℝ)
local notation "pR" => (Fintype.card κ : ℝ)
local notation "kR" => (Fintype.card K : ℝ)
local notation "𝔾[" m' "]" => Gm (ι := ι) (κ := κ) (K := K) m'

variable {N : ℕ} {Λ : Type*} [Fintype Λ]

local notation "γ" => gaussPi (N + 1)
local notation "θs" => Frozen.Core.thS

/-! ### The constants -/

/-- `M₄` of `lem:apriori`. -/
noncomputable def M4c {m : Frozen.Model Sp N} (C : Coords m Λ) (c₀ : ℝ) : ℝ :=
  Frozen.Model.M4 m.μ c₀ (trace C.QR + trace C.QL)

/-- `V` of `lem:var`. -/
noncomputable def Vc {m : Frozen.Model Sp N} (C : Coords m Λ) (Q : Consts ι κ) (c₀ : ℝ) : ℝ :=
  (KΦ C Q + KΨ C Q) * M4c C c₀

/-- The Grönwall rate `K` of the first display. -/
noncomputable def Kbc {m : Frozen.Model Sp N} (C : Coords m Λ) (Q : Consts ι κ) (K : Type*) [Fintype K]
    [DecidableEq K] (c₀ : ℝ) : ℝ :=
  Kc Q K (M4c C c₀) (M4c C c₀) (Cvar Q K (Vc C Q c₀))

lemma M4c_nonneg {m : Frozen.Model Sp N} (C : Coords m Λ) {c₀ : ℝ} (hc₀ : 0 ≤ c₀) : 0 ≤ M4c C c₀ := by
  have := m.hμ
  simp only [M4c, Frozen.Model.M4]
  have : 0 ≤ (1 + c₀ / m.μ) := by positivity
  positivity

lemma Vc_nonneg {m : Frozen.Model Sp N} (C : Coords m Λ) (Q : Consts ι κ) {c₀ : ℝ} (hc₀ : 0 ≤ c₀) :
    0 ≤ Vc C Q c₀ :=
  mul_nonneg (add_nonneg (KΦ_nonneg C Q) (KΨ_nonneg C Q)) (M4c_nonneg C hc₀)

lemma Kbc_nonneg {m : Frozen.Model Sp N} (C : Coords m Λ) (Q : Consts ι κ) {c₀ : ℝ} (hc₀ : 0 ≤ c₀) :
    0 ≤ Kbc C Q K c₀ := by
  obtain ⟨a1, b1, c1, a2, b2, c2⟩ := Est.Frozen.consts_nonneg (K := K) (Q := Q)
  have := M4c_nonneg C hc₀
  have : 0 ≤ Cvar Q K (Vc C Q c₀) := by unfold Cvar; positivity
  simp only [Kbc, Kc]; have := Real.sqrt_nonneg (M4c C c₀); positivity

/-- The first display, in the form used below: `‖β(s)‖ + n^{-1/2} ≤ e^K n^{-1/2}`. -/
lemma beta_le [Nonempty K] {m : Frozen.Model Sp N} {C : Coords m Λ} {Q : Consts ι κ} (H : MHyps C Q)
    {c₀ : ℝ} (hc₀ : 0 ≤ c₀) (hf0 : ‖m.gf 0‖ ≤ c₀ * Real.sqrt nR) (h0 : βv C 0 = 0)
    {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) :
    ‖βv C s‖ + Q.s⁻¹ ≤ Real.exp (Kbc C Q K c₀) * Q.s⁻¹ := by
  have hsi : 0 ≤ Q.s⁻¹ := inv_nonneg.2 (Real.sqrt_nonneg _)
  have hK := Kbc_nonneg C Q (K := K) hc₀
  have h1 : ‖βv C s‖ ≤ Q.s⁻¹ * (Real.exp (Kbc C Q K c₀ * s) - 1) := frozen_comparison_full H hc₀ hf0 h0 s hs
  have h2 : Real.exp (Kbc C Q K c₀ * s) ≤ Real.exp (Kbc C Q K c₀) :=
    Real.exp_le_exp.2 (by nlinarith [hs.2, hs.1])
  nlinarith

/-- `(E‖δχ_s‖²)^{1/2}, (E‖Δ_s‖²)^{1/2} ≤ C_v e^K n^{-1/2}`. -/
lemma dev_leE [Nonempty K] {m : Frozen.Model Sp N} {C : Coords m Λ} {Q : Consts ι κ} (H : MHyps C Q)
    {c₀ : ℝ} (hc₀ : 0 ≤ c₀) (hf0 : ‖m.gf 0‖ ≤ c₀ * Real.sqrt nR) {Eb : ℝ} (hB : ∀ s ∈ Set.Icc (0:ℝ) 1, ‖βv C s‖ + Q.s⁻¹ ≤ Eb * Q.s⁻¹)
    {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) :
    Real.sqrt (∫ g, eχ C (𝔾[m] (θs s g)) ^ 2 ∂γ) ≤
        Cvar Q K (Vc C Q c₀) * (Eb * Q.s⁻¹) ∧
      Real.sqrt (∫ g, eΔ C (ofLp (m.X (θs s g))) ^ 2 ∂γ) ≤
        Cvar Q K (Vc C Q c₀) * (Eb * Q.s⁻¹) := by
  have hV := Vc_nonneg C Q hc₀
  have hCv : 0 ≤ Cvar Q K (Vc C Q c₀) := by unfold Cvar; positivity
  have hβ := hB s hs
  have hvar : ∀ i : Fin 4 × K × K,
      ∫ g, ent m i (θs s g) ^ 2 ∂γ - (∫ g, ent m i (θs s g) ∂γ) ^ 2 ≤ Vc C Q c₀ / nR := fun i => by
    have := var_ent H (g4_of_coords H) hc₀ hf0 hs i
    simpa [Vc, M4c, mul_div_assoc] using this
  exact ⟨(combined_aux C s hV 3 2 hvar (D := fun θ => eχ C (𝔾[m] θ)) (fun θ => rfl)
      ((continuous_eχ C).comp (continuous_G s))).trans (mul_le_mul_of_nonneg_left hβ hCv),
    (combined_aux C s hV 1 0 hvar (D := fun θ => eΔ C (ofLp (m.X θ))) (fun θ => rfl)
      ((continuous_eΔ C).comp (continuous_x s))).trans (mul_le_mul_of_nonneg_left hβ hCv)⟩

lemma dev_le [Nonempty K] {m : Frozen.Model Sp N} {C : Coords m Λ} {Q : Consts ι κ} (H : MHyps C Q)
    {c₀ : ℝ} (hc₀ : 0 ≤ c₀) (hf0 : ‖m.gf 0‖ ≤ c₀ * Real.sqrt nR) (h0 : βv C 0 = 0)
    {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) :
    Real.sqrt (∫ g, eχ C (𝔾[m] (θs s g)) ^ 2 ∂γ) ≤
        Cvar Q K (Vc C Q c₀) * (Real.exp (Kbc C Q K c₀) * Q.s⁻¹) ∧
      Real.sqrt (∫ g, eΔ C (ofLp (m.X (θs s g))) ^ 2 ∂γ) ≤
        Cvar Q K (Vc C Q c₀) * (Real.exp (Kbc C Q K c₀) * Q.s⁻¹) :=
  dev_leE H hc₀ hf0 (fun s hs => beta_le H hc₀ hf0 h0 hs) hs

/-- A Chebyshev step: if `|EY − c| ≤ A/√n` and `Var Y ≤ B/n`, then `P(|Y − c| ≥ (A + t)/√n) ≤ B/t²`. -/
lemma cheb_step {Y : (Fin (N + 1) → ℝ) → ℝ} (hY : MemLp Y 2 γ) {c A B t s : ℝ} (hs : 0 < s)
    (ht : 0 < t) (hmean : |∫ g, Y g ∂γ - c| ≤ A / s)
    (hvar : ∫ g, Y g ^ 2 ∂γ - (∫ g, Y g ∂γ) ^ 2 ≤ B / s ^ 2) :
    γ {g | (A + t) / s ≤ |Y g - c|} ≤ ENNReal.ofReal (B / t ^ 2) := by
  have hts : 0 < t / s := div_pos ht hs
  have hsub : {g | (A + t) / s ≤ |Y g - c|} ⊆ {g | t / s ≤ |Y g - ∫ g, Y g ∂γ|} := by
    intro g hg
    simp only [Set.mem_setOf_eq] at hg ⊢
    have := abs_sub_le (Y g) (∫ g, Y g ∂γ) c
    rw [add_div] at hg
    have e : |Y g - c| ≤ |Y g - ∫ g, Y g ∂γ| + |∫ g, Y g ∂γ - c| := abs_sub_le _ _ _
    linarith
  refine (measure_mono hsub).trans ((meas_ge_le_variance_div_sq hY hts).trans
    (ENNReal.ofReal_le_ofReal ?_))
  rw [variance_eq_sub hY]
  simp only [Pi.pow_apply]
  rw [div_pow, div_div_eq_mul_div]
  exact div_le_div_of_nonneg_right ((le_div_iff₀ (by positivity)).1 hvar) (sq_nonneg t)

/-! ### (a) The order parameters of the original problem -/

/-- **`cor:rowlaw`, first part**: for every entry `i` of `(Γ_L, Γ_R, χ_L, χ_R)` and every `t > 0`,
`P(|ent_i(x₁) − target_i| ≥ (e^K − 1 + t)/√n) ≤ V/t²`. -/
theorem order_paramsE [Nonempty K] {m : Frozen.Model Sp N} {C : Coords m Λ} {Q : Consts ι κ}
    (H : MHyps C Q) {c₀ : ℝ} (hc₀ : 0 ≤ c₀) (hf0 : ‖m.gf 0‖ ≤ c₀ * Real.sqrt nR) {Eb : ℝ} (hB : ∀ s ∈ Set.Icc (0:ℝ) 1, ‖βv C s‖ + Q.s⁻¹ ≤ Eb * Q.s⁻¹)
    (i : Fin 4 × K × K) {t : ℝ} (ht : 0 < t) :
    γ {g | (Eb - 1 + t) / Q.s ≤ |ent m i (θs 1 g) - tgt C i|} ≤
      ENNReal.ofReal (Vc C Q c₀ / t ^ 2) := by
  have hs1 : (1:ℝ) ∈ Set.Icc (0:ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hn := nR_pos Q
  refine cheb_step (memLp_of_pg (continuous_ent 1 i) (pg_ent 1 i)) Q.s_pos ht ?_ ?_
  · rw [← βv_ent]
    have hb := hB 1 hs1
    have : |βv C 1 i| ≤ ‖βv C 1‖ := (Real.norm_eq_abs _).symm.le.trans (norm_le_pi_norm (βv C 1) i)
    rw [div_eq_mul_inv]
    nlinarith
  · have := var_ent H (g4_of_coords H) hc₀ hf0 hs1 i
    rw [Q.s_sq]
    simpa [Vc, M4c, mul_div_assoc] using this

theorem order_params_fluct [Nonempty K] {m : Frozen.Model Sp N} {C : Coords m Λ} {Q : Consts ι κ}
    (H : MHyps C Q) {c₀ : ℝ} (hc₀ : 0 ≤ c₀) (hf0 : ‖m.gf 0‖ ≤ c₀ * Real.sqrt nR) (h0 : βv C 0 = 0)
    (i : Fin 4 × K × K) {t : ℝ} (ht : 0 < t) :
    γ {g | (Real.exp (Kbc C Q K c₀) - 1 + t) / Q.s ≤ |ent m i (θs 1 g) - tgt C i|} ≤
      ENNReal.ofReal (Vc C Q c₀ / t ^ 2) :=
  order_paramsE H hc₀ hf0 (fun s hs => beta_le H hc₀ hf0 h0 hs) i ht

/-! ### (b) Observables -/

/-- The derivative constant of `obs_transfer`. -/
noncomputable def KOE {m : Frozen.Model Sp N} (C : Coords m Λ) (Q : Consts ι κ) (K : Type*) [Fintype K]
    [DecidableEq K] (c₀ Eb : ℝ) : ℝ :=
  Est.Frozen.A1 (K := K) (Q := Q) * M4c C c₀ + Real.sqrt (M4c C c₀) *
    (Est.Frozen.B1 (Q := Q) + Est.Frozen.C1' (K := K) (Q := Q)) * Cvar Q K (Vc C Q c₀) *
      Eb

/-- **Observable transfer**: `|EΦ(x₁) − EΦ(x₀)| ≤ K_O/√n`. -/
theorem obs_transferE [Nonempty K] {m : Frozen.Model Sp N} {C : Coords m Λ} {Q : Consts ι κ}
    (H : MHyps C Q) {c₀ : ℝ} (hc₀ : 0 ≤ c₀) (hf0 : ‖m.gf 0‖ ≤ c₀ * Real.sqrt nR) {Eb : ℝ} (hB : ∀ s ∈ Set.Icc (0:ℝ) 1, ‖βv C s‖ + Q.s⁻¹ ≤ Eb * Q.s⁻¹)
    {o : Frozen.Obs Sp} (hg : ∀ z, vn (ofLp (o.gΦ z)) ≤ Q.φ₁ * (Real.sqrt nR + vn (ofLp z)) / nR)
    (hM : ∀ z, OpLe (mat (fderiv ℝ o.gΦ z)) (Q.φ₂ / nR)) :
    |∫ g, o.Φ (m.X (θs 1 g)) ∂γ - ∫ g, o.Φ (m.X (θs 0 g)) ∂γ| ≤ KOE C Q K c₀ Eb / Q.s := by
  have hn := nR_pos Q
  have Ho : Hyps C Q 0 o := ⟨H.hμ, H.hT, H.hF, by simp, zero_hP (by have := Q.hπ₀; positivity), hg, fun z => Est.MBound.of_opLe (hM z)⟩
  obtain ⟨a1, b1, c1, -, -, -⟩ := Est.Frozen.consts_nonneg (K := K) (Q := Q)
  have hM0 := M4c_nonneg C hc₀
  have hCv : 0 ≤ Cvar Q K (Vc C Q c₀) := by unfold Cvar; have := Vc_nonneg C Q hc₀; positivity
  refine m.O1_increment o fun s hs => ?_
  have hs' := Set.Ioo_subset_Icc_self hs
  have hT : Tv m.nv ≤ (trace C.QR + trace C.QL) * nR := by rw [Tv_eq C (Q := Q), mul_comm]
  have h3 : ∫ g, (rec Ho (θs s g)).Z ^ 3 ∂γ ≤ M4c C c₀ := by
    simp only [rec_Z]; exact m.apriori3 hn hc₀ hf0 hT hs'
  have h4 : ∫ g, (rec Ho (θs s g)).Z ^ 4 ∂γ ≤ M4c C c₀ := by
    simp only [rec_Z]; exact m.apriori4 hn hc₀ hf0 hT hs'
  have e1 := bound_O1 Ho s h3 h4
  obtain ⟨hX, hY⟩ := dev_leE H hc₀ hf0 hB hs'
  have hX' : Real.sqrt (∫ g, (rec Ho (θs s g)).δχ ^ 2 ∂γ) ≤
      Cvar Q K (Vc C Q c₀) * (Eb * Q.s⁻¹) := hX
  have hY' : Real.sqrt (∫ g, (rec Ho (θs s g)).δΔ ^ 2 ∂γ) ≤
      Cvar Q K (Vc C Q c₀) * (Eb * Q.s⁻¹) := hY
  refine e1.trans ?_
  have s4 := Real.sqrt_nonneg (M4c C c₀)
  have q1 := mul_le_mul_of_nonneg_left hX' (mul_nonneg s4 b1)
  have q2 := mul_le_mul_of_nonneg_left hY' (mul_nonneg s4 c1)
  unfold KOE
  rw [div_eq_mul_inv, div_eq_mul_inv]
  nlinarith

/-- The derivative constant of `obs_transfer`. -/
noncomputable def KO {m : Frozen.Model Sp N} (C : Coords m Λ) (Q : Consts ι κ) (K : Type*) [Fintype K]
    [DecidableEq K] (c₀ : ℝ) : ℝ :=
  KOE C Q K c₀ (Real.exp (Kbc C Q K c₀))

/-- **Observable transfer**: `|EΦ(x₁) − EΦ(x₀)| ≤ K_O/√n`. -/
theorem obs_transfer [Nonempty K] {m : Frozen.Model Sp N} {C : Coords m Λ} {Q : Consts ι κ}
    (H : MHyps C Q) {c₀ : ℝ} (hc₀ : 0 ≤ c₀) (hf0 : ‖m.gf 0‖ ≤ c₀ * Real.sqrt nR) (h0 : βv C 0 = 0)
    {o : Frozen.Obs Sp} (hg : ∀ z, vn (ofLp (o.gΦ z)) ≤ Q.φ₁ * (Real.sqrt nR + vn (ofLp z)) / nR)
    (hM : ∀ z, OpLe (mat (fderiv ℝ o.gΦ z)) (Q.φ₂ / nR)) :
    |∫ g, o.Φ (m.X (θs 1 g)) ∂γ - ∫ g, o.Φ (m.X (θs 0 g)) ∂γ| ≤ KO C Q K c₀ / Q.s :=
  obs_transferE H hc₀ hf0 (fun s hs => beta_le H hc₀ hf0 h0 hs) hg hM

/-- `Var Φ(x_s) ≤ K_Φ M₄/n`. -/
theorem obs_var {m : Frozen.Model Sp N} {C : Coords m Λ} {Q : Consts ι κ}
    (H : MHyps C Q) {c₀ : ℝ} (hc₀ : 0 ≤ c₀) (hf0 : ‖m.gf 0‖ ≤ c₀ * Real.sqrt nR)
    {o : Frozen.Obs Sp} (hg : ∀ z, vn (ofLp (o.gΦ z)) ≤ Q.φ₁ * (Real.sqrt nR + vn (ofLp z)) / nR)
    (hM : ∀ z, Est.MBound Q (mat (fderiv ℝ o.gΦ z)) (ofLp z)) {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) :
    ∫ g, o.Φ (m.X (θs s g)) ^ 2 ∂γ - (∫ g, o.Φ (m.X (θs s g)) ∂γ) ^ 2 ≤ KΦ C Q * M4c C c₀ / nR := by
  have hn := nR_pos Q
  have Ho : Hyps C Q 0 o := ⟨H.hμ, H.hT, H.hF, by simp, zero_hP (by have := Q.hπ₀; positivity), hg, hM⟩
  have hT : Tv m.nv ≤ (trace C.QR + trace C.QL) * nR := by rw [Tv_eq C (Q := Q), mul_comm]
  have hM4 := m.apriori4 hn hc₀ hf0 hT hs
  obtain ⟨h1, h2⟩ := sqrt_s_le hs
  refine (m.var_Φ o (Real.sqrt s) (Real.sqrt (1 - s))).trans ?_
  refine int_grad_le m s (f := fun c g => m.FΦd o (Real.sqrt s) (Real.sqrt (1 - s)) c g)
    (fun c => ((m.pg_FΦd o _ _ c).pow 2).integrable
      (((m.contDiff_FΦd o _ _ c).continuous.pow 2).aestronglyMeasurable)) (KΦ_nonneg C Q) hn
    (fun g => ?_) hM4
  simp_rw [m.FΦd_eq o, neg_sq]
  exact gradΦ_Z Ho (Frozen.Core.th _ _ g) h1 h2

/-- **`cor:rowlaw`, observable form**: `P(|Φ(x₁) − EΦ(x₀)| ≥ (K_O + t)/√n) ≤ K_Φ M₄/t²`. -/
theorem obs_fluctE [Nonempty K] {m : Frozen.Model Sp N} {C : Coords m Λ} {Q : Consts ι κ}
    (H : MHyps C Q) {c₀ : ℝ} (hc₀ : 0 ≤ c₀) (hf0 : ‖m.gf 0‖ ≤ c₀ * Real.sqrt nR) {Eb : ℝ} (hB : ∀ s ∈ Set.Icc (0:ℝ) 1, ‖βv C s‖ + Q.s⁻¹ ≤ Eb * Q.s⁻¹)
    {o : Frozen.Obs Sp} (hg : ∀ z, vn (ofLp (o.gΦ z)) ≤ Q.φ₁ * (Real.sqrt nR + vn (ofLp z)) / nR)
    (hM : ∀ z, OpLe (mat (fderiv ℝ o.gΦ z)) (Q.φ₂ / nR)) {t : ℝ} (ht : 0 < t) :
    γ {g | (KOE C Q K c₀ Eb + t) / Q.s ≤ |o.Φ (m.X (θs 1 g)) - ∫ g, o.Φ (m.X (θs 0 g)) ∂γ|} ≤
      ENNReal.ofReal (KΦ C Q * M4c C c₀ / t ^ 2) := by
  have hs1 : (1:ℝ) ∈ Set.Icc (0:ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  refine cheb_step (memLp_of_pg (m.contDiff_FΦ o _ _).continuous (m.pg_FΦ o _ _)) Q.s_pos ht
    (obs_transferE H hc₀ hf0 hB hg hM) ?_
  rw [Q.s_sq]
  exact obs_var H hc₀ hf0 hg (fun z => Est.MBound.of_opLe (hM z)) hs1

theorem obs_fluct [Nonempty K] {m : Frozen.Model Sp N} {C : Coords m Λ} {Q : Consts ι κ}
    (H : MHyps C Q) {c₀ : ℝ} (hc₀ : 0 ≤ c₀) (hf0 : ‖m.gf 0‖ ≤ c₀ * Real.sqrt nR) (h0 : βv C 0 = 0)
    {o : Frozen.Obs Sp} (hg : ∀ z, vn (ofLp (o.gΦ z)) ≤ Q.φ₁ * (Real.sqrt nR + vn (ofLp z)) / nR)
    (hM : ∀ z, OpLe (mat (fderiv ℝ o.gΦ z)) (Q.φ₂ / nR)) {t : ℝ} (ht : 0 < t) :
    γ {g | (KO C Q K c₀ + t) / Q.s ≤ |o.Φ (m.X (θs 1 g)) - ∫ g, o.Φ (m.X (θs 0 g)) ∂γ|} ≤
      ENNReal.ofReal (KΦ C Q * M4c C c₀ / t ^ 2) :=
  obs_fluctE H hc₀ hf0 (fun s hs => beta_le H hc₀ hf0 h0 hs) hg hM ht

end FrozenCGMT.Bridge
