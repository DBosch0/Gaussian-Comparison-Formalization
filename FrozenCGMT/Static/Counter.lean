/-
Paper II, `prop:counter` (a finite-`n` counterexample for `k ≥ 2`) and the reduction of the orbit model of
`sec:orbit` to six Gaussian coefficients.

**Status: proved** (no `sorry`): `orbit_reduction`, `max_cos_pert`, `prop_counter`, `prop_counter_gap`,
`prop_counter_k`. See the README, section "Paper II".
The orbit algebra (`orbit_field`, `trace_mul_rot`, `orbit_bracket`, …) is in `Static/Orbit` and is proved.

* `orbit_reduction` (`sec:orbit`, `prop:counter` Step 1): on the rotation orbits, `V_t/n` is the min–max of
  `c₁cos(θ+φ) − c₂cos φ + n^{-1/2} ρ_t(θ,φ)`, with `ρ_t` built from six i.i.d. `N(0,2)` coefficients (`rhoT`).
  The coefficients are linear forms `orbM *ᵥ ω` in the noise (`field_orbit`); `orbM orbMᵀ = 2I` on the shells
  (`orbM_gram`), so their law is `N(0,2)^{⊗6}` (`map_lin_gaussV`, by characteristic functions). The value is a
  continuous function of the six coefficients (`Worb_props`, via `lip_iInf_iSup`), which gives measurability.
  `EVc_orbit_gauss6` is the reduction for any landscape bounded on the orbits.
* `max_cos_pert` (Step 2): the one-dimensional second-order expansion of `max_η [c cos η + ε q(η)]`.
* `prop_counter` (Steps 3–5): `E V_t = n(c₁ − c₂) + 1/c₁ − (2+2t)/c₂ + O(n^{-1/2})`, uniformly in `t`;
  `prop_counter_gap`: `E V₁ − E V₀ = −2/c₂ + O(n^{-1/2})`, negative for large `n`. Inner maximum: `inner_step`;
  outer minimum: `value_expansion` (sup-norm comparison with the explicit second-order objective `Qf`, then
  `max_cos_pert` again); pointwise bound `Vorb_sub_Lprox`
  (`|V_t − Lprox| ≤ C(1+K)⁵/√n`, `K = Σ|ω_i|`); `E Lprox` from the covariances (`lin6_props`).
* `prop_counter_k`: the case `k > 2` for a landscape bounded on the orbits (fixed extra columns add a common
  centred Gaussian variable `Yextra` to `H_t` (`Hc_append`); the inf–sup shifts by it (`iInf_iSup_add_const`), and
  the remaining value depends on the noise of the first two columns only, whose law is the `k = 2` noise (`mp_sel'`).
  Orthogonality of the fixed columns to the first two is not needed.
-/
import FrozenCGMT.Static.Model
import FrozenCGMT.Static.Orbit

open Finset Real MeasureTheory Matrix Filter Topology
open FrozenCGMT.Gauss ProbabilityTheory

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

noncomputable section

namespace FrozenCGMT.Static

/-- `z(ψ) = a₁ cos ψ + a₂ sin ψ`. -/
def zc (a₁ a₂ ψ : ℝ) : ℝ := a₁ * cos ψ + a₂ * sin ψ

/-- `ρ_t(θ,φ) = √t z(φ − θ) + √(1−t) (a(φ) + b(θ))`, with coefficients `ω = (g₁, g₂, a₁, a₂, b₁, b₂)`. -/
def rhoT (t : ℝ) (ω : Fin 6 → ℝ) (θ φ : ℝ) : ℝ :=
  √t * zc (ω 0) (ω 1) (φ - θ) + √(1 - t) * (zc (ω 2) (ω 3) φ + zc (ω 4) (ω 5) θ)

/-- The orbit-model value `V_t = n min_φ max_θ [c₁cos(θ+φ) − c₂cos φ + n^{-1/2} ρ_t(θ,φ)]`. -/
def Vorb (c₁ c₂ : ℝ) (n : ℕ) (t : ℝ) (ω : Fin 6 → ℝ) : ℝ :=
  n * ⨅ φ : ℝ, ⨆ θ : ℝ, (c₁ * cos (θ + φ) - c₂ * cos φ + (√(n : ℝ))⁻¹ * rhoT t ω θ φ)

/-- The law of the six coefficients: i.i.d. `N(0, 2)`. -/
abbrev gauss6 : Measure (Fin 6 → ℝ) := gaussV 2

/-! ### The law of linear images, inf–sup values, and the six orbit coefficients -/

section CF
open Complex

lemma integral_exp_lin_gaussV {E : Type*} [Fintype E] [DecidableEq E] (v : NNReal) (w : E → ℝ) :
    ∫ x, cexp ((∑ e, w e * x e : ℝ) * I) ∂(gaussV v : Measure (E → ℝ)) =
      cexp (-((v : ℝ) * ∑ e, w e ^ 2 : ℝ) / 2) := by
  simp_rw [ofReal_sum, Finset.sum_mul, Complex.exp_sum]
  rw [integral_fintype_prod_eq_prod (f := fun e x => cexp ((w e * x : ℝ) * I))]
  simp_rw [ofReal_mul, ← charFun_apply_real, charFun_gaussianReal]
  rw [← Complex.exp_sum]
  congr 1
  push_cast
  rw [Finset.mul_sum, ← Finset.sum_neg_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun e _ => by ring

theorem map_lin_gaussV {E F : Type*} [Fintype E] [Fintype F] [DecidableEq E] [DecidableEq F]
    (M : Matrix F E ℝ) (v : NNReal) (hM : M * Mᵀ = (v : ℝ) • (1 : Matrix F F ℝ)) :
    (gaussV 1 : Measure (E → ℝ)).map (fun ω => M *ᵥ ω) = gaussV v := by
  have hc : Continuous (fun ω : E → ℝ => M *ᵥ ω) := by
    refine continuous_pi fun i => ?_
    simp only [mulVec, dotProduct]; fun_prop
  refine Measure.ext_of_charFunDual (funext fun L => ?_)
  rw [charFunDual_apply, charFunDual_apply, integral_map hc.aemeasurable (by fun_prop)]
  set c : F → ℝ := fun i => L (Pi.single i 1)
  have hL : ∀ x : F → ℝ, L x = ∑ i, c i * x i := fun x => by
    conv_lhs => rw [← Finset.univ_sum_single x]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [show Pi.single i (x i) = x i • (Pi.single i 1 : F → ℝ) by
      ext j; by_cases h : j = i <;> simp [h, Pi.single_apply], map_smul, smul_eq_mul, mul_comm]
  have h1 : ∀ ω : E → ℝ, L (M *ᵥ ω) = ∑ e, (Mᵀ *ᵥ c) e * ω e := fun ω => by
    rw [hL]
    simp only [mulVec, dotProduct, transpose_apply, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun i _ => by ring
  simp_rw [h1, hL]
  rw [integral_exp_lin_gaussV, integral_exp_lin_gaussV]
  congr 3
  have : ∑ e, (Mᵀ *ᵥ c) e ^ 2 = (Mᵀ *ᵥ c) ⬝ᵥ (Mᵀ *ᵥ c) := by simp [dotProduct, sq]
  rw [this, dotProduct_mulVec, vecMul_transpose, mulVec_mulVec, hM]
  simp [dotProduct, sq, smul_mulVec, Finset.mul_sum, mul_comm, mul_left_comm]

end CF

section InfSup
variable {α β : Type*} [Nonempty α] [Nonempty β]

/-- Comparison of inf–sup values of uniformly bounded families: `F ≤ G + ε` gives `⨅⨆F ≤ ⨅⨆G + ε`. -/
lemma iInf_iSup_le_add {F G : α → β → ℝ} {B ε : ℝ} (hF : ∀ a b, |F a b| ≤ B) (hG : ∀ a b, |G a b| ≤ B)
    (h : ∀ a b, F a b ≤ G a b + ε) : (⨅ b, ⨆ a, F a b) ≤ (⨅ b, ⨆ a, G a b) + ε := by
  have bF : ∀ b, BddAbove (Set.range fun a => F a b) := fun b =>
    ⟨B, by rintro _ ⟨a, rfl⟩; exact (abs_le.1 (hF a b)).2⟩
  have bG : ∀ b, BddAbove (Set.range fun a => G a b) := fun b =>
    ⟨B, by rintro _ ⟨a, rfl⟩; exact (abs_le.1 (hG a b)).2⟩
  have bF' : BddBelow (Set.range fun b => ⨆ a, F a b) := by
    obtain ⟨a0⟩ := ‹Nonempty α›
    exact ⟨-B, by rintro _ ⟨b, rfl⟩; exact (abs_le.1 (hF a0 b)).1.trans (le_ciSup (bF b) a0)⟩
  have hb : ∀ b, (⨆ a, F a b) ≤ (⨆ a, G a b) + ε := fun b =>
    ciSup_le fun a => (h a b).trans (by linarith [le_ciSup (bG b) a])
  have : (⨅ b, ⨆ a, F a b) - ε ≤ ⨅ b, ⨆ a, G a b :=
    le_ciInf fun b => by linarith [ciInf_le bF' b, hb b]
  linarith

lemma abs_iInf_iSup_sub_le {F G : α → β → ℝ} {B ε : ℝ} (hF : ∀ a b, |F a b| ≤ B) (hG : ∀ a b, |G a b| ≤ B)
    (h : ∀ a b, |F a b - G a b| ≤ ε) : |(⨅ b, ⨆ a, F a b) - ⨅ b, ⨆ a, G a b| ≤ ε := by
  rw [abs_le]; constructor
  · linarith [iInf_iSup_le_add hG hF fun a b => by linarith [(abs_le.1 (h a b)).1]]
  · linarith [iInf_iSup_le_add hF hG fun a b => by linarith [(abs_le.1 (h a b)).2]]

lemma iInf_iSup_add_const {F : α → β → ℝ} {B : ℝ} (hF : ∀ a b, |F a b| ≤ B) (c : ℝ) :
    (⨅ b, ⨆ a, (F a b + c)) = (⨅ b, ⨆ a, F a b) + c := by
  have hFc : ∀ a b, |F a b + c| ≤ B + |c| := fun a b => (abs_add_le _ _).trans (by linarith [hF a b])
  have hF' : ∀ a b, |F a b| ≤ B + |c| := fun a b => (hF a b).trans (by linarith [abs_nonneg c])
  have h1 := iInf_iSup_le_add hFc hF' (ε := c) fun a b => le_rfl
  have h2 := iInf_iSup_le_add hF' hFc (ε := -c) fun a b => by linarith
  linarith

/-- Inf–sup values of a family that is Lipschitz in a parameter, uniformly, and bounded at one parameter. -/
lemma lip_iInf_iSup {Ω : Type*} [PseudoMetricSpace Ω] (F : Ω → α → β → ℝ) (ω₀ : Ω) {B K : ℝ}
    (hb : ∀ a b, |F ω₀ a b| ≤ B) (hl : ∀ ω ω' a b, |F ω a b - F ω' a b| ≤ K * dist ω ω') :
    (∀ ω, |⨅ b, ⨆ a, F ω a b| ≤ B + K * dist ω ω₀) ∧
      LipschitzWith K.toNNReal (fun ω => ⨅ b, ⨆ a, F ω a b) := by
  have hK : ∀ ω ω', 0 ≤ K * dist ω ω' := fun ω ω' => by
    obtain ⟨a0⟩ := ‹Nonempty α›; obtain ⟨b0⟩ := ‹Nonempty β›
    exact (abs_nonneg _).trans (hl ω ω' a0 b0)
  have hbd : ∀ ω a b, |F ω a b| ≤ B + K * dist ω ω₀ := fun ω a b => by
    have := abs_sub_abs_le_abs_sub (F ω a b) (F ω₀ a b)
    linarith [hl ω ω₀ a b, hb a b]
  have hc : ∀ a b, |F ω₀ a b| ≤ B + K * dist ω₀ ω₀ := fun a b => by simpa using hb a b
  have habs : ∀ {G : α → β → ℝ} {C : ℝ}, (∀ a b, |G a b| ≤ C) → |⨅ b, ⨆ a, G a b| ≤ C := fun {G C} hG => by
    have hC : ∀ a b, |G a b - 0| ≤ C := fun a b => by simpa using hG a b
    have h0 : ∀ a b, |(fun (_ : α) (_ : β) => (0 : ℝ)) a b| ≤ C := fun a b => by
      obtain ⟨a0⟩ := ‹Nonempty α›; obtain ⟨b0⟩ := ‹Nonempty β›
      simpa using (abs_nonneg _).trans (hG a0 b0)
    have := abs_iInf_iSup_sub_le (fun a b => (hG a b).trans le_rfl) h0 hC
    simpa using this
  refine ⟨fun ω => habs (hbd ω), LipschitzWith.of_dist_le_mul fun ω ω' => ?_⟩
  rw [Real.dist_eq]
  have hF : ∀ a b, |F ω a b| ≤ B + K * dist ω ω₀ + K * dist ω' ω₀ := fun a b => by
    linarith [hbd ω a b, hK ω' ω₀]
  have hG : ∀ a b, |F ω' a b| ≤ B + K * dist ω ω₀ + K * dist ω' ω₀ := fun a b => by
    linarith [hbd ω' a b, hK ω ω₀]
  refine (abs_iInf_iSup_sub_le hF hG fun a b => hl ω ω' a b).trans ?_
  have := hK ω ω'
  exact mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal K) dist_nonneg
end InfSup

section OrbitCoef

/-- `J = O_{π/2}`. -/
def Jm : Matrix (Fin 2) (Fin 2) ℝ := !![0, -1; 1, 0]

lemma rot_eq_cos_sin (x : ℝ) : rot x = cos x • (1 : Matrix (Fin 2) (Fin 2) ℝ) + sin x • Jm := by
  ext a b; fin_cases a <;> fin_cases b <;> simp [rot, Jm]

lemma rot_mul_rot_T (θ φ : ℝ) :
    rot θ * (rot φ)ᵀ = cos (φ - θ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) + sin (φ - θ) • Jmᵀ := by
  rw [rot_mul_T φ θ]
  ext a b; fin_cases a <;> fin_cases b <;> simp [rot, Jm, cos_sub, sin_sub] <;> ring

/-- A linear form with matrix coefficients: `Σ_e A_e x_e`. -/
def lf {ι κ : Type*} [Fintype ι] [Fintype κ] (A : Matrix ι κ ℝ) (x : ι × κ → ℝ) : ℝ := ∑ e, A e.1 e.2 * x e

lemma lf_add {ι κ : Type*} [Fintype ι] [Fintype κ] (A B : Matrix ι κ ℝ) (x : ι × κ → ℝ) :
    lf (A + B) x = lf A x + lf B x := by
  simp [lf, add_mul, Finset.sum_add_distrib]

lemma lf_smul {ι κ : Type*} [Fintype ι] [Fintype κ] (c : ℝ) (A : Matrix ι κ ℝ) (x : ι × κ → ℝ) :
    lf (c • A) x = c * lf A x := by
  simp [lf, Finset.mul_sum, mul_assoc]

variable {n p : ℕ}

/-- Coefficient profiles of the six orbit coefficients `(g₁, g₂, a₁, a₂, b₁, b₂)`. -/
def sX (n p : ℕ) : Fin 6 → ℝ := ![(√((n : ℝ) * p))⁻¹, (√((n : ℝ) * p))⁻¹, 0, 0, 0, 0]
def sG (p : ℕ) : Fin 6 → ℝ := ![0, 0, (√(p : ℝ))⁻¹, (√(p : ℝ))⁻¹, 0, 0]
def sH (n : ℕ) : Fin 6 → ℝ := ![0, 0, 0, 0, (√(n : ℝ))⁻¹, (√(n : ℝ))⁻¹]
def PX : Fin 6 → Matrix (Fin 2) (Fin 2) ℝ := ![1, Jmᵀ, 1, 1, 1, 1]
def PG : Fin 6 → Matrix (Fin 2) (Fin 2) ℝ := ![1, 1, 1, Jm, 1, Jm]

/-- The six orbit coefficients as linear forms in the noise `ω = (√p X, g, h)`. -/
def orbM (L0 : Mat n 2) (R0 : Mat p 2) : Matrix (Fin 6) (Noise n p 2) ℝ := fun m e =>
  match e with
  | Sum.inl x => sX n p m * (L0 * PX m * R0ᵀ) x.1 x.2
  | Sum.inr (Sum.inl y) => sG p m * (R0 * PG m) y.1 y.2
  | Sum.inr (Sum.inr z) => sH n m * (L0 * PG m) z.1 z.2

lemma orbM_mulVec (L0 : Mat n 2) (R0 : Mat p 2) (ω : Noise n p 2 → ℝ) (m : Fin 6) :
    (orbM L0 R0 *ᵥ ω) m = sX n p m * lf (L0 * PX m * R0ᵀ) (fun x => ω (Sum.inl x)) +
      sG p m * lf (R0 * PG m) (fun y => ω (Sum.inr (Sum.inl y))) +
      sH n m * lf (L0 * PG m) (fun z => ω (Sum.inr (Sum.inr z))) := by
  simp only [mulVec, dotProduct, Fintype.sum_sum_type, orbM, lf, Finset.mul_sum, mul_assoc, add_assoc]

lemma frob_mul_gram {ι : Type*} [Fintype ι] {A : Matrix ι (Fin 2) ℝ} {c : ℝ} (hA : Aᵀ * A = c • 1)
    (P P' : Matrix (Fin 2) (Fin 2) ℝ) : frob (A * P) (A * P') = c * frob P P' := by
  rw [frob_eq_trace, frob_eq_trace, transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Aᵀ, hA]
  simp [Matrix.smul_mul, Matrix.mul_smul, trace_smul]

lemma frob_mul_gram2 {ι κ : Type*} [Fintype ι] [Fintype κ] {A : Matrix ι (Fin 2) ℝ} {B : Matrix κ (Fin 2) ℝ}
    {a b : ℝ} (hA : Aᵀ * A = a • 1) (hB : Bᵀ * B = b • 1) (P P' : Matrix (Fin 2) (Fin 2) ℝ) :
    frob (A * P * Bᵀ) (A * P' * Bᵀ) = a * b * frob P P' := by
  rw [frob_eq_trace, frob_eq_trace, transpose_mul, transpose_mul, transpose_transpose]
  have : B * (Pᵀ * Aᵀ) * (A * P' * Bᵀ) = B * (Pᵀ * (Aᵀ * A) * P') * Bᵀ := by
    simp only [Matrix.mul_assoc]
  rw [this, hA, trace_mul_comm, ← Matrix.mul_assoc, hB]
  simp [Matrix.smul_mul, Matrix.mul_smul, trace_smul]; ring

lemma orbM_gram (hn : 0 < n) (hp : 0 < p) {L0 : Mat n 2} {R0 : Mat p 2} (hL0 : L0ᵀ * L0 = (n : ℝ) • 1)
    (hR0 : R0ᵀ * R0 = (p : ℝ) • 1) : orbM L0 R0 * (orbM L0 R0)ᵀ = ((2 : NNReal) : ℝ) • 1 := by
  have key : ∀ m m', (orbM L0 R0 * (orbM L0 R0)ᵀ) m m' =
      sX n p m * sX n p m' * (n * p * frob (PX m) (PX m')) + sG p m * sG p m' * (p * frob (PG m) (PG m')) +
        sH n m * sH n m' * (n * frob (PG m) (PG m')) := fun m m' => by
    rw [← frob_mul_gram2 hL0 hR0, ← frob_mul_gram hR0, ← frob_mul_gram hL0, Matrix.mul_apply]
    simp only [transpose_apply, Fintype.sum_sum_type, frob_eq_sum_prod, Finset.mul_sum]
    rw [add_assoc]
    congr 1; on_goal 2 => congr 1
    all_goals refine Finset.sum_congr rfl fun _ _ => by simp only [orbM]; ring
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have e1 : (√((n : ℝ) * p))⁻¹ * (√((n : ℝ) * p))⁻¹ * (n * p) = 1 := by
    rw [← mul_inv, mul_self_sqrt (by positivity)]; field_simp
  have e2 : (√(p : ℝ))⁻¹ * (√(p : ℝ))⁻¹ * p = 1 := by
    rw [← mul_inv, mul_self_sqrt (by positivity)]; field_simp
  have e3 : (√(n : ℝ))⁻¹ * (√(n : ℝ))⁻¹ * n = 1 := by
    rw [← mul_inv, mul_self_sqrt (by positivity)]; field_simp
  ext m m'
  rw [key]
  fin_cases m <;> fin_cases m' <;>
    simp [sX, sG, sH, PX, PG, frob, Fin.sum_univ_two, Jm, one_apply] <;>
    field_simp <;> simp [sq_sqrt hn'.le, sq_sqrt hp'.le] <;> ring_nf <;> simp

lemma sum_mul_lf {ι κ : Type*} [Fintype ι] [Fintype κ] (A : Matrix ι κ ℝ) (x : ι × κ → ℝ) :
    ∑ e, x e * A e.1 e.2 = lf A x := Finset.sum_congr rfl fun _ _ => mul_comm _ _

lemma Zc_orbit (L0 : Mat n 2) (R0 : Mat p 2) (ω : Noise n p 2 → ℝ) (θ φ : ℝ) :
    Zc (L0 * rot θ) (R0 * rot φ) ω = (√(p : ℝ))⁻¹ * (cos (φ - θ) * lf (L0 * R0ᵀ) (fun x => ω (Sum.inl x)) +
      sin (φ - θ) * lf (L0 * Jmᵀ * R0ᵀ) (fun x => ω (Sum.inl x))) := by
  have hM : (L0 * rot θ) * (R0 * rot φ)ᵀ = cos (φ - θ) • (L0 * R0ᵀ) + sin (φ - θ) • (L0 * Jmᵀ * R0ᵀ) := by
    rw [transpose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc L0, rot_mul_rot_T]
    simp [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
  rw [Zc, trace_eq_linform]
  change (√(p : ℝ))⁻¹ * lf ((L0 * rot θ) * (R0 * rot φ)ᵀ) (fun x => ω (Sum.inl x)) = _
  rw [hM, lf_add, lf_smul, lf_smul]

lemma PsiC_orbit (L0 : Mat n 2) (R0 : Mat p 2) (ω : Noise n p 2 → ℝ) (θ φ : ℝ) :
    PsiC 1 1 (L0 * rot θ) (R0 * rot φ) ω =
      √((n : ℝ) / p) * (cos φ * lf R0 (fun y => ω (Sum.inr (Sum.inl y))) +
        sin φ * lf (R0 * Jm) (fun y => ω (Sum.inr (Sum.inl y)))) +
      (cos θ * lf L0 (fun z => ω (Sum.inr (Sum.inr z))) +
        sin θ * lf (L0 * Jm) (fun z => ω (Sum.inr (Sum.inr z)))) := by
  simp only [PsiC, PsiQ, Matrix.mul_one, sum_mul_lf, rot_eq_cos_sin, Matrix.mul_add, Matrix.mul_smul, lf_add,
    lf_smul]

/-- **`sec:orbit`, the reduction (pointwise).** On the orbits, `√t Z + √(1−t) Ψ_Q = √n ρ_t(θ,φ)`, with `ρ_t` built
from the six coefficients `orbM *ᵥ ω`. -/
lemma field_orbit (hn : 0 < n) (hp : 0 < p) (L0 : Mat n 2) (R0 : Mat p 2) (ω : Noise n p 2 → ℝ) (t θ φ : ℝ) :
    √t * Zc (L0 * rot θ) (R0 * rot φ) ω + √(1 - t) * PsiC 1 1 (L0 * rot θ) (R0 * rot φ) ω =
      √(n : ℝ) * rhoT t (orbM L0 R0 *ᵥ ω) θ φ := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  rw [Zc_orbit, PsiC_orbit]
  simp only [rhoT, zc, orbM_mulVec, sX, sG, sH, PX, PG, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, zero_mul, add_zero, zero_add, Matrix.mul_one]
  rw [sqrt_div hn'.le, sqrt_mul hn'.le]
  have h1 : √(n : ℝ) ≠ 0 := (sqrt_pos.2 hn').ne'
  have h2 : √(p : ℝ) ≠ 0 := (sqrt_pos.2 hp').ne'
  field_simp

lemma mmSet_range {α β E F : Type*} (g : α → E) (h : β → F) (H : E → F → ℝ) :
    mmSet (Set.range g) (Set.range h) H = ⨅ b, ⨆ a, H (g a) (h b) := by
  unfold mmSet iInf
  rw [← Set.range_comp]
  congr 1; congr 1; funext b
  simp only [Function.comp, supSet, ← Set.range_comp]
  rfl

/-- The orbit value as a function of the six coefficients: `W(y) = min_φ max_θ [√n ρ_t(θ,φ) + F(θ,φ)]`. -/
def Worb (n : ℕ) (t : ℝ) (F : ℝ → ℝ → ℝ) (y : Fin 6 → ℝ) : ℝ := ⨅ φ : ℝ, ⨆ θ : ℝ, (√(n : ℝ) * rhoT t y θ φ + F θ φ)

lemma abs_zc_sub_le (a b a' b' ψ : ℝ) : |zc a b ψ - zc a' b' ψ| ≤ |a - a'| + |b - b'| := by
  have e : zc a b ψ - zc a' b' ψ = (a - a') * cos ψ + (b - b') * sin ψ := by simp only [zc]; ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  gcongr
  · exact (mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one ψ))
  · exact (mul_le_of_le_one_right (abs_nonneg _) (abs_sin_le_one ψ))

lemma abs_rhoT_sub_le (t : ℝ) (y y' : Fin 6 → ℝ) (θ φ : ℝ) :
    |rhoT t y θ φ - rhoT t y' θ φ| ≤ (2 * √t + 4 * √(1 - t)) * dist y y' := by
  have hd : ∀ i, |y i - y' i| ≤ dist y y' := fun i => by
    rw [← Real.dist_eq]; exact dist_le_pi_dist y y' i
  have e : rhoT t y θ φ - rhoT t y' θ φ = √t * (zc (y 0) (y 1) (φ - θ) - zc (y' 0) (y' 1) (φ - θ)) +
      √(1 - t) * ((zc (y 2) (y 3) φ - zc (y' 2) (y' 3) φ) + (zc (y 4) (y 5) θ - zc (y' 4) (y' 5) θ)) := by
    simp only [rhoT]; ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg (sqrt_nonneg _), abs_of_nonneg (sqrt_nonneg _)]
  have h1 := abs_zc_sub_le (y 0) (y 1) (y' 0) (y' 1) (φ - θ)
  have h2 := (abs_add_le _ _).trans (add_le_add (abs_zc_sub_le (y 2) (y 3) (y' 2) (y' 3) φ)
    (abs_zc_sub_le (y 4) (y 5) (y' 4) (y' 5) θ))
  have s1 : 0 ≤ √t := sqrt_nonneg _
  have s2 : 0 ≤ √(1 - t) := sqrt_nonneg _
  have := hd 0; have := hd 1; have := hd 2; have := hd 3; have := hd 4; have := hd 5
  nlinarith [mul_le_mul_of_nonneg_left h1 s1, mul_le_mul_of_nonneg_left h2 s2]

lemma rhoT_zero (t θ φ : ℝ) : rhoT t 0 θ φ = 0 := by simp [rhoT, zc]

lemma Worb_props (n : ℕ) (t : ℝ) {F : ℝ → ℝ → ℝ} {B : ℝ} (hF : ∀ θ φ, |F θ φ| ≤ B) :
    (∀ y, |Worb n t F y| ≤ B + √(n : ℝ) * (2 * √t + 4 * √(1 - t)) * dist y 0) ∧ Continuous (Worb n t F) := by
  have := lip_iInf_iSup (fun (y : Fin 6 → ℝ) (θ φ : ℝ) => √(n : ℝ) * rhoT t y θ φ + F θ φ) 0
    (B := B) (K := √(n : ℝ) * (2 * √t + 4 * √(1 - t)))
    (fun θ φ => by simpa [rhoT_zero] using hF θ φ)
    (fun y y' θ φ => by
      have e : √(n : ℝ) * rhoT t y θ φ + F θ φ - (√(n : ℝ) * rhoT t y' θ φ + F θ φ) =
          √(n : ℝ) * (rhoT t y θ φ - rhoT t y' θ φ) := by ring
      rw [e, abs_mul, abs_of_nonneg (sqrt_nonneg _), mul_assoc]
      exact mul_le_mul_of_nonneg_left (abs_rhoT_sub_le t y y' θ φ) (sqrt_nonneg _))
  exact ⟨this.1, this.2.continuous⟩

lemma integrable_Worb (n : ℕ) (t : ℝ) {F : ℝ → ℝ → ℝ} {B : ℝ} (hF : ∀ θ φ, |F θ φ| ≤ B) :
    Integrable (Worb n t F) gauss6 := by
  obtain ⟨hb, hc⟩ := Worb_props n t hF
  set K := √(n : ℝ) * (2 * √t + 4 * √(1 - t))
  have hK : 0 ≤ K := by positivity
  refine Integrable.mono' (g := fun y => B + K * ∑ i, |y i|) ?_ hc.aestronglyMeasurable
    (Filter.Eventually.of_forall fun y => ?_)
  · have hi : ∀ i : Fin 6, Integrable (fun y : Fin 6 → ℝ => |y i|) (gaussV (2 : NNReal)) := fun i =>
      ((memLp_coord (2 : NNReal) i).integrable one_le_two).abs
    have hs : Integrable (fun y : Fin 6 → ℝ => ∑ i, |y i|) (gaussV (2 : NNReal)) :=
      integrable_finsetSum _ fun i _ => hi i
    exact (integrable_const B).add (hs.const_mul K)
  · rw [Real.norm_eq_abs]
    refine (hb y).trans ?_
    gcongr
    rw [dist_zero_right]
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
    rw [Real.norm_eq_abs]
    exact Finset.single_le_sum (f := fun i => |y i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)

/-- **The orbit model, reduced.** `E V_t` on the rotation orbits equals `E W(y)` for six i.i.d. `N(0,2)`
coefficients, for any landscape bounded on the orbits. -/
theorem EVc_orbit (hn : 0 < n) (hp : 0 < p) (L0 : Mat n 2) (R0 : Mat p 2) (f : Mat n 2 → Mat p 2 → ℝ) (t : ℝ) :
    EVc 1 1 (Set.range fun θ : ℝ => L0 * rot θ) (Set.range fun φ : ℝ => R0 * rot φ) f t =
      ∫ ω, Worb n t (fun θ φ => f (L0 * rot θ) (R0 * rot φ)) (orbM L0 R0 *ᵥ ω) ∂(gaussV 1) := by
  rw [EVc]
  congr 1; funext ω
  rw [mmSet_range, Worb]
  congr 1; funext φ; congr 1; funext θ
  rw [Hc, field_orbit hn hp]

theorem EVc_orbit_gauss6 (hn : 0 < n) (hp : 0 < p) {L0 : Mat n 2} {R0 : Mat p 2} (hL0 : L0ᵀ * L0 = (n : ℝ) • 1)
    (hR0 : R0ᵀ * R0 = (p : ℝ) • 1) (f : Mat n 2 → Mat p 2 → ℝ) {B : ℝ}
    (hfb : ∀ θ φ : ℝ, |f (L0 * rot θ) (R0 * rot φ)| ≤ B) (t : ℝ) :
    EVc 1 1 (Set.range fun θ : ℝ => L0 * rot θ) (Set.range fun φ : ℝ => R0 * rot φ) f t =
      ∫ y, Worb n t (fun θ φ => f (L0 * rot θ) (R0 * rot φ)) y ∂gauss6 := by
  rw [EVc_orbit hn hp L0 R0]
  show _ = ∫ y, _ ∂(gaussV (2 : NNReal))
  rw [← map_lin_gaussV _ 2 (orbM_gram hn hp hL0 hR0)]
  have hM : Continuous (fun ω : Noise n p 2 → ℝ => orbM L0 R0 *ᵥ ω) := by
    refine continuous_pi fun i => ?_
    simp only [mulVec, dotProduct]; fun_prop
  rw [integral_map hM.aemeasurable (Worb_props n t hfb).2.aestronglyMeasurable]


lemma gram_rot {m : ℕ} {L0 : Mat m 2} (hL0 : L0ᵀ * L0 = (m : ℝ) • 1) (θ : ℝ) :
    L0ᵀ * (L0 * rot θ) = (m : ℝ) • rot θ := by
  rw [← Matrix.mul_assoc, hL0, Matrix.smul_mul, Matrix.one_mul]


end OrbitCoef

/-- **`sec:orbit` / `prop:counter`, Step 1.** On the rotation orbits `I_L = {L₀O_θ}`, `I_R = {R₀O_φ}` of the
shells with `Q = I` (`k = 2`), and `f(θ,φ) = n c₁cos(θ+φ) − n c₂cos φ`, the value `E V_t` of the concrete model is the
mean of `Vorb` under i.i.d. `N(0, 2)` coefficients. (`Â = B̂ = I`.) -/
theorem orbit_reduction {n p : ℕ} (hn : 0 < n) (hp : 0 < p) {L0 : Mat n 2} {R0 : Mat p 2}
    (hL0 : OnShell (n : ℝ) 1 L0) (hR0 : OnShell (p : ℝ) 1 R0) (c₁ c₂ t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    EVc 1 1 (Set.range fun θ : ℝ => L0 * rot θ) (Set.range fun φ : ℝ => R0 * rot φ)
        (fun L R => (n : ℝ) * c₁ * ((L0ᵀ * L) 0 0 / n * ((R0ᵀ * R) 0 0 / p) -
            (L0ᵀ * L) 1 0 / n * ((R0ᵀ * R) 1 0 / p)) - (n : ℝ) * c₂ * ((R0ᵀ * R) 0 0 / p)) t =
      ∫ ω, Vorb c₁ c₂ n t ω ∂gauss6 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have hval : ∀ θ φ : ℝ, (n : ℝ) * c₁ * ((L0ᵀ * (L0 * rot θ)) 0 0 / n * ((R0ᵀ * (R0 * rot φ)) 0 0 / p) -
        (L0ᵀ * (L0 * rot θ)) 1 0 / n * ((R0ᵀ * (R0 * rot φ)) 1 0 / p)) -
        (n : ℝ) * c₂ * ((R0ᵀ * (R0 * rot φ)) 0 0 / p) = n * c₁ * cos (θ + φ) - n * c₂ * cos φ := fun θ φ => by
    rw [gram_rot hL0, gram_rot hR0]
    simp only [Matrix.smul_apply, rot_00, rot_10, smul_eq_mul, cos_add]
    field_simp
  have hb : ∀ θ φ : ℝ, |(n : ℝ) * c₁ * cos (θ + φ) - n * c₂ * cos φ| ≤ n * |c₁| + n * |c₂| := fun θ φ => by
    refine (abs_sub _ _).trans (add_le_add ?_ ?_) <;>
      rw [abs_mul, abs_mul, abs_of_pos hn'] <;>
      exact mul_le_of_le_one_right (by positivity) (abs_cos_le_one _)
  rw [EVc_orbit_gauss6 hn hp hL0 hR0 _ (B := n * |c₁| + n * |c₂|) (fun θ φ => by rw [hval]; exact hb θ φ)]
  congr 1; funext y
  rw [Worb, Vorb, Real.mul_iInf_of_nonneg hn'.le]
  congr 1; funext φ
  rw [Real.mul_iSup_of_nonneg hn'.le]
  congr 1; funext θ
  rw [hval]
  have h1 : √(n : ℝ) ≠ 0 := (sqrt_pos.2 hn').ne'
  have key : (n : ℝ) * (√(n : ℝ))⁻¹ = √(n : ℝ) := by
    rw [mul_inv_eq_iff_eq_mul₀ h1, mul_self_sqrt hn'.le]
  linear_combination (-rhoT t y θ φ) * key

/-- **`prop:counter`, Step 2** (a one-dimensional lemma). For `c > 0` there are `ε₀ > 0` and `C` such that, for
`2π`-periodic `q ∈ C²` with `|q|, |q'|, |q''| ≤ κ` and `0 ≤ ε`, `εκ ≤ ε₀`: the maximum of `J(η) = c cos η + ε q(η)`
is `c + ε q(0) + ε² q'(0)²/(2c) + O(ε³κ³)`, attained at a unique `η* ∈ (−π/3, π/3)` with
`η* = ε q'(0)/c + O(ε²κ²)`. -/
theorem max_cos_pert {c : ℝ} (hc : 0 < c) :
    ∃ ε₀ > 0, ∃ C, ∀ (q : ℝ → ℝ) (κ ε : ℝ), ContDiff ℝ 2 q → Function.Periodic q (2 * π) → 0 ≤ κ →
      (∀ x, |q x| ≤ κ ∧ |deriv q x| ≤ κ ∧ |deriv (deriv q) x| ≤ κ) → 0 ≤ ε → ε * κ ≤ ε₀ →
      |(⨆ η : ℝ, (c * cos η + ε * q η)) - (c + ε * q 0 + ε ^ 2 * deriv q 0 ^ 2 / (2 * c))| ≤ C * (ε * κ) ^ 3 ∧
      ∃ η, |η| < π / 3 ∧ c * cos η + ε * q η = (⨆ η : ℝ, (c * cos η + ε * q η)) ∧
        (∀ η', |η'| < π / 3 → c * cos η' + ε * q η' = (⨆ η : ℝ, (c * cos η + ε * q η)) → η' = η) ∧
        |η - ε * deriv q 0 / c| ≤ C * (ε * κ) ^ 2 := by
  refine ⟨c / 5, by positivity, 12 / c ^ 2, ?_⟩
  intro q κ ε hq2 hqper hκ hqb hε hεκ
  set J : ℝ → ℝ := fun η => c * cos η + ε * q η
  have hq1 : ContDiff ℝ 1 q := hq2.of_le (by norm_num)
  have hq'_c1 : ContDiff ℝ 1 (deriv q) := (contDiff_succ_iff_deriv.1 hq2).2.2
  have hq''_cont : Continuous (deriv (deriv q)) := (contDiff_succ_iff_deriv (n := 0)).1 hq'_c1 |>.2.2.continuous
  have hq_diff : Differentiable ℝ q := hq1.differentiable (by norm_num)
  have hq'_diff : Differentiable ℝ (deriv q) := hq'_c1.differentiable (by norm_num)
  have hJ_cont : Continuous J := (continuous_const.mul continuous_cos).add (continuous_const.mul hq2.continuous)
  have hJ_per : Function.Periodic J (2 * π) := fun x => by
    simp only [J, cos_add_two_pi, hqper x]
  -- Global maximum is attained on `[-π, π]`
  have hIcc_ne : (Set.Icc (-π) π).Nonempty := ⟨0, by linarith [pi_pos], by linarith [pi_pos]⟩
  obtain ⟨η, hη_mem, hη_max_Icc⟩ := isCompact_Icc.exists_isMaxOn hIcc_ne hJ_cont.continuousOn
  have hη_max : ∀ x : ℝ, J x ≤ J η := fun x => by
    have h2π : (0 : ℝ) < 2 * π := by positivity
    let k : ℤ := ⌊(x + π) / (2 * π)⌋
    let y : ℝ := x - k * (2 * π)
    have hy1 : -π ≤ y := by
      have hk := Int.floor_le ((x + π) / (2 * π))
      have : (k : ℝ) * (2 * π) ≤ x + π := (le_div_iff₀ h2π).1 hk
      dsimp only [y]; linarith
    have hy2 : y ≤ π := by
      have hk := Int.lt_floor_add_one ((x + π) / (2 * π))
      have : x + π < ((k : ℝ) + 1) * (2 * π) := (div_lt_iff₀ h2π).1 hk
      dsimp only [y]; linarith
    have hJxy : J x = J y := by
      have hx : x = y + k * (2 * π) := by dsimp only [y]; ring
      rw [hx]; exact hJ_per.int_mul k y
    rw [hJxy]
    exact hη_max_Icc ⟨hy1, hy2⟩
  have hsup_eq : (⨆ x : ℝ, J x) = J η :=
    le_antisymm (ciSup_le hη_max) (le_ciSup ⟨J η, Set.forall_mem_range.2 hη_max⟩ η)
  -- `|η| < π / 3`
  have hη_lt : |η| < π / 3 := by
    by_contra hge
    push Not at hge
    have hcos_le : cos η ≤ 1 / 2 := by
      rw [← cos_abs]
      have habs_le : |η| ≤ π := abs_le.2 hη_mem
      have := Real.strictAntiOn_cos.antitoneOn ⟨by positivity, by linarith [pi_pos]⟩
        ⟨abs_nonneg η, habs_le⟩ hge
      rwa [cos_pi_div_three] at this
    have hJη : J η ≤ c / 2 + ε * κ := by
      have h1 : ε * q η ≤ ε * κ := mul_le_mul_of_nonneg_left ((abs_le.1 (hqb η).1).2) hε
      dsimp only [J]; nlinarith
    have hJ0 : c - ε * κ ≤ J 0 := by
      have h1 : -(ε * κ) ≤ ε * q 0 := by
        have := mul_le_mul_of_nonneg_left ((abs_le.1 (hqb 0).1).1) hε
        linarith
      simp only [J, cos_zero, mul_one]; linarith
    have h0le := hη_max 0
    linarith
  -- Derivatives of `J`
  have hJ_deriv : ∀ x, HasDerivAt J (-c * sin x + ε * deriv q x) x := fun x => by
    have h1 : HasDerivAt (fun x => c * cos x) (c * (-sin x)) x := (hasDerivAt_cos x).const_mul c
    have h2 : HasDerivAt (fun x => ε * q x) (ε * deriv q x) x := (hq_diff x).hasDerivAt.const_mul ε
    convert h1.add h2 using 1; ring
  have hJ'_deriv : ∀ x, HasDerivAt (fun x => -c * sin x + ε * deriv q x)
      (-c * cos x + ε * deriv (deriv q) x) x := fun x => by
    have h1 : HasDerivAt (fun x => -c * sin x) (-c * cos x) x := (hasDerivAt_sin x).const_mul (-c)
    have h2 : HasDerivAt (fun x => ε * deriv q x) (ε * deriv (deriv q) x) x :=
      (hq'_diff x).hasDerivAt.const_mul ε
    exact h1.add h2
  -- `J'` is strictly decreasing on `(-π/3, π/3)`, giving uniqueness
  have hJ'_anti : StrictAntiOn (fun x => -c * sin x + ε * deriv q x) (Set.Ioo (-(π / 3)) (π / 3)) := by
    refine strictAntiOn_of_deriv_neg (convex_Ioo _ _)
      (((continuous_const.mul continuous_sin).add (continuous_const.mul hq'_diff.continuous)).continuousOn) ?_
    intro x hx
    rw [interior_Ioo] at hx
    rw [(hJ'_deriv x).deriv]
    have hcos_ge : 1 / 2 ≤ cos x := by
      rw [← cos_abs]
      have habs : |x| ≤ π / 3 := (abs_lt.2 hx).le
      have := Real.strictAntiOn_cos.antitoneOn ⟨abs_nonneg x, by linarith [pi_pos]⟩
        ⟨by positivity, by linarith [pi_pos]⟩ habs
      rwa [cos_pi_div_three] at this
    have hq2_le : ε * deriv (deriv q) x ≤ ε * κ :=
      mul_le_mul_of_nonneg_left ((abs_le.1 (hqb x).2.2).2) hε
    nlinarith
  have huniq : ∀ η', |η'| < π / 3 → J η' = (⨆ x : ℝ, J x) → η' = η := fun η' hη' hval => by
    have hmax1 : IsLocalMax J η := Filter.Eventually.of_forall hη_max
    have hmax2 : IsLocalMax J η' := Filter.Eventually.of_forall fun x => by
      rw [hval, hsup_eq]; exact hη_max x
    have hz1 : -c * sin η + ε * deriv q η = 0 := by
      rw [← (hJ_deriv η).deriv]; exact hmax1.deriv_eq_zero
    have hz2 : -c * sin η' + ε * deriv q η' = 0 := by
      rw [← (hJ_deriv η').deriv]; exact hmax2.deriv_eq_zero
    rcases lt_trichotomy η' η with hlt | heq | hgt
    · have := hJ'_anti (abs_lt.1 hη') (abs_lt.1 hη_lt) hlt; linarith
    · exact heq
    · have := hJ'_anti (abs_lt.1 hη_lt) (abs_lt.1 hη') hgt; linarith
  -- Stationarity at `η`: `c * sin η = ε * deriv q η`
  have hstat : c * sin η = ε * deriv q η := by
    have hmax1 : IsLocalMax J η := Filter.Eventually.of_forall hη_max
    have hz : -c * sin η + ε * deriv q η = 0 := by
      rw [← (hJ_deriv η).deriv]; exact hmax1.deriv_eq_zero
    linarith
  -- Elementary trig bounds on `[-π/3, π/3]`
  have hsin_ge : |η| / 2 ≤ |sin η| := by
    have hpos : ∀ t ∈ Set.Icc (0 : ℝ) (π / 3), t / 2 ≤ sin t := fun t ht => by
      have hm : MonotoneOn (fun x => sin x - x / 2) (Set.Icc 0 (π / 3)) :=
        monotoneOn_of_deriv_nonneg (convex_Icc _ _)
          ((continuous_sin.sub (continuous_id.div_const 2)).continuousOn)
          (fun x _ => ((hasDerivAt_sin x).sub ((hasDerivAt_id' x).div_const 2)).differentiableAt.differentiableWithinAt)
          fun x hx => by
            rw [interior_Icc] at hx
            have hd : HasDerivAt (fun x => sin x - x / 2) (cos x - 1 / 2) x :=
              (hasDerivAt_sin x).sub ((hasDerivAt_id' x).div_const 2)
            rw [hd.deriv]
            have := Real.strictAntiOn_cos.antitoneOn ⟨hx.1.le, by linarith [hx.2, pi_pos]⟩
              ⟨by positivity, by linarith [pi_pos]⟩ hx.2.le
            rw [cos_pi_div_three] at this; linarith
      have h0 := hm ⟨le_rfl, by positivity⟩ ht ht.1
      simp only [sin_zero, zero_div, sub_zero] at h0; linarith
    have habs_sin : |sin η| = sin |η| := by
      rcases le_total 0 η with h | h
      · rw [abs_of_nonneg h, abs_of_nonneg (sin_nonneg_of_nonneg_of_le_pi h (by linarith [abs_of_nonneg h, pi_pos]))]
      · rw [abs_of_nonpos h, sin_neg, abs_of_nonpos (by
          have := sin_nonneg_of_nonneg_of_le_pi (neg_nonneg.2 h) (by linarith [abs_of_nonpos h, pi_pos])
          rw [sin_neg] at this; linarith)]
    rw [habs_sin]
    exact hpos |η| ⟨abs_nonneg η, hη_lt.le⟩
  have hη_bound : |η| ≤ 2 * (ε * κ) / c := by
    have hsin_le : |sin η| ≤ ε * κ / c := by
      rw [le_div_iff₀ hc]
      calc |sin η| * c = |c * sin η| := by rw [abs_mul, abs_of_pos hc, mul_comm]
        _ = |ε * deriv q η| := by rw [hstat]
        _ = ε * |deriv q η| := by rw [abs_mul, abs_of_nonneg hε]
        _ ≤ ε * κ := mul_le_mul_of_nonneg_left (hqb η).2.1 hε
    have h2 : 2 * (ε * κ / c) = 2 * (ε * κ) / c := by ring
    linarith
  -- `|sin x - x| ≤ |x| ^ 2 / 2` and `|cos x - (1 - x^2 / 2)| ≤ |x| ^ 3`
  have hsin_sub : ∀ x : ℝ, |sin x - x| ≤ |x| ^ 2 / 2 := fun x => by
    have hpos : ∀ t : ℝ, 0 ≤ t → |sin t - t| ≤ t ^ 2 / 2 := fun t ht => by
      have h1 : ∀ u : ℝ, 0 ≤ u → 1 - cos u ≤ u := fun u hu => by
        have hm : MonotoneOn (fun s => s - (1 - cos s)) (Set.Ici 0) :=
          monotoneOn_of_deriv_nonneg (convex_Ici 0)
            ((continuous_id.sub (continuous_const.sub continuous_cos)).continuousOn)
            (fun s _ => ((hasDerivAt_id' s).sub ((hasDerivAt_const s 1).sub (hasDerivAt_cos s))).differentiableAt.differentiableWithinAt)
            fun s _ => by
              have hd : HasDerivAt (fun s => s - (1 - cos s)) (1 - sin s) s := by
                convert (hasDerivAt_id' s).sub ((hasDerivAt_const s 1).sub (hasDerivAt_cos s)) using 1; ring
              rw [hd.deriv]; linarith [sin_le_one s]
        have h0 := hm (Set.self_mem_Ici) hu hu
        simp only [cos_zero, sub_self] at h0; linarith
      have hle1 : sin t ≤ t := Real.sin_le ht
      have hge1 : t - sin t ≤ t ^ 2 / 2 := by
        have hm : MonotoneOn (fun s => s ^ 2 / 2 - (s - sin s)) (Set.Ici 0) :=
          monotoneOn_of_deriv_nonneg (convex_Ici 0)
            (((continuous_id.pow 2).div_const 2 |>.sub (continuous_id.sub continuous_sin)).continuousOn)
            (fun s _ => ((((hasDerivAt_pow 2 s).div_const 2).sub
              ((hasDerivAt_id' s).sub (hasDerivAt_sin s)))).differentiableAt.differentiableWithinAt)
            fun s hs => by
              rw [interior_Ici] at hs
              have hd : HasDerivAt (fun s => s ^ 2 / 2 - (s - sin s)) (s - (1 - cos s)) s := by
                convert ((hasDerivAt_pow 2 s).div_const 2).sub ((hasDerivAt_id' s).sub (hasDerivAt_sin s)) using 1
                ring
              rw [hd.deriv]; linarith [h1 s hs.le]
        have h0 := hm Set.self_mem_Ici ht ht
        simp only [zero_pow two_ne_zero, zero_div, sin_zero, sub_self] at h0; linarith
      rw [abs_le]; constructor <;> linarith
    rcases le_total 0 x with h | h
    · rw [abs_of_nonneg h]; exact hpos x h
    · have h' := hpos (-x) (neg_nonneg.2 h)
      rw [sin_neg, neg_sq] at h'
      have heq : -sin x - -x = -(sin x - x) := by ring
      rw [heq, abs_neg] at h'
      rw [abs_of_nonpos h, neg_sq]; exact h'
  have hcos_sub : ∀ x : ℝ, |cos x - (1 - x ^ 2 / 2)| ≤ |x| ^ 3 / 6 := fun x => by
    have hpos : ∀ t : ℝ, 0 ≤ t → |cos t - (1 - t ^ 2 / 2)| ≤ t ^ 3 / 6 := fun t ht => by
      have hge : 1 - t ^ 2 / 2 ≤ cos t := by
        have hm : MonotoneOn (fun s => cos s - (1 - s ^ 2 / 2)) (Set.Ici 0) :=
          monotoneOn_of_deriv_nonneg (convex_Ici 0)
            ((continuous_cos.sub (continuous_const.sub ((continuous_id.pow 2).div_const 2))).continuousOn)
            (fun s _ => ((hasDerivAt_cos s).sub ((hasDerivAt_const s 1).sub
              ((hasDerivAt_pow 2 s).div_const 2))).differentiableAt.differentiableWithinAt)
            fun s hs => by
              rw [interior_Ici] at hs
              have hd : HasDerivAt (fun s => cos s - (1 - s ^ 2 / 2)) (s - sin s) s := by
                convert (hasDerivAt_cos s).sub ((hasDerivAt_const s 1).sub ((hasDerivAt_pow 2 s).div_const 2)) using 1
                ring
              rw [hd.deriv]; linarith [Real.sin_le hs.le]
        have h0 := hm Set.self_mem_Ici ht ht
        simp only [cos_zero, zero_pow two_ne_zero, zero_div, sub_zero, sub_self] at h0; linarith
      have hle : cos t - (1 - t ^ 2 / 2) ≤ t ^ 3 / 6 := by
        have hm : MonotoneOn (fun s => s ^ 3 / 6 - (cos s - (1 - s ^ 2 / 2))) (Set.Ici 0) :=
          monotoneOn_of_deriv_nonneg (convex_Ici 0)
            ((((continuous_id.pow 3).div_const 6).sub
              (continuous_cos.sub (continuous_const.sub ((continuous_id.pow 2).div_const 2)))).continuousOn)
            (fun s _ => (((hasDerivAt_pow 3 s).div_const 6).sub ((hasDerivAt_cos s).sub
              ((hasDerivAt_const s 1).sub ((hasDerivAt_pow 2 s).div_const 2)))).differentiableAt.differentiableWithinAt)
            fun s hs => by
              rw [interior_Ici] at hs
              have hd : HasDerivAt (fun s => s ^ 3 / 6 - (cos s - (1 - s ^ 2 / 2))) (s ^ 2 / 2 - (s - sin s)) s := by
                convert ((hasDerivAt_pow 3 s).div_const 6).sub ((hasDerivAt_cos s).sub
                  ((hasDerivAt_const s 1).sub ((hasDerivAt_pow 2 s).div_const 2))) using 1
                ring
              rw [hd.deriv]
              have hs1 := (abs_le.1 (hsin_sub s)).1
              rw [abs_of_nonneg hs.le] at hs1; linarith
        have h0 := hm Set.self_mem_Ici ht ht
        simp only [zero_pow (by norm_num : 3 ≠ 0), zero_pow two_ne_zero, zero_div, cos_zero, sub_zero, sub_self] at h0
        linarith
      rw [abs_of_nonneg (by linarith)]; exact hle
    rcases le_total 0 x with h | h
    · rw [abs_of_nonneg h]; exact hpos x h
    · have h' := hpos (-x) (neg_nonneg.2 h)
      rw [cos_neg, neg_sq] at h'
      rwa [abs_of_nonpos h]
  -- Bound `|deriv q η - deriv q 0| ≤ κ * |η|` and `|q η - (q 0 + deriv q 0 * η)| ≤ κ * |η|^2 / 2`
  have hq'_sub : ∀ x : ℝ, |deriv q x - deriv q 0| ≤ κ * |x| := fun x => by
    have hftc : deriv q x - deriv q 0 = ∫ t in (0 : ℝ)..x, deriv (deriv q) t :=
      (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => (hq'_diff t).hasDerivAt)
        (hq''_cont.intervalIntegrable 0 x)).symm
    rw [hftc]
    rcases le_total 0 x with h | h
    · rw [abs_of_nonneg h]
      calc |∫ t in (0 : ℝ)..x, deriv (deriv q) t|
          ≤ ∫ t in (0 : ℝ)..x, |deriv (deriv q) t| := intervalIntegral.abs_integral_le_integral_abs h
        _ ≤ ∫ _t in (0 : ℝ)..x, κ := intervalIntegral.integral_mono_on h
            (hq''_cont.abs.intervalIntegrable 0 x)
            intervalIntegrable_const (fun t _ => (hqb t).2.2)
        _ = κ * x := by rw [intervalIntegral.integral_const]; simp [mul_comm]
    · rw [intervalIntegral.integral_symm, abs_neg, abs_of_nonpos h]
      calc |∫ t in x..(0 : ℝ), deriv (deriv q) t|
          ≤ ∫ t in x..(0 : ℝ), |deriv (deriv q) t| := intervalIntegral.abs_integral_le_integral_abs h
        _ ≤ ∫ _t in x..(0 : ℝ), κ := intervalIntegral.integral_mono_on h
            (hq''_cont.abs.intervalIntegrable x 0)
            intervalIntegrable_const (fun t _ => (hqb t).2.2)
        _ = κ * (-x) := by rw [intervalIntegral.integral_const]; simp [mul_comm]
  have hq_sub : |q η - (q 0 + deriv q 0 * η)| ≤ κ * |η| ^ 2 / 2 := by
    have hftc : q η - (q 0 + deriv q 0 * η) = ∫ t in (0 : ℝ)..η, (deriv q t - deriv q 0) := by
      have h1 : q η - q 0 = ∫ t in (0 : ℝ)..η, deriv q t :=
        (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => (hq_diff t).hasDerivAt)
          (hq'_diff.continuous.intervalIntegrable 0 η)).symm
      rw [intervalIntegral.integral_sub (hq'_diff.continuous.intervalIntegrable 0 η) intervalIntegrable_const,
        intervalIntegral.integral_const, ← h1]
      simp; ring
    rw [hftc]
    rcases le_total 0 η with h | h
    · rw [abs_of_nonneg h]
      calc |∫ t in (0 : ℝ)..η, (deriv q t - deriv q 0)|
          ≤ ∫ t in (0 : ℝ)..η, |deriv q t - deriv q 0| := intervalIntegral.abs_integral_le_integral_abs h
        _ ≤ ∫ t in (0 : ℝ)..η, κ * t := intervalIntegral.integral_mono_on h
            ((hq'_diff.continuous.sub continuous_const).abs.intervalIntegrable 0 η)
            ((continuous_const.mul continuous_id).intervalIntegrable 0 η)
            (fun t ht => by have := hq'_sub t; rwa [abs_of_nonneg ht.1] at this)
        _ = κ * η ^ 2 / 2 := by
            rw [intervalIntegral.integral_const_mul, integral_id]; ring
    · rw [intervalIntegral.integral_symm, abs_neg, abs_of_nonpos h]
      calc |∫ t in η..(0 : ℝ), (deriv q t - deriv q 0)|
          ≤ ∫ t in η..(0 : ℝ), |deriv q t - deriv q 0| := intervalIntegral.abs_integral_le_integral_abs h
        _ ≤ ∫ t in η..(0 : ℝ), κ * (-t) := intervalIntegral.integral_mono_on h
            ((hq'_diff.continuous.sub continuous_const).abs.intervalIntegrable η 0)
            ((continuous_const.mul continuous_neg).intervalIntegrable η 0)
            (fun t ht => by have := hq'_sub t; rwa [abs_of_nonpos ht.2] at this)
        _ = κ * (-η) ^ 2 / 2 := by
            rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_neg, integral_id]; ring
  -- Bound `|η - ε * deriv q 0 / c| ≤ (4 / c^2) * (ε * κ)^2`
  have hη_exp : |η - ε * deriv q 0 / c| ≤ 4 / c ^ 2 * (ε * κ) ^ 2 := by
    have halg : η - ε * deriv q 0 / c = (η - sin η) + ε / c * (deriv q η - deriv q 0) := by
      have h1 : sin η = ε * deriv q η / c := by rw [eq_div_iff hc.ne', mul_comm]; exact hstat
      rw [h1]; field_simp [hc.ne']; ring
    rw [halg]
    have h1 : |η - sin η| ≤ |η| ^ 2 / 2 := by rw [abs_sub_comm]; exact hsin_sub η
    have h2 : |η| ^ 2 ≤ (2 * (ε * κ) / c) ^ 2 := pow_le_pow_left₀ (abs_nonneg η) hη_bound 2
    have h3 : |ε / c * (deriv q η - deriv q 0)| ≤ 2 / c ^ 2 * (ε * κ) ^ 2 := by
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ ε / c)]
      calc ε / c * |deriv q η - deriv q 0| ≤ ε / c * (κ * |η|) :=
            mul_le_mul_of_nonneg_left (hq'_sub η) (by positivity)
        _ ≤ ε / c * (κ * (2 * (ε * κ) / c)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hη_bound hκ) (by positivity)
        _ = 2 / c ^ 2 * (ε * κ) ^ 2 := by ring
    have h4 : (2 * (ε * κ) / c) ^ 2 / 2 = 2 / c ^ 2 * (ε * κ) ^ 2 := by ring
    calc |(η - sin η) + ε / c * (deriv q η - deriv q 0)|
        ≤ |η - sin η| + |ε / c * (deriv q η - deriv q 0)| := abs_add_le _ _
      _ ≤ 2 / c ^ 2 * (ε * κ) ^ 2 + 2 / c ^ 2 * (ε * κ) ^ 2 := by linarith
      _ = 4 / c ^ 2 * (ε * κ) ^ 2 := by ring
  -- Bound `|J η - (c + ε q 0 + ε^2 q'(0)^2 / (2 c))| ≤ (12 / c^2) * (ε * κ)^3`
  have hval_exp : |J η - (c + ε * q 0 + ε ^ 2 * deriv q 0 ^ 2 / (2 * c))| ≤ 12 / c ^ 2 * (ε * κ) ^ 3 := by
    have halg : J η - (c + ε * q 0 + ε ^ 2 * deriv q 0 ^ 2 / (2 * c)) =
        c * (cos η - (1 - η ^ 2 / 2)) + ε * (q η - (q 0 + deriv q 0 * η)) -
          c / 2 * (η - ε * deriv q 0 / c) ^ 2 := by
      simp only [J]; field_simp [hc.ne']; ring
    rw [halg]
    have h1 : |c * (cos η - (1 - η ^ 2 / 2))| ≤ 4 / (3 * c ^ 2) * (ε * κ) ^ 3 := by
      rw [abs_mul, abs_of_pos hc]
      have hη3 : |η| ^ 3 ≤ (2 * (ε * κ) / c) ^ 3 := pow_le_pow_left₀ (abs_nonneg η) hη_bound 3
      calc c * |cos η - (1 - η ^ 2 / 2)| ≤ c * (|η| ^ 3 / 6) :=
            mul_le_mul_of_nonneg_left (hcos_sub η) hc.le
        _ ≤ c * ((2 * (ε * κ) / c) ^ 3 / 6) := by gcongr
        _ = 4 / (3 * c ^ 2) * (ε * κ) ^ 3 := by field_simp [hc.ne']; ring
    have h2 : |ε * (q η - (q 0 + deriv q 0 * η))| ≤ 2 / c ^ 2 * (ε * κ) ^ 3 := by
      rw [abs_mul, abs_of_nonneg hε]
      have hη2 : |η| ^ 2 ≤ (2 * (ε * κ) / c) ^ 2 := pow_le_pow_left₀ (abs_nonneg η) hη_bound 2
      calc ε * |q η - (q 0 + deriv q 0 * η)| ≤ ε * (κ * |η| ^ 2 / 2) :=
            mul_le_mul_of_nonneg_left hq_sub hε
        _ ≤ ε * (κ * (2 * (ε * κ) / c) ^ 2 / 2) := by gcongr
        _ = 2 / c ^ 2 * (ε * κ) ^ 3 := by ring
    have h3 : |c / 2 * (η - ε * deriv q 0 / c) ^ 2| ≤ 8 / (5 * c ^ 2) * (ε * κ) ^ 3 := by
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ c / 2), abs_pow]
      have hsq : |η - ε * deriv q 0 / c| ^ 2 ≤ (4 / c ^ 2 * (ε * κ) ^ 2) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) hη_exp 2
      have h4 : (ε * κ) ^ 4 ≤ (c / 5) * (ε * κ) ^ 3 := by
        have : (ε * κ) ^ 4 = (ε * κ) * (ε * κ) ^ 3 := by ring
        rw [this]; exact mul_le_mul_of_nonneg_right hεκ (by positivity)
      calc c / 2 * |η - ε * deriv q 0 / c| ^ 2
          ≤ c / 2 * (4 / c ^ 2 * (ε * κ) ^ 2) ^ 2 := mul_le_mul_of_nonneg_left hsq (by positivity)
        _ = 8 / c ^ 3 * (ε * κ) ^ 4 := by field_simp [hc.ne']; ring
        _ ≤ 8 / c ^ 3 * ((c / 5) * (ε * κ) ^ 3) := mul_le_mul_of_nonneg_left h4 (by positivity)
        _ = 8 / (5 * c ^ 2) * (ε * κ) ^ 3 := by field_simp [hc.ne']
    have htri : |c * (cos η - (1 - η ^ 2 / 2)) + ε * (q η - (q 0 + deriv q 0 * η)) -
          c / 2 * (η - ε * deriv q 0 / c) ^ 2| ≤
        |c * (cos η - (1 - η ^ 2 / 2))| + |ε * (q η - (q 0 + deriv q 0 * η))| +
          |c / 2 * (η - ε * deriv q 0 / c) ^ 2| := by
      linarith [abs_sub (c * (cos η - (1 - η ^ 2 / 2)) + ε * (q η - (q 0 + deriv q 0 * η)))
          (c / 2 * (η - ε * deriv q 0 / c) ^ 2),
        abs_add_le (c * (cos η - (1 - η ^ 2 / 2))) (ε * (q η - (q 0 + deriv q 0 * η)))]
    have hcoef : (4 / (3 * c ^ 2) + 2 / c ^ 2 + 8 / (5 * c ^ 2)) * (ε * κ) ^ 3 ≤ 12 / c ^ 2 * (ε * κ) ^ 3 := by
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      have hc2 : 0 < c ^ 2 := sq_pos_of_pos hc
      have : 4 / (3 * c ^ 2) + 2 / c ^ 2 + 8 / (5 * c ^ 2) = (74 / 15) / c ^ 2 := by field_simp; ring
      rw [this, div_le_div_iff_of_pos_right hc2]; norm_num
    linarith
  refine ⟨by rwa [hsup_eq], η, hη_lt, hsup_eq.symm, huniq, ?_⟩
  refine hη_exp.trans ?_
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  exact div_le_div_of_nonneg_right (by norm_num) (sq_nonneg c)

section CounterProof

lemma hasDerivAt_zc_comp (a b m c x : ℝ) :
    HasDerivAt (fun η => zc a b (m * η + c)) (m * zc b (-a) (m * x + c)) x := by
  have h1 : HasDerivAt (fun η : ℝ => m * η + c) m x := by
    simpa using ((hasDerivAt_id x).const_mul m).add_const c
  have h2 : HasDerivAt (zc a b) (zc b (-a) (m * x + c)) (m * x + c) := by
    have := ((hasDerivAt_cos (m * x + c)).const_mul a).add ((hasDerivAt_sin (m * x + c)).const_mul b)
    convert this using 1
    · funext z; simp only [zc]; rfl
    · simp only [zc]; ring
  have := h2.comp x h1
  rw [mul_comm] at this
  exact this

lemma abs_zc_le (a b x : ℝ) : |zc a b x| ≤ |a| + |b| := by
  unfold zc
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_) <;> rw [abs_mul]
  · exact mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)
  · exact mul_le_of_le_one_right (abs_nonneg _) (abs_sin_le_one _)

lemma contDiff_zc_comp (a b m c : ℝ) : ContDiff ℝ 2 (fun η => zc a b (m * η + c)) := by
  unfold zc; fun_prop

/-- Sum of the absolute values of the six coefficients. -/
def Ksum (y : Fin 6 → ℝ) : ℝ := ∑ i, |y i|

lemma Ksum_eq (y : Fin 6 → ℝ) : Ksum y = |y 0| + |y 1| + |y 2| + |y 3| + |y 4| + |y 5| := by
  simp [Ksum, Fin.sum_univ_six]

lemma Ksum_nonneg (y : Fin 6 → ℝ) : 0 ≤ Ksum y := sum_nonneg fun _ _ => abs_nonneg _

/-- `q_φ(η) = ρ_t(η − φ, φ)`, the inner objective in the variable `η = θ + φ`. -/
def qin (t : ℝ) (y : Fin 6 → ℝ) (φ η : ℝ) : ℝ :=
  √t * zc (y 0) (y 1) ((-1) * η + 2 * φ) + √(1 - t) * (zc (y 2) (y 3) φ + zc (y 4) (y 5) (1 * η + -φ))
def qin1 (t : ℝ) (y : Fin 6 → ℝ) (φ η : ℝ) : ℝ :=
  √t * ((-1) * zc (y 1) (-y 0) ((-1) * η + 2 * φ)) + √(1 - t) * (1 * zc (y 5) (-y 4) (1 * η + -φ))
def qin2 (t : ℝ) (y : Fin 6 → ℝ) (φ η : ℝ) : ℝ :=
  √t * ((-1) * ((-1) * zc (-y 0) (-y 1) ((-1) * η + 2 * φ))) + √(1 - t) * (1 * (1 * zc (-y 4) (-y 5) (1 * η + -φ)))

lemma rhoT_eq_qin (t : ℝ) (y : Fin 6 → ℝ) (θ φ : ℝ) : rhoT t y θ φ = qin t y φ (θ + φ) := by
  simp only [rhoT, qin]
  rw [show (-1) * (θ + φ) + 2 * φ = φ - θ by ring, show 1 * (θ + φ) + -φ = θ by ring]

lemma hasDerivAt_qin (t : ℝ) (y : Fin 6 → ℝ) (φ η : ℝ) : HasDerivAt (qin t y φ) (qin1 t y φ η) η := by
  have h1 := (hasDerivAt_zc_comp (y 0) (y 1) (-1) (2 * φ) η).const_mul √t
  have h2 := ((hasDerivAt_zc_comp (y 4) (y 5) 1 (-φ) η).const_add (zc (y 2) (y 3) φ)).const_mul √(1 - t)
  unfold qin qin1
  exact h1.add h2

lemma hasDerivAt_qin1 (t : ℝ) (y : Fin 6 → ℝ) (φ η : ℝ) : HasDerivAt (qin1 t y φ) (qin2 t y φ η) η := by
  have h1 := ((hasDerivAt_zc_comp (y 1) (-y 0) (-1) (2 * φ) η).const_mul (-1)).const_mul √t
  have h2 := ((hasDerivAt_zc_comp (y 5) (-y 4) 1 (-φ) η).const_mul 1).const_mul √(1 - t)
  unfold qin1 qin2
  exact h1.add h2


lemma zc_add_two_pi (a b x : ℝ) : zc a b (x + 2 * π) = zc a b x := by simp [zc]
lemma zc_sub_two_pi (a b x : ℝ) : zc a b (x - 2 * π) = zc a b x := by simp [zc]

lemma abs_su_le {s u A B : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    |s * A + u * B| ≤ |A| + |B| := by
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_) <;> rw [abs_mul]
  · rw [abs_of_nonneg hs0]; exact mul_le_of_le_one_left (abs_nonneg _) hs1
  · rw [abs_of_nonneg hu0]; exact mul_le_of_le_one_left (abs_nonneg _) hu1

lemma sqrt_t_bounds {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ √t ∧ √t ≤ 1 ∧ 0 ≤ √(1 - t) ∧ √(1 - t) ≤ 1 := by
  refine ⟨sqrt_nonneg _, sqrt_le_one.2 ht.2, sqrt_nonneg _, sqrt_le_one.2 (by linarith [ht.1])⟩

lemma qin_bounds {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (y : Fin 6 → ℝ) (φ η : ℝ) :
    |qin t y φ η| ≤ Ksum y ∧ |qin1 t y φ η| ≤ Ksum y ∧ |qin2 t y φ η| ≤ Ksum y := by
  obtain ⟨h1, h2, h3, h4⟩ := sqrt_t_bounds ht
  have z := abs_zc_le
  have k := Ksum_eq y
  have a5 := abs_nonneg (y 5); have a4 := abs_nonneg (y 4); have a3 := abs_nonneg (y 3)
  have a2 := abs_nonneg (y 2); have a1 := abs_nonneg (y 1); have a0 := abs_nonneg (y 0)
  refine ⟨?_, ?_, ?_⟩
  · refine (abs_su_le h1 h2 h3 h4).trans ?_
    have := abs_add_le (zc (y 2) (y 3) φ) (zc (y 4) (y 5) (1 * η + -φ))
    linarith [z (y 0) (y 1) ((-1) * η + 2 * φ), z (y 2) (y 3) φ, z (y 4) (y 5) (1 * η + -φ)]
  · refine (abs_su_le h1 h2 h3 h4).trans ?_
    simp only [abs_mul, abs_neg, abs_one, one_mul]
    linarith [z (y 1) (-y 0) (-1 * η + 2 * φ), z (y 5) (-y 4) (η + -φ), abs_neg (y 0), abs_neg (y 4)]
  · refine (abs_su_le h1 h2 h3 h4).trans ?_
    simp only [abs_mul, abs_neg, abs_one, one_mul]
    linarith [z (-y 0) (-y 1) (-1 * η + 2 * φ), z (-y 4) (-y 5) (η + -φ), abs_neg (y 0), abs_neg (y 4),
      abs_neg (y 1), abs_neg (y 5)]

lemma qin_contDiff (t : ℝ) (y : Fin 6 → ℝ) (φ : ℝ) : ContDiff ℝ 2 (qin t y φ) := by
  unfold qin zc; fun_prop

lemma qin_periodic (t : ℝ) (y : Fin 6 → ℝ) (φ : ℝ) : Function.Periodic (qin t y φ) (2 * π) := fun η => by
  simp only [qin]
  rw [show (-1) * (η + 2 * π) + 2 * φ = ((-1) * η + 2 * φ) - 2 * π by ring,
    show 1 * (η + 2 * π) + -φ = (1 * η + -φ) + 2 * π by ring, zc_sub_two_pi, zc_add_two_pi]

lemma deriv_qin (t : ℝ) (y : Fin 6 → ℝ) (φ : ℝ) : deriv (qin t y φ) = qin1 t y φ :=
  funext fun η => (hasDerivAt_qin t y φ η).deriv
lemma deriv_qin1 (t : ℝ) (y : Fin 6 → ℝ) (φ : ℝ) : deriv (qin1 t y φ) = qin2 t y φ :=
  funext fun η => (hasDerivAt_qin1 t y φ η).deriv

/-- `sup_x (f x + c) = sup_x f x + c` for a bounded `f`. -/
lemma ciSup_add_const' {ι : Type*} [Nonempty ι] {f : ι → ℝ} {B : ℝ} (hb : ∀ x, |f x| ≤ B) (c : ℝ) :
    (⨆ x, (f x + c)) = (⨆ x, f x) + c := by
  have := iInf_iSup_add_const (α := ι) (β := Unit) (F := fun x _ => f x) (fun x _ => hb x) c
  simpa using this

/-- **Inner maximisation** (Step 3, in sup norm). -/
lemma inner_step {c₁ : ℝ} (hc₁ : 0 < c₁) :
    ∃ ε₀ > 0, ∃ C, ∀ (t : ℝ), t ∈ Set.Icc (0 : ℝ) 1 → ∀ (y : Fin 6 → ℝ) (ε : ℝ), 0 ≤ ε → ε * Ksum y ≤ ε₀ → ∀ φ : ℝ,
      |(⨆ η : ℝ, (c₁ * cos η + ε * qin t y φ η)) -
        (c₁ + ε * qin t y φ 0 + ε ^ 2 * qin1 t y φ 0 ^ 2 / (2 * c₁))| ≤ C * (ε * Ksum y) ^ 3 := by
  obtain ⟨ε₀, hε₀, C, hC⟩ := max_cos_pert hc₁
  refine ⟨ε₀, hε₀, C, fun t ht y ε hε hεK φ => ?_⟩
  have h := (hC (qin t y φ) (Ksum y) ε (qin_contDiff t y φ) (qin_periodic t y φ) (Ksum_nonneg y)
    (fun x => by rw [deriv_qin, deriv_qin1]; exact qin_bounds ht y φ x) hε hεK).1
  rwa [deriv_qin] at h

/-- The inner value in the variable `η = θ + φ`. -/
lemma inner_shift (c₁ c₂ ε t : ℝ) (y : Fin 6 → ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) (φ : ℝ) :
    (⨆ θ : ℝ, (c₁ * cos (θ + φ) - c₂ * cos φ + ε * rhoT t y θ φ)) =
      (⨆ η : ℝ, (c₁ * cos η + ε * qin t y φ η)) - c₂ * cos φ := by
  have hb : ∀ η, |c₁ * cos η + ε * qin t y φ η| ≤ |c₁| + |ε| * Ksum y := fun η => by
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)
    · rw [abs_mul]; exact mul_le_mul_of_nonneg_left (qin_bounds ht y φ η).1 (abs_nonneg _)
  have e1 : ∀ θ, c₁ * cos (θ + φ) - c₂ * cos φ + ε * rhoT t y θ φ =
      (c₁ * cos (θ + φ) + ε * qin t y φ (θ + φ)) + -(c₂ * cos φ) := fun θ => by
    rw [rhoT_eq_qin]; ring
  have e2 : (⨆ θ : ℝ, (c₁ * cos (θ + φ) - c₂ * cos φ + ε * rhoT t y θ φ)) =
      ⨆ θ : ℝ, ((c₁ * cos (θ + φ) + ε * qin t y φ (θ + φ)) + -(c₂ * cos φ)) := by
    simp only [e1]
  have e3 : (⨆ θ : ℝ, (c₁ * cos (θ + φ) + ε * qin t y φ (θ + φ))) = ⨆ η : ℝ, (c₁ * cos η + ε * qin t y φ η) :=
    (Equiv.addRight φ).iSup_comp (g := fun η => c₁ * cos η + ε * qin t y φ η)
  have e4 := ciSup_add_const' (ι := ℝ) (f := fun θ => c₁ * cos (θ + φ) + ε * qin t y φ (θ + φ))
    (fun θ => hb (θ + φ)) (-(c₂ * cos φ))
  rw [e2, e4, e3, sub_eq_add_neg]


section Outer
variable (t : ℝ) (y : Fin 6 → ℝ)

/-- `ρ̃(φ) = ρ_t(−φ, φ)` and its derivatives. -/
def rt (φ : ℝ) : ℝ := √t * zc (y 0) (y 1) (2 * φ + 0) + √(1 - t) * (zc (y 2) (y 3) (1 * φ + 0) + zc (y 4) (y 5) ((-1) * φ + 0))
def rt1 (φ : ℝ) : ℝ := √t * (2 * zc (y 1) (-y 0) (2 * φ + 0)) +
  √(1 - t) * (1 * zc (y 3) (-y 2) (1 * φ + 0) + (-1) * zc (y 5) (-y 4) ((-1) * φ + 0))
def rt2 (φ : ℝ) : ℝ := √t * (2 * (2 * zc (-y 0) (-y 1) (2 * φ + 0))) +
  √(1 - t) * (1 * (1 * zc (-y 2) (-y 3) (1 * φ + 0)) + (-1) * ((-1) * zc (-y 4) (-y 5) ((-1) * φ + 0)))
/-- `w(φ) = ∂_θ ρ_t(−φ, φ)` and its derivatives. -/
def wf (φ : ℝ) : ℝ := √t * ((-1) * zc (y 1) (-y 0) (2 * φ + 0)) + √(1 - t) * (1 * zc (y 5) (-y 4) ((-1) * φ + 0))
def wf1 (φ : ℝ) : ℝ := √t * ((-1) * (2 * zc (-y 0) (-y 1) (2 * φ + 0))) +
  √(1 - t) * (1 * ((-1) * zc (-y 4) (-y 5) ((-1) * φ + 0)))
def wf2 (φ : ℝ) : ℝ := √t * ((-1) * (2 * (2 * zc (-y 1) (-(-y 0)) (2 * φ + 0)))) +
  √(1 - t) * (1 * ((-1) * ((-1) * zc (-y 5) (-(-y 4)) ((-1) * φ + 0))))

lemma hasDerivAt_rt (φ : ℝ) : HasDerivAt (rt t y) (rt1 t y φ) φ := by
  have h1 := (hasDerivAt_zc_comp (y 0) (y 1) 2 0 φ).const_mul √t
  have h2 := ((hasDerivAt_zc_comp (y 2) (y 3) 1 0 φ).add (hasDerivAt_zc_comp (y 4) (y 5) (-1) 0 φ)).const_mul √(1 - t)
  unfold rt rt1; exact h1.add h2
lemma hasDerivAt_rt1 (φ : ℝ) : HasDerivAt (rt1 t y) (rt2 t y φ) φ := by
  have h1 := ((hasDerivAt_zc_comp (y 1) (-y 0) 2 0 φ).const_mul 2).const_mul √t
  have h2 := (((hasDerivAt_zc_comp (y 3) (-y 2) 1 0 φ).const_mul 1).add
    ((hasDerivAt_zc_comp (y 5) (-y 4) (-1) 0 φ).const_mul (-1))).const_mul √(1 - t)
  unfold rt1 rt2; exact h1.add h2
lemma hasDerivAt_wf (φ : ℝ) : HasDerivAt (wf t y) (wf1 t y φ) φ := by
  have h1 := ((hasDerivAt_zc_comp (y 1) (-y 0) 2 0 φ).const_mul (-1)).const_mul √t
  have h2 := ((hasDerivAt_zc_comp (y 5) (-y 4) (-1) 0 φ).const_mul 1).const_mul √(1 - t)
  unfold wf wf1; exact h1.add h2
lemma hasDerivAt_wf1 (φ : ℝ) : HasDerivAt (wf1 t y) (wf2 t y φ) φ := by
  have h1 := (((hasDerivAt_zc_comp (-y 0) (-y 1) 2 0 φ).const_mul 2).const_mul (-1)).const_mul √t
  have h2 := (((hasDerivAt_zc_comp (-y 4) (-y 5) (-1) 0 φ).const_mul (-1)).const_mul 1).const_mul √(1 - t)
  unfold wf1 wf2; exact h1.add h2

lemma qin_zero (φ : ℝ) : qin t y φ 0 = rt t y φ := by
  simp only [qin, rt, one_mul, add_zero, mul_zero, zero_add, neg_one_mul]
lemma qin1_zero (φ : ℝ) : qin1 t y φ 0 = wf t y φ := by
  simp only [qin1, wf, one_mul, add_zero, mul_zero, zero_add, neg_one_mul]

lemma rtw_bounds {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (y : Fin 6 → ℝ) (φ : ℝ) :
    |rt t y φ| ≤ 4 * Ksum y ∧ |rt1 t y φ| ≤ 4 * Ksum y ∧ |rt2 t y φ| ≤ 4 * Ksum y ∧
    |wf t y φ| ≤ 4 * Ksum y ∧ |wf1 t y φ| ≤ 4 * Ksum y ∧ |wf2 t y φ| ≤ 4 * Ksum y := by
  obtain ⟨h1, h2, h3, h4⟩ := sqrt_t_bounds ht
  have z := abs_zc_le
  have k := Ksum_eq y
  have a5 := abs_nonneg (y 5); have a4 := abs_nonneg (y 4); have a3 := abs_nonneg (y 3)
  have a2 := abs_nonneg (y 2); have a1 := abs_nonneg (y 1); have a0 := abs_nonneg (y 0)
  have b0 : |zc (y 0) (y 1) (2 * φ + 0)| ≤ |y 0| + |y 1| := z _ _ _
  have b1 : |zc (y 2) (y 3) (1 * φ + 0)| ≤ |y 2| + |y 3| := z _ _ _
  have b2 : |zc (y 4) (y 5) (-1 * φ + 0)| ≤ |y 4| + |y 5| := z _ _ _
  have c0 : |zc (y 1) (-y 0) (2 * φ + 0)| ≤ |y 0| + |y 1| := by linarith [z (y 1) (-y 0) (2 * φ + 0), abs_neg (y 0)]
  have c1 : |zc (y 3) (-y 2) (1 * φ + 0)| ≤ |y 2| + |y 3| := by linarith [z (y 3) (-y 2) (1 * φ + 0), abs_neg (y 2)]
  have c2 : |zc (y 5) (-y 4) (-1 * φ + 0)| ≤ |y 4| + |y 5| := by linarith [z (y 5) (-y 4) (-1 * φ + 0), abs_neg (y 4)]
  have d0 : |zc (-y 0) (-y 1) (2 * φ + 0)| ≤ |y 0| + |y 1| := by
    linarith [z (-y 0) (-y 1) (2 * φ + 0), abs_neg (y 0), abs_neg (y 1)]
  have d1 : |zc (-y 2) (-y 3) (1 * φ + 0)| ≤ |y 2| + |y 3| := by
    linarith [z (-y 2) (-y 3) (1 * φ + 0), abs_neg (y 2), abs_neg (y 3)]
  have d2 : |zc (-y 4) (-y 5) (-1 * φ + 0)| ≤ |y 4| + |y 5| := by
    linarith [z (-y 4) (-y 5) (-1 * φ + 0), abs_neg (y 4), abs_neg (y 5)]
  have e0 : |zc (-y 1) (-(-y 0)) (2 * φ + 0)| ≤ |y 0| + |y 1| := by
    linarith [z (-y 1) (-(-y 0)) (2 * φ + 0), abs_neg (y 1), abs_neg (-y 0), abs_neg (y 0)]
  have e2 : |zc (-y 5) (-(-y 4)) (-1 * φ + 0)| ≤ |y 4| + |y 5| := by
    linarith [z (-y 5) (-(-y 4)) (-1 * φ + 0), abs_neg (y 5), abs_neg (-y 4), abs_neg (y 4)]
  obtain ⟨b0l, b0u⟩ := abs_le.1 b0; obtain ⟨b1l, b1u⟩ := abs_le.1 b1; obtain ⟨b2l, b2u⟩ := abs_le.1 b2
  obtain ⟨c0l, c0u⟩ := abs_le.1 c0; obtain ⟨c1l, c1u⟩ := abs_le.1 c1; obtain ⟨c2l, c2u⟩ := abs_le.1 c2
  obtain ⟨d0l, d0u⟩ := abs_le.1 d0; obtain ⟨d1l, d1u⟩ := abs_le.1 d1; obtain ⟨d2l, d2u⟩ := abs_le.1 d2
  obtain ⟨e0l, e0u⟩ := abs_le.1 e0; obtain ⟨e2l, e2u⟩ := abs_le.1 e2
  have fin : ∀ {A B : ℝ} (α β : ℝ), |A| ≤ α → |B| ≤ β → α + β ≤ 4 * Ksum y → |√t * A + √(1 - t) * B| ≤ 4 * Ksum y :=
    fun α β hA hB h => (abs_su_le h1 h2 h3 h4).trans (by linarith)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact fin (|y 0| + |y 1|) (|y 2| + |y 3| + |y 4| + |y 5|) b0 (abs_le.2 ⟨by linarith, by linarith⟩)
      (by linarith)
  · exact fin (2 * (|y 0| + |y 1|)) (|y 2| + |y 3| + |y 4| + |y 5|) (abs_le.2 ⟨by linarith, by linarith⟩)
      (abs_le.2 ⟨by linarith, by linarith⟩) (by linarith)
  · exact fin (4 * (|y 0| + |y 1|)) (|y 2| + |y 3| + |y 4| + |y 5|) (abs_le.2 ⟨by linarith, by linarith⟩)
      (abs_le.2 ⟨by linarith, by linarith⟩) (by linarith)
  · exact fin (|y 0| + |y 1|) (|y 4| + |y 5|) (abs_le.2 ⟨by linarith, by linarith⟩)
      (abs_le.2 ⟨by linarith, by linarith⟩) (by linarith)
  · exact fin (2 * (|y 0| + |y 1|)) (|y 4| + |y 5|) (abs_le.2 ⟨by linarith, by linarith⟩)
      (abs_le.2 ⟨by linarith, by linarith⟩) (by linarith)
  · exact fin (4 * (|y 0| + |y 1|)) (|y 4| + |y 5|) (abs_le.2 ⟨by linarith, by linarith⟩)
      (abs_le.2 ⟨by linarith, by linarith⟩) (by linarith)

end Outer


section Q
variable (c₁ ε t : ℝ) (y : Fin 6 → ℝ)

/-- The outer objective `Q = ρ̃ + (ε/2c₁) w²` and its derivatives. -/
def Qf (φ : ℝ) : ℝ := rt t y φ + ε / (2 * c₁) * (wf t y φ * wf t y φ)
def Qf1 (φ : ℝ) : ℝ := rt1 t y φ + ε / (2 * c₁) * (wf1 t y φ * wf t y φ + wf t y φ * wf1 t y φ)
def Qf2 (φ : ℝ) : ℝ := rt2 t y φ + ε / (2 * c₁) *
  ((wf2 t y φ * wf t y φ + wf1 t y φ * wf1 t y φ) + (wf1 t y φ * wf1 t y φ + wf t y φ * wf2 t y φ))

lemma hasDerivAt_Qf (φ : ℝ) : HasDerivAt (Qf c₁ ε t y) (Qf1 c₁ ε t y φ) φ := by
  unfold Qf Qf1
  exact (hasDerivAt_rt t y φ).add (((hasDerivAt_wf t y φ).mul (hasDerivAt_wf t y φ)).const_mul _)
lemma hasDerivAt_Qf1 (φ : ℝ) : HasDerivAt (Qf1 c₁ ε t y) (Qf2 c₁ ε t y φ) φ := by
  unfold Qf1 Qf2
  exact (hasDerivAt_rt1 t y φ).add ((((hasDerivAt_wf1 t y φ).mul (hasDerivAt_wf t y φ)).add
    ((hasDerivAt_wf t y φ).mul (hasDerivAt_wf1 t y φ))).const_mul _)

lemma rt_periodic : Function.Periodic (rt t y) (2 * π) := fun φ => by
  simp only [rt]
  rw [show 2 * (φ + 2 * π) + 0 = ((2 * φ + 0) + 2 * π) + 2 * π by ring,
    show 1 * (φ + 2 * π) + 0 = (1 * φ + 0) + 2 * π by ring,
    show -1 * (φ + 2 * π) + 0 = (-1 * φ + 0) - 2 * π by ring, zc_add_two_pi, zc_add_two_pi, zc_add_two_pi,
    zc_sub_two_pi]
lemma wf_periodic : Function.Periodic (wf t y) (2 * π) := fun φ => by
  simp only [wf]
  rw [show 2 * (φ + 2 * π) + 0 = ((2 * φ + 0) + 2 * π) + 2 * π by ring,
    show -1 * (φ + 2 * π) + 0 = (-1 * φ + 0) - 2 * π by ring, zc_add_two_pi, zc_add_two_pi, zc_sub_two_pi]
lemma Qf_periodic : Function.Periodic (Qf c₁ ε t y) (2 * π) := fun φ => by
  simp only [Qf, rt_periodic t y φ, wf_periodic t y φ]

lemma Qf_contDiff : ContDiff ℝ 2 (Qf c₁ ε t y) := by
  unfold Qf rt wf zc; fun_prop

end Q

lemma abs_mul_le16 {a b K : ℝ} (ha : |a| ≤ 4 * K) (hb : |b| ≤ 4 * K) : |a * b| ≤ 16 * K ^ 2 := by
  rw [abs_mul]
  have hK : 0 ≤ K := by linarith [abs_nonneg a]
  nlinarith [mul_le_mul ha hb (abs_nonneg b) (by linarith)]

lemma Q_bnd {R P K ε c : ℝ} (hR : |R| ≤ 4 * K) (hP : |P| ≤ 64 * K ^ 2) (hε : 0 ≤ ε) (hc : 0 < c)
    (hεK : ε * K ≤ 1) (hK : 0 ≤ K) : |R + ε / (2 * c) * P| ≤ (4 + 32 / c) * K := by
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ ε / (2 * c))]
  have h1 : ε / (2 * c) * |P| ≤ ε / (2 * c) * (64 * K ^ 2) := mul_le_mul_of_nonneg_left hP (by positivity)
  have h2 : ε / (2 * c) * (64 * K ^ 2) = 32 / c * (ε * K) * K := by field_simp; ring
  have h3 : 32 / c * (ε * K) * K ≤ 32 / c * K := by
    have := mul_le_mul_of_nonneg_right hεK hK
    have h0 : 0 ≤ 32 / c := by positivity
    nlinarith [mul_le_mul_of_nonneg_left this h0]
  nlinarith

lemma Qf_bounds {c₁ ε t : ℝ} (hc₁ : 0 < c₁) (hε : 0 ≤ ε) (ht : t ∈ Set.Icc (0 : ℝ) 1) (y : Fin 6 → ℝ)
    (hεK : ε * Ksum y ≤ 1) (φ : ℝ) :
    |Qf c₁ ε t y φ| ≤ (4 + 32 / c₁) * Ksum y ∧ |Qf1 c₁ ε t y φ| ≤ (4 + 32 / c₁) * Ksum y ∧
      |Qf2 c₁ ε t y φ| ≤ (4 + 32 / c₁) * Ksum y := by
  obtain ⟨r0, r1, r2, w0, w1, w2⟩ := rtw_bounds ht y φ
  have hK := Ksum_nonneg y
  have p00 := abs_mul_le16 w0 w0; have p10 := abs_mul_le16 w1 w0; have p01 := abs_mul_le16 w0 w1
  have p20 := abs_mul_le16 w2 w0; have p11 := abs_mul_le16 w1 w1; have p02 := abs_mul_le16 w0 w2
  have hK2 : 0 ≤ Ksum y ^ 2 := sq_nonneg _
  refine ⟨Q_bnd r0 (by linarith) hε hc₁ hεK hK, Q_bnd r1 ?_ hε hc₁ hεK hK, Q_bnd r2 ?_ hε hc₁ hεK hK⟩
  · exact (abs_add_le _ _).trans (by linarith)
  · refine (abs_add_le _ _).trans ?_
    have := abs_add_le (wf2 t y φ * wf t y φ) (wf1 t y φ * wf1 t y φ)
    have := abs_add_le (wf1 t y φ * wf1 t y φ) (wf t y φ * wf2 t y φ)
    linarith

lemma abs_ciInf_sub_le {f g : ℝ → ℝ} {B δ : ℝ} (hf : ∀ x, |f x| ≤ B) (hg : ∀ x, |g x| ≤ B)
    (h : ∀ x, |f x - g x| ≤ δ) : |(⨅ x, f x) - ⨅ x, g x| ≤ δ := by
  simpa using abs_iInf_iSup_sub_le (α := Unit) (F := fun _ x => f x) (G := fun _ x => g x)
    (fun _ x => hf x) (fun _ x => hg x) (fun _ x => h x)

lemma iInf_sub_eq {h : ℝ → ℝ} {B : ℝ} (hb : ∀ x, |h x| ≤ B) (a : ℝ) :
    (⨅ x, (a - h x)) = a - ⨆ x, h x := by
  have bA : BddAbove (Set.range h) := ⟨B, by rintro _ ⟨x, rfl⟩; exact (abs_le.1 (hb x)).2⟩
  have bB : BddBelow (Set.range fun x => a - h x) :=
    ⟨a - B, by rintro _ ⟨x, rfl⟩; linarith [(abs_le.1 (hb x)).2]⟩
  refine le_antisymm ?_ (le_ciInf fun x => by linarith [le_ciSup bA x])
  have : ∀ x, h x ≤ a - ⨅ x, (a - h x) := fun x => by linarith [ciInf_le bB x]
  linarith [ciSup_le this]


/-- **Steps 3–4**: on `εK ≤ ε₁`, `V_t/n = c₁ − c₂ + εQ(0) − ε²Q'(0)²/(2c₂) + O((εK)³)`. -/
theorem value_expansion {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) :
    ∃ ε₁ > 0, ε₁ ≤ 1 ∧ ∃ C, ∀ t : ℝ, t ∈ Set.Icc (0 : ℝ) 1 → ∀ (y : Fin 6 → ℝ) (ε : ℝ), 0 ≤ ε → ε * Ksum y ≤ ε₁ →
      |(⨅ φ : ℝ, ⨆ θ : ℝ, (c₁ * cos (θ + φ) - c₂ * cos φ + ε * rhoT t y θ φ)) -
        (c₁ - c₂ + ε * Qf c₁ ε t y 0 - ε ^ 2 * Qf1 c₁ ε t y 0 ^ 2 / (2 * c₂))| ≤ C * (ε * Ksum y) ^ 3 := by
  obtain ⟨ε₀₁, hε₀₁, C₁, hC₁⟩ := inner_step hc₁
  obtain ⟨ε₀₂, hε₀₂, C₂, hC₂⟩ := max_cos_pert hc₂
  set A := 4 + 32 / c₁
  have hA : 0 < A := by positivity
  refine ⟨min (min ε₀₁ 1) (ε₀₂ / A), by positivity, (min_le_left _ _).trans (min_le_right _ _),
    |C₁| + |C₂| * A ^ 3, fun t ht y ε hε hεK => ?_⟩
  set K := Ksum y
  have hK := Ksum_nonneg y
  have hεK1 : ε * K ≤ ε₀₁ := hεK.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hεK2 : ε * K ≤ 1 := hεK.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hεK3 : ε * (A * K) ≤ ε₀₂ := by
    have := hεK.trans (min_le_right _ _)
    rw [le_div_iff₀ hA] at this; linarith
  have hεK0 : 0 ≤ ε * K := mul_nonneg hε hK
  set δ := |C₁| * (ε * K) ^ 3
  -- inner values
  set inner : ℝ → ℝ := fun φ => ⨆ θ : ℝ, (c₁ * cos (θ + φ) - c₂ * cos φ + ε * rhoT t y θ φ)
  set Φ : ℝ → ℝ := fun φ => c₁ - (c₂ * cos φ + ε * -Qf c₁ ε t y φ)
  have hin : ∀ φ, |inner φ - Φ φ| ≤ δ := fun φ => by
    have h := hC₁ t ht y ε hε hεK1 φ
    rw [qin_zero, qin1_zero] at h
    have e : Φ φ = (c₁ + ε * rt t y φ + ε ^ 2 * wf t y φ ^ 2 / (2 * c₁)) - c₂ * cos φ := by
      simp only [Φ, Qf]; field_simp; ring
    simp only [inner]
    rw [inner_shift c₁ c₂ ε t y ht φ, e]
    refine (le_of_eq (by ring_nf)).trans (h.trans ?_)
    · exact mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
  have hQb := fun φ => Qf_bounds hc₁ hε ht y hεK2 φ
  set B := |c₁| + |c₂| + ε * (A * K)
  have hΦb : ∀ φ, |Φ φ| ≤ B + δ := fun φ => by
    have h1 : |c₂ * cos φ| ≤ |c₂| := by
      rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)
    have h2 : |ε * -Qf c₁ ε t y φ| ≤ ε * (A * K) := by
      rw [abs_mul, abs_neg, abs_of_nonneg hε]; exact mul_le_mul_of_nonneg_left (hQb φ).1 hε
    have := abs_sub (c₁) (c₂ * cos φ + ε * -Qf c₁ ε t y φ)
    have := abs_add_le (c₂ * cos φ) (ε * -Qf c₁ ε t y φ)
    have : 0 ≤ δ := by positivity
    simp only [Φ, B]; linarith
  have hinb : ∀ φ, |inner φ| ≤ B + δ + δ := fun φ => by
    have := abs_sub_abs_le_abs_sub (inner φ) (Φ φ)
    linarith [hin φ, hΦb φ]
  have hΦb' : ∀ φ, |Φ φ| ≤ B + δ + δ := fun φ => by
    have : 0 ≤ δ := by positivity
    linarith [hΦb φ]
  have step1 := abs_ciInf_sub_le hinb hΦb' hin
  -- outer
  have hhb : ∀ φ, |c₂ * cos φ + ε * -Qf c₁ ε t y φ| ≤ |c₂| + ε * (A * K) := fun φ => by
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)
    · rw [abs_mul, abs_neg, abs_of_nonneg hε]; exact mul_le_mul_of_nonneg_left (hQb φ).1 hε
  have step2 : (⨅ φ, Φ φ) = c₁ - ⨆ φ, (c₂ * cos φ + ε * -Qf c₁ ε t y φ) := iInf_sub_eq hhb c₁
  have hdQ : deriv (fun φ => -Qf c₁ ε t y φ) = fun φ => -Qf1 c₁ ε t y φ :=
    funext fun φ => (hasDerivAt_Qf c₁ ε t y φ).neg.deriv
  have hdQ1 : deriv (fun φ => -Qf1 c₁ ε t y φ) = fun φ => -Qf2 c₁ ε t y φ :=
    funext fun φ => (hasDerivAt_Qf1 c₁ ε t y φ).neg.deriv
  have h3 := (hC₂ (fun φ => -Qf c₁ ε t y φ) (A * K) ε (Qf_contDiff c₁ ε t y).neg
    (fun φ => by simp only [Qf_periodic c₁ ε t y φ]) (by positivity)
    (fun x => by
      rw [hdQ, hdQ1]; simp only [abs_neg]; exact hQb x) hε hεK3).1
  rw [hdQ] at h3
  simp only [neg_sq] at h3
  -- combine
  have e : (⨅ φ : ℝ, ⨆ θ : ℝ, (c₁ * cos (θ + φ) - c₂ * cos φ + ε * rhoT t y θ φ)) = ⨅ φ, inner φ := rfl
  rw [e]
  have hC2 : |C₂| * A ^ 3 * (ε * K) ^ 3 = |C₂| * (ε * (A * K)) ^ 3 := by ring
  have h4 : C₂ * (ε * (A * K)) ^ 3 ≤ |C₂| * (ε * (A * K)) ^ 3 :=
    mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
  rw [step2] at step1
  rw [abs_le] at step1 h3 ⊢
  constructor <;> nlinarith [step1.1, step1.2, h3.1, h3.2]


lemma abs_iInf_iSup_le' {F : ℝ → ℝ → ℝ} {B : ℝ} (hF : ∀ a b, |F a b| ≤ B) : |⨅ b : ℝ, ⨆ a : ℝ, F a b| ≤ B := by
  have h0 : ∀ a b : ℝ, |(fun _ _ => (0 : ℝ)) a b| ≤ B := fun a b => by
    simpa using (abs_nonneg (F a b)).trans (hF a b)
  have := abs_iInf_iSup_sub_le hF h0 (ε := B) fun a b => by simpa using hF a b
  simpa using this

/-- The second-order proxy `n(c₁−c₂) + √n ρ̃(0) + w(0)²/(2c₁) − ρ̃'(0)²/(2c₂)`. -/
def Lprox (c₁ c₂ : ℝ) (n : ℕ) (t : ℝ) (y : Fin 6 → ℝ) : ℝ :=
  n * (c₁ - c₂) + √(n : ℝ) * rt t y 0 + wf t y 0 ^ 2 / (2 * c₁) - rt1 t y 0 ^ 2 / (2 * c₂)

lemma one_add_pow_ge {K : ℝ} (hK : 0 ≤ K) : 1 ≤ (1 + K) ^ 5 ∧ K ^ 3 ≤ (1 + K) ^ 5 := by
  have h1 : 1 ≤ 1 + K := by linarith
  refine ⟨one_le_pow₀ h1, ?_⟩
  calc K ^ 3 ≤ (1 + K) ^ 3 := pow_le_pow_left₀ hK (by linarith) 3
    _ ≤ (1 + K) ^ 5 := pow_le_pow_right₀ h1 (by norm_num)

/-- Pointwise form of Steps 3–5: `|V_t − Lprox| ≤ C (1+K)⁵ / √n` for every coefficient vector. -/
theorem Vorb_sub_Lprox {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) :
    ∃ C, ∀ n : ℕ, 0 < n → ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ y : Fin 6 → ℝ,
      |Vorb c₁ c₂ n t y - Lprox c₁ c₂ n t y| ≤ C * (1 + Ksum y) ^ 5 / √(n : ℝ) := by
  obtain ⟨ε₁, hε₁, hε₁1, C, hC⟩ := value_expansion hc₁ hc₂
  set A := 4 + 32 / c₁
  have hA : 0 < A := by positivity
  set a := |c₁| + |c₂|
  set b := 8 / c₁ + 8 / c₂
  have hb : 0 < b := by positivity
  set C1 := |C| + 8 * (A + 4) / (c₁ * c₂)
  set C2 := (2 * a + 5 + b) / ε₁ ^ 3
  refine ⟨C1 + C2, fun n hn t ht y => ?_⟩
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  set s := √(n : ℝ) with hs_def
  have hs1 : 1 ≤ s := by rw [show (1 : ℝ) = √1 by simp]; exact sqrt_le_sqrt hn1
  have hs0 : 0 < s := by linarith
  have hss : s * s = n := mul_self_sqrt (by linarith)
  set ε := s⁻¹
  have hε0 : 0 < ε := inv_pos.2 hs0
  have hεs : ε * s = 1 := inv_mul_cancel₀ hs0.ne'
  set K := Ksum y
  have hK := Ksum_nonneg y
  obtain ⟨hP1, hP3⟩ := one_add_pow_ge hK
  have hC1 : 0 ≤ C1 := by positivity
  have hC2 : 0 ≤ C2 := by positivity
  set M := ⨅ φ : ℝ, ⨆ θ : ℝ, (c₁ * cos (θ + φ) - c₂ * cos φ + ε * rhoT t y θ φ)
  have hV : Vorb c₁ c₂ n t y = s * s * M := by rw [hss]; rfl
  rw [hV, le_div_iff₀ hs0]
  obtain ⟨r0, r1, r2, w0, w1, w2⟩ := rtw_bounds ht y 0
  by_cases hE : ε * K ≤ ε₁
  · -- on the good event
    have h := hC t ht y ε hε0.le hE
    have hQ := Qf_bounds hc₁ hε0.le ht y (hE.trans hε₁1) 0
    set L := c₁ - c₂ + ε * Qf c₁ ε t y 0 - ε ^ 2 * Qf1 c₁ ε t y 0 ^ 2 / (2 * c₂)
    have hnL : s * s * L - Lprox c₁ c₂ n t y = -(Qf1 c₁ ε t y 0 ^ 2 - rt1 t y 0 ^ 2) / (2 * c₂) := by
      simp only [L, Lprox, Qf]
      rw [← hs_def, ← hss]
      linear_combination (s * rt t y 0 + wf t y 0 ^ 2 / (2 * c₁) * (ε * s + 1) -
        Qf1 c₁ ε t y 0 ^ 2 / (2 * c₂) * (ε * s + 1)) * hεs
    have hdiff : Qf1 c₁ ε t y 0 - rt1 t y 0 = ε / c₁ * (wf1 t y 0 * wf t y 0) := by
      simp only [Qf1]; field_simp; ring
    have hw : |wf1 t y 0 * wf t y 0| ≤ 16 * K ^ 2 := abs_mul_le16 w1 w0
    have hd1 : |Qf1 c₁ ε t y 0 - rt1 t y 0| ≤ ε / c₁ * (16 * K ^ 2) := by
      rw [hdiff, abs_mul, abs_of_nonneg (by positivity : 0 ≤ ε / c₁)]
      exact mul_le_mul_of_nonneg_left hw (by positivity)
    have hd2 : |Qf1 c₁ ε t y 0 + rt1 t y 0| ≤ (A + 4) * K := by
      refine (abs_add_le _ _).trans ?_; nlinarith [hQ.2.1, r1]
    have hsq : |Qf1 c₁ ε t y 0 ^ 2 - rt1 t y 0 ^ 2| ≤ ε / c₁ * (16 * K ^ 2) * ((A + 4) * K) := by
      rw [show Qf1 c₁ ε t y 0 ^ 2 - rt1 t y 0 ^ 2 =
        (Qf1 c₁ ε t y 0 - rt1 t y 0) * (Qf1 c₁ ε t y 0 + rt1 t y 0) by ring, abs_mul]
      exact mul_le_mul hd1 hd2 (abs_nonneg _) (by positivity)
    have hpart2 : |s * s * L - Lprox c₁ c₂ n t y| * s ≤ 8 * (A + 4) / (c₁ * c₂) * K ^ 3 := by
      rw [hnL, abs_div, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 2 * c₂)]
      have e : ε / c₁ * (16 * K ^ 2) * ((A + 4) * K) / (2 * c₂) * s = 8 * (A + 4) / (c₁ * c₂) * K ^ 3 := by
        rw [show ε / c₁ * (16 * K ^ 2) * ((A + 4) * K) / (2 * c₂) * s =
          (ε * s) * (8 * (A + 4) / (c₁ * c₂) * K ^ 3) by field_simp; ring, hεs, one_mul]
      rw [← e]
      exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hsq (by positivity)) hs0.le
    have hpart1 : |s * s * M - s * s * L| * s ≤ |C| * K ^ 3 := by
      rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity : 0 ≤ s * s)]
      have h' : |M - L| ≤ |C| * (ε * K) ^ 3 := h.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))
      calc s * s * |M - L| * s ≤ s * s * (|C| * (ε * K) ^ 3) * s := by gcongr
        _ = |C| * K ^ 3 * (ε * s) ^ 3 := by ring
        _ = |C| * K ^ 3 := by rw [hεs]; ring
    have htri : |s * s * M - Lprox c₁ c₂ n t y| ≤ |s * s * M - s * s * L| + |s * s * L - Lprox c₁ c₂ n t y| :=
      abs_sub_le _ _ _
    have hK3 : 0 ≤ K ^ 3 := by positivity
    calc |s * s * M - Lprox c₁ c₂ n t y| * s
        ≤ (|s * s * M - s * s * L| + |s * s * L - Lprox c₁ c₂ n t y|) * s :=
          mul_le_mul_of_nonneg_right htri hs0.le
      _ = |s * s * M - s * s * L| * s + |s * s * L - Lprox c₁ c₂ n t y| * s := add_mul _ _ _
      _ ≤ |C| * K ^ 3 + 8 * (A + 4) / (c₁ * c₂) * K ^ 3 := add_le_add hpart1 hpart2
      _ = C1 * K ^ 3 := (add_mul _ _ _).symm
      _ ≤ C1 * (1 + K) ^ 5 := mul_le_mul_of_nonneg_left hP3 hC1
      _ ≤ (C1 + C2) * (1 + K) ^ 5 := by
          have hp : (0 : ℝ) ≤ (1 + K) ^ 5 := by positivity
          exact (le_add_of_nonneg_right (mul_nonneg hC2 hp)).trans_eq (add_mul C1 C2 _).symm
  · rw [not_le] at hE
    set R := K / ε₁
    have hR : ε₁ * R = K := by simp only [R]; field_simp
    have hsR : s ≤ R := by
      have : ε₁ * s < K := by
        have := mul_lt_mul_of_pos_right hE hs0
        rwa [mul_assoc, mul_comm K s, ← mul_assoc, hεs, one_mul] at this
      rw [le_div_iff₀ hε₁]; linarith
    have hR0 : 0 ≤ R := hs0.le.trans hsR
    have hρ : ∀ θ φ, |rhoT t y θ φ| ≤ K := fun θ φ => by
      rw [rhoT_eq_qin]; exact (qin_bounds ht y φ (θ + φ)).1
    have hM : |M| ≤ a + ε * K := abs_iInf_iSup_le' fun θ φ => by
      have h1 : |c₁ * cos (θ + φ)| ≤ |c₁| := by
        rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)
      have h2 : |c₂ * cos φ| ≤ |c₂| := by
        rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)
      have h3 : |ε * rhoT t y θ φ| ≤ ε * K := by
        rw [abs_mul, abs_of_pos hε0]; exact mul_le_mul_of_nonneg_left (hρ θ φ) hε0.le
      have := abs_add_le (c₁ * cos (θ + φ) - c₂ * cos φ) (ε * rhoT t y θ φ)
      have := abs_sub (c₁ * cos (θ + φ)) (c₂ * cos φ)
      simp only [a]; linarith
    have hVb : |s * s * M| ≤ s * s * a + s * K := by
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ s * s)]
      calc s * s * |M| ≤ s * s * (a + ε * K) := by gcongr
        _ = s * s * a + (ε * s) * s * K := by ring
        _ = s * s * a + s * K := by rw [hεs, one_mul]
    have hLb : |Lprox c₁ c₂ n t y| ≤ s * s * a + s * (4 * K) + b * K ^ 2 := by
      have e : Lprox c₁ c₂ n t y = s * s * (c₁ - c₂) + s * rt t y 0 + wf t y 0 ^ 2 / (2 * c₁) -
          rt1 t y 0 ^ 2 / (2 * c₂) := by simp only [Lprox]; rw [← hs_def, ← hss]
      have q1 : |s * s * (c₁ - c₂)| ≤ s * s * a := by
        rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ s * s)]
        exact mul_le_mul_of_nonneg_left (abs_sub _ _) (by positivity)
      have q2 : |s * rt t y 0| ≤ s * (4 * K) := by
        rw [abs_mul, abs_of_pos hs0]; exact mul_le_mul_of_nonneg_left r0 hs0.le
      have q3 : |wf t y 0 ^ 2 / (2 * c₁)| ≤ 8 / c₁ * K ^ 2 := by
        rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * c₁), div_le_iff₀ (by positivity), pow_two]
        have := abs_mul_le16 w0 w0
        rw [show 8 / c₁ * K ^ 2 * (2 * c₁) = 16 * K ^ 2 by field_simp; ring]; exact this
      have q4 : |rt1 t y 0 ^ 2 / (2 * c₂)| ≤ 8 / c₂ * K ^ 2 := by
        rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * c₂), div_le_iff₀ (by positivity), pow_two]
        have := abs_mul_le16 r1 r1
        rw [show 8 / c₂ * K ^ 2 * (2 * c₂) = 16 * K ^ 2 by field_simp; ring]; exact this
      rw [e]
      have := abs_sub (s * s * (c₁ - c₂) + s * rt t y 0 + wf t y 0 ^ 2 / (2 * c₁)) (rt1 t y 0 ^ 2 / (2 * c₂))
      have := abs_add_le (s * s * (c₁ - c₂) + s * rt t y 0) (wf t y 0 ^ 2 / (2 * c₁))
      have := abs_add_le (s * s * (c₁ - c₂)) (s * rt t y 0)
      have hbK : b * K ^ 2 = 8 / c₁ * K ^ 2 + 8 / c₂ * K ^ 2 := by simp only [b]; ring
      linarith
    have hD : |s * s * M - Lprox c₁ c₂ n t y| * s ≤ (2 * a + 5 + b) * R ^ 3 := by
      have ha : 0 ≤ a := by positivity
      have h1 : |s * s * M - Lprox c₁ c₂ n t y| ≤ 2 * a * (s * s) + 5 * s * K + b * K ^ 2 := by
        have := abs_sub (s * s * M) (Lprox c₁ c₂ n t y); linarith
      have hs3 : s * s * s ≤ R ^ 3 := by
        calc s * s * s = s ^ 3 := by ring
          _ ≤ R ^ 3 := pow_le_pow_left₀ hs0.le hsR 3
      have hK1 : K ≤ R := by rw [← hR]; exact mul_le_of_le_one_left hR0 hε₁1
      have hs2K : s * s * K ≤ R ^ 3 := by
        calc s * s * K ≤ R * R * R := mul_le_mul (mul_le_mul hsR hsR hs0.le hR0) hK1 hK (by positivity)
          _ = R ^ 3 := by ring
      have hsK2 : s * K ^ 2 ≤ R ^ 3 := by
        calc s * K ^ 2 ≤ R * R ^ 2 := mul_le_mul hsR (pow_le_pow_left₀ hK hK1 2) (by positivity) hR0
          _ = R ^ 3 := by ring
      calc |s * s * M - Lprox c₁ c₂ n t y| * s ≤ (2 * a * (s * s) + 5 * s * K + b * K ^ 2) * s :=
            mul_le_mul_of_nonneg_right h1 hs0.le
        _ = 2 * a * (s * s * s) + 5 * (s * s * K) + b * (s * K ^ 2) := by ring
        _ ≤ 2 * a * R ^ 3 + 5 * R ^ 3 + b * R ^ 3 := by gcongr
        _ = (2 * a + 5 + b) * R ^ 3 := by ring
    have hR3 : (2 * a + 5 + b) * R ^ 3 = C2 * K ^ 3 := by
      simp only [C2, R]; field_simp
    have hp : (0 : ℝ) ≤ (1 + K) ^ 5 := by positivity
    calc |s * s * M - Lprox c₁ c₂ n t y| * s ≤ C2 * K ^ 3 := hD.trans_eq hR3
      _ ≤ C2 * (1 + K) ^ 5 := mul_le_mul_of_nonneg_left hP3 hC2
      _ ≤ (C1 + C2) * (1 + K) ^ 5 :=
          (le_add_of_nonneg_left (mul_nonneg hC1 hp)).trans_eq (add_mul C1 C2 _).symm


section Expect

lemma memLp_coord_nat (v : NNReal) (p : ℕ) (i : Fin 6) :
    MemLp (fun x : Fin 6 → ℝ => x i) p (gaussV v) :=
  (memLp_id_gaussianReal (μ := 0) (v := v) p).comp_measurePreserving
    (measurePreserving_eval (fun _ : Fin 6 => gaussianReal 0 v) i)

lemma integrable_onePlusK_pow : Integrable (fun y => (1 + Ksum y) ^ 5) gauss6 := by
  have hK : MemLp (fun y : Fin 6 → ℝ => 1 + Ksum y) (5 : ℕ) (gaussV (2 : NNReal)) := by
    refine (memLp_const 1).add ?_
    have := memLp_finsetSum' (μ := gaussV (2 : NNReal)) (p := ((5 : ℕ) : ENNReal)) Finset.univ
      (f := fun i (y : Fin 6 → ℝ) => |y i|) fun i _ => (memLp_coord_nat 2 5 i).abs
    convert this using 1
    funext y; rw [Finset.sum_apply]; rfl
  have := hK.integrable_norm_pow (by norm_num)
  refine this.congr (Filter.Eventually.of_forall fun y => ?_)
  simp only [Real.norm_eq_abs]
  rw [abs_of_nonneg (by linarith [Ksum_nonneg y])]

lemma rt_zero (t : ℝ) (y : Fin 6 → ℝ) : rt t y 0 = ∑ e, ![√t, 0, √(1 - t), 0, √(1 - t), 0] e * y e := by
  simp [rt, zc, Fin.sum_univ_six]; ring
lemma wf_zero (t : ℝ) (y : Fin 6 → ℝ) : wf t y 0 = ∑ e, ![0, -√t, 0, 0, 0, √(1 - t)] e * y e := by
  simp [wf, zc, Fin.sum_univ_six]
lemma rt1_zero (t : ℝ) (y : Fin 6 → ℝ) :
    rt1 t y 0 = ∑ e, ![0, 2 * √t, 0, √(1 - t), 0, -√(1 - t)] e * y e := by
  simp [rt1, zc, Fin.sum_univ_six]; ring


lemma integral_coord6 (i : Fin 6) : ∫ x, x i ∂gauss6 = 0 := by
  have mp := measurePreserving_eval (fun _ : Fin 6 => gaussianReal 0 (2 : NNReal)) i
  have h := integral_map (μ := (gaussV (2 : NNReal) : Measure (Fin 6 → ℝ))) mp.measurable.aemeasurable
    (f := fun t : ℝ => t) aestronglyMeasurable_id
  rw [mp.map_eq] at h
  show ∫ x, x i ∂(gaussV (2 : NNReal)) = 0
  rw [← h]; exact integral_id_gaussianReal

lemma lin6_props (c : Fin 6 → ℝ) :
    Integrable (fun y : Fin 6 → ℝ => ∑ e, c e * y e) gauss6 ∧ ∫ y, ∑ e, c e * y e ∂gauss6 = 0 ∧
    Integrable (fun y : Fin 6 → ℝ => (∑ e, c e * y e) ^ 2) gauss6 ∧
    ∫ y, (∑ e, c e * y e) ^ 2 ∂gauss6 = 2 * ∑ e, c e ^ 2 := by
  have hi : ∀ e, Integrable (fun y : Fin 6 → ℝ => c e * y e) (gaussV (2 : NNReal)) := fun e =>
    ((memLp_coord (2 : NNReal) e).integrable one_le_two).const_mul _
  have hm : MemLp (fun y : Fin 6 → ℝ => ∑ e, c e * y e) 2 (gaussV (2 : NNReal)) := by
    have := memLp_finsetSum' (μ := gaussV (2 : NNReal)) (p := 2) Finset.univ
      (f := fun e (y : Fin 6 → ℝ) => c e * y e) fun e _ => (memLp_coord (2 : NNReal) e).const_mul (c e)
    convert this using 1
    funext y; rw [Finset.sum_apply]
  refine ⟨integrable_finsetSum _ fun e _ => hi e, ?_, hm.integrable_sq, ?_⟩
  · show ∫ y, ∑ e, c e * y e ∂(gaussV (2 : NNReal)) = 0
    rw [integral_finsetSum _ fun e _ => hi e]
    refine Finset.sum_eq_zero fun e _ => ?_
    rw [integral_const_mul, integral_coord6, mul_zero]
  · have := linform_cov (E := Fin 6) 2 c c
    simp only [← pow_two] at this
    rw [show ∫ y, (∑ e, c e * y e) ^ 2 ∂gauss6 = ∫ y, (∑ e, c e * y e) ^ 2 ∂(gaussV (2 : NNReal)) from rfl,
      this]
    simp


lemma continuous_Vorb (c₁ c₂ : ℝ) (n : ℕ) (t : ℝ) : Continuous (Vorb c₁ c₂ n t) := by
  set ε := (√(n : ℝ))⁻¹
  have hε : 0 ≤ ε := inv_nonneg.2 (sqrt_nonneg _)
  have := lip_iInf_iSup (fun (y : Fin 6 → ℝ) (θ φ : ℝ) => c₁ * cos (θ + φ) - c₂ * cos φ + ε * rhoT t y θ φ) 0
    (B := |c₁| + |c₂|) (K := ε * (2 * √t + 4 * √(1 - t)))
    (fun θ φ => by
      simp only [rhoT_zero, mul_zero, add_zero]
      refine (abs_sub _ _).trans (add_le_add ?_ ?_) <;> rw [abs_mul] <;>
        exact mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _))
    (fun y y' θ φ => by
      have e : c₁ * cos (θ + φ) - c₂ * cos φ + ε * rhoT t y θ φ - (c₁ * cos (θ + φ) - c₂ * cos φ + ε * rhoT t y' θ φ) =
          ε * (rhoT t y θ φ - rhoT t y' θ φ) := by ring
      rw [e, abs_mul, abs_of_nonneg hε, mul_assoc]
      exact mul_le_mul_of_nonneg_left (abs_rhoT_sub_le t y y' θ φ) hε)
  exact continuous_const.mul this.2.continuous

end Expect

end CounterProof

/-- **`prop:counter`**: `E V_t = n(c₁ − c₂) + 1/c₁ − (2+2t)/c₂ + O(n^{-1/2})`, uniformly in `t ∈ [0,1]`.
Proof as in the paper: the inner maximum is expanded by `max_cos_pert` (`inner_step`), the outer minimum by
`max_cos_pert` applied to the explicit second-order objective (`value_expansion`, by sup-norm comparison), which gives `|V_t − Lprox| ≤ C(1+K)⁵/√n` pointwise (`Vorb_sub_Lprox`, crude
bounds off the event `K ≤ ε₁√n`); `E Lprox` is computed exactly from the Gaussian covariances. -/
theorem prop_counter {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) :
    ∃ C, ∀ n : ℕ, 0 < n → ∀ t ∈ Set.Icc (0 : ℝ) 1,
      |∫ ω, Vorb c₁ c₂ n t ω ∂gauss6 - (n * (c₁ - c₂) + 1 / c₁ - (2 + 2 * t) / c₂)| ≤ C / √(n : ℝ) := by
  obtain ⟨C, hC⟩ := Vorb_sub_Lprox hc₁ hc₂
  set I := ∫ y, (1 + Ksum y) ^ 5 ∂gauss6
  refine ⟨C * I, fun n hn t ht => ?_⟩
  have hs0 : 0 < √(n : ℝ) := sqrt_pos.2 (by exact_mod_cast hn)
  obtain ⟨_, _, h2, h3⟩ := sqrt_t_bounds ht
  obtain ⟨i1, e1, -, -⟩ := lin6_props ![√t, 0, √(1 - t), 0, √(1 - t), 0]
  obtain ⟨-, -, i2, e2⟩ := lin6_props ![0, -√t, 0, 0, 0, √(1 - t)]
  obtain ⟨-, -, i3, e3⟩ := lin6_props ![0, 2 * √t, 0, √(1 - t), 0, -√(1 - t)]
  have hL : Lprox c₁ c₂ n t = fun y => n * (c₁ - c₂) + √(n : ℝ) * (∑ e, ![√t, 0, √(1 - t), 0, √(1 - t), 0] e * y e)
      + (∑ e, ![0, -√t, 0, 0, 0, √(1 - t)] e * y e) ^ 2 / (2 * c₁)
      - (∑ e, ![0, 2 * √t, 0, √(1 - t), 0, -√(1 - t)] e * y e) ^ 2 / (2 * c₂) := by
    funext y; simp only [Lprox, rt_zero, wf_zero, rt1_zero]
  have iL : Integrable (Lprox c₁ c₂ n t) gauss6 := by
    rw [hL]
    exact (((integrable_const _).add (i1.const_mul _)).add (i2.div_const _)).sub (i3.div_const _)
  have tt : √t ^ 2 = t := sq_sqrt (by linarith [ht.1])
  have tt' : √(1 - t) ^ 2 = 1 - t := sq_sqrt (by linarith [ht.2])
  have eL : ∫ y, Lprox c₁ c₂ n t y ∂gauss6 = n * (c₁ - c₂) + 1 / c₁ - (2 + 2 * t) / c₂ := by
    have j0 : Integrable (fun _ : Fin 6 → ℝ => (n : ℝ) * (c₁ - c₂)) gauss6 := integrable_const _
    have j1 := i1.const_mul (√(n : ℝ))
    have j2 := i2.div_const (2 * c₁)
    have j3 := i3.div_const (2 * c₂)
    have j01 : Integrable (fun y : Fin 6 → ℝ => (n : ℝ) * (c₁ - c₂) +
        √(n : ℝ) * ∑ e, ![√t, 0, √(1 - t), 0, √(1 - t), 0] e * y e) gauss6 := j0.add j1
    have j012 : Integrable (fun y : Fin 6 → ℝ => (n : ℝ) * (c₁ - c₂) +
        √(n : ℝ) * ∑ e, ![√t, 0, √(1 - t), 0, √(1 - t), 0] e * y e +
        (∑ e, ![0, -√t, 0, 0, 0, √(1 - t)] e * y e) ^ 2 / (2 * c₁)) gauss6 := j01.add j2
    simp only [hL]
    rw [integral_sub j012 j3, integral_add j01 j2, integral_add j0 j1,
      integral_const, integral_const_mul, e1, integral_div, integral_div, e2, e3]
    simp [Fin.sum_univ_six, mul_pow, tt, tt']
    field_simp; ring
  have iP := integrable_onePlusK_pow
  have hb : ∀ y, ‖Vorb c₁ c₂ n t y - Lprox c₁ c₂ n t y‖ ≤ C / √(n : ℝ) * (1 + Ksum y) ^ 5 := fun y => by
    rw [Real.norm_eq_abs, div_mul_eq_mul_div, mul_comm C, ← div_mul_eq_mul_div, mul_comm]
    have := hC n hn t ht y
    rwa [mul_div_assoc] at this
  have iV : Integrable (Vorb c₁ c₂ n t) gauss6 := by
    have iD : Integrable (fun y => Vorb c₁ c₂ n t y - Lprox c₁ c₂ n t y) gauss6 :=
      Integrable.mono' (iP.const_mul _) ((continuous_Vorb c₁ c₂ n t).aestronglyMeasurable.sub iL.1)
        (Filter.Eventually.of_forall hb)
    refine (iD.add iL).congr (Filter.Eventually.of_forall fun y => ?_)
    simp
  rw [← eL, ← integral_sub iV iL]
  have := norm_integral_le_of_norm_le (iP.const_mul (C / √(n : ℝ))) (Filter.Eventually.of_forall hb)
  rw [integral_const_mul, Real.norm_eq_abs] at this
  refine this.trans (le_of_eq ?_)
  simp only [I]; ring


/-- **`prop:counter`, the gap** (from the stub `prop_counter`): `E V₁ − E V₀ = −2/c₂ + O(n^{-1/2})`, so `E V₁ < E V₀` for all large `n`:
Gordon's inequality fails at finite `n` for `k = 2`. -/
theorem prop_counter_gap {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) :
    (∃ C, ∀ n : ℕ, 0 < n →
      |∫ ω, Vorb c₁ c₂ n 1 ω ∂gauss6 - ∫ ω, Vorb c₁ c₂ n 0 ω ∂gauss6 + 2 / c₂| ≤ C / √(n : ℝ)) ∧
    ∀ᶠ n : ℕ in atTop, ∫ ω, Vorb c₁ c₂ n 1 ω ∂gauss6 < ∫ ω, Vorb c₁ c₂ n 0 ω ∂gauss6 := by
  obtain ⟨C, hC⟩ := prop_counter hc₁ hc₂
  have h01 : ∀ n : ℕ, 0 < n →
      |∫ ω, Vorb c₁ c₂ n 1 ω ∂gauss6 - ∫ ω, Vorb c₁ c₂ n 0 ω ∂gauss6 + 2 / c₂| ≤ 2 * C / √(n : ℝ) := by
    intro n hn
    have h1 := hC n hn 1 ⟨zero_le_one, le_rfl⟩
    have h0 := hC n hn 0 ⟨le_rfl, zero_le_one⟩
    rw [abs_le] at h0 h1 ⊢
    have e : 2 * C / √(n : ℝ) = C / √(n : ℝ) + C / √(n : ℝ) := by ring
    have e1 : (2 + 2 * 1 : ℝ) / c₂ = 2 / c₂ + 2 / c₂ := by ring
    have e0 : (2 + 2 * 0 : ℝ) / c₂ = 2 / c₂ := by ring
    rw [e0] at h0
    rw [e1] at h1
    obtain ⟨a0, b0⟩ := h0
    obtain ⟨a1, b1⟩ := h1
    constructor <;> linarith
  refine ⟨⟨2 * C, h01⟩, ?_⟩
  -- `2C/√n < 2/c₂` for large `n`
  have hlim : Tendsto (fun n : ℕ => 2 * C / √(n : ℝ)) atTop (𝓝 0) := by
    have : Tendsto (fun n : ℕ => √(n : ℝ)) atTop atTop :=
      Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
    simpa using this.const_div_atTop (2 * C)
  have hev := (hlim.eventually (gt_mem_nhds (show (0 : ℝ) < 2 / c₂ by positivity)))
  filter_upwards [hev, eventually_gt_atTop 0] with n hn hn0
  have := abs_le.1 (h01 n hn0)
  linarith [this.2]

/-- Append `j` fixed columns: `[L₀, L₁]`. -/
def appendCols {n j : ℕ} (L0 : Mat n 2) (L1 : Mat n j) : Mat n (2 + j) :=
  Matrix.of fun i a => Fin.addCases (fun a => L0 i a) (fun b => L1 i b) a

/-- The first two columns of an `n × (2 + j)` matrix. -/
def take2 {n j : ℕ} (L : Mat n (2 + j)) : Mat n 2 := Matrix.of fun i a => L i (Fin.castAdd j a)

section Extra
variable {n p j : ℕ}

/-- The noise coordinates of the first two columns inside the noise for `2 + j` columns. -/
def embN (n p j : ℕ) : Noise n p 2 → Noise n p (2 + j) :=
  Sum.map id (Sum.map (Prod.map id (Fin.castAdd j)) (Prod.map id (Fin.castAdd j)))

lemma embN_injective : Function.Injective (embN n p j) :=
  Function.injective_id.sumMap ((Function.injective_id.prodMap (Fin.castAdd_injective 2 j)).sumMap
    (Function.injective_id.prodMap (Fin.castAdd_injective 2 j)))

lemma take2_appendCols (L : Mat n 2) (L1 : Mat n j) : take2 (appendCols L L1) = L := by
  ext i a; simp [take2, appendCols]

lemma appendCols_mul_T (L : Mat n 2) (L1 : Mat n j) (R : Mat p 2) (R1 : Mat p j) :
    appendCols L L1 * (appendCols R R1)ᵀ = L * Rᵀ + L1 * R1ᵀ := by
  ext i k; simp [Matrix.mul_apply, appendCols, Fin.sum_univ_add, Function.swap]

lemma lf_appendCols {m : ℕ} (A : Mat m 2) (A1 : Mat m j) (x : Fin m × Fin (2 + j) → ℝ) :
    lf (appendCols A A1) x = lf A (fun y => x (y.1, Fin.castAdd j y.2)) + lf A1 (fun y => x (y.1, Fin.natAdd 2 y.2)) := by
  simp [lf, Fintype.sum_prod_type, Fin.sum_univ_add, appendCols, Finset.sum_add_distrib]

lemma onShell_left {m : ℕ} {c : ℝ} {L0 : Mat m 2} {L1 : Mat m j} (h : OnShell c 1 (appendCols L0 L1)) :
    L0ᵀ * L0 = c • 1 := by
  ext a b
  have := congrFun (congrFun h (Fin.castAdd j a)) (Fin.castAdd j b)
  simpa [Matrix.mul_apply, appendCols, Matrix.one_apply, Function.swap] using this

/-- The common variable added by the fixed columns. -/
def Yextra (t : ℝ) (L1 : Mat n j) (R1 : Mat p j) (ω : Noise n p (2 + j) → ℝ) : ℝ :=
  √t * ((√(p : ℝ))⁻¹ * lf (L1 * R1ᵀ) (fun x => ω (Sum.inl x))) +
    √(1 - t) * (√((n : ℝ) / p) * lf R1 (fun y => ω (Sum.inr (Sum.inl (y.1, Fin.natAdd 2 y.2)))) +
      lf L1 (fun z => ω (Sum.inr (Sum.inr (z.1, Fin.natAdd 2 z.2)))))

lemma Hc_append (f : Mat n 2 → Mat p 2 → ℝ) (t : ℝ) (L : Mat n 2) (L1 : Mat n j) (R : Mat p 2) (R1 : Mat p j)
    (ω : Noise n p (2 + j) → ℝ) :
    Hc 1 1 (fun L R => f (take2 L) (take2 R)) t ω (appendCols L L1) (appendCols R R1) =
      Hc 1 1 f t (fun e => ω (embN n p j e)) L R + Yextra t L1 R1 ω := by
  simp only [Hc, Zc, PsiC, PsiQ, Matrix.mul_one, sum_mul_lf, take2_appendCols, Yextra, trace_eq_linform]
  change √t * ((√(p : ℝ))⁻¹ * lf (appendCols L L1 * (appendCols R R1)ᵀ) (fun x => ω (Sum.inl x))) + _ + _ = _
  rw [appendCols_mul_T, lf_add, lf_appendCols, lf_appendCols]
  simp only [lf, embN, Sum.map_inl, Sum.map_inr, id, Prod.map]
  ring

lemma integral_coord_gaussV {E : Type*} [Fintype E] [DecidableEq E] (e : E) :
    ∫ x, x e ∂(gaussV (1 : NNReal) : Measure (E → ℝ)) = 0 := by
  have mp := measurePreserving_eval (fun _ : E => gaussianReal 0 (1 : NNReal)) e
  have h := integral_map (μ := (gaussV (1 : NNReal) : Measure (E → ℝ))) mp.measurable.aemeasurable
    (f := fun t : ℝ => t) aestronglyMeasurable_id
  rw [mp.map_eq] at h
  rw [← h]; exact integral_id_gaussianReal

lemma lf_coord_props {E I J : Type*} [Fintype E] [DecidableEq E] [Fintype I] [Fintype J] (A : Matrix I J ℝ)
    (emb : I × J → E) :
    Integrable (fun ω : E → ℝ => lf A (fun y => ω (emb y))) (gaussV 1) ∧
      ∫ ω : E → ℝ, lf A (fun y => ω (emb y)) ∂(gaussV 1) = 0 := by
  have hi : ∀ y : I × J, Integrable (fun ω : E → ℝ => A y.1 y.2 * ω (emb y)) (gaussV 1) := fun y =>
    ((memLp_coord (1 : NNReal) (emb y)).integrable one_le_two).const_mul _
  refine ⟨integrable_finsetSum _ fun y _ => hi y, ?_⟩
  simp only [lf]
  rw [integral_finsetSum _ fun y _ => hi y]
  refine Finset.sum_eq_zero fun y _ => ?_
  rw [integral_const_mul, integral_coord_gaussV, mul_zero]

lemma Yextra_props (t : ℝ) (L1 : Mat n j) (R1 : Mat p j) :
    Integrable (Yextra t L1 R1) (gaussV 1) ∧ ∫ ω, Yextra t L1 R1 ω ∂(gaussV 1) = 0 := by
  obtain ⟨i1, z1⟩ := lf_coord_props (E := Noise n p (2 + j)) (L1 * R1ᵀ) Sum.inl
  obtain ⟨i2, z2⟩ := lf_coord_props (E := Noise n p (2 + j)) R1
    (fun y => Sum.inr (Sum.inl (y.1, Fin.natAdd 2 y.2)))
  obtain ⟨i3, z3⟩ := lf_coord_props (E := Noise n p (2 + j)) L1
    (fun z => Sum.inr (Sum.inr (z.1, Fin.natAdd 2 z.2)))
  have j1 : Integrable (fun ω : Noise n p (2 + j) → ℝ =>
      √t * ((√(p : ℝ))⁻¹ * lf (L1 * R1ᵀ) (fun x => ω (Sum.inl x)))) (gaussV 1) :=
    (i1.const_mul _).const_mul _
  have j3 : Integrable (fun ω : Noise n p (2 + j) → ℝ =>
      √((n : ℝ) / p) * lf R1 (fun y => ω (Sum.inr (Sum.inl (y.1, Fin.natAdd 2 y.2))))) (gaussV 1) :=
    i2.const_mul _
  have j4 : Integrable (fun ω : Noise n p (2 + j) → ℝ =>
      √((n : ℝ) / p) * lf R1 (fun y => ω (Sum.inr (Sum.inl (y.1, Fin.natAdd 2 y.2)))) +
        lf L1 (fun z => ω (Sum.inr (Sum.inr (z.1, Fin.natAdd 2 z.2))))) (gaussV 1) := j3.add i3
  have j2 : Integrable (fun ω : Noise n p (2 + j) → ℝ =>
      √(1 - t) * (√((n : ℝ) / p) * lf R1 (fun y => ω (Sum.inr (Sum.inl (y.1, Fin.natAdd 2 y.2)))) +
        lf L1 (fun z => ω (Sum.inr (Sum.inr (z.1, Fin.natAdd 2 z.2)))))) (gaussV 1) := j4.const_mul _
  refine ⟨j1.add j2, ?_⟩
  simp only [Yextra]
  rw [integral_add j1 j2, integral_const_mul, integral_const_mul, integral_const_mul, integral_add j3 i3,
    integral_const_mul, z1, z2, z3]
  simp

lemma abs_rhoT_le (t : ℝ) (y : Fin 6 → ℝ) (θ φ : ℝ) :
    |rhoT t y θ φ| ≤ (2 * √t + 4 * √(1 - t)) * dist y 0 := by
  simpa [rhoT_zero] using abs_rhoT_sub_le t y 0 θ φ


/-- **`prop:counter`, `k > 2`.** With `Q = I_k`, the orbits acting on the first two columns and the other
columns fixed (`L = [L₀O_θ, L₁]`, `R = [R₀O_φ, R₁]`, on the shells), both `tr(LᵀXR)` and `Ψ_Q` are sums over columns,
so `H_t` is the `k = 2` field plus a centred variable that does not depend on `(θ, φ)`. Hence `E V_t` is unchanged,
for any landscape `f` of the first two columns that is bounded on the orbits (as in the paper). Without the bound the
statement can fail: `sSup` of an unbounded set is `0` in Lean, so `V_t` need not shift by the added variable. -/
theorem prop_counter_k {n p j : ℕ} (hn : 0 < n) (hp : 0 < p) {L0 : Mat n 2} {R0 : Mat p 2} {L1 : Mat n j}
    {R1 : Mat p j} (hL : OnShell (n : ℝ) 1 (appendCols L0 L1)) (hR : OnShell (p : ℝ) 1 (appendCols R0 R1))
    (f : Mat n 2 → Mat p 2 → ℝ) (hfb : ∃ B, ∀ θ φ : ℝ, |f (L0 * rot θ) (R0 * rot φ)| ≤ B)
    (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    EVc 1 1 (Set.range fun θ : ℝ => appendCols (L0 * rot θ) L1) (Set.range fun φ : ℝ => appendCols (R0 * rot φ) R1)
        (fun L R => f (take2 L) (take2 R)) t =
      EVc 1 1 (Set.range fun θ : ℝ => L0 * rot θ) (Set.range fun φ : ℝ => R0 * rot φ) f t := by
  obtain ⟨B, hB⟩ := hfb
  have hL0 := onShell_left hL
  have hR0 := onShell_left hR
  set F : ℝ → ℝ → ℝ := fun θ φ => f (L0 * rot θ) (R0 * rot φ)
  set M := orbM L0 R0
  set pr : (Noise n p (2 + j) → ℝ) → (Noise n p 2 → ℝ) := fun ω e => ω (embN n p j e)
  rw [EVc_orbit_gauss6 hn hp hL0 hR0 f hB, EVc]
  -- pointwise: the value is `W(M(πω)) + Y(ω)`
  have hpt : ∀ ω, mmSet (Set.range fun θ : ℝ => appendCols (L0 * rot θ) L1)
      (Set.range fun φ : ℝ => appendCols (R0 * rot φ) R1)
      (Hc 1 1 (fun L R => f (take2 L) (take2 R)) t ω) = Worb n t F (M *ᵥ pr ω) + Yextra t L1 R1 ω := fun ω => by
    rw [mmSet_range, Worb]
    simp_rw [Hc_append, Hc, field_orbit hn hp]
    refine iInf_iSup_add_const (B := |B| + √(n : ℝ) * ((2 * √t + 4 * √(1 - t)) * dist (M *ᵥ pr ω) 0))
      (fun θ φ => ?_) _
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_nonneg (sqrt_nonneg _), add_comm]
    exact add_le_add ((hB θ φ).trans (le_abs_self B))
      (mul_le_mul_of_nonneg_left (abs_rhoT_le t _ θ φ) (sqrt_nonneg _))
  simp_rw [hpt]
  -- the law of `M(πω)` is `gauss6`
  have hpr : MeasurePreserving pr (gaussV 1) (gaussV 1) := mp_sel' embN_injective
  have hM : Continuous (fun ω : Noise n p 2 → ℝ => M *ᵥ ω) := by
    refine continuous_pi fun i => ?_
    simp only [mulVec, dotProduct]; fun_prop
  have hlaw : (gaussV 1 : Measure (Noise n p (2 + j) → ℝ)).map (fun ω => M *ᵥ pr ω) = gauss6 := by
    rw [show (fun ω => M *ᵥ pr ω) = (fun ω => M *ᵥ ω) ∘ pr from rfl,
      ← Measure.map_map hM.measurable hpr.measurable, hpr.map_eq]
    exact map_lin_gaussV _ 2 (orbM_gram hn hp hL0 hR0)
  have hWm := (Worb_props n t hB).2.aestronglyMeasurable (μ := gauss6)
  have hcomp : AEMeasurable (fun ω => M *ᵥ pr ω) (gaussV 1 : Measure (Noise n p (2 + j) → ℝ)) :=
    (hM.measurable.comp hpr.measurable).aemeasurable
  have hWi : Integrable (fun ω => Worb n t F (M *ᵥ pr ω)) (gaussV 1 : Measure (Noise n p (2 + j) → ℝ)) := by
    rw [← hlaw] at hWm
    have := (integrable_map_measure hWm hcomp).1 (by rw [hlaw]; exact integrable_Worb n t hB)
    exact this
  obtain ⟨hYi, hY0⟩ := Yextra_props (n := n) (p := p) t L1 R1
  rw [integral_add hWi hYi, hY0, add_zero, ← hlaw, integral_map hcomp (by rw [hlaw]; exact (Worb_props n t hB).2.aestronglyMeasurable)]
end Extra

end FrozenCGMT.Static

end
