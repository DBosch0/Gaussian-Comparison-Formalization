/-
**The Gordon step of `lem:gedge`**: reduction of the Hessian edge to a min–max, Gordon's comparison, and the
lower bound on the auxiliary problem.

Setting: `X = s G` (`s > 0`, `G` standard Gaussian, `n × p`), `d_i ≥ d₀ > 0`, and a compact non-empty set `S_w` of
pairs `w = (v, λ)` with `‖v‖ = 1`. The quadratic form is `Q(d, λ, v) = Σ_i d_i (Xv)_i² + Σ_j λ_j v_j²`
(`= vᵀ(Xᵀ diag(d) X + diag λ)v`).

* `quad_ge_fPO`: deterministically, for every `u`, `Q ≥ uᵀGv − ‖u‖²/(4a) + Σ_j λ_j v_j²` with `a = d₀ s²`.
  (This is `2 d₀ ũᵀXv − d₀‖ũ‖² ≤ d₀‖Xv‖²` with `u = 2 d₀ s ũ`. Only this direction is used, so no bound on `‖X‖` is
  needed; the `u`-ball only makes the index set compact.)
* `ao_lower`: the auxiliary objective `max_{‖u‖ ≤ ρ} [‖u‖gᵀv + ‖v‖hᵀu − ‖u‖²/(4a)] + Σλ_jv_j²` is at least
  `a ((‖h‖ + gᵀv)₊)² + (gᵀv)² / Σ_j g_j²/(λ_j + θ) − θ` for every `θ` with `λ_j + θ > 0`, as soon as
  `ρ ≥ 2a(‖g‖ + ‖h‖)`. (The choice `u ∝ h` and Cauchy–Schwarz; with `s = 1/√p` and `τ = −gᵀv/√p` this is
  `d₀(a_p − τ)₊² + τ²/M_p(λ, θ) − θ` of the paper.)
* `gedge_gordon`: `P(∃ w ∈ S_w, ∃ d ≥ d₀, Q < c) ≤ 2 P(ρ < 2a(‖g‖+‖h‖) ∨ ∃ w ∈ S_w, ∀ θ admissible, bound ≤ c + ε)`.
-/
import FrozenCGMT.Gaussian.GordonCompact

open MeasureTheory ProbabilityTheory Real Finset Matrix Filter Topology Metric

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace FrozenCGMT.Gauss

section Gedge

variable {n p : ℕ}

lemma enrm_sq {d : ℕ} (u : Fin d → ℝ) : enrm u ^ 2 = ∑ i, u i ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)

lemma abs_le_enrm {d : ℕ} (u : Fin d → ℝ) (i : Fin d) : |u i| ≤ enrm u :=
  Real.abs_le_sqrt (Finset.single_le_sum (f := fun j => u j ^ 2) (fun j _ => sq_nonneg _) (mem_univ i))

lemma enrm_smul {d : ℕ} (c : ℝ) (u : Fin d → ℝ) : enrm (c • u) = |c| * enrm u := by
  unfold enrm
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow]
  rw [← Finset.mul_sum, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

/-- The Euclidean ball `{u : ‖u‖ ≤ ρ}` is compact. -/
lemma isCompact_ball (ρ : ℝ) : IsCompact {u : Fin n → ℝ | enrm u ≤ ρ} := by
  refine Metric.isCompact_of_isClosed_isBounded (isClosed_le continuous_enrm continuous_const) ?_
  refine (Metric.isBounded_closedBall (x := (0 : Fin n → ℝ)) (r := max ρ 0)).subset fun u hu => ?_
  rw [Metric.mem_closedBall, dist_zero_right]
  refine (pi_norm_le_iff_of_nonneg (le_max_right _ _)).2 fun i => ?_
  rw [Real.norm_eq_abs]
  exact (abs_le_enrm u i).trans (hu.trans (le_max_left _ _))

/-- The quadratic form `Σ_i d_i (Xv)_i² + Σ_j λ_j v_j²` with `X = s G`. -/
noncomputable def quadH (s : ℝ) (d : Fin n → ℝ) (lam : Fin p → ℝ) (x : Fin (n * p + p + n + 1) → ℝ)
    (v : Fin p → ℝ) : ℝ :=
  ∑ i, d i * (∑ j, s * x (iG i j) * v j) ^ 2 + ∑ j, lam j * v j ^ 2

/-- The deterministic part `ψ(u, (v, λ)) = −‖u‖²/(4a) + Σ_j λ_j v_j²`. -/
noncomputable def psiG (a : ℝ) (u : Fin n → ℝ) (w : (Fin p → ℝ) × (Fin p → ℝ)) : ℝ :=
  -(enrm u ^ 2 / (4 * a)) + ∑ j, w.2 j * w.1 j ^ 2

/-- **Reduction** (deterministic): `Q(d, λ, v) ≥ uᵀGv − ‖u‖²/(4 d₀ s²) + Σλ_jv_j²` for every `u`. -/
lemma quad_ge_fPO {s d0 : ℝ} (hs : 0 < s) (hd0 : 0 < d0) {d : Fin n → ℝ} (hd : ∀ i, d0 ≤ d i)
    (x : Fin (n * p + p + n + 1) → ℝ) (u : Fin n → ℝ) (w : (Fin p → ℝ) × (Fin p → ℝ)) :
    fPO Prod.fst (psiG (d0 * s ^ 2)) x u w ≤ quadH s d w.2 x w.1 := by
  set a := d0 * s ^ 2
  have ha : 0 < a := by positivity
  unfold fPO psiG quadH
  rw [enrm_sq]
  set y : Fin n → ℝ := fun i => ∑ j, x (iG i j) * w.1 j
  have e1 : ∑ i, ∑ j, u i * x (iG i j) * w.1 j = ∑ i, u i * y i := by
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [y, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
  have e2 : ∀ i, (∑ j, s * x (iG i j) * w.1 j) = s * y i := fun i => by
    simp only [y, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
  simp_rw [e1, e2]
  have term : ∀ i, u i * y i - u i ^ 2 / (4 * a) ≤ d i * (s * y i) ^ 2 := fun i => by
    have h1 : u i * y i - u i ^ 2 / (4 * a) = a * y i ^ 2 - (u i - 2 * a * y i) ^ 2 / (4 * a) := by
      field_simp; ring
    have h2 : 0 ≤ (u i - 2 * a * y i) ^ 2 / (4 * a) := by positivity
    have h3 : a * y i ^ 2 ≤ d i * (s * y i) ^ 2 := by
      simp only [a]; nlinarith [hd i, sq_nonneg (s * y i)]
    linarith
  have := Finset.sum_le_sum fun i (_ : i ∈ univ) => term i
  rw [Finset.sum_sub_distrib, ← Finset.sum_div] at this
  linarith

/-- **Cauchy–Schwarz step**: for `‖v‖ = 1` and `λ_j + θ > 0`,
`Σ_j λ_j v_j² ≥ (gᵀv)² / Σ_j g_j²/(λ_j+θ) − θ`. -/
lemma cs_lower (g v lam : Fin p → ℝ) {θ : ℝ} (hθ : ∀ j, 0 < lam j + θ) (hv : ∑ j, v j ^ 2 = 1) :
    (∑ j, g j * v j) ^ 2 / (∑ j, g j ^ 2 / (lam j + θ)) - θ ≤ ∑ j, lam j * v j ^ 2 := by
  have key : (∑ j, g j * v j) ^ 2 ≤ (∑ j, g j ^ 2 / (lam j + θ)) * ∑ j, (lam j + θ) * v j ^ 2 := by
    have := Finset.sum_mul_sq_le_sq_mul_sq univ (fun j => g j / √(lam j + θ)) (fun j => √(lam j + θ) * v j)
    have e1 : ∀ j, g j / √(lam j + θ) * (√(lam j + θ) * v j) = g j * v j := fun j => by
      have : √(lam j + θ) ≠ 0 := (Real.sqrt_pos.2 (hθ j)).ne'
      field_simp
    have e2 : ∀ j, (g j / √(lam j + θ)) ^ 2 = g j ^ 2 / (lam j + θ) := fun j => by
      rw [div_pow, Real.sq_sqrt (hθ j).le]
    have e3 : ∀ j, (√(lam j + θ) * v j) ^ 2 = (lam j + θ) * v j ^ 2 := fun j => by
      rw [mul_pow, Real.sq_sqrt (hθ j).le]
    simp only [e1, e2, e3] at this
    exact this
  have hS : ∑ j, (lam j + θ) * v j ^ 2 = ∑ j, lam j * v j ^ 2 + θ := by
    simp only [add_mul, Finset.sum_add_distrib, ← Finset.mul_sum, hv, mul_one]
  have hS0 : 0 ≤ ∑ j, (lam j + θ) * v j ^ 2 :=
    Finset.sum_nonneg fun j _ => mul_nonneg (hθ j).le (sq_nonneg _)
  have hM : 0 ≤ ∑ j, g j ^ 2 / (lam j + θ) := Finset.sum_nonneg fun j _ => div_nonneg (sq_nonneg _) (hθ j).le
  rcases hM.eq_or_lt with h0 | hpos
  · rw [← h0, div_zero]; linarith
  · have : (∑ j, g j * v j) ^ 2 / (∑ j, g j ^ 2 / (lam j + θ)) ≤ ∑ j, (lam j + θ) * v j ^ 2 := by
      rw [div_le_iff₀ hpos]; linarith
    linarith

/-- A unit vector `e` with `hᵀe = ‖h‖`. -/
lemma exists_dir [NeZero n] (h : Fin n → ℝ) : ∃ e : Fin n → ℝ, enrm e = 1 ∧ ∑ i, h i * e i = enrm h := by
  by_cases hh : enrm h = 0
  · refine ⟨Pi.single 0 1, ?_, ?_⟩
    · unfold enrm; simp [Pi.single_apply, apply_ite (fun t : ℝ => t ^ 2)]
    · have : ∀ i, h i = 0 := fun i => abs_nonpos_iff.1 (hh ▸ abs_le_enrm h i)
      simp [this, hh]
  · have hp : 0 < enrm h := lt_of_le_of_ne (enrm_nonneg h) (Ne.symm hh)
    refine ⟨(enrm h)⁻¹ • h, ?_, ?_⟩
    · rw [enrm_smul, abs_of_pos (inv_pos.2 hp), inv_mul_cancel₀ hh]
    · simp only [Pi.smul_apply, smul_eq_mul]
      have : ∑ i, h i * ((enrm h)⁻¹ * h i) = (enrm h)⁻¹ * ∑ i, h i ^ 2 := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
      rw [this, ← enrm_sq]; field_simp

/-- The Gaussian blocks `g_j = x_{ig j}` and `h_i = x_{ih i}`. -/
def gB (n : ℕ) {p : ℕ} (x : Fin (n * p + p + n + 1) → ℝ) : Fin p → ℝ := fun j => x (ig n j)
def hB {n : ℕ} (p : ℕ) (x : Fin (n * p + p + n + 1) → ℝ) : Fin n → ℝ := fun i => x (ih p i)

/-- The lower bound `a((‖h‖ + gᵀv)₊)² + (gᵀv)² / Σ_j g_j²/(λ_j+θ) − θ`. -/
noncomputable def aoBound (a : ℝ) (x : Fin (n * p + p + n + 1) → ℝ) (w : (Fin p → ℝ) × (Fin p → ℝ)) (θ : ℝ) : ℝ :=
  a * max (enrm (hB p x) + ∑ j, gB n x j * w.1 j) 0 ^ 2 +
    (∑ j, gB n x j * w.1 j) ^ 2 / (∑ j, gB n x j ^ 2 / (w.2 j + θ)) - θ

/-- **Lower bound on the auxiliary problem**: for `‖v‖ = 1`, `ρ ≥ 2a(‖g‖ + ‖h‖)` and `λ_j + θ > 0`,
`max_{‖u‖ ≤ ρ} fAO(u, (v, λ)) ≥ aoBound`. -/
lemma ao_lower [NeZero n] {a : ℝ} (ha : 0 < a) (x : Fin (n * p + p + n + 1) → ℝ)
    {w : (Fin p → ℝ) × (Fin p → ℝ)} (hv : enrm w.1 = 1) {ρ : ℝ} (hρ : 2 * a * (enrm (gB n x) + enrm (hB p x)) ≤ ρ)
    {θ : ℝ} (hθ : ∀ j, 0 < w.2 j + θ) :
    aoBound a x w θ ≤ supU {u : Fin n → ℝ | enrm u ≤ ρ} (fAO Prod.fst (psiG a) x) w := by
  set g := gB n x
  set h := hB p x
  set t := ∑ j, g j * w.1 j
  set β := max (enrm h + t) 0
  obtain ⟨e, he1, he2⟩ := exists_dir h
  have hβ0 : 0 ≤ β := le_max_right _ _
  have ht : t ≤ enrm g := by have := inner_le_enrm g w.1; rw [hv, mul_one] at this; exact this
  have hβ : β ≤ enrm g + enrm h := max_le (by linarith) (add_nonneg (enrm_nonneg _) (enrm_nonneg _))
  set u : Fin n → ℝ := (2 * a * β) • e
  have hu : enrm u = 2 * a * β := by rw [enrm_smul, he1, mul_one, abs_of_nonneg (by positivity)]
  have huρ : u ∈ {u : Fin n → ℝ | enrm u ≤ ρ} := by
    show enrm u ≤ ρ; rw [hu]; nlinarith [mul_le_mul_of_nonneg_left hβ (by positivity : (0:ℝ) ≤ 2 * a)]
  have hv2 : ∑ j, w.1 j ^ 2 = 1 := by rw [← enrm_sq, hv, one_pow]
  have hval : fAO Prod.fst (psiG a) x u w = a * β ^ 2 + ∑ j, w.2 j * w.1 j ^ 2 := by
    unfold fAO psiG
    have hhu : ∑ i, x (ih p i) * u i = 2 * a * β * enrm h := by
      simp only [u, Pi.smul_apply, smul_eq_mul]
      rw [← he2, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by simp only [h, hB]; ring
    simp only [hhu, hu, hv, one_mul]
    have hββ : β * (t + enrm h) = β ^ 2 := by
      rcases le_total (enrm h + t) 0 with h0 | h0
      · simp only [β, max_eq_right h0]; ring
      · simp only [β, max_eq_left h0]; ring
    have : ∑ j, x (ig n j) * w.1 j = t := rfl
    rw [this]
    field_simp
    nlinarith [hββ]
  have hcs := cs_lower g w.1 w.2 hθ hv2
  have hle := le_supU (isCompact_ball ρ) (isCompact_singleton (x := w)) ⟨u, huρ⟩ (Set.singleton_nonempty w)
    (f := fAO Prod.fst (psiG a) x) (by
      unfold fAO psiG
      have := (continuous_enrm (d := n)).comp (continuous_fst (X := Fin n → ℝ) (Y := (Fin p → ℝ) × (Fin p → ℝ)))
      have := (continuous_enrm (d := p)).comp ((continuous_fst (X := Fin p → ℝ) (Y := Fin p → ℝ)).comp
        (continuous_snd (X := Fin n → ℝ) (Y := (Fin p → ℝ) × (Fin p → ℝ))))
      fun_prop) huρ w
  unfold aoBound
  rw [hval] at hle
  have : ∑ j, w.2 j * w.1 j ^ 2 = ∑ j, w.2 j * w.1 j ^ 2 := rfl
  linarith

/-- **The Gordon step of `lem:gedge`.** With `X = sG`, `a = d₀ s²`, a compact non-empty `S_w` of pairs
`(v, λ)` with `‖v‖ = 1`, `ρ ≥ 0` and `ε > 0`:
`P(∃ (v, λ) ∈ S_w, ∃ d ≥ d₀, vᵀ(Xᵀdiag(d)X + diag λ)v < c)
   ≤ 2 P(ρ < 2a(‖g‖ + ‖h‖) ∨ ∃ (v, λ) ∈ S_w, ∀ θ with λ + θ > 0, aoBound ≤ c + ε)`. -/
theorem gedge_gordon [NeZero n] {s d0 ρ ε c : ℝ} (hs : 0 < s) (hd0 : 0 < d0) (hρ : 0 ≤ ρ) (hε : 0 < ε)
    {Sw : Set ((Fin p → ℝ) × (Fin p → ℝ))} (hSw : IsCompact Sw) (hw0 : Sw.Nonempty)
    (hunit : ∀ w ∈ Sw, enrm w.1 = 1) :
    (gaussPi (n * p + p + n + 1)).real
        {x | ∃ w ∈ Sw, ∃ d : Fin n → ℝ, (∀ i, d0 ≤ d i) ∧ quadH s d w.2 x w.1 < c} ≤
      2 * (gaussPi (n * p + p + n + 1)).real
        {x | ρ < 2 * (d0 * s ^ 2) * (enrm (gB n x) + enrm (hB p x)) ∨
          ∃ w ∈ Sw, ∀ θ, (∀ j, 0 < w.2 j + θ) → aoBound (d0 * s ^ 2) x w θ ≤ c + ε} := by
  set a := d0 * s ^ 2
  have ha : 0 < a := by positivity
  set Su := {u : Fin n → ℝ | enrm u ≤ ρ}
  have hSu := isCompact_ball (n := n) ρ
  have hu0 : Su.Nonempty := ⟨0, by show enrm (0 : Fin n → ℝ) ≤ ρ; simpa [enrm] using hρ⟩
  have hψ : Continuous fun q : (Fin n → ℝ) × ((Fin p → ℝ) × (Fin p → ℝ)) => psiG a q.1 q.2 := by
    unfold psiG
    have := (continuous_enrm (d := n)).comp (continuous_fst (X := Fin n → ℝ) (Y := (Fin p → ℝ) × (Fin p → ℝ)))
    fun_prop
  have G := gordon_cgmt_compact hSu hSw hu0 hw0 Prod.fst continuous_fst (psiG a) hψ c
  have cP : ∀ x, Continuous fun q : (Fin n → ℝ) × ((Fin p → ℝ) × (Fin p → ℝ)) =>
      fPO Prod.fst (psiG a) x q.1 q.2 := fun x => by
    unfold fPO; fun_prop
  have cA : ∀ x, Continuous fun q : (Fin n → ℝ) × ((Fin p → ℝ) × (Fin p → ℝ)) =>
      fAO Prod.fst (psiG a) x q.1 q.2 := fun x => by
    unfold fAO
    have := (continuous_enrm (d := p)).comp ((continuous_fst (X := Fin p → ℝ) (Y := Fin p → ℝ)).comp
      (continuous_snd (X := Fin n → ℝ) (Y := (Fin p → ℝ) × (Fin p → ℝ))))
    have := (continuous_enrm (d := n)).comp (continuous_fst (X := Fin n → ℝ) (Y := (Fin p → ℝ) × (Fin p → ℝ)))
    fun_prop
  -- primary side
  have hP : {x | ∃ w ∈ Sw, ∃ d : Fin n → ℝ, (∀ i, d0 ≤ d i) ∧ quadH s d w.2 x w.1 < c} ⊆
      {x | mmS Su Sw (fPO Prod.fst (psiG a) x) < c} := by
    rintro x ⟨w, hw, d, hd, hq⟩
    exact lt_of_le_of_lt ((mmS_le hSu hSw hu0 hw0 (cP x) hw).trans
      (supU_le hSu hSw hu0 hw0 (cP x) fun u _ => quad_ge_fPO hs hd0 hd x u w)) hq
  -- auxiliary side
  have hA : {x | mmS Su Sw (fAO Prod.fst (psiG a) x) ≤ c} ⊆
      {x | ρ < 2 * a * (enrm (gB n x) + enrm (hB p x)) ∨
        ∃ w ∈ Sw, ∀ θ, (∀ j, 0 < w.2 j + θ) → aoBound a x w θ ≤ c + ε} := by
    intro x hx
    by_cases hr : ρ < 2 * a * (enrm (gB n x) + enrm (hB p x))
    · exact Or.inl hr
    refine Or.inr ?_
    push_neg at hr
    have hlt : sInf (supU Su (fAO Prod.fst (psiG a) x) '' Sw) < c + ε := by
      have : mmS Su Sw (fAO Prod.fst (psiG a) x) ≤ c := hx
      unfold mmS at this; linarith
    obtain ⟨_, ⟨w, hw, rfl⟩, hwlt⟩ := exists_lt_of_csInf_lt (hw0.image _) hlt
    exact ⟨w, hw, fun θ hθ => (ao_lower ha x (hunit w hw) hr hθ).trans hwlt.le⟩
  calc _ ≤ (gaussPi (n * p + p + n + 1)).real {x | mmS Su Sw (fPO Prod.fst (psiG a) x) < c} :=
        measureReal_mono hP
    _ ≤ _ := G
    _ ≤ _ := mul_le_mul_of_nonneg_left (measureReal_mono hA) (by norm_num)

/-! ### Dominance and rearrangement -/

/-- **Rearrangement step**: if `λ_j ≥ q_{σ j}` for a permutation `σ` and `τ` arranges `1/(q + θ)` to monovary with
the weights `a ≥ 0`, then `Σ_j a_j/(λ_j + θ) ≤ Σ_j a_j/(q_{τ j} + θ)` (the counter-monotone value when `q` is
increasing and `a = g²` is sorted). -/
lemma rearr_le (a q lam : Fin p → ℝ) (ha : ∀ j, 0 ≤ a j) {θ : ℝ} (hq : ∀ i, 0 < q i + θ)
    (σ τ : Equiv.Perm (Fin p)) (hσ : ∀ j, q (σ j) ≤ lam j)
    (hmv : Monovary a fun j => 1 / (q (τ j) + θ)) :
    ∑ j, a j / (lam j + θ) ≤ ∑ j, a j / (q (τ j) + θ) := by
  have h1 : ∑ j, a j / (lam j + θ) ≤ ∑ j, a j * (1 / (q (σ j) + θ)) :=
    Finset.sum_le_sum fun j _ => by
      rw [mul_one_div]
      exact div_le_div_of_nonneg_left (ha j) (hq _) (by linarith [hσ j])
  have h2 : ∑ j, a j * (1 / (q (σ j) + θ)) =
      ∑ j, a j * (fun j => 1 / (q (τ j) + θ)) ((σ.trans τ.symm) j) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Equiv.trans_apply, Equiv.apply_symm_apply]
  have h3 := hmv.sum_mul_comp_perm_le_sum_mul (σ := σ.trans τ.symm)
  simp only [mul_one_div] at h3
  rw [h2] at h1
  simp only [mul_one_div] at h1
  linarith

/-- The bound is monotone in `M = Σ_j g_j²/(λ_j+θ)`: replacing `M` by any `M' ≥ M` only lowers it. -/
lemma aoBound_ge {a : ℝ} (x : Fin (n * p + p + n + 1) → ℝ) (w : (Fin p → ℝ) × (Fin p → ℝ)) {θ M' : ℝ}
    (hθ : ∀ j, 0 < w.2 j + θ) (hM : ∑ j, gB n x j ^ 2 / (w.2 j + θ) ≤ M') :
    a * max (enrm (hB p x) + ∑ j, gB n x j * w.1 j) 0 ^ 2 + (∑ j, gB n x j * w.1 j) ^ 2 / M' - θ ≤
      aoBound a x w θ := by
  unfold aoBound
  have hM0 : 0 ≤ ∑ j, gB n x j ^ 2 / (w.2 j + θ) :=
    Finset.sum_nonneg fun j _ => div_nonneg (sq_nonneg _) (hθ j).le
  have : (∑ j, gB n x j * w.1 j) ^ 2 / M' ≤
      (∑ j, gB n x j * w.1 j) ^ 2 / (∑ j, gB n x j ^ 2 / (w.2 j + θ)) := by
    rcases hM0.eq_or_lt with h0 | hpos
    · have hg : ∀ j, gB n x j = 0 := fun j => by
        have := (Finset.sum_eq_zero_iff_of_nonneg fun j _ =>
          div_nonneg (sq_nonneg (gB n x j)) (hθ j).le).1 h0.symm j (mem_univ j)
        exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 ((div_eq_zero_iff.1 this).resolve_right (hθ j).ne')
      simp [hg]
    · exact div_le_div_of_nonneg_left (sq_nonneg _) hpos hM
  linarith

end Gedge

end FrozenCGMT.Gauss
