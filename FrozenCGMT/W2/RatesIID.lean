/-
**`thm:obs-w2`(iii), the mean error with random row inputs** (annealed over `w = (ξ, ς)` and `g`).

For i.i.d. row inputs, `E_w E_g ζ(x₀) = E_ξ Φ̄(ξ) = E φ(ℓ*)` exactly (`E_rows`), and for every `w` the quenched transfer
(`rowmean_LE`) gives `|E_g ζ(x₁) − E_g ζ(x₀)| ≤ K_O(E_b(w))/√n` with `E_b(w) = (1 + √n‖β_w(0)‖)e^K`, which is affine in
`‖β_w(0)‖`. By the variance of row averages, `√n E‖β(0)‖ ≤ V_β` (`avg_abs_dev`, `beta0_Sβ`). The constant `c₀` is
truncated on the event `n⁻¹Σ‖∇f(0;ξ_i)‖² < E‖∇f(0;ξ)‖² + 1`, whose complement has probability `O(1/n)` by Chebyshev
(`grad_cheb`); there the bounded test function contributes `2M`. Result (`joint_mean_L`, `joint_mean_R`):
`|E ζ(x₁) − E φ(ℓ*)| ≤ K_O(e^K(1+V_β))/√n + 2M(V_L/n + V_R/p)`.
-/
import FrozenCGMT.Frozen.RowJoint

open Matrix Finset RealInnerProductSpace FrozenCGMT.Gauss MeasureTheory WithLp ProbabilityTheory

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxSynthPendingDepth 3

namespace FrozenCGMT.Bridge

/-- `E_{P^τ} τ⁻¹Σ_i Y(ξ_i) = E_P Y`. -/
lemma int_avg {τ Ξ : Type*} [Fintype τ] [Nonempty τ] [MeasurableSpace Ξ] (P : Measure Ξ)
    [IsProbabilityMeasure P] {Y : Ξ → ℝ} (hY : Integrable Y P) :
    ∫ ξ, (Fintype.card τ : ℝ)⁻¹ * ∑ i, Y (ξ i) ∂(Measure.pi fun _ : τ => P) = ∫ x, Y x ∂P := by
  set μ := Measure.pi fun _ : τ => P
  have hm : (0 : ℝ) < Fintype.card τ := by exact_mod_cast Fintype.card_pos
  have mp : ∀ i, MeasurePreserving (Function.eval i) μ P := fun i => measurePreserving_eval _ i
  have hX : ∀ i, Integrable (fun ξ : τ → Ξ => Y (ξ i)) μ := fun i =>
    ((mp i).integrable_comp hY.aestronglyMeasurable).2 hY
  rw [integral_const_mul, integral_finsetSum _ fun i _ => hX i]
  have e : ∀ i, ∫ ξ, Y (ξ i) ∂μ = ∫ x, Y x ∂P := fun i => by
    have h := integral_map (μ := μ) (mp i).measurable.aemeasurable (f := Y)
      (by rw [(mp i).map_eq]; exact hY.aestronglyMeasurable)
    rw [(mp i).map_eq] at h
    exact h.symm
  simp only [e, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp

/-- **`E|τ⁻¹Σ_i Y(ξ_i) − EY| ≤ (Var Y/|τ|)^{1/2}`.** -/
theorem avg_abs_dev {τ Ξ : Type*} [Fintype τ] [Nonempty τ] [MeasurableSpace Ξ] (P : Measure Ξ)
    [IsProbabilityMeasure P] {Y : Ξ → ℝ} (hY : MemLp Y 2 P) :
    ∫ ξ, |(Fintype.card τ : ℝ)⁻¹ * ∑ i, Y (ξ i) - ∫ x, Y x ∂P| ∂(Measure.pi fun _ : τ => P) ≤
      Real.sqrt (variance Y P / Fintype.card τ) := by
  set μ := Measure.pi fun _ : τ => P
  have hm : (0 : ℝ) < Fintype.card τ := by exact_mod_cast Fintype.card_pos
  have mp : ∀ i, MeasurePreserving (Function.eval i) μ P := fun i => measurePreserving_eval _ i
  have hX : ∀ i, MemLp (fun ξ : τ → Ξ => Y (ξ i)) 2 μ := fun i => hY.comp_measurePreserving (mp i)
  have hZ : MemLp (fun ξ : τ → Ξ => (Fintype.card τ : ℝ)⁻¹ * ∑ i, Y (ξ i)) 2 μ :=
    (memLp_finsetSum univ fun i _ => hX i).const_mul _
  have hmean : μ[fun ξ : τ → Ξ => (Fintype.card τ : ℝ)⁻¹ * ∑ i, Y (ξ i)] = ∫ x, Y x ∂P :=
    int_avg P (hY.integrable one_le_two)
  have hind : iIndepFun (fun i (ξ : τ → Ξ) => Y (ξ i)) μ :=
    iIndepFun_pi (X := fun _ => Y) fun _ => hY.aestronglyMeasurable.aemeasurable
  have hvar : variance (fun ξ : τ → Ξ => (Fintype.card τ : ℝ)⁻¹ * ∑ i, Y (ξ i)) μ =
      variance Y P / Fintype.card τ := by
    rw [variance_const_mul]
    have e : (fun ξ : τ → Ξ => ∑ i, Y (ξ i)) = ∑ i, fun ξ : τ → Ξ => Y (ξ i) := by
      ext ξ; simp [Finset.sum_apply]
    rw [e, IndepFun.variance_sum (fun i _ => hX i)
      (fun i _ j _ hij => hind.indepFun hij)]
    simp_rw [fun i => (mp i).variance_fun_comp (f := Y) hY.aestronglyMeasurable.aemeasurable]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp
  set c := ∫ x, Y x ∂P
  set Z := fun ξ : τ → Ξ => (Fintype.card τ : ℝ)⁻¹ * ∑ i, Y (ξ i)
  have hU : MemLp (fun ξ => |Z ξ - c|) 2 μ := (hZ.sub (memLp_const c)).abs
  have h1 := variance_eq_sub hU
  have h2 : ∫ ξ, |Z ξ - c| ^ 2 ∂μ = variance Y P / Fintype.card τ := by
    simp_rw [sq_abs]
    rw [← hvar, variance_eq_integral hZ.aestronglyMeasurable.aemeasurable, hmean]
  have hnn := variance_nonneg (fun ξ => |Z ξ - c|) μ
  rw [h1] at hnn
  simp only [Pi.pow_apply] at hnn
  rw [h2] at hnn
  exact (le_abs_self _).trans (Real.abs_le_sqrt (by linarith))

/-- **Chebyshev for the gradient at the origin**: `P(Σ_i ‖g(ξ_i, 0)‖² ≥ (E‖g(ξ,0)‖² + 1)|τ|) ≤ Var‖g(ξ,0)‖²/|τ|`. -/
theorem grad_cheb {K : Type*} [Fintype K] [DecidableEq K] {τ : Type*} [Fintype τ] [Nonempty τ] {Ξ : Type*}
    [TopologicalSpace Ξ] [MeasurableSpace Ξ] [OpensMeasurableSpace Ξ] [SecondCountableTopology Ξ]
    (F : RowSide Ξ K) (P : Measure Ξ) [IsProbabilityMeasure P]
    (hg4 : Integrable (fun ξ => ‖F.g ξ 0‖ ^ 4) P) :
    (Measure.pi fun _ : τ => P) {ξ | ¬ ∑ i, ‖F.g (ξ i) 0‖ ^ 2 <
        Real.sqrt (∫ x, ‖F.g x 0‖ ^ 2 ∂P + 1) ^ 2 * Fintype.card τ} ≤
      ENNReal.ofReal (variance (fun x => ‖F.g x 0‖ ^ 2) P / Fintype.card τ) := by
  have hm : (0 : ℝ) < Fintype.card τ := by exact_mod_cast Fintype.card_pos
  have h := lln_cheb (τ := τ) P (memLp_gsq F P hg4) one_pos
  simp only [one_pow, mul_one] at h
  have hE : 0 ≤ ∫ x, ‖F.g x 0‖ ^ 2 ∂P := integral_nonneg fun _ => by positivity
  rw [Real.sq_sqrt (by linarith)]
  refine (measure_mono fun ξ hξ => ?_).trans h
  simp only [Set.mem_setOf_eq, not_lt] at hξ ⊢
  have : (∫ x, ‖F.g x 0‖ ^ 2 ∂P + 1) ≤ (Fintype.card τ : ℝ)⁻¹ * ∑ i, ‖F.g (ξ i) 0‖ ^ 2 := by
    rw [inv_mul_eq_div, le_div_iff₀ hm]; linarith
  exact le_trans (by linarith) (le_abs_self _)


open FrozenCGMT.Est (bd vn OpLe Consts)

variable {ι κ K : Type*} [Fintype ι] [Fintype κ] [Fintype K]
  [DecidableEq ι] [DecidableEq κ] [DecidableEq K]

local notation "Sp" => EuclideanSpace ℝ ((ι ⊕ κ) × K)
local notation "EK" => EuclideanSpace ℝ K
local notation "nR" => (Fintype.card ι : ℝ)
local notation "pR" => (Fintype.card κ : ℝ)

variable {N : ℕ} {Λ : Type*} [Fintype Λ]

local notation "γ" => gaussPi (N + 1)
local notation "θs" => Frozen.Core.thS

/-- **Mean transfer for a row observable, `L`-rows**: `|E n⁻¹Σ_i φ(ℓ_i(x₁)) − E n⁻¹Σ_i φ(ℓ_i(x₀))| ≤ K_O/√n`. -/
theorem rowmean_LE [Nonempty K] {m : Frozen.Model Sp N} {C : Coords m Λ} {Q : Consts ι κ}
    (H : MHyps C Q) {c₀ : ℝ} (hc₀ : 0 ≤ c₀) (hf0 : ‖m.gf 0‖ ≤ c₀ * Real.sqrt nR) {Eb : ℝ}
    (hB : ∀ s ∈ Set.Icc (0:ℝ) 1, ‖βv C s‖ + Q.s⁻¹ ≤ Eb * Q.s⁻¹)
    (F : RowFn K) (hF1 : Real.sqrt 2 * F.h₁ ≤ Q.φ₁) (hF2 : Real.sqrt 2 * F.h₂ ≤ Q.φ₁)
    (hF3 : F.h₂ ≤ Q.φ₂) :
    |∫ g, nR⁻¹ * ∑ i, F.φ (rowL (Sum.inl i) (m.X (θs 1 g))) ∂γ -
        ∫ g, nR⁻¹ * ∑ i, F.φ (rowL (Sum.inl i) (m.X (θs 0 g))) ∂γ| ≤ KOE C Q K c₀ Eb / Q.s := by
  have hn := nR_pos Q
  have hw : ∀ r, 0 ≤ wL (ι := ι) (κ := κ) r := fun r => by
    rcases r with i | j <;> simp [wL] <;> positivity
  have hwm : ∀ r, wL (ι := ι) (κ := κ) r ≤ nR⁻¹ := fun r => by
    rcases r with i | j <;> simp [wL] <;> positivity
  have hS : ∑ r, wL (ι := ι) (κ := κ) r ^ 2 = nR⁻¹ := by
    simp [wL, Fintype.sum_sum_type]; field_simp
  have h1 := F.h₁_nonneg; have h2 := F.h₂_nonneg
  have hg : ∀ z, vn (ofLp ((rowObs F (wL (ι := ι) (κ := κ))).gΦ z)) ≤ Q.φ₁ * (Real.sqrt nR + vn (ofLp z)) / nR := by
    intro z
    rw [vn_ofLp, vn_ofLp]
    refine (rowObs_hg hw (by positivity) hwm z).trans ?_
    rw [hS, Real.sqrt_inv, sqrt_inv_eq hn]
    have hz := norm_nonneg z
    have hsn := Real.sqrt_nonneg nR
    calc Real.sqrt 2 * (F.h₁ * (Real.sqrt nR / nR) + F.h₂ * nR⁻¹ * ‖z‖) =
          (Real.sqrt 2 * F.h₁ * Real.sqrt nR + Real.sqrt 2 * F.h₂ * ‖z‖) / nR := by
          field_simp
      _ ≤ (Q.φ₁ * Real.sqrt nR + Q.φ₁ * ‖z‖) / nR := by gcongr
      _ = _ := by ring
  have hM : ∀ z, OpLe (mat (fderiv ℝ (rowObs F (wL (ι := ι) (κ := κ))).gΦ z)) (Q.φ₂ / nR) := fun z =>
    opLe_mat ((rowObs_hM hw (by positivity) hwm z).trans (by
      rw [div_eq_inv_mul]; exact mul_le_mul_of_nonneg_left hF3 (by positivity)))
  have := obs_transferE H hc₀ hf0 hB hg hM
  simpa only [rowObs, rΦ_wL] using this

/-- **Mean transfer for a row observable, `R`-rows**: `|E p⁻¹Σ_j φ(ρ_j(x₁)) − E p⁻¹Σ_j φ(ρ_j(x₀))| ≤ K_O/√n`. -/
theorem rowmean_RE [Nonempty K] {m : Frozen.Model Sp N} {C : Coords m Λ} {Q : Consts ι κ}
    (H : MHyps C Q) {c₀ : ℝ} (hc₀ : 0 ≤ c₀) (hf0 : ‖m.gf 0‖ ≤ c₀ * Real.sqrt nR) {Eb : ℝ}
    (hB : ∀ s ∈ Set.Icc (0:ℝ) 1, ‖βv C s‖ + Q.s⁻¹ ≤ Eb * Q.s⁻¹)
    (F : RowFn K) (hF1 : Real.sqrt 2 * Real.sqrt Q.α * F.h₁ ≤ Q.φ₁)
    (hF2 : Real.sqrt 2 * Q.α * F.h₂ ≤ Q.φ₁) (hF3 : Q.α * F.h₂ ≤ Q.φ₂) :
    |∫ g, pR⁻¹ * ∑ j, F.φ (rowL (Sum.inr j) (m.X (θs 1 g))) ∂γ -
        ∫ g, pR⁻¹ * ∑ j, F.φ (rowL (Sum.inr j) (m.X (θs 0 g))) ∂γ| ≤ KOE C Q K c₀ Eb / Q.s := by
  have hn := nR_pos Q
  have hp := pR_pos Q
  have hα := Q.hα
  have hw : ∀ r, 0 ≤ wR (ι := ι) (κ := κ) r := fun r => by
    rcases r with i | j <;> simp [wR] <;> positivity
  have hwm : ∀ r, wR (ι := ι) (κ := κ) r ≤ pR⁻¹ := fun r => by
    rcases r with i | j <;> simp [wR] <;> positivity
  have hS : ∑ r, wR (ι := ι) (κ := κ) r ^ 2 = pR⁻¹ := by
    simp [wR, Fintype.sum_sum_type]; field_simp
  have h1 := F.h₁_nonneg; have h2 := F.h₂_nonneg
  have hpi : pR⁻¹ = Q.α / nR := pinv_eq Q
  have hsp : Real.sqrt pR⁻¹ = Real.sqrt Q.α * Real.sqrt nR / nR := by
    rw [hpi, Real.sqrt_div hα.le, div_eq_mul_inv, ← Real.sqrt_inv, Real.sqrt_inv, sqrt_inv_eq hn]
    ring
  have hg : ∀ z, vn (ofLp ((rowObs F (wR (ι := ι) (κ := κ))).gΦ z)) ≤ Q.φ₁ * (Real.sqrt nR + vn (ofLp z)) / nR := by
    intro z
    rw [vn_ofLp, vn_ofLp]
    refine (rowObs_hg hw (by positivity) hwm z).trans ?_
    rw [hS, hsp, hpi]
    have hz := norm_nonneg z
    have hsn := Real.sqrt_nonneg nR
    calc Real.sqrt 2 * (F.h₁ * (Real.sqrt Q.α * Real.sqrt nR / nR) + F.h₂ * (Q.α / nR) * ‖z‖) =
          (Real.sqrt 2 * Real.sqrt Q.α * F.h₁ * Real.sqrt nR + Real.sqrt 2 * Q.α * F.h₂ * ‖z‖) / nR := by
          field_simp
      _ ≤ (Q.φ₁ * Real.sqrt nR + Q.φ₁ * ‖z‖) / nR := by gcongr
      _ = _ := by ring
  have hM : ∀ z, OpLe (mat (fderiv ℝ (rowObs F (wR (ι := ι) (κ := κ))).gΦ z)) (Q.φ₂ / nR) := fun z =>
    opLe_mat ((rowObs_hM hw (by positivity) hwm z).trans (by
      rw [hpi, div_mul_eq_mul_div, mul_comm]
      exact div_le_div_of_nonneg_right (by linarith) hn.le))
  have := obs_transferE H hc₀ hf0 hB hg hM
  simpa only [rowObs, rΦ_wR] using this

/-- `K_O` is affine in `E_b`: `K_O(E_b) = A_O + B_O E_b`. -/
noncomputable def AO {m : Frozen.Model Sp N} (C : Coords m Λ) (Q : Consts ι κ) (K : Type*) [Fintype K]
    [DecidableEq K] (c₀ : ℝ) : ℝ := Est.Frozen.A1 (K := K) (Q := Q) * M4c C c₀

noncomputable def BO {m : Frozen.Model Sp N} (C : Coords m Λ) (Q : Consts ι κ) (K : Type*) [Fintype K]
    [DecidableEq K] (c₀ : ℝ) : ℝ := Real.sqrt (M4c C c₀) *
    (Est.Frozen.B1 (Q := Q) + Est.Frozen.C1' (K := K) (Q := Q)) * Cvar Q K (Vc C Q c₀)

lemma KOE_affine {m : Frozen.Model Sp N} (C : Coords m Λ) (Q : Consts ι κ) (c₀ Eb : ℝ) :
    KOE C Q K c₀ Eb = AO C Q K c₀ + BO C Q K c₀ * Eb := rfl

lemma AO_BO_nonneg {m : Frozen.Model Sp N} (C : Coords m Λ) (Q : Consts ι κ) {c₀ : ℝ} (hc₀ : 0 ≤ c₀) :
    0 ≤ AO C Q K c₀ ∧ 0 ≤ BO C Q K c₀ := by
  obtain ⟨a1, b1, c1, a2, b2, c2⟩ := Est.Frozen.consts_nonneg (K := K) (Q := Q)
  have := M4c_nonneg C hc₀
  have : 0 ≤ Cvar Q K (Vc C Q c₀) := by unfold Cvar; positivity
  exact ⟨by unfold AO; positivity, by unfold BO; have := Real.sqrt_nonneg (M4c C c₀); positivity⟩

variable {ΞL ΞR : Type*} [TopologicalSpace ΞL] [TopologicalSpace ΞR]
  [MeasurableSpace ΞL] [MeasurableSpace ΞR] [OpensMeasurableSpace ΞL] [OpensMeasurableSpace ΞR]
  [SecondCountableTopology ΞL] [SecondCountableTopology ΞR]

variable {Q : Consts ι κ} {FL : RowSide ΞL K} {FR : RowSide ΞR K}

local notation "W" => (ι → ΞL) × (κ → ΞR)

/-- `|n⁻¹Σ_i Y(ξ_i) − E Y|`. -/
noncomputable def devLi (PL : Measure ΞL) (Y : ΞL → ℝ) (ξ : ι → ΞL) : ℝ :=
  |nR⁻¹ * ∑ i, Y (ξ i) - ∫ x, Y x ∂PL|

/-- `|p⁻¹Σ_j Y(ς_j) − E Y|`. -/
noncomputable def devRi (PR : Measure ΞR) (Y : ΞR → ℝ) (ς : κ → ΞR) : ℝ :=
  |pR⁻¹ * ∑ j, Y (ς j) - ∫ x, Y x ∂PR|

lemma devLi_nonneg (PL : Measure ΞL) (Y : ΞL → ℝ) (ξ : ι → ΞL) : 0 ≤ devLi PL Y ξ := abs_nonneg _
lemma devRi_nonneg (PR : Measure ΞR) (Y : ΞR → ℝ) (ς : κ → ΞR) : 0 ≤ devRi PR Y ς := abs_nonneg _

/-- The four row-average deviations of `(a, b)`. -/
noncomputable def tβ (F : IIDFam Q FL FR Λ N) (PL : Measure ΞL) (PR : Measure ΞR) (w : W) (a b : K) : ℝ :=
  devLi PL (YQ FL F.C₀.QR a b) w.1 + devLi PL (Yχ FL F.C₀.QR a b) w.1 +
    (devRi PR (YQ FR (Q.α • F.C₀.QL) a b) w.2 + devRi PR (Yχ FR (Q.α • F.C₀.QL) a b) w.2)

/-- `S_β(w) = Σ_ab` of the deviations; `‖β_w(0)‖ ≤ S_β(w)`. -/
noncomputable def Sβ (F : IIDFam Q FL FR Λ N) (PL : Measure ΞL) (PR : Measure ΞR) (w : W) : ℝ :=
  ∑ a, ∑ b, tβ F PL PR w a b

lemma tβ_nonneg (F : IIDFam Q FL FR Λ N) (PL : Measure ΞL) (PR : Measure ΞR) (w : W) (a b : K) :
    0 ≤ tβ F PL PR w a b :=
  add_nonneg (add_nonneg (devLi_nonneg _ _ _) (devLi_nonneg _ _ _)) (add_nonneg (devRi_nonneg _ _ _) (devRi_nonneg _ _ _))

lemma Sβ_nonneg (F : IIDFam Q FL FR Λ N) (PL : Measure ΞL) (PR : Measure ΞR) (w : W) :
    0 ≤ Sβ F PL PR w := sum_nonneg fun a _ => sum_nonneg fun b _ => tβ_nonneg F PL PR w a b

theorem beta0_Sβ (F : IIDFam Q FL FR Λ N) {PL : Measure ΞL} {PR : Measure ΞR}
    (fp : PopFP F.C₀ Q FL FR PL PR) (w : W) : ‖βv (F.C w) 0‖ ≤ Sβ F PL PR w := by
  have fpw := F.popFP w fp
  have RI := F.RI w
  have hr := np_ratio Q
  have hle : ∀ a b, tβ F PL PR w a b ≤ Sβ F PL PR w := fun a b =>
    (Finset.single_le_sum (f := fun b => tβ F PL PR w a b) (fun b _ => tβ_nonneg F PL PR w a b)
      (mem_univ b)).trans
      (Finset.single_le_sum (f := fun a => ∑ b, tβ F PL PR w a b)
        (fun a _ => sum_nonneg fun b _ => tβ_nonneg F PL PR w a b) (mem_univ a))
  refine (pi_norm_le_iff_of_nonneg (Sβ_nonneg F PL PR w)).2 fun ⟨k, a, b⟩ => ?_
  rw [Real.norm_eq_abs]
  refine le_trans ?_ (hle a b)
  have x0 := devLi_nonneg PL (YQ FL F.C₀.QR a b) w.1
  have x1 := devLi_nonneg PL (Yχ FL F.C₀.QR a b) w.1
  have x2 := devRi_nonneg PR (YQ FR (Q.α • F.C₀.QL) a b) w.2
  have x3 := devRi_nonneg PR (Yχ FR (Q.α • F.C₀.QL) a b) w.2
  fin_cases k
  · simp only [Fin.zero_eta]; rw [beta0_QL RI, ← fpw.hQL a b, F.hQR w]
    show devLi PL (YQ FL F.C₀.QR a b) w.1 ≤ _
    unfold tβ; linarith
  · simp only [Fin.mk_one]; rw [beta0_QR RI, hr, ← fpw.hQR a b, F.hQL w]
    show devRi PR (YQ FR (Q.α • F.C₀.QL) a b) w.2 ≤ _
    unfold tβ; linarith
  · simp only [Fin.reduceFinMk]; rw [beta0_χL RI, ← fpw.hχL a b, F.hQR w]
    show devLi PL (Yχ FL F.C₀.QR a b) w.1 ≤ _
    unfold tβ; linarith
  · simp only [Fin.reduceFinMk]; rw [beta0_χR RI, hr, ← fpw.hχR a b, F.hQL w]
    show devRi PR (Yχ FR (Q.α • F.C₀.QL) a b) w.2 ≤ _
    unfold tβ; linarith


/-! ### Integrals over the row inputs -/

lemma devLi_int [Nonempty ι] (PL : Measure ΞL) [IsProbabilityMeasure PL] {Y : ΞL → ℝ} (hY : MemLp Y 2 PL) :
    Integrable (devLi (ι := ι) PL Y) (Measure.pi fun _ : ι => PL) := by
  have mp : ∀ i, MeasurePreserving (Function.eval i) (Measure.pi fun _ : ι => PL) PL := fun i =>
    measurePreserving_eval _ i
  have hX : ∀ i, MemLp (fun ξ : ι → ΞL => Y (ξ i)) 2 (Measure.pi fun _ : ι => PL) := fun i =>
    hY.comp_measurePreserving (mp i)
  have := ((((memLp_finsetSum univ fun i _ => hX i).const_mul nR⁻¹).sub
    (memLp_const (∫ x, Y x ∂PL))).integrable one_le_two).abs
  exact this

lemma devRi_int [Nonempty κ] (PR : Measure ΞR) [IsProbabilityMeasure PR] {Y : ΞR → ℝ} (hY : MemLp Y 2 PR) :
    Integrable (devRi (κ := κ) PR Y) (Measure.pi fun _ : κ => PR) := by
  have mp : ∀ j, MeasurePreserving (Function.eval j) (Measure.pi fun _ : κ => PR) PR := fun j =>
    measurePreserving_eval _ j
  have hX : ∀ j, MemLp (fun ς : κ → ΞR => Y (ς j)) 2 (Measure.pi fun _ : κ => PR) := fun j =>
    hY.comp_measurePreserving (mp j)
  have := ((((memLp_finsetSum univ fun j _ => hX j).const_mul pR⁻¹).sub
    (memLp_const (∫ x, Y x ∂PR))).integrable one_le_two).abs
  exact this

lemma s_sqrt_n (Q : Consts ι κ) {V : ℝ} (hV : 0 ≤ V) : Q.s * Real.sqrt (V / nR) = Real.sqrt V := by
  have hn := nR_pos Q
  show Real.sqrt nR * _ = _
  rw [← Real.sqrt_mul hn.le, mul_div_cancel₀ _ hn.ne']

lemma s_sqrt_p (Q : Consts ι κ) {V : ℝ} (hV : 0 ≤ V) : Q.s * Real.sqrt (V / pR) = Real.sqrt (Q.α * V) := by
  have hn := nR_pos Q
  have hp := pR_pos Q
  show Real.sqrt nR * _ = _
  rw [← Real.sqrt_mul hn.le, ← np_ratio Q]
  congr 1; field_simp

/-- `V_β = Σ_ab ((Var Y^Q_L)^{1/2} + (Var Y^χ_L)^{1/2} + (α Var Y^Q_R)^{1/2} + (α Var Y^χ_R)^{1/2})`. -/
noncomputable def Vβ (F : IIDFam Q FL FR Λ N) (PL : Measure ΞL) (PR : Measure ΞR) : ℝ :=
  ∑ a, ∑ b, (Real.sqrt (variance (YQ FL F.C₀.QR a b) PL) + Real.sqrt (variance (Yχ FL F.C₀.QR a b) PL) +
    (Real.sqrt (Q.α * variance (YQ FR (Q.α • F.C₀.QL) a b) PR) +
      Real.sqrt (Q.α * variance (Yχ FR (Q.α • F.C₀.QL) a b) PR)))

lemma Vβ_nonneg (F : IIDFam Q FL FR Λ N) (PL : Measure ΞL) (PR : Measure ΞR) : 0 ≤ Vβ F PL PR :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => by positivity

section Ints

variable [Nonempty ι] [Nonempty κ] (F : IIDFam Q FL FR Λ N) (PL : Measure ΞL) (PR : Measure ΞR)
  [IsProbabilityMeasure PL] [IsProbabilityMeasure PR]
  (hg4L : Integrable (fun ξ => ‖FL.g ξ 0‖ ^ 4) PL) (hg4R : Integrable (fun ς => ‖FR.g ς 0‖ ^ 4) PR)
include hg4L hg4R

lemma tβ_int (a b : K) :
    Integrable (fun w => tβ F PL PR w a b) ((Measure.pi fun _ : ι => PL).prod (Measure.pi fun _ : κ => PR)) := by
  have i1 := (devLi_int (ι := ι) PL (memLp_YQ FL F.C₀.QR PL hg4L a b)).comp_fst (Measure.pi fun _ : κ => PR)
  have i2 := (devLi_int (ι := ι) PL (memLp_Yχ FL F.C₀.QR PL a b)).comp_fst (Measure.pi fun _ : κ => PR)
  have i3 := (devRi_int (κ := κ) PR (memLp_YQ FR (Q.α • F.C₀.QL) PR hg4R a b)).comp_snd
    (Measure.pi fun _ : ι => PL)
  have i4 := (devRi_int (κ := κ) PR (memLp_Yχ FR (Q.α • F.C₀.QL) PR a b)).comp_snd
    (Measure.pi fun _ : ι => PL)
  exact (i1.add i2).add (i3.add i4)

lemma tβ_mean (a b : K) :
    Q.s * ∫ w, tβ F PL PR w a b ∂((Measure.pi fun _ : ι => PL).prod (Measure.pi fun _ : κ => PR)) ≤
      Real.sqrt (variance (YQ FL F.C₀.QR a b) PL) + Real.sqrt (variance (Yχ FL F.C₀.QR a b) PL) +
        (Real.sqrt (Q.α * variance (YQ FR (Q.α • F.C₀.QL) a b) PR) +
          Real.sqrt (Q.α * variance (Yχ FR (Q.α • F.C₀.QL) a b) PR)) := by
  set μL := Measure.pi fun _ : ι => PL
  set μR := Measure.pi fun _ : κ => PR
  have m1 := memLp_YQ FL F.C₀.QR PL hg4L a b
  have m2 := memLp_Yχ FL F.C₀.QR PL a b
  have m3 := memLp_YQ FR (Q.α • F.C₀.QL) PR hg4R a b
  have m4 := memLp_Yχ FR (Q.α • F.C₀.QL) PR a b
  have i1 : Integrable (fun w : (ι → ΞL) × (κ → ΞR) => devLi PL (YQ FL F.C₀.QR a b) w.1) (μL.prod μR) :=
    (devLi_int (ι := ι) PL m1).comp_fst μR
  have i2 : Integrable (fun w : (ι → ΞL) × (κ → ΞR) => devLi PL (Yχ FL F.C₀.QR a b) w.1) (μL.prod μR) :=
    (devLi_int (ι := ι) PL m2).comp_fst μR
  have i3 : Integrable (fun w : (ι → ΞL) × (κ → ΞR) => devRi PR (YQ FR (Q.α • F.C₀.QL) a b) w.2) (μL.prod μR) :=
    (devRi_int (κ := κ) PR m3).comp_snd μL
  have i4 : Integrable (fun w : (ι → ΞL) × (κ → ΞR) => devRi PR (Yχ FR (Q.α • F.C₀.QL) a b) w.2) (μL.prod μR) :=
    (devRi_int (κ := κ) PR m4).comp_snd μL
  have i12 : Integrable (fun w : (ι → ΞL) × (κ → ΞR) =>
      devLi PL (YQ FL F.C₀.QR a b) w.1 + devLi PL (Yχ FL F.C₀.QR a b) w.1) (μL.prod μR) := i1.add i2
  have i34 : Integrable (fun w : (ι → ΞL) × (κ → ΞR) =>
      devRi PR (YQ FR (Q.α • F.C₀.QL) a b) w.2 + devRi PR (Yχ FR (Q.α • F.C₀.QL) a b) w.2) (μL.prod μR) :=
    i3.add i4
  have eL : ∀ Y : ΞL → ℝ, ∫ w, devLi PL Y w.1 ∂(μL.prod μR) = ∫ ξ, devLi PL Y ξ ∂μL := fun Y => by
    rw [integral_fun_fst]; simp
  have eR : ∀ Y : ΞR → ℝ, ∫ w, devRi PR Y w.2 ∂(μL.prod μR) = ∫ ς, devRi PR Y ς ∂μR := fun Y => by
    rw [integral_fun_snd]; simp
  have e : ∫ w, tβ F PL PR w a b ∂(μL.prod μR) =
      ∫ ξ, devLi PL (YQ FL F.C₀.QR a b) ξ ∂μL + ∫ ξ, devLi PL (Yχ FL F.C₀.QR a b) ξ ∂μL +
        (∫ ς, devRi PR (YQ FR (Q.α • F.C₀.QL) a b) ς ∂μR + ∫ ς, devRi PR (Yχ FR (Q.α • F.C₀.QL) a b) ς ∂μR) := by
    unfold tβ
    rw [integral_add i12 i34, integral_add i1 i2, integral_add i3 i4, eL, eL, eR, eR]
  have b1 : ∫ ξ, devLi PL (YQ FL F.C₀.QR a b) ξ ∂μL ≤ Real.sqrt (variance (YQ FL F.C₀.QR a b) PL / nR) :=
    avg_abs_dev (τ := ι) PL m1
  have b2 : ∫ ξ, devLi PL (Yχ FL F.C₀.QR a b) ξ ∂μL ≤ Real.sqrt (variance (Yχ FL F.C₀.QR a b) PL / nR) :=
    avg_abs_dev (τ := ι) PL m2
  have b3 : ∫ ς, devRi PR (YQ FR (Q.α • F.C₀.QL) a b) ς ∂μR ≤
      Real.sqrt (variance (YQ FR (Q.α • F.C₀.QL) a b) PR / pR) := avg_abs_dev (τ := κ) PR m3
  have b4 : ∫ ς, devRi PR (Yχ FR (Q.α • F.C₀.QL) a b) ς ∂μR ≤
      Real.sqrt (variance (Yχ FR (Q.α • F.C₀.QL) a b) PR / pR) := avg_abs_dev (τ := κ) PR m4
  have hs := Q.s_pos
  rw [e, ← s_sqrt_n Q (variance_nonneg _ _), ← s_sqrt_n Q (variance_nonneg _ _),
    ← s_sqrt_p Q (variance_nonneg _ _), ← s_sqrt_p Q (variance_nonneg _ _)]
  have := mul_le_mul_of_nonneg_left (add_le_add (add_le_add b1 b2) (add_le_add b3 b4)) hs.le
  linarith

lemma Sβ_int : Integrable (Sβ F PL PR) ((Measure.pi fun _ : ι => PL).prod (Measure.pi fun _ : κ => PR)) := by
  have := integrable_finsetSum univ fun a _ => integrable_finsetSum univ fun b _ =>
    tβ_int F PL PR hg4L hg4R a b
  refine this.congr (Filter.Eventually.of_forall fun w => ?_)
  simp [Sβ, Finset.sum_apply]

lemma Sβ_mean :
    Q.s * ∫ w, Sβ F PL PR w ∂((Measure.pi fun _ : ι => PL).prod (Measure.pi fun _ : κ => PR)) ≤ Vβ F PL PR := by
  unfold Sβ
  rw [integral_finsetSum _ fun a _ => integrable_finsetSum univ fun b _ => tβ_int F PL PR hg4L hg4R a b,
    Finset.mul_sum]
  refine sum_le_sum fun a _ => ?_
  rw [integral_finsetSum _ fun b _ => tβ_int F PL PR hg4L hg4R a b, Finset.mul_sum]
  exact sum_le_sum fun b _ => tβ_mean F PL PR hg4L hg4R a b

end Ints


/-- The truncation level of `‖∇f(0)‖`: `c₀ = (c_L² + c_R²/α)^{1/2}` with `c² = E‖∇f(0;ξ)‖² + 1`. -/
noncomputable def cG (Q : Consts ι κ) (FL : RowSide ΞL K) (FR : RowSide ΞR K) (PL : Measure ΞL)
    (PR : Measure ΞR) : ℝ :=
  Real.sqrt (Real.sqrt (∫ x, ‖FL.g x 0‖ ^ 2 ∂PL + 1) ^ 2 + Real.sqrt (∫ x, ‖FR.g x 0‖ ^ 2 ∂PR + 1) ^ 2 / Q.α)

/-- The bad-gradient term: `V_L/n + V_R/p`, `V = Var‖∇f(0;ξ)‖²`. -/
noncomputable def VG (FL : RowSide ΞL K) (FR : RowSide ΞR K) (PL : Measure ΞL) (PR : Measure ΞR) : ℝ :=
  variance (fun x => ‖FL.g x 0‖ ^ 2) PL / nR + variance (fun x => ‖FR.g x 0‖ ^ 2) PR / pR

/-- **`thm:obs-w2`(iii), mean error, random row inputs, `L`-rows** (annealed over the row inputs and `g`). For a
bounded `φ` (`|φ| ≤ M`) satisfying the record conditions of `cor:rowlaw`,
`|E φ̄(x₁) − E φ(ℓ*)| ≤ K_O(c₀, e^K(1 + V_β))/√n + 2M(V_L/n + V_R/p)`, where `E φ(ℓ*) = E_ξ Φ̄(ξ)`. -/
theorem joint_mean_L [Nonempty K] [Nonempty ι] [Nonempty κ] (F : IIDFam Q FL FR Λ N)
    (PL : Measure ΞL) (PR : Measure ΞR) [IsProbabilityMeasure PL] [IsProbabilityMeasure PR]
    (fp : PopFP F.C₀ Q FL FR PL PR)
    (hg4L : Integrable (fun ξ => ‖FL.g ξ 0‖ ^ 4) PL) (hg4R : Integrable (fun ς => ‖FR.g ς 0‖ ^ 4) PR)
    (φ : RowFn K) (hF1 : Real.sqrt 2 * φ.h₁ ≤ Q.φ₁) (hF2 : Real.sqrt 2 * φ.h₂ ≤ Q.φ₁)
    (hF3 : φ.h₂ ≤ Q.φ₂) {M : ℝ} (hM : ∀ y, |φ.φ y| ≤ M) :
    |∫ p, nR⁻¹ * ∑ i, φ.φ (rowL (Sum.inl i) ((F.m p.1).X (θs 1 p.2)))
        ∂(((Measure.pi fun _ : ι => PL).prod (Measure.pi fun _ : κ => PR)).prod γ) -
        ∫ x, Φbar FL F.C₀.QR φ x ∂PL| ≤
      KOE F.C₀ Q K (cG Q FL FR PL PR) (Real.exp (Kbc F.C₀ Q K (cG Q FL FR PL PR)) * (1 + Vβ F PL PR)) / Q.s +
        2 * M * VG (ι := ι) (κ := κ) FL FR PL PR := by
  set μL := Measure.pi fun _ : ι => PL
  set μR := Measure.pi fun _ : κ => PR
  set μW := μL.prod μR
  set cL := Real.sqrt (∫ x, ‖FL.g x 0‖ ^ 2 ∂PL + 1)
  set cR := Real.sqrt (∫ x, ‖FR.g x 0‖ ^ 2 ∂PR + 1)
  set c₀ := cG Q FL FR PL PR
  have hc₀ : 0 ≤ c₀ := Real.sqrt_nonneg _
  have hs := Q.s_pos
  have hn := nR_pos Q
  set Kb := Kbc F.C₀ Q K c₀
  obtain ⟨hA0, hB0⟩ := AO_BO_nonneg (K := K) F.C₀ Q hc₀
  set A := AO F.C₀ Q K c₀
  set B := BO F.C₀ Q K c₀
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  have heK := Real.exp_pos Kb
  -- the observable and its `g`-means
  set ζ : ℝ → ((ι → ΞL) × (κ → ΞR)) × (Fin (N + 1) → ℝ) → ℝ := fun s p =>
    nR⁻¹ * ∑ i, φ.φ (rowL (Sum.inl i) ((F.m p.1).X (θs s p.2))) with hζ
  have hζb : ∀ s p, |ζ s p| ≤ M := fun s p => by
    simp only [ζ]
    rw [abs_mul, abs_of_pos (inv_pos.2 hn)]
    calc nR⁻¹ * |∑ i, φ.φ (rowL (Sum.inl i) ((F.m p.1).X (θs s p.2)))| ≤ nR⁻¹ * ∑ _i : ι, M :=
          mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => hM _))
            (by positivity)
      _ = M := by rw [sum_const, card_univ, nsmul_eq_mul]; field_simp
  have hζi : ∀ s, Integrable (ζ s) (μW.prod γ) := fun s =>
    Integrable.of_bound (F.continuous_rowObs φ s).aestronglyMeasurable M
      (Filter.Eventually.of_forall fun p => by rw [Real.norm_eq_abs]; exact hζb s p)
  set E : ℝ → (ι → ΞL) × (κ → ΞR) → ℝ := fun s w => ∫ g, ζ s (w, g) ∂γ with hE
  have hEi : ∀ s, Integrable (E s) μW := fun s => (hζi s).integral_prod_left
  have hEb : ∀ s w, |E s w| ≤ M := fun s w => by
    have := norm_integral_le_of_norm_le_const (μ := γ) (f := fun g => ζ s (w, g)) (C := M)
      (Filter.Eventually.of_forall fun g => by rw [Real.norm_eq_abs]; exact hζb s (w, g))
    simpa [Real.norm_eq_abs] using this
  have hI1 : ∫ p, ζ 1 p ∂(μW.prod γ) = ∫ w, E 1 w ∂μW := integral_prod _ (hζi 1)
  have hE0 : ∀ w, E 0 w = nR⁻¹ * ∑ i, Φbar FL F.C₀.QR φ (w.1 i) := fun w => by
    have e := E_rows (F.R w) φ nR⁻¹ (univ.map ⟨Sum.inl, Sum.inl_injective⟩)
    simp only [Finset.sum_map, Function.Embedding.coeFn_mk] at e
    have e2 : ∀ i, ∫ g, φ.φ (xr (F.R w) (Sum.inl i) g) ∂γ = Φbar FL (F.C w).QR φ (w.1 i) := fun i => by
      simp_rw [xr_L (F.RI w)]
      refine (int_rowNoise (Φ := fun x z => φ.φ (FL.sol x z)) (cont_solφ FL φ) (w.1 i) _).trans ?_
      rw [noiseCov_L (F.C w)]; rfl
    simp_rw [e2, F.hQR w] at e
    exact e
  have hΦi : Integrable (Φbar FL F.C₀.QR φ) PL := (memLp_Φbar FL _ PL hg4L φ).integrable one_le_two
  have hI0 : ∫ w, E 0 w ∂μW = ∫ x, Φbar FL F.C₀.QR φ x ∂PL := by
    rw [integral_congr_ae (Filter.Eventually.of_forall hE0)]
    have := integral_fun_fst (μ := μL) (ν := μR) (fun ξ : ι → ΞL => nR⁻¹ * ∑ i, Φbar FL F.C₀.QR φ (ξ i))
    simp only [probReal_univ, one_smul] at this
    rw [this]
    exact int_avg PL hΦi
  -- the good event and the dominating function
  set G : Set ((ι → ΞL) × (κ → ΞR)) :=
    {w | ∑ i, ‖FL.g (w.1 i) 0‖ ^ 2 < cL ^ 2 * nR ∧ ∑ j, ‖FR.g (w.2 j) 0‖ ^ 2 < cR ^ 2 * pR}
  set T := toMeasurable μW Gᶜ
  have hT : MeasurableSet T := measurableSet_toMeasurable _ _
  set h : (ι → ΞL) × (κ → ΞR) → ℝ := fun w => (A + B * Real.exp Kb) / Q.s +
    B * Real.exp Kb * Sβ F PL PR w + 2 * M * T.indicator (fun _ => (1:ℝ)) w
  have hpt : ∀ w, |E 1 w - E 0 w| ≤ h w := by
    intro w
    have hind0 : 0 ≤ T.indicator (fun _ => (1:ℝ)) w := Set.indicator_nonneg (fun _ _ => zero_le_one) _
    have hS0 := Sβ_nonneg F PL PR w
    have hbase : 0 ≤ (A + B * Real.exp Kb) / Q.s := by positivity
    have hBS : 0 ≤ B * Real.exp Kb * Sβ F PL PR w := by positivity
    by_cases hw : w ∈ G
    · obtain ⟨hgL, hgR⟩ := hw
      have hf0 := gf0_of_rows Q (F.RI w) hc₀ (hg0_of (Q := Q) hgL hgR)
      have hD : 0 ≤ Q.s * ‖βv (F.C w) 0‖ := by positivity
      have h0 : ‖βv (F.C w) 0‖ ≤ (Q.s * ‖βv (F.C w) 0‖) * Q.s⁻¹ := le_of_eq (by field_simp)
      have hB := hB_of_start (F.H w) hc₀ hf0 hD h0
      have hm := rowmean_LE (F.H w) hc₀ hf0 hB φ hF1 hF2 hF3
      rw [F.KOE_eq, F.Kbc_eq, KOE_affine] at hm
      have hβ := beta0_Sβ F fp w
      calc |E 1 w - E 0 w| ≤ (A + B * ((1 + Q.s * ‖βv (F.C w) 0‖) * Real.exp Kb)) / Q.s := hm
        _ ≤ (A + B * ((1 + Q.s * Sβ F PL PR w) * Real.exp Kb)) / Q.s := by gcongr
        _ = (A + B * Real.exp Kb) / Q.s + B * Real.exp Kb * Sβ F PL PR w := by field_simp; ring
        _ ≤ h w := by simp only [h]; nlinarith
    · have hwT : w ∈ T := subset_toMeasurable _ _ hw
      have hi : T.indicator (fun _ => (1:ℝ)) w = 1 := Set.indicator_of_mem hwT _
      calc |E 1 w - E 0 w| ≤ |E 1 w| + |E 0 w| := abs_sub _ _
        _ ≤ 2 * M := by linarith [hEb 1 w, hEb 0 w]
        _ ≤ h w := by simp only [h, hi]; linarith
  have hSi := Sβ_int F PL PR hg4L hg4R
  have hindi : Integrable (T.indicator fun _ => (1:ℝ)) μW := (integrable_const (1:ℝ)).indicator hT
  have hint : ∫ w, h w ∂μW = (A + B * Real.exp Kb) / Q.s + B * Real.exp Kb * ∫ w, Sβ F PL PR w ∂μW +
      2 * M * μW.real T := by
    have j1 : Integrable (fun w : (ι → ΞL) × (κ → ΞR) => B * Real.exp Kb * Sβ F PL PR w) μW :=
      hSi.const_mul _
    have j2 : Integrable (fun w : (ι → ΞL) × (κ → ΞR) => 2 * M * T.indicator (fun _ => (1:ℝ)) w) μW :=
      hindi.const_mul _
    have j0 : Integrable (fun w : (ι → ΞL) × (κ → ΞR) =>
        (A + B * Real.exp Kb) / Q.s + B * Real.exp Kb * Sβ F PL PR w) μW := (integrable_const _).add j1
    simp only [h]
    rw [integral_add j0 j2, integral_add (integrable_const _) j1, integral_const, integral_const_mul,
      integral_const_mul, integral_indicator_const _ hT]
    simp
  have hhi : Integrable h μW := ((integrable_const _).add (hSi.const_mul _)).add (hindi.const_mul _)
  -- the probability of the bad gradient event
  have hbad : μW.real T ≤ VG (ι := ι) (κ := κ) FL FR PL PR := by
    have h1 : μW Gᶜ ≤ ENNReal.ofReal (variance (fun x => ‖FL.g x 0‖ ^ 2) PL / nR) +
        ENNReal.ofReal (variance (fun x => ‖FR.g x 0‖ ^ 2) PR / pR) :=
      (prod_bad_le μL μR (fun ξ => ∑ i, ‖FL.g (ξ i) 0‖ ^ 2 < cL ^ 2 * nR)
        (fun ς => ∑ j, ‖FR.g (ς j) 0‖ ^ 2 < cR ^ 2 * pR)).trans
        (add_le_add (grad_cheb (τ := ι) FL PL hg4L) (grad_cheb (τ := κ) FR PR hg4R))
    rw [← ENNReal.ofReal_add (div_nonneg (variance_nonneg _ _) (Nat.cast_nonneg _))
      (div_nonneg (variance_nonneg _ _) (Nat.cast_nonneg _))] at h1
    rw [measureReal_def, measure_toMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal (add_nonneg (div_nonneg (variance_nonneg _ _) (Nat.cast_nonneg _))
      (div_nonneg (variance_nonneg _ _) (Nat.cast_nonneg _))) h1
  have hSm := Sβ_mean F PL PR hg4L hg4R
  -- assembly
  have hmain : |∫ w, E 1 w ∂μW - ∫ w, E 0 w ∂μW| ≤ ∫ w, h w ∂μW := by
    rw [← integral_sub (hEi 1) (hEi 0)]
    refine (abs_integral_le_integral_abs).trans (integral_mono ((hEi 1).sub (hEi 0)).abs hhi hpt)
  rw [← hI0]
  change |∫ p, ζ 1 p ∂(μW.prod γ) - _| ≤ _
  rw [hI1]
  refine hmain.trans ?_
  rw [hint, KOE_affine]
  have hVβ := Vβ_nonneg F PL PR
  have e1 : B * Real.exp Kb * ∫ w, Sβ F PL PR w ∂μW =
      B * Real.exp Kb * (Q.s * ∫ w, Sβ F PL PR w ∂μW) / Q.s := by field_simp
  have e2 : (A + B * (Real.exp Kb * (1 + Vβ F PL PR))) / Q.s =
      (A + B * Real.exp Kb) / Q.s + B * Real.exp Kb * Vβ F PL PR / Q.s := by ring
  rw [e1, e2]
  have : B * Real.exp Kb * (Q.s * ∫ w, Sβ F PL PR w ∂μW) / Q.s ≤ B * Real.exp Kb * Vβ F PL PR / Q.s :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hSm (by positivity)) hs.le
  have := mul_le_mul_of_nonneg_left hbad (by positivity : (0:ℝ) ≤ 2 * M)
  linarith

/-- **`thm:obs-w2`(iii), mean error, random row inputs, `R`-rows** (annealed): the same bound with the target `E_ς Φ̄_R(ς) = E φ(ρ*)`. -/
theorem joint_mean_R [Nonempty K] [Nonempty ι] [Nonempty κ] (F : IIDFam Q FL FR Λ N)
    (PL : Measure ΞL) (PR : Measure ΞR) [IsProbabilityMeasure PL] [IsProbabilityMeasure PR]
    (fp : PopFP F.C₀ Q FL FR PL PR)
    (hg4L : Integrable (fun ξ => ‖FL.g ξ 0‖ ^ 4) PL) (hg4R : Integrable (fun ς => ‖FR.g ς 0‖ ^ 4) PR)
    (φ : RowFn K) (hF1 : Real.sqrt 2 * Real.sqrt Q.α * φ.h₁ ≤ Q.φ₁)
    (hF2 : Real.sqrt 2 * Q.α * φ.h₂ ≤ Q.φ₁) (hF3 : Q.α * φ.h₂ ≤ Q.φ₂) {M : ℝ} (hM : ∀ y, |φ.φ y| ≤ M) :
    |∫ p, pR⁻¹ * ∑ j, φ.φ (rowL (Sum.inr j) ((F.m p.1).X (θs 1 p.2)))
        ∂(((Measure.pi fun _ : ι => PL).prod (Measure.pi fun _ : κ => PR)).prod γ) -
        ∫ x, Φbar FR (Q.α • F.C₀.QL) φ x ∂PR| ≤
      KOE F.C₀ Q K (cG Q FL FR PL PR) (Real.exp (Kbc F.C₀ Q K (cG Q FL FR PL PR)) * (1 + Vβ F PL PR)) / Q.s +
        2 * M * VG (ι := ι) (κ := κ) FL FR PL PR := by
  set μL := Measure.pi fun _ : ι => PL
  set μR := Measure.pi fun _ : κ => PR
  set μW := μL.prod μR
  set cL := Real.sqrt (∫ x, ‖FL.g x 0‖ ^ 2 ∂PL + 1)
  set cR := Real.sqrt (∫ x, ‖FR.g x 0‖ ^ 2 ∂PR + 1)
  set c₀ := cG Q FL FR PL PR
  have hc₀ : 0 ≤ c₀ := Real.sqrt_nonneg _
  have hs := Q.s_pos
  have hn := nR_pos Q
  set Kb := Kbc F.C₀ Q K c₀
  obtain ⟨hA0, hB0⟩ := AO_BO_nonneg (K := K) F.C₀ Q hc₀
  set A := AO F.C₀ Q K c₀
  set B := BO F.C₀ Q K c₀
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  have heK := Real.exp_pos Kb
  -- the observable and its `g`-means
  set ζ : ℝ → ((ι → ΞL) × (κ → ΞR)) × (Fin (N + 1) → ℝ) → ℝ := fun s p =>
    pR⁻¹ * ∑ j, φ.φ (rowL (Sum.inr j) ((F.m p.1).X (θs s p.2))) with hζ
  have hζb : ∀ s p, |ζ s p| ≤ M := fun s p => by
    simp only [ζ]
    rw [abs_mul, abs_of_pos (inv_pos.2 (pR_pos Q))]
    calc pR⁻¹ * |∑ j, φ.φ (rowL (Sum.inr j) ((F.m p.1).X (θs s p.2)))| ≤ pR⁻¹ * ∑ _j : κ, M :=
          mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => hM _))
            (by positivity)
      _ = M := by have := pR_pos Q; rw [sum_const, card_univ, nsmul_eq_mul]; field_simp
  have hζi : ∀ s, Integrable (ζ s) (μW.prod γ) := fun s =>
    Integrable.of_bound (F.continuous_rowObsR φ s).aestronglyMeasurable M
      (Filter.Eventually.of_forall fun p => by rw [Real.norm_eq_abs]; exact hζb s p)
  set E : ℝ → (ι → ΞL) × (κ → ΞR) → ℝ := fun s w => ∫ g, ζ s (w, g) ∂γ with hE
  have hEi : ∀ s, Integrable (E s) μW := fun s => (hζi s).integral_prod_left
  have hEb : ∀ s w, |E s w| ≤ M := fun s w => by
    have := norm_integral_le_of_norm_le_const (μ := γ) (f := fun g => ζ s (w, g)) (C := M)
      (Filter.Eventually.of_forall fun g => by rw [Real.norm_eq_abs]; exact hζb s (w, g))
    simpa [Real.norm_eq_abs] using this
  have hI1 : ∫ p, ζ 1 p ∂(μW.prod γ) = ∫ w, E 1 w ∂μW := integral_prod _ (hζi 1)
  have hE0 : ∀ w, E 0 w = pR⁻¹ * ∑ j, Φbar FR (Q.α • F.C₀.QL) φ (w.2 j) := fun w => by
    have e := E_rows (F.R w) φ pR⁻¹ (univ.map ⟨Sum.inr, Sum.inr_injective⟩)
    simp only [Finset.sum_map, Function.Embedding.coeFn_mk] at e
    have e2 : ∀ j, ∫ g, φ.φ (xr (F.R w) (Sum.inr j) g) ∂γ = Φbar FR (Q.α • (F.C w).QL) φ (w.2 j) := fun j => by
      simp_rw [xr_R (F.RI w)]
      refine (int_rowNoise (Φ := fun x z => φ.φ (FR.sol x z)) (cont_solφ FR φ) (w.2 j) _).trans ?_
      rw [noiseCov_R (F.C w), np_ratio Q]; rfl
    simp_rw [e2, F.hQL w] at e
    exact e
  have hΦi : Integrable (Φbar FR (Q.α • F.C₀.QL) φ) PR := (memLp_Φbar FR _ PR hg4R φ).integrable one_le_two
  have hI0 : ∫ w, E 0 w ∂μW = ∫ x, Φbar FR (Q.α • F.C₀.QL) φ x ∂PR := by
    rw [integral_congr_ae (Filter.Eventually.of_forall hE0)]
    have := integral_fun_snd (μ := μL) (ν := μR) (fun ς : κ → ΞR => pR⁻¹ * ∑ j, Φbar FR (Q.α • F.C₀.QL) φ (ς j))
    simp only [probReal_univ, one_smul] at this
    rw [this]
    exact int_avg PR hΦi
  -- the good event and the dominating function
  set G : Set ((ι → ΞL) × (κ → ΞR)) :=
    {w | ∑ i, ‖FL.g (w.1 i) 0‖ ^ 2 < cL ^ 2 * nR ∧ ∑ j, ‖FR.g (w.2 j) 0‖ ^ 2 < cR ^ 2 * pR}
  set T := toMeasurable μW Gᶜ
  have hT : MeasurableSet T := measurableSet_toMeasurable _ _
  set h : (ι → ΞL) × (κ → ΞR) → ℝ := fun w => (A + B * Real.exp Kb) / Q.s +
    B * Real.exp Kb * Sβ F PL PR w + 2 * M * T.indicator (fun _ => (1:ℝ)) w
  have hpt : ∀ w, |E 1 w - E 0 w| ≤ h w := by
    intro w
    have hind0 : 0 ≤ T.indicator (fun _ => (1:ℝ)) w := Set.indicator_nonneg (fun _ _ => zero_le_one) _
    have hS0 := Sβ_nonneg F PL PR w
    have hbase : 0 ≤ (A + B * Real.exp Kb) / Q.s := by positivity
    have hBS : 0 ≤ B * Real.exp Kb * Sβ F PL PR w := by positivity
    by_cases hw : w ∈ G
    · obtain ⟨hgL, hgR⟩ := hw
      have hf0 := gf0_of_rows Q (F.RI w) hc₀ (hg0_of (Q := Q) hgL hgR)
      have hD : 0 ≤ Q.s * ‖βv (F.C w) 0‖ := by positivity
      have h0 : ‖βv (F.C w) 0‖ ≤ (Q.s * ‖βv (F.C w) 0‖) * Q.s⁻¹ := le_of_eq (by field_simp)
      have hB := hB_of_start (F.H w) hc₀ hf0 hD h0
      have hm := rowmean_RE (F.H w) hc₀ hf0 hB φ hF1 hF2 hF3
      rw [F.KOE_eq, F.Kbc_eq, KOE_affine] at hm
      have hβ := beta0_Sβ F fp w
      calc |E 1 w - E 0 w| ≤ (A + B * ((1 + Q.s * ‖βv (F.C w) 0‖) * Real.exp Kb)) / Q.s := hm
        _ ≤ (A + B * ((1 + Q.s * Sβ F PL PR w) * Real.exp Kb)) / Q.s := by gcongr
        _ = (A + B * Real.exp Kb) / Q.s + B * Real.exp Kb * Sβ F PL PR w := by field_simp; ring
        _ ≤ h w := by simp only [h]; nlinarith
    · have hwT : w ∈ T := subset_toMeasurable _ _ hw
      have hi : T.indicator (fun _ => (1:ℝ)) w = 1 := Set.indicator_of_mem hwT _
      calc |E 1 w - E 0 w| ≤ |E 1 w| + |E 0 w| := abs_sub _ _
        _ ≤ 2 * M := by linarith [hEb 1 w, hEb 0 w]
        _ ≤ h w := by simp only [h, hi]; linarith
  have hSi := Sβ_int F PL PR hg4L hg4R
  have hindi : Integrable (T.indicator fun _ => (1:ℝ)) μW := (integrable_const (1:ℝ)).indicator hT
  have hint : ∫ w, h w ∂μW = (A + B * Real.exp Kb) / Q.s + B * Real.exp Kb * ∫ w, Sβ F PL PR w ∂μW +
      2 * M * μW.real T := by
    have j1 : Integrable (fun w : (ι → ΞL) × (κ → ΞR) => B * Real.exp Kb * Sβ F PL PR w) μW :=
      hSi.const_mul _
    have j2 : Integrable (fun w : (ι → ΞL) × (κ → ΞR) => 2 * M * T.indicator (fun _ => (1:ℝ)) w) μW :=
      hindi.const_mul _
    have j0 : Integrable (fun w : (ι → ΞL) × (κ → ΞR) =>
        (A + B * Real.exp Kb) / Q.s + B * Real.exp Kb * Sβ F PL PR w) μW := (integrable_const _).add j1
    simp only [h]
    rw [integral_add j0 j2, integral_add (integrable_const _) j1, integral_const, integral_const_mul,
      integral_const_mul, integral_indicator_const _ hT]
    simp
  have hhi : Integrable h μW := ((integrable_const _).add (hSi.const_mul _)).add (hindi.const_mul _)
  -- the probability of the bad gradient event
  have hbad : μW.real T ≤ VG (ι := ι) (κ := κ) FL FR PL PR := by
    have h1 : μW Gᶜ ≤ ENNReal.ofReal (variance (fun x => ‖FL.g x 0‖ ^ 2) PL / nR) +
        ENNReal.ofReal (variance (fun x => ‖FR.g x 0‖ ^ 2) PR / pR) :=
      (prod_bad_le μL μR (fun ξ => ∑ i, ‖FL.g (ξ i) 0‖ ^ 2 < cL ^ 2 * nR)
        (fun ς => ∑ j, ‖FR.g (ς j) 0‖ ^ 2 < cR ^ 2 * pR)).trans
        (add_le_add (grad_cheb (τ := ι) FL PL hg4L) (grad_cheb (τ := κ) FR PR hg4R))
    rw [← ENNReal.ofReal_add (div_nonneg (variance_nonneg _ _) (Nat.cast_nonneg _))
      (div_nonneg (variance_nonneg _ _) (Nat.cast_nonneg _))] at h1
    rw [measureReal_def, measure_toMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal (add_nonneg (div_nonneg (variance_nonneg _ _) (Nat.cast_nonneg _))
      (div_nonneg (variance_nonneg _ _) (Nat.cast_nonneg _))) h1
  have hSm := Sβ_mean F PL PR hg4L hg4R
  -- assembly
  have hmain : |∫ w, E 1 w ∂μW - ∫ w, E 0 w ∂μW| ≤ ∫ w, h w ∂μW := by
    rw [← integral_sub (hEi 1) (hEi 0)]
    refine (abs_integral_le_integral_abs).trans (integral_mono ((hEi 1).sub (hEi 0)).abs hhi hpt)
  rw [← hI0]
  change |∫ p, ζ 1 p ∂(μW.prod γ) - _| ≤ _
  rw [hI1]
  refine hmain.trans ?_
  rw [hint, KOE_affine]
  have hVβ := Vβ_nonneg F PL PR
  have e1 : B * Real.exp Kb * ∫ w, Sβ F PL PR w ∂μW =
      B * Real.exp Kb * (Q.s * ∫ w, Sβ F PL PR w ∂μW) / Q.s := by field_simp
  have e2 : (A + B * (Real.exp Kb * (1 + Vβ F PL PR))) / Q.s =
      (A + B * Real.exp Kb) / Q.s + B * Real.exp Kb * Vβ F PL PR / Q.s := by ring
  rw [e1, e2]
  have : B * Real.exp Kb * (Q.s * ∫ w, Sβ F PL PR w ∂μW) / Q.s ≤ B * Real.exp Kb * Vβ F PL PR / Q.s :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hSm (by positivity)) hs.le
  have := mul_le_mul_of_nonneg_left hbad (by positivity : (0:ℝ) ≤ 2 * M)
  linarith

end FrozenCGMT.Bridge
