/-
`thm:main` (first display) with `lem:apriori` discharged and `lem:var` taken entrywise.

* `Tv_eq`: in coordinates `Σ_c ‖n_c‖² = tr 𝒢(Q) = n(tr Q_L + tr Q_R)`, so `apriori3`/`apriori4` apply.
* `combined_var`: per-entry variance bounds `Var(Γ_ab), Var(χ_ab) ≤ V/n` give
  `(E‖δχ‖²)^{1/2}, (E‖Δ‖²)^{1/2} ≤ C_v(‖β(s)‖ + n^{-1/2})` (the triangle-inequality step after `lem:var`).
* `frozen_comparison_var`: the bound of `frozen_comparison` under `‖∇f(0)‖ ≤ c₀√n` and the entrywise
  variance bounds.
-/
import FrozenCGMT.Frozen.MainThm
import FrozenCGMT.Frozen.Apriori

open Matrix Finset RealInnerProductSpace FrozenCGMT.Gauss MeasureTheory WithLp

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxSynthPendingDepth 3

namespace FrozenCGMT.Bridge

open FrozenCGMT.Est (Emat bd Smat Wmat Somat Rmat χL χR ΓL ΓR D4m Sym3 wv vn OpLe TriB QuadB fro Consts)

variable {ι κ K : Type*} [Fintype ι] [Fintype κ] [Fintype K]
  [DecidableEq ι] [DecidableEq κ] [DecidableEq K]

local notation "Ix" => (ι ⊕ κ) × K
local notation "Sp" => EuclideanSpace ℝ ((ι ⊕ κ) × K)
local notation "nR" => (Fintype.card ι : ℝ)
local notation "pR" => (Fintype.card κ : ℝ)
local notation "𝔾[" m' "]" => Gm (ι := ι) (κ := κ) (K := K) m'

variable {N : ℕ} {Λ : Type*} [Fintype Λ]

local notation "γ" => gaussPi (N + 1)
local notation "θs" => Frozen.Core.thS

/-! ### `tr 𝒢(Q)` -/

lemma trace_bd' (A B : Matrix K K ℝ) :
    trace (bd (ι := ι) (κ := κ) A B) = nR * trace A + pR * trace B := by
  simp only [trace, diag_apply, Fintype.sum_prod_type, Fintype.sum_sum_type, bd, if_true,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

lemma Tv_eq {m : Frozen.Model Sp N} (C : Coords m Λ) {Q : Consts ι κ} :
    Tv m.nv = nR * (trace C.QR + trace C.QL) := by
  have hp := pR_pos Q
  have h1 : Tv m.nv = ∑ l, ‖(toLp 2 (C.w l) : Sp)‖ ^ 2 := by
    unfold Tv
    rw [← C.e.symm.sum_comp, Fintype.sum_sum_type]
    simp [C.hnX, C.hnψ]
  have h2 : ∀ l, ‖(toLp 2 (C.w l) : Sp)‖ ^ 2 = trace (vecMulVec (C.w l) (C.w l)) := fun l => by
    rw [← vn_ofLp, ofLp_toLp, Est.vn_sq']
    simp [trace, vecMulVec_apply, sq]
  rw [h1]; simp_rw [h2]
  rw [← trace_sum, C.hw, trace_bd', trace_smul, smul_eq_mul]
  field_simp

/-! ### Entries -/

/-- The entry functions `Γ_L, Γ_R, χ_L, χ_R` at `(a, b)`. -/
noncomputable def ent (m : Frozen.Model Sp N) (i : Fin 4 × K × K) (θ : Frozen.Par N) : ℝ :=
  ![ΓL (ofLp (m.X θ)) i.2.1 i.2.2, ΓR (ofLp (m.X θ)) i.2.1 i.2.2, χL (𝔾[m] θ) i.2.1 i.2.2,
    χR (𝔾[m] θ) i.2.1 i.2.2] i.1

lemma βv_ent {m : Frozen.Model Sp N} (C : Coords m Λ) (s : ℝ) (i : Fin 4 × K × K) :
    βv C s i = (∫ g, ent m i (θs s g) ∂γ) - tgt C i := by
  obtain ⟨j, a, b⟩ := i
  fin_cases j
  · exact (βv_0 C s a b).trans (by simp [ent, tgt])
  · exact (βv_1 C s a b).trans (by simp [ent, tgt])
  · exact (βv_2 C s a b).trans (by simp [ent, tgt])
  · exact (βv_3 C s a b).trans (by simp [ent, tgt])

lemma continuous_G {m : Frozen.Model Sp N} (s : ℝ) : Continuous fun g => 𝔾[m] (θs s g) :=
  continuous_mat.comp (m.contDiff_HiX.continuous.comp (Frozen.Core.continuous_th _ _))

lemma continuous_x {m : Frozen.Model Sp N} (s : ℝ) : Continuous fun g => ofLp (m.X (θs s g)) :=
  (PiLp.continuous_ofLp 2 _).comp (m.contDiff_X.continuous.comp (Frozen.Core.continuous_th _ _))

lemma continuous_ent {m : Frozen.Model Sp N} (s : ℝ) (i : Fin 4 × K × K) :
    Continuous fun g => ent m i (θs s g) := by
  obtain ⟨j, a, b⟩ := i
  have hx := continuous_x (m := m) s
  have hG := continuous_G (m := m) s
  have hx' : ∀ y : Ix, Continuous fun g => ofLp (m.X (θs s g)) y := fun y => continuous_apply y |>.comp hx
  have hG' : ∀ y y' : Ix, Continuous fun g => 𝔾[m] (θs s g) y y' := fun y y' =>
    (continuous_apply y').comp ((continuous_apply y).comp hG)
  fin_cases j
  · show Continuous fun g => nR⁻¹ * ∑ i, ofLp (m.X (θs s g)) (Sum.inl i, a) * ofLp (m.X (θs s g)) (Sum.inl i, b)
    exact continuous_const.mul (continuous_finsetSum _ fun i _ => (hx' _).mul (hx' _))
  · show Continuous fun g => pR⁻¹ * ∑ j, ofLp (m.X (θs s g)) (Sum.inr j, a) * ofLp (m.X (θs s g)) (Sum.inr j, b)
    exact continuous_const.mul (continuous_finsetSum _ fun i _ => (hx' _).mul (hx' _))
  · show Continuous fun g => nR⁻¹ * ∑ i, 𝔾[m] (θs s g) (Sum.inl i, a) (Sum.inl i, b)
    exact continuous_const.mul (continuous_finsetSum _ fun i _ => hG' _ _)
  · show Continuous fun g => pR⁻¹ * ∑ j, 𝔾[m] (θs s g) (Sum.inr j, a) (Sum.inr j, b)
    exact continuous_const.mul (continuous_finsetSum _ fun i _ => hG' _ _)

lemma abs_ent_le {m : Frozen.Model Sp N} (i : Fin 4 × K × K) (θ : Frozen.Par N) :
    |ent m i θ| ≤ ‖m.X θ‖ ^ 2 + m.μ⁻¹ := by
  obtain ⟨j, a, b⟩ := i
  have hG : OpLe (𝔾[m] θ) m.μ⁻¹ := opLe_mat (m.norm_HiX_le θ)
  have hc : 0 ≤ m.μ⁻¹ := inv_nonneg.2 m.hμ.le
  have h1 := sq_nonneg ‖m.X θ‖
  fin_cases j
  · have := abs_ΓL_le (ofLp (m.X θ)) a b; rw [vn_ofLp] at this
    show |ΓL _ a b| ≤ _; linarith
  · have := abs_ΓR_le (ofLp (m.X θ)) a b; rw [vn_ofLp] at this
    show |ΓR _ a b| ≤ _; linarith
  · have := abs_χL_le hc hG a b; show |χL _ a b| ≤ _; linarith
  · have := abs_χR_le hc hG a b; show |χR _ a b| ≤ _; linarith

lemma pg_ent {m : Frozen.Model Sp N} (s : ℝ) (i : Fin 4 × K × K) :
    PolyGrowth fun g => ent m i (θs s g) := by
  have : PolyGrowth fun g => ‖m.X (θs s g)‖ ^ 2 + m.μ⁻¹ :=
    (((m.pg_X (Real.sqrt s) (Real.sqrt (1 - s))).pow 2).add (polyGrowth_const _))
  exact this.of_le fun g => abs_ent_le i _

lemma int_ent {m : Frozen.Model Sp N} (s : ℝ) (i : Fin 4 × K × K) :
    Integrable (fun g => ent m i (θs s g)) γ :=
  (pg_ent s i).integrable (continuous_ent s i).aestronglyMeasurable

lemma int_ent_sq {m : Frozen.Model Sp N} (s : ℝ) (i : Fin 4 × K × K) (c : ℝ) :
    Integrable (fun g => (ent m i (θs s g) - c) ^ 2) γ :=
  (((pg_ent (m := m) s i).add (polyGrowth_const (-c))).pow 2 |>.of_le fun g => by
      rw [sub_eq_add_neg, abs_of_nonneg (sq_nonneg _)]) |>.integrable
    (((continuous_ent s i).sub continuous_const).pow 2).aestronglyMeasurable

/-- `E(X - c)² = Var X + (EX - c)²`. -/
lemma sq_dev {X : (Fin (N + 1) → ℝ) → ℝ} (hX : Integrable X γ) (hX2 : Integrable (fun g => X g ^ 2) γ)
    (c : ℝ) :
    ∫ g, (X g - c) ^ 2 ∂γ = (∫ g, X g ^ 2 ∂γ - (∫ g, X g ∂γ) ^ 2) + (∫ g, X g ∂γ - c) ^ 2 := by
  have e : (fun g => (X g - c) ^ 2) = fun g => X g ^ 2 + ((-2 * c) * X g + c ^ 2) := by
    funext g; ring
  have h1 : Integrable (fun g => (-2 * c) * X g + c ^ 2) γ := (hX.const_mul _).add (integrable_const _)
  rw [e, integral_add hX2 h1, integral_add (hX.const_mul _) (integrable_const _), integral_const_mul]
  simp; ring

lemma int_ent_sq' {m : Frozen.Model Sp N} (s : ℝ) (i : Fin 4 × K × K) :
    Integrable (fun g => ent m i (θs s g) ^ 2) γ := by
  simpa using int_ent_sq (m := m) s i 0

/-- The constant of the triangle-inequality step. -/
noncomputable def Cvar (Q : Consts ι κ) (K : Type*) [Fintype K] (V : ℝ) : ℝ :=
  Real.sqrt (2 * Fintype.card K ^ 2 * (1 + Q.α ^ 2)) * (1 + Real.sqrt V)

lemma np_eq (Q : Consts ι κ) : nR / pR = Q.α := by
  have := pR_pos Q; rw [Q.hnp]; field_simp

/-- **The step after `lem:var`**: `E‖D‖² ≤ 2k²(1+α²)(V/n + ‖β‖²)` for `D = δχ` or `Δ`. -/
theorem combined_aux {m : Frozen.Model Sp N} (C : Coords m Λ) {Q : Consts ι κ} (s : ℝ)
    {V : ℝ} (hV : 0 ≤ V) (j₁ j₂ : Fin 4)
    (hvar : ∀ i : Fin 4 × K × K, ∫ g, ent m i (θs s g) ^ 2 ∂γ - (∫ g, ent m i (θs s g) ∂γ) ^ 2 ≤ V / nR)
    {D : Frozen.Par N → ℝ}
    (hD : ∀ θ, D θ = fro (fun a b => ent m (j₁, a, b) θ - tgt C (j₁, a, b)) +
      nR / pR * fro (fun a b => ent m (j₂, a, b) θ - tgt C (j₂, a, b)))
    (hDc : Continuous fun g => D (θs s g)) :
    Real.sqrt (∫ g, D (θs s g) ^ 2 ∂γ) ≤ Cvar Q K V * (‖βv C s‖ + Q.s⁻¹) := by
  have hn := nR_pos Q
  set b := ‖βv C s‖
  have hb : 0 ≤ b := norm_nonneg _
  set dv : Fin 4 × K × K → (Fin (N + 1) → ℝ) → ℝ := fun i g => (ent m i (θs s g) - tgt C i) ^ 2
  -- each entry
  have hE : ∀ i, ∫ g, dv i g ∂γ ≤ V / nR + b ^ 2 := fun i => by
    simp only [dv]
    rw [sq_dev (int_ent s i) (int_ent_sq' s i), ← βv_ent]
    have h1 := hvar i
    have h2 : (βv C s i) ^ 2 ≤ b ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) ((Real.norm_eq_abs _).symm.le.trans
        (norm_le_pi_norm (βv C s) i)) 2
    linarith
  -- pointwise
  have hpt : ∀ g, D (θs s g) ^ 2 ≤ 2 * ∑ a, ∑ b', dv (j₁, a, b') g +
      2 * Q.α ^ 2 * ∑ a, ∑ b', dv (j₂, a, b') g := fun g => by
    rw [hD, np_eq Q]
    set A := fro (fun a b => ent m (j₁, a, b) (θs s g) - tgt C (j₁, a, b))
    set B := fro (fun a b => ent m (j₂, a, b) (θs s g) - tgt C (j₂, a, b))
    have hA : A ^ 2 = ∑ a, ∑ b', dv (j₁, a, b') g := by
      simp only [A, fro, Est.froSq, dv]; exact Real.sq_sqrt (by positivity)
    have hB : B ^ 2 = ∑ a, ∑ b', dv (j₂, a, b') g := by
      simp only [B, fro, Est.froSq, dv]; exact Real.sq_sqrt (by positivity)
    rw [← hA, ← hB]
    nlinarith [sq_nonneg (A - Q.α * B)]
  have hint : ∀ i, Integrable (dv i) γ := fun i => int_ent_sq s i _
  have hsum : ∀ j, Integrable (fun g => ∑ a, ∑ b', dv (j, a, b') g) γ := fun j =>
    integrable_finsetSum _ fun a _ => integrable_finsetSum _ fun b' _ => hint _
  have hDint : Integrable (fun g => D (θs s g) ^ 2) γ := by
    refine Integrable.mono' (((hsum j₁).const_mul 2).add ((hsum j₂).const_mul (2 * Q.α ^ 2)))
      (hDc.pow 2).aestronglyMeasurable (Filter.Eventually.of_forall fun g => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hpt g
  have hk : (∑ a : K, ∑ b' : K, (V / nR + b ^ 2)) = Fintype.card K ^ 2 * (V / nR + b ^ 2) := by
    simp [Finset.sum_const, Finset.card_univ]; ring
  have hsumE : ∀ j, ∫ g, ∑ a, ∑ b', dv (j, a, b') g ∂γ ≤ Fintype.card K ^ 2 * (V / nR + b ^ 2) :=
    fun j => by
      rw [integral_finsetSum _ fun a _ => integrable_finsetSum _ fun b' _ => hint _, ← hk]
      refine sum_le_sum fun a _ => ?_
      rw [integral_finsetSum _ fun b' _ => hint _]
      exact sum_le_sum fun b' _ => hE _
  have hI : ∫ g, D (θs s g) ^ 2 ∂γ ≤
      2 * Fintype.card K ^ 2 * (1 + Q.α ^ 2) * (V / nR + b ^ 2) := by
    have hR : Integrable (fun g => 2 * ∑ a, ∑ b', dv (j₁, a, b') g +
        2 * Q.α ^ 2 * ∑ a, ∑ b', dv (j₂, a, b') g) γ :=
      ((hsum j₁).const_mul 2).add ((hsum j₂).const_mul (2 * Q.α ^ 2))
    refine (integral_mono hDint hR hpt).trans ?_
    rw [integral_add ((hsum j₁).const_mul 2) ((hsum j₂).const_mul _), integral_const_mul,
      integral_const_mul]
    have := hsumE j₁; have := hsumE j₂
    have : 0 ≤ Q.α ^ 2 := sq_nonneg _
    nlinarith
  -- square roots
  have hsV : Real.sqrt (V / nR) = Real.sqrt V * Q.s⁻¹ := by
    rw [Real.sqrt_div' _ hn.le, div_eq_mul_inv]; rfl
  have hsi : 0 ≤ Q.s⁻¹ := inv_nonneg.2 (Real.sqrt_nonneg _)
  have hsq : Real.sqrt (V / nR + b ^ 2) ≤ Real.sqrt V * Q.s⁻¹ + b := by
    rw [Real.sqrt_le_left (by positivity)]
    · have : 0 ≤ Real.sqrt V * Q.s⁻¹ * b := by positivity
      have h := Real.sq_sqrt (div_nonneg hV hn.le)
      rw [hsV] at h
      nlinarith
  calc Real.sqrt (∫ g, D (θs s g) ^ 2 ∂γ) ≤
        Real.sqrt (2 * Fintype.card K ^ 2 * (1 + Q.α ^ 2) * (V / nR + b ^ 2)) := Real.sqrt_le_sqrt hI
    _ = Real.sqrt (2 * Fintype.card K ^ 2 * (1 + Q.α ^ 2)) * Real.sqrt (V / nR + b ^ 2) :=
        Real.sqrt_mul (by positivity) _
    _ ≤ Real.sqrt (2 * Fintype.card K ^ 2 * (1 + Q.α ^ 2)) * (Real.sqrt V * Q.s⁻¹ + b) :=
        mul_le_mul_of_nonneg_left hsq (Real.sqrt_nonneg _)
    _ ≤ Cvar Q K V * (b + Q.s⁻¹) := by
        unfold Cvar
        rw [mul_assoc (Real.sqrt _)]
        refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
        have := Real.sqrt_nonneg V
        nlinarith [mul_nonneg this hb, mul_nonneg this hsi]

/-- **`thm:main`, first display**, with `lem:apriori` proved and `lem:var` taken entrywise:
if `‖∇f(0)‖ ≤ c₀√n`, every entry of `Γ_{L,R}(x_s)`, `χ_{L,R}(H_s⁻¹)` has variance at most `V/n`, and
`β(0) = 0`, then `‖β(s)‖ ≤ n^{-1/2}(e^{Ks} − 1)` on `[0,1]`, with `K` depending only on the constants. -/
theorem frozen_comparison_var [Nonempty K] {m : Frozen.Model Sp N} {C : Coords m Λ}
    {Q : Consts ι κ} (H : MHyps C Q) (g4 : PolyGrowth (fun z : Sp => ‖m.D4 z‖))
    {c₀ V : ℝ} (hc₀ : 0 ≤ c₀) (hf0 : ‖m.gf 0‖ ≤ c₀ * Real.sqrt nR) (hV : 0 ≤ V)
    (hvar : ∀ s ∈ Set.Ioo (0:ℝ) 1, ∀ i : Fin 4 × K × K,
      ∫ g, ent m i (θs s g) ^ 2 ∂γ - (∫ g, ent m i (θs s g) ∂γ) ^ 2 ≤ V / nR)
    (h0 : βv C 0 = 0) :
    let M := Frozen.Model.M4 m.μ c₀ (trace C.QR + trace C.QL)
    ∀ s ∈ Set.Icc (0:ℝ) 1, ‖βv C s‖ ≤ Q.s⁻¹ * (Real.exp (Kc Q K M M (Cvar Q K V) * s) - 1) := by
  intro M
  have hn := nR_pos Q
  have hμ := m.hμ
  have hT : Tv m.nv ≤ (trace C.QR + trace C.QL) * nR := by rw [Tv_eq C (Q := Q), mul_comm]
  have hM : 0 ≤ M := by
    simp only [M, Frozen.Model.M4]
    have : 0 ≤ (1 + c₀ / m.μ) := by positivity
    positivity
  have hCv : 0 ≤ Cvar Q K V := by unfold Cvar; positivity
  refine frozen_comparison H g4 hM hCv (fun s hs => ?_) (fun s hs => ?_) (fun s hs => ?_)
    (fun s hs => ?_) h0
  · exact m.apriori3 hn hc₀ hf0 hT (Set.Ioo_subset_Icc_self hs)
  · exact m.apriori4 hn hc₀ hf0 hT (Set.Ioo_subset_Icc_self hs)
  · refine combined_aux C s hV 3 2 (hvar s hs) (D := fun θ => eχ C (𝔾[m] θ)) (fun θ => rfl) ?_
    exact (continuous_eχ C).comp (continuous_G s)
  · refine combined_aux C s hV 1 0 (hvar s hs) (D := fun θ => eΔ C (ofLp (m.X θ))) (fun θ => rfl) ?_
    exact (continuous_eΔ C).comp (continuous_x s)

/-- `frozen_comparison_var` from a nonzero start. -/
theorem frozen_comparison_var_start [Nonempty K] {m : Frozen.Model Sp N} {C : Coords m Λ}
    {Q : Consts ι κ} (H : MHyps C Q) (g4 : PolyGrowth (fun z : Sp => ‖m.D4 z‖))
    {c₀ V : ℝ} (hc₀ : 0 ≤ c₀) (hf0 : ‖m.gf 0‖ ≤ c₀ * Real.sqrt nR) (hV : 0 ≤ V)
    (hvar : ∀ s ∈ Set.Ioo (0:ℝ) 1, ∀ i : Fin 4 × K × K,
      ∫ g, ent m i (θs s g) ^ 2 ∂γ - (∫ g, ent m i (θs s g) ∂γ) ^ 2 ≤ V / nR) :
    let M := Frozen.Model.M4 m.μ c₀ (trace C.QR + trace C.QL)
    ∀ s ∈ Set.Icc (0:ℝ) 1, ‖βv C s‖ + Q.s⁻¹ ≤
      (‖βv C 0‖ + Q.s⁻¹) * Real.exp (Kc Q K M M (Cvar Q K V) * s) := by
  intro M
  have hn := nR_pos Q
  have hμ := m.hμ
  have hT : Tv m.nv ≤ (trace C.QR + trace C.QL) * nR := by rw [Tv_eq C (Q := Q), mul_comm]
  have hM : 0 ≤ M := by
    simp only [M, Frozen.Model.M4]
    have : 0 ≤ (1 + c₀ / m.μ) := by positivity
    positivity
  have hCv : 0 ≤ Cvar Q K V := by unfold Cvar; positivity
  refine frozen_comparison_start H g4 hM hCv (fun s hs => ?_) (fun s hs => ?_) (fun s hs => ?_)
    (fun s hs => ?_)
  · exact m.apriori3 hn hc₀ hf0 hT (Set.Ioo_subset_Icc_self hs)
  · exact m.apriori4 hn hc₀ hf0 hT (Set.Ioo_subset_Icc_self hs)
  · refine combined_aux C s hV 3 2 (hvar s hs) (D := fun θ => eχ C (𝔾[m] θ)) (fun θ => rfl) ?_
    exact (continuous_eχ C).comp (continuous_G s)
  · refine combined_aux C s hV 1 0 (hvar s hs) (D := fun θ => eΔ C (ofLp (m.X θ))) (fun θ => rfl) ?_
    exact (continuous_eΔ C).comp (continuous_x s)

end FrozenCGMT.Bridge
