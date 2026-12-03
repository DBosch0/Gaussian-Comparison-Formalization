/-
**`E‖Δ‖⁴ = O(n⁻²)`** for the causal case (with row-local variables and a random bound on `‖H⁻¹‖`).

`Δ` is the deviation of the Gram matrices from `(Q_L, Q_R)`. `lem:var` bounds its second moment. Here its fourth moment
is bounded with `gaussian_poincare4`, `gradΦ_W` (`|∇Γ|² ≤ K_Φ W⁴/n`) and the eighth moment of `W`. `obsC_general` uses
this to get `thm:obs` with the `L²` norm of `∇²ζ`, as stated in the paper, although `‖H⁻¹‖` is random.
-/
import FrozenCGMT.Mask.Obs
import FrozenCGMT.Gaussian.Poincare4

open Matrix Finset RealInnerProductSpace FrozenCGMT.Gauss MeasureTheory WithLp

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxSynthPendingDepth 3

namespace FrozenCGMT.Mask

open FrozenCGMT.Bridge
open FrozenCGMT.Est (χL χR ΓL ΓR vn OpLe fro Consts)

variable {ι κ K : Type*} [Fintype ι] [Fintype κ] [Fintype K]
  [DecidableEq ι] [DecidableEq κ] [DecidableEq K]

local notation "Sp" => EuclideanSpace ℝ ((ι ⊕ κ) × K)
local notation "nR" => (Fintype.card ι : ℝ)
local notation "pR" => (Fintype.card κ : ℝ)

variable {N : ℕ} {Λ : Type*} [Fintype Λ] {A : Finset K}
variable {m : Frozen.Core (EuclideanSpace ℝ ((ι ⊕ κ) × K)) N}
variable {C : MCoords m A Λ} {Q : Consts ι κ}

local notation "γ" => gaussPi (N + 1)
local notation "θs" => Frozen.Core.thS

/-- The fourth moment of an observable with the bounds of `CHyps`: `E (Φ − E Φ)⁴ ≤ 18 K_Φ² M₈/n²`. -/
theorem obsC_four {P : Sp →L[ℝ] Sp} {o : Frozen.Obs Sp} (O : CHyps C Q P o) {s M₈ : ℝ}
    (hs : s ∈ Set.Icc (0:ℝ) 1) (h8 : ∫ g, Wt m (θs s g) ^ 8 ∂γ ≤ M₈) :
    ∫ g, (o.Φ (m.X (θs s g)) - ∫ g', o.Φ (m.X (θs s g')) ∂γ) ^ 4 ∂γ ≤ 18 * (KΦC C Q ^ 2 * M₈ / nR ^ 2) := by
  obtain ⟨b1, b2⟩ := sqrt_s_le hs
  have hn := nR_pos Q
  set a := Real.sqrt s with ha
  set b := Real.sqrt (1 - s) with hb
  have hP := gaussian_poincare4 (m.contDiff_FΦ o a b) (m.pg_FΦ o a b)
    (fun c => by rw [m.pd_FΦ o a b c]; exact m.pg_FΦd o a b c)
    (fun c c' => by rw [m.pd_FΦ o a b c]; exact m.pg_FΦdd o a b c c')
  simp only [m.pd_FΦ o a b] at hP
  refine hP.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  have hW := (pg_Wt_s m s 8).integrable (continuous_Wt_s m s 8).aestronglyMeasurable
  have hpt : ∀ g, (∑ c, m.FΦd o a b c g ^ 2) ^ 2 ≤ KΦC C Q ^ 2 / nR ^ 2 * Wt m (θs s g) ^ 8 := fun g => by
    have h : ∑ c, m.FΦd o a b c g ^ 2 ≤ KΦC C Q * Wt m (θs s g) ^ 4 / nR := by
      simp_rw [m.FΦd_eq o _ _, neg_sq]
      exact gradΦ_W O (Frozen.Core.th a b g) b1 b2
    refine (pow_le_pow_left₀ (sum_nonneg fun c _ => sq_nonneg _) h 2).trans (le_of_eq ?_)
    ring
  refine (integral_mono_of_nonneg (Filter.Eventually.of_forall fun g => sq_nonneg _)
    (hW.const_mul _) (Filter.Eventually.of_forall hpt)).trans ?_
  rw [integral_const_mul]
  refine (mul_le_mul_of_nonneg_left h8 (by positivity)).trans (le_of_eq ?_)
  ring

/-- The constant in `E‖Δ‖⁴ ≤ c/n²`. -/
noncomputable def cΔ4 (Q : Consts ι κ) (K : Type*) [Fintype K] (Kf M₈ Eb : ℝ) : ℝ :=
  64 * Fintype.card K ^ 4 * (1 + Q.α ^ 4) * (18 * (Kf ^ 2 * M₈) + Eb ^ 4)

/-- **`E‖Δ‖⁴ ≤ c/n²`.** -/
theorem eΔC_four (H : BHyps C Q) {s M₈ Eb : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1)
    (h8 : ∫ g, Wt m (θs s g) ^ 8 ∂γ ≤ M₈) (hB : ‖βC C s‖ ≤ Eb * Q.s⁻¹) :
    ∫ g, eΔC C (xcp m A (θs s g)) ^ 4 ∂γ ≤ cΔ4 Q K (KΦC C Q) M₈ Eb / nR ^ 2 := by
  have hn := nR_pos Q
  have hα := Q.hα
  set V := 18 * (KΦC C Q ^ 2 * M₈ / nR ^ 2) with hV
  set dv : Fin 4 × K × K → (Fin (N + 1) → ℝ) → ℝ := fun i g => entC m A i (θs s g) - tgtC C i with hdv
  have cdv : ∀ i, Continuous (dv i) := fun i =>
    ((continuous_entC i).comp (Frozen.Core.continuous_th _ _)).sub continuous_const
  have pdv : ∀ i, PolyGrowth (dv i) := fun i => by
    have h := ((pgP_entC (m := m) (A := A) i).comp
      (Frozen.Core.norm_th_le (Real.sqrt s) (Real.sqrt (1 - s)))).add (polyGrowth_const (-tgtC C i))
    simp only [← sub_eq_add_neg] at h
    exact h
  have i4 : ∀ i, Integrable (fun g => dv i g ^ 4) γ := fun i =>
    ((pdv i).pow 4).integrable ((cdv i).pow 4).aestronglyMeasurable
  have hEs : (Eb * Q.s⁻¹) ^ 4 = Eb ^ 4 / nR ^ 2 := by
    rw [mul_pow, inv_pow, show Q.s ^ 4 = (Q.s ^ 2) ^ 2 by ring, Q.s_sq]; rfl
  -- one entry of a Gram matrix
  have hE : ∀ i, (∫ g, (entC m A i (θs s g) - ∫ g', entC m A i (θs s g') ∂γ) ^ 4 ∂γ ≤ V) →
      ∫ g, dv i g ^ 4 ∂γ ≤ 8 * (V + Eb ^ 4 / nR ^ 2) := fun i hv => by
    set e := ∫ g', entC m A i (θs s g') ∂γ with he
    have hb : (e - tgtC C i) ^ 4 ≤ Eb ^ 4 / nR ^ 2 := by
      have h1 : |βC C s i| ≤ Eb * Q.s⁻¹ := by
        rw [← Real.norm_eq_abs]; exact (norm_le_pi_norm (βC C s) i).trans hB
      have h2 := pow_le_pow_left₀ (abs_nonneg _) h1 4
      rw [hEs, Even.pow_abs (by decide)] at h2
      exact h2
    have ci : Continuous fun g => entC m A i (θs s g) - e :=
      ((continuous_entC i).comp (Frozen.Core.continuous_th _ _)).sub continuous_const
    have pi' : PolyGrowth fun g => entC m A i (θs s g) - e := by
      have h := ((pgP_entC (m := m) (A := A) i).comp
        (Frozen.Core.norm_th_le (Real.sqrt s) (Real.sqrt (1 - s)))).add (polyGrowth_const (-e))
      simp only [← sub_eq_add_neg] at h
      exact h
    have ii : Integrable (fun g => (entC m A i (θs s g) - e) ^ 4) γ :=
      (pi'.pow 4).integrable (ci.pow 4).aestronglyMeasurable
    calc ∫ g, dv i g ^ 4 ∂γ ≤ ∫ g, (8 * (entC m A i (θs s g) - e) ^ 4 + 8 * (Eb ^ 4 / nR ^ 2)) ∂γ := by
          refine integral_mono (i4 i) ((ii.const_mul 8).add (integrable_const _)) fun g => ?_
          show (entC m A i (θs s g) - tgtC C i) ^ 4 ≤ _
          set x := entC m A i (θs s g) - e with hx
          set y := e - tgtC C i with hy
          have exy : entC m A i (θs s g) - tgtC C i = x + y := by rw [hx, hy]; ring
          rw [exy]
          have q1 : (x + y) ^ 2 ≤ 2 * (x ^ 2 + y ^ 2) := by nlinarith [sq_nonneg (x - y)]
          have q2 := pow_le_pow_left₀ (sq_nonneg (x + y)) q1 2
          nlinarith [sq_nonneg (x ^ 2 - y ^ 2)]
      _ = 8 * ∫ g, (entC m A i (θs s g) - e) ^ 4 ∂γ + 8 * (Eb ^ 4 / nR ^ 2) := by
          rw [integral_add (ii.const_mul 8) (integrable_const _), integral_const_mul]; simp
      _ ≤ _ := by linarith
  have hE1 : ∀ a b : K, ∫ g, dv (1, a, b) g ^ 4 ∂γ ≤ 8 * (V + Eb ^ 4 / nR ^ 2) := fun a b => by
    refine hE _ ?_
    have h := obsC_four (H.obs a b 1) hs h8
    simp_rw [obsΦC_R] at h
    exact h
  have hE0 : ∀ a b : K, ∫ g, dv (0, a, b) g ^ 4 ∂γ ≤ 8 * (V + Eb ^ 4 / nR ^ 2) := fun a b => by
    refine hE _ ?_
    have h := obsC_four (H.obs a b 0) hs h8
    simp_rw [obsΦC_L] at h
    exact h
  set k := (Fintype.card K : ℝ) with hk
  -- the norm
  have hfro : ∀ (j : Fin 4) (g : Fin (N + 1) → ℝ), fro (fun a b => dv (j, a, b) g) ^ 4 ≤
      k ^ 2 * ∑ q : K × K, dv (j, q) g ^ 4 := fun j g => by
    have e1 : fro (fun a b => dv (j, a, b) g) ^ 2 = ∑ q : K × K, dv (j, q) g ^ 2 := by
      rw [Fintype.sum_prod_type]; unfold fro; exact Real.sq_sqrt (by unfold Est.froSq; positivity)
    have h := sq_sum_le_card_mul_sum_sq (s := (univ : Finset (K × K))) (f := fun q => dv (j, q) g ^ 2)
    rw [← e1] at h
    simp only [← pow_mul, card_univ, Fintype.card_prod, Nat.cast_mul] at h
    norm_num at h
    rw [hk, sq]; exact h
  have hpt : ∀ g, eΔC C (xcp m A (θs s g)) ^ 4 ≤ 8 * (k ^ 2 * ∑ q : K × K, dv (1, q) g ^ 4) +
      8 * Q.α ^ 4 * (k ^ 2 * ∑ q : K × K, dv (0, q) g ^ 4) := fun g => by
    have e : eΔC C (xcp m A (θs s g)) = fro (fun a b => dv (1, a, b) g) +
        Q.α * fro (fun a b => dv (0, a, b) g) := by rw [← Bridge.np_eq Q]; rfl
    have hA := hfro 1 g
    have hB' := hfro 0 g
    rw [e]
    set x := fro (fun a b => dv (1, a, b) g)
    set y := fro (fun a b => dv (0, a, b) g)
    have q1 : (x + Q.α * y) ^ 2 ≤ 2 * (x ^ 2 + (Q.α * y) ^ 2) := by nlinarith [sq_nonneg (x - Q.α * y)]
    have q2 := pow_le_pow_left₀ (sq_nonneg _) q1 2
    have q3 : (x + Q.α * y) ^ 4 ≤ 8 * x ^ 4 + 8 * Q.α ^ 4 * y ^ 4 := by
      nlinarith [sq_nonneg (x ^ 2 - (Q.α * y) ^ 2)]
    have q4 := mul_le_mul_of_nonneg_left hB' (show 0 ≤ 8 * Q.α ^ 4 by positivity)
    linarith
  have iS : ∀ j : Fin 4, Integrable (fun g => k ^ 2 * ∑ q : K × K, dv (j, q) g ^ 4) γ := fun j =>
    (integrable_finsetSum _ fun q _ => i4 (j, q)).const_mul _
  have hS : ∀ j : Fin 4, (∀ a b : K, ∫ g, dv (j, a, b) g ^ 4 ∂γ ≤ 8 * (V + Eb ^ 4 / nR ^ 2)) →
      ∫ g, k ^ 2 * ∑ q : K × K, dv (j, q) g ^ 4 ∂γ ≤ k ^ 2 * (k ^ 2 * (8 * (V + Eb ^ 4 / nR ^ 2))) :=
    fun j hj => by
      rw [integral_const_mul, integral_finsetSum _ fun q _ => i4 (j, q)]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      refine (sum_le_sum fun q _ => hj q.1 q.2).trans (le_of_eq ?_)
      rw [sum_const, card_univ, Fintype.card_prod, nsmul_eq_mul, Nat.cast_mul, ← hk]; ring
  refine (integral_mono_of_nonneg (Filter.Eventually.of_forall fun g => pow_nonneg (eΔC_nonneg C _) 4)
    (((iS 1).const_mul 8).add ((iS 0).const_mul (8 * Q.α ^ 4))) (Filter.Eventually.of_forall hpt)).trans ?_
  refine (integral_add ((iS 1).const_mul 8) ((iS 0).const_mul (8 * Q.α ^ 4))).trans_le ?_
  have u1 : ∫ g, 8 * (k ^ 2 * ∑ q : K × K, dv (1, q) g ^ 4) ∂γ = 8 * ∫ g, k ^ 2 * ∑ q : K × K, dv (1, q) g ^ 4 ∂γ :=
    integral_const_mul _ _
  have u0 : ∫ g, 8 * Q.α ^ 4 * (k ^ 2 * ∑ q : K × K, dv (0, q) g ^ 4) ∂γ =
      8 * Q.α ^ 4 * ∫ g, k ^ 2 * ∑ q : K × K, dv (0, q) g ^ 4 ∂γ := integral_const_mul _ _
  rw [u1, u0]
  have t1 := mul_le_mul_of_nonneg_left (hS 1 hE1) (show (0:ℝ) ≤ 8 by norm_num)
  have t0 := mul_le_mul_of_nonneg_left (hS 0 hE0) (show 0 ≤ 8 * Q.α ^ 4 by positivity)
  refine (add_le_add t1 t0).trans (le_of_eq ?_)
  rw [hV]; unfold cΔ4; rw [← hk]; ring

end FrozenCGMT.Mask
