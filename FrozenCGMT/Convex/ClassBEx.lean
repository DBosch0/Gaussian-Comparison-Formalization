/-
**Concrete non-empirical, non-separable, label-dependent examples of `thm:convex`, class (b)** (`ClassB` + `convex_b`).

For any `C²` function `F : ℝ → ℝ` with bounded first and second derivatives (`SmoothBnd F L₁ L₂`) and any bounded
deterministic weight sequences `a, b : ∀ n, Fin (N n) → ℝ` with convergent averages `ā, b̄` (`WeightSeq`), consider the
observable

  `ζ_n(ξ, v, w) = F( (N n)⁻¹ ∑_i (a n i · (‖v_{1,i}‖_{L²}² + ‖v_{2,i}‖_{L²}²) + b n i · ξ_i²) )`.

When `a` or `b` varies with `i` (e.g. half-sample weights `1_{2i < N n}`), `ζ_n` is **not** permutation-invariant
(hence not in class (a)); when `F` is nonlinear (e.g. `Real.sin`), it is non-separable; when `b ≠ 0`, it depends
explicitly on the labels `ξ_i` (exercising the `ObsW` gradient bound in `ξ`).

We verify every hypothesis of `UCObs` and `ClassB` (`ucObs_ζB`, `classB_ζB`), deduce `thm:convex` for `ζB`
(`convex_b_weighted`), and instantiate it concretely for `F = Real.sin` and half-sample weights
(`convex_b_sin_half`).
-/
import FrozenCGMT.Convex.ClassB

open MeasureTheory RealInnerProductSpace Filter Topology Set ProbabilityTheory FrozenCGMT.Bridge FrozenCGMT.BENP
open FrozenCGMT.Gauss FrozenCGMT.Annealed Finset

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1200000

namespace FrozenCGMT.BENRow

/-! ### Hypotheses on the outer nonlinearity `F` and the deterministic weights `a, b` -/

/-- A `C²` scalar function `F : ℝ → ℝ` with globally bounded first and second derivatives. -/
structure SmoothBnd (F : ℝ → ℝ) (L₁ L₂ : ℝ) : Prop where
  hL1 : 0 ≤ L₁
  hL2 : 0 ≤ L₂
  hcd : ContDiff ℝ 2 F
  hd1 : ∀ u, |deriv F u| ≤ L₁
  hd2 : ∀ u, |deriv (deriv F) u| ≤ L₂

lemma SmoothBnd.cd1 {F : ℝ → ℝ} {L₁ L₂ : ℝ} (hF : SmoothBnd F L₁ L₂) : ContDiff ℝ 1 (deriv F) := by
  have h : ContDiff ℝ ((1 : ℕ) + 1) F := hF.hcd
  exact (contDiff_succ_iff_deriv.1 h).2.2

lemma SmoothBnd.cont_d2 {F : ℝ → ℝ} {L₁ L₂ : ℝ} (hF : SmoothBnd F L₁ L₂) : Continuous (deriv (deriv F)) := by
  have h : ContDiff ℝ ((0 : ℕ) + 1) (deriv F) := hF.cd1
  exact ((contDiff_succ_iff_deriv.1 h).2.2).continuous

lemma SmoothBnd.lip {F : ℝ → ℝ} {L₁ L₂ : ℝ} (hF : SmoothBnd F L₁ L₂) (u v : ℝ) :
    |F u - F v| ≤ L₁ * |u - v| := by
  have hd : ∀ x, HasDerivAt F (deriv F x) x := fun x =>
    (hF.hcd.differentiable (by norm_num) x).hasDerivAt
  have h1 : ∀ x, ‖deriv F x‖ ≤ L₁ := fun x => by rw [Real.norm_eq_abs]; exact hF.hd1 x
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := F) (f' := deriv F) (s := univ)
    (fun x _ => (hd x).hasDerivWithinAt) (fun x _ => h1 x) convex_univ (mem_univ v) (mem_univ u)
  simpa only [Real.norm_eq_abs] using h

lemma smoothBnd_id : SmoothBnd (id : ℝ → ℝ) 1 0 where
  hL1 := zero_le_one
  hL2 := le_rfl
  hcd := contDiff_id
  hd1 u := by simp
  hd2 u := by
    have e : deriv (id : ℝ → ℝ) = fun _ => (1 : ℝ) := deriv_id''
    rw [e]; simp

lemma smoothBnd_sin : SmoothBnd Real.sin 1 1 where
  hL1 := zero_le_one
  hL2 := zero_le_one
  hcd := Real.contDiff_sin.of_le le_top
  hd1 u := by rw [Real.deriv_sin]; exact Real.abs_cos_le_one u
  hd2 u := by
    rw [Real.deriv_sin, Real.deriv_cos, abs_neg]; exact Real.abs_sin_le_one u

/-- Bounded deterministic weights `a : ∀ n, Fin (N n) → ℝ` whose averages converge to `ā`. -/
structure WeightSeq {N : ℕ → ℕ} (a : ∀ n, Fin (N n) → ℝ) (B ā : ℝ) : Prop where
  hB : 0 ≤ B
  hbnd : ∀ n i, |a n i| ≤ B
  htend : Tendsto (fun n => (N n : ℝ)⁻¹ * ∑ i : Fin (N n), a n i) atTop (𝓝 ā)

/-- Half-sample weights `1_{2i < N n}`: not permutation-invariant, with average `→ 1/2`. -/
def halfW (N : ℕ → ℕ) (n : ℕ) (i : Fin (N n)) : ℝ :=
  if 2 * i.val < N n then 1 else 0

lemma weightSeq_halfW {N : ℕ → ℕ} (hN : Tendsto (fun n => (N n : ℝ)) atTop atTop) :
    WeightSeq (halfW N) 1 (1 / 2) := by
  refine ⟨zero_le_one, fun n i => ?_, ?_⟩
  · unfold halfW; split_ifs <;> norm_num
  · have hcnt : ∀ n, ∑ i : Fin (N n), halfW N n i = (((N n + 1) / 2 : ℕ) : ℝ) := fun n => by
      have hs : (univ.filter fun i : Fin (N n) => 2 * i.val < N n).card = (N n + 1) / 2 := by
        have hbij : (univ.filter fun i : Fin (N n) => 2 * i.val < N n).card =
            (Finset.range ((N n + 1) / 2)).card := by
          refine Finset.card_bij (fun i _ => i.val) ?_ ?_ ?_
          · intro i hi
            simp only [mem_filter, mem_univ, true_and, Finset.mem_range] at hi ⊢
            omega
          · intro i _ j _ hij; exact Fin.ext hij
          · intro k hk
            simp only [Finset.mem_range] at hk
            have hk2 : 2 * k < N n := by omega
            refine ⟨⟨k, by omega⟩, ?_, rfl⟩
            rw [Finset.mem_filter]
            exact ⟨Finset.mem_univ _, hk2⟩
        rw [hbij, Finset.card_range]
      simp only [halfW, Finset.sum_boole, hs]
    simp_rw [hcnt]
    have hlow : ∀ n, 1 ≤ (N n : ℝ) →
        |(N n : ℝ)⁻¹ * (((N n + 1) / 2 : ℕ) : ℝ) - 1 / 2| ≤ 1 / (N n : ℝ) := fun n hn => by
      have hpos : (0 : ℝ) < N n := by linarith
      have hnat1 : 2 * ((N n + 1) / 2) ≤ N n + 1 := Nat.mul_div_le (N n + 1) 2
      have hnat2 : N n ≤ 2 * ((N n + 1) / 2) := by omega
      have h1 : (N n : ℝ) ≤ 2 * (((N n + 1) / 2 : ℕ) : ℝ) := by exact_mod_cast hnat2
      have h2 : 2 * (((N n + 1) / 2 : ℕ) : ℝ) ≤ (N n : ℝ) + 1 := by exact_mod_cast hnat1
      rw [abs_le]
      constructor
      · have : (N n : ℝ)⁻¹ * (N n : ℝ) / 2 ≤ (N n : ℝ)⁻¹ * (((N n + 1) / 2 : ℕ) : ℝ) := by
          have := mul_le_mul_of_nonneg_left (by linarith : (N n : ℝ) / 2 ≤ (((N n + 1) / 2 : ℕ) : ℝ))
            (inv_nonneg.2 hpos.le)
          linarith [show (N n : ℝ)⁻¹ * ((N n : ℝ) / 2) = (N n : ℝ)⁻¹ * (N n : ℝ) / 2 by ring]
        rw [inv_mul_cancel₀ hpos.ne'] at this
        have : 0 ≤ 1 / (N n : ℝ) := by positivity
        linarith
      · have : (N n : ℝ)⁻¹ * (((N n + 1) / 2 : ℕ) : ℝ) ≤ (N n : ℝ)⁻¹ * (((N n : ℝ) + 1) / 2) :=
          mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.2 hpos.le)
        have e : (N n : ℝ)⁻¹ * (((N n : ℝ) + 1) / 2) = 1 / 2 + 1 / (2 * (N n : ℝ)) := by field_simp
        rw [e] at this
        have : 1 / (2 * (N n : ℝ)) ≤ 1 / (N n : ℝ) := by
          rw [div_le_div_iff₀ (by positivity) hpos]; linarith
        linarith
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hev1 : ∀ᶠ n in atTop, 1 ≤ (N n : ℝ) := hN.eventually_ge_atTop 1
    have hev2 : ∀ᶠ n in atTop, 1 / ε < (N n : ℝ) := hN.eventually_gt_atTop (1 / ε)
    filter_upwards [hev1, hev2] with n hn1 hn2
    rw [Real.dist_eq]
    have hpos : (0 : ℝ) < N n := by linarith
    refine (hlow n hn1).trans_lt ?_
    rw [div_lt_iff₀ hpos]
    have := (div_lt_iff₀ hε).1 hn2
    linarith

/-! ### The observable `ζB` and its `UCObs` property -/

/-- Weighted, nonlinear, label-dependent observable on continuous-time trajectories:
`ζB F a b n ξ vL wR = F( (N n)⁻¹ ∑_i (a n i · (‖v_{1,i}‖² + ‖v_{2,i}‖²) + b n i · ξ_i²) )`. -/
noncomputable def ζB {T : ℝ} {N M : ℕ → ℕ} (F : ℝ → ℝ) (a b : ∀ n, Fin (N n) → ℝ)
    (n : ℕ) (ξ : Fin (N n) → ℝ) (vL : Fin (N n) → Tr2 T) (_wR : Fin (M n) → Tr2 T) : ℝ :=
  F ((N n : ℝ)⁻¹ * ∑ i : Fin (N n), (a n i * (‖(vL i).1‖ ^ 2 + ‖(vL i).2‖ ^ 2) + b n i * ξ i ^ 2))

/-- **`ζB` is uniformly continuous on normalised balls** (`UCObs`), with modulus independent of `n`. -/
theorem ucObs_ζB {T : ℝ} {N M : ℕ → ℕ} (hN : ∀ n, 1 ≤ N n)
    {F : ℝ → ℝ} {L₁ L₂ : ℝ} (hF : SmoothBnd F L₁ L₂)
    {a b : ∀ n, Fin (N n) → ℝ} {B : ℝ} (hB : 0 ≤ B) (ha : ∀ n i, |a n i| ≤ B) :
    UCObs (T := T) (N := N) (M := M) (ζB F a b) := by
  intro m τ hτ
  set K : ℝ := 4 * L₁ * B * Real.sqrt (max m 0) + 1
  have hK : 0 < K := by have := hF.hL1; positivity
  refine ⟨(τ / K) ^ 2, by positivity, fun n ξ x x' y y' _ hx hx' _ _ hdx _ => ?_⟩
  have hNpos : (0 : ℝ) < N n := by exact_mod_cast hN n
  have hL1 := hF.hL1
  rw [Real.dist_eq]
  refine (hF.lip _ _).trans ?_
  have hdiff : |(N n : ℝ)⁻¹ * ∑ i : Fin (N n), (a n i * (‖(x i).1‖ ^ 2 + ‖(x i).2‖ ^ 2) + b n i * ξ i ^ 2) -
      (N n : ℝ)⁻¹ * ∑ i : Fin (N n), (a n i * (‖(x' i).1‖ ^ 2 + ‖(x' i).2‖ ^ 2) + b n i * ξ i ^ 2)| ≤
      4 * B * Real.sqrt (max m 0) * Real.sqrt ((τ / K) ^ 2) := by
    rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_nonneg (inv_nonneg.2 hNpos.le)]
    have hterm : ∀ i : Fin (N n),
        |(a n i * (‖(x i).1‖ ^ 2 + ‖(x i).2‖ ^ 2) + b n i * ξ i ^ 2) -
          (a n i * (‖(x' i).1‖ ^ 2 + ‖(x' i).2‖ ^ 2) + b n i * ξ i ^ 2)| ≤
        2 * B * (‖x i - x' i‖ * (‖x i‖ + ‖x' i‖)) := fun i => by
      have eq1 : (a n i * (‖(x i).1‖ ^ 2 + ‖(x i).2‖ ^ 2) + b n i * ξ i ^ 2) -
          (a n i * (‖(x' i).1‖ ^ 2 + ‖(x' i).2‖ ^ 2) + b n i * ξ i ^ 2) =
          a n i * ((‖(x i).1‖ ^ 2 - ‖(x' i).1‖ ^ 2) + (‖(x i).2‖ ^ 2 - ‖(x' i).2‖ ^ 2)) := by ring
      rw [eq1, abs_mul]
      have h1 : |‖(x i).1‖ ^ 2 - ‖(x' i).1‖ ^ 2| ≤ ‖x i - x' i‖ * (‖x i‖ + ‖x' i‖) := by
        rw [show ‖(x i).1‖ ^ 2 - ‖(x' i).1‖ ^ 2 = (‖(x i).1‖ - ‖(x' i).1‖) * (‖(x i).1‖ + ‖(x' i).1‖) by ring,
          abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
        refine mul_le_mul ((abs_norm_sub_norm_le _ _).trans (norm_fst_le (x i - x' i)))
          (add_le_add (norm_fst_le (x i)) (norm_fst_le (x' i)))
          (add_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _)
      have h2 : |‖(x i).2‖ ^ 2 - ‖(x' i).2‖ ^ 2| ≤ ‖x i - x' i‖ * (‖x i‖ + ‖x' i‖) := by
        rw [show ‖(x i).2‖ ^ 2 - ‖(x' i).2‖ ^ 2 = (‖(x i).2‖ - ‖(x' i).2‖) * (‖(x i).2‖ + ‖(x' i).2‖) by ring,
          abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
        refine mul_le_mul ((abs_norm_sub_norm_le _ _).trans (norm_snd_le (x i - x' i)))
          (add_le_add (norm_snd_le (x i)) (norm_snd_le (x' i)))
          (add_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _)
      have hsum : |(‖(x i).1‖ ^ 2 - ‖(x' i).1‖ ^ 2) + (‖(x i).2‖ ^ 2 - ‖(x' i).2‖ ^ 2)| ≤
          2 * (‖x i - x' i‖ * (‖x i‖ + ‖x' i‖)) := (abs_add_le _ _).trans (by linarith)
      have hmul := mul_le_mul (ha n i) hsum (abs_nonneg _) hB
      linarith
    have hsum1 : |∑ i : Fin (N n), ((a n i * (‖(x i).1‖ ^ 2 + ‖(x i).2‖ ^ 2) + b n i * ξ i ^ 2) -
        (a n i * (‖(x' i).1‖ ^ 2 + ‖(x' i).2‖ ^ 2) + b n i * ξ i ^ 2))| ≤
        2 * B * ∑ i : Fin (N n), ‖x i - x' i‖ * (‖x i‖ + ‖x' i‖) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ => hterm i).trans ?_)
      rw [← Finset.mul_sum]
    have hcs1 : ∑ i : Fin (N n), ‖x i - x' i‖ * ‖x i‖ ≤
        Real.sqrt (∑ i : Fin (N n), ‖x i - x' i‖ ^ 2) * Real.sqrt (∑ i : Fin (N n), ‖x i‖ ^ 2) :=
      Real.sum_mul_le_sqrt_mul_sqrt _ _ _
    have hcs2 : ∑ i : Fin (N n), ‖x i - x' i‖ * ‖x' i‖ ≤
        Real.sqrt (∑ i : Fin (N n), ‖x i - x' i‖ ^ 2) * Real.sqrt (∑ i : Fin (N n), ‖x' i‖ ^ 2) :=
      Real.sum_mul_le_sqrt_mul_sqrt _ _ _
    have hcs : ∑ i : Fin (N n), ‖x i - x' i‖ * (‖x i‖ + ‖x' i‖) ≤
        Real.sqrt (∑ i : Fin (N n), ‖x i - x' i‖ ^ 2) *
          (Real.sqrt (∑ i : Fin (N n), ‖x i‖ ^ 2) + Real.sqrt (∑ i : Fin (N n), ‖x' i‖ ^ 2)) := by
      simp_rw [mul_add, Finset.sum_add_distrib]; linarith
    have hsd : ∑ i : Fin (N n), ‖x i - x' i‖ ^ 2 ≤ (N n : ℝ) * (τ / K) ^ 2 := by
      have : (N n : ℝ)⁻¹ * ∑ i : Fin (N n), ‖x i - x' i‖ ^ 2 ≤ (τ / K) ^ 2 := by
        simpa [avg, Fintype.card_fin] using hdx
      rwa [inv_mul_le_iff₀ hNpos] at this
    have hsx : ∑ i : Fin (N n), ‖x i‖ ^ 2 ≤ (N n : ℝ) * max m 0 := by
      have : (N n : ℝ)⁻¹ * ∑ i : Fin (N n), ‖x i‖ ^ 2 ≤ max m 0 :=
        (by simpa [avg, Fintype.card_fin] using hx : (N n : ℝ)⁻¹ * ∑ i : Fin (N n), ‖x i‖ ^ 2 ≤ m).trans
          (le_max_left _ _)
      rwa [inv_mul_le_iff₀ hNpos] at this
    have hsx' : ∑ i : Fin (N n), ‖x' i‖ ^ 2 ≤ (N n : ℝ) * max m 0 := by
      have : (N n : ℝ)⁻¹ * ∑ i : Fin (N n), ‖x' i‖ ^ 2 ≤ max m 0 :=
        (by simpa [avg, Fintype.card_fin] using hx' : (N n : ℝ)⁻¹ * ∑ i : Fin (N n), ‖x' i‖ ^ 2 ≤ m).trans
          (le_max_left _ _)
      rwa [inv_mul_le_iff₀ hNpos] at this
    have hsq1 : Real.sqrt (∑ i : Fin (N n), ‖x i - x' i‖ ^ 2) ≤
        Real.sqrt (N n : ℝ) * Real.sqrt ((τ / K) ^ 2) := by
      rw [← Real.sqrt_mul hNpos.le]; exact Real.sqrt_le_sqrt hsd
    have hsq2 : Real.sqrt (∑ i : Fin (N n), ‖x i‖ ^ 2) ≤ Real.sqrt (N n : ℝ) * Real.sqrt (max m 0) := by
      rw [← Real.sqrt_mul hNpos.le]; exact Real.sqrt_le_sqrt hsx
    have hsq3 : Real.sqrt (∑ i : Fin (N n), ‖x' i‖ ^ 2) ≤ Real.sqrt (N n : ℝ) * Real.sqrt (max m 0) := by
      rw [← Real.sqrt_mul hNpos.le]; exact Real.sqrt_le_sqrt hsx'
    have hprod := mul_le_mul hsq1 (add_le_add hsq2 hsq3)
      (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (by positivity)
    have hcomb : ∑ i : Fin (N n), ‖x i - x' i‖ * (‖x i‖ + ‖x' i‖) ≤
        (N n : ℝ) * (2 * Real.sqrt (max m 0) * Real.sqrt ((τ / K) ^ 2)) := by
      refine hcs.trans (hprod.trans (le_of_eq ?_))
      have e : Real.sqrt (N n : ℝ) * Real.sqrt (N n : ℝ) = (N n : ℝ) := Real.mul_self_sqrt hNpos.le
      calc Real.sqrt (N n : ℝ) * Real.sqrt ((τ / K) ^ 2) *
            (Real.sqrt (N n : ℝ) * Real.sqrt (max m 0) + Real.sqrt (N n : ℝ) * Real.sqrt (max m 0))
          = (Real.sqrt (N n : ℝ) * Real.sqrt (N n : ℝ)) * (2 * Real.sqrt (max m 0) * Real.sqrt ((τ / K) ^ 2)) := by ring
        _ = (N n : ℝ) * (2 * Real.sqrt (max m 0) * Real.sqrt ((τ / K) ^ 2)) := by rw [e]
    have hfin := mul_le_mul_of_nonneg_left (hsum1.trans (mul_le_mul_of_nonneg_left hcomb (by positivity)))
      (inv_nonneg.2 hNpos.le)
    refine hfin.trans (le_of_eq ?_)
    field_simp; ring
  have hfin := mul_le_mul_of_nonneg_left hdiff hL1
  rw [Real.sqrt_sq (div_nonneg hτ.le hK.le)] at hfin
  refine hfin.trans ?_
  have hle : L₁ * (4 * B * Real.sqrt (max m 0)) ≤ K := by simp only [K]; linarith
  calc L₁ * (4 * B * Real.sqrt (max m 0) * (τ / K))
      = (L₁ * (4 * B * Real.sqrt (max m 0))) * (τ / K) := by ring
    _ ≤ K * (τ / K) := mul_le_mul_of_nonneg_right hle (div_nonneg hτ.le hK.le)
    _ = τ := mul_div_cancel₀ τ hK.ne'

/-! ### The Galerkin quadratic operator `T₀` and the composed `Frozen.Obs` -/

section GalerkinObs

variable {Kg : ℕ} {T : ℝ} (hT : 0 < T)

local notation "EK" => EuclideanSpace ℝ (Fin Kg ⊕ Fin Kg)

/-- First `L²(0,T)` component of `rdLL`. -/
noncomputable def rdL1 : EK →L[ℝ] L2T T :=
  (ContinuousLinearMap.fst ℝ (L2T T) (L2T T)).comp (rdLL hT)

/-- Second `L²(0,T)` component of `rdLL`. -/
noncomputable def rdL2 : EK →L[ℝ] L2T T :=
  (ContinuousLinearMap.snd ℝ (L2T T) (L2T T)).comp (rdLL hT)

/-- Self-adjoint operator `T₀ = rdL1* rdL1 + rdL2* rdL2` on `EK` representing `y ↦ ‖(rdLL y).1‖² + ‖(rdLL y).2‖²`. -/
noncomputable def T0 : EK →L[ℝ] EK :=
  (rdL1 hT).adjoint.comp (rdL1 hT) + (rdL2 hT).adjoint.comp (rdL2 hT)

lemma inner_T0_self (y : EK) : ⟪T0 hT y, y⟫ = ‖(rdLL hT y).1‖ ^ 2 + ‖(rdLL hT y).2‖ ^ 2 := by
  simp only [T0, ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply, inner_add_left,
    ContinuousLinearMap.adjoint_inner_left, real_inner_self_eq_norm_sq, rdL1, rdL2,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd']

lemma inner_T0_symm (u v : EK) : ⟪T0 hT u, v⟫ = ⟪u, T0 hT v⟫ := by
  simp only [T0, ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply, inner_add_left, inner_add_right,
    ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_right]

section Size

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

local notation "Sp" => EuclideanSpace ℝ ((ι ⊕ κ) × (Fin Kg ⊕ Fin Kg))
local notation "nR" => (Fintype.card ι : ℝ)

/-- Linear operator `HU a : Sp →L[ℝ] Sp` representing the Hessian in `x` of the quadratic form `U`. -/
noncomputable def HU (a : ι → ℝ) : Sp →L[ℝ] Sp :=
  (2 * nR⁻¹) • ∑ i : ι, (embL (Sum.inl i)).comp ((a i • T0 hT).comp (rowL (Sum.inl i)))

lemma HU_apply (a : ι → ℝ) (x : Sp) :
    HU hT a x = (2 * nR⁻¹) • ∑ i : ι, embL (Sum.inl i) (a i • T0 hT (rowL (Sum.inl i) x)) := by
  simp [HU, ContinuousLinearMap.sum_apply]

lemma inner_HU_symm (a : ι → ℝ) (x y : Sp) : ⟪HU hT a x, y⟫ = ⟪x, HU hT a y⟫ := by
  rw [HU_apply, HU_apply, real_inner_smul_left, real_inner_smul_right, sum_inner, _root_.inner_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inner_embL, ← real_inner_comm x, inner_embL, real_inner_smul_left, real_inner_smul_left, inner_T0_symm,
    real_inner_comm]

lemma norm_HU_le {a : ι → ℝ} {B : ℝ} (hB : 0 ≤ B) (ha : ∀ i, |a i| ≤ B) :
    ‖HU (Kg := Kg) (κ := κ) hT a‖ ≤ 2 * B * ‖T0 (Kg := Kg) hT‖ * nR⁻¹ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
  rw [HU_apply, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have hsq : ‖∑ i : ι, embL (κ := κ) (Sum.inl i) (a i • T0 (Kg := Kg) hT (rowL (Sum.inl i) x))‖ ^ 2 ≤
      (B * ‖T0 (Kg := Kg) hT‖ * ‖x‖) ^ 2 := by
    have h1 : ‖∑ i : ι, embL (κ := κ) (Sum.inl i) (a i • T0 (Kg := Kg) hT (rowL (Sum.inl i) x))‖ ^ 2 =
        ∑ i : ι, ‖a i • T0 (Kg := Kg) hT (rowL (Sum.inl i) x)‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, sum_inner]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [_root_.inner_sum, Finset.sum_eq_single i (fun j _ hj => by
        rw [inner_embL, rowL_embL_ne (by intro h; exact hj (Sum.inl.inj h.symm)), inner_zero_right]) (by simp),
        inner_embL, rowL_embL_self, real_inner_self_eq_norm_sq]
    rw [h1]
    have h2 : ∑ i : ι, ‖a i • T0 (Kg := Kg) hT (rowL (Sum.inl i) x)‖ ^ 2 ≤
        (B * ‖T0 (Kg := Kg) hT‖) ^ 2 * ∑ i : ι, ‖rowL (Sum.inl i) x‖ ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [norm_smul, Real.norm_eq_abs, mul_pow]
      have h3 : |a i| * ‖T0 (Kg := Kg) hT (rowL (Sum.inl i) x)‖ ≤
          B * ‖T0 (Kg := Kg) hT‖ * ‖rowL (Sum.inl i) x‖ := by
        calc |a i| * ‖T0 (Kg := Kg) hT (rowL (Sum.inl i) x)‖
            ≤ B * (‖T0 (Kg := Kg) hT‖ * ‖rowL (Sum.inl i) x‖) :=
              mul_le_mul (ha i) ((T0 (Kg := Kg) hT).le_opNorm _) (norm_nonneg _) hB
          _ = B * ‖T0 (Kg := Kg) hT‖ * ‖rowL (Sum.inl i) x‖ := by ring
      have h4 := pow_le_pow_left₀ (by positivity) h3 2
      rw [mul_pow, mul_pow] at h4; linarith
    have h3 : ∑ i : ι, ‖rowL (Sum.inl i) x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
      have := sum_rowL_sq (κ := κ) x
      have : 0 ≤ ∑ j : κ, ‖rowL (Sum.inr j) x‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
      linarith
    calc _ ≤ (B * ‖T0 (Kg := Kg) hT‖) ^ 2 * ‖x‖ ^ 2 := h2.trans (mul_le_mul_of_nonneg_left h3 (sq_nonneg _))
      _ = (B * ‖T0 (Kg := Kg) hT‖ * ‖x‖) ^ 2 := by ring
  have hnorm : ‖∑ i : ι, embL (κ := κ) (Sum.inl i) (a i • T0 (Kg := Kg) hT (rowL (Sum.inl i) x))‖ ≤
      B * ‖T0 (Kg := Kg) hT‖ * ‖x‖ := by
    have := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (by positivity)] at this
  calc 2 * nR⁻¹ * ‖∑ i : ι, embL (κ := κ) (Sum.inl i) (a i • T0 (Kg := Kg) hT (rowL (Sum.inl i) x))‖
      ≤ 2 * nR⁻¹ * (B * ‖T0 (Kg := Kg) hT‖ * ‖x‖) := mul_le_mul_of_nonneg_left hnorm (by positivity)
    _ = 2 * B * ‖T0 (Kg := Kg) hT‖ * nR⁻¹ * ‖x‖ := by ring

/-- The quadratic functional `U(w, x) = n⁻¹ ∑_i (a_i ⟪T₀ x_i, x_i⟫ + b_i ξ_i²)`. -/
noncomputable def Ugal (a b : ι → ℝ) (w : (ι → ℝ) × (κ → Unit)) (x : Sp) : ℝ :=
  nR⁻¹ * ∑ i : ι, (a i * ⟪T0 hT (rowL (Sum.inl i) x), rowL (Sum.inl i) x⟫ + b i * w.1 i ^ 2)

lemma Ugal_eq (a b : ι → ℝ) (w : (ι → ℝ) × (κ → Unit)) (x : Sp) :
    Ugal hT a b w x = (1 / 2) * ⟪HU hT a x, x⟫ + nR⁻¹ * ∑ i : ι, b i * w.1 i ^ 2 := by
  unfold Ugal
  rw [HU_apply, real_inner_smul_left, sum_inner, Finset.sum_add_distrib, mul_add]
  congr 1
  have : ∑ i : ι, ⟪embL (Sum.inl i) (a i • T0 hT (rowL (Sum.inl i) x)), x⟫ =
      ∑ i : ι, a i * ⟪T0 hT (rowL (Sum.inl i) x), rowL (Sum.inl i) x⟫ :=
    Finset.sum_congr rfl fun i _ => by rw [inner_embL, real_inner_smul_left]
  rw [this]; ring

lemma hasFDerivAt_Ugal_x (a b : ι → ℝ) (w : (ι → ℝ) × (κ → Unit)) (x : Sp) :
    HasFDerivAt (Ugal (Kg := Kg) hT a b w) (innerSL ℝ (HU (Kg := Kg) (κ := κ) hT a x)) x := by
  have e : Ugal (Kg := Kg) hT a b w =
      fun z : Sp => (1 / 2) * ⟪HU (Kg := Kg) (κ := κ) hT a z, z⟫ + nR⁻¹ * ∑ i : ι, b i * w.1 i ^ 2 :=
    funext fun z => Ugal_eq hT a b w z
  rw [e]
  have h1 : HasFDerivAt (fun z : Sp => ⟪HU (Kg := Kg) (κ := κ) hT a z, z⟫)
      ((innerSL ℝ (HU (Kg := Kg) (κ := κ) hT a x)).comp (ContinuousLinearMap.id ℝ Sp) +
        (innerSL ℝ x).comp (HU (Kg := Kg) (κ := κ) hT a)) x := by
    have hraw := HasFDerivAt.inner ℝ ((HU (Kg := Kg) (κ := κ) hT a).hasFDerivAt (x := x)) (hasFDerivAt_id x)
    have heq : (innerSL ℝ (HU (Kg := Kg) (κ := κ) hT a x)).comp (ContinuousLinearMap.id ℝ Sp) +
        (innerSL ℝ x).comp (HU (Kg := Kg) (κ := κ) hT a) =
        (innerSL ℝ (HU (Kg := Kg) (κ := κ) hT a x)).comp (ContinuousLinearMap.id ℝ Sp) +
        (innerSL ℝ x).comp (HU (Kg := Kg) (κ := κ) hT a) := rfl
    refine hraw.congr_fderiv ?_
    ext v; simp [real_inner_comm]
  have h2 := (h1.const_mul (1 / 2 : ℝ)).add_const (nR⁻¹ * ∑ i : ι, b i * w.1 i ^ 2)
  refine h2.congr_fderiv ?_
  ext v
  simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply, innerSL_apply_apply, smul_eq_mul, real_inner_comm x, inner_HU_symm]
  ring

lemma contDiff_Ugal_joint (a b : ι → ℝ) :
    ContDiff ℝ 2 (fun p : ((ι → ℝ) × (κ → Unit)) × Sp => Ugal (Kg := Kg) hT a b p.1 p.2) := by
  have e : (fun p : ((ι → ℝ) × (κ → Unit)) × Sp => Ugal (Kg := Kg) hT a b p.1 p.2) =
      fun p => (1 / 2) * ⟪HU (Kg := Kg) (κ := κ) hT a p.2, p.2⟫ + nR⁻¹ * ∑ i : ι, b i * p.1.1 i ^ 2 :=
    funext fun p => Ugal_eq hT a b p.1 p.2
  rw [e]
  have h0 : ContDiff ℝ 2 fun p : ((ι → ℝ) × (κ → Unit)) × Sp => HU (Kg := Kg) (κ := κ) hT a p.2 :=
    (HU (Kg := Kg) (κ := κ) hT a).contDiff.comp contDiff_snd
  have h1 : ContDiff ℝ 2 fun p : ((ι → ℝ) × (κ → Unit)) × Sp => (1 / 2 : ℝ) * ⟪HU (Kg := Kg) (κ := κ) hT a p.2, p.2⟫ :=
    contDiff_const.mul (h0.inner ℝ contDiff_snd)
  have h2 : ContDiff ℝ 2 fun p : ((ι → ℝ) × (κ → Unit)) × Sp => nR⁻¹ * ∑ i : ι, b i * p.1.1 i ^ 2 := by
    refine contDiff_const.mul (ContDiff.sum fun i _ => contDiff_const.mul ?_)
    have hp : ContDiff ℝ 2 fun p : ((ι → ℝ) × (κ → Unit)) × Sp => p.1.1 i :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) i).contDiff.comp (contDiff_fst.comp contDiff_fst)
    exact hp.pow 2
  exact h1.add h2

private lemma contDiff_Ugal_x (a b : ι → ℝ) (w : (ι → ℝ) × (κ → Unit)) :
    ContDiff ℝ 1 (Ugal (Kg := Kg) hT a b w) := by
  have e : Ugal (Kg := Kg) hT a b w =
      fun x : Sp => (1 / 2 : ℝ) * ⟪HU (Kg := Kg) (κ := κ) hT a x, x⟫ + nR⁻¹ * ∑ i : ι, b i * w.1 i ^ 2 :=
    funext fun x => Ugal_eq hT a b w x
  rw [e]
  exact (contDiff_const.mul ((HU (Kg := Kg) (κ := κ) hT a).contDiff.inner ℝ contDiff_id)).add contDiff_const

private lemma hasFDerivAt_gΦ_B {F : ℝ → ℝ} {L₁ L₂ : ℝ} (hF : SmoothBnd F L₁ L₂)
    (a b : ι → ℝ) (w : (ι → ℝ) × (κ → Unit)) (x : Sp) :
    HasFDerivAt (fun z : Sp => deriv F (Ugal (Kg := Kg) hT a b w z) • HU (Kg := Kg) (κ := κ) hT a z)
      ((deriv (deriv F) (Ugal (Kg := Kg) hT a b w x) •
          innerSL ℝ (HU (Kg := Kg) (κ := κ) hT a x)).smulRight (HU (Kg := Kg) (κ := κ) hT a x) +
        deriv F (Ugal (Kg := Kg) hT a b w x) • HU (Kg := Kg) (κ := κ) hT a) x := by
  have hU := hasFDerivAt_Ugal_x (Kg := Kg) hT a b w x
  have hd2 : HasDerivAt (deriv F) (deriv (deriv F) (Ugal (Kg := Kg) hT a b w x)) (Ugal (Kg := Kg) hT a b w x) :=
    (hF.cd1.differentiable one_ne_zero _).hasDerivAt
  refine ((hd2.comp_hasFDerivAt x hU).smul ((HU (Kg := Kg) (κ := κ) hT a).hasFDerivAt (x := x))).congr_fderiv ?_
  refine ContinuousLinearMap.ext fun v => ?_
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
    smul_eq_mul, Function.comp_apply]
  exact add_comm _ _

/-- The `Frozen.Obs Sp` representing `F (Ugal a b w x)` at fixed `w`. -/
noncomputable def obsB {F : ℝ → ℝ} {L₁ L₂ : ℝ} (hF : SmoothBnd F L₁ L₂)
    (a b : ι → ℝ) (w : (ι → ℝ) × (κ → Unit)) : Frozen.Obs Sp where
  Φ x := F (Ugal (Kg := Kg) hT a b w x)
  gΦ x := deriv F (Ugal (Kg := Kg) hT a b w x) • HU (Kg := Kg) (κ := κ) hT a x
  hΦ x := by
    have hU := hasFDerivAt_Ugal_x (Kg := Kg) hT a b w x
    have hFd : HasDerivAt F (deriv F (Ugal (Kg := Kg) hT a b w x)) (Ugal (Kg := Kg) hT a b w x) :=
      (hF.hcd.differentiable (by norm_num) _).hasDerivAt
    refine (hFd.comp_hasFDerivAt x hU).congr_fderiv ?_
    ext v; simp [innerSL_apply_apply, real_inner_smul_left]
  hgΦ := (hF.cd1.comp (contDiff_Ugal_x (Kg := Kg) hT a b w)).smul (HU (Kg := Kg) (κ := κ) hT a).contDiff
  p0 := by
    have hU0 : ∀ x : Sp, |Ugal (Kg := Kg) hT a b w x| ≤
        (1 / 2) * ‖HU (Kg := Kg) (κ := κ) hT a‖ * ‖x‖ ^ 2 + |nR⁻¹ * ∑ i : ι, b i * w.1 i ^ 2| := fun x => by
      rw [Ugal_eq]
      refine (abs_add_le _ _).trans (add_le_add ?_ le_rfl)
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), mul_assoc]
      refine mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm _ _).trans ?_) (by norm_num)
      calc ‖HU (Kg := Kg) (κ := κ) hT a x‖ * ‖x‖ ≤ (‖HU (Kg := Kg) (κ := κ) hT a‖ * ‖x‖) * ‖x‖ :=
            mul_le_mul_of_nonneg_right ((HU (Kg := Kg) (κ := κ) hT a).le_opNorm x) (norm_nonneg _)
        _ = ‖HU (Kg := Kg) (κ := κ) hT a‖ * ‖x‖ ^ 2 := by ring
    refine ⟨|F 0| + L₁ * ((1 / 2) * ‖HU (Kg := Kg) (κ := κ) hT a‖ + |nR⁻¹ * ∑ i : ι, b i * w.1 i ^ 2|), 2, fun x => ?_⟩
    have h1 : |F (Ugal (Kg := Kg) hT a b w x)| ≤ |F 0| + L₁ * |Ugal (Kg := Kg) hT a b w x| := by
      have := hF.lip (Ugal (Kg := Kg) hT a b w x) 0
      rw [sub_zero] at this
      have := abs_sub_abs_le_abs_sub (F (Ugal (Kg := Kg) hT a b w x)) (F 0)
      linarith
    have h2 : ‖x‖ ^ 2 ≤ (1 + ‖x‖) ^ 2 := by nlinarith [norm_nonneg x]
    have h3 : (1 : ℝ) ≤ (1 + ‖x‖) ^ 2 := by nlinarith [norm_nonneg x]
    have hL1 := hF.hL1
    have hU := hU0 x
    nlinarith [mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ L₁ * ((1 / 2) * ‖HU (Kg := Kg) (κ := κ) hT a‖)),
      mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ |F 0| + L₁ * |nR⁻¹ * ∑ i : ι, b i * w.1 i ^ 2|)]
  p1 := by
    refine ⟨L₁ * ‖HU (Kg := Kg) (κ := κ) hT a‖, 1, fun x => ?_⟩
    rw [abs_of_nonneg (norm_nonneg _), norm_smul, Real.norm_eq_abs, pow_one]
    have h1 := mul_le_mul (hF.hd1 (Ugal (Kg := Kg) hT a b w x))
      ((HU (Kg := Kg) (κ := κ) hT a).le_opNorm x) (norm_nonneg _) hF.hL1
    nlinarith [mul_nonneg hF.hL1 (norm_nonneg (HU (Kg := Kg) (κ := κ) hT a))]
  p2 := by
    have hL1 := hF.hL1; have hL2 := hF.hL2
    refine ⟨L₂ * ‖HU (Kg := Kg) (κ := κ) hT a‖ ^ 2 + L₁ * ‖HU (Kg := Kg) (κ := κ) hT a‖, 2, fun x => ?_⟩
    have hfd := hasFDerivAt_gΦ_B (Kg := Kg) hT hF a b w x
    rw [abs_of_nonneg (norm_nonneg _), hfd.fderiv]
    have hn1 : ‖(deriv (deriv F) (Ugal (Kg := Kg) hT a b w x) •
          innerSL ℝ (HU (Kg := Kg) (κ := κ) hT a x)).smulRight (HU (Kg := Kg) (κ := κ) hT a x)‖ ≤
        L₂ * ‖HU (Kg := Kg) (κ := κ) hT a‖ ^ 2 * ‖x‖ ^ 2 := by
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
      simp only [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.smul_apply, innerSL_apply_apply,
        smul_eq_mul, norm_smul, Real.norm_eq_abs, abs_mul]
      have h1 := hF.hd2 (Ugal (Kg := Kg) hT a b w x)
      have h2 := abs_real_inner_le_norm (HU (Kg := Kg) (κ := κ) hT a x) v
      have h3 := (HU (Kg := Kg) (κ := κ) hT a).le_opNorm x
      calc |deriv (deriv F) (Ugal (Kg := Kg) hT a b w x)| * |⟪HU (Kg := Kg) (κ := κ) hT a x, v⟫| *
            ‖HU (Kg := Kg) (κ := κ) hT a x‖
          ≤ L₂ * (‖HU (Kg := Kg) (κ := κ) hT a x‖ * ‖v‖) * ‖HU (Kg := Kg) (κ := κ) hT a x‖ :=
            mul_le_mul_of_nonneg_right (mul_le_mul h1 h2 (abs_nonneg _) hF.hL2) (norm_nonneg _)
        _ = L₂ * ‖HU (Kg := Kg) (κ := κ) hT a x‖ ^ 2 * ‖v‖ := by ring
        _ ≤ L₂ * (‖HU (Kg := Kg) (κ := κ) hT a‖ * ‖x‖) ^ 2 * ‖v‖ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h3 2) hF.hL2)
              (norm_nonneg _)
        _ = L₂ * ‖HU (Kg := Kg) (κ := κ) hT a‖ ^ 2 * ‖x‖ ^ 2 * ‖v‖ := by ring
    have hn2 : ‖deriv F (Ugal (Kg := Kg) hT a b w x) • HU (Kg := Kg) (κ := κ) hT a‖ ≤
        L₁ * ‖HU (Kg := Kg) (κ := κ) hT a‖ := by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hF.hd1 _) (norm_nonneg _)
    have hle := (norm_add_le _ _).trans (add_le_add hn1 hn2)
    have hx2 : ‖x‖ ^ 2 ≤ (1 + ‖x‖) ^ 2 := by nlinarith [norm_nonneg x]
    have h12 : (1 : ℝ) ≤ (1 + ‖x‖) ^ 2 := by nlinarith [norm_nonneg x]
    nlinarith [mul_le_mul_of_nonneg_left hx2 (by positivity : (0 : ℝ) ≤ L₂ * ‖HU (Kg := Kg) (κ := κ) hT a‖ ^ 2),
      mul_le_mul_of_nonneg_left h12 (by positivity : (0 : ℝ) ≤ L₁ * ‖HU (Kg := Kg) (κ := κ) hT a‖)]

/-- Exact formula for `fderiv ℝ (obsB hT hF a b w).gΦ x`. -/
lemma fderiv_obsB_gΦ {F : ℝ → ℝ} {L₁ L₂ : ℝ} (hF : SmoothBnd F L₁ L₂)
    (a b : ι → ℝ) (w : (ι → ℝ) × (κ → Unit)) (x : Sp) :
    fderiv ℝ (obsB (Kg := Kg) hT hF a b w).gΦ x =
      (deriv (deriv F) (Ugal (Kg := Kg) hT a b w x) •
          innerSL ℝ (HU (Kg := Kg) (κ := κ) hT a x)).smulRight (HU (Kg := Kg) (κ := κ) hT a x) +
        deriv F (Ugal (Kg := Kg) hT a b w x) • HU (Kg := Kg) (κ := κ) hT a :=
  (hasFDerivAt_gΦ_B (Kg := Kg) hT hF a b w x).fderiv

/-- Joint measurability `MeasObs (obsB hT hF a b)`. -/
lemma measObs_obsB {F : ℝ → ℝ} {L₁ L₂ : ℝ} (hF : SmoothBnd F L₁ L₂) (a b : ι → ℝ) :
    MeasObs (obsB (Kg := Kg) hT hF a b (κ := κ)) := by
  have hUcont : Continuous fun p : ((ι → ℝ) × (κ → Unit)) × Sp => Ugal (Kg := Kg) hT a b p.1 p.2 :=
    (contDiff_Ugal_joint (Kg := Kg) hT a b).continuous
  have hcF : Continuous F := hF.hcd.continuous
  have hcF1 : Continuous (deriv F) := hF.cd1.continuous
  have hcF2 : Continuous (deriv (deriv F)) := hF.cont_d2
  refine ⟨(hcF.comp hUcont).measurable, ?_, ?_⟩
  · have cg : Continuous fun p : ((ι → ℝ) × (κ → Unit)) × Sp => (obsB (Kg := Kg) hT hF a b p.1).gΦ p.2 :=
      (hcF1.comp hUcont).smul ((HU (Kg := Kg) (κ := κ) hT a).continuous.comp continuous_snd)
    exact cg.norm.measurable
  · have ch : Continuous fun p : ((ι → ℝ) × (κ → Unit)) × Sp =>
        (deriv (deriv F) (Ugal (Kg := Kg) hT a b p.1 p.2) •
            innerSL ℝ (HU (Kg := Kg) (κ := κ) hT a p.2)).smulRight (HU (Kg := Kg) (κ := κ) hT a p.2) +
          deriv F (Ugal (Kg := Kg) hT a b p.1 p.2) • HU (Kg := Kg) (κ := κ) hT a := by
      have cHU : Continuous fun p : ((ι → ℝ) × (κ → Unit)) × Sp => HU (Kg := Kg) (κ := κ) hT a p.2 :=
        (HU (Kg := Kg) (κ := κ) hT a).continuous.comp continuous_snd
      have c1 : Continuous fun p : ((ι → ℝ) × (κ → Unit)) × Sp =>
          deriv (deriv F) (Ugal (Kg := Kg) hT a b p.1 p.2) • innerSL ℝ (HU (Kg := Kg) (κ := κ) hT a p.2) :=
        (hcF2.comp hUcont).smul ((innerSL ℝ : Sp →L[ℝ] Sp →L[ℝ] ℝ).continuous.comp cHU)
      have c2 : Continuous fun p : ((ι → ℝ) × (κ → Unit)) × Sp =>
          (deriv (deriv F) (Ugal (Kg := Kg) hT a b p.1 p.2) •
            innerSL ℝ (HU (Kg := Kg) (κ := κ) hT a p.2)).smulRight (HU (Kg := Kg) (κ := κ) hT a p.2) :=
        (ContinuousLinearMap.smulRightL ℝ ℝ ℝ Sp Sp).continuous₂.comp (c1.prodMk cHU)
      exact c2.add ((hcF1.comp hUcont).smul continuous_const)
    have e : (fun p : ((ι → ℝ) × (κ → Unit)) × Sp => ‖fderiv ℝ (obsB (Kg := Kg) hT hF a b p.1).gΦ p.2‖) =
        fun p => ‖(deriv (deriv F) (Ugal (Kg := Kg) hT a b p.1 p.2) •
            innerSL ℝ (HU (Kg := Kg) (κ := κ) hT a p.2)).smulRight (HU (Kg := Kg) (κ := κ) hT a p.2) +
          deriv F (Ugal (Kg := Kg) hT a b p.1 p.2) • HU (Kg := Kg) (κ := κ) hT a‖ :=
      funext fun p => congrArg norm (fderiv_obsB_gΦ hT hF a b p.1 p.2)
    rw [e]; exact ch.norm.measurable

/-- The uniform-in-`n` constant `cζ` for `obsB`. -/
noncomputable def cζB (L₁ L₂ B : ℝ) : ℝ :=
  4 * L₂ * B ^ 2 * ‖T0 hT (Kg := Kg)‖ ^ 2 + 2 * L₁ * B * (‖T0 hT (Kg := Kg)‖ + 1)

lemma cζB_nonneg {L₁ L₂ B : ℝ} (hL1 : 0 ≤ L₁) (hL2 : 0 ≤ L₂) (hB : 0 ≤ B) :
    0 ≤ cζB (Kg := Kg) hT L₁ L₂ B := by
  unfold cζB; positivity

/-- `ObsNormA` for `obsB` with `q = 2` and constant `cζB` independent of `n`. -/
lemma obsNormA_obsB [Nonempty ι] {Q : Est.Consts ι κ} {F : ℝ → ℝ} {L₁ L₂ B : ℝ}
    (hF : SmoothBnd F L₁ L₂) (hB : 0 ≤ B) {a b : ι → ℝ} (ha : ∀ i, |a i| ≤ B) :
    ObsNormA (obsB (Kg := Kg) hT hF a b (κ := κ)) Q (fun ξ => ‖ξ‖ ^ 2) (fun ς => ‖ς‖ ^ 2)
      (cζB (Kg := Kg) hT L₁ L₂ B) 2 := by
  have hs0 := Q.s_pos
  have hn := nR_pos Q
  have hHU := norm_HU_le (Kg := Kg) (κ := κ) hT hB ha
  have hM0 : 0 ≤ ‖T0 hT (Kg := Kg)‖ := norm_nonneg _
  have hL1 := hF.hL1; have hL2 := hF.hL2
  constructor
  · intro w z
    have hV1 : 1 ≤ Vw Q (fun ξ => ‖ξ‖ ^ 2) (fun ς => ‖ς‖ ^ 2) w z := one_le_Vw _ _ w z
    have hzV : ‖z‖ / Q.s ≤ Vw Q (fun ξ => ‖ξ‖ ^ 2) (fun ς => ‖ς‖ ^ 2) w z := by
      unfold Vw; linarith [Real.sqrt_nonneg (RS (fun ξ : ℝ => ‖ξ‖ ^ 2) (fun ς : Unit => ‖ς‖ ^ 2) w)]
    have hzV2 : ‖z‖ / Q.s ≤ Vw Q (fun ξ => ‖ξ‖ ^ 2) (fun ς => ‖ς‖ ^ 2) w z ^ 2 :=
      hzV.trans (by nlinarith)
    show ‖deriv F (Ugal hT a b w z) • HU hT a z‖ ≤ _
    rw [norm_smul, Real.norm_eq_abs]
    have hHUz : ‖HU (Kg := Kg) (κ := κ) hT a z‖ ≤ 2 * B * ‖T0 hT (Kg := Kg)‖ * nR⁻¹ * ‖z‖ :=
      ((HU (Kg := Kg) (κ := κ) hT a).le_opNorm z).trans (mul_le_mul_of_nonneg_right hHU (norm_nonneg z))
    have h1 : |deriv F (Ugal hT a b w z)| * ‖HU hT a z‖ ≤
        L₁ * (2 * B * ‖T0 hT (Kg := Kg)‖ * nR⁻¹ * ‖z‖) :=
      mul_le_mul (hF.hd1 _) hHUz (norm_nonneg _) hL1
    have eq1 : L₁ * (2 * B * ‖T0 hT (Kg := Kg)‖ * nR⁻¹ * ‖z‖) =
        (2 * L₁ * B * ‖T0 hT (Kg := Kg)‖) * Q.s⁻¹ * (‖z‖ / Q.s) := by
      rw [← Q.s_sq]; field_simp
    have hc : 2 * L₁ * B * ‖T0 hT (Kg := Kg)‖ ≤ cζB (Kg := Kg) hT L₁ L₂ B := by
      unfold cζB
      have h1 : 0 ≤ 4 * L₂ * B ^ 2 * ‖T0 hT (Kg := Kg)‖ ^ 2 := by positivity
      have h2 : 0 ≤ 2 * L₁ * B := by positivity
      linarith
    calc _ ≤ (2 * L₁ * B * ‖T0 hT (Kg := Kg)‖) * Q.s⁻¹ * (‖z‖ / Q.s) := h1.trans_eq eq1
      _ ≤ cζB (Kg := Kg) hT L₁ L₂ B * Q.s⁻¹ * Vw Q (fun ξ => ‖ξ‖ ^ 2) (fun ς => ‖ς‖ ^ 2) w z ^ 2 :=
          mul_le_mul (mul_le_mul_of_nonneg_right hc (inv_nonneg.2 hs0.le)) hzV2
            (div_nonneg (norm_nonneg _) hs0.le) (mul_nonneg (cζB_nonneg hT hL1 hL2 hB) (inv_nonneg.2 hs0.le))
  · intro w z
    have hV1 : 1 ≤ Vw Q (fun ξ => ‖ξ‖ ^ 2) (fun ς => ‖ς‖ ^ 2) w z := one_le_Vw _ _ w z
    have hzV : ‖z‖ / Q.s ≤ Vw Q (fun ξ => ‖ξ‖ ^ 2) (fun ς => ‖ς‖ ^ 2) w z := by
      unfold Vw; linarith [Real.sqrt_nonneg (RS (fun ξ : ℝ => ‖ξ‖ ^ 2) (fun ς : Unit => ‖ς‖ ^ 2) w)]
    have hzV2 : (‖z‖ / Q.s) ^ 2 ≤ Vw Q (fun ξ => ‖ξ‖ ^ 2) (fun ς => ‖ς‖ ^ 2) w z ^ 2 :=
      pow_le_pow_left₀ (div_nonneg (norm_nonneg _) hs0.le) hzV 2
    have h1V2 : 1 ≤ Vw Q (fun ξ => ‖ξ‖ ^ 2) (fun ς => ‖ς‖ ^ 2) w z ^ 2 := by nlinarith
    rw [fderiv_obsB_gΦ]
    set H := HU (Kg := Kg) (κ := κ) hT a
    have hn1 : ‖(deriv (deriv F) (Ugal hT a b w z) • innerSL ℝ (H z)).smulRight (H z)‖ ≤
        L₂ * ‖H‖ ^ 2 * ‖z‖ ^ 2 := by
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
      simp only [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.smul_apply, innerSL_apply_apply,
        smul_eq_mul, norm_smul, Real.norm_eq_abs, abs_mul]
      calc |deriv (deriv F) (Ugal hT a b w z)| * |⟪H z, v⟫| * ‖H z‖
          ≤ L₂ * (‖H z‖ * ‖v‖) * ‖H z‖ :=
            mul_le_mul_of_nonneg_right (mul_le_mul (hF.hd2 _) (abs_real_inner_le_norm _ _) (abs_nonneg _) hL2)
              (norm_nonneg _)
        _ = L₂ * ‖H z‖ ^ 2 * ‖v‖ := by ring
        _ ≤ L₂ * (‖H‖ * ‖z‖) ^ 2 * ‖v‖ :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (H.le_opNorm z) 2) hL2)
              (norm_nonneg _)
        _ = L₂ * ‖H‖ ^ 2 * ‖z‖ ^ 2 * ‖v‖ := by ring
    have hn2 : ‖deriv F (Ugal hT a b w z) • H‖ ≤ L₁ * ‖H‖ := by
      rw [norm_smul, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_right (hF.hd1 _) (norm_nonneg _)
    have hterm1 : L₂ * ‖H‖ ^ 2 * ‖z‖ ^ 2 ≤
        4 * L₂ * B ^ 2 * ‖T0 hT (Kg := Kg)‖ ^ 2 * nR⁻¹ * (‖z‖ / Q.s) ^ 2 := by
      have hsq := pow_le_pow_left₀ (norm_nonneg _) hHU 2
      have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq hL2) (sq_nonneg ‖z‖)
      refine h1.trans (le_of_eq ?_)
      rw [← Q.s_sq]; field_simp; ring
    have hterm2 : L₁ * ‖H‖ ≤ 2 * L₁ * B * ‖T0 hT (Kg := Kg)‖ * nR⁻¹ := by
      have := mul_le_mul_of_nonneg_left hHU hL1; linarith
    refine ((norm_add_le _ _).trans (add_le_add (hn1.trans hterm1) (hn2.trans hterm2))).trans ?_
    have hc1 : 0 ≤ 4 * L₂ * B ^ 2 * ‖T0 hT (Kg := Kg)‖ ^ 2 * nR⁻¹ := by positivity
    have hc2 : 0 ≤ 2 * L₁ * B * ‖T0 hT (Kg := Kg)‖ * nR⁻¹ := by positivity
    unfold cζB
    nlinarith [mul_le_mul_of_nonneg_left hzV2 hc1, mul_le_mul_of_nonneg_left h1V2 hc2,
      mul_nonneg (by positivity : (0 : ℝ) ≤ 2 * L₁ * B * nR⁻¹) (sq_nonneg (Vw Q (fun ξ => ‖ξ‖ ^ 2) (fun ς => ‖ς‖ ^ 2) w z))]

/-- `ObsW` (joint `C¹` and gradient bound in the labels `w`) for `obsB`. -/
lemma obsW_obsB [Nonempty ι] {Q : Est.Consts ι κ} {F : ℝ → ℝ} {L₁ L₂ B : ℝ}
    (hF : SmoothBnd F L₁ L₂) (hB : 0 ≤ B) {a b : ι → ℝ} (hb : ∀ i, |b i| ≤ B) :
    ObsW (obsB (Kg := Kg) hT hF a b (κ := κ)) Q (fun ξ => ‖ξ‖ ^ 2) (fun ς => ‖ς‖ ^ 2)
      (cζB (Kg := Kg) hT L₁ L₂ B) 2 := by
  have hs0 := Q.s_pos
  have hn := nR_pos Q
  have hL1 := hF.hL1; have hL2 := hF.hL2
  constructor
  · exact (hF.hcd.of_le (by norm_num)).comp ((contDiff_Ugal_joint hT a b).of_le (by norm_num))
  · intro w z
    have hU : HasFDerivAt (fun w' : (ι → ℝ) × (κ → Unit) => Ugal hT a b w' z)
        ((nR⁻¹ • ∑ i : ι, (2 * b i * w.1 i) •
          ((ContinuousLinearMap.proj (R := ℝ) i).comp (ContinuousLinearMap.fst ℝ (ι → ℝ) (κ → Unit))))) w := by
      have e : (fun w' : (ι → ℝ) × (κ → Unit) => Ugal hT a b w' z) =
          fun w' => (1 / 2) * ⟪HU hT a z, z⟫ + nR⁻¹ * ∑ i : ι, b i * w'.1 i ^ 2 :=
        funext fun w' => Ugal_eq hT a b w' z
      rw [e]
      have hsum : HasFDerivAt (fun w' : (ι → ℝ) × (κ → Unit) => ∑ i : ι, b i * w'.1 i ^ 2)
          (∑ i : ι, (2 * b i * w.1 i) •
            ((ContinuousLinearMap.proj (R := ℝ) i).comp (ContinuousLinearMap.fst ℝ (ι → ℝ) (κ → Unit)))) w := by
        have hi : ∀ i : ι, HasFDerivAt (fun w' : (ι → ℝ) × (κ → Unit) => b i * w'.1 i ^ 2)
            ((2 * b i * w.1 i) •
              ((ContinuousLinearMap.proj (R := ℝ) i).comp (ContinuousLinearMap.fst ℝ (ι → ℝ) (κ → Unit)))) w := fun i => by
          have hp : HasFDerivAt (fun w' : (ι → ℝ) × (κ → Unit) => w'.1 i)
              ((ContinuousLinearMap.proj (R := ℝ) i).comp (ContinuousLinearMap.fst ℝ (ι → ℝ) (κ → Unit))) w :=
            ((ContinuousLinearMap.proj (R := ℝ) i).comp (ContinuousLinearMap.fst ℝ (ι → ℝ) (κ → Unit))).hasFDerivAt
          have hsq : HasDerivAt (fun u : ℝ => b i * u ^ 2) (2 * b i * w.1 i) (w.1 i) := by
            have := ((hasDerivAt_pow 2 (w.1 i)).const_mul (b i))
            convert this using 1; ring
          exact hsq.comp_hasFDerivAt (f := fun w' : (ι → ℝ) × (κ → Unit) => w'.1 i) w hp
        exact HasFDerivAt.fun_sum fun i _ => hi i
      have htot := (hsum.const_mul nR⁻¹).const_add ((1 / 2) * ⟪HU hT a z, z⟫)
      convert htot using 1
    have hFd : HasDerivAt F (deriv F (Ugal hT a b w z)) (Ugal hT a b w z) :=
      (hF.hcd.differentiable (by norm_num) _).hasDerivAt
    have hcomp := hFd.comp_hasFDerivAt w hU
    change rowNormSq (fderiv ℝ (F ∘ fun w' => Ugal hT a b w' z) w) ≤ _
    rw [hcomp.fderiv]
    unfold rowNormSq
    have hR0 : ∀ j : κ, ‖(deriv F (Ugal hT a b w z) • (nR⁻¹ • ∑ i : ι, (2 * b i * w.1 i) •
        ((ContinuousLinearMap.proj (R := ℝ) i).comp (ContinuousLinearMap.fst ℝ (ι → ℝ) (κ → Unit))))) ∘L
        incR ι ℝ j‖ ^ 2 = 0 := fun j => by
      have : (deriv F (Ugal hT a b w z) • (nR⁻¹ • ∑ i : ι, (2 * b i * w.1 i) •
          ((ContinuousLinearMap.proj (R := ℝ) i).comp (ContinuousLinearMap.fst ℝ (ι → ℝ) (κ → Unit))))) ∘L
          incR ι ℝ j = 0 := by
        ext e; simp [incR]
      rw [this, norm_zero, zero_pow two_ne_zero]
    rw [Finset.sum_eq_zero fun j _ => hR0 j, add_zero]
    have hL : ∀ i : ι, ‖(deriv F (Ugal hT a b w z) • (nR⁻¹ • ∑ i' : ι, (2 * b i' * w.1 i') •
        ((ContinuousLinearMap.proj (R := ℝ) i').comp (ContinuousLinearMap.fst ℝ (ι → ℝ) (κ → Unit))))) ∘L
        incL κ Unit i‖ ^ 2 ≤ (2 * L₁ * B * nR⁻¹) ^ 2 * ‖w.1 i‖ ^ 2 := fun i => by
      have hop : ‖(deriv F (Ugal hT a b w z) • (nR⁻¹ • ∑ i' : ι, (2 * b i' * w.1 i') •
          ((ContinuousLinearMap.proj (R := ℝ) i').comp (ContinuousLinearMap.fst ℝ (ι → ℝ) (κ → Unit))))) ∘L
          incL κ Unit i‖ ≤ 2 * L₁ * B * nR⁻¹ * ‖w.1 i‖ := by
        refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun e => ?_
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.sum_apply,
          ContinuousLinearMap.proj_apply, ContinuousLinearMap.coe_fst', smul_eq_mul]
        have hsum : ∑ i' : ι, 2 * b i' * w.1 i' * (incL κ Unit i e).1 i' = 2 * b i * w.1 i * e := by
          rw [Finset.sum_eq_single i (fun i' _ hi' => by simp [incL, hi']) (by simp)]
          simp [incL]
        rw [hsum, Real.norm_eq_abs]
        simp only [abs_mul, abs_of_nonneg (inv_nonneg.2 hn.le), abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
        have h1 := hF.hd1 (Ugal hT a b w z)
        have h2 := hb i
        have h3 : |w.1 i| = ‖w.1 i‖ := (Real.norm_eq_abs _).symm
        have h4 : |e| = ‖e‖ := (Real.norm_eq_abs _).symm
        rw [h3, h4]
        calc |deriv F (Ugal hT a b w z)| * (nR⁻¹ * (2 * |b i| * ‖w.1 i‖ * ‖e‖))
            ≤ L₁ * (nR⁻¹ * (2 * B * ‖w.1 i‖ * ‖e‖)) := by gcongr
          _ = 2 * L₁ * B * nR⁻¹ * ‖w.1 i‖ * ‖e‖ := by ring
      have hsq := pow_le_pow_left₀ (norm_nonneg _) hop 2
      rw [mul_pow] at hsq; exact hsq
    have hsumL : ∑ i : ι, ‖(deriv F (Ugal hT a b w z) • (nR⁻¹ • ∑ i' : ι, (2 * b i' * w.1 i') •
        ((ContinuousLinearMap.proj (R := ℝ) i').comp (ContinuousLinearMap.fst ℝ (ι → ℝ) (κ → Unit))))) ∘L
        incL κ Unit i‖ ^ 2 ≤ (2 * L₁ * B * Q.s⁻¹) ^ 2 * RS (fun ξ : ℝ => ‖ξ‖ ^ 2) (fun ς : Unit => ‖ς‖ ^ 2) w := by
      refine (Finset.sum_le_sum fun i _ => hL i).trans ?_
      rw [← Finset.mul_sum]
      have hRS : nR⁻¹ * ∑ i : ι, ‖w.1 i‖ ^ 2 ≤ RS (fun ξ : ℝ => ‖ξ‖ ^ 2) (fun ς : Unit => ‖ς‖ ^ 2) w := by
        unfold RS
        have : (0 : ℝ) ≤ ∑ j : κ, ‖w.2 j‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
        nlinarith [inv_nonneg.2 hn.le]
      have eq1 : (2 * L₁ * B * nR⁻¹) ^ 2 * ∑ i : ι, ‖w.1 i‖ ^ 2 =
          (2 * L₁ * B * Q.s⁻¹) ^ 2 * (nR⁻¹ * ∑ i : ι, ‖w.1 i‖ ^ 2) := by
        rw [← Q.s_sq]; field_simp
      rw [eq1]
      exact mul_le_mul_of_nonneg_left hRS (sq_nonneg _)
    have hRS_le : RS (fun ξ : ℝ => ‖ξ‖ ^ 2) (fun ς : Unit => ‖ς‖ ^ 2) w ≤
        Vw Q (fun ξ => ‖ξ‖ ^ 2) (fun ς => ‖ς‖ ^ 2) w z ^ 2 := by
      have hRS0 : 0 ≤ RS (fun ξ : ℝ => ‖ξ‖ ^ 2) (fun ς : Unit => ‖ς‖ ^ 2) w := by
        unfold RS; exact mul_nonneg (inv_nonneg.2 hn.le)
          (add_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
      have h1 : Real.sqrt (RS (fun ξ : ℝ => ‖ξ‖ ^ 2) (fun ς : Unit => ‖ς‖ ^ 2) w) ≤
          Vw Q (fun ξ => ‖ξ‖ ^ 2) (fun ς => ‖ς‖ ^ 2) w z := by
        unfold Vw; linarith [div_nonneg (norm_nonneg z) hs0.le]
      have h2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
      rwa [Real.sq_sqrt hRS0] at h2
    have hV1 : 1 ≤ Vw Q (fun ξ => ‖ξ‖ ^ 2) (fun ς => ‖ς‖ ^ 2) w z := one_le_Vw _ _ w z
    have hV21 : 1 ≤ Vw Q (fun ξ => ‖ξ‖ ^ 2) (fun ς => ‖ς‖ ^ 2) w z ^ 2 := by nlinarith
    have hV24 : Vw Q (fun ξ => ‖ξ‖ ^ 2) (fun ς => ‖ς‖ ^ 2) w z ^ 2 ≤
        (Vw Q (fun ξ => ‖ξ‖ ^ 2) (fun ς => ‖ς‖ ^ 2) w z ^ 2) ^ 2 := by nlinarith
    have hc : 2 * L₁ * B ≤ cζB (Kg := Kg) hT L₁ L₂ B := by
      unfold cζB
      have h1 : 0 ≤ 4 * L₂ * B ^ 2 * ‖T0 hT (Kg := Kg)‖ ^ 2 := by positivity
      have h2 : 0 ≤ 2 * L₁ * B * ‖T0 hT (Kg := Kg)‖ := by positivity
      linarith
    have hcsq : (2 * L₁ * B * Q.s⁻¹) ^ 2 ≤ (cζB (Kg := Kg) hT L₁ L₂ B * Q.s⁻¹) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right hc (inv_nonneg.2 hs0.le)) 2
    calc _ ≤ (2 * L₁ * B * Q.s⁻¹) ^ 2 * RS (fun ξ : ℝ => ‖ξ‖ ^ 2) (fun ς : Unit => ‖ς‖ ^ 2) w := hsumL
      _ ≤ (cζB (Kg := Kg) hT L₁ L₂ B * Q.s⁻¹) ^ 2 *
            (Vw Q (fun ξ => ‖ξ‖ ^ 2) (fun ς => ‖ς‖ ^ 2) w z ^ 2) ^ 2 :=
          mul_le_mul hcsq (hRS_le.trans hV24) (by
            unfold RS; exact mul_nonneg (inv_nonneg.2 hn.le)
              (add_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)))
            (sq_nonneg _)
      _ = (cζB (Kg := Kg) hT L₁ L₂ B * Q.s⁻¹ * Vw Q (fun ξ => ‖ξ‖ ^ 2) (fun ς => ‖ς‖ ^ 2) w z ^ 2) ^ 2 := by ring

/-- Polynomial growth of `|(obsB w).Φ 0|`. -/
lemma zero_obsB [Nonempty ι] {F : ℝ → ℝ} {L₁ L₂ B : ℝ}
    (hF : SmoothBnd F L₁ L₂) (hB : 0 ≤ B) {a b : ι → ℝ} (hb : ∀ i, |b i| ≤ B) :
    ∃ (c : ℝ) (m : ℕ), ∀ w : (ι → ℝ) × (κ → Unit), |(obsB (Kg := Kg) (κ := κ) hT hF a b w).Φ 0| ≤ c * (1 + ‖w‖) ^ m := by
  have hn : (0 : ℝ) < nR := Nat.cast_pos.2 Fintype.card_pos
  refine ⟨|F 0| + L₁ * B, 2, fun w => ?_⟩
  show |F (Ugal (Kg := Kg) (κ := κ) hT a b w 0)| ≤ _
  have h1 : |F (Ugal (Kg := Kg) (κ := κ) hT a b w 0)| ≤ |F 0| + L₁ * |Ugal (Kg := Kg) (κ := κ) hT a b w 0| := by
    have := hF.lip (Ugal (Kg := Kg) (κ := κ) hT a b w 0) 0
    rw [sub_zero] at this
    linarith [abs_sub_abs_le_abs_sub (F (Ugal (Kg := Kg) (κ := κ) hT a b w 0)) (F 0)]
  have hU0 : |Ugal (Kg := Kg) (κ := κ) hT a b w 0| ≤ B * ‖w‖ ^ 2 := by
    rw [Ugal_eq, map_zero, inner_zero_left, mul_zero, zero_add, abs_mul, abs_of_nonneg (inv_nonneg.2 hn.le)]
    have hsum : |∑ i : ι, b i * w.1 i ^ 2| ≤ nR * (B * ‖w‖ ^ 2) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hterm : ∀ i : ι, |b i * w.1 i ^ 2| ≤ B * ‖w‖ ^ 2 := fun i => by
        rw [abs_mul, abs_of_nonneg (sq_nonneg (w.1 i))]
        have hw : |w.1 i| ≤ ‖w‖ := by
          rw [← Real.norm_eq_abs]
          exact (norm_le_pi_norm w.1 i).trans (norm_fst_le w)
        have hw2 : w.1 i ^ 2 ≤ ‖w‖ ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hw 2
        exact mul_le_mul (hb i) hw2 (sq_nonneg _) hB
      calc _ ≤ ∑ _i : ι, (B * ‖w‖ ^ 2) := Finset.sum_le_sum fun i _ => hterm i
        _ = nR * (B * ‖w‖ ^ 2) := by simp
    calc nR⁻¹ * |∑ i : ι, b i * w.1 i ^ 2| ≤ nR⁻¹ * (nR * (B * ‖w‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left hsum (inv_nonneg.2 hn.le)
      _ = B * ‖w‖ ^ 2 := by field_simp
  have h2 : ‖w‖ ^ 2 ≤ (1 + ‖w‖) ^ 2 := by nlinarith [norm_nonneg w]
  have h3 : (1 : ℝ) ≤ (1 + ‖w‖) ^ 2 := by nlinarith [norm_nonneg w]
  have hL1 := hF.hL1
  nlinarith [mul_le_mul_of_nonneg_left (hU0.trans (mul_le_mul_of_nonneg_left h2 hB)) hL1,
    mul_le_mul_of_nonneg_left h3 (abs_nonneg (F 0))]

end Size

end GalerkinObs

/-! ### Decoupled `s = 0` expectation limit and `ClassB` construction -/

section DecoupledLimit

variable {ψ r' : ℝ → ℝ} {T α : ℝ} {PL : Measure ℝ} {N M : ℕ → ℕ}

/-- The single-row decoupled expectation `E_{ξ, z} [‖(rdLL (ℓ*(ξ, z))).1‖² + ‖(rdLL (ℓ*(ξ, z))).2‖²]`
at Galerkin level `K`. -/
noncomputable def μL_dec (D : GalFam ψ r' T α PL N M) (hT : 0 < T) (K : ℕ) : ℝ :=
  ∫ ξ, (∫ z, ⟪T0 hT (((D.FL K).withT (D.S K).tL).sol ξ z),
    ((D.FL K).withT (D.S K).tL).sol ξ z⟫ ∂(multivariateGaussian 0 (D.S K).QR)) ∂PL

/-- Exact decoupled expectation of `Ugal a b w (X_0)` at size `n`:
`E_0[U_n] = (n⁻¹ ∑ a_i) · μL_dec + (n⁻¹ ∑ b_i) · E_{PL}[ξ²]`. -/
lemma integral_Ugal_zero [IsGaussian PL] (D : GalFam ψ r' T α PL N M) (hT : 0 < T) (K : ℕ)
    {a b : ∀ n, Fin (N n) → ℝ} {B : ℝ} (hB : 0 ≤ B) (ha : ∀ n i, |a n i| ≤ B) (hb : ∀ n i, |b n i| ≤ B)
    (n : ℕ) :
    ∫ p, Ugal hT (a n) (b n) p.1 ((((D.S K).seqFam (D.H K) (D.Q K) (D.same K) (0:ℝ) () n).m p.1).X
        (Frozen.Core.thS 0 p.2))
        ∂(PA (Fin (N n)) (Fin (M n)) PL (Measure.dirac ()) _) =
      ((N n : ℝ)⁻¹ * ∑ i : Fin (N n), a n i) * μL_dec D hT K +
        ((N n : ℝ)⁻¹ * ∑ i : Fin (N n), b n i) * ∫ ξ, ξ ^ 2 ∂PL := by
  have : ∀ k, Nonempty (Fin (N k)) := fun k => ⟨⟨0, D.N_pos k⟩⟩
  have : ∀ k, Nonempty (Fin (M k)) := fun k => ⟨⟨0, D.M_pos k⟩⟩
  set Fn := (D.S K).seqFam (D.H K) (D.Q K) (D.same K) (0:ℝ) () n
  set μL := Measure.pi fun _ : Fin (N n) => PL
  set μR := Measure.pi fun _ : Fin (M n) => Measure.dirac ()
  set μW := μL.prod μR
  set γ := gaussPi (NC (Fin (N n)) (Fin (M n)) (Fin (K + 1) ⊕ Fin (K + 1)) + 1)
  have hNpos : (0 : ℝ) < N n := by exact_mod_cast D.N_pos n
  -- Use `PopSol.obs_smooth_paper` on `obsB smoothBnd_id` to get integrability of `Ugal` for free!
  have hL : RowC1 (D.FL K) ‖cL (Kg := K + 1) T‖ := rowC1_L (D.hgL K) ((D.H K).regL.hc 0)
  have hR : RowC1 (D.FR K) ‖cL (Kg := K + 1) T‖ := rowC1_unit ((D.H K).regR.hc ()) (norm_nonneg _)
  obtain ⟨C, hC⟩ := PopSol.obs_smooth_paper (D.S K) (D.H K) hL hR (D.Q K) (D.same K) (0:ℝ) ()
    (cζB_nonneg (Kg := K + 1) hT zero_le_one le_rfl hB) 2
  have hMem : MemLp (fun p => Ugal hT (a n) (b n) p.1 ((Fn.m p.1).X (Frozen.Core.thS 0 p.2))) 2
      (PA (Fin (N n)) (Fin (M n)) PL (Measure.dirac ()) _) :=
    ((hC n (obsB hT smoothBnd_id (a n) (b n)) (measObs_obsB hT smoothBnd_id (a n) (b n))
      (obsNormA_obsB hT smoothBnd_id hB (ha n)) (zero_obsB hT smoothBnd_id hB (hb n))
      0 ⟨le_rfl, zero_le_one⟩).2 (obsW_obsB hT smoothBnd_id hB (hb n))).1
  have hInt : Integrable (fun p => Ugal hT (a n) (b n) p.1 ((Fn.m p.1).X (Frozen.Core.thS 0 p.2)))
      (PA (Fin (N n)) (Fin (M n)) PL (Measure.dirac ()) _) := hMem.integrable one_le_two
  rw [PA, PW, integral_prod _ hInt]
  -- Evaluate the inner Gaussian integral for each `w` via `RowSep.X_rows` + `xr_L` + `integral_noise`
  have hinner : ∀ w : (Fin (N n) → ℝ) × (Fin (M n) → Unit),
      ∫ g, Ugal hT (a n) (b n) w ((Fn.m w).X (Frozen.Core.thS 0 g)) ∂γ =
        (N n : ℝ)⁻¹ * ∑ i : Fin (N n),
          (a n i * (∫ z, ⟪T0 hT (((D.FL K).withT (D.S K).tL).sol (w.1 i) z),
              ((D.FL K).withT (D.S K).tL).sol (w.1 i) z⟫ ∂(multivariateGaussian 0 (D.S K).QR)) +
            b n i * w.1 i ^ 2) := fun w => by
    have hterm : ∀ i : Fin (N n),
        Integrable (fun g => a n i * ⟪T0 hT (rowL (Sum.inl i) ((Fn.m w).X (Frozen.Core.thS 0 g))),
            rowL (Sum.inl i) ((Fn.m w).X (Frozen.Core.thS 0 g))⟫ + b n i * w.1 i ^ 2) γ ∧
        ∫ g, (a n i * ⟪T0 hT (rowL (Sum.inl i) ((Fn.m w).X (Frozen.Core.thS 0 g))),
            rowL (Sum.inl i) ((Fn.m w).X (Frozen.Core.thS 0 g))⟫ + b n i * w.1 i ^ 2) ∂γ =
          a n i * (∫ z, ⟪T0 hT (((D.FL K).withT (D.S K).tL).sol (w.1 i) z),
            ((D.FL K).withT (D.S K).tL).sol (w.1 i) z⟫ ∂(multivariateGaussian 0 (D.S K).QR)) +
            b n i * w.1 i ^ 2 := fun i => by
      have hsol : ∀ g, rowL (Sum.inl i) ((Fn.m w).X (Frozen.Core.thS 0 g)) =
          ((D.FL K).withT (D.S K).tL).sol (w.1 i) (noiseMap (un (Fn.m w) (Sum.inl i)) g) := fun g => by
        have h1 := rowL_X (Fn.R w) _ (thS0_fst g) (Sum.inl i)
        have h2 := xr_L (Fn.RI w) i g
        exact h1.trans h2
      have hcov : noiseCov (un (Fn.m w) (Sum.inl i)) = (D.S K).QR := by
        have h1 := noiseCov_L (Fn.C w) i
        have h2 : (Fn.C w).QR = (D.S K).QR := rfl
        rw [h1, h2]
      set ψi : EuclideanSpace ℝ (Fin (K + 1) ⊕ Fin (K + 1)) → ℝ := fun z =>
        ⟪T0 hT (((D.FL K).withT (D.S K).tL).sol (w.1 i) z), ((D.FL K).withT (D.S K).tL).sol (w.1 i) z⟫
      have hcψ : Continuous ψi :=
        ((T0 hT).continuous.comp (((D.FL K).withT (D.S K).tL).continuous_sol.comp
          (continuous_const.prodMk continuous_id))).inner
          (((D.FL K).withT (D.S K).tL).continuous_sol.comp (continuous_const.prodMk continuous_id))
      have hbdψ : ∀ z, |ψi z| ≤ ‖T0 hT (Kg := K + 1)‖ * (2 * ((D.FL K).withT (D.S K).tL).μ⁻¹ ^ 2) *
          (‖z‖ ^ 2 + ‖((D.FL K).withT (D.S K).tL).g (w.1 i) 0‖ ^ 2) := fun z => by
        have hns := ((D.FL K).withT (D.S K).tL).norm_sol_le (w.1 i) z
        have h1 : |ψi z| ≤ ‖T0 hT (Kg := K + 1)‖ * ‖((D.FL K).withT (D.S K).tL).sol (w.1 i) z‖ ^ 2 := by
          refine (abs_real_inner_le_norm _ _).trans ?_
          have := (T0 hT).le_opNorm (((D.FL K).withT (D.S K).tL).sol (w.1 i) z)
          nlinarith [norm_nonneg (((D.FL K).withT (D.S K).tL).sol (w.1 i) z)]
        have h2 : ‖((D.FL K).withT (D.S K).tL).sol (w.1 i) z‖ ^ 2 ≤
            2 * ((D.FL K).withT (D.S K).tL).μ⁻¹ ^ 2 *
              (‖z‖ ^ 2 + ‖((D.FL K).withT (D.S K).tL).g (w.1 i) 0‖ ^ 2) := by
          have hsq := pow_le_pow_left₀ (norm_nonneg _) hns 2
          rw [div_pow, div_eq_mul_inv, ← inv_pow] at hsq
          nlinarith [sq_nonneg (‖z‖ - ‖((D.FL K).withT (D.S K).tL).g (w.1 i) 0‖),
            sq_nonneg ((D.FL K).withT (D.S K).tL).μ⁻¹]
        exact h1.trans ((mul_le_mul_of_nonneg_left h2 (norm_nonneg _)).trans_eq (by ring))
      have hpg : PolyGrowth (fun g => ψi (noiseMap (un (Fn.m w) (Sum.inl i)) g)) := by
        set C1 := ‖T0 hT (Kg := K + 1)‖ * (2 * ((D.FL K).withT (D.S K).tL).μ⁻¹ ^ 2)
        have hC1 : 0 ≤ C1 := by positivity
        have hnm : ∃ L ≥ 0, ∀ g, ‖noiseMap (un (Fn.m w) (Sum.inl i)) g‖ ≤ L * ‖g‖ := by
          refine ⟨∑ c, ‖un (Fn.m w) (Sum.inl i) c‖, Finset.sum_nonneg fun _ _ => norm_nonneg _, fun g => ?_⟩
          refine (norm_sum_le _ _).trans ?_
          rw [Finset.sum_mul]
          refine Finset.sum_le_sum fun c _ => ?_
          rw [norm_smul, Real.norm_eq_abs, ← Real.norm_eq_abs]
          exact (mul_le_mul_of_nonneg_right (norm_le_pi_norm g c) (norm_nonneg _)).trans_eq (mul_comm _ _)
        obtain ⟨L, hL0, hL⟩ := hnm
        refine ⟨C1 * (L ^ 2 + ‖((D.FL K).withT (D.S K).tL).g (w.1 i) 0‖ ^ 2), 2, fun g => ?_⟩
        refine (hbdψ _).trans ?_
        have h1 : ‖noiseMap (un (Fn.m w) (Sum.inl i)) g‖ ^ 2 ≤ L ^ 2 * (1 + ‖g‖) ^ 2 := by
          calc ‖noiseMap (un (Fn.m w) (Sum.inl i)) g‖ ^ 2 ≤ (L * ‖g‖) ^ 2 :=
                pow_le_pow_left₀ (norm_nonneg _) (hL g) 2
            _ = L ^ 2 * ‖g‖ ^ 2 := mul_pow _ _ _
            _ ≤ L ^ 2 * (1 + ‖g‖) ^ 2 := mul_le_mul_of_nonneg_left (by nlinarith [norm_nonneg g]) (sq_nonneg _)
        have h2 : (1 : ℝ) ≤ (1 + ‖g‖) ^ 2 := by nlinarith [norm_nonneg g]
        nlinarith [mul_le_mul_of_nonneg_left h1 hC1,
          mul_le_mul_of_nonneg_left h2 (mul_nonneg hC1 (sq_nonneg ‖((D.FL K).withT (D.S K).tL).g (w.1 i) 0‖))]
      have hc' : Continuous (fun g => ψi (noiseMap (un (Fn.m w) (Sum.inl i)) g)) :=
        hcψ.comp (continuous_noiseMap _)
      have hiψ : Integrable (fun g => ψi (noiseMap (un (Fn.m w) (Sum.inl i)) g)) γ :=
        hpg.integrable hc'.aestronglyMeasurable
      have heq_in := integral_noise (un (Fn.m w) (Sum.inl i)) hcψ.aestronglyMeasurable
      rw [hcov] at heq_in
      simp_rw [hsol]
      refine ⟨(hiψ.const_mul (a n i)).add (integrable_const _), ?_⟩
      rw [integral_add (hiψ.const_mul (a n i)) (integrable_const _), integral_const_mul, heq_in, integral_const]
      simp [probReal_univ]
    unfold Ugal
    simp only [Fintype.card_fin]
    rw [integral_const_mul, integral_finsetSum _ fun i _ => (hterm i).1]
    congr 1
    exact Finset.sum_congr rfl fun i _ => (hterm i).2
  change ∫ w, (∫ g, Ugal hT (a n) (b n) w ((Fn.m w).X (Frozen.Core.thS 0 g)) ∂γ) ∂μW = _
  simp_rw [hinner]
  -- Now integrate over `w = (ξ, ()) ~ μL.prod μR`
  set fY : ℝ → ℝ := fun ξ =>
    ∫ z, ⟪T0 hT (((D.FL K).withT (D.S K).tL).sol ξ z),
      ((D.FL K).withT (D.S K).tL).sol ξ z⟫ ∂(multivariateGaussian 0 (D.S K).QR)
  have hfY_int : Integrable fY PL := by
    have hL' := hL.withT (D.S K).tL
    have hR' := hR.withT (D.S K).tR
    have hm := rowMom_gauss PL (Measure.dirac ()) hL' hR'
    have hcont : Continuous fun p : ℝ × EuclideanSpace ℝ (Fin (K + 1) ⊕ Fin (K + 1)) =>
        ⟪T0 hT (((D.FL K).withT (D.S K).tL).sol p.1 p.2), ((D.FL K).withT (D.S K).tL).sol p.1 p.2⟫ :=
      ((T0 hT).continuous.comp ((D.FL K).withT (D.S K).tL).continuous_sol).inner
        ((D.FL K).withT (D.S K).tL).continuous_sol
    have hsm : StronglyMeasurable fY := hcont.stronglyMeasurable.integral_prod_right'
    have hmvg2 : Integrable (fun z : EuclideanSpace ℝ (Fin (K + 1) ⊕ Fin (K + 1)) => ‖z‖ ^ 2)
        (multivariateGaussian 0 (D.S K).QR) := by
      have h4 := gauss_four (multivariateGaussian 0 (D.S K).QR)
      refine ((integrable_const (1:ℝ)).add h4).mono' (continuous_norm.pow 2).aestronglyMeasurable
        (Filter.Eventually.of_forall fun z => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      simp only [Pi.add_apply]; nlinarith [sq_nonneg (‖z‖ ^ 2 - 1)]
    set C1 := ‖T0 hT (Kg := K + 1)‖ * (2 * ((D.FL K).withT (D.S K).tL).μ⁻¹ ^ 2)
    have hdom : Integrable (fun ξ => C1 * ((∫ z, ‖z‖ ^ 2 ∂(multivariateGaussian 0 (D.S K).QR)) +
        g0sq ((D.FL K).withT (D.S K).tL) ξ)) PL :=
      ((integrable_const _).add (hm.gL 1 |>.congr (Filter.Eventually.of_forall fun _ => pow_one _))).const_mul C1
    refine hdom.mono' hsm.aestronglyMeasurable (Filter.Eventually.of_forall fun ξ => ?_)
    rw [Real.norm_eq_abs]
    refine abs_integral_le_integral_abs.trans ?_
    have hbd : ∀ z, |⟪T0 hT (((D.FL K).withT (D.S K).tL).sol ξ z),
        ((D.FL K).withT (D.S K).tL).sol ξ z⟫| ≤
        C1 * (‖z‖ ^ 2 + g0sq ((D.FL K).withT (D.S K).tL) ξ) := fun z => by
      have hns := ((D.FL K).withT (D.S K).tL).norm_sol_le ξ z
      have h1 : |⟪T0 hT (((D.FL K).withT (D.S K).tL).sol ξ z), ((D.FL K).withT (D.S K).tL).sol ξ z⟫| ≤
          ‖T0 hT (Kg := K + 1)‖ * ‖((D.FL K).withT (D.S K).tL).sol ξ z‖ ^ 2 := by
        refine (abs_real_inner_le_norm _ _).trans ?_
        have := (T0 hT).le_opNorm (((D.FL K).withT (D.S K).tL).sol ξ z)
        nlinarith [norm_nonneg (((D.FL K).withT (D.S K).tL).sol ξ z)]
      have h2 : ‖((D.FL K).withT (D.S K).tL).sol ξ z‖ ^ 2 ≤
          2 * ((D.FL K).withT (D.S K).tL).μ⁻¹ ^ 2 * (‖z‖ ^ 2 + g0sq ((D.FL K).withT (D.S K).tL) ξ) := by
        have hsq := pow_le_pow_left₀ (norm_nonneg _) hns 2
        rw [div_pow, div_eq_mul_inv, ← inv_pow] at hsq
        unfold g0sq
        nlinarith [sq_nonneg (‖z‖ - ‖((D.FL K).withT (D.S K).tL).g ξ 0‖),
          sq_nonneg ((D.FL K).withT (D.S K).tL).μ⁻¹]
      exact h1.trans ((mul_le_mul_of_nonneg_left h2 (norm_nonneg _)).trans_eq (by ring))
    have hdomz : Integrable (fun z => C1 * (‖z‖ ^ 2 + g0sq ((D.FL K).withT (D.S K).tL) ξ))
        (multivariateGaussian 0 (D.S K).QR) := (hmvg2.add (integrable_const _)).const_mul C1
    have hsol_z : Continuous (((D.FL K).withT (D.S K).tL).sol ξ) :=
      ((D.FL K).withT (D.S K).tL).continuous_sol.comp (continuous_const.prodMk continuous_id)
    have hc_z : Continuous fun z => ⟪T0 hT (((D.FL K).withT (D.S K).tL).sol ξ z),
        ((D.FL K).withT (D.S K).tL).sol ξ z⟫ := ((T0 hT).continuous.comp hsol_z).inner hsol_z
    have hi_z : Integrable (fun z => |⟪T0 hT (((D.FL K).withT (D.S K).tL).sol ξ z),
        ((D.FL K).withT (D.S K).tL).sol ξ z⟫|) (multivariateGaussian 0 (D.S K).QR) :=
      hdomz.mono' hc_z.abs.aestronglyMeasurable (Filter.Eventually.of_forall fun z => by
        rw [Real.norm_eq_abs, abs_abs]; exact hbd z)
    refine (integral_mono hi_z hdomz hbd).trans (le_of_eq ?_)
    rw [integral_const_mul, integral_add hmvg2 (integrable_const _), integral_const]
    simp [probReal_univ]
  have hfZ_int : Integrable (fun ξ : ℝ => ξ ^ 2) PL := by
    have h4 := gauss_four PL
    refine ((integrable_const (1:ℝ)).add h4).mono' (continuous_id.pow 2).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ξ => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have h1 : ‖ξ‖ ^ 4 = ξ ^ 4 := by rw [Real.norm_eq_abs]; exact (by decide : Even 4).pow_abs ξ
    simp only [Pi.add_apply]; rw [h1]; nlinarith [sq_nonneg (ξ ^ 2 - 1)]
  have hpi : ∀ i : Fin (N n),
      Integrable (fun w : (Fin (N n) → ℝ) × (Fin (M n) → Unit) => a n i * fY (w.1 i) + b n i * w.1 i ^ 2) μW ∧
      ∫ w : (Fin (N n) → ℝ) × (Fin (M n) → Unit), (a n i * fY (w.1 i) + b n i * w.1 i ^ 2) ∂μW =
        a n i * μL_dec D hT K + b n i * ∫ ξ, ξ ^ 2 ∂PL := fun i => by
    have mp : MeasurePreserving (fun w : (Fin (N n) → ℝ) × (Fin (M n) → Unit) => w.1 i) μW PL :=
      (measurePreserving_eval (fun _ : Fin (N n) => PL) i).comp MeasureTheory.measurePreserving_fst
    have i1 : Integrable (fun w : (Fin (N n) → ℝ) × (Fin (M n) → Unit) => fY (w.1 i)) μW :=
      (mp.integrable_comp hfY_int.aestronglyMeasurable).2 hfY_int
    have i2 : Integrable (fun w : (Fin (N n) → ℝ) × (Fin (M n) → Unit) => w.1 i ^ 2) μW :=
      (mp.integrable_comp hfZ_int.aestronglyMeasurable).2 hfZ_int
    refine ⟨(i1.const_mul _).add (i2.const_mul _), ?_⟩
    rw [integral_add (i1.const_mul _) (i2.const_mul _), integral_const_mul, integral_const_mul]
    have e1 : ∫ w, fY (w.1 i) ∂μW = ∫ ξ, fY ξ ∂PL := by
      rw [← mp.map_eq, integral_map mp.measurable.aemeasurable (mp.map_eq.symm ▸ hfY_int.aestronglyMeasurable)]
    have e2 : ∫ w, (w.1 i) ^ 2 ∂μW = ∫ ξ, ξ ^ 2 ∂PL := by
      rw [← mp.map_eq, integral_map mp.measurable.aemeasurable (mp.map_eq.symm ▸ hfZ_int.aestronglyMeasurable)]
    rw [e1, e2]; rfl
  rw [integral_const_mul, integral_finsetSum _ fun i _ => (hpi i).1]
  simp_rw [fun i => (hpi i).2, Finset.sum_add_distrib, ← Finset.sum_mul, mul_add, ← mul_assoc]

/-- **Constructs `ClassB` for `ζB F a b`** at any fixed Galerkin level `K`, with decoupled limit
`F(a0 · μL_dec D hT K + b0 · E_{PL}[ξ²])`. -/
noncomputable def classB_ζB [IsGaussian PL] (D : GalFam ψ r' T α PL N M) (hT : 0 < T) (hM : Tendsto M atTop atTop)
    {F : ℝ → ℝ} {L₁ L₂ : ℝ} (hF : SmoothBnd F L₁ L₂)
    {a b : ∀ n, Fin (N n) → ℝ} {B a0 b0 : ℝ} (ha : WeightSeq a B a0) (hb : WeightSeq b B b0) (K : ℕ) :
    ClassB D hT (ζB F a b) K (F (a0 * μL_dec D hT K + b0 * ∫ ξ, ξ ^ 2 ∂PL)) where
  cζ := cζB (Kg := K + 1) hT L₁ L₂ B
  hcζ := cζB_nonneg (Kg := K + 1) hT hF.hL1 hF.hL2 ha.hB
  q := 2
  o n := obsB hT hF (a n) (b n)
  comp n w x := by
    show F (Ugal hT (a n) (b n) w x) = _
    unfold Ugal ζB
    simp only [Fintype.card_fin, inner_T0_self]
  meas n := measObs_obsB hT hF (a n) (b n)
  norm n := by
    have : Nonempty (Fin (N n)) := ⟨⟨0, D.N_pos n⟩⟩
    exact obsNormA_obsB hT hF ha.hB (ha.hbnd n)
  normW n := by
    have : Nonempty (Fin (N n)) := ⟨⟨0, D.N_pos n⟩⟩
    exact obsW_obsB hT hF ha.hB (hb.hbnd n)
  zero n := by
    have : Nonempty (Fin (N n)) := ⟨⟨0, D.N_pos n⟩⟩
    exact zero_obsB hT hF ha.hB (hb.hbnd n)
  lim := by
    have : ∀ n, Nonempty (Fin (N n)) := fun n => ⟨⟨0, D.N_pos n⟩⟩
    have : ∀ n, Nonempty (Fin (M n)) := fun n => ⟨⟨0, D.M_pos n⟩⟩
    have hL : RowC1 (D.FL K) ‖cL (Kg := K + 1) T‖ := rowC1_L (D.hgL K) ((D.H K).regL.hc 0)
    have hR : RowC1 (D.FR K) ‖cL (Kg := K + 1) T‖ := rowC1_unit ((D.H K).regR.hc ()) (norm_nonneg _)
    obtain ⟨C, hC⟩ := PopSol.obs_smooth_paper (D.S K) (D.H K) hL hR (D.Q K) (D.same K) (0:ℝ) ()
      (cζB_nonneg (Kg := K + 1) hT zero_le_one le_rfl ha.hB) 2
    obtain ⟨CF, hCF⟩ := PopSol.obs_smooth_paper (D.S K) (D.H K) hL hR (D.Q K) (D.same K) (0:ℝ) ()
      (cζB_nonneg (Kg := K + 1) hT hF.hL1 hF.hL2 ha.hB) 2
    set L₀ := a0 * μL_dec D hT K + b0 * ∫ ξ, ξ ^ 2 ∂PL
    set mU : ℕ → ℝ := fun n =>
      ((N n : ℝ)⁻¹ * ∑ i : Fin (N n), a n i) * μL_dec D hT K +
        ((N n : ℝ)⁻¹ * ∑ i : Fin (N n), b n i) * ∫ ξ, ξ ^ 2 ∂PL
    have hmU : Tendsto mU atTop (𝓝 L₀) :=
      (ha.htend.mul_const _).add (hb.htend.mul_const _)
    have hNtop : Tendsto (fun n => (N n : ℝ)) atTop atTop := by
      simpa [Fintype.card_fin] using D.card_tendsto hM
    have hbound : Tendsto (fun n => L₁ * (Real.sqrt (max C 0 / (N n : ℝ)) + |mU n - L₀|)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n => max C 0 / (N n : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop hNtop
      have h2 : Tendsto (fun n => Real.sqrt (max C 0 / (N n : ℝ))) atTop (𝓝 0) := by
        simpa only [Function.comp_def, Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).comp h1
      have h3 : Tendsto (fun n => |mU n - L₀|) atTop (𝓝 0) := by
        simpa using (hmU.sub_const L₀).abs
      simpa using (h2.add h3).const_mul L₁
    refine Metric.tendsto_nhds.2 fun ε hε => ?_
    filter_upwards [(Metric.tendsto_nhds.1 hbound) ε hε] with n hn
    rw [Real.dist_eq]
    set Pn := PA (Fin (N n)) (Fin (M n)) PL (Measure.dirac ())
      (NC (Fin (N n)) (Fin (M n)) (Fin (K + 1) ⊕ Fin (K + 1)))
    set X0 := fun p : ((Fin (N n) → ℝ) × (Fin (M n) → Unit)) ×
        (Fin (NC (Fin (N n)) (Fin (M n)) (Fin (K + 1) ⊕ Fin (K + 1)) + 1) → ℝ) =>
      (((D.S K).seqFam (D.H K) (D.Q K) (D.same K) (0:ℝ) () n).m p.1).X (Frozen.Core.thS 0 p.2)
    set Un := fun p => Ugal hT (a n) (b n) p.1 (X0 p)
    have hUspec := (hC n (obsB hT smoothBnd_id (a n) (b n)) (measObs_obsB hT smoothBnd_id (a n) (b n))
      (obsNormA_obsB hT smoothBnd_id ha.hB (ha.hbnd n)) (zero_obsB hT smoothBnd_id ha.hB (hb.hbnd n))
      0 ⟨le_rfl, zero_le_one⟩).2 (obsW_obsB hT smoothBnd_id ha.hB (hb.hbnd n))
    have hFspec := (hCF n (obsB hT hF (a n) (b n)) (measObs_obsB hT hF (a n) (b n))
      (obsNormA_obsB hT hF ha.hB (ha.hbnd n)) (zero_obsB hT hF ha.hB (hb.hbnd n))
      0 ⟨le_rfl, zero_le_one⟩).2 (obsW_obsB hT hF ha.hB (hb.hbnd n))
    have hFU_int : Integrable (fun p => F (Un p)) Pn := hFspec.1.integrable one_le_two
    have hU_mem : MemLp Un 2 Pn := hUspec.1
    have hU_var : variance Un Pn ≤ max C 0 / (N n : ℝ) := by
      have h1 : variance Un Pn ≤ C / (N n : ℝ) := by
        have hv := hUspec.2.1
        change variance Un Pn ≤ C / (Fintype.card (Fin (N n)) : ℝ) at hv
        simpa only [Fintype.card_fin] using hv
      exact h1.trans (div_le_div_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg _))
    have hU_mean : ∫ p, Un p ∂Pn = mU n := integral_Ugal_zero D hT K ha.hB ha.hbnd hb.hbnd n
    have hstep1 : |∫ p, F (Un p) ∂Pn - F L₀| ≤ L₁ * ∫ p, |Un p - L₀| ∂Pn := by
      have hsub : ∫ p, F (Un p) ∂Pn - F L₀ = ∫ p, (F (Un p) - F L₀) ∂Pn := by
        rw [integral_sub hFU_int (integrable_const _), integral_const]; simp [probReal_univ]
      rw [hsub]
      refine abs_integral_le_integral_abs.trans ?_
      have hi1 : Integrable (fun p => |F (Un p) - F L₀|) Pn := (hFU_int.sub (integrable_const _)).abs
      have hi2 : Integrable (fun p => L₁ * |Un p - L₀|) Pn :=
        ((hU_mem.integrable one_le_two).sub (integrable_const _)).abs.const_mul L₁
      refine (integral_mono hi1 hi2 fun p => hF.lip (Un p) L₀).trans (le_of_eq (integral_const_mul _ _))
    have hstep2 : ∫ p, |Un p - L₀| ∂Pn ≤ Real.sqrt (max C 0 / (N n : ℝ)) + |mU n - L₀| := by
      have htri : ∀ p, |Un p - L₀| ≤ |Un p - mU n| + |mU n - L₀| := fun p => abs_sub_le (Un p) (mU n) L₀
      have hi_a : Integrable (fun p => |Un p - L₀|) Pn := ((hU_mem.integrable one_le_two).sub (integrable_const _)).abs
      have hi_b : Integrable (fun p => |Un p - mU n|) Pn := ((hU_mem.integrable one_le_two).sub (integrable_const _)).abs
      have h1 : ∫ p, |Un p - L₀| ∂Pn ≤ (∫ p, |Un p - mU n| ∂Pn) + |mU n - L₀| := by
        refine (integral_mono hi_a (hi_b.add (integrable_const _)) htri).trans (le_of_eq ?_)
        simp only [Pi.add_apply]
        rw [integral_add hi_b (integrable_const _), integral_const]; simp [probReal_univ]
      -- Cauchy–Schwarz: `∫ |Un - mU| ≤ √(∫ (Un - mU)²) = √(variance Un)`
      have h2 : ∫ p, |Un p - mU n| ∂Pn ≤ Real.sqrt (variance Un Pn) := by
        have hsq_eq : ∫ p, (Un p - mU n) ^ 2 ∂Pn = variance Un Pn := by
          rw [← hU_mean, variance_eq_integral hU_mem.aemeasurable]
        have hcs := Annealed.cs_int (μ := Pn) (hi_b.aestronglyMeasurable)
          (aestronglyMeasurable_const (b := (1 : ℝ))) (fun _ => abs_nonneg _) (fun _ => zero_le_one)
          (by
            have h := (hU_mem.sub (memLp_const (mU n))).integrable_sq
            exact h.congr (Filter.Eventually.of_forall fun p => by simp [sq_abs]))
          (integrable_const _) (Real.sqrt_nonneg (variance Un Pn)) zero_le_one
          (by
            have e : ∀ p, |Un p - mU n| ^ 2 = (Un p - mU n) ^ 2 := fun p => sq_abs _
            simp_rw [e, hsq_eq, Real.sq_sqrt (variance_nonneg _ _)]; exact le_rfl)
          (by simp)
        simpa using hcs.2
      linarith [Real.sqrt_le_sqrt hU_var]
    have htot : |∫ p, F (Un p) ∂Pn - F L₀| ≤ L₁ * (Real.sqrt (max C 0 / (N n : ℝ)) + |mU n - L₀|) :=
      hstep1.trans (mul_le_mul_of_nonneg_left hstep2 hF.hL1)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by have := hF.hL1; positivity)] at hn
    exact htot.trans_lt hn

end DecoupledLimit

/-! ### Main theorems: `thm:convex` class (b) for `ζB` and concrete `sin` + half-sample instantiation -/

section Main

variable {l r : ℝ → ℝ} {A B₃ B₄ L C₃ C₄ : ℝ} (Hl : LossHyp l A B₃ B₄) (Hr : LossHyp r L C₃ C₄)
  {T α : ℝ} {PL : Measure ℝ} [IsGaussian PL] {N M : ℕ → ℕ}

include Hr in
/-- **`thm:convex`, class (b) for weighted nonlinear label-dependent observables `ζB F a b`**:
for any `SmoothBnd F L₁ L₂` and bounded deterministic weights `a, b` with convergent averages `ā, b̄`,
`ζB F a b` at the gradient flow of the merely convex problem converges in probability to the iterated limit
`lim_{ε,δ→0} lim_{K→∞} F(ā · μL_dec(ε,δ,K) + b̄ · E_{PL}[ξ²])`. -/
theorem convex_b_weighted (hT : 0 < T) (hM : Tendsto M atTop atTop) (D : CvxFam (r := r) Hl T α PL N M)
    {F : ℝ → ℝ} {L₁ L₂ : ℝ} (hF : SmoothBnd F L₁ L₂)
    {a b : ∀ n, Fin (N n) → ℝ} {B a0 b0 : ℝ} (ha : WeightSeq a B a0) (hb : WeightSeq b B b0)
    (γ : ∀ n, Ωc (Fin (N n)) (Fin (M n)) → ℝ → EuclideanSpace ℝ (Fin (M n)))
    (hγ : ∀ n ω, IsGF (Xm ω) (iteratedDeriv 1 l) (iteratedDeriv 1 r) ω.1 (γ n ω)) :
    let Lim : Idx → ℕ → ℝ := fun e K => F (a0 * μL_dec (D e) hT K + b0 * ∫ ξ, ξ ^ 2 ∂PL)
    ∃ (Le : Idx → ℝ) (ℓ : ℝ), (∀ e, Tendsto (Lim e) atTop (𝓝 (Le e))) ∧ Tendsto Le idxF (𝓝 ℓ) ∧
      ∀ τ > 0, Tendsto (fun n => (Pc (Fin (N n)) (Fin (M n)) PL).real
        {ω | τ < dist (ζB F a b n ω.1 (trL hT (cont_dual (X := Xm ω) Hl.cd1 ω.1 (IsGF.cont ω.1 (hγ n ω))))
          (trR hT (IsGF.cont ω.1 (hγ n ω)))) ℓ}) atTop (𝓝 0) := by
  have hN : ∀ n, 1 ≤ N n := fun n => (D ⟨1, 1, zero_lt_one, le_rfl, zero_lt_one, le_rfl⟩).N_pos n
  exact convex_b Hl Hr hT hM D (ζB F a b) (ucObs_ζB hN hF ha.hB ha.hbnd)
    (fun e K => F (a0 * μL_dec (D e) hT K + b0 * ∫ ξ, ξ ^ 2 ∂PL))
    (fun e K => ⟨classB_ζB (D e) hT hM hF ha hb K⟩) γ hγ

include Hr in
/-- **Concrete `thm:convex` class (b) example**: `ζ_n = sin( (N n)⁻¹ ∑_{2i < N n} (‖v_{1,i}‖² + ‖v_{2,i}‖² + ξ_i²) )`
(non-empirical, non-separable, label-dependent). -/
theorem convex_b_sin_half (hT : 0 < T) (hM : Tendsto M atTop atTop) (D : CvxFam (r := r) Hl T α PL N M)
    (γ : ∀ n, Ωc (Fin (N n)) (Fin (M n)) → ℝ → EuclideanSpace ℝ (Fin (M n)))
    (hγ : ∀ n ω, IsGF (Xm ω) (iteratedDeriv 1 l) (iteratedDeriv 1 r) ω.1 (γ n ω)) :
    let Lim : Idx → ℕ → ℝ := fun e K =>
      Real.sin ((1 / 2) * μL_dec (D e) hT K + (1 / 2) * ∫ ξ, ξ ^ 2 ∂PL)
    ∃ (Le : Idx → ℝ) (ℓ : ℝ), (∀ e, Tendsto (Lim e) atTop (𝓝 (Le e))) ∧ Tendsto Le idxF (𝓝 ℓ) ∧
      ∀ τ > 0, Tendsto (fun n => (Pc (Fin (N n)) (Fin (M n)) PL).real
        {ω | τ < dist (ζB Real.sin (halfW N) (halfW N) n ω.1
          (trL hT (cont_dual (X := Xm ω) Hl.cd1 ω.1 (IsGF.cont ω.1 (hγ n ω))))
          (trR hT (IsGF.cont ω.1 (hγ n ω)))) ℓ}) atTop (𝓝 0) := by
  have hNtop : Tendsto (fun n => (N n : ℝ)) atTop atTop := by
    simpa [Fintype.card_fin] using (D ⟨1, 1, zero_lt_one, le_rfl, zero_lt_one, le_rfl⟩).card_tendsto hM
  have hw := weightSeq_halfW hNtop
  exact convex_b_weighted Hl Hr hT hM D smoothBnd_sin hw hw γ hγ

end Main

end FrozenCGMT.BENRow
