/-
**Legendre approximation rate** (the input of `lem:galerkin`): for `g` continuously differentiable on `[0, 1]`
and `P_K` the `L²(0,1)` projection onto polynomials of degree `< K` (`Pp g K = Σ_{l<K} c_l Lp_l`),
`∫₀¹ (g − P_K g)² ≤ ∫₀¹ g'² / ((2K−1)(2K+1))`, so `‖g − P_K g‖ ≤ ‖g'‖/K`.

* `ip_Pp`, `orth_res`: `P_K g` has the same `Lp_m`-moments as `g` (`m < K`); `g − P_K g` is orthogonal to all
  polynomials of degree `< K`.
* `pythag`: `∫ g² = ∫ (g − P_K g)² + Σ_{l<K} (2l+1)⟨g, Lp_l⟩²`; `bessel`.
* `best_approx`, `tendsto_res`: best approximation and (Weierstrass) `∫ (g − P_N g)² → 0`.
* `coeff_deriv`: `⟨g, Lp_l⟩ = (⟨g', Lp_{l+1}⟩ − ⟨g', Lp_{l−1}⟩)/(2(2l+1))` for `l ≥ 1`.
* `legendre_rate`.
-/
import FrozenCGMT.Legendre.Deriv

open Polynomial intervalIntegral MeasureTheory Filter Topology

set_option linter.unusedVariables false

namespace FrozenCGMT.Legendre

/-- `⟨f, g⟩ = ∫₀¹ f g`. -/
noncomputable def ip (f g : ℝ → ℝ) : ℝ := ∫ x in (0:ℝ)..1, f x * g x

/-- `⟨g, Lp_l⟩`. -/
noncomputable def mom (g : ℝ → ℝ) (l : ℕ) : ℝ := ip g fun x => (Lp l).eval x

/-- The projection `P_K g = Σ_{l<K} (2l+1)⟨g, Lp_l⟩ Lp_l`. -/
noncomputable def Pp (g : ℝ → ℝ) (K : ℕ) : ℝ[X] := ∑ l ∈ Finset.range K, C ((2 * l + 1) * mom g l) * Lp l

variable {g : ℝ → ℝ}

lemma ii (hg : ContinuousOn g (Set.Icc 0 1)) (q : ℝ[X]) :
    IntervalIntegrable (fun x => g x * q.eval x) volume 0 1 :=
  (hg.mul q.continuous.continuousOn).intervalIntegrable_of_Icc zero_le_one

lemma iiP (p q : ℝ[X]) : IntervalIntegrable (fun x => p.eval x * q.eval x) volume 0 1 :=
  (p.continuous.mul q.continuous).intervalIntegrable _ _

lemma ip_Pp_poly (g : ℝ → ℝ) (K : ℕ) (q : ℝ[X]) :
    ∫ x in (0:ℝ)..1, (Pp g K).eval x * q.eval x =
      ∑ l ∈ Finset.range K, (2 * l + 1) * mom g l * ∫ x in (0:ℝ)..1, (Lp l).eval x * q.eval x := by
  simp only [Pp, eval_finsetSum, eval_mul, eval_C, Finset.sum_mul]
  rw [intervalIntegral.integral_finsetSum fun l _ => ((iiP (Lp l) q).const_mul ((2 * l + 1) * mom g l)).congr
    (fun x _ => by ring)]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← intervalIntegral.integral_const_mul]; exact integral_congr fun x _ => by ring

lemma ip_Pp {K m : ℕ} (hm : m < K) :
    ∫ x in (0:ℝ)..1, (Pp g K).eval x * (Lp m).eval x = mom g m := by
  rw [ip_Pp_poly, Finset.sum_eq_single m]
  · rw [norm_sq]; field_simp
  · intro l _ hl; rw [orth_ne hl, mul_zero]
  · intro h; exact absurd (Finset.mem_range.2 hm) h

/-- `g − P_K g` is orthogonal to the polynomials of degree `< K`. -/
lemma orth_res (hg : ContinuousOn g (Set.Icc 0 1)) {K : ℕ} {q : ℝ[X]} (hq : q.natDegree < K ∨ q = 0) :
    ∫ x in (0:ℝ)..1, (g x - (Pp g K).eval x) * q.eval x = 0 := by
  obtain ⟨a, rfl⟩ := span_Lp K q hq
  simp only [eval_finsetSum, eval_mul, eval_C, Finset.mul_sum]
  rw [intervalIntegral.integral_finsetSum fun l _ => (((ii hg (Lp l)).sub (iiP (Pp g K) (Lp l))).const_mul (a l)).congr
    (fun x _ => by ring)]
  refine Finset.sum_eq_zero fun l hl => ?_
  have h1 : ∫ x in (0:ℝ)..1, (g x - (Pp g K).eval x) * (a l * (Lp l).eval x) =
      a l * ((∫ x in (0:ℝ)..1, g x * (Lp l).eval x) - ∫ x in (0:ℝ)..1, (Pp g K).eval x * (Lp l).eval x) := by
    rw [← intervalIntegral.integral_sub (ii hg _) (iiP _ _), ← intervalIntegral.integral_const_mul]
    exact integral_congr fun x _ => by ring
  rw [h1, ip_Pp (Finset.mem_range.1 hl)]; simp [mom, ip]

lemma natDegree_Pp (g : ℝ → ℝ) (K : ℕ) : (Pp g K).natDegree < K ∨ Pp g K = 0 := by
  rcases K with _ | K
  · right; simp [Pp]
  · left
    refine Nat.lt_succ_of_le (natDegree_sum_le_of_forall_le _ _ fun l hl => ?_)
    exact (natDegree_C_mul_le _ _).trans (by rw [natDegree_Lp]; simp at hl; omega)

/-- `∫ (P_K g)² = Σ_{l<K} (2l+1)⟨g, Lp_l⟩²`. -/
lemma int_Pp_sq (g : ℝ → ℝ) (K : ℕ) :
    ∫ x in (0:ℝ)..1, (Pp g K).eval x * (Pp g K).eval x = ∑ l ∈ Finset.range K, (2 * l + 1) * mom g l ^ 2 := by
  conv_lhs => rw [show (fun x => (Pp g K).eval x * (Pp g K).eval x) =
    fun x => (Pp g K).eval x * (∑ l ∈ Finset.range K, C ((2 * l + 1) * mom g l) * Lp l).eval x from rfl]
  simp only [eval_finsetSum, eval_mul, eval_C, Finset.mul_sum]
  rw [intervalIntegral.integral_finsetSum fun l _ => ((iiP (Pp g K) (Lp l)).const_mul ((2 * l + 1) * mom g l)).congr
    (fun x _ => by ring)]
  refine Finset.sum_congr rfl fun l hl => ?_
  have : ∫ x in (0:ℝ)..1, (Pp g K).eval x * ((2 * l + 1) * mom g l * (Lp l).eval x) =
      (2 * l + 1) * mom g l * ∫ x in (0:ℝ)..1, (Pp g K).eval x * (Lp l).eval x := by
    rw [← intervalIntegral.integral_const_mul]; exact integral_congr fun x _ => by ring
  rw [this, ip_Pp (Finset.mem_range.1 hl)]; ring

/-- **Pythagoras.** -/
theorem pythag (hg : ContinuousOn g (Set.Icc 0 1)) (K : ℕ) :
    ∫ x in (0:ℝ)..1, g x * g x =
      (∫ x in (0:ℝ)..1, (g x - (Pp g K).eval x) * (g x - (Pp g K).eval x)) +
        ∑ l ∈ Finset.range K, (2 * l + 1) * mom g l ^ 2 := by
  rw [← int_Pp_sq]
  have hr : IntervalIntegrable (fun x => g x - (Pp g K).eval x) volume 0 1 :=
    (hg.sub (Pp g K).continuous.continuousOn).intervalIntegrable_of_Icc zero_le_one
  have hgg : IntervalIntegrable (fun x => g x * g x) volume 0 1 := (hg.mul hg).intervalIntegrable_of_Icc zero_le_one
  have h0 := orth_res hg (natDegree_Pp g K)
  have e : (fun x => g x * g x) = fun x => (g x - (Pp g K).eval x) * (g x - (Pp g K).eval x) +
      2 * ((g x - (Pp g K).eval x) * (Pp g K).eval x) + (Pp g K).eval x * (Pp g K).eval x := by
    funext x; ring
  have i1 : IntervalIntegrable (fun x => (g x - (Pp g K).eval x) * (g x - (Pp g K).eval x)) volume 0 1 :=
    ((hg.sub (Pp g K).continuous.continuousOn).mul (hg.sub (Pp g K).continuous.continuousOn)).intervalIntegrable_of_Icc
      zero_le_one
  have i2 : IntervalIntegrable (fun x => (g x - (Pp g K).eval x) * (Pp g K).eval x) volume 0 1 :=
    ((hg.sub (Pp g K).continuous.continuousOn).mul (Pp g K).continuous.continuousOn).intervalIntegrable_of_Icc
      zero_le_one
  rw [e, intervalIntegral.integral_add (i1.add (i2.const_mul 2)) (iiP _ _),
    intervalIntegral.integral_add i1 (i2.const_mul 2), intervalIntegral.integral_const_mul, h0]
  ring

lemma int_sq_nonneg (f : ℝ → ℝ) : 0 ≤ ∫ x in (0:ℝ)..1, f x * f x :=
  intervalIntegral.integral_nonneg zero_le_one fun x _ => mul_self_nonneg _

theorem bessel (hg : ContinuousOn g (Set.Icc 0 1)) (K : ℕ) :
    ∑ l ∈ Finset.range K, (2 * l + 1) * mom g l ^ 2 ≤ ∫ x in (0:ℝ)..1, g x * g x := by
  rw [pythag hg K]; linarith [int_sq_nonneg fun x => g x - (Pp g K).eval x]

/-- **Best approximation.** -/
theorem best_approx (hg : ContinuousOn g (Set.Icc 0 1)) {K : ℕ} {q : ℝ[X]} (hq : q.natDegree < K) :
    ∫ x in (0:ℝ)..1, (g x - (Pp g K).eval x) * (g x - (Pp g K).eval x) ≤
      ∫ x in (0:ℝ)..1, (g x - q.eval x) * (g x - q.eval x) := by
  set d := Pp g K - q
  have hd : d.natDegree < K ∨ d = 0 := by
    by_cases h0 : d = 0
    · exact Or.inr h0
    · left
      refine lt_of_le_of_lt (natDegree_sub_le _ _) (max_lt ?_ hq)
      rcases natDegree_Pp g K with h | h
      · exact h
      · rw [h, natDegree_zero]; omega
  have h0 := orth_res hg hd
  have hres : ContinuousOn (fun x => g x - (Pp g K).eval x) (Set.Icc 0 1) :=
    hg.sub (Pp g K).continuous.continuousOn
  have i1 : IntervalIntegrable (fun x => (g x - (Pp g K).eval x) * (g x - (Pp g K).eval x)) volume 0 1 :=
    (hres.mul hres).intervalIntegrable_of_Icc zero_le_one
  have i2 : IntervalIntegrable (fun x => (g x - (Pp g K).eval x) * d.eval x) volume 0 1 :=
    (hres.mul d.continuous.continuousOn).intervalIntegrable_of_Icc zero_le_one
  have e : (fun x => (g x - q.eval x) * (g x - q.eval x)) = fun x =>
      (g x - (Pp g K).eval x) * (g x - (Pp g K).eval x) + 2 * ((g x - (Pp g K).eval x) * d.eval x) +
        d.eval x * d.eval x := by
    funext x; simp only [d, eval_sub]; ring
  rw [e, intervalIntegral.integral_add (i1.add (i2.const_mul 2)) (iiP _ _),
    intervalIntegral.integral_add i1 (i2.const_mul 2), intervalIntegral.integral_const_mul, h0]
  linarith [int_sq_nonneg fun x => d.eval x]

/-- **Completeness** (Weierstrass): `∫ (g − P_N g)² → 0`. -/
theorem tendsto_res (hg : ContinuousOn g (Set.Icc 0 1)) :
    Tendsto (fun N => ∫ x in (0:ℝ)..1, (g x - (Pp g N).eval x) * (g x - (Pp g N).eval x)) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨q, hq⟩ := exists_polynomial_near_of_continuousOn 0 1 g hg (√(ε / 2)) (by positivity)
  refine ⟨q.natDegree + 1, fun N hN => ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (int_sq_nonneg _)]
  refine lt_of_le_of_lt (best_approx hg (q := q) (by omega)) ?_
  have hb : ∫ x in (0:ℝ)..1, (g x - q.eval x) * (g x - q.eval x) ≤ ∫ x in (0:ℝ)..1, ε / 2 := by
    refine intervalIntegral.integral_mono_on zero_le_one
      ((hg.sub q.continuous.continuousOn).mul (hg.sub q.continuous.continuousOn) |>.intervalIntegrable_of_Icc
        zero_le_one) intervalIntegrable_const fun x hx => ?_
    have h1 := hq x hx
    rw [abs_sub_comm] at h1
    have h2 : (g x - q.eval x) * (g x - q.eval x) = |g x - q.eval x| ^ 2 := by rw [sq_abs]; ring
    rw [h2]
    calc |g x - q.eval x| ^ 2 ≤ √(ε / 2) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1.le 2
      _ = ε / 2 := Real.sq_sqrt (by positivity)
  simp at hb; linarith

/-- The tail identity: `∫ (g − P_K g)² = ∫ (g − P_N g)² + Σ_{K ≤ l < N} (2l+1)⟨g, Lp_l⟩²`. -/
lemma tail_eq (hg : ContinuousOn g (Set.Icc 0 1)) {K N : ℕ} (hKN : K ≤ N) :
    ∫ x in (0:ℝ)..1, (g x - (Pp g K).eval x) * (g x - (Pp g K).eval x) =
      (∫ x in (0:ℝ)..1, (g x - (Pp g N).eval x) * (g x - (Pp g N).eval x)) +
        ∑ l ∈ Finset.Ico K N, (2 * l + 1) * mom g l ^ 2 := by
  have h1 := pythag hg K
  have h2 := pythag hg N
  rw [← Finset.sum_range_add_sum_Ico _ hKN] at h2
  linarith

/-- **The coefficient identity** for `g` continuously differentiable on `[0, 1]`. -/
theorem coeff_deriv {g' : ℝ → ℝ} (hd : ∀ x ∈ Set.Icc (0:ℝ) 1, HasDerivAt g (g' x) x)
    (hg' : ContinuousOn g' (Set.Icc 0 1)) {l : ℕ} (hl : 1 ≤ l) :
    mom g l = (mom g' (l + 1) - mom g' (l - 1)) / (2 * (2 * l + 1)) := by
  set p := Lp (l + 1) - Lp (l - 1)
  have hp0 : p.eval 0 = 0 := by simp [p, eval_zero_Lp]
  have hp1 : p.eval 1 = 0 := by
    simp only [p, eval_sub, eval_one_Lp]
    obtain ⟨m, rfl⟩ : ∃ m, l = m + 1 := ⟨l - 1, by omega⟩
    simp [pow_succ]
  have hid := deriv_id hl
  have hc : (2 * (2 * l + 1) : ℝ) ≠ 0 := by positivity
  -- `Lp_l = −p'/(2(2l+1))`
  have hLp : ∀ x, (Lp l).eval x = -(derivative p).eval x / (2 * (2 * l + 1)) := fun x => by
    have := congrArg (eval x) hid
    simp only [eval_sub, eval_mul, eval_C] at this
    simp only [p, derivative_sub, eval_sub]
    field_simp; linarith
  -- integration by parts `∫ g p' = −∫ g' p`
  have hibp : ∫ x in (0:ℝ)..1, g x * (derivative p).eval x = -∫ x in (0:ℝ)..1, g' x * p.eval x := by
    have h := integral_mul_deriv_eq_deriv_mul (a := 0) (b := 1) (u := g) (v := fun x => p.eval x)
      (u' := g') (v' := fun x => (derivative p).eval x)
      (fun x hx => hd x (by rwa [Set.uIcc_of_le zero_le_one] at hx)) (fun x _ => p.hasDerivAt x)
      (hg'.intervalIntegrable_of_Icc zero_le_one) ((derivative p).continuous.intervalIntegrable _ _)
    rw [h, hp0, hp1]; ring
  have hg : ContinuousOn g (Set.Icc 0 1) := fun x hx => (hd x hx).continuousAt.continuousWithinAt
  have e1 : mom g l = -(∫ x in (0:ℝ)..1, g x * (derivative p).eval x) / (2 * (2 * l + 1)) := by
    simp only [mom, ip]
    rw [show (fun x => g x * (Lp l).eval x) = fun x => -(g x * (derivative p).eval x) / (2 * (2 * l + 1)) from
      funext fun x => by rw [hLp]; ring]
    rw [intervalIntegral.integral_div, intervalIntegral.integral_neg]
  have e2 : ∫ x in (0:ℝ)..1, g' x * p.eval x = mom g' (l + 1) - mom g' (l - 1) := by
    simp only [mom, ip, p, eval_sub, mul_sub]
    exact intervalIntegral.integral_sub
      ((hg'.mul (Lp _).continuous.continuousOn).intervalIntegrable_of_Icc zero_le_one)
      ((hg'.mul (Lp _).continuous.continuousOn).intervalIntegrable_of_Icc zero_le_one)
  rw [e1, hibp, e2]; ring

/-- **The Legendre approximation rate.** -/
theorem legendre_rate {g' : ℝ → ℝ} (hd : ∀ x ∈ Set.Icc (0:ℝ) 1, HasDerivAt g (g' x) x)
    (hg' : ContinuousOn g' (Set.Icc 0 1)) {K : ℕ} (hK : 1 ≤ K) :
    ∫ x in (0:ℝ)..1, (g x - (Pp g K).eval x) * (g x - (Pp g K).eval x) ≤
      (∫ x in (0:ℝ)..1, g' x * g' x) / ((2 * K - 1) * (2 * K + 1)) := by
  have hg : ContinuousOn g (Set.Icc 0 1) := fun x hx => (hd x hx).continuousAt.continuousWithinAt
  set D : ℝ := (2 * K - 1) * (2 * K + 1)
  have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hD : 0 < D := by simp only [D]; nlinarith
  set a := mom g'
  set F : ℕ → ℝ := fun j => (2 * j + 1) * a j ^ 2
  have hF : ∀ j, 0 ≤ F j := fun j => by positivity
  set G := ∫ x in (0:ℝ)..1, g' x * g' x
  have hbes : ∀ N, ∑ j ∈ Finset.range N, F j ≤ G := fun N => bessel hg' N
  -- termwise bound
  have hl_bd : ∀ l, K ≤ l → (2 * l + 1) * mom g l ^ 2 ≤ (F (l + 1) + F (l - 1)) / (2 * D) := by
    intro l hl
    have hl1 : 1 ≤ l := hK.trans hl
    have hlr : (K : ℝ) ≤ l := by exact_mod_cast hl
    rw [coeff_deriv hd hg' hl1]
    have hc : ((l - 1 : ℕ) : ℝ) = (l : ℝ) - 1 := by rw [Nat.cast_sub hl1]; simp
    simp only [F, Nat.cast_add, Nat.cast_one, hc]
    set x := a (l + 1); set y := a (l - 1)
    have h2l : (0 : ℝ) < 2 * l + 1 := by positivity
    have e : (2 * (l : ℝ) + 1) * ((x - y) / (2 * (2 * l + 1))) ^ 2 = (x - y) ^ 2 / (4 * (2 * l + 1)) := by
      field_simp; ring
    rw [e]
    have hD1 : D ≤ (2 * l + 1) * (2 * l + 3) := by simp only [D]; nlinarith
    have hD2 : D ≤ (2 * l + 1) * (2 * l - 1) := by simp only [D]; nlinarith
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hxy : (x - y) ^ 2 ≤ 2 * (x ^ 2 + y ^ 2) := by nlinarith [sq_nonneg (x + y)]
    nlinarith [mul_le_mul_of_nonneg_right hD1 (sq_nonneg x), mul_le_mul_of_nonneg_right hD2 (sq_nonneg y),
      mul_le_mul_of_nonneg_left hxy hD.le, sq_nonneg x, sq_nonneg y]
  -- tail bound
  have htail : ∀ N, K ≤ N → ∑ l ∈ Finset.Ico K N, (2 * l + 1) * mom g l ^ 2 ≤ G / D := by
    intro N hN
    have s1 : ∑ l ∈ Finset.Ico K N, F (l + 1) ≤ G := by
      rw [Finset.sum_Ico_add' (f := F) (c := 1)]
      refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ fun j _ _ => hF j) (hbes (N + 1))
      intro j hj; simp only [Finset.mem_Ico, Finset.mem_range] at hj ⊢; omega
    have s2 : ∑ l ∈ Finset.Ico K N, F (l - 1) ≤ G := by
      obtain ⟨K', rfl⟩ : ∃ K', K = K' + 1 := ⟨K - 1, by omega⟩
      obtain ⟨N', rfl⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by omega⟩
      rw [← Finset.sum_Ico_add' (f := fun l => F (l - 1)) (c := 1)]
      simp only [Nat.add_sub_cancel]
      refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ fun j _ _ => hF j) (hbes N')
      intro j hj; simp only [Finset.mem_Ico, Finset.mem_range] at hj ⊢; omega
    calc ∑ l ∈ Finset.Ico K N, (2 * l + 1) * mom g l ^ 2
        ≤ ∑ l ∈ Finset.Ico K N, (F (l + 1) + F (l - 1)) / (2 * D) :=
          Finset.sum_le_sum fun l hl => hl_bd l (Finset.mem_Ico.1 hl).1
      _ = (∑ l ∈ Finset.Ico K N, F (l + 1) + ∑ l ∈ Finset.Ico K N, F (l - 1)) / (2 * D) := by
          rw [← Finset.sum_div, Finset.sum_add_distrib]
      _ ≤ (G + G) / (2 * D) := by gcongr
      _ = G / D := by field_simp; ring
  -- pass to the limit `N → ∞`
  have hlim : Tendsto (fun N => (∫ x in (0:ℝ)..1, (g x - (Pp g N).eval x) * (g x - (Pp g N).eval x)) + G / D)
      atTop (𝓝 (0 + G / D)) := (tendsto_res hg).add tendsto_const_nhds
  rw [zero_add] at hlim
  refine ge_of_tendsto hlim ?_
  filter_upwards [eventually_ge_atTop K] with N hN
  rw [tail_eq hg hN]
  linarith [htail N hN]

/-- In the form `‖g − P_K g‖ ≤ ‖g'‖/K`. -/
theorem legendre_rate' {g' : ℝ → ℝ} (hd : ∀ x ∈ Set.Icc (0:ℝ) 1, HasDerivAt g (g' x) x)
    (hg' : ContinuousOn g' (Set.Icc 0 1)) {K : ℕ} (hK : 1 ≤ K) :
    √(∫ x in (0:ℝ)..1, (g x - (Pp g K).eval x) * (g x - (Pp g K).eval x)) ≤
      √(∫ x in (0:ℝ)..1, g' x * g' x) / K := by
  have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have h := legendre_rate hd hg' hK
  have hG := int_sq_nonneg g'
  rw [← Real.sqrt_sq (show (0:ℝ) ≤ K by linarith), ← Real.sqrt_div' _ (by positivity)]
  refine Real.sqrt_le_sqrt (h.trans ?_)
  apply div_le_div_of_nonneg_left hG (by positivity)
  nlinarith

/-- **The rate on `[0, T]`**: with `P_K` the rescaled Legendre projection (a polynomial of degree `< K` in `t`),
`∫₀ᵀ (g − P_K g)² ≤ T² ∫₀ᵀ g'² / ((2K−1)(2K+1))`. -/
theorem legendre_rate_T {T : ℝ} (hT : 0 < T) {g g' : ℝ → ℝ} (hd : ∀ x ∈ Set.Icc (0:ℝ) T, HasDerivAt g (g' x) x)
    (hg' : ContinuousOn g' (Set.Icc 0 T)) {K : ℕ} (hK : 1 ≤ K) :
    ∫ x in (0:ℝ)..T, (g x - (Pp (fun s => g (T * s)) K).eval (x / T)) *
        (g x - (Pp (fun s => g (T * s)) K).eval (x / T)) ≤
      T ^ 2 * (∫ x in (0:ℝ)..T, g' x * g' x) / ((2 * K - 1) * (2 * K + 1)) := by
  set h : ℝ → ℝ := fun s => g (T * s)
  have hmap : ∀ s ∈ Set.Icc (0:ℝ) 1, T * s ∈ Set.Icc (0:ℝ) T := fun s hs =>
    ⟨by nlinarith [hs.1], by nlinarith [hs.2]⟩
  have hdh : ∀ s ∈ Set.Icc (0:ℝ) 1, HasDerivAt h (T * g' (T * s)) s := fun s hs => by
    have h1 : HasDerivAt (fun s : ℝ => T * s) T s := by simpa using (hasDerivAt_id s).const_mul T
    have := (hd (T * s) (hmap s hs)).comp s h1
    rw [mul_comm] at this
    exact this
  have hch : ContinuousOn (fun s => T * g' (T * s)) (Set.Icc 0 1) :=
    continuousOn_const.mul (hg'.comp (continuousOn_const.mul continuousOn_id) hmap)
  have hr := legendre_rate hdh hch hK
  have hTne : T ≠ 0 := hT.ne'
  -- change of variables `x = T s`
  have cv : ∀ f : ℝ → ℝ, ∫ x in (0:ℝ)..T, f x = T * ∫ s in (0:ℝ)..1, f (T * s) := fun f => by
    rw [intervalIntegral.integral_comp_mul_left f hTne, smul_eq_mul, mul_zero, mul_one]
    field_simp
  rw [cv, cv (fun x => g' x * g' x)]
  have e1 : (fun s => (g (T * s) - (Pp h K).eval (T * s / T)) * (g (T * s) - (Pp h K).eval (T * s / T))) =
      fun s => (h s - (Pp h K).eval s) * (h s - (Pp h K).eval s) := by
    funext s; simp only [h]; rw [mul_div_cancel_left₀ _ hTne]
  have e2 : ∫ s in (0:ℝ)..1, T * g' (T * s) * (T * g' (T * s)) =
      T ^ 2 * ∫ s in (0:ℝ)..1, g' (T * s) * g' (T * s) := by
    rw [← intervalIntegral.integral_const_mul]; exact integral_congr fun s _ => by ring
  rw [e1]
  rw [e2] at hr
  have hD : 0 < (2 * (K : ℝ) - 1) * (2 * K + 1) := by
    have : (1 : ℝ) ≤ K := by exact_mod_cast hK
    nlinarith
  calc T * ∫ s in (0:ℝ)..1, (h s - (Pp h K).eval s) * (h s - (Pp h K).eval s)
      ≤ T * (T ^ 2 * (∫ s in (0:ℝ)..1, g' (T * s) * g' (T * s)) / ((2 * K - 1) * (2 * K + 1))) :=
        mul_le_mul_of_nonneg_left hr hT.le
    _ = T ^ 2 * (T * ∫ s in (0:ℝ)..1, g' (T * s) * g' (T * s)) / ((2 * K - 1) * (2 * K + 1)) := by ring

end FrozenCGMT.Legendre
