/-
Paper II, `prop:crossing` (zero-temperature level-crossing identity), `rem:crossing-size` and `cor:spacing`.

**Status: proved, no sorry.** All claims (`interp_C2`, `prop_crossing`, `prop_crossing_jitter`,
`rem:crossing-size` bounds, and `cor:spacing`) are proved without `sorry` or added axioms.
See the README, section "Paper II".

Setting as in `Static/RsbGauss`: configurations on the shells, `Z = Ag`, `Ψ_Q = Bg` with `GaussRep`, `f` fixed, and
`H_t = Ht A B f t g`. For a landscape `H`:
* `Lstar H R` is a maximiser of `H(·, R)` and `phiIn H R = max_L H(L, R)` the inner value;
* `R1star H`, `R2star H` are the best and second-best minimisers of `phiIn H`, `xstar1`, `xstar2` the corresponding
  points, and `spacing H = phiIn H R₂* − phiIn H R₁* ≥ 0`.
Ties are broken by choice; under the non-degeneracy hypothesis they have probability zero.

The improper integral over `t ∈ (0,1)` is written as a limit of `∫_{t₀}^{t₁}` as `t₀ ↓ 0`, `t₁ ↑ 1`. The second form
of `prop:crossing` (density of the spacing at `0⁺` times a conditional expectation) is a rewriting of the first and
is not stated separately.
-/
import FrozenCGMT.Static.RsbGauss
import FrozenCGMT.Static.MGordon

open Finset Real MeasureTheory Matrix Filter Topology
open FrozenCGMT.Gauss

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace FrozenCGMT.Static

variable {IL IR : Type*} [Fintype IL] [Fintype IR] [DecidableEq IL] [DecidableEq IR] [Nonempty IL]
  [Nonempty IR] {k ι κ : Type*} [Fintype k] [Fintype ι] [Fintype κ]

section Defs

variable (H : IL × IR → ℝ)

/-- The inner value `φ(R) = max_L H(L, R)`. -/
def phiIn (R : IR) : ℝ := univ.sup' univ_nonempty fun L : IL => H (L, R)

/-- A maximiser `L*(R)` of `H(·, R)`. -/
def Lstar (R : IR) : IL := Classical.choose (exists_max_image univ (fun L : IL => H (L, R)) univ_nonempty)

/-- A best outer candidate `R₁*` (a minimiser of `φ`). -/
def R1star : IR := Classical.choose (exists_min_image univ (phiIn H) univ_nonempty)

/-- A second-best outer candidate `R₂*` (a minimiser of `φ` over `I_R ∖ {R₁*}`). -/
def R2star [Nontrivial IR] : IR :=
  Classical.choose (exists_min_image (univ.erase (R1star H)) (phiIn H)
    (by obtain ⟨y, hy⟩ := exists_ne (R1star H); exact ⟨y, mem_erase.2 ⟨hy, mem_univ _⟩⟩))

/-- `x₁* = (L*(R₁*), R₁*)`. -/
def xstar1 : IL × IR := (Lstar H (R1star H), R1star H)

/-- `x₂* = (L*(R₂*), R₂*)`. -/
def xstar2 [Nontrivial IR] : IL × IR := (Lstar H (R2star H), R2star H)

/-- The spacing `G = φ(R₂*) − φ(R₁*)` between the two best outer candidates. -/
def spacing [Nontrivial IR] : ℝ := phiIn H (R2star H) - phiIn H (R1star H)

end Defs

variable {N : ℕ} {A B : Matrix (IL × IR) (Fin (N + 1)) ℝ} (f : IL × IR → ℝ)

local notation "γ" => gaussPi (N + 1)

/-- The non-degeneracy hypothesis of `prop:crossing`: the covariance of the Gaussian part of `H_t` is positive
definite for every `t ∈ (0,1)`. -/
def NonDegen (A B : Matrix (IL × IR) (Fin (N + 1)) ℝ) : Prop :=
  ∀ t ∈ Set.Ioo (0 : ℝ) 1, ((√t • A + √(1 - t) • B) * (√t • A + √(1 - t) • B)ᵀ).PosDef

/-- The tie functional `h⁻¹ E[Π(x₁*, x₂*) 1{G_t < h}]`. -/
def tieRatio [Nontrivial IR] (P : IL × IR → IL × IR → ℝ) (A B : Matrix (IL × IR) (Fin (N + 1)) ℝ) (t h : ℝ) : ℝ :=
  h⁻¹ * ∫ g, P (xstar1 (Ht A B f t g)) (xstar2 (Ht A B f t g)) *
    (Set.Iio h).indicator (fun _ => (1 : ℝ)) (spacing (Ht A B f t g)) ∂γ

/-- Cross Gaussian IBP for `C¹` `G` of polynomial growth with polynomial-growth partials. -/
private lemma ibp_cross_pg {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A C : Matrix ι (Fin (N + 1)) ℝ) (f : ι → ℝ) {G : (ι → ℝ) → ℝ} (hG : ContDiff ℝ 1 G)
    (hG0 : PolyGrowth G) (hG1 : ∀ y, PolyGrowth fun H => fderiv ℝ G H (Pi.single y 1)) (x : ι) :
    ∫ g, (A *ᵥ g) x * G (C *ᵥ g + f) ∂γ =
      ∑ y, (A * Cᵀ) x y * ∫ g, fderiv ℝ G (C *ᵥ g + f) (Pi.single y 1) ∂γ := by
  set Fg : (Fin (N + 1) → ℝ) → ℝ := fun g => G (C *ᵥ g + f)
  have hGd : Differentiable ℝ G := hG.differentiable (by norm_num)
  have hlin : ∀ g, HasFDerivAt (fun g : Fin (N + 1) → ℝ => C *ᵥ g + f) (Lmat' C) g := fun g => by
    simpa using ((Lmat' C).hasFDerivAt (x := g)).add_const f
  have hFd : ∀ g, HasFDerivAt Fg ((fderiv ℝ G (C *ᵥ g + f)).comp (Lmat' C)) g := fun g =>
    (hGd _).hasFDerivAt.comp g (hlin g)
  have hpd : ∀ c g, pd Fg c g = ∑ y, C y c * fderiv ℝ G (C *ᵥ g + f) (Pi.single y 1) := fun c g => by
    have hv : Lmat' C (Pi.single c 1) = ∑ y, C y c • (Pi.single y 1 : ι → ℝ) := by
      ext z; simp [Lmat'_apply, Finset.sum_apply, Pi.single_apply]
    rw [pd, (hFd g).fderiv, ContinuousLinearMap.comp_apply, hv, map_sum]
    simp only [map_smul, smul_eq_mul]
  have hFc : ContDiff ℝ 1 Fg := hG.comp ((Lmat' C).contDiff.add contDiff_const)
  have hG1c : ∀ y, Continuous fun H => fderiv ℝ G H (Pi.single y 1) := fun y =>
    (hG.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hcont : Continuous fun g : Fin (N + 1) → ℝ => C *ᵥ g + f := (Lmat' C).continuous.add continuous_const
  have hnorm_aff : ∃ K, 0 ≤ K ∧ ∀ g : Fin (N + 1) → ℝ, 1 + ‖C *ᵥ g + f‖ ≤ K * (1 + ‖g‖) := by
    refine ⟨1 + ‖f‖ + ‖Lmat' C‖, by positivity, fun g => ?_⟩
    have h1 : ‖C *ᵥ g + f‖ ≤ ‖Lmat' C‖ * ‖g‖ + ‖f‖ :=
      (norm_add_le _ _).trans (add_le_add ((Lmat' C).le_opNorm g) le_rfl)
    nlinarith [norm_nonneg g, norm_nonneg f, norm_nonneg (Lmat' C)]
  obtain ⟨Ka, hKa0, hKa⟩ := hnorm_aff
  have hpg_comp : ∀ {φ : (ι → ℝ) → ℝ}, PolyGrowth φ → PolyGrowth fun g => φ (C *ᵥ g + f) := fun {φ} ⟨M, m, hM⟩ => by
    have hM0 : 0 ≤ M := by
      have := hM 0; rw [norm_zero, add_zero, one_pow, mul_one] at this; exact (abs_nonneg _).trans this
    refine ⟨M * Ka ^ m, m, fun g => ?_⟩
    calc |φ (C *ᵥ g + f)| ≤ M * (1 + ‖C *ᵥ g + f‖) ^ m := hM _
      _ ≤ M * (Ka * (1 + ‖g‖)) ^ m := mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by positivity) (hKa g) m) hM0
      _ = M * Ka ^ m * (1 + ‖g‖) ^ m := by rw [mul_pow]; ring
  have pg0 : PolyGrowth Fg := hpg_comp hG0
  have pg1 : ∀ c, PolyGrowth (pd Fg c) := fun c => by
    have hrw : pd Fg c = fun g => ∑ y, C y c * fderiv ℝ G (C *ᵥ g + f) (Pi.single y 1) := funext (hpd c)
    rw [hrw]
    exact PolyGrowth.sum univ fun y => (hpg_comp (hG1 y)).const_mul (C y c)
  have hc : ∀ c, ∫ g, g c * Fg g ∂γ =
      ∑ y, C y c * ∫ g, fderiv ℝ G (C *ᵥ g + f) (Pi.single y 1) ∂γ := fun c => by
    rw [gaussian_ibp c hFc pg0 (pg1 c)]
    simp_rw [hpd]
    rw [integral_finsetSum _ fun y _ =>
      ((hpg_comp (hG1 y)).const_mul (C y c)).integrable
        (continuous_const.mul ((hG1c y).comp hcont)).aestronglyMeasurable]
    refine sum_congr rfl fun y _ => integral_const_mul _ _
  have hmul : ∀ g, (A *ᵥ g) x * Fg g = ∑ c, A x c * (g c * Fg g) := fun g => by
    show (∑ c, A x c * g c) * Fg g = _
    rw [sum_mul]
    exact sum_congr rfl fun c _ => by ring
  have hmul' : (fun g => (A *ᵥ g) x * Fg g) = fun g => ∑ c, A x c * (g c * Fg g) := funext hmul
  have hL : ∫ g, (A *ᵥ g) x * G (C *ᵥ g + f) ∂γ = ∑ c, A x c * ∑ y, C y c *
      ∫ g, fderiv ℝ G (C *ᵥ g + f) (Pi.single y 1) ∂γ := by
    change ∫ g, (A *ᵥ g) x * Fg g ∂γ = _
    rw [hmul', integral_finsetSum _ fun c _ =>
      ((pg0.mul_coord c).const_mul (A x c)).integrable
        (continuous_const.mul ((continuous_apply c).mul hFc.continuous)).aestronglyMeasurable]
    exact sum_congr rfl fun c _ => by rw [integral_const_mul, hc]
  rw [hL]
  have hR : ∀ y, (A * Cᵀ) x y = ∑ c, A x c * C y c := fun y => by
    rw [Matrix.mul_apply]; rfl
  simp only [hR, mul_sum, sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

/-- **`prop:crossing`, Step 1** (Gaussian interpolation for `C²` functions): for `V` with bounded continuous
second derivatives, `E V(H_{t₁}) − E V(H_{t₀}) = ½ ∫_{t₀}^{t₁} E⟨D, ∇²V(H_t)⟩ dt`, `D = AAᵀ − BBᵀ`. -/
theorem interp_C2 (hAB : A * Bᵀ = 0) {V : (IL × IR → ℝ) → ℝ} (hV : ContDiff ℝ 2 V)
    (hV2 : ∃ C, ∀ H, ‖fderiv ℝ (fderiv ℝ V) H‖ ≤ C) {t₀ t₁ : ℝ} (h0 : 0 < t₀) (h01 : t₀ ≤ t₁) (h1 : t₁ < 1) :
    ∫ g, V (Ht A B f t₁ g) ∂γ - ∫ g, V (Ht A B f t₀ g) ∂γ =
      1 / 2 * ∫ t in t₀..t₁, ∫ g, ∑ x, ∑ y, (A * Aᵀ - B * Bᵀ) x y *
        fderiv ℝ (fderiv ℝ V) (Ht A B f t g) (Pi.single x 1) (Pi.single y 1) ∂γ := by
  obtain ⟨C₂, hC₂⟩ := hV2
  have hC₂0 : 0 ≤ C₂ := (norm_nonneg (fderiv ℝ (fderiv ℝ V) 0)).trans (hC₂ 0)
  have hV1 : ContDiff ℝ 1 V := hV.of_le (by norm_num)
  have hVd : Differentiable ℝ V := hV1.differentiable (by norm_num)
  have hV1d : Differentiable ℝ (fderiv ℝ V) := (hV.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  -- Linear growth of `fderiv ℝ V` and quadratic growth of `V`
  have hgrad_le : ∀ H, ‖fderiv ℝ V H‖ ≤ ‖fderiv ℝ V 0‖ + C₂ * ‖H‖ := fun H => by
    have hdiff := Convex.norm_image_sub_le_of_norm_fderiv_le (s := Set.univ) (f := fderiv ℝ V)
      (fun x _ => hV1d x) (fun x _ => hC₂ x) convex_univ (Set.mem_univ 0) (Set.mem_univ H)
    rw [sub_zero] at hdiff
    linarith [norm_sub_norm_le (fderiv ℝ V H) (fderiv ℝ V 0)]
  have hV_le : ∀ H, |V H| ≤ |V 0| + (‖fderiv ℝ V 0‖ + C₂) * (1 + ‖H‖) ^ 2 := fun H => by
    have hdiff : ‖V H - V 0‖ ≤ (‖fderiv ℝ V 0‖ + C₂ * ‖H‖) * ‖H - 0‖ :=
      Convex.norm_image_sub_le_of_norm_fderiv_le (s := Metric.closedBall 0 ‖H‖) (f := V)
        (fun x _ => hVd x)
        (fun x hx => by
          rw [Metric.mem_closedBall, dist_zero_right] at hx
          exact (hgrad_le x).trans (by nlinarith))
        (convex_closedBall 0 ‖H‖) (Metric.mem_closedBall_self (norm_nonneg H))
        (by simp [Metric.mem_closedBall])
    rw [sub_zero, Real.norm_eq_abs] at hdiff
    have h1 : |V H| ≤ |V 0| + (‖fderiv ℝ V 0‖ + C₂ * ‖H‖) * ‖H‖ := by
      linarith [abs_sub_abs_le_abs_sub (V H) (V 0)]
    have hn : 0 ≤ ‖H‖ := norm_nonneg H
    have ha := norm_nonneg (fderiv ℝ V 0)
    nlinarith [mul_nonneg ha hn, mul_nonneg ha (sq_nonneg ‖H‖), mul_nonneg hC₂0 hn]
  have hV_pg : PolyGrowth V := ⟨|V 0| + ‖fderiv ℝ V 0‖ + C₂, 2, fun H => by
    have h1 := hV_le H
    have hsq : 1 ≤ (1 + ‖H‖) ^ 2 := by nlinarith [norm_nonneg H]
    nlinarith [abs_nonneg (V 0), norm_nonneg (fderiv ℝ V 0)]⟩
  have hG_pg : ∀ x, PolyGrowth fun H => fderiv ℝ V H (Pi.single x 1) := fun x =>
    ⟨‖fderiv ℝ V 0‖ + C₂, 1, fun H => by
      rw [pow_one, ← Real.norm_eq_abs]
      have h1 : ‖fderiv ℝ V H (Pi.single x 1)‖ ≤ ‖fderiv ℝ V H‖ * ‖(Pi.single x 1 : IL × IR → ℝ)‖ :=
        (fderiv ℝ V H).le_opNorm _
      have hsing : ‖(Pi.single x 1 : IL × IR → ℝ)‖ ≤ 1 := by
        rw [pi_norm_le_iff_of_nonneg zero_le_one]
        intro z; simp only [Pi.single_apply]; split_ifs <;> norm_num
      have h2 : ‖fderiv ℝ V H (Pi.single x 1)‖ ≤ ‖fderiv ℝ V H‖ :=
        h1.trans (mul_le_of_le_one_right (norm_nonneg _) hsing)
      have h3 := hgrad_le H
      nlinarith [norm_nonneg (fderiv ℝ V 0), norm_nonneg H]⟩
  have hG1_pg : ∀ x y, PolyGrowth fun H => fderiv ℝ (fun H' => fderiv ℝ V H' (Pi.single x 1)) H (Pi.single y 1) :=
    fun x y => ⟨C₂, 0, fun H => by
      rw [pow_zero, mul_one, ← Real.norm_eq_abs]
      have hfd : fderiv ℝ (fun H' => fderiv ℝ V H' (Pi.single x 1)) H (Pi.single y 1) =
          fderiv ℝ (fderiv ℝ V) H (Pi.single y 1) (Pi.single x 1) := by
        have hd := (hV1d H).hasFDerivAt.clm_apply (hasFDerivAt_const (Pi.single x 1 : IL × IR → ℝ) H)
        rw [hd.fderiv]; simp
      dsimp only
      rw [hfd]
      have hsing : ∀ z : IL × IR, ‖(Pi.single z 1 : IL × IR → ℝ)‖ ≤ 1 := fun z => by
        rw [pi_norm_le_iff_of_nonneg zero_le_one]
        intro w; simp only [Pi.single_apply]; split_ifs <;> norm_num
      calc ‖fderiv ℝ (fderiv ℝ V) H (Pi.single y 1) (Pi.single x 1)‖
          ≤ ‖fderiv ℝ (fderiv ℝ V) H (Pi.single y 1)‖ * ‖(Pi.single x 1 : IL × IR → ℝ)‖ :=
            (fderiv ℝ (fderiv ℝ V) H (Pi.single y 1)).le_opNorm _
        _ ≤ ‖fderiv ℝ (fderiv ℝ V) H‖ * ‖(Pi.single y 1 : IL × IR → ℝ)‖ * ‖(Pi.single x 1 : IL × IR → ℝ)‖ :=
            mul_le_mul_of_nonneg_right ((fderiv ℝ (fderiv ℝ V) H).le_opNorm _) (norm_nonneg _)
        _ ≤ C₂ * 1 * 1 := by
            have h1 := mul_le_mul (hC₂ H) (hsing y) (norm_nonneg _) hC₂0
            exact mul_le_mul h1 (hsing x) (norm_nonneg _) (by positivity)
        _ = C₂ := by ring⟩
  -- For `t ∈ (0, 1)`, compute `d/dt E V(H_t)`
  let F : ℝ → ℝ := fun t => ∫ g, V (Ht A B f t g) ∂γ
  let F' : ℝ → ℝ := fun t => 1 / 2 * ∫ g, ∑ x, ∑ y, (A * Aᵀ - B * Bᵀ) x y *
    fderiv ℝ (fderiv ℝ V) (Ht A B f t g) (Pi.single x 1) (Pi.single y 1) ∂γ
  have hderiv_F : ∀ t ∈ Set.uIcc t₀ t₁, HasDerivAt F (F' t) t := fun t ht => by
    rw [Set.uIcc_of_le h01] at ht
    have ht0 : 0 < t := lt_of_lt_of_le h0 ht.1
    have ht1 : t < 1 := lt_of_le_of_lt ht.2 h1
    set ε := min (t / 2) ((1 - t) / 2)
    have hε : 0 < ε := lt_min (by linarith) (by linarith)
    set s := Set.Ioo (t - ε) (t + ε)
    have hs : s ∈ 𝓝 t := Ioo_mem_nhds (by linarith) (by linarith)
    set K_t : ℝ := (2 * √(t / 2))⁻¹ + (2 * √((1 - t) / 2))⁻¹
    have hKt : 0 ≤ K_t := by positivity
    -- Bound on `‖Ht A B f τ g‖` and `‖dHt A B τ g‖` uniformly for `τ ∈ s`
    set cB : ℝ := ‖f‖ + ‖Lmat' A‖ + ‖Lmat' B‖
    have hcB : 0 ≤ cB := by positivity
    have hHt_le : ∀ τ ∈ s, ∀ g : Fin (N + 1) → ℝ, ‖Ht A B f τ g‖ ≤ cB * (1 + ‖g‖) := fun τ hτ g => by
      have hτ0 : 0 ≤ τ := by linarith [hτ.1, min_le_left (t / 2) ((1 - t) / 2)]
      have hτ1 : τ ≤ 1 := by linarith [hτ.2, min_le_right (t / 2) ((1 - t) / 2)]
      have hs1 : √τ ≤ 1 := Real.sqrt_le_one.2 hτ1
      have hs2 : √(1 - τ) ≤ 1 := Real.sqrt_le_one.2 (by linarith)
      have h1 : ‖Ht A B f τ g‖ ≤ √τ * ‖Lmat' A g‖ + √(1 - τ) * ‖Lmat' B g‖ + ‖f‖ := by
        have hrw : Ht A B f τ g = √τ • (Lmat' A g) + √(1 - τ) • (Lmat' B g) + f := by
          ext x; simp [Ht, Lmat'_apply]
        rw [hrw]
        refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans ?_) le_rfl)
        rw [norm_smul, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _),
          Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      have h2 : ‖Lmat' A g‖ ≤ ‖Lmat' A‖ * ‖g‖ := (Lmat' A).le_opNorm g
      have h3 : ‖Lmat' B g‖ ≤ ‖Lmat' B‖ * ‖g‖ := (Lmat' B).le_opNorm g
      have e1 : √τ * ‖Lmat' A g‖ ≤ ‖Lmat' A‖ * ‖g‖ := (mul_le_of_le_one_left (norm_nonneg _) hs1).trans h2
      have e2 : √(1 - τ) * ‖Lmat' B g‖ ≤ ‖Lmat' B‖ * ‖g‖ :=
        (mul_le_of_le_one_left (norm_nonneg _) hs2).trans h3
      have hcBdef : cB = ‖f‖ + ‖Lmat' A‖ + ‖Lmat' B‖ := rfl
      rw [hcBdef]
      nlinarith [mul_nonneg (norm_nonneg f) (norm_nonneg g), norm_nonneg (Lmat' A), norm_nonneg (Lmat' B)]
    have hdHt_le : ∀ τ ∈ s, ∀ g : Fin (N + 1) → ℝ, ‖dHt A B τ g‖ ≤ K_t * (‖Lmat' A‖ + ‖Lmat' B‖) * (1 + ‖g‖) :=
      fun τ hτ g => by
        have hτlo : t / 2 ≤ τ := by linarith [hτ.1, min_le_left (t / 2) ((1 - t) / 2)]
        have hτhi : (1 - t) / 2 ≤ 1 - τ := by linarith [hτ.2, min_le_right (t / 2) ((1 - t) / 2)]
        have h1 : (2 * √τ)⁻¹ ≤ (2 * √(t / 2))⁻¹ :=
          inv_anti₀ (by positivity) (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hτlo) zero_le_two)
        have h2 : (2 * √(1 - τ))⁻¹ ≤ (2 * √((1 - t) / 2))⁻¹ :=
          inv_anti₀ (by positivity) (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hτhi) zero_le_two)
        have hrw : dHt A B τ g = (2 * √τ)⁻¹ • (Lmat' A g) - (2 * √(1 - τ))⁻¹ • (Lmat' B g) := by
          ext x; simp [dHt, Lmat'_apply] <;> ring
        rw [hrw]
        have h3 : ‖(2 * √τ)⁻¹ • Lmat' A g - (2 * √(1 - τ))⁻¹ • Lmat' B g‖ ≤
            (2 * √τ)⁻¹ * ‖Lmat' A g‖ + (2 * √(1 - τ))⁻¹ * ‖Lmat' B g‖ := by
          refine (norm_sub_le _ _).trans ?_
          rw [norm_smul, norm_smul, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
        have h4 : ‖Lmat' A g‖ ≤ ‖Lmat' A‖ * ‖g‖ := (Lmat' A).le_opNorm g
        have h5 : ‖Lmat' B g‖ ≤ ‖Lmat' B‖ * ‖g‖ := (Lmat' B).le_opNorm g
        have h6 : (2 * √τ)⁻¹ ≤ K_t := h1.trans (le_add_of_nonneg_right (by positivity))
        have h7 : (2 * √(1 - τ))⁻¹ ≤ K_t := h2.trans (le_add_of_nonneg_left (by positivity))
        have e1 : (2 * √τ)⁻¹ * ‖Lmat' A g‖ ≤ K_t * (‖Lmat' A‖ * ‖g‖) :=
          mul_le_mul h6 h4 (norm_nonneg _) hKt
        have e2 : (2 * √(1 - τ))⁻¹ * ‖Lmat' B g‖ ≤ K_t * (‖Lmat' B‖ * ‖g‖) :=
          mul_le_mul h7 h5 (norm_nonneg _) hKt
        have e3 : 0 ≤ K_t * (‖Lmat' A‖ + ‖Lmat' B‖) := by positivity
        nlinarith [norm_nonneg g]
    -- Pointwise derivative `d/dτ V(Ht A B f τ g)`
    have hpt_deriv : ∀ g τ, τ ∈ s →
        HasDerivAt (fun τ' => V (Ht A B f τ' g)) (fderiv ℝ V (Ht A B f τ g) (dHt A B τ g)) τ := fun g τ hτ => by
      have hτ0 : 0 < τ := by linarith [hτ.1, min_le_left (t / 2) ((1 - t) / 2)]
      have hτ1 : τ < 1 := by linarith [hτ.2, min_le_right (t / 2) ((1 - t) / 2)]
      exact (hVd (Ht A B f τ g)).hasFDerivAt.comp_hasDerivAt τ (hasDerivAt_Ht A B f g hτ0 hτ1)
    -- Dominated bound on derivative
    set Bd : (Fin (N + 1) → ℝ) → ℝ := fun g =>
      (‖fderiv ℝ V 0‖ + C₂ * cB) * (K_t * (‖Lmat' A‖ + ‖Lmat' B‖)) * (1 + ‖g‖) ^ 2
    have hBd_pg : PolyGrowth Bd :=
      ⟨(‖fderiv ℝ V 0‖ + C₂ * cB) * (K_t * (‖Lmat' A‖ + ‖Lmat' B‖)), 2, fun g => by
        rw [abs_of_nonneg (by positivity)]⟩
    have hBd_int : Integrable Bd γ :=
      hBd_pg.integrable (continuous_const.mul ((continuous_const.add continuous_norm).pow 2)).aestronglyMeasurable
    have hdom_deriv : ∀ g τ, τ ∈ s → ‖fderiv ℝ V (Ht A B f τ g) (dHt A B τ g)‖ ≤ Bd g := fun g τ hτ => by
      have h1 : ‖fderiv ℝ V (Ht A B f τ g) (dHt A B τ g)‖ ≤ ‖fderiv ℝ V (Ht A B f τ g)‖ * ‖dHt A B τ g‖ :=
        (fderiv ℝ V (Ht A B f τ g)).le_opNorm _
      have h2 : ‖fderiv ℝ V (Ht A B f τ g)‖ ≤ (‖fderiv ℝ V 0‖ + C₂ * cB) * (1 + ‖g‖) := by
        have ha := hgrad_le (Ht A B f τ g)
        have hb := hHt_le τ hτ g
        nlinarith [norm_nonneg g, norm_nonneg (fderiv ℝ V 0)]
      have h3 := hdHt_le τ hτ g
      calc ‖fderiv ℝ V (Ht A B f τ g) (dHt A B τ g)‖
          ≤ ((‖fderiv ℝ V 0‖ + C₂ * cB) * (1 + ‖g‖)) * (K_t * (‖Lmat' A‖ + ‖Lmat' B‖) * (1 + ‖g‖)) :=
            h1.trans (mul_le_mul h2 h3 (norm_nonneg _) (by positivity))
        _ = Bd g := by simp only [Bd]; ring
    have hVt_int : Integrable (fun g => V (Ht A B f t g)) γ := by
      have hpg : PolyGrowth (fun g => V (Ht A B f t g)) :=
        ⟨|V 0| + (‖fderiv ℝ V 0‖ + C₂) * (1 + cB) ^ 2, 2, fun g => by
          have h1 := hV_le (Ht A B f t g)
          have h2 : 1 + ‖Ht A B f t g‖ ≤ (1 + cB) * (1 + ‖g‖) := by
            have := hHt_le t (mem_of_mem_nhds hs) g; nlinarith [norm_nonneg g]
          have h3 : (1 + ‖Ht A B f t g‖) ^ 2 ≤ (1 + cB) ^ 2 * (1 + ‖g‖) ^ 2 := by
            rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) h2 2
          have h4 : 1 ≤ (1 + ‖g‖) ^ 2 := by nlinarith [norm_nonneg g]
          nlinarith [abs_nonneg (V 0), norm_nonneg (fderiv ℝ V 0)]⟩
      exact hpg.integrable (hV.continuous.comp (continuous_Ht_g A B f t)).aestronglyMeasurable
    have hdHt_cont : Continuous (fun g => dHt A B t g) := by
      have : (fun g => dHt A B t g) = Lmat' ((2 * √t)⁻¹ • A - (2 * √(1 - t))⁻¹ • B) :=
        funext fun g => by ext x; simp [dHt, Lmat'_apply, sub_mulVec, smul_mulVec] <;> ring
      rw [this]; exact (Lmat' _).continuous
    have hkey := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := γ) (x₀ := t)
      (F := fun τ g => V (Ht A B f τ g)) (F' := fun τ g => fderiv ℝ V (Ht A B f τ g) (dHt A B τ g))
      (bound := Bd) hs
      (Filter.Eventually.of_forall fun τ => (hV.continuous.comp (continuous_Ht_g A B f τ)).aestronglyMeasurable)
      hVt_int
      (((hV.continuous_fderiv (by norm_num)).comp (continuous_Ht_g A B f t)).clm_apply hdHt_cont).aestronglyMeasurable
      (Filter.Eventually.of_forall fun g τ hτ => hdom_deriv g τ hτ)
      hBd_int (Filter.Eventually.of_forall fun g τ hτ => hpt_deriv g τ hτ)).2
    -- Now evaluate `∫ g, fderiv ℝ V (Ht A B f t g) (dHt A B t g) ∂γ` by `ibp_cross_pg`
    have heval : ∫ g, fderiv ℝ V (Ht A B f t g) (dHt A B t g) ∂γ = F' t := by
      set Ct := √t • A + √(1 - t) • B
      have hHt_eq : ∀ g, Ht A B f t g = Ct *ᵥ g + f := fun g => by
        ext x; simp [Ht, Ct, add_mulVec, smul_mulVec]
      have hlin_sum : ∀ g, fderiv ℝ V (Ht A B f t g) (dHt A B t g) =
          ∑ x, ((2 * √t)⁻¹ * ((A *ᵥ g) x * fderiv ℝ V (Ct *ᵥ g + f) (Pi.single x 1)) -
            (2 * √(1 - t))⁻¹ * ((B *ᵥ g) x * fderiv ℝ V (Ct *ᵥ g + f) (Pi.single x 1))) := fun g => by
        have hv : dHt A B t g = ∑ x, dHt A B t g x • (Pi.single x 1 : IL × IR → ℝ) := by
          ext z; simp [Finset.sum_apply, Pi.single_apply]
        rw [hv, map_sum]
        refine sum_congr rfl fun x _ => ?_
        rw [map_smul, smul_eq_mul, hHt_eq]
        simp only [dHt, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        ring
      simp_rw [hlin_sum]
      have hint_term : ∀ (M : Matrix (IL × IR) (Fin (N + 1)) ℝ) (x : IL × IR),
          Integrable (fun g => (M *ᵥ g) x * fderiv ℝ V (Ct *ᵥ g + f) (Pi.single x 1)) γ := fun M x => by
        have hcont : Continuous fun g => (M *ᵥ g) x * fderiv ℝ V (Ct *ᵥ g + f) (Pi.single x 1) :=
          ((continuous_apply x).comp (Lmat' M).continuous).mul
            (((hV.continuous_fderiv (by norm_num)).clm_apply continuous_const).comp
              ((Lmat' Ct).continuous.add continuous_const))
        have hpgM : PolyGrowth fun g => (M *ᵥ g) x := ⟨‖Lmat' M‖, 1, fun g => by
          rw [pow_one, ← Real.norm_eq_abs]
          have h1 : ‖(M *ᵥ g) x‖ ≤ ‖Lmat' M g‖ := norm_le_pi_norm (Lmat' M g) x
          have h2 := (Lmat' M).le_opNorm g
          nlinarith [norm_nonneg (Lmat' M), norm_nonneg g]⟩
        have hpgG : PolyGrowth fun g => fderiv ℝ V (Ct *ᵥ g + f) (Pi.single x 1) := by
          obtain ⟨C0, m, hC0⟩ := hG_pg x
          have hC00 : 0 ≤ C0 := by have := hC0 0; simpa using (abs_nonneg _).trans this
          refine ⟨C0 * (1 + cB) ^ m, m, fun g => ?_⟩
          have h1 : 1 + ‖Ct *ᵥ g + f‖ ≤ (1 + cB) * (1 + ‖g‖) := by
            have := hHt_le t (mem_of_mem_nhds hs) g; rw [hHt_eq] at this; nlinarith [norm_nonneg g]
          calc |fderiv ℝ V (Ct *ᵥ g + f) (Pi.single x 1)| ≤ C0 * (1 + ‖Ct *ᵥ g + f‖) ^ m := hC0 _
            _ ≤ C0 * ((1 + cB) * (1 + ‖g‖)) ^ m := mul_le_mul_of_nonneg_left
                (pow_le_pow_left₀ (by positivity) h1 m) hC00
            _ = C0 * (1 + cB) ^ m * (1 + ‖g‖) ^ m := by rw [mul_pow]; ring
        exact (hpgM.mul hpgG).integrable hcont.aestronglyMeasurable
      have hsub_int : ∀ x : IL × IR,
          Integrable (fun g => (2 * √t)⁻¹ * ((A *ᵥ g) x * fderiv ℝ V (Ct *ᵥ g + f) (Pi.single x 1)) -
            (2 * √(1 - t))⁻¹ * ((B *ᵥ g) x * fderiv ℝ V (Ct *ᵥ g + f) (Pi.single x 1))) γ := fun x =>
        ((hint_term A x).const_mul _).sub ((hint_term B x).const_mul _)
      rw [integral_finsetSum univ fun x _ => hsub_int x]
      have hAC : A * Ctᵀ = √t • (A * Aᵀ) := by
        simp only [Ct, transpose_add, transpose_smul, Matrix.mul_add, Matrix.mul_smul, hAB, smul_zero, add_zero]
      have hBC : B * Ctᵀ = √(1 - t) • (B * Bᵀ) := by
        have hBA : B * Aᵀ = 0 := by rw [← transpose_transpose (B * Aᵀ), transpose_mul, transpose_transpose, hAB, transpose_zero]
        simp only [Ct, transpose_add, transpose_smul, Matrix.mul_add, Matrix.mul_smul, hBA, smul_zero, zero_add]
      have hfd2 : ∀ x y H, fderiv ℝ (fun H' => fderiv ℝ V H' (Pi.single x 1)) H (Pi.single y 1) =
          fderiv ℝ (fderiv ℝ V) H (Pi.single y 1) (Pi.single x 1) := fun x y H => by
        have hd := (hV1d H).hasFDerivAt.clm_apply (hasFDerivAt_const (Pi.single x 1 : IL × IR → ℝ) H)
        rw [hd.fderiv]; simp
      have hterm_ibp : ∀ x,
          ∫ g, ((2 * √t)⁻¹ * ((A *ᵥ g) x * fderiv ℝ V (Ct *ᵥ g + f) (Pi.single x 1)) -
            (2 * √(1 - t))⁻¹ * ((B *ᵥ g) x * fderiv ℝ V (Ct *ᵥ g + f) (Pi.single x 1))) ∂γ =
          1 / 2 * ∑ y, (A * Aᵀ - B * Bᵀ) x y *
            ∫ g, fderiv ℝ (fderiv ℝ V) (Ct *ᵥ g + f) (Pi.single y 1) (Pi.single x 1) ∂γ := fun x => by
        rw [integral_sub ((hint_term A x).const_mul _) ((hint_term B x).const_mul _),
          integral_const_mul, integral_const_mul,
          ibp_cross_pg A Ct f ((hV.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const) (hG_pg x) (hG1_pg x) x,
          ibp_cross_pg B Ct f ((hV.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const) (hG_pg x) (hG1_pg x) x]
        simp_rw [hAC, hBC, hfd2, Matrix.smul_apply, smul_eq_mul, mul_sum, ← sum_sub_distrib]
        refine sum_congr rfl fun y _ => ?_
        have hst : √t ≠ 0 := (Real.sqrt_pos.2 ht0).ne'
        have hs1t : √(1 - t) ≠ 0 := (Real.sqrt_pos.2 (sub_pos.2 ht1)).ne'
        simp only [Matrix.sub_apply]
        field_simp [hst, hs1t]
      simp_rw [hterm_ibp, ← mul_sum]
      simp only [F']
      congr 1
      -- Swap `x` and `y` using symmetry of `A * Aᵀ - B * Bᵀ`, and pull integral outside sum
      have hint_xy : ∀ x y, Integrable (fun g => (A * Aᵀ - B * Bᵀ) x y *
          fderiv ℝ (fderiv ℝ V) (Ct *ᵥ g + f) (Pi.single x 1) (Pi.single y 1)) γ := fun x y => by
        have hc : Continuous fun g => (A * Aᵀ - B * Bᵀ) x y *
            fderiv ℝ (fderiv ℝ V) (Ct *ᵥ g + f) (Pi.single x 1) (Pi.single y 1) :=
          continuous_const.mul ((((hV.fderiv_right (m := 1) (by norm_num)).continuous_fderiv (by norm_num)).comp
            ((Lmat' Ct).continuous.add continuous_const)).clm_apply continuous_const |>.clm_apply continuous_const)
        refine Integrable.of_bound hc.aestronglyMeasurable (|(A * Aᵀ - B * Bᵀ) x y| * C₂)
          (Filter.Eventually.of_forall fun g => ?_)
        rw [Real.norm_eq_abs, abs_mul]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        rw [← Real.norm_eq_abs]
        have hsing : ∀ z : IL × IR, ‖(Pi.single z 1 : IL × IR → ℝ)‖ ≤ 1 := fun z => by
          rw [pi_norm_le_iff_of_nonneg zero_le_one]
          intro w; simp only [Pi.single_apply]; split_ifs <;> norm_num
        calc ‖fderiv ℝ (fderiv ℝ V) (Ct *ᵥ g + f) (Pi.single x 1) (Pi.single y 1)‖
            ≤ ‖fderiv ℝ (fderiv ℝ V) (Ct *ᵥ g + f) (Pi.single x 1)‖ * ‖(Pi.single y 1 : IL × IR → ℝ)‖ :=
              (fderiv ℝ (fderiv ℝ V) (Ct *ᵥ g + f) (Pi.single x 1)).le_opNorm _
          _ ≤ ‖fderiv ℝ (fderiv ℝ V) (Ct *ᵥ g + f)‖ * ‖(Pi.single x 1 : IL × IR → ℝ)‖ * ‖(Pi.single y 1 : IL × IR → ℝ)‖ :=
              mul_le_mul_of_nonneg_right ((fderiv ℝ (fderiv ℝ V) (Ct *ᵥ g + f)).le_opNorm _) (norm_nonneg _)
          _ ≤ C₂ * 1 * 1 := by
              have h1' : ‖fderiv ℝ (fderiv ℝ V) (Ct *ᵥ g + f)‖ * ‖(Pi.single x 1 : IL × IR → ℝ)‖ ≤ C₂ * 1 :=
                mul_le_mul (hC₂ _) (hsing x) (norm_nonneg _) hC₂0
              exact mul_le_mul h1' (hsing y) (norm_nonneg _) (by positivity)
          _ = C₂ := by ring
      simp_rw [hHt_eq]
      rw [integral_finsetSum univ fun x _ => integrable_finsetSum univ fun y _ => hint_xy x y]
      simp_rw [integral_finsetSum univ fun y _ => hint_xy _ y, integral_const_mul]
      rw [sum_comm]
      refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
      have hsym : (A * Aᵀ - B * Bᵀ) y x = (A * Aᵀ - B * Bᵀ) x y := by
        have : (A * Aᵀ - B * Bᵀ)ᵀ = A * Aᵀ - B * Bᵀ := by
          rw [transpose_sub, transpose_mul, transpose_transpose, transpose_mul, transpose_transpose]
        exact congrFun (congrFun this x) y
      rw [hsym]
    rwa [heval] at hkey
  -- Continuity of `F'` on `[t₀, t₁]`
  have hF'_cont : ContinuousOn F' (Set.uIcc t₀ t₁) := by
    have hcont_all : Continuous F' := by
      refine continuous_const.mul (continuous_of_dominated
        (bound := fun _ => ∑ x, ∑ y, |(A * Aᵀ - B * Bᵀ) x y| * C₂) ?_ ?_ (integrable_const _) ?_)
      · intro t
        exact (continuous_finsetSum univ fun x _ => continuous_finsetSum univ fun y _ =>
          continuous_const.mul ((((hV.fderiv_right (m := 1) (by norm_num)).continuous_fderiv (by norm_num)).comp
            (continuous_Ht_g A B f t)).clm_apply continuous_const |>.clm_apply continuous_const)).aestronglyMeasurable
      · intro t
        refine Filter.Eventually.of_forall fun g => ?_
        rw [Real.norm_eq_abs]
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ => (abs_sum_le_sum_abs _ _).trans
          (sum_le_sum fun y _ => ?_))
        rw [abs_mul]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        rw [← Real.norm_eq_abs]
        have hsing : ∀ z : IL × IR, ‖(Pi.single z 1 : IL × IR → ℝ)‖ ≤ 1 := fun z => by
          rw [pi_norm_le_iff_of_nonneg zero_le_one]
          intro w; simp only [Pi.single_apply]; split_ifs <;> norm_num
        calc ‖fderiv ℝ (fderiv ℝ V) (Ht A B f t g) (Pi.single x 1) (Pi.single y 1)‖
            ≤ ‖fderiv ℝ (fderiv ℝ V) (Ht A B f t g) (Pi.single x 1)‖ * ‖(Pi.single y 1 : IL × IR → ℝ)‖ :=
              (fderiv ℝ (fderiv ℝ V) (Ht A B f t g) (Pi.single x 1)).le_opNorm _
          _ ≤ ‖fderiv ℝ (fderiv ℝ V) (Ht A B f t g)‖ * ‖(Pi.single x 1 : IL × IR → ℝ)‖ * ‖(Pi.single y 1 : IL × IR → ℝ)‖ :=
              mul_le_mul_of_nonneg_right ((fderiv ℝ (fderiv ℝ V) (Ht A B f t g)).le_opNorm _) (norm_nonneg _)
          _ ≤ C₂ * 1 * 1 := by
              have h1' : ‖fderiv ℝ (fderiv ℝ V) (Ht A B f t g)‖ * ‖(Pi.single x 1 : IL × IR → ℝ)‖ ≤ C₂ * 1 :=
                mul_le_mul (hC₂ _) (hsing x) (norm_nonneg _) hC₂0
              exact mul_le_mul h1' (hsing y) (norm_nonneg _) (by positivity)
          _ = C₂ := by ring
      · refine Filter.Eventually.of_forall fun g =>
          continuous_finsetSum univ fun x _ => continuous_finsetSum univ fun y _ =>
            continuous_const.mul ((((hV.fderiv_right (m := 1) (by norm_num)).continuous_fderiv (by norm_num)).comp
              (continuous_Ht_t A B f g)).clm_apply continuous_const |>.clm_apply continuous_const)
    exact hcont_all.continuousOn
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_F
    (hF'_cont.intervalIntegrable)
  rw [← hftc]
  simp only [F', intervalIntegral.integral_const_mul]

omit [DecidableEq IL] [DecidableEq IR] in
/-- The min–max value is `1`-Lipschitz for the sup norm, one-sided form. -/
lemma Vmm_le_add {H H' : IL × IR → ℝ} {c : ℝ} (h : ∀ x, H' x ≤ H x + c) : Vmm H' ≤ Vmm H + c := by
  unfold Vmm
  rw [← sub_le_iff_le_add]
  refine Finset.le_inf' _ _ fun R _ => ?_
  rw [sub_le_iff_le_add]
  refine (Finset.inf'_le _ (Finset.mem_univ R)).trans (Finset.sup'_le _ _ fun L _ => (h (L, R)).trans ?_)
  linarith [Finset.le_sup' (fun L => H (L, R)) (Finset.mem_univ L)]

omit [DecidableEq IL] [DecidableEq IR] in
lemma abs_Vmm_sub_le (H K : IL × IR → ℝ) :
    |Vmm (H + K) - Vmm H| ≤ univ.sup' univ_nonempty fun x => |K x| := by
  set c := univ.sup' univ_nonempty fun x => |K x|
  have hK : ∀ x, |K x| ≤ c := fun x => Finset.le_sup' (fun x => |K x|) (Finset.mem_univ x)
  rw [abs_le]
  constructor
  · have := Vmm_le_add (H := H + K) (H' := H) (c := c) fun x => by
      have := neg_abs_le (K x); have := hK x; simp only [Pi.add_apply]; linarith
    linarith
  · have := Vmm_le_add (H := H) (H' := H + K) (c := c) fun x => by
      have := le_abs_self (K x); have := hK x; simp only [Pi.add_apply]; linarith
    linarith

lemma integrable_abs_linform {D : ℕ} (a : Fin D → ℝ) : Integrable (fun g => |a ⬝ᵥ g|) (gaussPi D) := by
  refine ((integrable_exp_linform a 1).add (integrable_exp_linform a (-1))).mono'
    (by fun_prop) (Filter.Eventually.of_forall fun g => ?_)
  rw [Real.norm_eq_abs, abs_abs]
  show |a ⬝ᵥ g| ≤ rexp (1 * (a ⬝ᵥ g)) + rexp (-1 * (a ⬝ᵥ g))
  have h1 := Real.add_one_le_exp (1 * (a ⬝ᵥ g))
  have h2 := Real.add_one_le_exp (-1 * (a ⬝ᵥ g))
  have h3 := Real.exp_pos (1 * (a ⬝ᵥ g))
  have h4 := Real.exp_pos (-1 * (a ⬝ᵥ g))
  rcases abs_choice (a ⬝ᵥ g) with h | h <;> rw [h] <;> linarith

omit [DecidableEq IL] [DecidableEq IR] in
lemma abs_Vmm_le (H : IL × IR → ℝ) : |Vmm H| ≤ ‖H‖ := by
  have h0 : Vmm (0 : IL × IR → ℝ) = 0 := by simp [Vmm]
  have h := abs_Vmm_sub_le 0 H
  rw [zero_add, h0, sub_zero] at h
  refine h.trans (Finset.sup'_le _ _ fun x _ => ?_)
  exact (Real.norm_eq_abs (H x)).symm.le.trans (norm_le_pi_norm H x)

/-- **`prop:crossing`, Step 6**: `t ↦ E V(H_t)` is continuous on `[0,1]`. -/
theorem continuous_EVmm : ContinuousOn (fun t => ∫ g, Vmm (Ht A B f t g) ∂γ) (Set.Icc 0 1) := by
  refine continuousOn_of_dominated (bound := fun g => ‖f‖ + (cA A + cA B) * (1 + ‖g‖) ^ 1)
    (fun t _ => (continuous_Vmm.comp (continuous_Ht_g A B f t)).aestronglyMeasurable)
    (fun t ht => Filter.Eventually.of_forall fun g => ?_)
    ((integrable_const _).add ((integrable_one_add_norm_pow (N + 1) 1).const_mul _))
    (Filter.Eventually.of_forall fun g => (continuous_Vmm.comp (continuous_Ht_t A B f g)).continuousOn)
  rw [Real.norm_eq_abs]
  refine (abs_Vmm_le _).trans ?_
  have hs1 : √t ≤ 1 := Real.sqrt_le_one.2 ht.2
  have hs2 : √(1 - t) ≤ 1 := Real.sqrt_le_one.2 (by linarith [ht.1])
  have hA : ‖A *ᵥ g‖ ≤ cA A * ‖g‖ := norm_mulVec_le A g
  have hB : ‖B *ᵥ g‖ ≤ cA B * ‖g‖ := norm_mulVec_le B g
  have := cA_nonneg (A := A); have := cA_nonneg (A := B); have := norm_nonneg g
  calc ‖Ht A B f t g‖ ≤ ‖√t • (A *ᵥ g)‖ + ‖√(1 - t) • (B *ᵥ g)‖ + ‖f‖ := norm_add₃_le
    _ ≤ ‖A *ᵥ g‖ + ‖B *ᵥ g‖ + ‖f‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _),
          Real.norm_of_nonneg (Real.sqrt_nonneg _)]
        gcongr
        · exact mul_le_of_le_one_left (norm_nonneg _) hs1
        · exact mul_le_of_le_one_left (norm_nonneg _) hs2
    _ ≤ ‖f‖ + (cA A + cA B) * (1 + ‖g‖) ^ 1 := by nlinarith

section GaussLaw

open ProbabilityTheory

/-- The law of a linear form of a standard Gaussian vector: `⟨a, g⟩ ∼ N(0, ‖a‖²)`. -/
lemma law_linform {D : ℕ} (a : Fin D → ℝ) :
    (gaussPi D).map (fun g => a ⬝ᵥ g) = gaussianReal 0 (a ⬝ᵥ a).toNNReal := by
  set L : StrongDual ℝ (EuclideanSpace ℝ (Fin D)) := innerSL ℝ (WithLp.toLp 2 a)
  have h1 : (fun g : Fin D → ℝ => a ⬝ᵥ g) = L ∘ WithLp.toLp 2 := by
    funext g; simp [L, dotProduct, PiLp.inner_apply, mul_comm]
  rw [h1, ← Measure.map_map L.continuous.measurable (by fun_prop)]
  erw [map_pi_eq_stdGaussian]
  rw [IsGaussian.map_eq_gaussianReal, integral_strongDual_stdGaussian, variance_dual_stdGaussian,
    innerSL_apply_norm]
  congr 2
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  simp [dotProduct, sq]

/-- Small-ball bound: `P(|⟨a, g⟩ + c| < h) ≤ 2h/√(2π‖a‖²)`. -/
lemma prob_window {D : ℕ} (a : Fin D → ℝ) (ha : 0 < a ⬝ᵥ a) (c : ℝ) {h : ℝ} (hh : 0 ≤ h) :
    (gaussPi D).real {g | |a ⬝ᵥ g + c| < h} ≤ 2 * h / √(2 * π * (a ⬝ᵥ a)) := by
  have hs : {g | |a ⬝ᵥ g + c| < h} = (fun g => a ⬝ᵥ g) ⁻¹' Set.Ioo (-c - h) (-c + h) := by
    ext g; simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Ioo, abs_lt]; constructor <;>
      rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  have hv : (a ⬝ᵥ a).toNNReal ≠ 0 := by simpa using ha
  rw [hs, measureReal_def, ← Measure.map_apply (by fun_prop) measurableSet_Ioo, law_linform,
    gaussianReal_apply _ hv]
  set b := (√(2 * π * (a ⬝ᵥ a)))⁻¹
  have hb : ∀ x, gaussianPDF 0 (a ⬝ᵥ a).toNNReal x ≤ ENNReal.ofReal b := fun x => by
    rw [gaussianPDF_def]
    apply ENNReal.ofReal_le_ofReal
    rw [gaussianPDFReal_def]
    simp only [Real.coe_toNNReal _ ha.le, b]
    have : rexp (-(x - 0) ^ 2 / (2 * (a ⬝ᵥ a))) ≤ 1 := Real.exp_le_one_iff.2 (by
      have := sq_nonneg (x - 0); apply div_nonpos_of_nonpos_of_nonneg <;> nlinarith)
    have hb0 : 0 ≤ (√(2 * π * (a ⬝ᵥ a)))⁻¹ := by positivity
    nlinarith
  calc (∫⁻ x in Set.Ioo (-c - h) (-c + h), gaussianPDF 0 (a ⬝ᵥ a).toNNReal x).toReal
      ≤ (∫⁻ x in Set.Ioo (-c - h) (-c + h), ENNReal.ofReal b).toReal := by
        gcongr
        · simp only [setLIntegral_const, Real.volume_Ioo]
          exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
        · exact hb _
    _ = 2 * h / √(2 * π * (a ⬝ᵥ a)) := by
        rw [setLIntegral_const, Real.volume_Ioo, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
          ENNReal.toReal_ofReal (by linarith)]
        simp only [b]; ring

end GaussLaw

lemma phiIn_eq (H : IL × IR → ℝ) (R : IR) : phiIn H R = H (Lstar H R, R) := by
  have hs := Classical.choose_spec (exists_max_image univ (fun L : IL => H (L, R)) univ_nonempty)
  refine le_antisymm (Finset.sup'_le _ _ fun L _ => hs.2 L (mem_univ L)) ?_
  exact Finset.le_sup' (fun L : IL => H (L, R)) (mem_univ _)

lemma R2star_ne [Nontrivial IR] (H : IL × IR → ℝ) : R2star H ≠ R1star H := by
  have := (Classical.choose_spec (exists_min_image (univ.erase (R1star H)) (phiIn H)
    (by obtain ⟨y, hy⟩ := exists_ne (R1star H); exact ⟨y, mem_erase.2 ⟨hy, mem_univ _⟩⟩))).1
  exact (mem_erase.1 this).1

lemma spacing_nonneg [Nontrivial IR] (H : IL × IR → ℝ) : 0 ≤ spacing H := by
  have := (Classical.choose_spec (exists_min_image univ (phiIn H) univ_nonempty)).2 (R2star H) (mem_univ _)
  simp only [spacing]
  have e : R1star H = Classical.choose (exists_min_image univ (phiIn H) univ_nonempty) := rfl
  rw [e]; linarith

/-- **`prop:crossing`, Step 5**: `P(G_t < h) ≤ h Σ_{x ≠ x'} 2/√(2π σ²_{xx'}(t))`, with `σ²_{xx'}(t)` the
variance of `H_t(x) − H_t(x')`. -/
theorem spacing_small_le [Nontrivial IR] (hnd : NonDegen A B) {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) {h : ℝ}
    (hh : 0 < h) :
    (γ {g | spacing (Ht A B f t g) < h}).toReal ≤
      h * ∑ x : IL × IR, ∑ x' ∈ univ.erase x,
        2 / √(2 * π * (((√t • A + √(1 - t) • B) * (√t • A + √(1 - t) • B)ᵀ) x x +
          ((√t • A + √(1 - t) • B) * (√t • A + √(1 - t) • B)ᵀ) x' x' -
          2 * ((√t • A + √(1 - t) • B) * (√t • A + √(1 - t) • B)ᵀ) x x')) := by
  set M := √t • A + √(1 - t) • B
  have hHt : ∀ g, Ht A B f t g = M *ᵥ g + f := fun g => by
    simp only [Ht, M, add_mulVec, smul_mulVec]
  set a : IL × IR → IL × IR → Fin (N + 1) → ℝ := fun x x' j => M x j - M x' j
  have hdiff : ∀ g x x', Ht A B f t g x - Ht A B f t g x' = a x x' ⬝ᵥ g + (f x - f x') := fun g x x' => by
    rw [hHt]
    simp only [Pi.add_apply, mulVec, dotProduct, a, sub_mul, Finset.sum_sub_distrib]
    ring
  have hnorm : ∀ x x', a x x' ⬝ᵥ a x x' = (M * Mᵀ) x x + (M * Mᵀ) x' x' - 2 * (M * Mᵀ) x x' := fun x x' => by
    simp only [Matrix.mul_apply, transpose_apply, dotProduct, a, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hpos : ∀ x x', x ≠ x' → 0 < a x x' ⬝ᵥ a x x' := fun x x' hxx => by
    have hw : (Pi.single x 1 - Pi.single x' 1 : IL × IR → ℝ) ≠ 0 := fun h0 => by
      have := congrFun h0 x; simp [Pi.single_apply, hxx] at this
    have hq := (posDef_iff_dotProduct_mulVec.1 (hnd t ht)).2 hw
    have hsym : (M * Mᵀ) x' x = (M * Mᵀ) x x' := by
      simp only [Matrix.mul_apply, transpose_apply]; exact Finset.sum_congr rfl fun j _ => mul_comm _ _
    have e : star (Pi.single x 1 - Pi.single x' 1 : IL × IR → ℝ) ⬝ᵥ ((M * Mᵀ) *ᵥ (Pi.single x 1 - Pi.single x' 1)) =
        (M * Mᵀ) x x + (M * Mᵀ) x' x' - 2 * (M * Mᵀ) x x' := by
      simp only [star_trivial, mulVec_sub, dotProduct_sub, sub_dotProduct, mulVec_single_one, single_dotProduct,
        one_mul, col_apply]
      rw [hsym]; ring
    rw [e] at hq; rw [hnorm]; exact hq
  -- the event is covered by the events `|H(x) − H(x')| < h`, `x ≠ x'`
  have hsub : {g | spacing (Ht A B f t g) < h} ⊆
      ⋃ x, ⋃ x' ∈ univ.erase x, {g | |a x x' ⬝ᵥ g + (f x - f x')| < h} := by
    intro g hg
    set H := Ht A B f t g
    refine Set.mem_iUnion.2 ⟨xstar2 H, Set.mem_biUnion (x := xstar1 H) ?_ ?_⟩
    · exact mem_erase.2 ⟨fun he => R2star_ne H (congrArg Prod.snd he).symm, mem_univ _⟩
    · show |a (xstar2 H) (xstar1 H) ⬝ᵥ g + (f (xstar2 H) - f (xstar1 H))| < h
      rw [← hdiff]
      have hsp : spacing H = H (xstar2 H) - H (xstar1 H) := by
        rw [spacing, phiIn_eq, phiIn_eq]; rfl
      have h0 := spacing_nonneg H
      have hlt : spacing H < h := hg
      rw [abs_of_nonneg (by rw [← hsp]; exact h0)]
      rw [← hsp]; exact hlt
  show (gaussPi (N + 1)).real _ ≤ _
  refine (measureReal_mono hsub (measure_ne_top _ _)).trans ?_
  refine (measureReal_iUnion_fintype_le _).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => (measureReal_biUnion_finset_le _ _).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun x' hx' => ?_
  have hne : x' ≠ x := (mem_erase.1 hx').1
  refine (prob_window _ (hpos x x' hne.symm) _ hh.le).trans (le_of_eq ?_)
  rw [hnorm]; ring

section CrossingProof

open scoped MatrixOrder

/-- Multivariate Gaussian density `N(f, Sig)` on `ι → ℝ`. -/
private noncomputable def gaussDens {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Sig : Matrix ι ι ℝ) (f H : ι → ℝ) : ℝ :=
  (2 * π) ^ (-(Fintype.card ι : ℝ) / 2) * (Sig.det) ^ (-(1 : ℝ) / 2) *
    Real.exp (-1 / 2 * ((H - f) ⬝ᵥ (Sig⁻¹ *ᵥ (H - f))))

private lemma gaussDens_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Sig : Matrix ι ι ℝ} (hSig : Sig.PosDef) (f H : ι → ℝ) : 0 ≤ gaussDens Sig f H := by
  have hdet : 0 < Sig.det := hSig.det_pos
  unfold gaussDens; positivity

private lemma continuous_gaussDens {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Sig : Matrix ι ι ℝ) (f : ι → ℝ) : Continuous (gaussDens Sig f) := by
  unfold gaussDens
  refine continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul ?_))
  simp only [dotProduct, mulVec, Pi.sub_apply]
  exact continuous_finsetSum Finset.univ fun i _ =>
    ((continuous_apply i).sub continuous_const).mul
      (continuous_finsetSum Finset.univ fun j _ =>
        continuous_const.mul ((continuous_apply j).sub continuous_const))

private lemma integral_exp_lin_gaussV' {E : Type*} [Fintype E] [DecidableEq E] (w : E → ℝ) :
    ∫ x, Complex.exp ((∑ e, w e * x e : ℝ) * Complex.I) ∂(gaussV (E := E) 1) =
      Complex.exp (-(∑ e, w e ^ 2 : ℝ) / 2) := by
  simp_rw [Complex.ofReal_sum, Finset.sum_mul, Complex.exp_sum]
  rw [integral_fintype_prod_eq_prod (f := fun e x => Complex.exp ((w e * x : ℝ) * Complex.I))]
  simp_rw [Complex.ofReal_mul, ← MeasureTheory.charFun_apply_real, ProbabilityTheory.charFun_gaussianReal]
  rw [← Complex.exp_sum]
  congr 1
  push_cast
  rw [← Finset.sum_neg_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun e _ => by ring

private lemma dot_mulVec_transpose {ι κ : Type*} [Fintype ι] [Fintype κ]
    (M : Matrix ι κ ℝ) (c : ι → ℝ) :
    (Mᵀ *ᵥ c) ⬝ᵥ (Mᵀ *ᵥ c) = c ⬝ᵥ ((M * Mᵀ) *ᵥ c) := by
  simp only [dotProduct, mulVec, transpose_apply, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  exact Finset.sum_congr rfl fun r _ => by ring

private lemma map_lin_gaussPi_eq_of_cov {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ}
    (M : Matrix ι (Fin (N + 1)) ℝ) (S : Matrix ι ι ℝ) (hSS : S * Sᵀ = M * Mᵀ) :
    (gaussPi (N + 1)).map (fun g => M *ᵥ g) = (gaussV (E := ι) 1).map (fun z => S *ᵥ z) := by
  have hcM : Continuous (fun g : Fin (N + 1) → ℝ => M *ᵥ g) :=
    continuous_pi fun i => continuous_finsetSum Finset.univ fun j _ => continuous_const.mul (continuous_apply j)
  have hcS : Continuous (fun z : ι → ℝ => S *ᵥ z) :=
    continuous_pi fun i => continuous_finsetSum Finset.univ fun j _ => continuous_const.mul (continuous_apply j)
  refine Measure.ext_of_charFunDual (funext fun L => ?_)
  rw [charFunDual_apply, charFunDual_apply,
    MeasureTheory.integral_map hcM.aemeasurable (by fun_prop),
    MeasureTheory.integral_map hcS.aemeasurable (by fun_prop)]
  set c : ι → ℝ := fun i => L (Pi.single i 1)
  have hL : ∀ x : ι → ℝ, L x = ∑ i, c i * x i := fun x => by
    conv_lhs => rw [← Finset.univ_sum_single x]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [show Pi.single i (x i) = x i • (Pi.single i 1 : ι → ℝ) by
      ext j; by_cases h : j = i <;> simp [h, Pi.single_apply], map_smul, smul_eq_mul, mul_comm]
  have hM1 : ∀ g : Fin (N + 1) → ℝ, L (M *ᵥ g) = ∑ j, (Mᵀ *ᵥ c) j * g j := fun g => by
    rw [hL]; simp only [mulVec, dotProduct, transpose_apply, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
  have hS1 : ∀ z : ι → ℝ, L (S *ᵥ z) = ∑ j, (Sᵀ *ᵥ c) j * z j := fun z => by
    rw [hL]; simp only [mulVec, dotProduct, transpose_apply, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
  simp_rw [hM1, hS1]
  change ∫ g, Complex.exp ((∑ j, (Mᵀ *ᵥ c) j * g j : ℝ) * Complex.I) ∂(gaussV (E := Fin (N + 1)) 1) = _
  rw [integral_exp_lin_gaussV', integral_exp_lin_gaussV']
  congr 3
  have eM : ∑ j, (Mᵀ *ᵥ c) j ^ 2 = c ⬝ᵥ ((M * Mᵀ) *ᵥ c) := by
    simpa [dotProduct, sq] using dot_mulVec_transpose M c
  have eS : ∑ j, (Sᵀ *ᵥ c) j ^ 2 = c ⬝ᵥ ((S * Sᵀ) *ᵥ c) := by
    simpa [dotProduct, sq] using dot_mulVec_transpose S c
  rw [eM, eS, hSS]

private lemma gaussV_eq_withDensity {ι : Type*} [Fintype ι] [DecidableEq ι] :
    (gaussV (E := ι) 1) = volume.withDensity (fun z : ι → ℝ =>
      ENNReal.ofReal ((2 * π) ^ (-(Fintype.card ι : ℝ) / 2) * Real.exp (-1 / 2 * (z ⬝ᵥ z)))) := by
  unfold gaussV
  refine Measure.pi_eq (μ := fun _ : ι => ProbabilityTheory.gaussianReal 0 1) fun s hs => ?_
  have hprod_eq : ∀ z : ι → ℝ,
      ENNReal.ofReal ((2 * π) ^ (-(Fintype.card ι : ℝ) / 2) * Real.exp (-1 / 2 * (z ⬝ᵥ z))) =
        ∏ i : ι, ENNReal.ofReal (ProbabilityTheory.gaussianPDFReal 0 1 (z i)) := fun z => by
    rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ => ProbabilityTheory.gaussianPDFReal_nonneg 0 1 (z i))]
    congr 1
    simp only [ProbabilityTheory.gaussianPDFReal_def, NNReal.coe_one, mul_one, sub_zero]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, ← Real.exp_sum]
    congr 1
    · rw [Real.sqrt_eq_rpow, ← Real.rpow_neg (by positivity : 0 ≤ 2 * π), ← Real.rpow_natCast,
        ← Real.rpow_mul (by positivity : 0 ≤ 2 * π)]
      congr 1; ring
    · congr 1; simp only [dotProduct, Finset.mul_sum, ← Finset.sum_neg_distrib, sq]
      exact Finset.sum_congr rfl fun i _ => by ring
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs)]
  simp_rw [hprod_eq]
  have hset : ∫⁻ z in Set.univ.pi s, ∏ i : ι, ENNReal.ofReal (ProbabilityTheory.gaussianPDFReal 0 1 (z i)) ∂volume =
      ∫⁻ z : ι → ℝ, ∏ i : ι, ENNReal.ofReal ((s i).indicator (ProbabilityTheory.gaussianPDFReal 0 1) (z i)) ∂volume := by
    rw [← lintegral_indicator (MeasurableSet.univ_pi hs)]
    congr 1; ext z
    by_cases hz : z ∈ Set.univ.pi s
    · rw [Set.indicator_of_mem hz]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [Set.indicator_of_mem (hz i (Set.mem_univ i))]
    · rw [Set.indicator_of_notMem hz]
      simp only [Set.mem_univ_pi, not_forall] at hz
      obtain ⟨i, hi⟩ := hz
      symm
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [Set.indicator_of_notMem hi, ENNReal.ofReal_zero])
  rw [hset]
  have hint1 : ∀ i : ι, Integrable (fun x : ℝ => (s i).indicator (ProbabilityTheory.gaussianPDFReal 0 1) x) volume :=
    fun i => (ProbabilityTheory.integrable_gaussianPDFReal 0 1).indicator (hs i)
  have hnn1 : ∀ i : ι, ∀ x : ℝ, 0 ≤ (s i).indicator (ProbabilityTheory.gaussianPDFReal 0 1) x := fun i x => by
    by_cases hx : x ∈ s i
    · rw [Set.indicator_of_mem hx]; exact ProbabilityTheory.gaussianPDFReal_nonneg 0 1 x
    · rw [Set.indicator_of_notMem hx]
  have hint_prod : Integrable (fun z : ι → ℝ => ∏ i : ι, (s i).indicator (ProbabilityTheory.gaussianPDFReal 0 1) (z i)) volume :=
    MeasureTheory.Integrable.fintype_prod (μ := fun _ : ι => (volume : Measure ℝ))
      (f := fun i x => (s i).indicator (ProbabilityTheory.gaussianPDFReal 0 1) x) hint1
  have hofReal_prod : ∀ z : ι → ℝ,
      ∏ i : ι, ENNReal.ofReal ((s i).indicator (ProbabilityTheory.gaussianPDFReal 0 1) (z i)) =
        ENNReal.ofReal (∏ i : ι, (s i).indicator (ProbabilityTheory.gaussianPDFReal 0 1) (z i)) := fun z =>
    (ENNReal.ofReal_prod_of_nonneg (fun i _ => hnn1 i (z i))).symm
  simp_rw [hofReal_prod]
  rw [← ofReal_integral_eq_lintegral_ofReal hint_prod (ae_of_all _ fun z => Finset.prod_nonneg fun i _ => hnn1 i (z i))]
  change ENNReal.ofReal (∫ z, ∏ i : ι, (s i).indicator (ProbabilityTheory.gaussianPDFReal 0 1) (z i)
      ∂(Measure.pi fun _ : ι => volume)) = _
  rw [integral_fintype_prod_eq_prod (f := fun i x => (s i).indicator (ProbabilityTheory.gaussianPDFReal 0 1) x),
    ENNReal.ofReal_prod_of_nonneg (fun i _ => integral_nonneg (hnn1 i))]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [ofReal_integral_eq_lintegral_ofReal (hint1 i) (ae_of_all _ (hnn1 i)),
    ProbabilityTheory.gaussianReal_of_var_ne_zero 0 one_ne_zero, withDensity_apply _ (hs i),
    ← lintegral_indicator (hs i)]
  congr 1; ext x
  by_cases hx : x ∈ s i
  · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx]; rfl
  · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, ENNReal.ofReal_zero]

private lemma map_affine_gaussPi_eq_withDensity {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ}
    (M : Matrix ι (Fin (N + 1)) ℝ) (f : ι → ℝ) (hpd : (M * Mᵀ).PosDef) :
    (gaussPi (N + 1)).map (fun g => M *ᵥ g + f) =
      volume.withDensity (fun H => ENNReal.ofReal (gaussDens (M * Mᵀ) f H)) := by
  set Sig := M * Mᵀ
  set S := CFC.sqrt Sig
  have hSp : S.PosSemidef := (CFC.sqrt_nonneg Sig).posSemidef
  have hST : Sᵀ = S := by have := hSp.isHermitian.eq; rwa [conjTranspose_eq_transpose_of_trivial] at this
  have hSS : S * S = Sig := CFC.sqrt_mul_sqrt_self Sig hpd.posSemidef.nonneg
  have hSpd : S.PosDef := by
    rw [posDef_iff_dotProduct_mulVec]
    refine ⟨hSp.isHermitian, fun w hw => ?_⟩
    have h1 : 0 < w ⬝ᵥ (Sig *ᵥ w) := (posDef_iff_dotProduct_mulVec.1 hpd).2 hw
    have h2 : S *ᵥ w ≠ 0 := fun h0 => by
      have : Sig *ᵥ w = 0 := by rw [← hSS, ← mulVec_mulVec, h0, mulVec_zero]
      rw [this, dotProduct_zero] at h1; exact lt_irrefl 0 h1
    have h3 : 0 ≤ w ⬝ᵥ (S *ᵥ w) := hSp.dotProduct_mulVec_nonneg w
    rcases h3.eq_or_lt with h0 | hlt
    · exfalso
      set r := CFC.sqrt S
      have hrp : r.PosSemidef := (CFC.sqrt_nonneg S).posSemidef
      have hrT : rᵀ = r := by have := hrp.isHermitian.eq; rwa [conjTranspose_eq_transpose_of_trivial] at this
      have hrr : r * r = S := CFC.sqrt_mul_sqrt_self S hSp.nonneg
      have hsq : (r *ᵥ w) ⬝ᵥ (r *ᵥ w) = 0 := by
        have h := dot_mulVec_transpose r w
        rw [hrT, hrr] at h
        rw [h, ← h0]
      have hrw : r *ᵥ w = 0 := by
        ext i
        have := Finset.sum_eq_zero_iff_of_nonneg (fun j _ => mul_self_nonneg ((r *ᵥ w) j)) |>.1 hsq i (Finset.mem_univ i)
        exact mul_self_eq_zero.1 this
      exact h2 (by rw [← hrr, ← mulVec_mulVec, hrw, mulVec_zero])
    · exact hlt
  have hSdet : 0 < S.det := hSpd.det_pos
  have hSu : IsUnit S.det := hSdet.ne'.isUnit
  have hSi : S⁻¹ * S = 1 := nonsing_inv_mul S hSu
  have hSiT : (S⁻¹)ᵀ = S⁻¹ := by rw [transpose_nonsing_inv, hST]
  have hSigi : S⁻¹ * S⁻¹ = Sig⁻¹ := by
    have hSigu : IsUnit Sig.det := hpd.det_pos.ne'.isUnit
    rw [← Matrix.mul_one (S⁻¹ * S⁻¹), ← mul_nonsing_inv Sig hSigu, ← hSS,
      ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc S⁻¹ S⁻¹ S, hSi,
      Matrix.mul_one, hSi, Matrix.one_mul]
  have hdet_eq : S.det ^ 2 = Sig.det := by rw [sq, ← det_mul, hSS]
  have hcM : Continuous (fun g : Fin (N + 1) → ℝ => M *ᵥ g) :=
    continuous_pi fun i => continuous_finsetSum Finset.univ fun j _ => continuous_const.mul (continuous_apply j)
  have hcS : Continuous (fun z : ι → ℝ => S *ᵥ z) :=
    continuous_pi fun i => continuous_finsetSum Finset.univ fun j _ => continuous_const.mul (continuous_apply j)
  have hcadd : Continuous (fun H : ι → ℝ => H + f) := continuous_id.add continuous_const
  have hstep1 : (gaussPi (N + 1)).map (fun g => M *ᵥ g + f) =
      (gaussV (E := ι) 1).map (fun z => S *ᵥ z + f) := by
    change (gaussPi (N + 1)).map ((fun H => H + f) ∘ (fun g => M *ᵥ g)) =
      (gaussV (E := ι) 1).map ((fun H => H + f) ∘ (fun z => S *ᵥ z))
    rw [← Measure.map_map hcadd.measurable hcM.measurable,
      ← Measure.map_map hcadd.measurable hcS.measurable,
      map_lin_gaussPi_eq_of_cov M S (by rw [hST, hSS])]
  rw [hstep1, gaussV_eq_withDensity]
  have hcaff : Continuous (fun z : ι → ℝ => S *ᵥ z + f) := hcadd.comp hcS
  ext s hs
  rw [Measure.map_apply hcaff.measurable hs,
    withDensity_apply _ (hcaff.measurable hs), withDensity_apply _ hs]
  rw [← lintegral_indicator (hcaff.measurable hs), ← lintegral_indicator hs]
  have hmapT : volume.map (fun z : ι → ℝ => S *ᵥ z) = ENNReal.ofReal S.det⁻¹ • (volume : Measure (ι → ℝ)) := by
    ext t ht
    rw [Measure.map_apply hcS.measurable ht, Measure.smul_apply, smul_eq_mul]
    have hpre := Measure.addHaar_preimage_linearMap (μ := (volume : Measure (ι → ℝ))) (f := Matrix.toLin' S)
      (by rw [LinearMap.det_toLin']; exact hSdet.ne') t
    rw [LinearMap.det_toLin', abs_of_pos (inv_pos.2 hSdet)] at hpre
    exact hpre
  have hmapAff : volume.map (fun z : ι → ℝ => S *ᵥ z + f) = ENNReal.ofReal S.det⁻¹ • (volume : Measure (ι → ℝ)) := by
    have hcomp : (fun z : ι → ℝ => S *ᵥ z + f) = (fun H : ι → ℝ => H + f) ∘ (fun z : ι → ℝ => S *ᵥ z) := rfl
    rw [hcomp, ← Measure.map_map hcadd.measurable hcS.measurable, hmapT]
    ext t ht
    rw [Measure.map_apply hcadd.measurable ht, Measure.smul_apply, Measure.smul_apply, smul_eq_mul, smul_eq_mul,
      MeasureTheory.measure_preimage_add_right]
  let g0 : (ι → ℝ) → ENNReal := fun H =>
    s.indicator (fun H => ENNReal.ofReal ((2 * π) ^ (-(Fintype.card ι : ℝ) / 2) *
      Real.exp (-1 / 2 * ((S⁻¹ *ᵥ (H - f)) ⬝ᵥ (S⁻¹ *ᵥ (H - f)))))) H
  have hg0_meas : Measurable g0 := by
    refine Measurable.indicator ?_ hs
    refine Measurable.ennreal_ofReal (Continuous.measurable ?_)
    have hcSinv : Continuous (fun w : ι → ℝ => S⁻¹ *ᵥ w) :=
      continuous_pi fun i => continuous_finsetSum Finset.univ fun j _ =>
        continuous_const.mul (continuous_apply j)
    have hc1 : Continuous (fun H : ι → ℝ => S⁻¹ *ᵥ (H - f)) :=
      hcSinv.comp (continuous_id.sub continuous_const)
    refine continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul ?_))
    exact continuous_finsetSum Finset.univ fun i _ =>
      ((continuous_apply i).comp hc1).mul ((continuous_apply i).comp hc1)
  have hlhs : ∫⁻ z, ((fun z : ι → ℝ => S *ᵥ z + f) ⁻¹' s).indicator
      (fun z => ENNReal.ofReal ((2 * π) ^ (-(Fintype.card ι : ℝ) / 2) * Real.exp (-1 / 2 * (z ⬝ᵥ z)))) z ∂volume =
      ∫⁻ z, g0 (S *ᵥ z + f) ∂volume := by
    congr 1; ext z
    by_cases hz : S *ᵥ z + f ∈ s
    · have hz' : z ∈ (fun z : ι → ℝ => S *ᵥ z + f) ⁻¹' s := hz
      rw [Set.indicator_of_mem hz']
      simp only [g0, Set.indicator_of_mem hz, add_sub_cancel_right, mulVec_mulVec, hSi, one_mulVec]
    · have hz' : z ∉ (fun z : ι → ℝ => S *ᵥ z + f) ⁻¹' s := hz
      rw [Set.indicator_of_notMem hz']
      simp only [g0, Set.indicator_of_notMem hz]
  rw [hlhs, ← lintegral_map hg0_meas hcaff.measurable, hmapAff, lintegral_smul_measure, smul_eq_mul,
    ← lintegral_const_mul _ hg0_meas]
  congr 1; ext H
  by_cases hH : H ∈ s
  · simp only [g0, Set.indicator_of_mem hH, gaussDens]
    rw [← ENNReal.ofReal_mul (inv_nonneg.2 hSdet.le)]
    congr 1
    have hq : (S⁻¹ *ᵥ (H - f)) ⬝ᵥ (S⁻¹ *ᵥ (H - f)) = (H - f) ⬝ᵥ (Sig⁻¹ *ᵥ (H - f)) := by
      have h := dot_mulVec_transpose S⁻¹ (H - f)
      rwa [hSiT, hSigi] at h
    have hdet_rpow : S.det⁻¹ = Sig.det ^ (-(1 : ℝ) / 2) := by
      rw [← hdet_eq, show (-(1 : ℝ) / 2) = -(2 : ℝ)⁻¹ by norm_num, Real.rpow_neg (sq_nonneg _),
        ← Real.rpow_natCast S.det 2, ← Real.rpow_mul hSdet.le]
      norm_num
    rw [hq, hdet_rpow]; ring
  · simp [g0, Set.indicator_of_notMem hH]

private lemma integral_affine_gaussPi {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ}
    (M : Matrix ι (Fin (N + 1)) ℝ) (f : ι → ℝ) (hpd : (M * Mᵀ).PosDef)
    {F : (ι → ℝ) → ℝ} (hF : AEStronglyMeasurable F (volume.withDensity (fun H => ENNReal.ofReal (gaussDens (M * Mᵀ) f H)))) :
    ∫ g, F (M *ᵥ g + f) ∂(gaussPi (N + 1)) = ∫ H, gaussDens (M * Mᵀ) f H * F H ∂volume := by
  have hcM : Continuous (fun g : Fin (N + 1) → ℝ => M *ᵥ g) :=
    continuous_pi fun i => continuous_finsetSum Finset.univ fun j _ => continuous_const.mul (continuous_apply j)
  have hc : Continuous (fun g : Fin (N + 1) → ℝ => M *ᵥ g + f) := hcM.add continuous_const
  have h1 := MeasureTheory.integral_map hc.aemeasurable
    (show AEStronglyMeasurable F ((gaussPi (N + 1)).map (fun g => M *ᵥ g + f)) by
      rwa [map_affine_gaussPi_eq_withDensity M f hpd])
  rw [← h1, map_affine_gaussPi_eq_withDensity M f hpd,
    integral_withDensity_eq_integral_toReal_smul (continuous_gaussDens (M * Mᵀ) f).measurable.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ae_of_all _ fun H => ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (gaussDens_nonneg hpd f H), smul_eq_mul]

private lemma gaussDens_envelope {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ}
    (A B : Matrix ι (Fin (N + 1)) ℝ) (f : ι → ℝ)
    {t₀ t₁ : ℝ} (ht₀ : 0 ≤ t₀) (ht₁ : t₁ ≤ 1) (ht : t₀ ≤ t₁)
    (hpd : ∀ t ∈ Set.Icc t₀ t₁, ((√t • A + √(1 - t) • B) * (√t • A + √(1 - t) • B)ᵀ).PosDef) :
    ∃ C0 > 0, ∃ c0 > 0, ∀ t ∈ Set.Icc t₀ t₁, ∀ H : ι → ℝ,
      gaussDens ((√t • A + √(1 - t) • B) * (√t • A + √(1 - t) • B)ᵀ) f H ≤
        C0 * Real.exp (-c0 * ∑ x : ι, (H x - f x) ^ 2) := by
  let Sigt : ℝ → Matrix ι ι ℝ := fun t => (√t • A + √(1 - t) • B) * (√t • A + √(1 - t) • B)ᵀ
  have hSigt_cont : Continuous Sigt := by
    have hc1 : Continuous (fun t : ℝ => √t • A + √(1 - t) • B) := by
      refine continuous_pi fun i => continuous_pi fun j => ?_
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      exact (Real.continuous_sqrt.mul continuous_const).add
        ((Real.continuous_sqrt.comp (continuous_const.sub continuous_id)).mul continuous_const)
    refine continuous_pi fun i => continuous_pi fun j => ?_
    simp only [Sigt, Matrix.mul_apply, transpose_apply]
    exact continuous_finsetSum Finset.univ fun r _ =>
      ((continuous_apply r |>.comp (continuous_apply i |>.comp hc1)).mul
        (continuous_apply r |>.comp (continuous_apply j |>.comp hc1)))
  have hdet_cont : Continuous (fun t => (Sigt t).det) := continuous_id.matrix_det.comp hSigt_cont
  have hne_I : (Set.Icc t₀ t₁).Nonempty := ⟨t₀, le_rfl, ht⟩
  obtain ⟨tm, htm, hmin_det⟩ := isCompact_Icc.exists_isMinOn hne_I hdet_cont.continuousOn
  set d0 := (Sigt tm).det
  have hd0 : 0 < d0 := (hpd tm htm).det_pos
  set Λ0 : ℝ := 1 + ∑ i : ι, ∑ j : ι, (∑ r : Fin (N + 1), (|A i r| + |B i r|) * (|A j r| + |B j r|))
  have hΛ0 : 0 < Λ0 := by
    have : 0 ≤ ∑ i : ι, ∑ j : ι, (∑ r : Fin (N + 1), (|A i r| + |B i r|) * (|A j r| + |B j r|)) :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity
    linarith
  have hSig_le : ∀ t ∈ Set.Icc t₀ t₁, ∀ w : ι → ℝ, w ⬝ᵥ (Sigt t *ᵥ w) ≤ Λ0 * (w ⬝ᵥ w) := fun t htI w => by
    have hst1 : |√t| ≤ 1 := by rw [abs_of_nonneg (Real.sqrt_nonneg _)]; exact Real.sqrt_le_one.2 (htI.2.trans ht₁)
    have hst2 : |√(1 - t)| ≤ 1 := by
      rw [abs_of_nonneg (Real.sqrt_nonneg _)]; exact Real.sqrt_le_one.2 (by linarith [ht₀, htI.1])
    have hent : ∀ i j, |(Sigt t) i j| ≤ ∑ r : Fin (N + 1), (|A i r| + |B i r|) * (|A j r| + |B j r|) := fun i j => by
      simp only [Sigt, Matrix.mul_apply, transpose_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun r _ => ?_)
      rw [abs_mul]
      have h1 : |√t * A i r + √(1 - t) * B i r| ≤ |A i r| + |B i r| := by
        calc |√t * A i r + √(1 - t) * B i r| ≤ |√t * A i r| + |√(1 - t) * B i r| := abs_add_le _ _
          _ = |√t| * |A i r| + |√(1 - t)| * |B i r| := by rw [abs_mul, abs_mul]
          _ ≤ 1 * |A i r| + 1 * |B i r| := by gcongr
          _ = |A i r| + |B i r| := by ring
      have h2 : |√t * A j r + √(1 - t) * B j r| ≤ |A j r| + |B j r| := by
        calc |√t * A j r + √(1 - t) * B j r| ≤ |√t * A j r| + |√(1 - t) * B j r| := abs_add_le _ _
          _ = |√t| * |A j r| + |√(1 - t)| * |B j r| := by rw [abs_mul, abs_mul]
          _ ≤ 1 * |A j r| + 1 * |B j r| := by gcongr
          _ = |A j r| + |B j r| := by ring
      exact mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
    have hcs : ∀ i j, |w i| * |w j| ≤ (w i ^ 2 + w j ^ 2) / 2 := fun i j => by
      nlinarith [sq_nonneg (|w i| - |w j|), sq_abs (w i), sq_abs (w j)]
    have hsum : w ⬝ᵥ (Sigt t *ᵥ w) ≤ ∑ i : ι, ∑ j : ι, |(Sigt t) i j| * (w ⬝ᵥ w) := by
      simp only [dotProduct, mulVec, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
      have hw : w i * ((Sigt t) i j * w j) ≤ |(Sigt t) i j| * (|w i| * |w j|) := by
        calc w i * ((Sigt t) i j * w j) ≤ |w i * ((Sigt t) i j * w j)| := le_abs_self _
          _ = |(Sigt t) i j| * (|w i| * |w j|) := by rw [abs_mul, abs_mul]; ring
      have hww : |w i| * |w j| ≤ ∑ x : ι, w x * w x := by
        have hi : w i ^ 2 ≤ ∑ x : ι, w x * w x := by
          rw [sq]; exact Finset.single_le_sum (fun x _ => mul_self_nonneg (w x)) (Finset.mem_univ i)
        have hj : w j ^ 2 ≤ ∑ x : ι, w x * w x := by
          rw [sq]; exact Finset.single_le_sum (fun x _ => mul_self_nonneg (w x)) (Finset.mem_univ j)
        linarith [hcs i j]
      rw [← Finset.mul_sum]
      exact hw.trans (mul_le_mul_of_nonneg_left hww (abs_nonneg _))
    have hfac : ∑ i : ι, ∑ j : ι, |(Sigt t) i j| * (w ⬝ᵥ w) = (∑ i : ι, ∑ j : ι, |(Sigt t) i j|) * (w ⬝ᵥ w) := by
      simp_rw [← Finset.sum_mul]
    calc w ⬝ᵥ (Sigt t *ᵥ w) ≤ (∑ i : ι, ∑ j : ι, |(Sigt t) i j|) * (w ⬝ᵥ w) := hfac ▸ hsum
      _ ≤ Λ0 * (w ⬝ᵥ w) := by
          refine mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun _ _ => mul_self_nonneg _)
          have h1 : ∑ i : ι, ∑ j : ι, |(Sigt t) i j| ≤
              ∑ i : ι, ∑ j : ι, ∑ r : Fin (N + 1), (|A i r| + |B i r|) * (|A j r| + |B j r|) :=
            Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hent i j
          linarith
  have hSiginv_ge : ∀ t ∈ Set.Icc t₀ t₁, ∀ v : ι → ℝ, Λ0⁻¹ * (v ⬝ᵥ v) ≤ v ⬝ᵥ ((Sigt t)⁻¹ *ᵥ v) := fun t htI v => by
    set S := CFC.sqrt (Sigt t)
    have hSp : S.PosSemidef := (CFC.sqrt_nonneg _).posSemidef
    have hST : Sᵀ = S := by have := hSp.isHermitian.eq; rwa [conjTranspose_eq_transpose_of_trivial] at this
    have hSS : S * S = Sigt t := CFC.sqrt_mul_sqrt_self _ (hpd t htI).posSemidef.nonneg
    have hSigu : IsUnit (Sigt t).det := (hpd t htI).det_pos.ne'.isUnit
    set u := (Sigt t)⁻¹ *ᵥ v
    have hSu_v : S *ᵥ (S *ᵥ u) = v := by rw [mulVec_mulVec, hSS, mulVec_mulVec, mul_nonsing_inv _ hSigu, one_mulVec]
    have h1 : v ⬝ᵥ v = (S *ᵥ u) ⬝ᵥ (Sigt t *ᵥ (S *ᵥ u)) := by
      have h := dot_mulVec_transpose S (S *ᵥ u)
      rwa [hST, hSS, hSu_v] at h
    have h2 : (S *ᵥ u) ⬝ᵥ (S *ᵥ u) = v ⬝ᵥ u := by
      have h := dot_mulVec_transpose S u
      rw [hST, hSS] at h
      rw [h, mulVec_mulVec, mul_nonsing_inv _ hSigu, one_mulVec, dotProduct_comm]
    have h3 := hSig_le t htI (S *ᵥ u)
    rw [← h1, h2] at h3
    rw [inv_mul_le_iff₀ hΛ0]
    exact h3
  refine ⟨(2 * π) ^ (-(Fintype.card ι : ℝ) / 2) * d0 ^ (-(1 : ℝ) / 2), by positivity, (2 * Λ0)⁻¹, by positivity,
    fun t htI H => ?_⟩
  unfold gaussDens
  have hdet_ge : d0 ≤ (Sigt t).det := isMinOn_iff.1 hmin_det t htI
  have hdet_rpow : (Sigt t).det ^ (-(1 : ℝ) / 2) ≤ d0 ^ (-(1 : ℝ) / 2) := by
    rw [show (-(1 : ℝ) / 2) = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg (hpd t htI).det_pos.le,
      Real.rpow_neg hd0.le]
    exact inv_anti₀ (Real.rpow_pos_of_pos hd0 _) (Real.rpow_le_rpow hd0.le hdet_ge (by norm_num))
  have hexp : Real.exp (-1 / 2 * ((H - f) ⬝ᵥ ((Sigt t)⁻¹ *ᵥ (H - f)))) ≤
      Real.exp (-(2 * Λ0)⁻¹ * ∑ x : ι, (H x - f x) ^ 2) := by
    apply Real.exp_le_exp.2
    have hq := hSiginv_ge t htI (H - f)
    have hsq : (H - f) ⬝ᵥ (H - f) = ∑ x : ι, (H x - f x) ^ 2 := by simp [dotProduct, sq]
    rw [hsq] at hq
    have hinv : (2 * Λ0)⁻¹ = 1 / 2 * Λ0⁻¹ := by field_simp [hΛ0.ne']
    rw [hinv]
    linarith
  have hc1 : 0 ≤ (2 * π) ^ (-(Fintype.card ι : ℝ) / 2) := by positivity
  exact mul_le_mul (mul_le_mul_of_nonneg_left hdet_rpow hc1) hexp (Real.exp_nonneg _) (by positivity)

/-- Insert value `u` at coordinate `x₂` into a vector on `{x // x ≠ x₂}`. -/
private def ins {ι : Type*} [DecidableEq ι] (x₂ : ι) (y : {x : ι // x ≠ x₂} → ℝ) (u : ℝ) : ι → ℝ :=
  fun x => if h : x = x₂ then u else y ⟨x, h⟩

private lemma integral_split_coord {ι : Type*} [Fintype ι] [DecidableEq ι] (x₂ : ι)
    {F : (ι → ℝ) → ℝ} (hF : Integrable F volume) :
    ∫ H : ι → ℝ, F H ∂volume =
      ∫ y : {x : ι // x ≠ x₂} → ℝ, ∫ u : ℝ, F (ins x₂ y u) ∂volume ∂volume := by
  let p : ι → Prop := fun x => x ≠ x₂
  have hmp1 := MeasureTheory.measurePreserving_piEquivPiSubtypeProd (fun _ : ι => (volume : Measure ℝ)) p
  let _ : Unique {x : ι // ¬ p x} := ⟨⟨⟨x₂, not_not.2 rfl⟩⟩, fun ⟨x, hx⟩ => Subtype.ext (not_not.1 hx)⟩
  let e2 : ({x : ι // ¬ p x} → ℝ) ≃ᵐ ℝ := MeasurableEquiv.piUnique (fun _ : {x : ι // ¬ p x} => ℝ)
  have hmp2 : MeasurePreserving e2 (Measure.pi fun _ : {x : ι // ¬ p x} => (volume : Measure ℝ)) volume :=
    MeasureTheory.measurePreserving_piUnique (fun _ : {x : ι // ¬ p x} => (volume : Measure ℝ))
  let e : (ι → ℝ) ≃ᵐ ({x : ι // x ≠ x₂} → ℝ) × ℝ :=
    (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => ℝ) p).trans (MeasurableEquiv.prodCongr (MeasurableEquiv.refl _) e2)
  have hmp : MeasurePreserving e (volume : Measure (ι → ℝ)) (volume.prod volume) :=
    (MeasurePreserving.prod (MeasurePreserving.id _) hmp2).comp hmp1
  have he_symm : ∀ (yu : ({x : ι // x ≠ x₂} → ℝ) × ℝ), e.symm yu = ins x₂ yu.1 yu.2 := fun ⟨y, u⟩ => by
    ext x
    by_cases hx : x = x₂
    · subst hx
      change (if h : x ≠ x then y ⟨x, h⟩ else u) = ins x y u x
      simp [ins]
    · change (if h : x ≠ x₂ then y ⟨x, h⟩ else u) = ins x₂ y u x
      simp [ins, hx]
  have hF' : Integrable (fun yu : ({x : ι // x ≠ x₂} → ℝ) × ℝ => F (ins x₂ yu.1 yu.2)) (volume.prod volume) := by
    have h := (hmp.symm.integrable_comp_emb e.symm.measurableEmbedding).2 hF
    simpa only [Function.comp_def, he_symm] using h
  have h1 : ∫ H : ι → ℝ, F H ∂volume = ∫ yu : ({x : ι // x ≠ x₂} → ℝ) × ℝ, F (ins x₂ yu.1 yu.2) ∂(volume.prod volume) := by
    have h2 := MeasureTheory.integral_map hmp.measurable.aemeasurable
      (by rw [hmp.map_eq]; exact hF'.aestronglyMeasurable)
    rw [hmp.map_eq] at h2
    rw [h2]
    congr 1; ext H
    rw [← he_symm, e.symm_apply_apply]
  rw [h1, MeasureTheory.integral_prod _ hF']

end CrossingProof

private lemma volume_tieHyperplanes_zero {α : Type*} [Fintype α] [DecidableEq α] :
    (volume : Measure (α → ℝ)) {y : α → ℝ | ∃ a b : α, a ≠ b ∧ y a = y b} = 0 := by
  have hsub : {y : α → ℝ | ∃ a b : α, a ≠ b ∧ y a = y b} =
      ⋃ a : α, ⋃ b ∈ (Finset.univ.erase a : Finset α), {y : α → ℝ | y a = y b} := by
    ext y; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_erase, Finset.mem_univ, and_true, exists_prop]
    exact ⟨fun ⟨a, b, hab, heq⟩ => ⟨a, b, hab.symm, heq⟩, fun ⟨a, b, hba, heq⟩ => ⟨a, b, hba.symm, heq⟩⟩
  rw [hsub]
  refine measure_iUnion_null fun a => measure_iUnion_null fun b => measure_iUnion_null fun hb => ?_
  have hab : a ≠ b := (Finset.mem_erase.1 hb).1.symm
  let S : Submodule ℝ (α → ℝ) := LinearMap.ker (LinearMap.proj (R := ℝ) (φ := fun _ : α => ℝ) a -
    LinearMap.proj (R := ℝ) (φ := fun _ : α => ℝ) b)
  have hS_eq : (S : Set (α → ℝ)) = {y : α → ℝ | y a = y b} := by
    ext y; simp [S, sub_eq_zero]
  have hS_ne : S ≠ ⊤ := fun htop => by
    have hmem : (Pi.single a (1 : ℝ) : α → ℝ) ∈ S := by rw [htop]; trivial
    rw [SetLike.mem_coe.symm, hS_eq] at hmem
    simp [Pi.single_apply, hab] at hmem
  rw [← hS_eq]
  exact Measure.addHaar_submodule volume S hS_ne

private lemma integrable_exp_neg_sq_pi {α : Type*} [Fintype α] [DecidableEq α] {c0 : ℝ} (hc0 : 0 < c0)
    (f : α → ℝ) :
    Integrable (fun y : α → ℝ => Real.exp (-c0 * ∑ x : α, (y x - f x) ^ 2)) volume := by
  have hprod : (fun y : α → ℝ => Real.exp (-c0 * ∑ x : α, (y x - f x) ^ 2)) =
      fun y => ∏ x : α, Real.exp (-c0 * (y x - f x) ^ 2) := by
    ext y; rw [Finset.mul_sum, Real.exp_sum]
  rw [hprod]
  exact MeasureTheory.Integrable.fintype_prod (μ := fun _ : α => (volume : Measure ℝ))
    (f := fun x u => Real.exp (-c0 * (u - f x) ^ 2)) fun x =>
      (integrable_exp_neg_mul_sq hc0).comp_sub_right (f x)

private lemma integrable_exp_neg_abs : Integrable (fun v : ℝ => Real.exp (-|v|)) volume := by
  have h1 : IntegrableOn (fun v : ℝ => Real.exp (-v)) (Set.Ici 0) volume :=
    (integrableOn_exp_neg_Ioi 0).congr_set_ae Ioi_ae_eq_Ici.symm
  have h2 : IntegrableOn (fun v : ℝ => Real.exp v) (Set.Iic 0) volume := by
    have hneg : IntegrableOn (fun x : ℝ => Real.exp (- -x)) ((fun x : ℝ => -x) ⁻¹' Set.Ioi 0) volume :=
      (integrableOn_exp_neg_Ioi 0).comp_neg
    have hset : (fun x : ℝ => -x) ⁻¹' Set.Ioi (0 : ℝ) = Set.Iio 0 := by ext x; simp
    rw [hset] at hneg
    exact (hneg.congr_fun (fun x _ => by simp) measurableSet_Iio).congr_set_ae Iio_ae_eq_Iic.symm
  rw [← integrableOn_univ, ← Set.Iic_union_Ici (a := (0 : ℝ))]
  refine (h2.congr_fun (fun v hv => by rw [abs_of_nonpos hv, neg_neg]) measurableSet_Iic).union
    (h1.congr_fun (fun v hv => by rw [abs_of_nonneg hv]) measurableSet_Ici)

private lemma integral_logistic_deriv :
    ∫ v : ℝ, Real.exp (-v) / (1 + Real.exp (-v)) ^ 2 ∂volume = 1 := by
  let F : ℝ → ℝ := fun v => (1 + Real.exp (-v))⁻¹
  have hderiv : ∀ v : ℝ, HasDerivAt F (Real.exp (-v) / (1 + Real.exp (-v)) ^ 2) v := fun v => by
    have h1 : HasDerivAt (fun x : ℝ => 1 + Real.exp (-x)) (-Real.exp (-v)) v := by
      simpa using (Real.hasDerivAt_exp (-v)).comp v (hasDerivAt_neg v) |>.const_add 1
    have hne : 1 + Real.exp (-v) ≠ 0 := by positivity
    convert h1.inv hne using 1
    ring
  have hbot : Tendsto F atBot (𝓝 0) := by
    have h1 : Tendsto (fun v : ℝ => Real.exp (-v)) atBot atTop :=
      Real.tendsto_exp_atTop.comp tendsto_neg_atBot_atTop
    have h2 : Tendsto (fun v : ℝ => 1 + Real.exp (-v)) atBot atTop :=
      Filter.tendsto_atTop_add_const_left _ 1 h1
    exact tendsto_inv_atTop_zero.comp h2
  have htop : Tendsto F atTop (𝓝 1) := by
    have h1 : Tendsto (fun v : ℝ => Real.exp (-v)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
    have h2 : Tendsto (fun v : ℝ => 1 + Real.exp (-v)) atTop (𝓝 1) := by
      simpa using h1.const_add 1
    simpa using h2.inv₀ one_ne_zero
  have hcont : Continuous (fun v : ℝ => Real.exp (-v) / (1 + Real.exp (-v)) ^ 2) :=
    (Real.continuous_exp.comp continuous_neg).div
      ((continuous_const.add (Real.continuous_exp.comp continuous_neg)).pow 2) (fun _ => by positivity)
  have hint : Integrable (fun v : ℝ => Real.exp (-v) / (1 + Real.exp (-v)) ^ 2) volume := by
    refine integrable_exp_neg_abs.mono' hcont.aestronglyMeasurable (ae_of_all _ fun v => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have he : 0 < Real.exp (-v) := Real.exp_pos _
    by_cases hv : 0 ≤ v
    · rw [abs_of_nonneg hv]
      have h1 : (1 : ℝ) ≤ (1 + Real.exp (-v)) ^ 2 := by nlinarith
      exact div_le_self he.le h1
    · rw [abs_of_neg (lt_of_not_ge hv), neg_neg]
      have h1 : Real.exp (-v) ^ 2 ≤ (1 + Real.exp (-v)) ^ 2 := by nlinarith
      calc Real.exp (-v) / (1 + Real.exp (-v)) ^ 2 ≤ Real.exp (-v) / Real.exp (-v) ^ 2 :=
            div_le_div_of_nonneg_left he.le (by positivity) h1
        _ = Real.exp v := by rw [sq, div_mul_eq_div_div, div_self he.ne', one_div, ← Real.exp_neg, neg_neg]
  simpa using MeasureTheory.integral_of_hasDerivAt_of_tendsto hderiv hint hbot htop

/-- Key uniform bound for `m = 1`: `w(x₁) w(x₂) ≤ exp(-|β(H(x₂) − H(x₁))|)` for any `x₁, x₂` and `β > 0`. -/
private lemma wt_pair_le_exp {β : ℝ} (hβ : 0 < β) (H : IL × IR → ℝ) (x₁ x₂ : IL × IR) :
    wt β 1 H x₁ * wt β 1 H x₂ ≤ Real.exp (-|β * (H x₂ - H x₁)|) := by
  have h1 : ∀ R L, β * H (L, R) ≤ lz β H R := fun R L => by
    rw [lz, ← Real.log_exp (β * H (L, R))]
    exact Real.log_le_log (Real.exp_pos _) (Finset.single_le_sum (fun _ _ => (Real.exp_pos _).le) (Finset.mem_univ L))
  have h2 : ∀ R, -lz β H R ≤ lo β 1 H := fun R => by
    rw [lo, ← Real.log_exp (-lz β H R)]
    refine Real.log_le_log (Real.exp_pos _) ?_
    simpa using Finset.single_le_sum (f := fun R' => Real.exp (-(1 : ℝ) * lz β H R'))
      (fun _ _ => (Real.exp_pos _).le) (Finset.mem_univ R)
  have hpw_le1 : ∀ R, pw β 1 H R ≤ 1 := fun R => by
    rw [pw, Real.exp_le_one_iff]; linarith [h2 R]
  have hom_le1 : ∀ R L, om β H R L ≤ 1 := fun R L => by
    rw [om, Real.exp_le_one_iff]; linarith [h1 R L]
  have hprod1 : pw β 1 H x₁.2 * om β H x₂.2 x₂.1 ≤ Real.exp (β * (H x₂ - H x₁)) := by
    rw [pw, om, ← Real.exp_add]
    apply Real.exp_le_exp.2
    have := h2 x₂.2; have := h1 x₁.2 x₁.1
    linarith
  have hprod2 : pw β 1 H x₂.2 * om β H x₁.2 x₁.1 ≤ Real.exp (β * (H x₁ - H x₂)) := by
    rw [pw, om, ← Real.exp_add]
    apply Real.exp_le_exp.2
    have := h2 x₁.2; have := h1 x₂.2 x₂.1
    linarith
  have hwt_eq : wt β 1 H x₁ * wt β 1 H x₂ =
      (pw β 1 H x₁.2 * om β H x₂.2 x₂.1) * (pw β 1 H x₂.2 * om β H x₁.2 x₁.1) := by
    simp only [wt]; ring
  rw [hwt_eq]
  have hp1 : 0 ≤ pw β 1 H x₁.2 * om β H x₂.2 x₂.1 := mul_nonneg (pw_pos _ _ _ _).le (om_pos _ _ _ _).le
  have hp2 : 0 ≤ pw β 1 H x₂.2 * om β H x₁.2 x₁.1 := mul_nonneg (pw_pos _ _ _ _).le (om_pos _ _ _ _).le
  have hle1 : pw β 1 H x₁.2 * om β H x₂.2 x₂.1 ≤ 1 := mul_le_one₀ (hpw_le1 _) (om_pos _ _ _ _).le (hom_le1 _ _)
  have hle2 : pw β 1 H x₂.2 * om β H x₁.2 x₁.1 ≤ 1 := mul_le_one₀ (hpw_le1 _) (om_pos _ _ _ _).le (hom_le1 _ _)
  by_cases hsign : 0 ≤ β * (H x₂ - H x₁)
  · rw [abs_of_nonneg hsign]
    have : -(β * (H x₂ - H x₁)) = β * (H x₁ - H x₂) := by ring
    rw [this]
    exact (mul_le_of_le_one_left hp2 hle1).trans hprod2
  · rw [abs_of_neg (lt_of_not_ge hsign), neg_neg]
    exact (mul_le_of_le_one_right hp1 hle2).trans hprod1

/-- The open set of `H_{-x₂}` where `(x₁, x₂)` is the unique top-two competing pair when `H(x₂) = H(x₁)`. -/
private def tieSet (x₁ x₂ : IL × IR) (hx : x₁ ≠ x₂) : Set ({x : IL × IR // x ≠ x₂} → ℝ) :=
  {y | (∀ L, (hL : L ≠ x₁.1) → ∀ hne : (L, x₁.2) ≠ x₂, y ⟨(L, x₁.2), hne⟩ < y ⟨x₁, hx⟩) ∧
       (∀ L, (hL : L ≠ x₂.1) → y ⟨(L, x₂.2), fun h => hL (congrArg Prod.fst h)⟩ < y ⟨x₁, hx⟩) ∧
       (∀ R, (hR1 : R ≠ x₁.2) → (hR2 : R ≠ x₂.2) →
         ∃ L, y ⟨x₁, hx⟩ < y ⟨(L, R), fun h => hR2 (congrArg Prod.snd h)⟩)}

private lemma isOpen_tieSet (x₁ x₂ : IL × IR) (hx : x₁ ≠ x₂) : IsOpen (tieSet x₁ x₂ hx) := by
  have h1 : IsOpen {y : {x : IL × IR // x ≠ x₂} → ℝ |
      ∀ L, (hL : L ≠ x₁.1) → ∀ hne : (L, x₁.2) ≠ x₂, y ⟨(L, x₁.2), hne⟩ < y ⟨x₁, hx⟩} := by
    have heq : {y : {x : IL × IR // x ≠ x₂} → ℝ |
        ∀ L, (hL : L ≠ x₁.1) → ∀ hne : (L, x₁.2) ≠ x₂, y ⟨(L, x₁.2), hne⟩ < y ⟨x₁, hx⟩} =
        ⋂ L : IL, ⋂ (_ : L ≠ x₁.1), ⋂ (hne : (L, x₁.2) ≠ x₂),
          {y : {x : IL × IR // x ≠ x₂} → ℝ | y ⟨(L, x₁.2), hne⟩ < y ⟨x₁, hx⟩} := by ext y; simp
    rw [heq]
    exact isOpen_iInter_of_finite fun L => isOpen_iInter_of_finite fun _ => isOpen_iInter_of_finite fun _ =>
      isOpen_lt (continuous_apply _) (continuous_apply _)
  have h2 : IsOpen {y : {x : IL × IR // x ≠ x₂} → ℝ |
      ∀ L, (hL : L ≠ x₂.1) → y ⟨(L, x₂.2), fun h => hL (congrArg Prod.fst h)⟩ < y ⟨x₁, hx⟩} := by
    have heq : {y : {x : IL × IR // x ≠ x₂} → ℝ |
        ∀ L, (hL : L ≠ x₂.1) → y ⟨(L, x₂.2), fun h => hL (congrArg Prod.fst h)⟩ < y ⟨x₁, hx⟩} =
        ⋂ L : IL, ⋂ (hL : L ≠ x₂.1),
          {y : {x : IL × IR // x ≠ x₂} → ℝ | y ⟨(L, x₂.2), fun h => hL (congrArg Prod.fst h)⟩ < y ⟨x₁, hx⟩} := by
      ext y; simp
    rw [heq]
    exact isOpen_iInter_of_finite fun L => isOpen_iInter_of_finite fun _ =>
      isOpen_lt (continuous_apply _) (continuous_apply _)
  have h3 : IsOpen {y : {x : IL × IR // x ≠ x₂} → ℝ |
      ∀ R, (hR1 : R ≠ x₁.2) → (hR2 : R ≠ x₂.2) →
        ∃ L, y ⟨x₁, hx⟩ < y ⟨(L, R), fun h => hR2 (congrArg Prod.snd h)⟩} := by
    have heq : {y : {x : IL × IR // x ≠ x₂} → ℝ |
        ∀ R, (hR1 : R ≠ x₁.2) → (hR2 : R ≠ x₂.2) →
          ∃ L, y ⟨x₁, hx⟩ < y ⟨(L, R), fun h => hR2 (congrArg Prod.snd h)⟩} =
        ⋂ R : IR, ⋂ (hR1 : R ≠ x₁.2), ⋂ (hR2 : R ≠ x₂.2),
          ⋃ L : IL, {y : {x : IL × IR // x ≠ x₂} → ℝ | y ⟨x₁, hx⟩ < y ⟨(L, R), fun h => hR2 (congrArg Prod.snd h)⟩} := by
      ext y; simp
    rw [heq]
    exact isOpen_iInter_of_finite fun R => isOpen_iInter_of_finite fun _ => isOpen_iInter_of_finite fun _ =>
      isOpen_iUnion fun L => isOpen_lt (continuous_apply _) (continuous_apply _)
  exact h1.inter (h2.inter h3)

/-- The surface integral `∫_{tieSet x₁ x₂} p(H_{x₂ ← H(x₁)}) dH_{-x₂}` for an ordered pair `x₁ ≠ x₂`. -/
private noncomputable def crossingPair (Sig : Matrix (IL × IR) (IL × IR) ℝ) (f : IL × IR → ℝ)
    (x₁ x₂ : IL × IR) (hx : x₁ ≠ x₂) : ℝ :=
  ∫ y : {x : IL × IR // x ≠ x₂} → ℝ,
    (tieSet x₁ x₂ hx).indicator (fun y => gaussDens Sig f (ins x₂ y (y ⟨x₁, hx⟩))) y ∂volume

/-- The explicit limit `J(t)` of `prop:crossing`. -/
private noncomputable def crossingJ (P : IL × IR → IL × IR → ℝ)
    (A B : Matrix (IL × IR) (Fin (N + 1)) ℝ) (f : IL × IR → ℝ) (t : ℝ) : ℝ :=
  ∑ x₁ : IL × IR, ∑ x₂ : IL × IR,
    if h : x₁.2 ≠ x₂.2 then
      P x₁ x₂ * crossingPair ((√t • A + √(1 - t) • B) * (√t • A + √(1 - t) • B)ᵀ) f x₁ x₂
        (fun he => h (congrArg Prod.snd he))
    else 0

/-- Pointwise limit as `β → +∞` of `w(x₁) w(x₂)` at `H = ins x₂ y (y x₁ + v / β)`. -/
private lemma tendsto_wt_pair {x₁ x₂ : IL × IR} (hRne : x₁.2 ≠ x₂.2)
    {y : {x : IL × IR // x ≠ x₂} → ℝ}
    (hnotie : ∀ a b : {x : IL × IR // x ≠ x₂}, a ≠ b → y a ≠ y b) (v : ℝ) :
    let hx : x₁ ≠ x₂ := fun he => hRne (congrArg Prod.snd he)
    Tendsto (fun β : ℝ => wt β 1 (ins x₂ y (y ⟨x₁, hx⟩ + v / β)) x₁ *
        wt β 1 (ins x₂ y (y ⟨x₁, hx⟩ + v / β)) x₂)
      atTop (𝓝 ((tieSet x₁ x₂ hx).indicator (fun _ => Real.exp (-v) / (1 + Real.exp (-v)) ^ 2) y)) := by
  intro hx
  set y1 := y ⟨x₁, hx⟩
  let Hβ : ℝ → IL × IR → ℝ := fun β => ins x₂ y (y1 + v / β)
  have hH1 : ∀ β, Hβ β x₁ = y1 := fun β => by simp only [Hβ, ins, dif_neg hx]; rfl
  have hH2 : ∀ β, Hβ β x₂ = y1 + v / β := fun β => by simp [Hβ, ins]
  by_cases hy : y ∈ tieSet x₁ x₂ hx
  · rw [Set.indicator_of_mem hy]
    obtain ⟨hL1, hL2, hRo⟩ := hy
    -- (a) `lz β (Hβ β) x₁.2 - β * y1 → 0`
    have hlz1 : Tendsto (fun β => lz β (Hβ β) x₁.2 - β * y1) atTop (𝓝 0) := by
      have heq : ∀ β, lz β (Hβ β) x₁.2 - β * y1 =
          Real.log (1 + ∑ L ∈ Finset.univ.erase x₁.1, Real.exp (β * (Hβ β (L, x₁.2) - y1))) := fun β => by
        rw [lz, ← Real.log_exp (β * y1), ← Real.log_div (zsum_pos β (Hβ β) x₁.2).ne' (Real.exp_pos _).ne']
        congr 1
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x₁.1), add_div, Finset.sum_div, hH1,
          div_self (Real.exp_pos _).ne']
        congr 1; refine Finset.sum_congr rfl fun L _ => by rw [← Real.exp_sub, mul_sub]
      simp_rw [heq]
      have hsum0 : Tendsto (fun β => ∑ L ∈ Finset.univ.erase x₁.1, Real.exp (β * (Hβ β (L, x₁.2) - y1)))
          atTop (𝓝 0) := by
        have h := tendsto_finsetSum (Finset.univ.erase x₁.1) (f := fun L β => Real.exp (β * (Hβ β (L, x₁.2) - y1)))
          (a := fun _ => (0 : ℝ)) fun L hL => by
            have hLne : L ≠ x₁.1 := (Finset.mem_erase.1 hL).1
            have hne2 : (L, x₁.2) ≠ x₂ := fun h => hRne (by rw [← h])
            have hlt : y ⟨(L, x₁.2), hne2⟩ - y1 < 0 := sub_neg.2 (hL1 L hLne hne2)
            have hH : ∀ β, Hβ β (L, x₁.2) = y ⟨(L, x₁.2), hne2⟩ := fun β => by simp only [Hβ, ins, dif_neg hne2]
            simp_rw [hH]
            exact Real.tendsto_exp_atBot.comp (Filter.Tendsto.atTop_mul_const_of_neg hlt tendsto_id)
        simpa only [Finset.sum_const_zero] using h
      have h1add : Tendsto (fun β => 1 + ∑ L ∈ Finset.univ.erase x₁.1, Real.exp (β * (Hβ β (L, x₁.2) - y1)))
          atTop (𝓝 1) := by simpa only [add_zero] using hsum0.const_add 1
      simpa only [Function.comp_def, Real.log_one] using (Real.continuousAt_log one_ne_zero).tendsto.comp h1add
    -- (b) `lz β (Hβ β) x₂.2 - β * y1 → v`
    have hlz2 : Tendsto (fun β => lz β (Hβ β) x₂.2 - β * y1) atTop (𝓝 v) := by
      have heq : ∀ᶠ β : ℝ in atTop, lz β (Hβ β) x₂.2 - β * y1 =
          Real.log (Real.exp v + ∑ L ∈ Finset.univ.erase x₂.1, Real.exp (β * (Hβ β (L, x₂.2) - y1))) := by
        filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with β hβ
        rw [lz, ← Real.log_exp (β * y1), ← Real.log_div (zsum_pos β (Hβ β) x₂.2).ne' (Real.exp_pos _).ne']
        congr 1
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x₂.1), add_div, Finset.sum_div, hH2,
          ← Real.exp_sub, mul_add, mul_div_cancel₀ v hβ.ne', add_sub_cancel_left]
        congr 1; refine Finset.sum_congr rfl fun L _ => by rw [← Real.exp_sub, mul_sub]
      refine Filter.Tendsto.congr' (heq.mono fun _ h => h.symm) ?_
      have hsum0 : Tendsto (fun β => ∑ L ∈ Finset.univ.erase x₂.1, Real.exp (β * (Hβ β (L, x₂.2) - y1)))
          atTop (𝓝 0) := by
        have h := tendsto_finsetSum (Finset.univ.erase x₂.1) (f := fun L β => Real.exp (β * (Hβ β (L, x₂.2) - y1)))
          (a := fun _ => (0 : ℝ)) fun L hL => by
            have hLne : L ≠ x₂.1 := (Finset.mem_erase.1 hL).1
            have hne2 : (L, x₂.2) ≠ x₂ := fun h => hLne (congrArg Prod.fst h)
            have hlt : y ⟨(L, x₂.2), hne2⟩ - y1 < 0 := sub_neg.2 (hL2 L hLne)
            have hH : ∀ β, Hβ β (L, x₂.2) = y ⟨(L, x₂.2), hne2⟩ := fun β => by simp only [Hβ, ins, dif_neg hne2]
            simp_rw [hH]
            exact Real.tendsto_exp_atBot.comp (Filter.Tendsto.atTop_mul_const_of_neg hlt tendsto_id)
        simpa only [Finset.sum_const_zero] using h
      have hadd : Tendsto (fun β => Real.exp v + ∑ L ∈ Finset.univ.erase x₂.1, Real.exp (β * (Hβ β (L, x₂.2) - y1)))
          atTop (𝓝 (Real.exp v)) := by simpa only [add_zero] using hsum0.const_add (Real.exp v)
      simpa only [Function.comp_def, Real.log_exp] using (Real.continuousAt_log (Real.exp_pos v).ne').tendsto.comp hadd
    -- (c) For `R ∉ {x₁.2, x₂.2}`, `exp(-(lz β (Hβ β) R - β * y1)) → 0`
    have hRo0 : ∀ R : IR, R ≠ x₁.2 → R ≠ x₂.2 →
        Tendsto (fun β => Real.exp (-(lz β (Hβ β) R - β * y1))) atTop (𝓝 0) := fun R hR1 hR2 => by
      obtain ⟨L, hLgt⟩ := hRo R hR1 hR2
      have hne2 : (L, R) ≠ x₂ := fun h => hR2 (congrArg Prod.snd h)
      have hH : ∀ β, Hβ β (L, R) = y ⟨(L, R), hne2⟩ := fun β => by simp [Hβ, ins, hne2]
      have hle : ∀ β, Real.exp (-(lz β (Hβ β) R - β * y1)) ≤ Real.exp (-(β * (y ⟨(L, R), hne2⟩ - y1))) := fun β => by
        apply Real.exp_le_exp.2
        have hlz_ge : β * Hβ β (L, R) ≤ lz β (Hβ β) R := by
          rw [lz, ← Real.log_exp (β * Hβ β (L, R))]
          exact Real.log_le_log (Real.exp_pos _)
            (Finset.single_le_sum (fun _ _ => (Real.exp_pos _).le) (Finset.mem_univ L))
        rw [hH] at hlz_ge; linarith
      have hlim : Tendsto (fun β : ℝ => Real.exp (-(β * (y ⟨(L, R), hne2⟩ - y1)))) atTop (𝓝 0) := by
        have hpos : 0 < y ⟨(L, R), hne2⟩ - y1 := sub_pos.2 hLgt
        exact Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (Filter.Tendsto.atTop_mul_const hpos tendsto_id))
      exact squeeze_zero (fun _ => (Real.exp_pos _).le) hle hlim
    -- (d) `om β (Hβ β) x₁.2 x₁.1 → 1`, `om β (Hβ β) x₂.2 x₂.1 → 1`, `pw → 1/(1+e^{-v})` and `e^{-v}/(1+e^{-v})`
    have hexp1 : Tendsto (fun β => Real.exp (-(lz β (Hβ β) x₁.2 - β * y1))) atTop (𝓝 1) := by
      have hneg : Tendsto (fun β => -(lz β (Hβ β) x₁.2 - β * y1)) atTop (𝓝 0) := by
        simpa only [neg_zero] using hlz1.neg
      simpa only [Function.comp_def, Real.exp_zero] using (Real.continuous_exp.tendsto 0).comp hneg
    have hom1 : Tendsto (fun β => om β (Hβ β) x₁.2 x₁.1) atTop (𝓝 1) := by
      have heq : ∀ β, om β (Hβ β) x₁.2 x₁.1 = Real.exp (-(lz β (Hβ β) x₁.2 - β * y1)) := fun β => by
        rw [om, hH1]; ring_nf
      simp_rw [heq]; exact hexp1
    have hom2 : Tendsto (fun β => om β (Hβ β) x₂.2 x₂.1) atTop (𝓝 1) := by
      have heq : ∀ᶠ β : ℝ in atTop, om β (Hβ β) x₂.2 x₂.1 = Real.exp (v - (lz β (Hβ β) x₂.2 - β * y1)) := by
        filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with β hβ
        rw [om, hH2, mul_add, mul_div_cancel₀ v hβ.ne']; ring_nf
      refine Filter.Tendsto.congr' (heq.mono fun _ h => h.symm) ?_
      have hsub : Tendsto (fun β => v - (lz β (Hβ β) x₂.2 - β * y1)) atTop (𝓝 0) := by
        simpa only [sub_self] using hlz2.const_sub v
      simpa only [Function.comp_def, Real.exp_zero] using (Real.continuous_exp.tendsto 0).comp hsub
    have hdenom : Tendsto (fun β => ∑ R : IR, Real.exp (-(lz β (Hβ β) R - β * y1))) atTop (𝓝 (1 + Real.exp (-v))) := by
      have hsplit : ∀ β, ∑ R : IR, Real.exp (-(lz β (Hβ β) R - β * y1)) =
          Real.exp (-(lz β (Hβ β) x₁.2 - β * y1)) + Real.exp (-(lz β (Hβ β) x₂.2 - β * y1)) +
          ∑ R ∈ (Finset.univ.erase x₁.2).erase x₂.2, Real.exp (-(lz β (Hβ β) R - β * y1)) := fun β => by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x₁.2),
          ← Finset.add_sum_erase _ _ (Finset.mem_erase.2 ⟨hRne.symm, Finset.mem_univ x₂.2⟩), add_assoc]
      simp_rw [hsplit]
      have h2 : Tendsto (fun β => Real.exp (-(lz β (Hβ β) x₂.2 - β * y1))) atTop (𝓝 (Real.exp (-v))) :=
        (Real.continuous_exp.tendsto (-v)).comp hlz2.neg
      have h3 : Tendsto (fun β => ∑ R ∈ (Finset.univ.erase x₁.2).erase x₂.2,
          Real.exp (-(lz β (Hβ β) R - β * y1))) atTop (𝓝 0) := by
        have h := tendsto_finsetSum ((Finset.univ.erase x₁.2).erase x₂.2)
          (f := fun R β => Real.exp (-(lz β (Hβ β) R - β * y1))) (a := fun _ => (0 : ℝ)) fun R hR => by
            have hR2 : R ≠ x₂.2 := (Finset.mem_erase.1 hR).1
            have hR1 : R ≠ x₁.2 := (Finset.mem_erase.1 (Finset.mem_erase.1 hR).2).1
            exact hRo0 R hR1 hR2
        simpa only [Finset.sum_const_zero] using h
      simpa only [add_zero] using (hexp1.add h2).add h3
    have hpw_eq' : ∀ β R, pw β 1 (Hβ β) R =
        Real.exp (-(lz β (Hβ β) R - β * y1)) / ∑ R' : IR, Real.exp (-(lz β (Hβ β) R' - β * y1)) := fun β R => by
      rw [pw_eq]
      have hmul : ∀ r, Real.exp (-(1 : ℝ) * lz β (Hβ β) r) =
          Real.exp (-(β * y1)) * Real.exp (-(lz β (Hβ β) r - β * y1)) := fun r => by
        rw [← Real.exp_add]; congr 1; ring
      simp_rw [hmul, ← Finset.mul_sum]
      exact mul_div_mul_left _ _ (Real.exp_pos _).ne'
    have hpw1 : Tendsto (fun β => pw β 1 (Hβ β) x₁.2) atTop (𝓝 (1 / (1 + Real.exp (-v)))) := by
      simp_rw [hpw_eq']
      exact hexp1.div hdenom (by positivity)
    have hpw2 : Tendsto (fun β => pw β 1 (Hβ β) x₂.2) atTop (𝓝 (Real.exp (-v) / (1 + Real.exp (-v)))) := by
      simp_rw [hpw_eq']
      have hnum : Tendsto (fun β => Real.exp (-(lz β (Hβ β) x₂.2 - β * y1))) atTop (𝓝 (Real.exp (-v))) :=
        (Real.continuous_exp.tendsto (-v)).comp hlz2.neg
      exact hnum.div hdenom (by positivity)
    have hwt_lim := ((hpw1.mul hom1).mul (hpw2.mul hom2))
    have hval : (1 / (1 + Real.exp (-v)) * 1) * (Real.exp (-v) / (1 + Real.exp (-v)) * 1) =
        Real.exp (-v) / (1 + Real.exp (-v)) ^ 2 := by field_simp
    rw [hval] at hwt_lim
    simpa only [wt] using hwt_lim
  · rw [Set.indicator_of_notMem hy]
    simp only [tieSet, Set.mem_ofPred_eq, not_and_or, not_forall, not_exists] at hy
    have hwt_nn : ∀ β, 0 ≤ wt β 1 (Hβ β) x₁ * wt β 1 (Hβ β) x₂ := fun β =>
      mul_nonneg (mul_nonneg (pw_pos _ _ _ _).le (om_pos _ _ _ _).le)
        (mul_nonneg (pw_pos _ _ _ _).le (om_pos _ _ _ _).le)
    have hwt_le_om1 : ∀ β, wt β 1 (Hβ β) x₁ * wt β 1 (Hβ β) x₂ ≤ om β (Hβ β) x₁.2 x₁.1 := fun β => by
      have hpw : ∀ R, pw β 1 (Hβ β) R ≤ 1 := fun R => by
        rw [pw, Real.exp_le_one_iff]
        have hlo : -lz β (Hβ β) R ≤ lo β 1 (Hβ β) := by
          rw [lo, ← Real.log_exp (-lz β (Hβ β) R)]
          refine Real.log_le_log (Real.exp_pos _) ?_
          simpa using Finset.single_le_sum (f := fun R' => Real.exp (-(1 : ℝ) * lz β (Hβ β) R'))
            (fun _ _ => (Real.exp_pos _).le) (Finset.mem_univ R)
        linarith
      have hom : ∀ R L, om β (Hβ β) R L ≤ 1 := fun R L => by
        rw [om, Real.exp_le_one_iff]
        have hlz : β * Hβ β (L, R) ≤ lz β (Hβ β) R := by
          rw [lz, ← Real.log_exp (β * Hβ β (L, R))]
          exact Real.log_le_log (Real.exp_pos _) (Finset.single_le_sum (fun _ _ => (Real.exp_pos _).le) (Finset.mem_univ L))
        linarith
      have hwt2 : wt β 1 (Hβ β) x₂ ≤ 1 := mul_le_one₀ (hpw x₂.2) (om_pos _ _ _ _).le (hom x₂.2 x₂.1)
      have h1 : wt β 1 (Hβ β) x₁ ≤ om β (Hβ β) x₁.2 x₁.1 := mul_le_of_le_one_left (om_pos _ _ _ _).le (hpw x₁.2)
      exact (mul_le_of_le_one_right (mul_nonneg (pw_pos _ _ _ _).le (om_pos _ _ _ _).le) hwt2).trans h1
    have hwt_le_om2 : ∀ β, wt β 1 (Hβ β) x₁ * wt β 1 (Hβ β) x₂ ≤ om β (Hβ β) x₂.2 x₂.1 := fun β => by
      have hpw : ∀ R, pw β 1 (Hβ β) R ≤ 1 := fun R => by
        rw [pw, Real.exp_le_one_iff]
        have hlo : -lz β (Hβ β) R ≤ lo β 1 (Hβ β) := by
          rw [lo, ← Real.log_exp (-lz β (Hβ β) R)]
          refine Real.log_le_log (Real.exp_pos _) ?_
          simpa using Finset.single_le_sum (f := fun R' => Real.exp (-(1 : ℝ) * lz β (Hβ β) R'))
            (fun _ _ => (Real.exp_pos _).le) (Finset.mem_univ R)
        linarith
      have hom : ∀ R L, om β (Hβ β) R L ≤ 1 := fun R L => by
        rw [om, Real.exp_le_one_iff]
        have hlz : β * Hβ β (L, R) ≤ lz β (Hβ β) R := by
          rw [lz, ← Real.log_exp (β * Hβ β (L, R))]
          exact Real.log_le_log (Real.exp_pos _) (Finset.single_le_sum (fun _ _ => (Real.exp_pos _).le) (Finset.mem_univ L))
        linarith
      have hwt1 : wt β 1 (Hβ β) x₁ ≤ 1 := mul_le_one₀ (hpw x₁.2) (om_pos _ _ _ _).le (hom x₁.2 x₁.1)
      have h2 : wt β 1 (Hβ β) x₂ ≤ om β (Hβ β) x₂.2 x₂.1 := mul_le_of_le_one_left (om_pos _ _ _ _).le (hpw x₂.2)
      exact (mul_le_of_le_one_left (mul_nonneg (pw_pos _ _ _ _).le (om_pos _ _ _ _).le) hwt1).trans h2
    have hwt_le_pw1 : ∀ β, wt β 1 (Hβ β) x₁ * wt β 1 (Hβ β) x₂ ≤ pw β 1 (Hβ β) x₁.2 := fun β => by
      have hpw : ∀ R, pw β 1 (Hβ β) R ≤ 1 := fun R => by
        rw [pw, Real.exp_le_one_iff]
        have hlo : -lz β (Hβ β) R ≤ lo β 1 (Hβ β) := by
          rw [lo, ← Real.log_exp (-lz β (Hβ β) R)]
          refine Real.log_le_log (Real.exp_pos _) ?_
          simpa using Finset.single_le_sum (f := fun R' => Real.exp (-(1 : ℝ) * lz β (Hβ β) R'))
            (fun _ _ => (Real.exp_pos _).le) (Finset.mem_univ R)
        linarith
      have hom : ∀ R L, om β (Hβ β) R L ≤ 1 := fun R L => by
        rw [om, Real.exp_le_one_iff]
        have hlz : β * Hβ β (L, R) ≤ lz β (Hβ β) R := by
          rw [lz, ← Real.log_exp (β * Hβ β (L, R))]
          exact Real.log_le_log (Real.exp_pos _) (Finset.single_le_sum (fun _ _ => (Real.exp_pos _).le) (Finset.mem_univ L))
        linarith
      have hwt2 : wt β 1 (Hβ β) x₂ ≤ 1 := mul_le_one₀ (hpw x₂.2) (om_pos _ _ _ _).le (hom x₂.2 x₂.1)
      exact (mul_le_of_le_one_right (mul_nonneg (pw_pos _ _ _ _).le (om_pos _ _ _ _).le) hwt2).trans
        (mul_le_of_le_one_right (pw_pos _ _ _ _).le (hom x₁.2 x₁.1))
    rcases hy with h1 | h2 | h3
    · rcases h1 with ⟨L, hLne, hne2, hge⟩
      push Not at hge
      have hgt : y1 < y ⟨(L, x₁.2), hne2⟩ :=
        lt_of_le_of_ne hge (hnotie ⟨x₁, hx⟩ ⟨(L, x₁.2), hne2⟩ fun h => hLne (congrArg (Prod.fst ∘ Subtype.val) h).symm)
      have hle : ∀ β, wt β 1 (Hβ β) x₁ * wt β 1 (Hβ β) x₂ ≤ Real.exp (β * (y1 - y ⟨(L, x₁.2), hne2⟩)) := fun β => by
        refine (hwt_le_om1 β).trans ?_
        rw [om, hH1]
        apply Real.exp_le_exp.2
        have hlz_ge : β * y ⟨(L, x₁.2), hne2⟩ ≤ lz β (Hβ β) x₁.2 := by
          have : Hβ β (L, x₁.2) = y ⟨(L, x₁.2), hne2⟩ := by simp [Hβ, ins, hne2]
          rw [← this, lz, ← Real.log_exp (β * Hβ β (L, x₁.2))]
          exact Real.log_le_log (Real.exp_pos _) (Finset.single_le_sum (fun _ _ => (Real.exp_pos _).le) (Finset.mem_univ L))
        linarith
      exact squeeze_zero hwt_nn hle
        (Real.tendsto_exp_atBot.comp (Filter.Tendsto.atTop_mul_const_of_neg (sub_neg.2 hgt) tendsto_id))
    · rcases h2 with ⟨L, hLne, hge⟩
      push Not at hge
      have hne2 : (L, x₂.2) ≠ x₂ := fun h => hLne (congrArg Prod.fst h)
      have hgt : y1 < y ⟨(L, x₂.2), hne2⟩ :=
        lt_of_le_of_ne hge (hnotie ⟨x₁, hx⟩ ⟨(L, x₂.2), hne2⟩ fun h => hRne (congrArg (Prod.snd ∘ Subtype.val) h))
      have hle : ∀ᶠ β : ℝ in atTop,
          wt β 1 (Hβ β) x₁ * wt β 1 (Hβ β) x₂ ≤ Real.exp (v + β * (y1 - y ⟨(L, x₂.2), hne2⟩)) := by
        filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with β hβ
        refine (hwt_le_om2 β).trans ?_
        rw [om, hH2, mul_add, mul_div_cancel₀ v hβ.ne']
        apply Real.exp_le_exp.2
        have hlz_ge : β * y ⟨(L, x₂.2), hne2⟩ ≤ lz β (Hβ β) x₂.2 := by
          have : Hβ β (L, x₂.2) = y ⟨(L, x₂.2), hne2⟩ := by simp [Hβ, ins, hne2]
          rw [← this, lz, ← Real.log_exp (β * Hβ β (L, x₂.2))]
          exact Real.log_le_log (Real.exp_pos _) (Finset.single_le_sum (fun _ _ => (Real.exp_pos _).le) (Finset.mem_univ L))
        linarith
      have hlim : Tendsto (fun β : ℝ => Real.exp (v + β * (y1 - y ⟨(L, x₂.2), hne2⟩))) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp (Filter.tendsto_atBot_add_const_left _ v
          (Filter.Tendsto.atTop_mul_const_of_neg (sub_neg.2 hgt) tendsto_id))
      exact squeeze_zero' (Filter.Eventually.of_forall hwt_nn) hle hlim
    · rcases h3 with ⟨R, hR1, hR2, hle_all⟩
      push Not at hle_all
      have hlt_all : ∀ L : IL, y ⟨(L, R), fun h => hR2 (congrArg Prod.snd h)⟩ < y1 := fun L =>
        lt_of_le_of_ne (hle_all L) (hnotie ⟨(L, R), fun h => hR2 (congrArg Prod.snd h)⟩ ⟨x₁, hx⟩
          fun h => hR1 (congrArg (Prod.snd ∘ Subtype.val) h))
      set M := Finset.univ.sup' Finset.univ_nonempty fun L : IL => y ⟨(L, R), fun h => hR2 (congrArg Prod.snd h)⟩
      have hMlt : M < y1 := (Finset.sup'_lt_iff Finset.univ_nonempty).2 fun L _ => hlt_all L
      have hle : ∀ᶠ β : ℝ in atTop,
          wt β 1 (Hβ β) x₁ * wt β 1 (Hβ β) x₂ ≤ Real.exp (Real.log (Fintype.card IL) + β * (M - y1)) := by
        filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with β hβ
        refine (hwt_le_pw1 β).trans ?_
        rw [pw]
        apply Real.exp_le_exp.2
        have hlz1_ge : β * y1 ≤ lz β (Hβ β) x₁.2 := by
          rw [← hH1 β, lz, ← Real.log_exp (β * Hβ β x₁)]
          exact Real.log_le_log (Real.exp_pos _) (Finset.single_le_sum (fun _ _ => (Real.exp_pos _).le) (Finset.mem_univ x₁.1))
        have hlzR_le : lz β (Hβ β) R ≤ β * M + Real.log (Fintype.card IL) := by
          rw [lz]
          have hsum_le : ∑ L : IL, Real.exp (β * Hβ β (L, R)) ≤ (Fintype.card IL : ℝ) * Real.exp (β * M) := by
            calc ∑ L : IL, Real.exp (β * Hβ β (L, R))
                ≤ ∑ _L : IL, Real.exp (β * M) := Finset.sum_le_sum fun L _ => by
                  have hne2 : (L, R) ≠ x₂ := fun h => hR2 (congrArg Prod.snd h)
                  have hH : Hβ β (L, R) = y ⟨(L, R), hne2⟩ := by simp [Hβ, ins, hne2]
                  rw [hH]
                  exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left
                    (Finset.le_sup' (f := fun L : IL => y ⟨(L, R), fun h => hR2 (congrArg Prod.snd h)⟩) (Finset.mem_univ L))
                    hβ.le)
              _ = (Fintype.card IL : ℝ) * Real.exp (β * M) := by simp
          calc Real.log (∑ L : IL, Real.exp (β * Hβ β (L, R)))
              ≤ Real.log ((Fintype.card IL : ℝ) * Real.exp (β * M)) := Real.log_le_log (zsum_pos _ _ _) hsum_le
            _ = Real.log (Fintype.card IL) + β * M := by
                rw [Real.log_mul (Nat.cast_pos.2 Fintype.card_pos).ne' (Real.exp_pos _).ne', Real.log_exp]
            _ = β * M + Real.log (Fintype.card IL) := add_comm _ _
        have hlo_ge : -lz β (Hβ β) R ≤ lo β 1 (Hβ β) := by
          rw [lo, ← Real.log_exp (-lz β (Hβ β) R)]
          refine Real.log_le_log (Real.exp_pos _) ?_
          simpa using Finset.single_le_sum (f := fun R' => Real.exp (-(1 : ℝ) * lz β (Hβ β) R'))
            (fun _ _ => (Real.exp_pos _).le) (Finset.mem_univ R)
        linarith
      have hlim : Tendsto (fun β : ℝ => Real.exp (Real.log (Fintype.card IL) + β * (M - y1))) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp (Filter.tendsto_atBot_add_const_left _ _
          (Filter.Tendsto.atTop_mul_const_of_neg (sub_neg.2 hMlt) tendsto_id))
      exact squeeze_zero' (Filter.Eventually.of_forall hwt_nn) hle hlim

/-- Explicit open set characterizing `xstar1 H = x₁ ∧ xstar2 H = x₂ ∧ spacing H < h` off the tie hyperplanes. -/
private def openTie (x₁ x₂ : IL × IR) (h : ℝ) : Set (IL × IR → ℝ) :=
  {H | (∀ L, L ≠ x₁.1 → H (L, x₁.2) < H x₁) ∧
       (∀ L, L ≠ x₂.1 → H (L, x₂.2) < H x₂) ∧
       H x₁ < H x₂ ∧ H x₂ < H x₁ + h ∧
       (∀ R, R ≠ x₁.2 → R ≠ x₂.2 → ∃ L, H x₂ < H (L, R))}

private lemma isOpen_openTie (x₁ x₂ : IL × IR) (h : ℝ) : IsOpen (openTie x₁ x₂ h) := by
  have h1 : IsOpen {H : IL × IR → ℝ | ∀ L, L ≠ x₁.1 → H (L, x₁.2) < H x₁} := by
    have heq : {H : IL × IR → ℝ | ∀ L, L ≠ x₁.1 → H (L, x₁.2) < H x₁} =
        ⋂ L : IL, ⋂ (_ : L ≠ x₁.1), {H : IL × IR → ℝ | H (L, x₁.2) < H x₁} := by ext; simp
    rw [heq]
    exact isOpen_iInter_of_finite fun L => isOpen_iInter_of_finite fun _ =>
      isOpen_lt (continuous_apply _) (continuous_apply _)
  have h2 : IsOpen {H : IL × IR → ℝ | ∀ L, L ≠ x₂.1 → H (L, x₂.2) < H x₂} := by
    have heq : {H : IL × IR → ℝ | ∀ L, L ≠ x₂.1 → H (L, x₂.2) < H x₂} =
        ⋂ L : IL, ⋂ (_ : L ≠ x₂.1), {H : IL × IR → ℝ | H (L, x₂.2) < H x₂} := by ext; simp
    rw [heq]
    exact isOpen_iInter_of_finite fun L => isOpen_iInter_of_finite fun _ =>
      isOpen_lt (continuous_apply _) (continuous_apply _)
  have h3 : IsOpen {H : IL × IR → ℝ | H x₁ < H x₂} := isOpen_lt (continuous_apply _) (continuous_apply _)
  have h4 : IsOpen {H : IL × IR → ℝ | H x₂ < H x₁ + h} :=
    isOpen_lt (continuous_apply _) ((continuous_apply _).add continuous_const)
  have h5 : IsOpen {H : IL × IR → ℝ | ∀ R, R ≠ x₁.2 → R ≠ x₂.2 → ∃ L, H x₂ < H (L, R)} := by
    have heq : {H : IL × IR → ℝ | ∀ R, R ≠ x₁.2 → R ≠ x₂.2 → ∃ L, H x₂ < H (L, R)} =
        ⋂ R : IR, ⋂ (_ : R ≠ x₁.2), ⋂ (_ : R ≠ x₂.2), ⋃ L : IL, {H : IL × IR → ℝ | H x₂ < H (L, R)} := by
      ext; simp
    rw [heq]
    exact isOpen_iInter_of_finite fun _ => isOpen_iInter_of_finite fun _ => isOpen_iInter_of_finite fun _ =>
      isOpen_iUnion fun _ => isOpen_lt (continuous_apply _) (continuous_apply _)
  exact h1.inter (h2.inter (h3.inter (h4.inter h5)))

private lemma openTie_iff_of_notie [Nontrivial IR] {H : IL × IR → ℝ}
    (hnotie : ∀ a b : IL × IR, a ≠ b → H a ≠ H b) {x₁ x₂ : IL × IR} (hRne : x₁.2 ≠ x₂.2) {h : ℝ} :
    H ∈ openTie x₁ x₂ h ↔ xstar1 H = x₁ ∧ xstar2 H = x₂ ∧ spacing H < h := by
  have hLuniq : ∀ R L, (∀ L', L' ≠ L → H (L', R) < H (L, R)) → Lstar H R = L := fun R L hmax => by
    by_contra hne
    have h1 := hmax (Lstar H R) hne
    have h2 : H (L, R) ≤ H (Lstar H R, R) := by
      rw [← phiIn_eq H R]; exact Finset.le_sup' (f := fun L' => H (L', R)) (Finset.mem_univ L)
    linarith
  have hphi_eq : ∀ R L, (∀ L', L' ≠ L → H (L', R) < H (L, R)) → phiIn H R = H (L, R) := fun R L hmax => by
    rw [phiIn_eq, hLuniq R L hmax]
  constructor
  · rintro ⟨hL1, hL2, h12, hlt, hRo⟩
    have hL1' : Lstar H x₁.2 = x₁.1 := hLuniq x₁.2 x₁.1 hL1
    have hL2' : Lstar H x₂.2 = x₂.1 := hLuniq x₂.2 x₂.1 hL2
    have hphi1 : phiIn H x₁.2 = H x₁ := hphi_eq x₁.2 x₁.1 hL1
    have hphi2 : phiIn H x₂.2 = H x₂ := hphi_eq x₂.2 x₂.1 hL2
    have hphiR : ∀ R, R ≠ x₁.2 → R ≠ x₂.2 → H x₂ < phiIn H R := fun R hR1 hR2 => by
      obtain ⟨L, hL⟩ := hRo R hR1 hR2
      exact hL.trans_le (Finset.le_sup' (f := fun L' => H (L', R)) (Finset.mem_univ L))
    have hR1' : R1star H = x₁.2 := by
      by_contra hne
      have hmin := (Classical.choose_spec (exists_min_image univ (phiIn H) univ_nonempty)).2 x₁.2 (mem_univ _)
      change phiIn H (R1star H) ≤ phiIn H x₁.2 at hmin
      rw [hphi1] at hmin
      by_cases h2 : R1star H = x₂.2
      · rw [h2, hphi2] at hmin; linarith
      · linarith [hphiR (R1star H) hne h2]
    have hR2' : R2star H = x₂.2 := by
      by_contra hne
      have hspec := Classical.choose_spec (exists_min_image (univ.erase (R1star H)) (phiIn H)
        (by obtain ⟨y, hy⟩ := exists_ne (R1star H); exact ⟨y, mem_erase.2 ⟨hy, mem_univ _⟩⟩))
      have hmin : phiIn H (R2star H) ≤ phiIn H x₂.2 := hspec.2 x₂.2 (mem_erase.2 ⟨hR1'.symm ▸ hRne.symm, mem_univ _⟩)
      rw [hphi2] at hmin
      have hne1 : R2star H ≠ x₁.2 := hR1' ▸ R2star_ne H
      linarith [hphiR (R2star H) hne1 hne]
    refine ⟨by simp [xstar1, hR1', hL1'], by simp [xstar2, hR2', hL2'], ?_⟩
    rw [spacing, hR1', hR2', hphi1, hphi2]; linarith
  · rintro ⟨hx1, hx2, hsp⟩
    have hR1 : R1star H = x₁.2 := congrArg Prod.snd hx1
    have hL1 : Lstar H x₁.2 = x₁.1 := by rw [← hR1]; exact congrArg Prod.fst hx1
    have hR2 : R2star H = x₂.2 := congrArg Prod.snd hx2
    have hL2 : Lstar H x₂.2 = x₂.1 := by rw [← hR2]; exact congrArg Prod.fst hx2
    have hphi1 : phiIn H x₁.2 = H x₁ := by rw [phiIn_eq, hL1]
    have hphi2 : phiIn H x₂.2 = H x₂ := by rw [phiIn_eq, hL2]
    refine ⟨fun L hL => ?_, fun L hL => ?_, ?_, ?_, fun R hR1' hR2' => ?_⟩
    · have hle : H (L, x₁.2) ≤ H x₁ := by rw [← hphi1]; exact Finset.le_sup' (f := fun L' => H (L', x₁.2)) (Finset.mem_univ L)
      exact lt_of_le_of_ne hle (hnotie _ _ fun h => hL (congrArg Prod.fst h))
    · have hle : H (L, x₂.2) ≤ H x₂ := by rw [← hphi2]; exact Finset.le_sup' (f := fun L' => H (L', x₂.2)) (Finset.mem_univ L)
      exact lt_of_le_of_ne hle (hnotie _ _ fun h => hL (congrArg Prod.fst h))
    · have hle : H x₁ ≤ H x₂ := by
        have := spacing_nonneg H; rw [spacing, hR1, hR2, hphi1, hphi2] at this; linarith
      exact lt_of_le_of_ne hle (hnotie _ _ fun h => hRne (congrArg Prod.snd h))
    · rw [spacing, hR1, hR2, hphi1, hphi2] at hsp; linarith
    · refine ⟨Lstar H R, ?_⟩
      have hspec := Classical.choose_spec (exists_min_image (univ.erase (R1star H)) (phiIn H)
        (by obtain ⟨y, hy⟩ := exists_ne (R1star H); exact ⟨y, mem_erase.2 ⟨hy, mem_univ _⟩⟩))
      have hmin : phiIn H (R2star H) ≤ phiIn H R := hspec.2 R (mem_erase.2 ⟨hR1.symm ▸ hR1', mem_univ _⟩)
      rw [hR2, hphi2, phiIn_eq] at hmin
      exact lt_of_le_of_ne hmin (hnotie _ _ fun h => hR2' (congrArg Prod.snd h).symm)

private lemma tendsto_tie_ind {x₁ x₂ : IL × IR} (hRne : x₁.2 ≠ x₂.2)
    {y : {x : IL × IR // x ≠ x₂} → ℝ}
    (hnotie : ∀ a b : {x : IL × IR // x ≠ x₂}, a ≠ b → y a ≠ y b) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    let hx : x₁ ≠ x₂ := fun he => hRne (congrArg Prod.snd he)
    Tendsto (fun h : ℝ => (openTie x₁ x₂ h).indicator (fun _ => (1 : ℝ)) (ins x₂ y (y ⟨x₁, hx⟩ + h * s)))
      (𝓝[>] 0) (𝓝 ((tieSet x₁ x₂ hx).indicator (fun _ => (1 : ℝ)) y)) := by
  intro hx
  set y1 := y ⟨x₁, hx⟩
  by_cases hy : y ∈ tieSet x₁ x₂ hx
  · rw [Set.indicator_of_mem hy]
    obtain ⟨hL1, hL2, hRo⟩ := hy
    have hev : ∀ᶠ h : ℝ in 𝓝[>] 0, ins x₂ y (y1 + h * s) ∈ openTie x₁ x₂ h := by
      -- Need `h > 0` small enough that `∀ R ∉ {x₁.2, x₂.2}, ∃ L, y1 + h * s < y (L, R)`
      have hR_ev : ∀ R : IR, ∀ (hR1 : R ≠ x₁.2) (hR2 : R ≠ x₂.2),
          ∀ᶠ h : ℝ in 𝓝[>] 0, ∃ L : IL, y1 + h * s < y ⟨(L, R), fun h => hR2 (congrArg Prod.snd h)⟩ := by
        intro R hR1 hR2
        obtain ⟨L, hL⟩ := hRo R hR1 hR2
        have hgap : 0 < y ⟨(L, R), fun h => hR2 (congrArg Prod.snd h)⟩ - y1 := sub_pos.2 hL
        filter_upwards [Ioo_mem_nhdsGT hgap] with h hh
        refine ⟨L, ?_⟩; nlinarith [hh.1, hh.2]
      have hall : ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ R : IR, ∀ (hR1 : R ≠ x₁.2) (hR2 : R ≠ x₂.2),
          ∃ L : IL, y1 + h * s < y ⟨(L, R), fun h => hR2 (congrArg Prod.snd h)⟩ :=
        Filter.eventually_all.2 fun R => by
          by_cases hR1 : R = x₁.2
          · exact Filter.Eventually.of_forall fun _ h => absurd hR1 h
          · by_cases hR2 : R = x₂.2
            · exact Filter.Eventually.of_forall fun _ _ h => absurd hR2 h
            · filter_upwards [hR_ev R hR1 hR2] with h hh _ _ using hh
      filter_upwards [self_mem_nhdsWithin, hall] with h hh hR
      have hh0 : 0 < h := hh
      have hy1 : y ⟨x₁, hx⟩ = y1 := rfl
      refine ⟨fun L hL => ?_, fun L hL => ?_, ?_, ?_, fun R hR1 hR2 => ?_⟩
      · have hne2 : (L, x₁.2) ≠ x₂ := fun h => hRne (by rw [← h])
        simp only [ins, dif_neg hne2, dif_neg hx]; exact hL1 L hL hne2
      · have hne2 : (L, x₂.2) ≠ x₂ := fun h => hL (congrArg Prod.fst h)
        simp only [ins, dif_neg hne2, dite_true]
        have := hL2 L hL; rw [hy1] at this; nlinarith
      · simp only [ins, dif_neg hx, dite_true, hy1]; nlinarith
      · simp only [ins, dif_neg hx, dite_true, hy1]; nlinarith
      · obtain ⟨L, hL⟩ := hR R hR1 hR2
        have hne2 : (L, R) ≠ x₂ := fun h => hR2 (congrArg Prod.snd h)
        refine ⟨L, ?_⟩
        simp only [ins, dite_true, dif_neg hne2]; exact hL
    exact tendsto_const_nhds.congr' (hev.mono fun h hh => (Set.indicator_of_mem hh _).symm)
  · rw [Set.indicator_of_notMem hy]
    simp only [tieSet, Set.mem_ofPred_eq, not_and_or, not_forall, not_exists] at hy
    have hev : ∀ᶠ h : ℝ in 𝓝[>] 0, ins x₂ y (y1 + h * s) ∉ openTie x₁ x₂ h := by
      rcases hy with h1 | h2 | h3
      · rcases h1 with ⟨L, hLne, hne2, hge⟩; push Not at hge
        filter_upwards [self_mem_nhdsWithin] with h _ hmem
        have := hmem.1 L hLne; simp only [ins, dif_neg hne2, dif_neg hx] at this; linarith
      · rcases h2 with ⟨L, hLne, hge⟩; push Not at hge
        have hne2 : (L, x₂.2) ≠ x₂ := fun h => hLne (congrArg Prod.fst h)
        have hgt : y1 < y ⟨(L, x₂.2), hne2⟩ :=
          lt_of_le_of_ne hge (hnotie ⟨x₁, hx⟩ ⟨(L, x₂.2), hne2⟩ fun h => hRne (congrArg (Prod.snd ∘ Subtype.val) h))
        filter_upwards [Ioo_mem_nhdsGT (sub_pos.2 hgt)] with h hh hmem
        have hh1 : 0 < h := hh.1
        have hh2 : h < y ⟨(L, x₂.2), hne2⟩ - y1 := hh.2
        have := hmem.2.1 L hLne; simp only [ins, dif_neg hne2, dite_true] at this; nlinarith [hs0, hs1]
      · rcases h3 with ⟨R, hR1, hR2, hle_all⟩; push Not at hle_all
        filter_upwards [self_mem_nhdsWithin] with h hh hmem
        have hh0 : 0 < h := hh
        have hy1 : y ⟨x₁, hx⟩ = y1 := rfl
        obtain ⟨L, hL⟩ := hmem.2.2.2.2 R hR1 hR2
        have hne2 : (L, R) ≠ x₂ := fun h => hR2 (congrArg Prod.snd h)
        simp only [ins, dite_true, dif_neg hne2] at hL
        have := hle_all L; rw [hy1] at this; nlinarith [hs0, hs1]
    exact tendsto_const_nhds.congr' (hev.mono fun h hh => (Set.indicator_of_notMem hh _).symm)

/-- For a fixed `t` with `Σ_t ≻ 0`, `tieRatio f P A B t h → crossingJ P A B f t` as `h ↓ 0`. -/
private lemma tendsto_tieRatio [Nontrivial IR] (P : IL × IR → IL × IR → ℝ)
    (A B : Matrix (IL × IR) (Fin (N + 1)) ℝ) (f : IL × IR → ℝ) {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hpd : ((√t • A + √(1 - t) • B) * (√t • A + √(1 - t) • B)ᵀ).PosDef) :
    Tendsto (tieRatio f P A B t) (𝓝[>] 0) (𝓝 (crossingJ P A B f t)) := by
  set M := √t • A + √(1 - t) • B
  set Sig := M * Mᵀ
  obtain ⟨C0, hC0, c0, hc0, henv⟩ := gaussDens_envelope A B f ht0 ht1 le_rfl (fun s hs => by
    have : s = t := le_antisymm hs.2 hs.1; rwa [this])
  have hHt : ∀ g, Ht A B f t g = M *ᵥ g + f := fun g => by simp [Ht, M, add_mulVec, smul_mulVec]
  -- Pointwise decomposition of `tieRatio` integrand off the tie hyperplanes
  have hpart : ∀ h > 0, tieRatio f P A B t h =
      ∑ x₁ : IL × IR, ∑ x₂ : IL × IR,
        if hxR : x₁.2 ≠ x₂.2 then
          P x₁ x₂ * (h⁻¹ * ∫ H : IL × IR → ℝ,
            gaussDens Sig f H * (openTie x₁ x₂ h).indicator (fun _ => (1 : ℝ)) H ∂volume)
        else 0 := fun h hh => by
    unfold tieRatio
    simp_rw [hHt]
    -- The tie integrand is a.e. equal to the finite sum of `openTie` indicators
    have hae : (fun H : IL × IR → ℝ => P (xstar1 H) (xstar2 H) * (Set.Iio h).indicator (fun _ => (1 : ℝ)) (spacing H)) =ᵐ[volume.withDensity (fun H => ENNReal.ofReal (gaussDens Sig f H))]
        fun H => ∑ x₁ : IL × IR, ∑ x₂ : IL × IR,
          if x₁.2 ≠ x₂.2 then P x₁ x₂ * (openTie x₁ x₂ h).indicator (fun _ => (1 : ℝ)) H else 0 := by
      have hnull : (volume.withDensity (fun H => ENNReal.ofReal (gaussDens Sig f H)))
          {H : IL × IR → ℝ | ∃ a b : IL × IR, a ≠ b ∧ H a = H b} = 0 :=
        withDensity_absolutelyContinuous _ _ volume_tieHyperplanes_zero
      filter_upwards [compl_mem_ae_iff.2 hnull] with H hH
      have hnotie : ∀ a b : IL × IR, a ≠ b → H a ≠ H b := fun a b hab heq => hH ⟨a, b, hab, heq⟩
      have hRne12 : (xstar1 H).2 ≠ (xstar2 H).2 := (R2star_ne H).symm
      rw [Finset.sum_eq_single (xstar1 H) (fun x₁ _ hx₁ => Finset.sum_eq_zero fun x₂ _ => by
            split_ifs with hR
            · rw [Set.indicator_of_notMem (fun hm => hx₁ ((openTie_iff_of_notie hnotie hR).1 hm).1.symm), mul_zero]
            · rfl) (by simp)]
      rw [Finset.sum_eq_single (xstar2 H) (fun x₂ _ hx₂ => by
            split_ifs with hR
            · rw [Set.indicator_of_notMem (fun hm => hx₂ ((openTie_iff_of_notie hnotie hR).1 hm).2.1.symm), mul_zero]
            · rfl) (by simp)]
      rw [if_pos hRne12]
      by_cases hsp : spacing H < h
      · rw [Set.indicator_of_mem hsp, Set.indicator_of_mem ((openTie_iff_of_notie hnotie hRne12).2 ⟨rfl, rfl, hsp⟩)]
      · rw [Set.indicator_of_notMem hsp, Set.indicator_of_notMem (fun hm => hsp ((openTie_iff_of_notie hnotie hRne12).1 hm).2.2)]
    have hmeas_sum : AEStronglyMeasurable
        (fun H : IL × IR → ℝ => ∑ x₁ : IL × IR, ∑ x₂ : IL × IR,
          if x₁.2 ≠ x₂.2 then P x₁ x₂ * (openTie x₁ x₂ h).indicator (fun _ => (1 : ℝ)) H else 0)
        (volume.withDensity (fun H => ENNReal.ofReal (gaussDens Sig f H))) :=
      (Finset.measurable_sum _ fun x₁ _ => Finset.measurable_sum _ fun x₂ _ => by
        by_cases hR : x₁.2 ≠ x₂.2
        · simp only [if_pos hR]
          exact measurable_const.mul (measurable_const.indicator (isOpen_openTie x₁ x₂ h).measurableSet)
        · simp only [if_neg hR]; exact measurable_const).aestronglyMeasurable
    have hmeas_lhs := hmeas_sum.congr hae.symm
    rw [integral_affine_gaussPi M f hpd hmeas_lhs]
    have hae_vol : (fun H : IL × IR → ℝ => gaussDens Sig f H *
        (P (xstar1 H) (xstar2 H) * (Set.Iio h).indicator (fun _ => (1 : ℝ)) (spacing H))) =ᵐ[volume]
        fun H => ∑ x₁ : IL × IR, ∑ x₂ : IL × IR,
          if x₁.2 ≠ x₂.2 then P x₁ x₂ * (gaussDens Sig f H * (openTie x₁ x₂ h).indicator (fun _ => (1 : ℝ)) H) else 0 := by
      filter_upwards [compl_mem_ae_iff.2 volume_tieHyperplanes_zero] with H hH
      have hnotie : ∀ a b : IL × IR, a ≠ b → H a ≠ H b := fun a b hab heq => hH ⟨a, b, hab, heq⟩
      have hRne12 : (xstar1 H).2 ≠ (xstar2 H).2 := (R2star_ne H).symm
      rw [Finset.sum_eq_single (xstar1 H) (fun x₁ _ hx₁ => Finset.sum_eq_zero fun x₂ _ => by
            split_ifs with hR
            · rw [Set.indicator_of_notMem (fun hm => hx₁ ((openTie_iff_of_notie hnotie hR).1 hm).1.symm), mul_zero, mul_zero]
            · rfl) (by simp)]
      rw [Finset.sum_eq_single (xstar2 H) (fun x₂ _ hx₂ => by
            split_ifs with hR
            · rw [Set.indicator_of_notMem (fun hm => hx₂ ((openTie_iff_of_notie hnotie hR).1 hm).2.1.symm), mul_zero, mul_zero]
            · rfl) (by simp)]
      rw [if_pos hRne12]
      by_cases hsp : spacing H < h
      · rw [Set.indicator_of_mem hsp, Set.indicator_of_mem ((openTie_iff_of_notie hnotie hRne12).2 ⟨rfl, rfl, hsp⟩)]; ring
      · rw [Set.indicator_of_notMem hsp, Set.indicator_of_notMem (fun hm => hsp ((openTie_iff_of_notie hnotie hRne12).1 hm).2.2)]; ring
    rw [integral_congr_ae hae_vol]
    have hint_term : ∀ x₁ x₂ : IL × IR, Integrable (fun H : IL × IR → ℝ =>
        gaussDens Sig f H * (openTie x₁ x₂ h).indicator (fun _ => (1 : ℝ)) H) volume := fun x₁ x₂ => by
      refine ((integrable_exp_neg_sq_pi hc0 f).const_mul C0).mono'
        (((continuous_gaussDens Sig f).measurable.mul
          (measurable_const.indicator (isOpen_openTie x₁ x₂ h).measurableSet)).aestronglyMeasurable)
        (ae_of_all _ fun H => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (gaussDens_nonneg hpd f H)]
      have hind : |(openTie x₁ x₂ h).indicator (fun _ => (1 : ℝ)) H| ≤ 1 := by
        unfold Set.indicator; split_ifs <;> norm_num
      exact (mul_le_of_le_one_right (gaussDens_nonneg hpd f H) hind).trans (henv t ⟨le_rfl, le_rfl⟩ H)
    rw [integral_finsetSum _ fun x₁ _ => integrable_finsetSum _ fun x₂ _ => by
      by_cases hR : x₁.2 ≠ x₂.2
      · simp only [if_pos hR]; exact (hint_term x₁ x₂).const_mul _
      · simp only [if_neg hR]; exact integrable_zero _ _ _]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x₁ _ => ?_
    rw [integral_finsetSum _ fun x₂ _ => by
      by_cases hR : x₁.2 ≠ x₂.2
      · simp only [if_pos hR]; exact (hint_term x₁ x₂).const_mul _
      · simp only [if_neg hR]; exact integrable_zero _ _ _]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x₂ _ => ?_
    by_cases hR : x₁.2 ≠ x₂.2
    · simp only [if_pos hR, dif_pos hR, integral_const_mul]; ring
    · simp [hR]
  -- Now prove convergence for each pair `(x₁, x₂)` with `x₁.2 ≠ x₂.2`
  have hpair : ∀ (x₁ x₂ : IL × IR) (hR : x₁.2 ≠ x₂.2),
      Tendsto (fun h : ℝ => h⁻¹ * ∫ H : IL × IR → ℝ,
          gaussDens Sig f H * (openTie x₁ x₂ h).indicator (fun _ => (1 : ℝ)) H ∂volume)
        (𝓝[>] 0) (𝓝 (crossingPair Sig f x₁ x₂ (fun he => hR (congrArg Prod.snd he)))) := by
    intro x₁ x₂ hR
    have hx : x₁ ≠ x₂ := fun he => hR (congrArg Prod.snd he)
    -- Rewrite using `integral_split_coord` + `u = y x₁ + h * s`
    have heq : ∀ᶠ h : ℝ in 𝓝[>] 0,
        h⁻¹ * ∫ H : IL × IR → ℝ, gaussDens Sig f H * (openTie x₁ x₂ h).indicator (fun _ => (1 : ℝ)) H ∂volume =
        ∫ y : {x : IL × IR // x ≠ x₂} → ℝ, ∫ s : ℝ,
          (Set.Ioo (0 : ℝ) 1).indicator (fun s =>
            gaussDens Sig f (ins x₂ y (y ⟨x₁, hx⟩ + h * s)) *
              (openTie x₁ x₂ h).indicator (fun _ => (1 : ℝ)) (ins x₂ y (y ⟨x₁, hx⟩ + h * s))) s ∂volume ∂volume := by
      filter_upwards [self_mem_nhdsWithin] with h hh
      have hint_H : Integrable (fun H : IL × IR → ℝ =>
          gaussDens Sig f H * (openTie x₁ x₂ h).indicator (fun _ => (1 : ℝ)) H) volume := by
        refine ((integrable_exp_neg_sq_pi hc0 f).const_mul C0).mono'
          (((continuous_gaussDens Sig f).measurable.mul
            (measurable_const.indicator (isOpen_openTie x₁ x₂ h).measurableSet)).aestronglyMeasurable)
          (ae_of_all _ fun H => ?_)
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (gaussDens_nonneg hpd f H)]
        have hind : |(openTie x₁ x₂ h).indicator (fun _ => (1 : ℝ)) H| ≤ 1 := by
          unfold Set.indicator; split_ifs <;> norm_num
        exact (mul_le_of_le_one_right (gaussDens_nonneg hpd f H) hind).trans (henv t ⟨le_rfl, le_rfl⟩ H)
      rw [integral_split_coord x₂ hint_H, ← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun y => ?_)
      have hcv : ∫ u : ℝ, gaussDens Sig f (ins x₂ y u) *
            (openTie x₁ x₂ h).indicator (fun _ => (1 : ℝ)) (ins x₂ y u) ∂volume =
          |h| * ∫ s : ℝ, gaussDens Sig f (ins x₂ y (y ⟨x₁, hx⟩ + h * s)) *
            (openTie x₁ x₂ h).indicator (fun _ => (1 : ℝ)) (ins x₂ y (y ⟨x₁, hx⟩ + h * s)) ∂volume := by
        have h1 := MeasureTheory.integral_add_left_eq_self (μ := volume)
          (fun u => gaussDens Sig f (ins x₂ y u) *
            (openTie x₁ x₂ h).indicator (fun _ => (1 : ℝ)) (ins x₂ y u)) (y ⟨x₁, hx⟩)
        rw [← h1]
        have h2 := Measure.integral_comp_mul_left
          (fun u => gaussDens Sig f (ins x₂ y (y ⟨x₁, hx⟩ + u)) *
            (openTie x₁ x₂ h).indicator (fun _ => (1 : ℝ)) (ins x₂ y (y ⟨x₁, hx⟩ + u))) h
        rw [smul_eq_mul, abs_inv] at h2
        calc ∫ u, gaussDens Sig f (ins x₂ y (y ⟨x₁, hx⟩ + u)) *
              (openTie x₁ x₂ h).indicator (fun _ => (1 : ℝ)) (ins x₂ y (y ⟨x₁, hx⟩ + u)) ∂volume
            = |h| * (|h|⁻¹ * ∫ u, gaussDens Sig f (ins x₂ y (y ⟨x₁, hx⟩ + u)) *
                (openTie x₁ x₂ h).indicator (fun _ => (1 : ℝ)) (ins x₂ y (y ⟨x₁, hx⟩ + u)) ∂volume) := by
                rw [mul_inv_cancel_left₀ (abs_pos.2 hh.ne').ne']
          _ = |h| * ∫ s, gaussDens Sig f (ins x₂ y (y ⟨x₁, hx⟩ + h * s)) *
                (openTie x₁ x₂ h).indicator (fun _ => (1 : ℝ)) (ins x₂ y (y ⟨x₁, hx⟩ + h * s)) ∂volume := by
                rw [← h2]
      dsimp only
      rw [hcv, abs_of_pos hh, ← mul_assoc, inv_mul_cancel₀ hh.ne', one_mul]
      refine integral_congr_ae (ae_of_all _ fun s => ?_)
      by_cases hs : s ∈ Set.Ioo (0 : ℝ) 1
      · rw [Set.indicator_of_mem hs]
      · rw [Set.indicator_of_notMem hs]
        have hnot : ins x₂ y (y ⟨x₁, hx⟩ + h * s) ∉ openTie x₁ x₂ h := fun hm => by
          have h1 := hm.2.2.1; have h2 := hm.2.2.2.1
          simp only [ins, dif_neg hx, dite_true] at h1 h2
          exact hs ⟨by nlinarith, by nlinarith⟩
        simp only [Set.indicator_of_notMem hnot, mul_zero]
    refine Filter.Tendsto.congr' (heq.mono fun _ h => h.symm) ?_
    let envY : ({x : IL × IR // x ≠ x₂} → ℝ) → ℝ := fun y =>
      C0 * Real.exp (-c0 * ∑ z : {x : IL × IR // x ≠ x₂}, (y z - f z.1) ^ 2)
    have henvY_int : Integrable envY volume :=
      (integrable_exp_neg_sq_pi hc0 (fun z : {x : IL × IR // x ≠ x₂} => f z.1)).const_mul C0
    have hdens_le : ∀ y u, gaussDens Sig f (ins x₂ y u) ≤ envY y := fun y u => by
      refine (henv t ⟨le_rfl, le_rfl⟩ (ins x₂ y u)).trans ?_
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hC0.le
      have hsum_le : ∑ z : {x : IL × IR // x ≠ x₂}, (y z - f z.1) ^ 2 ≤
          ∑ x : IL × IR, (ins x₂ y u x - f x) ^ 2 := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x₂)]
        have hsub : ∑ z : {x : IL × IR // x ≠ x₂}, (y z - f z.1) ^ 2 =
            ∑ x ∈ Finset.univ.erase x₂, (ins x₂ y u x - f x) ^ 2 := by
          refine Finset.sum_bij (fun z _ => z.1) (fun z _ => Finset.mem_erase.2 ⟨z.2, Finset.mem_univ _⟩)
            (fun _ _ _ _ h => Subtype.ext h) (fun x hx => ⟨⟨x, (Finset.mem_erase.1 hx).1⟩, Finset.mem_univ _, rfl⟩)
            (fun z _ => by simp [ins, z.2])
        rw [hsub]; linarith [sq_nonneg (ins x₂ y u x₂ - f x₂)]
      nlinarith
    have hinner_tendsto : ∀ᵐ y : {x : IL × IR // x ≠ x₂} → ℝ ∂volume,
        Tendsto (fun h : ℝ => ∫ s : ℝ,
            (Set.Ioo (0 : ℝ) 1).indicator (fun s =>
              gaussDens Sig f (ins x₂ y (y ⟨x₁, hx⟩ + h * s)) *
                (openTie x₁ x₂ h).indicator (fun _ => (1 : ℝ)) (ins x₂ y (y ⟨x₁, hx⟩ + h * s))) s ∂volume)
          (𝓝[>] 0) (𝓝 ((tieSet x₁ x₂ hx).indicator (fun y => gaussDens Sig f (ins x₂ y (y ⟨x₁, hx⟩))) y)) := by
      filter_upwards [compl_mem_ae_iff.2 volume_tieHyperplanes_zero] with y hy
      have hnotie : ∀ a b : {x : IL × IR // x ≠ x₂}, a ≠ b → y a ≠ y b := fun a b hab heq => hy ⟨a, b, hab, heq⟩
      have hlim_int : ∫ s : ℝ, (Set.Ioo (0 : ℝ) 1).indicator
            (fun _ => (tieSet x₁ x₂ hx).indicator (fun y => gaussDens Sig f (ins x₂ y (y ⟨x₁, hx⟩))) y) s ∂volume =
          (tieSet x₁ x₂ hx).indicator (fun y => gaussDens Sig f (ins x₂ y (y ⟨x₁, hx⟩))) y := by
        rw [MeasureTheory.integral_indicator measurableSet_Ioo, setIntegral_const]
        simp [Measure.real, Real.volume_Ioo]
      rw [← hlim_int]
      refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
        (fun s => (Set.Ioo (0 : ℝ) 1).indicator (fun _ => envY y) s) ?_ ?_ ?_ ?_
      · filter_upwards [self_mem_nhdsWithin] with h _
        have hc_ins : Continuous (fun s : ℝ => ins x₂ y (y ⟨x₁, hx⟩ + h * s)) :=
          continuous_pi fun x => by
            by_cases hxx : x = x₂
            · subst hxx; simp only [ins, dif_pos rfl]; exact continuous_const.add (continuous_const.mul continuous_id)
            · simp only [ins, dif_neg hxx]; exact continuous_const
        exact (((continuous_gaussDens Sig f).comp hc_ins).measurable.mul
          ((measurable_const.indicator (isOpen_openTie x₁ x₂ h).measurableSet).comp hc_ins.measurable)).indicator
          measurableSet_Ioo |>.aestronglyMeasurable
      · filter_upwards [self_mem_nhdsWithin] with h _
        filter_upwards with s
        by_cases hs : s ∈ Set.Ioo (0 : ℝ) 1
        · rw [Set.indicator_of_mem hs, Set.indicator_of_mem hs, Real.norm_eq_abs, abs_mul,
            abs_of_nonneg (gaussDens_nonneg hpd f _)]
          have hind : |(openTie x₁ x₂ h).indicator (fun _ => (1 : ℝ)) (ins x₂ y (y ⟨x₁, hx⟩ + h * s))| ≤ 1 := by
            unfold Set.indicator; split_ifs <;> norm_num
          exact (mul_le_of_le_one_right (gaussDens_nonneg hpd f _) hind).trans (hdens_le y _)
        · simp [Set.indicator_of_notMem hs]
      · exact (integrable_indicator_iff measurableSet_Ioo).2
          (integrableOn_const (by simp : volume (Set.Ioo (0 : ℝ) 1) ≠ ⊤))
      · filter_upwards with s
        by_cases hs : s ∈ Set.Ioo (0 : ℝ) 1
        · simp only [Set.indicator_of_mem hs]
          have hd_lim : Tendsto (fun h : ℝ => gaussDens Sig f (ins x₂ y (y ⟨x₁, hx⟩ + h * s)))
              (𝓝[>] 0) (𝓝 (gaussDens Sig f (ins x₂ y (y ⟨x₁, hx⟩)))) := by
            have hc_ins : Continuous (fun h : ℝ => ins x₂ y (y ⟨x₁, hx⟩ + h * s)) :=
              continuous_pi fun x => by
                by_cases hxx : x = x₂
                · subst hxx; simp only [ins, dif_pos rfl]; exact continuous_const.add (continuous_id.mul continuous_const)
                · simp only [ins, dif_neg hxx]; exact continuous_const
            have h0 := ((continuous_gaussDens Sig f).comp hc_ins).tendsto 0
            simpa only [Function.comp_def, zero_mul, add_zero] using h0.mono_left nhdsWithin_le_nhds
          have hi_lim := tendsto_tie_ind hR hnotie hs.1 hs.2
          have hmul := hd_lim.mul hi_lim
          convert hmul using 1
          by_cases hmem : y ∈ tieSet x₁ x₂ hx <;> simp [hmem]
        · simp [Set.indicator_of_notMem hs]
    refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence envY ?_ ?_ henvY_int hinner_tendsto
    · filter_upwards [self_mem_nhdsWithin] with h _
      have hc_ins : Continuous (fun yu : ({x : IL × IR // x ≠ x₂} → ℝ) × ℝ => ins x₂ yu.1 (yu.1 ⟨x₁, hx⟩ + h * yu.2)) :=
        continuous_pi fun x => by
          by_cases hxx : x = x₂
          · rw [hxx]; simp only [ins, dif_pos rfl]
            exact ((continuous_apply (⟨x₁, hx⟩ : {x : IL × IR // x ≠ x₂})).comp continuous_fst).add
              (continuous_const.mul continuous_snd)
          · simp only [ins, dif_neg hxx]
            exact (continuous_apply (⟨x, hxx⟩ : {x : IL × IR // x ≠ x₂})).comp continuous_fst
      have hmeas2 : Measurable (fun yu : ({x : IL × IR // x ≠ x₂} → ℝ) × ℝ =>
          (Set.Ioo (0 : ℝ) 1).indicator (fun s =>
            gaussDens Sig f (ins x₂ yu.1 (yu.1 ⟨x₁, hx⟩ + h * s)) *
              (openTie x₁ x₂ h).indicator (fun _ => (1 : ℝ)) (ins x₂ yu.1 (yu.1 ⟨x₁, hx⟩ + h * s))) yu.2) := by
        have hEq : (fun yu : ({x : IL × IR // x ≠ x₂} → ℝ) × ℝ =>
            (Set.Ioo (0 : ℝ) 1).indicator (fun s =>
              gaussDens Sig f (ins x₂ yu.1 (yu.1 ⟨x₁, hx⟩ + h * s)) *
                (openTie x₁ x₂ h).indicator (fun _ => (1 : ℝ)) (ins x₂ yu.1 (yu.1 ⟨x₁, hx⟩ + h * s))) yu.2) =
            (Set.univ ×ˢ Set.Ioo (0 : ℝ) 1).indicator (fun yu =>
              gaussDens Sig f (ins x₂ yu.1 (yu.1 ⟨x₁, hx⟩ + h * yu.2)) *
                (openTie x₁ x₂ h).indicator (fun _ => (1 : ℝ)) (ins x₂ yu.1 (yu.1 ⟨x₁, hx⟩ + h * yu.2))) := by
          ext ⟨y, s⟩; by_cases hs : s ∈ Set.Ioo (0 : ℝ) 1 <;> simp [hs]
        rw [hEq]
        exact (((continuous_gaussDens Sig f).comp hc_ins).measurable.mul
          ((measurable_const.indicator (isOpen_openTie x₁ x₂ h).measurableSet).comp hc_ins.measurable)).indicator
          (MeasurableSet.univ.prod measurableSet_Ioo)
      exact hmeas2.stronglyMeasurable.integral_prod_right.aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with h _
      filter_upwards with y
      have hle : ∀ s : ℝ, ‖(Set.Ioo (0 : ℝ) 1).indicator (fun s =>
            gaussDens Sig f (ins x₂ y (y ⟨x₁, hx⟩ + h * s)) *
              (openTie x₁ x₂ h).indicator (fun _ => (1 : ℝ)) (ins x₂ y (y ⟨x₁, hx⟩ + h * s))) s‖ ≤
          (Set.Ioo (0 : ℝ) 1).indicator (fun _ => envY y) s := fun s => by
        by_cases hs : s ∈ Set.Ioo (0 : ℝ) 1
        · rw [Set.indicator_of_mem hs, Set.indicator_of_mem hs, Real.norm_eq_abs, abs_mul,
            abs_of_nonneg (gaussDens_nonneg hpd f _)]
          have hind : |(openTie x₁ x₂ h).indicator (fun _ => (1 : ℝ)) (ins x₂ y (y ⟨x₁, hx⟩ + h * s))| ≤ 1 := by
            unfold Set.indicator; split_ifs <;> norm_num
          exact (mul_le_of_le_one_right (gaussDens_nonneg hpd f _) hind).trans (hdens_le y _)
        · simp [Set.indicator_of_notMem hs]
      calc ‖∫ s : ℝ, (Set.Ioo (0 : ℝ) 1).indicator (fun s =>
              gaussDens Sig f (ins x₂ y (y ⟨x₁, hx⟩ + h * s)) *
                (openTie x₁ x₂ h).indicator (fun _ => (1 : ℝ)) (ins x₂ y (y ⟨x₁, hx⟩ + h * s))) s ∂volume‖
          ≤ ∫ s : ℝ, ‖(Set.Ioo (0 : ℝ) 1).indicator (fun s =>
              gaussDens Sig f (ins x₂ y (y ⟨x₁, hx⟩ + h * s)) *
                (openTie x₁ x₂ h).indicator (fun _ => (1 : ℝ)) (ins x₂ y (y ⟨x₁, hx⟩ + h * s))) s‖ ∂volume :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ s : ℝ, (Set.Ioo (0 : ℝ) 1).indicator (fun _ => envY y) s ∂volume :=
            integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
              ((integrable_indicator_iff measurableSet_Ioo).2
                (integrableOn_const (by simp : volume (Set.Ioo (0 : ℝ) 1) ≠ ⊤))) (ae_of_all _ hle)
        _ = envY y := by
            rw [MeasureTheory.integral_indicator measurableSet_Ioo, setIntegral_const]
            simp [Measure.real, Real.volume_Ioo]
  -- Combine over all pairs `(x₁, x₂)`
  refine Filter.Tendsto.congr' (Filter.Eventually.mono self_mem_nhdsWithin fun h hh => (hpart h hh).symm) ?_
  unfold crossingJ
  refine tendsto_finsetSum Finset.univ fun x₁ _ => tendsto_finsetSum Finset.univ fun x₂ _ => ?_
  by_cases hR : x₁.2 ≠ x₂.2
  · simp only [dif_pos hR]
    exact (hpair x₁ x₂ hR).const_mul (P x₁ x₂)
  · simp only [dif_neg hR]; exact tendsto_const_nhds

/-- On `[t₀, t₁] ⊆ [0, 1]` where `Σ_t ≻ 0`, `β * E[avgPair β 1 (H_t) P]` is uniformly bounded and converges
pointwise to `crossingJ P A B f t` as `β → +∞`. -/
private lemma beta_avgPair_tendsto_and_bound (P : IL × IR → IL × IR → ℝ) (hP : ∀ x y, x.2 = y.2 → P x y = 0)
    (A B : Matrix (IL × IR) (Fin (N + 1)) ℝ) (f : IL × IR → ℝ)
    {t₀ t₁ : ℝ} (ht₀ : 0 ≤ t₀) (ht₁ : t₁ ≤ 1) (ht : t₀ ≤ t₁)
    (hpd : ∀ t ∈ Set.Icc t₀ t₁, ((√t • A + √(1 - t) • B) * (√t • A + √(1 - t) • B)ᵀ).PosDef) :
    (∃ K : ℝ, ∀ t ∈ Set.Icc t₀ t₁, ∀ β > 0, |β * ∫ g, avgPair β 1 (Ht A B f t g) P ∂γ| ≤ K) ∧
    (∀ t ∈ Set.Icc t₀ t₁,
      Tendsto (fun β : ℝ => β * ∫ g, avgPair β 1 (Ht A B f t g) P ∂γ) atTop (𝓝 (crossingJ P A B f t))) := by
  obtain ⟨C0, hC0, c0, hc0, henv⟩ := gaussDens_envelope A B f ht₀ ht₁ ht hpd
  let Sigt : ℝ → Matrix (IL × IR) (IL × IR) ℝ := fun t => (√t • A + √(1 - t) • B) * (√t • A + √(1 - t) • B)ᵀ
  let envY : ∀ (x₂ : IL × IR), ({x : IL × IR // x ≠ x₂} → ℝ) → ℝ := fun x₂ y =>
    C0 * Real.exp (-c0 * ∑ z : {x : IL × IR // x ≠ x₂}, (y z - f z.1) ^ 2)
  have henvY_int : ∀ x₂, Integrable (envY x₂) volume := fun x₂ =>
    (integrable_exp_neg_sq_pi hc0 (fun z : {x : IL × IR // x ≠ x₂} => f z.1)).const_mul C0
  have hdens_le : ∀ t ∈ Set.Icc t₀ t₁, ∀ x₂ y u, gaussDens (Sigt t) f (ins x₂ y u) ≤ envY x₂ y :=
    fun t htI x₂ y u => by
      refine (henv t htI (ins x₂ y u)).trans ?_
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hC0.le
      have hsum_le : ∑ z : {x : IL × IR // x ≠ x₂}, (y z - f z.1) ^ 2 ≤
          ∑ x : IL × IR, (ins x₂ y u x - f x) ^ 2 := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x₂)]
        have hsub : ∑ z : {x : IL × IR // x ≠ x₂}, (y z - f z.1) ^ 2 =
            ∑ x ∈ Finset.univ.erase x₂, (ins x₂ y u x - f x) ^ 2 := by
          refine Finset.sum_bij (fun z _ => z.1) (fun z _ => Finset.mem_erase.2 ⟨z.2, Finset.mem_univ _⟩)
            (fun _ _ _ _ h => Subtype.ext h) (fun x hx => ⟨⟨x, (Finset.mem_erase.1 hx).1⟩, Finset.mem_univ _, rfl⟩)
            (fun z _ => by simp [ins, z.2])
        rw [hsub]; linarith [sq_nonneg (ins x₂ y u x₂ - f x₂)]
      nlinarith
  -- Change-of-variables formula for each pair `(x₁, x₂)` with `x₁.2 ≠ x₂.2`
  have hpair_eq : ∀ t ∈ Set.Icc t₀ t₁, ∀ β > 0, ∀ (x₁ x₂ : IL × IR) (hR : x₁.2 ≠ x₂.2),
      let hx : x₁ ≠ x₂ := fun he => hR (congrArg Prod.snd he)
      β * ∫ g, wt β 1 (Ht A B f t g) x₁ * wt β 1 (Ht A B f t g) x₂ ∂γ =
        ∫ y : {x : IL × IR // x ≠ x₂} → ℝ, ∫ v : ℝ,
          gaussDens (Sigt t) f (ins x₂ y (y ⟨x₁, hx⟩ + v / β)) *
            (wt β 1 (ins x₂ y (y ⟨x₁, hx⟩ + v / β)) x₁ * wt β 1 (ins x₂ y (y ⟨x₁, hx⟩ + v / β)) x₂) ∂volume ∂volume := by
    intro t htI β hβ x₁ x₂ hR hx
    set M := √t • A + √(1 - t) • B
    have hHt : ∀ g, Ht A B f t g = M *ᵥ g + f := fun g => by simp [Ht, M, add_mulVec, smul_mulVec]
    simp_rw [hHt]
    have hc_wt : Continuous (fun H : IL × IR → ℝ => wt β 1 H x₁ * wt β 1 H x₂) :=
      ((contDiff_wt (β := β) (m := 1) x₁).continuous).mul ((contDiff_wt (β := β) (m := 1) x₂).continuous)
    rw [integral_affine_gaussPi M f (hpd t htI) hc_wt.aestronglyMeasurable]
    have hint_H : Integrable (fun H : IL × IR → ℝ => gaussDens (Sigt t) f H * (wt β 1 H x₁ * wt β 1 H x₂)) volume := by
      refine ((integrable_exp_neg_sq_pi hc0 f).const_mul C0).mono'
        ((continuous_gaussDens (Sigt t) f).mul hc_wt).aestronglyMeasurable (ae_of_all _ fun H => ?_)
      have hwt_nn : 0 ≤ wt β 1 H x₁ * wt β 1 H x₂ := by
        unfold wt; exact mul_nonneg (mul_nonneg (pw_pos _ _ _ _).le (om_pos _ _ _ _).le)
          (mul_nonneg (pw_pos _ _ _ _).le (om_pos _ _ _ _).le)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (gaussDens_nonneg (hpd t htI) f H), abs_of_nonneg hwt_nn]
      have hle1 : wt β 1 H x₁ * wt β 1 H x₂ ≤ 1 := (wt_pair_le_exp hβ H x₁ x₂).trans (Real.exp_le_one_iff.2 (by linarith [abs_nonneg (β * (H x₂ - H x₁))]))
      exact (mul_le_of_le_one_right (gaussDens_nonneg (hpd t htI) f H) hle1).trans (henv t htI H)
    rw [integral_split_coord x₂ hint_H, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    dsimp only
    have h1 := MeasureTheory.integral_add_left_eq_self (μ := volume)
      (fun u => gaussDens (Sigt t) f (ins x₂ y u) * (wt β 1 (ins x₂ y u) x₁ * wt β 1 (ins x₂ y u) x₂)) (y ⟨x₁, hx⟩)
    rw [← h1]
    have h2 := Measure.integral_comp_div
      (fun u => gaussDens (Sigt t) f (ins x₂ y (y ⟨x₁, hx⟩ + u)) *
        (wt β 1 (ins x₂ y (y ⟨x₁, hx⟩ + u)) x₁ * wt β 1 (ins x₂ y (y ⟨x₁, hx⟩ + u)) x₂)) β
    rw [abs_of_pos hβ, smul_eq_mul] at h2
    exact h2.symm
  -- Split `avgPair` into pairs
  have havg_eq : ∀ t ∈ Set.Icc t₀ t₁, ∀ β > 0,
      β * ∫ g, avgPair β 1 (Ht A B f t g) P ∂γ =
        ∑ x₁ : IL × IR, ∑ x₂ : IL × IR,
          if x₁.2 ≠ x₂.2 then P x₁ x₂ * (β * ∫ g, wt β 1 (Ht A B f t g) x₁ * wt β 1 (Ht A B f t g) x₂ ∂γ) else 0 := by
    intro t htI β hβ
    have hint_pair : ∀ x₁ x₂ : IL × IR,
        Integrable (fun g => wt β 1 (Ht A B f t g) x₁ * wt β 1 (Ht A B f t g) x₂) γ := fun x₁ x₂ => by
      have hcHt : Continuous (fun g : Fin (N + 1) → ℝ => Ht A B f t g) := by
        unfold Ht
        exact (((contMV A).const_smul (√t)).add ((contMV B).const_smul (√(1 - t)))).add continuous_const
      refine (integrable_const (1 : ℝ)).mono'
        ((((contDiff_wt (β := β) (m := 1) x₁).continuous.mul (contDiff_wt (β := β) (m := 1) x₂).continuous).comp
          hcHt).aestronglyMeasurable)
        (ae_of_all _ fun g => ?_)
      have hwt_nn : 0 ≤ wt β 1 (Ht A B f t g) x₁ * wt β 1 (Ht A B f t g) x₂ := by
        unfold wt; exact mul_nonneg (mul_nonneg (pw_pos _ _ _ _).le (om_pos _ _ _ _).le)
          (mul_nonneg (pw_pos _ _ _ _).le (om_pos _ _ _ _).le)
      rw [Real.norm_eq_abs, abs_of_nonneg hwt_nn]
      exact (wt_pair_le_exp hβ _ x₁ x₂).trans (Real.exp_le_one_iff.2 (by linarith [abs_nonneg (β * (Ht A B f t g x₂ - Ht A B f t g x₁))]))
    have hdef : ∀ g, avgPair β 1 (Ht A B f t g) P =
        ∑ x₁ : IL × IR, ∑ x₂ : IL × IR,
          if x₁.2 ≠ x₂.2 then P x₁ x₂ * (wt β 1 (Ht A B f t g) x₁ * wt β 1 (Ht A B f t g) x₂) else 0 := fun g => by
      unfold avgPair
      refine Finset.sum_congr rfl fun x₁ _ => Finset.sum_congr rfl fun x₂ _ => ?_
      by_cases hR : x₁.2 = x₂.2
      · simp [hR, hP x₁ x₂ hR]
      · simp [hR]; ring
    simp_rw [hdef]
    rw [integral_finsetSum _ fun x₁ _ => integrable_finsetSum _ fun x₂ _ => by
      by_cases hR : x₁.2 ≠ x₂.2
      · simp only [if_pos hR]; exact (hint_pair x₁ x₂).const_mul _
      · simp only [if_neg hR]; exact integrable_zero _ _ _]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x₁ _ => ?_
    rw [integral_finsetSum _ fun x₂ _ => by
      by_cases hR : x₁.2 ≠ x₂.2
      · simp only [if_pos hR]; exact (hint_pair x₁ x₂).const_mul _
      · simp only [if_neg hR]; exact integrable_zero _ _ _]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x₂ _ => ?_
    by_cases hR : x₁.2 ≠ x₂.2
    · simp only [if_pos hR, integral_const_mul]; ring
    · simp [hR]
  -- Pointwise bound on each pair integrand: `≤ envY x₂ y * exp(-|v|)`
  have hpt_le : ∀ t ∈ Set.Icc t₀ t₁, ∀ β > 0, ∀ (x₁ x₂ : IL × IR) (hR : x₁.2 ≠ x₂.2)
      (y : {x : IL × IR // x ≠ x₂} → ℝ) (v : ℝ),
      let hx : x₁ ≠ x₂ := fun he => hR (congrArg Prod.snd he)
      ‖gaussDens (Sigt t) f (ins x₂ y (y ⟨x₁, hx⟩ + v / β)) *
        (wt β 1 (ins x₂ y (y ⟨x₁, hx⟩ + v / β)) x₁ * wt β 1 (ins x₂ y (y ⟨x₁, hx⟩ + v / β)) x₂)‖ ≤
      envY x₂ y * Real.exp (-|v|) := fun t htI β hβ x₁ x₂ hR y v => by
    intro hx
    have hnn1 := gaussDens_nonneg (hpd t htI) f (ins x₂ y (y ⟨x₁, hx⟩ + v / β))
    have hnn2 : 0 ≤ wt β 1 (ins x₂ y (y ⟨x₁, hx⟩ + v / β)) x₁ * wt β 1 (ins x₂ y (y ⟨x₁, hx⟩ + v / β)) x₂ := by
      unfold wt; exact mul_nonneg (mul_nonneg (pw_pos _ _ _ _).le (om_pos _ _ _ _).le)
        (mul_nonneg (pw_pos _ _ _ _).le (om_pos _ _ _ _).le)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hnn1 hnn2)]
    have hwt := wt_pair_le_exp hβ (ins x₂ y (y ⟨x₁, hx⟩ + v / β)) x₁ x₂
    have hdiff : β * (ins x₂ y (y ⟨x₁, hx⟩ + v / β) x₂ - ins x₂ y (y ⟨x₁, hx⟩ + v / β) x₁) = v := by
      simp only [ins, dite_true, dif_neg hx]
      rw [add_sub_cancel_left, mul_div_cancel₀ v hβ.ne']
    rw [hdiff] at hwt
    exact mul_le_mul (hdens_le t htI x₂ y _) hwt hnn2 (mul_nonneg hC0.le (Real.exp_nonneg _))
  -- (1) Uniform bound
  refine ⟨⟨∑ x₁ : IL × IR, ∑ x₂ : IL × IR, |P x₁ x₂| * ((∫ y, envY x₂ y ∂volume) * (∫ v, Real.exp (-|v|) ∂volume)),
      fun t htI β hβ => ?_⟩, fun t htI => ?_⟩
  · rw [havg_eq t htI β hβ]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x₁ _ => ?_)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x₂ _ => ?_)
    by_cases hR : x₁.2 ≠ x₂.2
    · rw [if_pos hR, abs_mul, hpair_eq t htI β hβ x₁ x₂ hR]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      have hx : x₁ ≠ x₂ := fun he => hR (congrArg Prod.snd he)
      have hinner : ∀ y : {x : IL × IR // x ≠ x₂} → ℝ,
          ‖∫ v : ℝ, gaussDens (Sigt t) f (ins x₂ y (y ⟨x₁, hx⟩ + v / β)) *
            (wt β 1 (ins x₂ y (y ⟨x₁, hx⟩ + v / β)) x₁ *
              wt β 1 (ins x₂ y (y ⟨x₁, hx⟩ + v / β)) x₂) ∂volume‖ ≤
          envY x₂ y * ∫ v : ℝ, Real.exp (-|v|) ∂volume := fun y => by
        calc ‖∫ v : ℝ, gaussDens (Sigt t) f (ins x₂ y (y ⟨x₁, hx⟩ + v / β)) *
              (wt β 1 (ins x₂ y (y ⟨x₁, hx⟩ + v / β)) x₁ *
                wt β 1 (ins x₂ y (y ⟨x₁, hx⟩ + v / β)) x₂) ∂volume‖
            ≤ ∫ v : ℝ, ‖gaussDens (Sigt t) f (ins x₂ y (y ⟨x₁, hx⟩ + v / β)) *
              (wt β 1 (ins x₂ y (y ⟨x₁, hx⟩ + v / β)) x₁ *
                wt β 1 (ins x₂ y (y ⟨x₁, hx⟩ + v / β)) x₂)‖ ∂volume := norm_integral_le_integral_norm _
          _ ≤ ∫ v, envY x₂ y * Real.exp (-|v|) ∂volume :=
              integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _) (integrable_exp_neg_abs.const_mul _)
                (ae_of_all _ fun v => hpt_le t htI β hβ x₁ x₂ hR y v)
          _ = envY x₂ y * ∫ v, Real.exp (-|v|) ∂volume := integral_const_mul _ _
      rw [← Real.norm_eq_abs]
      calc ‖∫ y : {x : IL × IR // x ≠ x₂} → ℝ, ∫ v : ℝ, gaussDens (Sigt t) f (ins x₂ y (y ⟨x₁, hx⟩ + v / β)) *
            (wt β 1 (ins x₂ y (y ⟨x₁, hx⟩ + v / β)) x₁ *
              wt β 1 (ins x₂ y (y ⟨x₁, hx⟩ + v / β)) x₂) ∂volume ∂volume‖
          ≤ ∫ y : {x : IL × IR // x ≠ x₂} → ℝ, ‖∫ v : ℝ, gaussDens (Sigt t) f (ins x₂ y (y ⟨x₁, hx⟩ + v / β)) *
            (wt β 1 (ins x₂ y (y ⟨x₁, hx⟩ + v / β)) x₁ *
              wt β 1 (ins x₂ y (y ⟨x₁, hx⟩ + v / β)) x₂) ∂volume‖ ∂volume := norm_integral_le_integral_norm _
        _ ≤ ∫ y, envY x₂ y * ∫ v, Real.exp (-|v|) ∂volume ∂volume :=
            integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _) ((henvY_int x₂).mul_const _)
              (ae_of_all _ hinner)
        _ = (∫ y, envY x₂ y ∂volume) * ∫ v, Real.exp (-|v|) ∂volume := integral_mul_const _ _
    · rw [if_neg hR, abs_zero]
      exact mul_nonneg (abs_nonneg _) (mul_nonneg (integral_nonneg fun _ => by dsimp [envY]; positivity)
        (integral_nonneg fun _ => (Real.exp_pos _).le))
  -- (2) Pointwise convergence as `β → +∞`
  · refine Filter.Tendsto.congr' ((Filter.eventually_gt_atTop (0 : ℝ)).mono fun β hβ => (havg_eq t htI β hβ).symm) ?_
    unfold crossingJ
    refine tendsto_finsetSum Finset.univ fun x₁ _ => tendsto_finsetSum Finset.univ fun x₂ _ => ?_
    by_cases hR : x₁.2 ≠ x₂.2
    · simp only [dif_pos hR, if_pos hR]
      refine Filter.Tendsto.const_mul (P x₁ x₂) ?_
      have hx : x₁ ≠ x₂ := fun he => hR (congrArg Prod.snd he)
      refine Filter.Tendsto.congr' ((Filter.eventually_gt_atTop (0 : ℝ)).mono fun β hβ =>
        (hpair_eq t htI β hβ x₁ x₂ hR).symm) ?_
      have hinner_lim : ∀ᵐ y : {x : IL × IR // x ≠ x₂} → ℝ ∂volume,
          Tendsto (fun β : ℝ => ∫ v : ℝ,
              gaussDens (Sigt t) f (ins x₂ y (y ⟨x₁, hx⟩ + v / β)) *
                (wt β 1 (ins x₂ y (y ⟨x₁, hx⟩ + v / β)) x₁ * wt β 1 (ins x₂ y (y ⟨x₁, hx⟩ + v / β)) x₂) ∂volume)
            atTop (𝓝 ((tieSet x₁ x₂ hx).indicator (fun y => gaussDens (Sigt t) f (ins x₂ y (y ⟨x₁, hx⟩))) y)) := by
        filter_upwards [compl_mem_ae_iff.2 volume_tieHyperplanes_zero] with y hy
        have hnotie : ∀ a b : {x : IL × IR // x ≠ x₂}, a ≠ b → y a ≠ y b := fun a b hab heq => hy ⟨a, b, hab, heq⟩
        have hlim_eq : ∫ v : ℝ, (tieSet x₁ x₂ hx).indicator
              (fun y => gaussDens (Sigt t) f (ins x₂ y (y ⟨x₁, hx⟩)) * (Real.exp (-v) / (1 + Real.exp (-v)) ^ 2)) y ∂volume =
            (tieSet x₁ x₂ hx).indicator (fun y => gaussDens (Sigt t) f (ins x₂ y (y ⟨x₁, hx⟩))) y := by
          by_cases hmem : y ∈ tieSet x₁ x₂ hx
          · simp only [Set.indicator_of_mem hmem, integral_const_mul, integral_logistic_deriv, mul_one]
          · simp [Set.indicator_of_notMem hmem]
        rw [← hlim_eq]
        refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
          (fun v => envY x₂ y * Real.exp (-|v|)) ?_ ?_ (integrable_exp_neg_abs.const_mul _) ?_
        · filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with β _
          have hc_ins : Continuous (fun v : ℝ => ins x₂ y (y ⟨x₁, hx⟩ + v / β)) :=
            continuous_pi fun x => by
              by_cases hxx : x = x₂
              · subst hxx; simp only [ins, dif_pos rfl]; exact continuous_const.add (continuous_id.div_const β)
              · simp only [ins, dif_neg hxx]; exact continuous_const
          exact (((continuous_gaussDens (Sigt t) f).comp hc_ins).mul
            ((((contDiff_wt (β := β) (m := 1) x₁).continuous).comp hc_ins).mul
              (((contDiff_wt (β := β) (m := 1) x₂).continuous).comp hc_ins))).aestronglyMeasurable
        · filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with β hβ
          exact ae_of_all _ fun v => hpt_le t htI β hβ x₁ x₂ hR y v
        · filter_upwards with v
          have hd_lim : Tendsto (fun β : ℝ => gaussDens (Sigt t) f (ins x₂ y (y ⟨x₁, hx⟩ + v / β)))
              atTop (𝓝 (gaussDens (Sigt t) f (ins x₂ y (y ⟨x₁, hx⟩)))) := by
            have hdiv0 : Tendsto (fun β : ℝ => v / β) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
            have hins_lim : Tendsto (fun β : ℝ => ins x₂ y (y ⟨x₁, hx⟩ + v / β)) atTop (𝓝 (ins x₂ y (y ⟨x₁, hx⟩))) :=
              tendsto_pi_nhds.2 fun x => by
                by_cases hxx : x = x₂
                · subst hxx; simp only [ins, dif_pos rfl]; simpa using hdiv0.const_add (y ⟨x₁, hx⟩)
                · simp only [ins, dif_neg hxx]; exact tendsto_const_nhds
            exact ((continuous_gaussDens (Sigt t) f).tendsto _).comp hins_lim
          have hw_lim := tendsto_wt_pair hR hnotie v
          have hmul := hd_lim.mul hw_lim
          convert hmul using 1
          by_cases hmem : y ∈ tieSet x₁ x₂ hx <;> simp [hmem]
      refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
        (fun y => envY x₂ y * ∫ v : ℝ, Real.exp (-|v|) ∂volume) ?_ ?_ ((henvY_int x₂).mul_const _) hinner_lim
      · filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with β _
        have hc_ins : Continuous (fun yv : ({x : IL × IR // x ≠ x₂} → ℝ) × ℝ => ins x₂ yv.1 (yv.1 ⟨x₁, hx⟩ + yv.2 / β)) :=
          continuous_pi fun x => by
            by_cases hxx : x = x₂
            · rw [hxx]; simp only [ins, dif_pos rfl]
              exact ((continuous_apply (⟨x₁, hx⟩ : {x : IL × IR // x ≠ x₂})).comp continuous_fst).add (continuous_snd.div_const β)
            · simp only [ins, dif_neg hxx]
              exact (continuous_apply (⟨x, hxx⟩ : {x : IL × IR // x ≠ x₂})).comp continuous_fst
        have hc2 : Continuous (fun yv : ({x : IL × IR // x ≠ x₂} → ℝ) × ℝ =>
            gaussDens (Sigt t) f (ins x₂ yv.1 (yv.1 ⟨x₁, hx⟩ + yv.2 / β)) *
              (wt β 1 (ins x₂ yv.1 (yv.1 ⟨x₁, hx⟩ + yv.2 / β)) x₁ *
                wt β 1 (ins x₂ yv.1 (yv.1 ⟨x₁, hx⟩ + yv.2 / β)) x₂)) :=
          ((continuous_gaussDens (Sigt t) f).comp hc_ins).mul
            ((((contDiff_wt (β := β) (m := 1) x₁).continuous).comp hc_ins).mul
              (((contDiff_wt (β := β) (m := 1) x₂).continuous).comp hc_ins))
        exact hc2.stronglyMeasurable.integral_prod_right.aestronglyMeasurable
      · filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with β hβ
        filter_upwards with y
        calc ‖∫ v, _ ∂volume‖ ≤ ∫ v, ‖_‖ ∂volume := norm_integral_le_integral_norm _
          _ ≤ ∫ v, envY x₂ y * Real.exp (-|v|) ∂volume :=
              integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _) (integrable_exp_neg_abs.const_mul _)
                (ae_of_all _ fun v => hpt_le t htI β hβ x₁ x₂ hR y v)
          _ = envY x₂ y * ∫ v, Real.exp (-|v|) ∂volume := integral_const_mul _ _
    · simp only [dif_neg hR, if_neg hR]; exact tendsto_const_nhds

/-- Unified crossing identity on `[t₀, t₁] ⊆ [0, 1]` where `Σ_t ≻ 0`. -/
private lemma crossing_on_Icc [Nontrivial IR] {N : ℕ}
    (A B : Matrix (IL × IR) (Fin (N + 1)) ℝ) (f : IL × IR → ℝ)
    (hAB : A * Bᵀ = 0) (n c : ℝ) (P : IL × IR → IL × IR → ℝ)
    (hD : ∀ x y, (A * Aᵀ - B * Bᵀ) x y = n * P x y - c)
    (hP : ∀ x y, x.2 = y.2 → P x y = 0)
    {t₀ t₁ : ℝ} (ht₀ : 0 ≤ t₀) (ht₁ : t₁ ≤ 1) (ht : t₀ ≤ t₁)
    (hpd : ∀ t ∈ Set.Icc t₀ t₁, ((√t • A + √(1 - t) • B) * (√t • A + √(1 - t) • B)ᵀ).PosDef) :
    ∫ g, Vmm (Ht A B f t₁ g) ∂(gaussPi (N + 1)) - ∫ g, Vmm (Ht A B f t₀ g) ∂(gaussPi (N + 1)) =
      n / 2 * ∫ t in t₀..t₁, crossingJ P A B f t := by
  -- For every `β > 0`, `rsb` on `[t₀, t₁]`:
  have hrsb : ∀ β > 0,
      ∫ g, Fnest β 1 (Ht A B f t₁ g) ∂(gaussPi (N + 1)) - ∫ g, Fnest β 1 (Ht A B f t₀ g) ∂(gaussPi (N + 1)) =
        n / 2 * ∫ t in t₀..t₁, β * ∫ g, avgPair β 1 (Ht A B f t g) P ∂(gaussPi (N + 1)) := fun β hβ => by
    have hcont := (prop_rsb A B f hβ.ne' one_ne_zero hAB).1.mono (Set.Icc_subset_Icc ht₀ ht₁)
    have hderiv : ∀ t ∈ Set.Ioo t₀ t₁,
        HasDerivAt (fun t => ∫ g, Fnest β 1 (Ht A B f t g) ∂(gaussPi (N + 1)))
          (β * n * 1 / 2 * ∫ g, avgPair β 1 (Ht A B f t g) P ∂(gaussPi (N + 1))) t := fun t htI =>
      prop_rsb_shell A B f hβ.ne' one_ne_zero hAB n c P hD hP ⟨lt_of_le_of_lt ht₀ htI.1, lt_of_lt_of_le htI.2 ht₁⟩
    have hint : IntervalIntegrable (fun t => β * n * 1 / 2 * ∫ g, avgPair β 1 (Ht A B f t g) P ∂(gaussPi (N + 1)))
        volume t₀ t₁ :=
      (continuous_const.mul (continuous_EavgPair A B f P)).intervalIntegrable t₀ t₁
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht hcont hderiv hint
    rw [← hftc, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ => by ring
  -- LHS limit as `β → +∞` via `Fnest_bounds`
  have hlhs_t : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      Tendsto (fun β : ℝ => ∫ g, Fnest β 1 (Ht A B f t g) ∂(gaussPi (N + 1)))
        atTop (𝓝 (∫ g, Vmm (Ht A B f t g) ∂(gaussPi (N + 1)))) := fun t htI => by
    set C_err := max (Real.log (Fintype.card IR)) (Real.log (Fintype.card IL))
    have hdiff : ∀ᶠ β : ℝ in atTop,
        |∫ g, Fnest β 1 (Ht A B f t g) ∂(gaussPi (N + 1)) - ∫ g, Vmm (Ht A B f t g) ∂(gaussPi (N + 1))| ≤ C_err / β := by
      filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with β hβ
      have hVint := integrable_Vmm (f := f) one_pos one_pos (√t • A + √(1 - t) • B)
      have hFint : Integrable (fun g => Fnest β 1 ((√t • A + √(1 - t) • B) *ᵥ g + f)) (gaussPi (N + 1)) :=
        integrable_Fnest hβ one_pos
          ((contMV (√t • A + √(1 - t) • B)).add continuous_const).aestronglyMeasurable hVint
      have hHt : ∀ g, Ht A B f t g = (√t • A + √(1 - t) • B) *ᵥ g + f := fun g => by
        simp [Ht, add_mulVec, smul_mulVec]
      simp_rw [hHt]
      rw [← MeasureTheory.integral_sub hFint hVint]
      calc |∫ g, (Fnest β 1 ((√t • A + √(1 - t) • B) *ᵥ g + f) - Vmm ((√t • A + √(1 - t) • B) *ᵥ g + f)) ∂(gaussPi (N + 1))|
          ≤ ∫ g, |Fnest β 1 ((√t • A + √(1 - t) • B) *ᵥ g + f) - Vmm ((√t • A + √(1 - t) • B) *ᵥ g + f)| ∂(gaussPi (N + 1)) :=
            abs_integral_le_integral_abs
        _ ≤ ∫ _g, C_err / β ∂(gaussPi (N + 1)) := by
            refine integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _) (integrable_const _) (ae_of_all _ fun g => ?_)
            have hb := Fnest_bounds hβ one_pos ((√t • A + √(1 - t) • B) *ᵥ g + f)
            rw [mul_one] at hb
            rw [abs_le]
            constructor
            · have : Real.log (Fintype.card IR) / β ≤ C_err / β := div_le_div_of_nonneg_right (le_max_left _ _) hβ.le
              linarith [hb.1]
            · have : Real.log (Fintype.card IL) / β ≤ C_err / β := div_le_div_of_nonneg_right (le_max_right _ _) hβ.le
              linarith [hb.2]
        _ = C_err / β := by simp [probReal_univ]
    have h0 : Tendsto (fun β : ℝ => C_err / β) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
    simp_rw [← Real.norm_eq_abs] at hdiff
    exact tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero' (Filter.Eventually.of_forall fun _ => norm_nonneg _) hdiff h0)
  have hlhs : Tendsto (fun β : ℝ => ∫ g, Fnest β 1 (Ht A B f t₁ g) ∂(gaussPi (N + 1)) -
        ∫ g, Fnest β 1 (Ht A B f t₀ g) ∂(gaussPi (N + 1)))
      atTop (𝓝 (∫ g, Vmm (Ht A B f t₁ g) ∂(gaussPi (N + 1)) - ∫ g, Vmm (Ht A B f t₀ g) ∂(gaussPi (N + 1)))) :=
    (hlhs_t t₁ ⟨ht₀.trans ht, ht₁⟩).sub (hlhs_t t₀ ⟨ht₀, ht.trans ht₁⟩)
  -- RHS limit as `β → +∞` via dominated convergence on `[t₀, t₁]`
  obtain ⟨⟨K, hK⟩, hpt⟩ := beta_avgPair_tendsto_and_bound P hP A B f ht₀ ht₁ ht hpd
  have hrhs_int : Tendsto (fun β : ℝ => ∫ t in t₀..t₁, β * ∫ g, avgPair β 1 (Ht A B f t g) P ∂(gaussPi (N + 1)))
      atTop (𝓝 (∫ t in t₀..t₁, crossingJ P A B f t)) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => K) ?_ ?_
      intervalIntegrable_const ?_
    · filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with β _
      exact (continuous_const.mul (continuous_EavgPair A B f P)).aestronglyMeasurable
    · filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with β hβ
      filter_upwards with t htI
      rw [Set.uIoc_of_le ht] at htI
      exact hK t ⟨htI.1.le, htI.2⟩ β hβ
    · filter_upwards with t htI
      rw [Set.uIoc_of_le ht] at htI
      exact hpt t ⟨htI.1.le, htI.2⟩
  have hrhs : Tendsto (fun β : ℝ => n / 2 * ∫ t in t₀..t₁, β * ∫ g, avgPair β 1 (Ht A B f t g) P ∂(gaussPi (N + 1)))
      atTop (𝓝 (n / 2 * ∫ t in t₀..t₁, crossingJ P A B f t)) :=
    hrhs_int.const_mul (n / 2)
  exact tendsto_nhds_unique hlhs (hrhs.congr' ((Filter.eventually_gt_atTop (0 : ℝ)).mono fun β hβ => (hrsb β hβ).symm))

/-- **`prop:crossing`**: under non-degeneracy, for each `t ∈ (0,1)` the limit
`J(t) = lim_{h↓0} h⁻¹ E[Π(x₁*, x₂*) 1{G_t < h}]` exists, and
`E V₁ − E V₀ = (n/2) ∫₀¹ J(t) dt` (improper at both ends). -/
theorem prop_crossing [Nontrivial IR] {n p : ℝ} (hn : 0 < n) (hp : 0 < p) {QL QR : Matrix k k ℝ}
    {Lc : IL → Matrix ι k ℝ} {Rc : IR → Matrix κ k ℝ} (hL : ∀ L, OnShell n QL (Lc L))
    (hR : ∀ R, OnShell p QR (Rc R)) (h : GaussRep A B n p QL QR Lc Rc) (hnd : NonDegen A B) :
    ∃ J : ℝ → ℝ,
      (∀ t ∈ Set.Ioo (0 : ℝ) 1,
        Tendsto (tieRatio f (Pi2 n p QL QR Lc Rc) A B t) (𝓝[>] 0) (𝓝 (J t))) ∧
      Tendsto (fun q : ℝ × ℝ => n / 2 * ∫ t in q.1..q.2, J t) (𝓝[>] 0 ×ˢ 𝓝[<] 1)
        (𝓝 (∫ g, Vmm (A *ᵥ g + f) ∂γ - ∫ g, Vmm (B *ᵥ g + f) ∂γ)) := by
  refine ⟨crossingJ (Pi2 n p QL QR Lc Rc) A B f, fun t ht =>
    tendsto_tieRatio (Pi2 n p QL QR Lc Rc) A B f ht.1.le ht.2.le (hnd t ht), ?_⟩
  have hD := shell_D hn.ne' hp.ne' h
  have hP := Pi2_shared (n := n) (QL := QL) (Lc := Lc) hp.ne' hR
  have h1 : ∀ g, Ht A B f 1 g = A *ᵥ g + f := fun g => by simp [Ht]
  have h0 : ∀ g, Ht A B f 0 g = B *ᵥ g + f := fun g => by simp [Ht]
  have hcont := continuous_EVmm (A := A) (B := B) f
  have hlim1 : Tendsto (fun q : ℝ × ℝ => ∫ g, Vmm (Ht A B f q.2 g) ∂γ) (𝓝[>] 0 ×ˢ 𝓝[<] 1)
      (𝓝 (∫ g, Vmm (A *ᵥ g + f) ∂γ)) := by
    have hc1 : ContinuousWithinAt (fun t => ∫ g, Vmm (Ht A B f t g) ∂γ) (Set.Icc 0 1) 1 := hcont 1 ⟨zero_le_one, le_rfl⟩
    have hlt : Tendsto (fun t => ∫ g, Vmm (Ht A B f t g) ∂γ) (𝓝[<] 1) (𝓝 (∫ g, Vmm (Ht A B f 1 g) ∂γ)) :=
      hc1.tendsto.mono_left (le_inf nhdsWithin_le_nhds
        (Filter.le_principal_iff.2 (Filter.Eventually.mono (Ioo_mem_nhdsLT zero_lt_one) fun _ hx => ⟨hx.1.le, hx.2.le⟩)))
    simp_rw [h1] at hlt
    exact hlt.comp tendsto_snd
  have hlim0 : Tendsto (fun q : ℝ × ℝ => ∫ g, Vmm (Ht A B f q.1 g) ∂γ) (𝓝[>] 0 ×ˢ 𝓝[<] 1)
      (𝓝 (∫ g, Vmm (B *ᵥ g + f) ∂γ)) := by
    have hc0 : ContinuousWithinAt (fun t => ∫ g, Vmm (Ht A B f t g) ∂γ) (Set.Icc 0 1) 0 := hcont 0 ⟨le_rfl, zero_le_one⟩
    have hgt : Tendsto (fun t => ∫ g, Vmm (Ht A B f t g) ∂γ) (𝓝[>] 0) (𝓝 (∫ g, Vmm (Ht A B f 0 g) ∂γ)) :=
      hc0.tendsto.mono_left (le_inf nhdsWithin_le_nhds
        (Filter.le_principal_iff.2 (Filter.Eventually.mono (Ioo_mem_nhdsGT zero_lt_one) fun _ hx => ⟨hx.1.le, hx.2.le⟩)))
    simp_rw [h0] at hgt
    exact hgt.comp tendsto_fst
  refine (hlim1.sub hlim0).congr' ?_
  have hev : ∀ᶠ q : ℝ × ℝ in 𝓝[>] 0 ×ˢ 𝓝[<] 1, q.1 ∈ Set.Ioo (0 : ℝ) (1 / 2) ∧ q.2 ∈ Set.Ioo (1 / 2 : ℝ) 1 :=
    Filter.prod_mem_prod (Ioo_mem_nhdsGT (by norm_num)) (Ioo_mem_nhdsLT (by norm_num))
  filter_upwards [hev] with q ⟨hq1, hq2⟩
  exact crossing_on_Icc A B f h.indep n (n * frob QL QR) (Pi2 n p QL QR Lc Rc) hD hP
    hq1.1.le hq2.2.le (by linarith [hq1.2, hq2.1])
    fun t ht => hnd t ⟨lt_of_lt_of_le hq1.1 ht.1, lt_of_le_of_lt ht.2 hq2.2⟩

/-- **`rem:crossing-size`, first bullet**: non-degeneracy at one `t` forces `|I_L||I_R| ≤ N + 1`, the number of
Gaussian coordinates (`np + (n+p)k` in the concrete model). -/
theorem crossing_size_card {t : ℝ} (hnd : ((√t • A + √(1 - t) • B) * (√t • A + √(1 - t) • B)ᵀ).PosDef) :
    Fintype.card (IL × IR) ≤ N + 1 := by
  set M := √t • A + √(1 - t) • B
  calc Fintype.card (IL × IR) = (M * Mᵀ).rank := (rank_of_isUnit _ hnd.isUnit).symm
    _ ≤ M.rank := rank_mul_le_left _ _
    _ ≤ Fintype.card (Fin (N + 1)) := rank_le_card_width M
    _ = N + 1 := Fintype.card_fin _

lemma frob_sum_right {m l ι' : Type*} [Fintype m] [Fintype l] (X : Matrix m l ℝ) (s : Finset ι')
    (Y : ι' → Matrix m l ℝ) : frob X (∑ i ∈ s, Y i) = ∑ i ∈ s, frob X (Y i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [frob]
  | insert j s hj ih => rw [Finset.sum_insert hj, Finset.sum_insert hj, frob_add_right, ih]

/-- `Σ_{R,R'} c_R c_{R'} ⟨X, R_Rᵀ R_{R'}⟩ = ⟨X, (Σ c R)ᵀ (Σ c R)⟩`. -/
lemma frob_gram_comb {κ' : Type*} [Fintype κ'] (X : Matrix k k ℝ) (c : IR → ℝ) (Rc : IR → Matrix κ' k ℝ) :
    ∑ R, ∑ R', c R * c R' * frob X ((Rc R)ᵀ * Rc R') =
      frob X ((∑ R, c R • Rc R)ᵀ * ∑ R, c R • Rc R) := by
  rw [transpose_sum, Matrix.sum_mul, frob_sum_right]
  refine Finset.sum_congr rfl fun R _ => ?_
  rw [Matrix.mul_sum, frob_sum_right]
  refine Finset.sum_congr rfl fun R' _ => ?_
  rw [transpose_smul, Matrix.smul_mul, Matrix.mul_smul, frob_smul_right, frob_smul_right]; ring

/-- **`rem:crossing-size`, second bullet**: if the points of `I_R` are affinely dependent
(`Σ c_R R = 0`, `Σ c_R = 0`, `c ≠ 0`), the covariance of `H_t − f` is singular for every `t`. -/
theorem crossing_size_affine {n p : ℝ} {QL QR : Matrix k k ℝ} {Lc : IL → Matrix ι k ℝ} {Rc : IR → Matrix κ k ℝ}
    (h : GaussRep A B n p QL QR Lc Rc) {c : IR → ℝ} (hc0 : c ≠ 0) (hc1 : ∑ R, c R = 0)
    (hc2 : ∑ R, c R • Rc R = 0) (t : ℝ) :
    ¬ ((√t • A + √(1 - t) • B) * (√t • A + √(1 - t) • B)ᵀ).PosDef := by
  classical
  intro hpd
  obtain ⟨L0⟩ := (inferInstance : Nonempty IL)
  set v : IL × IR → ℝ := fun x => if x.1 = L0 then c x.2 else 0
  have hv : v ≠ 0 := fun h0 => hc0 (funext fun R => by simpa [v] using congrFun h0 (L0, R))
  have hBA : B * Aᵀ = 0 := by rw [← transpose_transpose (B * Aᵀ), transpose_mul, transpose_transpose, h.indep,
    transpose_zero]
  have hcov : (√t • A + √(1 - t) • B) * (√t • A + √(1 - t) • B)ᵀ =
      (√t * √t) • (A * Aᵀ) + (√(1 - t) * √(1 - t)) • (B * Bᵀ) := by
    simp only [transpose_add, transpose_smul, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
      h.indep, hBA, smul_zero, add_zero, zero_add, smul_smul]
  -- the quadratic form of `v` against `(x, y) ↦ K (x.2) (y.2)` reduces to the `L₀` block
  have hred : ∀ K : Matrix (IL × IR) (IL × IR) ℝ, v ⬝ᵥ (K *ᵥ v) = ∑ R, ∑ R', c R * c R' * K (L0, R) (L0, R') := by
    intro K
    simp only [dotProduct, mulVec, v, Fintype.sum_prod_type, ite_mul, zero_mul, Finset.mul_sum, mul_ite,
      mul_zero]
    rw [Finset.sum_eq_single L0 (fun x _ hx => by simp [hx]) (by simp)]
    refine Finset.sum_congr rfl fun R _ => ?_
    rw [Finset.sum_eq_single L0 (fun x _ hx => by simp [hx]) (by simp)]
    simp only [ite_true]
    exact Finset.sum_congr rfl fun R' _ => by ring
  have hZ : v ⬝ᵥ ((A * Aᵀ) *ᵥ v) = 0 := by
    rw [hred]
    simp only [h.covZ]
    have := frob_gram_comb ((Lc L0)ᵀ * Lc L0) c Rc
    rw [hc2, Matrix.mul_zero, show frob ((Lc L0)ᵀ * Lc L0) (0 : Matrix k k ℝ) = 0 by simp [frob]] at this
    calc ∑ R, ∑ R', c R * c R' * (p⁻¹ * frob ((Lc L0)ᵀ * Lc L0) ((Rc R)ᵀ * Rc R'))
        = p⁻¹ * ∑ R, ∑ R', c R * c R' * frob ((Lc L0)ᵀ * Lc L0) ((Rc R)ᵀ * Rc R') := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun R _ => by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun R' _ => by ring
      _ = 0 := by rw [this, mul_zero]
  have hPsi : v ⬝ᵥ ((B * Bᵀ) *ᵥ v) = 0 := by
    rw [hred]
    simp only [h.covPsi]
    have := frob_gram_comb QL c Rc
    rw [hc2, Matrix.mul_zero, show frob QL (0 : Matrix k k ℝ) = 0 by simp [frob]] at this
    have hcc : ∑ R, ∑ R', c R * c R' = 0 := by
      simp_rw [← Finset.mul_sum, hc1, mul_zero, Finset.sum_const_zero]
    calc ∑ R, ∑ R', c R * c R' * (n / p * frob QL ((Rc R)ᵀ * Rc R') + frob QR ((Lc L0)ᵀ * Lc L0))
        = n / p * (∑ R, ∑ R', c R * c R' * frob QL ((Rc R)ᵀ * Rc R')) +
            (∑ R, ∑ R', c R * c R') * frob QR ((Lc L0)ᵀ * Lc L0) := by
          rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun R _ => by
            rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun R' _ => by ring
      _ = 0 := by rw [this, hcc]; ring
  have hpos := (posDef_iff_dotProduct_mulVec.1 hpd).2 hv
  rw [star_trivial, hcov, add_mulVec, smul_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul,
    dotProduct_smul, hZ, hPsi] at hpos
  simp at hpos

/-- **`rem:crossing-size`, the jitter bound**: for an independent standard Gaussian jitter `ξ = Cg`
(`CCᵀ = I`), `E|V(H + ηξ) − V(H)| ≤ η √(2 log(2|I_L||I_R|))`. -/
theorem jitter_value_le {C : Matrix (IL × IR) (Fin (N + 1)) ℝ} (hC : C * Cᵀ = 1) {η : ℝ} (hη : 0 ≤ η)
    (H : (Fin (N + 1) → ℝ) → IL × IR → ℝ) :
    ∫ g, |Vmm (H g + η • (C *ᵥ g)) - Vmm (H g)| ∂γ ≤
      η * √(2 * log (2 * Fintype.card (IL × IR))) := by
  set Mx : (Fin (N + 1) → ℝ) → ℝ := fun g => univ.sup' univ_nonempty fun x => |(C *ᵥ g) x|
  have hpt : ∀ g, |Vmm (H g + η • (C *ᵥ g)) - Vmm (H g)| ≤ η * Mx g := fun g => by
    refine (abs_Vmm_sub_le _ _).trans (Finset.sup'_le _ _ fun x _ => ?_)
    rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg hη]
    exact mul_le_mul_of_nonneg_left (Finset.le_sup' (fun x => |(C *ᵥ g) x|) (Finset.mem_univ x)) hη
  have hMi : Integrable Mx γ := by
    refine (integrable_finsetSum (univ : Finset (IL × IR))
      (f := fun x g => |(fun j => C x j) ⬝ᵥ g|) fun x _ => integrable_abs_linform _).mono'
      (Continuous.finset_sup'_apply univ_nonempty fun x _ =>
        (show Continuous fun g : Fin (N + 1) → ℝ => ∑ j, C x j * g j by fun_prop).abs).aestronglyMeasurable
      (Filter.Eventually.of_forall fun g => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg ((abs_nonneg _).trans (Finset.le_sup' (fun x => |(C *ᵥ g) x|)
      (Finset.mem_univ (Classical.arbitrary _))))]
    exact Finset.sup'_le _ _ fun x _ => Finset.single_le_sum (f := fun x => |(fun j => C x j) ⬝ᵥ g|)
      (fun x _ => abs_nonneg _) (Finset.mem_univ x)
  have hmax := gauss_max_le C zero_le_one fun x => by rw [hC, one_apply_eq, one_pow]
  calc ∫ g, |Vmm (H g + η • (C *ᵥ g)) - Vmm (H g)| ∂γ ≤ ∫ g, η * Mx g ∂γ :=
        integral_mono_of_nonneg (Filter.Eventually.of_forall fun g => abs_nonneg _) (hMi.const_mul η)
          (Filter.Eventually.of_forall hpt)
    _ = η * ∫ g, Mx g ∂γ := integral_const_mul _ _
    _ ≤ η * (1 * √(2 * log (2 * Fintype.card (IL × IR)))) := mul_le_mul_of_nonneg_left hmax hη
    _ = _ := by ring

private lemma sum_fin_three_blocks {N : ℕ} (F : Fin (3 * N + 2 + 1) → ℝ) :
    ∑ j : Fin (3 * N + 2 + 1), F j =
      (∑ j : Fin (N + 1), F ⟨j.1, by omega⟩) +
      (∑ j : Fin (N + 1), F ⟨j.1 + (N + 1), by omega⟩) +
      (∑ j : Fin (N + 1), F ⟨j.1 + 2 * (N + 1), by omega⟩) := by
  have heq : 3 * N + 2 + 1 = ((N + 1) + (N + 1)) + (N + 1) := by omega
  let e : Fin (3 * N + 2 + 1) ≃ Fin (((N + 1) + (N + 1)) + (N + 1)) := finCongr heq
  rw [← Equiv.sum_comp e.symm, Fin.sum_univ_add, Fin.sum_univ_add]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·)
    (Finset.sum_congr rfl fun j _ => congrArg F (Fin.ext (by simp [e])))
    (Finset.sum_congr rfl fun j _ => congrArg F (Fin.ext (by simp [e]))))
    (Finset.sum_congr rfl fun j _ => congrArg F (Fin.ext (by simp [e]; omega)))

/-- **`rem:crossing-size`, the jittered identity**: with an independent jitter `ηCg` (`CCᵀ = I`,
`ACᵀ = BCᵀ = 0`), not interpolated, the identity of `prop:crossing` holds for the jittered problem for all non-empty
finite index sets (no non-degeneracy hypothesis), and
`E V₁ − E V₀ = lim_{η↓0} (n/2) ∫₀¹ J_η(t) dt`. -/
theorem prop_crossing_jitter [Nontrivial IR] {n p : ℝ} (hn : 0 < n) (hp : 0 < p) {QL QR : Matrix k k ℝ}
    {Lc : IL → Matrix ι k ℝ} {Rc : IR → Matrix κ k ℝ} (hL : ∀ L, OnShell n QL (Lc L))
    (hR : ∀ R, OnShell p QR (Rc R)) (h : GaussRep A B n p QL QR Lc Rc) {C : Matrix (IL × IR) (Fin (N + 1)) ℝ}
    (hC : C * Cᵀ = 1) (hAC : A * Cᵀ = 0) (hBC : B * Cᵀ = 0) :
    ∃ J : ℝ → ℝ → ℝ,
      (∀ η > 0, ∀ t ∈ Set.Ioo (0 : ℝ) 1, Tendsto (fun h => h⁻¹ * ∫ g,
          Pi2 n p QL QR Lc Rc (xstar1 (Ht A B f t g + η • (C *ᵥ g))) (xstar2 (Ht A B f t g + η • (C *ᵥ g))) *
            (Set.Iio h).indicator (fun _ => (1 : ℝ)) (spacing (Ht A B f t g + η • (C *ᵥ g))) ∂γ)
        (𝓝[>] 0) (𝓝 (J η t))) ∧
      Tendsto (fun η => n / 2 * ∫ t in (0 : ℝ)..1, J η t) (𝓝[>] 0)
        (𝓝 (∫ g, Vmm (A *ᵥ g + f) ∂γ - ∫ g, Vmm (B *ᵥ g + f) ∂γ)) := by
  let Aη : ℝ → Matrix (IL × IR) (Fin (3 * N + 2 + 1)) ℝ := fun η x j =>
    if h1 : j.1 < N + 1 then A x ⟨j.1, h1⟩
    else if h2 : j.1 < 2 * (N + 1) then η * C x ⟨j.1 - (N + 1), by omega⟩
    else 0
  let Bη : ℝ → Matrix (IL × IR) (Fin (3 * N + 2 + 1)) ℝ := fun η x j =>
    if h1 : j.1 < N + 1 then B x ⟨j.1, h1⟩
    else if h2 : j.1 < 2 * (N + 1) then 0
    else η * C x ⟨j.1 - 2 * (N + 1), by omega⟩
  have hABη : ∀ η, Aη η * (Bη η)ᵀ = 0 := fun η => by
    ext x y
    simp only [Matrix.mul_apply, transpose_apply, Matrix.zero_apply]
    rw [sum_fin_three_blocks]
    have h1 : ∑ j : Fin (N + 1), Aη η x ⟨j.1, by omega⟩ * Bη η y ⟨j.1, by omega⟩ = (A * Bᵀ) x y := by
      simp only [Aη, Bη, Matrix.mul_apply, transpose_apply]
      exact Finset.sum_congr rfl fun j _ => by simp [j.2, Fin.eta]
    have h2 : ∑ j : Fin (N + 1), Aη η x ⟨j.1 + (N + 1), by omega⟩ * Bη η y ⟨j.1 + (N + 1), by omega⟩ = 0 :=
      Finset.sum_eq_zero fun j _ => by
        simp only [Aη, Bη, show ¬ j.1 + (N + 1) < N + 1 by omega, dite_false,
          show j.1 + (N + 1) < 2 * (N + 1) by omega, dite_true, mul_zero]
    have h3 : ∑ j : Fin (N + 1), Aη η x ⟨j.1 + 2 * (N + 1), by omega⟩ * Bη η y ⟨j.1 + 2 * (N + 1), by omega⟩ = 0 :=
      Finset.sum_eq_zero fun j _ => by
        simp only [Aη, Bη, show ¬ j.1 + 2 * (N + 1) < N + 1 by omega, dite_false,
          show ¬ j.1 + 2 * (N + 1) < 2 * (N + 1) by omega, zero_mul]
    rw [h1, h2, h3, h.indep]; simp
  have hAAη : ∀ η, Aη η * (Aη η)ᵀ = A * Aᵀ + (η ^ 2) • (1 : Matrix (IL × IR) (IL × IR) ℝ) := fun η => by
    ext x y
    simp only [Matrix.mul_apply, transpose_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    rw [sum_fin_three_blocks]
    have h1 : ∑ j : Fin (N + 1), Aη η x ⟨j.1, by omega⟩ * Aη η y ⟨j.1, by omega⟩ = (A * Aᵀ) x y := by
      simp only [Aη, Matrix.mul_apply, transpose_apply]
      exact Finset.sum_congr rfl fun j _ => by simp [j.2, Fin.eta]
    have h2 : ∑ j : Fin (N + 1), Aη η x ⟨j.1 + (N + 1), by omega⟩ * Aη η y ⟨j.1 + (N + 1), by omega⟩ =
        η ^ 2 * (1 : Matrix (IL × IR) (IL × IR) ℝ) x y := by
      rw [← hC, Matrix.mul_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [Aη, transpose_apply, show ¬ j.1 + (N + 1) < N + 1 by omega, dite_false,
        show j.1 + (N + 1) < 2 * (N + 1) by omega, dite_true, Nat.add_sub_cancel, Fin.eta]
      ring
    have h3 : ∑ j : Fin (N + 1), Aη η x ⟨j.1 + 2 * (N + 1), by omega⟩ * Aη η y ⟨j.1 + 2 * (N + 1), by omega⟩ = 0 :=
      Finset.sum_eq_zero fun j _ => by
        simp only [Aη, show ¬ j.1 + 2 * (N + 1) < N + 1 by omega, dite_false,
          show ¬ j.1 + 2 * (N + 1) < 2 * (N + 1) by omega, mul_zero]
    rw [h1, h2, h3, add_zero]; rfl
  have hBBη : ∀ η, Bη η * (Bη η)ᵀ = B * Bᵀ + (η ^ 2) • (1 : Matrix (IL × IR) (IL × IR) ℝ) := fun η => by
    ext x y
    simp only [Matrix.mul_apply, transpose_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    rw [sum_fin_three_blocks]
    have h1 : ∑ j : Fin (N + 1), Bη η x ⟨j.1, by omega⟩ * Bη η y ⟨j.1, by omega⟩ = (B * Bᵀ) x y := by
      simp only [Bη, Matrix.mul_apply, transpose_apply]
      exact Finset.sum_congr rfl fun j _ => by simp [j.2, Fin.eta]
    have h2 : ∑ j : Fin (N + 1), Bη η x ⟨j.1 + (N + 1), by omega⟩ * Bη η y ⟨j.1 + (N + 1), by omega⟩ = 0 :=
      Finset.sum_eq_zero fun j _ => by
        simp only [Bη, show ¬ j.1 + (N + 1) < N + 1 by omega, dite_false,
          show j.1 + (N + 1) < 2 * (N + 1) by omega, dite_true, mul_zero]
    have h3 : ∑ j : Fin (N + 1), Bη η x ⟨j.1 + 2 * (N + 1), by omega⟩ * Bη η y ⟨j.1 + 2 * (N + 1), by omega⟩ =
        η ^ 2 * (1 : Matrix (IL × IR) (IL × IR) ℝ) x y := by
      rw [← hC, Matrix.mul_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [Bη, transpose_apply, show ¬ j.1 + 2 * (N + 1) < N + 1 by omega, dite_false,
        show ¬ j.1 + 2 * (N + 1) < 2 * (N + 1) by omega, Nat.add_sub_cancel, Fin.eta]
      ring
    rw [h1, h2, h3, add_zero]; rfl
  have hcov_eq : ∀ η, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      (√t • Aη η + √(1 - t) • Bη η) * (√t • Aη η + √(1 - t) • Bη η)ᵀ =
      (√t • A + √(1 - t) • B + η • C) * (√t • A + √(1 - t) • B + η • C)ᵀ := fun η t ht => by
    have hBA : B * Aᵀ = 0 := by rw [← transpose_transpose (B * Aᵀ), transpose_mul, transpose_transpose, h.indep, transpose_zero]
    have hBAη : Bη η * (Aη η)ᵀ = 0 := by rw [← transpose_transpose (Bη η * (Aη η)ᵀ), transpose_mul, transpose_transpose, hABη η, transpose_zero]
    have hCA : C * Aᵀ = 0 := by rw [← transpose_transpose (C * Aᵀ), transpose_mul, transpose_transpose, hAC, transpose_zero]
    have hCB : C * Bᵀ = 0 := by rw [← transpose_transpose (C * Bᵀ), transpose_mul, transpose_transpose, hBC, transpose_zero]
    have h1 : (√t • Aη η + √(1 - t) • Bη η) * (√t • Aη η + √(1 - t) • Bη η)ᵀ =
        t • (A * Aᵀ) + (1 - t) • (B * Bᵀ) + (η ^ 2) • 1 := by
      simp only [transpose_add, transpose_smul, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
        hABη η, hBAη, smul_zero, add_zero, zero_add, smul_smul, Real.mul_self_sqrt ht.1,
        Real.mul_self_sqrt (by linarith [ht.2] : 0 ≤ 1 - t), hAAη η, hBBη η, smul_add]
      ext x y; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      rw [← mul_assoc (√t) (√t), Real.mul_self_sqrt ht.1,
        ← mul_assoc (√(1 - t)) (√(1 - t)), Real.mul_self_sqrt (by linarith [ht.2])]
      ring
    have h2 : (√t • A + √(1 - t) • B + η • C) * (√t • A + √(1 - t) • B + η • C)ᵀ =
        t • (A * Aᵀ) + (1 - t) • (B * Bᵀ) + (η ^ 2) • 1 := by
      simp only [transpose_add, transpose_smul, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
        h.indep, hBA, hAC, hCA, hBC, hCB, hC, smul_zero, add_zero, zero_add, smul_smul, Real.mul_self_sqrt ht.1,
        Real.mul_self_sqrt (by linarith [ht.2] : 0 ≤ 1 - t), sq]
    rw [h1, h2]
  have hpdη : ∀ η > 0, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ((√t • Aη η + √(1 - t) • Bη η) * (√t • Aη η + √(1 - t) • Bη η)ᵀ).PosDef := fun η hη t ht => by
    have hBAη : Bη η * (Aη η)ᵀ = 0 := by rw [← transpose_transpose (Bη η * (Aη η)ᵀ), transpose_mul, transpose_transpose, hABη η, transpose_zero]
    have heq : (√t • Aη η + √(1 - t) • Bη η) * (√t • Aη η + √(1 - t) • Bη η)ᵀ =
        (√t • A + √(1 - t) • B) * (√t • A + √(1 - t) • B)ᵀ + (η ^ 2) • 1 := by
      rw [hcov_eq η t ht]
      have hCA : C * Aᵀ = 0 := by rw [← transpose_transpose (C * Aᵀ), transpose_mul, transpose_transpose, hAC, transpose_zero]
      have hCB : C * Bᵀ = 0 := by rw [← transpose_transpose (C * Bᵀ), transpose_mul, transpose_transpose, hBC, transpose_zero]
      simp only [transpose_add, transpose_smul, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
        hAC, hCA, hBC, hCB, hC, smul_zero, add_zero, zero_add, smul_smul, sq]
    rw [heq]
    have hpsd1 : ((√t • A + √(1 - t) • B) * (√t • A + √(1 - t) • B)ᵀ).PosSemidef := by
      simpa [conjTranspose_eq_transpose_of_trivial] using posSemidef_self_mul_conjTranspose (√t • A + √(1 - t) • B)
    have hpd2 : ((η ^ 2) • (1 : Matrix (IL × IR) (IL × IR) ℝ)).PosDef :=
      (PosDef.one (n := IL × IR) (R := ℝ)).smul (sq_pos_of_pos hη)
    rw [posDef_iff_dotProduct_mulVec]
    refine ⟨hpsd1.isHermitian.add hpd2.isHermitian, fun w hw => ?_⟩
    rw [add_mulVec, dotProduct_add]
    have h1 := hpsd1.dotProduct_mulVec_nonneg w
    have h2 := (posDef_iff_dotProduct_mulVec.1 hpd2).2 hw
    linarith
  -- Same law for `Ht (Aη η) (Bη η) f t` and `Ht A B f t + η • (C *ᵥ ·)`
  have hlaw : ∀ η > 0, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      (gaussPi (3 * N + 2 + 1)).map (fun g => Ht (Aη η) (Bη η) f t g) =
      Measure.map (fun g => Ht A B f t g + η • (C *ᵥ g)) γ := fun η hη t ht => by
    have h1 : (fun g => Ht (Aη η) (Bη η) f t g) = fun g => (√t • Aη η + √(1 - t) • Bη η) *ᵥ g + f := by
      ext g x; simp [Ht, add_mulVec, smul_mulVec]
    have h2 : (fun g => Ht A B f t g + η • (C *ᵥ g)) = fun g => (√t • A + √(1 - t) • B + η • C) *ᵥ g + f := by
      ext g x; simp [Ht, add_mulVec, smul_mulVec]; ring
    rw [h1, h2, map_affine_gaussPi_eq_withDensity _ f (hpdη η hη t ht),
      map_affine_gaussPi_eq_withDensity _ f (hcov_eq η t ht ▸ hpdη η hη t ht), hcov_eq η t ht]
  let P := Pi2 n p QL QR Lc Rc
  refine ⟨fun η t => crossingJ P (Aη η) (Bη η) f t, ?_, ?_⟩
  · -- First display: tie ratio limit for each `η > 0`, `t ∈ (0, 1)`
    intro η hη t ht
    have htI : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2.le⟩
    have heq : ∀ h' > 0,
        h'⁻¹ * ∫ g, P (xstar1 (Ht A B f t g + η • (C *ᵥ g))) (xstar2 (Ht A B f t g + η • (C *ᵥ g))) *
          (Set.Iio h').indicator (fun _ => (1 : ℝ)) (spacing (Ht A B f t g + η • (C *ᵥ g))) ∂γ =
        tieRatio f P (Aη η) (Bη η) t h' := fun h' hh' => by
      unfold tieRatio
      congr 1
      let Fh : (IL × IR → ℝ) → ℝ := fun H => P (xstar1 H) (xstar2 H) * (Set.Iio h').indicator (fun _ => (1 : ℝ)) (spacing H)
      have hmeas : AEStronglyMeasurable Fh (volume.withDensity (fun H => ENNReal.ofReal
          (gaussDens ((√t • Aη η + √(1 - t) • Bη η) * (√t • Aη η + √(1 - t) • Bη η)ᵀ) f H))) := by
        have hae : Fh =ᵐ[volume.withDensity (fun H => ENNReal.ofReal
            (gaussDens ((√t • Aη η + √(1 - t) • Bη η) * (√t • Aη η + √(1 - t) • Bη η)ᵀ) f H))]
            fun H => ∑ x₁ : IL × IR, ∑ x₂ : IL × IR,
              if x₁.2 ≠ x₂.2 then P x₁ x₂ * (openTie x₁ x₂ h').indicator (fun _ => (1 : ℝ)) H else 0 := by
          have hnull := withDensity_absolutelyContinuous volume
            (fun H => ENNReal.ofReal (gaussDens ((√t • Aη η + √(1 - t) • Bη η) * (√t • Aη η + √(1 - t) • Bη η)ᵀ) f H))
            (volume_tieHyperplanes_zero (α := IL × IR))
          filter_upwards [compl_mem_ae_iff.2 hnull] with H hH
          have hnotie : ∀ a b : IL × IR, a ≠ b → H a ≠ H b := fun a b hab heq => hH ⟨a, b, hab, heq⟩
          have hRne12 : (xstar1 H).2 ≠ (xstar2 H).2 := (R2star_ne H).symm
          rw [Finset.sum_eq_single (xstar1 H) (fun x₁ _ hx₁ => Finset.sum_eq_zero fun x₂ _ => by
                split_ifs with hR
                · rw [Set.indicator_of_notMem (fun hm => hx₁ ((openTie_iff_of_notie hnotie hR).1 hm).1.symm), mul_zero]
                · rfl) (by simp)]
          rw [Finset.sum_eq_single (xstar2 H) (fun x₂ _ hx₂ => by
                split_ifs with hR
                · rw [Set.indicator_of_notMem (fun hm => hx₂ ((openTie_iff_of_notie hnotie hR).1 hm).2.1.symm), mul_zero]
                · rfl) (by simp)]
          rw [if_pos hRne12]
          dsimp only [Fh]
          by_cases hsp : spacing H < h'
          · rw [Set.indicator_of_mem hsp, Set.indicator_of_mem ((openTie_iff_of_notie hnotie hRne12).2 ⟨rfl, rfl, hsp⟩)]
          · rw [Set.indicator_of_notMem hsp, Set.indicator_of_notMem (fun hm => hsp ((openTie_iff_of_notie hnotie hRne12).1 hm).2.2)]
        refine (Finset.measurable_sum _ fun x₁ _ => Finset.measurable_sum _ fun x₂ _ => ?_).aestronglyMeasurable.congr hae.symm
        by_cases hR : x₁.2 ≠ x₂.2
        · simp only [if_pos hR]; exact measurable_const.mul (measurable_const.indicator (isOpen_openTie x₁ x₂ h').measurableSet)
        · simp only [if_neg hR]; exact measurable_const
      have h1 : ∀ g, Ht (Aη η) (Bη η) f t g = (√t • Aη η + √(1 - t) • Bη η) *ᵥ g + f := fun g => by
        ext x; simp [Ht, add_mulVec, smul_mulVec]
      have h2 : ∀ g, Ht A B f t g + η • (C *ᵥ g) = (√t • A + √(1 - t) • B + η • C) *ᵥ g + f := fun g => by
        ext x; simp [Ht, add_mulVec, smul_mulVec]; ring
      change ∫ g, Fh (Ht A B f t g + η • (C *ᵥ g)) ∂γ = ∫ g, Fh (Ht (Aη η) (Bη η) f t g) ∂(gaussPi (3 * N + 2 + 1))
      simp_rw [h1, h2]
      rw [integral_affine_gaussPi _ f (hpdη η hη t htI) hmeas,
        integral_affine_gaussPi _ f (hcov_eq η t htI ▸ hpdη η hη t htI) (hcov_eq η t htI ▸ hmeas), hcov_eq η t htI]
    exact (tendsto_tieRatio P (Aη η) (Bη η) f ht.1.le ht.2.le (hpdη η hη t htI)).congr'
      (Filter.Eventually.mono self_mem_nhdsWithin fun h' hh' => (heq h' hh').symm)
  · -- Second display: `η ↓ 0` limit via `crossing_on_Icc` on `[0, 1]` + `jitter_value_le`
    have hD := shell_D hn.ne' hp.ne' h
    have hP := Pi2_shared (n := n) (QL := QL) (Lc := Lc) hp.ne' hR
    have hDη : ∀ η x y, (Aη η * (Aη η)ᵀ - Bη η * (Bη η)ᵀ) x y = n * P x y - n * frob QL QR := fun η x y => by
      have : Aη η * (Aη η)ᵀ - Bη η * (Bη η)ᵀ = A * Aᵀ - B * Bᵀ := by rw [hAAη η, hBBη η]; abel
      rw [this]; exact hD x y
    have hdiff : ∀ᶠ η : ℝ in 𝓝[>] 0,
        |(n / 2 * ∫ t in (0 : ℝ)..1, crossingJ P (Aη η) (Bη η) f t) -
          (∫ g, Vmm (A *ᵥ g + f) ∂γ - ∫ g, Vmm (B *ᵥ g + f) ∂γ)| ≤
        2 * η * √(2 * Real.log (2 * Fintype.card (IL × IR))) := by
      filter_upwards [self_mem_nhdsWithin] with η hη
      have hcr := crossing_on_Icc (Aη η) (Bη η) f (hABη η) n (n * frob QL QR) P (hDη η) hP
        le_rfl le_rfl zero_le_one (hpdη η hη)
      rw [← hcr]
      have hV1 : ∫ g, Vmm (Ht (Aη η) (Bη η) f 1 g) ∂(gaussPi (3 * N + 2 + 1)) =
          ∫ g, Vmm (A *ᵥ g + f + η • (C *ᵥ g)) ∂γ := by
        have hc1 : Continuous (fun g => Ht (Aη η) (Bη η) f 1 g) := by
          have : (fun g => Ht (Aη η) (Bη η) f 1 g) = fun g => (Aη η) *ᵥ g + f := by ext g x; simp [Ht]
          rw [this]; exact (contMV (Aη η)).add continuous_const
        have hc2 : Continuous (fun g => Ht A B f 1 g + η • (C *ᵥ g)) := by
          have : (fun g => Ht A B f 1 g + η • (C *ᵥ g)) = fun g => (A + η • C) *ᵥ g + f := by
            ext g x; simp [Ht, add_mulVec, smul_mulVec]; ring
          rw [this]; exact (contMV (A + η • C)).add continuous_const
        have h1 : ∫ g, Vmm (Ht (Aη η) (Bη η) f 1 g) ∂(gaussPi (3 * N + 2 + 1)) =
            ∫ H, Vmm H ∂((gaussPi (3 * N + 2 + 1)).map (fun g => Ht (Aη η) (Bη η) f 1 g)) :=
          (MeasureTheory.integral_map hc1.aemeasurable continuous_Vmm.aestronglyMeasurable).symm
        have h2 : ∫ g, Vmm (Ht A B f 1 g + η • (C *ᵥ g)) ∂γ =
            ∫ H, Vmm H ∂(Measure.map (fun g => Ht A B f 1 g + η • (C *ᵥ g)) γ) :=
          (MeasureTheory.integral_map hc2.aemeasurable continuous_Vmm.aestronglyMeasurable).symm
        rw [h1, hlaw η hη 1 ⟨zero_le_one, le_rfl⟩, ← h2]
        congr 1; ext g; simp [Ht]
      have hV0 : ∫ g, Vmm (Ht (Aη η) (Bη η) f 0 g) ∂(gaussPi (3 * N + 2 + 1)) =
          ∫ g, Vmm (B *ᵥ g + f + η • (C *ᵥ g)) ∂γ := by
        have hc1 : Continuous (fun g => Ht (Aη η) (Bη η) f 0 g) := by
          have : (fun g => Ht (Aη η) (Bη η) f 0 g) = fun g => (Bη η) *ᵥ g + f := by ext g x; simp [Ht]
          rw [this]; exact (contMV (Bη η)).add continuous_const
        have hc2 : Continuous (fun g => Ht A B f 0 g + η • (C *ᵥ g)) := by
          have : (fun g => Ht A B f 0 g + η • (C *ᵥ g)) = fun g => (B + η • C) *ᵥ g + f := by
            ext g x; simp [Ht, add_mulVec, smul_mulVec]; ring
          rw [this]; exact (contMV (B + η • C)).add continuous_const
        have h1 : ∫ g, Vmm (Ht (Aη η) (Bη η) f 0 g) ∂(gaussPi (3 * N + 2 + 1)) =
            ∫ H, Vmm H ∂((gaussPi (3 * N + 2 + 1)).map (fun g => Ht (Aη η) (Bη η) f 0 g)) :=
          (MeasureTheory.integral_map hc1.aemeasurable continuous_Vmm.aestronglyMeasurable).symm
        have h2 : ∫ g, Vmm (Ht A B f 0 g + η • (C *ᵥ g)) ∂γ =
            ∫ H, Vmm H ∂(Measure.map (fun g => Ht A B f 0 g + η • (C *ᵥ g)) γ) :=
          (MeasureTheory.integral_map hc2.aemeasurable continuous_Vmm.aestronglyMeasurable).symm
        rw [h1, hlaw η hη 0 ⟨le_rfl, zero_le_one⟩, ← h2]
        congr 1; ext g; simp [Ht]
      rw [hV1, hV0]
      have hj1 := jitter_value_le hC hη.le (fun g => A *ᵥ g + f)
      have hj0 := jitter_value_le hC hη.le (fun g => B *ᵥ g + f)
      have hi1 : Integrable (fun g => Vmm (A *ᵥ g + f + η • (C *ᵥ g))) γ := by
        have heq : ∀ g, A *ᵥ g + f + η • (C *ᵥ g) = (A + η • C) *ᵥ g + f := fun g => by
          ext x; simp [add_mulVec, smul_mulVec]; ring
        simp_rw [heq]; exact integrable_Vmm (f := f) one_pos one_pos (A + η • C)
      have hi1' : Integrable (fun g => Vmm (A *ᵥ g + f)) γ := integrable_Vmm (f := f) one_pos one_pos A
      have hi0 : Integrable (fun g => Vmm (B *ᵥ g + f + η • (C *ᵥ g))) γ := by
        have heq : ∀ g, B *ᵥ g + f + η • (C *ᵥ g) = (B + η • C) *ᵥ g + f := fun g => by
          ext x; simp [add_mulVec, smul_mulVec]; ring
        simp_rw [heq]; exact integrable_Vmm (f := f) one_pos one_pos (B + η • C)
      have hi0' : Integrable (fun g => Vmm (B *ᵥ g + f)) γ := integrable_Vmm (f := f) one_pos one_pos B
      have hd1 : |∫ g, Vmm (A *ᵥ g + f + η • (C *ᵥ g)) ∂γ - ∫ g, Vmm (A *ᵥ g + f) ∂γ| ≤
          η * √(2 * Real.log (2 * Fintype.card (IL × IR))) := by
        rw [← MeasureTheory.integral_sub hi1 hi1']
        exact abs_integral_le_integral_abs.trans hj1
      have hd0 : |∫ g, Vmm (B *ᵥ g + f + η • (C *ᵥ g)) ∂γ - ∫ g, Vmm (B *ᵥ g + f) ∂γ| ≤
          η * √(2 * Real.log (2 * Fintype.card (IL × IR))) := by
        rw [← MeasureTheory.integral_sub hi0 hi0']
        exact abs_integral_le_integral_abs.trans hj0
      have hsplit : (∫ g, Vmm (A *ᵥ g + f + η • (C *ᵥ g)) ∂γ - ∫ g, Vmm (B *ᵥ g + f + η • (C *ᵥ g)) ∂γ) -
          (∫ g, Vmm (A *ᵥ g + f) ∂γ - ∫ g, Vmm (B *ᵥ g + f) ∂γ) =
          (∫ g, Vmm (A *ᵥ g + f + η • (C *ᵥ g)) ∂γ - ∫ g, Vmm (A *ᵥ g + f) ∂γ) -
          (∫ g, Vmm (B *ᵥ g + f + η • (C *ᵥ g)) ∂γ - ∫ g, Vmm (B *ᵥ g + f) ∂γ) := by ring
      rw [hsplit]
      linarith [abs_sub (∫ g, Vmm (A *ᵥ g + f + η • (C *ᵥ g)) ∂γ - ∫ g, Vmm (A *ᵥ g + f) ∂γ)
        (∫ g, Vmm (B *ᵥ g + f + η • (C *ᵥ g)) ∂γ - ∫ g, Vmm (B *ᵥ g + f) ∂γ)]
    have hlim0 : Tendsto (fun η : ℝ => 2 * η * √(2 * Real.log (2 * Fintype.card (IL × IR)))) (𝓝[>] 0) (𝓝 0) := by
      have hc : Continuous (fun η : ℝ => 2 * η * √(2 * Real.log (2 * Fintype.card (IL × IR)))) := by fun_prop
      simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    simp_rw [← Real.norm_eq_abs] at hdiff
    exact tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero' (Filter.Eventually.of_forall fun _ => norm_nonneg _) hdiff hlim0)

/-- The tie ratio is bounded by `P̄ h⁻¹ P(G < h)` (no measurability of the event is needed). -/
lemma abs_tieRatio_le [Nontrivial IR] {P : IL × IR → IL × IR → ℝ} {Pbar : ℝ} (hP : ∀ x y, |P x y| ≤ Pbar)
    (t : ℝ) {h : ℝ} (hh : 0 < h) :
    |tieRatio f P A B t h| ≤ Pbar * (h⁻¹ * (γ {g | spacing (Ht A B f t g) < h}).toReal) := by
  have hP0 : 0 ≤ Pbar := (abs_nonneg _).trans (hP (Classical.arbitrary _) (Classical.arbitrary _))
  set S := {g : Fin (N + 1) → ℝ | spacing (Ht A B f t g) < h}
  have hint : |∫ g, P (xstar1 (Ht A B f t g)) (xstar2 (Ht A B f t g)) *
      (Set.Iio h).indicator (fun _ => (1 : ℝ)) (spacing (Ht A B f t g)) ∂γ| ≤ Pbar * (γ S).toReal := by
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_lintegral_norm _).trans ?_
    have hle : ∫⁻ g, ENNReal.ofReal ‖P (xstar1 (Ht A B f t g)) (xstar2 (Ht A B f t g)) *
        (Set.Iio h).indicator (fun _ => (1 : ℝ)) (spacing (Ht A B f t g))‖ ∂γ ≤
        ∫⁻ g, S.indicator (fun _ => ENNReal.ofReal Pbar) g ∂γ := by
      refine lintegral_mono fun g => ?_
      by_cases hg : g ∈ S
      · rw [Set.indicator_of_mem hg]
        apply ENNReal.ofReal_le_ofReal
        rw [Real.norm_eq_abs, abs_mul]
        refine (mul_le_of_le_one_right (abs_nonneg _) ?_).trans (hP _ _)
        unfold Set.indicator; split_ifs <;> simp
      · rw [Set.indicator_of_notMem hg]
        have : spacing (Ht A B f t g) ∉ Set.Iio h := hg
        simp [Set.indicator_of_notMem this]
    have h2 := hle.trans ((lintegral_indicator_le _ _).trans (le_of_eq (setLIntegral_const S _)))
    calc _ ≤ (ENNReal.ofReal Pbar * γ S).toReal :=
          ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)) h2
      _ = _ := by rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hP0]
  unfold tieRatio
  rw [abs_mul, abs_of_pos (inv_pos.2 hh)]
  calc _ ≤ h⁻¹ * (Pbar * (γ S).toReal) := mul_le_mul_of_nonneg_left hint (inv_nonneg.2 hh.le)
    _ = _ := by ring

/-- **`cor:spacing`** (from `prop_crossing`): if `|Π| ≤ Π̄` on all pairs and the spacing has density `ρ(t)` at `0⁺`
(`P(G_t < h)/h → ρ(t)`), with `ρ` integrable on `(0,1)`, then `|E v₁ − E v₀| ≤ (Π̄/2) ∫₀¹ ρ(t) dt`. For `k = 1` the
left side is non-negative (`thm_rsb_k1`). -/
theorem cor_spacing [Nontrivial IR] {n p : ℝ} (hn : 0 < n) (hp : 0 < p) {QL QR : Matrix k k ℝ}
    {Lc : IL → Matrix ι k ℝ} {Rc : IR → Matrix κ k ℝ} (hL : ∀ L, OnShell n QL (Lc L))
    (hR : ∀ R, OnShell p QR (Rc R)) (h : GaussRep A B n p QL QR Lc Rc) (hnd : NonDegen A B)
    {Pbar : ℝ} (hP : ∀ x y, |Pi2 n p QL QR Lc Rc x y| ≤ Pbar) {ρ : ℝ → ℝ}
    (hρ : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      Tendsto (fun h => h⁻¹ * (γ {g | spacing (Ht A B f t g) < h}).toReal) (𝓝[>] 0) (𝓝 (ρ t)))
    (hρi : IntegrableOn ρ (Set.Ioo 0 1)) :
    |(∫ g, Vmm (A *ᵥ g + f) ∂γ) / n - (∫ g, Vmm (B *ᵥ g + f) ∂γ) / n| ≤
      Pbar / 2 * ∫ t in Set.Ioo (0 : ℝ) 1, ρ t := by
  obtain ⟨J, hJ, hlim⟩ := prop_crossing f hn hp hL hR h hnd
  have hP0 : 0 ≤ Pbar := (abs_nonneg _).trans (hP (Classical.arbitrary _) (Classical.arbitrary _))
  -- `|J t| ≤ P̄ ρ(t)` and `ρ ≥ 0` on `(0,1)`
  have hJρ : ∀ t ∈ Set.Ioo (0 : ℝ) 1, |J t| ≤ Pbar * ρ t := fun t ht => by
    have h1 : Tendsto (fun h => |tieRatio f (Pi2 n p QL QR Lc Rc) A B t h|) (𝓝[>] 0) (𝓝 |J t|) :=
      (hJ t ht).abs
    have h2 : Tendsto (fun h => Pbar * (h⁻¹ * (γ {g | spacing (Ht A B f t g) < h}).toReal)) (𝓝[>] 0)
        (𝓝 (Pbar * ρ t)) := (hρ t ht).const_mul Pbar
    exact le_of_tendsto_of_tendsto h1 h2 (eventually_nhdsWithin_of_forall fun h hh =>
      abs_tieRatio_le f hP t hh)
  have hρ0 : ∀ t ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ ρ t := fun t ht =>
    ge_of_tendsto (hρ t ht) (eventually_nhdsWithin_of_forall fun h hh =>
      mul_nonneg (inv_nonneg.2 (le_of_lt hh)) ENNReal.toReal_nonneg)
  set I := ∫ t in Set.Ioo (0 : ℝ) 1, ρ t
  -- the bound on the truncated integrals
  have hb : ∀ᶠ q : ℝ × ℝ in 𝓝[>] 0 ×ˢ 𝓝[<] 1, |n / 2 * ∫ t in q.1..q.2, J t| ≤ n / 2 * (Pbar * I) := by
    have e1 : ∀ᶠ q : ℝ × ℝ in 𝓝[>] 0 ×ˢ 𝓝[<] 1, 0 < q.1 ∧ q.2 < 1 ∧ q.1 < q.2 := by
      have a1 : ∀ᶠ a : ℝ in 𝓝[>] 0, 0 < a ∧ a < 1 / 2 :=
        (eventually_nhdsWithin_of_forall fun a ha => ha).and
          (nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))
      have a2 : ∀ᶠ b : ℝ in 𝓝[<] 1, b < 1 ∧ 1 / 2 < b :=
        (eventually_nhdsWithin_of_forall fun b hb => hb).and
          (nhdsWithin_le_nhds (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)))
      filter_upwards [a1.prod_mk a2] with q hq
      exact ⟨hq.1.1, hq.2.1, by linarith [hq.1.2, hq.2.2]⟩
    filter_upwards [e1] with q hq
    obtain ⟨ha, hb1, hab⟩ := hq
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < n / 2)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hρab : IntervalIntegrable ρ MeasureTheory.volume q.1 q.2 := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le]
      exact hρi.mono_set (fun x hx => ⟨ha.trans hx.1, lt_of_le_of_lt hx.2 hb1⟩)
    calc |∫ t in q.1..q.2, J t| ≤ ∫ t in q.1..q.2, Pbar * ρ t := by
          rw [← Real.norm_eq_abs]
          refine intervalIntegral.norm_integral_le_of_norm_le hab.le
            (Filter.Eventually.of_forall fun t ht => ?_) (hρab.const_mul Pbar)
          rw [Real.norm_eq_abs]
          exact hJρ t ⟨ha.trans ht.1, lt_of_le_of_lt ht.2 hb1⟩
      _ = Pbar * ∫ t in Set.Ioc q.1 q.2, ρ t := by
          rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le hab.le]
      _ ≤ Pbar * I := by
          refine mul_le_mul_of_nonneg_left ?_ hP0
          refine setIntegral_mono_set hρi ?_ ?_
          · exact (ae_restrict_iff' measurableSet_Ioo).2 (Filter.Eventually.of_forall hρ0)
          · exact Filter.Eventually.of_forall (fun t (ht : t ∈ Set.Ioc q.1 q.2) =>
              (⟨ha.trans ht.1, lt_of_le_of_lt ht.2 hb1⟩ : t ∈ Set.Ioo (0 : ℝ) 1))
  have hlim' := le_of_tendsto hlim.abs hb
  rw [← sub_div, abs_div, abs_of_pos hn, div_le_iff₀ hn]
  nlinarith

end FrozenCGMT.Static

end
