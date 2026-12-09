/-
Paper II, `prop:crossing` (zero-temperature level-crossing identity), `rem:crossing-size` and `cor:spacing`.

**Status: partly proved.** Proved: Step 1 of `prop:crossing` (`interp_C2`), Steps 5 and 6, the bounds of
`rem:crossing-size`, and `cor:spacing` (from the stub `prop_crossing`). Stubs (`sorry`): `prop_crossing`,
`prop_crossing_jitter`.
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

/-- **Stub. `prop:crossing`**: under non-degeneracy, for each `t ∈ (0,1)` the limit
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
  sorry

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

/-- **Stub. `rem:crossing-size`, the jittered identity**: with an independent jitter `ηCg` (`CCᵀ = I`,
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
  sorry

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
