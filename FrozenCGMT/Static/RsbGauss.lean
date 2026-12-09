/-
Paper II, `thm:rsb` and `cor:rsb-gap` on the Gram shells, with the identity of `prop:rsb` proved
(`Static/Interp`), not assumed.

Configurations `L_x` (`x ∈ I_L`) and `R_y` (`y ∈ I_R`) lie on the shells `LᵀL = nQ_L`, `RᵀR = pQ_R`. The two
processes are represented as `Z = Ag`, `Ψ_Q = Bg` for one standard Gaussian vector `g`, with `ABᵀ = 0` (`Z` and `Ψ_Q`
independent) and with the covariances computed in `lem:cov` (`cov_Z`, `cov_Psi`):
`(AAᵀ)_{xy} = p⁻¹⟨L_xᵀL_y, R_xᵀR_y⟩_F`, `(BBᵀ)_{xy} = α⟨Q_L, R_xᵀR_y⟩_F + ⟨Q_R, L_xᵀL_y⟩_F`.

* `shell_D`: then `D = AAᵀ − BBᵀ = nΠ − n⟨Q_L, Q_R⟩_F` (`lem:cov`, `eq:D`), and `Π = 0` for a shared `R`.
* **`thm_rsb`**: `|E V₁ − E V₀ − (βnm/2) ∫₀¹ E⟨Π⟩_t dt| ≤ ε_{β,m}`.
* **`thm_rsb_k1`** (`thm:rsb` (a) for `k = 1`): `E V₀ ≤ E V₁`.
* **`cor_rsb_gap`**: if `|Π| ≤ S` on all pairs, `|E v₁ − E v₀| ≤ βmS/2 + ε_{β,m}/n`.
-/
import FrozenCGMT.Static.Interp
import FrozenCGMT.Static.Cov

open Finset Real MeasureTheory Matrix
open FrozenCGMT.Gauss

set_option linter.unusedSectionVars false

noncomputable section

namespace FrozenCGMT.Static

variable {IL IR : Type*} [Fintype IL] [Fintype IR] [DecidableEq IL] [DecidableEq IR] [Nonempty IL]
  [Nonempty IR] {k ι κ : Type*} [Fintype k] [Fintype ι] [Fintype κ]
  {N : ℕ} (A B : Matrix (IL × IR) (Fin (N + 1)) ℝ) (f : IL × IR → ℝ)

local notation "γ" => gaussPi (N + 1)

/-- The bracket `Π(x,y)` of two configurations. -/
def Pi2 (n p : ℝ) (QL QR : Matrix k k ℝ) (Lc : IL → Matrix ι k ℝ) (Rc : IR → Matrix κ k ℝ)
    (x y : IL × IR) : ℝ :=
  bracket n p QL QR (Lc x.1) (Lc y.1) (Rc x.2) (Rc y.2)

/-- The covariance hypotheses: `Ag` and `Bg` have the covariances of `Z` and `Ψ_Q` (`lem:cov`). -/
structure GaussRep (n p : ℝ) (QL QR : Matrix k k ℝ) (Lc : IL → Matrix ι k ℝ) (Rc : IR → Matrix κ k ℝ) : Prop where
  indep : A * Bᵀ = 0
  covZ : ∀ x y, (A * Aᵀ) x y = p⁻¹ * frob ((Lc x.1)ᵀ * Lc y.1) ((Rc x.2)ᵀ * Rc y.2)
  covPsi : ∀ x y, (B * Bᵀ) x y = n / p * frob QL ((Rc x.2)ᵀ * Rc y.2) + frob QR ((Lc x.1)ᵀ * Lc y.1)

variable {A B}

/-- **`lem:cov`, `eq:D`**, in the form used by `prop:rsb`. -/
theorem shell_D {n p : ℝ} (hn : n ≠ 0) (hp : p ≠ 0) {QL QR : Matrix k k ℝ} {Lc : IL → Matrix ι k ℝ}
    {Rc : IR → Matrix κ k ℝ} (h : GaussRep A B n p QL QR Lc Rc) (x y : IL × IR) :
    (A * Aᵀ - B * Bᵀ) x y = n * Pi2 n p QL QR Lc Rc x y - n * frob QL QR := by
  rw [Matrix.sub_apply, h.covZ, h.covPsi, Pi2, bracket, ← covD_eq]
  simp only [cg, frob_smul_left, frob_smul_right, frob_comm QR]
  field_simp

lemma Pi2_shared {n p : ℝ} (hp : p ≠ 0) {QL QR : Matrix k k ℝ} {Lc : IL → Matrix ι k ℝ} {Rc : IR → Matrix κ k ℝ}
    (hR : ∀ R, OnShell p QR (Rc R)) (x y : IL × IR) (hxy : x.2 = y.2) : Pi2 n p QL QR Lc Rc x y = 0 := by
  rw [Pi2, hxy]; exact bracket_shared_R n hp QL _ _ (hR y.2)

variable {β m : ℝ}

/-- **`thm:rsb`**, first display, on the shells: `|E V₁ − E V₀ − (βnm/2) ∫₀¹ E⟨Π⟩_t dt| ≤ ε_{β,m}`, with
`V₁ = V(Z + f)`, `V₀ = V(Ψ_Q + f)`. -/
theorem thm_rsb (hβ : 0 < β) (hm : 0 < m) {n p : ℝ} (hn : n ≠ 0) (hp : p ≠ 0) {QL QR : Matrix k k ℝ}
    {Lc : IL → Matrix ι k ℝ} {Rc : IR → Matrix κ k ℝ} (hR : ∀ R, OnShell p QR (Rc R))
    (h : GaussRep A B n p QL QR Lc Rc) :
    |∫ g, Vmm (A *ᵥ g + f) ∂γ - ∫ g, Vmm (B *ᵥ g + f) ∂γ -
        β * n * m / 2 * ∫ t in (0 : ℝ)..1, ∫ g, avgPair β m (Ht A B f t g) (Pi2 n p QL QR Lc Rc) ∂γ| ≤
      epsBM IL IR β m :=
  rsb_value_gauss A B f hβ hm h.indep n (n * frob QL QR) _ (shell_D hn hp h) (Pi2_shared hp hR)

/-- **`thm:rsb` (a)** for `k = 1`: `Π = ¼ d_L² d_R² ≥ 0`, so `E V₀ ≤ E V₁` (the scalar Gordon inequality for
`V = min_R max_L`). -/
theorem thm_rsb_k1 [Unique k] (hm : 0 < m) {n p : ℝ} (hn : 0 < n) (hp : 0 < p) {QL QR : Matrix k k ℝ}
    {Lc : IL → Matrix ι k ℝ} {Rc : IR → Matrix κ k ℝ} (hL : ∀ L, OnShell n QL (Lc L))
    (hR : ∀ R, OnShell p QR (Rc R)) (h : GaussRep A B n p QL QR Lc Rc) :
    ∫ g, Vmm (B *ᵥ g + f) ∂γ ≤ ∫ g, Vmm (A *ᵥ g + f) ∂γ := by
  refine rsb_nonneg_gauss A B f (m := m) hm h.indep hn.le (n * frob QL QR) _ (shell_D hn.ne' hp.ne' h)
    (Pi2_shared hp.ne' hR) fun x y => ?_
  rw [Pi2, bracket_unique hn.ne' hp.ne' (hL _) (hL _) (hR _) (hR _)]
  have := frob_self_nonneg (Lc x.1 - Lc y.1)
  have := frob_self_nonneg (Rc x.2 - Rc y.2)
  positivity

lemma abs_avgPair_le_of (β m : ℝ) {P : IL × IR → IL × IR → ℝ} {S : ℝ} (hS : ∀ x y, |P x y| ≤ S)
    (H : IL × IR → ℝ) : |avgPair β m H P| ≤ S := by
  unfold avgPair
  calc |∑ x, ∑ y, wt β m H x * wt β m H y * P x y| ≤ ∑ x, ∑ y, wt β m H x * wt β m H y * S := by
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ => (abs_sum_le_sum_abs _ _).trans
          (sum_le_sum fun y _ => ?_))
        rw [abs_mul, abs_of_nonneg (mul_nonneg (wt_nonneg β m H x) (wt_nonneg β m H y))]
        exact mul_le_mul_of_nonneg_left (hS x y) (mul_nonneg (wt_nonneg β m H x) (wt_nonneg β m H y))
    _ = S := by
        simp only [← sum_mul, ← mul_sum, wt_sum, mul_one, one_mul]

/-- **`cor:rsb-gap`** on the shells: if `|Π| ≤ S` on all pairs of configurations (for instance
`S = ¼ d_L² d_R² + c_Q d_L d_R` with the diameters `d_L`, `d_R`; see `abs_bracket_le`, `frob_sub_le_shell`), then
`|E v₁ − E v₀| ≤ βmS/2 + ε_{β,m}/n`. -/
theorem cor_rsb_gap (hβ : 0 < β) (hm : 0 < m) {n p : ℝ} (hn : 0 < n) (hp : p ≠ 0) {QL QR : Matrix k k ℝ}
    {Lc : IL → Matrix ι k ℝ} {Rc : IR → Matrix κ k ℝ} (hR : ∀ R, OnShell p QR (Rc R))
    (h : GaussRep A B n p QL QR Lc Rc) {S : ℝ} (hS : ∀ x y, |Pi2 n p QL QR Lc Rc x y| ≤ S) :
    |(∫ g, Vmm (A *ᵥ g + f) ∂γ) / n - (∫ g, Vmm (B *ᵥ g + f) ∂γ) / n| ≤
      β * m / 2 * S + epsBM IL IR β m / n := by
  have hI : |∫ t in (0 : ℝ)..1, ∫ g, avgPair β m (Ht A B f t g) (Pi2 n p QL QR Lc Rc) ∂γ| ≤ S := by
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 1) (C := S)
      (f := fun t => ∫ g, avgPair β m (Ht A B f t g) (Pi2 n p QL QR Lc Rc) ∂γ) fun t _ => by
        rw [Real.norm_eq_abs]
        refine (abs_integral_le_integral_abs).trans ?_
        calc ∫ g, |avgPair β m (Ht A B f t g) (Pi2 n p QL QR Lc Rc)| ∂γ ≤ ∫ _, S ∂γ :=
              integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => abs_nonneg _)
                (integrable_const S) (Filter.Eventually.of_forall fun g => abs_avgPair_le_of β m hS _)
          _ = S := by simp
    simpa using this
  exact rsb_gap (μ := γ) hβ hm hn _ S hI (((contMV B).add continuous_const).aestronglyMeasurable)
    (((contMV A).add continuous_const).aestronglyMeasurable) (integrable_Vmm f hβ hm B)
    (integrable_Vmm f hβ hm A)
    (rsb_identity A B f hβ.ne' hm.ne' h.indep n (n * frob QL QR) _ (shell_D hn.ne' hp h) (Pi2_shared hp hR))

/-- The negative part of the skew term, `(Π_skew)₋(x,y)`. -/
def skewNeg (n p : ℝ) (Lc : IL → Matrix ι k ℝ) (Rc : IR → Matrix κ k ℝ) (x y : IL × IR) : ℝ :=
  max 0 (-piSkew n p (Lc x.1) (Lc y.1) (Rc x.2) (Rc y.2))

lemma integrable_avgPair_Ht (P : IL × IR → IL × IR → ℝ) (t : ℝ) :
    Integrable (fun g => avgPair β m (Ht A B f t g) P) γ :=
  Integrable.of_bound ((continuous_avgPair β m P).comp (continuous_Ht_g A B f t)).aestronglyMeasurable
    (∑ x, ∑ y, |P x y|) (Filter.Eventually.of_forall fun g => by
      rw [Real.norm_eq_abs]; exact abs_avgPair_le β m P _)

lemma avgPair_mono (β m : ℝ) (H : IL × IR → ℝ) {P P' : IL × IR → IL × IR → ℝ} (h : ∀ x y, P x y ≤ P' x y) :
    avgPair β m H P ≤ avgPair β m H P' :=
  sum_le_sum fun x _ => sum_le_sum fun y _ =>
    mul_le_mul_of_nonneg_left (h x y) (mul_nonneg (wt_nonneg β m H x) (wt_nonneg β m H y))

/-- **`thm:rsb`, second display**, on the shells: `E V₁ ≥ E V₀ − (βnm/2) I₋ − ε_{β,m}` with
`I₋ = ∫₀¹ E⟨(Π_skew)₋⟩_t dt`, using `Π = Π_sym + Π_skew ≥ −(Π_skew)₋` (`lem:mcs`). -/
theorem thm_rsb_lower (hβ : 0 < β) (hm : 0 < m) {n p : ℝ} (hn : 0 < n) (hp : 0 < p) {QL QR : Matrix k k ℝ}
    (hQL : QLᵀ = QL) (hQR : QRᵀ = QR) {Lc : IL → Matrix ι k ℝ} {Rc : IR → Matrix κ k ℝ}
    (hL : ∀ L, OnShell n QL (Lc L)) (hR : ∀ R, OnShell p QR (Rc R)) (h : GaussRep A B n p QL QR Lc Rc) :
    ∫ g, Vmm (B *ᵥ g + f) ∂γ -
        β * n * m / 2 * (∫ t in (0 : ℝ)..1, ∫ g, avgPair β m (Ht A B f t g) (skewNeg n p Lc Rc) ∂γ) -
        epsBM IL IR β m ≤ ∫ g, Vmm (A *ᵥ g + f) ∂γ := by
  have hpt : ∀ x y, -skewNeg n p Lc Rc x y ≤ Pi2 n p QL QR Lc Rc x y := fun x y => by
    rw [Pi2, bracket_split n p hQL hQR, skewNeg]
    have := piSym_nonneg hn hp (hL x.1) (hL y.1) (hR x.2) (hR y.2)
    have := le_max_right 0 (-piSkew n p (Lc x.1) (Lc y.1) (Rc x.2) (Rc y.2))
    linarith
  have hneg : ∀ H : IL × IR → ℝ, -avgPair β m H (skewNeg n p Lc Rc) = avgPair β m H (fun x y => -skewNeg n p Lc Rc x y) :=
    fun H => by simp only [avgPair, mul_neg, sum_neg_distrib]
  refine rsb_lower (μ := γ) hβ hm hn.le _ _ (((contMV B).add continuous_const).aestronglyMeasurable)
    (((contMV A).add continuous_const).aestronglyMeasurable) (integrable_Vmm f hβ hm B) (integrable_Vmm f hβ hm A)
    (rsb_identity A B f hβ.ne' hm.ne' h.indep n (n * frob QL QR) _ (shell_D hn.ne' hp.ne' h) (Pi2_shared hp.ne' hR)) ?_
  rw [← intervalIntegral.integral_neg]
  refine intervalIntegral.integral_mono_on zero_le_one
    ((continuous_EavgPair A B f _).neg.intervalIntegrable 0 1) ((continuous_EavgPair A B f _).intervalIntegrable 0 1)
    fun t _ => ?_
  rw [← integral_neg]
  refine integral_mono (integrable_avgPair_Ht (A := A) (B := B) f _ t).neg (integrable_avgPair_Ht (A := A) (B := B) f _ t) fun g => ?_
  simp only
  rw [hneg]
  exact avgPair_mono β m _ hpt

end FrozenCGMT.Static

end
