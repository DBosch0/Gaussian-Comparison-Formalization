/-
Paper II: the remaining cases of `thm:rsb` on the shells with the identity of `prop:rsb` plugged in, and the
integrated form of `cor:intra`.

**Status: proved, no `sorry`.** See the README, section "Paper II".

* `thm_rsb_b`: `thm:rsb` (b): symmetric cross-Grams on one side give `E V₀ ≤ E V₁`.
* `thm_rsb_c`: `thm:rsb` (c): `E V₁ ≥ E V₀ − (βnm/2) c_Q sup_t E⟨d_L d_R⟩_t − ε_{β,m}` for every `β, m > 0`
  (hence with the infimum over them).
* `cor_intra_int`: `cor:intra` with the hypotheses for every `t` and every realisation, integrated over the disorder
  and over `t`.

The abstract versions (identity as a hypothesis) are `rsb_skew` (`Static/Rsb`) and `cor_intra` (`Static/SkewDec`).
-/
import FrozenCGMT.Static.RsbGauss
import FrozenCGMT.Static.SkewDec

open Finset Real MeasureTheory Matrix
open FrozenCGMT.Gauss

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace FrozenCGMT.Static

variable {IL IR : Type*} [Fintype IL] [Fintype IR] [DecidableEq IL] [DecidableEq IR] [Nonempty IL]
  [Nonempty IR] {k ι κ : Type*} [Fintype k] [Fintype ι] [Fintype κ]
  {N : ℕ} {A B : Matrix (IL × IR) (Fin (N + 1)) ℝ} (f : IL × IR → ℝ)

local notation "γ" => gaussPi (N + 1)

/-- The product of normalised distances `d_L d_R` of two configurations. -/
def dLdR (n p : ℝ) (Lc : IL → Matrix ι k ℝ) (Rc : IR → Matrix κ k ℝ) (x y : IL × IR) : ℝ :=
  √(frob (Lc x.1 - Lc y.1) (Lc x.1 - Lc y.1) / n) * √(frob (Rc x.2 - Rc y.2) (Rc x.2 - Rc y.2) / p)

/-- **`thm:rsb` (b)** on the shells: if the cross-Grams `LᵀL'` on one side are all symmetric, then
`Π_skew = 0` and `E V₀ ≤ E V₁`. (`symm_of_orth_cols` gives the example of columns in orthogonal subspaces.) -/
theorem thm_rsb_b {n p : ℝ} (hn : 0 < n) (hp : 0 < p) {QL QR : Matrix k k ℝ} (hQL : QLᵀ = QL) (hQR : QRᵀ = QR)
    {Lc : IL → Matrix ι k ℝ} {Rc : IR → Matrix κ k ℝ} (hL : ∀ L, OnShell n QL (Lc L))
    (hR : ∀ R, OnShell p QR (Rc R)) (h : GaussRep A B n p QL QR Lc Rc)
    (hsym : (∀ L L', ((Lc L)ᵀ * Lc L')ᵀ = (Lc L)ᵀ * Lc L') ∨ (∀ R R', ((Rc R)ᵀ * Rc R')ᵀ = (Rc R)ᵀ * Rc R')) :
    ∫ g, Vmm (B *ᵥ g + f) ∂γ ≤ ∫ g, Vmm (A *ᵥ g + f) ∂γ := by
  refine rsb_nonneg_gauss A B f (m := 1) one_pos h.indep hn.le (n * frob QL QR) _ (shell_D hn.ne' hp.ne' h)
    (Pi2_shared hp.ne' hR) fun x y => ?_
  have hsk : piSkew n p (Lc x.1) (Lc y.1) (Rc x.2) (Rc y.2) = 0 := by
    rcases hsym with hs | hs
    · exact piSkew_of_symm n p _ _ (hs _ _)
    · have : (cg p (Rc x.2) (Rc y.2))ᵀ = cg p (Rc x.2) (Rc y.2) := by rw [cg, transpose_smul, hs]
      rw [piSkew, skewPart_eq_zero_of_symm this]
      simp [frob]
  rw [Pi2, bracket_split n p hQL hQR, hsk, add_zero]
  exact piSym_nonneg hn hp (hL _) (hL _) (hR _) (hR _)

/-- **`thm:rsb` (c)** on the shells, for every `β, m > 0` (so also with the infimum over them):
`E V₁ ≥ E V₀ − (βnm/2) λ_L^{1/2} λ_R^{1/2} sup_{t ∈ [0,1]} E⟨d_L d_R⟩_t − ε_{β,m}`, with `λ_L`, `λ_R` Loewner bounds
on `Q_L`, `Q_R` (the operator norms in the paper). -/
theorem thm_rsb_c {β m : ℝ} (hβ : 0 < β) (hm : 0 < m) {n p : ℝ} (hn : 0 < n) (hp : 0 < p)
    {QL QR : Matrix k k ℝ} (hQL : QLᵀ = QL) (hQR : QRᵀ = QR) {lL lR : ℝ} (hlL : 0 ≤ lL) (hlR : 0 ≤ lR)
    (hQLl : ∀ w : k → ℝ, w ⬝ᵥ (QL *ᵥ w) ≤ lL * (w ⬝ᵥ w)) (hQRl : ∀ w : k → ℝ, w ⬝ᵥ (QR *ᵥ w) ≤ lR * (w ⬝ᵥ w))
    {Lc : IL → Matrix ι k ℝ} {Rc : IR → Matrix κ k ℝ} (hL : ∀ L, OnShell n QL (Lc L))
    (hR : ∀ R, OnShell p QR (Rc R)) (h : GaussRep A B n p QL QR Lc Rc) :
    ∫ g, Vmm (B *ᵥ g + f) ∂γ -
        (β * n * m / 2 * (√lL * √lR *
            ⨆ t : Set.Icc (0 : ℝ) 1, ∫ g, avgPair β m (Ht A B f t g) (dLdR n p Lc Rc) ∂γ) +
          epsBM IL IR β m) ≤
      ∫ g, Vmm (A *ᵥ g + f) ∂γ := by
  set c := √lL * √lR
  have hc : 0 ≤ c := by positivity
  set E := fun (P : IL × IR → IL × IR → ℝ) (t : ℝ) => ∫ g, avgPair β m (Ht A B f t g) P ∂γ
  set S := ⨆ t : Set.Icc (0 : ℝ) 1, E (dLdR n p Lc Rc) t
  -- pointwise: `(Π_skew)₋ ≤ c d_L d_R`
  have hpt : ∀ x y, skewNeg n p Lc Rc x y ≤ c * dLdR n p Lc Rc x y := fun x y => by
    have h1 := abs_piSkew_le hn hp hlL hlR hQLl hQRl (L2 := Lc y.1) (R2 := Rc y.2) (hL x.1) (hR x.2)
    have h2 : skewNeg n p Lc Rc x y ≤ |piSkew n p (Lc x.1) (Lc y.1) (Rc x.2) (Rc y.2)| :=
      max_le (abs_nonneg _) (neg_le_abs _)
    simp only [dLdR, c]
    linarith [show √lL * √lR * √(frob (Lc x.1 - Lc y.1) (Lc x.1 - Lc y.1) / n) *
        √(frob (Rc x.2 - Rc y.2) (Rc x.2 - Rc y.2) / p) = √lL * √lR *
        (√(frob (Lc x.1 - Lc y.1) (Lc x.1 - Lc y.1) / n) *
          √(frob (Rc x.2 - Rc y.2) (Rc x.2 - Rc y.2) / p)) by ring]
  have hmul : ∀ (H : IL × IR → ℝ) (P : IL × IR → IL × IR → ℝ),
      avgPair β m H (fun x y => c * P x y) = c * avgPair β m H P := fun H P => by
    simp only [avgPair, mul_sum]; exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  -- bounded above, so `E⟨d_Ld_R⟩_t ≤ S`
  have hbdd : BddAbove (Set.range fun t : Set.Icc (0 : ℝ) 1 => E (dLdR n p Lc Rc) t) := by
    refine ⟨∑ x, ∑ y, |dLdR n p Lc Rc x y|, ?_⟩
    rintro _ ⟨t, rfl⟩
    have := norm_integral_le_of_norm_le_const (μ := γ) (f := fun g => avgPair β m (Ht A B f t g) (dLdR n p Lc Rc))
      (C := ∑ x, ∑ y, |dLdR n p Lc Rc x y|)
      (Filter.Eventually.of_forall fun g => by rw [Real.norm_eq_abs]; exact abs_avgPair_le β m _ _)
    simp only [probReal_univ, mul_one, Real.norm_eq_abs] at this
    exact (le_abs_self _).trans this
  have hES : ∀ t ∈ Set.Icc (0 : ℝ) 1, E (skewNeg n p Lc Rc) t ≤ c * S := fun t ht => by
    calc E (skewNeg n p Lc Rc) t ≤ E (fun x y => c * dLdR n p Lc Rc x y) t :=
          integral_mono (integrable_avgPair_Ht (A := A) (B := B) f _ t)
            (integrable_avgPair_Ht (A := A) (B := B) f _ t) fun g => avgPair_mono β m _ hpt
      _ = c * E (dLdR n p Lc Rc) t := by simp only [E, hmul, integral_const_mul]
      _ ≤ c * S := mul_le_mul_of_nonneg_left (le_ciSup hbdd ⟨t, ht⟩) hc
  have hI : ∫ t in (0 : ℝ)..1, E (skewNeg n p Lc Rc) t ≤ c * S := by
    have := intervalIntegral.integral_mono_on zero_le_one
      ((continuous_EavgPair A B f _).intervalIntegrable 0 1) (intervalIntegrable_const (μ := volume)) hES
    simpa using this
  have hlow := thm_rsb_lower (A := A) (B := B) f hβ hm hn hp hQL hQR hL hR h
  have hk : 0 ≤ β * n * m / 2 := by positivity
  have := mul_le_mul_of_nonneg_left hI hk
  simp only [E] at this
  linarith

/-- **`cor:intra`, integrated.** If for every `t ∈ [0,1]` and every realisation `g` the nested measure
`ν_t = π ω` satisfies the hypotheses of `cor_intra` (`Var A_L, Var A_R ≤ c/(βm)`, `Σ_L ⪯ c/β_*`,
`tr Σ_R ≤ ckp/(βm)`), then `(βnm/2) ∫₀¹ |E⟨Π_skew⟩_t| dt ≤ c√α + c²k(k+1)/(4β_*)`, `α = n/p`. -/
theorem cor_intra_int {n p β m c βs : ℝ} (hn : 0 < n) (hp : 0 < p) (hβ : 0 < β) (hm : 0 < m) (hc : 0 ≤ c)
    (hβs : 0 < βs) {Lc : IL → Matrix ι k ℝ} {Rc : IR → Matrix κ k ℝ}
    (hVL : ∀ t g, trCov (wt β m (Ht A B f t g)) (fun x => Arot n (wmean (wt β m (Ht A B f t g)) (fun x => Lc x.1)) (Lc x.1))
      (fun x => Arot n (wmean (wt β m (Ht A B f t g)) (fun x => Lc x.1)) (Lc x.1)) ≤ c / (β * m))
    (hVR : ∀ t g, trCov (wt β m (Ht A B f t g)) (fun x => Arot p (wmean (wt β m (Ht A B f t g)) (fun x => Rc x.2)) (Rc x.2))
      (fun x => Arot p (wmean (wt β m (Ht A B f t g)) (fun x => Rc x.2)) (Rc x.2)) ≤ c / (β * m))
    (hSig : ∀ t g, ∀ v : Matrix ι k ℝ, ∑ x, wt β m (Ht A B f t g) x *
      frob v (Lc x.1 - wmean (wt β m (Ht A B f t g)) (fun x => Lc x.1)) ^ 2 ≤ c / βs * frob v v)
    (hSR : ∀ t g, ∑ x, wt β m (Ht A B f t g) x * frob (Rc x.2 - wmean (wt β m (Ht A B f t g)) (fun x => Rc x.2))
      (Rc x.2 - wmean (wt β m (Ht A B f t g)) (fun x => Rc x.2)) ≤ c * Fintype.card k * p / (β * m)) :
    β * n * m / 2 * ∫ t in (0 : ℝ)..1,
        |∫ g, avgPair β m (Ht A B f t g) (fun x y => piSkew n p (Lc x.1) (Lc y.1) (Rc x.2) (Rc y.2)) ∂γ| ≤
      c * √(n / p) + c ^ 2 * Fintype.card k * (Fintype.card k + 1) / (4 * βs) := by
  set K := c * √(n / p) + c ^ 2 * Fintype.card k * (Fintype.card k + 1) / (4 * βs)
  set P := fun x y : IL × IR => piSkew n p (Lc x.1) (Lc y.1) (Rc x.2) (Rc y.2)
  have hk : 0 ≤ β * n * m / 2 := by positivity
  have hpt : ∀ t g, β * n * m / 2 * |avgPair β m (Ht A B f t g) P| ≤ K := fun t g =>
    cor_intra (w := wt β m (Ht A B f t g)) (L := fun x => Lc x.1) (R := fun x => Rc x.2)
      (wt_sum β m _) (wt_nonneg β m _) hn hp hβ hm hc hβs (hVL t g) (hVR t g) (hSig t g) (hSR t g)
  have ht : ∀ t, β * n * m / 2 * |∫ g, avgPair β m (Ht A B f t g) P ∂γ| ≤ K := fun t => by
    calc β * n * m / 2 * |∫ g, avgPair β m (Ht A B f t g) P ∂γ|
        ≤ β * n * m / 2 * ∫ g, |avgPair β m (Ht A B f t g) P| ∂γ :=
          mul_le_mul_of_nonneg_left abs_integral_le_integral_abs hk
      _ = ∫ g, β * n * m / 2 * |avgPair β m (Ht A B f t g) P| ∂γ := (integral_const_mul _ _).symm
      _ ≤ ∫ _, K ∂γ := integral_mono ((integrable_avgPair_Ht (A := A) (B := B) f P t).abs.const_mul _)
          (integrable_const K) fun g => hpt t g
      _ = K := by simp
  rw [← intervalIntegral.integral_const_mul]
  have := intervalIntegral.integral_mono_on zero_le_one
    (((continuous_EavgPair A B f P).abs.const_mul (β * n * m / 2)).intervalIntegrable 0 1)
    (intervalIntegrable_const (μ := volume) (c := K)) fun t _ => ht t
  simpa using this

end FrozenCGMT.Static

end
