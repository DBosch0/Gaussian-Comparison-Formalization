/-
Paper II, `lem:gg`: the Ghirlanda–Guerra identities at finite `n` from a small Gaussian perturbation with constant
self-covariance (Panchenko's argument, `panchenko2013book`, Theorem 3.2).

**Status: proved, no `sorry`.** See the README, section "Paper II".
The convexity fact of Step 3 is proved (`convex_deriv_diff_le`, `Static/GG`).

**Conventions.**
* The configurations form a finite type `S`; the (non-Gaussian) Hamiltonian `𝓗 : Ω → S → ℝ` lives on a probability
  space `(Ω, P)`. The perturbations `Y_θ = B_θ g` are read off one standard Gaussian vector `g`, independent of `𝓗`
  (the product measure `P ⊗ γ`); `B_θB_{θ'}ᵀ = 0` for `θ ≠ θ'` (independence) and `B_θB_θᵀ = K_θ` with `|K_θ| ≤ 1` and
  constant diagonal `c_θ`.
* The parameter set is finite, `Θ = Fin T`, enumerated as `j(θ) = θ + 1`; `u` is uniform on `[1,2]^T`. The paper's
  `Θ` is countable; at each `n` only finitely many terms are needed in the proof of `thm:mgordon` (the bound is uniform
  in `T`), see the README.
* `K_θ` and `Φ` are functions of the configurations; the paper's functions of the overlaps are a special case.
* `repAvg w s Φ = Σ_σ Π_ℓ w(σ_ℓ) Φ(σ)` is the average over `s` i.i.d. replicas from the weights `w`.
-/
import FrozenCGMT.Static.GG
import FrozenCGMT.Static.Interp
import FrozenCGMT.Gaussian.IBP

open MeasureTheory Finset Real Matrix
open FrozenCGMT.Gauss

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace FrozenCGMT.Static

variable {S : Type*} [Fintype S] [DecidableEq S] [Nonempty S]

/-- The average over `s` i.i.d. replicas from the weights `w`. -/
def repAvg (w : S → ℝ) (s : ℕ) (Φ : (Fin s → S) → ℝ) : ℝ := ∑ σ : Fin s → S, (∏ l, w (σ l)) * Φ σ

variable {N T : ℕ}

/-- The perturbation `Y_u = Σ_θ 2^{-j(θ)} u_θ Y_θ`, `Y_θ = B_θ g`, `j(θ) = θ + 1`. -/
def Yu (Bθ : Fin T → Matrix S (Fin (N + 1)) ℝ) (u : Fin T → ℝ) (g : Fin (N + 1) → ℝ) (R : S) : ℝ :=
  ∑ θ : Fin T, (2 : ℝ)⁻¹ ^ ((θ : ℕ) + 1) * u θ * (Bθ θ *ᵥ g) R

/-- The perturbed log-partition function `𝓕(u) = log Σ_R exp(𝓗(R) + τ Y_u(R))`. -/
def Fpert (Bθ : Fin T → Matrix S (Fin (N + 1)) ℝ) (τ : ℝ) (H : S → ℝ) (u : Fin T → ℝ) (g : Fin (N + 1) → ℝ) : ℝ :=
  log (∑ R, exp (H R + τ * Yu Bθ u g R))

/-- The Gibbs weights `𝒢_u(R) ∝ exp(𝓗(R) + τ Y_u(R))`. -/
def gibbsU (Bθ : Fin T → Matrix S (Fin (N + 1)) ℝ) (τ : ℝ) (H : S → ℝ) (u : Fin T → ℝ) (g : Fin (N + 1) → ℝ)
    (R : S) : ℝ :=
  exp (H R + τ * Yu Bθ u g R - Fpert Bθ τ H u g)

variable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]

local notation "γ" => gaussPi (N + 1)

/-- The GG defect of `lem:gg`, for `s ≥ 2`, a test function `Φ` of `s` replicas and a covariance `K` (replicas
indexed from `0`; the new replica is `s`):
`E⟨Φ K(σ₀, σ_s)⟩ − s⁻¹ E⟨Φ⟩ E⟨K(σ₀, σ₁)⟩ − s⁻¹ Σ_{1 ≤ ℓ < s} E⟨Φ K(σ₀, σ_ℓ)⟩`. -/
def ggDefect (w : Ω × (Fin (N + 1) → ℝ) → S → ℝ) (s : ℕ) (Φ : (Fin s → S) → ℝ) (K : S → S → ℝ) : ℝ :=
  (∫ z, repAvg (w z) (s + 1) (fun σ => Φ (fun l => σ (Fin.castSucc l)) * K (σ 0) (σ (Fin.last s))) ∂(P.prod γ)) -
    1 / s * (∫ z, repAvg (w z) (s + 1) (fun σ => Φ (fun l => σ (Fin.castSucc l))) ∂(P.prod γ)) *
      (∫ z, repAvg (w z) 2 (fun σ => K (σ 0) (σ 1)) ∂(P.prod γ)) -
    1 / s * ∑ ℓ ∈ univ.filter (fun ℓ : Fin (s + 1) => 1 ≤ (ℓ : ℕ) ∧ (ℓ : ℕ) < s),
      ∫ z, repAvg (w z) (s + 1) (fun σ => Φ (fun l => σ (Fin.castSucc l)) * K (σ 0) (σ ℓ)) ∂(P.prod γ)

/-- The hypotheses on the perturbation in `lem:gg`. -/
structure PertCov (Bθ : Fin T → Matrix S (Fin (N + 1)) ℝ) (K : Fin T → S → S → ℝ) : Prop where
  indep : ∀ θ θ', θ ≠ θ' → Bθ θ * (Bθ θ')ᵀ = 0
  cov : ∀ θ, Bθ θ * (Bθ θ)ᵀ = Matrix.of (K θ)
  bdd : ∀ θ R R', |K θ R R'| ≤ 1
  diag : ∀ θ, ∃ c, ∀ R, K θ R R = c

/-- The law of `u`: uniform on `[1,2]^T`. -/
abbrev unifU (T : ℕ) : Measure (Fin T → ℝ) := Measure.pi fun _ => volume.restrict (Set.Icc (1 : ℝ) 2)

/-! ### Softmax and replica-product helpers -/

private def smax (x : S → ℝ) (R : S) : ℝ := exp (x R - log (∑ R', exp (x R')))

private lemma sum_exp_pos (x : S → ℝ) : 0 < ∑ R : S, exp (x R) :=
  sum_pos (fun _ _ => exp_pos _) univ_nonempty

private lemma smax_eq_div (x : S → ℝ) (R : S) : smax x R = exp (x R) / ∑ R', exp (x R') := by
  rw [smax, exp_sub, exp_log (sum_exp_pos x)]

private lemma smax_pos (x : S → ℝ) (R : S) : 0 < smax x R := exp_pos _

private lemma smax_nonneg (x : S → ℝ) (R : S) : 0 ≤ smax x R := (smax_pos x R).le

private lemma sum_smax (x : S → ℝ) : ∑ R : S, smax x R = 1 := by
  simp_rw [smax_eq_div, ← sum_div]
  exact div_self (sum_exp_pos x).ne'

private lemma smax_le_one (x : S → ℝ) (R : S) : smax x R ≤ 1 := by
  rw [← sum_smax x]
  exact single_le_sum (fun R' _ => smax_nonneg x R') (mem_univ R)

private lemma contDiff_smax (R : S) : ContDiff ℝ 1 (fun x : S → ℝ => smax x R) := by
  have h1 : ContDiff ℝ 1 (fun x : S → ℝ => exp (x R)) :=
    contDiff_exp.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : S => ℝ) R).contDiff
  have h2 : ContDiff ℝ 1 (fun x : S → ℝ => ∑ R' : S, exp (x R')) :=
    ContDiff.sum fun R' _ =>
      contDiff_exp.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : S => ℝ) R').contDiff
  have h3 : ContDiff ℝ 1 (fun x : S → ℝ => exp (x R) / ∑ R' : S, exp (x R')) :=
    h1.div h2 fun x => (sum_exp_pos x).ne'
  have heq : (fun x : S → ℝ => smax x R) = fun x => exp (x R) / ∑ R' : S, exp (x R') :=
    funext fun x => smax_eq_div x R
  rw [heq]; exact h3

private lemma hasFDerivAt_smax (x : S → ℝ) (R : S) :
    HasFDerivAt (fun x' : S → ℝ => smax x' R)
      (smax x R • (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : S => ℝ) R -
        ∑ R' : S, smax x R' • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : S => ℝ) R')) x := by
  let proj : S → ((S → ℝ) →L[ℝ] ℝ) := fun R' => ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : S => ℝ) R'
  have hZ : HasFDerivAt (fun x' : S → ℝ => ∑ R' : S, exp (x' R'))
      (∑ R' : S, exp (x R') • proj R') x :=
    HasFDerivAt.fun_sum fun R' _ => by
      convert (Real.hasDerivAt_exp (x R')).comp_hasFDerivAt x (proj R').hasFDerivAt using 1
      rfl
  have hlog : HasFDerivAt (fun x' : S → ℝ => log (∑ R' : S, exp (x' R')))
      ((∑ R' : S, exp (x R'))⁻¹ • ∑ R' : S, exp (x R') • proj R') x := by
    convert (Real.hasDerivAt_log (sum_exp_pos x).ne').comp_hasFDerivAt x hZ using 1
    rfl
  have hsub : HasFDerivAt (fun x' : S → ℝ => x' R - log (∑ R' : S, exp (x' R')))
      (proj R - (∑ R' : S, exp (x R'))⁻¹ • ∑ R' : S, exp (x R') • proj R') x :=
    (proj R).hasFDerivAt.sub hlog
  have hexp : HasFDerivAt (fun x' : S → ℝ => smax x' R)
      (smax x R • (proj R - (∑ R' : S, exp (x R'))⁻¹ • ∑ R' : S, exp (x R') • proj R')) x := by
    convert (Real.hasDerivAt_exp (x R - log (∑ R' : S, exp (x R')))).comp_hasFDerivAt x hsub using 1
    · rfl
    · rfl
  have hlin : (∑ R' : S, exp (x R'))⁻¹ • ∑ R' : S, exp (x R') • proj R' =
      ∑ R' : S, smax x R' • proj R' := by
    rw [smul_sum]
    refine sum_congr rfl fun R' _ => ?_
    rw [smul_smul, smax_eq_div, div_eq_inv_mul]
  rw [hlin] at hexp
  exact hexp

private lemma fderiv_smax_single (x : S → ℝ) (R y : S) :
    fderiv ℝ (fun x' : S → ℝ => smax x' R) x (Pi.single y 1) =
      ((if R = y then (1 : ℝ) else 0) - smax x y) * smax x R := by
  rw [(hasFDerivAt_smax x R).fderiv]
  simp only [FunLike.coe_smul, FunLike.coe_sub, FunLike.coe_sum,
    Pi.smul_apply, Pi.sub_apply, Finset.sum_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
    Pi.single_apply, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, ↓reduceIte]
  ring

private def prodSmax {s : ℕ} (σ : Fin s → S) (x : S → ℝ) : ℝ := ∏ l : Fin s, smax x (σ l)

private lemma contDiff_prodSmax {s : ℕ} (σ : Fin s → S) : ContDiff ℝ 1 (prodSmax σ) := by
  have h : ∀ t : Finset (Fin s), ContDiff ℝ 1 (fun x : S → ℝ => ∏ l ∈ t, smax x (σ l)) := fun t => by
    induction t using Finset.induction_on with
    | empty => simpa using contDiff_const
    | @insert a t ha ih =>
      have : (fun x : S → ℝ => ∏ l ∈ insert a t, smax x (σ l)) =
          fun x => smax x (σ a) * ∏ l ∈ t, smax x (σ l) := funext fun x => prod_insert ha
      rw [this]; exact (contDiff_smax (σ a)).mul ih
  exact h univ

private lemma prodSmax_nonneg {s : ℕ} (σ : Fin s → S) (x : S → ℝ) : 0 ≤ prodSmax σ x :=
  prod_nonneg fun l _ => smax_nonneg x (σ l)

private lemma prodSmax_le_one {s : ℕ} (σ : Fin s → S) (x : S → ℝ) : prodSmax σ x ≤ 1 := by
  have h : ∀ t : Finset (Fin s), ∏ l ∈ t, smax x (σ l) ≤ 1 := fun t => by
    induction t using Finset.induction_on with
    | empty => simp
    | @insert a t ha ih =>
      rw [prod_insert ha]
      calc smax x (σ a) * ∏ l ∈ t, smax x (σ l)
          ≤ 1 * 1 := mul_le_mul (smax_le_one x (σ a)) ih (prod_nonneg fun _ _ => smax_nonneg _ _) zero_le_one
        _ = 1 := one_mul 1
  exact h univ

private lemma hasFDerivAt_finset_prod_smax {s : ℕ} (σ : Fin s → S) (t : Finset (Fin s)) (x : S → ℝ) :
    HasFDerivAt (fun x' : S → ℝ => ∏ l ∈ t, smax x' (σ l))
      (∑ l ∈ t, (∏ j ∈ t.erase l, smax x (σ j)) • fderiv ℝ (fun x' => smax x' (σ l)) x) x := by
  induction t using Finset.induction_on with
  | empty =>
    simpa using hasFDerivAt_const (1 : ℝ) x
  | @insert a t ha ih =>
    have hfa : HasFDerivAt (fun x' : S → ℝ => smax x' (σ a))
        (fderiv ℝ (fun x' => smax x' (σ a)) x) x :=
      ((contDiff_smax (σ a)).differentiable (by norm_num) x).hasFDerivAt
    have hmul := hfa.mul ih
    have hfun : (fun x' : S → ℝ => ∏ l ∈ insert a t, smax x' (σ l)) =
        fun x' => smax x' (σ a) * ∏ l ∈ t, smax x' (σ l) := funext fun x' => prod_insert ha
    rw [hfun]
    convert hmul using 1
    rw [sum_insert ha, erase_insert ha, smul_sum, add_comm]
    congr 1
    refine sum_congr rfl fun l hl => ?_
    have hne : a ≠ l := fun h => ha (h ▸ hl)
    rw [erase_insert_of_ne hne, prod_insert (by simp [ha]), smul_smul]

private lemma fderiv_prodSmax_single {s : ℕ} (σ : Fin s → S) (x : S → ℝ) (y : S) :
    fderiv ℝ (prodSmax σ) x (Pi.single y 1) =
      prodSmax σ x * ((∑ l : Fin s, if σ l = y then (1 : ℝ) else 0) - s * smax x y) := by
  have hp := hasFDerivAt_finset_prod_smax σ univ x
  rw [show (fun x' => ∏ l : Fin s, smax x' (σ l)) = prodSmax σ from rfl] at hp
  rw [hp.fderiv, sum_apply]
  simp only [smul_apply, smul_eq_mul, fderiv_smax_single]
  have hterm : ∀ l : Fin s,
      (∏ j ∈ univ.erase l, smax x (σ j)) * (((if σ l = y then (1 : ℝ) else 0) - smax x y) * smax x (σ l)) =
        prodSmax σ x * ((if σ l = y then (1 : ℝ) else 0) - smax x y) := fun l => by
    have hmul : (∏ j ∈ univ.erase l, smax x (σ j)) * smax x (σ l) = prodSmax σ x := by
      rw [prodSmax, mul_comm, mul_prod_erase univ (fun j => smax x (σ j)) (mem_univ l)]
    rw [← hmul]; ring
  simp_rw [hterm, ← mul_sum, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]

private lemma abs_fderiv_prodSmax_single_le {s : ℕ} (σ : Fin s → S) (x : S → ℝ) (y : S) :
    |fderiv ℝ (prodSmax σ) x (Pi.single y 1)| ≤ 2 * s := by
  rw [fderiv_prodSmax_single, abs_mul]
  have h1 : |prodSmax σ x| ≤ 1 := by
    rw [abs_of_nonneg (prodSmax_nonneg σ x)]; exact prodSmax_le_one σ x
  have h2 : |(∑ l : Fin s, if σ l = y then (1 : ℝ) else 0) - (s : ℝ) * smax x y| ≤ 2 * s := by
    refine (abs_sub _ _).trans ?_
    have ha : |∑ l : Fin s, if σ l = y then (1 : ℝ) else 0| ≤ s := by
      rw [abs_of_nonneg (sum_nonneg fun l _ => by split_ifs <;> norm_num)]
      calc ∑ l : Fin s, (if σ l = y then (1 : ℝ) else 0)
          ≤ ∑ _l : Fin s, (1 : ℝ) := sum_le_sum fun l _ => by split_ifs <;> norm_num
        _ = s := by simp
    have hb : |(s : ℝ) * smax x y| ≤ s := by
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg s), abs_of_nonneg (smax_nonneg x y)]
      exact mul_le_of_le_one_right (Nat.cast_nonneg s) (smax_le_one x y)
    linarith
  calc |prodSmax σ x| * |(∑ l : Fin s, if σ l = y then (1 : ℝ) else 0) - s * smax x y|
      ≤ 1 * (2 * s) := mul_le_mul h1 h2 (abs_nonneg _) zero_le_one
    _ = 2 * s := one_mul _

private def snocEquiv (s : ℕ) : (Fin s → S) × S ≃ (Fin (s + 1) → S) where
  toFun := fun p => Fin.snoc p.1 p.2
  invFun := fun σ' => (fun l => σ' (Fin.castSucc l), σ' (Fin.last s))
  left_inv := fun ⟨σ, y⟩ => by
    ext l
    · exact Fin.snoc_castSucc (α := fun _ => S) y σ l
    · exact Fin.snoc_last (α := fun _ => S) y σ
  right_inv := fun σ' => by
    ext i
    refine Fin.lastCases ?_ ?_ i
    · exact Fin.snoc_last (α := fun _ => S) _ _
    · intro j; exact Fin.snoc_castSucc (α := fun _ => S) _ _ j

private lemma sum_repAvg_last {s : ℕ} (w : S → ℝ) (F : (Fin s → S) → S → ℝ) :
    ∑ σ : Fin s → S, ∑ y : S, (∏ l : Fin s, w (σ l)) * w y * F σ y =
      repAvg w (s + 1) (fun σ' => F (fun l => σ' (Fin.castSucc l)) (σ' (Fin.last s))) := by
  rw [repAvg, ← sum_product']
  refine sum_equiv (snocEquiv s) (fun _ => by simp) fun ⟨σ, y⟩ _ => ?_
  simp only [snocEquiv, Equiv.coe_fn_mk, Fin.prod_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]

private lemma repAvg_castSucc_eq {s : ℕ} {w : S → ℝ} (hw : ∑ R : S, w R = 1) (Φ : (Fin s → S) → ℝ) :
    repAvg w (s + 1) (fun σ' => Φ (fun l => σ' (Fin.castSucc l))) = repAvg w s Φ := by
  rw [← sum_repAvg_last w (fun σ _ => Φ σ), repAvg]
  refine sum_congr rfl fun σ _ => ?_
  have : ∑ y : S, (∏ l : Fin s, w (σ l)) * w y * Φ σ =
      (∏ l : Fin s, w (σ l)) * Φ σ * ∑ y : S, w y := by
    rw [mul_sum]; refine sum_congr rfl fun y _ => by ring
  rw [this, hw, mul_one]

private def combMat (Bθ : Fin T → Matrix S (Fin (N + 1)) ℝ) (τ : ℝ) (u : Fin T → ℝ) :
    Matrix S (Fin (N + 1)) ℝ :=
  ∑ θ : Fin T, (τ * (2 : ℝ)⁻¹ ^ ((θ : ℕ) + 1) * u θ) • Bθ θ

private lemma gibbsU_eq_smax (Bθ : Fin T → Matrix S (Fin (N + 1)) ℝ) (τ : ℝ) (h : S → ℝ)
    (u : Fin T → ℝ) (g : Fin (N + 1) → ℝ) :
    gibbsU Bθ τ h u g = smax (combMat Bθ τ u *ᵥ g + h) := by
  have harg : ∀ R, h R + τ * Yu Bθ u g R = (combMat Bθ τ u *ᵥ g + h) R := fun R => by
    simp only [combMat, Pi.add_apply, sum_mulVec, smul_mulVec, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, Yu, mul_sum]
    rw [add_comm]
    congr 1
    refine sum_congr rfl fun θ _ => by ring
  ext R
  simp only [gibbsU, Fpert, smax, harg]

private lemma mul_combMat_transpose {Bθ : Fin T → Matrix S (Fin (N + 1)) ℝ} {K : Fin T → S → S → ℝ}
    (hB : PertCov Bθ K) (τ : ℝ) (u : Fin T → ℝ) (θ : Fin T) :
    Bθ θ * (combMat Bθ τ u)ᵀ = (τ * (2 : ℝ)⁻¹ ^ ((θ : ℕ) + 1) * u θ) • Matrix.of (K θ) := by
  rw [combMat, transpose_sum, Matrix.mul_sum]
  rw [sum_eq_single θ]
  · rw [transpose_smul, Matrix.mul_smul, hB.cov θ]
  · intro θ' _ hne
    rw [transpose_smul, Matrix.mul_smul, hB.indep θ θ' hne.symm, smul_zero]
  · intro h; exact absurd (mem_univ θ) h

/-- Deterministic (fixed `h`) version of `gg_ibp`. -/
private lemma gg_ibp_det {Bθ : Fin T → Matrix S (Fin (N + 1)) ℝ} {K : Fin T → S → S → ℝ}
    (hB : PertCov Bθ K) (h : S → ℝ) (τ : ℝ) (u : Fin T → ℝ) (θ : Fin T) {s : ℕ} (hs : 1 ≤ s)
    (Φ : (Fin s → S) → ℝ) :
    ∫ g, repAvg (gibbsU Bθ τ h u g) s (fun σ => Φ σ * (Bθ θ *ᵥ g) (σ ⟨0, hs⟩)) ∂γ =
      τ * (2 : ℝ)⁻¹ ^ ((θ : ℕ) + 1) * u θ *
        ∫ g, repAvg (gibbsU Bθ τ h u g) (s + 1)
          (fun σ => Φ (fun l => σ (Fin.castSucc l)) *
            ((∑ l : Fin s, K θ (σ 0) (σ (Fin.castSucc l))) - s * K θ (σ 0) (σ (Fin.last s)))) ∂γ := by
  set C := combMat Bθ τ u
  set ξ := τ * (2 : ℝ)⁻¹ ^ ((θ : ℕ) + 1) * u θ
  have h1 : ∀ g, repAvg (gibbsU Bθ τ h u g) s (fun σ => Φ σ * (Bθ θ *ᵥ g) (σ ⟨0, hs⟩)) =
      ∑ σ : Fin s → S, Φ σ * ((Bθ θ *ᵥ g) (σ ⟨0, hs⟩) * prodSmax σ (C *ᵥ g + h)) := fun g => by
    rw [repAvg]
    refine sum_congr rfl fun σ _ => ?_
    rw [gibbsU_eq_smax, prodSmax]; ring
  simp_rw [h1]
  have hint_lhs : ∀ σ : Fin s → S,
      Integrable (fun g => Φ σ * ((Bθ θ *ᵥ g) (σ ⟨0, hs⟩) * prodSmax σ (C *ᵥ g + h))) γ := fun σ => by
    have hcont : Continuous fun g => Φ σ * ((Bθ θ *ᵥ g) (σ ⟨0, hs⟩) * prodSmax σ (C *ᵥ g + h)) :=
      continuous_const.mul (((continuous_apply (σ ⟨0, hs⟩)).comp (Lmat' (Bθ θ)).continuous).mul
        ((contDiff_prodSmax σ).continuous.comp ((Lmat' C).continuous.add continuous_const)))
    have hpg : PolyGrowth (fun g => Φ σ * ((Bθ θ *ᵥ g) (σ ⟨0, hs⟩) * prodSmax σ (C *ᵥ g + h))) :=
      ⟨|Φ σ| * ∑ c, |Bθ θ (σ ⟨0, hs⟩) c|, 1, fun g => by
        rw [pow_one, abs_mul, abs_mul, abs_of_nonneg (prodSmax_nonneg _ _)]
        have hBg : |(Bθ θ *ᵥ g) (σ ⟨0, hs⟩)| ≤ (∑ c, |Bθ θ (σ ⟨0, hs⟩) c|) * (1 + ‖g‖) := by
          rw [mulVec, dotProduct]
          refine (abs_sum_le_sum_abs _ _).trans ?_
          calc ∑ c, |Bθ θ (σ ⟨0, hs⟩) c * g c|
              ≤ ∑ c, |Bθ θ (σ ⟨0, hs⟩) c| * (1 + ‖g‖) := sum_le_sum fun c _ => by
                rw [abs_mul]
                exact mul_le_mul_of_nonneg_left ((norm_le_pi_norm g c).trans (by linarith)) (abs_nonneg _)
            _ = (∑ c, |Bθ θ (σ ⟨0, hs⟩) c|) * (1 + ‖g‖) := (sum_mul _ _ _).symm
        calc |Φ σ| * (|(Bθ θ *ᵥ g) (σ ⟨0, hs⟩)| * prodSmax σ (C *ᵥ g + h))
            ≤ |Φ σ| * (((∑ c, |Bθ θ (σ ⟨0, hs⟩) c|) * (1 + ‖g‖)) * 1) :=
              mul_le_mul_of_nonneg_left (mul_le_mul hBg (prodSmax_le_one _ _) (prodSmax_nonneg _ _)
                (mul_nonneg (sum_nonneg fun _ _ => abs_nonneg _) (by positivity))) (abs_nonneg _)
          _ = |Φ σ| * (∑ c, |Bθ θ (σ ⟨0, hs⟩) c|) * (1 + ‖g‖) := by ring⟩
    exact hpg.integrable hcont.aestronglyMeasurable
  rw [integral_finsetSum _ fun σ _ => hint_lhs σ]
  have hstep : ∀ σ : Fin s → S,
      ∫ g, Φ σ * ((Bθ θ *ᵥ g) (σ ⟨0, hs⟩) * prodSmax σ (C *ᵥ g + h)) ∂γ =
        ξ * ∫ g, Φ σ * (prodSmax σ (C *ᵥ g + h) *
          ((∑ l : Fin s, K θ (σ ⟨0, hs⟩) (σ l)) -
            s * ∑ y : S, smax (C *ᵥ g + h) y * K θ (σ ⟨0, hs⟩) y)) ∂γ := fun σ => by
    rw [integral_const_mul]
    rw [ibp_cross (Bθ θ) C h (contDiff_prodSmax σ) (K0 := 1) (K1 := 2 * s)
      (fun x => by rw [abs_of_nonneg (prodSmax_nonneg _ _)]; exact prodSmax_le_one _ _)
      (fun x y => abs_fderiv_prodSmax_single_le σ x y) (σ ⟨0, hs⟩)]
    have hBC : Bθ θ * Cᵀ = ξ • Matrix.of (K θ) := mul_combMat_transpose hB τ u θ
    simp_rw [hBC, Matrix.smul_apply, of_apply, smul_eq_mul, fderiv_prodSmax_single]
    have hint_y : ∀ y : S, Integrable (fun g => K θ (σ ⟨0, hs⟩) y *
        (prodSmax σ (C *ᵥ g + h) *
          ((∑ l : Fin s, if σ l = y then (1 : ℝ) else 0) - s * smax (C *ᵥ g + h) y))) γ := fun y => by
      have hc : Continuous fun g => K θ (σ ⟨0, hs⟩) y *
          (prodSmax σ (C *ᵥ g + h) *
            ((∑ l : Fin s, if σ l = y then (1 : ℝ) else 0) - s * smax (C *ᵥ g + h) y)) :=
        continuous_const.mul (((contDiff_prodSmax σ).continuous.comp ((Lmat' C).continuous.add continuous_const)).mul
          (continuous_const.sub (continuous_const.mul ((contDiff_smax y).continuous.comp
            ((Lmat' C).continuous.add continuous_const)))))
      have hpg : PolyGrowth (fun g => K θ (σ ⟨0, hs⟩) y *
          (prodSmax σ (C *ᵥ g + h) *
            ((∑ l : Fin s, if σ l = y then (1 : ℝ) else 0) - s * smax (C *ᵥ g + h) y))) :=
        ⟨|K θ (σ ⟨0, hs⟩) y| * (2 * s), 0, fun g => by
          rw [pow_zero, mul_one, abs_mul, ← fderiv_prodSmax_single]
          exact mul_le_mul_of_nonneg_left (abs_fderiv_prodSmax_single_le σ _ y) (abs_nonneg _)⟩
      exact hpg.integrable hc.aestronglyMeasurable
    calc Φ σ * ∑ y : S, ξ * K θ (σ ⟨0, hs⟩) y *
            ∫ g, prodSmax σ (C *ᵥ g + h) *
              ((∑ l : Fin s, if σ l = y then (1 : ℝ) else 0) - s * smax (C *ᵥ g + h) y) ∂γ
        = ξ * (Φ σ * ∑ y : S, ∫ g, K θ (σ ⟨0, hs⟩) y *
            (prodSmax σ (C *ᵥ g + h) *
              ((∑ l : Fin s, if σ l = y then (1 : ℝ) else 0) - s * smax (C *ᵥ g + h) y)) ∂γ) := by
          rw [mul_sum, mul_sum, mul_sum]
          refine sum_congr rfl fun y _ => ?_
          rw [integral_const_mul]; ring
      _ = ξ * (Φ σ * ∫ g, ∑ y : S, K θ (σ ⟨0, hs⟩) y *
            (prodSmax σ (C *ᵥ g + h) *
              ((∑ l : Fin s, if σ l = y then (1 : ℝ) else 0) - s * smax (C *ᵥ g + h) y)) ∂γ) := by
          rw [← integral_finsetSum _ fun y _ => hint_y y]
      _ = ξ * ∫ g, Φ σ * (prodSmax σ (C *ᵥ g + h) *
            ((∑ l : Fin s, K θ (σ ⟨0, hs⟩) (σ l)) -
              s * ∑ y : S, smax (C *ᵥ g + h) y * K θ (σ ⟨0, hs⟩) y)) ∂γ := by
          rw [← integral_const_mul]
          congr 2; ext g; congr 1
          have hsum1 : ∑ y : S, K θ (σ ⟨0, hs⟩) y * (∑ l : Fin s, if σ l = y then (1 : ℝ) else 0) =
              ∑ l : Fin s, K θ (σ ⟨0, hs⟩) (σ l) := by
            simp_rw [mul_sum]; rw [sum_comm]
            refine sum_congr rfl fun l _ => ?_
            simp [mul_ite]
          calc ∑ y : S, K θ (σ ⟨0, hs⟩) y * (prodSmax σ (C *ᵥ g + h) *
                  ((∑ l : Fin s, if σ l = y then (1 : ℝ) else 0) - s * smax (C *ᵥ g + h) y))
              = prodSmax σ (C *ᵥ g + h) *
                  ((∑ y : S, K θ (σ ⟨0, hs⟩) y * (∑ l : Fin s, if σ l = y then (1 : ℝ) else 0)) -
                    s * ∑ y : S, smax (C *ᵥ g + h) y * K θ (σ ⟨0, hs⟩) y) := by
                rw [mul_sub, mul_sum, mul_sum, mul_sum, ← sum_sub_distrib]
                refine sum_congr rfl fun y _ => by ring
            _ = _ := by rw [hsum1]
  simp_rw [hstep, ← mul_sum]
  congr 1
  have hint_rhs : ∀ σ : Fin s → S, Integrable (fun g => Φ σ * (prodSmax σ (C *ᵥ g + h) *
      ((∑ l : Fin s, K θ (σ ⟨0, hs⟩) (σ l)) -
        s * ∑ y : S, smax (C *ᵥ g + h) y * K θ (σ ⟨0, hs⟩) y))) γ := fun σ => by
    have hc : Continuous fun g => Φ σ * (prodSmax σ (C *ᵥ g + h) *
        ((∑ l : Fin s, K θ (σ ⟨0, hs⟩) (σ l)) -
          s * ∑ y : S, smax (C *ᵥ g + h) y * K θ (σ ⟨0, hs⟩) y)) :=
      continuous_const.mul (((contDiff_prodSmax σ).continuous.comp ((Lmat' C).continuous.add continuous_const)).mul
        (continuous_const.sub (continuous_const.mul (continuous_finsetSum _ fun y _ =>
          ((contDiff_smax y).continuous.comp ((Lmat' C).continuous.add continuous_const)).mul continuous_const))))
    have hpg : PolyGrowth (fun g => Φ σ * (prodSmax σ (C *ᵥ g + h) *
        ((∑ l : Fin s, K θ (σ ⟨0, hs⟩) (σ l)) -
          s * ∑ y : S, smax (C *ᵥ g + h) y * K θ (σ ⟨0, hs⟩) y))) :=
      ⟨|Φ σ| * (2 * s), 0, fun g => by
        rw [pow_zero, mul_one, abs_mul, abs_mul, abs_of_nonneg (prodSmax_nonneg _ _)]
        have hK1 : |∑ l : Fin s, K θ (σ ⟨0, hs⟩) (σ l)| ≤ s := by
          refine (abs_sum_le_sum_abs _ _).trans ?_
          calc ∑ l : Fin s, |K θ (σ ⟨0, hs⟩) (σ l)| ≤ ∑ _l : Fin s, (1 : ℝ) := sum_le_sum fun l _ => hB.bdd θ _ _
            _ = s := by simp
        have hK2 : |(s : ℝ) * ∑ y : S, smax (C *ᵥ g + h) y * K θ (σ ⟨0, hs⟩) y| ≤ s := by
          rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg s)]
          refine mul_le_of_le_one_right (Nat.cast_nonneg s) ?_
          refine (abs_sum_le_sum_abs _ _).trans ?_
          calc ∑ y : S, |smax (C *ᵥ g + h) y * K θ (σ ⟨0, hs⟩) y|
              ≤ ∑ y : S, smax (C *ᵥ g + h) y * 1 := sum_le_sum fun y _ => by
                rw [abs_mul, abs_of_nonneg (smax_nonneg _ _)]
                exact mul_le_mul_of_nonneg_left (hB.bdd θ _ _) (smax_nonneg _ _)
            _ = 1 := by simp [sum_smax]
        calc |Φ σ| * (prodSmax σ (C *ᵥ g + h) *
                |(∑ l : Fin s, K θ (σ ⟨0, hs⟩) (σ l)) - s * ∑ y : S, smax (C *ᵥ g + h) y * K θ (σ ⟨0, hs⟩) y|)
            ≤ |Φ σ| * (1 * (2 * s)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul (prodSmax_le_one _ _) ((abs_sub _ _).trans (by linarith))
                (abs_nonneg _) zero_le_one) (abs_nonneg _)
          _ = |Φ σ| * (2 * s) := by ring⟩
    exact hpg.integrable hc.aestronglyMeasurable
  rw [← integral_finsetSum _ fun σ _ => hint_rhs σ]
  congr 1; ext g
  rw [gibbsU_eq_smax]
  set w := smax (C *ᵥ g + h)
  have h0 : ∀ σ' : Fin (s + 1) → S, σ' 0 = σ' (Fin.castSucc ⟨0, hs⟩) := fun _ => rfl
  have hrw : repAvg w (s + 1)
      (fun σ' => Φ (fun l => σ' (Fin.castSucc l)) *
        ((∑ l : Fin s, K θ (σ' 0) (σ' (Fin.castSucc l))) - s * K θ (σ' 0) (σ' (Fin.last s)))) =
      ∑ σ : Fin s → S, ∑ y : S, (∏ l : Fin s, w (σ l)) * w y *
        (Φ σ * ((∑ l : Fin s, K θ (σ ⟨0, hs⟩) (σ l)) - s * K θ (σ ⟨0, hs⟩) y)) :=
    (sum_repAvg_last w (fun σ y => Φ σ * ((∑ l : Fin s, K θ (σ ⟨0, hs⟩) (σ l)) - s * K θ (σ ⟨0, hs⟩) y))).symm
  rw [hrw]
  refine sum_congr rfl fun σ _ => ?_
  rw [prodSmax]
  have hsumw : ∑ y : S, w y = 1 := sum_smax _
  calc Φ σ * ((∏ l : Fin s, w (σ l)) *
          ((∑ l : Fin s, K θ (σ ⟨0, hs⟩) (σ l)) - s * ∑ y : S, w y * K θ (σ ⟨0, hs⟩) y))
      = (∏ l : Fin s, w (σ l)) * Φ σ *
          ((∑ y : S, w y) * (∑ l : Fin s, K θ (σ ⟨0, hs⟩) (σ l)) - s * ∑ y : S, w y * K θ (σ ⟨0, hs⟩) y) := by
        rw [hsumw, one_mul]; ring
    _ = ∑ y : S, (∏ l : Fin s, w (σ l)) * w y *
          (Φ σ * ((∑ l : Fin s, K θ (σ ⟨0, hs⟩) (σ l)) - s * K θ (σ ⟨0, hs⟩) y)) := by
        rw [sum_mul, mul_sum, ← sum_sub_distrib, mul_sum]
        refine sum_congr rfl fun y _ => by ring

/-- **`lem:gg`, Step 1** (Gaussian integration by parts in `Y_θ`): with `ξ = τ 2^{-j(θ)} u_θ`,
`E⟨Φ Y_θ(σ₀)⟩ = ξ E⟨Φ (Σ_{ℓ<s} K_θ(σ₀,σ_ℓ) − s K_θ(σ₀,σ_s))⟩`. -/
theorem gg_ibp {Bθ : Fin T → Matrix S (Fin (N + 1)) ℝ} {K : Fin T → S → S → ℝ} (hB : PertCov Bθ K)
    {H : Ω → S → ℝ} (hH : Measurable H) (τ : ℝ) (u : Fin T → ℝ) (θ : Fin T) {s : ℕ} (hs : 1 ≤ s)
    (Φ : (Fin s → S) → ℝ) :
    ∫ z, repAvg (gibbsU Bθ τ (H z.1) u z.2) s
        (fun σ => Φ σ * (Bθ θ *ᵥ z.2) (σ ⟨0, hs⟩)) ∂(P.prod γ) =
      τ * (2 : ℝ)⁻¹ ^ ((θ : ℕ) + 1) * u θ *
        ∫ z, repAvg (gibbsU Bθ τ (H z.1) u z.2) (s + 1)
          (fun σ => Φ (fun l => σ (Fin.castSucc l)) *
            ((∑ l : Fin s, K θ (σ 0) (σ (Fin.castSucc l))) - s * K θ (σ 0) (σ (Fin.last s)))) ∂(P.prod γ) := by
  have hm_gibbs : ∀ R, Measurable (fun z : Ω × (Fin (N + 1) → ℝ) => gibbsU Bθ τ (H z.1) u z.2 R) := fun R => by
    have hm_arg : ∀ R', Measurable (fun z : Ω × (Fin (N + 1) → ℝ) => H z.1 R' + τ * Yu Bθ u z.2 R') := fun R' => by
      have hm_Yu : Measurable (fun z : Ω × (Fin (N + 1) → ℝ) => Yu Bθ u z.2 R') := by
        unfold Yu
        exact Finset.measurable_sum univ fun θ' _ =>
          measurable_const.mul ((measurable_pi_apply R').comp
            ((Lmat' (Bθ θ')).continuous.measurable.comp measurable_snd))
      exact ((measurable_pi_apply R').comp (hH.comp measurable_fst)).add (measurable_const.mul hm_Yu)
    exact ((hm_arg R).sub ((Finset.measurable_sum _ fun R' _ => (hm_arg R').exp).log)).exp
  have hm_lhs : Measurable (fun z : Ω × (Fin (N + 1) → ℝ) =>
      repAvg (gibbsU Bθ τ (H z.1) u z.2) s (fun σ => Φ σ * (Bθ θ *ᵥ z.2) (σ ⟨0, hs⟩))) :=
    Finset.measurable_sum _ fun σ _ =>
      (Finset.measurable_prod _ fun l _ => hm_gibbs (σ l)).mul
        (measurable_const.mul ((measurable_pi_apply (σ ⟨0, hs⟩)).comp
          ((Lmat' (Bθ θ)).continuous.measurable.comp measurable_snd)))
  have hm_rhs : Measurable (fun z : Ω × (Fin (N + 1) → ℝ) =>
      repAvg (gibbsU Bθ τ (H z.1) u z.2) (s + 1)
        (fun σ => Φ (fun l => σ (Fin.castSucc l)) *
          ((∑ l : Fin s, K θ (σ 0) (σ (Fin.castSucc l))) - s * K θ (σ 0) (σ (Fin.last s))))) :=
    Finset.measurable_sum _ fun σ _ =>
      (Finset.measurable_prod _ fun l _ => hm_gibbs (σ l)).mul measurable_const
  set MΦ : ℝ := ∑ σ : Fin s → S, |Φ σ|
  set MB : ℝ := ∑ R : S, ∑ c : Fin (N + 1), |Bθ θ R c|
  have hint_lhs : Integrable (fun z : Ω × (Fin (N + 1) → ℝ) =>
      repAvg (gibbsU Bθ τ (H z.1) u z.2) s (fun σ => Φ σ * (Bθ θ *ᵥ z.2) (σ ⟨0, hs⟩))) (P.prod γ) := by
    have hpg : PolyGrowth (fun g : Fin (N + 1) → ℝ => MΦ * MB * (1 + ‖g‖)) :=
      ⟨MΦ * MB, 1, fun g => by rw [pow_one, abs_of_nonneg (by positivity)]⟩
    have hdom : Integrable (fun z : Ω × (Fin (N + 1) → ℝ) => MΦ * MB * (1 + ‖z.2‖)) (P.prod γ) :=
      (hpg.integrable (continuous_const.mul (continuous_const.add continuous_norm)).aestronglyMeasurable).comp_snd P
    refine hdom.mono' hm_lhs.aestronglyMeasurable (Filter.Eventually.of_forall fun z => ?_)
    rw [Real.norm_eq_abs, repAvg]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ σ : Fin s → S, |(∏ l, gibbsU Bθ τ (H z.1) u z.2 (σ l)) * (Φ σ * (Bθ θ *ᵥ z.2) (σ ⟨0, hs⟩))|
        ≤ ∑ σ : Fin s → S, |Φ σ| * (MB * (1 + ‖z.2‖)) := sum_le_sum fun σ _ => by
          rw [abs_mul, abs_mul, gibbsU_eq_smax]
          have hp : |∏ l : Fin s, smax (combMat Bθ τ u *ᵥ z.2 + H z.1) (σ l)| ≤ 1 := by
            change |prodSmax σ (combMat Bθ τ u *ᵥ z.2 + H z.1)| ≤ 1
            rw [abs_of_nonneg (prodSmax_nonneg σ _)]; exact prodSmax_le_one σ _
          have hBg : |(Bθ θ *ᵥ z.2) (σ ⟨0, hs⟩)| ≤ MB * (1 + ‖z.2‖) := by
            rw [mulVec, dotProduct]
            refine (abs_sum_le_sum_abs _ _).trans ?_
            have hrow : ∑ c, |Bθ θ (σ ⟨0, hs⟩) c| ≤ MB :=
              single_le_sum (f := fun R : S => ∑ c, |Bθ θ R c|)
                (fun R _ => sum_nonneg fun _ _ => abs_nonneg _) (mem_univ (σ ⟨0, hs⟩))
            calc ∑ c, |Bθ θ (σ ⟨0, hs⟩) c * z.2 c|
                ≤ ∑ c, |Bθ θ (σ ⟨0, hs⟩) c| * (1 + ‖z.2‖) := sum_le_sum fun c _ => by
                  rw [abs_mul]
                  exact mul_le_mul_of_nonneg_left ((norm_le_pi_norm z.2 c).trans (by linarith)) (abs_nonneg _)
              _ = (∑ c, |Bθ θ (σ ⟨0, hs⟩) c|) * (1 + ‖z.2‖) := (sum_mul _ _ _).symm
              _ ≤ MB * (1 + ‖z.2‖) := mul_le_mul_of_nonneg_right hrow (by positivity)
          calc |∏ l, smax (combMat Bθ τ u *ᵥ z.2 + H z.1) (σ l)| * (|Φ σ| * |(Bθ θ *ᵥ z.2) (σ ⟨0, hs⟩)|)
              ≤ 1 * (|Φ σ| * (MB * (1 + ‖z.2‖))) :=
                mul_le_mul hp (mul_le_mul_of_nonneg_left hBg (abs_nonneg _)) (by positivity) zero_le_one
            _ = |Φ σ| * (MB * (1 + ‖z.2‖)) := one_mul _
      _ = MΦ * MB * (1 + ‖z.2‖) := by rw [← sum_mul]; ring
  have hint_rhs : Integrable (fun z : Ω × (Fin (N + 1) → ℝ) =>
      repAvg (gibbsU Bθ τ (H z.1) u z.2) (s + 1)
        (fun σ => Φ (fun l => σ (Fin.castSucc l)) *
          ((∑ l : Fin s, K θ (σ 0) (σ (Fin.castSucc l))) - s * K θ (σ 0) (σ (Fin.last s))))) (P.prod γ) := by
    refine Integrable.of_bound hm_rhs.aestronglyMeasurable ((Fintype.card S : ℝ) * MΦ * (2 * s))
      (Filter.Eventually.of_forall fun z => ?_)
    rw [Real.norm_eq_abs, repAvg]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have hterm : ∀ σ : Fin (s + 1) → S,
        |(∏ l, gibbsU Bθ τ (H z.1) u z.2 (σ l)) *
          (Φ (fun l => σ (Fin.castSucc l)) *
            ((∑ l : Fin s, K θ (σ 0) (σ (Fin.castSucc l))) - s * K θ (σ 0) (σ (Fin.last s))))| ≤
          |Φ (fun l => σ (Fin.castSucc l))| * (2 * s) := fun σ => by
      rw [abs_mul, abs_mul, gibbsU_eq_smax]
      have hp : |∏ l, smax (combMat Bθ τ u *ᵥ z.2 + H z.1) (σ l)| ≤ 1 := by
        change |prodSmax σ (combMat Bθ τ u *ᵥ z.2 + H z.1)| ≤ 1
        rw [abs_of_nonneg (prodSmax_nonneg σ _)]; exact prodSmax_le_one σ _
      have hK : |(∑ l : Fin s, K θ (σ 0) (σ (Fin.castSucc l))) - (s : ℝ) * K θ (σ 0) (σ (Fin.last s))| ≤ 2 * s := by
        refine (abs_sub _ _).trans ?_
        have ha : |∑ l : Fin s, K θ (σ 0) (σ (Fin.castSucc l))| ≤ s := by
          refine (abs_sum_le_sum_abs _ _).trans ?_
          calc ∑ l : Fin s, |K θ (σ 0) (σ (Fin.castSucc l))| ≤ ∑ _l : Fin s, (1 : ℝ) :=
                sum_le_sum fun l _ => hB.bdd θ _ _
            _ = s := by simp
        have hb : |(s : ℝ) * K θ (σ 0) (σ (Fin.last s))| ≤ s := by
          rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg s)]
          exact mul_le_of_le_one_right (Nat.cast_nonneg s) (hB.bdd θ _ _)
        linarith
      calc |∏ l, smax (combMat Bθ τ u *ᵥ z.2 + H z.1) (σ l)| *
            (|Φ (fun l => σ (Fin.castSucc l))| *
              |(∑ l : Fin s, K θ (σ 0) (σ (Fin.castSucc l))) - (s : ℝ) * K θ (σ 0) (σ (Fin.last s))|)
          ≤ 1 * (|Φ (fun l => σ (Fin.castSucc l))| * (2 * s)) :=
            mul_le_mul hp (mul_le_mul_of_nonneg_left hK (abs_nonneg _)) (by positivity) zero_le_one
        _ = |Φ (fun l => σ (Fin.castSucc l))| * (2 * s) := one_mul _
    refine (sum_le_sum fun σ _ => hterm σ).trans ?_
    rw [← sum_mul]
    have hsum : ∑ σ : Fin (s + 1) → S, |Φ (fun l => σ (Fin.castSucc l))| = (Fintype.card S : ℝ) * MΦ := by
      calc ∑ σ : Fin (s + 1) → S, |Φ (fun l => σ (Fin.castSucc l))|
          = ∑ p : (Fin s → S) × S, |Φ p.1| := by
            symm
            refine sum_equiv (snocEquiv s) (fun _ => by simp) fun ⟨σ, y⟩ _ => ?_
            simp [snocEquiv]
        _ = ∑ σ : Fin s → S, ∑ _y : S, |Φ σ| := Fintype.sum_prod_type _
        _ = (Fintype.card S : ℝ) * MΦ := by
            simp [MΦ, sum_const, nsmul_eq_mul, ← mul_sum]
    rw [hsum]
  rw [MeasureTheory.integral_prod _ hint_lhs, MeasureTheory.integral_prod _ hint_rhs, ← integral_const_mul]
  congr 1; ext ω
  exact gg_ibp_det hB (H ω) τ u θ hs Φ

/-! ### Helpers for `lem_gg` -/

private lemma convexOn_of_monotone_hasDerivAt {f f' : ℝ → ℝ} (hf : ∀ x, HasDerivAt f (f' x) x)
    (hm : Monotone f') : ConvexOn ℝ Set.univ f := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
  have haux : ∀ x y a b : ℝ, x ≤ y → 0 ≤ a → 0 ≤ b → a + b = 1 →
      f (a * x + b * y) ≤ a * f x + b * f y := by
    intro x y a b hxy ha hb hab
    by_cases h1 : a = 0
    · subst h1; simp only [zero_mul, zero_add] at hab ⊢; rw [hab, one_mul, one_mul]
    by_cases h2 : b = 0
    · subst h2; simp only [zero_mul, add_zero] at hab ⊢; rw [hab, one_mul, one_mul]
    by_cases h3 : x = y
    · subst h3; rw [← add_mul, hab, one_mul, ← add_mul, hab, one_mul]
    have ha' : 0 < a := lt_of_le_of_ne ha (Ne.symm h1)
    have hb' : 0 < b := lt_of_le_of_ne hb (Ne.symm h2)
    have hxy' : x < y := lt_of_le_of_ne hxy h3
    set z := a * x + b * y
    have hzx : z - x = b * (y - x) := by
      have : z - x = (a * x + b * y) - (a + b) * x := by rw [hab, one_mul]
      linarith
    have hyz : y - z = a * (y - x) := by
      have : y - z = (a + b) * y - (a * x + b * y) := by rw [hab, one_mul]
      linarith
    have hxz : x < z := by linarith [mul_pos hb' (sub_pos.2 hxy')]
    have hzy : z < y := by linarith [mul_pos ha' (sub_pos.2 hxy')]
    have hcont : Continuous f := continuous_iff_continuousAt.2 fun t => (hf t).continuousAt
    obtain ⟨c₁, ⟨hx1, hc1z⟩, hslope1⟩ := exists_hasDerivAt_eq_slope f f' hxz hcont.continuousOn
      (fun t _ => hf t)
    obtain ⟨c₂, ⟨hz2, hc2y⟩, hslope2⟩ := exists_hasDerivAt_eq_slope f f' hzy hcont.continuousOn
      (fun t _ => hf t)
    have hle : (f z - f x) / (z - x) ≤ (f y - f z) / (y - z) := by
      rw [← hslope1, ← hslope2]; exact hm (hc1z.trans hz2).le
    have hmul : (f z - f x) * (y - z) ≤ (f y - f z) * (z - x) := by
      have h1' : 0 < z - x := sub_pos.2 hxz
      have h2' : 0 < y - z := sub_pos.2 hzy
      rwa [div_le_div_iff₀ h1' h2'] at hle
    rw [hzx, hyz] at hmul
    have hsub : 0 < y - x := sub_pos.2 hxy'
    have hfinal : f z * (y - x) ≤ (a * f x + b * f y) * (y - x) := by
      have : (a + b) * f z * (y - x) ≤ (a * f x + b * f y) * (y - x) := by linarith
      rwa [hab, one_mul] at this
    exact le_of_mul_le_mul_right hfinal hsub
  rcases le_total x y with hxy | hyx
  · simpa [smul_eq_mul] using haux x y a b hxy ha hb hab
  · simpa [smul_eq_mul, add_comm] using haux y x b a hyx hb ha (by linarith)

private lemma abs_log_sum_exp_le (x : S → ℝ) :
    |log (∑ R : S, exp (x R))| ≤ (∑ R : S, |x R|) + log (Fintype.card S) := by
  have hS : 1 ≤ (Fintype.card S : ℝ) := by exact_mod_cast Fintype.card_pos (α := S)
  have hlogS : 0 ≤ log (Fintype.card S) := log_nonneg hS
  have hsum_nn : 0 ≤ ∑ R : S, |x R| := sum_nonneg fun _ _ => abs_nonneg _
  rw [abs_le]
  constructor
  · obtain ⟨R₀⟩ := ‹Nonempty S›
    have h1 : exp (x R₀) ≤ ∑ R : S, exp (x R) :=
      single_le_sum (fun R _ => (exp_pos _).le) (mem_univ R₀)
    have h2 : x R₀ ≤ log (∑ R : S, exp (x R)) := by
      rw [← log_exp (x R₀)]
      exact log_le_log (exp_pos _) h1
    have h3 : |x R₀| ≤ ∑ R : S, |x R| :=
      single_le_sum (f := fun R => |x R|) (fun R _ => abs_nonneg _) (mem_univ R₀)
    have h4 : -|x R₀| ≤ x R₀ := neg_abs_le _
    linarith
  · have h1 : ∑ R : S, exp (x R) ≤ (Fintype.card S : ℝ) * exp (∑ R' : S, |x R'|) := by
      calc ∑ R : S, exp (x R)
          ≤ ∑ _R : S, exp (∑ R' : S, |x R'|) := sum_le_sum fun R _ =>
            exp_le_exp.2 ((le_abs_self (x R)).trans
              (single_le_sum (f := fun R' => |x R'|) (fun _ _ => abs_nonneg _) (mem_univ R)))
        _ = (Fintype.card S : ℝ) * exp (∑ R' : S, |x R'|) := by simp [sum_const, nsmul_eq_mul]
    calc log (∑ R : S, exp (x R))
        ≤ log ((Fintype.card S : ℝ) * exp (∑ R' : S, |x R'|)) := log_le_log (sum_exp_pos x) h1
      _ = log (Fintype.card S) + (∑ R' : S, |x R'|) := by
          rw [log_mul (by linarith) (exp_pos _).ne', log_exp]
      _ = (∑ R : S, |x R|) + log (Fintype.card S) := add_comm _ _

private lemma integrable_Fpert {Bθ : Fin T → Matrix S (Fin (N + 1)) ℝ} {H : Ω → S → ℝ}
    (hH : Measurable H) (hHint : ∀ R, Integrable (fun ω => H ω R) P) (τ : ℝ) (u : Fin T → ℝ) :
    Integrable (fun z : Ω × (Fin (N + 1) → ℝ) => Fpert Bθ τ (H z.1) u z.2) (P.prod γ) := by
  have hm_arg : ∀ R, Measurable (fun z : Ω × (Fin (N + 1) → ℝ) => H z.1 R + τ * Yu Bθ u z.2 R) := fun R => by
    have hm_Yu : Measurable (fun z : Ω × (Fin (N + 1) → ℝ) => Yu Bθ u z.2 R) := by
      unfold Yu
      exact Finset.measurable_sum univ fun θ' _ =>
        measurable_const.mul ((measurable_pi_apply R).comp
          ((Lmat' (Bθ θ')).continuous.measurable.comp measurable_snd))
    exact ((measurable_pi_apply R).comp (hH.comp measurable_fst)).add (measurable_const.mul hm_Yu)
  have hm : Measurable (fun z : Ω × (Fin (N + 1) → ℝ) => Fpert Bθ τ (H z.1) u z.2) :=
    (Finset.measurable_sum univ fun R _ => (hm_arg R).exp).log
  have h1 : Integrable (fun z : Ω × (Fin (N + 1) → ℝ) => ∑ R : S, |H z.1 R|) (P.prod γ) :=
    integrable_finsetSum univ fun R _ => by
      simpa [Real.norm_eq_abs] using (hHint R).norm.comp_fst γ
  have h2 : Integrable (fun z : Ω × (Fin (N + 1) → ℝ) => |τ| * ∑ R : S, |Yu Bθ u z.2 R|) (P.prod γ) := by
    have hcont : Continuous (fun g : Fin (N + 1) → ℝ => |τ| * ∑ R : S, |Yu Bθ u g R|) :=
      continuous_const.mul (continuous_finsetSum univ fun R _ =>
        (continuous_finsetSum univ fun θ' _ =>
          continuous_const.mul ((continuous_apply R).comp (Lmat' (Bθ θ')).continuous)).abs)
    set M := |τ| * ∑ R : S, ∑ θ' : Fin T, |(2 : ℝ)⁻¹ ^ ((θ' : ℕ) + 1) * u θ'| * ∑ c, |Bθ θ' R c|
    have hpg : PolyGrowth (fun g : Fin (N + 1) → ℝ => |τ| * ∑ R : S, |Yu Bθ u g R|) :=
      ⟨M, 1, fun g => by
        rw [pow_one, abs_of_nonneg (mul_nonneg (abs_nonneg _) (sum_nonneg fun _ _ => abs_nonneg _)), mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        rw [sum_mul]
        refine sum_le_sum fun R _ => ?_
        unfold Yu
        refine (abs_sum_le_sum_abs _ _).trans ?_
        rw [sum_mul]
        refine sum_le_sum fun θ' _ => ?_
        rw [abs_mul, mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        rw [mulVec, dotProduct]
        refine (abs_sum_le_sum_abs _ _).trans ?_
        rw [sum_mul]
        refine sum_le_sum fun c _ => ?_
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left ((norm_le_pi_norm g c).trans (by linarith)) (abs_nonneg _)⟩
    exact (hpg.integrable hcont.aestronglyMeasurable).comp_snd P
  have hdom : Integrable (fun z : Ω × (Fin (N + 1) → ℝ) =>
      (∑ R : S, |H z.1 R|) + |τ| * (∑ R : S, |Yu Bθ u z.2 R|) + log (Fintype.card S)) (P.prod γ) :=
    (h1.add h2).add (integrable_const _)
  refine hdom.mono' hm.aestronglyMeasurable (Filter.Eventually.of_forall fun z => ?_)
  rw [Real.norm_eq_abs, Fpert]
  refine (abs_log_sum_exp_le _).trans ?_
  have htri : ∑ R : S, |H z.1 R + τ * Yu Bθ u z.2 R| ≤
      (∑ R : S, |H z.1 R|) + |τ| * ∑ R : S, |Yu Bθ u z.2 R| := by
    rw [mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun R _ => ?_
    calc |H z.1 R + τ * Yu Bθ u z.2 R| ≤ |H z.1 R| + |τ * Yu Bθ u z.2 R| := abs_add_le _ _
      _ = |H z.1 R| + |τ| * |Yu Bθ u z.2 R| := by rw [abs_mul]
  linarith

private lemma abs_repAvg_le {w : S → ℝ} (hw0 : ∀ R, 0 ≤ w R) (hw1 : ∑ R : S, w R = 1)
    {s : ℕ} {Φ : (Fin s → S) → ℝ} {M : ℝ} (hM : ∀ σ, |Φ σ| ≤ M) (hM0 : 0 ≤ M) :
    |repAvg w s Φ| ≤ M := by
  have hsum_prod : ∑ σ : Fin s → S, ∏ l : Fin s, w (σ l) = 1 := by
    rw [← Fintype.prod_sum (fun (_ : Fin s) (R : S) => w R)]
    simp [hw1]
  rw [repAvg]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ σ : Fin s → S, |(∏ l : Fin s, w (σ l)) * Φ σ|
      ≤ ∑ σ : Fin s → S, (∏ l : Fin s, w (σ l)) * M := sum_le_sum fun σ _ => by
        rw [abs_mul, abs_of_nonneg (prod_nonneg fun l _ => hw0 _)]
        exact mul_le_mul_of_nonneg_left (hM σ) (prod_nonneg fun l _ => hw0 _)
    _ = (∑ σ : Fin s → S, ∏ l : Fin s, w (σ l)) * M := (sum_mul _ _ _).symm
    _ = M := by rw [hsum_prod, one_mul]

private lemma abs_ggDefect_le_two {w : Ω × (Fin (N + 1) → ℝ) → S → ℝ}
    (hw0 : ∀ z R, 0 ≤ w z R) (hw1 : ∀ z, ∑ R : S, w z R = 1)
    {s : ℕ} (hs : 1 ≤ s) {Φ : (Fin s → S) → ℝ} (hΦ : ∀ σ, |Φ σ| ≤ 1)
    {K : S → S → ℝ} (hK : ∀ R R', |K R R'| ≤ 1) :
    |ggDefect P w s Φ K| ≤ 2 := by
  have hprob : (P.prod γ).real Set.univ = 1 := by simp [Measure.real]
  have hint_le : ∀ {f : Ω × (Fin (N + 1) → ℝ) → ℝ}, (∀ z, |f z| ≤ 1) → |∫ z, f z ∂(P.prod γ)| ≤ 1 := fun {f} hf => by
    calc |∫ z, f z ∂(P.prod γ)|
        ≤ ∫ z, |f z| ∂(P.prod γ) := abs_integral_le_integral_abs
      _ ≤ ∫ _z, (1 : ℝ) ∂(P.prod γ) := by
          by_cases hfi : Integrable (fun z => |f z|) (P.prod γ)
          · exact integral_mono hfi (integrable_const 1) hf
          · rw [integral_undef hfi]; simp
      _ = 1 := by simp
  have h1 : |∫ z, repAvg (w z) (s + 1) (fun σ => Φ (fun l => σ (Fin.castSucc l)) * K (σ 0) (σ (Fin.last s))) ∂(P.prod γ)| ≤ 1 :=
    hint_le fun z => abs_repAvg_le (hw0 z) (hw1 z) (fun σ => by
      rw [abs_mul]; exact (mul_le_mul (hΦ _) (hK _ _) (abs_nonneg _) zero_le_one).trans (by norm_num)) zero_le_one
  have h2 : |∫ z, repAvg (w z) (s + 1) (fun σ => Φ (fun l => σ (Fin.castSucc l))) ∂(P.prod γ)| ≤ 1 :=
    hint_le fun z => abs_repAvg_le (hw0 z) (hw1 z) (fun σ => hΦ _) zero_le_one
  have h3 : |∫ z, repAvg (w z) 2 (fun σ => K (σ 0) (σ 1)) ∂(P.prod γ)| ≤ 1 :=
    hint_le fun z => abs_repAvg_le (hw0 z) (hw1 z) (fun σ => hK _ _) zero_le_one
  have h4 : |∑ ℓ ∈ univ.filter (fun ℓ : Fin (s + 1) => 1 ≤ (ℓ : ℕ) ∧ (ℓ : ℕ) < s),
      ∫ z, repAvg (w z) (s + 1) (fun σ => Φ (fun l => σ (Fin.castSucc l)) * K (σ 0) (σ ℓ)) ∂(P.prod γ)| ≤ s - 1 := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have hcard : (univ.filter (fun ℓ : Fin (s + 1) => 1 ≤ (ℓ : ℕ) ∧ (ℓ : ℕ) < s)).card ≤ s - 1 := by
      have hsub : univ.filter (fun ℓ : Fin (s + 1) => 1 ≤ (ℓ : ℕ) ∧ (ℓ : ℕ) < s) ⊆
          (Finset.Ico 1 s).attach.image (fun x => ⟨x.1, by have := (Finset.mem_Ico.1 x.2).2; omega⟩) := by
        intro ℓ hℓ
        simp only [mem_filter, mem_univ, true_and] at hℓ
        simp only [mem_image, mem_attach, true_and, Subtype.exists, Finset.mem_Ico]
        exact ⟨ℓ.1, hℓ, Fin.ext rfl⟩
      calc (univ.filter (fun ℓ : Fin (s + 1) => 1 ≤ (ℓ : ℕ) ∧ (ℓ : ℕ) < s)).card
          ≤ ((Finset.Ico 1 s).attach.image _).card := card_le_card hsub
        _ ≤ (Finset.Ico 1 s).attach.card := card_image_le
        _ = s - 1 := by simp
    calc ∑ ℓ ∈ univ.filter (fun ℓ : Fin (s + 1) => 1 ≤ (ℓ : ℕ) ∧ (ℓ : ℕ) < s),
          |∫ z, repAvg (w z) (s + 1) (fun σ => Φ (fun l => σ (Fin.castSucc l)) * K (σ 0) (σ ℓ)) ∂(P.prod γ)|
        ≤ ∑ _ℓ ∈ univ.filter (fun ℓ : Fin (s + 1) => 1 ≤ (ℓ : ℕ) ∧ (ℓ : ℕ) < s), (1 : ℝ) :=
          sum_le_sum fun ℓ _ => hint_le fun z => abs_repAvg_le (hw0 z) (hw1 z) (fun σ => by
            rw [abs_mul]; exact (mul_le_mul (hΦ _) (hK _ _) (abs_nonneg _) zero_le_one).trans (by norm_num)) zero_le_one
      _ = ((univ.filter (fun ℓ : Fin (s + 1) => 1 ≤ (ℓ : ℕ) ∧ (ℓ : ℕ) < s)).card : ℝ) := by simp
      _ ≤ (s - 1 : ℕ) := by exact_mod_cast hcard
      _ = (s : ℝ) - 1 := by rw [Nat.cast_sub hs, Nat.cast_one]
  have hspos : (0 : ℝ) < s := by exact_mod_cast hs
  unfold ggDefect
  have ha : |1 / (s : ℝ) * (∫ z, repAvg (w z) (s + 1) (fun σ => Φ (fun l => σ (Fin.castSucc l))) ∂(P.prod γ)) *
      (∫ z, repAvg (w z) 2 (fun σ => K (σ 0) (σ 1)) ∂(P.prod γ))| ≤ 1 / s := by
    rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / s)]
    calc (1 / (s : ℝ)) * |∫ z, repAvg (w z) (s + 1) (fun σ => Φ (fun l => σ (Fin.castSucc l))) ∂(P.prod γ)| *
          |∫ z, repAvg (w z) 2 (fun σ => K (σ 0) (σ 1)) ∂(P.prod γ)|
        ≤ (1 / (s : ℝ)) * 1 * 1 := by
          gcongr
      _ = 1 / s := by ring
  have hb : |1 / (s : ℝ) * ∑ ℓ ∈ univ.filter (fun ℓ : Fin (s + 1) => 1 ≤ (ℓ : ℕ) ∧ (ℓ : ℕ) < s),
      ∫ z, repAvg (w z) (s + 1) (fun σ => Φ (fun l => σ (Fin.castSucc l)) * K (σ 0) (σ ℓ)) ∂(P.prod γ)| ≤
      ((s : ℝ) - 1) / s := by
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / s)]
    calc (1 / (s : ℝ)) * _ ≤ (1 / (s : ℝ)) * ((s : ℝ) - 1) := mul_le_mul_of_nonneg_left h4 (by positivity)
      _ = ((s : ℝ) - 1) / s := by ring
  have hsum_s : 1 / (s : ℝ) + ((s : ℝ) - 1) / s = 1 := by field_simp; ring
  calc |((∫ z, repAvg (w z) (s + 1) (fun σ => Φ (fun l => σ (Fin.castSucc l)) * K (σ 0) (σ (Fin.last s))) ∂(P.prod γ)) -
          1 / (s : ℝ) * (∫ z, repAvg (w z) (s + 1) (fun σ => Φ (fun l => σ (Fin.castSucc l))) ∂(P.prod γ)) *
            (∫ z, repAvg (w z) 2 (fun σ => K (σ 0) (σ 1)) ∂(P.prod γ))) -
        1 / (s : ℝ) * ∑ ℓ ∈ univ.filter (fun ℓ : Fin (s + 1) => 1 ≤ (ℓ : ℕ) ∧ (ℓ : ℕ) < s),
          ∫ z, repAvg (w z) (s + 1) (fun σ => Φ (fun l => σ (Fin.castSucc l)) * K (σ 0) (σ ℓ)) ∂(P.prod γ)|
      ≤ |(∫ z, repAvg (w z) (s + 1) (fun σ => Φ (fun l => σ (Fin.castSucc l)) * K (σ 0) (σ (Fin.last s))) ∂(P.prod γ)) -
          1 / (s : ℝ) * (∫ z, repAvg (w z) (s + 1) (fun σ => Φ (fun l => σ (Fin.castSucc l))) ∂(P.prod γ)) *
            (∫ z, repAvg (w z) 2 (fun σ => K (σ 0) (σ 1)) ∂(P.prod γ))| +
        |1 / (s : ℝ) * ∑ ℓ ∈ univ.filter (fun ℓ : Fin (s + 1) => 1 ≤ (ℓ : ℕ) ∧ (ℓ : ℕ) < s),
          ∫ z, repAvg (w z) (s + 1) (fun σ => Φ (fun l => σ (Fin.castSucc l)) * K (σ 0) (σ ℓ)) ∂(P.prod γ)| := abs_sub _ _
    _ ≤ (1 + 1 / (s : ℝ)) + ((s : ℝ) - 1) / s := add_le_add ((abs_sub _ _).trans (add_le_add h1 ha)) hb
    _ = 2 := by linarith

private lemma continuous_prod_finset' {ι X : Type*} [DecidableEq ι] [TopologicalSpace X] (t : Finset ι)
    (f : ι → X → ℝ) (h : ∀ i ∈ t, Continuous (f i)) :
    Continuous (fun x => ∏ i ∈ t, f i x) := by
  induction t using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a t ha ih =>
    have hfun : (fun x => ∏ i ∈ insert a t, f i x) = fun x => f a x * ∏ i ∈ t, f i x :=
      funext fun x => prod_insert ha
    rw [hfun]
    exact (h a (mem_insert_self a t)).mul (ih fun i hi => h i (mem_insert_of_mem hi))

private lemma continuous_ggDefect {Bθ : Fin T → Matrix S (Fin (N + 1)) ℝ} {K : Fin T → S → S → ℝ}
    (hB : PertCov Bθ K) {H : Ω → S → ℝ} (hH : Measurable H) (τ : ℝ) (θ : Fin T) {s : ℕ}
    (Φ : (Fin s → S) → ℝ) :
    Continuous (fun u : Fin T → ℝ => ggDefect P (fun z => gibbsU Bθ τ (H z.1) u z.2) s Φ (K θ)) := by
  have hcont_int : ∀ {m : ℕ} (F : (Fin m → S) → ℝ),
      Continuous (fun u : Fin T → ℝ => ∫ z, repAvg (gibbsU Bθ τ (H z.1) u z.2) m F ∂(P.prod γ)) := fun {m} F => by
    set M := ∑ σ : Fin m → S, |F σ|
    refine continuous_of_dominated (bound := fun _ => M) ?_ ?_ (integrable_const M) ?_
    · intro u
      have hm_gibbs : ∀ R, Measurable (fun z : Ω × (Fin (N + 1) → ℝ) => gibbsU Bθ τ (H z.1) u z.2 R) := fun R => by
        have hm_arg : ∀ R', Measurable (fun z : Ω × (Fin (N + 1) → ℝ) => H z.1 R' + τ * Yu Bθ u z.2 R') := fun R' => by
          have hm_Yu : Measurable (fun z : Ω × (Fin (N + 1) → ℝ) => Yu Bθ u z.2 R') := by
            unfold Yu
            exact Finset.measurable_sum univ fun θ' _ =>
              measurable_const.mul ((measurable_pi_apply R').comp
                ((Lmat' (Bθ θ')).continuous.measurable.comp measurable_snd))
          exact ((measurable_pi_apply R').comp (hH.comp measurable_fst)).add (measurable_const.mul hm_Yu)
        exact ((hm_arg R).sub ((Finset.measurable_sum univ fun R' _ => (hm_arg R').exp).log)).exp
      have hm_rep : Measurable (fun z : Ω × (Fin (N + 1) → ℝ) =>
          repAvg (gibbsU Bθ τ (H z.1) u z.2) m F) :=
        Finset.measurable_sum (univ : Finset (Fin m → S)) fun σ _ =>
          (Finset.measurable_prod (univ : Finset (Fin m)) fun l _ => hm_gibbs (σ l)).mul measurable_const
      exact hm_rep.aestronglyMeasurable
    · intro u
      refine Filter.Eventually.of_forall fun z => ?_
      rw [Real.norm_eq_abs, repAvg]
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun σ _ => ?_)
      rw [abs_mul, gibbsU_eq_smax]
      have hp : |∏ l, smax (combMat Bθ τ u *ᵥ z.2 + H z.1) (σ l)| ≤ 1 := by
        change |prodSmax σ _| ≤ 1
        rw [abs_of_nonneg (prodSmax_nonneg σ _)]; exact prodSmax_le_one σ _
      calc |∏ l, smax (combMat Bθ τ u *ᵥ z.2 + H z.1) (σ l)| * |F σ| ≤ 1 * |F σ| :=
            mul_le_mul_of_nonneg_right hp (abs_nonneg _)
        _ = |F σ| := one_mul _
    · refine Filter.Eventually.of_forall fun z => ?_
      have hc_gibbs : ∀ R, Continuous (fun u : Fin T → ℝ => gibbsU Bθ τ (H z.1) u z.2 R) := fun R => by
        have hc_arg : ∀ R', Continuous (fun u : Fin T → ℝ => H z.1 R' + τ * Yu Bθ u z.2 R') := fun R' =>
          continuous_const.add (continuous_const.mul (continuous_finsetSum univ fun θ' _ =>
            (continuous_const.mul (continuous_apply θ')).mul continuous_const))
        exact (Real.continuous_exp.comp ((hc_arg R).sub ((continuous_finsetSum univ fun R' _ =>
          Real.continuous_exp.comp (hc_arg R')).log fun u => (sum_exp_pos _).ne')))
      simp only [repAvg]
      exact continuous_finsetSum (univ : Finset (Fin m → S)) fun σ _ =>
        (continuous_prod_finset' (univ : Finset (Fin m)) (fun l u => gibbsU Bθ τ (H z.1) u z.2 (σ l))
          fun l _ => hc_gibbs (σ l)).mul continuous_const
  unfold ggDefect
  refine ((hcont_int _).sub ((continuous_const.mul (hcont_int _)).mul (hcont_int _))).sub
    (continuous_const.mul (continuous_finsetSum
      (univ.filter (fun ℓ : Fin (s + 1) => 1 ≤ (ℓ : ℕ) ∧ (ℓ : ℕ) < s)) fun ℓ _ =>
      hcont_int (fun σ => Φ (fun l => σ (Fin.castSucc l)) * K θ (σ 0) (σ ℓ))))

private lemma hasDerivAt_logSumExp_1d (a y : S → ℝ) (ξ : ℝ) :
    HasDerivAt (fun ξ' => log (∑ R : S, exp (a R + ξ' * y R)))
      (∑ R : S, smax (fun R' => a R' + ξ * y R') R * y R) ξ := by
  have hZ : HasDerivAt (fun ξ' => ∑ R : S, exp (a R + ξ' * y R))
      (∑ R : S, exp (a R + ξ * y R) * y R) ξ :=
    HasDerivAt.fun_sum fun R _ => by
      have hlin : HasDerivAt (fun ξ' => a R + ξ' * y R) (y R) ξ := by
        simpa using ((hasDerivAt_id ξ).mul_const (y R)).const_add (a R)
      simpa [Function.comp_def] using (Real.hasDerivAt_exp (a R + ξ * y R)).comp ξ hlin
  have hlog := (Real.hasDerivAt_log (sum_exp_pos (fun R => a R + ξ * y R)).ne').comp ξ hZ
  have hdiv : (∑ R : S, exp (a R + ξ * y R) * y R) / (∑ R : S, exp (a R + ξ * y R)) =
      ∑ R : S, smax (fun R' => a R' + ξ * y R') R * y R := by
    rw [sum_div]
    refine sum_congr rfl fun R _ => by rw [smax_eq_div]; ring
  rw [← hdiv]
  simpa [Function.comp_def, div_eq_inv_mul, mul_comm] using hlog

set_option maxHeartbeats 800000 in
/-- 1D slice bound for `lem_gg` in the non-trivial regime `max (√v) 1 ≤ a / 2`. -/
private lemma lem_gg_slice {Bθ : Fin T → Matrix S (Fin (N + 1)) ℝ} {K : Fin T → S → S → ℝ}
    (hB : PertCov Bθ K) {H : Ω → S → ℝ} (hH : Measurable H)
    (hHint : ∀ R, Integrable (fun ω => H ω R) P) {τ v : ℝ} (hτ : 0 < τ) (hv0 : 0 ≤ v)
    (hv : ∀ u : Fin T → ℝ, (∀ θ', u θ' ∈ Set.Icc (1 / 2 : ℝ) 3) →
      ∫ z, |Fpert Bθ τ (H z.1) u z.2 - ∫ z', Fpert Bθ τ (H z'.1) u z'.2 ∂(P.prod γ)| ∂(P.prod γ) ≤ v)
    (θ : Fin T) {s : ℕ} (hs : 2 ≤ s) (Φ : (Fin s → S) → ℝ) (hΦ : ∀ σ, |Φ σ| ≤ 1)
    (u0 : Fin T → ℝ) (hu0 : ∀ θ', θ' ≠ θ → u0 θ' ∈ Set.Icc (1 / 2 : ℝ) 3)
    (hy_le : max (√v) 1 ≤ τ * (2 : ℝ)⁻¹ ^ ((θ : ℕ) + 1) / 2) :
    ∫ r in Set.Icc (1 : ℝ) 2,
        |ggDefect P (fun z => gibbsU Bθ τ (H z.1) (Function.update u0 θ r) z.2) s Φ (K θ)| ≤
      22 * 2 ^ ((θ : ℕ) + 1) * (1 + √v) / τ := by
  set j : ℕ := (θ : ℕ) + 1
  set a : ℝ := τ * (2 : ℝ)⁻¹ ^ j
  have ha_pos : 0 < a := by positivity
  set y : ℝ := max (√v) 1
  have hy_ge1 : 1 ≤ y := le_max_right _ _
  have hy_pos : 0 < y := lt_of_lt_of_le zero_lt_one hy_ge1
  have hy_ge_sv : √v ≤ y := le_max_left _ _
  have hy_le_1sv : y ≤ 1 + √v := max_le (by linarith) (by linarith [Real.sqrt_nonneg v])
  set uξ : ℝ → Fin T → ℝ := fun ξ => Function.update u0 θ (ξ / a)
  set Y : (Fin (N + 1) → ℝ) → S → ℝ := fun g R => (Bθ θ *ᵥ g) R
  set A : Ω × (Fin (N + 1) → ℝ) → S → ℝ := fun z R =>
    H z.1 R + τ * ∑ θ' ∈ univ.erase θ, (2 : ℝ)⁻¹ ^ ((θ' : ℕ) + 1) * u0 θ' * (Bθ θ' *ᵥ z.2) R
  have harg_eq : ∀ z ξ R, H z.1 R + τ * Yu Bθ (uξ ξ) z.2 R = A z R + ξ * Y z.2 R := fun z ξ R => by
    simp only [Yu, A, Y, uξ]
    rw [← add_sum_erase univ _ (mem_univ θ), mul_add, add_comm (τ * _), ← add_assoc]
    congr 1
    · congr 1; congr 1
      refine sum_congr rfl fun θ' hθ' => ?_
      rw [Function.update_of_ne (ne_of_mem_erase hθ')]
    · rw [Function.update_self]
      have : τ * ((2 : ℝ)⁻¹ ^ j * (ξ / a) * (Bθ θ *ᵥ z.2) R) = (a * (ξ / a)) * (Bθ θ *ᵥ z.2) R := by
        simp only [a, j]; ring
      rw [this, mul_div_cancel₀ _ ha_pos.ne']
  set φ : Ω × (Fin (N + 1) → ℝ) → ℝ → ℝ := fun z ξ => Fpert Bθ τ (H z.1) (uξ ξ) z.2
  set w : Ω × (Fin (N + 1) → ℝ) → ℝ → S → ℝ := fun z ξ => gibbsU Bθ τ (H z.1) (uξ ξ) z.2
  set avgY : Ω × (Fin (N + 1) → ℝ) → ℝ → ℝ := fun z ξ => ∑ R : S, w z ξ R * Y z.2 R
  set varY : Ω × (Fin (N + 1) → ℝ) → ℝ → ℝ := fun z ξ => ∑ R : S, w z ξ R * (Y z.2 R - avgY z ξ) ^ 2
  set ψ : ℝ → ℝ := fun ξ => ∫ z, φ z ξ ∂(P.prod γ)
  set EavgY : ℝ → ℝ := fun ξ => ∫ z, avgY z ξ ∂(P.prod γ)
  set EvarY : ℝ → ℝ := fun ξ => ∫ z, varY z ξ ∂(P.prod γ)
  have hw0 : ∀ z ξ R, 0 ≤ w z ξ R := fun z ξ R => by
    simp only [w, gibbsU_eq_smax]; exact smax_nonneg _ _
  have hw1 : ∀ z ξ, ∑ R : S, w z ξ R = 1 := fun z ξ => by
    simp only [w, gibbsU_eq_smax]; exact sum_smax _
  -- Derivatives of `φ z` and `avgY z`
  have hw_smax : ∀ z ξ, w z ξ = smax (fun R => A z R + ξ * Y z.2 R) := fun z ξ => by
    ext R; simp only [w, gibbsU, Fpert, smax, harg_eq]
  have hderiv_φ : ∀ z ξ, HasDerivAt (φ z) (avgY z ξ) ξ := fun z ξ => by
    have hfun : φ z = fun ξ' => log (∑ R : S, exp (A z R + ξ' * Y z.2 R)) := by
      ext ξ'; simp only [φ, Fpert, harg_eq]
    rw [hfun]
    have h := hasDerivAt_logSumExp_1d (A z) (Y z.2) ξ
    simpa [avgY, hw_smax] using h
  have hderiv_w : ∀ z ξ R, HasDerivAt (fun ξ' => w z ξ' R) ((Y z.2 R - avgY z ξ) * w z ξ R) ξ := fun z ξ R => by
    have hfun : (fun ξ' => w z ξ' R) = fun ξ' => exp (A z R + ξ' * Y z.2 R - φ z ξ') := by
      ext ξ'; simp only [w, gibbsU, φ, harg_eq]
    rw [hfun]
    have hlin : HasDerivAt (fun ξ' => A z R + ξ' * Y z.2 R - φ z ξ') (Y z.2 R - avgY z ξ) ξ := by
      have h1 : HasDerivAt (fun ξ' => A z R + ξ' * Y z.2 R) (Y z.2 R) ξ := by
        simpa using ((hasDerivAt_id ξ).mul_const (Y z.2 R)).const_add (A z R)
      exact h1.sub (hderiv_φ z ξ)
    have hexp := (Real.hasDerivAt_exp (A z R + ξ * Y z.2 R - φ z ξ)).comp ξ hlin
    have heq_w : rexp (A z R + ξ * Y z.2 R - φ z ξ) = w z ξ R := by
      simp only [w, gibbsU, φ, harg_eq]
    rw [heq_w, mul_comm] at hexp
    exact hexp
  have hderiv_avgY : ∀ z ξ, HasDerivAt (avgY z) (varY z ξ) ξ := fun z ξ => by
    have hsum : HasDerivAt (avgY z) (∑ R : S, ((Y z.2 R - avgY z ξ) * w z ξ R) * Y z.2 R) ξ :=
      HasDerivAt.fun_sum fun R _ => (hderiv_w z ξ R).mul_const (Y z.2 R)
    convert hsum using 1
    simp only [varY]
    have hzero : ∑ R : S, w z ξ R * (Y z.2 R - avgY z ξ) * avgY z ξ = 0 := by
      rw [← sum_mul]
      have : ∑ R : S, w z ξ R * (Y z.2 R - avgY z ξ) = 0 := by
        simp_rw [mul_sub, sum_sub_distrib, ← sum_mul, hw1 z ξ, one_mul, avgY, sub_self]
      rw [this, zero_mul]
    have hdiff : (∑ R : S, w z ξ R * (Y z.2 R - avgY z ξ) ^ 2) -
        (∑ R : S, ((Y z.2 R - avgY z ξ) * w z ξ R) * Y z.2 R) =
        -(∑ R : S, w z ξ R * (Y z.2 R - avgY z ξ) * avgY z ξ) := by
      rw [← sum_sub_distrib, ← sum_neg_distrib]
      refine sum_congr rfl fun R _ => by ring
    linarith
  have hconv_φ : ∀ z, ConvexOn ℝ Set.univ (φ z) := fun z =>
    convexOn_of_monotone_hasDerivAt (hderiv_φ z)
      (monotone_of_deriv_nonneg (fun ξ => (hderiv_avgY z ξ).differentiableAt) fun ξ => by
        rw [(hderiv_avgY z ξ).deriv]
        exact sum_nonneg fun R _ => mul_nonneg (hw0 z ξ R) (sq_nonneg _))
  -- Bounds and integrability of `Y`
  set BY : (Fin (N + 1) → ℝ) → ℝ := fun g => ∑ R : S, |Y g R|
  have hBY_cont : Continuous BY :=
    continuous_finsetSum univ fun R _ => ((continuous_apply R).comp (Lmat' (Bθ θ)).continuous).abs
  have hBY_pg : PolyGrowth BY :=
    ⟨∑ R : S, ∑ c : Fin (N + 1), |Bθ θ R c|, 1, fun g => by
      rw [pow_one, abs_of_nonneg (sum_nonneg fun _ _ => abs_nonneg _), sum_mul]
      refine sum_le_sum fun R _ => ?_
      simp only [Y, mulVec, dotProduct]
      refine (abs_sum_le_sum_abs _ _).trans ?_
      rw [sum_mul]
      refine sum_le_sum fun c _ => ?_
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left ((norm_le_pi_norm g c).trans (by linarith)) (abs_nonneg _)⟩
  have hBY_int : Integrable (fun z : Ω × (Fin (N + 1) → ℝ) => BY z.2) (P.prod γ) :=
    (hBY_pg.integrable hBY_cont.aestronglyMeasurable).comp_snd P
  have hBY2_int : Integrable (fun z : Ω × (Fin (N + 1) → ℝ) => 4 * BY z.2 ^ 2) (P.prod γ) := by
    have hpg2 : PolyGrowth (fun g => 4 * BY g ^ 2) := by
      obtain ⟨C, m, hC⟩ := hBY_pg
      refine ⟨4 * C ^ 2, 2 * m, fun g => ?_⟩
      rw [abs_of_nonneg (by positivity)]
      have hg := hC g
      rw [abs_of_nonneg (sum_nonneg fun _ _ => abs_nonneg _)] at hg
      calc 4 * BY g ^ 2 ≤ 4 * (C * (1 + ‖g‖) ^ m) ^ 2 := by gcongr
        _ = 4 * C ^ 2 * (1 + ‖g‖) ^ (2 * m) := by rw [mul_pow, ← pow_mul, mul_comm m 2]; ring
    exact (hpg2.integrable (continuous_const.mul (hBY_cont.pow 2)).aestronglyMeasurable).comp_snd P
  have havgY_le : ∀ z ξ, |avgY z ξ| ≤ BY z.2 := fun z ξ => by
    simp only [avgY, BY]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun R _ => ?_)
    rw [abs_mul, abs_of_nonneg (hw0 z ξ R)]
    have hwle : w z ξ R ≤ 1 := by simp only [w, gibbsU_eq_smax]; exact smax_le_one _ _
    exact mul_le_of_le_one_left (abs_nonneg _) hwle
  have hvarY_le : ∀ z ξ, |varY z ξ| ≤ 4 * BY z.2 ^ 2 := fun z ξ => by
    have hnn : 0 ≤ varY z ξ := sum_nonneg fun R _ => mul_nonneg (hw0 z ξ R) (sq_nonneg _)
    rw [abs_of_nonneg hnn]
    calc ∑ R : S, w z ξ R * (Y z.2 R - avgY z ξ) ^ 2
        ≤ ∑ R : S, w z ξ R * (2 * BY z.2) ^ 2 := sum_le_sum fun R _ => by
          refine mul_le_mul_of_nonneg_left ?_ (hw0 z ξ R)
          have h1 : |Y z.2 R - avgY z ξ| ≤ 2 * BY z.2 := by
            have hYR : |Y z.2 R| ≤ BY z.2 := single_le_sum (f := fun R' => |Y z.2 R'|)
              (fun _ _ => abs_nonneg _) (mem_univ R)
            have hA := havgY_le z ξ
            linarith [abs_sub (Y z.2 R) (avgY z ξ)]
          calc (Y z.2 R - avgY z ξ) ^ 2 = |Y z.2 R - avgY z ξ| ^ 2 := (sq_abs _).symm
            _ ≤ (2 * BY z.2) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
      _ = (∑ R : S, w z ξ R) * (2 * BY z.2) ^ 2 := (sum_mul _ _ _).symm
      _ = 4 * BY z.2 ^ 2 := by rw [hw1 z ξ, one_mul]; ring
  -- Measurability helpers
  have hm_w : ∀ ξ R, Measurable (fun z : Ω × (Fin (N + 1) → ℝ) => w z ξ R) := fun ξ R => by
    have hm_arg : ∀ R', Measurable (fun z : Ω × (Fin (N + 1) → ℝ) => H z.1 R' + τ * Yu Bθ (uξ ξ) z.2 R') := fun R' => by
      have hm_Yu : Measurable (fun z : Ω × (Fin (N + 1) → ℝ) => Yu Bθ (uξ ξ) z.2 R') := by
        unfold Yu
        exact Finset.measurable_sum univ fun θ' _ =>
          measurable_const.mul ((measurable_pi_apply R').comp
            ((Lmat' (Bθ θ')).continuous.measurable.comp measurable_snd))
      exact ((measurable_pi_apply R').comp (hH.comp measurable_fst)).add (measurable_const.mul hm_Yu)
    exact ((hm_arg R).sub ((Finset.measurable_sum univ fun R' _ => (hm_arg R').exp).log)).exp
  have hm_Y : ∀ R, Measurable (fun z : Ω × (Fin (N + 1) → ℝ) => Y z.2 R) := fun R =>
    (measurable_pi_apply R).comp ((Lmat' (Bθ θ)).continuous.measurable.comp measurable_snd)
  have hm_avgY : ∀ ξ, Measurable (fun z => avgY z ξ) := fun ξ =>
    Finset.measurable_sum univ fun R _ => (hm_w ξ R).mul (hm_Y R)
  have hm_varY : ∀ ξ, Measurable (fun z => varY z ξ) := fun ξ =>
    Finset.measurable_sum univ fun R _ => (hm_w ξ R).mul (((hm_Y R).sub (hm_avgY ξ)).pow_const 2)
  have hm_φ : ∀ ξ, Measurable (fun z => φ z ξ) := fun ξ => by
    have hm_arg : ∀ R', Measurable (fun z : Ω × (Fin (N + 1) → ℝ) => H z.1 R' + τ * Yu Bθ (uξ ξ) z.2 R') := fun R' => by
      have hm_Yu : Measurable (fun z : Ω × (Fin (N + 1) → ℝ) => Yu Bθ (uξ ξ) z.2 R') := by
        unfold Yu
        exact Finset.measurable_sum univ fun θ' _ =>
          measurable_const.mul ((measurable_pi_apply R').comp
            ((Lmat' (Bθ θ')).continuous.measurable.comp measurable_snd))
      exact ((measurable_pi_apply R').comp (hH.comp measurable_fst)).add (measurable_const.mul hm_Yu)
    exact (Finset.measurable_sum univ fun R' _ => (hm_arg R').exp).log
  have hint_φ : ∀ ξ, Integrable (fun z => φ z ξ) (P.prod γ) := fun ξ =>
    integrable_Fpert P hH hHint τ (uξ ξ)
  have hint_avgY : ∀ ξ, Integrable (fun z => avgY z ξ) (P.prod γ) := fun ξ =>
    hBY_int.mono' (hm_avgY ξ).aestronglyMeasurable (Filter.Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs]; exact havgY_le z ξ)
  have hint_varY : ∀ ξ, Integrable (fun z => varY z ξ) (P.prod γ) := fun ξ =>
    hBY2_int.mono' (hm_varY ξ).aestronglyMeasurable (Filter.Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs]; exact hvarY_le z ξ)
  -- Derivatives and convexity of `ψ` and `EavgY`
  have hderiv_ψ : ∀ ξ, HasDerivAt ψ (EavgY ξ) ξ := fun ξ =>
    (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := P.prod γ) (x₀ := ξ)
      (F := fun ξ' z => φ z ξ') (F' := fun ξ' z => avgY z ξ') (bound := fun z => BY z.2)
      Filter.univ_mem (Filter.Eventually.of_forall fun ξ' => (hm_φ ξ').aestronglyMeasurable)
      (hint_φ ξ) (hm_avgY ξ).aestronglyMeasurable
      (Filter.Eventually.of_forall fun z ξ' _ => by rw [Real.norm_eq_abs]; exact havgY_le z ξ')
      hBY_int (Filter.Eventually.of_forall fun z ξ' _ => hderiv_φ z ξ')).2
  have hderiv_EavgY : ∀ ξ, HasDerivAt EavgY (EvarY ξ) ξ := fun ξ =>
    (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := P.prod γ) (x₀ := ξ)
      (F := fun ξ' z => avgY z ξ') (F' := fun ξ' z => varY z ξ') (bound := fun z => 4 * BY z.2 ^ 2)
      Filter.univ_mem (Filter.Eventually.of_forall fun ξ' => (hm_avgY ξ').aestronglyMeasurable)
      (hint_avgY ξ) (hm_varY ξ).aestronglyMeasurable
      (Filter.Eventually.of_forall fun z ξ' _ => by rw [Real.norm_eq_abs]; exact hvarY_le z ξ')
      hBY2_int (Filter.Eventually.of_forall fun z ξ' _ => hderiv_avgY z ξ')).2
  have hconv_ψ : ConvexOn ℝ Set.univ ψ :=
    convexOn_of_monotone_hasDerivAt hderiv_ψ
      (monotone_of_deriv_nonneg (fun ξ => (hderiv_EavgY ξ).differentiableAt) fun ξ => by
        rw [(hderiv_EavgY ξ).deriv]
        exact integral_nonneg fun z => sum_nonneg fun R _ => mul_nonneg (hw0 z ξ R) (sq_nonneg _))
  have hcont_EvarY : Continuous EvarY :=
    continuous_of_dominated (bound := fun z => 4 * BY z.2 ^ 2)
      (fun ξ => (hm_varY ξ).aestronglyMeasurable)
      (fun ξ => Filter.Eventually.of_forall fun z => by rw [Real.norm_eq_abs]; exact hvarY_le z ξ)
      hBY2_int
      (Filter.Eventually.of_forall fun z => continuous_finsetSum univ fun R _ =>
        ((continuous_iff_continuousAt.2 fun ξ => (hderiv_w z ξ R).continuousAt).mul
          ((continuous_const.sub (continuous_iff_continuousAt.2 fun ξ => (hderiv_avgY z ξ).continuousAt)).pow 2)))
  -- Step 1: IBP identities and bound on `|EavgY ξ|` and `|ggDefect|`
  obtain ⟨cθ, hcθ⟩ := hB.diag θ
  have hcθ_le : |cθ| ≤ 1 := by
    obtain ⟨R₀⟩ := ‹Nonempty S›
    rw [← hcθ R₀]; exact hB.bdd θ R₀ R₀
  have hξ_eq : ∀ ξ, τ * (2 : ℝ)⁻¹ ^ j * (uξ ξ θ) = ξ := fun ξ => by
    simp only [uξ, Function.update_self]
    have : τ * (2 : ℝ)⁻¹ ^ j * (ξ / a) = a * (ξ / a) := rfl
    rw [this, mul_div_cancel₀ _ ha_pos.ne']
  have hEavgY_eq : ∀ ξ, EavgY ξ = ξ * (cθ - ∫ z, repAvg (w z ξ) 2 (fun σ => K θ (σ 0) (σ 1)) ∂(P.prod γ)) := fun ξ => by
    have hibp := gg_ibp P hB hH τ (uξ ξ) θ (s := 1) le_rfl (fun _ => 1)
    rw [hξ_eq ξ] at hibp
    have hlhs : ∫ z, repAvg (w z ξ) 1 (fun σ => (1 : ℝ) * (Bθ θ *ᵥ z.2) (σ ⟨0, zero_lt_one⟩)) ∂(P.prod γ) = EavgY ξ := by
      congr 1; ext z
      simp only [repAvg, avgY, Y, one_mul, Fin.prod_univ_one]
      let e : (Fin 1 → S) ≃ S := Equiv.funUnique (Fin 1) S
      refine sum_equiv e (fun _ => by simp) fun σ _ => by simp [e]
    rw [hlhs] at hibp
    rw [hibp]; congr 1
    have hrhs : ∀ z, repAvg (w z ξ) 2
        (fun σ => (1 : ℝ) * ((∑ l : Fin 1, K θ (σ 0) (σ (Fin.castSucc l))) - (1 : ℕ) * K θ (σ 0) (σ (Fin.last 1)))) =
        cθ - repAvg (w z ξ) 2 (fun σ => K θ (σ 0) (σ 1)) := fun z => by
      have h1 : ∀ σ : Fin 2 → S,
          (1 : ℝ) * ((∑ l : Fin 1, K θ (σ 0) (σ (Fin.castSucc l))) - (1 : ℕ) * K θ (σ 0) (σ (Fin.last 1))) =
          cθ - K θ (σ 0) (σ 1) := fun σ => by
        simp only [one_mul, Fin.sum_univ_one, Nat.cast_one, Fin.castSucc_zero, hcθ, Fin.last]
        rfl
      simp_rw [h1, repAvg, mul_sub, sum_sub_distrib, ← sum_mul]
      have hsum2 : ∑ σ : Fin 2 → S, ∏ l : Fin 2, w z ξ (σ l) = 1 := by
        rw [← Fintype.prod_sum (fun (_ : Fin 2) (R : S) => w z ξ R)]; simp [hw1 z ξ]
      rw [hsum2, one_mul]
    have hcongr : ∫ z, repAvg (w z ξ) (1 + 1)
        (fun σ => (1 : ℝ) * ((∑ l : Fin 1, K θ (σ 0) (σ (Fin.castSucc l))) - (1 : ℕ) * K θ (σ 0) (σ (Fin.last 1))))
          ∂(P.prod γ) =
        ∫ z, (cθ - repAvg (w z ξ) 2 (fun σ => K θ (σ 0) (σ 1))) ∂(P.prod γ) := by
      congr 1; ext z; exact hrhs z
    rw [hcongr]
    have hint_K2 : Integrable (fun z => repAvg (w z ξ) 2 (fun σ => K θ (σ 0) (σ 1))) (P.prod γ) := by
      have hmK2 : Measurable (fun z => repAvg (w z ξ) 2 (fun σ => K θ (σ 0) (σ 1))) :=
        Finset.measurable_sum (univ : Finset (Fin 2 → S)) fun σ _ =>
          (Finset.measurable_prod (univ : Finset (Fin 2)) fun l _ => hm_w ξ (σ l)).mul measurable_const
      exact Integrable.of_bound hmK2.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun z => by
        rw [Real.norm_eq_abs]; exact abs_repAvg_le (hw0 z ξ) (hw1 z ξ) (fun σ => hB.bdd θ _ _) zero_le_one)
    rw [integral_sub (integrable_const cθ) hint_K2, integral_const]
    simp
  have hEavgY_le : ∀ ξ, |EavgY ξ| ≤ 2 * |ξ| := fun ξ => by
    rw [hEavgY_eq ξ, abs_mul]
    have hK2 : |∫ z, repAvg (w z ξ) 2 (fun σ => K θ (σ 0) (σ 1)) ∂(P.prod γ)| ≤ 1 := by
      calc |∫ z, repAvg (w z ξ) 2 (fun σ => K θ (σ 0) (σ 1)) ∂(P.prod γ)|
          ≤ ∫ z, |repAvg (w z ξ) 2 (fun σ => K θ (σ 0) (σ 1))| ∂(P.prod γ) := abs_integral_le_integral_abs
        _ ≤ ∫ _z, (1 : ℝ) ∂(P.prod γ) := by
            have hmr' : Measurable (fun z => repAvg (w z ξ) 2 (fun σ => K θ (σ 0) (σ 1))) :=
              Finset.measurable_sum (univ : Finset (Fin 2 → S)) fun σ _ =>
                (Finset.measurable_prod (univ : Finset (Fin 2)) fun l _ => hm_w ξ (σ l)).mul measurable_const
            refine integral_mono ?_ (integrable_const 1) fun z =>
              abs_repAvg_le (hw0 z ξ) (hw1 z ξ) (fun σ => hB.bdd θ _ _) zero_le_one
            exact Integrable.of_bound hmr'.abs.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun z => by
              rw [Real.norm_eq_abs, abs_abs]
              exact abs_repAvg_le (hw0 z ξ) (hw1 z ξ) (fun σ => hB.bdd θ _ _) zero_le_one)
        _ = 1 := by simp
    have hsub : |cθ - ∫ z, repAvg (w z ξ) 2 (fun σ => K θ (σ 0) (σ 1)) ∂(P.prod γ)| ≤ 2 :=
      (abs_sub _ _).trans (by linarith)
    calc |ξ| * |cθ - _| ≤ |ξ| * 2 := mul_le_mul_of_nonneg_left hsub (abs_nonneg _)
      _ = 2 * |ξ| := mul_comm _ _
  have hgg_bound : ∀ ξ, a ≤ ξ →
      |ggDefect P (fun z => w z ξ) s Φ (K θ)| ≤
        (1 / a) * ((∫ z, ∑ R : S, w z ξ R * |Y z.2 R - avgY z ξ| ∂(P.prod γ)) +
          (∫ z, |avgY z ξ - EavgY ξ| ∂(P.prod γ))) := fun ξ hξa => by
    have hξ_pos : 0 < ξ := lt_of_lt_of_le ha_pos hξa
    have hs1 : 1 ≤ s := by omega
    have hs_pos : (0 : ℝ) < s := by exact_mod_cast hs1
    have hibp := gg_ibp P hB hH τ (uξ ξ) θ hs1 Φ
    rw [hξ_eq ξ] at hibp
    -- Rewrite `-(ξ * s) * ggDefect = E⟨Φ (Y(σ₀) - EavgY ξ)⟩`
    have hint_rep : ∀ {m : ℕ} (F : (Fin m → S) → ℝ),
        Integrable (fun z => repAvg (w z ξ) m F) (P.prod γ) := fun {m} F => by
      have hmF : Measurable (fun z => repAvg (w z ξ) m F) :=
        Finset.measurable_sum (univ : Finset (Fin m → S)) fun σ _ =>
          (Finset.measurable_prod (univ : Finset (Fin m)) fun l _ => hm_w ξ (σ l)).mul measurable_const
      exact Integrable.of_bound hmF.aestronglyMeasurable
        (∑ σ : Fin m → S, |F σ|) (Filter.Eventually.of_forall fun z => by
          rw [Real.norm_eq_abs, repAvg]
          refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun σ _ => ?_)
          rw [abs_mul, abs_of_nonneg (prod_nonneg fun l _ => hw0 z ξ _)]
          have hp : ∏ l : Fin m, w z ξ (σ l) ≤ 1 := by
            change prodSmax σ _ ≤ 1; exact prodSmax_le_one _ _
          exact mul_le_of_le_one_left (abs_nonneg _) hp)
    have hsplit_sum : ∀ z,
        repAvg (w z ξ) (s + 1) (fun σ => Φ (fun l => σ (Fin.castSucc l)) *
          ((∑ l : Fin s, K θ (σ 0) (σ (Fin.castSucc l))) - s * K θ (σ 0) (σ (Fin.last s)))) =
        cθ * repAvg (w z ξ) (s + 1) (fun σ => Φ (fun l => σ (Fin.castSucc l))) +
        (∑ ℓ ∈ univ.filter (fun ℓ : Fin (s + 1) => 1 ≤ (ℓ : ℕ) ∧ (ℓ : ℕ) < s),
          repAvg (w z ξ) (s + 1) (fun σ => Φ (fun l => σ (Fin.castSucc l)) * K θ (σ 0) (σ ℓ))) -
        s * repAvg (w z ξ) (s + 1) (fun σ => Φ (fun l => σ (Fin.castSucc l)) * K θ (σ 0) (σ (Fin.last s))) := fun z => by
      have hfilt : ∀ σ : Fin (s + 1) → S,
          ∑ l : Fin s, K θ (σ 0) (σ (Fin.castSucc l)) =
          cθ + ∑ ℓ ∈ univ.filter (fun ℓ : Fin (s + 1) => 1 ≤ (ℓ : ℕ) ∧ (ℓ : ℕ) < s), K θ (σ 0) (σ ℓ) := fun σ => by
        rw [← add_sum_erase univ _ (mem_univ (⟨0, hs1⟩ : Fin s))]
        congr 1
        · exact hcθ (σ 0)
        · refine sum_bij (fun l _ => Fin.castSucc l) ?_ ?_ ?_ ?_
          · intro l hl
            simp only [mem_filter, mem_univ, true_and, Fin.val_castSucc]
            have hne : l ≠ ⟨0, hs1⟩ := ne_of_mem_erase hl
            have hpos : 1 ≤ (l : ℕ) := Nat.pos_of_ne_zero fun h => hne (Fin.ext h)
            exact ⟨hpos, l.2⟩
          · intro l₁ _ l₂ _ h; exact Fin.castSucc_injective s h
          · intro ℓ hℓ
            simp only [mem_filter, mem_univ, true_and] at hℓ
            refine ⟨⟨ℓ.1, hℓ.2⟩, mem_erase.2 ⟨fun h => ?_, mem_univ _⟩, Fin.ext rfl⟩
            have : (ℓ : ℕ) = 0 := congrArg Fin.val h
            omega
          · intro _ _; rfl
      simp_rw [hfilt, repAvg, mul_sub, mul_add, sum_sub_distrib, sum_add_distrib, mul_sum]
      congr 1
      · congr 1
        · refine sum_congr rfl fun σ _ => by ring
        · rw [sum_comm]
      · refine sum_congr rfl fun σ _ => by ring
    have hIBP_gg : -(ξ * s) * ggDefect P (fun z => w z ξ) s Φ (K θ) =
        ∫ z, repAvg (w z ξ) s (fun σ => Φ σ * (Y z.2 (σ ⟨0, hs1⟩) - EavgY ξ)) ∂(P.prod γ) := by
      have hcast : ∀ z, repAvg (w z ξ) (s + 1) (fun σ => Φ (fun l => σ (Fin.castSucc l))) =
          repAvg (w z ξ) s Φ := fun z => repAvg_castSucc_eq (hw1 z ξ) Φ
      have hsub_int : ∫ z, repAvg (w z ξ) s (fun σ => Φ σ * (Y z.2 (σ ⟨0, hs1⟩) - EavgY ξ)) ∂(P.prod γ) =
          (∫ z, repAvg (w z ξ) s (fun σ => Φ σ * Y z.2 (σ ⟨0, hs1⟩)) ∂(P.prod γ)) -
          (∫ z, repAvg (w z ξ) s Φ ∂(P.prod γ)) * EavgY ξ := by
        have hrw : ∀ z, repAvg (w z ξ) s (fun σ => Φ σ * (Y z.2 (σ ⟨0, hs1⟩) - EavgY ξ)) =
            repAvg (w z ξ) s (fun σ => Φ σ * Y z.2 (σ ⟨0, hs1⟩)) - repAvg (w z ξ) s Φ * EavgY ξ := fun z => by
          simp only [repAvg, mul_sub, sum_sub_distrib, sum_mul]
          congr 1; refine sum_congr rfl fun σ _ => by ring
        simp_rw [hrw]
        have hint1 : Integrable (fun z => repAvg (w z ξ) s (fun σ => Φ σ * Y z.2 (σ ⟨0, hs1⟩))) (P.prod γ) := by
          have hm1 : Measurable (fun z => repAvg (w z ξ) s (fun σ => Φ σ * Y z.2 (σ ⟨0, hs1⟩))) :=
            Finset.measurable_sum (univ : Finset (Fin s → S)) fun σ _ =>
              (Finset.measurable_prod (univ : Finset (Fin s)) fun l _ => hm_w ξ (σ l)).mul
                (measurable_const.mul (hm_Y (σ ⟨0, hs1⟩)))
          refine hBY_int.mono' hm1.aestronglyMeasurable (Filter.Eventually.of_forall fun z => ?_)
          rw [Real.norm_eq_abs]
          exact abs_repAvg_le (hw0 z ξ) (hw1 z ξ) (fun σ => by
            rw [abs_mul]
            calc |Φ σ| * |Y z.2 (σ ⟨0, hs1⟩)| ≤ 1 * BY z.2 :=
                  mul_le_mul (hΦ σ) (single_le_sum (f := fun R' => |Y z.2 R'|) (fun _ _ => abs_nonneg _) (mem_univ _))
                    (abs_nonneg _) zero_le_one
              _ = BY z.2 := one_mul _) (sum_nonneg fun _ _ => abs_nonneg _)
        rw [integral_sub hint1 ((hint_rep Φ).mul_const (EavgY ξ)), integral_mul_const]
      rw [hsub_int, hibp, hEavgY_eq ξ]
      have hcongr_s : ∫ z, repAvg (w z ξ) (s + 1)
          (fun σ => Φ (fun l => σ (Fin.castSucc l)) *
            ((∑ l : Fin s, K θ (σ 0) (σ (Fin.castSucc l))) - s * K θ (σ 0) (σ (Fin.last s)))) ∂(P.prod γ) =
          ∫ z, (cθ * repAvg (w z ξ) (s + 1) (fun σ => Φ (fun l => σ (Fin.castSucc l))) +
            (∑ ℓ ∈ univ.filter (fun ℓ : Fin (s + 1) => 1 ≤ (ℓ : ℕ) ∧ (ℓ : ℕ) < s),
              repAvg (w z ξ) (s + 1) (fun σ => Φ (fun l => σ (Fin.castSucc l)) * K θ (σ 0) (σ ℓ))) -
            s * repAvg (w z ξ) (s + 1) (fun σ => Φ (fun l => σ (Fin.castSucc l)) * K θ (σ 0) (σ (Fin.last s))))
            ∂(P.prod γ) := by
        congr 1; ext z; exact hsplit_sum z
      rw [hcongr_s]
      have hint_sum : Integrable (fun z => ∑ ℓ ∈ univ.filter (fun ℓ : Fin (s + 1) => 1 ≤ (ℓ : ℕ) ∧ (ℓ : ℕ) < s),
          repAvg (w z ξ) (s + 1) (fun σ => Φ (fun l => σ (Fin.castSucc l)) * K θ (σ 0) (σ ℓ))) (P.prod γ) :=
        integrable_finsetSum _ fun ℓ _ => hint_rep _
      have hint_ab : Integrable (fun z =>
          cθ * repAvg (w z ξ) (s + 1) (fun σ => Φ (fun l => σ (Fin.castSucc l))) +
            ∑ ℓ ∈ univ.filter (fun ℓ : Fin (s + 1) => 1 ≤ (ℓ : ℕ) ∧ (ℓ : ℕ) < s),
              repAvg (w z ξ) (s + 1) (fun σ => Φ (fun l => σ (Fin.castSucc l)) * K θ (σ 0) (σ ℓ))) (P.prod γ) :=
        ((hint_rep _).const_mul cθ).add hint_sum
      rw [integral_sub hint_ab ((hint_rep _).const_mul s),
        integral_add ((hint_rep _).const_mul cθ) hint_sum,
        integral_const_mul, integral_const_mul, integral_finsetSum _ fun ℓ _ => hint_rep _]
      simp_rw [← hcast]
      unfold ggDefect
      field_simp [hs_pos.ne']
      ring
    -- Now bound `|E⟨Φ (Y(σ₀) - EavgY ξ)⟩|`
    have hpt : ∀ z, |repAvg (w z ξ) s (fun σ => Φ σ * (Y z.2 (σ ⟨0, hs1⟩) - EavgY ξ))| ≤
        (∑ R : S, w z ξ R * |Y z.2 R - avgY z ξ|) + |avgY z ξ - EavgY ξ| := fun z => by
      have h1 : |repAvg (w z ξ) s (fun σ => Φ σ * (Y z.2 (σ ⟨0, hs1⟩) - EavgY ξ))| ≤
          repAvg (w z ξ) s (fun σ => |Y z.2 (σ ⟨0, hs1⟩) - EavgY ξ|) := by
        rw [repAvg, repAvg]
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun σ _ => ?_)
        rw [abs_mul, abs_mul, abs_of_nonneg (prod_nonneg fun l _ => hw0 z ξ _)]
        refine mul_le_mul_of_nonneg_left ?_ (prod_nonneg fun l _ => hw0 z ξ _)
        exact mul_le_of_le_one_left (abs_nonneg _) (hΦ σ)
      have h2 : repAvg (w z ξ) s (fun σ => |Y z.2 (σ ⟨0, hs1⟩) - EavgY ξ|) =
          ∑ R : S, w z ξ R * |Y z.2 R - EavgY ξ| := by
        -- Sum over the other `s - 1` coordinates
        obtain ⟨s', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : s ≠ 0)
        let e : (Fin (s' + 1) → S) ≃ S × (Fin s' → S) :=
          { toFun := fun σ => (σ 0, fun l => σ l.succ)
            invFun := fun p => Fin.cons p.1 p.2
            left_inv := fun σ => by ext i; refine Fin.cases rfl (fun _ => rfl) i
            right_inv := fun ⟨R, σ'⟩ => by ext <;> simp }
        rw [repAvg]
        calc ∑ σ : Fin (s' + 1) → S, (∏ l, w z ξ (σ l)) * |Y z.2 (σ 0) - EavgY ξ|
            = ∑ p : S × (Fin s' → S), (w z ξ p.1 * ∏ l, w z ξ (p.2 l)) * |Y z.2 p.1 - EavgY ξ| := by
              refine sum_equiv e (fun _ => by simp) fun σ _ => ?_
              simp [e, Fin.prod_univ_succ]
          _ = ∑ R : S, ∑ σ' : Fin s' → S, (w z ξ R * ∏ l, w z ξ (σ' l)) * |Y z.2 R - EavgY ξ| :=
              Fintype.sum_prod_type _
          _ = ∑ R : S, w z ξ R * |Y z.2 R - EavgY ξ| := by
              refine sum_congr rfl fun R _ => ?_
              have hsum' : ∑ σ' : Fin s' → S, ∏ l : Fin s', w z ξ (σ' l) = 1 := by
                rw [← Fintype.prod_sum (fun (_ : Fin s') (R' : S) => w z ξ R')]; simp [hw1 z ξ]
              calc ∑ σ' : Fin s' → S, (w z ξ R * ∏ l, w z ξ (σ' l)) * |Y z.2 R - EavgY ξ|
                  = (∑ σ' : Fin s' → S, ∏ l, w z ξ (σ' l)) * (w z ξ R * |Y z.2 R - EavgY ξ|) := by
                    rw [sum_mul]; refine sum_congr rfl fun σ' _ => by ring
                _ = w z ξ R * |Y z.2 R - EavgY ξ| := by rw [hsum', one_mul]
      refine (h1.trans h2.le).trans ?_
      have htri : ∑ R : S, w z ξ R * |Y z.2 R - EavgY ξ| ≤
          ∑ R : S, w z ξ R * (|Y z.2 R - avgY z ξ| + |avgY z ξ - EavgY ξ|) :=
        sum_le_sum fun R _ => mul_le_mul_of_nonneg_left (abs_sub_le _ _ _) (hw0 z ξ R)
      refine htri.trans ?_
      simp_rw [mul_add, sum_add_distrib, ← sum_mul, hw1 z ξ, one_mul, le_rfl]
    have hint_t1 : Integrable (fun z => ∑ R : S, w z ξ R * |Y z.2 R - avgY z ξ|) (P.prod γ) :=
      (hBY_int.const_mul 2).mono'
        ((Finset.measurable_sum univ fun R _ => (hm_w ξ R).mul ((hm_Y R).sub (hm_avgY ξ)).abs).aestronglyMeasurable)
        (Filter.Eventually.of_forall fun z => by
          rw [Real.norm_eq_abs, abs_of_nonneg (sum_nonneg fun R _ => mul_nonneg (hw0 z ξ R) (abs_nonneg _))]
          calc ∑ R : S, w z ξ R * |Y z.2 R - avgY z ξ|
              ≤ ∑ R : S, w z ξ R * (2 * BY z.2) := sum_le_sum fun R _ => mul_le_mul_of_nonneg_left
                ((abs_sub _ _).trans (by
                  have hR : |Y z.2 R| ≤ BY z.2 := single_le_sum (f := fun R' => |Y z.2 R'|)
                    (fun _ _ => abs_nonneg _) (mem_univ R)
                  linarith [havgY_le z ξ])) (hw0 z ξ R)
            _ = 2 * BY z.2 := by rw [← sum_mul, hw1 z ξ, one_mul])
    have hint_t2 : Integrable (fun z => |avgY z ξ - EavgY ξ|) (P.prod γ) :=
      ((hint_avgY ξ).sub (integrable_const _)).abs
    have hprod_le : (ξ * s) * |ggDefect P (fun z => w z ξ) s Φ (K θ)| ≤
        (∫ z, ∑ R : S, w z ξ R * |Y z.2 R - avgY z ξ| ∂(P.prod γ)) +
        (∫ z, |avgY z ξ - EavgY ξ| ∂(P.prod γ)) := by
      have h1 : (ξ * s) * |ggDefect P (fun z => w z ξ) s Φ (K θ)| =
          |-(ξ * s) * ggDefect P (fun z => w z ξ) s Φ (K θ)| := by
        rw [abs_mul, abs_neg, abs_of_pos (mul_pos hξ_pos hs_pos)]
      rw [h1, hIBP_gg, ← integral_add hint_t1 hint_t2]
      refine abs_integral_le_integral_abs.trans ?_
      refine integral_mono ?_ (hint_t1.add hint_t2) hpt
      have hm_abs : Measurable (fun z => |repAvg (w z ξ) s (fun σ => Φ σ * (Y z.2 (σ ⟨0, hs1⟩) - EavgY ξ))|) :=
        (Finset.measurable_sum (univ : Finset (Fin s → S)) fun σ _ =>
          (Finset.measurable_prod (univ : Finset (Fin s)) fun l _ => hm_w ξ (σ l)).mul
            (measurable_const.mul ((hm_Y (σ ⟨0, hs1⟩)).sub measurable_const))).abs
      exact (hint_t1.add hint_t2).mono' hm_abs.aestronglyMeasurable
        (Filter.Eventually.of_forall fun z => by
          rw [Real.norm_eq_abs, abs_abs]; exact hpt z)
    have hs_ge1 : (1 : ℝ) ≤ s := by exact_mod_cast hs1
    have ha_le_ξs : a ≤ ξ * s := by nlinarith
    have hdiv : |ggDefect P (fun z => w z ξ) s Φ (K θ)| ≤
        ((∫ z, ∑ R : S, w z ξ R * |Y z.2 R - avgY z ξ| ∂(P.prod γ)) +
          (∫ z, |avgY z ξ - EavgY ξ| ∂(P.prod γ))) / (ξ * s) :=
      (le_div_iff₀' (mul_pos hξ_pos hs_pos)).2 hprod_le
    have hnn : 0 ≤ (∫ z, ∑ R : S, w z ξ R * |Y z.2 R - avgY z ξ| ∂(P.prod γ)) +
        (∫ z, |avgY z ξ - EavgY ξ| ∂(P.prod γ)) :=
      add_nonneg (integral_nonneg fun z => sum_nonneg fun R _ => mul_nonneg (hw0 z ξ R) (abs_nonneg _))
        (integral_nonneg fun z => abs_nonneg _)
    calc |ggDefect P (fun z => w z ξ) s Φ (K θ)|
        ≤ _ / (ξ * s) := hdiv
      _ ≤ _ / a := div_le_div_of_nonneg_left hnn ha_pos ha_le_ξs
      _ = (1 / a) * _ := by ring
  -- Step 2: thermal fluctuations using `|x| ≤ x^2 / 6 + 3 / 2`
  have htherm_pt : ∀ ξ, ∫ z, (∑ R : S, w z ξ R * |Y z.2 R - avgY z ξ|) ∂(P.prod γ) ≤
      (1 / 6) * EvarY ξ + 3 / 2 := fun ξ => by
    have hpt : ∀ z, ∑ R : S, w z ξ R * |Y z.2 R - avgY z ξ| ≤ (1 / 6) * varY z ξ + 3 / 2 := fun z => by
      have h1 : ∑ R : S, w z ξ R * |Y z.2 R - avgY z ξ| ≤
          ∑ R : S, w z ξ R * ((1 / 6) * (Y z.2 R - avgY z ξ) ^ 2 + 3 / 2) :=
        sum_le_sum fun R _ => mul_le_mul_of_nonneg_left (by
          have : 0 ≤ (|Y z.2 R - avgY z ξ| - 3) ^ 2 := sq_nonneg _
          have hsq : |Y z.2 R - avgY z ξ| ^ 2 = (Y z.2 R - avgY z ξ) ^ 2 := sq_abs _
          linarith) (hw0 z ξ R)
      refine h1.trans ?_
      simp_rw [mul_add, sum_add_distrib, ← sum_mul, hw1 z ξ, one_mul]
      have : ∑ R : S, w z ξ R * ((1 / 6) * (Y z.2 R - avgY z ξ) ^ 2) = (1 / 6) * varY z ξ := by
        simp only [varY, mul_sum]; refine sum_congr rfl fun R _ => by ring
      rw [this]
    have hint_lhs : Integrable (fun z => ∑ R : S, w z ξ R * |Y z.2 R - avgY z ξ|) (P.prod γ) :=
      (hBY_int.const_mul 2).mono'
        ((Finset.measurable_sum univ fun R _ => (hm_w ξ R).mul ((hm_Y R).sub (hm_avgY ξ)).abs).aestronglyMeasurable)
        (Filter.Eventually.of_forall fun z => by
          rw [Real.norm_eq_abs, abs_of_nonneg (sum_nonneg fun R _ => mul_nonneg (hw0 z ξ R) (abs_nonneg _))]
          calc ∑ R : S, w z ξ R * |Y z.2 R - avgY z ξ|
              ≤ ∑ R : S, w z ξ R * (2 * BY z.2) := sum_le_sum fun R _ => mul_le_mul_of_nonneg_left
                ((abs_sub _ _).trans (by
                  have hR : |Y z.2 R| ≤ BY z.2 := single_le_sum (f := fun R' => |Y z.2 R'|)
                    (fun _ _ => abs_nonneg _) (mem_univ R)
                  linarith [havgY_le z ξ])) (hw0 z ξ R)
            _ = 2 * BY z.2 := by rw [← sum_mul, hw1 z ξ, one_mul])
    calc ∫ z, (∑ R : S, w z ξ R * |Y z.2 R - avgY z ξ|) ∂(P.prod γ)
        ≤ ∫ z, ((1 / 6) * varY z ξ + 3 / 2) ∂(P.prod γ) :=
          integral_mono hint_lhs (((hint_varY ξ).const_mul (1 / 6)).add (integrable_const _)) hpt
      _ = (1 / 6) * EvarY ξ + 3 / 2 := by
          rw [integral_add ((hint_varY ξ).const_mul (1 / 6)) (integrable_const _),
            integral_const_mul, integral_const]
          simp [EvarY]
  -- Step 3: disorder fluctuations via `convex_deriv_diff_le`
  have hdis_pt : ∀ ξ, a ≤ ξ → ξ ≤ 2 * a →
      ∫ z, |avgY z ξ - EavgY ξ| ∂(P.prod γ) ≤ EavgY (ξ + y) - EavgY (ξ - y) + 3 * y := fun ξ hξ1 hξ2 => by
    have hpt : ∀ z, |avgY z ξ - EavgY ξ| ≤ EavgY (ξ + y) - EavgY (ξ - y) +
        (|φ z (ξ - y) - ψ (ξ - y)| + |φ z ξ - ψ ξ| + |φ z (ξ + y) - ψ (ξ + y)|) / y := fun z => by
      have hconv := convex_deriv_diff_le (hconv_φ z) hconv_ψ hy_pos (Set.mem_univ _) (Set.mem_univ _)
        (Set.mem_univ _) (hderiv_φ z ξ).differentiableAt (hderiv_ψ (ξ - y)).differentiableAt
        (hderiv_ψ ξ).differentiableAt (hderiv_ψ (ξ + y)).differentiableAt
      rwa [(hderiv_φ z ξ).deriv, (hderiv_ψ ξ).deriv, (hderiv_ψ (ξ + y)).deriv,
        (hderiv_ψ (ξ - y)).deriv] at hconv
    have hint_diff : ∀ ξ', Integrable (fun z => |φ z ξ' - ψ ξ'|) (P.prod γ) := fun ξ' =>
      ((hint_φ ξ').sub (integrable_const _)).abs
    have hfluct : ∀ ξ', a / 2 ≤ ξ' → ξ' ≤ 3 * a → ∫ z, |φ z ξ' - ψ ξ'| ∂(P.prod γ) ≤ v := fun ξ' h1 h2 => by
      refine hv (uξ ξ') fun θ' => ?_
      by_cases hθ' : θ' = θ
      · subst hθ'
        simp only [uξ, Function.update_self, Set.mem_Icc]
        constructor
        · rw [le_div_iff₀ ha_pos]; linarith
        · rw [div_le_iff₀ ha_pos]; linarith
      · simp only [uξ, Function.update_of_ne hθ']; exact hu0 θ' hθ'
    have h1 := hfluct (ξ - y) (by linarith) (by linarith)
    have h2 := hfluct ξ (by linarith) (by linarith)
    have h3 := hfluct (ξ + y) (by linarith) (by linarith)
    have hint_div : Integrable (fun z =>
        (|φ z (ξ - y) - ψ (ξ - y)| + |φ z ξ - ψ ξ| + |φ z (ξ + y) - ψ (ξ + y)|) / y) (P.prod γ) :=
      (((hint_diff (ξ - y)).add (hint_diff ξ)).add (hint_diff (ξ + y))).div_const y
    have hint_rhs : Integrable (fun z => EavgY (ξ + y) - EavgY (ξ - y) +
        (|φ z (ξ - y) - ψ (ξ - y)| + |φ z ξ - ψ ξ| + |φ z (ξ + y) - ψ (ξ + y)|) / y) (P.prod γ) :=
      (integrable_const _).add hint_div
    have hv_div : (3 * v) / y ≤ 3 * y := by
      rw [div_le_iff₀ hy_pos]
      have hsq : v ≤ y ^ 2 := by
        rw [← Real.sq_sqrt hv0]
        exact pow_le_pow_left₀ (Real.sqrt_nonneg v) hy_ge_sv 2
      linarith
    calc ∫ z, |avgY z ξ - EavgY ξ| ∂(P.prod γ)
        ≤ ∫ z, (EavgY (ξ + y) - EavgY (ξ - y) +
            (|φ z (ξ - y) - ψ (ξ - y)| + |φ z ξ - ψ ξ| + |φ z (ξ + y) - ψ (ξ + y)|) / y) ∂(P.prod γ) :=
          integral_mono (((hint_avgY ξ).sub (integrable_const _)).abs) hint_rhs hpt
      _ = (EavgY (ξ + y) - EavgY (ξ - y)) +
            ((∫ z, |φ z (ξ - y) - ψ (ξ - y)| ∂(P.prod γ)) + (∫ z, |φ z ξ - ψ ξ| ∂(P.prod γ)) +
              (∫ z, |φ z (ξ + y) - ψ (ξ + y)| ∂(P.prod γ))) / y := by
          have h12 : Integrable (fun z => |φ z (ξ - y) - ψ (ξ - y)| + |φ z ξ - ψ ξ|) (P.prod γ) :=
            (hint_diff (ξ - y)).add (hint_diff ξ)
          rw [integral_add (integrable_const _) hint_div, integral_const, integral_div,
            integral_add h12 (hint_diff (ξ + y)), integral_add (hint_diff (ξ - y)) (hint_diff ξ)]
          simp
      _ ≤ (EavgY (ξ + y) - EavgY (ξ - y)) + (3 * v) / y := by
          gcongr; linarith
      _ ≤ EavgY (ξ + y) - EavgY (ξ - y) + 3 * y := by linarith
  -- Integrate the combined bound over `r ∈ [1, 2]`
  set G : ℝ → ℝ := fun r =>
    |ggDefect P (fun z => gibbsU Bθ τ (H z.1) (Function.update u0 θ r) z.2) s Φ (K θ)|
  set U : ℝ → ℝ := fun r =>
    (1 / a) * (((1 / 6) * EvarY (a * r) + 3 / 2) + (EavgY (a * r + y) - EavgY (a * r - y) + 3 * y))
  have hG_cont : Continuous G :=
    ((continuous_ggDefect P hB hH τ θ Φ).comp (continuous_const.update θ continuous_id)).abs
  have hEavgY_cont : Continuous EavgY := continuous_iff_continuousAt.2 fun ξ => (hderiv_EavgY ξ).continuousAt
  have hU_cont : Continuous U :=
    continuous_const.mul (((continuous_const.mul (hcont_EvarY.comp (continuous_const.mul continuous_id))).add
      continuous_const).add (((hEavgY_cont.comp ((continuous_const.mul continuous_id).add continuous_const)).sub
      (hEavgY_cont.comp ((continuous_const.mul continuous_id).sub continuous_const))).add continuous_const))
  have hGU : ∀ r ∈ Set.Icc (1 : ℝ) 2, G r ≤ U r := fun r hr => by
    have hξ1 : a ≤ a * r := by nlinarith [hr.1]
    have hξ2 : a * r ≤ 2 * a := by nlinarith [hr.2]
    have hu_eq : Function.update u0 θ r = uξ (a * r) := by
      simp only [uξ, mul_div_cancel_left₀ _ ha_pos.ne']
    have hG_eq : G r = |ggDefect P (fun z => w z (a * r)) s Φ (K θ)| := by
      simp only [G, w, hu_eq]
    rw [hG_eq]
    refine (hgg_bound (a * r) hξ1).trans ?_
    exact mul_le_mul_of_nonneg_left (add_le_add (htherm_pt (a * r)) (hdis_pt (a * r) hξ1 hξ2)) (by positivity)
  have hint_G_le_U : ∫ r in (1 : ℝ)..2, G r ≤ ∫ r in (1 : ℝ)..2, U r :=
    intervalIntegral.integral_mono_on (by norm_num) (hG_cont.intervalIntegrable 1 2) (hU_cont.intervalIntegrable 1 2) hGU
  -- Evaluate `∫ r in 1..2, U r`
  have hI_var : ∫ r in (1 : ℝ)..2, EvarY (a * r) ≤ 6 := by
    have hftc : ∫ r in (1 : ℝ)..2, a * EvarY (a * r) = EavgY (2 * a) - EavgY a := by
      have hd : ∀ r ∈ Set.uIcc (1 : ℝ) 2, HasDerivAt (fun r' => EavgY (a * r')) (a * EvarY (a * r)) r := fun r _ => by
        have h1 : HasDerivAt (fun r' => a * r') a r := by
          simpa only [mul_one] using (hasDerivAt_id' r).const_mul a
        have hcomp : HasDerivAt (fun r' => EavgY (a * r')) (EvarY (a * r) * a) r :=
          (hderiv_EavgY (a * r)).comp r h1
        rw [mul_comm] at hcomp; exact hcomp
      have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((continuous_const.mul (hcont_EvarY.comp (continuous_const.mul continuous_id))).intervalIntegrable 1 2)
      rw [mul_comm a 2, mul_one] at h; exact h
    rw [intervalIntegral.integral_const_mul] at hftc
    have h2a := hEavgY_le (2 * a)
    have h1a := hEavgY_le a
    rw [abs_of_pos (by positivity : 0 < 2 * a)] at h2a
    rw [abs_of_pos ha_pos] at h1a
    have hdiff : EavgY (2 * a) - EavgY a ≤ 6 * a := by
      linarith [(abs_le.1 h2a).2, (abs_le.1 h1a).1]
    have hle : a * ∫ r in (1 : ℝ)..2, EvarY (a * r) ≤ a * 6 := by linarith
    exact le_of_mul_le_mul_left hle ha_pos
  have hI_dis : ∫ r in (1 : ℝ)..2, (EavgY (a * r + y) - EavgY (a * r - y)) ≤ 16 * y := by
    have hftc : ∫ r in (1 : ℝ)..2, a * (EavgY (a * r + y) - EavgY (a * r - y)) =
        (ψ (2 * a + y) - ψ (2 * a - y)) - (ψ (a + y) - ψ (a - y)) := by
      have hd : ∀ r ∈ Set.uIcc (1 : ℝ) 2,
          HasDerivAt (fun r' => ψ (a * r' + y) - ψ (a * r' - y))
            (a * (EavgY (a * r + y) - EavgY (a * r - y))) r := fun r _ => by
        have h1 : HasDerivAt (fun r' => a * r' + y) a r := by
          simpa only [mul_one] using ((hasDerivAt_id' r).const_mul a).add_const y
        have h2 : HasDerivAt (fun r' => a * r' - y) a r := by
          simpa only [mul_one] using ((hasDerivAt_id' r).const_mul a).sub_const y
        have hc1 : HasDerivAt (fun r' => ψ (a * r' + y)) (EavgY (a * r + y) * a) r := by
          simpa only [Function.comp_def] using (hderiv_ψ (a * r + y)).comp r h1
        have hc2 : HasDerivAt (fun r' => ψ (a * r' - y)) (EavgY (a * r - y) * a) r := by
          simpa only [Function.comp_def] using (hderiv_ψ (a * r - y)).comp r h2
        have hsub := hc1.sub hc2
        have hrw : EavgY (a * r + y) * a - EavgY (a * r - y) * a = a * (EavgY (a * r + y) - EavgY (a * r - y)) := by ring
        rw [hrw] at hsub; exact hsub
      have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((continuous_const.mul ((hEavgY_cont.comp ((continuous_const.mul continuous_id).add continuous_const)).sub
          (hEavgY_cont.comp ((continuous_const.mul continuous_id).sub continuous_const)))).intervalIntegrable 1 2)
      rw [mul_comm a 2, mul_one] at h; exact h
    rw [intervalIntegral.integral_const_mul] at hftc
    have hψ_diff : ∀ b : ℝ, y ≤ b → |ψ (b + y) - ψ (b - y)| ≤ 4 * y * (b + y) := fun b hb => by
      have hsub : ψ (b + y) - ψ (b - y) = ∫ t in (b - y)..(b + y), EavgY t :=
        (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hderiv_ψ t)
          (hEavgY_cont.intervalIntegrable (b - y) (b + y))).symm
      rw [hsub]
      have hle : b - y ≤ b + y := by linarith
      calc |∫ t in (b - y)..(b + y), EavgY t|
          ≤ ∫ t in (b - y)..(b + y), |EavgY t| := intervalIntegral.abs_integral_le_integral_abs hle
        _ ≤ ∫ _t in (b - y)..(b + y), 2 * (b + y) :=
            intervalIntegral.integral_mono_on hle (hEavgY_cont.abs.intervalIntegrable (b - y) (b + y))
              intervalIntegrable_const fun t ht => by
                have ht0 : 0 ≤ t := by linarith [ht.1]
                calc |EavgY t| ≤ 2 * |t| := hEavgY_le t
                  _ = 2 * t := by rw [abs_of_nonneg ht0]
                  _ ≤ 2 * (b + y) := by linarith [ht.2]
        _ = 4 * y * (b + y) := by rw [intervalIntegral.integral_const]; simp; ring
    have h2a := hψ_diff (2 * a) (by linarith)
    have h1a := hψ_diff a (by linarith)
    have htot : (ψ (2 * a + y) - ψ (2 * a - y)) - (ψ (a + y) - ψ (a - y)) ≤ 16 * a * y := by
      have h1 := (abs_le.1 h2a).2
      have h2 := (abs_le.1 h1a).1
      nlinarith
    have hle : a * ∫ r in (1 : ℝ)..2, (EavgY (a * r + y) - EavgY (a * r - y)) ≤ a * (16 * y) := by linarith
    exact le_of_mul_le_mul_left hle ha_pos
  have hI_U : ∫ r in (1 : ℝ)..2, U r ≤ (1 / a) * (5 / 2 + 19 * y) := by
    have hU_eq : ∫ r in (1 : ℝ)..2, U r =
        (1 / a) * ((1 / 6) * (∫ r in (1 : ℝ)..2, EvarY (a * r)) + 3 / 2 +
          (∫ r in (1 : ℝ)..2, (EavgY (a * r + y) - EavgY (a * r - y))) + 3 * y) := by
      simp only [U]
      rw [intervalIntegral.integral_const_mul]
      congr 1
      have hi1 : IntervalIntegrable (fun r => (1 / 6) * EvarY (a * r)) volume 1 2 :=
        (continuous_const.mul (hcont_EvarY.comp (continuous_const.mul continuous_id))).intervalIntegrable 1 2
      have hi2 : IntervalIntegrable (fun r => EavgY (a * r + y) - EavgY (a * r - y)) volume 1 2 :=
        ((hEavgY_cont.comp ((continuous_const.mul continuous_id).add continuous_const)).sub
          (hEavgY_cont.comp ((continuous_const.mul continuous_id).sub continuous_const))).intervalIntegrable 1 2
      rw [intervalIntegral.integral_add (hi1.add intervalIntegrable_const) (hi2.add intervalIntegrable_const),
        intervalIntegral.integral_add hi1 intervalIntegrable_const,
        intervalIntegral.integral_add hi2 intervalIntegrable_const,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const, intervalIntegral.integral_const]
      simp; ring
    rw [hU_eq]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    linarith
  have hIcc : ∫ r in Set.Icc (1 : ℝ) 2, G r = ∫ r in (1 : ℝ)..2, G r := by
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num : (1 : ℝ) ≤ 2)]
  rw [hIcc]
  have hfinal : (1 / a) * (5 / 2 + 19 * y) ≤ 22 * 2 ^ j * (1 + √v) / τ := by
    have ha_inv : 1 / a = 2 ^ j / τ := by
      simp only [a, inv_pow]; field_simp
    rw [ha_inv]
    have hnum : 5 / 2 + 19 * y ≤ 22 * (1 + √v) := by linarith [Real.sqrt_nonneg v]
    have hmul : (2 : ℝ) ^ j / τ * (5 / 2 + 19 * y) ≤ (2 : ℝ) ^ j / τ * (22 * (1 + √v)) :=
      mul_le_mul_of_nonneg_left hnum (by positivity)
    exact hmul.trans_eq (by ring)
  exact (hint_G_le_U.trans hI_U).trans hfinal

/-- **`lem:gg`**: if `v` bounds the fluctuations `E|𝓕(u) − E𝓕(u)|` for all `u ∈ [1/2, 3]^T`, then for every
`θ`, every `s ≥ 2` and every `Φ` with `|Φ| ≤ 1`, the GG defect of `K_θ` averaged over `u` uniform on `[1,2]^T`
satisfies `E_u|Δ^GG| ≤ 22 · 2^{j(θ)} (1 + √v)/τ`. -/
theorem lem_gg {Bθ : Fin T → Matrix S (Fin (N + 1)) ℝ} {K : Fin T → S → S → ℝ} (hB : PertCov Bθ K)
    {H : Ω → S → ℝ} (hH : Measurable H) (hHint : ∀ R, Integrable (fun ω => H ω R) P)
    {τ v : ℝ} (hτ : 0 < τ) (hv0 : 0 ≤ v)
    (hv : ∀ u : Fin T → ℝ, (∀ θ, u θ ∈ Set.Icc (1 / 2 : ℝ) 3) →
      ∫ z, |Fpert Bθ τ (H z.1) u z.2 - ∫ z', Fpert Bθ τ (H z'.1) u z'.2 ∂(P.prod γ)| ∂(P.prod γ) ≤ v)
    (θ : Fin T) {s : ℕ} (hs : 2 ≤ s) (Φ : (Fin s → S) → ℝ) (hΦ : ∀ σ, |Φ σ| ≤ 1) :
    ∫ u, |ggDefect P (fun z => gibbsU Bθ τ (H z.1) u z.2) s Φ (K θ)| ∂(unifU T) ≤
      22 * 2 ^ ((θ : ℕ) + 1) * (1 + √v) / τ := by
  have hprob_Icc : IsProbabilityMeasure (volume.restrict (Set.Icc (1 : ℝ) 2)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc]; norm_num⟩
  have hprob_U : IsProbabilityMeasure (unifU T) := inferInstance
  set F : (Fin T → ℝ) → ℝ := fun u =>
    |ggDefect P (fun z => gibbsU Bθ τ (H z.1) u z.2) s Φ (K θ)|
  have hF_le : ∀ u, F u ≤ 2 := fun u =>
    abs_ggDefect_le_two P
      (fun z R => by rw [gibbsU_eq_smax]; exact smax_nonneg _ _)
      (fun z => by rw [gibbsU_eq_smax]; exact sum_smax _)
      (by omega) hΦ (hB.bdd θ)
  have hF_cont : Continuous F := (continuous_ggDefect P hB hH τ θ Φ).abs
  have hF_int : Integrable F (unifU T) :=
    Integrable.of_bound hF_cont.aestronglyMeasurable 2 (Filter.Eventually.of_forall fun u => by
      rw [Real.norm_eq_abs, abs_of_nonneg (abs_nonneg _)]; exact hF_le u)
  set j : ℕ := (θ : ℕ) + 1
  set a : ℝ := τ * (2 : ℝ)⁻¹ ^ j
  by_cases hcase : max (√v) 1 ≤ a / 2
  · -- Non-trivial case: Fubini over `θ` and the remaining coordinates
    obtain ⟨T', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Fin.pos θ).ne'
    let μI : Measure ℝ := volume.restrict (Set.Icc (1 : ℝ) 2)
    have : IsProbabilityMeasure μI := hprob_Icc
    have hmp := MeasureTheory.measurePreserving_piFinSuccAbove (fun _ : Fin (T' + 1) => μI) θ
    have hcont_ins : Continuous (fun p : ℝ × (Fin T' → ℝ) => θ.insertNth (α := fun _ => ℝ) p.1 p.2) :=
      continuous_pi fun i => by
        refine θ.succAboveCases ?_ ?_ i
        · simpa using continuous_fst
        · intro k
          have : (fun p : ℝ × (Fin T' → ℝ) => θ.insertNth (α := fun _ => ℝ) p.1 p.2 (θ.succAbove k)) =
              fun p => p.2 k := funext fun p => Fin.insertNth_apply_succAbove (α := fun _ => ℝ) θ p.1 p.2 k
          rw [this]
          exact (continuous_apply k).comp continuous_snd
    have hF_int_prod : Integrable (fun p : ℝ × (Fin T' → ℝ) => F (θ.insertNth (α := fun _ => ℝ) p.1 p.2))
        (μI.prod (unifU T')) :=
      Integrable.of_bound (hF_cont.comp hcont_ins).aestronglyMeasurable 2 (Filter.Eventually.of_forall fun p => by
        rw [Real.norm_eq_abs, abs_of_nonneg (abs_nonneg _)]; exact hF_le _)
    have hEq : ∫ u, F u ∂(unifU (T' + 1)) =
        ∫ u', (∫ r in Set.Icc (1 : ℝ) 2, F (θ.insertNth (α := fun _ => ℝ) r u')) ∂(unifU T') := by
      have h1 : ∫ u, F u ∂(unifU (T' + 1)) =
          ∫ p : ℝ × (Fin T' → ℝ), F (θ.insertNth (α := fun _ => ℝ) p.1 p.2) ∂(μI.prod (unifU T')) := by
        rw [← hmp.symm.integral_comp']
        rfl
      rw [h1, MeasureTheory.integral_prod_symm _ hF_int_prod]
    rw [hEq]
    have hae : ∀ᵐ u' ∂(unifU T'), ∀ k : Fin T', u' k ∈ Set.Icc (1 : ℝ) 2 := by
      have hset : {u' : Fin T' → ℝ | ∀ k : Fin T', u' k ∈ Set.Icc (1 : ℝ) 2} =
          Set.univ.pi (fun _ : Fin T' => Set.Icc (1 : ℝ) 2) := by
        ext u'; simp only [Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, forall_true_left]
      rw [ae_iff]
      have hmeas : MeasurableSet (Set.univ.pi (fun _ : Fin T' => Set.Icc (1 : ℝ) 2)) :=
        MeasurableSet.univ_pi fun _ => measurableSet_Icc
      have hcompl : (unifU T') (Set.univ.pi (fun _ : Fin T' => Set.Icc (1 : ℝ) 2))ᶜ = 0 := by
        rw [prob_compl_eq_zero_iff hmeas]
        have hpi : (unifU T') (Set.univ.pi (fun _ : Fin T' => Set.Icc (1 : ℝ) 2)) =
            ∏ _k : Fin T', μI (Set.Icc (1 : ℝ) 2) := Measure.pi_pi _ _
        rw [hpi]
        have hμI : μI (Set.Icc (1 : ℝ) 2) = 1 := by
          rw [Measure.restrict_apply measurableSet_Icc, Set.inter_self, Real.volume_Icc]
          norm_num
        simp [hμI]
      rw [← hset] at hcompl
      exact hcompl
    have hint_outer : Integrable (fun u' : Fin T' → ℝ =>
        ∫ r in Set.Icc (1 : ℝ) 2, F (θ.insertNth (α := fun _ => ℝ) r u')) (unifU T') :=
      hF_int_prod.integral_prod_right
    calc ∫ u', (∫ r in Set.Icc (1 : ℝ) 2, F (θ.insertNth (α := fun _ => ℝ) r u')) ∂(unifU T')
        ≤ ∫ _u', (22 * 2 ^ j * (1 + √v) / τ) ∂(unifU T') := by
          refine integral_mono_ae hint_outer (integrable_const _) ?_
          filter_upwards [hae] with u' hu'
          have hupd : ∀ r : ℝ, θ.insertNth (α := fun _ => ℝ) r u' =
              Function.update (θ.insertNth (α := fun _ => ℝ) 1 u') θ r := fun r => by
            ext i
            refine θ.succAboveCases ?_ ?_ i
            · rw [Fin.insertNth_apply_same, Function.update_self]
            · intro k
              rw [Fin.insertNth_apply_succAbove, Function.update_of_ne (Fin.succAbove_ne θ k),
                Fin.insertNth_apply_succAbove]
          have hFeq : (fun r : ℝ => F (θ.insertNth (α := fun _ => ℝ) r u')) =
              fun r => |ggDefect P (fun z => gibbsU Bθ τ (H z.1)
                (Function.update (θ.insertNth (α := fun _ => ℝ) 1 u') θ r) z.2) s Φ (K θ)| :=
            funext fun r => by rw [hupd r]
          rw [hFeq]
          refine lem_gg_slice P hB hH hHint hτ hv0 hv θ hs Φ hΦ
            (θ.insertNth (α := fun _ => ℝ) 1 u') (fun θ' hne => ?_) hcase
          obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hne
          rw [Fin.insertNth_apply_succAbove]
          exact ⟨by linarith [(hu' k).1], by linarith [(hu' k).2]⟩
      _ = 22 * 2 ^ j * (1 + √v) / τ := by simp
  · -- Trivial case: `max (√v) 1 > a / 2`, so RHS > 11 ≥ 2 ≥ |ggDefect|
    push Not at hcase
    have h1sv : a / 2 < 1 + √v :=
      lt_of_lt_of_le hcase (max_le (by linarith) (by linarith [Real.sqrt_nonneg v]))
    have hrhs : (2 : ℝ) ≤ 22 * 2 ^ j * (1 + √v) / τ := by
      have ha_eq : a = τ / 2 ^ j := by simp only [a, inv_pow, div_eq_mul_inv]
      rw [ha_eq] at h1sv
      have h1 : τ / (2 * 2 ^ j) < 1 + √v := by
        have : τ / 2 ^ j / 2 = τ / (2 * 2 ^ j) := by ring
        linarith
      have h2 : (11 : ℝ) < 22 * 2 ^ j * (1 + √v) / τ := by
        rw [lt_div_iff₀ hτ]
        have hpos : (0 : ℝ) < 2 * 2 ^ j := by positivity
        have h3 : τ < 2 * 2 ^ j * (1 + √v) := by
          rwa [div_lt_iff₀ hpos, mul_comm (1 + √v)] at h1
        linarith
      linarith
    calc ∫ u, F u ∂(unifU T) ≤ ∫ _u, (2 : ℝ) ∂(unifU T) := integral_mono hF_int (integrable_const 2) hF_le
      _ = 2 := by simp
      _ ≤ 22 * 2 ^ j * (1 + √v) / τ := hrhs

end FrozenCGMT.Static

end
