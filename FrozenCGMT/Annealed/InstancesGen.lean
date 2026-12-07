/-
**Non-Gaussian annealed `thm:obs` and `cor:obs-smooth` for general models and concrete actions**
(`thm:ben-K`, `thm:reg` at fixed `K`, and `thm:ridge`).

* `int_growth_ann_gen` and `PopSol.obs_paper_gen`: **`thm:obs`** at the population fixed point for arbitrary
  non-Gaussian row-input laws with finite polynomial moments (no Gaussianity or Poincaré inequality needed).
* `ObsAnnGen`, `ObsSmoothAnnGen`, `obs_both_poincare`: both `thm:obs` and `cor:obs-smooth` for arbitrary
  row-input laws satisfying `HasPoincare` and finite polynomial moments.
* `ben_K_obs_poincare`, `reg_obs_poincare`, `ridge_obs_poincare`: concrete instantiations for Galerkin BEN
  (`thm:ben-K`), strongly convex regularised BEN (`thm:reg` at fixed `K`), and ridge (`thm:ridge`).
* `ben_K_obs_uniform`, `reg_obs_uniform`: concrete uniform-label instances on `[a, b]`.
-/
import FrozenCGMT.Annealed.PoincareGen
import FrozenCGMT.Annealed.Instances

open MeasureTheory ProbabilityTheory RealInnerProductSpace FrozenCGMT.Bridge FrozenCGMT.Est

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 400000

namespace FrozenCGMT.Annealed

/-! ### Non-Gaussian `thm:obs` (`PopSol.obs_paper_gen`) -/

section GrowthGen

variable {ι κ K : Type*} [Fintype ι] [Fintype κ] [Fintype K] [DecidableEq ι] [DecidableEq κ] [DecidableEq K]
  {N : ℕ} {Λ : Type*} [Fintype Λ]
  {EL ER : Type*} [NormedAddCommGroup EL] [NormedSpace ℝ EL] [FiniteDimensional ℝ EL] [MeasurableSpace EL]
  [BorelSpace EL] [SecondCountableTopology EL] [CompleteSpace EL]
  [NormedAddCommGroup ER] [NormedSpace ℝ ER] [FiniteDimensional ℝ ER] [MeasurableSpace ER]
  [BorelSpace ER] [SecondCountableTopology ER] [CompleteSpace ER]
  {FL : RowSide EL K} {FR : RowSide ER K} {Q : Consts ι κ}

/-- Functions of polynomial growth in `(x, ξ)` are integrable at `x_s` for arbitrary row-input laws
satisfying `RowMom` (no Gaussianity required). -/
lemma int_growth_ann_gen (F : IIDFam Q FL FR Λ N) (PL : Measure EL) (PR : Measure ER)
    [IsProbabilityMeasure PL] [IsProbabilityMeasure PR]
    (h : RowMom FL FR PL PR (fun ξ => ‖ξ‖ ^ 2) (fun ς => ‖ς‖ ^ 2))
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) {f : ((ι → EL) × (κ → ER)) × (Fin (N + 1) → ℝ) → ℝ}
    (hf : Measurable f) {c : ℝ} (hc : 0 ≤ c) {m : ℕ}
    (hb : ∀ p, |f p| ≤ c * (1 + ‖(F.m p.1).X (Frozen.Core.thS s p.2)‖ + ‖p.1‖) ^ m) :
    Integrable f (PA ι κ PL PR N) := by
  have hs0 := Q.s_pos
  refine ((V_ann PL PR F h m hs).1.const_mul (c * Q.s ^ m)).mono' hf.aestronglyMeasurable
    (Filter.Eventually.of_forall fun p => ?_)
  rw [Real.norm_eq_abs]
  refine (hb p).trans ?_
  set x := (F.m p.1).X (Frozen.Core.thS s p.2)
  have hV1 := one_le_Vw (Q := Q) (fun ξ : EL => ‖ξ‖ ^ 2) (fun ς : ER => ‖ς‖ ^ 2) p.1 x
  set V := Vw Q (fun ξ : EL => ‖ξ‖ ^ 2) (fun ς : ER => ‖ς‖ ^ 2) p.1 x with hV
  have h1 : 1 + ‖x‖ + ‖p.1‖ ≤ Q.s * V := by
    have e : Q.s * V = Q.s + ‖x‖ +
        Q.s * Real.sqrt (RS (fun ξ : EL => ‖ξ‖ ^ 2) (fun ς : ER => ‖ς‖ ^ 2) p.1) := by
      rw [hV, Vw]; field_simp
    rw [e]
    have := norm_w_le Q p.1
    have := Q.s_one
    linarith
  calc c * (1 + ‖x‖ + ‖p.1‖) ^ m ≤ c * (Q.s * V) ^ m := by gcongr
    _ = c * Q.s ^ m * V ^ m := by rw [mul_pow]; ring
    _ ≤ c * Q.s ^ m * V ^ (2 * m) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hV1 (by omega)) (by positivity)

end GrowthGen

section GenDef

variable {K : Type*} [Fintype K] [DecidableEq K] [Nonempty K]
  {EL ER : Type*} [NormedAddCommGroup EL] [NormedSpace ℝ EL] [FiniteDimensional ℝ EL] [MeasurableSpace EL]
  [BorelSpace EL] [SecondCountableTopology EL] [CompleteSpace EL]
  [NormedAddCommGroup ER] [NormedSpace ℝ ER] [FiniteDimensional ℝ ER] [MeasurableSpace ER]
  [BorelSpace ER] [SecondCountableTopology ER] [CompleteSpace ER]
  {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  {FL : RowSide EL K} {FR : RowSide ER K} {PL : Measure EL} {PR : Measure ER}
  [IsProbabilityMeasure PL] [IsProbabilityMeasure PR]
  {Q : Consts ι κ} {a b : ℕ → Type} [∀ n, Fintype (a n)] [∀ n, Fintype (b n)] [∀ n, DecidableEq (a n)]
  [∀ n, DecidableEq (b n)] [∀ n, Nonempty (a n)] [∀ n, Nonempty (b n)]

/-- The conclusion of `thm:obs` along `S.seqFam`, without assuming Gaussian row inputs. -/
def ObsAnnGen (S : PopSol Q FL FR PL PR) (H : PopHyp Q FL FR PL PR)
    (Qn : ∀ n, Consts (a n) (b n)) (hs : ∀ n, SameScalars (Qn n) Q) (x : EL) (y : ER) : Prop :=
    ∃ C : ℝ, ∀ n (o : (a n → EL) × (b n → ER) → Frozen.Obs (EuclideanSpace ℝ ((a n ⊕ b n) × K))), MeasObs o →
      ∀ M₁ M₂ : ℝ, 0 ≤ M₁ → 0 ≤ M₂ →
      (∃ (c : ℝ) (m : ℕ), 0 ≤ c ∧ ∀ w z, |(o w).Φ z| ≤ c * (1 + ‖z‖ + ‖w‖) ^ m ∧
        ‖(o w).gΦ z‖ ≤ c * (1 + ‖z‖ + ‖w‖) ^ m ∧ ‖fderiv ℝ (o w).gΦ z‖ ≤ c * (1 + ‖z‖ + ‖w‖) ^ m) →
      (∀ s ∈ Set.Ioo (0 : ℝ) 1, ∫ p, ‖(o p.1).gΦ (((S.seqFam H Qn hs x y n).m p.1).X (Frozen.Core.thS s p.2))‖ ^ 4
        ∂(PA (a n) (b n) PL PR _) ≤ M₁ ^ 4) →
      (∀ s ∈ Set.Ioo (0 : ℝ) 1, ∫ p, ‖fderiv ℝ (o p.1).gΦ
        (((S.seqFam H Qn hs x y n).m p.1).X (Frozen.Core.thS s p.2))‖ ^ 2 ∂(PA (a n) (b n) PL PR _) ≤ M₂ ^ 2) →
      ∀ s ∈ Set.Icc (0 : ℝ) 1,
        |∫ p, (o p.1).Φ (((S.seqFam H Qn hs x y n).m p.1).X (Frozen.Core.thS s p.2)) ∂(PA (a n) (b n) PL PR _) -
          ∫ p, (o p.1).Φ (((S.seqFam H Qn hs x y n).m p.1).X (Frozen.Core.thS 0 p.2))
            ∂(PA (a n) (b n) PL PR _)| ≤
          C * (M₁ + Real.sqrt (Fintype.card (a n)) * M₂)

/-- The conclusion of `cor:obs-smooth` along `S.seqFam`, without assuming Gaussian row inputs. -/
def ObsSmoothAnnGen (S : PopSol Q FL FR PL PR) (H : PopHyp Q FL FR PL PR)
    (Qn : ∀ n, Consts (a n) (b n)) (hs : ∀ n, SameScalars (Qn n) Q) (x : EL) (y : ER)
    (cζ : ℝ) (q : ℕ) : Prop :=
    ∃ C : ℝ, ∀ n (o : (a n → EL) × (b n → ER) → Frozen.Obs (EuclideanSpace ℝ ((a n ⊕ b n) × K))), MeasObs o →
      ObsNormA o (Qn n) (fun ξ => ‖ξ‖ ^ 2) (fun ς => ‖ς‖ ^ 2) cζ q →
      (∃ (c : ℝ) (m : ℕ), ∀ w, |(o w).Φ 0| ≤ c * (1 + ‖w‖) ^ m) →
      ∀ s ∈ Set.Icc (0 : ℝ) 1,
        |∫ p, (o p.1).Φ (((S.seqFam H Qn hs x y n).m p.1).X (Frozen.Core.thS s p.2)) ∂(PA (a n) (b n) PL PR _) -
          ∫ p, (o p.1).Φ (((S.seqFam H Qn hs x y n).m p.1).X (Frozen.Core.thS 0 p.2))
            ∂(PA (a n) (b n) PL PR _)| ≤ C / Real.sqrt (Fintype.card (a n)) ∧
        (ObsW o (Qn n) (fun ξ => ‖ξ‖ ^ 2) (fun ς => ‖ς‖ ^ 2) cζ q →
          MemLp (fun p : ((a n → EL) × (b n → ER)) × (Fin (NC (a n) (b n) K + 1) → ℝ) =>
            (o p.1).Φ (((S.seqFam H Qn hs x y n).m p.1).X (Frozen.Core.thS s p.2))) 2 (PA (a n) (b n) PL PR _) ∧
          variance (fun p : ((a n → EL) × (b n → ER)) × (Fin (NC (a n) (b n) K + 1) → ℝ) =>
            (o p.1).Φ (((S.seqFam H Qn hs x y n).m p.1).X (Frozen.Core.thS s p.2))) (PA (a n) (b n) PL PR _) ≤
              C / Fintype.card (a n) ∧
          ∀ t : ℝ, 0 < t → (PA (a n) (b n) PL PR _) {p | (C + t) / Real.sqrt (Fintype.card (a n)) ≤
            |(o p.1).Φ (((S.seqFam H Qn hs x y n).m p.1).X (Frozen.Core.thS s p.2)) -
              ∫ p, (o p.1).Φ (((S.seqFam H Qn hs x y n).m p.1).X (Frozen.Core.thS 0 p.2))
                ∂(PA (a n) (b n) PL PR _)|} ≤ ENNReal.ofReal (C / t ^ 2))

/-- **`thm:obs`** at the population fixed point, for arbitrary non-Gaussian row-input laws with finite
polynomial moments (no Poincaré inequality required). -/
theorem PopSol.obs_paper_gen (S : PopSol Q FL FR PL PR) (H : PopHyp Q FL FR PL PR)
    (mL : ∀ k : ℕ, Integrable (fun ξ => ‖ξ‖ ^ k) PL)
    (mR : ∀ k : ℕ, Integrable (fun ς => ‖ς‖ ^ k) PR)
    {Cξ : ℝ} (hL : RowC1 FL Cξ) (hR : RowC1 FR Cξ) (Qn : ∀ n, Consts (a n) (b n))
    (hs : ∀ n, SameScalars (Qn n) Q) (x : EL) (y : ER) :
    ObsAnnGen S H Qn hs x y := by
  have hm := rowMom_of_mom PL PR (hL.withT S.tL) (hR.withT S.tR) mL mR
  refine ⟨cObsA PL PR (S.seqFam H Qn hs x y 0), fun n o ho M₁ M₂ h1 h2 ⟨c, m, hc, hg⟩ h4 h2' s hs' => ?_⟩
  rw [← cObsA_congr (seqFam_same S H Qn hs x y n) PL PR]
  set F := S.seqFam H Qn hs x y n with hF
  have sec : ∀ t : ℝ, Measurable fun p : ((a n → EL) × (b n → ER)) × (Fin (NC (a n) (b n) K + 1) → ℝ) =>
    (t, p) := fun t => measurable_prodMk_left
  have iΦ := fun t (ht : t ∈ Set.Icc (0 : ℝ) 1) => int_growth_ann_gen F PL PR hm ht
    (f := fun p => (o p.1).Φ ((F.m p.1).X (Frozen.Core.thS t p.2))) ((meas_ΦJ ho F).comp (sec t)) hc
    (m := m) fun p => (hg p.1 _).1
  have i4 := fun t (ht : t ∈ Set.Ioo (0 : ℝ) 1) => int_growth_ann_gen F PL PR hm (Set.Ioo_subset_Icc_self ht)
    (f := fun p => ‖(o p.1).gΦ ((F.m p.1).X (Frozen.Core.thS t p.2))‖ ^ 4)
    (((meas_gg ho F).comp (sec t)).pow_const 4) (pow_nonneg hc 4) (m := m * 4) fun p => by
      rw [abs_of_nonneg (pow_nonneg (norm_nonneg _) 4), pow_mul, ← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (hg p.1 _).2.1 4
  have i2 := fun t (ht : t ∈ Set.Ioo (0 : ℝ) 1) => int_growth_ann_gen F PL PR hm (Set.Ioo_subset_Icc_self ht)
    (f := fun p => ‖fderiv ℝ (o p.1).gΦ ((F.m p.1).X (Frozen.Core.thS t p.2))‖ ^ 2)
    (((meas_hh ho F).comp (sec t)).pow_const 2) (pow_nonneg hc 2) (m := m * 2) fun p => by
      rw [abs_of_nonneg (pow_nonneg (norm_nonneg _) 2), pow_mul, ← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (hg p.1 _).2.2 2
  exact obs_ann PL PR F ((S.transfer (Qn n) (hs n)).popFP (H.transfer (hs n)) _ _)
    hm.g4L hm.g4R ho h1 h2 iΦ i4 h4 i2 h2' hs'

/-- Both `thm:obs` and `cor:obs-smooth` hold for arbitrary row-input laws satisfying `HasPoincare`
and finite polynomial moments. -/
theorem obs_both_poincare (S : PopSol Q FL FR PL PR) (H : PopHyp Q FL FR PL PR)
    {CL CR : ℝ} (hPL : HasPoincare PL CL) (hPR : HasPoincare PR CR)
    (mL : ∀ k : ℕ, Integrable (fun ξ => ‖ξ‖ ^ k) PL)
    (mR : ∀ k : ℕ, Integrable (fun ς => ‖ς‖ ^ k) PR)
    {Cξ : ℝ} (hL : RowC1 FL Cξ) (hR : RowC1 FR Cξ) (Qn : ∀ n, Consts (a n) (b n))
    (hs : ∀ n, SameScalars (Qn n) Q) (x : EL) (y : ER) :
    ObsAnnGen S H Qn hs x y ∧ ∀ cζ : ℝ, 0 ≤ cζ → ∀ q : ℕ, ObsSmoothAnnGen S H Qn hs x y cζ q :=
  ⟨PopSol.obs_paper_gen S H mL mR hL hR Qn hs x y,
    fun _ h q => PopSol.obs_smooth_paper_poincare S H hPL hPR mL mR hL hR Qn hs x y h q⟩

end GenDef

/-! ### Concrete non-Gaussian instances: `thm:ben-K`, `thm:reg` (fixed `K`), and `thm:ridge` -/

section InstGen

open FrozenCGMT.BENRow FrozenCGMT.BENP

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] {Kg : ℕ} [NeZero Kg]
  {Q : Consts ι κ} {a b : ℕ → Type} [∀ n, Fintype (a n)] [∀ n, Fintype (b n)] [∀ n, DecidableEq (a n)]
  [∀ n, DecidableEq (b n)] [∀ n, Nonempty (a n)] [∀ n, Nonempty (b n)]
  (Qn : ∀ n, Consts (a n) (b n)) (hs : ∀ n, SameScalars (Qn n) Q)

private lemma mom_dirac_unit : ∀ k : ℕ, Integrable (fun u : Unit => ‖u‖ ^ k) (Measure.dirac ()) := fun k =>
  (integrable_const (‖(() : Unit)‖ ^ k)).congr (Filter.Eventually.of_forall fun u => by cases u; rfl)

section BEN

variable {ψ : ℝ → ℝ} {A κ' B₃' B₄' : ℝ} (H : PsiHyp ψ A κ' B₃' B₄') {T : ℝ} (hT : 0 < T)
  (PL : Measure ℝ) [IsProbabilityMeasure PL]

/-- **`thm:obs` and `cor:obs-smooth` for the Galerkin BEN action** (`thm:ben-K`), for arbitrary
non-Gaussian label laws satisfying `HasPoincare` and finite polynomial moments. -/
theorem ben_K_obs_poincare {lam CL : ℝ} (hlam : 0 < lam)
    (hPL : HasPoincare PL CL) (mL : ∀ k : ℕ, Integrable (fun ξ : ℝ => ‖ξ‖ ^ k) PL)
    (S : PopSol Q (sideL H hT hlam (Kg := Kg)) (sideR H hT hlam (Kg := Kg)) PL (Measure.dirac ()))
    (HP : PopHyp Q (sideL H hT hlam (Kg := Kg)) (sideR H hT hlam (Kg := Kg)) PL (Measure.dirac ())) :
    ObsAnnGen S HP Qn hs (0 : ℝ) () ∧
      ∀ cζ : ℝ, 0 ≤ cζ → ∀ q : ℕ, ObsSmoothAnnGen S HP Qn hs (0 : ℝ) () cζ q :=
  obs_both_poincare S HP hPL (hasPoincare_dirac ()) mL mom_dirac_unit
    (rowC1_L (T := T) (ψ := ψ) rfl (HP.regL.hc 0)) (rowC1_unit (HP.regR.hc ()) (norm_nonneg _))
    Qn hs 0 ()

/-- **`thm:obs` and `cor:obs-smooth` for a strongly convex regulariser** (`thm:reg` at fixed `K`),
for arbitrary non-Gaussian label laws satisfying `HasPoincare` and finite polynomial moments. -/
theorem reg_obs_poincare {r : ℝ → ℝ} {Ar Mr B₃ B₄ CL : ℝ} (Hr : PsiHyp r Ar Mr B₃ B₄)
    (hPL : HasPoincare PL CL) (mL : ∀ k : ℕ, Integrable (fun ξ : ℝ => ‖ξ‖ ^ k) PL)
    (S : RegSol (Kg := Kg) Hr T H hT Q PL)
    (HP : PopHyp Q (sideL H hT Hr.inv_pos (Kg := Kg)) (sideRreg Hr T H.hA hT (Kg := Kg)) PL (Measure.dirac ())) :
    ObsAnnGen S HP Qn hs (0 : ℝ) () ∧
      ∀ cζ : ℝ, 0 ≤ cζ → ∀ q : ℕ, ObsSmoothAnnGen S HP Qn hs (0 : ℝ) () cζ q :=
  obs_both_poincare S HP hPL (hasPoincare_dirac ()) mL mom_dirac_unit
    (rowC1_L (T := T) (ψ := ψ) rfl (HP.regL.hc 0)) (rowC1_unit (HP.regR.hc ()) (norm_nonneg _))
    Qn hs 0 ()

/-- **`thm:obs` and `cor:obs-smooth` for `thm:ben-K` with uniform labels on `[a₀, b₀]`**
(a concrete non-Gaussian law). -/
theorem ben_K_obs_uniform {lam a₀ b₀ : ℝ} (hlam : 0 < lam) (hab : a₀ < b₀)
    (S : PopSol Q (sideL H hT hlam (Kg := Kg)) (sideR H hT hlam (Kg := Kg)) (unifIcc a₀ b₀) (Measure.dirac ()))
    (HP : PopHyp Q (sideL H hT hlam (Kg := Kg)) (sideR H hT hlam (Kg := Kg)) (unifIcc a₀ b₀) (Measure.dirac ())) :
    letI : IsProbabilityMeasure (unifIcc a₀ b₀) := isProbabilityMeasure_unifIcc hab
    ObsAnnGen S HP Qn hs (0 : ℝ) () ∧
      ∀ cζ : ℝ, 0 ≤ cζ → ∀ q : ℕ, ObsSmoothAnnGen S HP Qn hs (0 : ℝ) () cζ q := by
  have : IsProbabilityMeasure (unifIcc a₀ b₀) := isProbabilityMeasure_unifIcc hab
  exact ben_K_obs_poincare Qn hs H hT (unifIcc a₀ b₀) hlam (hasPoincare_uniform hab)
    (integrable_pow_unifIcc hab) S HP

/-- **`thm:obs` and `cor:obs-smooth` for `thm:reg` (fixed `K`) with uniform labels on `[a₀, b₀]`**. -/
theorem reg_obs_uniform {r : ℝ → ℝ} {Ar Mr B₃ B₄ a₀ b₀ : ℝ} (Hr : PsiHyp r Ar Mr B₃ B₄) (hab : a₀ < b₀)
    (S : RegSol (Kg := Kg) Hr T H hT Q (unifIcc a₀ b₀))
    (HP : PopHyp Q (sideL H hT Hr.inv_pos (Kg := Kg)) (sideRreg Hr T H.hA hT (Kg := Kg))
      (unifIcc a₀ b₀) (Measure.dirac ())) :
    letI : IsProbabilityMeasure (unifIcc a₀ b₀) := isProbabilityMeasure_unifIcc hab
    ObsAnnGen S HP Qn hs (0 : ℝ) () ∧
      ∀ cζ : ℝ, 0 ≤ cζ → ∀ q : ℕ, ObsSmoothAnnGen S HP Qn hs (0 : ℝ) () cζ q := by
  have : IsProbabilityMeasure (unifIcc a₀ b₀) := isProbabilityMeasure_unifIcc hab
  exact reg_obs_poincare Qn hs H hT (unifIcc a₀ b₀) Hr (hasPoincare_uniform hab)
    (integrable_pow_unifIcc hab) S HP

end BEN

/-- **`thm:obs` and `cor:obs-smooth` for the ridge action** (`thm:ridge`), for arbitrary non-Gaussian
row-input laws satisfying `HasPoincare` and finite polynomial moments. -/
theorem ridge_obs_poincare (P : Ridge.Par) {PL PR : Measure (ℝ × EuclideanSpace ℝ (Fin Kg))}
    [IsProbabilityMeasure PL] [IsProbabilityMeasure PR]
    {CL CR : ℝ} (hPL : HasPoincare PL CL) (hPR : HasPoincare PR CR)
    (mL : ∀ k : ℕ, Integrable (fun ξ => ‖ξ‖ ^ k) PL)
    (mR : ∀ k : ℕ, Integrable (fun ς => ‖ς‖ ^ k) PR)
    (S : PopSol Q (Ridge.ridgeL (Kg := Kg) P).toSide (Ridge.ridgeR P).toSide PL PR)
    (HP : PopHyp Q (Ridge.ridgeL (Kg := Kg) P).toSide (Ridge.ridgeR P).toSide PL PR) :
    ObsAnnGen S HP Qn hs 0 0 ∧
      ∀ cζ : ℝ, 0 ≤ cζ → ∀ q : ℕ, ObsSmoothAnnGen S HP Qn hs 0 0 cζ q :=
  obs_both_poincare S HP hPL hPR mL mR
    ((rowC1_quad _).mono (le_max_left _ _)) ((rowC1_quad _).mono (le_max_right _ _)) Qn hs 0 0

end InstGen

end FrozenCGMT.Annealed
