/-
**Existence and uniqueness of the fixed point in the causal class** (`lem:causal-fp`).

* `gauss_loc`: integrals of a function of the coordinates in `s` against `N(0, Σ)` depend only on the block `Σ_{s×s}`.
* `PopProb`: the population problem. It has one family of rows and one law of the row inputs for each side, and `α = n/p`.
* `PopProb.Φ`: **the map of `def:fp` sends `𝒦` to itself** (its value is a `KP`).
* `Agree r V V'`: the entries of `V` and `V'` at levels `< r` agree. `PopProb.agree_succ`: **`Φ` is causal.** The entries
  of `Φ(V)` at level `r` depend only on the entries of `V` at levels `< r`.
* `PopProb.fp`, `PopProb.fp_spec`, `PopProb.fp_unique`: **`lem:causal-fp`**: `Φ` has exactly one fixed point in `𝒦`.
-/
import FrozenCGMT.MSR.RowFam
import FrozenCGMT.Frozen.RowMoments

open Matrix Finset RealInnerProductSpace FrozenCGMT.Gauss MeasureTheory WithLp ProbabilityTheory

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000

namespace FrozenCGMT.MSR

open FrozenCGMT.Bridge

variable {K τ : Type*} [Fintype K] [Fintype τ] [DecidableEq K]

local notation "EK" => EuclideanSpace ℝ K

/-! ### Marginals of a Gaussian -/

/-- The projection on the coordinates in `s`. -/
noncomputable def prS (s : K → Prop) [DecidablePred s] : EuclideanSpace ℝ K →L[ℝ] EuclideanSpace ℝ K :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => toLp 2 fun i => if s i then x i else 0
      map_add' := fun x y => by ext i; by_cases h : s i <;> simp [h]
      map_smul' := fun c x => by ext i; by_cases h : s i <;> simp [h] }

lemma prS_apply (s : K → Prop) [DecidablePred s] (x : EK) (i : K) : prS s x i = if s i then x i else 0 := rfl

lemma inner_prS (s : K → Prop) [DecidablePred s] (x y : EK) : ⟪prS s x, y⟫ = ⟪x, prS s y⟫ := by
  simp only [PiLp.inner_apply, prS_apply, RCLike.inner_apply, conj_trivial]
  exact sum_congr rfl fun i _ => by split_ifs <;> simp

/-- **The marginal law on `s` depends only on the block `Σ_{s×s}`.** -/
lemma map_prS (s : K → Prop) [DecidablePred s] {A B : Matrix K K ℝ} (hA : A.PosSemidef) (hB : B.PosSemidef)
    (h : ∀ a b, s a → s b → A a b = B a b) :
    (multivariateGaussian (0 : EuclideanSpace ℝ K) A).map (prS s) =
      (multivariateGaussian (0 : EuclideanSpace ℝ K) B).map (prS s) := by
  have hq : ∀ t : EK, ofLp (prS s t) ⬝ᵥ A *ᵥ ofLp (prS s t) = ofLp (prS s t) ⬝ᵥ B *ᵥ ofLp (prS s t) := fun t => by
    simp only [dotProduct, mulVec, prS_apply]
    refine sum_congr rfl fun a _ => ?_
    by_cases ha : s a
    · congr 1
      refine sum_congr rfl fun b _ => ?_
      by_cases hb : s b
      · rw [h a b ha hb]
      · simp [hb]
    · simp [ha]
  have hc : ∀ {C : Matrix K K ℝ}, C.PosSemidef → ∀ t : EK,
      charFun ((multivariateGaussian (0 : EuclideanSpace ℝ K) C).map (prS s)) t =
        charFun (multivariateGaussian (0 : EuclideanSpace ℝ K) C) (prS s t) := fun {C} _ t => by
    rw [charFun_apply, charFun_apply, integral_map (prS s).continuous.measurable.aemeasurable
      (by fun_prop : Continuous fun x : EuclideanSpace ℝ K =>
        Complex.exp (⟪x, t⟫ * Complex.I)).aestronglyMeasurable]
    simp_rw [inner_prS]
  apply Measure.ext_of_charFun
  ext t
  rw [hc hA, hc hB, charFun_multivariateGaussian hA, charFun_multivariateGaussian hB, hq]

/-- **Integrals of functions of the coordinates in `s` depend only on the block `Σ_{s×s}`.** -/
lemma gauss_loc (s : K → Prop) [DecidablePred s] {A B : Matrix K K ℝ} (hA : A.PosSemidef) (hB : B.PosSemidef)
    (h : ∀ a b, s a → s b → A a b = B a b) {f g : EuclideanSpace ℝ K → ℝ} (hf : Continuous f)
    (hfg : ∀ x y : EuclideanSpace ℝ K, (∀ a, s a → x a = y a) → f x = g y) :
    ∫ z, f z ∂(multivariateGaussian 0 A) = ∫ z, g z ∂(multivariateGaussian 0 B) := by
  have e1 : ∀ z, f z = f (prS s z) := fun z => by
    rw [hfg z z fun _ _ => rfl, ← hfg (prS s z) z fun a ha => by simp [prS_apply, ha]]
  have e2 : ∀ z, g z = f (prS s z) := fun z => (hfg (prS s z) z fun a ha => by simp [prS_apply, ha]).symm
  have e3 : ∀ C : Matrix K K ℝ, ∫ z, f (prS s z) ∂(multivariateGaussian 0 C) =
      ∫ z, f z ∂((multivariateGaussian (0 : EuclideanSpace ℝ K) C).map (prS s)) := fun C =>
    (integral_map (prS s).continuous.measurable.aemeasurable hf.aestronglyMeasurable).symm
  rw [integral_congr_ae (ae_of_all _ e1), integral_congr_ae (ae_of_all _ e2), e3, e3, map_prS s hA hB h]

/-! ### Row expectations -/

lemma cont_fix {X G : Type*} [TopologicalSpace X] [TopologicalSpace G] {f : X → G → ℝ}
    (h : Continuous fun p : X × G => f p.1 p.2) (x : X) : Continuous (f x) :=
  Continuous.comp (g := fun p : X × G => f p.1 p.2) (f := fun y => (x, y)) h
    (continuous_const.prodMk continuous_id)

namespace RowFam

variable {Ξ : Type*} [TopologicalSpace Ξ] [MeasurableSpace Ξ] [OpensMeasurableSpace Ξ] [SecondCountableTopology Ξ]
variable {Y : Lay K} (F : RowFam Ξ Y τ)

/-- `ξ ↦ E_z sol_a sol_b`. -/
noncomputable def yQ (Sg S : Matrix K K ℝ) (a b : K) : Ξ → ℝ :=
  Bridge.rE Sg fun ξ z => F.sol ξ S z a * F.sol ξ S z b

/-- `ξ ↦ E_z resp_ab`. -/
noncomputable def yχ (Sg S : Matrix K K ℝ) (a b : K) : Ξ → ℝ :=
  Bridge.rE Sg fun ξ z => F.rE ξ S z a b

lemma cont_mul (S : Matrix K K ℝ) (a b : K) :
    Continuous fun p : Ξ × EuclideanSpace ℝ K => F.sol p.1 S p.2 a * F.sol p.1 S p.2 b :=
  ((co a).continuous.comp (F.continuous_sol S)).mul ((co b).continuous.comp (F.continuous_sol S))

variable {S : Matrix K K ℝ} (hS : SOk Y S)

include hS

lemma abs_mul_le (ξ : Ξ) (z : EK) (a b : K) : |F.sol ξ S z a * F.sol ξ S z b| ≤
    0 + 2 * F.κr S ^ 2 * ‖z‖ ^ 2 + 2 * F.κr S ^ 2 * ‖(F.R ξ).gr 0‖ ^ 2 := by
  have h := F.norm_sol_le hS ξ z
  have ha : |F.sol ξ S z a| ≤ ‖F.sol ξ S z‖ := PiLp.norm_apply_le _ a
  have hb : |F.sol ξ S z b| ≤ ‖F.sol ξ S z‖ := PiLp.norm_apply_le _ b
  rw [abs_mul]
  have h1 := mul_le_mul ha hb (abs_nonneg _) (norm_nonneg _)
  have h2 := pow_le_pow_left₀ (norm_nonneg _) h 2
  rw [mul_pow] at h2
  nlinarith [sq_nonneg (‖z‖ - ‖(F.R ξ).gr 0‖), mul_nonneg (sq_nonneg (F.κr S)) (sq_nonneg (‖z‖ - ‖(F.R ξ).gr 0‖))]

end RowFam

/-! ### The population problem -/

variable {ΞL ΞR : Type*} [TopologicalSpace ΞL] [MeasurableSpace ΞL] [OpensMeasurableSpace ΞL]
  [SecondCountableTopology ΞL] [TopologicalSpace ΞR] [MeasurableSpace ΞR] [OpensMeasurableSpace ΞR]
  [SecondCountableTopology ΞR]

/-- The population problem (see the module docstring). -/
structure PopProb (S : Cols K) (τ ΞL ΞR : Type*) [Fintype τ] [TopologicalSpace ΞL] [MeasurableSpace ΞL]
    [TopologicalSpace ΞR] [MeasurableSpace ΞR] where
  FL : RowFam ΞL S.YL τ
  FR : RowFam ΞR S.YR τ
  PL : Measure ΞL
  PR : Measure ΞR
  pL : IsProbabilityMeasure PL
  pR : IsProbabilityMeasure PR
  α : ℝ
  hα : 0 ≤ α
  iL : Integrable (fun ξ => ‖(FL.R ξ).gr 0‖ ^ 2) PL
  iR : Integrable (fun ξ => ‖(FR.R ξ).gr 0‖ ^ 2) PR

variable {S : Cols K}

/-- The Onsager matrix `-χ⁰_R` of the `L`-rows is admissible. -/
lemma KP.sokL (V : KP S) : SOk S.YL (-V.χR) where
  sym := by rw [transpose_neg, V.symR]
  ne a b h := by
    have h' : V.χR a b ≠ 0 := fun h0 => h (by simp [h0])
    obtain ⟨ha, hb, hp, hl⟩ := V.cR a b h'
    have oa := S.opp a ha
    have ob := S.opp b hb
    rw [oa, ob] at hp
    have hp' : S.YL.prim a = !S.YL.prim b := by simpa using hp
    refine ⟨hp', fun h0 => ?_⟩
    have h1 : S.YL.prim b = true := by rw [h0] at hp'; simpa using hp'
    have q1 := S.caR a ha h0
    have q2 := S.caL b hb h1
    have q3 := hl (by rw [oa, h0]; rfl)
    omega

/-- The Onsager matrix `-αχ⁰_L` of the `R`-rows is admissible. -/
lemma KP.sokR (V : KP S) (α : ℝ) : SOk S.YR (-(α • V.χL)) where
  sym := by rw [transpose_neg, transpose_smul, V.symL]
  ne a b h := by
    have h' : V.χL a b ≠ 0 := fun h0 => h (by simp [h0])
    obtain ⟨ha, hb, hp, hl⟩ := V.cL a b h'
    have oa := S.opp a ha
    have ob := S.opp b hb
    refine ⟨by rw [oa, ob, hp], fun h0 => ?_⟩
    have h1 : S.YL.prim a = true := by rw [oa] at h0; simpa using h0
    have h2 : S.YL.prim b = false := by rw [h1] at hp; simpa using hp.symm
    have q1 := S.caL a ha h1
    have q2 := S.caR b hb h2
    have q3 := hl h1
    omega

/-! ### One side of the fixed-point map -/

section Side

variable {Ξ : Type*} [TopologicalSpace Ξ] [MeasurableSpace Ξ] [OpensMeasurableSpace Ξ] [SecondCountableTopology Ξ]
variable {Y : Lay K} (F : RowFam Ξ Y τ) (P : Measure Ξ) (A : Finset K) (Sg T : Matrix K K ℝ)

/-- The new `Q`, on the coupled columns. -/
noncomputable def newQ : Matrix K K ℝ := Matrix.of fun a b => if a ∈ A ∧ b ∈ A then ∫ ξ, F.yQ Sg T a b ξ ∂P else 0

/-- The new `χ⁰`, on the coupled columns. -/
noncomputable def newχ : Matrix K K ℝ := Matrix.of fun a b => if a ∈ A ∧ b ∈ A then ∫ ξ, F.yχ Sg T a b ξ ∂P else 0

variable {T}
variable (hT : SOk Y T)

include hT

lemma newQ_psd [IsProbabilityMeasure P] (hi : Integrable (fun ξ => ‖(F.R ξ).gr 0‖ ^ 2) P) :
    (newQ F P A Sg T).PosSemidef := by
  have hz : ∀ ξ a b, Integrable (fun z => F.sol ξ T z a * F.sol ξ T z b)
      (multivariateGaussian (0 : EuclideanSpace ℝ K) Sg) := fun ξ a b =>
    int_z Sg (cont_fix (f := fun ξ z => F.sol ξ T z a * F.sol ξ T z b) (F.cont_mul T a b) ξ)
      (c₁ := 2 * F.κr T ^ 2 * ‖(F.R ξ).gr 0‖ ^ 2) (c₂ := 2 * F.κr T ^ 2)
      fun z => by have := F.abs_mul_le hT ξ z a b; linarith
  have hξ : ∀ a b, Integrable (F.yQ Sg T a b) P := fun a b =>
    integrable_rE Sg P (F.cont_mul T a b) (hi.const_mul (2 * F.κr T ^ 2)) fun ξ z => F.abs_mul_le hT ξ z a b
  refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x => ?_
  · ext a b
    simp only [newQ, conjTranspose_apply, Matrix.of_apply, star_trivial, RowFam.yQ, Bridge.rE, and_comm, mul_comm]
  · set c : K → ℝ := fun a => if a ∈ A then x a else 0 with hc
    have e : star x ⬝ᵥ newQ F P A Sg T *ᵥ x =
        ∫ ξ, ∫ z, (∑ a, c a * F.sol ξ T z a) ^ 2 ∂(multivariateGaussian (0 : EuclideanSpace ℝ K) Sg) ∂P := by
      have h1 : ∀ ξ, ∫ z, (∑ a, c a * F.sol ξ T z a) ^ 2 ∂(multivariateGaussian (0 : EuclideanSpace ℝ K) Sg) =
          ∑ a, ∑ b, c a * c b * F.yQ Sg T a b ξ := fun ξ => by
        have h2 : ∀ z, (∑ a, c a * F.sol ξ T z a) ^ 2 =
            ∑ a, ∑ b, c a * c b * (F.sol ξ T z a * F.sol ξ T z b) := fun z => by
          rw [sq, sum_mul_sum]
          exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by ring
        simp_rw [h2]
        rw [integral_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => (hz ξ a b).const_mul _]
        refine sum_congr rfl fun a _ => ?_
        rw [integral_finsetSum _ fun b _ => (hz ξ a b).const_mul _]
        exact sum_congr rfl fun b _ => integral_const_mul _ _
      simp_rw [h1]
      rw [integral_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => (hξ a b).const_mul _]
      simp only [dotProduct, mulVec, star_trivial, Pi.star_apply, mul_sum]
      refine sum_congr rfl fun a _ => ?_
      rw [integral_finsetSum _ fun b _ => (hξ a b).const_mul _]
      refine sum_congr rfl fun b _ => ?_
      rw [integral_const_mul]
      simp only [newQ, Matrix.of_apply, hc]
      by_cases ha : a ∈ A <;> by_cases hb : b ∈ A <;> simp [ha, hb]
      ring
    rw [e]
    exact integral_nonneg fun ξ => integral_nonneg fun z => sq_nonneg _

lemma newQ_supp (a b : K) (h : newQ F P A Sg T a b ≠ 0) : a ∈ A ∧ Y.prim a = true := by
  simp only [newQ, Matrix.of_apply] at h
  split_ifs at h with hA
  · refine ⟨hA.1, ?_⟩
    by_contra h0
    refine h ?_
    have : ∀ ξ z, F.sol ξ T z a = 0 := fun ξ z => by
      rw [← F.Pr_sol hT, Lay.Pr_apply, if_neg h0]
    simp [RowFam.yQ, Bridge.rE, this]
  · exact absurd rfl h

lemma newχ_symm : (newχ F P A Sg T)ᵀ = newχ F P A Sg T := by
  ext a b
  simp only [newχ, transpose_apply, Matrix.of_apply, RowFam.yχ, Bridge.rE, F.resp_symm hT _ _ b a, and_comm]

lemma newχ_supp (a b : K) (h : newχ F P A Sg T a b ≠ 0) : a ∈ A ∧ b ∈ A ∧ Y.prim a = !Y.prim b ∧
    (Y.prim a = true → Y.lev b ≤ Y.lev a) := by
  simp only [newχ, Matrix.of_apply] at h
  split_ifs at h with hA
  · have : ∃ ξ z, F.rE ξ T z a b ≠ 0 := by
      by_contra h0
      push Not at h0
      exact h (by simp [RowFam.yχ, Bridge.rE, h0])
    obtain ⟨ξ, z, hne⟩ := this
    exact ⟨hA.1, hA.2, F.resp_supp hT ξ z a b hne⟩
  · exact absurd rfl h

variable {Sg' T' : Matrix K K ℝ} (hT' : SOk Y T') (hg : Sg.PosSemidef) (hg' : Sg'.PosSemidef) {r : ℕ}
variable (hSg : ∀ a b, Y.prim a = false → Y.lev a ≤ r → Y.prim b = false → Y.lev b ≤ r → Sg a b = Sg' a b)
variable (hTT : ∀ d b, Y.prim d = false → Y.lev d ≤ r → T d b = T' d b)

include hT' hg hg' hSg hTT

lemma newQ_loc (a b : K) (ha : Y.lev a ≤ r) (hb : Y.lev b ≤ r) : newQ F P A Sg T a b = newQ F P A Sg' T' a b := by
  simp only [newQ, Matrix.of_apply]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
  refine gauss_loc (fun d => Y.prim d = false ∧ Y.lev d ≤ r) hg hg'
    (fun a b ha hb => hSg a b ha.1 ha.2 hb.1 hb.2)
    (cont_fix (f := fun ξ z => F.sol ξ T z a * F.sol ξ T z b) (F.cont_mul T a b) ξ) fun x y hxy => ?_
  beta_reduce
  rw [F.sol_loc hT hT' ξ (fun d h1 h2 => hxy d ⟨h1, h2⟩) hTT a ha,
    F.sol_loc hT hT' ξ (fun d h1 h2 => hxy d ⟨h1, h2⟩) hTT b hb]

lemma newχ_loc (a b : K) (hp : Y.prim a = true) (ha : Y.lev a ≤ r) :
    newχ F P A Sg T a b = newχ F P A Sg' T' a b := by
  cases hb : Y.prim b
  · simp only [newχ, Matrix.of_apply]
    congr 1
    refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
    refine gauss_loc (fun d => Y.prim d = false ∧ Y.lev d ≤ r) hg hg'
      (fun a b ha hb => hSg a b ha.1 ha.2 hb.1 hb.2)
      (cont_fix (f := fun ξ z => F.rE ξ T z a b) (F.continuous_rE hT a b) ξ) fun x y hxy => ?_
    exact F.resp_loc hT hT' ξ (fun d h1 h2 => hxy d ⟨h1, h2⟩) hTT hb _ a rfl ha
  · have h1 : newχ F P A Sg T a b = 0 := by
      by_contra h
      have := (newχ_supp F P A Sg hT a b h).2.2.1
      rw [hp, hb] at this; cases this
    have h2 : newχ F P A Sg' T' a b = 0 := by
      by_contra h
      have := (newχ_supp F P A Sg' hT' a b h).2.2.1
      rw [hp, hb] at this; cases this
    rw [h1, h2]

end Side

/-! ### The fixed-point map -/

/-- The zero element of `𝒦`. -/
noncomputable def KP.zero (S : Cols K) : KP S where
  QL := 0
  QR := 0
  χL := 0
  χR := 0
  psdL := PosSemidef.zero
  psdR := PosSemidef.zero
  sL a b h := absurd rfl h
  sR a b h := absurd rfl h
  symL := transpose_zero
  symR := transpose_zero
  cL a b h := absurd rfl h
  cR a b h := absurd rfl h

lemma KP.ext' {V V' : KP S} (h1 : V.QL = V'.QL) (h2 : V.QR = V'.QR) (h3 : V.χL = V'.χL) (h4 : V.χR = V'.χR) :
    V = V' := by
  cases V; cases V'
  simp only at h1 h2 h3 h4
  subst h1 h2 h3 h4
  rfl

/-- The entries of `V` and `V'` at levels `< r` agree. -/
structure Agree (r : ℕ) (V V' : KP S) : Prop where
  qL : ∀ a b, S.YL.lev a < r → S.YL.lev b < r → V.QL a b = V'.QL a b
  qR : ∀ a b, S.YR.lev a < r → S.YR.lev b < r → V.QR a b = V'.QR a b
  xL : ∀ a b, S.YL.prim a = true → S.YL.lev a < r → V.χL a b = V'.χL a b
  xR : ∀ a b, S.YR.prim a = true → S.YR.lev a < r → V.χR a b = V'.χR a b

lemma Agree.zero (V V' : KP S) : Agree 0 V V' where
  qL _ _ h := absurd h (Nat.not_lt_zero _)
  qR _ _ h := absurd h (Nat.not_lt_zero _)
  xL _ _ _ h := absurd h (Nat.not_lt_zero _)
  xR _ _ _ h := absurd h (Nat.not_lt_zero _)

/-- Agreement at all levels is equality. -/
lemma Agree.eq {V V' : KP S} (h : Agree S.YL.m V V') : V = V' := by
  have hR : ∀ a, S.YR.lev a < S.YL.m := fun a => by rw [S.hm]; exact S.YR.lev_lt a
  have key : ∀ {Y : Lay K} {X X' : Matrix K K ℝ}, Xᵀ = X → X'ᵀ = X' →
      (∀ a b, X a b ≠ 0 → Y.prim a = !Y.prim b) → (∀ a b, X' a b ≠ 0 → Y.prim a = !Y.prim b) →
      (∀ a b, Y.prim a = true → X a b = X' a b) → X = X' := fun {Y X X'} s s' p p' e => by
    ext a b
    cases ha : Y.prim a
    · cases hb : Y.prim b
      · have h1 : X a b = 0 := by
          by_contra h0; have := p a b h0; rw [ha, hb] at this; cases this
        have h2 : X' a b = 0 := by
          by_contra h0; have := p' a b h0; rw [ha, hb] at this; cases this
        rw [h1, h2]
      · have h1 : X a b = X b a := congrFun (congrFun s b) a ▸ rfl
        have h2 : X' a b = X' b a := congrFun (congrFun s' b) a ▸ rfl
        rw [h1, h2, e b a hb]
    · exact e a b ha
  refine KP.ext' ?_ ?_ ?_ ?_
  · ext a b; exact h.qL a b (S.YL.lev_lt a) (S.YL.lev_lt b)
  · ext a b; exact h.qR a b (hR a) (hR b)
  · exact key (Y := S.YL) V.symL V'.symL (fun a b h => (V.cL a b h).2.2.1) (fun a b h => (V'.cL a b h).2.2.1)
      fun a b hp => h.xL a b hp (S.YL.lev_lt a)
  · exact key (Y := S.YR) V.symR V'.symR (fun a b h => (V.cR a b h).2.2.1) (fun a b h => (V'.cR a b h).2.2.1)
      fun a b hp => h.xR a b hp (hR a)

namespace PopProb

variable (P : PopProb S τ ΞL ΞR)

/-- **The map of `def:fp` sends `𝒦` to itself.** -/
noncomputable def Φ (V : KP S) : KP S :=
  haveI := P.pL
  haveI := P.pR
  { QL := newQ P.FL P.PL S.A V.QR (-V.χR)
    QR := newQ P.FR P.PR S.A (P.α • V.QL) (-(P.α • V.χL))
    χL := newχ P.FL P.PL S.A V.QR (-V.χR)
    χR := newχ P.FR P.PR S.A (P.α • V.QL) (-(P.α • V.χL))
    psdL := newQ_psd P.FL P.PL S.A V.QR V.sokL P.iL
    psdR := newQ_psd P.FR P.PR S.A (P.α • V.QL) (V.sokR P.α) P.iR
    sL := newQ_supp P.FL P.PL S.A V.QR V.sokL
    sR := newQ_supp P.FR P.PR S.A (P.α • V.QL) (V.sokR P.α)
    symL := newχ_symm P.FL P.PL S.A V.QR V.sokL
    symR := newχ_symm P.FR P.PR S.A (P.α • V.QL) (V.sokR P.α)
    cL := newχ_supp P.FL P.PL S.A V.QR V.sokL
    cR := newχ_supp P.FR P.PR S.A (P.α • V.QL) (V.sokR P.α) }

/-- **The fixed-point map is causal.** -/
theorem agree_succ {r : ℕ} {V V' : KP S} (h : Agree r V V') : Agree (r + 1) (P.Φ V) (P.Φ V') := by
  -- the inputs of the `L`-rows up to level `r`
  have gL : ∀ a b, S.YL.prim a = false → S.YL.lev a ≤ r → S.YL.prim b = false → S.YL.lev b ≤ r →
      V.QR a b = V'.QR a b := fun a b ha hla hb hlb => by
    by_cases hA : a ∈ S.A ∧ b ∈ S.A
    · have := S.caR a hA.1 ha
      have := S.caR b hA.2 hb
      exact h.qR a b (by omega) (by omega)
    · have z : ∀ W : KP S, W.QR a b = 0 := fun W => by
        by_contra h0
        have h1 := (W.sR a b h0).1
        have h2 : W.QR b a ≠ 0 := by
          have := W.psdR.1.apply b a
          rw [star_trivial] at this
          rwa [this] at h0
        exact hA ⟨h1, (W.sR b a h2).1⟩
      rw [z, z]
  have tL : ∀ d b, S.YL.prim d = false → S.YL.lev d ≤ r → (-V.χR) d b = (-V'.χR) d b := fun d b hd hl => by
    rw [Matrix.neg_apply, Matrix.neg_apply]
    by_cases hA : d ∈ S.A
    · have := S.caR d hA hd
      rw [h.xR d b (by rw [S.opp d hA, hd]; rfl) (by omega)]
    · have z : ∀ W : KP S, W.χR d b = 0 := fun W => by
        by_contra h0; exact hA (W.cR d b h0).1
      rw [z, z]
  -- the inputs of the `R`-rows up to level `r`
  have pL : ∀ a ∈ S.A, S.YR.prim a = false → S.YL.prim a = true := fun a ha hp => by
    rw [S.opp a ha] at hp; simpa using hp
  have gR : ∀ a b, S.YR.prim a = false → S.YR.lev a ≤ r → S.YR.prim b = false → S.YR.lev b ≤ r →
      (P.α • V.QL) a b = (P.α • V'.QL) a b := fun a b ha hla hb hlb => by
    rw [Matrix.smul_apply, Matrix.smul_apply]
    by_cases hA : a ∈ S.A ∧ b ∈ S.A
    · have := S.caL a hA.1 (pL a hA.1 ha)
      have := S.caL b hA.2 (pL b hA.2 hb)
      rw [h.qL a b (by omega) (by omega)]
    · have z : ∀ W : KP S, W.QL a b = 0 := fun W => by
        by_contra h0
        have h1 := (W.sL a b h0).1
        have h2 : W.QL b a ≠ 0 := by
          have := W.psdL.1.apply b a
          rw [star_trivial] at this
          rwa [this] at h0
        exact hA ⟨h1, (W.sL b a h2).1⟩
      rw [z, z]
  have tR : ∀ d b, S.YR.prim d = false → S.YR.lev d ≤ r →
      (-(P.α • V.χL)) d b = (-(P.α • V'.χL)) d b := fun d b hd hl => by
    rw [Matrix.neg_apply, Matrix.neg_apply, Matrix.smul_apply, Matrix.smul_apply]
    by_cases hA : d ∈ S.A
    · have := S.caL d hA (pL d hA hd)
      rw [h.xL d b (pL d hA hd) (by omega)]
    · have z : ∀ W : KP S, W.χL d b = 0 := fun W => by
        by_contra h0; exact hA (W.cL d b h0).1
      rw [z, z]
  have sR := fun W : KP S => W.psdL.smul P.hα
  exact
    { qL := fun a b ha hb => newQ_loc P.FL P.PL S.A V.QR V.sokL V'.sokL V.psdR V'.psdR gL tL a b
        (Nat.lt_succ_iff.1 ha) (Nat.lt_succ_iff.1 hb)
      qR := fun a b ha hb => newQ_loc P.FR P.PR S.A (P.α • V.QL) (V.sokR P.α) (V'.sokR P.α) (sR V) (sR V') gR tR a b
        (Nat.lt_succ_iff.1 ha) (Nat.lt_succ_iff.1 hb)
      xL := fun a b hp ha => newχ_loc P.FL P.PL S.A V.QR V.sokL V'.sokL V.psdR V'.psdR gL tL a b hp
        (Nat.lt_succ_iff.1 ha)
      xR := fun a b hp ha => newχ_loc P.FR P.PR S.A (P.α • V.QL) (V.sokR P.α) (V'.sokR P.α) (sR V) (sR V') gR tR
        a b hp (Nat.lt_succ_iff.1 ha) }

lemma agree_iter (V V' : KP S) (r : ℕ) : Agree r (P.Φ^[r] V) (P.Φ^[r] V') := by
  induction r with
  | zero => exact Agree.zero _ _
  | succ r ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact P.agree_succ ih

/-- The fixed point: `m` iterations from zero. -/
noncomputable def fp : KP S := P.Φ^[S.YL.m] (KP.zero S)

/-- **`lem:causal-fp`, existence.** -/
theorem fp_spec : P.Φ P.fp = P.fp := by
  have e : P.Φ P.fp = P.Φ^[S.YL.m] (P.Φ (KP.zero S)) := by
    rw [fp, ← Function.iterate_succ_apply' P.Φ, Function.iterate_succ_apply]
  rw [e]
  exact (P.agree_iter _ _ _).eq

/-- **`lem:causal-fp`, uniqueness.** -/
theorem fp_unique {V : KP S} (h : P.Φ V = V) : V = P.fp := by
  have e : P.Φ^[S.YL.m] V = V := Function.iterate_fixed h _
  rw [← e]
  exact (P.agree_iter _ _ _).eq

end PopProb

end FrozenCGMT.MSR
