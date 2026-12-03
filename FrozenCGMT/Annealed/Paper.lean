/-
**`thm:obs` and `cor:obs-smooth` under the hypotheses of Paper I**, with constants independent of `n`.

* `cObsA_congr`, `KSA_congr`, `KSVA_congr`: the constants depend only on the scalars (`SameScalars`), the order
  parameters and the row laws.
* `rowMom_gauss`: for Gaussian row inputs and `‖∂_ξ ∇f‖ ≤ C`, every moment condition holds with `a = ‖ξ‖²`, so
  `V = 1 + ‖x‖/√n + ‖ξ‖/√n`. `integrable_growth`: polynomial growth of `ζ(0; ·)` gives integrability.
* `PopSol.obs_paper` (`thm:obs`) and `PopSol.obs_smooth_paper` (`cor:obs-smooth`): along any sizes with the same
  scalars, at the population fixed point of the problem. One constant serves all `n`, all `s ∈ [0,1]` and all
  observables (with the same `C_ζ, q` in `cor:obs-smooth`).
-/
import FrozenCGMT.Annealed.VarW
import FrozenCGMT.W2.PopSeq

open Matrix Finset RealInnerProductSpace FrozenCGMT.Gauss MeasureTheory WithLp ProbabilityTheory
open FrozenCGMT.Bridge
open FrozenCGMT.Est (Consts fro)

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxSynthPendingDepth 3

namespace FrozenCGMT.Annealed

section Congr

variable {ι κ ι' κ' K : Type*} [Fintype ι] [Fintype κ] [Fintype ι'] [Fintype κ'] [Fintype K]
  [DecidableEq ι] [DecidableEq κ] [DecidableEq ι'] [DecidableEq κ'] [DecidableEq K]
  {N N' : ℕ} {Λ Λ' : Type*} [Fintype Λ] [Fintype Λ']
  {ΞL ΞR : Type*} [TopologicalSpace ΞL] [TopologicalSpace ΞR] [MeasurableSpace ΞL] [MeasurableSpace ΞR]
  [OpensMeasurableSpace ΞL] [OpensMeasurableSpace ΞR]
  [SecondCountableTopology ΞL] [SecondCountableTopology ΞR]
  {FL : RowSide ΞL K} {FR : RowSide ΞR K} {Q : Consts ι κ} {Q' : Consts ι' κ'}

/-- Two families share the scalars and the order parameters. -/
structure SameData (F : IIDFam Q FL FR Λ N) (F' : IIDFam Q' FL FR Λ' N') : Prop where
  hQ : SameScalars Q Q'
  hL : F.C₀.QL = F'.C₀.QL
  hR : F.C₀.QR = F'.C₀.QR
  hχL : F.C₀.χ0L = F'.C₀.χ0L
  hχR : F.C₀.χ0R = F'.C₀.χ0R
  hm : F.m₀.μ = F'.m₀.μ

variable {F : IIDFam Q FL FR Λ N} {F' : IIDFam Q' FL FR Λ' N'} (h : SameData F F')
  (PL : Measure ΞL) (PR : Measure ΞR) [IsProbabilityMeasure PL] [IsProbabilityMeasure PR]
include h

lemma cZ_congr (k : ℕ) : cZ F k = cZ F' k := by simp only [cZ, t0, h.hm, h.hL, h.hR]

lemma MZ_congr (k : ℕ) : MZ PL PR F k = MZ PL PR F' k := by
  simp only [MZ, cZ_congr h, h.hQ.hα]

lemma MV_congr (aL : ΞL → ℝ) (aR : ΞR → ℝ) (k : ℕ) : MV PL PR F aL aR k = MV PL PR F' aL aR k := by
  simp only [MV, MZ_congr h, h.hQ.hα]

lemma CE_congr (i : Fin 4 × K × K) : CE PL PR F i = CE PL PR F' i := by
  have hc : cT PL PR Q FL FR = cT PL PR Q' FL FR := by simp only [cT, mS, h.hQ.hα]
  have ht : tgt F.C₀ i = tgt F'.C₀ i := by simp only [tgt, h.hL, h.hR, h.hχL, h.hχR]
  have hB : VB PL PR F = VB PL PR F' := by simp only [VB, h.hL, h.hR, h.hQ.hα]
  simp only [CE, hc, Vc_congr F.C₀ F'.C₀ h.hQ h.hL h.hR h.hm, Kbc_congr F.C₀ F'.C₀ h.hQ h.hL h.hR h.hm,
    hB, cD, ht, h.hm, h.hQ.hα, cZ_congr h]

lemma CD_congr : CD PL PR F = CD PL PR F' := by simp only [CD, CE_congr h, h.hQ.hα]

/-- **The constant of `thm:obs` does not depend on the sizes.** -/
theorem cObsA_congr : cObsA PL PR F = cObsA PL PR F' := by
  simp only [cObsA, cObs, cO1, cO2, Est.Consts.β, MZ_congr h, CD_congr h, h.hQ.hα, h.hQ.hμ, h.hQ.hc₃]

theorem KSA_congr (aL : ΞL → ℝ) (aR : ΞR → ℝ) (cζ : ℝ) (q : ℕ) :
    KSA PL PR F aL aR cζ q = KSA PL PR F' aL aR cζ q := by
  simp only [KSA, cObsA_congr h, MV_congr h]

end Congr

section CongrV

variable {ι κ ι' κ' K : Type*} [Fintype ι] [Fintype κ] [Fintype ι'] [Fintype κ'] [Fintype K]
  [DecidableEq ι] [DecidableEq κ] [DecidableEq ι'] [DecidableEq κ'] [DecidableEq K]
  {N N' : ℕ} {Λ Λ' : Type*} [Fintype Λ] [Fintype Λ']
  {EL ER : Type*} [NormedAddCommGroup EL] [NormedSpace ℝ EL] [FiniteDimensional ℝ EL] [MeasurableSpace EL]
  [BorelSpace EL] [SecondCountableTopology EL] [CompleteSpace EL]
  [NormedAddCommGroup ER] [NormedSpace ℝ ER] [FiniteDimensional ℝ ER] [MeasurableSpace ER]
  [BorelSpace ER] [SecondCountableTopology ER] [CompleteSpace ER]
  {FL : RowSide EL K} {FR : RowSide ER K} {Q : Consts ι κ} {Q' : Consts ι' κ'}

theorem KSVA_congr {F : IIDFam Q FL FR Λ N} {F' : IIDFam Q' FL FR Λ' N'} (h : SameData F F')
    (PL : Measure EL) (PR : Measure ER) [IsGaussian PL] [IsGaussian PR]
    (aL : EL → ℝ) (aR : ER → ℝ) (cζ Cξ : ℝ) (q : ℕ) :
    KSVA PL PR F aL aR cζ Cξ q = KSVA PL PR F' aL aR cζ Cξ q := by
  simp only [KSVA, KVg, KVw, G0_eq F.C₀ Q, G0_eq F'.C₀ Q', MV_congr h, h.hL, h.hR, h.hQ.hα, h.hQ.hμ]

end CongrV

/-! ### Gaussian row inputs -/

section Gauss

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E] [CompleteSpace E] (μ : Measure E) [IsGaussian μ]

/-- Functions of polynomial growth are integrable for a Gaussian measure. -/
lemma integrable_growth {f : E → ℝ} (hf : AEStronglyMeasurable f μ) {c : ℝ} {m : ℕ}
    (h : ∀ x, |f x| ≤ c * (1 + ‖x‖) ^ m) : Integrable f μ := by
  have h1 : MemLp (fun x : E => 1 + ‖x‖) (m : ENNReal) μ :=
    (memLp_const (1:ℝ)).add (IsGaussian.memLp_id μ m (by simp)).norm
  have h2 : Integrable (fun x : E => ‖1 + ‖x‖‖ ^ m) μ := h1.integrable_norm_pow'
  refine (h2.const_mul c).mono' hf (Filter.Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ 1 + ‖x‖)]
  exact h x

variable {K : Type*} [Fintype K] [DecidableEq K]

/-- `∇f(0; ξ)` grows at most linearly. -/
lemma RowC1.growth {G : RowSide E K} {C : ℝ} (h : RowC1 G C) (ξ : E) :
    ‖G.g ξ 0‖ ≤ (‖G.g 0 0‖ + C) * (1 + ‖ξ‖) := by
  have hC : 0 ≤ C := (norm_nonneg _).trans (h.hξ 0 0)
  have hd : Differentiable ℝ fun ξ => G.g ξ 0 := by
    have h1 : ContDiff ℝ 1 fun ξ => G.g ξ 0 := h.hC1.comp (contDiff_id.prodMk contDiff_const)
    exact h1.differentiable one_ne_zero
  have h2 := (convex_univ (𝕜 := ℝ) (E := E)).norm_image_sub_le_of_norm_fderiv_le
    (fun x _ => hd x) (fun x _ => h.hξ x 0) (Set.mem_univ 0) (Set.mem_univ ξ)
  rw [sub_zero] at h2
  have h3 : ‖G.g ξ 0‖ ≤ ‖G.g 0 0‖ + ‖G.g ξ 0 - G.g 0 0‖ := by
    have := norm_add_le (G.g 0 0) (G.g ξ 0 - G.g 0 0)
    rwa [add_sub_cancel] at this
  nlinarith [norm_nonneg ξ, norm_nonneg (G.g 0 0), mul_nonneg (norm_nonneg (G.g 0 0)) (norm_nonneg ξ)]

lemma int_g0sq {G : RowSide E K} {C : ℝ} (h : RowC1 G C) (k : ℕ) : Integrable (fun ξ => g0sq G ξ ^ k) μ := by
  refine integrable_growth μ ((continuous_g0sq G).pow k).aestronglyMeasurable
    (c := (‖G.g 0 0‖ + C) ^ (2 * k)) (m := 2 * k) fun ξ => ?_
  rw [abs_of_nonneg (pow_nonneg (g0sq_nonneg G ξ) k), g0sq, ← pow_mul, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (h.growth ξ) _

lemma int_normsq (k : ℕ) : Integrable (fun ξ : E => (‖ξ‖ ^ 2) ^ k) μ := by
  refine integrable_growth μ (by fun_prop) (c := 1) (m := 2 * k) fun ξ => ?_
  rw [abs_of_nonneg (by positivity), ← pow_mul, one_mul]
  exact pow_le_pow_left₀ (norm_nonneg _) (by linarith) _

/-- **All the moment conditions hold for Gaussian row inputs under (A1).** -/
theorem rowMom_gauss {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [MeasurableSpace E'] [BorelSpace E']
    [SecondCountableTopology E'] [CompleteSpace E'] (ν : Measure E') [IsGaussian ν]
    {FL : RowSide E K} {FR : RowSide E' K} {C : ℝ} (hL : RowC1 FL C) (hR : RowC1 FR C) :
    RowMom FL FR μ ν (fun ξ => ‖ξ‖ ^ 2) (fun ς => ‖ς‖ ^ 2) where
  cL := by fun_prop
  cR := by fun_prop
  posL _ := sq_nonneg _
  posR _ := sq_nonneg _
  iL := int_normsq μ
  iR := int_normsq ν
  gL := int_g0sq μ hL
  gR := int_g0sq ν hR

/-- Polynomial growth of `ζ(0; ·)` in all the row inputs. -/
lemma int_zero {ι κ E' : Type*} [Fintype ι] [Fintype κ] [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [MeasurableSpace E'] [BorelSpace E'] [SecondCountableTopology E'] [CompleteSpace E'] (ν : Measure E')
    [IsGaussian ν] {f : (ι → E) × (κ → E') → ℝ} (hf : Measurable f) {c : ℝ} {m : ℕ}
    (h : ∀ w, |f w| ≤ c * (1 + ‖w‖) ^ m) : Integrable f (PW ι κ μ ν) := by
  classical
  have := isGaussian_PW (ι := ι) (κ := κ) μ ν
  exact integrable_growth _ hf.aestronglyMeasurable h

end Gauss

/-! ### Polynomial growth in `(x, ξ)` -/

section Growth

variable {ι κ K : Type*} [Fintype ι] [Fintype κ] [Fintype K] [DecidableEq ι] [DecidableEq κ] [DecidableEq K]
  {N : ℕ} {Λ : Type*} [Fintype Λ]
  {EL ER : Type*} [NormedAddCommGroup EL] [NormedSpace ℝ EL] [FiniteDimensional ℝ EL] [MeasurableSpace EL]
  [BorelSpace EL] [SecondCountableTopology EL] [CompleteSpace EL]
  [NormedAddCommGroup ER] [NormedSpace ℝ ER] [FiniteDimensional ℝ ER] [MeasurableSpace ER]
  [BorelSpace ER] [SecondCountableTopology ER] [CompleteSpace ER]
  {FL : RowSide EL K} {FR : RowSide ER K} {Q : Consts ι κ}

/-- `‖w‖ ≤ √n (‖w‖²_{ℓ²}/n)^{1/2}` for the sup norm of the product. -/
lemma norm_w_le (Q : Consts ι κ) (w : (ι → EL) × (κ → ER)) :
    ‖w‖ ≤ Q.s * Real.sqrt (RS (fun ξ : EL => ‖ξ‖ ^ 2) (fun ς : ER => ‖ς‖ ^ 2) w) := by
  have hn := nR_pos Q
  have hs0 := Q.s_pos
  set R := RS (fun ξ : EL => ‖ξ‖ ^ 2) (fun ς : ER => ‖ς‖ ^ 2) w with hR
  have e : (Fintype.card ι : ℝ) * R = ∑ i, ‖w.1 i‖ ^ 2 + ∑ j, ‖w.2 j‖ ^ 2 := by
    rw [hR, RS]; field_simp
  have hR0 : 0 ≤ R := RS_nonneg (fun _ => sq_nonneg _) (fun _ => sq_nonneg _) w
  have hb : ∀ t : ℝ, 0 ≤ t → t ^ 2 ≤ (Fintype.card ι : ℝ) * R → t ≤ Q.s * Real.sqrt R := fun t ht h => by
    refine (pow_le_pow_iff_left₀ ht (by positivity) two_ne_zero).1 ?_
    rw [mul_pow, Q.s_sq, Real.sq_sqrt hR0]; exact h
  have a0 : 0 ≤ ∑ i, ‖w.1 i‖ ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have b0 : 0 ≤ ∑ j, ‖w.2 j‖ ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  refine max_le ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => hb _ (norm_nonneg _) ?_)
    ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun j => hb _ (norm_nonneg _) ?_)
  · have := single_le_sum (f := fun i => ‖w.1 i‖ ^ 2) (fun _ _ => sq_nonneg _) (mem_univ i)
    rw [e]; linarith
  · have := single_le_sum (f := fun j => ‖w.2 j‖ ^ 2) (fun _ _ => sq_nonneg _) (mem_univ j)
    rw [e]; linarith

/-- Functions of polynomial growth in `(x, ξ)` are integrable at `x_s`. -/
theorem int_growth_ann (F : IIDFam Q FL FR Λ N) (PL : Measure EL) (PR : Measure ER) [IsGaussian PL]
    [IsGaussian PR] (h : RowMom FL FR PL PR (fun ξ => ‖ξ‖ ^ 2) (fun ς => ‖ς‖ ^ 2))
    {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) {f : ((ι → EL) × (κ → ER)) × (Fin (N + 1) → ℝ) → ℝ}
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

end Growth

/-! ### Along the sizes, at the population fixed point -/

section Same

variable {K : Type*} [Fintype K] [DecidableEq K] [Nonempty K]
  {ΞL ΞR : Type*} [TopologicalSpace ΞL] [TopologicalSpace ΞR] [MeasurableSpace ΞL] [MeasurableSpace ΞR]
  [OpensMeasurableSpace ΞL] [OpensMeasurableSpace ΞR]
  [SecondCountableTopology ΞL] [SecondCountableTopology ΞR]
  {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  {FL : RowSide ΞL K} {FR : RowSide ΞR K} {PL : Measure ΞL} {PR : Measure ΞR}
  {Q : Consts ι κ} {a b : ℕ → Type} [∀ n, Fintype (a n)] [∀ n, Fintype (b n)] [∀ n, DecidableEq (a n)]
  [∀ n, DecidableEq (b n)] [∀ n, Nonempty (a n)] [∀ n, Nonempty (b n)]

lemma seqFam_same (S : PopSol Q FL FR PL PR) (H : PopHyp Q FL FR PL PR) (Qn : ∀ n, Consts (a n) (b n))
    (hs : ∀ n, SameScalars (Qn n) Q) (x : ΞL) (y : ΞR) (n : ℕ) :
    SameData (S.seqFam H Qn hs x y n) (S.seqFam H Qn hs x y 0) where
  hQ := ⟨(hs n).hμ.trans (hs 0).hμ.symm, (hs n).hc₃.trans (hs 0).hc₃.symm, (hs n).hc₄.trans (hs 0).hc₄.symm,
    (hs n).hπ₀.trans (hs 0).hπ₀.symm, (hs n).hφ₁.trans (hs 0).hφ₁.symm, (hs n).hφ₂.trans (hs 0).hφ₂.symm,
    (hs n).hα.trans (hs 0).hα.symm⟩
  hL := rfl
  hR := rfl
  hχL := rfl
  hχR := ((S.transfer (Qn n) (hs n)).χR_eq).trans ((S.transfer (Qn 0) (hs 0)).χR_eq).symm
  hm := (hs n).hμ.trans (hs 0).hμ.symm

end Same

section Seq

variable {K : Type*} [Fintype K] [DecidableEq K] [Nonempty K]
  {EL ER : Type*} [NormedAddCommGroup EL] [NormedSpace ℝ EL] [FiniteDimensional ℝ EL] [MeasurableSpace EL]
  [BorelSpace EL] [SecondCountableTopology EL] [CompleteSpace EL]
  [NormedAddCommGroup ER] [NormedSpace ℝ ER] [FiniteDimensional ℝ ER] [MeasurableSpace ER]
  [BorelSpace ER] [SecondCountableTopology ER] [CompleteSpace ER]
  {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  {FL : RowSide EL K} {FR : RowSide ER K} {PL : Measure EL} {PR : Measure ER} [IsGaussian PL] [IsGaussian PR]
  {Q : Consts ι κ} {a b : ℕ → Type} [∀ n, Fintype (a n)] [∀ n, Fintype (b n)] [∀ n, DecidableEq (a n)]
  [∀ n, DecidableEq (b n)] [∀ n, Nonempty (a n)] [∀ n, Nonempty (b n)]

lemma RowC1.withT {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {G : RowSide E K} {C : ℝ}
    (h : RowC1 G C) (t : _) : RowC1 (G.withT t) C := ⟨h.hC1, h.hξ⟩

/-- **`thm:obs`**, at the population fixed point and with one constant `C` for all sizes, all `s ∈ [0,1]` and all
observables. `E` is over the row inputs, `X` and `ψ`. -/
theorem PopSol.obs_paper (S : PopSol Q FL FR PL PR) (H : PopHyp Q FL FR PL PR) {Cξ : ℝ}
    (hL : RowC1 FL Cξ) (hR : RowC1 FR Cξ) (Qn : ∀ n, Consts (a n) (b n))
    (hs : ∀ n, SameScalars (Qn n) Q) (x : EL) (y : ER) :
    ∃ C : ℝ, ∀ n (o : (a n → EL) × (b n → ER) → Frozen.Obs (EuclideanSpace ℝ ((a n ⊕ b n) × K))), MeasObs o →
      ∀ M₁ M₂ : ℝ, 0 ≤ M₁ → 0 ≤ M₂ →
      (∃ (c : ℝ) (m : ℕ), 0 ≤ c ∧ ∀ w z, |(o w).Φ z| ≤ c * (1 + ‖z‖ + ‖w‖) ^ m ∧
        ‖(o w).gΦ z‖ ≤ c * (1 + ‖z‖ + ‖w‖) ^ m ∧ ‖fderiv ℝ (o w).gΦ z‖ ≤ c * (1 + ‖z‖ + ‖w‖) ^ m) →
      (∀ s ∈ Set.Ioo (0:ℝ) 1, ∫ p, ‖(o p.1).gΦ (((S.seqFam H Qn hs x y n).m p.1).X (Frozen.Core.thS s p.2))‖ ^ 4
        ∂(PA (a n) (b n) PL PR _) ≤ M₁ ^ 4) →
      (∀ s ∈ Set.Ioo (0:ℝ) 1, ∫ p, ‖fderiv ℝ (o p.1).gΦ
        (((S.seqFam H Qn hs x y n).m p.1).X (Frozen.Core.thS s p.2))‖ ^ 2 ∂(PA (a n) (b n) PL PR _) ≤ M₂ ^ 2) →
      ∀ s ∈ Set.Icc (0:ℝ) 1,
        |∫ p, (o p.1).Φ (((S.seqFam H Qn hs x y n).m p.1).X (Frozen.Core.thS s p.2)) ∂(PA (a n) (b n) PL PR _) -
          ∫ p, (o p.1).Φ (((S.seqFam H Qn hs x y n).m p.1).X (Frozen.Core.thS 0 p.2))
            ∂(PA (a n) (b n) PL PR _)| ≤
          C * (M₁ + Real.sqrt (Fintype.card (a n)) * M₂) := by
  have hm := rowMom_gauss PL PR (hL.withT S.tL) (hR.withT S.tR)
  refine ⟨cObsA PL PR (S.seqFam H Qn hs x y 0), fun n o ho M₁ M₂ h1 h2 ⟨c, m, hc, hg⟩ h4 h2' s hs' => ?_⟩
  rw [← cObsA_congr (seqFam_same S H Qn hs x y n) PL PR]
  set F := S.seqFam H Qn hs x y n with hF
  have sec : ∀ t : ℝ, Measurable fun p : ((a n → EL) × (b n → ER)) × (Fin (NC (a n) (b n) K + 1) → ℝ) =>
    (t, p) := fun t => measurable_prodMk_left
  have iΦ := fun t (ht : t ∈ Set.Icc (0:ℝ) 1) => int_growth_ann F PL PR hm ht
    (f := fun p => (o p.1).Φ ((F.m p.1).X (Frozen.Core.thS t p.2))) ((meas_ΦJ ho F).comp (sec t)) hc
    (m := m) fun p => (hg p.1 _).1
  have i4 := fun t (ht : t ∈ Set.Ioo (0:ℝ) 1) => int_growth_ann F PL PR hm (Set.Ioo_subset_Icc_self ht)
    (f := fun p => ‖(o p.1).gΦ ((F.m p.1).X (Frozen.Core.thS t p.2))‖ ^ 4) (((meas_gg ho F).comp (sec t)).pow_const 4) (pow_nonneg hc 4) (m := m * 4) fun p => by
      rw [abs_of_nonneg (pow_nonneg (norm_nonneg _) 4), pow_mul, ← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (hg p.1 _).2.1 4
  have i2 := fun t (ht : t ∈ Set.Ioo (0:ℝ) 1) => int_growth_ann F PL PR hm (Set.Ioo_subset_Icc_self ht)
    (f := fun p => ‖fderiv ℝ (o p.1).gΦ ((F.m p.1).X (Frozen.Core.thS t p.2))‖ ^ 2) (((meas_hh ho F).comp (sec t)).pow_const 2) (pow_nonneg hc 2) (m := m * 2) fun p => by
      rw [abs_of_nonneg (pow_nonneg (norm_nonneg _) 2), pow_mul, ← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (hg p.1 _).2.2 2
  exact obs_ann PL PR F ((S.transfer (Qn n) (hs n)).popFP (H.transfer (hs n)) _ _)
    hm.g4L hm.g4R ho h1 h2 iΦ i4 h4 i2 h2' hs'

/-- **`cor:obs-smooth`**, at the population fixed point, for Gaussian row inputs: given `C_ζ` and `q`, one constant
`C` serves all sizes, all `s ∈ [0,1]` and all observables. With `V = 1 + ‖x‖/√n + ‖ξ‖/√n`, the hypotheses are the
paper's: `‖∇ζ‖ ≤ C_ζ n^{-1/2}V^q`, `‖∇²ζ‖ ≤ C_ζ n⁻¹V^q`, and `ζ(0; ·)` of polynomial growth. With them
(i) `|E ζ(x_s) − E ζ(x_0)| ≤ C/√n`. With the gradient bound in the row inputs also
(ii) `Var ζ(x_s) ≤ C/n` and (iii) `P(|ζ(x_s) − E ζ(x_0)| ≥ (C + t)/√n) ≤ C/t²`. -/
theorem PopSol.obs_smooth_paper (S : PopSol Q FL FR PL PR) (H : PopHyp Q FL FR PL PR) {Cξ : ℝ}
    (hL : RowC1 FL Cξ) (hR : RowC1 FR Cξ) (Qn : ∀ n, Consts (a n) (b n))
    (hs : ∀ n, SameScalars (Qn n) Q) (x : EL) (y : ER) {cζ : ℝ} (hcζ : 0 ≤ cζ) (q : ℕ) :
    ∃ C : ℝ, ∀ n (o : (a n → EL) × (b n → ER) → Frozen.Obs (EuclideanSpace ℝ ((a n ⊕ b n) × K))), MeasObs o →
      ObsNormA o (Qn n) (fun ξ => ‖ξ‖ ^ 2) (fun ς => ‖ς‖ ^ 2) cζ q →
      (∃ (c : ℝ) (m : ℕ), ∀ w, |(o w).Φ 0| ≤ c * (1 + ‖w‖) ^ m) →
      ∀ s ∈ Set.Icc (0:ℝ) 1,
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
                ∂(PA (a n) (b n) PL PR _)|} ≤ ENNReal.ofReal (C / t ^ 2)) := by
  have hL' := hL.withT S.tL
  have hR' := hR.withT S.tR
  have hm := rowMom_gauss PL PR hL' hR'
  set A := KSA PL PR (S.seqFam H Qn hs x y 0) (fun ξ => ‖ξ‖ ^ 2) (fun ς => ‖ς‖ ^ 2) cζ q
  set B := KSVA PL PR (S.seqFam H Qn hs x y 0) (fun ξ => ‖ξ‖ ^ 2) (fun ς => ‖ς‖ ^ 2) cζ Cξ q
  refine ⟨max A B, fun n o ho hN ⟨c, m, h0⟩ s hs' => ?_⟩
  have hn := nR_pos (Qn n)
  have hsn := (Qn n).s_pos
  have eA := KSA_congr (seqFam_same S H Qn hs x y n) PL PR (fun ξ => ‖ξ‖ ^ 2) (fun ς => ‖ς‖ ^ 2) cζ q
  have eB := KSVA_congr (seqFam_same S H Qn hs x y n) PL PR (fun ξ => ‖ξ‖ ^ 2) (fun ς => ‖ς‖ ^ 2) cζ Cξ q
  have mz : Measurable fun w : (a n → EL) × (b n → ER) => (o w).Φ 0 :=
    ho.mΦ.comp (measurable_id.prodMk measurable_const)
  have hi := int_zero PL PR mz h0
  have fp := (S.transfer (Qn n) (hs n)).popFP (H.transfer (hs n)) (fun _ : a n => x) (fun _ : b n => y)
  refine ⟨?_, fun hW => ?_⟩
  · have h := obs_smooth_ann PL PR (S.seqFam H Qn hs x y n) fp hm ho hcζ hN hi hs'
    rw [eA] at h
    exact h.trans (div_le_div_of_nonneg_right (le_max_left _ _) hsn.le)
  · obtain ⟨h1, h2⟩ := obs_smooth_var_ann PL PR (S.seqFam H Qn hs x y n) hL' hR' hm ho hcζ hN hW hi hs'
    rw [eB] at h2
    refine ⟨h1, h2.trans (div_le_div_of_nonneg_right (le_max_right _ _) hn.le), fun t ht => ?_⟩
    have h3 := obs_smooth_prob PL PR (S.seqFam H Qn hs x y n) fp hL' hR' hm ho hcζ hN hW hi hs' ht
    rw [eA, eB] at h3
    refine (measure_mono fun p hp => ?_).trans (h3.trans (ENNReal.ofReal_le_ofReal
      (div_le_div_of_nonneg_right (le_max_right _ _) (by positivity))))
    have hp' : (max A B + t) / Real.sqrt (Fintype.card (a n)) ≤ _ := hp
    refine le_trans ?_ hp'
    exact div_le_div_of_nonneg_right (add_le_add (le_max_left _ _) le_rfl) hsn.le

end Seq

end FrozenCGMT.Annealed
