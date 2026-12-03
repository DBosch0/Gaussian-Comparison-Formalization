/-
Paper I, Section 9 (`sec:gordon`), preparation for `prop:gordon`:
smoothness of `Γ ↦ Γ^{1/2}` and `(Γ, M) ↦ Sylv(Γ^{1/2}, sym M)` on positive-definite symmetric
matrices, local smooth dependence of strongly monotone saddle points, and the `θ`-row problems
`ω^L_θ, ω^R_θ` on a closed neighbourhood `B̄(θ*, r₀)` of the population collective point `θ*`.

Main results:
* `contDiffAt_matSqrtSym`: `Γ ↦ Γ^{1/2}` is `C^∞` at every `Γ ≻ 0` in `SymMat K`.
* `contDiffAt_sylvSym`: `(A, E) ↦ Sylv(A, E)` is `C^∞` at every `A ≻ 0` in `SymMat K`.
* `contDiffAt_tildeSL_s`, `contDiffAt_tildeSR_s`: `θ ↦ S̃_L(θ), S̃_R(θ)` are `C^∞` where `Γ_L, Γ_R ≻ 0`.
* `saddle_contDiffOn`: local implicit function theorem for `μ'`-strongly monotone maps on an open set.
* `exists_gordon_ball`: around `θ* = (Q_L, Q_R, E[g ρ*ᵀ], E[h ℓ*ᵀ])` (with `Q_L, Q_R ≻ 0`), there is
  `r₀ > 0` such that on `ball θ* (2 r₀)` every `θ` has `Γ_L, Γ_R ≻ 0` and `‖2 S̃_{L,R}(θ) - t_{L,R}‖ ≤ μ/2`,
  so the `θ`-row problems are `μ/2`-strongly monotone with unique `C^3` solutions `ℓ(ξ, h; θ), ρ(ς, g; θ)`.
* `rowSolL_at_star`, `rowSolR_at_star`: identification with the `s = 0` decoupled row problems at `θ*`.
-/
import FrozenCGMT.Gaussian.GordonAux
import FrozenCGMT.General.BasicGaps
import FrozenCGMT.SaddleSmooth

open Matrix Finset Filter Topology Metric MeasureTheory ProbabilityTheory RealInnerProductSpace
open scoped MatrixOrder

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxSynthPendingDepth 3

namespace FrozenCGMT.Gauss

/-! ### Part 1: `C^∞` regularity of `matSqrtSym`, `Sylv`, and `S̃_L, S̃_R` -/

section SmoothOps

variable {K : Type*} [Fintype K] [DecidableEq K]

/-- The open set of positive-definite symmetric `K × K` matrices. -/
def posDefSymSet (K : Type*) [Fintype K] [DecidableEq K] : Set (SymMat K) :=
  { M | (Matrix.of M.1).PosDef }

lemma isOpen_posDefSymSet : IsOpen (posDefSymSet K) := isOpen_posDef_sym

/-- The collective parameter space `Sym_k × Sym_k × ℝ^{k×k} × ℝ^{k×k}` as a real normed space. -/
abbrev ColSpace (K : Type*) [Fintype K] [DecidableEq K] :=
  SymMat K × SymMat K × (K → K → ℝ) × (K → K → ℝ)

/-- Convert a point of `ColSpace K` to `Collective K`. -/
def ColSpace.toCol (θ : ColSpace K) : Collective K :=
  ⟨Matrix.of θ.1.1, Matrix.of θ.2.1.1, Matrix.of θ.2.2.1, Matrix.of θ.2.2.2⟩

/-- Symmetric Jordan product `(A, Y) ↦ A Y + Y A` as a continuous bilinear map on `SymMat K`. -/
private noncomputable def jordanSymCLM (K : Type*) [Fintype K] [DecidableEq K] :
    SymMat K →L[ℝ] SymMat K →L[ℝ] SymMat K :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℝ
      (fun X Y : SymMat K =>
        ⟨Matrix.of.symm (Matrix.of X.1 * Matrix.of Y.1 + Matrix.of Y.1 * Matrix.of X.1), by
          show (Matrix.of (Matrix.of.symm (Matrix.of X.1 * Matrix.of Y.1 + Matrix.of Y.1 * Matrix.of X.1)))ᵀ = _
          rw [Equiv.apply_symm_apply]
          have hX : (Matrix.of X.1)ᵀ = Matrix.of X.1 := X.2
          have hY : (Matrix.of Y.1)ᵀ = Matrix.of Y.1 := Y.2
          rw [transpose_add, transpose_mul, transpose_mul, hX, hY, add_comm]⟩)
      (fun X₁ X₂ Y => by
        apply Subtype.ext
        change (Matrix.of X₁.1 + Matrix.of X₂.1) * Matrix.of Y.1 +
            Matrix.of Y.1 * (Matrix.of X₁.1 + Matrix.of X₂.1) =
          (Matrix.of X₁.1 * Matrix.of Y.1 + Matrix.of Y.1 * Matrix.of X₁.1) +
          (Matrix.of X₂.1 * Matrix.of Y.1 + Matrix.of Y.1 * Matrix.of X₂.1)
        rw [Matrix.add_mul, Matrix.mul_add]; abel)
      (fun c X Y => by
        apply Subtype.ext
        change (c • Matrix.of X.1) * Matrix.of Y.1 + Matrix.of Y.1 * (c • Matrix.of X.1) =
          c • (Matrix.of X.1 * Matrix.of Y.1 + Matrix.of Y.1 * Matrix.of X.1)
        rw [Matrix.smul_mul, Matrix.mul_smul, smul_add])
      (fun X Y₁ Y₂ => by
        apply Subtype.ext
        change Matrix.of X.1 * (Matrix.of Y₁.1 + Matrix.of Y₂.1) +
            (Matrix.of Y₁.1 + Matrix.of Y₂.1) * Matrix.of X.1 =
          (Matrix.of X.1 * Matrix.of Y₁.1 + Matrix.of Y₁.1 * Matrix.of X.1) +
          (Matrix.of X.1 * Matrix.of Y₂.1 + Matrix.of Y₂.1 * Matrix.of X.1)
        rw [Matrix.mul_add, Matrix.add_mul]; abel)
      (fun c X Y => by
        apply Subtype.ext
        change Matrix.of X.1 * (c • Matrix.of Y.1) + (c • Matrix.of Y.1) * Matrix.of X.1 =
          c • (Matrix.of X.1 * Matrix.of Y.1 + Matrix.of Y.1 * Matrix.of X.1)
        rw [Matrix.mul_smul, Matrix.smul_mul, smul_add]))
    (2 * (Fintype.card K : ℝ))
    (fun X Y => by
      show ‖Matrix.of.symm (Matrix.of X.1 * Matrix.of Y.1 + Matrix.of Y.1 * Matrix.of X.1)‖ ≤
        2 * (Fintype.card K : ℝ) * ‖X‖ * ‖Y‖
      rw [pi_norm_le_iff_of_nonneg (by positivity)]
      intro i
      rw [pi_norm_le_iff_of_nonneg (by positivity)]
      intro j
      have hmul : ∀ (A B : SymMat K), |(Matrix.of A.1 * Matrix.of B.1) i j| ≤
          (Fintype.card K : ℝ) * ‖A‖ * ‖B‖ := fun A B => by
        calc |(Matrix.of A.1 * Matrix.of B.1) i j|
            = |∑ k, A.1 i k * B.1 k j| := by simp [Matrix.mul_apply]
          _ ≤ ∑ k, |A.1 i k * B.1 k j| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _k : K, ‖A‖ * ‖B‖ := Finset.sum_le_sum fun k _ => by
              rw [abs_mul]
              have hA : |A.1 i k| ≤ ‖A‖ :=
                (norm_le_pi_norm (A.1 i) k).trans (norm_le_pi_norm A.1 i)
              have hB : |B.1 k j| ≤ ‖B‖ :=
                (norm_le_pi_norm (B.1 k) j).trans (norm_le_pi_norm B.1 k)
              exact mul_le_mul hA hB (abs_nonneg _) (norm_nonneg _)
          _ = (Fintype.card K : ℝ) * ‖A‖ * ‖B‖ := by simp [mul_assoc]
      change |(Matrix.of X.1 * Matrix.of Y.1) i j + (Matrix.of Y.1 * Matrix.of X.1) i j| ≤ _
      calc |(Matrix.of X.1 * Matrix.of Y.1) i j + (Matrix.of Y.1 * Matrix.of X.1) i j|
          ≤ |(Matrix.of X.1 * Matrix.of Y.1) i j| + |(Matrix.of Y.1 * Matrix.of X.1) i j| :=
            abs_add_le _ _
        _ ≤ (Fintype.card K : ℝ) * ‖X‖ * ‖Y‖ + (Fintype.card K : ℝ) * ‖Y‖ * ‖X‖ :=
            add_le_add (hmul X Y) (hmul Y X)
        _ = 2 * (Fintype.card K : ℝ) * ‖X‖ * ‖Y‖ := by ring)

lemma contDiff_sqSym : ContDiff ℝ (⊤ : WithTop ℕ∞) (sqSym (K := K)) := by
  have heq : (sqSym (K := K)) = fun X => (1 / 2 : ℝ) • jordanSymCLM K X X := by
    ext X i j
    simp [sqSym, jordanSymCLM]
    ring
  rw [heq]
  exact (((jordanSymCLM K).isBoundedBilinearMap.contDiff).comp
    (contDiff_id.prodMk contDiff_id)).const_smul (1 / 2 : ℝ)

private noncomputable def sqResF (K : Type*) [Fintype K] [DecidableEq K]
    (q : SymMat K × SymMat K) : SymMat K :=
  sqSym q.2 - q.1

private lemma contDiff_sqResF : ContDiff ℝ (⊤ : WithTop ℕ∞) (sqResF K) :=
  ((contDiff_sqSym (K := K)).comp contDiff_snd).sub contDiff_fst

/-- `Γ ↦ Γ^{1/2}` is `C^∞` at every positive-definite symmetric matrix `Γ ≻ 0`. -/
theorem contDiffAt_matSqrtSym {Γ : SymMat K} (hΓ : (Matrix.of Γ.1).PosDef) :
    ContDiffAt ℝ (⊤ : WithTop ℕ∞) matSqrtSym Γ := by
  set A : SymMat K := matSqrtSym Γ
  have hA : (Matrix.of A.1).PosDef := posDef_sqrt hΓ
  have hsqA : sqSym A = Γ := by
    apply Subtype.ext
    change Matrix.of.symm (CFC.sqrt (Matrix.of Γ.1) * CFC.sqrt (Matrix.of Γ.1)) = Γ.1
    rw [CFC.sqrt_mul_sqrt_self (Matrix.of Γ.1) hΓ.posSemidef.nonneg]; rfl
  have hFA : sqResF K (Γ, A) = 0 := by simp [sqResF, hsqA]
  have hFderiv : HasFDerivAt (fun X => sqResF K (Γ, X))
      (sylvSymEquiv (Matrix.of A.1) hA : SymMat K →L[ℝ] SymMat K) A :=
    (hasStrictFDerivAt_sqSym A hA).hasFDerivAt.sub_const Γ
  have hinv : (fderiv ℝ (sqResF K) (Γ, A) ∘L
      ContinuousLinearMap.inr ℝ (SymMat K) (SymMat K)).IsInvertible := by
    have hslice : fderiv ℝ (sqResF K) (Γ, A) ∘L
        ContinuousLinearMap.inr ℝ (SymMat K) (SymMat K) =
        (sylvSymEquiv (Matrix.of A.1) hA : SymMat K →L[ℝ] SymMat K) :=
      (((contDiff_sqResF (K := K)).differentiable (by simp) (Γ, A)).hasFDerivAt.comp A
        (hasFDerivAt_prodMk_right Γ A)).unique hFderiv
    rw [hslice]
    exact ⟨sylvSymEquiv (Matrix.of A.1) hA, rfl⟩
  have hcd : ContDiffAt ℝ (⊤ : WithTop ℕ∞) (sqResF K) (Γ, A) := contDiff_sqResF.contDiffAt
  let g := hcd.implicitFunction (by simp) hinv
  have hg_cd : ContDiffAt ℝ (⊤ : WithTop ℕ∞) g Γ := hcd.contDiffAt_implicitFunction (by simp) hinv
  have hg_val : g Γ = A := by
    have hev := hcd.eventually_apply_eq_iff_implicitFunction (by simp) hinv
    exact hev.self_of_nhds.mp rfl
  have hg_cont : ContinuousAt g Γ := hg_cd.continuousAt
  have hg_right : ∀ᶠ M in 𝓝 Γ, sqSym (g M) = M := by
    have hev := hcd.eventually_apply_eq_iff_implicitFunction (by simp) hinv
    have ht : Tendsto (fun M => (M, g M)) (𝓝 Γ) (𝓝 (Γ, A)) := by
      rw [← hg_val]; exact continuous_id.continuousAt.prodMk hg_cont
    filter_upwards [ht.eventually hev] with M hM
    exact sub_eq_zero.1 ((hM.2 rfl).trans hFA)
  have hg_pd : ∀ᶠ M in 𝓝 Γ, (Matrix.of (g M).1).PosDef := by
    have hopen : posDefSymSet K ∈ 𝓝 A := isOpen_posDefSymSet.mem_nhds hA
    rw [← hg_val] at hopen
    exact hg_cont.preimage_mem_nhds hopen
  have heq : g =ᶠ[𝓝 Γ] matSqrtSym := by
    filter_upwards [hg_right, hg_pd] with M hMsq hMpd
    apply Subtype.ext
    have hsq' : Matrix.of (g M).1 * Matrix.of (g M).1 = Matrix.of M.1 :=
      congrArg (fun X : SymMat K => Matrix.of X.1) hMsq
    have hMnn : (0 : Matrix K K ℝ) ≤ Matrix.of M.1 := by
      rw [← hsq']
      have hgt : (Matrix.of (g M).1)ᵀ = Matrix.of (g M).1 := (g M).2
      have : (Matrix.of (g M).1)ᴴ * Matrix.of (g M).1 = Matrix.of (g M).1 * Matrix.of (g M).1 := by
        simp [Matrix.conjTranspose_eq_transpose_of_trivial, hgt]
      rw [← this]
      exact (posSemidef_conjTranspose_mul_self (Matrix.of (g M).1)).nonneg
    have hgnn : (0 : Matrix K K ℝ) ≤ Matrix.of (g M).1 := hMpd.posSemidef.nonneg
    exact congrArg Matrix.of.symm
      (((CFC.sqrt_eq_iff (Matrix.of M.1) (Matrix.of (g M).1) hMnn hgnn).2 hsq').symm)
  exact hg_cd.congr_of_eventuallyEq heq.symm

/-- Total Sylvester map on `SymMat K × SymMat K → SymMat K` (equals `Sylv(A, E)` when `A ≻ 0`, `0` otherwise). -/
noncomputable def sylvSym (p : SymMat K × SymMat K) : SymMat K := by
  classical
  exact if hA : (Matrix.of p.1.1).PosDef then
    ⟨Matrix.of.symm (Sylv (Matrix.of p.1.1) (Matrix.of p.2.1) hA),
      transpose_sylv hA p.2.2⟩
  else 0

lemma sylvSym_eq {A E : SymMat K} (hA : (Matrix.of A.1).PosDef) :
    Matrix.of (sylvSym (A, E)).1 = Sylv (Matrix.of A.1) (Matrix.of E.1) hA := by
  classical
  simp [sylvSym, hA]
  rfl

private noncomputable def sylvResF (K : Type*) [Fintype K] [DecidableEq K]
    (q : (SymMat K × SymMat K) × SymMat K) : SymMat K :=
  jordanSymCLM K q.1.1 q.2 - q.1.2

private lemma contDiff_sylvResF : ContDiff ℝ (⊤ : WithTop ℕ∞) (sylvResF K) :=
  (((jordanSymCLM K).isBoundedBilinearMap.contDiff).comp
    ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd)).sub
    (contDiff_snd.comp contDiff_fst)

/-- `(A, E) ↦ Sylv(A, E)` is `C^∞` at every `(A₀, E₀)` with `A₀ ≻ 0`. -/
theorem contDiffAt_sylvSym {p₀ : SymMat K × SymMat K} (hA₀ : (Matrix.of p₀.1.1).PosDef) :
    ContDiffAt ℝ (⊤ : WithTop ℕ∞) sylvSym p₀ := by
  set Y₀ : SymMat K := sylvSym p₀
  have hFY₀ : sylvResF K (p₀, Y₀) = 0 := by
    apply Subtype.ext
    change Matrix.of p₀.1.1 * Matrix.of Y₀.1 + Matrix.of Y₀.1 * Matrix.of p₀.1.1 - Matrix.of p₀.2.1 = 0
    rw [sylvSym_eq hA₀, sylvester_spec, sub_self]
  have hFderiv : HasFDerivAt (fun Y => sylvResF K (p₀, Y))
      (sylvSymEquiv (Matrix.of p₀.1.1) hA₀ : SymMat K →L[ℝ] SymMat K) Y₀ := by
    have h1 : (fun Y => sylvResF K (p₀, Y)) = fun Y =>
        (sylvSymEquiv (Matrix.of p₀.1.1) hA₀ : SymMat K →L[ℝ] SymMat K) Y - p₀.2 := by
      ext Y i j; rfl
    rw [h1]
    exact (sylvSymEquiv (Matrix.of p₀.1.1) hA₀ : SymMat K →L[ℝ] SymMat K).hasFDerivAt.sub_const p₀.2
  have hinv : (fderiv ℝ (sylvResF K) (p₀, Y₀) ∘L
      ContinuousLinearMap.inr ℝ (SymMat K × SymMat K) (SymMat K)).IsInvertible := by
    have hslice : fderiv ℝ (sylvResF K) (p₀, Y₀) ∘L
        ContinuousLinearMap.inr ℝ (SymMat K × SymMat K) (SymMat K) =
        (sylvSymEquiv (Matrix.of p₀.1.1) hA₀ : SymMat K →L[ℝ] SymMat K) :=
      (((contDiff_sylvResF (K := K)).differentiable (by simp) (p₀, Y₀)).hasFDerivAt.comp Y₀
        (hasFDerivAt_prodMk_right p₀ Y₀)).unique hFderiv
    rw [hslice]
    exact ⟨sylvSymEquiv (Matrix.of p₀.1.1) hA₀, rfl⟩
  have hcd : ContDiffAt ℝ (⊤ : WithTop ℕ∞) (sylvResF K) (p₀, Y₀) := contDiff_sylvResF.contDiffAt
  let ψ := hcd.implicitFunction (by simp) hinv
  have hψ_cd : ContDiffAt ℝ (⊤ : WithTop ℕ∞) ψ p₀ := hcd.contDiffAt_implicitFunction (by simp) hinv
  have hψ_val : ψ p₀ = Y₀ := by
    have hev := hcd.eventually_apply_eq_iff_implicitFunction (by simp) hinv
    exact hev.self_of_nhds.mp rfl
  have hψ_cont : ContinuousAt ψ p₀ := hψ_cd.continuousAt
  have hev_F : ∀ᶠ p in 𝓝 p₀, sylvResF K (p, ψ p) = 0 := by
    have hev := hcd.eventually_apply_eq_iff_implicitFunction (by simp) hinv
    have ht : Tendsto (fun p => (p, ψ p)) (𝓝 p₀) (𝓝 (p₀, Y₀)) := by
      rw [← hψ_val]; exact (continuous_id.continuousAt.prodMk hψ_cont)
    filter_upwards [ht.eventually hev] with p hp
    rw [hp.2 rfl, hFY₀]
  have hev_pd : ∀ᶠ p in 𝓝 p₀, (Matrix.of p.1.1).PosDef := by
    have hopen : posDefSymSet K ∈ 𝓝 p₀.1 := isOpen_posDefSymSet.mem_nhds hA₀
    exact continuous_fst.continuousAt.preimage_mem_nhds hopen
  have heq : ψ =ᶠ[𝓝 p₀] sylvSym := by
    filter_upwards [hev_F, hev_pd] with p hFp hPpd
    apply Subtype.ext
    have h1 : Matrix.of p.1.1 * Matrix.of (ψ p).1 + Matrix.of (ψ p).1 * Matrix.of p.1.1 =
        Matrix.of p.2.1 :=
      sub_eq_zero.1 (congrArg (fun X : SymMat K => Matrix.of X.1) hFp)
    have h2 : Matrix.of (sylvSym p).1 = Sylv (Matrix.of p.1.1) (Matrix.of p.2.1) hPpd :=
      sylvSym_eq hPpd
    exact congrArg Matrix.of.symm
      ((sylvester_unique hPpd h1 (sylvester_spec hPpd _)).trans h2.symm)
  exact hψ_cd.congr_of_eventuallyEq heq.symm

/-- Symmetrisation `M ↦ ½(M + Mᵀ)` as a continuous linear map `(K → K → ℝ) →L[ℝ] SymMat K`. -/
noncomputable def symMatCLM : (K → K → ℝ) →L[ℝ] SymMat K :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M => ⟨Matrix.of.symm (symMat (Matrix.of M)), by
        ext i j
        show (1 / 2 : ℝ) * (M j i + M i j) = (1 / 2 : ℝ) * (M i j + M j i)
        ring⟩
      map_add' := fun M₁ M₂ => by
        apply Subtype.ext
        ext i j
        change (1 / 2 : ℝ) * ((M₁ i j + M₂ i j) + (M₁ j i + M₂ j i)) =
          (1 / 2 : ℝ) * (M₁ i j + M₁ j i) + (1 / 2 : ℝ) * (M₂ i j + M₂ j i)
        ring
      map_smul' := fun c M => by
        apply Subtype.ext
        ext i j
        change (1 / 2 : ℝ) * (c * M i j + c * M j i) =
          c * ((1 / 2 : ℝ) * (M i j + M j i))
        ring }

/-- `S̃_L(θ) = α^{-1/2} Sylv(Γ_L^{1/2}, sym M_g)` as a total map `ColSpace K → SymMat K`. -/
noncomputable def tildeSL_s (α : ℝ) (θ : ColSpace K) : SymMat K :=
  (Real.sqrt α)⁻¹ • sylvSym (matSqrtSym θ.1, symMatCLM θ.2.2.1)

/-- `S̃_R(θ) = α Sylv(Γ_R^{1/2}, sym M_h)` as a total map `ColSpace K → SymMat K`. -/
noncomputable def tildeSR_s (α : ℝ) (θ : ColSpace K) : SymMat K :=
  α • sylvSym (matSqrtSym θ.2.1, symMatCLM θ.2.2.2)

lemma tildeSL_s_eq {α : ℝ} {θ : ColSpace K} (hL : (Matrix.of θ.1.1).PosDef) :
    Matrix.of (tildeSL_s α θ).1 = tildeSL α θ.toCol hL := by
  have hA : (Matrix.of (matSqrtSym θ.1).1).PosDef := posDef_sqrt hL
  change (Real.sqrt α)⁻¹ • Matrix.of (sylvSym (matSqrtSym θ.1, symMatCLM θ.2.2.1)).1 =
    (Real.sqrt α)⁻¹ • Sylv (CFC.sqrt (Matrix.of θ.1.1)) (symMat (Matrix.of θ.2.2.1)) (posDef_sqrt hL)
  rw [sylvSym_eq hA]
  rfl

lemma tildeSR_s_eq {α : ℝ} {θ : ColSpace K} (hR : (Matrix.of θ.2.1.1).PosDef) :
    Matrix.of (tildeSR_s α θ).1 = tildeSR α θ.toCol hR := by
  have hB : (Matrix.of (matSqrtSym θ.2.1).1).PosDef := posDef_sqrt hR
  change α • Matrix.of (sylvSym (matSqrtSym θ.2.1, symMatCLM θ.2.2.2)).1 =
    α • Sylv (CFC.sqrt (Matrix.of θ.2.1.1)) (symMat (Matrix.of θ.2.2.2)) (posDef_sqrt hR)
  rw [sylvSym_eq hB]
  rfl

theorem contDiffAt_tildeSL_s (α : ℝ) {θ : ColSpace K} (hL : (Matrix.of θ.1.1).PosDef) :
    ContDiffAt ℝ (⊤ : WithTop ℕ∞) (tildeSL_s α) θ := by
  have h1 : ContDiffAt ℝ (⊤ : WithTop ℕ∞) (fun θ : ColSpace K => matSqrtSym θ.1) θ :=
    (contDiffAt_matSqrtSym hL).comp θ contDiffAt_fst
  have h2 : ContDiffAt ℝ (⊤ : WithTop ℕ∞) (fun θ : ColSpace K => symMatCLM θ.2.2.1) θ :=
    ((symMatCLM (K := K)).contDiff.comp (contDiff_fst.comp (contDiff_snd.comp contDiff_snd))).contDiffAt
  have h3 : ContDiffAt ℝ (⊤ : WithTop ℕ∞) sylvSym (matSqrtSym θ.1, symMatCLM θ.2.2.1) :=
    contDiffAt_sylvSym (posDef_sqrt hL)
  exact (h3.comp θ (h1.prodMk h2)).const_smul (Real.sqrt α)⁻¹

theorem contDiffAt_tildeSR_s (α : ℝ) {θ : ColSpace K} (hR : (Matrix.of θ.2.1.1).PosDef) :
    ContDiffAt ℝ (⊤ : WithTop ℕ∞) (tildeSR_s α) θ := by
  have h1 : ContDiffAt ℝ (⊤ : WithTop ℕ∞) (fun θ : ColSpace K => matSqrtSym θ.2.1) θ :=
    (contDiffAt_matSqrtSym hR).comp θ (contDiff_fst.comp contDiff_snd).contDiffAt
  have h2 : ContDiffAt ℝ (⊤ : WithTop ℕ∞) (fun θ : ColSpace K => symMatCLM θ.2.2.2) θ :=
    ((symMatCLM (K := K)).contDiff.comp (contDiff_snd.comp (contDiff_snd.comp contDiff_snd))).contDiffAt
  have h3 : ContDiffAt ℝ (⊤ : WithTop ℕ∞) sylvSym (matSqrtSym θ.2.1, symMatCLM θ.2.2.2) :=
    contDiffAt_sylvSym (posDef_sqrt hR)
  exact (h3.comp θ (h1.prodMk h2)).const_smul α

end SmoothOps

/-! ### Part 2: Local `saddle_contDiff` on an open parameter set -/

section LocalSaddle

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Local version of `saddle_contDiff`: if `G : P × E → E` is `C^n` (`n ≠ 0`) on `U ×ˢ univ`
for an open set `U ⊆ P` and `⟪∂_x G(θ, z) w, w⟫ ≥ μ' ‖w‖²` for `θ ∈ U`, then any family of
zeros `x : P → E` on `U` is `C^n` at every `θ ∈ U`, with `Dx(θ) = -(∂_x G)⁻¹ ∘ ∂_θ G`. -/
theorem saddle_contDiffOn {U : Set P} (hU : IsOpen U) {μ' : ℝ} (hμ : 0 < μ')
    {G : P × E → E} {n : WithTop ℕ∞} (hG : ContDiffOn ℝ n G (U ×ˢ Set.univ)) (hn : n ≠ 0)
    (hpos : ∀ θ ∈ U, ∀ z w, μ' * ‖w‖ ^ 2 ≤ ⟪pdx G θ z w, w⟫)
    {x : P → E} (hx : ∀ θ ∈ U, G (θ, x θ) = 0) :
    (∀ θ ∈ U, ContDiffAt ℝ n x θ) ∧
      ∀ θ ∈ U, HasFDerivAt x (-(pdx G θ (x θ)).inverse ∘L pdθ G θ (x θ)) θ := by
  have hG_at : ∀ θ ∈ U, ∀ z, ContDiffAt ℝ n G (θ, z) := fun θ hθ z =>
    hG.contDiffAt ((hU.prod isOpen_univ).mem_nhds ⟨hθ, trivial⟩)
  have hG_diff : ∀ θ ∈ U, ∀ z, DifferentiableAt ℝ G (θ, z) := fun θ hθ z =>
    (hG_at θ hθ z).differentiableAt hn
  have hslice : ∀ θ ∈ U, ∀ z, HasFDerivAt (fun z => G (θ, z)) (pdx G θ z) z := fun θ hθ z =>
    (hG_diff θ hθ z).hasFDerivAt.comp z (hasFDerivAt_prodMk_right θ z)
  have hmono : ∀ θ ∈ U, StronglyMonotone μ' (fun z => G (θ, z)) := fun θ hθ =>
    strongMono_of_deriv (hslice θ hθ) (hpos θ hθ)
  have hxc : ∀ θ₀ ∈ U, ContinuousAt x θ₀ := fun θ₀ hθ₀ => by
    rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
    have hb : ∀ᶠ θ in 𝓝 θ₀, ‖x θ - x θ₀‖ ≤ ‖G (θ, x θ₀)‖ / μ' := by
      filter_upwards [hU.mem_nhds hθ₀] with θ hθ
      exact strongMono_dist_le hμ (hmono θ hθ) (hx θ hθ) (x θ₀)
    have hlim : Tendsto (fun θ => ‖G (θ, x θ₀)‖ / μ') (𝓝 θ₀) (𝓝 0) := by
      have hpair : ContinuousAt (fun θ : P => (θ, x θ₀)) θ₀ :=
        continuousAt_id.prodMk continuousAt_const
      have hcomp : ContinuousAt (fun θ : P => G (θ, x θ₀)) θ₀ :=
        ContinuousAt.comp (g := G) (f := fun θ : P => (θ, x θ₀))
          (hG_at θ₀ hθ₀ (x θ₀)).continuousAt hpair
      have hc : ContinuousAt (fun θ => ‖G (θ, x θ₀)‖ / μ') θ₀ :=
        hcomp.norm.div_const μ'
      simpa [hx θ₀ hθ₀] using hc.tendsto
    exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) hb hlim
  have hinv : ∀ θ ∈ U, ∀ z, (pdx G θ z).IsInvertible := fun θ hθ z =>
    isInvertible_of_injective fun w₁ w₂ h => by
      have h0 : pdx G θ z (w₁ - w₂) = 0 := by rw [map_sub, h, sub_self]
      have := hpos θ hθ z (w₁ - w₂)
      rw [h0, inner_zero_left] at this
      have : ‖w₁ - w₂‖ ^ 2 ≤ 0 := by nlinarith
      exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (w₁ - w₂)]))
  have key : ∀ θ₀ ∈ U, ∃ ψ : P → E, x =ᶠ[𝓝 θ₀] ψ ∧ ContDiffAt ℝ n ψ θ₀ ∧
      HasFDerivAt ψ (-(pdx G θ₀ (x θ₀)).inverse ∘L pdθ G θ₀ (x θ₀)) θ₀ := fun θ₀ hθ₀ => by
    set u : P × E := (θ₀, x θ₀)
    have cdf : ContDiffAt ℝ n G u := hG_at θ₀ hθ₀ (x θ₀)
    have if₂ := hinv θ₀ hθ₀ (x θ₀)
    refine ⟨cdf.implicitFunction hn if₂, ?_, cdf.contDiffAt_implicitFunction hn if₂,
      (cdf.hasStrictFDerivAt_implicitFunction hn if₂).hasFDerivAt⟩
    have hev := cdf.eventually_apply_eq_iff_implicitFunction hn if₂
    have ht : Tendsto (fun θ => (θ, x θ)) (𝓝 θ₀) (𝓝 u) :=
      (continuousAt_id.prodMk (hxc θ₀ hθ₀)).tendsto
    filter_upwards [hU.mem_nhds hθ₀, ht.eventually hev] with θ hθ hθ'
    have : G (θ, x θ) = G u := by rw [hx θ hθ, hx θ₀ hθ₀]
    exact (hθ'.mp this).symm
  refine ⟨fun θ₀ hθ₀ => ?_, fun θ₀ hθ₀ => ?_⟩
  · obtain ⟨ψ, he, hc, -⟩ := key θ₀ hθ₀
    exact hc.congr_of_eventuallyEq he
  · obtain ⟨ψ, he, -, hD⟩ := key θ₀ hθ₀
    exact hD.congr_of_eventuallyEq he

/-- Operator norm bound on the inverse of a `μ'`-strongly monotone linear map: `‖A⁻¹‖ ≤ 1/μ'`. -/
lemma norm_inverse_le_of_strongMono {A : E →L[ℝ] E} {μ' : ℝ} (hμ : 0 < μ')
    (hpos : ∀ w, μ' * ‖w‖ ^ 2 ≤ ⟪A w, w⟫) : ‖A.inverse‖ ≤ μ'⁻¹ := by
  have hinv : A.IsInvertible := isInvertible_of_injective fun w₁ w₂ h => by
    have h0 : A (w₁ - w₂) = 0 := by rw [map_sub, h, sub_self]
    have h1 := hpos (w₁ - w₂); rw [h0, inner_zero_left] at h1
    have h2 : ‖w₁ - w₂‖ ^ 2 ≤ 0 := by nlinarith
    exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (w₁ - w₂)]))
  obtain ⟨e, he⟩ := hinv
  have hinv_eq : A.inverse = (e.symm : E →L[ℝ] E) := by
    rw [← he, ContinuousLinearMap.inverse_equiv]
  rw [hinv_eq]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  set w := e.symm v
  have hAw : A w = v := by rw [← he]; simp [w]
  have h1 : μ' * ‖w‖ ^ 2 ≤ ‖v‖ * ‖w‖ := by
    have := hpos w; rw [hAw] at this
    exact this.trans (real_inner_le_norm v w)
  by_cases hw : ‖w‖ = 0
  · change ‖w‖ ≤ μ'⁻¹ * ‖v‖; rw [hw]; positivity
  · have hwp : 0 < ‖w‖ := lt_of_le_of_ne (norm_nonneg w) (Ne.symm hw)
    have h2 : μ' * ‖w‖ ≤ ‖v‖ := by nlinarith
    change ‖w‖ ≤ μ'⁻¹ * ‖v‖
    rw [inv_mul_eq_div, le_div_iff₀ hμ]; linarith

end LocalSaddle

/-! ### Part 3: The `θ`-row problems on a neighbourhood of `θ*` -/

section RowProblems

open FrozenCGMT.Bridge

variable {ι κ K : Type*} [Fintype ι] [Fintype κ] [Fintype K]
  [DecidableEq ι] [DecidableEq κ] [DecidableEq K]
  {ΞL ΞR : Type*} [TopologicalSpace ΞL] [TopologicalSpace ΞR] [MeasurableSpace ΞL]
  [MeasurableSpace ΞR] [OpensMeasurableSpace ΞL] [OpensMeasurableSpace ΞR]
  [SecondCountableTopology ΞL] [SecondCountableTopology ΞR]

local notation "EK" => EuclideanSpace ℝ K

/-- Convert a `SymMat K` to a continuous linear operator on `EK = EuclideanSpace ℝ K`. -/
noncomputable def symCLM (M : SymMat K) : EK →L[ℝ] EK :=
  mclm (Matrix.of M.1)

lemma contDiff_symCLM : ContDiff ℝ (⊤ : WithTop ℕ∞) (symCLM (K := K)) := by
  let L : SymMat K →ₗ[ℝ] (EK →L[ℝ] EK) :=
    { toFun := symCLM
      map_add' := fun A B => by
        ext v a
        simp [symCLM, mclm_apply, add_mul, Finset.sum_add_distrib]
      map_smul' := fun c A => by
        ext v a
        simp [symCLM, mclm_apply, mul_assoc, Finset.mul_sum] }
  exact L.toContinuousLinearMap.contDiff

/-- The `θ`-row field for the `L`-side:
`G_L(ξ, h; θ, ℓ) = J_L (g^L(ξ, ℓ) + Γ_R^{1/2} h + 2 S̃_L(θ) ℓ)`. -/
noncomputable def rowFieldL (α : ℝ) (FL : RowSide ΞL K) (ξ : ΞL) (h : EK)
    (p : ColSpace K × EK) : EK :=
  FL.J (FL.g ξ p.2 + symCLM (matSqrtSym p.1.2.1) h + (2 : ℝ) • symCLM (tildeSL_s α p.1) p.2)

/-- The `θ`-row field for the `R`-side:
`G_R(ς, g; θ, ρ) = J_R (g^R(ς, ρ) + √α Γ_L^{1/2} g + 2 S̃_R(θ) ρ)`. -/
noncomputable def rowFieldR (α : ℝ) (FR : RowSide ΞR K) (ς : ΞR) (g : EK)
    (p : ColSpace K × EK) : EK :=
  FR.J (FR.g ς p.2 + Real.sqrt α • symCLM (matSqrtSym p.1.1) g + (2 : ℝ) • symCLM (tildeSR_s α p.1) p.2)

/-- The population collective fixed point `θ* = (Q_L, Q_R, E[g ρ*ᵀ], E[h ℓ*ᵀ])` in `ColSpace K`. -/
noncomputable def thetaStar {Q : Est.Consts ι κ} {FL : RowSide ΞL K} {FR : RowSide ΞR K}
    {PL : Measure ΞL} {PR : Measure ΞR} (S : PopSol Q FL FR PL PR) : ColSpace K :=
  (⟨Matrix.of.symm S.QL, by
      show S.QLᵀ = S.QL
      simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using S.hQL.1⟩,
   ⟨Matrix.of.symm S.QR, by
      show S.QRᵀ = S.QR
      simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using S.hQR.1⟩,
   fun a b => ∫ ς, ∫ g : EK, g a * (FR.withT S.tR).sol ς (mclm (Real.sqrt Q.α • CFC.sqrt S.QL) g) b
     ∂(multivariateGaussian 0 (1 : Matrix K K ℝ)) ∂PR,
   fun a b => ∫ ξ, ∫ h : EK, h a * (FL.withT S.tL).sol ξ (mclm (CFC.sqrt S.QR) h) b
     ∂(multivariateGaussian 0 (1 : Matrix K K ℝ)) ∂PL)

/-- At `θ*`, `2 S̃_L(θ*) = S.tL` (the Onsager matrix `-χ⁰_R`). -/
theorem two_tildeSL_thetaStar {Q : Est.Consts ι κ} {FL : RowSide ΞL K} {FR : RowSide ΞR K}
    {PL : Measure ΞL} {PR : Measure ΞR} (S : PopSol Q FL FR PL PR) (H : PopHyp Q FL FR PL PR)
    (hQL : S.QL.PosDef) :
    (2 : ℝ) • Matrix.of (tildeSL_s Q.α (thetaStar S)).1 = (S.tL : Matrix K K ℝ) := by
  have hL : (Matrix.of (thetaStar S).1.1).PosDef := hQL
  rw [tildeSL_s_eq hL]
  have hsym : symMat (thetaStar S).toCol.Mg =
      symMat (Matrix.of fun a b =>
        ∫ ς, ∫ g : EK, (FR.withT S.tR).sol ς (mclm (Real.sqrt Q.α • CFC.sqrt S.QL) g) a * g b
          ∂(multivariateGaussian 0 (1 : Matrix K K ℝ)) ∂PR) := by
    ext a b
    simp only [symMat, Matrix.smul_apply, Matrix.add_apply, Matrix.transpose_apply,
      Matrix.of_apply, ColSpace.toCol, thetaStar, smul_eq_mul]
    have h1 : ∀ a b, (∫ ς, ∫ g : EK, g a * (FR.withT S.tR).sol ς (mclm (Real.sqrt Q.α • CFC.sqrt S.QL) g) b
          ∂(multivariateGaussian 0 (1 : Matrix K K ℝ)) ∂PR) =
        ∫ ς, ∫ g : EK, (FR.withT S.tR).sol ς (mclm (Real.sqrt Q.α • CFC.sqrt S.QL) g) b * g a
          ∂(multivariateGaussian 0 (1 : Matrix K K ℝ)) ∂PR := fun a b => by
      congr 1; ext ς; congr 1; ext g; exact mul_comm _ _
    rw [h1 a b, h1 b a]; ring
  have hs := S.sylv_SL H (posDef_sqrt hQL)
  change (2 : ℝ) • ((Real.sqrt Q.α)⁻¹ •
    Sylv (CFC.sqrt S.QL) (symMat (thetaStar S).toCol.Mg) (posDef_sqrt hQL)) = _
  rw [hsym, ← hs, smul_smul, S.χR_eq]
  simp

/-- At `θ*`, `2 S̃_R(θ*) = S.tR` (the Onsager matrix `-α χ⁰_L`). -/
theorem two_tildeSR_thetaStar {Q : Est.Consts ι κ} {FL : RowSide ΞL K} {FR : RowSide ΞR K}
    {PL : Measure ΞL} {PR : Measure ΞR} (S : PopSol Q FL FR PL PR) (H : PopHyp Q FL FR PL PR)
    (hQR : S.QR.PosDef) :
    (2 : ℝ) • Matrix.of (tildeSR_s Q.α (thetaStar S)).1 = (S.tR : Matrix K K ℝ) := by
  have hR : (Matrix.of (thetaStar S).2.1.1).PosDef := hQR
  rw [tildeSR_s_eq hR]
  have hsym : symMat (thetaStar S).toCol.Mh =
      symMat (Matrix.of fun a b =>
        ∫ ξ, ∫ h : EK, (FL.withT S.tL).sol ξ (mclm (CFC.sqrt S.QR) h) a * h b
          ∂(multivariateGaussian 0 (1 : Matrix K K ℝ)) ∂PL) := by
    ext a b
    simp only [symMat, Matrix.smul_apply, Matrix.add_apply, Matrix.transpose_apply,
      Matrix.of_apply, ColSpace.toCol, thetaStar, smul_eq_mul]
    have h1 : ∀ a b, (∫ ξ, ∫ h : EK, h a * (FL.withT S.tL).sol ξ (mclm (CFC.sqrt S.QR) h) b
          ∂(multivariateGaussian 0 (1 : Matrix K K ℝ)) ∂PL) =
        ∫ ξ, ∫ h : EK, (FL.withT S.tL).sol ξ (mclm (CFC.sqrt S.QR) h) b * h a
          ∂(multivariateGaussian 0 (1 : Matrix K K ℝ)) ∂PL := fun a b => by
      congr 1; ext ξ; congr 1; ext h; exact mul_comm _ _
    rw [h1 a b, h1 b a]; ring
  have hs := S.sylv_SR H (posDef_sqrt hQR)
  change (2 : ℝ) • (Q.α •
    Sylv (CFC.sqrt S.QR) (symMat (thetaStar S).toCol.Mh) (posDef_sqrt hQR)) = _
  rw [hsym, ← hs, smul_smul]
  have h2 : (2 : ℝ) * -(Q.α / 2) = -Q.α := by ring
  rw [h2, neg_smul, S.αχL_eq, neg_neg]

/-- **Existence of the collective ball `B̄(θ*, r₀)`**: around `θ*` (with `Q_L, Q_R ≻ 0`), there is
`r₀ > 0` such that on `ball θ* (2 r₀)` every `θ` has `Γ_L(θ) ≻ 0`, `Γ_R(θ) ≻ 0`, and
`‖2 S̃_L(θ) - tL‖ ≤ μ/2`, `‖2 S̃_R(θ) - tR‖ ≤ μ/2` (in operator norm on `EK`). -/
theorem exists_gordon_ball {Q : Est.Consts ι κ} {FL : RowSide ΞL K} {FR : RowSide ΞR K}
    {PL : Measure ΞL} {PR : Measure ΞR} (S : PopSol Q FL FR PL PR) (H : PopHyp Q FL FR PL PR)
    (hQL : S.QL.PosDef) (hQR : S.QR.PosDef) :
    ∃ r₀ > 0, ∀ θ ∈ ball (thetaStar S) (2 * r₀),
      (Matrix.of θ.1.1).PosDef ∧
      (Matrix.of θ.2.1.1).PosDef ∧
      ‖(2 : ℝ) • symCLM (tildeSL_s Q.α θ) - mclm (S.tL : Matrix K K ℝ)‖ ≤ Q.μ / 2 ∧
      ‖(2 : ℝ) • symCLM (tildeSR_s Q.α θ) - mclm (S.tR : Matrix K K ℝ)‖ ≤ Q.μ / 2 := by
  set θs := thetaStar S
  have h1 : { θ : ColSpace K | (Matrix.of θ.1.1).PosDef } ∈ 𝓝 θs :=
    (isOpen_posDefSymSet.preimage continuous_fst).mem_nhds hQL
  have h2 : { θ : ColSpace K | (Matrix.of θ.2.1.1).PosDef } ∈ 𝓝 θs :=
    (isOpen_posDefSymSet.preimage (continuous_fst.comp continuous_snd)).mem_nhds hQR
  have hcL : ContinuousAt (fun θ : ColSpace K => (2 : ℝ) • symCLM (tildeSL_s Q.α θ)) θs :=
    (((contDiff_symCLM (K := K)).contDiffAt.comp θs (contDiffAt_tildeSL_s Q.α hQL)).const_smul (2 : ℝ)).continuousAt
  have hcR : ContinuousAt (fun θ : ColSpace K => (2 : ℝ) • symCLM (tildeSR_s Q.α θ)) θs :=
    (((contDiff_symCLM (K := K)).contDiffAt.comp θs (contDiffAt_tildeSR_s Q.α hQR)).const_smul (2 : ℝ)).continuousAt
  have hvL : (2 : ℝ) • symCLM (tildeSL_s Q.α θs) = mclm (S.tL : Matrix K K ℝ) := by
    ext v a
    have he := congrFun (congrFun (two_tildeSL_thetaStar S H hQL) a)
    simp only [smul_apply, PiLp.smul_apply, symCLM, mclm_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    have := he b
    simp only [Matrix.smul_apply, smul_eq_mul] at this
    rw [← this]; ring
  have hvR : (2 : ℝ) • symCLM (tildeSR_s Q.α θs) = mclm (S.tR : Matrix K K ℝ) := by
    ext v a
    have he := congrFun (congrFun (two_tildeSR_thetaStar S H hQR) a)
    simp only [smul_apply, PiLp.smul_apply, symCLM, mclm_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    have := he b
    simp only [Matrix.smul_apply, smul_eq_mul] at this
    rw [← this]; ring
  have h3 : { θ : ColSpace K | ‖(2 : ℝ) • symCLM (tildeSL_s Q.α θ) - mclm (S.tL : Matrix K K ℝ)‖ ≤ Q.μ / 2 } ∈ 𝓝 θs := by
    have hlt : { θ : ColSpace K | dist ((2 : ℝ) • symCLM (tildeSL_s Q.α θ)) (mclm (S.tL : Matrix K K ℝ)) < Q.μ / 2 } ∈ 𝓝 θs := by
      rw [← hvL]
      exact hcL.preimage_mem_nhds (ball_mem_nhds _ (half_pos Q.hμ))
    filter_upwards [hlt] with θ hθ
    rw [dist_eq_norm] at hθ; exact hθ.le
  have h4 : { θ : ColSpace K | ‖(2 : ℝ) • symCLM (tildeSR_s Q.α θ) - mclm (S.tR : Matrix K K ℝ)‖ ≤ Q.μ / 2 } ∈ 𝓝 θs := by
    have hlt : { θ : ColSpace K | dist ((2 : ℝ) • symCLM (tildeSR_s Q.α θ)) (mclm (S.tR : Matrix K K ℝ)) < Q.μ / 2 } ∈ 𝓝 θs := by
      rw [← hvR]
      exact hcR.preimage_mem_nhds (ball_mem_nhds _ (half_pos Q.hμ))
    filter_upwards [hlt] with θ hθ
    rw [dist_eq_norm] at hθ; exact hθ.le
  obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.1 (Filter.inter_mem h1 (Filter.inter_mem h2 (Filter.inter_mem h3 h4)))
  refine ⟨δ / 2, half_pos hδ, fun θ hθ => ?_⟩
  have hmem : θ ∈ ball θs δ := by
    rw [mem_ball] at hθ ⊢; linarith
  have hres := hsub hmem
  exact ⟨hres.1, hres.2.1, hres.2.2.1, hres.2.2.2⟩

/-- Partial derivative in `ℓ` of `rowFieldL`: `J_L ∘ (∇g^L(ξ, ℓ) + 2 S̃_L(θ))`. -/
lemma hasFDerivAt_rowFieldL_x (α : ℝ) (FL : RowSide ΞL K) (ξ : ΞL) (h : EK)
    (hdiff : Differentiable ℝ (FL.g ξ)) (θ : ColSpace K) (ℓ : EK) :
    HasFDerivAt (fun ℓ' => rowFieldL α FL ξ h (θ, ℓ'))
      (FL.J.comp (fderiv ℝ (FL.g ξ) ℓ + (2 : ℝ) • symCLM (tildeSL_s α θ))) ℓ := by
  have h1 : HasFDerivAt (fun ℓ' => FL.g ξ ℓ' + symCLM (matSqrtSym θ.2.1) h +
      (2 : ℝ) • symCLM (tildeSL_s α θ) ℓ')
      (fderiv ℝ (FL.g ξ) ℓ + (2 : ℝ) • symCLM (tildeSL_s α θ)) ℓ := by
    have ha := (hdiff ℓ).hasFDerivAt.add (hasFDerivAt_const (symCLM (matSqrtSym θ.2.1) h) ℓ)
    rw [add_zero] at ha
    exact ha.add (((2 : ℝ) • symCLM (tildeSL_s α θ)).hasFDerivAt)
  exact FL.J.hasFDerivAt.comp ℓ h1

/-- Partial derivative in `ρ` of `rowFieldR`: `J_R ∘ (∇g^R(ς, ρ) + 2 S̃_R(θ))`. -/
lemma hasFDerivAt_rowFieldR_x (α : ℝ) (FR : RowSide ΞR K) (ς : ΞR) (g : EK)
    (hdiff : Differentiable ℝ (FR.g ς)) (θ : ColSpace K) (ρ : EK) :
    HasFDerivAt (fun ρ' => rowFieldR α FR ς g (θ, ρ'))
      (FR.J.comp (fderiv ℝ (FR.g ς) ρ + (2 : ℝ) • symCLM (tildeSR_s α θ))) ρ := by
  have h1 : HasFDerivAt (fun ρ' => FR.g ς ρ' + Real.sqrt α • symCLM (matSqrtSym θ.1) g +
      (2 : ℝ) • symCLM (tildeSR_s α θ) ρ')
      (fderiv ℝ (FR.g ς) ρ + (2 : ℝ) • symCLM (tildeSR_s α θ)) ρ := by
    have ha := (hdiff ρ).hasFDerivAt.add
      (hasFDerivAt_const (Real.sqrt α • symCLM (matSqrtSym θ.1) g) ρ)
    rw [add_zero] at ha
    exact ha.add (((2 : ℝ) • symCLM (tildeSR_s α θ)).hasFDerivAt)
  exact FR.J.hasFDerivAt.comp ρ h1

/-- `μ/2`-strong monotonicity of `rowFieldL` when `‖2 S̃_L(θ) - tL‖ ≤ μ/2`. -/
lemma rowFieldL_strongMono {Q : Est.Consts ι κ} {FL : RowSide ΞL K} {FR : RowSide ΞR K}
    {PL : Measure ΞL} {PR : Measure ΞR} (S : PopSol Q FL FR PL PR) (H : PopHyp Q FL FR PL PR)
    {θ : ColSpace K}
    (hS : ‖(2 : ℝ) • symCLM (tildeSL_s Q.α θ) - mclm (S.tL : Matrix K K ℝ)‖ ≤ Q.μ / 2)
    (ξ : ΞL) (h ℓ w : EK) :
    (Q.μ / 2) * ‖w‖ ^ 2 ≤
      ⟪FL.J ((fderiv ℝ (FL.g ξ) ℓ + (2 : ℝ) • symCLM (tildeSL_s Q.α θ)) w), w⟫ := by
  have hpos0 : Q.μ * ‖w‖ ^ 2 ≤ ⟪FL.J (fderiv ℝ (FL.g ξ) ℓ w), w⟫ := by
    have := FL.hpos ξ ℓ w
    simpa [H.regL.hS, H.hμL] using this
  have hcone : 0 ≤ ⟪FL.J (mclm (S.tL : Matrix K K ℝ) w), w⟫ := S.tL.2 w
  set Δ : EK →L[ℝ] EK := (2 : ℝ) • symCLM (tildeSL_s Q.α θ) - mclm (S.tL : Matrix K K ℝ)
  have hsplit : ((2 : ℝ) • symCLM (tildeSL_s Q.α θ)) w = mclm (S.tL : Matrix K K ℝ) w + Δ w := by
    simp [Δ]
  have hΔ : |⟪FL.J (Δ w), w⟫| ≤ (Q.μ / 2) * ‖w‖ ^ 2 := by
    calc |⟪FL.J (Δ w), w⟫| ≤ ‖FL.J (Δ w)‖ * ‖w‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖Δ w‖ * ‖w‖ := mul_le_mul_of_nonneg_right (FL.hJ _) (norm_nonneg _)
      _ ≤ (‖Δ‖ * ‖w‖) * ‖w‖ := mul_le_mul_of_nonneg_right (Δ.le_opNorm w) (norm_nonneg _)
      _ = ‖Δ‖ * ‖w‖ ^ 2 := by ring
      _ ≤ (Q.μ / 2) * ‖w‖ ^ 2 := mul_le_mul_of_nonneg_right hS (sq_nonneg _)
  have hΔlow : -(Q.μ / 2) * ‖w‖ ^ 2 ≤ ⟪FL.J (Δ w), w⟫ := by
    linarith [(abs_le.1 hΔ).1]
  have hsum : (fderiv ℝ (FL.g ξ) ℓ + (2 : ℝ) • symCLM (tildeSL_s Q.α θ)) w =
      fderiv ℝ (FL.g ξ) ℓ w + (mclm (S.tL : Matrix K K ℝ) w + Δ w) := by
    change fderiv ℝ (FL.g ξ) ℓ w + ((2 : ℝ) • symCLM (tildeSL_s Q.α θ)) w = _
    rw [hsplit]
  rw [hsum, map_add, map_add, inner_add_left, inner_add_left]
  linarith

/-- `μ/2`-strong monotonicity of `rowFieldR` when `‖2 S̃_R(θ) - tR‖ ≤ μ/2`. -/
lemma rowFieldR_strongMono {Q : Est.Consts ι κ} {FL : RowSide ΞL K} {FR : RowSide ΞR K}
    {PL : Measure ΞL} {PR : Measure ΞR} (S : PopSol Q FL FR PL PR) (H : PopHyp Q FL FR PL PR)
    {θ : ColSpace K}
    (hS : ‖(2 : ℝ) • symCLM (tildeSR_s Q.α θ) - mclm (S.tR : Matrix K K ℝ)‖ ≤ Q.μ / 2)
    (ς : ΞR) (g ρ w : EK) :
    (Q.μ / 2) * ‖w‖ ^ 2 ≤
      ⟪FR.J ((fderiv ℝ (FR.g ς) ρ + (2 : ℝ) • symCLM (tildeSR_s Q.α θ)) w), w⟫ := by
  have hpos0 : Q.μ * ‖w‖ ^ 2 ≤ ⟪FR.J (fderiv ℝ (FR.g ς) ρ w), w⟫ := by
    have := FR.hpos ς ρ w
    simpa [H.regR.hS, H.hμR] using this
  have hcone : 0 ≤ ⟪FR.J (mclm (S.tR : Matrix K K ℝ) w), w⟫ := S.tR.2 w
  set Δ : EK →L[ℝ] EK := (2 : ℝ) • symCLM (tildeSR_s Q.α θ) - mclm (S.tR : Matrix K K ℝ)
  have hsplit : ((2 : ℝ) • symCLM (tildeSR_s Q.α θ)) w = mclm (S.tR : Matrix K K ℝ) w + Δ w := by
    simp [Δ]
  have hΔ : |⟪FR.J (Δ w), w⟫| ≤ (Q.μ / 2) * ‖w‖ ^ 2 := by
    calc |⟪FR.J (Δ w), w⟫| ≤ ‖FR.J (Δ w)‖ * ‖w‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖Δ w‖ * ‖w‖ := mul_le_mul_of_nonneg_right (FR.hJ _) (norm_nonneg _)
      _ ≤ (‖Δ‖ * ‖w‖) * ‖w‖ := mul_le_mul_of_nonneg_right (Δ.le_opNorm w) (norm_nonneg _)
      _ = ‖Δ‖ * ‖w‖ ^ 2 := by ring
      _ ≤ (Q.μ / 2) * ‖w‖ ^ 2 := mul_le_mul_of_nonneg_right hS (sq_nonneg _)
  have hΔlow : -(Q.μ / 2) * ‖w‖ ^ 2 ≤ ⟪FR.J (Δ w), w⟫ := by
    linarith [(abs_le.1 hΔ).1]
  have hsum : (fderiv ℝ (FR.g ς) ρ + (2 : ℝ) • symCLM (tildeSR_s Q.α θ)) w =
      fderiv ℝ (FR.g ς) ρ w + (mclm (S.tR : Matrix K K ℝ) w + Δ w) := by
    change fderiv ℝ (FR.g ς) ρ w + ((2 : ℝ) • symCLM (tildeSR_s Q.α θ)) w = _
    rw [hsplit]
  rw [hsum, map_add, map_add, inner_add_left, inner_add_left]
  linarith

/-- Unique solution `ℓ(ξ, h; θ)` of the `θ`-row problem on the `L`-side. -/
noncomputable def rowSolL (α : ℝ) (FL : RowSide ΞL K) (ξ : ΞL) (h : EK) (θ : ColSpace K) : EK := by
  classical
  exact if hex : ∃ ℓ, rowFieldL α FL ξ h (θ, ℓ) = 0 then Classical.choose hex else 0

/-- Unique solution `ρ(ς, g; θ)` of the `θ`-row problem on the `R`-side. -/
noncomputable def rowSolR (α : ℝ) (FR : RowSide ΞR K) (ς : ΞR) (g : EK) (θ : ColSpace K) : EK := by
  classical
  exact if hex : ∃ ρ, rowFieldR α FR ς g (θ, ρ) = 0 then Classical.choose hex else 0

/-- Existence, uniqueness, and norm bound for `rowSolL` when `‖2 S̃_L(θ) - tL‖ ≤ μ/2`. -/
theorem rowSolL_spec {Q : Est.Consts ι κ} {FL : RowSide ΞL K} {FR : RowSide ΞR K}
    {PL : Measure ΞL} {PR : Measure ΞR} (S : PopSol Q FL FR PL PR) (H : PopHyp Q FL FR PL PR)
    {θ : ColSpace K}
    (hS : ‖(2 : ℝ) • symCLM (tildeSL_s Q.α θ) - mclm (S.tL : Matrix K K ℝ)‖ ≤ Q.μ / 2)
    (ξ : ΞL) (h : EK) :
    rowFieldL Q.α FL ξ h (θ, rowSolL Q.α FL ξ h θ) = 0 ∧
    (∀ ℓ, rowFieldL Q.α FL ξ h (θ, ℓ) = 0 → ℓ = rowSolL Q.α FL ξ h θ) ∧
    ‖rowSolL Q.α FL ξ h θ‖ ≤ ‖rowFieldL Q.α FL ξ h (θ, 0)‖ / (Q.μ / 2) := by
  classical
  have hdiff : Differentiable ℝ (FL.g ξ) := (H.regL.hc ξ).differentiable (by norm_num)
  have hex := existsUnique_zero_of_deriv (half_pos Q.hμ)
    (hasFDerivAt_rowFieldL_x Q.α FL ξ h hdiff θ)
    (rowFieldL_strongMono S H hS ξ h)
  obtain ⟨ℓ₀, ⟨h0, _⟩, _⟩ := hex
  have hex' : ∃ ℓ, rowFieldL Q.α FL ξ h (θ, ℓ) = 0 := ⟨ℓ₀, h0⟩
  have hsol0 : rowFieldL Q.α FL ξ h (θ, rowSolL Q.α FL ξ h θ) = 0 := by
    unfold rowSolL
    split_ifs
    exact Classical.choose_spec hex'
  have hmono : StronglyMonotone (Q.μ / 2) (fun ℓ => rowFieldL Q.α FL ξ h (θ, ℓ)) :=
    strongMono_of_deriv (hasFDerivAt_rowFieldL_x Q.α FL ξ h hdiff θ)
      (rowFieldL_strongMono S H hS ξ h)
  refine ⟨hsol0, fun ℓ hℓ => strongMono_zero_unique (half_pos Q.hμ) hmono hℓ hsol0,
    strongMono_zero_norm_le (half_pos Q.hμ) hmono hsol0⟩

/-- Existence, uniqueness, and norm bound for `rowSolR` when `‖2 S̃_R(θ) - tR‖ ≤ μ/2`. -/
theorem rowSolR_spec {Q : Est.Consts ι κ} {FL : RowSide ΞL K} {FR : RowSide ΞR K}
    {PL : Measure ΞL} {PR : Measure ΞR} (S : PopSol Q FL FR PL PR) (H : PopHyp Q FL FR PL PR)
    {θ : ColSpace K}
    (hS : ‖(2 : ℝ) • symCLM (tildeSR_s Q.α θ) - mclm (S.tR : Matrix K K ℝ)‖ ≤ Q.μ / 2)
    (ς : ΞR) (g : EK) :
    rowFieldR Q.α FR ς g (θ, rowSolR Q.α FR ς g θ) = 0 ∧
    (∀ ρ, rowFieldR Q.α FR ς g (θ, ρ) = 0 → ρ = rowSolR Q.α FR ς g θ) ∧
    ‖rowSolR Q.α FR ς g θ‖ ≤ ‖rowFieldR Q.α FR ς g (θ, 0)‖ / (Q.μ / 2) := by
  classical
  have hdiff : Differentiable ℝ (FR.g ς) := (H.regR.hc ς).differentiable (by norm_num)
  have hex := existsUnique_zero_of_deriv (half_pos Q.hμ)
    (hasFDerivAt_rowFieldR_x Q.α FR ς g hdiff θ)
    (rowFieldR_strongMono S H hS ς g)
  obtain ⟨ρ₀, ⟨h0, _⟩, _⟩ := hex
  have hex' : ∃ ρ, rowFieldR Q.α FR ς g (θ, ρ) = 0 := ⟨ρ₀, h0⟩
  have hsol0 : rowFieldR Q.α FR ς g (θ, rowSolR Q.α FR ς g θ) = 0 := by
    unfold rowSolR
    split_ifs
    exact Classical.choose_spec hex'
  have hmono : StronglyMonotone (Q.μ / 2) (fun ρ => rowFieldR Q.α FR ς g (θ, ρ)) :=
    strongMono_of_deriv (hasFDerivAt_rowFieldR_x Q.α FR ς g hdiff θ)
      (rowFieldR_strongMono S H hS ς g)
  refine ⟨hsol0, fun ρ hρ => strongMono_zero_unique (half_pos Q.hμ) hmono hρ hsol0,
    strongMono_zero_norm_le (half_pos Q.hμ) hmono hsol0⟩

/-- Equivalence between `rowFieldL = 0` and `rowGradL = 0` (since `J_L` is an involution). -/
lemma rowFieldL_eq_zero_iff (α : ℝ) (FL : RowSide ΞL K) (ξ : ΞL) (h : EK) (θ : ColSpace K) (ℓ : EK) :
    rowFieldL α FL ξ h (θ, ℓ) = 0 ↔
      FL.g ξ ℓ + symCLM (matSqrtSym θ.2.1) h + (2 : ℝ) • symCLM (tildeSL_s α θ) ℓ = 0 := by
  constructor
  · intro h0
    have h1 := congrArg FL.J h0
    rw [map_zero] at h1
    simpa [rowFieldL, FL.hJJ] using h1
  · intro h0; simp [rowFieldL, h0]

/-- Equivalence between `rowFieldR = 0` and `rowGradR = 0` (since `J_R` is an involution). -/
lemma rowFieldR_eq_zero_iff (α : ℝ) (FR : RowSide ΞR K) (ς : ΞR) (g : EK) (θ : ColSpace K) (ρ : EK) :
    rowFieldR α FR ς g (θ, ρ) = 0 ↔
      FR.g ς ρ + Real.sqrt α • symCLM (matSqrtSym θ.1) g + (2 : ℝ) • symCLM (tildeSR_s α θ) ρ = 0 := by
  constructor
  · intro h0
    have h1 := congrArg FR.J h0
    rw [map_zero] at h1
    simpa [rowFieldR, FR.hJJ] using h1
  · intro h0; simp [rowFieldR, h0]

/-- At `θ*`, `rowSolL` coincides with the `s = 0` decoupled `L`-row solution. -/
theorem rowSolL_at_star {Q : Est.Consts ι κ} {FL : RowSide ΞL K} {FR : RowSide ΞR K}
    {PL : Measure ΞL} {PR : Measure ΞR} (S : PopSol Q FL FR PL PR) (H : PopHyp Q FL FR PL PR)
    (hQL : S.QL.PosDef) (ξ : ΞL) (h : EK) :
    rowSolL Q.α FL ξ h (thetaStar S) = (FL.withT S.tL).sol ξ (mclm (CFC.sqrt S.QR) h) := by
  set ℓs := (FL.withT S.tL).sol ξ (mclm (CFC.sqrt S.QR) h)
  have hv : (2 : ℝ) • symCLM (tildeSL_s Q.α (thetaStar S)) = mclm (S.tL : Matrix K K ℝ) := by
    ext v a
    have he := congrFun (congrFun (two_tildeSL_thetaStar S H hQL) a)
    simp only [smul_apply, PiLp.smul_apply, symCLM, mclm_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    have := he b; simp only [Matrix.smul_apply, smul_eq_mul] at this
    rw [← this]; ring
  have hS : ‖(2 : ℝ) • symCLM (tildeSL_s Q.α (thetaStar S)) - mclm (S.tL : Matrix K K ℝ)‖ ≤ Q.μ / 2 := by
    rw [hv, sub_self, norm_zero]; exact (half_pos Q.hμ).le
  refine ((rowSolL_spec S H hS ξ h).2.1 ℓs ?_).symm
  rw [rowFieldL_eq_zero_iff]
  have hsol : mclm (CFC.sqrt S.QR) h + FL.g ξ ℓs + mclm (S.tL : Matrix K K ℝ) ℓs = 0 := by
    have h0 := (FL.withT S.tL).sol_spec ξ (mclm (CFC.sqrt S.QR) h)
    change mclm (CFC.sqrt S.QR) h + FL.g ξ ℓs + (FL.S + mclm (S.tL : Matrix K K ℝ)) ℓs = 0 at h0
    simpa [H.regL.hS] using h0
  have hB : symCLM (matSqrtSym (thetaStar S).2.1) h = mclm (CFC.sqrt S.QR) h := by
    ext a
    simp only [symCLM, mclm_apply, thetaStar, matSqrtSym, Equiv.apply_symm_apply]
  have h2 : (2 : ℝ) • symCLM (tildeSL_s Q.α (thetaStar S)) ℓs = mclm (S.tL : Matrix K K ℝ) ℓs := by
    have := congrArg (fun T : EK →L[ℝ] EK => T ℓs) hv
    simpa [smul_apply] using this
  rw [hB, h2, ← hsol]; abel

/-- At `θ*`, `rowSolR` coincides with the `s = 0` decoupled `R`-row solution. -/
theorem rowSolR_at_star {Q : Est.Consts ι κ} {FL : RowSide ΞL K} {FR : RowSide ΞR K}
    {PL : Measure ΞL} {PR : Measure ΞR} (S : PopSol Q FL FR PL PR) (H : PopHyp Q FL FR PL PR)
    (hQR : S.QR.PosDef) (ς : ΞR) (g : EK) :
    rowSolR Q.α FR ς g (thetaStar S) = (FR.withT S.tR).sol ς (mclm (Real.sqrt Q.α • CFC.sqrt S.QL) g) := by
  set ρs := (FR.withT S.tR).sol ς (mclm (Real.sqrt Q.α • CFC.sqrt S.QL) g)
  have hv : (2 : ℝ) • symCLM (tildeSR_s Q.α (thetaStar S)) = mclm (S.tR : Matrix K K ℝ) := by
    ext v a
    have he := congrFun (congrFun (two_tildeSR_thetaStar S H hQR) a)
    simp only [smul_apply, PiLp.smul_apply, symCLM, mclm_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    have := he b; simp only [Matrix.smul_apply, smul_eq_mul] at this
    rw [← this]; ring
  have hS : ‖(2 : ℝ) • symCLM (tildeSR_s Q.α (thetaStar S)) - mclm (S.tR : Matrix K K ℝ)‖ ≤ Q.μ / 2 := by
    rw [hv, sub_self, norm_zero]; exact (half_pos Q.hμ).le
  refine ((rowSolR_spec S H hS ς g).2.1 ρs ?_).symm
  rw [rowFieldR_eq_zero_iff]
  have hsol : mclm (Real.sqrt Q.α • CFC.sqrt S.QL) g + FR.g ς ρs + mclm (S.tR : Matrix K K ℝ) ρs = 0 := by
    have h0 := (FR.withT S.tR).sol_spec ς (mclm (Real.sqrt Q.α • CFC.sqrt S.QL) g)
    change mclm (Real.sqrt Q.α • CFC.sqrt S.QL) g + FR.g ς ρs +
      (FR.S + mclm (S.tR : Matrix K K ℝ)) ρs = 0 at h0
    simpa [H.regR.hS] using h0
  have hA : Real.sqrt Q.α • symCLM (matSqrtSym (thetaStar S).1) g =
      mclm (Real.sqrt Q.α • CFC.sqrt S.QL) g := by
    ext a
    simp only [PiLp.smul_apply, symCLM, mclm_apply, thetaStar, matSqrtSym, smul_eq_mul,
      Matrix.smul_apply, Finset.mul_sum, Equiv.apply_symm_apply]
    refine Finset.sum_congr rfl fun b _ => by ring
  have h2 : (2 : ℝ) • symCLM (tildeSR_s Q.α (thetaStar S)) ρs = mclm (S.tR : Matrix K K ℝ) ρs := by
    have := congrArg (fun T : EK →L[ℝ] EK => T ρs) hv
    simpa [smul_apply] using this
  rw [hA, h2, ← hsol]; abel

/-! ### Part 4: `C³` regularity of `rowSolL` and `rowSolR` on `ball θ* (2 r₀)` -/

/-- `rowFieldL` is `C^3` on `ball θ* (2 r₀) ×ˢ univ`. -/
lemma contDiffOn_rowFieldL {Q : Est.Consts ι κ} {FL : RowSide ΞL K} {FR : RowSide ΞR K}
    {PL : Measure ΞL} {PR : Measure ΞR} (S : PopSol Q FL FR PL PR) (H : PopHyp Q FL FR PL PR)
    {r₀ : ℝ}
    (hball : ∀ θ ∈ ball (thetaStar S) (2 * r₀),
      (Matrix.of θ.1.1).PosDef ∧ (Matrix.of θ.2.1.1).PosDef ∧
      ‖(2 : ℝ) • symCLM (tildeSL_s Q.α θ) - mclm (S.tL : Matrix K K ℝ)‖ ≤ Q.μ / 2 ∧
      ‖(2 : ℝ) • symCLM (tildeSR_s Q.α θ) - mclm (S.tR : Matrix K K ℝ)‖ ≤ Q.μ / 2)
    (ξ : ΞL) (h : EK) :
    ContDiffOn ℝ 3 (rowFieldL Q.α FL ξ h) (ball (thetaStar S) (2 * r₀) ×ˢ Set.univ) := by
  intro ⟨θ, ℓ⟩ ⟨hθ, _⟩
  have hpd := hball θ hθ
  have hg : ContDiffAt ℝ 3 (fun p : ColSpace K × EK => FL.g ξ p.2) (θ, ℓ) :=
    (H.regL.hc ξ).contDiffAt.comp (θ, ℓ) contDiffAt_snd
  have hB1 : ContDiffAt ℝ (⊤ : WithTop ℕ∞) (fun θ' : ColSpace K => symCLM (matSqrtSym θ'.2.1)) θ :=
    (contDiff_symCLM (K := K)).contDiffAt.comp θ
      ((contDiffAt_matSqrtSym hpd.2.1).comp θ (contDiff_fst.comp contDiff_snd).contDiffAt)
  have hB : ContDiffAt ℝ 3 (fun p : ColSpace K × EK => symCLM (matSqrtSym p.1.2.1) h) (θ, ℓ) := by
    have h1 : ContDiffAt ℝ 3 (fun θ' : ColSpace K => symCLM (matSqrtSym θ'.2.1) h) θ :=
      ((hB1.of_le (by simp : (3 : WithTop ℕ∞) ≤ ⊤)).clm_apply contDiffAt_const)
    exact ContDiffAt.comp (g := fun θ' : ColSpace K => symCLM (matSqrtSym θ'.2.1) h)
      (f := Prod.fst) (θ, ℓ) h1 contDiffAt_fst
  have hS1 : ContDiffAt ℝ (⊤ : WithTop ℕ∞) (fun θ' : ColSpace K => symCLM (tildeSL_s Q.α θ')) θ :=
    (contDiff_symCLM (K := K)).contDiffAt.comp θ (contDiffAt_tildeSL_s Q.α hpd.1)
  have hS : ContDiffAt ℝ 3 (fun p : ColSpace K × EK => (2 : ℝ) • symCLM (tildeSL_s Q.α p.1) p.2) (θ, ℓ) := by
    have h1 : ContDiffAt ℝ 3 (fun p : ColSpace K × EK => symCLM (tildeSL_s Q.α p.1)) (θ, ℓ) :=
      ContDiffAt.comp (g := fun θ' : ColSpace K => symCLM (tildeSL_s Q.α θ')) (f := Prod.fst)
        (θ, ℓ) (hS1.of_le (by simp : (3 : WithTop ℕ∞) ≤ ⊤)) contDiffAt_fst
    exact (h1.clm_apply contDiffAt_snd).const_smul (2 : ℝ)
  exact (FL.J.contDiff.contDiffAt.comp _ ((hg.add hB).add hS)).contDiffWithinAt

/-- `rowFieldR` is `C^3` on `ball θ* (2 r₀) ×ˢ univ`. -/
lemma contDiffOn_rowFieldR {Q : Est.Consts ι κ} {FL : RowSide ΞL K} {FR : RowSide ΞR K}
    {PL : Measure ΞL} {PR : Measure ΞR} (S : PopSol Q FL FR PL PR) (H : PopHyp Q FL FR PL PR)
    {r₀ : ℝ}
    (hball : ∀ θ ∈ ball (thetaStar S) (2 * r₀),
      (Matrix.of θ.1.1).PosDef ∧ (Matrix.of θ.2.1.1).PosDef ∧
      ‖(2 : ℝ) • symCLM (tildeSL_s Q.α θ) - mclm (S.tL : Matrix K K ℝ)‖ ≤ Q.μ / 2 ∧
      ‖(2 : ℝ) • symCLM (tildeSR_s Q.α θ) - mclm (S.tR : Matrix K K ℝ)‖ ≤ Q.μ / 2)
    (ς : ΞR) (g : EK) :
    ContDiffOn ℝ 3 (rowFieldR Q.α FR ς g) (ball (thetaStar S) (2 * r₀) ×ˢ Set.univ) := by
  intro ⟨θ, ρ⟩ ⟨hθ, _⟩
  have hpd := hball θ hθ
  have hg : ContDiffAt ℝ 3 (fun p : ColSpace K × EK => FR.g ς p.2) (θ, ρ) :=
    (H.regR.hc ς).contDiffAt.comp (θ, ρ) contDiffAt_snd
  have hA1 : ContDiffAt ℝ (⊤ : WithTop ℕ∞) (fun θ' : ColSpace K => symCLM (matSqrtSym θ'.1)) θ :=
    (contDiff_symCLM (K := K)).contDiffAt.comp θ
      ((contDiffAt_matSqrtSym hpd.1).comp θ contDiffAt_fst)
  have hA : ContDiffAt ℝ 3 (fun p : ColSpace K × EK => Real.sqrt Q.α • symCLM (matSqrtSym p.1.1) g) (θ, ρ) := by
    have h1 : ContDiffAt ℝ 3 (fun θ' : ColSpace K => Real.sqrt Q.α • symCLM (matSqrtSym θ'.1) g) θ :=
      ((hA1.of_le (by simp : (3 : WithTop ℕ∞) ≤ ⊤)).clm_apply contDiffAt_const).const_smul (Real.sqrt Q.α)
    exact ContDiffAt.comp (g := fun θ' : ColSpace K => Real.sqrt Q.α • symCLM (matSqrtSym θ'.1) g)
      (f := Prod.fst) (θ, ρ) h1 contDiffAt_fst
  have hS1 : ContDiffAt ℝ (⊤ : WithTop ℕ∞) (fun θ' : ColSpace K => symCLM (tildeSR_s Q.α θ')) θ :=
    (contDiff_symCLM (K := K)).contDiffAt.comp θ (contDiffAt_tildeSR_s Q.α hpd.2.1)
  have hS : ContDiffAt ℝ 3 (fun p : ColSpace K × EK => (2 : ℝ) • symCLM (tildeSR_s Q.α p.1) p.2) (θ, ρ) := by
    have h1 : ContDiffAt ℝ 3 (fun p : ColSpace K × EK => symCLM (tildeSR_s Q.α p.1)) (θ, ρ) :=
      ContDiffAt.comp (g := fun θ' : ColSpace K => symCLM (tildeSR_s Q.α θ')) (f := Prod.fst)
        (θ, ρ) (hS1.of_le (by simp : (3 : WithTop ℕ∞) ≤ ⊤)) contDiffAt_fst
    exact (h1.clm_apply contDiffAt_snd).const_smul (2 : ℝ)
  exact (FR.J.contDiff.contDiffAt.comp _ ((hg.add hA).add hS)).contDiffWithinAt

/-- **`C^3` dependence of `rowSolL` on `θ`**, with explicit first derivative formula. -/
theorem rowSolL_contDiffOn {Q : Est.Consts ι κ} {FL : RowSide ΞL K} {FR : RowSide ΞR K}
    {PL : Measure ΞL} {PR : Measure ΞR} (S : PopSol Q FL FR PL PR) (H : PopHyp Q FL FR PL PR)
    {r₀ : ℝ}
    (hball : ∀ θ ∈ ball (thetaStar S) (2 * r₀),
      (Matrix.of θ.1.1).PosDef ∧ (Matrix.of θ.2.1.1).PosDef ∧
      ‖(2 : ℝ) • symCLM (tildeSL_s Q.α θ) - mclm (S.tL : Matrix K K ℝ)‖ ≤ Q.μ / 2 ∧
      ‖(2 : ℝ) • symCLM (tildeSR_s Q.α θ) - mclm (S.tR : Matrix K K ℝ)‖ ≤ Q.μ / 2)
    (ξ : ΞL) (h : EK) :
    (∀ θ ∈ ball (thetaStar S) (2 * r₀), ContDiffAt ℝ 3 (rowSolL Q.α FL ξ h) θ) ∧
    ∀ θ ∈ ball (thetaStar S) (2 * r₀),
      HasFDerivAt (rowSolL Q.α FL ξ h)
        (-(pdx (rowFieldL Q.α FL ξ h) θ (rowSolL Q.α FL ξ h θ)).inverse ∘L
          pdθ (rowFieldL Q.α FL ξ h) θ (rowSolL Q.α FL ξ h θ)) θ := by
  have hcd := contDiffOn_rowFieldL S H hball ξ h
  have hdiff : Differentiable ℝ (FL.g ξ) := (H.regL.hc ξ).differentiable (by norm_num)
  have hpos : ∀ θ ∈ ball (thetaStar S) (2 * r₀), ∀ ℓ w,
      Q.μ / 2 * ‖w‖ ^ 2 ≤ ⟪pdx (rowFieldL Q.α FL ξ h) θ ℓ w, w⟫ := fun θ hθ ℓ w => by
    have hmem : (θ, ℓ) ∈ ball (thetaStar S) (2 * r₀) ×ˢ Set.univ := ⟨hθ, Set.mem_univ ℓ⟩
    have hGdiff : DifferentiableAt ℝ (rowFieldL Q.α FL ξ h) (θ, ℓ) :=
      (hcd.contDiffAt ((isOpen_ball.prod isOpen_univ).mem_nhds hmem)).differentiableAt (by norm_num)
    have hpx : pdx (rowFieldL Q.α FL ξ h) θ ℓ =
        FL.J.comp (fderiv ℝ (FL.g ξ) ℓ + (2 : ℝ) • symCLM (tildeSL_s Q.α θ)) :=
      (hGdiff.hasFDerivAt.comp ℓ (hasFDerivAt_prodMk_right θ ℓ)).unique
        (hasFDerivAt_rowFieldL_x Q.α FL ξ h hdiff θ ℓ)
    rw [hpx]
    exact rowFieldL_strongMono S H (hball θ hθ).2.2.1 ξ h ℓ w
  have hx : ∀ θ ∈ ball (thetaStar S) (2 * r₀),
      rowFieldL Q.α FL ξ h (θ, rowSolL Q.α FL ξ h θ) = 0 := fun θ hθ =>
    (rowSolL_spec S H (hball θ hθ).2.2.1 ξ h).1
  exact saddle_contDiffOn isOpen_ball (half_pos Q.hμ) hcd (by norm_num) hpos hx

/-- **`C^3` dependence of `rowSolR` on `θ`**, with explicit first derivative formula. -/
theorem rowSolR_contDiffOn {Q : Est.Consts ι κ} {FL : RowSide ΞL K} {FR : RowSide ΞR K}
    {PL : Measure ΞL} {PR : Measure ΞR} (S : PopSol Q FL FR PL PR) (H : PopHyp Q FL FR PL PR)
    {r₀ : ℝ}
    (hball : ∀ θ ∈ ball (thetaStar S) (2 * r₀),
      (Matrix.of θ.1.1).PosDef ∧ (Matrix.of θ.2.1.1).PosDef ∧
      ‖(2 : ℝ) • symCLM (tildeSL_s Q.α θ) - mclm (S.tL : Matrix K K ℝ)‖ ≤ Q.μ / 2 ∧
      ‖(2 : ℝ) • symCLM (tildeSR_s Q.α θ) - mclm (S.tR : Matrix K K ℝ)‖ ≤ Q.μ / 2)
    (ς : ΞR) (g : EK) :
    (∀ θ ∈ ball (thetaStar S) (2 * r₀), ContDiffAt ℝ 3 (rowSolR Q.α FR ς g) θ) ∧
    ∀ θ ∈ ball (thetaStar S) (2 * r₀),
      HasFDerivAt (rowSolR Q.α FR ς g)
        (-(pdx (rowFieldR Q.α FR ς g) θ (rowSolR Q.α FR ς g θ)).inverse ∘L
          pdθ (rowFieldR Q.α FR ς g) θ (rowSolR Q.α FR ς g θ)) θ := by
  have hcd := contDiffOn_rowFieldR S H hball ς g
  have hdiff : Differentiable ℝ (FR.g ς) := (H.regR.hc ς).differentiable (by norm_num)
  have hpos : ∀ θ ∈ ball (thetaStar S) (2 * r₀), ∀ ρ w,
      Q.μ / 2 * ‖w‖ ^ 2 ≤ ⟪pdx (rowFieldR Q.α FR ς g) θ ρ w, w⟫ := fun θ hθ ρ w => by
    have hmem : (θ, ρ) ∈ ball (thetaStar S) (2 * r₀) ×ˢ Set.univ := ⟨hθ, Set.mem_univ ρ⟩
    have hGdiff : DifferentiableAt ℝ (rowFieldR Q.α FR ς g) (θ, ρ) :=
      (hcd.contDiffAt ((isOpen_ball.prod isOpen_univ).mem_nhds hmem)).differentiableAt (by norm_num)
    have hpx : pdx (rowFieldR Q.α FR ς g) θ ρ =
        FR.J.comp (fderiv ℝ (FR.g ς) ρ + (2 : ℝ) • symCLM (tildeSR_s Q.α θ)) :=
      (hGdiff.hasFDerivAt.comp ρ (hasFDerivAt_prodMk_right θ ρ)).unique
        (hasFDerivAt_rowFieldR_x Q.α FR ς g hdiff θ ρ)
    rw [hpx]
    exact rowFieldR_strongMono S H (hball θ hθ).2.2.2 ς g ρ w
  have hx : ∀ θ ∈ ball (thetaStar S) (2 * r₀),
      rowFieldR Q.α FR ς g (θ, rowSolR Q.α FR ς g θ) = 0 := fun θ hθ =>
    (rowSolR_spec S H (hball θ hθ).2.2.2 ς g).1
  exact saddle_contDiffOn isOpen_ball (half_pos Q.hμ) hcd (by norm_num) hpos hx

/-! ### Part 5: Uniform polynomial bounds on `rowSolL`, `rowSolR`, and their `θ`-derivatives -/

/-- Algebraic resolvent identity for `A₁⁻¹ B₁ - A₂⁻¹ B₂`. -/
lemma inv_comp_sub_inv_comp {P E : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A₁ A₂ : E →L[ℝ] E} (h₁ : A₁.IsInvertible) (h₂ : A₂.IsInvertible) (B₁ B₂ : P →L[ℝ] E) :
    A₁.inverse ∘L B₁ - A₂.inverse ∘L B₂ =
      A₁.inverse ∘L (B₁ - B₂) + A₁.inverse ∘L ((A₂ - A₁) ∘L (A₂.inverse ∘L B₂)) := by
  obtain ⟨e₁, rfl⟩ := h₁
  obtain ⟨e₂, rfl⟩ := h₂
  ext v
  simp only [sub_apply, add_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.inverse_equiv,
    ContinuousLinearEquiv.coe_coe, map_sub, map_add, ContinuousLinearEquiv.apply_symm_apply,
    ContinuousLinearEquiv.symm_apply_apply]
  abel

/-- Operator-valued maps appearing in the `θ`-row problems. -/
noncomputable def Bmap (θ : ColSpace K) : EK →L[ℝ] EK := symCLM (matSqrtSym θ.2.1)
noncomputable def Amap (α : ℝ) (θ : ColSpace K) : EK →L[ℝ] EK := Real.sqrt α • symCLM (matSqrtSym θ.1)
noncomputable def SLmap (α : ℝ) (θ : ColSpace K) : EK →L[ℝ] EK := (2 : ℝ) • symCLM (tildeSL_s α θ)
noncomputable def SRmap (α : ℝ) (θ : ColSpace K) : EK →L[ℝ] EK := (2 : ℝ) • symCLM (tildeSR_s α θ)

private lemma exists_C2_bound_on_closedBall {P F : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [FiniteDimensional ℝ P] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {θs : P} {r₀ : ℝ} (hr₀ : 0 < r₀) {φ : P → F}
    (hcd : ∀ θ ∈ ball θs (2 * r₀), ContDiffAt ℝ 2 φ θ) :
    ∃ M ≥ 1, (∀ θ ∈ closedBall θs r₀,
        ‖φ θ‖ ≤ M ∧ ‖fderiv ℝ φ θ‖ ≤ M ∧ ‖fderiv ℝ (fderiv ℝ φ) θ‖ ≤ M) ∧
      (∀ θ₁ ∈ closedBall θs r₀, ∀ θ₂ ∈ closedBall θs r₀,
        ‖φ θ₁ - φ θ₂‖ ≤ M * ‖θ₁ - θ₂‖ ∧
        ‖fderiv ℝ φ θ₁ - fderiv ℝ φ θ₂‖ ≤ M * ‖θ₁ - θ₂‖) := by
  have hsub : closedBall θs r₀ ⊆ ball θs (2 * r₀) := fun θ hθ => by
    rw [mem_closedBall] at hθ; rw [mem_ball]; linarith
  have hK : IsCompact (closedBall θs r₀) := isCompact_closedBall θs r₀
  have hc0 : ContinuousOn (fun θ => ‖φ θ‖) (closedBall θs r₀) := fun θ hθ =>
    (hcd θ (hsub hθ)).continuousAt.norm.continuousWithinAt
  have hc1 : ContinuousOn (fun θ => ‖fderiv ℝ φ θ‖) (closedBall θs r₀) := fun θ hθ =>
    ((hcd θ (hsub hθ)).fderiv_right (m := 1) (by norm_num)).continuousAt.norm.continuousWithinAt
  have hc2 : ContinuousOn (fun θ => ‖fderiv ℝ (fderiv ℝ φ) θ‖) (closedBall θs r₀) := fun θ hθ =>
    (((hcd θ (hsub hθ)).fderiv_right (m := 1) (by norm_num)).fderiv_right (m := 0) (by norm_num)).continuousAt.norm.continuousWithinAt
  obtain ⟨M0, hM0⟩ := hK.exists_bound_of_continuousOn hc0
  obtain ⟨M1, hM1⟩ := hK.exists_bound_of_continuousOn hc1
  obtain ⟨M2, hM2⟩ := hK.exists_bound_of_continuousOn hc2
  set M := max 1 (max M0 (max M1 M2))
  have hbd : ∀ θ ∈ closedBall θs r₀,
      ‖φ θ‖ ≤ M ∧ ‖fderiv ℝ φ θ‖ ≤ M ∧ ‖fderiv ℝ (fderiv ℝ φ) θ‖ ≤ M := fun θ hθ => by
    have h0 : ‖φ θ‖ ≤ M0 := by simpa [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] using hM0 θ hθ
    have h1 : ‖fderiv ℝ φ θ‖ ≤ M1 := by simpa [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] using hM1 θ hθ
    have h2 : ‖fderiv ℝ (fderiv ℝ φ) θ‖ ≤ M2 := by
      simpa [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] using hM2 θ hθ
    exact ⟨h0.trans ((le_max_left _ _).trans (le_max_right _ _)),
      h1.trans (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)),
      h2.trans (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _))⟩
  refine ⟨M, le_max_left _ _, hbd, fun θ₁ hθ₁ θ₂ hθ₂ => ⟨?_, ?_⟩⟩
  · exact (convex_closedBall θs r₀).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun θ hθ => ((hcd θ (hsub hθ)).differentiableAt (by norm_num)).hasFDerivAt.hasFDerivWithinAt)
      (fun θ hθ => (hbd θ hθ).2.1) hθ₂ hθ₁
  · exact (convex_closedBall θs r₀).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun θ hθ => (((hcd θ (hsub hθ)).fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt.hasFDerivWithinAt)
      (fun θ hθ => (hbd θ hθ).2.2) hθ₂ hθ₁

/-- Uniform bounds and Lipschitz constants on `Bmap, Amap, SLmap, SRmap` and their derivatives on
`closedBall (thetaStar S) r₀`. -/
theorem exists_smooth_bounds {Q : Est.Consts ι κ} {FL : RowSide ΞL K} {FR : RowSide ΞR K}
    {PL : Measure ΞL} {PR : Measure ΞR} (S : PopSol Q FL FR PL PR)
    {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hball : ∀ θ ∈ ball (thetaStar S) (2 * r₀),
      (Matrix.of θ.1.1).PosDef ∧ (Matrix.of θ.2.1.1).PosDef ∧
      ‖(2 : ℝ) • symCLM (tildeSL_s Q.α θ) - mclm (S.tL : Matrix K K ℝ)‖ ≤ Q.μ / 2 ∧
      ‖(2 : ℝ) • symCLM (tildeSR_s Q.α θ) - mclm (S.tR : Matrix K K ℝ)‖ ≤ Q.μ / 2) :
    ∃ M ≥ 1, (∀ θ ∈ closedBall (thetaStar S) r₀,
        (‖Bmap θ‖ ≤ M ∧ ‖fderiv ℝ Bmap θ‖ ≤ M) ∧
        (‖Amap Q.α θ‖ ≤ M ∧ ‖fderiv ℝ (Amap Q.α) θ‖ ≤ M) ∧
        (‖SLmap Q.α θ‖ ≤ M ∧ ‖fderiv ℝ (SLmap Q.α) θ‖ ≤ M) ∧
        (‖SRmap Q.α θ‖ ≤ M ∧ ‖fderiv ℝ (SRmap Q.α) θ‖ ≤ M)) ∧
      (∀ θ₁ ∈ closedBall (thetaStar S) r₀, ∀ θ₂ ∈ closedBall (thetaStar S) r₀,
        (‖Bmap θ₁ - Bmap θ₂‖ ≤ M * ‖θ₁ - θ₂‖ ∧ ‖fderiv ℝ Bmap θ₁ - fderiv ℝ Bmap θ₂‖ ≤ M * ‖θ₁ - θ₂‖) ∧
        (‖Amap Q.α θ₁ - Amap Q.α θ₂‖ ≤ M * ‖θ₁ - θ₂‖ ∧ ‖fderiv ℝ (Amap Q.α) θ₁ - fderiv ℝ (Amap Q.α) θ₂‖ ≤ M * ‖θ₁ - θ₂‖) ∧
        (‖SLmap Q.α θ₁ - SLmap Q.α θ₂‖ ≤ M * ‖θ₁ - θ₂‖ ∧ ‖fderiv ℝ (SLmap Q.α) θ₁ - fderiv ℝ (SLmap Q.α) θ₂‖ ≤ M * ‖θ₁ - θ₂‖) ∧
        (‖SRmap Q.α θ₁ - SRmap Q.α θ₂‖ ≤ M * ‖θ₁ - θ₂‖ ∧ ‖fderiv ℝ (SRmap Q.α) θ₁ - fderiv ℝ (SRmap Q.α) θ₂‖ ≤ M * ‖θ₁ - θ₂‖)) := by
  have hB : ∀ θ ∈ ball (thetaStar S) (2 * r₀), ContDiffAt ℝ 2 (Bmap (K := K)) θ := fun θ hθ => by
    have h1 : ContDiffAt ℝ (⊤ : WithTop ℕ∞) (fun θ' : ColSpace K => matSqrtSym θ'.2.1) θ :=
      (contDiffAt_matSqrtSym (hball θ hθ).2.1).comp θ (contDiff_fst.comp contDiff_snd).contDiffAt
    have h2 : ContDiffAt ℝ (⊤ : WithTop ℕ∞) (Bmap (K := K)) θ :=
      ContDiffAt.comp (g := symCLM (K := K)) (f := fun θ' : ColSpace K => matSqrtSym θ'.2.1)
        θ (contDiff_symCLM (K := K)).contDiffAt h1
    exact h2.of_le (by simp : (2 : WithTop ℕ∞) ≤ ⊤)
  have hA : ∀ θ ∈ ball (thetaStar S) (2 * r₀), ContDiffAt ℝ 2 (Amap (K := K) Q.α) θ := fun θ hθ => by
    have h1 : ContDiffAt ℝ (⊤ : WithTop ℕ∞) (fun θ' : ColSpace K => matSqrtSym θ'.1) θ :=
      (contDiffAt_matSqrtSym (hball θ hθ).1).comp θ contDiffAt_fst
    have h2 : ContDiffAt ℝ (⊤ : WithTop ℕ∞) (Amap (K := K) Q.α) θ :=
      (ContDiffAt.comp (g := symCLM (K := K)) (f := fun θ' : ColSpace K => matSqrtSym θ'.1)
        θ (contDiff_symCLM (K := K)).contDiffAt h1).const_smul (Real.sqrt Q.α)
    exact h2.of_le (by simp : (2 : WithTop ℕ∞) ≤ ⊤)
  have hSL : ∀ θ ∈ ball (thetaStar S) (2 * r₀), ContDiffAt ℝ 2 (SLmap (K := K) Q.α) θ := fun θ hθ => by
    have h2 : ContDiffAt ℝ (⊤ : WithTop ℕ∞) (SLmap (K := K) Q.α) θ :=
      (ContDiffAt.comp (g := symCLM (K := K)) (f := tildeSL_s Q.α)
        θ (contDiff_symCLM (K := K)).contDiffAt (contDiffAt_tildeSL_s Q.α (hball θ hθ).1)).const_smul (2 : ℝ)
    exact h2.of_le (by simp : (2 : WithTop ℕ∞) ≤ ⊤)
  have hSR : ∀ θ ∈ ball (thetaStar S) (2 * r₀), ContDiffAt ℝ 2 (SRmap (K := K) Q.α) θ := fun θ hθ => by
    have h2 : ContDiffAt ℝ (⊤ : WithTop ℕ∞) (SRmap (K := K) Q.α) θ :=
      (ContDiffAt.comp (g := symCLM (K := K)) (f := tildeSR_s Q.α)
        θ (contDiff_symCLM (K := K)).contDiffAt (contDiffAt_tildeSR_s Q.α (hball θ hθ).2.1)).const_smul (2 : ℝ)
    exact h2.of_le (by simp : (2 : WithTop ℕ∞) ≤ ⊤)
  obtain ⟨MB, hMB1, hMB, hMBl⟩ := exists_C2_bound_on_closedBall hr₀ hB
  obtain ⟨MA, hMA1, hMA, hMAl⟩ := exists_C2_bound_on_closedBall hr₀ hA
  obtain ⟨ML, hML1, hML, hMLl⟩ := exists_C2_bound_on_closedBall hr₀ hSL
  obtain ⟨MR, hMR1, hMR, hMRl⟩ := exists_C2_bound_on_closedBall hr₀ hSR
  set M := max MB (max MA (max ML MR))
  have hMB_le : MB ≤ M := le_max_left _ _
  have hMA_le : MA ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have hML_le : ML ≤ M := ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have hMR_le : MR ≤ M := ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  refine ⟨M, hMB1.trans hMB_le, fun θ hθ => ⟨⟨(hMB θ hθ).1.trans hMB_le, (hMB θ hθ).2.1.trans hMB_le⟩,
    ⟨(hMA θ hθ).1.trans hMA_le, (hMA θ hθ).2.1.trans hMA_le⟩,
    ⟨(hML θ hθ).1.trans hML_le, (hML θ hθ).2.1.trans hML_le⟩,
    ⟨(hMR θ hθ).1.trans hMR_le, (hMR θ hθ).2.1.trans hMR_le⟩⟩,
    fun θ₁ hθ₁ θ₂ hθ₂ => ⟨⟨(hMBl θ₁ hθ₁ θ₂ hθ₂).1.trans (mul_le_mul_of_nonneg_right hMB_le (norm_nonneg _)),
      (hMBl θ₁ hθ₁ θ₂ hθ₂).2.trans (mul_le_mul_of_nonneg_right hMB_le (norm_nonneg _))⟩,
    ⟨(hMAl θ₁ hθ₁ θ₂ hθ₂).1.trans (mul_le_mul_of_nonneg_right hMA_le (norm_nonneg _)),
      (hMAl θ₁ hθ₁ θ₂ hθ₂).2.trans (mul_le_mul_of_nonneg_right hMA_le (norm_nonneg _))⟩,
    ⟨(hMLl θ₁ hθ₁ θ₂ hθ₂).1.trans (mul_le_mul_of_nonneg_right hML_le (norm_nonneg _)),
      (hMLl θ₁ hθ₁ θ₂ hθ₂).2.trans (mul_le_mul_of_nonneg_right hML_le (norm_nonneg _))⟩,
    ⟨(hMRl θ₁ hθ₁ θ₂ hθ₂).1.trans (mul_le_mul_of_nonneg_right hMR_le (norm_nonneg _)),
      (hMRl θ₁ hθ₁ θ₂ hθ₂).2.trans (mul_le_mul_of_nonneg_right hMR_le (norm_nonneg _))⟩⟩⟩

/-- Partial derivative `pdθ` of `rowFieldL`:
`dθ ↦ FL.J (fderiv ℝ Bmap θ dθ h + fderiv ℝ (SLmap α) θ dθ ℓ)`. -/
lemma pdθ_rowFieldL_apply {Q : Est.Consts ι κ} {FL : RowSide ΞL K} {FR : RowSide ΞR K}
    {PL : Measure ΞL} {PR : Measure ΞR} (S : PopSol Q FL FR PL PR) (H : PopHyp Q FL FR PL PR)
    {r₀ : ℝ}
    (hball : ∀ θ ∈ ball (thetaStar S) (2 * r₀),
      (Matrix.of θ.1.1).PosDef ∧ (Matrix.of θ.2.1.1).PosDef ∧
      ‖(2 : ℝ) • symCLM (tildeSL_s Q.α θ) - mclm (S.tL : Matrix K K ℝ)‖ ≤ Q.μ / 2 ∧
      ‖(2 : ℝ) • symCLM (tildeSR_s Q.α θ) - mclm (S.tR : Matrix K K ℝ)‖ ≤ Q.μ / 2)
    (ξ : ΞL) (h : EK) {θ : ColSpace K} (hθ : θ ∈ ball (thetaStar S) (2 * r₀)) (ℓ : EK) (dθ : ColSpace K) :
    pdθ (rowFieldL Q.α FL ξ h) θ ℓ dθ =
      FL.J (fderiv ℝ (Bmap (K := K)) θ dθ h + fderiv ℝ (SLmap (K := K) Q.α) θ dθ ℓ) := by
  have hcd := contDiffOn_rowFieldL S H hball ξ h
  have hmem : (θ, ℓ) ∈ ball (thetaStar S) (2 * r₀) ×ˢ Set.univ := ⟨hθ, Set.mem_univ ℓ⟩
  have hGdiff : DifferentiableAt ℝ (rowFieldL Q.α FL ξ h) (θ, ℓ) :=
    (hcd.contDiffAt ((isOpen_ball.prod isOpen_univ).mem_nhds hmem)).differentiableAt (by norm_num)
  have hBdiff : DifferentiableAt ℝ (Bmap (K := K)) θ := by
    have h1 : ContDiffAt ℝ (⊤ : WithTop ℕ∞) (fun θ' : ColSpace K => matSqrtSym θ'.2.1) θ :=
      (contDiffAt_matSqrtSym (hball θ hθ).2.1).comp θ (contDiff_fst.comp contDiff_snd).contDiffAt
    have h2 : ContDiffAt ℝ (⊤ : WithTop ℕ∞) (Bmap (K := K)) θ :=
      ContDiffAt.comp (g := symCLM (K := K)) (f := fun θ' : ColSpace K => matSqrtSym θ'.2.1)
        θ (contDiff_symCLM (K := K)).contDiffAt h1
    exact h2.differentiableAt (by simp)
  have hSdiff : DifferentiableAt ℝ (SLmap (K := K) Q.α) θ := by
    have h2 : ContDiffAt ℝ (⊤ : WithTop ℕ∞) (SLmap (K := K) Q.α) θ :=
      (ContDiffAt.comp (g := symCLM (K := K)) (f := tildeSL_s Q.α)
        θ (contDiff_symCLM (K := K)).contDiffAt (contDiffAt_tildeSL_s Q.α (hball θ hθ).1)).const_smul (2 : ℝ)
    exact h2.differentiableAt (by simp)
  have h1 : HasFDerivAt (fun θ' => rowFieldL Q.α FL ξ h (θ', ℓ))
      (FL.J.comp (((ContinuousLinearMap.apply ℝ EK h).comp (fderiv ℝ (Bmap (K := K)) θ)) +
        ((ContinuousLinearMap.apply ℝ EK ℓ).comp (fderiv ℝ (SLmap (K := K) Q.α) θ)))) θ := by
    have hB' : HasFDerivAt (fun θ' => Bmap θ' h)
        ((ContinuousLinearMap.apply ℝ EK h).comp (fderiv ℝ (Bmap (K := K)) θ)) θ :=
      (ContinuousLinearMap.apply ℝ EK h).hasFDerivAt.comp θ hBdiff.hasFDerivAt
    have hS' : HasFDerivAt (fun θ' => SLmap Q.α θ' ℓ)
        ((ContinuousLinearMap.apply ℝ EK ℓ).comp (fderiv ℝ (SLmap (K := K) Q.α) θ)) θ :=
      (ContinuousLinearMap.apply ℝ EK ℓ).hasFDerivAt.comp θ hSdiff.hasFDerivAt
    have hsum := ((hasFDerivAt_const (FL.g ξ ℓ) θ).add hB').add hS'
    rw [zero_add] at hsum
    exact FL.J.hasFDerivAt.comp θ hsum
  have h2 : HasFDerivAt (fun θ' => rowFieldL Q.α FL ξ h (θ', ℓ)) (pdθ (rowFieldL Q.α FL ξ h) θ ℓ) θ :=
    HasFDerivAt.comp (g := rowFieldL Q.α FL ξ h) θ hGdiff.hasFDerivAt (hasFDerivAt_prodMk_left (𝕜 := ℝ) θ ℓ)
  have heq := h2.unique h1
  simpa using congrArg (fun T : ColSpace K →L[ℝ] EK => T dθ) heq

/-- Partial derivative `pdθ` of `rowFieldR`:
`dθ ↦ FR.J (fderiv ℝ (Amap α) θ dθ g + fderiv ℝ (SRmap α) θ dθ ρ)`. -/
lemma pdθ_rowFieldR_apply {Q : Est.Consts ι κ} {FL : RowSide ΞL K} {FR : RowSide ΞR K}
    {PL : Measure ΞL} {PR : Measure ΞR} (S : PopSol Q FL FR PL PR) (H : PopHyp Q FL FR PL PR)
    {r₀ : ℝ}
    (hball : ∀ θ ∈ ball (thetaStar S) (2 * r₀),
      (Matrix.of θ.1.1).PosDef ∧ (Matrix.of θ.2.1.1).PosDef ∧
      ‖(2 : ℝ) • symCLM (tildeSL_s Q.α θ) - mclm (S.tL : Matrix K K ℝ)‖ ≤ Q.μ / 2 ∧
      ‖(2 : ℝ) • symCLM (tildeSR_s Q.α θ) - mclm (S.tR : Matrix K K ℝ)‖ ≤ Q.μ / 2)
    (ς : ΞR) (g : EK) {θ : ColSpace K} (hθ : θ ∈ ball (thetaStar S) (2 * r₀)) (ρ : EK) (dθ : ColSpace K) :
    pdθ (rowFieldR Q.α FR ς g) θ ρ dθ =
      FR.J (fderiv ℝ (Amap (K := K) Q.α) θ dθ g + fderiv ℝ (SRmap (K := K) Q.α) θ dθ ρ) := by
  have hcd := contDiffOn_rowFieldR S H hball ς g
  have hmem : (θ, ρ) ∈ ball (thetaStar S) (2 * r₀) ×ˢ Set.univ := ⟨hθ, Set.mem_univ ρ⟩
  have hGdiff : DifferentiableAt ℝ (rowFieldR Q.α FR ς g) (θ, ρ) :=
    (hcd.contDiffAt ((isOpen_ball.prod isOpen_univ).mem_nhds hmem)).differentiableAt (by norm_num)
  have hAdiff : DifferentiableAt ℝ (Amap (K := K) Q.α) θ :=
    ((((contDiff_symCLM (K := K)).contDiffAt.comp θ
      ((contDiffAt_matSqrtSym (hball θ hθ).1).comp θ contDiffAt_fst)).const_smul (Real.sqrt Q.α))).differentiableAt (by simp)
  have hSdiff : DifferentiableAt ℝ (SRmap (K := K) Q.α) θ :=
    ((((contDiff_symCLM (K := K)).contDiffAt.comp θ (contDiffAt_tildeSR_s Q.α (hball θ hθ).2.1)).const_smul (2 : ℝ))).differentiableAt (by simp)
  have h1 : HasFDerivAt (fun θ' => rowFieldR Q.α FR ς g (θ', ρ))
      (FR.J.comp (((ContinuousLinearMap.apply ℝ EK g).comp (fderiv ℝ (Amap (K := K) Q.α) θ)) +
        ((ContinuousLinearMap.apply ℝ EK ρ).comp (fderiv ℝ (SRmap (K := K) Q.α) θ)))) θ := by
    have hA' : HasFDerivAt (fun θ' => Amap Q.α θ' g)
        ((ContinuousLinearMap.apply ℝ EK g).comp (fderiv ℝ (Amap (K := K) Q.α) θ)) θ :=
      (ContinuousLinearMap.apply ℝ EK g).hasFDerivAt.comp θ hAdiff.hasFDerivAt
    have hS' : HasFDerivAt (fun θ' => SRmap Q.α θ' ρ)
        ((ContinuousLinearMap.apply ℝ EK ρ).comp (fderiv ℝ (SRmap (K := K) Q.α) θ)) θ :=
      (ContinuousLinearMap.apply ℝ EK ρ).hasFDerivAt.comp θ hSdiff.hasFDerivAt
    have hsum := ((hasFDerivAt_const (FR.g ς ρ) θ).add hA').add hS'
    rw [zero_add] at hsum
    exact FR.J.hasFDerivAt.comp θ hsum
  have h2 : HasFDerivAt (fun θ' => rowFieldR Q.α FR ς g (θ', ρ)) (pdθ (rowFieldR Q.α FR ς g) θ ρ) θ :=
    HasFDerivAt.comp (g := rowFieldR Q.α FR ς g) θ hGdiff.hasFDerivAt (hasFDerivAt_prodMk_left (𝕜 := ℝ) θ ρ)
  have heq := h2.unique h1
  simpa using congrArg (fun T : ColSpace K →L[ℝ] EK => T dθ) heq

/-- **Uniform polynomial bounds on `rowSolL`, `D_θ rowSolL`, and their Lipschitz constants**
on `closedBall (thetaStar S) r₀`. -/
theorem rowSolL_bounds {Q : Est.Consts ι κ} {FL : RowSide ΞL K} {FR : RowSide ΞR K}
    {PL : Measure ΞL} {PR : Measure ΞR} (S : PopSol Q FL FR PL PR) (H : PopHyp Q FL FR PL PR)
    {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hball : ∀ θ ∈ ball (thetaStar S) (2 * r₀),
      (Matrix.of θ.1.1).PosDef ∧ (Matrix.of θ.2.1.1).PosDef ∧
      ‖(2 : ℝ) • symCLM (tildeSL_s Q.α θ) - mclm (S.tL : Matrix K K ℝ)‖ ≤ Q.μ / 2 ∧
      ‖(2 : ℝ) • symCLM (tildeSR_s Q.α θ) - mclm (S.tR : Matrix K K ℝ)‖ ≤ Q.μ / 2) :
    ∃ C₀ ≥ 0, ∃ C₁ ≥ 0, ∃ C₂ ≥ 0, ∀ (ξ : ΞL) (h : EK),
      let RL := 1 + ‖FL.g ξ 0‖ + ‖h‖
      (∀ θ ∈ closedBall (thetaStar S) r₀,
        ‖rowSolL Q.α FL ξ h θ‖ ≤ C₀ * RL ∧
        ‖fderiv ℝ (rowSolL Q.α FL ξ h) θ‖ ≤ C₁ * RL) ∧
      (∀ θ₁ ∈ closedBall (thetaStar S) r₀, ∀ θ₂ ∈ closedBall (thetaStar S) r₀,
        ‖rowSolL Q.α FL ξ h θ₁ - rowSolL Q.α FL ξ h θ₂‖ ≤ C₁ * RL * ‖θ₁ - θ₂‖ ∧
        ‖fderiv ℝ (rowSolL Q.α FL ξ h) θ₁ - fderiv ℝ (rowSolL Q.α FL ξ h) θ₂‖ ≤
          C₂ * RL ^ 2 * ‖θ₁ - θ₂‖) := by
  obtain ⟨M, hM1, hM, hMl⟩ := exists_smooth_bounds S hr₀ hball
  have hsub : closedBall (thetaStar S) r₀ ⊆ ball (thetaStar S) (2 * r₀) := fun θ hθ => by
    rw [mem_closedBall] at hθ; rw [mem_ball]; linarith
  have hμ0 : 0 < Q.μ := Q.hμ
  have hμ2 : 0 < Q.μ / 2 := half_pos Q.hμ
  have hM0 : 0 ≤ M := by linarith
  have hc3 : 0 ≤ Q.c₃ := Q.hc₃
  set C₀ := (2 / Q.μ) * M
  set C₁ := (2 / Q.μ) * M * (1 + C₀)
  set C₂ := (2 / Q.μ) * (M * (1 + C₀ + C₁)) + (2 / Q.μ) * (Q.c₃ * C₁ + M) * C₁
  refine ⟨C₀, by positivity, C₁, by positivity, C₂, by positivity, fun ξ h => ?_⟩
  intro RL
  have hRL1 : 1 ≤ RL := by simp only [RL]; linarith [norm_nonneg (FL.g ξ 0), norm_nonneg h]
  have hRL0 : 0 ≤ RL := by linarith
  have hcd_sol := rowSolL_contDiffOn S H hball ξ h
  have hdiff_g : Differentiable ℝ (FL.g ξ) := (H.regL.hc ξ).differentiable (by norm_num)
  have hdiff_dg : Differentiable ℝ (fderiv ℝ (FL.g ξ)) :=
    ((H.regL.hc ξ).fderiv_right (m := 2) (by norm_num)).differentiable (by norm_num)
  have h0 : ∀ θ ∈ closedBall (thetaStar S) r₀, ‖rowSolL Q.α FL ξ h θ‖ ≤ C₀ * RL := fun θ hθ => by
    have hsp := (rowSolL_spec S H (hball θ (hsub hθ)).2.2.1 ξ h).2.2
    have hval : ‖rowFieldL Q.α FL ξ h (θ, 0)‖ ≤ M * RL := by
      have h1 : rowFieldL Q.α FL ξ h (θ, 0) = FL.J (FL.g ξ 0 + Bmap θ h) := by
        simp [rowFieldL, Bmap]
      have hBh : ‖Bmap θ h‖ ≤ M * ‖h‖ :=
        ((Bmap θ).le_opNorm h).trans (mul_le_mul_of_nonneg_right (hM θ hθ).1.1 (norm_nonneg h))
      rw [h1]
      calc ‖FL.J (FL.g ξ 0 + Bmap θ h)‖ ≤ ‖FL.g ξ 0 + Bmap θ h‖ := FL.hJ _
        _ ≤ ‖FL.g ξ 0‖ + ‖Bmap θ h‖ := norm_add_le _ _
        _ ≤ ‖FL.g ξ 0‖ + M * ‖h‖ := by linarith
        _ ≤ M * (1 + ‖FL.g ξ 0‖ + ‖h‖) := by nlinarith [norm_nonneg (FL.g ξ 0), norm_nonneg h]
    calc ‖rowSolL Q.α FL ξ h θ‖ ≤ ‖rowFieldL Q.α FL ξ h (θ, 0)‖ / (Q.μ / 2) := hsp
      _ ≤ (M * RL) / (Q.μ / 2) := div_le_div_of_nonneg_right hval hμ2.le
      _ = C₀ * RL := by simp only [C₀]; ring
  have hpdθ_bd : ∀ θ ∈ closedBall (thetaStar S) r₀,
      ‖pdθ (rowFieldL Q.α FL ξ h) θ (rowSolL Q.α FL ξ h θ)‖ ≤ M * (1 + C₀) * RL := fun θ hθ => by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun dθ => ?_
    rw [pdθ_rowFieldL_apply S H hball ξ h (hsub hθ)]
    have hB1 := (hM θ hθ).1.2
    have hS1 := (hM θ hθ).2.2.1.2
    have hℓ := h0 θ hθ
    calc ‖FL.J (fderiv ℝ (Bmap (K := K)) θ dθ h + fderiv ℝ (SLmap (K := K) Q.α) θ dθ (rowSolL Q.α FL ξ h θ))‖
        ≤ ‖fderiv ℝ (Bmap (K := K)) θ dθ h + fderiv ℝ (SLmap (K := K) Q.α) θ dθ (rowSolL Q.α FL ξ h θ)‖ := FL.hJ _
      _ ≤ ‖fderiv ℝ (Bmap (K := K)) θ dθ h‖ + ‖fderiv ℝ (SLmap (K := K) Q.α) θ dθ (rowSolL Q.α FL ξ h θ)‖ := norm_add_le _ _
      _ ≤ (‖fderiv ℝ (Bmap (K := K)) θ‖ * ‖dθ‖) * ‖h‖ +
          (‖fderiv ℝ (SLmap (K := K) Q.α) θ‖ * ‖dθ‖) * ‖rowSolL Q.α FL ξ h θ‖ := by
          gcongr
          · exact ((fderiv ℝ (Bmap (K := K)) θ dθ).le_opNorm h).trans
              (mul_le_mul_of_nonneg_right ((fderiv ℝ (Bmap (K := K)) θ).le_opNorm dθ) (norm_nonneg h))
          · exact ((fderiv ℝ (SLmap (K := K) Q.α) θ dθ).le_opNorm _).trans
              (mul_le_mul_of_nonneg_right ((fderiv ℝ (SLmap (K := K) Q.α) θ).le_opNorm dθ) (norm_nonneg _))
      _ ≤ (M * ‖dθ‖) * RL + (M * ‖dθ‖) * (C₀ * RL) := by
          gcongr
          · simp only [RL]; linarith [norm_nonneg (FL.g ξ 0)]
      _ = M * (1 + C₀) * RL * ‖dθ‖ := by ring
  have hpx_eq : ∀ θ ∈ closedBall (thetaStar S) r₀, ∀ ℓ,
      pdx (rowFieldL Q.α FL ξ h) θ ℓ =
        FL.J.comp (fderiv ℝ (FL.g ξ) ℓ + SLmap Q.α θ) := fun θ hθ ℓ => by
    have hcd := contDiffOn_rowFieldL S H hball ξ h
    have hmem : (θ, ℓ) ∈ ball (thetaStar S) (2 * r₀) ×ˢ Set.univ := ⟨hsub hθ, Set.mem_univ ℓ⟩
    have hGdiff : DifferentiableAt ℝ (rowFieldL Q.α FL ξ h) (θ, ℓ) :=
      (hcd.contDiffAt ((isOpen_ball.prod isOpen_univ).mem_nhds hmem)).differentiableAt (by norm_num)
    exact (hGdiff.hasFDerivAt.comp ℓ (hasFDerivAt_prodMk_right θ ℓ)).unique
      (hasFDerivAt_rowFieldL_x Q.α FL ξ h hdiff_g θ ℓ)
  have hinv_bd : ∀ θ ∈ closedBall (thetaStar S) r₀, ∀ ℓ,
      ‖(pdx (rowFieldL Q.α FL ξ h) θ ℓ).inverse‖ ≤ 2 / Q.μ := fun θ hθ ℓ => by
    have hpos : ∀ w, (Q.μ / 2) * ‖w‖ ^ 2 ≤ ⟪pdx (rowFieldL Q.α FL ξ h) θ ℓ w, w⟫ := fun w => by
      rw [hpx_eq θ hθ ℓ]
      exact rowFieldL_strongMono S H (hball θ (hsub hθ)).2.2.1 ξ h ℓ w
    have := norm_inverse_le_of_strongMono hμ2 hpos
    rwa [inv_div] at this
  have hinv_is : ∀ θ ∈ closedBall (thetaStar S) r₀, ∀ ℓ,
      (pdx (rowFieldL Q.α FL ξ h) θ ℓ).IsInvertible := fun θ hθ ℓ =>
    isInvertible_of_injective fun w₁ w₂ heq => by
      have h0 : pdx (rowFieldL Q.α FL ξ h) θ ℓ (w₁ - w₂) = 0 := by rw [map_sub, heq, sub_self]
      have hpos : (Q.μ / 2) * ‖w₁ - w₂‖ ^ 2 ≤ ⟪pdx (rowFieldL Q.α FL ξ h) θ ℓ (w₁ - w₂), w₁ - w₂⟫ := by
        rw [hpx_eq θ hθ ℓ]; exact rowFieldL_strongMono S H (hball θ (hsub hθ)).2.2.1 ξ h ℓ (w₁ - w₂)
      rw [h0, inner_zero_left] at hpos
      have : ‖w₁ - w₂‖ ^ 2 ≤ 0 := by nlinarith
      exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (w₁ - w₂)]))
  have h1 : ∀ θ ∈ closedBall (thetaStar S) r₀, ‖fderiv ℝ (rowSolL Q.α FL ξ h) θ‖ ≤ C₁ * RL := fun θ hθ => by
    rw [(hcd_sol.2 θ (hsub hθ)).fderiv, norm_neg]
    calc ‖(pdx (rowFieldL Q.α FL ξ h) θ (rowSolL Q.α FL ξ h θ)).inverse ∘L
            pdθ (rowFieldL Q.α FL ξ h) θ (rowSolL Q.α FL ξ h θ)‖
        ≤ ‖(pdx (rowFieldL Q.α FL ξ h) θ (rowSolL Q.α FL ξ h θ)).inverse‖ *
          ‖pdθ (rowFieldL Q.α FL ξ h) θ (rowSolL Q.α FL ξ h θ)‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ (2 / Q.μ) * (M * (1 + C₀) * RL) :=
          mul_le_mul (hinv_bd θ hθ _) (hpdθ_bd θ hθ) (norm_nonneg _) (by positivity)
      _ = C₁ * RL := by simp only [C₁]; ring
  have hlip : ∀ θ₁ ∈ closedBall (thetaStar S) r₀, ∀ θ₂ ∈ closedBall (thetaStar S) r₀,
      ‖rowSolL Q.α FL ξ h θ₁ - rowSolL Q.α FL ξ h θ₂‖ ≤ C₁ * RL * ‖θ₁ - θ₂‖ := fun θ₁ hθ₁ θ₂ hθ₂ =>
    (convex_closedBall (thetaStar S) r₀).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun θ hθ => (hcd_sol.2 θ (hsub hθ)).hasFDerivWithinAt)
      (fun θ hθ => by rw [← (hcd_sol.2 θ (hsub hθ)).fderiv]; exact h1 θ hθ) hθ₂ hθ₁
  refine ⟨fun θ hθ => ⟨h0 θ hθ, h1 θ hθ⟩, fun θ₁ hθ₁ θ₂ hθ₂ => ⟨hlip θ₁ hθ₁ θ₂ hθ₂, ?_⟩⟩
  rw [(hcd_sol.2 θ₁ (hsub hθ₁)).fderiv, (hcd_sol.2 θ₂ (hsub hθ₂)).fderiv, neg_sub_neg, norm_sub_rev]
  set A₁ := pdx (rowFieldL Q.α FL ξ h) θ₁ (rowSolL Q.α FL ξ h θ₁)
  set A₂ := pdx (rowFieldL Q.α FL ξ h) θ₂ (rowSolL Q.α FL ξ h θ₂)
  set B₁ := pdθ (rowFieldL Q.α FL ξ h) θ₁ (rowSolL Q.α FL ξ h θ₁)
  set B₂ := pdθ (rowFieldL Q.α FL ξ h) θ₂ (rowSolL Q.α FL ξ h θ₂)
  rw [inv_comp_sub_inv_comp (hinv_is θ₁ hθ₁ _) (hinv_is θ₂ hθ₂ _)]
  have hSL_lip : ‖SLmap Q.α θ₂ - SLmap Q.α θ₁‖ ≤ M * ‖θ₁ - θ₂‖ := by
    rw [norm_sub_rev]; exact (hMl θ₁ hθ₁ θ₂ hθ₂).2.2.1.1
  have hdB_lip : ‖fderiv ℝ (Bmap (K := K)) θ₁ - fderiv ℝ (Bmap (K := K)) θ₂‖ ≤ M * ‖θ₁ - θ₂‖ :=
    (hMl θ₁ hθ₁ θ₂ hθ₂).1.2
  have hdS_lip : ‖fderiv ℝ (SLmap (K := K) Q.α) θ₁ - fderiv ℝ (SLmap (K := K) Q.α) θ₂‖ ≤ M * ‖θ₁ - θ₂‖ :=
    (hMl θ₁ hθ₁ θ₂ hθ₂).2.2.1.2
  have hA_diff : ‖A₂ - A₁‖ ≤ (Q.c₃ * C₁ + M) * RL * ‖θ₁ - θ₂‖ := by
    have hdg : ‖fderiv ℝ (FL.g ξ) (rowSolL Q.α FL ξ h θ₂) - fderiv ℝ (FL.g ξ) (rowSolL Q.α FL ξ h θ₁)‖ ≤
        Q.c₃ * ‖rowSolL Q.α FL ξ h θ₂ - rowSolL Q.α FL ξ h θ₁‖ :=
      convex_univ.norm_image_sub_le_of_norm_fderiv_le (fun y _ => hdiff_dg y)
        (fun y _ => H.regL.h3 ξ y) (Set.mem_univ _) (Set.mem_univ _)
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w => ?_
    have heq : (A₂ - A₁) w = FL.J ((fderiv ℝ (FL.g ξ) (rowSolL Q.α FL ξ h θ₂) -
        fderiv ℝ (FL.g ξ) (rowSolL Q.α FL ξ h θ₁)) w + (SLmap Q.α θ₂ - SLmap Q.α θ₁) w) := by
      simp only [A₁, A₂, sub_apply, hpx_eq θ₁ hθ₁, hpx_eq θ₂ hθ₂,
        ContinuousLinearMap.comp_apply, add_apply, ← map_sub, ← map_add]
      congr 1; abel
    rw [heq]
    have hℓ_lip : ‖rowSolL Q.α FL ξ h θ₂ - rowSolL Q.α FL ξ h θ₁‖ ≤ C₁ * RL * ‖θ₁ - θ₂‖ := by
      rw [norm_sub_rev]; exact hlip θ₁ hθ₁ θ₂ hθ₂
    have hMRL : M * ‖θ₁ - θ₂‖ ≤ M * RL * ‖θ₁ - θ₂‖ :=
      mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hM0 hRL1) (norm_nonneg _)
    calc ‖FL.J ((fderiv ℝ (FL.g ξ) (rowSolL Q.α FL ξ h θ₂) -
            fderiv ℝ (FL.g ξ) (rowSolL Q.α FL ξ h θ₁)) w + (SLmap Q.α θ₂ - SLmap Q.α θ₁) w)‖
        ≤ ‖(fderiv ℝ (FL.g ξ) (rowSolL Q.α FL ξ h θ₂) -
            fderiv ℝ (FL.g ξ) (rowSolL Q.α FL ξ h θ₁)) w + (SLmap Q.α θ₂ - SLmap Q.α θ₁) w‖ := FL.hJ _
      _ ≤ ‖(fderiv ℝ (FL.g ξ) (rowSolL Q.α FL ξ h θ₂) -
            fderiv ℝ (FL.g ξ) (rowSolL Q.α FL ξ h θ₁)) w‖ + ‖(SLmap Q.α θ₂ - SLmap Q.α θ₁) w‖ := norm_add_le _ _
      _ ≤ ‖fderiv ℝ (FL.g ξ) (rowSolL Q.α FL ξ h θ₂) - fderiv ℝ (FL.g ξ) (rowSolL Q.α FL ξ h θ₁)‖ * ‖w‖ +
          ‖SLmap Q.α θ₂ - SLmap Q.α θ₁‖ * ‖w‖ := add_le_add (ContinuousLinearMap.le_opNorm _ w) (ContinuousLinearMap.le_opNorm _ w)
      _ ≤ (Q.c₃ * (C₁ * RL * ‖θ₁ - θ₂‖)) * ‖w‖ + (M * ‖θ₁ - θ₂‖) * ‖w‖ := by
          gcongr
          exact hdg.trans (mul_le_mul_of_nonneg_left hℓ_lip hc3)
      _ ≤ ((Q.c₃ * C₁ + M) * RL * ‖θ₁ - θ₂‖) * ‖w‖ := by
          have : (Q.c₃ * (C₁ * RL * ‖θ₁ - θ₂‖) + M * ‖θ₁ - θ₂‖) ≤ (Q.c₃ * C₁ + M) * RL * ‖θ₁ - θ₂‖ := by linarith
          nlinarith [norm_nonneg w]
  have hB_diff : ‖B₁ - B₂‖ ≤ M * (1 + C₀ + C₁) * RL * ‖θ₁ - θ₂‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun dθ => ?_
    have heq : (B₁ - B₂) dθ = FL.J (((fderiv ℝ (Bmap (K := K)) θ₁ - fderiv ℝ (Bmap (K := K)) θ₂) dθ) h +
        ((fderiv ℝ (SLmap (K := K) Q.α) θ₁ - fderiv ℝ (SLmap (K := K) Q.α) θ₂) dθ) (rowSolL Q.α FL ξ h θ₁) +
        fderiv ℝ (SLmap (K := K) Q.α) θ₂ dθ (rowSolL Q.α FL ξ h θ₁ - rowSolL Q.α FL ξ h θ₂)) := by
      rw [sub_apply, pdθ_rowFieldL_apply S H hball ξ h (hsub hθ₁),
        pdθ_rowFieldL_apply S H hball ξ h (hsub hθ₂), ← map_sub]
      congr 1
      simp only [sub_apply, map_sub]
      abel
    rw [heq]
    have ht1 : ‖((fderiv ℝ (Bmap (K := K)) θ₁ - fderiv ℝ (Bmap (K := K)) θ₂) dθ) h‖ ≤
        M * ‖θ₁ - θ₂‖ * ‖dθ‖ * RL := by
      calc ‖((fderiv ℝ (Bmap (K := K)) θ₁ - fderiv ℝ (Bmap (K := K)) θ₂) dθ) h‖
          ≤ ‖(fderiv ℝ (Bmap (K := K)) θ₁ - fderiv ℝ (Bmap (K := K)) θ₂) dθ‖ * ‖h‖ := ContinuousLinearMap.le_opNorm _ h
        _ ≤ (‖fderiv ℝ (Bmap (K := K)) θ₁ - fderiv ℝ (Bmap (K := K)) θ₂‖ * ‖dθ‖) * ‖h‖ :=
            mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ dθ) (norm_nonneg h)
        _ ≤ (M * ‖θ₁ - θ₂‖ * ‖dθ‖) * RL := by
            gcongr; simp only [RL]; linarith [norm_nonneg (FL.g ξ 0)]
    have ht2 : ‖((fderiv ℝ (SLmap (K := K) Q.α) θ₁ - fderiv ℝ (SLmap (K := K) Q.α) θ₂) dθ) (rowSolL Q.α FL ξ h θ₁)‖ ≤
        M * ‖θ₁ - θ₂‖ * ‖dθ‖ * (C₀ * RL) := by
      calc ‖((fderiv ℝ (SLmap (K := K) Q.α) θ₁ - fderiv ℝ (SLmap (K := K) Q.α) θ₂) dθ) (rowSolL Q.α FL ξ h θ₁)‖
          ≤ ‖(fderiv ℝ (SLmap (K := K) Q.α) θ₁ - fderiv ℝ (SLmap (K := K) Q.α) θ₂) dθ‖ * ‖rowSolL Q.α FL ξ h θ₁‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ (‖fderiv ℝ (SLmap (K := K) Q.α) θ₁ - fderiv ℝ (SLmap (K := K) Q.α) θ₂‖ * ‖dθ‖) * ‖rowSolL Q.α FL ξ h θ₁‖ :=
            mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ dθ) (norm_nonneg _)
        _ ≤ (M * ‖θ₁ - θ₂‖ * ‖dθ‖) * (C₀ * RL) := by gcongr; exact h0 θ₁ hθ₁
    have ht3 : ‖fderiv ℝ (SLmap (K := K) Q.α) θ₂ dθ (rowSolL Q.α FL ξ h θ₁ - rowSolL Q.α FL ξ h θ₂)‖ ≤
        M * ‖dθ‖ * (C₁ * RL * ‖θ₁ - θ₂‖) := by
      calc ‖fderiv ℝ (SLmap (K := K) Q.α) θ₂ dθ (rowSolL Q.α FL ξ h θ₁ - rowSolL Q.α FL ξ h θ₂)‖
          ≤ ‖fderiv ℝ (SLmap (K := K) Q.α) θ₂ dθ‖ * ‖rowSolL Q.α FL ξ h θ₁ - rowSolL Q.α FL ξ h θ₂‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ (‖fderiv ℝ (SLmap (K := K) Q.α) θ₂‖ * ‖dθ‖) * ‖rowSolL Q.α FL ξ h θ₁ - rowSolL Q.α FL ξ h θ₂‖ :=
            mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ dθ) (norm_nonneg _)
        _ ≤ (M * ‖dθ‖) * (C₁ * RL * ‖θ₁ - θ₂‖) := by
            gcongr; exact (hM θ₂ hθ₂).2.2.1.2; exact hlip θ₁ hθ₁ θ₂ hθ₂
    have htri : ‖((fderiv ℝ (Bmap (K := K)) θ₁ - fderiv ℝ (Bmap (K := K)) θ₂) dθ) h +
          ((fderiv ℝ (SLmap (K := K) Q.α) θ₁ - fderiv ℝ (SLmap (K := K) Q.α) θ₂) dθ) (rowSolL Q.α FL ξ h θ₁) +
          fderiv ℝ (SLmap (K := K) Q.α) θ₂ dθ (rowSolL Q.α FL ξ h θ₁ - rowSolL Q.α FL ξ h θ₂)‖ ≤
        M * (1 + C₀ + C₁) * RL * ‖θ₁ - θ₂‖ * ‖dθ‖ := by
      have h12 : ‖((fderiv ℝ (Bmap (K := K)) θ₁ - fderiv ℝ (Bmap (K := K)) θ₂) dθ) h +
            ((fderiv ℝ (SLmap (K := K) Q.α) θ₁ - fderiv ℝ (SLmap (K := K) Q.α) θ₂) dθ) (rowSolL Q.α FL ξ h θ₁) +
            fderiv ℝ (SLmap (K := K) Q.α) θ₂ dθ (rowSolL Q.α FL ξ h θ₁ - rowSolL Q.α FL ξ h θ₂)‖ ≤
          ‖((fderiv ℝ (Bmap (K := K)) θ₁ - fderiv ℝ (Bmap (K := K)) θ₂) dθ) h‖ +
          ‖((fderiv ℝ (SLmap (K := K) Q.α) θ₁ - fderiv ℝ (SLmap (K := K) Q.α) θ₂) dθ) (rowSolL Q.α FL ξ h θ₁)‖ +
          ‖fderiv ℝ (SLmap (K := K) Q.α) θ₂ dθ (rowSolL Q.α FL ξ h θ₁ - rowSolL Q.α FL ξ h θ₂)‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      linarith
    exact (FL.hJ _).trans htri
  have hA2B2 : ‖A₂.inverse ∘L B₂‖ ≤ C₁ * RL := by
    have h2 := h1 θ₂ hθ₂
    rw [(hcd_sol.2 θ₂ (hsub hθ₂)).fderiv, norm_neg] at h2
    exact h2
  calc ‖A₁.inverse ∘L (B₁ - B₂) + A₁.inverse ∘L ((A₂ - A₁) ∘L (A₂.inverse ∘L B₂))‖
      ≤ ‖A₁.inverse ∘L (B₁ - B₂)‖ + ‖A₁.inverse ∘L ((A₂ - A₁) ∘L (A₂.inverse ∘L B₂))‖ := norm_add_le _ _
    _ ≤ ‖A₁.inverse‖ * ‖B₁ - B₂‖ + ‖A₁.inverse‖ * (‖A₂ - A₁‖ * ‖A₂.inverse ∘L B₂‖) :=
        add_le_add (ContinuousLinearMap.opNorm_comp_le _ _)
          ((ContinuousLinearMap.opNorm_comp_le _ _).trans
            (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _)))
    _ ≤ (2 / Q.μ) * (M * (1 + C₀ + C₁) * RL * ‖θ₁ - θ₂‖) +
        (2 / Q.μ) * (((Q.c₃ * C₁ + M) * RL * ‖θ₁ - θ₂‖) * (C₁ * RL)) := by
        gcongr
        · exact hinv_bd θ₁ hθ₁ _
        · exact hinv_bd θ₁ hθ₁ _
    _ ≤ C₂ * RL ^ 2 * ‖θ₁ - θ₂‖ := by
        have hRLsq : RL ≤ RL ^ 2 := by nlinarith
        have hpos1 : 0 ≤ (2 / Q.μ) * (M * (1 + C₀ + C₁)) * ‖θ₁ - θ₂‖ := by positivity
        have hterm1 : (2 / Q.μ) * (M * (1 + C₀ + C₁) * RL * ‖θ₁ - θ₂‖) ≤
            (2 / Q.μ) * (M * (1 + C₀ + C₁)) * RL ^ 2 * ‖θ₁ - θ₂‖ := by nlinarith
        simp only [C₂]; linarith

/-- **Uniform polynomial bounds on `rowSolR`, `D_θ rowSolR`, and their Lipschitz constants**
on `closedBall (thetaStar S) r₀`. -/
theorem rowSolR_bounds {Q : Est.Consts ι κ} {FL : RowSide ΞL K} {FR : RowSide ΞR K}
    {PL : Measure ΞL} {PR : Measure ΞR} (S : PopSol Q FL FR PL PR) (H : PopHyp Q FL FR PL PR)
    {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hball : ∀ θ ∈ ball (thetaStar S) (2 * r₀),
      (Matrix.of θ.1.1).PosDef ∧ (Matrix.of θ.2.1.1).PosDef ∧
      ‖(2 : ℝ) • symCLM (tildeSL_s Q.α θ) - mclm (S.tL : Matrix K K ℝ)‖ ≤ Q.μ / 2 ∧
      ‖(2 : ℝ) • symCLM (tildeSR_s Q.α θ) - mclm (S.tR : Matrix K K ℝ)‖ ≤ Q.μ / 2) :
    ∃ C₀ ≥ 0, ∃ C₁ ≥ 0, ∃ C₂ ≥ 0, ∀ (ς : ΞR) (g : EK),
      let RR := 1 + ‖FR.g ς 0‖ + ‖g‖
      (∀ θ ∈ closedBall (thetaStar S) r₀,
        ‖rowSolR Q.α FR ς g θ‖ ≤ C₀ * RR ∧
        ‖fderiv ℝ (rowSolR Q.α FR ς g) θ‖ ≤ C₁ * RR) ∧
      (∀ θ₁ ∈ closedBall (thetaStar S) r₀, ∀ θ₂ ∈ closedBall (thetaStar S) r₀,
        ‖rowSolR Q.α FR ς g θ₁ - rowSolR Q.α FR ς g θ₂‖ ≤ C₁ * RR * ‖θ₁ - θ₂‖ ∧
        ‖fderiv ℝ (rowSolR Q.α FR ς g) θ₁ - fderiv ℝ (rowSolR Q.α FR ς g) θ₂‖ ≤
          C₂ * RR ^ 2 * ‖θ₁ - θ₂‖) := by
  obtain ⟨M, hM1, hM, hMl⟩ := exists_smooth_bounds S hr₀ hball
  have hsub : closedBall (thetaStar S) r₀ ⊆ ball (thetaStar S) (2 * r₀) := fun θ hθ => by
    rw [mem_closedBall] at hθ; rw [mem_ball]; linarith
  have hμ0 : 0 < Q.μ := Q.hμ
  have hμ2 : 0 < Q.μ / 2 := half_pos Q.hμ
  have hM0 : 0 ≤ M := by linarith
  have hc3 : 0 ≤ Q.c₃ := Q.hc₃
  set C₀ := (2 / Q.μ) * M
  set C₁ := (2 / Q.μ) * M * (1 + C₀)
  set C₂ := (2 / Q.μ) * (M * (1 + C₀ + C₁)) + (2 / Q.μ) * (Q.c₃ * C₁ + M) * C₁
  refine ⟨C₀, by positivity, C₁, by positivity, C₂, by positivity, fun ς g => ?_⟩
  intro RR
  have hRR1 : 1 ≤ RR := by simp only [RR]; linarith [norm_nonneg (FR.g ς 0), norm_nonneg g]
  have hRR0 : 0 ≤ RR := by linarith
  have hcd_sol := rowSolR_contDiffOn S H hball ς g
  have hdiff_g : Differentiable ℝ (FR.g ς) := (H.regR.hc ς).differentiable (by norm_num)
  have hdiff_dg : Differentiable ℝ (fderiv ℝ (FR.g ς)) :=
    ((H.regR.hc ς).fderiv_right (m := 2) (by norm_num)).differentiable (by norm_num)
  have h0 : ∀ θ ∈ closedBall (thetaStar S) r₀, ‖rowSolR Q.α FR ς g θ‖ ≤ C₀ * RR := fun θ hθ => by
    have hsp := (rowSolR_spec S H (hball θ (hsub hθ)).2.2.2 ς g).2.2
    have hval : ‖rowFieldR Q.α FR ς g (θ, 0)‖ ≤ M * RR := by
      have h1 : rowFieldR Q.α FR ς g (θ, 0) = FR.J (FR.g ς 0 + Amap Q.α θ g) := by
        simp [rowFieldR, Amap]
      have hAg : ‖Amap Q.α θ g‖ ≤ M * ‖g‖ :=
        ((Amap Q.α θ).le_opNorm g).trans (mul_le_mul_of_nonneg_right (hM θ hθ).2.1.1 (norm_nonneg g))
      rw [h1]
      calc ‖FR.J (FR.g ς 0 + Amap Q.α θ g)‖ ≤ ‖FR.g ς 0 + Amap Q.α θ g‖ := FR.hJ _
        _ ≤ ‖FR.g ς 0‖ + ‖Amap Q.α θ g‖ := norm_add_le _ _
        _ ≤ ‖FR.g ς 0‖ + M * ‖g‖ := by linarith
        _ ≤ M * (1 + ‖FR.g ς 0‖ + ‖g‖) := by nlinarith [norm_nonneg (FR.g ς 0), norm_nonneg g]
    calc ‖rowSolR Q.α FR ς g θ‖ ≤ ‖rowFieldR Q.α FR ς g (θ, 0)‖ / (Q.μ / 2) := hsp
      _ ≤ (M * RR) / (Q.μ / 2) := div_le_div_of_nonneg_right hval hμ2.le
      _ = C₀ * RR := by simp only [C₀]; ring
  have hpdθ_bd : ∀ θ ∈ closedBall (thetaStar S) r₀,
      ‖pdθ (rowFieldR Q.α FR ς g) θ (rowSolR Q.α FR ς g θ)‖ ≤ M * (1 + C₀) * RR := fun θ hθ => by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun dθ => ?_
    rw [pdθ_rowFieldR_apply S H hball ς g (hsub hθ)]
    have hA1 := (hM θ hθ).2.1.2
    have hS1 := (hM θ hθ).2.2.2.2
    have hρ := h0 θ hθ
    calc ‖FR.J (fderiv ℝ (Amap (K := K) Q.α) θ dθ g + fderiv ℝ (SRmap (K := K) Q.α) θ dθ (rowSolR Q.α FR ς g θ))‖
        ≤ ‖fderiv ℝ (Amap (K := K) Q.α) θ dθ g + fderiv ℝ (SRmap (K := K) Q.α) θ dθ (rowSolR Q.α FR ς g θ)‖ := FR.hJ _
      _ ≤ ‖fderiv ℝ (Amap (K := K) Q.α) θ dθ g‖ + ‖fderiv ℝ (SRmap (K := K) Q.α) θ dθ (rowSolR Q.α FR ς g θ)‖ := norm_add_le _ _
      _ ≤ (‖fderiv ℝ (Amap (K := K) Q.α) θ‖ * ‖dθ‖) * ‖g‖ +
          (‖fderiv ℝ (SRmap (K := K) Q.α) θ‖ * ‖dθ‖) * ‖rowSolR Q.α FR ς g θ‖ := by
          gcongr
          · exact ((fderiv ℝ (Amap (K := K) Q.α) θ dθ).le_opNorm g).trans
              (mul_le_mul_of_nonneg_right ((fderiv ℝ (Amap (K := K) Q.α) θ).le_opNorm dθ) (norm_nonneg g))
          · exact ((fderiv ℝ (SRmap (K := K) Q.α) θ dθ).le_opNorm _).trans
              (mul_le_mul_of_nonneg_right ((fderiv ℝ (SRmap (K := K) Q.α) θ).le_opNorm dθ) (norm_nonneg _))
      _ ≤ (M * ‖dθ‖) * RR + (M * ‖dθ‖) * (C₀ * RR) := by
          gcongr
          · simp only [RR]; linarith [norm_nonneg (FR.g ς 0)]
      _ = M * (1 + C₀) * RR * ‖dθ‖ := by ring
  have hpx_eq : ∀ θ ∈ closedBall (thetaStar S) r₀, ∀ ρ,
      pdx (rowFieldR Q.α FR ς g) θ ρ =
        FR.J.comp (fderiv ℝ (FR.g ς) ρ + SRmap Q.α θ) := fun θ hθ ρ => by
    have hcd := contDiffOn_rowFieldR S H hball ς g
    have hmem : (θ, ρ) ∈ ball (thetaStar S) (2 * r₀) ×ˢ Set.univ := ⟨hsub hθ, Set.mem_univ ρ⟩
    have hGdiff : DifferentiableAt ℝ (rowFieldR Q.α FR ς g) (θ, ρ) :=
      (hcd.contDiffAt ((isOpen_ball.prod isOpen_univ).mem_nhds hmem)).differentiableAt (by norm_num)
    exact (hGdiff.hasFDerivAt.comp ρ (hasFDerivAt_prodMk_right θ ρ)).unique
      (hasFDerivAt_rowFieldR_x Q.α FR ς g hdiff_g θ ρ)
  have hinv_bd : ∀ θ ∈ closedBall (thetaStar S) r₀, ∀ ρ,
      ‖(pdx (rowFieldR Q.α FR ς g) θ ρ).inverse‖ ≤ 2 / Q.μ := fun θ hθ ρ => by
    have hpos : ∀ w, (Q.μ / 2) * ‖w‖ ^ 2 ≤ ⟪pdx (rowFieldR Q.α FR ς g) θ ρ w, w⟫ := fun w => by
      rw [hpx_eq θ hθ ρ]
      exact rowFieldR_strongMono S H (hball θ (hsub hθ)).2.2.2 ς g ρ w
    have := norm_inverse_le_of_strongMono hμ2 hpos
    rwa [inv_div] at this
  have hinv_is : ∀ θ ∈ closedBall (thetaStar S) r₀, ∀ ρ,
      (pdx (rowFieldR Q.α FR ς g) θ ρ).IsInvertible := fun θ hθ ρ =>
    isInvertible_of_injective fun w₁ w₂ heq => by
      have h0 : pdx (rowFieldR Q.α FR ς g) θ ρ (w₁ - w₂) = 0 := by rw [map_sub, heq, sub_self]
      have hpos : (Q.μ / 2) * ‖w₁ - w₂‖ ^ 2 ≤ ⟪pdx (rowFieldR Q.α FR ς g) θ ρ (w₁ - w₂), w₁ - w₂⟫ := by
        rw [hpx_eq θ hθ ρ]; exact rowFieldR_strongMono S H (hball θ (hsub hθ)).2.2.2 ς g ρ (w₁ - w₂)
      rw [h0, inner_zero_left] at hpos
      have : ‖w₁ - w₂‖ ^ 2 ≤ 0 := by nlinarith
      exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (w₁ - w₂)]))
  have h1 : ∀ θ ∈ closedBall (thetaStar S) r₀, ‖fderiv ℝ (rowSolR Q.α FR ς g) θ‖ ≤ C₁ * RR := fun θ hθ => by
    rw [(hcd_sol.2 θ (hsub hθ)).fderiv, norm_neg]
    calc ‖(pdx (rowFieldR Q.α FR ς g) θ (rowSolR Q.α FR ς g θ)).inverse ∘L
            pdθ (rowFieldR Q.α FR ς g) θ (rowSolR Q.α FR ς g θ)‖
        ≤ ‖(pdx (rowFieldR Q.α FR ς g) θ (rowSolR Q.α FR ς g θ)).inverse‖ *
          ‖pdθ (rowFieldR Q.α FR ς g) θ (rowSolR Q.α FR ς g θ)‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ (2 / Q.μ) * (M * (1 + C₀) * RR) :=
          mul_le_mul (hinv_bd θ hθ _) (hpdθ_bd θ hθ) (norm_nonneg _) (by positivity)
      _ = C₁ * RR := by simp only [C₁]; ring
  have hlip : ∀ θ₁ ∈ closedBall (thetaStar S) r₀, ∀ θ₂ ∈ closedBall (thetaStar S) r₀,
      ‖rowSolR Q.α FR ς g θ₁ - rowSolR Q.α FR ς g θ₂‖ ≤ C₁ * RR * ‖θ₁ - θ₂‖ := fun θ₁ hθ₁ θ₂ hθ₂ =>
    (convex_closedBall (thetaStar S) r₀).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun θ hθ => (hcd_sol.2 θ (hsub hθ)).hasFDerivWithinAt)
      (fun θ hθ => by rw [← (hcd_sol.2 θ (hsub hθ)).fderiv]; exact h1 θ hθ) hθ₂ hθ₁
  refine ⟨fun θ hθ => ⟨h0 θ hθ, h1 θ hθ⟩, fun θ₁ hθ₁ θ₂ hθ₂ => ⟨hlip θ₁ hθ₁ θ₂ hθ₂, ?_⟩⟩
  rw [(hcd_sol.2 θ₁ (hsub hθ₁)).fderiv, (hcd_sol.2 θ₂ (hsub hθ₂)).fderiv, neg_sub_neg, norm_sub_rev]
  set A₁ := pdx (rowFieldR Q.α FR ς g) θ₁ (rowSolR Q.α FR ς g θ₁)
  set A₂ := pdx (rowFieldR Q.α FR ς g) θ₂ (rowSolR Q.α FR ς g θ₂)
  set B₁ := pdθ (rowFieldR Q.α FR ς g) θ₁ (rowSolR Q.α FR ς g θ₁)
  set B₂ := pdθ (rowFieldR Q.α FR ς g) θ₂ (rowSolR Q.α FR ς g θ₂)
  rw [inv_comp_sub_inv_comp (hinv_is θ₁ hθ₁ _) (hinv_is θ₂ hθ₂ _)]
  have hSR_lip : ‖SRmap Q.α θ₂ - SRmap Q.α θ₁‖ ≤ M * ‖θ₁ - θ₂‖ := by
    rw [norm_sub_rev]; exact (hMl θ₁ hθ₁ θ₂ hθ₂).2.2.2.1
  have hdA_lip : ‖fderiv ℝ (Amap (K := K) Q.α) θ₁ - fderiv ℝ (Amap (K := K) Q.α) θ₂‖ ≤ M * ‖θ₁ - θ₂‖ :=
    (hMl θ₁ hθ₁ θ₂ hθ₂).2.1.2
  have hdS_lip : ‖fderiv ℝ (SRmap (K := K) Q.α) θ₁ - fderiv ℝ (SRmap (K := K) Q.α) θ₂‖ ≤ M * ‖θ₁ - θ₂‖ :=
    (hMl θ₁ hθ₁ θ₂ hθ₂).2.2.2.2
  have hA_diff : ‖A₂ - A₁‖ ≤ (Q.c₃ * C₁ + M) * RR * ‖θ₁ - θ₂‖ := by
    have hdg : ‖fderiv ℝ (FR.g ς) (rowSolR Q.α FR ς g θ₂) - fderiv ℝ (FR.g ς) (rowSolR Q.α FR ς g θ₁)‖ ≤
        Q.c₃ * ‖rowSolR Q.α FR ς g θ₂ - rowSolR Q.α FR ς g θ₁‖ :=
      convex_univ.norm_image_sub_le_of_norm_fderiv_le (fun y _ => hdiff_dg y)
        (fun y _ => H.regR.h3 ς y) (Set.mem_univ _) (Set.mem_univ _)
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w => ?_
    have heq : (A₂ - A₁) w = FR.J ((fderiv ℝ (FR.g ς) (rowSolR Q.α FR ς g θ₂) -
        fderiv ℝ (FR.g ς) (rowSolR Q.α FR ς g θ₁)) w + (SRmap Q.α θ₂ - SRmap Q.α θ₁) w) := by
      simp only [A₁, A₂, sub_apply, hpx_eq θ₁ hθ₁, hpx_eq θ₂ hθ₂,
        ContinuousLinearMap.comp_apply, add_apply, ← map_sub, ← map_add]
      congr 1; abel
    rw [heq]
    have hρ_lip : ‖rowSolR Q.α FR ς g θ₂ - rowSolR Q.α FR ς g θ₁‖ ≤ C₁ * RR * ‖θ₁ - θ₂‖ := by
      rw [norm_sub_rev]; exact hlip θ₁ hθ₁ θ₂ hθ₂
    have hMRR : M * ‖θ₁ - θ₂‖ ≤ M * RR * ‖θ₁ - θ₂‖ :=
      mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hM0 hRR1) (norm_nonneg _)
    calc ‖FR.J ((fderiv ℝ (FR.g ς) (rowSolR Q.α FR ς g θ₂) -
            fderiv ℝ (FR.g ς) (rowSolR Q.α FR ς g θ₁)) w + (SRmap Q.α θ₂ - SRmap Q.α θ₁) w)‖
        ≤ ‖(fderiv ℝ (FR.g ς) (rowSolR Q.α FR ς g θ₂) -
            fderiv ℝ (FR.g ς) (rowSolR Q.α FR ς g θ₁)) w + (SRmap Q.α θ₂ - SRmap Q.α θ₁) w‖ := FR.hJ _
      _ ≤ ‖(fderiv ℝ (FR.g ς) (rowSolR Q.α FR ς g θ₂) -
            fderiv ℝ (FR.g ς) (rowSolR Q.α FR ς g θ₁)) w‖ + ‖(SRmap Q.α θ₂ - SRmap Q.α θ₁) w‖ := norm_add_le _ _
      _ ≤ ‖fderiv ℝ (FR.g ς) (rowSolR Q.α FR ς g θ₂) - fderiv ℝ (FR.g ς) (rowSolR Q.α FR ς g θ₁)‖ * ‖w‖ +
          ‖SRmap Q.α θ₂ - SRmap Q.α θ₁‖ * ‖w‖ := add_le_add (ContinuousLinearMap.le_opNorm _ w) (ContinuousLinearMap.le_opNorm _ w)
      _ ≤ (Q.c₃ * (C₁ * RR * ‖θ₁ - θ₂‖)) * ‖w‖ + (M * ‖θ₁ - θ₂‖) * ‖w‖ := by
          gcongr
          exact hdg.trans (mul_le_mul_of_nonneg_left hρ_lip hc3)
      _ ≤ ((Q.c₃ * C₁ + M) * RR * ‖θ₁ - θ₂‖) * ‖w‖ := by
          have : (Q.c₃ * (C₁ * RR * ‖θ₁ - θ₂‖) + M * ‖θ₁ - θ₂‖) ≤ (Q.c₃ * C₁ + M) * RR * ‖θ₁ - θ₂‖ := by linarith
          nlinarith [norm_nonneg w]
  have hB_diff : ‖B₁ - B₂‖ ≤ M * (1 + C₀ + C₁) * RR * ‖θ₁ - θ₂‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun dθ => ?_
    have heq : (B₁ - B₂) dθ = FR.J (((fderiv ℝ (Amap (K := K) Q.α) θ₁ - fderiv ℝ (Amap (K := K) Q.α) θ₂) dθ) g +
        ((fderiv ℝ (SRmap (K := K) Q.α) θ₁ - fderiv ℝ (SRmap (K := K) Q.α) θ₂) dθ) (rowSolR Q.α FR ς g θ₁) +
        fderiv ℝ (SRmap (K := K) Q.α) θ₂ dθ (rowSolR Q.α FR ς g θ₁ - rowSolR Q.α FR ς g θ₂)) := by
      rw [sub_apply, pdθ_rowFieldR_apply S H hball ς g (hsub hθ₁),
        pdθ_rowFieldR_apply S H hball ς g (hsub hθ₂), ← map_sub]
      congr 1
      simp only [sub_apply, map_sub]
      abel
    rw [heq]
    have ht1 : ‖((fderiv ℝ (Amap (K := K) Q.α) θ₁ - fderiv ℝ (Amap (K := K) Q.α) θ₂) dθ) g‖ ≤
        M * ‖θ₁ - θ₂‖ * ‖dθ‖ * RR := by
      calc ‖((fderiv ℝ (Amap (K := K) Q.α) θ₁ - fderiv ℝ (Amap (K := K) Q.α) θ₂) dθ) g‖
          ≤ ‖(fderiv ℝ (Amap (K := K) Q.α) θ₁ - fderiv ℝ (Amap (K := K) Q.α) θ₂) dθ‖ * ‖g‖ := ContinuousLinearMap.le_opNorm _ g
        _ ≤ (‖fderiv ℝ (Amap (K := K) Q.α) θ₁ - fderiv ℝ (Amap (K := K) Q.α) θ₂‖ * ‖dθ‖) * ‖g‖ :=
            mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ dθ) (norm_nonneg g)
        _ ≤ (M * ‖θ₁ - θ₂‖ * ‖dθ‖) * RR := by
            gcongr; simp only [RR]; linarith [norm_nonneg (FR.g ς 0)]
    have ht2 : ‖((fderiv ℝ (SRmap (K := K) Q.α) θ₁ - fderiv ℝ (SRmap (K := K) Q.α) θ₂) dθ) (rowSolR Q.α FR ς g θ₁)‖ ≤
        M * ‖θ₁ - θ₂‖ * ‖dθ‖ * (C₀ * RR) := by
      calc ‖((fderiv ℝ (SRmap (K := K) Q.α) θ₁ - fderiv ℝ (SRmap (K := K) Q.α) θ₂) dθ) (rowSolR Q.α FR ς g θ₁)‖
          ≤ ‖(fderiv ℝ (SRmap (K := K) Q.α) θ₁ - fderiv ℝ (SRmap (K := K) Q.α) θ₂) dθ‖ * ‖rowSolR Q.α FR ς g θ₁‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ (‖fderiv ℝ (SRmap (K := K) Q.α) θ₁ - fderiv ℝ (SRmap (K := K) Q.α) θ₂‖ * ‖dθ‖) * ‖rowSolR Q.α FR ς g θ₁‖ :=
            mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ dθ) (norm_nonneg _)
        _ ≤ (M * ‖θ₁ - θ₂‖ * ‖dθ‖) * (C₀ * RR) := by gcongr; exact h0 θ₁ hθ₁
    have ht3 : ‖fderiv ℝ (SRmap (K := K) Q.α) θ₂ dθ (rowSolR Q.α FR ς g θ₁ - rowSolR Q.α FR ς g θ₂)‖ ≤
        M * ‖dθ‖ * (C₁ * RR * ‖θ₁ - θ₂‖) := by
      calc ‖fderiv ℝ (SRmap (K := K) Q.α) θ₂ dθ (rowSolR Q.α FR ς g θ₁ - rowSolR Q.α FR ς g θ₂)‖
          ≤ ‖fderiv ℝ (SRmap (K := K) Q.α) θ₂ dθ‖ * ‖rowSolR Q.α FR ς g θ₁ - rowSolR Q.α FR ς g θ₂‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ (‖fderiv ℝ (SRmap (K := K) Q.α) θ₂‖ * ‖dθ‖) * ‖rowSolR Q.α FR ς g θ₁ - rowSolR Q.α FR ς g θ₂‖ :=
            mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ dθ) (norm_nonneg _)
        _ ≤ (M * ‖dθ‖) * (C₁ * RR * ‖θ₁ - θ₂‖) := by
            gcongr; exact (hM θ₂ hθ₂).2.2.2.2; exact hlip θ₁ hθ₁ θ₂ hθ₂
    have htri : ‖((fderiv ℝ (Amap (K := K) Q.α) θ₁ - fderiv ℝ (Amap (K := K) Q.α) θ₂) dθ) g +
          ((fderiv ℝ (SRmap (K := K) Q.α) θ₁ - fderiv ℝ (SRmap (K := K) Q.α) θ₂) dθ) (rowSolR Q.α FR ς g θ₁) +
          fderiv ℝ (SRmap (K := K) Q.α) θ₂ dθ (rowSolR Q.α FR ς g θ₁ - rowSolR Q.α FR ς g θ₂)‖ ≤
        M * (1 + C₀ + C₁) * RR * ‖θ₁ - θ₂‖ * ‖dθ‖ := by
      have h12 : ‖((fderiv ℝ (Amap (K := K) Q.α) θ₁ - fderiv ℝ (Amap (K := K) Q.α) θ₂) dθ) g +
            ((fderiv ℝ (SRmap (K := K) Q.α) θ₁ - fderiv ℝ (SRmap (K := K) Q.α) θ₂) dθ) (rowSolR Q.α FR ς g θ₁) +
            fderiv ℝ (SRmap (K := K) Q.α) θ₂ dθ (rowSolR Q.α FR ς g θ₁ - rowSolR Q.α FR ς g θ₂)‖ ≤
          ‖((fderiv ℝ (Amap (K := K) Q.α) θ₁ - fderiv ℝ (Amap (K := K) Q.α) θ₂) dθ) g‖ +
          ‖((fderiv ℝ (SRmap (K := K) Q.α) θ₁ - fderiv ℝ (SRmap (K := K) Q.α) θ₂) dθ) (rowSolR Q.α FR ς g θ₁)‖ +
          ‖fderiv ℝ (SRmap (K := K) Q.α) θ₂ dθ (rowSolR Q.α FR ς g θ₁ - rowSolR Q.α FR ς g θ₂)‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      linarith
    exact (FR.hJ _).trans htri
  have hA2B2 : ‖A₂.inverse ∘L B₂‖ ≤ C₁ * RR := by
    have h2 := h1 θ₂ hθ₂
    rw [(hcd_sol.2 θ₂ (hsub hθ₂)).fderiv, norm_neg] at h2
    exact h2
  calc ‖A₁.inverse ∘L (B₁ - B₂) + A₁.inverse ∘L ((A₂ - A₁) ∘L (A₂.inverse ∘L B₂))‖
      ≤ ‖A₁.inverse ∘L (B₁ - B₂)‖ + ‖A₁.inverse ∘L ((A₂ - A₁) ∘L (A₂.inverse ∘L B₂))‖ := norm_add_le _ _
    _ ≤ ‖A₁.inverse‖ * ‖B₁ - B₂‖ + ‖A₁.inverse‖ * (‖A₂ - A₁‖ * ‖A₂.inverse ∘L B₂‖) :=
        add_le_add (ContinuousLinearMap.opNorm_comp_le _ _)
          ((ContinuousLinearMap.opNorm_comp_le _ _).trans
            (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _)))
    _ ≤ (2 / Q.μ) * (M * (1 + C₀ + C₁) * RR * ‖θ₁ - θ₂‖) +
        (2 / Q.μ) * (((Q.c₃ * C₁ + M) * RR * ‖θ₁ - θ₂‖) * (C₁ * RR)) := by
        gcongr
        · exact hinv_bd θ₁ hθ₁ _
        · exact hinv_bd θ₁ hθ₁ _
    _ ≤ C₂ * RR ^ 2 * ‖θ₁ - θ₂‖ := by
        have hRRsq : RR ≤ RR ^ 2 := by nlinarith
        have hpos1 : 0 ≤ (2 / Q.μ) * (M * (1 + C₀ + C₁)) * ‖θ₁ - θ₂‖ := by positivity
        have hterm1 : (2 / Q.μ) * (M * (1 + C₀ + C₁) * RR * ‖θ₁ - θ₂‖) ≤
            (2 / Q.μ) * (M * (1 + C₀ + C₁)) * RR ^ 2 * ‖θ₁ - θ₂‖ := by nlinarith
        simp only [C₂]; linarith

end RowProblems

end FrozenCGMT.Gauss
