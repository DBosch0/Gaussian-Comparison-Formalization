/-
Paper II, `app:sync`: `fact:sync` (cited, as a hypothesis), `prop:sym` = `thm:panchenko` (symmetry of
Ghirlanda–Guerra overlap arrays), and the verification of the hypotheses (extension of the GG identities).

**Status: proved, no `sorry`** (`fact:sync` enters as the hypothesis `SyncFact`). See the README, section
"Paper II".
Proved pieces used here: `lem:near` (`Static/Near`), `lem:tourn` (`Static/Tournament`), `prop:sym` Steps 2, 4, 5
(`Static/Sym`: `sq_asym`, `sym_core`, `sym_contra`).

**Conventions.**
* Replicas are indexed from `0`; an array of `k × k` overlaps is `𝓡 : ℕ → ℕ → Ω → Matrix k k ℝ`.
* "A limit in distribution of overlap arrays of configurations on `𝕊_R(Q)`" enters through the properties the proof
  uses (`OverlapArray`): measurable entries, diagonal `Q`, `𝓡_{ℓ'ℓ} = 𝓡_{ℓℓ'}ᵀ`, the `kM × kM` Gram matrices are
  positive semi-definite, and the law is invariant under transpositions of two replicas.
* `fact:sync` (Panchenko's synchronization theorem) is **not proved**: it is the hypothesis `SyncFact`, stated for
  scalar arrays on a probability space `Ω : Type`. See "Relation to the literature" below.

**Relation to the literature** (checked against `panchenko2015` = Panchenko, *The free energy in a multi-species
Sherrington–Kirkpatrick model*, Ann. Probab. 43 (2015), and `panchenko2018potts`, both in `citations/`).
* `panchenko2015`, Theorem 4: for the limit `(R^s_{ℓℓ'})_{s ∈ 𝒮}` of the species overlap arrays (eq. (34)) that
  satisfies the multi-species GG identities (eq. (38): bounded measurable `f` of all species overlaps of `n` replicas,
  test function `ϕ(R^s_{ℓℓ'}, s ∈ 𝒮)`), there are non-decreasing `(1/λ_s)`-Lipschitz `L_s : [0,1] → [0,1]` with
  `R^s_{ℓℓ'} = L_s(Σ_t λ_t R^t_{ℓℓ'})` a.s. Here each `R^s` has diagonal `1` and the weights `λ_s > 0` sum to `1`.
* The proof (Lemmas 2–4, Corollary 1) uses only: exchangeability; each `R^s` and the sums and Hadamard products
  built from them are positive semi-definite with constant diagonal (so the ultrametricity theorem, `panchenko2013ultra`
  = [8] there, and the positivity principle apply); and (38). Panchenko states this general form himself in
  `panchenko2018potts`, Lemma 10 (ii), for the arrays `((R^{∘p}λ_j, λ_j))_j` with general constant diagonals, with
  `1`-Lipschitz `L_j` of the unweighted sum, "carried over ... without any modifications".
* `SyncFact` is this general form. It follows from Theorem 4 by rescaling: with diagonals `c_j > 0` put
  `R^j = Λ^j/c_j` (diagonal `1`) and `λ_j = c_j/Σ_i c_i`; then `Λ^j = c_j L'_j(Σ_i Λ^i / Σ_i c_i)`, which is
  non-decreasing and `1`-Lipschitz in `Σ_i Λ^i`. This needs `c_j > 0`, so `ScalarGG` asks for a **positive** constant
  diagonal. The `L_j` of Theorem 4 live on `[0,1]`; here they are defined on `ℝ` (extend by constants).
* Differences that only weaken `SyncFact` (make the assumed fact safer): the structural properties of `ScalarGG`
  (symmetry, positive semi-definiteness, constant diagonal) are asked for every `ω`, not almost surely; the conclusion
  is stated only off the diagonal, `ℓ ≠ ℓ'`. Exchangeability is invariance of the law under transpositions of two
  replicas, which generate the finite permutations.
* "A limit in distribution of overlap arrays" (in `thm:panchenko` and `fact:sync`) enters only through these
  properties, as in Panchenko's proofs (`panchenko2018potts`, paragraph before Lemma 10: the properties "hold trivially
  before we pass to the limit and are inherited by the limiting array").
-/
import FrozenCGMT.Static.Near
import FrozenCGMT.Static.Sym

open MeasureTheory Finset Matrix
open scoped BoundedContinuousFunction

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace FrozenCGMT.Static

section Scalar

variable {Ω : Type} [MeasurableSpace Ω]

/-- The off-diagonal entries of `r` scalar arrays among the first `s` replicas (diagonal set to `0`). -/
def resArrs {r : ℕ} (Λ : Fin r → ℕ → ℕ → Ω → ℝ) (s : ℕ) (ω : Ω) : Fin r → Fin s → Fin s → ℝ :=
  fun j i i' => if i = i' then 0 else Λ j i i' ω

/-- The hypotheses of `fact:sync` for a family `Λ¹, …, Λʳ` of scalar arrays: measurable, symmetric, jointly
exchangeable (transpositions of two replicas), each array with positive semi-definite finite sections and a positive
constant diagonal (needed to rescale to Panchenko's diagonal `1`), and the GG identities for all bounded measurable test functions `φ(Λ¹_{ℓℓ'}, …, Λʳ_{ℓℓ'})` and all bounded
measurable `Φ` of the off-diagonal entries of the first `s` replicas. -/
structure ScalarGG (P : Measure Ω) {r : ℕ} (Λ : Fin r → ℕ → ℕ → Ω → ℝ) : Prop where
  meas : ∀ j i i', Measurable (Λ j i i')
  symm : ∀ j i i' ω, Λ j i i' ω = Λ j i' i ω
  exch : ∀ a b : ℕ, P.map (fun ω j i i' => Λ j (Equiv.swap a b i) (Equiv.swap a b i') ω) =
    P.map (fun ω j i i' => Λ j i i' ω)
  psd : ∀ j (M : ℕ) ω, (Matrix.of fun i i' : Fin M => Λ j i i' ω).PosSemidef
  diag : ∀ j, ∃ c, 0 < c ∧ ∀ i ω, Λ j i i ω = c
  gg : ∀ s, 2 ≤ s → ∀ Φ : (Fin r → Fin s → Fin s → ℝ) → ℝ, Measurable Φ → (∃ C, ∀ w, |Φ w| ≤ C) →
    ∀ φ : (Fin r → ℝ) → ℝ, Measurable φ → (∃ C, ∀ x, |φ x| ≤ C) →
      ∫ ω, Φ (resArrs Λ s ω) * φ (fun j => Λ j 0 s ω) ∂P =
        1 / s * (∫ ω, Φ (resArrs Λ s ω) ∂P) * (∫ ω, φ (fun j => Λ j 0 1 ω) ∂P) +
          1 / s * ∑ ℓ ∈ Ico 1 s, ∫ ω, Φ (resArrs Λ s ω) * φ (fun j => Λ j 0 ℓ ω) ∂P

end Scalar

/-- **`fact:sync`** (Panchenko's synchronization theorem; cited, not proved: `panchenko2015`, Theorem 4, in the
general form of `panchenko2018potts`, Lemma 10 (ii); see the header). For jointly exchangeable scalar arrays
`Λ¹, …, Λʳ` with the GG identities for all joint test functions, there are non-decreasing `1`-Lipschitz `𝖫_j` with
`Λʲ_{ℓℓ'} = 𝖫_j(Σ_i Λⁱ_{ℓℓ'})` a.s. for `ℓ ≠ ℓ'`. Used only as a hypothesis. -/
def SyncFact : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (r : ℕ)
    (Λ : Fin r → ℕ → ℕ → Ω → ℝ), ScalarGG P Λ →
    ∃ Lf : Fin r → ℝ → ℝ, (∀ j, Monotone (Lf j) ∧ LipschitzWith 1 (Lf j)) ∧
      ∀ j (ℓ ℓ' : ℕ), ℓ ≠ ℓ' → ∀ᵐ ω ∂P, Λ j ℓ ℓ' ω = Lf j (∑ i, Λ i ℓ ℓ' ω)

section Matrix

variable {Ω : Type} [MeasurableSpace Ω] {k : Type} [Fintype k] [DecidableEq k]

/-- `Λ^{q,λ}_{ℓℓ'} = (𝓡^{∘q}_{ℓℓ'} λ, λ) = Σ_{a,b} λ_a λ_b (𝓡^{ab}_{ℓℓ'})^q`. -/
def LamArr (q : ℕ) (lam : k → ℝ) (𝓡 : ℕ → ℕ → Ω → Matrix k k ℝ) (ℓ ℓ' : ℕ) (ω : Ω) : ℝ :=
  ∑ a, ∑ b, lam a * lam b * 𝓡 ℓ ℓ' ω a b ^ q

/-- The trace array `T_{ℓℓ'} = tr 𝓡_{ℓℓ'}`. -/
def TrArr (𝓡 : ℕ → ℕ → Ω → Matrix k k ℝ) (ℓ ℓ' : ℕ) (ω : Ω) : ℝ := trace (𝓡 ℓ ℓ' ω)

/-- The entries of `(𝓡_{ℓℓ'})_{ℓ,ℓ' < s}`, as the argument of a test function `Φ`. -/
def resMat (𝓡 : ℕ → ℕ → Ω → Matrix k k ℝ) (s : ℕ) (ω : Ω) : Fin s → Fin s → k → k → ℝ :=
  fun i i' a b => 𝓡 i i' ω a b

/-- The structural properties of a limit of overlap arrays on `𝕊_R(Q)` (see the conventions above). -/
structure OverlapArray (P : Measure Ω) (Q : Matrix k k ℝ) (𝓡 : ℕ → ℕ → Ω → Matrix k k ℝ) : Prop where
  meas : ∀ i i' a b, Measurable fun ω => 𝓡 i i' ω a b
  diag : ∀ i ω, 𝓡 i i ω = Q
  transp : ∀ i i' ω, 𝓡 i' i ω = (𝓡 i i' ω)ᵀ
  psd : ∀ (M : ℕ) ω, (Matrix.of fun x y : Fin M × k => 𝓡 x.1 y.1 ω x.2 y.2).PosSemidef
  exch : ∀ a b : ℕ, P.map (fun ω i i' x y => 𝓡 (Equiv.swap a b i) (Equiv.swap a b i') ω x y) =
    P.map (fun ω i i' x y => 𝓡 i i' ω x y)

/-- The GG identities of `thm:panchenko`: for all `s ≥ 2`, bounded measurable `Φ` of `(𝓡_{ℓℓ'})_{ℓ,ℓ' < s}`, and all
`𝒬_{ℓℓ'} = φ(Λ^{q,λ¹}_{ℓℓ'}, …, Λ^{q,λʳ}_{ℓℓ'})` with `λʲ ∈ [−1,1]^k` and `φ` bounded measurable. -/
def GGMat (P : Measure Ω) (𝓡 : ℕ → ℕ → Ω → Matrix k k ℝ) : Prop :=
  ∀ s, 2 ≤ s → ∀ Φ : (Fin s → Fin s → k → k → ℝ) → ℝ, Measurable Φ → (∃ C, ∀ w, |Φ w| ≤ C) →
    ∀ (q r : ℕ) (lam : Fin r → k → ℝ), (∀ j a, |lam j a| ≤ 1) →
    ∀ φ : (Fin r → ℝ) → ℝ, Measurable φ → (∃ C, ∀ x, |φ x| ≤ C) →
      ∫ ω, Φ (resMat 𝓡 s ω) * φ (fun j => LamArr q (lam j) 𝓡 0 s ω) ∂P =
        1 / s * (∫ ω, Φ (resMat 𝓡 s ω) ∂P) * (∫ ω, φ (fun j => LamArr q (lam j) 𝓡 0 1 ω) ∂P) +
          1 / s * ∑ ℓ ∈ Ico 1 s, ∫ ω, Φ (resMat 𝓡 s ω) * φ (fun j => LamArr q (lam j) 𝓡 0 ℓ ω) ∂P

variable {P : Measure Ω} [IsProbabilityMeasure P] {Q : Matrix k k ℝ} {𝓡 : ℕ → ℕ → Ω → Matrix k k ℝ}

/-- **`prop:sym`, Step 1** (finite-dimensional realisation): for each `M` and `ω` there are Gram vectors
`ρ^ℓ_a` with `𝓡^{ab}_{ℓℓ'} = ⟨ρ^ℓ_a, ρ^{ℓ'}_b⟩` for `ℓ, ℓ' < M`. -/
theorem sym_step1 (h : OverlapArray P Q 𝓡) (M : ℕ) (ω : Ω) :
    ∃ ρ : Fin M → k → EuclideanSpace ℝ (Fin M × k),
      ∀ (i i' : Fin M) (a b : k), 𝓡 i i' ω a b = inner ℝ (ρ i a) (ρ i' b) := by
  open scoped MatrixOrder Matrix.Norms.L2Operator in
  obtain ⟨B, hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp (h.psd M ω).nonneg
  refine ⟨fun i a => WithLp.toLp 2 (fun z => B z (i, a)), fun i i' a b => ?_⟩
  have := congrFun (congrFun hB (i, a)) (i', b)
  simp only [of_apply] at this
  rw [this, PiLp.inner_apply]
  simp [Matrix.mul_apply, star_eq_conjTranspose, mul_comm]

/-- Entrywise powers of a positive semi-definite matrix are positive semi-definite (Schur product theorem). -/
lemma posSemidef_hpow {m : Type*} [Fintype m] [DecidableEq m] {G : Matrix m m ℝ} (hG : G.PosSemidef) (q : ℕ) :
    (Matrix.of fun x y => G x y ^ q).PosSemidef := by
  induction q with
  | zero =>
    have : (Matrix.of fun x y : m => G x y ^ 0) = vecMulVec (star fun _ => (1 : ℝ)) (fun _ => 1) := by
      ext x y; simp [vecMulVec_apply]
    rw [this]; exact posSemidef_vecMulVec_star_self _
  | succ q ih =>
    have : (Matrix.of fun x y => G x y ^ (q + 1)) = (Matrix.of fun x y => G x y ^ q) ⊙ G := by
      ext x y; simp [pow_succ]
    rw [this]; exact ih.hadamard hG

/-- Entrywise powers `q ≥ 1` of a positive definite matrix are positive definite (Schur product theorem). -/
lemma posDef_hpow {m : Type*} [Fintype m] [DecidableEq m] {G : Matrix m m ℝ} (hG : G.PosDef) (q : ℕ)
    (hq : 1 ≤ q) : (Matrix.of fun x y => G x y ^ q).PosDef := by
  induction q, hq using Nat.le_induction with
  | base => convert hG using 1; ext x y; simp
  | succ q _ ih =>
    have : (Matrix.of fun x y => G x y ^ (q + 1)) = (Matrix.of fun x y => G x y ^ q) ⊙ G := by
      ext x y; simp [pow_succ]
    rw [this]; exact ih.hadamard hG

/-- Compression of an entrywise power: if the block matrix `G` on `M × k` is positive semi-definite, so is
`(x, y) ↦ Σ_{a,b} λ_a λ_b G_{(x,a),(y,b)}^q`. -/
lemma lamCompress_psd {M κ : Type*} [Fintype M] [DecidableEq M] [Fintype κ] [DecidableEq κ]
    {G : Matrix (M × κ) (M × κ) ℝ} (hG : G.PosSemidef) (q : ℕ) (lam : κ → ℝ) :
    (Matrix.of fun x y : M => ∑ a, ∑ b, lam a * lam b * G (x, a) (y, b) ^ q).PosSemidef := by
  set H : Matrix (M × κ) (M × κ) ℝ := Matrix.of fun x y => G x y ^ q
  have hH : H.PosSemidef := posSemidef_hpow hG q
  set B : Matrix (M × κ) M ℝ := Matrix.of fun x i => if x.1 = i then lam x.2 else 0
  have := hH.conjTranspose_mul_mul_same B
  convert this using 1
  ext i i'
  simp only [of_apply, B, H, Matrix.mul_apply, conjTranspose_apply, star_trivial,
    Fintype.sum_prod_type, ite_mul, zero_mul, mul_ite, mul_zero, Finset.sum_mul]
  conv_rhs => rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  conv_rhs => enter [2, x1]; rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

/-- Entrywise products of entrywise powers of positive semi-definite matrices are positive semi-definite
(Schur product theorem). -/
lemma posSemidef_prod_hpow {M ι : Type*} [Fintype M] [DecidableEq M] (s : Finset ι) (A : ι → Matrix M M ℝ)
    (hA : ∀ j ∈ s, (A j).PosSemidef) (ns : ι → ℕ) :
    (Matrix.of fun x y => ∏ j ∈ s, A j x y ^ ns j).PosSemidef := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have : (Matrix.of fun x y : M => ∏ j ∈ (∅ : Finset ι), A j x y ^ ns j) =
        vecMulVec (star fun _ => (1 : ℝ)) (fun _ => 1) := by
      ext x y; simp [vecMulVec_apply]
    rw [this]; exact posSemidef_vecMulVec_star_self _
  | insert j s hj ih =>
    have : (Matrix.of fun x y => ∏ i ∈ insert j s, A i x y ^ ns i) =
        (Matrix.of fun x y => A j x y ^ ns j) ⊙ (Matrix.of fun x y => ∏ i ∈ s, A i x y ^ ns i) := by
      ext x y; simp [Finset.prod_insert hj]
    rw [this]
    exact (posSemidef_hpow (hA j (Finset.mem_insert_self j s)) _).hadamard
      (ih fun i hi => hA i (Finset.mem_insert_of_mem hi))

/-- The arrays `Λ^{q,λ}` (for `q ≥ 1`, `λʲ ∈ [−1,1]^k ∖ {0}`) satisfy the hypotheses of `fact:sync`.
Their diagonal `(Q^{∘q}λʲ, λʲ)` is positive because `Q^{∘q} ≻ 0` (Schur product theorem). -/
theorem scalarGG_lam (hQ : Q.PosDef) (h : OverlapArray P Q 𝓡) (hgg : GGMat P 𝓡) (q r : ℕ) (hq : 1 ≤ q)
    (lam : Fin r → k → ℝ) (hlam : ∀ j a, |lam j a| ≤ 1) (hlam0 : ∀ j, lam j ≠ 0) :
    ScalarGG P (fun j => LamArr q (lam j) 𝓡) := by
  have hF : Measurable fun ω (i i' : ℕ) (x y : k) => 𝓡 i i' ω x y :=
    Measurable.of_eval fun i => Measurable.of_eval fun i' => Measurable.of_eval fun x =>
      Measurable.of_eval fun y => h.meas i i' x y
  set G : (ℕ → ℕ → k → k → ℝ) → Fin r → ℕ → ℕ → ℝ :=
    fun z j i i' => ∑ a, ∑ b, lam j a * lam j b * z i i' a b ^ q with hGdef
  have hG : Measurable G := Measurable.of_eval fun j => Measurable.of_eval fun i => Measurable.of_eval fun i' =>
    Finset.measurable_sum _ fun a _ => Finset.measurable_sum _ fun b _ => by fun_prop
  refine ⟨fun j i i' => ?_, fun j i i' ω => ?_, fun a b => ?_, fun j M ω => ?_, fun j => ?_,
    fun s hs Φ hΦ hΦb φ hφ hφb => ?_⟩
  · exact Finset.measurable_sum _ fun a _ => Finset.measurable_sum _ fun b _ =>
      (h.meas i i' a b).pow_const q |>.const_mul _
  · simp only [LamArr]
    rw [h.transp i i' ω, Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by
      rw [transpose_apply, mul_comm (lam j b)]
  · have hF' : Measurable fun ω (i i' : ℕ) (x y : k) => 𝓡 (Equiv.swap a b i) (Equiv.swap a b i') ω x y :=
      Measurable.of_eval fun i => Measurable.of_eval fun i' => Measurable.of_eval fun x =>
        Measurable.of_eval fun y => h.meas _ _ x y
    have e1 := Measure.map_map (μ := P) hG hF'
    have e2 := Measure.map_map (μ := P) hG hF
    have := congrArg (fun μ => μ.map G) (h.exch a b)
    rw [e1, e2] at this
    exact this
  · exact lamCompress_psd (G := Matrix.of fun x y : Fin M × k => 𝓡 x.1 y.1 ω x.2 y.2) (h.psd M ω) q (lam j)
  · -- the diagonal `(Q^{∘q} λ, λ) > 0`
    refine ⟨∑ a, ∑ b, lam j a * lam j b * Q a b ^ q, ?_, fun i ω => by simp [LamArr, h.diag]⟩
    have hP := (posDef_iff_dotProduct_mulVec.1 (posDef_hpow hQ q hq)).2 (hlam0 j)
    simp only [dotProduct, mulVec, star_trivial, of_apply, Finset.mul_sum] at hP
    refine hP.trans_eq (Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring)
  · set Φ' : (Fin s → Fin s → k → k → ℝ) → ℝ :=
      fun w => Φ fun j i i' => if i = i' then 0 else ∑ a, ∑ b, lam j a * lam j b * w i i' a b ^ q
    have hΦ' : Measurable Φ' := hΦ.comp (Measurable.of_eval fun j => Measurable.of_eval fun i =>
      Measurable.of_eval fun i' => by
        by_cases hii : i = i'
        · simp only [hii, ite_true]; exact measurable_const
        · simp only [hii, ite_false]
          exact Finset.measurable_sum _ fun a _ => Finset.measurable_sum _ fun b _ => by fun_prop)
    obtain ⟨C, hC⟩ := hΦb
    have key := hgg s hs Φ' hΦ' ⟨C, fun w => hC _⟩ q r lam hlam φ hφ hφb
    exact key

/-- **`prop:sym`, Step 3** (input of `lem:near`): the trace array `T` satisfies the hypotheses of `lem:near`. -/
theorem trace_ggArray (h : OverlapArray P Q 𝓡) (hgg : GGMat P 𝓡) : GGArray P (TrArr 𝓡) := by
  -- `T = Σ_c Λ^{1,e_c}`
  set e := Fintype.equivFin k
  have hlam : ∀ (ℓ ℓ' : ℕ) ω, ∑ j : Fin (Fintype.card k), LamArr 1 (Pi.single (e.symm j) 1) 𝓡 ℓ ℓ' ω =
      TrArr 𝓡 ℓ ℓ' ω := fun ℓ ℓ' ω => by
    rw [Equiv.sum_comp e.symm (fun c => LamArr 1 (Pi.single c 1) 𝓡 ℓ ℓ' ω)]
    simp [LamArr, TrArr, trace, Pi.single_apply]
  have hG : Measurable fun (z : ℕ → ℕ → k → k → ℝ) (i j : ℕ) => ∑ x, z i j x x := by
    refine Measurable.of_eval fun i => Measurable.of_eval fun j => ?_
    exact Finset.measurable_sum _ fun x _ => by fun_prop
  have hF : Measurable fun ω (i i' : ℕ) (x y : k) => 𝓡 i i' ω x y :=
    Measurable.of_eval fun i => Measurable.of_eval fun i' => Measurable.of_eval fun x =>
      Measurable.of_eval fun y => h.meas i i' x y
  refine ⟨fun i j => ?_, fun i j ω => ?_, fun a b => ?_, fun s hs φ hφ hφb ψ hψ hψb => ?_⟩
  · show Measurable fun ω => ∑ x, 𝓡 i j ω x x
    exact Finset.measurable_sum _ fun x _ => h.meas i j x x
  · simp only [TrArr]; rw [h.transp i j ω, trace_transpose]
  · have hF' : Measurable fun ω (i i' : ℕ) (x y : k) => 𝓡 (Equiv.swap a b i) (Equiv.swap a b i') ω x y :=
      Measurable.of_eval fun i => Measurable.of_eval fun i' => Measurable.of_eval fun x =>
        Measurable.of_eval fun y => h.meas _ _ x y
    have e1 := Measure.map_map (μ := P) hG hF'
    have e2 := Measure.map_map (μ := P) hG hF
    have := congrArg (fun μ => μ.map fun (z : ℕ → ℕ → k → k → ℝ) (i j : ℕ) => ∑ x, z i j x x) (h.exch a b)
    rw [e1, e2] at this
    exact this
  · set Φ : (Fin s → Fin s → k → k → ℝ) → ℝ :=
      fun w => φ fun i i' => if i = i' then 0 else ∑ x, w i i' x x with hΦdef
    have hΦ : Measurable Φ := hφ.comp (Measurable.of_eval fun i => Measurable.of_eval fun i' => by
      by_cases hii : i = i'
      · simp only [hii, ite_true]; exact measurable_const
      · simp only [hii, ite_false]; exact Finset.measurable_sum _ fun x _ => by fun_prop)
    obtain ⟨C, hC⟩ := hφb
    obtain ⟨D, hD⟩ := hψb
    have key := hgg s hs Φ hΦ ⟨C, fun w => hC _⟩ 1 (Fintype.card k)
      (fun j => Pi.single (e.symm j) 1)
      (fun j a => by by_cases h' : a = e.symm j <;> simp [h']) (fun x => ψ (∑ c, x c))
      (hψ.comp (Finset.measurable_sum _ fun c _ => measurable_pi_apply c)) ⟨D, fun x => hD _⟩
    have hΦr : ∀ ω, Φ (resMat 𝓡 s ω) = φ (resArr (TrArr 𝓡) s ω) := fun ω => by
      rfl
    simp only [hΦr, hlam] at key
    exact key

/-- **`prop:sym`, Step 2** (three applications of `fact:sync`): the diagonal entries are `1`-Lipschitz
functions of the trace, `𝓡^{cc}_{ℓℓ'} = 𝖫_c(T_{ℓℓ'})`, and for `a ≠ b` the asymmetry is a continuous function of
the trace, `|𝓡^{ab}_{ℓℓ'} − 𝓡^{ba}_{ℓℓ'}| = 𝒜_{ab}(T_{ℓℓ'})` a.s., `ℓ ≠ ℓ'`. -/
theorem sym_step2 (hsync : SyncFact) (hQ : Q.PosDef) (h : OverlapArray P Q 𝓡) (hgg : GGMat P 𝓡) :
    (∃ Lf : k → ℝ → ℝ, (∀ c, LipschitzWith 1 (Lf c)) ∧
      ∀ c (ℓ ℓ' : ℕ), ℓ ≠ ℓ' → ∀ᵐ ω ∂P, 𝓡 ℓ ℓ' ω c c = Lf c (TrArr 𝓡 ℓ ℓ' ω)) ∧
    ∀ a b : k, a ≠ b → ∃ Aab : ℝ → ℝ, Continuous Aab ∧
      ∀ (ℓ ℓ' : ℕ), ℓ ≠ ℓ' → ∀ᵐ ω ∂P, |𝓡 ℓ ℓ' ω a b - 𝓡 ℓ ℓ' ω b a| = Aab (TrArr 𝓡 ℓ ℓ' ω) := by
  classical
  set e := Fintype.equivFin k
  have hd : ∀ (ℓ ℓ' : ℕ) ω, ∑ j : Fin (Fintype.card k), LamArr 1 (Pi.single (e.symm j) 1) 𝓡 ℓ ℓ' ω =
      TrArr 𝓡 ℓ ℓ' ω := fun ℓ ℓ' ω => by
    rw [Equiv.sum_comp e.symm (fun c => LamArr 1 (Pi.single c 1) 𝓡 ℓ ℓ' ω)]
    simp [LamArr, TrArr, trace, Pi.single_apply]
  have hdiag1 : ∀ c (ℓ ℓ' : ℕ) ω, LamArr 1 (Pi.single c 1) 𝓡 ℓ ℓ' ω = 𝓡 ℓ ℓ' ω c c := fun c ℓ ℓ' ω => by
    simp [LamArr, Pi.single_apply]
  -- first application: `𝓡^{cc} = 𝖫_c(T)`
  obtain ⟨L1, hL1, hs1⟩ := hsync P (Fintype.card k) _
    (scalarGG_lam hQ h hgg 1 (Fintype.card k) le_rfl (fun j => Pi.single (e.symm j) 1)
      (fun j a => by by_cases h' : a = e.symm j <;> simp [h'])
      (fun j h0 => by have := congrFun h0 (e.symm j); simp at this))
  have hLc : ∀ c (ℓ ℓ' : ℕ), ℓ ≠ ℓ' → ∀ᵐ ω ∂P, 𝓡 ℓ ℓ' ω c c = L1 (e c) (TrArr 𝓡 ℓ ℓ' ω) := fun c ℓ ℓ' hℓ => by
    filter_upwards [hs1 (e c) ℓ ℓ' hℓ] with ω hω
    simp only [Equiv.symm_apply_apply] at hω
    rw [hd, hdiag1] at hω
    exact hω
  refine ⟨⟨fun c => L1 (e c), fun c => (hL1 _).2, hLc⟩, fun a b hab => ?_⟩
  -- the arrays `Λ^{q, e_a ± e_b}`
  have hpair : ∀ (q : ℕ) (u v : ℝ) (ℓ ℓ' : ℕ) ω, LamArr q (Pi.single a u + Pi.single b v) 𝓡 ℓ ℓ' ω =
      u * u * 𝓡 ℓ ℓ' ω a a ^ q + u * v * 𝓡 ℓ ℓ' ω a b ^ q + v * u * 𝓡 ℓ ℓ' ω b a ^ q +
        v * v * 𝓡 ℓ ℓ' ω b b ^ q := fun q u v ℓ ℓ' ω => by
    simp only [LamArr, Pi.add_apply, Pi.single_apply, add_mul, mul_add, Finset.sum_add_distrib, ite_mul,
      mul_ite, zero_mul, mul_zero, Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    ring
  set lamS : Fin 2 → k → ℝ := ![Pi.single a 1 + Pi.single b 1, Pi.single a 1 + Pi.single b (-1)]
  have hbS : ∀ j c, |lamS j c| ≤ 1 := fun j c => by
    fin_cases j <;> by_cases hca : c = a <;> by_cases hcb : c = b <;>
      simp [lamS, Pi.single_apply, hca, hcb, hab]
  have hnS : ∀ j, lamS j ≠ 0 := fun j h0 => by
    have := congrFun h0 a
    fin_cases j <;> simp [lamS, Pi.single_apply, hab] at this
  obtain ⟨S1, hS1, hs2⟩ := hsync P 2 _ (scalarGG_lam hQ h hgg 1 2 le_rfl lamS hbS hnS)
  obtain ⟨S2, hS2, hs3⟩ := hsync P 2 _ (scalarGG_lam hQ h hgg 2 2 (by norm_num) lamS hbS hnS)
  have cLa : Continuous (L1 (e a)) := (hL1 _).2.continuous
  have cLb : Continuous (L1 (e b)) := (hL1 _).2.continuous
  have cS1 : Continuous (S1 0) := (hS1 0).2.continuous
  have cS2 : Continuous (S2 0) := (hS2 0).2.continuous
  refine ⟨fun t => √(max (2 * (S2 0 (2 * (L1 (e a) t ^ 2 + L1 (e b) t ^ 2)) - (L1 (e a) t ^ 2 + L1 (e b) t ^ 2)) -
      (S1 0 (2 * (L1 (e a) t + L1 (e b) t)) - (L1 (e a) t + L1 (e b) t)) ^ 2) 0), by fun_prop,
      fun ℓ ℓ' hℓ => ?_⟩
  filter_upwards [hLc a ℓ ℓ' hℓ, hLc b ℓ ℓ' hℓ, hs2 0 ℓ ℓ' hℓ, hs3 0 ℓ ℓ' hℓ] with ω ha hb h2 h3
  simp only [Fin.sum_univ_two, lamS, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    hpair] at h2 h3
  rw [← ha, ← hb]
  set x := 𝓡 ℓ ℓ' ω a b
  set y := 𝓡 ℓ ℓ' ω b a
  set A := 𝓡 ℓ ℓ' ω a a
  set B := 𝓡 ℓ ℓ' ω b b
  have e2 : S1 0 (2 * (A + B)) - (A + B) = x + y := by
    have : (1 * 1 * A ^ 1 + 1 * 1 * x ^ 1 + 1 * 1 * y ^ 1 + 1 * 1 * B ^ 1 +
        (1 * 1 * A ^ 1 + 1 * (-1) * x ^ 1 + -1 * 1 * y ^ 1 + -1 * -1 * B ^ 1)) = 2 * (A + B) := by ring
    rw [this] at h2
    linarith
  have e3 : S2 0 (2 * (A ^ 2 + B ^ 2)) - (A ^ 2 + B ^ 2) = x ^ 2 + y ^ 2 := by
    have : (1 * 1 * A ^ 2 + 1 * 1 * x ^ 2 + 1 * 1 * y ^ 2 + 1 * 1 * B ^ 2 +
        (1 * 1 * A ^ 2 + 1 * (-1) * x ^ 2 + -1 * 1 * y ^ 2 + -1 * -1 * B ^ 2)) = 2 * (A ^ 2 + B ^ 2) := by ring
    rw [this] at h3
    linarith
  rw [e2, e3, show 2 * (x ^ 2 + y ^ 2) - (x + y) ^ 2 = (x - y) ^ 2 by ring, max_eq_left (sq_nonneg _),
    Real.sqrt_sq_eq_abs]


/-- Exchangeability moves an almost-sure statement about one overlap `𝓡_{ij}` to `𝓡_{σ(i)σ(j)}` for a
transposition `σ`. -/
lemma ae_swap (h : OverlapArray P Q 𝓡) {S : Set (k → k → ℝ)} (hS : MeasurableSet S) (i j a b : ℕ)
    (hij : ∀ᵐ ω ∂P, (fun x y => 𝓡 i j ω x y) ∈ S) :
    ∀ᵐ ω ∂P, (fun x y => 𝓡 (Equiv.swap a b i) (Equiv.swap a b j) ω x y) ∈ S := by
  have hF : Measurable fun ω (i i' : ℕ) (x y : k) => 𝓡 i i' ω x y :=
    Measurable.of_eval fun i => Measurable.of_eval fun i' => Measurable.of_eval fun x =>
      Measurable.of_eval fun y => h.meas i i' x y
  have hG : Measurable fun ω (i i' : ℕ) (x y : k) => 𝓡 (Equiv.swap a b i) (Equiv.swap a b i') ω x y :=
    Measurable.of_eval fun i => Measurable.of_eval fun i' => Measurable.of_eval fun x =>
      Measurable.of_eval fun y => h.meas _ _ x y
  have hm : Measurable fun z : ℕ → ℕ → k → k → ℝ => z i j := by fun_prop
  have hE : MeasurableSet {z : ℕ → ℕ → k → k → ℝ | z i j ∉ S} := (hm hS).compl
  rw [ae_iff] at hij ⊢
  have h1 : {ω | ¬ (fun x y => 𝓡 (Equiv.swap a b i) (Equiv.swap a b j) ω x y) ∈ S} =
      (fun ω (i i' : ℕ) (x y : k) => 𝓡 (Equiv.swap a b i) (Equiv.swap a b i') ω x y) ⁻¹'
        {z : ℕ → ℕ → k → k → ℝ | z i j ∉ S} := rfl
  have h2 : {ω | ¬ (fun x y => 𝓡 i j ω x y) ∈ S} =
      (fun ω (i i' : ℕ) (x y : k) => 𝓡 i i' ω x y) ⁻¹' {z : ℕ → ℕ → k → k → ℝ | z i j ∉ S} := rfl
  rw [h1, ← Measure.map_apply hG hE, h.exch a b, Measure.map_apply hF hE, ← h2]
  exact hij

/-- An almost-sure statement about `𝓡₀₁` holds for every `𝓡_{ℓℓ'}`, `ℓ ≠ ℓ'` (two transpositions). -/
lemma ae_pair (h : OverlapArray P Q 𝓡) {S : Set (k → k → ℝ)} (hS : MeasurableSet S)
    (h01 : ∀ᵐ ω ∂P, (fun x y => 𝓡 0 1 ω x y) ∈ S) (ℓ ℓ' : ℕ) (hℓ : ℓ ≠ ℓ') :
    ∀ᵐ ω ∂P, (fun x y => 𝓡 ℓ ℓ' ω x y) ∈ S := by
  have hA := ae_swap h hS 0 1 0 ℓ h01
  set u := Equiv.swap 0 ℓ 1
  have hu : u ≠ ℓ := by
    intro hu
    have : Equiv.swap 0 ℓ 1 = Equiv.swap 0 ℓ 0 := by rw [Equiv.swap_apply_left]; exact hu
    exact absurd ((Equiv.swap 0 ℓ).injective this) one_ne_zero
  have hB := ae_swap h hS ℓ u u ℓ' (by simpa [Equiv.swap_apply_left] using hA)
  have e1 : Equiv.swap u ℓ' ℓ = ℓ := Equiv.swap_apply_of_ne_of_ne hu.symm hℓ
  have e2 : Equiv.swap u ℓ' u = ℓ' := Equiv.swap_apply_left _ _
  simpa [e1, e2] using hB

/-- The core of Steps 3–5 of `prop:sym`: the asymmetry function vanishes almost surely on `T₀₁`. Everything except
`fact:sync` and Steps 1–2 (which enter through `sym_step1` and the hypotheses `hA`, `hL`) is proved here, using
`lem:near` (`lem_near_pos`), `lem:tourn` and Steps 4–5 (`sym_core`, `sym_contra`). -/
lemma asym_null (h : OverlapArray P Q 𝓡) (hT : GGArray P (TrArr 𝓡)) {a b : k} {Aab : ℝ → ℝ}
    (hAc : Continuous Aab) {Lf : k → ℝ → ℝ} (hLf : ∀ c, LipschitzWith 1 (Lf c))
    (hL : ∀ c (ℓ ℓ' : ℕ), ℓ ≠ ℓ' → ∀ᵐ ω ∂P, 𝓡 ℓ ℓ' ω c c = Lf c (TrArr 𝓡 ℓ ℓ' ω))
    (hA : ∀ (ℓ ℓ' : ℕ), ℓ ≠ ℓ' → ∀ᵐ ω ∂P, |𝓡 ℓ ℓ' ω a b - 𝓡 ℓ ℓ' ω b a| = Aab (TrArr 𝓡 ℓ ℓ' ω)) :
    P {ω | 0 < Aab (TrArr 𝓡 0 1 ω)} = 0 := by
  by_contra hpos
  have hTm : Measurable (TrArr 𝓡 0 1) := hT.meas 0 1
  -- a level `δ = 1/(j+1)` with positive probability
  have hU : {ω | 0 < Aab (TrArr 𝓡 0 1 ω)} = ⋃ j : ℕ, {ω | 1 / ((j : ℝ) + 1) < Aab (TrArr 𝓡 0 1 ω)} := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    constructor
    · intro hω; obtain ⟨j, hj⟩ := exists_nat_one_div_lt hω; exact ⟨j, hj⟩
    · rintro ⟨j, hj⟩; exact lt_trans (by positivity) hj
  rw [hU, measure_iUnion_null_iff] at hpos
  push Not at hpos
  obtain ⟨j, hj⟩ := hpos
  set δ : ℝ := 1 / ((j : ℝ) + 1)
  have hδ : 0 < δ := by positivity
  -- the bound on the diagonal
  set κ : ℝ := |Q a a| + |Q b b|
  have hκ : 0 ≤ κ := by positivity
  obtain ⟨r, hr, η, hη, hbound⟩ := sym_contra (κ := κ + 1) (by linarith) hδ
  set η' := min η 1
  have hη' : 0 < η' := lt_min hη one_pos
  have hη'1 : η' ≤ 1 := min_le_right _ _
  have hbound' : 2 * √(κ + 1 + η') * √(4 * (κ + 1) / r + 4 * η') < δ := by
    refine lt_of_le_of_lt ?_ hbound
    have := min_le_left η 1
    gcongr
  -- a short interval with positive probability
  set D : Set ℝ := {x | δ < Aab x}
  have hD : IsOpen D := isOpen_lt continuous_const hAc
  have hcover : {ω | δ < Aab (TrArr 𝓡 0 1 ω)} ⊆
      ⋃ q : ℚ, TrArr 𝓡 0 1 ⁻¹' (D ∩ Set.Ioo ((q : ℝ) - η') ((q : ℝ) + η')) := by
    intro ω hω
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show TrArr 𝓡 0 1 ω - η' < TrArr 𝓡 0 1 ω by linarith)
    refine Set.mem_iUnion.2 ⟨q, hω, ?_, ?_⟩ <;> linarith
  have hpos' : P (⋃ q : ℚ, TrArr 𝓡 0 1 ⁻¹' (D ∩ Set.Ioo ((q : ℝ) - η') ((q : ℝ) + η'))) ≠ 0 :=
    fun h0 => hj (measure_mono_null hcover h0)
  rw [Ne, measure_iUnion_null_iff] at hpos'
  push Not at hpos'
  obtain ⟨q, hq⟩ := hpos'
  set B : Set ℝ := D ∩ Set.Ioo ((q : ℝ) - η') ((q : ℝ) + η')
  have hB : MeasurableSet B := hD.measurableSet.inter measurableSet_Ioo
  -- many replicas with all pairwise traces in `B` (`lem:near`)
  set M := 2 ^ (2 * r - 1)
  have hM : 2 ≤ M := by
    have : 1 ≤ 2 * r - 1 := by omega
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ (2 * r - 1) := Nat.pow_le_pow_right (by norm_num) this
  have hz : 0 < P.real (TrArr 𝓡 0 1 ⁻¹' B) :=
    ENNReal.toReal_pos hq (measure_ne_top _ _)
  have hnear := lem_near_pos hT hB hz hM
  -- the almost-sure relations of Step 2 for all pairs among the first `M` replicas
  have hgood : ∀ᵐ ω ∂P, ∀ i i' : ℕ, i ≠ i' →
      (|𝓡 i i' ω a b - 𝓡 i i' ω b a| = Aab (TrArr 𝓡 i i' ω) ∧
        𝓡 i i' ω a a = Lf a (TrArr 𝓡 i i' ω) ∧ 𝓡 i i' ω b b = Lf b (TrArr 𝓡 i i' ω)) := by
    rw [ae_all_iff]; intro i; rw [ae_all_iff]; intro i'
    by_cases hii : i = i'
    · exact Filter.Eventually.of_forall fun _ h => absurd hii h
    · filter_upwards [hA i i' hii, hL a i i' hii, hL b i i' hii] with ω h1 h2 h3 _ using ⟨h1, h2, h3⟩
  -- pick a realisation in both events
  obtain ⟨ω, hωn, hωg⟩ : ∃ ω, ω ∈ evA (TrArr 𝓡) B M ∧ ∀ i i' : ℕ, i ≠ i' →
      (|𝓡 i i' ω a b - 𝓡 i i' ω b a| = Aab (TrArr 𝓡 i i' ω) ∧
        𝓡 i i' ω a a = Lf a (TrArr 𝓡 i i' ω) ∧ 𝓡 i i' ω b b = Lf b (TrArr 𝓡 i i' ω)) := by
    by_contra hno
    have hsub : evA (TrArr 𝓡) B M ⊆ {ω | ¬ ∀ i i' : ℕ, i ≠ i' →
        (|𝓡 i i' ω a b - 𝓡 i i' ω b a| = Aab (TrArr 𝓡 i i' ω) ∧
          𝓡 i i' ω a a = Lf a (TrArr 𝓡 i i' ω) ∧ 𝓡 i i' ω b b = Lf b (TrArr 𝓡 i i' ω))} := by
      intro ω hω hall; exact hno ⟨ω, hω, hall⟩
    have h0 := measure_mono_null hsub (ae_iff.1 hgood)
    have : P.real (evA (TrArr 𝓡) B M) = 0 := by simp [Measure.real, h0]
    linarith
  -- Step 1: Gram vectors at `ω`
  obtain ⟨ρ, hρ⟩ := sym_step1 h M ω
  have hdiag : ∀ (i : Fin M) (c : k), inner ℝ (ρ i c) (ρ i c) = Q c c := fun i c => by
    rw [← hρ, h.diag]
  have hoff : ∀ (i i' : Fin M) (c : k), |inner ℝ (ρ i c) (ρ i' c)| ≤ |Q c c| := fun i i' c => by
    have h1 := abs_real_inner_le_norm (ρ i c) (ρ i' c)
    have h2 := hdiag i c
    have h3 := hdiag i' c
    rw [real_inner_self_eq_norm_sq] at h2 h3
    nlinarith [sq_nonneg (‖ρ i c‖ - ‖ρ i' c‖), le_abs_self (Q c c), norm_nonneg (ρ i c), norm_nonneg (ρ i' c)]
  have hQa : |Q a a| ≤ κ := by simp only [κ]; linarith [abs_nonneg (Q b b)]
  have hQb : |Q b b| ≤ κ := by simp only [κ]; linarith [abs_nonneg (Q a a)]
  have hM0 : 0 < M := by omega
  have hM1 : 1 < M := by omega
  have hTB : ∀ i i' : Fin M, i ≠ i' → TrArr 𝓡 i i' ω ∈ B := fun i i' hii =>
    hωn i i' i.2 i'.2 (fun he => hii (Fin.ext he))
  have hTq : ∀ i i' : Fin M, i ≠ i' → |TrArr 𝓡 i i' ω - q| ≤ η' := fun i i' hii => by
    obtain ⟨-, h1, h2⟩ := hTB i i' hii
    rw [abs_le]; constructor <;> linarith
  have hLip : ∀ c (x y : ℝ), |Lf c x - Lf c y| ≤ |x - y| := fun c x y => by
    have := (hLf c).dist_le_mul x y
    simpa [Real.dist_eq] using this
  have hLq : ∀ c, |𝓡 0 1 ω c c| ≤ κ → 𝓡 0 1 ω c c = Lf c (TrArr 𝓡 0 1 ω) → |Lf c q| ≤ κ + 1 :=
      fun c hc he => by
    have h01 : (⟨0, hM0⟩ : Fin M) ≠ ⟨1, hM1⟩ := by simp [Fin.ext_iff]
    have hc' := hLip c q (TrArr 𝓡 0 1 ω)
    have := hTq _ _ h01
    simp only at this
    rw [he] at hc
    have := abs_sub_abs_le_abs_sub (Lf c q) (Lf c (TrArr 𝓡 0 1 ω))
    rw [abs_sub_comm (q : ℝ)] at hc'
    linarith
  have hR01 : ∀ c, |𝓡 0 1 ω c c| ≤ |Q c c| := fun c => by
    have := hoff ⟨0, hM0⟩ ⟨1, hM1⟩ c
    rwa [← hρ] at this
  -- Steps 4–5 (`sym_core`)
  have hcore := sym_core (E := EuclideanSpace ℝ (Fin M × k)) (fun i => ρ i a) (fun i => ρ i b)
    (Finset.univ : Finset (Fin M)) hr (by simp [M]) (κ := κ + 1) (η := η') (La := Lf a q) (Lb := Lf b q)
    (δ := δ) hη'.le (hLq a ((hR01 a).trans hQa) (hωg 0 1 zero_ne_one).2.1)
    (hLq b ((hR01 b).trans hQb) (hωg 0 1 zero_ne_one).2.2)
    (fun i _ => by rw [hdiag]; linarith [le_abs_self (Q a a)])
    (fun i _ => by rw [hdiag]; linarith [le_abs_self (Q b b)])
    (fun i _ i' _ hii => by
      rw [← hρ, (hωg i i' (fun he => hii (Fin.ext he))).2.1]
      exact (hLip a _ _).trans (hTq i i' hii))
    (fun i _ i' _ hii => by
      rw [← hρ, (hωg i i' (fun he => hii (Fin.ext he))).2.2]
      exact (hLip b _ _).trans (hTq i i' hii))
    (fun i _ i' _ hii => by
      rw [← hρ, ← hρ, h.transp i i' ω, transpose_apply, (hωg i i' (fun he => hii (Fin.ext he))).1]
      exact (hTB i i' hii).1.le)
  have : 2 * √(κ + 1 + η') * √(4 * (κ + 1) / r + 4 * η') < δ := hbound'
  linarith

/-- **`prop:sym`** (with `fact:sync` as the hypothesis `hsync`): an exchangeable overlap array on `𝕊_R(Q)`,
`Q ≻ 0`, satisfying the GG identities is symmetric off the diagonal, `𝓡_{ℓℓ'} = 𝓡_{ℓℓ'}ᵀ` a.s. for `ℓ ≠ ℓ'`. -/
theorem prop_sym (hsync : SyncFact) (hQ : Q.PosDef) (h : OverlapArray P Q 𝓡) (hgg : GGMat P 𝓡) (ℓ ℓ' : ℕ) (hℓ : ℓ ≠ ℓ') :
    ∀ᵐ ω ∂P, (𝓡 ℓ ℓ' ω)ᵀ = 𝓡 ℓ ℓ' ω := by
  obtain ⟨⟨Lf, hLf, hL⟩, hasym⟩ := sym_step2 hsync hQ h hgg
  have hT := trace_ggArray h hgg
  -- off-diagonal entries of `𝓡₀₁` are symmetric a.s.
  have hab : ∀ a b : k, ∀ᵐ ω ∂P, 𝓡 0 1 ω a b = 𝓡 0 1 ω b a := fun a b => by
    by_cases hab : a = b
    · subst hab; exact Filter.Eventually.of_forall fun _ => rfl
    obtain ⟨Aab, hAc, hA⟩ := hasym a b hab
    have hnull := asym_null h hT hAc hLf hL hA
    filter_upwards [hA 0 1 zero_ne_one, (ae_iff (p := fun ω => ¬ 0 < Aab (TrArr 𝓡 0 1 ω))).2 (by simpa using hnull)] with ω h1 h2
    have : |𝓡 0 1 ω a b - 𝓡 0 1 ω b a| ≤ 0 := by rw [h1]; exact not_lt.1 h2
    linarith [abs_nonneg (𝓡 0 1 ω a b - 𝓡 0 1 ω b a), abs_le.1 (this.trans le_rfl)]
  set S : Set (k → k → ℝ) := {z | ∀ a b, z a b = z b a}
  have hS : MeasurableSet S := by
    have : S = ⋂ a, ⋂ b, {z : k → k → ℝ | z a b = z b a} := by ext z; simp [S]
    rw [this]
    exact MeasurableSet.iInter fun a => MeasurableSet.iInter fun b =>
      measurableSet_eq_fun ((measurable_pi_apply b).comp (measurable_pi_apply a))
        ((measurable_pi_apply a).comp (measurable_pi_apply b))
  have h01 : ∀ᵐ ω ∂P, (fun x y => 𝓡 0 1 ω x y) ∈ S := by
    have := ae_all_iff.2 fun a => ae_all_iff.2 fun b => hab a b
    filter_upwards [this] with ω hω using hω
  filter_upwards [ae_pair h hS h01 ℓ ℓ' hℓ] with ω hω
  ext x y
  exact (hω y x)

/-- **`thm:panchenko`** is `prop:sym` (the paper proves the theorem by the proposition). -/
theorem thm_panchenko (hsync : SyncFact) (hQ : Q.PosDef) (h : OverlapArray P Q 𝓡) (hgg : GGMat P 𝓡)
    (ℓ ℓ' : ℕ) (hℓ : ℓ ≠ ℓ') : ∀ᵐ ω ∂P, (𝓡 ℓ ℓ' ω)ᵀ = 𝓡 ℓ ℓ' ω :=
  prop_sym hsync hQ h hgg ℓ ℓ' hℓ

/-- The monomial covariance `C_θ(Γ) = ∏_j (Γ^{∘q} λʲ, λʲ)^{n_j}` of the perturbation in `thm:mgordon`, Step 2. -/
def covMono (q : ℕ) {r : ℕ} (lam : Fin r → k → ℝ) (ns : Fin r → ℕ) (Γ : Matrix k k ℝ) : ℝ :=
  ∏ j, (∑ a, ∑ b, lam j a * lam j b * Γ a b ^ q) ^ ns j

private lemma abs_entry_le_sum_diag (h : OverlapArray P Q 𝓡) (i i' : ℕ) (ω : Ω) (a b : k) :
    |𝓡 i i' ω a b| ≤ ∑ c : k, |Q c c| := by
  let M := max i i' + 1
  obtain ⟨ρ, hρ⟩ := sym_step1 h M ω
  let i₀ : Fin M := ⟨i, Nat.lt_succ_of_le (le_max_left i i')⟩
  let i₁ : Fin M := ⟨i', Nat.lt_succ_of_le (le_max_right i i')⟩
  have h00 : ‖ρ i₀ a‖ ^ 2 = Q a a := by
    rw [← real_inner_self_eq_norm_sq, ← hρ i₀ i₀ a a, h.diag i ω]
  have h11 : ‖ρ i₁ b‖ ^ 2 = Q b b := by
    rw [← real_inner_self_eq_norm_sq, ← hρ i₁ i₁ b b, h.diag i' ω]
  have hcs : |𝓡 i i' ω a b| ≤ ‖ρ i₀ a‖ * ‖ρ i₁ b‖ := by
    rw [show 𝓡 i i' ω a b = inner ℝ (ρ i₀ a) (ρ i₁ b) from hρ i₀ i₁ a b]
    exact abs_real_inner_le_norm (ρ i₀ a) (ρ i₁ b)
  have ham : ‖ρ i₀ a‖ * ‖ρ i₁ b‖ ≤ (‖ρ i₀ a‖ ^ 2 + ‖ρ i₁ b‖ ^ 2) / 2 := by
    nlinarith [sq_nonneg (‖ρ i₀ a‖ - ‖ρ i₁ b‖)]
  have hQa : Q a a ≤ ∑ c : k, |Q c c| :=
    (le_abs_self _).trans (single_le_sum (f := fun c => |Q c c|) (fun _ _ => abs_nonneg _) (mem_univ a))
  have hQb : Q b b ≤ ∑ c : k, |Q c c| :=
    (le_abs_self _).trans (single_le_sum (f := fun c => |Q c c|) (fun _ _ => abs_nonneg _) (mem_univ b))
  linarith

private lemma abs_lamArr_le (h : OverlapArray P Q 𝓡) (q : ℕ) {lam : k → ℝ} (hlam : ∀ a, |lam a| ≤ 1)
    (i i' : ℕ) (ω : Ω) :
    |LamArr q lam 𝓡 i i' ω| ≤ (Fintype.card k : ℝ) ^ 2 * (∑ c : k, |Q c c| + 1) ^ q := by
  set M₁ : ℝ := ∑ c : k, |Q c c|
  have hM₁ : 0 ≤ M₁ := sum_nonneg fun _ _ => abs_nonneg _
  rw [LamArr]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ a : k, |∑ b : k, lam a * lam b * 𝓡 i i' ω a b ^ q|
      ≤ ∑ a : k, ∑ b : k, |lam a * lam b * 𝓡 i i' ω a b ^ q| := sum_le_sum fun a _ => abs_sum_le_sum_abs _ _
    _ ≤ ∑ _a : k, ∑ _b : k, (M₁ + 1) ^ q := sum_le_sum fun a _ => sum_le_sum fun b _ => by
        rw [abs_mul, abs_mul, abs_pow]
        have h1 : |lam a| * |lam b| ≤ 1 := by
          calc |lam a| * |lam b| ≤ 1 * 1 := mul_le_mul (hlam a) (hlam b) (abs_nonneg _) zero_le_one
            _ = 1 := one_mul 1
        have h2 : |𝓡 i i' ω a b| ^ q ≤ (M₁ + 1) ^ q :=
          pow_le_pow_left₀ (abs_nonneg _) ((abs_entry_le_sum_diag h i i' ω a b).trans (by linarith)) q
        calc |lam a| * |lam b| * |𝓡 i i' ω a b| ^ q ≤ 1 * (M₁ + 1) ^ q :=
              mul_le_mul h1 h2 (pow_nonneg (abs_nonneg _) q) zero_le_one
          _ = (M₁ + 1) ^ q := one_mul _
    _ = (Fintype.card k : ℝ) ^ 2 * (M₁ + 1) ^ q := by
        simp [sum_const, nsmul_eq_mul]; ring

private lemma abs_prod_le_prod {ι : Type*} [DecidableEq ι] (t : Finset ι) (f g : ι → ℝ)
    (h : ∀ i ∈ t, |f i| ≤ g i) : |∏ i ∈ t, f i| ≤ ∏ i ∈ t, g i := by
  induction t using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [prod_insert ha, prod_insert ha, abs_mul]
    have hga : 0 ≤ g a := (abs_nonneg (f a)).trans (h a (mem_insert_self a t))
    exact mul_le_mul (h a (mem_insert_self a t)) (ih fun i hi => h i (mem_insert_of_mem hi))
      (abs_nonneg _) hga

private lemma tendsto_prod_finset {ι α : Type*} [DecidableEq ι] {l : Filter α} (t : Finset ι)
    (f : ι → α → ℝ) (g : ι → ℝ) (h : ∀ i ∈ t, Filter.Tendsto (f i) l (nhds (g i))) :
    Filter.Tendsto (fun x => ∏ i ∈ t, f i x) l (nhds (∏ i ∈ t, g i)) := by
  induction t using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | @insert a t ha ih =>
    have hfun : (fun x => ∏ i ∈ insert a t, f i x) = fun x => f a x * ∏ i ∈ t, f i x :=
      funext fun x => prod_insert ha
    rw [hfun, prod_insert ha]
    exact (h a (mem_insert_self a t)).mul (ih fun i hi => h i (mem_insert_of_mem hi))

private lemma continuous_prod_finset {ι X : Type*} [DecidableEq ι] [TopologicalSpace X] (t : Finset ι)
    (f : ι → X → ℝ) (h : ∀ i ∈ t, Continuous (f i)) :
    Continuous (fun x => ∏ i ∈ t, f i x) := by
  induction t using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a t ha ih =>
    have hfun : (fun x => ∏ i ∈ insert a t, f i x) = fun x => f a x * ∏ i ∈ t, f i x :=
      funext fun x => prod_insert ha
    rw [hfun]
    exact (h a (mem_insert_self a t)).mul (ih fun i hi => h i (mem_insert_of_mem hi))

private lemma integrable_finset_sum_meas {α : Type*} [MeasurableSpace α] {ι : Type*} [DecidableEq ι]
    (t : Finset ι) (μ : ι → Measure α) (f : α → ℝ) (hf : ∀ i ∈ t, Integrable f (μ i)) :
    Integrable f (∑ i ∈ t, μ i) := by
  induction t using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [sum_insert ha]
    exact (hf a (mem_insert_self a t)).add_measure (ih fun i hi => hf i (mem_insert_of_mem hi))

private lemma integral_finset_sum_meas {α : Type*} [MeasurableSpace α] {ι : Type*} [DecidableEq ι]
    (t : Finset ι) (μ : ι → Measure α) (f : α → ℝ) (hf : ∀ i ∈ t, Integrable f (μ i)) :
    ∫ x, f x ∂(∑ i ∈ t, μ i) = ∑ i ∈ t, ∫ x, f x ∂(μ i) := by
  induction t using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [sum_insert ha, sum_insert ha,
      MeasureTheory.integral_add_measure (hf a (mem_insert_self a t))
        (integrable_finset_sum_meas t μ f fun i hi => hf i (mem_insert_of_mem hi)),
      ih fun i hi => hf i (mem_insert_of_mem hi)]

/-- **`app:sync`, verification of the hypotheses in `thm:mgordon`** ("limit identities"): the GG identities for the
monomial covariances with rational `λʲ ∈ [−1,1]^k` and all bounded continuous `Φ` imply `GGMat`. -/
theorem gg_extend (h : OverlapArray P Q 𝓡)
    (hmono : ∀ s, 2 ≤ s → ∀ Φ : (Fin s → Fin s → k → k → ℝ) → ℝ, Continuous Φ → (∀ w, |Φ w| ≤ 1) →
      ∀ (q r : ℕ) (lam : Fin r → k → ℚ) (ns : Fin r → ℕ), (∀ j a, |lam j a| ≤ 1) →
        ∫ ω, Φ (resMat 𝓡 s ω) * covMono q (fun j a => (lam j a : ℝ)) ns (𝓡 0 s ω) ∂P =
          1 / s * (∫ ω, Φ (resMat 𝓡 s ω) ∂P) * (∫ ω, covMono q (fun j a => (lam j a : ℝ)) ns (𝓡 0 1 ω) ∂P) +
            1 / s * ∑ ℓ ∈ Ico 1 s, ∫ ω, Φ (resMat 𝓡 s ω) * covMono q (fun j a => (lam j a : ℝ)) ns (𝓡 0 ℓ ω) ∂P) :
    GGMat P 𝓡 := by
  intro s hs Φ hΦm ⟨CΦ, hΦb⟩ q r lam hlam φ hφm ⟨Cφ, hφb⟩
  have : BorelSpace (k → ℝ) := Pi.borelSpace
  have : BorelSpace (k → k → ℝ) := Pi.borelSpace
  have : BorelSpace (Fin s → k → k → ℝ) := Pi.borelSpace
  have : BorelSpace (Fin s → Fin s → k → k → ℝ) := Pi.borelSpace
  -- Step 1: extend `hmono` from rational `lam` to real `lam` by dominated convergence
  have hmono_real : ∀ Ψ : (Fin s → Fin s → k → k → ℝ) → ℝ, Continuous Ψ → (∃ C, ∀ w, |Ψ w| ≤ C) →
      ∀ (ns : Fin r → ℕ),
        ∫ ω, Ψ (resMat 𝓡 s ω) * covMono q lam ns (𝓡 0 s ω) ∂P =
          1 / s * (∫ ω, Ψ (resMat 𝓡 s ω) ∂P) * (∫ ω, covMono q lam ns (𝓡 0 1 ω) ∂P) +
            1 / s * ∑ ℓ ∈ Ico 1 s, ∫ ω, Ψ (resMat 𝓡 s ω) * covMono q lam ns (𝓡 0 ℓ ω) ∂P := by
    intro Ψ hΨc ⟨CΨ, hΨb⟩ ns
    set C₁ := max CΨ 1
    have hC₁ : 0 < C₁ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    -- Approximate each `lam j a ∈ [-1, 1]` by rationals in `[-1, 1]`
    have hex_rat : ∀ j a, ∃ seq : ℕ → ℚ, (∀ n, |seq n| ≤ 1) ∧
        Filter.Tendsto (fun n => (seq n : ℝ)) Filter.atTop (nhds (lam j a)) := fun j a => by
      have hseq : ∀ n : ℕ, ∃ q' : ℚ, |q'| ≤ 1 ∧ |(q' : ℝ) - lam j a| < 1 / (n + 1 : ℝ) := fun n => by
        have hpos : (0 : ℝ) < 1 / (n + 1 : ℝ) := by positivity
        set lo := max (-1 : ℝ) (lam j a - 1 / (n + 1 : ℝ))
        set hi := min (1 : ℝ) (lam j a + 1 / (n + 1 : ℝ))
        have hlt : lo < hi := by
          simp only [lo, hi, max_lt_iff, lt_min_iff]
          have h1 := (abs_le.1 (hlam j a)).1
          have h2 := (abs_le.1 (hlam j a)).2
          exact ⟨⟨by norm_num, by linarith⟩, ⟨by linarith, by linarith⟩⟩
        obtain ⟨q', hq1, hq2⟩ := exists_rat_btwn hlt
        refine ⟨q', ?_, ?_⟩
        · have hlo : (-1 : ℝ) ≤ (q' : ℝ) := (le_max_left _ _).trans hq1.le
          have hhi : (q' : ℝ) ≤ 1 := hq2.le.trans (min_le_left _ _)
          exact_mod_cast abs_le.2 ⟨hlo, hhi⟩
        · have hlo : lam j a - 1 / (n + 1 : ℝ) < (q' : ℝ) := lt_of_le_of_lt (le_max_right _ _) hq1
          have hhi : (q' : ℝ) < lam j a + 1 / (n + 1 : ℝ) := lt_of_lt_of_le hq2 (min_le_right _ _)
          exact abs_sub_lt_iff.2 ⟨by linarith, by linarith⟩
      choose seq hseq1 hseq2 using hseq
      refine ⟨seq, hseq1, Metric.tendsto_atTop.2 fun ε hε => ?_⟩
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
      refine ⟨N, fun n hn => ?_⟩
      rw [Real.dist_eq]
      refine (hseq2 n).trans_le ?_
      have : (N : ℝ) + 1 ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hn 1
      exact (one_div_le_one_div_of_le (by positivity) this).trans hN.le
    choose seq hseq1 hseq2 using hex_rat
    set M₂ := (Fintype.card k : ℝ) ^ 2 * (∑ c : k, |Q c c| + 1) ^ q
    have hM₂ : 0 ≤ M₂ := by positivity
    have hcov_le : ∀ (lam' : Fin r → k → ℝ) (hlam' : ∀ j a, |lam' j a| ≤ 1) (ℓ : ℕ) (ω : Ω),
        |covMono q lam' ns (𝓡 0 ℓ ω)| ≤ ∏ j : Fin r, M₂ ^ ns j := fun lam' hlam' ℓ ω => by
      rw [covMono]
      refine abs_prod_le_prod univ _ _ fun j _ => ?_
      rw [abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (abs_lamArr_le h q (hlam' j) 0 ℓ ω) (ns j)
    have hcov_tendsto : ∀ ℓ ω, Filter.Tendsto
        (fun n => covMono q (fun j a => (seq j a n : ℝ)) ns (𝓡 0 ℓ ω))
        Filter.atTop (nhds (covMono q lam ns (𝓡 0 ℓ ω))) := fun ℓ ω => by
      unfold covMono
      exact tendsto_prod_finset univ _ _ fun j _ =>
        (tendsto_finsetSum univ fun a _ => tendsto_finsetSum univ fun b _ =>
          ((hseq2 j a).mul (hseq2 j b)).mul tendsto_const_nhds).pow (ns j)
    have hm_res : Measurable (resMat 𝓡 s) :=
      measurable_pi_iff.2 fun i => measurable_pi_iff.2 fun i' =>
        measurable_pi_iff.2 fun a => measurable_pi_iff.2 fun b => h.meas i i' a b
    have hm_cov : ∀ (lam' : Fin r → k → ℝ) (ℓ : ℕ), Measurable (fun ω => covMono q lam' ns (𝓡 0 ℓ ω)) :=
      fun lam' ℓ => Finset.measurable_prod univ fun j _ =>
        (Finset.measurable_sum univ fun a _ => Finset.measurable_sum univ fun b _ =>
          measurable_const.mul ((h.meas 0 ℓ a b).pow_const q)).pow_const (ns j)
    have hlim_prod : ∀ ℓ, Filter.Tendsto
        (fun n => ∫ ω, Ψ (resMat 𝓡 s ω) * covMono q (fun j a => (seq j a n : ℝ)) ns (𝓡 0 ℓ ω) ∂P)
        Filter.atTop (nhds (∫ ω, Ψ (resMat 𝓡 s ω) * covMono q lam ns (𝓡 0 ℓ ω) ∂P)) := fun ℓ => by
      refine tendsto_integral_of_dominated_convergence (fun _ => C₁ * ∏ j : Fin r, M₂ ^ ns j)
        (fun n => ((hΨc.measurable.comp hm_res).mul (hm_cov _ ℓ)).aestronglyMeasurable)
        (integrable_const _)
        (fun n => Filter.Eventually.of_forall fun ω => by
          rw [Real.norm_eq_abs, abs_mul]
          refine mul_le_mul ((hΨb _).trans (le_max_left _ _))
            (hcov_le _ (fun j a => by exact_mod_cast hseq1 j a n) ℓ ω) (abs_nonneg _) hC₁.le)
        (Filter.Eventually.of_forall fun ω => tendsto_const_nhds.mul (hcov_tendsto ℓ ω))
    have hlim_single : Filter.Tendsto
        (fun n => ∫ ω, covMono q (fun j a => (seq j a n : ℝ)) ns (𝓡 0 1 ω) ∂P)
        Filter.atTop (nhds (∫ ω, covMono q lam ns (𝓡 0 1 ω) ∂P)) := by
      refine tendsto_integral_of_dominated_convergence (fun _ => ∏ j : Fin r, M₂ ^ ns j)
        (fun n => (hm_cov _ 1).aestronglyMeasurable) (integrable_const _)
        (fun n => Filter.Eventually.of_forall fun ω => by
          rw [Real.norm_eq_abs]
          exact hcov_le _ (fun j a => by exact_mod_cast hseq1 j a n) 1 ω)
        (Filter.Eventually.of_forall fun ω => hcov_tendsto 1 ω)
    have heq_n : ∀ n : ℕ,
        ∫ ω, Ψ (resMat 𝓡 s ω) * covMono q (fun j a => (seq j a n : ℝ)) ns (𝓡 0 s ω) ∂P =
          1 / s * (∫ ω, Ψ (resMat 𝓡 s ω) ∂P) * (∫ ω, covMono q (fun j a => (seq j a n : ℝ)) ns (𝓡 0 1 ω) ∂P) +
            1 / s * ∑ ℓ ∈ Ico 1 s, ∫ ω, Ψ (resMat 𝓡 s ω) * covMono q (fun j a => (seq j a n : ℝ)) ns (𝓡 0 ℓ ω) ∂P := fun n => by
      have hscaled := hmono s hs (fun w => Ψ w / C₁) (hΨc.div_const C₁)
        (fun w => by
          rw [abs_div, abs_of_pos hC₁, div_le_one hC₁]
          exact (hΨb w).trans (le_max_left _ _))
        q r (fun j a => seq j a n) ns (fun j a => hseq1 j a n)
      have hmul := congrArg (C₁ * ·) hscaled
      simp only [mul_add, mul_sum] at hmul
      have hsimp1 : ∀ (f : Ω → ℝ), C₁ * ∫ ω, Ψ (resMat 𝓡 s ω) / C₁ * f ω ∂P =
          ∫ ω, Ψ (resMat 𝓡 s ω) * f ω ∂P := fun f => by
        rw [← integral_const_mul]; congr 1; ext ω; field_simp [hC₁.ne']
      have hsimp2 : C₁ * (1 / (s : ℝ) * (∫ ω, Ψ (resMat 𝓡 s ω) / C₁ ∂P) *
          (∫ ω, covMono q (fun j a => (seq j a n : ℝ)) ns (𝓡 0 1 ω) ∂P)) =
          1 / (s : ℝ) * (∫ ω, Ψ (resMat 𝓡 s ω) ∂P) *
            (∫ ω, covMono q (fun j a => (seq j a n : ℝ)) ns (𝓡 0 1 ω) ∂P) := by
        rw [integral_div]; field_simp [hC₁.ne']
      rw [hsimp1, hsimp2] at hmul
      rw [hmul]
      congr 1
      rw [mul_sum]
      refine sum_congr rfl fun ℓ _ => ?_
      rw [← mul_assoc, mul_comm C₁ (1 / (s : ℝ)), mul_assoc, hsimp1]
    have hlim_rhs : Filter.Tendsto (fun n =>
        1 / (s : ℝ) * (∫ ω, Ψ (resMat 𝓡 s ω) ∂P) * (∫ ω, covMono q (fun j a => (seq j a n : ℝ)) ns (𝓡 0 1 ω) ∂P) +
          1 / (s : ℝ) * ∑ ℓ ∈ Ico 1 s, ∫ ω, Ψ (resMat 𝓡 s ω) * covMono q (fun j a => (seq j a n : ℝ)) ns (𝓡 0 ℓ ω) ∂P)
        Filter.atTop (nhds (
        1 / (s : ℝ) * (∫ ω, Ψ (resMat 𝓡 s ω) ∂P) * (∫ ω, covMono q lam ns (𝓡 0 1 ω) ∂P) +
          1 / (s : ℝ) * ∑ ℓ ∈ Ico 1 s, ∫ ω, Ψ (resMat 𝓡 s ω) * covMono q lam ns (𝓡 0 ℓ ω) ∂P)) :=
      (tendsto_const_nhds.mul hlim_single).add
        (tendsto_const_nhds.mul (tendsto_finsetSum _ fun ℓ _ => hlim_prod ℓ))
    exact tendsto_nhds_unique (hlim_prod s) (by simpa only [← heq_n] using hlim_rhs)
  -- Step 2: form the two probability measures on the compact product box `K₁ × K₂`
  let E₁ := Fin s → Fin s → k → k → ℝ
  let E₂ := Fin r → ℝ
  set M₁ : ℝ := ∑ c : k, |Q c c|
  set M₂ : ℝ := (Fintype.card k : ℝ) ^ 2 * (M₁ + 1) ^ q
  have hM₁ : 0 ≤ M₁ := sum_nonneg fun _ _ => abs_nonneg _
  have hM₂ : 0 ≤ M₂ := by positivity
  let K₁ : Set E₁ := Metric.closedBall 0 M₁
  let K₂ : Set E₂ := Metric.closedBall 0 M₂
  have hK₁c : IsCompact K₁ := isCompact_closedBall 0 M₁
  have hK₂c : IsCompact K₂ := isCompact_closedBall 0 M₂
  have : CompactSpace K₁ := isCompact_iff_compactSpace.1 hK₁c
  have : CompactSpace K₂ := isCompact_iff_compactSpace.1 hK₂c
  have : BorelSpace E₁ := inferInstance
  have : BorelSpace E₂ := inferInstance
  have : BorelSpace K₁ := Subtype.borelSpace (· ∈ K₁)
  have : BorelSpace K₂ := Subtype.borelSpace (· ∈ K₂)
  have : BorelSpace (K₁ × K₂) := Prod.borelSpace
  let X : Ω → K₁ := fun ω => ⟨resMat 𝓡 s ω, by
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg hM₁]
    intro i; rw [pi_norm_le_iff_of_nonneg hM₁]
    intro i'; rw [pi_norm_le_iff_of_nonneg hM₁]
    intro a; rw [pi_norm_le_iff_of_nonneg hM₁]
    intro b; rw [Real.norm_eq_abs]; exact abs_entry_le_sum_diag h i i' ω a b⟩
  let Y : ℕ → Ω → K₂ := fun ℓ ω => ⟨fun j => LamArr q (lam j) 𝓡 0 ℓ ω, by
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg hM₂]
    intro j; rw [Real.norm_eq_abs]; exact abs_lamArr_le h q (hlam j) 0 ℓ ω⟩
  have hmX0 : Measurable (resMat 𝓡 s) :=
    measurable_pi_iff.2 fun i => measurable_pi_iff.2 fun i' =>
      measurable_pi_iff.2 fun a => measurable_pi_iff.2 fun b => h.meas i i' a b
  have hmX : Measurable X := hmX0.subtype_mk
  have hmY : ∀ ℓ, Measurable (Y ℓ) := fun ℓ =>
    (measurable_pi_iff.2 fun j => Finset.measurable_sum univ fun a _ =>
      Finset.measurable_sum univ fun b _ =>
        measurable_const.mul ((h.meas 0 ℓ a b).pow_const q)).subtype_mk
  let ν₁ : Measure (K₁ × K₂) := P.map (fun ω => (X ω, Y s ω))
  let w_s : ENNReal := ENNReal.ofReal (1 / (s : ℝ))
  let ν₂ : Measure (K₁ × K₂) :=
    w_s • ((P.map X).prod (P.map (Y 1))) + w_s • ∑ ℓ ∈ Ico 1 s, P.map (fun ω => (X ω, Y ℓ ω))
  have : IsProbabilityMeasure (P.map X) :=
    ⟨by rw [Measure.map_apply hmX MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have : ∀ ℓ, IsProbabilityMeasure (P.map (Y ℓ)) := fun ℓ =>
    ⟨by rw [Measure.map_apply (hmY ℓ) MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have : ∀ ℓ, IsProbabilityMeasure (P.map (fun ω => (X ω, Y ℓ ω))) := fun ℓ =>
    ⟨by rw [Measure.map_apply (hmX.prodMk (hmY ℓ)) MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have : IsFiniteMeasure ν₁ := inferInstance
  have hfin_sum : IsFiniteMeasure (∑ ℓ ∈ Ico 1 s, P.map (fun ω => (X ω, Y ℓ ω))) := inferInstance
  have hfin_smul1 : IsFiniteMeasure (w_s • ((P.map X).prod (P.map (Y 1)))) :=
    ⟨by simp [w_s]⟩
  have hfin_smul2 : IsFiniteMeasure (w_s • ∑ ℓ ∈ Ico 1 s, P.map (fun ω => (X ω, Y ℓ ω))) :=
    ⟨by
      rw [Measure.smul_apply, smul_eq_mul]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)⟩
  have : IsFiniteMeasure ν₂ := inferInstance
  -- Helper: evaluate `∫ p, F p ∂ν₁` and `∫ p, F p ∂ν₂` for bounded measurable `F`
  have hint_ν₁ : ∀ (F : K₁ × K₂ → ℝ), Measurable F → (∃ C, ∀ p, |F p| ≤ C) →
      ∫ p, F p ∂ν₁ = ∫ ω, F (X ω, Y s ω) ∂P := fun F hFm _ =>
    integral_map (hmX.prodMk (hmY s)).aemeasurable hFm.aestronglyMeasurable
  have hint_ν₂ : ∀ (F₁ : K₁ → ℝ) (F₂ : K₂ → ℝ), Measurable F₁ → (∃ C, ∀ x, |F₁ x| ≤ C) →
      Measurable F₂ → (∃ C, ∀ y, |F₂ y| ≤ C) →
      ∫ p, F₁ p.1 * F₂ p.2 ∂ν₂ =
        1 / (s : ℝ) * (∫ ω, F₁ (X ω) ∂P) * (∫ ω, F₂ (Y 1 ω) ∂P) +
          1 / (s : ℝ) * ∑ ℓ ∈ Ico 1 s, ∫ ω, F₁ (X ω) * F₂ (Y ℓ ω) ∂P := fun F₁ F₂ h1 ⟨C₁, hb1⟩ h2 ⟨C₂, hb2⟩ => by
    have hFm : Measurable (fun p : K₁ × K₂ => F₁ p.1 * F₂ p.2) :=
      (h1.comp measurable_fst).mul (h2.comp measurable_snd)
    have hFb : ∀ p : K₁ × K₂, |F₁ p.1 * F₂ p.2| ≤ max C₁ 0 * max C₂ 0 := fun p => by
      rw [abs_mul]
      exact mul_le_mul ((hb1 p.1).trans (le_max_left _ _)) ((hb2 p.2).trans (le_max_left _ _))
        (abs_nonneg _) (le_max_right _ _)
    have hint_of : ∀ (μ : Measure (K₁ × K₂)) [IsFiniteMeasure μ],
        Integrable (fun p : K₁ × K₂ => F₁ p.1 * F₂ p.2) μ := fun μ _ =>
      Integrable.of_bound hFm.aestronglyMeasurable (max C₁ 0 * max C₂ 0)
        (Filter.Eventually.of_forall fun p => by rw [Real.norm_eq_abs]; exact hFb p)
    have hws_toReal : w_s.toReal = 1 / (s : ℝ) := ENNReal.toReal_ofReal (by positivity)
    rw [MeasureTheory.integral_add_measure (hint_of _) (hint_of _),
      MeasureTheory.integral_smul_measure, MeasureTheory.integral_smul_measure,
      smul_eq_mul, smul_eq_mul, hws_toReal]
    congr 1
    · rw [MeasureTheory.integral_prod_mul,
        integral_map hmX.aemeasurable h1.aestronglyMeasurable,
        integral_map (hmY 1).aemeasurable h2.aestronglyMeasurable, mul_assoc]
    · rw [integral_finset_sum_meas (Ico 1 s) (fun ℓ => P.map (fun ω => (X ω, Y ℓ ω))) _
        (fun ℓ _ => hint_of _)]
      congr 1
      refine sum_congr rfl fun ℓ _ => ?_
      exact integral_map (hmX.prodMk (hmY ℓ)).aemeasurable hFm.aestronglyMeasurable
  -- Step 3: show `ν₁ = ν₂` using `ext_of_forall_mem_subalgebra_integral_eq_of_polish`
  -- Coordinatewise retraction `E₁ → K₁`
  let clamp₁ : ℝ → ℝ := fun t => max (-M₁) (min M₁ t)
  have hclamp₁_cont : Continuous clamp₁ := continuous_const.max (continuous_const.min continuous_id)
  have hclamp₁_abs : ∀ t, |clamp₁ t| ≤ M₁ := fun t => by
    rw [abs_le]; exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have hclamp₁_id : ∀ t, |t| ≤ M₁ → clamp₁ t = t := fun t ht => by
    obtain ⟨h1, h2⟩ := abs_le.1 ht
    simp only [clamp₁, min_eq_right h2, max_eq_right h1]
  let retr₁ : E₁ → K₁ := fun w => ⟨fun i i' a b => clamp₁ (w i i' a b), by
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg hM₁]
    intro i; rw [pi_norm_le_iff_of_nonneg hM₁]
    intro i'; rw [pi_norm_le_iff_of_nonneg hM₁]
    intro a; rw [pi_norm_le_iff_of_nonneg hM₁]
    intro b; rw [Real.norm_eq_abs]; exact hclamp₁_abs _⟩
  have hretr₁_cont : Continuous retr₁ :=
    (continuous_pi fun i => continuous_pi fun i' => continuous_pi fun a => continuous_pi fun b =>
      hclamp₁_cont.comp ((continuous_apply b).comp ((continuous_apply a).comp
        ((continuous_apply i').comp (continuous_apply i))))).subtype_mk _
  have hretr₁_id : ∀ x : K₁, retr₁ x.1 = x := fun x => by
    apply Subtype.ext; ext i i' a b
    have hx := x.2
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg hM₁] at hx
    have h1 := hx i; rw [pi_norm_le_iff_of_nonneg hM₁] at h1
    have h2 := h1 i'; rw [pi_norm_le_iff_of_nonneg hM₁] at h2
    have h3 := h2 a; rw [pi_norm_le_iff_of_nonneg hM₁] at h3
    have h4 := h3 b; rw [Real.norm_eq_abs] at h4
    exact hclamp₁_id _ h4
  -- Subalgebra of `(K₁ × K₂) →ᵇ ℝ` of finite linear combinations of `f(x) * ∏_j y_j^(ns j)`
  let prodElem (f : K₁ →ᵇ ℝ) (ns : Fin r → ℕ) : (K₁ × K₂) →ᵇ ℝ :=
    BoundedContinuousFunction.mkOfCompact ⟨fun p => f p.1 * ∏ j : Fin r, p.2.1 j ^ ns j,
      (f.continuous.comp continuous_fst).mul
        (continuous_prod_finset univ _ fun j _ => ((continuous_apply j).comp (continuous_subtype_val.comp continuous_snd)).pow (ns j))⟩
  let Sprod : Set ((K₁ × K₂) →ᵇ ℝ) := {g | ∃ f ns, g = prodElem f ns}
  let Bmod : Submodule ℝ ((K₁ × K₂) →ᵇ ℝ) := Submodule.span ℝ Sprod
  have hB_one : (1 : (K₁ × K₂) →ᵇ ℝ) ∈ Bmod := Submodule.subset_span ⟨1, 0, by ext p; simp [prodElem]⟩
  have hB_mul : ∀ {g₁ g₂}, g₁ ∈ Bmod → g₂ ∈ Bmod → g₁ * g₂ ∈ Bmod := fun {g₁ g₂} hg₁ hg₂ => by
    induction hg₁ using Submodule.span_induction with
    | mem u hu =>
      obtain ⟨f₁, ns₁, rfl⟩ := hu
      induction hg₂ using Submodule.span_induction with
      | mem v hv =>
        obtain ⟨f₂, ns₂, rfl⟩ := hv
        refine Submodule.subset_span ⟨f₁ * f₂, ns₁ + ns₂, ?_⟩
        ext p
        simp only [prodElem, BoundedContinuousFunction.coe_mul, Pi.mul_apply,
          BoundedContinuousFunction.mkOfCompact_apply, ContinuousMap.coe_mk, Pi.add_apply, pow_add,
          prod_mul_distrib]
        ring
      | zero => simp
      | add x y _ _ hx hy => rw [mul_add]; exact Bmod.add_mem hx hy
      | smul c x _ hx => rw [mul_smul_comm]; exact Bmod.smul_mem c hx
    | zero => simp
    | add x y _ _ hx hy => rw [add_mul]; exact Bmod.add_mem hx hy
    | smul c x _ hx => rw [smul_mul_assoc]; exact Bmod.smul_mem c hx
  let B : StarSubalgebra ℝ ((K₁ × K₂) →ᵇ ℝ) :=
    { carrier := Bmod
      mul_mem' := hB_mul
      one_mem' := hB_one
      add_mem' := Bmod.add_mem
      zero_mem' := Bmod.zero_mem
      algebraMap_mem' := fun c => by
        rw [Algebra.algebraMap_eq_smul_one]
        exact Bmod.smul_mem c hB_one
      star_mem' := fun {g} hg => by
        have hsg : star g = g := by ext p; simp
        rwa [hsg] }
  -- `B` separates points of `K₁ × K₂`
  have hB_sep : (B.map (BoundedContinuousFunction.toContinuousMapStarₐ ℝ)).SeparatesPoints := by
    intro ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ hne
    by_cases hx : x₁ = x₂
    · subst hx
      have hy : y₁ ≠ y₂ := fun h => hne (by rw [h])
      have hy' : y₁.1 ≠ y₂.1 := fun h => hy (Subtype.ext h)
      obtain ⟨j, hj⟩ := Function.ne_iff.1 hy'
      have hmem : prodElem 1 (Pi.single j 1) ∈ B :=
        Submodule.subset_span ⟨1, Pi.single j 1, rfl⟩
      refine ⟨⇑((BoundedContinuousFunction.toContinuousMapStarₐ ℝ) (prodElem 1 (Pi.single j 1))),
        ⟨_, StarSubalgebra.mem_map.2 ⟨_, hmem, rfl⟩, rfl⟩, ?_⟩
      have heval : ∀ y : K₂, (prodElem 1 (Pi.single j 1)) (x₁, y) = y.1 j := fun y => by
        simp only [prodElem, BoundedContinuousFunction.mkOfCompact_apply, ContinuousMap.coe_mk,
          BoundedContinuousFunction.coe_one, Pi.one_apply, one_mul]
        rw [prod_eq_single j]
        · simp
        · intro j' _ hne'; simp [Pi.single_eq_of_ne hne']
        · intro h'; exact absurd (mem_univ j) h'
      change (prodElem 1 (Pi.single j 1)) (x₁, y₁) ≠ (prodElem 1 (Pi.single j 1)) (x₁, y₂)
      rw [heval, heval]; exact hj
    · let f : K₁ →ᵇ ℝ := BoundedContinuousFunction.mkOfCompact
        ⟨fun x => dist x x₁, continuous_id.dist continuous_const⟩
      have hmem : prodElem f 0 ∈ B := Submodule.subset_span ⟨f, 0, rfl⟩
      refine ⟨⇑((BoundedContinuousFunction.toContinuousMapStarₐ ℝ) (prodElem f 0)),
        ⟨_, StarSubalgebra.mem_map.2 ⟨_, hmem, rfl⟩, rfl⟩, ?_⟩
      change (prodElem f 0) (x₁, y₁) ≠ (prodElem f 0) (x₂, y₂)
      simp only [prodElem, BoundedContinuousFunction.mkOfCompact_apply, ContinuousMap.coe_mk,
        Pi.zero_apply, pow_zero, prod_const_one, mul_one, f, dist_self]
      exact (dist_pos.2 (Ne.symm hx)).ne
  -- Every `g ∈ B` has `∫ p, g p ∂ν₁ = ∫ p, g p ∂ν₂`
  have hgen_eq : ∀ (f : K₁ →ᵇ ℝ) (ns : Fin r → ℕ),
      ∫ p, f p.1 * (∏ j : Fin r, p.2.1 j ^ ns j) ∂ν₁ =
        ∫ p, f p.1 * (∏ j : Fin r, p.2.1 j ^ ns j) ∂ν₂ := fun f ns => by
    have hmon_c : Continuous (fun y : K₂ => ∏ j : Fin r, y.1 j ^ ns j) :=
      continuous_prod_finset univ _ fun j _ => ((continuous_apply j).comp continuous_subtypeVal).pow (ns j)
    have hmon_b : ∃ C, ∀ y : K₂, |∏ j : Fin r, y.1 j ^ ns j| ≤ C := by
      refine ⟨∏ j : Fin r, M₂ ^ ns j, fun y => ?_⟩
      refine abs_prod_le_prod univ _ _ fun j _ => ?_
      rw [abs_pow]
      have hy := y.2
      rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg hM₂] at hy
      have hj := hy j; rw [Real.norm_eq_abs] at hj
      exact pow_le_pow_left₀ (abs_nonneg _) hj (ns j)
    have hf_b : ∃ C, ∀ x : K₁, |f x| ≤ C := ⟨‖f‖, fun x => by
      rw [← Real.norm_eq_abs]; exact f.norm_coe_le_norm x⟩
    rw [hint_ν₁ (fun p => f p.1 * ∏ j, p.2.1 j ^ ns j)
        ((f.continuous.measurable.comp measurable_fst).mul (hmon_c.measurable.comp measurable_snd))
        (by
          obtain ⟨C₁, hC₁⟩ := hf_b; obtain ⟨C₂, hC₂⟩ := hmon_b
          exact ⟨max C₁ 0 * max C₂ 0, fun p => by
            rw [abs_mul]; exact mul_le_mul ((hC₁ _).trans (le_max_left _ _)) ((hC₂ _).trans (le_max_left _ _))
              (abs_nonneg _) (le_max_right _ _)⟩),
      hint_ν₂ f (fun y => ∏ j, y.1 j ^ ns j) f.continuous.measurable hf_b hmon_c.measurable hmon_b]
    let Ψ : E₁ → ℝ := fun w => f (retr₁ w)
    have hΨc : Continuous Ψ := f.continuous.comp hretr₁_cont
    have hΨb : ∃ C, ∀ w, |Ψ w| ≤ C := ⟨‖f‖, fun w => by rw [← Real.norm_eq_abs]; exact f.norm_coe_le_norm _⟩
    have hΨX : ∀ ω, Ψ (resMat 𝓡 s ω) = f (X ω) := fun ω => by
      change f (retr₁ (X ω).1) = f (X ω); rw [hretr₁_id]
    have hcovY : ∀ ℓ ω, covMono q lam ns (𝓡 0 ℓ ω) = ∏ j : Fin r, (Y ℓ ω).1 j ^ ns j := fun _ _ => rfl
    have h := hmono_real Ψ hΨc hΨb ns
    simpa only [hΨX, hcovY] using h
  have hint_bcf : ∀ (μ : Measure (K₁ × K₂)) [IsFiniteMeasure μ] (g : (K₁ × K₂) →ᵇ ℝ),
      Integrable (fun p => g p) μ := fun μ _ g =>
    Integrable.of_bound g.continuous.aestronglyMeasurable ‖g‖
      (Filter.Eventually.of_forall fun p => g.norm_coe_le_norm p)
  have hB_eq : ∀ g ∈ B, ∫ p, (g : K₁ × K₂ → ℝ) p ∂ν₁ = ∫ p, (g : K₁ × K₂ → ℝ) p ∂ν₂ := fun g hg => by
    induction hg using Submodule.span_induction with
    | mem u hu =>
      obtain ⟨f, ns, rfl⟩ := hu
      exact hgen_eq f ns
    | zero => simp
    | add x y _ _ hx hy =>
      change ∫ p, (x p + y p) ∂ν₁ = ∫ p, (x p + y p) ∂ν₂
      rw [integral_add (hint_bcf ν₁ x) (hint_bcf ν₁ y), integral_add (hint_bcf ν₂ x) (hint_bcf ν₂ y), hx, hy]
    | smul c x _ hx =>
      change ∫ p, (c * x p) ∂ν₁ = ∫ p, (c * x p) ∂ν₂
      rw [integral_const_mul, integral_const_mul, hx]
  have hν_eq : ν₁ = ν₂ :=
    ext_of_forall_mem_subalgebra_integral_eq_of_polish hB_sep hB_eq
  -- Step 4: apply `ν₁ = ν₂` to `F₁ x = Φ x.1` and `F₂ y = φ y.1`
  let F₁ : K₁ → ℝ := fun x => Φ x.1
  let F₂ : K₂ → ℝ := fun y => φ y.1
  have h1 := hint_ν₁ (fun p => F₁ p.1 * F₂ p.2)
    ((hΦm.comp measurable_subtypeVal |>.comp measurable_fst).mul
      (hφm.comp measurable_subtypeVal |>.comp measurable_snd))
    ⟨max CΦ 0 * max Cφ 0, fun p => by
      rw [abs_mul]; exact mul_le_mul ((hΦb _).trans (le_max_left _ _)) ((hφb _).trans (le_max_left _ _))
        (abs_nonneg _) (le_max_right _ _)⟩
  have h2 := hint_ν₂ F₁ F₂ (hΦm.comp measurable_subtypeVal) ⟨CΦ, fun x => hΦb x.1⟩
    (hφm.comp measurable_subtypeVal) ⟨Cφ, fun y => hφb y.1⟩
  rw [hν_eq] at h1
  exact h1.symm.trans h2

end Matrix

end FrozenCGMT.Static

end
