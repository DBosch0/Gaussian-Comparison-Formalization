/-
Paper II, `sec:offshell`: `thm:offshell` (the off-shell asymptotic Gordon inequality), the steps of its proof, and
the remark `lem:offshell` (an exact off-shell identity).

**Status: proved, no `sorry`.** Proved: `lem:offshell`, `thm:offshell` (with `fact:sync` as `hsync`), including
Step 2 (`sqrt_sub_le`, `proj_shell`) and Step 4 (`expect_min_ge`, from `Static/MaureyPisier`). See the README, section "Paper II".
Proved pieces of `lem:offshell`: `frob_factor_swap`, `offshell_D_eq`, `gordon_bracket_nonneg` (`Static/Shell`).

**Conventions.**
* The Gordon process `Ψ_Gor(L,R) = √(n/p) tr(gᵀRΓ_L^{1/2}) + tr(hᵀLΓ_R^{1/2})` uses Mathlib's `CFC.sqrt` for the
  symmetric square root (`PsiGor`).
* The inner slice `I_L^{Q,δ} = {L : ‖Γ_L(L) − Q‖ ≤ δ}` is written with the Loewner form of the operator norm,
  `|wᵀ(Γ_L − Q)w| ≤ δ‖w‖²` (`sliceL`), as elsewhere in `Static/`.
* `max_∅ = −∞`: the theorem is stated for the `Q` whose slice is non-empty (for the others there is nothing to prove),
  uniformly in `Q ∈ 𝒦_L`; this implies the paper's `liminf` with `sup_Q`.
-/
import FrozenCGMT.Static.MGordonQuant
import FrozenCGMT.Static.MaureyPisier

open Finset Real MeasureTheory Matrix Filter Topology
open FrozenCGMT.Gauss
open scoped MatrixOrder

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace FrozenCGMT.Static

/-! ### The exact off-shell identity (`lem:offshell`) -/

section Identity

variable {IL IR : Type*} [Fintype IL] [Fintype IR] [DecidableEq IL] [DecidableEq IR] [Nonempty IL]
  [Nonempty IR] {k ι κ : Type*} [Fintype k] [Fintype ι] [Fintype κ]
  {N : ℕ} {A B : Matrix (IL × IR) (Fin (N + 1)) ℝ} (f : IL × IR → ℝ)

local notation "γ" => gaussPi (N + 1)

/-- The off-shell bracket `⟨Γ_L^{xy} − M_xM_yᵀ, Γ_R^{xy} − N_xN_yᵀ⟩_F`. -/
def bracketOff (n p : ℝ) (Mf : Matrix ι k ℝ → Matrix k k ℝ) (Nf : Matrix κ k ℝ → Matrix k k ℝ)
    (Lc : IL → Matrix ι k ℝ) (Rc : IR → Matrix κ k ℝ) (x y : IL × IR) : ℝ :=
  frob (cg n (Lc x.1) (Lc y.1) - Mf (Lc x.1) * (Mf (Lc y.1))ᵀ) (cg p (Rc x.2) (Rc y.2) - Nf (Rc x.2) * (Nf (Rc y.2))ᵀ)

/-- The covariances of `lem:offshell`: `Ag` is `tr(LᵀXR) + √n tr(G̃ᵀMᵀN)` and `Bg` is
`√α tr(gᵀRM) + tr(hᵀLN)`, independent. -/
structure GaussRepOff (n p : ℝ) (Mf : Matrix ι k ℝ → Matrix k k ℝ) (Nf : Matrix κ k ℝ → Matrix k k ℝ)
    (Lc : IL → Matrix ι k ℝ) (Rc : IR → Matrix κ k ℝ) : Prop where
  indep : A * Bᵀ = 0
  covZ : ∀ x y, (A * Aᵀ) x y = p⁻¹ * frob ((Lc x.1)ᵀ * Lc y.1) ((Rc x.2)ᵀ * Rc y.2) +
    n * frob (Mf (Lc x.1) * (Mf (Lc y.1))ᵀ) (Nf (Rc x.2) * (Nf (Rc y.2))ᵀ)
  covPsi : ∀ x y, (B * Bᵀ) x y = n / p * frob (Mf (Lc x.1) * (Mf (Lc y.1))ᵀ) ((Rc x.2)ᵀ * Rc y.2) +
    frob (Nf (Rc x.2) * (Nf (Rc y.2))ᵀ) ((Lc x.1)ᵀ * Lc y.1)

/-- **`lem:offshell`, the `G̃` term**: for a standard Gaussian `k × k` matrix `G̃`,
`E[tr(G̃ᵀA) tr(G̃ᵀB)] = ⟨A, B⟩_F`. -/
theorem cov_Gtilde [DecidableEq k] (A' B' : Matrix k k ℝ) :
    ∫ x : k × k → ℝ, trace ((Xof x)ᵀ * A') * trace ((Xof x)ᵀ * B') ∂(gaussV 1) = frob A' B' := by
  have htr : ∀ (x : k × k → ℝ) (M : Matrix k k ℝ), trace ((Xof x)ᵀ * M) = ∑ e : k × k, M e.1 e.2 * x e :=
    fun x M => by
      simp only [trace, diag_apply, mul_apply, transpose_apply, Xof, of_apply, Fintype.sum_prod_type]
      rw [Finset.sum_comm]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_comm _ _
  simp_rw [htr]
  rw [linform_cov, NNReal.coe_one, one_mul, frob_eq_sum_prod]

/-- **`lem:offshell`, the identity**: with factors `M(L)M(L)ᵀ = Γ_L(L)`, `N(R)N(R)ᵀ = Γ_R(R)`, the covariance
difference is `n` times the off-shell bracket, which vanishes for pairs sharing `R`; hence, on arbitrary finite index
sets, `E F(H₁) − E F(H₀) = (βnm/2) ∫₀¹ E⟨⟨Γ_L^{12} − M₁M₂ᵀ, Γ_R^{12} − N₁N₂ᵀ⟩_F⟩_t dt`. (A corollary of
`rsb_identity` with `c = 0`.) -/
theorem offshell_identity {β m : ℝ} (hβ : β ≠ 0) (hm : m ≠ 0) {n p : ℝ} (hn : n ≠ 0) (hp : p ≠ 0)
    {Mf : Matrix ι k ℝ → Matrix k k ℝ} {Nf : Matrix κ k ℝ → Matrix k k ℝ}
    (hM : ∀ L, Mf L * (Mf L)ᵀ = cg n L L) (hN : ∀ R, Nf R * (Nf R)ᵀ = cg p R R)
    {Lc : IL → Matrix ι k ℝ} {Rc : IR → Matrix κ k ℝ} (h : GaussRepOff (A := A) (B := B) n p Mf Nf Lc Rc) :
    ∫ g, Fnest β m (A *ᵥ g + f) ∂γ - ∫ g, Fnest β m (B *ᵥ g + f) ∂γ =
      β * n * m / 2 * ∫ t in (0 : ℝ)..1, ∫ g, avgPair β m (Ht A B f t g) (bracketOff n p Mf Nf Lc Rc) ∂γ := by
  refine rsb_identity A B f hβ hm h.indep n 0 _ (fun x y => ?_) (fun x y hxy => ?_)
  · rw [sub_zero, Matrix.sub_apply, h.covZ, h.covPsi, bracketOff, ← offshell_D_eq]
    simp only [cg, frob_smul_left, frob_smul_right]
    rw [frob_comm (Mf (Lc x.1) * (Mf (Lc y.1))ᵀ) ((Rc x.2)ᵀ * Rc y.2),
      frob_comm (Nf (Rc x.2) * (Nf (Rc y.2))ᵀ) ((Lc x.1)ᵀ * Lc y.1)]
    field_simp
  · rw [bracketOff, hxy, hN, sub_self]
    simp [frob]

/-- **`lem:offshell`, the loss of sign for `k > 1`**: the symmetric part of a product of two positive
definite matrices can be indefinite. -/
theorem symPart_mul_posDef_indef :
    ∃ P₁ P₂ : Matrix (Fin 2) (Fin 2) ℝ, P₁.PosDef ∧ P₂.PosDef ∧ ¬ (symPart (P₁ * P₂)).PosSemidef ∧
      ¬ (-symPart (P₁ * P₂)).PosSemidef := by
  have hsym : symPart (!![1, 0; 0, 9] * !![1, 1; 1, 2] : Matrix (Fin 2) (Fin 2) ℝ) = !![1, 5; 5, 18] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [symPart, Matrix.mul_apply, Fin.sum_univ_two, Function.swap, vecHead, vecTail] <;> norm_num
  refine ⟨!![1, 0; 0, 9], !![1, 1; 1, 2], ?_, ?_, ?_, ?_⟩
  · rw [posDef_iff_dotProduct_mulVec]
    refine ⟨by ext i j; fin_cases i <;> fin_cases j <;> rfl, fun x hx => ?_⟩
    have : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
      by_contra hc; push Not at hc; exact hx (funext fun i => by fin_cases i <;> simp [hc.1, hc.2])
    simp only [dotProduct, mulVec, Fin.sum_univ_two, star_trivial, of_apply, cons_val', cons_val_zero,
      cons_val_one, empty_val', cons_val_fin_one, head_cons]
    rcases this with h | h
    · have := mul_self_pos.2 h; nlinarith [sq_nonneg (x 1)]
    · have := mul_self_pos.2 h; nlinarith [sq_nonneg (x 0)]
  · rw [posDef_iff_dotProduct_mulVec]
    refine ⟨by ext i j; fin_cases i <;> fin_cases j <;> rfl, fun x hx => ?_⟩
    have : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
      by_contra hc; push Not at hc; exact hx (funext fun i => by fin_cases i <;> simp [hc.1, hc.2])
    simp only [dotProduct, mulVec, Fin.sum_univ_two, star_trivial, of_apply, cons_val', cons_val_zero,
      cons_val_one, empty_val', cons_val_fin_one, head_cons]
    rcases this with h | h
    · have := mul_self_pos.2 h; nlinarith [sq_nonneg (x 0 + x 1), sq_nonneg (x 1)]
    · have := mul_self_pos.2 h; nlinarith [sq_nonneg (x 0 + x 1), sq_nonneg (x 1)]
  · intro hS
    rw [hsym] at hS
    have := (posSemidef_iff_dotProduct_mulVec.1 hS).2 ![5, -1]
    simp [dotProduct, mulVec, Fin.sum_univ_two] at this
    norm_num at this
  · intro hS
    rw [hsym] at hS
    have := (posSemidef_iff_dotProduct_mulVec.1 hS).2 ![1, 0]
    simp [dotProduct, mulVec, Fin.sum_univ_two] at this
    linarith

end Identity

/-! ### `thm:offshell` -/

variable {n p k : ℕ}

/-- The Gordon process `Ψ_Gor(L,R) = √(n/p) tr(gᵀRΓ_L(L)^{1/2}) + tr(hᵀLΓ_R(R)^{1/2})`. -/
def PsiGor (L : Mat n k) (R : Mat p k) (ω : Noise n p k → ℝ) : ℝ :=
  PsiQ (√((n : ℝ) / p)) (CFC.sqrt (cg (n : ℝ) L L)) (CFC.sqrt (cg (p : ℝ) R R)) L R (fun e => ω (Sum.inr e))

/-- The inner slice `I_L^{Q,δ} = {L ∈ I_L : ‖Γ_L(L) − Q‖ ≤ δ}` (Loewner form). -/
def sliceL (SL : Set (Mat n k)) (Q : Matrix (Fin k) (Fin k) ℝ) (δ : ℝ) : Set (Mat n k) :=
  {L ∈ SL | ∀ w : Fin k → ℝ, |w ⬝ᵥ ((cg (n : ℝ) L L - Q) *ᵥ w)| ≤ δ * (w ⬝ᵥ w)}

/-- `E V₁ = E min_R max_L [tr(LᵀXR) + f]`. -/
def EV1 (SL : Set (Mat n k)) (SR : Set (Mat p k)) (f : Mat n k → Mat p k → ℝ) : ℝ :=
  ∫ ω, mmSet SL SR (fun L R => Zc L R ω + f L R) ∂(gaussV 1)

/-- `E V_aux^{Q,δ} = E min_{R ∈ I_R} max_{L ∈ I_L^{Q,δ}} [Ψ_Gor + f]`. -/
def EVaux (SL : Set (Mat n k)) (SR : Set (Mat p k)) (f : Mat n k → Mat p k → ℝ) (Q : Matrix (Fin k) (Fin k) ℝ)
    (δ : ℝ) : ℝ :=
  ∫ ω, mmSet (sliceL SL Q δ) SR (fun L R => PsiGor L R ω + f L R) ∂(gaussV 1)

/-- If `a ⪰ 0` and `a² ⪰ λ₀`, then `a ⪰ √λ₀` (spectral theorem). Used for `CFC.sqrt`, whose operator
monotonicity is only available in Mathlib for C*-algebras. -/
lemma sqrt_lower {κ : Type*} [Fintype κ] [DecidableEq κ] {a : Matrix κ κ ℝ} (ha : a.PosSemidef) {l : ℝ} (hl : 0 ≤ l)
    (h : ∀ w, l * (w ⬝ᵥ w) ≤ w ⬝ᵥ ((a * a) *ᵥ w)) : ∀ w, √l * (w ⬝ᵥ w) ≤ w ⬝ᵥ (a *ᵥ w) := by
  set hH := ha.isHermitian
  have hμ : ∀ i, √l ≤ hH.eigenvalues i := fun i => by
    set b := hH.eigenvectorBasis i
    set v : κ → ℝ := ⇑b
    have hv : a *ᵥ v = hH.eigenvalues i • v := hH.mulVec_eigenvectorBasis i
    have h1 : v ⬝ᵥ v = 1 := by
      have hn := hH.eigenvectorBasis.orthonormal.1 i
      have e : v ⬝ᵥ v = ‖b‖ ^ 2 := by
        rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
        simp [dotProduct, v, sq]
      rw [e, hn, one_pow]
    have h2 := h v
    rw [← mulVec_mulVec, hv, mulVec_smul, hv, smul_smul, dotProduct_smul, h1] at h2
    simp only [smul_eq_mul, mul_one] at h2
    have h0 := ha.eigenvalues_nonneg i
    nlinarith [Real.sq_sqrt hl, Real.sqrt_nonneg l]
  -- `a − √l = U (D − √l) Uᴴ ⪰ 0`
  set U : Matrix κ κ ℝ := (hH.eigenvectorUnitary : Matrix κ κ ℝ)
  have hUU : U * star U = 1 := Unitary.coe_mul_star_self _
  have hspec : a = U * diagonal hH.eigenvalues * star U := by
    conv_lhs => rw [hH.spectral_theorem]
    simp [U]
  have hdiff : a - √l • (1 : Matrix κ κ ℝ) = U * diagonal (fun i => hH.eigenvalues i - √l) * Uᴴ := by
    have : diagonal (fun i => hH.eigenvalues i - √l) = diagonal hH.eigenvalues - √l • (1 : Matrix κ κ ℝ) := by
      ext i j; by_cases hij : i = j <;> simp [diagonal, hij, one_apply]
    rw [this, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, ← star_eq_conjTranspose,
      hUU, ← hspec]
  have hpsd : (a - √l • (1 : Matrix κ κ ℝ)).PosSemidef := by
    rw [hdiff]
    exact (PosSemidef.diagonal fun i => sub_nonneg.2 (hμ i)).mul_mul_conjTranspose_same U
  intro w
  have := hpsd.dotProduct_mulVec_nonneg w
  simp only [star_trivial, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul,
    smul_eq_mul] at this
  linarith

/-- `⟨X, PX⟩_F = Σ_j ⟨X_{·j}, P X_{·j}⟩`. -/
lemma frob_mul_cols {κ : Type*} [Fintype κ] (P X : Matrix κ κ ℝ) :
    frob X (P * X) = ∑ j, (fun i => X i j) ⬝ᵥ (P *ᵥ fun i => X i j) := by
  simp only [frob, dotProduct, mulVec, Matrix.mul_apply]
  rw [Finset.sum_comm]

/-- **`thm:offshell`, Step 2** (Lipschitz square root): for `A, B ⪰ λ₀ > 0`,
`‖A^{1/2} − B^{1/2}‖_F ≤ ‖A − B‖_F/(2√λ₀)`. -/
theorem sqrt_sub_le {lam0 : ℝ} (hlam0 : 0 < lam0) {A' B' : Matrix (Fin k) (Fin k) ℝ} (hA : A'.PosSemidef)
    (hB : B'.PosSemidef) (hAl : ∀ w, lam0 * (w ⬝ᵥ w) ≤ w ⬝ᵥ (A' *ᵥ w))
    (hBl : ∀ w, lam0 * (w ⬝ᵥ w) ≤ w ⬝ᵥ (B' *ᵥ w)) :
    √(frob (CFC.sqrt A' - CFC.sqrt B') (CFC.sqrt A' - CFC.sqrt B')) ≤ √(frob (A' - B') (A' - B')) / (2 * √lam0) := by
  set a := CFC.sqrt A'
  set b := CFC.sqrt B'
  have ha : a * a = A' := CFC.sqrt_mul_sqrt_self A' hA.nonneg
  have hb : b * b = B' := CFC.sqrt_mul_sqrt_self B' hB.nonneg
  have hap : a.PosSemidef := (CFC.sqrt_nonneg A').posSemidef
  have hbp : b.PosSemidef := (CFC.sqrt_nonneg B').posSemidef
  have haT : aᵀ = a := by have := hap.isHermitian.eq; rwa [conjTranspose_eq_transpose_of_trivial] at this
  have hbT : bᵀ = b := by have := hbp.isHermitian.eq; rwa [conjTranspose_eq_transpose_of_trivial] at this
  have hal := sqrt_lower hap hlam0.le (by rwa [ha])
  have hbl := sqrt_lower hbp hlam0.le (by rwa [hb])
  set X := a - b
  have hXT : Xᵀ = X := by simp [X, transpose_sub, haT, hbT]
  have hD : A' - B' = a * X + X * b := by
    rw [← ha, ← hb]; simp only [X, Matrix.mul_sub, Matrix.sub_mul]; abel
  set F := frob X X
  set G := frob (A' - B') (A' - B')
  have hF0 : 0 ≤ F := frob_self_nonneg X
  have hG0 : 0 ≤ G := frob_self_nonneg _
  have hc : 0 < √lam0 := Real.sqrt_pos.2 hlam0
  have hFcols : F = ∑ j, (fun i => X i j) ⬝ᵥ (fun i => X i j) := by
    simp only [F, frob, dotProduct]; rw [Finset.sum_comm]
  -- `⟨X, A − B⟩ ≥ 2√λ₀ ‖X‖²`
  have h1 : √lam0 * F ≤ frob X (a * X) := by
    rw [frob_mul_cols, hFcols, Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => hal _
  have h2 : √lam0 * F ≤ frob X (X * b) := by
    have : frob X (X * b) = frob X (b * X) := by
      rw [← frob_transpose, transpose_mul, hXT, hbT]
    rw [this, frob_mul_cols, hFcols, Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => hbl _
  have hlow : 2 * √lam0 * F ≤ frob X (A' - B') := by
    rw [hD, frob_add_right]; linarith
  -- Cauchy–Schwarz
  have hcs : frob X (A' - B') ≤ √F * √G := by
    rw [← Real.sqrt_mul hF0]
    exact Real.le_sqrt_of_sq_le (frob_sq_le _ _)
  rw [le_div_iff₀ (by positivity)]
  rcases hF0.eq_or_lt with hF | hF
  · rw [← hF, Real.sqrt_zero, zero_mul]; exact Real.sqrt_nonneg _
  · have hsF : 0 < √F := Real.sqrt_pos.2 hF
    have : 2 * √lam0 * (√F * √F) ≤ √F * √G := by
      rw [Real.mul_self_sqrt hF0]; linarith
    nlinarith

/-- Entries of a symmetric matrix with `|wᵀSw| ≤ δ‖w‖²` are at most `δ` in absolute value (polarization). -/
lemma entry_le_of_quad {κ : Type*} [Fintype κ] [DecidableEq κ] {S : Matrix κ κ ℝ} (hS : Sᵀ = S) {δ : ℝ}
    (h : ∀ w, |w ⬝ᵥ (S *ᵥ w)| ≤ δ * (w ⬝ᵥ w)) (i j : κ) : |S i j| ≤ δ := by
  have hq : ∀ u v : κ → ℝ, (u + v) ⬝ᵥ (S *ᵥ (u + v)) - (u - v) ⬝ᵥ (S *ᵥ (u - v)) =
      2 * (u ⬝ᵥ (S *ᵥ v) + v ⬝ᵥ (S *ᵥ u)) := fun u v => by
    simp only [mulVec_add, mulVec_sub, add_dotProduct, sub_dotProduct, dotProduct_add, dotProduct_sub]; ring
  have hsij : S j i = S i j := by rw [← transpose_apply S i j, hS]
  by_cases hij : i = j
  · subst hij
    have := h (Pi.single i 1)
    simpa [mulVec, dotProduct, Pi.single_apply] using this
  · have h1 := h (Pi.single i 1 + Pi.single j 1)
    have h2 := h (Pi.single i 1 - Pi.single j 1)
    have e := hq (Pi.single i 1) (Pi.single j 1)
    have n1 : (Pi.single i 1 + Pi.single j 1 : κ → ℝ) ⬝ᵥ (Pi.single i 1 + Pi.single j 1) = 2 := by
      simp only [dotProduct, Pi.add_apply, Pi.sub_apply, Pi.single_apply]
      simp [Finset.sum_add_distrib, Finset.sum_sub_distrib, add_mul, mul_add, sub_mul, mul_sub, ite_mul,
        mul_ite, hij, Ne.symm hij]
      norm_num
    have n2 : (Pi.single i 1 - Pi.single j 1 : κ → ℝ) ⬝ᵥ (Pi.single i 1 - Pi.single j 1) = 2 := by
      simp only [dotProduct, Pi.add_apply, Pi.sub_apply, Pi.single_apply]
      simp [Finset.sum_add_distrib, Finset.sum_sub_distrib, add_mul, mul_add, sub_mul, mul_sub, ite_mul,
        mul_ite, hij, Ne.symm hij]
      norm_num
    have c1 : (Pi.single i 1 : κ → ℝ) ⬝ᵥ (S *ᵥ Pi.single j 1) = S i j := by
      simp [mulVec, dotProduct, Pi.single_apply]
    have c2 : (Pi.single j 1 : κ → ℝ) ⬝ᵥ (S *ᵥ Pi.single i 1) = S j i := by
      simp [mulVec, dotProduct, Pi.single_apply]
    rw [n1] at h1; rw [n2] at h2; rw [c1, c2, hsij] at e
    rw [abs_le] at h1 h2 ⊢
    constructor <;> nlinarith [h1.1, h1.2, h2.1, h2.2]

/-- **`thm:offshell`, Step 2** (projection onto an exact shell): if `Γ_L(L)` and `Q` are `⪰ λ₀ > 0`,
`Γ_L(L) ⪯ Λ` and `‖Γ_L(L) − Q‖ ≤ δ`, then `P_L(L) = LΓ_L(L)^{-1/2}Q^{1/2}` lies on `𝕊_L(Q)` and
`‖L − P_L(L)‖_F ≤ Cδ√n`, `C` depending on `λ₀`, `Λ`, `k`. Here `C = k/(2√λ₀)`: the upper bound `Λ` is not
needed. -/
theorem proj_shell {lam0 Λ : ℝ} (hlam0 : 0 < lam0) :
    ∃ C, ∀ (n : ℕ), 0 < n → ∀ (L : Mat n k) (Q : Matrix (Fin k) (Fin k) ℝ) (δ : ℝ),
      Q.PosDef → (∀ w, lam0 * (w ⬝ᵥ w) ≤ w ⬝ᵥ (Q *ᵥ w)) →
      (∀ w, lam0 * (w ⬝ᵥ w) ≤ w ⬝ᵥ (cg (n : ℝ) L L *ᵥ w)) → (∀ w, w ⬝ᵥ (cg (n : ℝ) L L *ᵥ w) ≤ Λ * (w ⬝ᵥ w)) →
      (∀ w, |w ⬝ᵥ ((cg (n : ℝ) L L - Q) *ᵥ w)| ≤ δ * (w ⬝ᵥ w)) →
      OnShell (n : ℝ) Q (L * (CFC.sqrt (cg (n : ℝ) L L))⁻¹ * CFC.sqrt Q) ∧
        √(frob (L - L * (CFC.sqrt (cg (n : ℝ) L L))⁻¹ * CFC.sqrt Q)
          (L - L * (CFC.sqrt (cg (n : ℝ) L L))⁻¹ * CFC.sqrt Q)) ≤ C * δ * √(n : ℝ) := by
  refine ⟨k / (2 * √lam0), fun n hn L Q δ hQ hQl hGl hGu hd => ?_⟩
  set Γ := cg (n : ℝ) L L
  set s := CFC.sqrt Γ
  set r := CFC.sqrt Q
  have hnr : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hΓp : Γ.PosSemidef := by
    have h1 := (posSemidef_conjTranspose_mul_self L).smul (inv_nonneg.2 hnr.le)
    simpa [Γ, cg, conjTranspose_eq_transpose_of_trivial] using h1
  have hss : s * s = Γ := CFC.sqrt_mul_sqrt_self Γ hΓp.nonneg
  have hrr : r * r = Q := CFC.sqrt_mul_sqrt_self Q hQ.posSemidef.nonneg
  have hsp : s.PosSemidef := (CFC.sqrt_nonneg Γ).posSemidef
  have hrp : r.PosSemidef := (CFC.sqrt_nonneg Q).posSemidef
  have hsT : sᵀ = s := by have := hsp.isHermitian.eq; rwa [conjTranspose_eq_transpose_of_trivial] at this
  have hrT : rᵀ = r := by have := hrp.isHermitian.eq; rwa [conjTranspose_eq_transpose_of_trivial] at this
  -- `s ⪰ √λ₀ > 0`, so `s` is invertible
  have hsl := sqrt_lower hsp hlam0.le (by rwa [hss])
  have hspd : s.PosDef := by
    rw [posDef_iff_dotProduct_mulVec]
    refine ⟨hsp.isHermitian, fun w hw => ?_⟩
    have := hsl w
    have hw' : 0 < w ⬝ᵥ w := by
      have := (dotProduct_self_star_pos_iff (v := w)).2 hw
      simpa using this
    simp only [star_trivial]
    nlinarith [Real.sqrt_pos.2 hlam0]
  have hsu : IsUnit s.det := (isUnit_iff_isUnit_det s).1 hspd.isUnit
  have hsi : s⁻¹ * s = 1 := nonsing_inv_mul s hsu
  have his : s * s⁻¹ = 1 := mul_nonsing_inv s hsu
  have hsiT : (s⁻¹)ᵀ = s⁻¹ := by rw [transpose_nonsing_inv, hsT]
  have hLL : Lᵀ * L = (n : ℝ) • Γ := by
    simp only [Γ, cg, smul_smul, mul_inv_cancel₀ hnr.ne', one_smul]
  -- `M = LΓ^{-1/2}` has `MᵀM = n I`
  have hM : (L * s⁻¹)ᵀ * (L * s⁻¹) = (n : ℝ) • 1 := by
    calc (L * s⁻¹)ᵀ * (L * s⁻¹) = s⁻¹ * (Lᵀ * L) * s⁻¹ := by
          rw [transpose_mul, hsiT]; simp only [Matrix.mul_assoc]
      _ = (n : ℝ) • (s⁻¹ * s * (s * s⁻¹)) := by
          rw [hLL, ← hss]; simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
      _ = (n : ℝ) • 1 := by rw [hsi, his, Matrix.one_mul]
  refine ⟨?_, ?_⟩
  · -- on the shell
    show (L * s⁻¹ * r)ᵀ * (L * s⁻¹ * r) = (n : ℝ) • Q
    calc (L * s⁻¹ * r)ᵀ * (L * s⁻¹ * r) = r * ((L * s⁻¹)ᵀ * (L * s⁻¹)) * r := by
          rw [transpose_mul, hrT]; simp only [Matrix.mul_assoc]
      _ = (n : ℝ) • Q := by rw [hM, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hrr]
  · -- the distance
    have hdiff : L - L * s⁻¹ * r = L * s⁻¹ * (s - r) := by
      rw [Matrix.mul_sub, Matrix.mul_assoc L s⁻¹ s, hsi, Matrix.mul_one]
    have hfrob : frob (L * s⁻¹ * (s - r)) (L * s⁻¹ * (s - r)) = n * frob (s - r) (s - r) := by
      rw [frob_eq_trace, frob_eq_trace]
      calc trace ((L * s⁻¹ * (s - r))ᵀ * (L * s⁻¹ * (s - r)))
          = trace ((s - r)ᵀ * ((L * s⁻¹)ᵀ * (L * s⁻¹)) * (s - r)) := by
            rw [transpose_mul]; simp only [Matrix.mul_assoc]
        _ = n * trace ((s - r)ᵀ * (s - r)) := by
            rw [hM, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, trace_smul, smul_eq_mul]
    -- entries of `Γ − Q` are at most `δ`
    have hsym : (Γ - Q)ᵀ = Γ - Q := by
      rw [transpose_sub, ← hss, transpose_mul, hsT, ← hrr]
      have := hQ.isHermitian.eq
      rw [conjTranspose_eq_transpose_of_trivial] at this
      rw [hrr, this]
    have hent := entry_le_of_quad hsym hd
    have hGQ : √(frob (Γ - Q) (Γ - Q)) ≤ k * δ := by
      rcases Nat.eq_zero_or_pos k with hk | hk
      · subst hk; simp [frob]
      · have hδ : 0 ≤ δ := (abs_nonneg _).trans (hent ⟨0, hk⟩ ⟨0, hk⟩)
        rw [show (k : ℝ) * δ = √(((k : ℝ) * δ) ^ 2) by rw [Real.sqrt_sq (by positivity)]]
        apply Real.sqrt_le_sqrt
        calc frob (Γ - Q) (Γ - Q) = ∑ i, ∑ j, (Γ - Q) i j ^ 2 := by simp [frob, sq]
          _ ≤ ∑ i : Fin k, ∑ j : Fin k, δ ^ 2 := Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => by
                have := hent i j
                rw [← sq_abs]
                exact pow_le_pow_left₀ (abs_nonneg _) this 2
          _ = ((k : ℝ) * δ) ^ 2 := by simp; ring
    have hsr := sqrt_sub_le hlam0 hΓp hQ.posSemidef hGl hQl
    rw [hdiff, hfrob, Real.sqrt_mul hnr.le]
    calc √(n : ℝ) * √(frob (s - r) (s - r)) ≤ √(n : ℝ) * (√(frob (Γ - Q) (Γ - Q)) / (2 * √lam0)) :=
          mul_le_mul_of_nonneg_left hsr (Real.sqrt_nonneg _)
      _ ≤ √(n : ℝ) * (k * δ / (2 * √lam0)) := by gcongr
      _ = k / (2 * √lam0) * δ * √(n : ℝ) := by ring

/-- **`thm:offshell`, Step 4** (the outer union): for functions `F_j` of a standard Gaussian vector that are
`K`-Lipschitz in the Euclidean norm, `j` in a finite set, `E min_j F_j ≥ min_j E F_j − cK√(log(2|J|))` with a
universal constant `c`; `c = 3` works (`expect_min_ge_three`, by the Maurey–Pisier argument in
`Static/MaureyPisier`). The Euclidean norm matters: in `thm:offshell` the `F_j` are `C√n`-Lipschitz in the
Frobenius norm of `√p X`, while their Lipschitz constant for the sup norm grows with the dimension. -/
theorem expect_min_ge :
    ∃ c > 0, ∀ {J : Type} [Fintype J] [Nonempty J] {N : ℕ} {K : ℝ} (F : J → (Fin (N + 1) → ℝ) → ℝ), 0 ≤ K →
      (∀ j g₁ g₂, |F j g₁ - F j g₂| ≤ K * √(∑ i : Fin (N + 1), (g₁ i - g₂ i) ^ 2)) →
      univ.inf' univ_nonempty (fun j => ∫ g, F j g ∂(gaussPi (N + 1))) - c * K * √(log (2 * Fintype.card J)) ≤
        ∫ g, univ.inf' univ_nonempty (fun j => F j g) ∂(gaussPi (N + 1)) :=
  ⟨3, by norm_num, fun F hK hF => expect_min_ge_three F hK hF⟩

section OffShellProof

private lemma quad_le_of_entry {k : ℕ} {S : Matrix (Fin k) (Fin k) ℝ} {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ i j, |S i j| ≤ r) (w : Fin k → ℝ) :
    |w ⬝ᵥ (S *ᵥ w)| ≤ (k : ℝ) * r * (w ⬝ᵥ w) := by
  have h1 : |w ⬝ᵥ (S *ᵥ w)| ≤ ∑ i, ∑ j, |w i| * (|S i j| * |w j|) := by
    simp only [dotProduct, mulVec, Finset.mul_sum]
    calc |∑ i, ∑ j, w i * (S i j * w j)|
        ≤ ∑ i, |∑ j, w i * (S i j * w j)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i, ∑ j, |w i * (S i j * w j)| := Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i, ∑ j, |w i| * (|S i j| * |w j|) := by simp_rw [abs_mul]
  have h2 : ∑ i, ∑ j, |w i| * (|S i j| * |w j|) ≤ r * (∑ i, |w i|) ^ 2 := by
    calc ∑ i, ∑ j, |w i| * (|S i j| * |w j|)
        ≤ ∑ i, ∑ j, |w i| * (r * |w j|) := Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (h i j) (abs_nonneg _)) (abs_nonneg _)
      _ = r * ((∑ i, |w i|) * (∑ j, |w j|)) := by
          simp_rw [Finset.sum_mul, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      _ = r * (∑ i, |w i|) ^ 2 := by rw [sq]
  have h3 : (∑ i : Fin k, |w i|) ^ 2 ≤ (k : ℝ) * (w ⬝ᵥ w) := by
    have hcs := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin k))) (f := fun i => |w i|)
    simpa [dotProduct, sq, Finset.card_univ, Fintype.card_fin] using hcs
  calc |w ⬝ᵥ (S *ᵥ w)| ≤ r * (∑ i, |w i|) ^ 2 := h1.trans h2
    _ ≤ r * ((k : ℝ) * (w ⬝ᵥ w)) := mul_le_mul_of_nonneg_left h3 hr
    _ = (k : ℝ) * r * (w ⬝ᵥ w) := by ring

private lemma trace_le_of_quad {k : ℕ} {Q : Matrix (Fin k) (Fin k) ℝ} {Λ : ℝ}
    (hQ : ∀ w, w ⬝ᵥ (Q *ᵥ w) ≤ Λ * (w ⬝ᵥ w)) : trace Q ≤ (k : ℝ) * Λ := by
  have h : ∀ i : Fin k, Q i i ≤ Λ := fun i => by
    have := hQ (Pi.single i 1)
    simpa [dotProduct, mulVec, Pi.single_apply] using this
  calc trace Q = ∑ i : Fin k, Q i i := rfl
    _ ≤ ∑ _i : Fin k, Λ := Finset.sum_le_sum fun i _ => h i
    _ = (k : ℝ) * Λ := by simp

private lemma frob_sqrt_eq_trace {k : ℕ} {Q : Matrix (Fin k) (Fin k) ℝ} (hQ : Q.PosSemidef) :
    frob (CFC.sqrt Q) (CFC.sqrt Q) = trace Q := by
  have hsp : (CFC.sqrt Q).PosSemidef := (CFC.sqrt_nonneg Q).posSemidef
  have hsT : (CFC.sqrt Q)ᵀ = CFC.sqrt Q := by
    have := hsp.isHermitian.eq; rwa [conjTranspose_eq_transpose_of_trivial] at this
  rw [frob_eq_trace, hsT, CFC.sqrt_mul_sqrt_self Q hQ.nonneg]

private lemma frob_le_of_quad_cg {m k : ℕ} {L : Mat m k} {Λ : ℝ}
    (hL : ∀ w, w ⬝ᵥ (cg (m : ℝ) L L *ᵥ w) ≤ Λ * (w ⬝ᵥ w)) (hm : 0 < m) :
    frob L L ≤ (m : ℝ) * ((k : ℝ) * Λ) := by
  have hmr : (0 : ℝ) < m := Nat.cast_pos.2 hm
  have e : frob L L = (m : ℝ) * trace (cg (m : ℝ) L L) := by
    rw [frob_eq_trace, cg, trace_smul, smul_eq_mul]
    field_simp [hmr.ne']
  rw [e]
  exact mul_le_mul_of_nonneg_left (trace_le_of_quad hL) hmr.le

private lemma compact_posDef_bounds {k : ℕ} (hk : 0 < k) {K : Set (Matrix (Fin k) (Fin k) ℝ)}
    (hK : IsCompact K) (hKne : K.Nonempty) (hKpd : ∀ Q ∈ K, Q.PosDef) :
    ∃ lam0 > 0, ∃ Λ ≥ (1 : ℝ), ∀ Q ∈ K, ∀ w : Fin k → ℝ,
      lam0 * (w ⬝ᵥ w) ≤ w ⬝ᵥ (Q *ᵥ w) ∧ w ⬝ᵥ (Q *ᵥ w) ≤ Λ * (w ⬝ᵥ w) := by
  set S : Set (Fin k → ℝ) := {w | w ⬝ᵥ w = 1}
  have hSne : S.Nonempty := ⟨Pi.single ⟨0, hk⟩ 1, by simp [S, dotProduct, Pi.single_apply]⟩
  have hSclosed : IsClosed S :=
    isClosed_eq (continuous_finsetSum (Finset.univ) fun i _ => (continuous_apply i).mul (continuous_apply i)) continuous_const
  have hSbdd : Bornology.IsBounded S := by
    rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨1, fun w hw => ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    have hsq : w i * w i ≤ ∑ j, w j * w j :=
      Finset.single_le_sum (fun j _ => mul_self_nonneg (w j)) (Finset.mem_univ i)
    rw [show ∑ j, w j * w j = 1 from hw] at hsq
    rw [Real.norm_eq_abs, ← Real.sqrt_mul_self (abs_nonneg _), abs_mul_abs_self]
    exact (Real.sqrt_le_sqrt hsq).trans (by simp)
  have hScpt : IsCompact S := Metric.isCompact_of_isClosed_isBounded hSclosed hSbdd
  have hprod : IsCompact (K ×ˢ S) := hK.prod hScpt
  have hne : (K ×ˢ S).Nonempty := hKne.prod hSne
  have hcont : Continuous (fun p : Matrix (Fin k) (Fin k) ℝ × (Fin k → ℝ) => p.2 ⬝ᵥ (p.1 *ᵥ p.2)) := by
    simp only [dotProduct, mulVec]
    exact continuous_finsetSum Finset.univ fun i _ => (continuous_apply i |>.comp continuous_snd).mul
      (continuous_finsetSum Finset.univ fun j _ =>
        ((continuous_apply j |>.comp (continuous_apply i |>.comp continuous_fst)).mul
          (continuous_apply j |>.comp continuous_snd)))
  obtain ⟨⟨Qm, wm⟩, hmem_m, hmin⟩ := hprod.exists_isMinOn hne hcont.continuousOn
  obtain ⟨⟨QM, wM⟩, _, hmax⟩ := hprod.exists_isMaxOn hne hcont.continuousOn
  have hwm_ne : wm ≠ 0 := fun h => by
    have : wm ⬝ᵥ wm = 1 := hmem_m.2
    simp [h] at this
  have hlam : 0 < wm ⬝ᵥ (Qm *ᵥ wm) := by
    have := (posDef_iff_dotProduct_mulVec.1 (hKpd Qm hmem_m.1)).2 hwm_ne
    simpa using this
  refine ⟨wm ⬝ᵥ (Qm *ᵥ wm), hlam, max (wM ⬝ᵥ (QM *ᵥ wM)) 1, le_max_right _ _, fun Q hQ w => ?_⟩
  by_cases hw : w = 0
  · subst hw; simp
  · have hww : 0 < w ⬝ᵥ w := by
      have := (dotProduct_self_star_pos_iff (v := w)).2 hw; simpa using this
    set r := √(w ⬝ᵥ w)
    have hr : 0 < r := Real.sqrt_pos.2 hww
    set u : Fin k → ℝ := r⁻¹ • w
    have hu : u ∈ S := by
      simp only [S, Set.mem_ofPred_eq, u, dotProduct_smul, smul_dotProduct, smul_eq_mul]
      rw [← mul_assoc, ← mul_inv, Real.mul_self_sqrt hww.le, inv_mul_cancel₀ hww.ne']
    have h1 : wm ⬝ᵥ (Qm *ᵥ wm) ≤ u ⬝ᵥ (Q *ᵥ u) := isMinOn_iff.1 hmin (Q, u) ⟨hQ, hu⟩
    have h2' : u ⬝ᵥ (Q *ᵥ u) ≤ wM ⬝ᵥ (QM *ᵥ wM) := isMaxOn_iff.1 hmax (Q, u) ⟨hQ, hu⟩
    have h2 : u ⬝ᵥ (Q *ᵥ u) ≤ max (wM ⬝ᵥ (QM *ᵥ wM)) 1 := h2'.trans (le_max_left _ _)
    have heq : u ⬝ᵥ (Q *ᵥ u) = (w ⬝ᵥ (Q *ᵥ w)) / (w ⬝ᵥ w) := by
      simp only [u, mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
      rw [← mul_assoc, ← mul_inv, Real.mul_self_sqrt hww.le, inv_mul_eq_div]
    rw [heq, le_div_iff₀ hww] at h1
    rw [heq, div_le_iff₀ hww] at h2
    exact ⟨h1, h2⟩

private lemma compact_net_loewner {k : ℕ} (hk : 0 < k) {K : Set (Matrix (Fin k) (Fin k) ℝ)} (hK : IsCompact K)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ F : Finset (Matrix (Fin k) (Fin k) ℝ), (↑F : Set _) ⊆ K ∧
      ∀ Q ∈ K, ∃ Q' ∈ F, ∀ w : Fin k → ℝ, |w ⬝ᵥ ((Q - Q') *ᵥ w)| ≤ δ * (w ⬝ᵥ w) := by
  have hr : 0 < δ / k := div_pos hδ (Nat.cast_pos.2 hk)
  let U : Matrix (Fin k) (Fin k) ℝ → Set (Matrix (Fin k) (Fin k) ℝ) :=
    fun Q => {Q' | ∀ i j, |Q' i j - Q i j| < δ / k}
  have hUopen : ∀ Q, IsOpen (U Q) := fun Q => by
    have : U Q = ⋂ i : Fin k, ⋂ j : Fin k, {Q' : Matrix (Fin k) (Fin k) ℝ | |Q' i j - Q i j| < δ / k} := by
      ext Q'; simp [U]
    rw [this]
    refine isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j => ?_
    have hc : Continuous (fun Q' : Matrix (Fin k) (Fin k) ℝ => Q' i j) :=
      (continuous_apply j).comp (continuous_apply i)
    exact isOpen_lt (hc.sub continuous_const).abs continuous_const
  obtain ⟨F, hFK, hFfin, hcov⟩ := hK.elim_finite_subcover_image (fun Q _ => hUopen Q)
    (fun Q hQ => Set.mem_biUnion hQ fun i j => by simpa [U] using hr)
  refine ⟨hFfin.toFinset, by simpa using hFK, fun Q hQ => ?_⟩
  obtain ⟨Q', hQ'F, hball⟩ := Set.mem_iUnion₂.1 (hcov hQ)
  refine ⟨Q', hFfin.mem_toFinset.2 hQ'F, fun w => ?_⟩
  have hent : ∀ i j, |(Q - Q') i j| ≤ δ / k := fun i j => (hball i j).le
  have := quad_le_of_entry hr.le hent w
  rwa [mul_div_cancel₀ δ (Nat.cast_pos.2 hk).ne'] at this

private lemma isCompact_sliceL {m k : ℕ} {S : Set (Mat m k)} (hS : IsCompact (X := Mat m k) S)
    (Q : Matrix (Fin k) (Fin k) ℝ) (δ : ℝ) :
    IsCompact (X := Mat m k) (sliceL S Q δ) := by
  have hcg : Continuous (fun L : Mat m k => cg (m : ℝ) L L) := by
    refine continuous_pi fun i => continuous_pi fun j => ?_
    exact continuous_const.mul (continuous_finsetSum Finset.univ fun r _ =>
      ((continuous_apply i |>.comp (continuous_apply r)).mul (continuous_apply j |>.comp (continuous_apply r))))
  have hcl : IsClosed {L : Mat m k | ∀ w : Fin k → ℝ, |w ⬝ᵥ ((cg (m : ℝ) L L - Q) *ᵥ w)| ≤ δ * (w ⬝ᵥ w)} := by
    rw [show {L : Mat m k | ∀ w : Fin k → ℝ, |w ⬝ᵥ ((cg (m : ℝ) L L - Q) *ᵥ w)| ≤ δ * (w ⬝ᵥ w)} =
      ⋂ w : Fin k → ℝ, {L : Mat m k | |w ⬝ᵥ ((cg (m : ℝ) L L - Q) *ᵥ w)| ≤ δ * (w ⬝ᵥ w)} by ext; simp]
    refine isClosed_iInter fun w => isClosed_le ?_ continuous_const
    refine Continuous.abs ?_
    simp only [dotProduct, mulVec]
    exact continuous_finsetSum Finset.univ fun i _ => continuous_const.mul (continuous_finsetSum Finset.univ fun j _ =>
      (((continuous_apply j |>.comp (continuous_apply i |>.comp hcg)).sub continuous_const).mul continuous_const))
  exact hS.inter_right hcl

private lemma continuousOn_matrix_mul {X : Type*} [TopologicalSpace X] {a b c : Type*}
    [Fintype b] {s : Set X} {f : X → Matrix a b ℝ} {g : X → Matrix b c ℝ}
    (hf : ContinuousOn f s) (hg : ContinuousOn g s) :
    ContinuousOn (fun x => f x * g x) s := by
  classical
  refine continuousOn_pi.2 fun i => continuousOn_pi.2 fun j => ?_
  simp only [Matrix.mul_apply]
  refine Finset.induction_on (Finset.univ : Finset b) (by simpa using continuousOn_const) fun r t hr ih => ?_
  simp_rw [Finset.sum_insert hr]
  exact (((continuous_apply r |>.comp (continuous_apply i)).comp_continuousOn hf).mul
    ((continuous_apply j |>.comp (continuous_apply r)).comp_continuousOn hg)).add ih

private lemma continuousOn_projShell {m k : ℕ} (hm : 0 < m) {lam0 : ℝ} (hlam0 : 0 < lam0)
    (Q : Matrix (Fin k) (Fin k) ℝ) :
    ContinuousOn (fun L : Mat m k => L * (CFC.sqrt (cg (m : ℝ) L L))⁻¹ * CFC.sqrt Q)
      {L : Mat m k | ∀ w, lam0 * (w ⬝ᵥ w) ≤ w ⬝ᵥ (cg (m : ℝ) L L *ᵥ w)} := by
  set D := {L : Mat m k | ∀ w, lam0 * (w ⬝ᵥ w) ≤ w ⬝ᵥ (cg (m : ℝ) L L *ᵥ w)}
  have hmr : (0 : ℝ) < m := Nat.cast_pos.2 hm
  have hcg : Continuous (fun L : Mat m k => cg (m : ℝ) L L) := by
    refine continuous_pi fun i => continuous_pi fun j => ?_
    exact continuous_const.mul (continuous_finsetSum Finset.univ fun r _ =>
      ((continuous_apply i |>.comp (continuous_apply r)).mul (continuous_apply j |>.comp (continuous_apply r))))
  have hpsd : ∀ L : Mat m k, (cg (m : ℝ) L L).PosSemidef := fun L => by
    have h1 := (posSemidef_conjTranspose_mul_self L).smul (inv_nonneg.2 hmr.le)
    simpa [cg, conjTranspose_eq_transpose_of_trivial] using h1
  have hsqrt : ContinuousOn (fun L : Mat m k => CFC.sqrt (cg (m : ℝ) L L)) D := by
    refine continuousOn_pi.2 fun i => continuousOn_pi.2 fun j => fun L hL => ?_
    rw [ContinuousWithinAt, Metric.tendsto_nhds]
    intro ε hε
    have hpos_den : 0 < 2 * √lam0 := by positivity
    set η := ε * (2 * √lam0) / ((k : ℝ) + 1)
    have hη : 0 < η := by positivity
    let U : Set (Mat m k) := {L' | ∀ a b : Fin k, |(cg (m : ℝ) L' L' - cg (m : ℝ) L L) a b| < η}
    have hUopen : IsOpen U := by
      have : U = ⋂ a : Fin k, ⋂ b : Fin k,
          {L' : Mat m k | |(cg (m : ℝ) L' L') a b - (cg (m : ℝ) L L) a b| < η} := by
        ext L'; simp [U, Matrix.sub_apply]
      rw [this]
      refine isOpen_iInter_of_finite fun a => isOpen_iInter_of_finite fun b => ?_
      exact isOpen_lt (((continuous_apply b |>.comp (continuous_apply a |>.comp hcg)).sub continuous_const).abs)
        continuous_const
    have hUL : L ∈ U := fun a b => by simpa [U] using hη
    have hmem : D ∩ U ∈ 𝓝[D] L := inter_mem_nhdsWithin D (hUopen.mem_nhds hUL)
    filter_upwards [hmem] with L' ⟨hL'D, hL'U⟩
    rw [Real.dist_eq]
    have hfrob_cg : √(frob (cg (m : ℝ) L' L' - cg (m : ℝ) L L) (cg (m : ℝ) L' L' - cg (m : ℝ) L L)) ≤
        (k : ℝ) * η := by
      rw [← Real.sqrt_sq (mul_nonneg (Nat.cast_nonneg k) hη.le)]
      apply Real.sqrt_le_sqrt
      calc frob (cg (m : ℝ) L' L' - cg (m : ℝ) L L) (cg (m : ℝ) L' L' - cg (m : ℝ) L L)
          = ∑ a : Fin k, ∑ b : Fin k, ((cg (m : ℝ) L' L' - cg (m : ℝ) L L) a b) ^ 2 := by simp [frob, sq]
        _ ≤ ∑ _a : Fin k, ∑ _b : Fin k, η ^ 2 := Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => by
              rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hL'U a b).le 2
        _ = ((k : ℝ) * η) ^ 2 := by simp; ring
    have hsr := sqrt_sub_le hlam0 (hpsd L') (hpsd L) hL'D hL
    have hsq : ((CFC.sqrt (cg (m : ℝ) L' L') - CFC.sqrt (cg (m : ℝ) L L)) i j) ^ 2 ≤
        frob (CFC.sqrt (cg (m : ℝ) L' L') - CFC.sqrt (cg (m : ℝ) L L))
             (CFC.sqrt (cg (m : ℝ) L' L') - CFC.sqrt (cg (m : ℝ) L L)) := by
      simp only [frob]
      have h1 : ((CFC.sqrt (cg (m : ℝ) L' L') - CFC.sqrt (cg (m : ℝ) L L)) i j) ^ 2 ≤
          ∑ j' : Fin k, (CFC.sqrt (cg (m : ℝ) L' L') - CFC.sqrt (cg (m : ℝ) L L)) i j' *
            (CFC.sqrt (cg (m : ℝ) L' L') - CFC.sqrt (cg (m : ℝ) L L)) i j' := by
        rw [sq]
        exact Finset.single_le_sum (fun j' _ => mul_self_nonneg _) (Finset.mem_univ j)
      exact h1.trans (Finset.single_le_sum (fun i' _ => Finset.sum_nonneg fun j' _ => mul_self_nonneg _)
        (Finset.mem_univ i))
    have hle1 : |(CFC.sqrt (cg (m : ℝ) L' L') - CFC.sqrt (cg (m : ℝ) L L)) i j| ≤
        √(frob (CFC.sqrt (cg (m : ℝ) L' L') - CFC.sqrt (cg (m : ℝ) L L))
               (CFC.sqrt (cg (m : ℝ) L' L') - CFC.sqrt (cg (m : ℝ) L L))) := by
      rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hsq
    calc |CFC.sqrt (cg (m : ℝ) L' L') i j - CFC.sqrt (cg (m : ℝ) L L) i j|
        = |(CFC.sqrt (cg (m : ℝ) L' L') - CFC.sqrt (cg (m : ℝ) L L)) i j| := rfl
      _ ≤ √(frob (cg (m : ℝ) L' L' - cg (m : ℝ) L L) (cg (m : ℝ) L' L' - cg (m : ℝ) L L)) / (2 * √lam0) :=
          hle1.trans hsr
      _ ≤ (k : ℝ) * η / (2 * √lam0) := by gcongr
      _ = ((k : ℝ) / ((k : ℝ) + 1)) * ε := by dsimp [η]; field_simp [hpos_den.ne']
      _ < 1 * ε := by
          apply mul_lt_mul_of_pos_right _ hε
          rw [div_lt_one (by positivity)]; linarith
      _ = ε := one_mul ε
  have hinv : ContinuousOn (fun L : Mat m k => (CFC.sqrt (cg (m : ℝ) L L))⁻¹) D := by
    have heq : ∀ L : Mat m k, (CFC.sqrt (cg (m : ℝ) L L))⁻¹ =
        ((CFC.sqrt (cg (m : ℝ) L L)).det)⁻¹ • (CFC.sqrt (cg (m : ℝ) L L)).adjugate := fun L => by
      rw [Matrix.inv_def, Ring.inverse_eq_inv']
    simp_rw [heq]
    refine ContinuousOn.smul (ContinuousOn.inv₀ (Continuous.comp_continuousOn continuous_id.matrix_det hsqrt) fun L hL => ?_)
      (Continuous.comp_continuousOn continuous_id.matrix_adjugate hsqrt)
    have hsp : (CFC.sqrt (cg (m : ℝ) L L)).PosSemidef := (CFC.sqrt_nonneg _).posSemidef
    have hsl := sqrt_lower hsp hlam0.le (by rw [CFC.sqrt_mul_sqrt_self _ (hpsd L).nonneg]; exact hL)
    have hspd : (CFC.sqrt (cg (m : ℝ) L L)).PosDef := by
      rw [posDef_iff_dotProduct_mulVec]
      refine ⟨hsp.isHermitian, fun w hw => ?_⟩
      have hw' : 0 < w ⬝ᵥ w := by have := (dotProduct_self_star_pos_iff (v := w)).2 hw; simpa using this
      have := hsl w; simp only [star_trivial]; nlinarith [Real.sqrt_pos.2 hlam0]
    exact ((isUnit_iff_isUnit_det _).1 hspd.isUnit).ne_zero
  exact continuousOn_matrix_mul (continuousOn_matrix_mul continuousOn_id hinv) continuousOn_const

private lemma mmSet_mono_left {E F : Type*} {S₁ S₂ : Set E} {SR : Set F} {H : E → F → ℝ} {M : ℝ}
    (hsub : S₁ ⊆ S₂) (h1 : S₁.Nonempty) (hR : SR.Nonempty) (hB : ∀ u ∈ S₂, ∀ v ∈ SR, |H u v| ≤ M) :
    mmSet S₁ SR H ≤ mmSet S₂ SR H := by
  have hbdd1 : ∀ v ∈ SR, BddAbove ((fun u => H u v) '' S₁) := fun v hv =>
    ⟨M, by rintro _ ⟨u, hu, rfl⟩; exact (abs_le.1 (hB u (hsub hu) v hv)).2⟩
  have hbdd2 : ∀ v ∈ SR, BddAbove ((fun u => H u v) '' S₂) := fun v hv =>
    ⟨M, by rintro _ ⟨u, hu, rfl⟩; exact (abs_le.1 (hB u hu v hv)).2⟩
  have hlow1 : BddBelow (supSet S₁ H '' SR) := by
    obtain ⟨u0, hu0⟩ := h1
    refine ⟨-M, ?_⟩
    rintro _ ⟨v, hv, rfl⟩
    exact (abs_le.1 (hB u0 (hsub hu0) v hv)).1.trans (le_csSup (hbdd1 v hv) ⟨u0, hu0, rfl⟩)
  refine le_csInf (hR.image _) ?_
  rintro _ ⟨v, hv, rfl⟩
  exact (csInf_le hlow1 ⟨v, hv, rfl⟩).trans (csSup_le_csSup (hbdd2 v hv) (h1.image _) (Set.image_mono hsub))

private lemma mmSet_iUnion_right {E F ι : Type*} {SL : Set E} {J : Finset ι} (hJ : J.Nonempty)
    {SRi : ι → Set F} (hSL : SL.Nonempty) (hSRi : ∀ i ∈ J, (SRi i).Nonempty)
    {H : E → F → ℝ} {M : ℝ} (hB : ∀ u ∈ SL, ∀ i ∈ J, ∀ v ∈ SRi i, |H u v| ≤ M) :
    mmSet SL (⋃ i ∈ J, SRi i) H = J.inf' hJ (fun i => mmSet SL (SRi i) H) := by
  have hbdd : ∀ i ∈ J, ∀ v ∈ SRi i, BddAbove ((fun u => H u v) '' SL) := fun i hi v hv =>
    ⟨M, by rintro _ ⟨u, hu, rfl⟩; exact (abs_le.1 (hB u hu i hi v hv)).2⟩
  have hlow_all : BddBelow (supSet SL H '' (⋃ i ∈ J, SRi i)) := by
    obtain ⟨u0, hu0⟩ := hSL
    refine ⟨-M, ?_⟩
    rintro _ ⟨v, hv, rfl⟩
    obtain ⟨i, hi, hvi⟩ := Set.mem_iUnion₂.1 hv
    exact (abs_le.1 (hB u0 hu0 i hi v hvi)).1.trans (le_csSup (hbdd i hi v hvi) ⟨u0, hu0, rfl⟩)
  have hlow_i : ∀ i ∈ J, BddBelow (supSet SL H '' SRi i) := fun i hi =>
    hlow_all.mono (Set.image_mono (Set.subset_biUnion_of_mem hi))
  apply le_antisymm
  · refine Finset.le_inf' hJ _ fun i hi => ?_
    refine le_csInf ((hSRi i hi).image _) ?_
    rintro _ ⟨v, hv, rfl⟩
    exact csInf_le hlow_all ⟨v, Set.mem_biUnion hi hv, rfl⟩
  · obtain ⟨i0, hi0⟩ := hJ
    have hne : (⋃ i ∈ J, SRi i).Nonempty := (hSRi i0 hi0).mono (Set.subset_biUnion_of_mem hi0)
    refine le_csInf (hne.image _) ?_
    rintro _ ⟨v, hv, rfl⟩
    obtain ⟨i, hi, hvi⟩ := Set.mem_iUnion₂.1 hv
    exact (Finset.inf'_le _ hi).trans (csInf_le (hlow_i i hi) ⟨v, hvi, rfl⟩)

private lemma abs_mmSet_image_le {E F E' F' : Type*} {SL : Set E} {SR : Set F}
    (PL : E → E') (PR : F → F') (hSL : SL.Nonempty) (hSR : SR.Nonempty)
    {H : E → F → ℝ} {H' : E' → F' → ℝ} {M Δ : ℝ} (hB : ∀ u ∈ SL, ∀ v ∈ SR, |H u v| ≤ M)
    (hd : ∀ u ∈ SL, ∀ v ∈ SR, |H u v - H' (PL u) (PR v)| ≤ Δ) :
    |mmSet SL SR H - mmSet (PL '' SL) (PR '' SR) H'| ≤ Δ := by
  have hB' : ∀ u' ∈ PL '' SL, ∀ v' ∈ PR '' SR, |H' u' v'| ≤ M + Δ := by
    rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩
    have := abs_sub_le (H' (PL u) (PR v)) (H u v) 0
    rw [sub_zero, sub_zero, abs_sub_comm] at this
    linarith [hB u hu v hv, hd u hu v hv]
  have hbdd : ∀ v ∈ SR, BddAbove ((fun u => H u v) '' SL) := fun v hv =>
    ⟨M, by rintro _ ⟨u, hu, rfl⟩; exact (abs_le.1 (hB u hu v hv)).2⟩
  have hbdd' : ∀ v ∈ SR, BddAbove ((fun u' => H' u' (PR v)) '' (PL '' SL)) := fun v hv =>
    ⟨M + Δ, by rintro _ ⟨u', hu', rfl⟩; exact (abs_le.1 (hB' u' hu' (PR v) ⟨v, hv, rfl⟩)).2⟩
  have hsup1 : ∀ v ∈ SR, supSet SL H v ≤ supSet (PL '' SL) H' (PR v) + Δ := fun v hv => by
    refine csSup_le (hSL.image _) ?_
    rintro _ ⟨u, hu, rfl⟩
    have h1 := (abs_le.1 (hd u hu v hv)).2
    have h2 : H' (PL u) (PR v) ≤ supSet (PL '' SL) H' (PR v) :=
      le_csSup (hbdd' v hv) ⟨PL u, ⟨u, hu, rfl⟩, rfl⟩
    linarith
  have hsup2 : ∀ v ∈ SR, supSet (PL '' SL) H' (PR v) ≤ supSet SL H v + Δ := fun v hv => by
    refine csSup_le ((hSL.image PL).image _) ?_
    rintro _ ⟨_, ⟨u, hu, rfl⟩, rfl⟩
    have h1 := (abs_le.1 (hd u hu v hv)).1
    have h2 : H u v ≤ supSet SL H v := le_csSup (hbdd v hv) ⟨u, hu, rfl⟩
    linarith
  have hlow : BddBelow (supSet SL H '' SR) := by
    obtain ⟨u0, hu0⟩ := hSL
    refine ⟨-M, ?_⟩
    rintro _ ⟨v, hv, rfl⟩
    exact (abs_le.1 (hB u0 hu0 v hv)).1.trans (le_csSup (hbdd v hv) ⟨u0, hu0, rfl⟩)
  have hlow' : BddBelow (supSet (PL '' SL) H' '' (PR '' SR)) := by
    obtain ⟨u0, hu0⟩ := hSL
    refine ⟨-(M + Δ), ?_⟩
    rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    exact (abs_le.1 (hB' (PL u0) ⟨u0, hu0, rfl⟩ (PR v) ⟨v, hv, rfl⟩)).1.trans
      (le_csSup (hbdd' v hv) ⟨PL u0, ⟨u0, hu0, rfl⟩, rfl⟩)
  rw [abs_le]
  constructor
  · have : mmSet (PL '' SL) (PR '' SR) H' - Δ ≤ mmSet SL SR H := by
      refine le_csInf (hSR.image _) ?_
      rintro _ ⟨v, hv, rfl⟩
      have h1 : mmSet (PL '' SL) (PR '' SR) H' ≤ supSet (PL '' SL) H' (PR v) :=
        csInf_le hlow' ⟨PR v, ⟨v, hv, rfl⟩, rfl⟩
      linarith [hsup2 v hv]
    linarith
  · have : mmSet SL SR H - Δ ≤ mmSet (PL '' SL) (PR '' SR) H' := by
      refine le_csInf ((hSR.image PR).image _) ?_
      rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
      have h1 : mmSet SL SR H ≤ supSet SL H v := csInf_le hlow ⟨v, hv, rfl⟩
      linarith [hsup1 v hv]
    linarith

private lemma abs_inf'_sub_inf'_le {ι : Type*} {s : Finset ι} (hs : s.Nonempty) (a b : ι → ℝ) {Δ : ℝ}
    (h : ∀ i ∈ s, |a i - b i| ≤ Δ) : |s.inf' hs a - s.inf' hs b| ≤ Δ := by
  rw [abs_le]
  constructor
  · have : s.inf' hs b - Δ ≤ s.inf' hs a :=
      Finset.le_inf' hs _ fun i hi => by linarith [(abs_le.1 (h i hi)).1, Finset.inf'_le b hi]
    linarith
  · have : s.inf' hs a - Δ ≤ s.inf' hs b :=
      Finset.le_inf' hs _ fun i hi => by linarith [(abs_le.1 (h i hi)).2, Finset.inf'_le a hi]
    linarith

private lemma Zc_lip {n p k : ℕ} (hn : 0 < n) (hp : 0 < p) {Λ : ℝ} (hΛ : 0 ≤ Λ)
    {L : Mat n k} {R : Mat p k}
    (hL : ∀ w, w ⬝ᵥ (cg (n : ℝ) L L *ᵥ w) ≤ Λ * (w ⬝ᵥ w))
    (hR : ∀ w, w ⬝ᵥ (cg (p : ℝ) R R *ᵥ w) ≤ Λ * (w ⬝ᵥ w))
    (ω₁ ω₂ : Noise n p k → ℝ) :
    |Zc L R ω₁ - Zc L R ω₂| ≤ (k : ℝ) * Λ * √(n : ℝ) * √(∑ e : Noise n p k, (ω₁ e - ω₂ e) ^ 2) := by
  have hnr : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hpr : (0 : ℝ) < p := Nat.cast_pos.2 hp
  have hsp : 0 < √(p : ℝ) := Real.sqrt_pos.2 hpr
  set W : Matrix (Fin n) (Fin p) ℝ := Xof fun e => ω₁ (Sum.inl e) - ω₂ (Sum.inl e)
  have hdiff : Zc L R ω₁ - Zc L R ω₂ = (√(p : ℝ))⁻¹ * frob W (L * Rᵀ) := by
    simp only [Zc, ← mul_sub, frob, W, Xof, Matrix.of_apply, trace, diag_apply, Matrix.mul_apply, transpose_apply]
    congr 1
    have h1 : ∀ ω : Noise n p k → ℝ,
        ∑ c : Fin k, ∑ j : Fin p, (∑ i : Fin n, L i c * ω (Sum.inl (i, j))) * R j c =
        ∑ i : Fin n, ∑ j : Fin p, ω (Sum.inl (i, j)) * ∑ c : Fin k, L i c * R j c := fun ω => by
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      conv_lhs => arg 2; ext j; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
        Finset.sum_congr rfl fun c _ => by ring
    rw [h1 ω₁, h1 ω₂, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [hdiff, abs_mul, abs_inv, abs_of_pos hsp]
  have hcs : |frob W (L * Rᵀ)| ≤ √(frob W W) * √(frob (L * Rᵀ) (L * Rᵀ)) := by
    rw [← Real.sqrt_mul (frob_self_nonneg W), ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (frob_sq_le W (L * Rᵀ))
  have hW : frob W W ≤ ∑ e : Noise n p k, (ω₁ e - ω₂ e) ^ 2 := by
    have : frob W W = ∑ e : Fin n × Fin p, (ω₁ (Sum.inl e) - ω₂ (Sum.inl e)) ^ 2 := by
      simp [frob, W, Xof, sq, Fintype.sum_prod_type]
    rw [this, Fintype.sum_sum_type]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hLR : √(frob (L * Rᵀ) (L * Rᵀ)) ≤ (k : ℝ) * Λ * √(n : ℝ) * √(p : ℝ) := by
    have h1 := frob_mul_transpose_le L R
    have h2 := frob_le_of_quad_cg hL hn
    have h3 := frob_le_of_quad_cg hR hp
    have h4 : frob (L * Rᵀ) (L * Rᵀ) ≤ ((k : ℝ) * Λ * √(n : ℝ) * √(p : ℝ)) ^ 2 := by
      calc frob (L * Rᵀ) (L * Rᵀ) ≤ frob L L * frob R R := h1
        _ ≤ ((n : ℝ) * ((k : ℝ) * Λ)) * ((p : ℝ) * ((k : ℝ) * Λ)) :=
            mul_le_mul h2 h3 (frob_self_nonneg _) (by positivity)
        _ = ((k : ℝ) * Λ) ^ 2 * (n : ℝ) * (p : ℝ) := by ring
        _ = ((k : ℝ) * Λ * √(n : ℝ) * √(p : ℝ)) ^ 2 := by
            rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hnr.le, Real.sq_sqrt hpr.le]; ring
    exact (Real.sqrt_le_sqrt h4).trans (by rw [Real.sqrt_sq (by positivity)])
  calc (√(p : ℝ))⁻¹ * |frob W (L * Rᵀ)|
      ≤ (√(p : ℝ))⁻¹ * (√(frob W W) * √(frob (L * Rᵀ) (L * Rᵀ))) := mul_le_mul_of_nonneg_left hcs (by positivity)
    _ ≤ (√(p : ℝ))⁻¹ * (√(∑ e, (ω₁ e - ω₂ e) ^ 2) * ((k : ℝ) * Λ * √(n : ℝ) * √(p : ℝ))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul (Real.sqrt_le_sqrt hW) hLR (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
          (by positivity)
    _ = (k : ℝ) * Λ * √(n : ℝ) * √(∑ e, (ω₁ e - ω₂ e) ^ 2) := by field_simp [hsp.ne']

private lemma PsiGor_lip {n p k : ℕ} (hn : 0 < n) (hp : 0 < p) {Λ : ℝ} (hΛ : 0 ≤ Λ)
    {L : Mat n k} {R : Mat p k}
    (hL : ∀ w, w ⬝ᵥ (cg (n : ℝ) L L *ᵥ w) ≤ Λ * (w ⬝ᵥ w))
    (hR : ∀ w, w ⬝ᵥ (cg (p : ℝ) R R *ᵥ w) ≤ Λ * (w ⬝ᵥ w))
    (ω₁ ω₂ : Noise n p k → ℝ) :
    |PsiGor L R ω₁ - PsiGor L R ω₂| ≤ 2 * ((k : ℝ) * Λ * √(n : ℝ)) * √(∑ e : Noise n p k, (ω₁ e - ω₂ e) ^ 2) := by
  have hnr : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hpr : (0 : ℝ) < p := Nat.cast_pos.2 hp
  have hsp : 0 < √(p : ℝ) := Real.sqrt_pos.2 hpr
  have hΓL : (cg (n : ℝ) L L).PosSemidef := by
    have h1 := (posSemidef_conjTranspose_mul_self L).smul (inv_nonneg.2 hnr.le)
    simpa [cg, conjTranspose_eq_transpose_of_trivial] using h1
  have hΓR : (cg (p : ℝ) R R).PosSemidef := by
    have h1 := (posSemidef_conjTranspose_mul_self R).smul (inv_nonneg.2 hpr.le)
    simpa [cg, conjTranspose_eq_transpose_of_trivial] using h1
  set dG : Mat p k := Xof fun e => ω₁ (Sum.inr (Sum.inl e)) - ω₂ (Sum.inr (Sum.inl e))
  set dH : Mat n k := Xof fun e => ω₁ (Sum.inr (Sum.inr e)) - ω₂ (Sum.inr (Sum.inr e))
  set A := CFC.sqrt (cg (n : ℝ) L L)
  set B := CFC.sqrt (cg (p : ℝ) R R)
  have hdiff : PsiGor L R ω₁ - PsiGor L R ω₂ = √((n : ℝ) / p) * frob dG (R * A) + frob dH (L * B) := by
    simp only [PsiGor, PsiQ, frob_eq_sum_prod, dG, dH, Xof, Matrix.of_apply]
    have h1 : ∑ x : Fin p × Fin k, ω₁ (Sum.inr (Sum.inl x)) * (R * A) x.1 x.2 -
        ∑ x : Fin p × Fin k, ω₂ (Sum.inr (Sum.inl x)) * (R * A) x.1 x.2 =
        ∑ e : Fin p × Fin k, (ω₁ (Sum.inr (Sum.inl (e.1, e.2))) - ω₂ (Sum.inr (Sum.inl (e.1, e.2)))) *
          (R * A) e.1 e.2 := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun e _ => by ring
    have h2 : ∑ x : Fin n × Fin k, ω₁ (Sum.inr (Sum.inr x)) * (L * B) x.1 x.2 -
        ∑ x : Fin n × Fin k, ω₂ (Sum.inr (Sum.inr x)) * (L * B) x.1 x.2 =
        ∑ e : Fin n × Fin k, (ω₁ (Sum.inr (Sum.inr (e.1, e.2))) - ω₂ (Sum.inr (Sum.inr (e.1, e.2)))) *
          (L * B) e.1 e.2 := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun e _ => by ring
    change √((n : ℝ) / p) * ∑ x, ω₁ (Sum.inr (Sum.inl x)) * (R * A) x.1 x.2 +
      ∑ x, ω₁ (Sum.inr (Sum.inr x)) * (L * B) x.1 x.2 -
      (√((n : ℝ) / p) * ∑ x, ω₂ (Sum.inr (Sum.inl x)) * (R * A) x.1 x.2 +
      ∑ x, ω₂ (Sum.inr (Sum.inr x)) * (L * B) x.1 x.2) =
      √((n : ℝ) / p) * ∑ e : Fin p × Fin k, (ω₁ (Sum.inr (Sum.inl (e.1, e.2))) - ω₂ (Sum.inr (Sum.inl (e.1, e.2)))) *
        (R * A) e.1 e.2 +
      ∑ e : Fin n × Fin k, (ω₁ (Sum.inr (Sum.inr (e.1, e.2))) - ω₂ (Sum.inr (Sum.inr (e.1, e.2)))) *
        (L * B) e.1 e.2
    rw [← h1, ← h2]; ring
  have hdG : frob dG dG ≤ ∑ e : Noise n p k, (ω₁ e - ω₂ e) ^ 2 := by
    have : frob dG dG = ∑ e : Fin p × Fin k, (ω₁ (Sum.inr (Sum.inl e)) - ω₂ (Sum.inr (Sum.inl e))) ^ 2 := by
      simp [frob, dG, Xof, sq, Fintype.sum_prod_type]
    rw [this, Fintype.sum_sum_type, Fintype.sum_sum_type]
    have h1 : 0 ≤ ∑ e : Fin n × Fin p, (ω₁ (Sum.inl e) - ω₂ (Sum.inl e)) ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    have h2 : 0 ≤ ∑ e : Fin n × Fin k, (ω₁ (Sum.inr (Sum.inr e)) - ω₂ (Sum.inr (Sum.inr e))) ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    linarith
  have hdH : frob dH dH ≤ ∑ e : Noise n p k, (ω₁ e - ω₂ e) ^ 2 := by
    have : frob dH dH = ∑ e : Fin n × Fin k, (ω₁ (Sum.inr (Sum.inr e)) - ω₂ (Sum.inr (Sum.inr e))) ^ 2 := by
      simp [frob, dH, Xof, sq, Fintype.sum_prod_type]
    rw [this, Fintype.sum_sum_type, Fintype.sum_sum_type]
    have h1 : 0 ≤ ∑ e : Fin n × Fin p, (ω₁ (Sum.inl e) - ω₂ (Sum.inl e)) ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    have h2 : 0 ≤ ∑ e : Fin p × Fin k, (ω₁ (Sum.inr (Sum.inl e)) - ω₂ (Sum.inr (Sum.inl e))) ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    linarith
  have hA : frob A A ≤ (k : ℝ) * Λ := by rw [frob_sqrt_eq_trace hΓL]; exact trace_le_of_quad hL
  have hB : frob B B ≤ (k : ℝ) * Λ := by rw [frob_sqrt_eq_trace hΓR]; exact trace_le_of_quad hR
  have hLf : √(frob L L) ≤ √(n : ℝ) * √((k : ℝ) * Λ) := by
    rw [← Real.sqrt_mul hnr.le]; exact Real.sqrt_le_sqrt (frob_le_of_quad_cg hL hn)
  have hRf : √(frob R R) ≤ √(p : ℝ) * √((k : ℝ) * Λ) := by
    rw [← Real.sqrt_mul hpr.le]; exact Real.sqrt_le_sqrt (frob_le_of_quad_cg hR hp)
  have hterm1 : |√((n : ℝ) / p) * frob dG (R * A)| ≤ (k : ℝ) * Λ * √(n : ℝ) * √(∑ e, (ω₁ e - ω₂ e) ^ 2) := by
    rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_div hnr.le]
    have h1 := abs_frob_mul_le dG R A
    calc √(n : ℝ) / √(p : ℝ) * |frob dG (R * A)|
        ≤ √(n : ℝ) / √(p : ℝ) * (√(frob dG dG) * (√(frob R R) * √(frob A A))) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ ≤ √(n : ℝ) / √(p : ℝ) * (√(∑ e, (ω₁ e - ω₂ e) ^ 2) * ((√(p : ℝ) * √((k : ℝ) * Λ)) * √((k : ℝ) * Λ))) := by
          gcongr
      _ = (√((k : ℝ) * Λ) * √((k : ℝ) * Λ)) * √(n : ℝ) * √(∑ e, (ω₁ e - ω₂ e) ^ 2) := by field_simp [hsp.ne']
      _ = (k : ℝ) * Λ * √(n : ℝ) * √(∑ e, (ω₁ e - ω₂ e) ^ 2) := by rw [Real.mul_self_sqrt (by positivity)]
  have hterm2 : |frob dH (L * B)| ≤ (k : ℝ) * Λ * √(n : ℝ) * √(∑ e, (ω₁ e - ω₂ e) ^ 2) := by
    have h1 := abs_frob_mul_le dH L B
    calc |frob dH (L * B)|
        ≤ √(frob dH dH) * (√(frob L L) * √(frob B B)) := h1
      _ ≤ √(∑ e, (ω₁ e - ω₂ e) ^ 2) * ((√(n : ℝ) * √((k : ℝ) * Λ)) * √((k : ℝ) * Λ)) := by gcongr
      _ = (√((k : ℝ) * Λ) * √((k : ℝ) * Λ)) * √(n : ℝ) * √(∑ e, (ω₁ e - ω₂ e) ^ 2) := by ring
      _ = (k : ℝ) * Λ * √(n : ℝ) * √(∑ e, (ω₁ e - ω₂ e) ^ 2) := by rw [Real.mul_self_sqrt (by positivity)]
  rw [hdiff]
  linarith [abs_add_le (√((n : ℝ) / p) * frob dG (R * A)) (frob dH (L * B))]

private lemma continuous_of_euclid_lip {ι : Type*} [Fintype ι] {F : (ι → ℝ) → ℝ} {K : ℝ} (hK : 0 ≤ K)
    (hF : ∀ x y, |F x - F y| ≤ K * √(∑ i, (x i - y i) ^ 2)) : Continuous F := by
  rw [Metric.continuous_iff]
  intro x ε hε
  refine ⟨ε / ((K + 1) * (Fintype.card ι + 1)), by positivity, fun y hy => ?_⟩
  rw [Real.dist_eq]
  have hsq : √(∑ i : ι, (y i - x i) ^ 2) ≤ (Fintype.card ι : ℝ) * dist y x := by
    rw [← Real.sqrt_sq (mul_nonneg (Nat.cast_nonneg _) dist_nonneg)]
    apply Real.sqrt_le_sqrt
    calc ∑ i : ι, (y i - x i) ^ 2 ≤ ∑ _i : ι, (dist y x) ^ 2 := Finset.sum_le_sum fun i _ => by
          have h1 : |y i - x i| ≤ dist y x := by
            rw [dist_eq_norm]; exact Real.norm_eq_abs _ ▸ norm_le_pi_norm (y - x) i
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
      _ = (Fintype.card ι : ℝ) * (dist y x) ^ 2 := by simp
      _ ≤ ((Fintype.card ι : ℝ) * dist y x) ^ 2 := by
          rw [mul_pow]
          rcases Nat.eq_zero_or_pos (Fintype.card ι) with h0 | hpos
          · simp [h0]
          · have h1 : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast hpos
            have h2 : (Fintype.card ι : ℝ) ≤ (Fintype.card ι : ℝ) ^ 2 := by nlinarith
            nlinarith [sq_nonneg (dist y x)]
  calc |F y - F x| ≤ K * √(∑ i, (y i - x i) ^ 2) := hF y x
    _ ≤ K * ((Fintype.card ι : ℝ) * dist y x) := mul_le_mul_of_nonneg_left hsq hK
    _ ≤ (K + 1) * ((Fintype.card ι + 1 : ℝ) * dist y x) := by nlinarith [dist_nonneg (x := y) (y := x)]
    _ < (K + 1) * ((Fintype.card ι + 1 : ℝ) * (ε / ((K + 1) * (Fintype.card ι + 1)))) := by gcongr
    _ = ε := by field_simp

private lemma integrable_of_euclid_lip {ι : Type*} [Fintype ι] {F : (ι → ℝ) → ℝ} {K : ℝ} (hK : 0 ≤ K)
    (hF : ∀ x y, |F x - F y| ≤ K * √(∑ i, (x i - y i) ^ 2)) :
    Integrable F (gaussV (E := ι) 1) := by
  have hcont := continuous_of_euclid_lip hK hF
  have hdom : ∀ x, ‖F x‖ ≤ |F 0| + K * ∑ i : ι, |x i| := fun x => by
    rw [Real.norm_eq_abs]
    have h1 := hF x 0
    simp only [Pi.zero_apply, sub_zero] at h1
    have h2 : √(∑ i : ι, (x i) ^ 2) ≤ ∑ i : ι, |x i| := by
      rw [← Real.sqrt_sq (Finset.sum_nonneg fun _ _ => abs_nonneg _)]
      apply Real.sqrt_le_sqrt
      have : ∀ i : ι, (x i) ^ 2 = |x i| ^ 2 := fun i => by simp [sq_abs]
      simp_rw [this]
      rw [sq, Finset.sum_mul]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [sq]
      exact mul_le_mul_of_nonneg_left (Finset.single_le_sum (fun j _ => abs_nonneg (x j)) (Finset.mem_univ i))
        (abs_nonneg _)
    have h3 : |F x| - |F 0| ≤ |F x - F 0| := abs_sub_abs_le_abs_sub _ _
    nlinarith
  have hint_dom : Integrable (fun x : ι → ℝ => |F 0| + K * ∑ i : ι, |x i|) (gaussV 1) := by
    refine (integrable_const _).add (Integrable.const_mul ?_ K)
    refine integrable_finsetSum Finset.univ fun i _ => ?_
    have hmp := measurePreserving_eval (fun _ : ι => ProbabilityTheory.gaussianReal 0 1) i
    have h1 : Integrable (fun t : ℝ => |t|) (ProbabilityTheory.gaussianReal 0 1) :=
      ((ProbabilityTheory.memLp_id_gaussianReal (1 : NNReal)).integrable le_rfl).norm
    exact (hmp.integrable_comp h1.aestronglyMeasurable).2 h1
  exact hint_dom.mono' hcont.aestronglyMeasurable (ae_of_all _ hdom)

private lemma mmSet_euclid_lip {E F ι : Type*} [Fintype ι] {SL : Set E} {SR : Set F}
    (hSL : SL.Nonempty) (hSR : SR.Nonempty) {H : E → F → (ι → ℝ) → ℝ} {K : ℝ}
    (hB : ∀ ω, ∃ M, ∀ u ∈ SL, ∀ v ∈ SR, |H u v ω| ≤ M)
    (hL : ∀ u ∈ SL, ∀ v ∈ SR, ∀ ω₁ ω₂, |H u v ω₁ - H u v ω₂| ≤ K * √(∑ i, (ω₁ i - ω₂ i) ^ 2)) :
    ∀ ω₁ ω₂, |mmSet SL SR (fun u v => H u v ω₁) - mmSet SL SR (fun u v => H u v ω₂)| ≤
      K * √(∑ i, (ω₁ i - ω₂ i) ^ 2) := fun ω₁ ω₂ => by
  obtain ⟨M, hM⟩ := hB ω₁
  have := abs_mmSet_image_le (H := fun u v => H u v ω₁) (H' := fun u v => H u v ω₂)
    id id hSL hSR hM (fun u hu v hv => hL u hu v hv ω₁ ω₂)
  simpa using this

private lemma expect_min_ge_noise {n p k : ℕ} (hn : 0 < n) (hp : 0 < p) {J : Type} [Fintype J] [Nonempty J]
    {K : ℝ} (hK : 0 ≤ K) (F : J → (Noise n p k → ℝ) → ℝ)
    (hF : ∀ j ω₁ ω₂, |F j ω₁ - F j ω₂| ≤ K * √(∑ e, (ω₁ e - ω₂ e) ^ 2)) :
    univ.inf' univ_nonempty (fun j => ∫ ω, F j ω ∂(gaussV 1)) - 3 * K * √(log (2 * Fintype.card J)) ≤
      ∫ ω, univ.inf' univ_nonempty (fun j => F j ω) ∂(gaussV 1) := by
  have hcard : 0 < Fintype.card (Noise n p k) := by
    have : Nonempty (Noise n p k) := ⟨Sum.inl (⟨0, hn⟩, ⟨0, hp⟩)⟩
    exact Fintype.card_pos
  set N := Fintype.card (Noise n p k) - 1
  have hN : Fintype.card (Noise n p k) = N + 1 := (Nat.sub_add_cancel hcard).symm
  let e : Noise n p k ≃ Fin (N + 1) := (Fintype.equivFin (Noise n p k)).trans (finCongr hN)
  let φ : (Fin (N + 1) → ℝ) → (Noise n p k → ℝ) := fun g x => g (e x)
  let G : J → (Fin (N + 1) → ℝ) → ℝ := fun j g => F j (φ g)
  have hmp : MeasurePreserving φ (gaussPi (N + 1)) (gaussV 1) := mp_sel' e.injective
  have hG : ∀ j g₁ g₂, |G j g₁ - G j g₂| ≤ K * √(∑ i : Fin (N + 1), (g₁ i - g₂ i) ^ 2) := fun j g₁ g₂ => by
    have hsum : ∑ x : Noise n p k, (g₁ (e x) - g₂ (e x)) ^ 2 = ∑ i : Fin (N + 1), (g₁ i - g₂ i) ^ 2 :=
      Fintype.sum_equiv e _ _ (fun _ => rfl)
    rw [← hsum]
    exact hF j (φ g₁) (φ g₂)
  have hmain := expect_min_ge_three G hK hG
  have hint_j : ∀ j, ∫ g, G j g ∂(gaussPi (N + 1)) = ∫ ω, F j ω ∂(gaussV 1) := fun j => by
    rw [← hmp.map_eq, MeasureTheory.integral_map hmp.measurable.aemeasurable
      (continuous_of_euclid_lip hK (hF j)).aestronglyMeasurable]
  have hinf_lip : ∀ ω₁ ω₂, |univ.inf' univ_nonempty (fun j => F j ω₁) -
      univ.inf' univ_nonempty (fun j => F j ω₂)| ≤ K * √(∑ e, (ω₁ e - ω₂ e) ^ 2) := fun ω₁ ω₂ =>
    abs_inf'_sub_inf'_le univ_nonempty (fun j => F j ω₁) (fun j => F j ω₂) fun j _ => hF j ω₁ ω₂
  have hint_inf : ∫ g, univ.inf' univ_nonempty (fun j => G j g) ∂(gaussPi (N + 1)) =
      ∫ ω, univ.inf' univ_nonempty (fun j => F j ω) ∂(gaussV 1) := by
    rw [← hmp.map_eq, MeasureTheory.integral_map hmp.measurable.aemeasurable
      (continuous_of_euclid_lip hK hinf_lip).aestronglyMeasurable]
  simp_rw [hint_j] at hmain
  rwa [hint_inf] at hmain

private lemma f_bdd_offshell {n p k : ℕ} (hn : 0 < n) (hp : 0 < p) {Λ : ℝ} (hΛ : 0 ≤ Λ)
    {SL : Set (Mat n k)} {SR : Set (Mat p k)} (hSL : SL.Nonempty) (hSR : SR.Nonempty)
    (hGL : ∀ L ∈ SL, ∀ w, w ⬝ᵥ (cg (n : ℝ) L L *ᵥ w) ≤ Λ * (w ⬝ᵥ w))
    (hGR : ∀ R ∈ SR, ∀ w, w ⬝ᵥ (cg (p : ℝ) R R *ᵥ w) ≤ Λ * (w ⬝ᵥ w))
    {ϖ : ℝ → ℝ} (hϖ : Monotone ϖ) {f : Mat n k → Mat p k → ℝ} (hf : ModCont ϖ SL SR f) :
    ∃ Mf, ∀ L ∈ SL, ∀ R ∈ SR, |f L R| ≤ Mf := by
  obtain ⟨L0, hL0⟩ := hSL
  obtain ⟨R0, hR0⟩ := hSR
  refine ⟨|f L0 R0| + n * ϖ (4 * √((k : ℝ) * Λ)), fun L hL R hR => ?_⟩
  have hnr : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hpr : (0 : ℝ) < p := Nat.cast_pos.2 hp
  have hd : dLR L L0 R R0 ≤ 4 * √((k : ℝ) * Λ) := by
    have h1 : √(frob (L - L0) (L - L0)) ≤ 2 * √(n : ℝ) * √((k : ℝ) * Λ) := by
      have htri : √(frob (L - L0) (L - L0)) ≤ √(frob L L) + √(frob L0 L0) := by
        have hv : ∀ A : Mat n k, ‖vecE A‖ = √(frob A A) := fun A => by
          rw [← Real.sqrt_sq (norm_nonneg _), norm_vecE_sq]; rfl
        have hsub : ‖vecE L - vecE L0‖ = √(frob (L - L0) (L - L0)) := by
          rw [← dist_eq_norm, dist_vecE]; rfl
        simpa [hv, hsub] using norm_sub_le (vecE L) (vecE L0)
      have hb : ∀ A ∈ SL, √(frob A A) ≤ √(n : ℝ) * √((k : ℝ) * Λ) := fun A hA => by
        rw [← Real.sqrt_mul hnr.le]; exact Real.sqrt_le_sqrt (frob_le_of_quad_cg (hGL A hA) hn)
      linarith [hb L hL, hb L0 hL0]
    have h2 : √(frob (R - R0) (R - R0)) ≤ 2 * √(p : ℝ) * √((k : ℝ) * Λ) := by
      have htri : √(frob (R - R0) (R - R0)) ≤ √(frob R R) + √(frob R0 R0) := by
        have hv : ∀ B : Mat p k, ‖vecE B‖ = √(frob B B) := fun B => by
          rw [← Real.sqrt_sq (norm_nonneg _), norm_vecE_sq]; rfl
        have hsub : ‖vecE R - vecE R0‖ = √(frob (R - R0) (R - R0)) := by
          rw [← dist_eq_norm, dist_vecE]; rfl
        simpa [hv, hsub] using norm_sub_le (vecE R) (vecE R0)
      have hb : ∀ B ∈ SR, √(frob B B) ≤ √(p : ℝ) * √((k : ℝ) * Λ) := fun B hB => by
        rw [← Real.sqrt_mul hpr.le]; exact Real.sqrt_le_sqrt (frob_le_of_quad_cg (hGR B hB) hp)
      linarith [hb R hR, hb R0 hR0]
    have hsn : 0 < √(n : ℝ) := Real.sqrt_pos.2 hnr
    have hsp : 0 < √(p : ℝ) := Real.sqrt_pos.2 hpr
    have h1' : √(frob (L - L0) (L - L0)) / √(n : ℝ) ≤ 2 * √((k : ℝ) * Λ) := by
      rw [div_le_iff₀ hsn]; linarith
    have h2' : √(frob (R - R0) (R - R0)) / √(p : ℝ) ≤ 2 * √((k : ℝ) * Λ) := by
      rw [div_le_iff₀ hsp]; linarith
    simp only [dLR]; linarith
  have hdiff := (hf L hL L0 hL0 R hR R0 hR0).trans (mul_le_mul_of_nonneg_left (hϖ hd) hnr.le)
  have := abs_sub_abs_le_abs_sub (f L R) (f L0 R0)
  linarith

private lemma dLR_triangle {n p k : ℕ} (L₁ L₂ L₃ : Mat n k) (R₁ R₂ R₃ : Mat p k) :
    dLR L₁ L₃ R₁ R₃ ≤ dLR L₁ L₂ R₁ R₂ + dLR L₂ L₃ R₂ R₃ := by
  have hL : √(frob (L₁ - L₃) (L₁ - L₃)) ≤ √(frob (L₁ - L₂) (L₁ - L₂)) + √(frob (L₂ - L₃) (L₂ - L₃)) := by
    simpa [dist_vecE, frob] using dist_triangle (vecE L₁) (vecE L₂) (vecE L₃)
  have hR : √(frob (R₁ - R₃) (R₁ - R₃)) ≤ √(frob (R₁ - R₂) (R₁ - R₂)) + √(frob (R₂ - R₃) (R₂ - R₃)) := by
    simpa [dist_vecE, frob] using dist_triangle (vecE R₁) (vecE R₂) (vecE R₃)
  simp only [dLR]
  have h1 : √(frob (L₁ - L₃) (L₁ - L₃)) / √(n : ℝ) ≤
      √(frob (L₁ - L₂) (L₁ - L₂)) / √(n : ℝ) + √(frob (L₂ - L₃) (L₂ - L₃)) / √(n : ℝ) := by
    rw [← add_div]; exact div_le_div_of_nonneg_right hL (Real.sqrt_nonneg _)
  have h2 : √(frob (R₁ - R₃) (R₁ - R₃)) / √(p : ℝ) ≤
      √(frob (R₁ - R₂) (R₁ - R₂)) / √(p : ℝ) + √(frob (R₂ - R₃) (R₂ - R₃)) / √(p : ℝ) := by
    rw [← add_div]; exact div_le_div_of_nonneg_right hR (Real.sqrt_nonneg _)
  linarith

private lemma frob_sub_symm {m k : ℕ} (A B : Mat m k) :
    frob (A - B) (A - B) = frob (B - A) (B - A) := by
  simp only [frob, Matrix.sub_apply]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

private lemma offshell_pert_Z {n p k : ℕ} (hn : 0 < n) (hp : 0 < p) {Λ Cp δL δR : ℝ}
    (hΛ0 : 0 ≤ Λ) (hCp : 0 < Cp) (hδL : 0 < δL) (hδR : 0 < δR)
    {Q : Matrix (Fin k) (Fin k) ℝ} (hQu : ∀ w, w ⬝ᵥ (Q *ᵥ w) ≤ Λ * (w ⬝ᵥ w))
    {L L' : Mat n k} {R R' : Mat p k}
    (hRu : ∀ w, w ⬝ᵥ (cg (p : ℝ) R R *ᵥ w) ≤ Λ * (w ⬝ᵥ w))
    (hL'sh : OnShell (n : ℝ) Q L')
    (hLdist : √(frob (L - L') (L - L')) ≤ Cp * δL * √(n : ℝ))
    (hRdist : √(frob (R - R') (R - R')) ≤ Cp * δR * √(p : ℝ))
    (ω : Noise n p k → ℝ) :
    |Zc L R ω - Zc L' R' ω| ≤
      √(n : ℝ) * (opn (Xof fun e => ω (Sum.inl e)) + gN ω + hN ω) * Cp * √((k : ℝ) * Λ) * (δL + δR) := by
  have hnr : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hpr : (0 : ℝ) < p := Nat.cast_pos.2 hp
  have hsn : 0 < √(n : ℝ) := Real.sqrt_pos.2 hnr
  have hsp : 0 < √(p : ℝ) := Real.sqrt_pos.2 hpr
  set W := Xof fun e => ω (Sum.inl e)
  have hsplit : Zc L R ω - Zc L' R' ω =
      (√(p : ℝ))⁻¹ * trace ((L - L')ᵀ * W * R) + (√(p : ℝ))⁻¹ * trace (L'ᵀ * W * (R - R')) := by
    simp only [Zc, W, transpose_sub, Matrix.sub_mul, Matrix.mul_sub, trace_sub]; ring
  have hLf : √(frob L' L') ≤ √(n : ℝ) * √((k : ℝ) * Λ) := by
    have e : frob L' L' = n * trace Q := by rw [frob_eq_trace, hL'sh, trace_smul, smul_eq_mul]
    rw [e, Real.sqrt_mul hnr.le]
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (trace_le_of_quad hQu)) hsn.le
  have hRf : √(frob R R) ≤ √(p : ℝ) * √((k : ℝ) * Λ) := by
    rw [← Real.sqrt_mul hpr.le]; exact Real.sqrt_le_sqrt (frob_le_of_quad_cg hRu hp)
  have hopn0 : 0 ≤ opn W := norm_nonneg _
  have ht1 : |(√(p : ℝ))⁻¹ * trace ((L - L')ᵀ * W * R)| ≤
      √(n : ℝ) * opn W * Cp * √((k : ℝ) * Λ) * δL := by
    rw [abs_mul, abs_inv, abs_of_pos hsp]
    have h1 := abs_trace_le_opn (L - L') W R
    have hmul : opn W * √(frob (L - L') (L - L')) * √(frob R R) ≤
        opn W * (Cp * δL * √(n : ℝ)) * (√(p : ℝ) * √((k : ℝ) * Λ)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hLdist hopn0) hRf (Real.sqrt_nonneg _) (by positivity)
    calc (√(p : ℝ))⁻¹ * |trace ((L - L')ᵀ * W * R)|
        ≤ (√(p : ℝ))⁻¹ * (opn W * (Cp * δL * √(n : ℝ)) * (√(p : ℝ) * √((k : ℝ) * Λ))) :=
          mul_le_mul_of_nonneg_left (h1.trans hmul) (by positivity)
      _ = √(n : ℝ) * opn W * Cp * √((k : ℝ) * Λ) * δL := by field_simp [hsp.ne']
  have ht2 : |(√(p : ℝ))⁻¹ * trace (L'ᵀ * W * (R - R'))| ≤
      √(n : ℝ) * opn W * Cp * √((k : ℝ) * Λ) * δR := by
    rw [abs_mul, abs_inv, abs_of_pos hsp]
    have h1 := abs_trace_le_opn L' W (R - R')
    have hmul : opn W * √(frob L' L') * √(frob (R - R') (R - R')) ≤
        opn W * (√(n : ℝ) * √((k : ℝ) * Λ)) * (Cp * δR * √(p : ℝ)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hLf hopn0) hRdist (Real.sqrt_nonneg _) (by positivity)
    calc (√(p : ℝ))⁻¹ * |trace (L'ᵀ * W * (R - R'))|
        ≤ (√(p : ℝ))⁻¹ * (opn W * (√(n : ℝ) * √((k : ℝ) * Λ)) * (Cp * δR * √(p : ℝ))) :=
          mul_le_mul_of_nonneg_left (h1.trans hmul) (by positivity)
      _ = √(n : ℝ) * opn W * Cp * √((k : ℝ) * Λ) * δR := by field_simp [hsp.ne']
  have hgn : 0 ≤ gN ω := Real.sqrt_nonneg _
  have hhn : 0 ≤ hN ω := Real.sqrt_nonneg _
  rw [hsplit]
  have hadd := abs_add_le ((√(p : ℝ))⁻¹ * trace ((L - L')ᵀ * W * R)) ((√(p : ℝ))⁻¹ * trace (L'ᵀ * W * (R - R')))
  have hle : √(n : ℝ) * opn W * Cp * √((k : ℝ) * Λ) * (δL + δR) ≤
      √(n : ℝ) * (opn W + gN ω + hN ω) * Cp * √((k : ℝ) * Λ) * (δL + δR) := by
    have : opn W ≤ opn W + gN ω + hN ω := by linarith
    have : √(n : ℝ) * opn W ≤ √(n : ℝ) * (opn W + gN ω + hN ω) := mul_le_mul_of_nonneg_left this hsn.le
    nlinarith [mul_nonneg (mul_nonneg hCp.le (Real.sqrt_nonneg ((k : ℝ) * Λ))) (by linarith : 0 ≤ δL + δR)]
  linarith

private lemma offshell_pert_Psi {n p k : ℕ} (hn : 0 < n) (hp : 0 < p) {lam0 Λ Cp δL δR : ℝ}
    (hlam0 : 0 < lam0) (hΛ0 : 0 ≤ Λ) (hCp_ge : (k : ℝ) / (2 * √lam0) ≤ Cp) (hδL : 0 < δL) (hδR : 0 < δR)
    {Q QR : Matrix (Fin k) (Fin k) ℝ} (hQpd : Q.PosDef) (hQRpd : QR.PosDef)
    (hQ : ∀ w, lam0 * (w ⬝ᵥ w) ≤ w ⬝ᵥ (Q *ᵥ w) ∧ w ⬝ᵥ (Q *ᵥ w) ≤ Λ * (w ⬝ᵥ w))
    (hQR : ∀ w, lam0 * (w ⬝ᵥ w) ≤ w ⬝ᵥ (QR *ᵥ w) ∧ w ⬝ᵥ (QR *ᵥ w) ≤ Λ * (w ⬝ᵥ w))
    {L L' : Mat n k} {R R' : Mat p k}
    (hGL : ∀ w, lam0 * (w ⬝ᵥ w) ≤ w ⬝ᵥ (cg (n : ℝ) L L *ᵥ w) ∧ w ⬝ᵥ (cg (n : ℝ) L L *ᵥ w) ≤ Λ * (w ⬝ᵥ w))
    (hGR : ∀ w, lam0 * (w ⬝ᵥ w) ≤ w ⬝ᵥ (cg (p : ℝ) R R *ᵥ w) ∧ w ⬝ᵥ (cg (p : ℝ) R R *ᵥ w) ≤ Λ * (w ⬝ᵥ w))
    (hLd : ∀ w, |w ⬝ᵥ ((cg (n : ℝ) L L - Q) *ᵥ w)| ≤ δL * (w ⬝ᵥ w))
    (hRd : ∀ w, |w ⬝ᵥ ((cg (p : ℝ) R R - QR) *ᵥ w)| ≤ δR * (w ⬝ᵥ w))
    (hL'sh : OnShell (n : ℝ) Q L') (hR'sh : OnShell (p : ℝ) QR R')
    (hLdist : √(frob (L - L') (L - L')) ≤ Cp * δL * √(n : ℝ))
    (hRdist : √(frob (R - R') (R - R')) ≤ Cp * δR * √(p : ℝ))
    (ω : Noise n p k → ℝ) :
    |PsiGor L R ω - PsiC (CFC.sqrt Q) (CFC.sqrt QR) L' R' ω| ≤
      √(n : ℝ) * (opn (Xof fun e => ω (Sum.inl e)) + gN ω + hN ω) * Cp * √((k : ℝ) * Λ) * (δL + δR) := by
  have hnr : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hpr : (0 : ℝ) < p := Nat.cast_pos.2 hp
  have hsn : 0 < √(n : ℝ) := Real.sqrt_pos.2 hnr
  have hsp : 0 < √(p : ℝ) := Real.sqrt_pos.2 hpr
  have hCp : 0 ≤ Cp := le_trans (by positivity) hCp_ge
  set Ah := CFC.sqrt Q
  set Bh := CFC.sqrt QR
  set A := CFC.sqrt (cg (n : ℝ) L L)
  set B := CFC.sqrt (cg (p : ℝ) R R)
  set G := Xof fun e => ω (Sum.inr (Sum.inl e))
  set H := Xof fun e => ω (Sum.inr (Sum.inr e))
  have hΓL : (cg (n : ℝ) L L).PosSemidef := by
    have h1 := (posSemidef_conjTranspose_mul_self L).smul (inv_nonneg.2 hnr.le)
    simpa [cg, conjTranspose_eq_transpose_of_trivial] using h1
  have hΓR : (cg (p : ℝ) R R).PosSemidef := by
    have h1 := (posSemidef_conjTranspose_mul_self R).smul (inv_nonneg.2 hpr.le)
    simpa [cg, conjTranspose_eq_transpose_of_trivial] using h1
  have hAAh : √(frob (A - Ah) (A - Ah)) ≤ Cp * δL := by
    have hsym : (cg (n : ℝ) L L - Q)ᵀ = cg (n : ℝ) L L - Q := by
      rw [transpose_sub]
      have h1 : (cg (n : ℝ) L L)ᵀ = cg (n : ℝ) L L := by
        have := hΓL.isHermitian.eq; rwa [conjTranspose_eq_transpose_of_trivial] at this
      have h2 : Qᵀ = Q := by
        have := hQpd.isHermitian.eq; rwa [conjTranspose_eq_transpose_of_trivial] at this
      rw [h1, h2]
    have hent := entry_le_of_quad hsym hLd
    have hGQ : √(frob (cg (n : ℝ) L L - Q) (cg (n : ℝ) L L - Q)) ≤ (k : ℝ) * δL := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ (k : ℝ) * δL)]
      apply Real.sqrt_le_sqrt
      calc frob (cg (n : ℝ) L L - Q) (cg (n : ℝ) L L - Q)
          = ∑ a : Fin k, ∑ b : Fin k, ((cg (n : ℝ) L L - Q) a b) ^ 2 := by simp [frob, sq]
        _ ≤ ∑ _a : Fin k, ∑ _b : Fin k, δL ^ 2 := Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => by
              rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hent a b) 2
        _ = ((k : ℝ) * δL) ^ 2 := by simp; ring
    have hsr := sqrt_sub_le hlam0 hΓL hQpd.posSemidef (fun w => (hGL w).1) (fun w => (hQ w).1)
    calc √(frob (A - Ah) (A - Ah))
        ≤ √(frob (cg (n : ℝ) L L - Q) (cg (n : ℝ) L L - Q)) / (2 * √lam0) := hsr
      _ ≤ (k : ℝ) * δL / (2 * √lam0) := by gcongr
      _ = (k : ℝ) / (2 * √lam0) * δL := by ring
      _ ≤ Cp * δL := mul_le_mul_of_nonneg_right hCp_ge hδL.le
  have hBBh : √(frob (B - Bh) (B - Bh)) ≤ Cp * δR := by
    have hsym : (cg (p : ℝ) R R - QR)ᵀ = cg (p : ℝ) R R - QR := by
      rw [transpose_sub]
      have h1 : (cg (p : ℝ) R R)ᵀ = cg (p : ℝ) R R := by
        have := hΓR.isHermitian.eq; rwa [conjTranspose_eq_transpose_of_trivial] at this
      have h2 : QRᵀ = QR := by
        have := hQRpd.isHermitian.eq; rwa [conjTranspose_eq_transpose_of_trivial] at this
      rw [h1, h2]
    have hent := entry_le_of_quad hsym hRd
    have hGQ : √(frob (cg (p : ℝ) R R - QR) (cg (p : ℝ) R R - QR)) ≤ (k : ℝ) * δR := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ (k : ℝ) * δR)]
      apply Real.sqrt_le_sqrt
      calc frob (cg (p : ℝ) R R - QR) (cg (p : ℝ) R R - QR)
          = ∑ a : Fin k, ∑ b : Fin k, ((cg (p : ℝ) R R - QR) a b) ^ 2 := by simp [frob, sq]
        _ ≤ ∑ _a : Fin k, ∑ _b : Fin k, δR ^ 2 := Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => by
              rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hent a b) 2
        _ = ((k : ℝ) * δR) ^ 2 := by simp; ring
    have hsr := sqrt_sub_le hlam0 hΓR hQRpd.posSemidef (fun w => (hGR w).1) (fun w => (hQR w).1)
    calc √(frob (B - Bh) (B - Bh))
        ≤ √(frob (cg (p : ℝ) R R - QR) (cg (p : ℝ) R R - QR)) / (2 * √lam0) := hsr
      _ ≤ (k : ℝ) * δR / (2 * √lam0) := by gcongr
      _ = (k : ℝ) / (2 * √lam0) * δR := by ring
      _ ≤ Cp * δR := mul_le_mul_of_nonneg_right hCp_ge hδR.le
  have hsplit : PsiGor L R ω - PsiC Ah Bh L' R' ω =
      √((n : ℝ) / p) * (frob G ((R - R') * A) + frob G (R' * (A - Ah))) +
      (frob H ((L - L') * B) + frob H (L' * (B - Bh))) := by
    have hPsi1 : PsiGor L R ω = √((n : ℝ) / p) * frob G (R * A) + frob H (L * B) := by
      simp only [PsiGor, PsiQ, frob_eq_sum_prod, G, H, Xof, Matrix.of_apply, A, B]
    have hPsi2 : PsiC Ah Bh L' R' ω = √((n : ℝ) / p) * frob G (R' * Ah) + frob H (L' * Bh) := by
      simp only [PsiC, PsiQ, frob_eq_sum_prod, G, H, Xof, Matrix.of_apply]
    rw [hPsi1, hPsi2, ← frob_add_right, ← frob_add_right]
    have e1 : (R - R') * A + R' * (A - Ah) = R * A - R' * Ah := by rw [Matrix.sub_mul, Matrix.mul_sub]; abel
    have e2 : (L - L') * B + L' * (B - Bh) = L * B - L' * Bh := by rw [Matrix.sub_mul, Matrix.mul_sub]; abel
    rw [e1, e2, frob_sub_right, frob_sub_right]; ring
  have hAf : √(frob A A) ≤ √((k : ℝ) * Λ) := by
    rw [frob_sqrt_eq_trace hΓL]; exact Real.sqrt_le_sqrt (trace_le_of_quad fun w => (hGL w).2)
  have hBf : √(frob B B) ≤ √((k : ℝ) * Λ) := by
    rw [frob_sqrt_eq_trace hΓR]; exact Real.sqrt_le_sqrt (trace_le_of_quad fun w => (hGR w).2)
  have hPLf : √(frob L' L') ≤ √(n : ℝ) * √((k : ℝ) * Λ) := by
    have e : frob L' L' = n * trace Q := by rw [frob_eq_trace, hL'sh, trace_smul, smul_eq_mul]
    rw [e, Real.sqrt_mul hnr.le]
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (trace_le_of_quad fun w => (hQ w).2)) hsn.le
  have hPRf : √(frob R' R') ≤ √(p : ℝ) * √((k : ℝ) * Λ) := by
    have e : frob R' R' = p * trace QR := by rw [frob_eq_trace, hR'sh, trace_smul, smul_eq_mul]
    rw [e, Real.sqrt_mul hpr.le]
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (trace_le_of_quad fun w => (hQR w).2)) hsp.le
  have hgn0 : 0 ≤ gN ω := Real.sqrt_nonneg _
  have hhn0 : 0 ≤ hN ω := Real.sqrt_nonneg _
  have hg1 : |frob G ((R - R') * A)| ≤ gN ω * (Cp * δR * √(p : ℝ) * √((k : ℝ) * Λ)) := by
    have h1 := abs_frob_mul_le G (R - R') A
    have hGeq : √(frob G G) = gN ω := rfl
    rw [hGeq] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left (mul_le_mul hRdist hAf (Real.sqrt_nonneg _) (by positivity)) hgn0)
  have hg2 : |frob G (R' * (A - Ah))| ≤ gN ω * (√(p : ℝ) * √((k : ℝ) * Λ) * (Cp * δL)) := by
    have h1 := abs_frob_mul_le G R' (A - Ah)
    have hGeq : √(frob G G) = gN ω := rfl
    rw [hGeq] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left (mul_le_mul hPRf hAAh (Real.sqrt_nonneg _) (by positivity)) hgn0)
  have hh1 : |frob H ((L - L') * B)| ≤ hN ω * (Cp * δL * √(n : ℝ) * √((k : ℝ) * Λ)) := by
    have h1 := abs_frob_mul_le H (L - L') B
    have hHeq : √(frob H H) = hN ω := rfl
    rw [hHeq] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left (mul_le_mul hLdist hBf (Real.sqrt_nonneg _) (by positivity)) hhn0)
  have hh2 : |frob H (L' * (B - Bh))| ≤ hN ω * (√(n : ℝ) * √((k : ℝ) * Λ) * (Cp * δR)) := by
    have h1 := abs_frob_mul_le H L' (B - Bh)
    have hHeq : √(frob H H) = hN ω := rfl
    rw [hHeq] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left (mul_le_mul hPLf hBBh (Real.sqrt_nonneg _) (by positivity)) hhn0)
  have htermG : |√((n : ℝ) / p) * (frob G ((R - R') * A) + frob G (R' * (A - Ah)))| ≤
      √(n : ℝ) * gN ω * Cp * √((k : ℝ) * Λ) * (δL + δR) := by
    rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_div hnr.le]
    have hsum : |frob G ((R - R') * A) + frob G (R' * (A - Ah))| ≤
        gN ω * √(p : ℝ) * Cp * √((k : ℝ) * Λ) * (δL + δR) := by
      linarith [abs_add_le (frob G ((R - R') * A)) (frob G (R' * (A - Ah)))]
    calc √(n : ℝ) / √(p : ℝ) * |frob G ((R - R') * A) + frob G (R' * (A - Ah))|
        ≤ √(n : ℝ) / √(p : ℝ) * (gN ω * √(p : ℝ) * Cp * √((k : ℝ) * Λ) * (δL + δR)) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = √(n : ℝ) * gN ω * Cp * √((k : ℝ) * Λ) * (δL + δR) := by field_simp [hsp.ne']
  have htermH : |frob H ((L - L') * B) + frob H (L' * (B - Bh))| ≤
      √(n : ℝ) * hN ω * Cp * √((k : ℝ) * Λ) * (δL + δR) := by
    linarith [abs_add_le (frob H ((L - L') * B)) (frob H (L' * (B - Bh)))]
  have hopn0 : 0 ≤ opn (Xof fun e => ω (Sum.inl e)) := norm_nonneg _
  rw [hsplit]
  have hadd := abs_add_le (√((n : ℝ) / p) * (frob G ((R - R') * A) + frob G (R' * (A - Ah))))
    (frob H ((L - L') * B) + frob H (L' * (B - Bh)))
  have hle : √(n : ℝ) * (gN ω + hN ω) * Cp * √((k : ℝ) * Λ) * (δL + δR) ≤
      √(n : ℝ) * (opn (Xof fun e => ω (Sum.inl e)) + gN ω + hN ω) * Cp * √((k : ℝ) * Λ) * (δL + δR) := by
    have : gN ω + hN ω ≤ opn (Xof fun e => ω (Sum.inl e)) + gN ω + hN ω := by linarith
    have : √(n : ℝ) * (gN ω + hN ω) ≤ √(n : ℝ) * (opn (Xof fun e => ω (Sum.inl e)) + gN ω + hN ω) :=
      mul_le_mul_of_nonneg_left this hsn.le
    nlinarith [mul_nonneg (mul_nonneg hCp (Real.sqrt_nonneg ((k : ℝ) * Λ))) (by linarith : 0 ≤ δL + δR)]
  linarith

private lemma offshell_fixed_Q (hsync : SyncFact) {k : ℕ} (hk : 0 < k) {α lam0 Λ Cp : ℝ}
    (hα : 0 < α) (hlam0 : 0 < lam0) (hΛ : 1 ≤ Λ)
    (hCp_ge : (k : ℝ) / (2 * √lam0) ≤ Cp)
    (hproj : ∀ (m : ℕ), 0 < m → ∀ (L : Mat m k) (Q : Matrix (Fin k) (Fin k) ℝ) (δ : ℝ),
      Q.PosDef → (∀ w, lam0 * (w ⬝ᵥ w) ≤ w ⬝ᵥ (Q *ᵥ w)) →
      (∀ w, lam0 * (w ⬝ᵥ w) ≤ w ⬝ᵥ (cg (m : ℝ) L L *ᵥ w)) → (∀ w, w ⬝ᵥ (cg (m : ℝ) L L *ᵥ w) ≤ Λ * (w ⬝ᵥ w)) →
      (∀ w, |w ⬝ᵥ ((cg (m : ℝ) L L - Q) *ᵥ w)| ≤ δ * (w ⬝ᵥ w)) →
      OnShell (m : ℝ) Q (L * (CFC.sqrt (cg (m : ℝ) L L))⁻¹ * CFC.sqrt Q) ∧
        √(frob (L - L * (CFC.sqrt (cg (m : ℝ) L L))⁻¹ * CFC.sqrt Q)
          (L - L * (CFC.sqrt (cg (m : ℝ) L L))⁻¹ * CFC.sqrt Q)) ≤ Cp * δ * √(m : ℝ))
    {n p : ℕ → ℕ} (hpos : ∀ j, 0 < n j ∧ 0 < p j) (hn : Tendsto n atTop atTop)
    (hnp : Tendsto (fun j => (n j : ℝ) / p j) atTop (𝓝 α))
    {SL : ∀ j, Set (Mat (n j) k)} {SR : ∀ j, Set (Mat (p j) k)}
    (hcL : ∀ j, IsCompact (X := Mat (n j) k) (SL j)) (hcR : ∀ j, IsCompact (X := Mat (p j) k) (SR j))
    (hGL : ∀ j, ∀ L ∈ SL j, ∀ w, lam0 * (w ⬝ᵥ w) ≤ w ⬝ᵥ (cg (n j : ℝ) L L *ᵥ w) ∧
      w ⬝ᵥ (cg (n j : ℝ) L L *ᵥ w) ≤ Λ * (w ⬝ᵥ w))
    (hGR : ∀ j, ∀ R ∈ SR j, ∀ w, lam0 * (w ⬝ᵥ w) ≤ w ⬝ᵥ (cg (p j : ℝ) R R *ᵥ w) ∧
      w ⬝ᵥ (cg (p j : ℝ) R R *ᵥ w) ≤ Λ * (w ⬝ᵥ w))
    {ϖ : ℝ → ℝ} (hϖ : Modulus ϖ) {f : ∀ j, Mat (n j) k → Mat (p j) k → ℝ}
    (hf : ∀ j, ModCont ϖ (SL j) (SR j) (f j))
    {Q : Matrix (Fin k) (Fin k) ℝ} (hQpd : Q.PosDef)
    (hQ : ∀ w, lam0 * (w ⬝ᵥ w) ≤ w ⬝ᵥ (Q *ᵥ w) ∧ w ⬝ᵥ (Q *ᵥ w) ≤ Λ * (w ⬝ᵥ w))
    {δL δR : ℝ} (hδL : 0 < δL) (hδR : 0 < δR)
    (hneL : ∀ j, (sliceL (SL j) Q δL).Nonempty)
    {ι : Type} [Fintype ι] [Nonempty ι] (QR : ι → Matrix (Fin k) (Fin k) ℝ)
    (hQRpd : ∀ i, (QR i).PosDef)
    (hQR : ∀ i w, lam0 * (w ⬝ᵥ w) ≤ w ⬝ᵥ (QR i *ᵥ w) ∧ w ⬝ᵥ (QR i *ᵥ w) ≤ Λ * (w ⬝ᵥ w))
    (hneR : ∀ j i, (sliceL (SR j) (QR i) δR).Nonempty)
    (hcovR : ∀ j, SR j = ⋃ i : ι, sliceL (SR j) (QR i) δR) :
    let Cnoise := Cp * √((k : ℝ) * Λ) *
      (√((32 * gm 1 + 1) * (2 + 1 / α)) + √((1 / α + 1) * k + 1) + √(k + 1))
    ∀ ε > 0, ∀ᶠ j in atTop,
      -(2 * Cnoise * (δL + δR) + 4 * ϖ (3 * Cp * (δL + δR))) - ε ≤
        (EV1 (SL j) (SR j) (f j) - EVaux (SL j) (SR j) (f j) Q δL) / n j := by
  classical
  intro Cnoise ε hε
  have hCp : 0 < Cp := lt_of_lt_of_le (by positivity) hCp_ge
  have hΛ0 : 0 ≤ Λ := by linarith
  have hQpsd : Q.PosSemidef := hQpd.posSemidef
  have hQRpsd : ∀ i, (QR i).PosSemidef := fun i => (hQRpd i).posSemidef
  set Ah := CFC.sqrt Q
  set Bh : ι → Matrix (Fin k) (Fin k) ℝ := fun i => CFC.sqrt (QR i)
  have hAh : Ah * Ahᵀ = Q := by
    have hT : Ahᵀ = Ah := by
      have := (CFC.sqrt_nonneg Q).posSemidef.isHermitian.eq
      rwa [conjTranspose_eq_transpose_of_trivial] at this
    rw [hT, CFC.sqrt_mul_sqrt_self Q hQpsd.nonneg]
  have hBh : ∀ i, Bh i * (Bh i)ᵀ = QR i := fun i => by
    have hT : (Bh i)ᵀ = Bh i := by
      have := (CFC.sqrt_nonneg (QR i)).posSemidef.isHermitian.eq
      rwa [conjTranspose_eq_transpose_of_trivial] at this
    rw [hT, CFC.sqrt_mul_sqrt_self (QR i) (hQRpsd i).nonneg]
  let PL : ∀ j, Mat (n j) k → Mat (n j) k := fun j L => L * (CFC.sqrt (cg (n j : ℝ) L L))⁻¹ * Ah
  let PR : ∀ j, ι → Mat (p j) k → Mat (p j) k := fun j i R => R * (CFC.sqrt (cg (p j : ℝ) R R))⁻¹ * Bh i
  let SL' : ∀ j, Set (Mat (n j) k) := fun j => sliceL (SL j) Q δL
  let SR' : ∀ j, ι → Set (Mat (p j) k) := fun j i => sliceL (SR j) (QR i) δR
  let TL : ∀ j, Set (Mat (n j) k) := fun j => PL j '' SL' j
  let TR : ∀ j, ι → Set (Mat (p j) k) := fun j i => PR j i '' SR' j i
  have hprojL : ∀ j, ∀ L ∈ SL' j, OnShell (n j : ℝ) Q (PL j L) ∧
      √(frob (L - PL j L) (L - PL j L)) ≤ Cp * δL * √(n j : ℝ) := fun j L hL =>
    hproj (n j) (hpos j).1 L Q δL hQpd (fun w => (hQ w).1) (fun w => (hGL j L hL.1 w).1)
      (fun w => (hGL j L hL.1 w).2) hL.2
  have hprojR : ∀ j i, ∀ R ∈ SR' j i, OnShell (p j : ℝ) (QR i) (PR j i R) ∧
      √(frob (R - PR j i R) (R - PR j i R)) ≤ Cp * δR * √(p j : ℝ) := fun j i R hR =>
    hproj (p j) (hpos j).2 R (QR i) δR (hQRpd i) (fun w => (hQR i w).1) (fun w => (hGR j R hR.1 w).1)
      (fun w => (hGR j R hR.1 w).2) hR.2
  -- Preimages and `ftilde`
  let sL : ∀ j, Mat (n j) k → Mat (n j) k := fun j y =>
    if h : y ∈ TL j then Classical.choose h else Classical.choose (hneL j)
  let sR : ∀ j, ι → Mat (p j) k → Mat (p j) k := fun j i z =>
    if h : z ∈ TR j i then Classical.choose h else Classical.choose (hneR j i)
  have hsL_mem : ∀ j, ∀ y ∈ TL j, sL j y ∈ SL' j ∧ PL j (sL j y) = y := fun j y hy => by
    simp only [sL, dite_eq_left hy]; exact Classical.choose_spec hy
  have hsR_mem : ∀ j i, ∀ z ∈ TR j i, sR j i z ∈ SR' j i ∧ PR j i (sR j i z) = z := fun j i z hz => by
    simp only [sR, dite_eq_left hz]; exact Classical.choose_spec hz
  let ftilde : ∀ j, ι → Mat (n j) k → Mat (p j) k → ℝ := fun j i y z => f j (sL j y) (sR j i z)
  -- Modulus of `ftilde`
  have hmod_ftilde : ∀ j i, ModCont (fun r => ϖ (r + 2 * Cp * (δL + δR))) (TL j) (TR j i) (ftilde j i) := by
    intro j i y hy y' hy' z hz z' hz'
    have hnr : (0 : ℝ) < n j := Nat.cast_pos.2 (hpos j).1
    have hpr : (0 : ℝ) < p j := Nat.cast_pos.2 (hpos j).2
    have hsn : 0 < √(n j : ℝ) := Real.sqrt_pos.2 hnr
    have hsp : 0 < √(p j : ℝ) := Real.sqrt_pos.2 hpr
    have hy1 := hsL_mem j y hy
    have hy2 := hsL_mem j y' hy'
    have hz1 := hsR_mem j i z hz
    have hz2 := hsR_mem j i z' hz'
    have hd1 : dLR (sL j y) y (sR j i z) z ≤ Cp * (δL + δR) := by
      have h1 := (hprojL j (sL j y) hy1.1).2; rw [hy1.2] at h1
      have h2 := (hprojR j i (sR j i z) hz1.1).2; rw [hz1.2] at h2
      simp only [dLR]
      have h1' : √(frob (sL j y - y) (sL j y - y)) / √(n j : ℝ) ≤ Cp * δL := by rw [div_le_iff₀ hsn]; linarith
      have h2' : √(frob (sR j i z - z) (sR j i z - z)) / √(p j : ℝ) ≤ Cp * δR := by rw [div_le_iff₀ hsp]; linarith
      linarith
    have hd2 : dLR y' (sL j y') z' (sR j i z') ≤ Cp * (δL + δR) := by
      have h1 := (hprojL j (sL j y') hy2.1).2; rw [hy2.2, frob_sub_symm] at h1
      have h2 := (hprojR j i (sR j i z') hz2.1).2; rw [hz2.2, frob_sub_symm] at h2
      simp only [dLR]
      have h1' : √(frob (y' - sL j y') (y' - sL j y')) / √(n j : ℝ) ≤ Cp * δL := by rw [div_le_iff₀ hsn]; linarith
      have h2' : √(frob (z' - sR j i z') (z' - sR j i z')) / √(p j : ℝ) ≤ Cp * δR := by rw [div_le_iff₀ hsp]; linarith
      linarith
    have hd_all : dLR (sL j y) (sL j y') (sR j i z) (sR j i z') ≤ dLR y y' z z' + 2 * Cp * (δL + δR) := by
      have t1 := dLR_triangle (sL j y) y (sL j y') (sR j i z) z (sR j i z')
      have t2 := dLR_triangle y y' (sL j y') z z' (sR j i z')
      linarith
    exact (hf j (sL j y) hy1.1.1 (sL j y') hy2.1.1 (sR j i z) hz1.1.1 (sR j i z') hz2.1.1).trans
      (mul_le_mul_of_nonneg_left (hϖ.mono hd_all) hnr.le)
  -- `ShellSeq` for each `i : ι`
  have hSS : ∀ i : ι, ShellSeq k α Q (QR i) Ah (Bh i) n p TL (fun j => TR j i) := fun i =>
    { hα := hα
      hpos := hpos
      hn := hn
      hnp := hnp
      hQL := hQpd
      hQR := hQRpd i
      hAh := hAh
      hBh := hBh i
      cptL := fun j => (isCompact_sliceL (hcL j) Q δL).image_of_continuousOn
        ((continuousOn_projShell (hpos j).1 hlam0 Q).mono fun L hL w => (hGL j L hL.1 w).1)
      cptR := fun j => (isCompact_sliceL (hcR j) (QR i) δR).image_of_continuousOn
        ((continuousOn_projShell (hpos j).2 hlam0 (QR i)).mono fun R hR w => (hGR j R hR.1 w).1)
      neL := fun j => (hneL j).image _
      neR := fun j => (hneR j i).image _
      shL := fun j _ ⟨L, hL, hEq⟩ => hEq ▸ (hprojL j L hL).1
      shR := fun j _ ⟨R, hR, hEq⟩ => hEq ▸ (hprojR j i R hR).1 }
  -- Step 3: `mgordon_quant` for each `i : ι`
  have hstep3_i : ∀ i : ι, ∀ᶠ j in atTop,
      -(2 * ϖ (3 * Cp * (δL + δR))) - ε / 2 ≤
        (EVc Ah (Bh i) (TL j) (TR j i) (ftilde j i) 1 - EVc Ah (Bh i) (TL j) (TR j i) (ftilde j i) 0) / n j := by
    intro i
    obtain ⟨Ci, hCi, hmq⟩ := mgordon_quant hsync (hSS i)
    set δ' := min (1 / 2) (min (Cp * (δL + δR)) (ε / (12 * Ci)))
    have hδ'pos : 0 < δ' := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
    have hδ'lt1 : δ' < 1 := (min_le_left _ _).trans_lt (by norm_num)
    have hδ'1 : δ' ≤ Cp * (δL + δR) := (min_le_right _ _).trans (min_le_left _ _)
    have hδ'2 : 2 * Ci * δ' ≤ ε / 6 := by
      have : δ' ≤ ε / (12 * Ci) := (min_le_right _ _).trans (min_le_right _ _)
      have h1 : 2 * Ci * δ' ≤ 2 * Ci * (ε / (12 * Ci)) := mul_le_mul_of_nonneg_left this (by positivity)
      have h2 : 2 * Ci * (ε / (12 * Ci)) = ε / 6 := by field_simp [hCi.ne']; ring
      linarith
    set Lterm := (k : ℝ) * max (log (Ci / δ')) 0 * (1 + 1 / α)
    set β := max 1 (6 * Lterm / ε + 1)
    have hβ1 : 1 ≤ β := le_max_left _ _
    have hβpos : 0 < β := by linarith
    have hβterm : (k : ℝ) * log (Ci / δ') * (1 / β + 1 / (α * β)) ≤ ε / 6 := by
      have h1 : 1 / β + 1 / (α * β) = (1 + 1 / α) / β := by field_simp [hα.ne', hβpos.ne']
      rw [h1]
      have h2 : (k : ℝ) * log (Ci / δ') * ((1 + 1 / α) / β) ≤ Lterm / β := by
        have : (k : ℝ) * log (Ci / δ') ≤ (k : ℝ) * max (log (Ci / δ')) 0 :=
          mul_le_mul_of_nonneg_left (le_max_left _ _) (Nat.cast_nonneg k)
        have : (k : ℝ) * log (Ci / δ') * (1 + 1 / α) ≤ Lterm :=
          mul_le_mul_of_nonneg_right this (by positivity)
        have e : (k : ℝ) * log (Ci / δ') * ((1 + 1 / α) / β) = ((k : ℝ) * log (Ci / δ') * (1 + 1 / α)) / β := by ring
        rw [e]; exact div_le_div_of_nonneg_right this hβpos.le
      refine h2.trans ?_
      rw [div_le_iff₀ hβpos]
      have hβ2 : 6 * Lterm / ε ≤ β := (by linarith : 6 * Lterm / ε ≤ 6 * Lterm / ε + 1).trans (le_max_right _ _)
      have : ε / 6 * (6 * Lterm / ε) ≤ ε / 6 * β := mul_le_mul_of_nonneg_left hβ2 (by positivity)
      have e : ε / 6 * (6 * Lterm / ε) = Lterm := by field_simp [hε.ne']
      linarith
    have hmq' := hmq (fun r => ϖ (r + 2 * Cp * (δL + δR))) (fun a b hab => hϖ.mono (by linarith))
      (fun x => hϖ.nonneg _) (fun j => ftilde j i) (fun j => hmod_ftilde j i) β hβ1 δ' ⟨hδ'pos, hδ'lt1⟩ (ε / 6) (by positivity)
    filter_upwards [hmq'] with j hj
    have hϖle : ϖ (δ' + 2 * Cp * (δL + δR)) ≤ ϖ (3 * Cp * (δL + δR)) := hϖ.mono (by linarith)
    linarith
  have hstep3 : ∀ᶠ j in atTop, ∀ i : ι,
      -(2 * ϖ (3 * Cp * (δL + δR))) - ε / 2 ≤
        (EVc Ah (Bh i) (TL j) (TR j i) (ftilde j i) 1 - EVc Ah (Bh i) (TL j) (TR j i) (ftilde j i) 0) / n j :=
    Filter.eventually_all.2 hstep3_i
  -- Asymptotic side conditions: `p j / n j ≤ 1 / α + 1` and Step 4 error `≤ ε / 2`
  have hpn_ev : ∀ᶠ j in atTop, (p j : ℝ) ≤ (1 / α + 1) * n j := by
    have hinv : Tendsto (fun j => (p j : ℝ) / n j) atTop (𝓝 (1 / α)) := by
      have := hnp.inv₀ hα.ne'
      simpa [inv_div, one_div] using this
    filter_upwards [(tendsto_order.1 hinv).2 (1 / α + 1) (by linarith)] with j hj
    have hnr : (0 : ℝ) < n j := Nat.cast_pos.2 (hpos j).1
    exact (div_le_iff₀ hnr).1 hj.le
  have hstep4_ev : ∀ᶠ j in atTop,
      3 * ((k : ℝ) * Λ) * √(log (2 * Fintype.card ι)) / √(n j : ℝ) ≤ ε / 2 := by
    set B4 := 3 * ((k : ℝ) * Λ) * √(log (2 * Fintype.card ι))
    have htn : Tendsto (fun j => (n j : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hn
    have htsq : Tendsto (fun j => √(n j : ℝ)) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp htn |>.congr fun j => (Real.sqrt_eq_rpow _).symm
    have ht0 : Tendsto (fun j => B4 / √(n j : ℝ)) atTop (𝓝 0) := tendsto_const_nhds.div_atTop htsq
    filter_upwards [(tendsto_order.1 ht0).2 (ε / 2) (by linarith)] with j hj
    exact hj.le
  -- Combine Steps 2, 3, 4 for each large `j`
  filter_upwards [hstep3, hpn_ev, hstep4_ev] with j h3 hpn h4
  have hnj : 0 < n j := (hpos j).1
  have hpj : 0 < p j := (hpos j).2
  have hnr : (0 : ℝ) < n j := Nat.cast_pos.2 hnj
  have hpr : (0 : ℝ) < p j := Nat.cast_pos.2 hpj
  have hsn : 0 < √(n j : ℝ) := Real.sqrt_pos.2 hnr
  have hsp : 0 < √(p j : ℝ) := Real.sqrt_pos.2 hpr
  have hn1 : (1 : ℝ) ≤ n j := by exact_mod_cast hnj
  let Mnoise : (Noise (n j) (p j) k → ℝ) → ℝ := fun ω =>
    √(n j : ℝ) * (opn (Xof fun e => ω (Sum.inl e)) + gN ω + hN ω) * Cp * √((k : ℝ) * Λ) * (δL + δR)
  have hMnoise_int : Integrable Mnoise (gaussV 1) ∧ ∫ ω, Mnoise ω ∂(gaussV 1) ≤ Cnoise * n j * (δL + δR) := by
    obtain ⟨⟨hiW, hEW⟩, ⟨hiG, hEG⟩, ⟨hiH, hEH⟩⟩ := noise_expect (k := k) hnj hpj
    have hM_eq : Mnoise = fun ω => (√(n j : ℝ) * Cp * √((k : ℝ) * Λ) * (δL + δR)) *
        (opn (Xof fun e => ω (Sum.inl e)) + gN ω + hN ω) := by ext ω; dsimp [Mnoise]; ring
    have hi : Integrable Mnoise (gaussV 1) := by rw [hM_eq]; exact ((hiW.add hiG).add hiH).const_mul _
    refine ⟨hi, ?_⟩
    have heq : ∫ ω, Mnoise ω ∂(gaussV 1) = (√(n j : ℝ) * Cp * √((k : ℝ) * Λ) * (δL + δR)) *
        (∫ ω : Noise (n j) (p j) k → ℝ, opn (Xof fun e => ω (Sum.inl e)) ∂(gaussV 1) +
          ∫ ω : Noise (n j) (p j) k → ℝ, gN ω ∂(gaussV 1) + ∫ ω : Noise (n j) (p j) k → ℝ, hN ω ∂(gaussV 1)) := by
      rw [hM_eq, integral_const_mul]
      congr 1
      have hiWG : Integrable (fun ω : Noise (n j) (p j) k → ℝ => opn (Xof fun e => ω (Sum.inl e)) + gN ω) (gaussV 1) :=
        hiW.add hiG
      rw [MeasureTheory.integral_add hiWG hiH, MeasureTheory.integral_add hiW hiG]
    rw [heq]
    have hsum : ∫ ω : Noise (n j) (p j) k → ℝ, opn (Xof fun e => ω (Sum.inl e)) ∂(gaussV 1) +
        ∫ ω : Noise (n j) (p j) k → ℝ, gN ω ∂(gaussV 1) + ∫ ω : Noise (n j) (p j) k → ℝ, hN ω ∂(gaussV 1) ≤
        √(n j : ℝ) * (√((32 * gm 1 + 1) * (2 + 1 / α)) + √((1 / α + 1) * k + 1) + √(k + 1)) := by
      have hW1 : √((32 * gm 1 + 1) * ((n j : ℝ) + p j)) ≤ √(n j : ℝ) * √((32 * gm 1 + 1) * (2 + 1 / α)) := by
        rw [← Real.sqrt_mul hnr.le]; apply Real.sqrt_le_sqrt; have := gm_nonneg 1; nlinarith
      have hG1 : √((p j : ℝ) * k + 1) ≤ √(n j : ℝ) * √((1 / α + 1) * k + 1) := by
        rw [← Real.sqrt_mul hnr.le]; apply Real.sqrt_le_sqrt; nlinarith [Nat.cast_nonneg (α := ℝ) k]
      have hH1 : √((n j : ℝ) * k + 1) ≤ √(n j : ℝ) * √(k + 1) := by
        rw [← Real.sqrt_mul hnr.le]; apply Real.sqrt_le_sqrt; nlinarith [Nat.cast_nonneg (α := ℝ) k]
      linarith
    calc (√(n j : ℝ) * Cp * √((k : ℝ) * Λ) * (δL + δR)) *
            (∫ ω, opn (Xof fun e => ω (Sum.inl e)) ∂(gaussV 1) + ∫ ω, gN ω ∂(gaussV 1) + ∫ ω, hN ω ∂(gaussV 1))
        ≤ (√(n j : ℝ) * Cp * √((k : ℝ) * Λ) * (δL + δR)) *
            (√(n j : ℝ) * (√((32 * gm 1 + 1) * (2 + 1 / α)) + √((1 / α + 1) * k + 1) + √(k + 1))) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = Cnoise * (√(n j : ℝ) * √(n j : ℝ)) * (δL + δR) := by dsimp [Cnoise]; ring
      _ = Cnoise * n j * (δL + δR) := by rw [Real.mul_self_sqrt hnr.le]
  have hpert_f : ∀ i, ∀ L ∈ SL' j, ∀ R ∈ SR' j i,
      |f j L R - ftilde j i (PL j L) (PR j i R)| ≤ n j * ϖ (2 * Cp * (δL + δR)) := fun i L hL R hR => by
    have hL1 := hsL_mem j (PL j L) ⟨L, hL, rfl⟩
    have hR1 := hsR_mem j i (PR j i R) ⟨R, hR, rfl⟩
    have hd1 : dLR L (PL j L) R (PR j i R) ≤ Cp * (δL + δR) := by
      have h1 := (hprojL j L hL).2
      have h2 := (hprojR j i R hR).2
      simp only [dLR]
      have h1' : √(frob (L - PL j L) (L - PL j L)) / √(n j : ℝ) ≤ Cp * δL := by rw [div_le_iff₀ hsn]; linarith
      have h2' : √(frob (R - PR j i R) (R - PR j i R)) / √(p j : ℝ) ≤ Cp * δR := by rw [div_le_iff₀ hsp]; linarith
      linarith
    have hd2 : dLR (PL j L) (sL j (PL j L)) (PR j i R) (sR j i (PR j i R)) ≤ Cp * (δL + δR) := by
      have h1 := (hprojL j (sL j (PL j L)) hL1.1).2; rw [hL1.2, frob_sub_symm] at h1
      have h2 := (hprojR j i (sR j i (PR j i R)) hR1.1).2; rw [hR1.2, frob_sub_symm] at h2
      simp only [dLR]
      have h1' : √(frob (PL j L - sL j (PL j L)) (PL j L - sL j (PL j L))) / √(n j : ℝ) ≤ Cp * δL := by
        rw [div_le_iff₀ hsn]; linarith
      have h2' : √(frob (PR j i R - sR j i (PR j i R)) (PR j i R - sR j i (PR j i R))) / √(p j : ℝ) ≤ Cp * δR := by
        rw [div_le_iff₀ hsp]; linarith
      linarith
    have hd : dLR L (sL j (PL j L)) R (sR j i (PR j i R)) ≤ 2 * Cp * (δL + δR) :=
      (dLR_triangle L (PL j L) (sL j (PL j L)) R (PR j i R) (sR j i (PR j i R))).trans (by linarith)
    exact (hf j L hL.1 (sL j (PL j L)) hL1.1.1 R hR.1 (sR j i (PR j i R)) hR1.1.1).trans
      (mul_le_mul_of_nonneg_left (hϖ.mono hd) hnr.le)
  have hSRne : (SR j).Nonempty := by
    obtain ⟨i0⟩ := ‹Nonempty ι›
    exact (hneR j i0).mono (show sliceL (SR j) (QR i0) δR ⊆ SR j from fun R hR => hR.1)
  have hSLne : (SL j).Nonempty := (hneL j).mono (show sliceL (SL j) Q δL ⊆ SL j from fun L hL => hL.1)
  obtain ⟨Mf, hMf⟩ := f_bdd_offshell hnj hpj hΛ0 hSLne hSRne (fun L hL w => (hGL j L hL w).2)
    (fun R hR w => (hGR j R hR w).2) hϖ.mono (hf j)
  have hB_Z : ∀ ω, ∃ M, ∀ L ∈ SL j, ∀ R ∈ SR j, |Zc L R ω + f j L R| ≤ M := fun ω => by
    refine ⟨(k : ℝ) * Λ * √(n j : ℝ) * √(∑ e, (ω e) ^ 2) + Mf, fun L hL R hR => ?_⟩
    have hZ0 : Zc L R 0 = 0 := by simp [Zc, Xof, trace, Matrix.mul_apply]
    have hZ := Zc_lip hnj hpj hΛ0 (fun w => (hGL j L hL w).2) (fun w => (hGR j R hR w).2) ω 0
    simp only [hZ0, sub_zero, Pi.zero_apply] at hZ
    linarith [abs_add_le (Zc L R ω) (f j L R), hMf L hL R hR]
  have hB_Psi : ∀ ω, ∃ M, ∀ L ∈ SL j, ∀ R ∈ SR j, |PsiGor L R ω + f j L R| ≤ M := fun ω => by
    refine ⟨2 * ((k : ℝ) * Λ * √(n j : ℝ)) * √(∑ e, (ω e) ^ 2) + Mf, fun L hL R hR => ?_⟩
    have hP0 : PsiGor L R 0 = 0 := by simp [PsiGor, PsiQ]
    have hP := PsiGor_lip hnj hpj hΛ0 (fun w => (hGL j L hL w).2) (fun w => (hGR j R hR w).2) ω 0
    simp only [hP0, sub_zero, Pi.zero_apply] at hP
    linarith [abs_add_le (PsiGor L R ω) (f j L R), hMf L hL R hR]
  let V1p : ι → (Noise (n j) (p j) k → ℝ) → ℝ := fun i ω => mmSet (SL' j) (SR' j i) (fun L R => Zc L R ω + f j L R)
  let V0p : ι → (Noise (n j) (p j) k → ℝ) → ℝ := fun i ω => mmSet (SL' j) (SR' j i) (fun L R => PsiGor L R ω + f j L R)
  let V1t : ι → (Noise (n j) (p j) k → ℝ) → ℝ := fun i ω => mmSet (TL j) (TR j i) (fun L R => Zc L R ω + ftilde j i L R)
  let V0t : ι → (Noise (n j) (p j) k → ℝ) → ℝ := fun i ω =>
    mmSet (TL j) (TR j i) (fun L R => PsiC Ah (Bh i) L R ω + ftilde j i L R)
  have hcmp1 : ∀ i ω, |V1p i ω - V1t i ω| ≤ Mnoise ω + n j * ϖ (2 * Cp * (δL + δR)) := fun i ω => by
    obtain ⟨M, hM⟩ := hB_Z ω
    exact abs_mmSet_image_le (PL j) (PR j i) (hneL j) (hneR j i)
      (fun L hL R hR => hM L hL.1 R hR.1)
      (fun L hL R hR => by
        have h1 := offshell_pert_Z hnj hpj hΛ0 hCp hδL hδR (fun w => (hQ w).2) (fun w => (hGR j R hR.1 w).2)
          (hprojL j L hL).1 (hprojL j L hL).2 (hprojR j i R hR).2 ω
        have h2 := hpert_f i L hL R hR
        have : Zc L R ω + f j L R - (Zc (PL j L) (PR j i R) ω + ftilde j i (PL j L) (PR j i R)) =
            (Zc L R ω - Zc (PL j L) (PR j i R) ω) + (f j L R - ftilde j i (PL j L) (PR j i R)) := by ring
        rw [this]
        linarith [abs_add_le (Zc L R ω - Zc (PL j L) (PR j i R) ω) (f j L R - ftilde j i (PL j L) (PR j i R))])
  have hcmp0 : ∀ i ω, |V0p i ω - V0t i ω| ≤ Mnoise ω + n j * ϖ (2 * Cp * (δL + δR)) := fun i ω => by
    obtain ⟨M, hM⟩ := hB_Psi ω
    exact abs_mmSet_image_le (PL j) (PR j i) (hneL j) (hneR j i)
      (fun L hL R hR => hM L hL.1 R hR.1)
      (fun L hL R hR => by
        have h1 := offshell_pert_Psi hnj hpj hlam0 hΛ0 hCp_ge hδL hδR hQpd (hQRpd i) hQ (hQR i)
          (hGL j L hL.1) (hGR j R hR.1) hL.2 hR.2 (hprojL j L hL).1 (hprojR j i R hR).1
          (hprojL j L hL).2 (hprojR j i R hR).2 ω
        have h2 := hpert_f i L hL R hR
        have : PsiGor L R ω + f j L R - (PsiC Ah (Bh i) (PL j L) (PR j i R) ω + ftilde j i (PL j L) (PR j i R)) =
            (PsiGor L R ω - PsiC Ah (Bh i) (PL j L) (PR j i R) ω) + (f j L R - ftilde j i (PL j L) (PR j i R)) := by ring
        rw [this]
        linarith [abs_add_le (PsiGor L R ω - PsiC Ah (Bh i) (PL j L) (PR j i R) ω)
          (f j L R - ftilde j i (PL j L) (PR j i R))])
  have hK1 : 0 ≤ (k : ℝ) * Λ * √(n j : ℝ) := by positivity
  have hK0 : 0 ≤ 2 * ((k : ℝ) * Λ * √(n j : ℝ)) := by positivity
  have hV1_int : Integrable (fun ω => mmSet (SL j) (SR j) (fun L R => Zc L R ω + f j L R)) (gaussV 1) :=
    integrable_of_euclid_lip hK1 (mmSet_euclid_lip hSLne hSRne hB_Z fun L hL R hR ω₁ ω₂ => by
      simpa using Zc_lip hnj hpj hΛ0 (fun w => (hGL j L hL w).2) (fun w => (hGR j R hR w).2) ω₁ ω₂)
  have hV1Q_int : Integrable (fun ω => mmSet (SL' j) (SR j) (fun L R => Zc L R ω + f j L R)) (gaussV 1) :=
    integrable_of_euclid_lip hK1 (mmSet_euclid_lip (hneL j) hSRne
      (fun ω => by obtain ⟨M, hM⟩ := hB_Z ω; exact ⟨M, fun L hL R hR => hM L hL.1 R hR⟩)
      fun L hL R hR ω₁ ω₂ => by
        simpa using Zc_lip hnj hpj hΛ0 (fun w => (hGL j L hL.1 w).2) (fun w => (hGR j R hR w).2) ω₁ ω₂)
  have hVaux_int : Integrable (fun ω => mmSet (SL' j) (SR j) (fun L R => PsiGor L R ω + f j L R)) (gaussV 1) :=
    integrable_of_euclid_lip hK0 (mmSet_euclid_lip (hneL j) hSRne
      (fun ω => by obtain ⟨M, hM⟩ := hB_Psi ω; exact ⟨M, fun L hL R hR => hM L hL.1 R hR⟩)
      fun L hL R hR ω₁ ω₂ => by
        simpa using PsiGor_lip hnj hpj hΛ0 (fun w => (hGL j L hL.1 w).2) (fun w => (hGR j R hR w).2) ω₁ ω₂)
  have hTL_quad : ∀ y ∈ TL j, ∀ w, w ⬝ᵥ (cg (n j : ℝ) y y *ᵥ w) ≤ Λ * (w ⬝ᵥ w) := fun y hy w => by
    obtain ⟨L, hL, rfl⟩ := hy
    have hcg : cg (n j : ℝ) (PL j L) (PL j L) = Q := by
      unfold cg; rw [(hprojL j L hL).1, smul_smul, inv_mul_cancel₀ hnr.ne', one_smul]
    rw [hcg]; exact (hQ w).2
  have hTR_quad : ∀ i, ∀ z ∈ TR j i, ∀ w, w ⬝ᵥ (cg (p j : ℝ) z z *ᵥ w) ≤ Λ * (w ⬝ᵥ w) := fun i z hz w => by
    obtain ⟨R, hR, rfl⟩ := hz
    have hcg : cg (p j : ℝ) (PR j i R) (PR j i R) = QR i := by
      unfold cg; rw [(hprojR j i R hR).1, smul_smul, inv_mul_cancel₀ hpr.ne', one_smul]
    rw [hcg]; exact (hQR i w).2
  have hV1t_lip : ∀ i ω₁ ω₂, |V1t i ω₁ - V1t i ω₂| ≤ (k : ℝ) * Λ * √(n j : ℝ) * √(∑ e, (ω₁ e - ω₂ e) ^ 2) := fun i =>
    mmSet_euclid_lip (hneL j |>.image _) (hneR j i |>.image _)
      (fun ω => by
        refine ⟨(k : ℝ) * Λ * √(n j : ℝ) * √(∑ e, (ω e) ^ 2) + Mf, fun y hy z hz => ?_⟩
        have hZ0 : Zc y z 0 = 0 := by simp [Zc, Xof, trace, Matrix.mul_apply]
        have hZ := Zc_lip hnj hpj hΛ0 (hTL_quad y hy) (hTR_quad i z hz) ω 0
        simp only [hZ0, sub_zero, Pi.zero_apply] at hZ
        have hft : |ftilde j i y z| ≤ Mf := hMf _ (hsL_mem j y hy).1.1 _ (hsR_mem j i z hz).1.1
        linarith [abs_add_le (Zc y z ω) (ftilde j i y z)])
      (fun y hy z hz ω₁ ω₂ => by
        simpa using Zc_lip hnj hpj hΛ0 (hTL_quad y hy) (hTR_quad i z hz) ω₁ ω₂)
  have hV0t_eq_PsiGor : ∀ i, ∀ y ∈ TL j, ∀ z ∈ TR j i, ∀ ω, PsiC Ah (Bh i) y z ω = PsiGor y z ω :=
    fun i y hy z hz ω => by
      obtain ⟨L, hL, rfl⟩ := hy
      obtain ⟨R, hR, rfl⟩ := hz
      have hcgL : cg (n j : ℝ) (PL j L) (PL j L) = Q := by
        unfold cg; rw [(hprojL j L hL).1, smul_smul, inv_mul_cancel₀ hnr.ne', one_smul]
      have hcgR : cg (p j : ℝ) (PR j i R) (PR j i R) = QR i := by
        unfold cg; rw [(hprojR j i R hR).1, smul_smul, inv_mul_cancel₀ hpr.ne', one_smul]
      simp only [PsiC, PsiGor, hcgL, hcgR, Ah, Bh]
  have hV0t_lip : ∀ i ω₁ ω₂, |V0t i ω₁ - V0t i ω₂| ≤
      2 * ((k : ℝ) * Λ * √(n j : ℝ)) * √(∑ e, (ω₁ e - ω₂ e) ^ 2) := fun i =>
    mmSet_euclid_lip (hneL j |>.image _) (hneR j i |>.image _)
      (fun ω => by
        refine ⟨2 * ((k : ℝ) * Λ * √(n j : ℝ)) * √(∑ e, (ω e) ^ 2) + Mf, fun y hy z hz => ?_⟩
        rw [hV0t_eq_PsiGor i y hy z hz ω]
        have hP0 : PsiGor y z 0 = 0 := by simp [PsiGor, PsiQ]
        have hP := PsiGor_lip hnj hpj hΛ0 (hTL_quad y hy) (hTR_quad i z hz) ω 0
        simp only [hP0, sub_zero, Pi.zero_apply] at hP
        have hft : |ftilde j i y z| ≤ Mf := hMf _ (hsL_mem j y hy).1.1 _ (hsR_mem j i z hz).1.1
        linarith [abs_add_le (PsiGor y z ω) (ftilde j i y z)])
      (fun y hy z hz ω₁ ω₂ => by
        rw [hV0t_eq_PsiGor i y hy z hz ω₁, hV0t_eq_PsiGor i y hy z hz ω₂]
        simpa using PsiGor_lip hnj hpj hΛ0 (hTL_quad y hy) (hTR_quad i z hz) ω₁ ω₂)
  have hV1t_inf_int : Integrable (fun ω => univ.inf' univ_nonempty fun i => V1t i ω) (gaussV 1) :=
    integrable_of_euclid_lip hK1 fun ω₁ ω₂ =>
      abs_inf'_sub_inf'_le univ_nonempty _ _ fun i _ => hV1t_lip i ω₁ ω₂
  have hV0t_int : ∀ i, Integrable (V0t i) (gaussV 1) := fun i => integrable_of_euclid_lip hK0 (hV0t_lip i)
  have hV0t_inf_int : Integrable (fun ω => univ.inf' univ_nonempty fun i => V0t i ω) (gaussV 1) :=
    integrable_of_euclid_lip hK0 fun ω₁ ω₂ =>
      abs_inf'_sub_inf'_le univ_nonempty _ _ fun i _ => hV0t_lip i ω₁ ω₂
  -- (1) `EV1 ≥ ∫ inf'_i V1p i`
  have hV1p_eq : ∀ ω, mmSet (SL' j) (SR j) (fun L R => Zc L R ω + f j L R) =
      univ.inf' univ_nonempty (fun i => V1p i ω) := fun ω => by
    obtain ⟨M, hM⟩ := hB_Z ω
    have hcov : SR j = ⋃ i ∈ (Finset.univ : Finset ι), SR' j i := by simpa [SR'] using hcovR j
    rw [hcov]
    exact mmSet_iUnion_right univ_nonempty (hneL j) (fun i _ => hneR j i)
      fun L hL i _ R hR => hM L hL.1 R hR.1
  have hchain1 : ∫ ω, univ.inf' univ_nonempty (fun i => V1p i ω) ∂(gaussV 1) ≤ EV1 (SL j) (SR j) (f j) := by
    simp_rw [← hV1p_eq]
    exact integral_mono hV1Q_int hV1_int fun ω => by
      obtain ⟨M, hM⟩ := hB_Z ω
      exact mmSet_mono_left (fun L hL => hL.1) (hneL j) hSRne hM
  -- (2) `∫ inf'_i V1p i ≥ ∫ inf'_i V1t i - Cnoise * n * (δL + δR) - n * ϖ (2 * Cp * (δL + δR))`
  set c2 := (n j : ℝ) * ϖ (2 * Cp * (δL + δR))
  have hchain2 : ∫ ω, univ.inf' univ_nonempty (fun i => V1t i ω) ∂(gaussV 1) -
      (Cnoise * n j * (δL + δR) + c2) ≤
      ∫ ω, univ.inf' univ_nonempty (fun i => V1p i ω) ∂(gaussV 1) := by
    have hpt : ∀ ω, univ.inf' univ_nonempty (fun i => V1t i ω) - (Mnoise ω + c2) ≤
        univ.inf' univ_nonempty (fun i => V1p i ω) := fun ω => by
      have := abs_inf'_sub_inf'_le univ_nonempty (fun i => V1p i ω) (fun i => V1t i ω) fun i _ => hcmp1 i ω
      linarith [(abs_le.1 this).1]
    have hV1p_inf_int : Integrable (fun ω => univ.inf' univ_nonempty (fun i => V1p i ω)) (gaussV 1) := by
      simpa only [← hV1p_eq] using hV1Q_int
    have hMc_int : Integrable (fun ω => Mnoise ω + c2) (gaussV 1) := hMnoise_int.1.add (integrable_const c2)
    have hint := integral_mono (hV1t_inf_int.sub hMc_int) hV1p_inf_int hpt
    have hsub_eq : ∫ ω, (univ.inf' univ_nonempty (fun i => V1t i ω) - (Mnoise ω + c2)) ∂(gaussV 1) =
        ∫ ω, univ.inf' univ_nonempty (fun i => V1t i ω) ∂(gaussV 1) - (∫ ω, Mnoise ω ∂(gaussV 1) + c2) := by
      rw [MeasureTheory.integral_sub hV1t_inf_int hMc_int,
        MeasureTheory.integral_add hMnoise_int.1 (integrable_const c2), integral_const]
      simp [probReal_univ]
    simp only [Pi.sub_apply] at hint
    linarith [hint, hsub_eq, hMnoise_int.2]
  -- (3) `∫ inf'_i V1t i ≥ inf'_i (∫ V1t i) - 3 * k * Λ * √n * √(log (2|ι|))`
  have hchain3 : univ.inf' univ_nonempty (fun i => ∫ ω, V1t i ω ∂(gaussV 1)) -
      3 * ((k : ℝ) * Λ * √(n j : ℝ)) * √(log (2 * Fintype.card ι)) ≤
      ∫ ω, univ.inf' univ_nonempty (fun i => V1t i ω) ∂(gaussV 1) :=
    expect_min_ge_noise hnj hpj hK1 V1t hV1t_lip
  -- (4) `inf'_i (∫ V1t i) ≥ inf'_i (∫ V0t i) - n * (2 * ϖ (3 * Cp * (δL + δR)) + ε / 2)`
  have hchain4 : univ.inf' univ_nonempty (fun i => ∫ ω, V0t i ω ∂(gaussV 1)) -
      n j * (2 * ϖ (3 * Cp * (δL + δR)) + ε / 2) ≤
      univ.inf' univ_nonempty (fun i => ∫ ω, V1t i ω ∂(gaussV 1)) := by
    refine Finset.le_inf' univ_nonempty _ fun i _ => ?_
    have hi3 := h3 i
    have hEV1_eq : EVc Ah (Bh i) (TL j) (TR j i) (ftilde j i) 1 = ∫ ω, V1t i ω ∂(gaussV 1) := by
      simp only [EVc, V1t]
      congr 1; ext ω; congr 1; ext L R; simp [Hc]
    have hEV0_eq : EVc Ah (Bh i) (TL j) (TR j i) (ftilde j i) 0 = ∫ ω, V0t i ω ∂(gaussV 1) := by
      simp only [EVc, V0t]
      congr 1; ext ω; congr 1; ext L R; simp [Hc]
    rw [hEV1_eq, hEV0_eq, le_div_iff₀ hnr] at hi3
    have hinf := Finset.inf'_le (f := fun i => ∫ ω, V0t i ω ∂(gaussV 1)) (Finset.mem_univ i)
    linarith
  -- (5) `inf'_i (∫ V0t i) ≥ ∫ inf'_i V0t i`
  have hchain5 : ∫ ω, univ.inf' univ_nonempty (fun i => V0t i ω) ∂(gaussV 1) ≤
      univ.inf' univ_nonempty (fun i => ∫ ω, V0t i ω ∂(gaussV 1)) :=
    Finset.le_inf' univ_nonempty _ fun i _ =>
      integral_mono hV0t_inf_int (hV0t_int i) fun ω => Finset.inf'_le (f := fun i => V0t i ω) (Finset.mem_univ i)
  -- (6) `∫ inf'_i V0t i ≥ EVaux - Cnoise * n * (δL + δR) - n * ϖ (2 * Cp * (δL + δR))`
  have hchain6 : EVaux (SL j) (SR j) (f j) Q δL - (Cnoise * n j * (δL + δR) + c2) ≤
      ∫ ω, univ.inf' univ_nonempty (fun i => V0t i ω) ∂(gaussV 1) := by
    have heq : ∀ ω, mmSet (SL' j) (SR j) (fun L R => PsiGor L R ω + f j L R) =
        univ.inf' univ_nonempty (fun i => V0p i ω) := fun ω => by
      obtain ⟨M, hM⟩ := hB_Psi ω
      have hcov : SR j = ⋃ i ∈ (Finset.univ : Finset ι), SR' j i := by simpa [SR'] using hcovR j
      rw [hcov]
      exact mmSet_iUnion_right univ_nonempty (hneL j) (fun i _ => hneR j i)
        fun L hL i _ R hR => hM L hL.1 R hR.1
    have hpt : ∀ ω, mmSet (SL' j) (SR j) (fun L R => PsiGor L R ω + f j L R) - (Mnoise ω + c2) ≤
        univ.inf' univ_nonempty (fun i => V0t i ω) := fun ω => by
      rw [heq ω]
      have := abs_inf'_sub_inf'_le univ_nonempty (fun i => V0p i ω) (fun i => V0t i ω) fun i _ => hcmp0 i ω
      linarith [(abs_le.1 this).2]
    have hMc_int : Integrable (fun ω => Mnoise ω + c2) (gaussV 1) := hMnoise_int.1.add (integrable_const c2)
    have hint := integral_mono (hVaux_int.sub hMc_int) hV0t_inf_int hpt
    have hsub_eq : ∫ ω, (mmSet (SL' j) (SR j) (fun L R => PsiGor L R ω + f j L R) - (Mnoise ω + c2)) ∂(gaussV 1) =
        EVaux (SL j) (SR j) (f j) Q δL - (∫ ω, Mnoise ω ∂(gaussV 1) + c2) := by
      rw [MeasureTheory.integral_sub hVaux_int hMc_int,
        MeasureTheory.integral_add hMnoise_int.1 (integrable_const c2), integral_const]
      simp [probReal_univ, EVaux, SL']
    simp only [Pi.sub_apply] at hint
    linarith [hint, hsub_eq, hMnoise_int.2]
  have h4' : 3 * ((k : ℝ) * Λ * √(n j : ℝ)) * √(log (2 * Fintype.card ι)) ≤ n j * (ε / 2) := by
    have := (div_le_iff₀ hsn).1 h4
    have hsq : √(n j : ℝ) * √(n j : ℝ) = n j := Real.mul_self_sqrt hnr.le
    nlinarith [mul_le_mul_of_nonneg_left this hsn.le]
  have hϖ23 : ϖ (2 * Cp * (δL + δR)) ≤ ϖ (3 * Cp * (δL + δR)) := hϖ.mono (by nlinarith)
  rw [le_div_iff₀ hnr]
  nlinarith

/-- **`thm:offshell`** (with `fact:sync` as the hypothesis `hsync`). Let the index sets be compact and
non-empty, with Gram matrices in compact subsets `𝒦_L`, `𝒦_R` of the positive definite cone, and `f` with
`|f(x) − f(x')| ≤ n ϖ(d(x,x'))`. There is `C` (depending on `k`, `α`, `𝒦_L`, `𝒦_R`) such that for every `δ > 0`,
`liminf_n (E V₁ − sup_{Q ∈ 𝒦_L} E V_aux^{Q,δ})/n ≥ −C(δ + ϖ(Cδ))`; stated uniformly over the `Q` with non-empty
slice. -/
theorem thm_offshell (hsync : SyncFact) {k : ℕ} {α : ℝ} (hα : 0 < α) {n p : ℕ → ℕ}
    (hpos : ∀ j, 0 < n j ∧ 0 < p j) (hn : Tendsto n atTop atTop)
    (hnp : Tendsto (fun j => (n j : ℝ) / p j) atTop (𝓝 α))
    {KL KR : Set (Matrix (Fin k) (Fin k) ℝ)} (hKL : IsCompact KL) (hKR : IsCompact KR)
    (hKLpd : ∀ Q ∈ KL, Q.PosDef) (hKRpd : ∀ Q ∈ KR, Q.PosDef)
    {SL : ∀ j, Set (Mat (n j) k)} {SR : ∀ j, Set (Mat (p j) k)}
    (hcL : ∀ j, IsCompact (X := Matrix (Fin (n j)) (Fin k) ℝ) (SL j))
    (hcR : ∀ j, IsCompact (X := Matrix (Fin (p j)) (Fin k) ℝ) (SR j))
    (hL0 : ∀ j, (SL j).Nonempty) (hR0 : ∀ j, (SR j).Nonempty)
    (hGL : ∀ j, ∀ L ∈ SL j, cg (n j : ℝ) L L ∈ KL) (hGR : ∀ j, ∀ R ∈ SR j, cg (p j : ℝ) R R ∈ KR)
    {ϖ : ℝ → ℝ} (hϖ : Modulus ϖ) {f : ∀ j, Mat (n j) k → Mat (p j) k → ℝ}
    (hf : ∀ j, ModCont ϖ (SL j) (SR j) (f j)) :
    ∃ C > 0, ∀ δ > 0, ∀ ε > 0, ∀ᶠ j in atTop, ∀ Q ∈ KL, (sliceL (SL j) Q δ).Nonempty →
      -(C * (δ + ϖ (C * δ))) - ε ≤ (EV1 (SL j) (SR j) (f j) - EVaux (SL j) (SR j) (f j) Q δ) / n j := by
  -- Case `k = 0`: trivial because `Zc = PsiGor = 0` and `sliceL = SL`
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · refine ⟨1, one_pos, fun δ hδ ε hε => Filter.Eventually.of_forall fun j Q hQ hne => ?_⟩
    have hsl : sliceL (SL j) Q δ = SL j := by
      ext L; simp only [sliceL, Set.mem_ofPred_eq, and_iff_left_iff_imp]
      intro _ w; simp [dotProduct]
    have hZ : ∀ (L : Mat (n j) 0) (R : Mat (p j) 0) (ω : Noise (n j) (p j) 0 → ℝ), Zc L R ω = 0 :=
      fun L R ω => by simp [Zc, trace]
    have hP : ∀ (L : Mat (n j) 0) (R : Mat (p j) 0) (ω : Noise (n j) (p j) 0 → ℝ), PsiGor L R ω = 0 :=
      fun L R ω => by simp [PsiGor, PsiQ]
    have heq : EV1 (SL j) (SR j) (f j) = EVaux (SL j) (SR j) (f j) Q δ := by
      simp only [EV1, EVaux, hsl, hZ, hP]
    rw [heq, sub_self, zero_div]
    linarith [hϖ.nonneg (1 * δ)]
  -- Case `0 < k`
  have hKLne : KL.Nonempty := by obtain ⟨L, hL⟩ := hL0 0; exact ⟨cg (n 0 : ℝ) L L, hGL 0 L hL⟩
  have hKRne : KR.Nonempty := by obtain ⟨R, hR⟩ := hR0 0; exact ⟨cg (p 0 : ℝ) R R, hGR 0 R hR⟩
  obtain ⟨lamL, hlamL, ΛL, hΛL, hKLb⟩ := compact_posDef_bounds hk hKL hKLne hKLpd
  obtain ⟨lamR, hlamR, ΛR, hΛR, hKRb⟩ := compact_posDef_bounds hk hKR hKRne hKRpd
  set lam0 := min lamL lamR
  set Λ := max ΛL ΛR
  have hlam0 : 0 < lam0 := lt_min hlamL hlamR
  have hΛ : 1 ≤ Λ := hΛL.trans (le_max_left _ _)
  have hww0 : ∀ w : Fin k → ℝ, 0 ≤ w ⬝ᵥ w := fun w => Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  have hKLb' : ∀ Q ∈ KL, ∀ w, lam0 * (w ⬝ᵥ w) ≤ w ⬝ᵥ (Q *ᵥ w) ∧ w ⬝ᵥ (Q *ᵥ w) ≤ Λ * (w ⬝ᵥ w) := fun Q hQ w =>
    ⟨(mul_le_mul_of_nonneg_right (min_le_left _ _) (hww0 w)).trans (hKLb Q hQ w).1,
     (hKLb Q hQ w).2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (hww0 w))⟩
  have hKRb' : ∀ Q ∈ KR, ∀ w, lam0 * (w ⬝ᵥ w) ≤ w ⬝ᵥ (Q *ᵥ w) ∧ w ⬝ᵥ (Q *ᵥ w) ≤ Λ * (w ⬝ᵥ w) := fun Q hQ w =>
    ⟨(mul_le_mul_of_nonneg_right (min_le_right _ _) (hww0 w)).trans (hKRb Q hQ w).1,
     (hKRb Q hQ w).2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (hww0 w))⟩
  obtain ⟨Cproj, hproj0⟩ := proj_shell (k := k) (Λ := Λ) hlam0
  set Cp := max Cproj ((k : ℝ) / (2 * √lam0))
  have hCp_ge : (k : ℝ) / (2 * √lam0) ≤ Cp := le_max_right _ _
  have hCp_pos : 0 < Cp := lt_of_lt_of_le (by positivity) hCp_ge
  have hproj : ∀ (m : ℕ), 0 < m → ∀ (L : Mat m k) (Q : Matrix (Fin k) (Fin k) ℝ) (δ : ℝ),
      Q.PosDef → (∀ w, lam0 * (w ⬝ᵥ w) ≤ w ⬝ᵥ (Q *ᵥ w)) →
      (∀ w, lam0 * (w ⬝ᵥ w) ≤ w ⬝ᵥ (cg (m : ℝ) L L *ᵥ w)) → (∀ w, w ⬝ᵥ (cg (m : ℝ) L L *ᵥ w) ≤ Λ * (w ⬝ᵥ w)) →
      (∀ w, |w ⬝ᵥ ((cg (m : ℝ) L L - Q) *ᵥ w)| ≤ δ * (w ⬝ᵥ w)) →
      OnShell (m : ℝ) Q (L * (CFC.sqrt (cg (m : ℝ) L L))⁻¹ * CFC.sqrt Q) ∧
        √(frob (L - L * (CFC.sqrt (cg (m : ℝ) L L))⁻¹ * CFC.sqrt Q)
          (L - L * (CFC.sqrt (cg (m : ℝ) L L))⁻¹ * CFC.sqrt Q)) ≤ Cp * δ * √(m : ℝ) := by
    intro m hm L Q δ hQ hQl hGl hGu hd
    have hδ0 : 0 ≤ δ := by
      have := hd (Pi.single ⟨0, hk⟩ 1)
      simp only [dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq', Finset.mem_univ, ite_true] at this
      linarith [abs_nonneg (((cg (m : ℝ) L L - Q) *ᵥ Pi.single ⟨0, hk⟩ 1) ⟨0, hk⟩)]
    obtain ⟨h1, h2⟩ := hproj0 m hm L Q δ hQ hQl hGl hGu hd
    refine ⟨h1, h2.trans ?_⟩
    have : Cproj ≤ Cp := le_max_left _ _
    gcongr
  set Cnoise := Cp * √((k : ℝ) * Λ) *
    (√((32 * gm 1 + 1) * (2 + 1 / α)) + √((1 / α + 1) * k + 1) + √(k + 1))
  set C := max (max (6 * Cnoise) 4) (max (9 * Cp) 1)
  have hC1 : 1 ≤ C := le_max_of_le_right (le_max_right _ _)
  refine ⟨C, by linarith, fun δ hδ ε hε => ?_⟩
  -- Finite `δ`-nets of `KL` and `KR`
  obtain ⟨FL, hFLsub, hFLcov⟩ := compact_net_loewner hk hKL hδ
  obtain ⟨FR, hFRsub, hFRcov⟩ := compact_net_loewner hk hKR hδ
  -- By contradiction: if the bound fails frequently, extract a subsequence with constant `(Qm, J)`
  by_contra hnot
  rw [Filter.not_eventually] at hnot
  -- For each bad `j`, pick `Qm ∈ FL` and `J ⊆ FR`
  have hfreq : ∃ᶠ j in atTop, ∃ pJ : Matrix (Fin k) (Fin k) ℝ × Finset (Matrix (Fin k) (Fin k) ℝ),
      pJ ∈ FL ×ˢ FR.powerset ∧ (sliceL (SL j) pJ.1 (2 * δ)).Nonempty ∧ pJ.2.Nonempty ∧
      (∀ Q' ∈ pJ.2, (sliceL (SR j) Q' δ).Nonempty) ∧
      (SR j = ⋃ Q' ∈ pJ.2, sliceL (SR j) Q' δ) ∧
      ¬ (-(C * (δ + ϖ (C * δ))) - ε ≤ (EV1 (SL j) (SR j) (f j) - EVaux (SL j) (SR j) (f j) pJ.1 (2 * δ)) / n j) := by
    refine hnot.mono fun j hj => ?_
    push Not at hj
    obtain ⟨Q, hQKL, hneQ, hlt⟩ := hj
    obtain ⟨Qm, hQmFL, hQQm⟩ := hFLcov Q hQKL
    have hsub : sliceL (SL j) Q δ ⊆ sliceL (SL j) Qm (2 * δ) := fun L hL =>
      ⟨hL.1, fun w => by
        have h1 := hL.2 w
        have h2 := hQQm w
        have e : w ⬝ᵥ ((cg (n j : ℝ) L L - Qm) *ᵥ w) =
            w ⬝ᵥ ((cg (n j : ℝ) L L - Q) *ᵥ w) + w ⬝ᵥ ((Q - Qm) *ᵥ w) := by
          simp only [sub_mulVec, dotProduct_sub]; ring
        rw [e]
        linarith [abs_add_le (w ⬝ᵥ ((cg (n j : ℝ) L L - Q) *ᵥ w)) (w ⬝ᵥ ((Q - Qm) *ᵥ w))]⟩
    have hneQm : (sliceL (SL j) Qm (2 * δ)).Nonempty := hneQ.mono hsub
    -- Monotonicity of `EVaux`: `EVaux Q δ ≤ EVaux Qm (2δ)`
    have hEVaux_le : EVaux (SL j) (SR j) (f j) Q δ ≤ EVaux (SL j) (SR j) (f j) Qm (2 * δ) := by
      have hnj := (hpos j).1
      have hpj := (hpos j).2
      have hΛ0 : 0 ≤ Λ := by linarith
      obtain ⟨Mf, hMf⟩ := f_bdd_offshell hnj hpj hΛ0 (hL0 j) (hR0 j)
        (fun L hL w => (hKLb' _ (hGL j L hL) w).2) (fun R hR w => (hKRb' _ (hGR j R hR) w).2) hϖ.mono (hf j)
      have hB : ∀ ω, ∃ M, ∀ L ∈ SL j, ∀ R ∈ SR j, |PsiGor L R ω + f j L R| ≤ M := fun ω => by
        refine ⟨2 * ((k : ℝ) * Λ * √(n j : ℝ)) * √(∑ e, (ω e) ^ 2) + Mf, fun L hL R hR => ?_⟩
        have hP0 : PsiGor L R 0 = 0 := by simp [PsiGor, PsiQ]
        have hP := PsiGor_lip hnj hpj hΛ0 (fun w => (hKLb' _ (hGL j L hL) w).2)
          (fun w => (hKRb' _ (hGR j R hR) w).2) ω 0
        simp only [hP0, sub_zero, Pi.zero_apply] at hP
        linarith [abs_add_le (PsiGor L R ω) (f j L R), hMf L hL R hR]
      have hK0 : 0 ≤ 2 * ((k : ℝ) * Λ * √(n j : ℝ)) := by positivity
      have hi1 : Integrable (fun ω => mmSet (sliceL (SL j) Q δ) (SR j) (fun L R => PsiGor L R ω + f j L R)) (gaussV 1) :=
        integrable_of_euclid_lip hK0 (mmSet_euclid_lip hneQ (hR0 j)
          (fun ω => by obtain ⟨M, hM⟩ := hB ω; exact ⟨M, fun L hL R hR => hM L hL.1 R hR⟩)
          (fun L hL R hR ω₁ ω₂ => by
            simpa using PsiGor_lip hnj hpj hΛ0 (fun w => (hKLb' _ (hGL j L hL.1) w).2)
              (fun w => (hKRb' _ (hGR j R hR) w).2) ω₁ ω₂))
      have hi2 : Integrable (fun ω => mmSet (sliceL (SL j) Qm (2 * δ)) (SR j) (fun L R => PsiGor L R ω + f j L R)) (gaussV 1) :=
        integrable_of_euclid_lip hK0 (mmSet_euclid_lip hneQm (hR0 j)
          (fun ω => by obtain ⟨M, hM⟩ := hB ω; exact ⟨M, fun L hL R hR => hM L hL.1 R hR⟩)
          (fun L hL R hR ω₁ ω₂ => by
            simpa using PsiGor_lip hnj hpj hΛ0 (fun w => (hKLb' _ (hGL j L hL.1) w).2)
              (fun w => (hKRb' _ (hGR j R hR) w).2) ω₁ ω₂))
      exact integral_mono hi1 hi2 fun ω => by
        obtain ⟨M, hM⟩ := hB ω
        exact mmSet_mono_left hsub hneQ (hR0 j) fun L hL R hR => hM L hL.1 R hR
    classical
    let J : Finset (Matrix (Fin k) (Fin k) ℝ) := FR.filter fun Q' => (sliceL (SR j) Q' δ).Nonempty
    have hcov : SR j = ⋃ Q' ∈ J, sliceL (SR j) Q' δ := by
      ext R; simp only [Set.mem_iUnion, exists_prop, J, Finset.mem_filter]
      constructor
      · intro hR
        obtain ⟨Q', hQ'FR, hRQ'⟩ := hFRcov (cg (p j : ℝ) R R) (hGR j R hR)
        exact ⟨Q', ⟨hQ'FR, ⟨R, hR, hRQ'⟩⟩, ⟨hR, hRQ'⟩⟩
      · rintro ⟨_, _, hR, _⟩; exact hR
    have hJne : J.Nonempty := by
      obtain ⟨R, hR⟩ := hR0 j
      obtain ⟨Q', hQ'FR, hRQ'⟩ := hFRcov (cg (p j : ℝ) R R) (hGR j R hR)
      exact ⟨Q', Finset.mem_filter.2 ⟨hQ'FR, ⟨R, hR, hRQ'⟩⟩⟩
    have hnr : (0 : ℝ) < n j := Nat.cast_pos.2 (hpos j).1
    refine ⟨(Qm, J), Finset.mem_product.2 ⟨hQmFL, Finset.mem_powerset.2 (Finset.filter_subset _ _)⟩,
      hneQm, hJne, fun Q' hQ' => (Finset.mem_filter.1 hQ').2, hcov, ?_⟩
    have hdiv : (EV1 (SL j) (SR j) (f j) - EVaux (SL j) (SR j) (f j) Qm (2 * δ)) / n j ≤
        (EV1 (SL j) (SR j) (f j) - EVaux (SL j) (SR j) (f j) Q δ) / n j :=
      div_le_div_of_nonneg_right (by linarith) hnr.le
    linarith
  -- Pigeonhole over the finite set `FL ×ˢ FR.powerset`
  have hpig : ∃ pJ ∈ FL ×ˢ FR.powerset, ∃ᶠ j in atTop,
      (sliceL (SL j) pJ.1 (2 * δ)).Nonempty ∧ pJ.2.Nonempty ∧
      (∀ Q' ∈ pJ.2, (sliceL (SR j) Q' δ).Nonempty) ∧
      (SR j = ⋃ Q' ∈ pJ.2, sliceL (SR j) Q' δ) ∧
      ¬ (-(C * (δ + ϖ (C * δ))) - ε ≤ (EV1 (SL j) (SR j) (f j) - EVaux (SL j) (SR j) (f j) pJ.1 (2 * δ)) / n j) := by
    by_contra hall
    push Not at hall
    have hev : ∀ᶠ j in atTop, ∀ pJ : ↥(FL ×ˢ FR.powerset),
        ¬ ((sliceL (SL j) pJ.1.1 (2 * δ)).Nonempty ∧ pJ.1.2.Nonempty ∧
          (∀ Q' ∈ pJ.1.2, (sliceL (SR j) Q' δ).Nonempty) ∧
          (SR j = ⋃ Q' ∈ pJ.1.2, sliceL (SR j) Q' δ) ∧
          ¬ (-(C * (δ + ϖ (C * δ))) - ε ≤
            (EV1 (SL j) (SR j) (f j) - EVaux (SL j) (SR j) (f j) pJ.1.1 (2 * δ)) / n j)) :=
      Filter.eventually_all.2 fun pJ =>
        (hall pJ.1 pJ.2).mono fun j hj ⟨h1, h2, h3, h4, h5⟩ => h5 (hj h1 h2 h3 h4)
    exact (Filter.frequently_iff.1 hfreq hev).elim fun j ⟨h1, ⟨pJ, hpJ, h2⟩⟩ => h1 ⟨pJ, hpJ⟩ h2
  obtain ⟨⟨Qm, J⟩, hmem, hfreq_sub⟩ := hpig
  obtain ⟨hQmFL, hJsub⟩ := Finset.mem_product.1 hmem
  have hQmKL : Qm ∈ KL := hFLsub hQmFL
  have hJsubFR : J ⊆ FR := Finset.mem_powerset.1 hJsub
  -- Extract a strictly increasing subsequence `φ : ℕ → ℕ`
  obtain ⟨φ, hφ_mono, hφ_prop⟩ := Filter.extraction_of_frequently_atTop hfreq_sub
  have hJne : J.Nonempty := (hφ_prop 0).2.1
  have : Nonempty {Q' // Q' ∈ J} := ⟨⟨hJne.choose, hJne.choose_spec⟩⟩
  have hfixed := offshell_fixed_Q hsync hk hα hlam0 hΛ hCp_ge hproj
    (fun r => hpos (φ r)) (hn.comp hφ_mono.tendsto_atTop) (hnp.comp hφ_mono.tendsto_atTop)
    (fun r => hcL (φ r)) (fun r => hcR (φ r))
    (fun r L hL w => hKLb' _ (hGL (φ r) L hL) w) (fun r R hR w => hKRb' _ (hGR (φ r) R hR) w)
    hϖ (fun r => hf (φ r)) (hKLpd Qm hQmKL) (hKLb' Qm hQmKL)
    (by positivity : 0 < 2 * δ) hδ (fun r => (hφ_prop r).1)
    (ι := {Q' // Q' ∈ J}) (fun i => i.1) (fun i => hKRpd i.1 (hFRsub (hJsubFR i.2)))
    (fun i w => hKRb' i.1 (hFRsub (hJsubFR i.2)) w)
    (fun r i => (hφ_prop r).2.2.1 i.1 i.2)
    (fun r => by
      conv_lhs => rw [(hφ_prop r).2.2.2.1]
      ext R; simp)
    ε hε
  obtain ⟨r, hr⟩ := hfixed.exists
  have hbad_r := (hφ_prop r).2.2.2.2
  have hC_noise : 2 * Cnoise * (2 * δ + δ) ≤ C * δ := by
    have : 6 * Cnoise ≤ C := le_max_of_le_left (le_max_left _ _)
    nlinarith
  have hC_w : 4 * ϖ (3 * Cp * (2 * δ + δ)) ≤ C * ϖ (C * δ) := by
    have h4 : (4 : ℝ) ≤ C := le_max_of_le_left (le_max_right _ _)
    have h9 : 9 * Cp ≤ C := le_max_of_le_right (le_max_left _ _)
    have hm : ϖ (3 * Cp * (2 * δ + δ)) ≤ ϖ (C * δ) := hϖ.mono (by nlinarith)
    have hw0 : 0 ≤ ϖ (C * δ) := hϖ.nonneg _
    nlinarith [hϖ.nonneg (3 * Cp * (2 * δ + δ))]
  exact hbad_r (by linarith)

end OffShellProof

end FrozenCGMT.Static

end
