/-
Paper II, `sec:offshell`: `thm:offshell` (the off-shell asymptotic Gordon inequality), the steps of its proof, and
the remark `lem:offshell` (an exact off-shell identity).

**Status: partly proved.** Proved: `lem:offshell` and Step 2 of `thm:offshell` (`sqrt_sub_le`, `proj_shell`).
Stubs (`sorry`): `expect_min_ge`, `thm_offshell`. See the README, section "Paper II".
Proved pieces of `lem:offshell`: `frob_factor_swap`, `offshell_D_eq`, `gordon_bracket_nonneg` (`Static/Shell`).

**Conventions.**
* The Gordon process `Ψ_Gor(L,R) = √(n/p) tr(gᵀRΓ_L^{1/2}) + tr(hᵀLΓ_R^{1/2})` uses Mathlib's `CFC.sqrt` for the
  symmetric square root (`PsiGor`).
* The inner slice `I_L^{Q,δ} = {L : ‖Γ_L(L) − Q‖ ≤ δ}` is written with the Loewner form of the operator norm,
  `|wᵀ(Γ_L − Q)w| ≤ δ‖w‖²` (`sliceL`), as elsewhere in `Static/`.
* `max_∅ = −∞`: the theorem is stated for the `Q` whose slice is non-empty (for the others there is nothing to prove),
  uniformly in `Q ∈ 𝒦_L`; this implies the paper's `liminf` with `sup_Q`.
-/
import FrozenCGMT.Static.MGordon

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

/-- **Stub. `thm:offshell`, Step 4** (the outer union): for `K`-Lipschitz functions `F_j` of a standard Gaussian
vector, `j` in a finite set, `E min_j F_j ≥ min_j E F_j − cK√(log(2|J|))` with a universal constant `c`. -/
theorem expect_min_ge :
    ∃ c > 0, ∀ {J : Type} [Fintype J] [Nonempty J] {N : ℕ} {K : NNReal} (F : J → (Fin (N + 1) → ℝ) → ℝ),
      (∀ j, LipschitzWith K (F j)) →
      univ.inf' univ_nonempty (fun j => ∫ g, F j g ∂(gaussPi (N + 1))) - c * K * √(log (2 * Fintype.card J)) ≤
        ∫ g, univ.inf' univ_nonempty (fun j => F j g) ∂(gaussPi (N + 1)) := by
  sorry

/-- **Stub. `thm:offshell`** (with `fact:sync` as the hypothesis `hsync`). Let the index sets be compact and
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
  sorry

end FrozenCGMT.Static

end
