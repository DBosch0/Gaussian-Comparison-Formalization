/-
Paper II, the linear algebra on Gram shells.

* `frob`, `symPart`, `skewPart`, `cg` (cross-Gram `Γ^{xy} = c⁻¹ LᵀL'`), `OnShell` (`LᵀL = c Q`), the bracket
  `Π = ⟨Γ_L¹² − Q_L, Γ_R¹² − Q_R⟩_F` and its two parts `Π_sym`, `Π_skew`.
* `lem:cov`, the algebra of `eq:D`: `covD_eq`.
* `lem:mcs`: `mcs_sym`, `mcs_skew`, `bracket_split`, `piSym_eq`, `piSym_nonneg`, `piSym_le`, `piSkew_sq_le`,
  `abs_piSkew_le`, `piSkew_unique`, `bracket_unique`.
* `thm:rsb` (b): `piSkew_of_symm`, `symm_of_orth_cols`.
* `cor:rsb-gap`: `abs_bracket_le`, `frob_sub_le_shell` (`d_L ≤ 2 (tr Q_L)^{1/2}`).
* `rem:rsb` (a): `kernel_zero_of_psd`, `skewKernel_symm`, `skewKernel_diag`.
* `rem:rsb-mult` (d) and `lem:offshell` (the remark of `sec:offshell`): `gordon_bracket_nonneg`,
  `frob_factor_swap`, `offshell_D_eq`.
-/
import Mathlib

open Matrix Finset

set_option linter.unusedSectionVars false

noncomputable section

namespace FrozenCGMT.Static

section Frob

variable {m l : Type*} [Fintype m] [Fintype l]

/-- Frobenius inner product `⟨A, B⟩_F = Σ_{ia} A_ia B_ia`. -/
def frob (A B : Matrix m l ℝ) : ℝ := ∑ i, ∑ a, A i a * B i a

lemma frob_comm (A B : Matrix m l ℝ) : frob A B = frob B A := by
  simp only [frob, mul_comm]

lemma frob_add_left (A B C : Matrix m l ℝ) : frob (A + B) C = frob A C + frob B C := by
  simp only [frob, Matrix.add_apply, add_mul, sum_add_distrib]

lemma frob_add_right (A B C : Matrix m l ℝ) : frob A (B + C) = frob A B + frob A C := by
  simp only [frob, Matrix.add_apply, mul_add, sum_add_distrib]

lemma frob_sub_left (A B C : Matrix m l ℝ) : frob (A - B) C = frob A C - frob B C := by
  simp only [frob, Matrix.sub_apply, sub_mul, sum_sub_distrib]

lemma frob_sub_right (A B C : Matrix m l ℝ) : frob A (B - C) = frob A B - frob A C := by
  simp only [frob, Matrix.sub_apply, mul_sub, sum_sub_distrib]

lemma frob_smul_left (c : ℝ) (A B : Matrix m l ℝ) : frob (c • A) B = c * frob A B := by
  simp only [frob, Matrix.smul_apply, smul_eq_mul, mul_sum, mul_assoc]

lemma frob_smul_right (c : ℝ) (A B : Matrix m l ℝ) : frob A (c • B) = c * frob A B := by
  rw [frob_comm, frob_smul_left, frob_comm]

lemma frob_neg_left (A B : Matrix m l ℝ) : frob (-A) B = -frob A B := by
  simp only [frob, Matrix.neg_apply, neg_mul, sum_neg_distrib]

lemma frob_self_nonneg (A : Matrix m l ℝ) : 0 ≤ frob A A :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => mul_self_nonneg _

lemma frob_eq_trace (A B : Matrix m l ℝ) : frob A B = trace (Aᵀ * B) := by
  simp only [frob, trace, diag_apply, Matrix.mul_apply, transpose_apply]
  exact sum_comm

lemma frob_transpose (A B : Matrix m l ℝ) : frob Aᵀ Bᵀ = frob A B := by
  simp only [frob, transpose_apply]
  exact sum_comm

lemma frob_eq_sum_prod (A B : Matrix m l ℝ) : frob A B = ∑ e : m × l, A e.1 e.2 * B e.1 e.2 :=
  (Fintype.sum_prod_type' (fun i a => A i a * B i a)).symm

/-- Cauchy–Schwarz for the Frobenius inner product. -/
lemma frob_sq_le (A B : Matrix m l ℝ) : frob A B ^ 2 ≤ frob A A * frob B B := by
  have h := sum_mul_sq_le_sq_mul_sq univ (fun e : m × l => A e.1 e.2) (fun e => B e.1 e.2)
  simp only [sq] at h ⊢
  rw [frob_eq_sum_prod, frob_eq_sum_prod A A, frob_eq_sum_prod B B]
  exact h

lemma abs_frob_le (A B : Matrix m l ℝ) : |frob A B| ≤ √(frob A A) * √(frob B B) := by
  rw [← Real.sqrt_mul (frob_self_nonneg A)]
  exact Real.abs_le_sqrt (frob_sq_le A B)

/-- `‖A Bᵀ‖_F² ≤ ‖A‖_F² ‖B‖_F²`. -/
lemma frob_mul_transpose_le {n : Type*} [Fintype n] (A : Matrix m l ℝ) (B : Matrix n l ℝ) :
    frob (A * Bᵀ) (A * Bᵀ) ≤ frob A A * frob B B := by
  have key : ∀ i j, (A * Bᵀ) i j * (A * Bᵀ) i j ≤ (∑ a, A i a * A i a) * ∑ a, B j a * B j a := by
    intro i j
    have := sum_mul_sq_le_sq_mul_sq univ (fun a => A i a) (fun a => B j a)
    simp only [Matrix.mul_apply, transpose_apply, sq] at this ⊢
    exact this
  calc frob (A * Bᵀ) (A * Bᵀ) ≤ ∑ i, ∑ j, (∑ a, A i a * A i a) * ∑ a, B j a * B j a :=
        sum_le_sum fun i _ => sum_le_sum fun j _ => key i j
    _ = frob A A * frob B B := by simp only [frob, sum_mul_sum]

end Frob

section SymSkew

variable {k : Type*} [Fintype k]

/-- `sym A = ½(A + Aᵀ)`. -/
def symPart (A : Matrix k k ℝ) : Matrix k k ℝ := (1 / 2 : ℝ) • (A + Aᵀ)

/-- `skew A = ½(A − Aᵀ)`. -/
def skewPart (A : Matrix k k ℝ) : Matrix k k ℝ := (1 / 2 : ℝ) • (A - Aᵀ)

lemma symPart_add_skewPart (A : Matrix k k ℝ) : symPart A + skewPart A = A := by
  ext a b; simp only [symPart, skewPart, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]; ring

lemma symPart_transpose (A : Matrix k k ℝ) : (symPart A)ᵀ = symPart A := by
  ext a b; simp only [symPart, transpose_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]; ring

lemma skewPart_transpose (A : Matrix k k ℝ) : skewPart Aᵀ = -skewPart A := by
  ext a b; simp only [skewPart, transpose_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.neg_apply, smul_eq_mul]; ring

lemma skewPart_smul (c : ℝ) (A : Matrix k k ℝ) : skewPart (c • A) = c • skewPart A := by
  ext a b; simp only [skewPart, transpose_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]; ring

lemma skewPart_eq_zero_of_symm {A : Matrix k k ℝ} (h : Aᵀ = A) : skewPart A = 0 := by
  rw [skewPart, h, sub_self, smul_zero]

/-- A symmetric and a skew matrix are Frobenius-orthogonal: `⟨S, skew B⟩_F = 0` for `Sᵀ = S`. -/
lemma frob_skew_of_symm {S : Matrix k k ℝ} (hS : Sᵀ = S) (B : Matrix k k ℝ) : frob S (skewPart B) = 0 := by
  have hSab : ∀ a b, S b a = S a b := fun a b => by
    rw [← transpose_apply S a b, hS]
  have h : ∑ a, ∑ b, S a b * B b a = ∑ a, ∑ b, S a b * B a b := by
    rw [sum_comm]
    exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by rw [hSab]
  have e : ∀ a b, S a b * ((1 / 2 : ℝ) * (B a b - B b a)) =
      (1 / 2) * (S a b * B a b) - (1 / 2) * (S a b * B b a) := fun _ _ => by ring
  simp only [frob, skewPart, Matrix.smul_apply, Matrix.sub_apply, transpose_apply, smul_eq_mul, e, sum_sub_distrib,
    ← mul_sum, h, sub_self]

/-- `‖skew A‖_F ≤ ‖A‖_F`. -/
lemma frob_skewPart_le (A : Matrix k k ℝ) : frob (skewPart A) (skewPart A) ≤ frob A A := by
  have hsw : ∑ a, ∑ b, A b a * A b a = ∑ a, ∑ b, A a b * A a b := sum_comm
  calc frob (skewPart A) (skewPart A)
      ≤ ∑ a, ∑ b, ((1 / 2) * (A a b * A a b) + (1 / 2) * (A b a * A b a)) := by
        refine sum_le_sum fun a _ => sum_le_sum fun b _ => ?_
        simp only [skewPart, Matrix.smul_apply, Matrix.sub_apply, transpose_apply, smul_eq_mul]
        nlinarith [sq_nonneg (A a b + A b a)]
    _ = frob A A := by
        simp only [sum_add_distrib, ← mul_sum, hsw, frob]; ring

end SymSkew

section Shell

variable {ι κ k : Type*} [Fintype ι] [Fintype κ] [Fintype k]

/-- The cross-Gram matrix `Γ^{xy} = c⁻¹ LᵀL'` (`c = n` for `L`, `c = p` for `R`). -/
def cg {m : Type*} [Fintype m] (c : ℝ) (L L' : Matrix m k ℝ) : Matrix k k ℝ := c⁻¹ • (Lᵀ * L')

/-- The Gram shell `𝕊(Q) = {L : LᵀL = c Q}`. -/
def OnShell {m : Type*} [Fintype m] (c : ℝ) (Q : Matrix k k ℝ) (L : Matrix m k ℝ) : Prop := Lᵀ * L = c • Q

/-- The bracket `Π = ⟨Γ_L¹² − Q_L, Γ_R¹² − Q_R⟩_F` of two points `(L¹, R¹)`, `(L², R²)`. -/
def bracket (n p : ℝ) (QL QR : Matrix k k ℝ) (L1 L2 : Matrix ι k ℝ) (R1 R2 : Matrix κ k ℝ) : ℝ :=
  frob (cg n L1 L2 - QL) (cg p R1 R2 - QR)

/-- `Π_sym = ⟨sym Γ_L¹² − Q_L, sym Γ_R¹² − Q_R⟩_F`. -/
def piSym (n p : ℝ) (QL QR : Matrix k k ℝ) (L1 L2 : Matrix ι k ℝ) (R1 R2 : Matrix κ k ℝ) : ℝ :=
  frob (symPart (cg n L1 L2) - QL) (symPart (cg p R1 R2) - QR)

/-- `Π_skew = ⟨skew Γ_L¹², skew Γ_R¹²⟩_F`. -/
def piSkew (n p : ℝ) (L1 L2 : Matrix ι k ℝ) (R1 R2 : Matrix κ k ℝ) : ℝ :=
  frob (skewPart (cg n L1 L2)) (skewPart (cg p R1 R2))

/-- **`lem:cov`, `eq:D`**: `n⟨Γ_L, Γ_R⟩ − (n⟨Q_L, Γ_R⟩ + n⟨Γ_L, Q_R⟩) = n⟨Γ_L − Q_L, Γ_R − Q_R⟩ − n⟨Q_L, Q_R⟩`. -/
theorem covD_eq (n : ℝ) (GaL GaR QL QR : Matrix k k ℝ) :
    n * frob GaL GaR - (n * frob QL GaR + n * frob GaL QR) = n * frob (GaL - QL) (GaR - QR) - n * frob QL QR := by
  rw [frob_sub_left, frob_sub_right, frob_sub_right]; ring

lemma gram_entry {m : Type*} [Fintype m] (L L' : Matrix m k ℝ) (a b : k) :
    (Lᵀ * L' : Matrix k k ℝ) a b = ∑ i, L i a * L' i b := by
  simp [Matrix.mul_apply]

/-- `Γ^{xx} = Q` on the shell. -/
lemma cg_self_of_shell {m : Type*} [Fintype m] {c : ℝ} (hc : c ≠ 0) {Q : Matrix k k ℝ} {L : Matrix m k ℝ}
    (h : OnShell c Q L) : cg c L L = Q := by
  rw [cg, h, smul_smul, inv_mul_cancel₀ hc, one_smul]

/-- **`prop:rsb`, Step 5**: pairs sharing the outer replica have `Π = 0` (`Γ_R^{xy} = R^ᵀR/p = Q_R`). -/
theorem bracket_shared_R (n : ℝ) {p : ℝ} (hp : p ≠ 0) (QL : Matrix k k ℝ) {QR : Matrix k k ℝ}
    (L1 L2 : Matrix ι k ℝ) {R : Matrix κ k ℝ} (hR : OnShell p QR R) : bracket n p QL QR L1 L2 R R = 0 := by
  rw [bracket, cg_self_of_shell hp hR, sub_self, frob]
  simp

/-- **`lem:mcs`, symmetric part**: on the shell, `Q − sym Γ¹² = Δᵀ Δ/(2c)` with `Δ = L¹ − L²`. -/
theorem mcs_sym {m : Type*} [Fintype m] {c : ℝ} (hc : c ≠ 0) {Q : Matrix k k ℝ} {L1 L2 : Matrix m k ℝ}
    (h1 : OnShell c Q L1) (h2 : OnShell c Q L2) :
    Q - symPart (cg c L1 L2) = (2 * c)⁻¹ • ((L1 - L2)ᵀ * (L1 - L2)) := by
  ext a b
  have e1 := congrFun (congrFun h1 a) b
  have e2 := congrFun (congrFun h2 a) b
  simp only [OnShell, gram_entry, Matrix.smul_apply, smul_eq_mul] at e1 e2
  have hexp : ∑ i, (L1 i a - L2 i a) * (L1 i b - L2 i b) = (∑ i, L1 i a * L1 i b) + (∑ i, L2 i a * L2 i b)
      - (∑ i, L1 i a * L2 i b) - ∑ i, L1 i b * L2 i a := by
    rw [← sum_add_distrib, ← sum_sub_distrib, ← sum_sub_distrib]
    exact sum_congr rfl fun i _ => by ring
  simp only [symPart, cg, Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, transpose_apply, gram_entry, smul_eq_mul]
  rw [hexp, e1, e2]
  have : ∑ i, L1 i b * L2 i a = ∑ i, L2 i a * L1 i b := sum_congr rfl fun i _ => mul_comm _ _
  rw [this]
  field_simp
  ring

/-- **`lem:mcs`, skew part**: `skew Γ¹² = (ΔᵀL¹ − L¹ᵀΔ)/(2c)`. -/
theorem mcs_skew {m : Type*} [Fintype m] (c : ℝ) (L1 L2 : Matrix m k ℝ) :
    skewPart (cg c L1 L2) = (2 * c)⁻¹ • ((L1 - L2)ᵀ * L1 - L1ᵀ * (L1 - L2)) := by
  ext a b
  simp only [skewPart, cg, Matrix.sub_apply, Matrix.smul_apply, transpose_apply, gram_entry, smul_eq_mul]
  have hexp : ∑ i, (L1 i a - L2 i a) * L1 i b - ∑ i, L1 i a * (L1 i b - L2 i b) =
      ∑ i, L1 i a * L2 i b - ∑ i, L1 i b * L2 i a := by
    rw [← sum_sub_distrib, ← sum_sub_distrib]
    exact sum_congr rfl fun i _ => by ring
  rw [hexp]
  ring

/-- `skew Γ¹² = c⁻¹ skew(ΔᵀL¹)`. -/
lemma skew_cg_eq {m : Type*} [Fintype m] (c : ℝ) (L1 L2 : Matrix m k ℝ) :
    skewPart (cg c L1 L2) = c⁻¹ • skewPart ((L1 - L2)ᵀ * L1) := by
  rw [mcs_skew]
  ext a b
  simp only [skewPart, Matrix.smul_apply, Matrix.sub_apply, transpose_apply, gram_entry, smul_eq_mul, mul_inv]
  have : ∀ i, L1 i a * (L1 i b - L2 i b) = (L1 i b - L2 i b) * L1 i a := fun _ => mul_comm _ _
  simp only [this]
  ring

/-- **`lem:mcs`, splitting**: for symmetric `Q_L`, `Q_R`, `Π = Π_sym + Π_skew`. -/
theorem bracket_split (n p : ℝ) {QL QR : Matrix k k ℝ} (hQL : QLᵀ = QL) (hQR : QRᵀ = QR)
    (L1 L2 : Matrix ι k ℝ) (R1 R2 : Matrix κ k ℝ) :
    bracket n p QL QR L1 L2 R1 R2 = piSym n p QL QR L1 L2 R1 R2 + piSkew n p L1 L2 R1 R2 := by
  have dec : ∀ (A Q : Matrix k k ℝ), A - Q = (symPart A - Q) + skewPart A := fun A Q => by
    conv_lhs => rw [← symPart_add_skewPart A]
    abel
  have symm : ∀ (A Q : Matrix k k ℝ), Qᵀ = Q → (symPart A - Q)ᵀ = symPart A - Q := fun A Q hQ => by
    rw [transpose_sub, symPart_transpose, hQ]
  unfold bracket piSym piSkew
  rw [dec (cg n L1 L2) QL, dec (cg p R1 R2) QR, frob_add_left, frob_add_right, frob_add_right,
    frob_skew_of_symm (symm _ _ hQL), frob_comm (skewPart _) (symPart _ - _),
    frob_skew_of_symm (symm _ _ hQR)]
  ring

/-- `‖Δ_L Δ_Rᵀ‖_F² = ⟨Δ_LᵀΔ_L, Δ_RᵀΔ_R⟩_F`. -/
lemma frob_gram_gram (DL : Matrix ι k ℝ) (DR : Matrix κ k ℝ) :
    frob (DLᵀ * DL) (DRᵀ * DR) = frob (DL * DRᵀ) (DL * DRᵀ) := by
  rw [frob_eq_trace, frob_eq_trace, transpose_mul, transpose_transpose, transpose_mul, transpose_transpose,
    Matrix.mul_assoc, Matrix.mul_assoc, trace_mul_comm DR, Matrix.mul_assoc, Matrix.mul_assoc]

/-- **`lem:mcs`**: on the shells, `Π_sym = ‖Δ_L Δ_Rᵀ‖_F²/(4np)`. -/
theorem piSym_eq {n p : ℝ} (hn : n ≠ 0) (hp : p ≠ 0) {QL QR : Matrix k k ℝ} {L1 L2 : Matrix ι k ℝ}
    {R1 R2 : Matrix κ k ℝ} (hL1 : OnShell n QL L1) (hL2 : OnShell n QL L2) (hR1 : OnShell p QR R1)
    (hR2 : OnShell p QR R2) :
    piSym n p QL QR L1 L2 R1 R2 = frob ((L1 - L2) * (R1 - R2)ᵀ) ((L1 - L2) * (R1 - R2)ᵀ) / (4 * n * p) := by
  have eL : symPart (cg n L1 L2) - QL = -((2 * n)⁻¹ • ((L1 - L2)ᵀ * (L1 - L2))) := by
    rw [← mcs_sym hn hL1 hL2]; abel
  have eR : symPart (cg p R1 R2) - QR = -((2 * p)⁻¹ • ((R1 - R2)ᵀ * (R1 - R2))) := by
    rw [← mcs_sym hp hR1 hR2]; abel
  rw [piSym, eL, eR, frob_neg_left, frob_comm, frob_neg_left, frob_smul_left, frob_comm, frob_smul_left,
    frob_gram_gram]
  field_simp
  ring

lemma piSym_nonneg {n p : ℝ} (hn : 0 < n) (hp : 0 < p) {QL QR : Matrix k k ℝ} {L1 L2 : Matrix ι k ℝ}
    {R1 R2 : Matrix κ k ℝ} (hL1 : OnShell n QL L1) (hL2 : OnShell n QL L2) (hR1 : OnShell p QR R1)
    (hR2 : OnShell p QR R2) : 0 ≤ piSym n p QL QR L1 L2 R1 R2 := by
  rw [piSym_eq hn.ne' hp.ne' hL1 hL2 hR1 hR2]
  exact div_nonneg (frob_self_nonneg _) (by positivity)

/-- **`lem:mcs`**: `Π_sym ≤ ¼ d_L² d_R²`, with `d_L² = ‖Δ_L‖_F²/n`, `d_R² = ‖Δ_R‖_F²/p`. -/
theorem piSym_le {n p : ℝ} (hn : 0 < n) (hp : 0 < p) {QL QR : Matrix k k ℝ} {L1 L2 : Matrix ι k ℝ}
    {R1 R2 : Matrix κ k ℝ} (hL1 : OnShell n QL L1) (hL2 : OnShell n QL L2) (hR1 : OnShell p QR R1)
    (hR2 : OnShell p QR R2) :
    piSym n p QL QR L1 L2 R1 R2 ≤
      (1 / 4) * (frob (L1 - L2) (L1 - L2) / n) * (frob (R1 - R2) (R1 - R2) / p) := by
  rw [piSym_eq hn.ne' hp.ne' hL1 hL2 hR1 hR2]
  have := frob_mul_transpose_le (L1 - L2) (R1 - R2)
  rw [div_le_iff₀ (by positivity)]
  calc _ ≤ frob (L1 - L2) (L1 - L2) * frob (R1 - R2) (R1 - R2) := this
    _ = _ := by field_simp

/-- `‖Lᵀv‖² ≤ c·λ ‖v‖²` when `LᵀL = c Q` and `Q ⪯ λ I`. -/
lemma mulVec_T_sq_le {m : Type*} [Fintype m] {L : Matrix m k ℝ} {Q : Matrix k k ℝ} {c lam : ℝ}
    (hc : 0 ≤ c) (hlam : 0 ≤ lam) (hL : OnShell c Q L) (hQ : ∀ w : k → ℝ, w ⬝ᵥ (Q *ᵥ w) ≤ lam * (w ⬝ᵥ w))
    (v : m → ℝ) : (Lᵀ *ᵥ v) ⬝ᵥ (Lᵀ *ᵥ v) ≤ c * lam * (v ⬝ᵥ v) := by
  set w := Lᵀ *ᵥ v
  have h1 : w ⬝ᵥ w = v ⬝ᵥ (L *ᵥ w) := by
    rw [dotProduct_mulVec, ← mulVec_transpose, transpose_transpose, dotProduct_comm]
  have h2 : (L *ᵥ w) ⬝ᵥ (L *ᵥ w) = c * (w ⬝ᵥ (Q *ᵥ w)) := by
    rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, hL, smul_mulVec, dotProduct_comm,
      dotProduct_smul, smul_eq_mul]
  have cs : (v ⬝ᵥ (L *ᵥ w)) ^ 2 ≤ (v ⬝ᵥ v) * ((L *ᵥ w) ⬝ᵥ (L *ᵥ w)) := by
    have := sum_mul_sq_le_sq_mul_sq univ v (L *ᵥ w)
    simpa only [dotProduct, sq] using this
  have hww : 0 ≤ w ⬝ᵥ w := by simp only [dotProduct]; exact sum_nonneg fun _ _ => mul_self_nonneg _
  have hvv : 0 ≤ v ⬝ᵥ v := by simp only [dotProduct]; exact sum_nonneg fun _ _ => mul_self_nonneg _
  have key : (w ⬝ᵥ w) ^ 2 ≤ (c * lam * (v ⬝ᵥ v)) * (w ⬝ᵥ w) := by
    rw [h1] at hww ⊢
    calc (v ⬝ᵥ (L *ᵥ w)) ^ 2 ≤ (v ⬝ᵥ v) * (c * (w ⬝ᵥ (Q *ᵥ w))) := by rw [← h2]; exact cs
      _ ≤ (v ⬝ᵥ v) * (c * (lam * (w ⬝ᵥ w))) := by gcongr; exact hQ w
      _ = _ := by rw [← h1]; ring
  rcases hww.lt_or_eq with hpos | hzero
  · exact le_of_mul_le_mul_right (by nlinarith) hpos
  · rw [← hzero]; positivity

/-- `‖ΔᵀL‖_F² ≤ c λ ‖Δ‖_F²` on the shell `LᵀL = c Q`, `Q ⪯ λ I`. -/
lemma frob_TL_le {m : Type*} [Fintype m] {L : Matrix m k ℝ} {Q : Matrix k k ℝ} {c lam : ℝ}
    (hc : 0 ≤ c) (hlam : 0 ≤ lam) (hL : OnShell c Q L) (hQ : ∀ w : k → ℝ, w ⬝ᵥ (Q *ᵥ w) ≤ lam * (w ⬝ᵥ w))
    (D : Matrix m k ℝ) : frob (Dᵀ * L) (Dᵀ * L) ≤ c * lam * frob D D := by
  have hcol : ∀ a, ∑ b, (Dᵀ * L) a b * (Dᵀ * L) a b = (Lᵀ *ᵥ Dᵀ a) ⬝ᵥ (Lᵀ *ᵥ Dᵀ a) := fun a => by
    simp only [dotProduct, mulVec, gram_entry, transpose_apply]
    exact sum_congr rfl fun b _ => by
      rw [show (∑ i, D i a * L i b) = ∑ i, L i b * D i a from sum_congr rfl fun i _ => mul_comm _ _]
  have hD : frob D D = ∑ a, Dᵀ a ⬝ᵥ Dᵀ a := by
    simp only [frob, dotProduct, transpose_apply]; exact sum_comm
  calc frob (Dᵀ * L) (Dᵀ * L) = ∑ a, (Lᵀ *ᵥ Dᵀ a) ⬝ᵥ (Lᵀ *ᵥ Dᵀ a) := sum_congr rfl fun a _ => hcol a
    _ ≤ ∑ a, c * lam * (Dᵀ a ⬝ᵥ Dᵀ a) := sum_le_sum fun a _ => mulVec_T_sq_le hc hlam hL hQ _
    _ = c * lam * frob D D := by rw [hD, mul_sum]

/-- `‖skew Γ¹²‖_F² ≤ λ ‖Δ‖_F²/c` on the shell. -/
lemma frob_skew_cg_le {m : Type*} [Fintype m] {L1 L2 : Matrix m k ℝ} {Q : Matrix k k ℝ} {c lam : ℝ}
    (hc : 0 < c) (hlam : 0 ≤ lam) (hL : OnShell c Q L1) (hQ : ∀ w : k → ℝ, w ⬝ᵥ (Q *ᵥ w) ≤ lam * (w ⬝ᵥ w)) :
    frob (skewPart (cg c L1 L2)) (skewPart (cg c L1 L2)) ≤ lam * (frob (L1 - L2) (L1 - L2) / c) := by
  rw [skew_cg_eq, frob_smul_left, frob_smul_right]
  have h1 := frob_skewPart_le ((L1 - L2)ᵀ * L1)
  have h2 := frob_TL_le hc.le hlam hL hQ (L1 - L2)
  have hci : 0 ≤ c⁻¹ * c⁻¹ := by positivity
  calc c⁻¹ * (c⁻¹ * _) ≤ c⁻¹ * (c⁻¹ * (c * lam * frob (L1 - L2) (L1 - L2))) := by
        rw [← mul_assoc, ← mul_assoc]; exact mul_le_mul_of_nonneg_left (h1.trans h2) hci
    _ = _ := by field_simp

/-- **`lem:mcs`, skew bound (squared form)**: if `Q_L ⪯ λ_L I`, `Q_R ⪯ λ_R I` (so `λ = ‖Q‖` is allowed), then
`Π_skew² ≤ λ_L λ_R d_L² d_R²`. Only `L¹`, `R¹` need to lie on the shells. -/
theorem piSkew_sq_le {n p : ℝ} (hn : 0 < n) (hp : 0 < p) {QL QR : Matrix k k ℝ} {lL lR : ℝ}
    (hlL : 0 ≤ lL) (hlR : 0 ≤ lR) (hQL : ∀ w : k → ℝ, w ⬝ᵥ (QL *ᵥ w) ≤ lL * (w ⬝ᵥ w))
    (hQR : ∀ w : k → ℝ, w ⬝ᵥ (QR *ᵥ w) ≤ lR * (w ⬝ᵥ w)) {L1 L2 : Matrix ι k ℝ} {R1 R2 : Matrix κ k ℝ}
    (hL1 : OnShell n QL L1) (hR1 : OnShell p QR R1) :
    piSkew n p L1 L2 R1 R2 ^ 2 ≤
      lL * lR * (frob (L1 - L2) (L1 - L2) / n) * (frob (R1 - R2) (R1 - R2) / p) := by
  have hL := frob_skew_cg_le (L2 := L2) hn hlL hL1 hQL
  have hR := frob_skew_cg_le (L2 := R2) hp hlR hR1 hQR
  calc piSkew n p L1 L2 R1 R2 ^ 2 ≤ _ * _ := frob_sq_le _ _
    _ ≤ (lL * (frob (L1 - L2) (L1 - L2) / n)) * (lR * (frob (R1 - R2) (R1 - R2) / p)) :=
        mul_le_mul hL hR (frob_self_nonneg _) (by have := frob_self_nonneg (L1 - L2); positivity)
    _ = _ := by ring

/-- **`lem:mcs`, skew bound**: `|Π_skew| ≤ ‖Q_L‖^{1/2}‖Q_R‖^{1/2} d_L d_R` (with `λ_L, λ_R` in place of the norms). -/
theorem abs_piSkew_le {n p : ℝ} (hn : 0 < n) (hp : 0 < p) {QL QR : Matrix k k ℝ} {lL lR : ℝ}
    (hlL : 0 ≤ lL) (hlR : 0 ≤ lR) (hQL : ∀ w : k → ℝ, w ⬝ᵥ (QL *ᵥ w) ≤ lL * (w ⬝ᵥ w))
    (hQR : ∀ w : k → ℝ, w ⬝ᵥ (QR *ᵥ w) ≤ lR * (w ⬝ᵥ w)) {L1 L2 : Matrix ι k ℝ} {R1 R2 : Matrix κ k ℝ}
    (hL1 : OnShell n QL L1) (hR1 : OnShell p QR R1) :
    |piSkew n p L1 L2 R1 R2| ≤
      √lL * √lR * √(frob (L1 - L2) (L1 - L2) / n) * √(frob (R1 - R2) (R1 - R2) / p) := by
  have h := piSkew_sq_le hn hp hlL hlR hQL hQR (L2 := L2) (R2 := R2) hL1 hR1
  have hdL : 0 ≤ frob (L1 - L2) (L1 - L2) / n := div_nonneg (frob_self_nonneg _) hn.le
  have hdR : 0 ≤ frob (R1 - R2) (R1 - R2) / p := div_nonneg (frob_self_nonneg _) hp.le
  refine abs_le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hlL, Real.sq_sqrt hlR, Real.sq_sqrt hdL, Real.sq_sqrt hdR]
  exact h

/-- **`lem:mcs`, `k = 1`**: a `1 × 1` matrix is symmetric, so `Π_skew = 0`. -/
theorem piSkew_unique [Unique k] (n p : ℝ) (L1 L2 : Matrix ι k ℝ) (R1 R2 : Matrix κ k ℝ) :
    piSkew n p L1 L2 R1 R2 = 0 := by
  have : ∀ A : Matrix k k ℝ, skewPart A = 0 := fun A => by
    ext a b; rw [Subsingleton.elim a b]; simp [skewPart]
  simp [piSkew, this, frob]

/-- **`lem:mcs`, `k = 1`**: `Π = ¼ d_L² d_R² ≥ 0`. -/
theorem bracket_unique [Unique k] {n p : ℝ} (hn : n ≠ 0) (hp : p ≠ 0) {QL QR : Matrix k k ℝ}
    {L1 L2 : Matrix ι k ℝ} {R1 R2 : Matrix κ k ℝ} (hL1 : OnShell n QL L1) (hL2 : OnShell n QL L2)
    (hR1 : OnShell p QR R1) (hR2 : OnShell p QR R2) :
    bracket n p QL QR L1 L2 R1 R2 =
      (1 / 4) * (frob (L1 - L2) (L1 - L2) / n) * (frob (R1 - R2) (R1 - R2) / p) := by
  have hsym : ∀ Q : Matrix k k ℝ, Qᵀ = Q := fun Q => by
    ext a b; rw [Subsingleton.elim a b]; rfl
  rw [bracket_split n p (hsym QL) (hsym QR), piSkew_unique, add_zero, piSym_eq hn hp hL1 hL2 hR1 hR2]
  have hr : frob ((L1 - L2) * (R1 - R2)ᵀ) ((L1 - L2) * (R1 - R2)ᵀ) =
      frob (L1 - L2) (L1 - L2) * frob (R1 - R2) (R1 - R2) := by
    simp only [frob, Matrix.mul_apply, transpose_apply, Fintype.sum_unique, sum_mul_sum]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  rw [hr]
  field_simp

/-- **`thm:rsb` (b)**: if the cross-Grams on one side are symmetric, `Π_skew = 0`. -/
theorem piSkew_of_symm (n p : ℝ) {L1 L2 : Matrix ι k ℝ} (R1 R2 : Matrix κ k ℝ) (h : (L1ᵀ * L2)ᵀ = L1ᵀ * L2) :
    piSkew n p L1 L2 R1 R2 = 0 := by
  have : (cg n L1 L2)ᵀ = cg n L1 L2 := by rw [cg, transpose_smul, h]
  rw [piSkew, skewPart_eq_zero_of_symm this, frob_comm, frob]
  simp

/-- **`thm:rsb` (b), example**: if column `a` of every `L` lies in a subspace `U_a`, with `U_a ⟂ U_b` for `a ≠ b`,
then `LᵀL'` is diagonal, hence symmetric. -/
theorem symm_of_orth_cols [DecidableEq k] {L L' : Matrix ι k ℝ}
    (h : ∀ a b, a ≠ b → ∑ i, L i a * L' i b = 0) : (Lᵀ * L')ᵀ = Lᵀ * L' := by
  ext a b
  rw [transpose_apply, gram_entry, gram_entry]
  by_cases hab : a = b
  · subst hab; rfl
  · rw [h a b hab, h b a (Ne.symm hab)]

/-- `‖L¹ − L²‖_F² ≤ 4 c tr Q` on the shell, i.e. `d_L ≤ 2 (tr Q_L)^{1/2}` (used in `cor:rsb-gap`). -/
theorem frob_sub_le_shell {m : Type*} [Fintype m] {c : ℝ} {Q : Matrix k k ℝ} {L1 L2 : Matrix m k ℝ}
    (h1 : OnShell c Q L1) (h2 : OnShell c Q L2) : frob (L1 - L2) (L1 - L2) ≤ 4 * (c * trace Q) := by
  have hself : ∀ L : Matrix m k ℝ, OnShell c Q L → frob L L = c * trace Q := fun L h => by
    rw [frob_eq_trace, h, trace_smul, smul_eq_mul]
  have par : frob (L1 - L2) (L1 - L2) + frob (L1 + L2) (L1 + L2) = 2 * frob L1 L1 + 2 * frob L2 L2 := by
    simp only [frob_sub_left, frob_sub_right, frob_add_left, frob_add_right, frob_comm L2 L1]; ring
  have := frob_self_nonneg (L1 + L2)
  rw [hself L1 h1, hself L2 h2] at par
  linarith

/-- **`cor:rsb-gap`**: `|Π| ≤ ¼ d_L² d_R² + c_Q d_L d_R`. -/
theorem abs_bracket_le {n p : ℝ} (hn : 0 < n) (hp : 0 < p) {QL QR : Matrix k k ℝ} (hQLs : QLᵀ = QL)
    (hQRs : QRᵀ = QR) {lL lR : ℝ} (hlL : 0 ≤ lL) (hlR : 0 ≤ lR)
    (hQL : ∀ w : k → ℝ, w ⬝ᵥ (QL *ᵥ w) ≤ lL * (w ⬝ᵥ w)) (hQR : ∀ w : k → ℝ, w ⬝ᵥ (QR *ᵥ w) ≤ lR * (w ⬝ᵥ w))
    {L1 L2 : Matrix ι k ℝ} {R1 R2 : Matrix κ k ℝ} (hL1 : OnShell n QL L1) (hL2 : OnShell n QL L2)
    (hR1 : OnShell p QR R1) (hR2 : OnShell p QR R2) :
    |bracket n p QL QR L1 L2 R1 R2| ≤
      (1 / 4) * (frob (L1 - L2) (L1 - L2) / n) * (frob (R1 - R2) (R1 - R2) / p) +
        √lL * √lR * √(frob (L1 - L2) (L1 - L2) / n) * √(frob (R1 - R2) (R1 - R2) / p) := by
  rw [bracket_split n p hQLs hQRs]
  refine (abs_add_le _ _).trans (add_le_add ?_ (abs_piSkew_le hn hp hlL hlR hQL hQR hL1 hR1))
  rw [abs_of_nonneg (piSym_nonneg hn hp hL1 hL2 hR1 hR2)]
  exact piSym_le hn hp hL1 hL2 hR1 hR2

end Shell

section Kernel

/-- **`rem:rsb` (a)**: a symmetric kernel that is positive semi-definite on the pair `{x, y}` and vanishes on the
diagonal vanishes at `(x, y)`. -/
theorem kernel_zero_of_psd {X : Type*} (K : X → X → ℝ) (x y : X)
    (hpsd : ∀ s t : ℝ, 0 ≤ s * s * K x x + s * t * K x y + t * s * K y x + t * t * K y y)
    (hx : K x x = 0) (hy : K y y = 0) (hsym : K y x = K x y) : K x y = 0 := by
  have h1 := hpsd 1 1
  have h2 := hpsd 1 (-1)
  rw [hx, hy, hsym] at h1 h2
  linarith

variable {ι κ k : Type*} [Fintype ι] [Fintype κ] [Fintype k]

lemma cg_swap {m : Type*} [Fintype m] (c : ℝ) (A B : Matrix m k ℝ) : cg c B A = (cg c A B)ᵀ := by
  rw [cg, cg, transpose_smul, transpose_mul, transpose_transpose]

lemma frob_neg_neg {m l : Type*} [Fintype m] [Fintype l] (A B : Matrix m l ℝ) : frob (-A) (-B) = frob A B := by
  simp [frob]

/-- The skew kernel `K(x, y) = ⟨skew Γ_L^{xy}, skew Γ_R^{xy}⟩_F` of `rem:rsb` (a). -/
def skewKernel (n p : ℝ) (x y : Matrix ι k ℝ × Matrix κ k ℝ) : ℝ := piSkew n p x.1 y.1 x.2 y.2

/-- `K` is symmetric: `Γ^{yx} = (Γ^{xy})ᵀ` and `skew Aᵀ = −skew A`. -/
theorem skewKernel_symm (n p : ℝ) (x y : Matrix ι k ℝ × Matrix κ k ℝ) :
    skewKernel n p y x = skewKernel n p x y := by
  simp only [skewKernel, piSkew]
  rw [cg_swap n y.1, cg_swap p y.2, skewPart_transpose, skewPart_transpose, frob_neg_neg]

/-- `K` vanishes on the diagonal of the shells (`Γ^{xx} = Q` is symmetric). -/
theorem skewKernel_diag {n : ℝ} (p : ℝ) (hn : n ≠ 0) {QL : Matrix k k ℝ} (hQL : QLᵀ = QL)
    (x : Matrix ι k ℝ × Matrix κ k ℝ) (hx : OnShell n QL x.1) : skewKernel n p x x = 0 := by
  have : cg n x.1 x.1 = QL := by rw [cg, hx, smul_smul, inv_mul_cancel₀ hn, one_smul]
  rw [skewKernel, piSkew, this, skewPart_eq_zero_of_symm hQL, frob]
  simp

/-- **`rem:rsb` (a)**: if `σK` (`σ = ±1`) were positive semi-definite on the shells, `K` would vanish there. So
whenever `K(x, y) ≠ 0` for two shell points (e.g. the orbit model, `orbit_piSkew`), neither `K` nor `−K` is a
covariance. -/
theorem skewKernel_not_cov {n : ℝ} (p : ℝ) (hn : n ≠ 0) {QL : Matrix k k ℝ} (hQL : QLᵀ = QL) (σ : ℝ) (x y : Matrix ι k ℝ × Matrix κ k ℝ) (hx : OnShell n QL x.1) (hy : OnShell n QL y.1)
    (hpsd : ∀ s t : ℝ, 0 ≤ s * s * (σ * skewKernel n p x x) + s * t * (σ * skewKernel n p x y) +
      t * s * (σ * skewKernel n p y x) + t * t * (σ * skewKernel n p y y)) :
    σ * skewKernel n p x y = 0 :=
  kernel_zero_of_psd (fun a b => σ * skewKernel n p a b) x y hpsd
    (by rw [skewKernel_diag p hn hQL x hx, mul_zero]) (by rw [skewKernel_diag p hn hQL y hy, mul_zero])
    (by rw [skewKernel_symm])

end Kernel

section OffShell

variable {ι κ k : Type*} [Fintype ι] [Fintype κ] [Fintype k]

/-- `‖v‖·‖w‖ ≥ v ⬝ w` (Cauchy–Schwarz), with `‖v‖ = √(v ⬝ v)`. -/
lemma dot_le_sqrt_mul {m : Type*} [Fintype m] (v w : m → ℝ) : v ⬝ᵥ w ≤ √(v ⬝ᵥ v) * √(w ⬝ᵥ w) := by
  have h := sum_mul_sq_le_sq_mul_sq univ v w
  have hv : 0 ≤ v ⬝ᵥ v := by simp only [dotProduct]; exact sum_nonneg fun _ _ => mul_self_nonneg _
  rw [← Real.sqrt_mul hv]
  refine le_trans (le_abs_self _) (Real.abs_le_sqrt ?_)
  simpa only [dotProduct, sq] using h

/-- **`rem:rsb-mult` (d)** and `lem:offshell` for `k = 1`: the bracket
`(⟨ℓ¹,ℓ²⟩ − |ℓ¹||ℓ²|)(⟨r¹,r²⟩ − |r¹||r²|)` is non-negative, since both factors are `≤ 0`. -/
theorem gordon_bracket_nonneg (l1 l2 : ι → ℝ) (r1 r2 : κ → ℝ) :
    0 ≤ (l1 ⬝ᵥ l2 - √(l1 ⬝ᵥ l1) * √(l2 ⬝ᵥ l2)) * (r1 ⬝ᵥ r2 - √(r1 ⬝ᵥ r1) * √(r2 ⬝ᵥ r2)) :=
  mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 (dot_le_sqrt_mul _ _)) (sub_nonpos.2 (dot_le_sqrt_mul _ _))

/-- `lem:offshell`: `⟨M_xᵀN_x, M_yᵀN_y⟩_F = ⟨M_xM_yᵀ, N_xN_yᵀ⟩_F`. -/
theorem frob_factor_swap (Mx My Nx Ny : Matrix k k ℝ) :
    frob (Mxᵀ * Nx) (Myᵀ * Ny) = frob (Mx * Myᵀ) (Nx * Nyᵀ) := by
  rw [frob_eq_trace, frob_eq_trace, ← trace_transpose ((Mxᵀ * Nx)ᵀ * (Myᵀ * Ny))]
  simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc]
  rw [trace_mul_comm Nyᵀ]
  simp only [Matrix.mul_assoc]

/-- **`lem:offshell`, the factorisation of `D`**: the covariances `n⟨Γ_L, Γ_R⟩` (original),
`n⟨M_xM_yᵀ, N_xN_yᵀ⟩` (the `G̃` term) and `n⟨Γ_R, M_xM_yᵀ⟩ + n⟨Γ_L, N_xN_yᵀ⟩` (auxiliary) combine to
`D = n⟨Γ_L − M_xM_yᵀ, Γ_R − N_xN_yᵀ⟩`. -/
theorem offshell_D_eq (n : ℝ) (GaL GaR MM NN : Matrix k k ℝ) :
    n * frob GaL GaR + n * frob MM NN - (n * frob GaR MM + n * frob GaL NN) =
      n * frob (GaL - MM) (GaR - NN) := by
  rw [frob_sub_left, frob_sub_right, frob_sub_right, frob_comm GaR MM]; ring

end OffShell

end FrozenCGMT.Static

end
