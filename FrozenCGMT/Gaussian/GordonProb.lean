/-
**Gordon's inequality in probability form** (Gordon 1985).

For coordinates grouped into rows by `r` and thresholds `λ`, the covariance conditions of `gordon_minmax` give
  `P(∀ i, ∃ a, r a = i ∧ X_a > λ_a) ≤ P(∀ i, ∃ a, r a = i ∧ Y_a > λ_a)`   (`gordon_prob`),
in particular `P(mm X > c) ≤ P(mm Y > c)` (`gordon_prob_mm`).

Proof: for decreasing `h_a : ℝ → [0,1]` the test function `F(x) = ∏_i (1 − ∏_{r a = i} h_a(x_a))` has
`∂_a∂_b F ≤ 0` for distinct `a, b` in one row and `≥ 0` across rows (`pd_pd_pF`, `pF_same`, `pF_diff`), so
`gordon_smooth` gives `E F(X) ≤ E F(Y)` (`gordon_prod`). Smooth cutoffs `h_a → 1{· ≤ λ_a}` then give the claim.
-/
import FrozenCGMT.Gaussian.Gordon

open MeasureTheory ProbabilityTheory Real Finset Matrix Filter Topology

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace FrozenCGMT.Gauss

section Prod

variable {m : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] (r : Fin m → ι) (h : Fin m → ℝ → ℝ)

/-- `Q_i(x) = ∏_{r c = i} h_c(x_c)`. -/
noncomputable def pQ (i : ι) (x : Fin m → ℝ) : ℝ := ∏ c ∈ rowF r i, h c (x c)

/-- The test function `F(x) = ∏_i (1 − Q_i(x))`. -/
noncomputable def pF (x : Fin m → ℝ) : ℝ := ∏ i, (1 - pQ r h i x)

/-- `R_b(x) = ∏_{c ≠ b, r c = r b} h_c(x_c) · ∏_{l ≠ r b} (1 − Q_l(x))`. -/
noncomputable def pR (b : Fin m) (x : Fin m → ℝ) : ℝ :=
  (∏ c ∈ (rowF r (r b)).erase b, h c (x c)) * ∏ l ∈ univ.erase (r b), (1 - pQ r h l x)

/-- The gradient `∂_b F = −h_b'(x_b) R_b(x)`. -/
noncomputable def pG (b : Fin m) (x : Fin m → ℝ) : ℝ := -(deriv (h b) (x b) * pR r h b x)

/-- The Hessian `∂_a ∂_b F`. -/
noncomputable def pHv (b a : Fin m) (x : Fin m → ℝ) : ℝ :=
  if a = b then -(deriv (deriv (h b)) (x b) * pR r h b x)
  else if r a = r b then
    -(deriv (h b) (x b) * (deriv (h a) (x a) * (∏ c ∈ ((rowF r (r b)).erase b).erase a, h c (x c)) *
      ∏ l ∈ univ.erase (r b), (1 - pQ r h l x)))
  else
    -(deriv (h b) (x b) * ((∏ c ∈ (rowF r (r b)).erase b, h c (x c)) *
      ((-(deriv (h a) (x a) * ∏ c ∈ (rowF r (r a)).erase a, h c (x c))) *
        ∏ l ∈ (univ.erase (r b)).erase (r a), (1 - pQ r h l x))))

/-! ### Lines -/

omit [Fintype ι] [DecidableEq ι] in
lemma line_self (x : Fin m → ℝ) (a : Fin m) (s : ℝ) : (x + s • (Pi.single a 1 : Fin m → ℝ)) a = x a + s := by simp

omit [Fintype ι] [DecidableEq ι] in
lemma line_ne (x : Fin m → ℝ) {a c : Fin m} (hc : c ≠ a) (s : ℝ) : (x + s • (Pi.single a 1 : Fin m → ℝ)) c = x c := by
  simp [Pi.single_apply, hc]

lemma pQ_ne (x : Fin m → ℝ) (a : Fin m) {l : ι} (hl : l ≠ r a) (s : ℝ) :
    pQ r h l (x + s • (Pi.single a 1 : Fin m → ℝ)) = pQ r h l x :=
  Finset.prod_congr rfl fun c hc => by
    rw [line_ne x (fun e => hl (((mem_rowF r).1 hc).symm.trans (congrArg r e)))]

lemma pQ_self (x : Fin m → ℝ) (a : Fin m) (s : ℝ) :
    pQ r h (r a) (x + s • (Pi.single a 1 : Fin m → ℝ)) = h a (x a + s) * ∏ c ∈ (rowF r (r a)).erase a, h c (x c) := by
  unfold pQ
  rw [← Finset.mul_prod_erase _ _ ((mem_rowF r).2 rfl), line_self]
  congr 1
  exact Finset.prod_congr rfl fun c hc => by rw [line_ne x (Finset.ne_of_mem_erase hc)]

lemma pF_line (x : Fin m → ℝ) (b : Fin m) (t : ℝ) :
    pF r h (x + t • (Pi.single b 1 : Fin m → ℝ)) = (1 - h b (x b + t) * ∏ c ∈ (rowF r (r b)).erase b, h c (x c)) *
      ∏ l ∈ univ.erase (r b), (1 - pQ r h l x) := by
  unfold pF
  rw [← Finset.mul_prod_erase univ _ (mem_univ (r b)), pQ_self]
  congr 1
  exact Finset.prod_congr rfl fun l hl => by rw [pQ_ne r h x b (Finset.ne_of_mem_erase hl)]

lemma pR_line_self (x : Fin m → ℝ) (b : Fin m) (s : ℝ) :
    pR r h b (x + s • (Pi.single b 1 : Fin m → ℝ)) = pR r h b x := by
  unfold pR
  congr 1
  · exact Finset.prod_congr rfl fun c hc => by rw [line_ne x (Finset.ne_of_mem_erase hc)]
  · exact Finset.prod_congr rfl fun l hl => by rw [pQ_ne r h x b (Finset.ne_of_mem_erase hl)]

lemma pR_line_same (x : Fin m → ℝ) {a b : Fin m} (hab : a ≠ b) (hr : r a = r b) (s : ℝ) :
    pR r h b (x + s • (Pi.single a 1 : Fin m → ℝ)) = h a (x a + s) * (∏ c ∈ ((rowF r (r b)).erase b).erase a, h c (x c)) *
      ∏ l ∈ univ.erase (r b), (1 - pQ r h l x) := by
  unfold pR
  have ha : a ∈ (rowF r (r b)).erase b := Finset.mem_erase.2 ⟨hab, (mem_rowF r).2 hr⟩
  rw [← Finset.mul_prod_erase _ _ ha, line_self]
  have e1 : ∏ c ∈ ((rowF r (r b)).erase b).erase a, h c ((x + s • (Pi.single a 1 : Fin m → ℝ)) c) =
      ∏ c ∈ ((rowF r (r b)).erase b).erase a, h c (x c) :=
    Finset.prod_congr rfl fun c hc => by rw [line_ne x (Finset.ne_of_mem_erase hc)]
  have e2 : ∏ l ∈ univ.erase (r b), (1 - pQ r h l (x + s • (Pi.single a 1 : Fin m → ℝ))) =
      ∏ l ∈ univ.erase (r b), (1 - pQ r h l x) :=
    Finset.prod_congr rfl fun l hl => by rw [pQ_ne r h x a (hr ▸ Finset.ne_of_mem_erase hl)]
  rw [e1, e2]

lemma pR_line_diff (x : Fin m → ℝ) {a b : Fin m} (hr : r a ≠ r b) (s : ℝ) :
    pR r h b (x + s • (Pi.single a 1 : Fin m → ℝ)) = (∏ c ∈ (rowF r (r b)).erase b, h c (x c)) *
      ((1 - h a (x a + s) * ∏ c ∈ (rowF r (r a)).erase a, h c (x c)) *
        ∏ l ∈ (univ.erase (r b)).erase (r a), (1 - pQ r h l x)) := by
  unfold pR
  have ha : r a ∈ univ.erase (r b) := Finset.mem_erase.2 ⟨hr, mem_univ _⟩
  rw [← Finset.mul_prod_erase _ _ ha, pQ_self]
  have e0 : ∏ c ∈ (rowF r (r b)).erase b, h c ((x + s • (Pi.single a 1 : Fin m → ℝ)) c) =
      ∏ c ∈ (rowF r (r b)).erase b, h c (x c) :=
    Finset.prod_congr rfl fun c hc => by
      have : r c = r b := (mem_rowF r).1 (Finset.mem_of_mem_erase hc)
      rw [line_ne x (fun e => hr (by rw [← e]; exact this))]
  have e3 : ∏ l ∈ (univ.erase (r b)).erase (r a), (1 - pQ r h l (x + s • (Pi.single a 1 : Fin m → ℝ))) =
      ∏ l ∈ (univ.erase (r b)).erase (r a), (1 - pQ r h l x) :=
    Finset.prod_congr rfl fun l hl => by rw [pQ_ne r h x a (Finset.ne_of_mem_erase hl)]
  rw [e0, e3]

/-! ### Derivatives -/

omit [Fintype ι] [DecidableEq ι] in
lemma hd_shift {f : ℝ → ℝ} (hf : Differentiable ℝ f) (y : ℝ) :
    HasDerivAt (fun t => f (y + t)) (deriv f y) 0 := by
  have := (hf (y + 0)).hasDerivAt.comp_const_add y 0
  simpa using this

variable {h} (hc : ∀ c, ContDiff ℝ 2 (h c))
include hc

omit [Fintype ι] [DecidableEq ι] in
lemma diff_h (c : Fin m) : Differentiable ℝ (h c) := (hc c).differentiable (by norm_num)

omit [Fintype ι] [DecidableEq ι] in
lemma contDiff_dh (c : Fin m) : ContDiff ℝ 1 (deriv (h c)) := by
  have h2 : ContDiff ℝ (1 + 1) (h c) := by norm_num; exact hc c
  exact (contDiff_succ_iff_deriv.1 h2).2.2

omit [Fintype ι] [DecidableEq ι] in
lemma contDiff_hc {k : WithTop ℕ∞} (hk : k ≤ 2) (c : Fin m) :
    ContDiff ℝ k fun x : Fin m → ℝ => h c (x c) :=
  ((hc c).of_le hk).comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) c).contDiff

lemma contDiff_pQ {k : WithTop ℕ∞} (hk : k ≤ 2) (i : ι) : ContDiff ℝ k (pQ r h i) := by
  unfold pQ; exact contDiff_prod fun c _ => contDiff_hc hc hk c

lemma contDiff_pF : ContDiff ℝ 2 (pF r h) := by
  unfold pF; exact contDiff_prod fun i _ => contDiff_const.sub (contDiff_pQ r hc le_rfl i)

lemma contDiff_pG (b : Fin m) : ContDiff ℝ 1 (pG r h b) := by
  unfold pG pR
  refine (((contDiff_dh hc b).comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) b).contDiff).mul
    ((contDiff_prod fun c _ => contDiff_hc hc (by norm_num) c).mul
      (contDiff_prod fun l _ => contDiff_const.sub (contDiff_pQ r hc (by norm_num) l)))).neg

/-- `∂_b F = G_b`. -/
lemma pd_pF (b : Fin m) : pd (pF r h) b = pG r h b := by
  funext x
  refine pd_eq_of_hasDerivAt (((contDiff_pF r hc).differentiable (by norm_num)) x) b ?_
  have e : (fun t => pF r h (x + t • (Pi.single b 1 : Fin m → ℝ))) = fun t =>
      (1 - h b (x b + t) * ∏ c ∈ (rowF r (r b)).erase b, h c (x c)) *
        ∏ l ∈ univ.erase (r b), (1 - pQ r h l x) := funext (pF_line r h x b)
  rw [e]
  have := (((hd_shift (diff_h hc b) (x b)).mul_const (∏ c ∈ (rowF r (r b)).erase b, h c (x c))).const_sub 1).mul_const
    (∏ l ∈ univ.erase (r b), (1 - pQ r h l x))
  convert this using 1
  unfold pG pR; ring

/-- `∂_a ∂_b F = H_{ba}`. -/
lemma pd_pd_pF (b a : Fin m) : pd (pd (pF r h) b) a = pHv r h b a := by
  rw [pd_pF r hc]
  funext x
  refine pd_eq_of_hasDerivAt (((contDiff_pG r hc b).differentiable (by norm_num)) x) a ?_
  unfold pHv
  by_cases hab : a = b
  · subst hab
    simp only [ite_true]
    have e : (fun t => pG r h a (x + t • (Pi.single a 1 : Fin m → ℝ))) = fun t =>
        -(deriv (h a) (x a + t) * pR r h a x) := by
      funext t; unfold pG; rw [line_self, pR_line_self]
    rw [e]
    exact ((hd_shift ((contDiff_dh hc a).differentiable (by norm_num)) (x a)).mul_const _).neg
  · simp only [hab, ite_false]
    have hb : (fun t : ℝ => (x + t • (Pi.single a 1 : Fin m → ℝ)) b) = fun _ => x b := funext fun t => line_ne x (Ne.symm hab) t
    by_cases hr : r a = r b
    · simp only [hr, ite_true]
      have e : (fun t => pG r h b (x + t • (Pi.single a 1 : Fin m → ℝ))) = fun t =>
          -(deriv (h b) (x b) * (h a (x a + t) * (∏ c ∈ ((rowF r (r b)).erase b).erase a, h c (x c)) *
            ∏ l ∈ univ.erase (r b), (1 - pQ r h l x))) := by
        funext t; unfold pG; rw [line_ne x (Ne.symm hab), pR_line_same r h x hab hr]
      rw [e]
      exact ((((hd_shift (diff_h hc a) (x a)).mul_const _).mul_const _).const_mul _).neg
    · simp only [hr, ite_false]
      have e : (fun t => pG r h b (x + t • (Pi.single a 1 : Fin m → ℝ))) = fun t =>
          -(deriv (h b) (x b) * ((∏ c ∈ (rowF r (r b)).erase b, h c (x c)) *
            ((1 - h a (x a + t) * ∏ c ∈ (rowF r (r a)).erase a, h c (x c)) *
              ∏ l ∈ (univ.erase (r b)).erase (r a), (1 - pQ r h l x)))) := by
        funext t; unfold pG; rw [line_ne x (Ne.symm hab), pR_line_diff r h x hr]
      rw [e]
      have := (((((hd_shift (diff_h hc a) (x a)).mul_const (∏ c ∈ (rowF r (r a)).erase a, h c (x c))).const_sub
        1).mul_const (∏ l ∈ (univ.erase (r b)).erase (r a), (1 - pQ r h l x))).const_mul
          (∏ c ∈ (rowF r (r b)).erase b, h c (x c))).const_mul (deriv (h b) (x b)) |>.neg
      convert this using 1

/-! ### Signs and bounds -/

variable (h0 : ∀ c t, 0 ≤ h c t) (h1 : ∀ c t, h c t ≤ 1)
include h0 h1

omit hc in
lemma prodh_mem (s : Finset (Fin m)) (x : Fin m → ℝ) :
    0 ≤ ∏ c ∈ s, h c (x c) ∧ ∏ c ∈ s, h c (x c) ≤ 1 :=
  ⟨Finset.prod_nonneg fun c _ => h0 c _, Finset.prod_le_one₀ (fun c _ => h0 c _) fun c _ => h1 c _⟩

omit hc in
lemma prodQ_mem (s : Finset ι) (x : Fin m → ℝ) :
    0 ≤ ∏ l ∈ s, (1 - pQ r h l x) ∧ ∏ l ∈ s, (1 - pQ r h l x) ≤ 1 := by
  have q := fun l => prodh_mem h0 h1 (rowF r l) x
  exact ⟨Finset.prod_nonneg fun l _ => by unfold pQ; linarith [(q l).2],
    Finset.prod_le_one₀ (fun l _ => by unfold pQ; linarith [(q l).2]) fun l _ => by unfold pQ; linarith [(q l).1]⟩

omit hc in
lemma pR_mem (b : Fin m) (x : Fin m → ℝ) : 0 ≤ pR r h b x ∧ pR r h b x ≤ 1 := by
  have a := prodh_mem h0 h1 ((rowF r (r b)).erase b) x
  have c := prodQ_mem r h0 h1 (univ.erase (r b)) x
  unfold pR
  exact ⟨mul_nonneg a.1 c.1, by nlinarith [a.1, a.2, c.1, c.2]⟩

omit hc in
lemma abs_pF_le (x : Fin m → ℝ) : |pF r h x| ≤ 1 := by
  have := prodQ_mem r h0 h1 univ x
  unfold pF; rw [abs_of_nonneg this.1]; exact this.2

variable (hanti : ∀ c, Antitone (h c))
include hanti

/-- Same row, distinct coordinates: `∂_a∂_b F ≤ 0`. -/
lemma pF_same {a b : Fin m} (hab : a ≠ b) (hr : r a = r b) (x : Fin m → ℝ) :
    pd (pd (pF r h) b) a x ≤ 0 := by
  rw [pd_pd_pF r hc]
  unfold pHv
  simp only [hab, hr, ite_true, ite_false]
  have d1 := (hanti b).deriv_nonpos (x := x b)
  have d2 := (hanti a).deriv_nonpos (x := x a)
  have k1 := (prodh_mem h0 h1 (((rowF r (r b)).erase b).erase a) x).1
  have k2 := (prodQ_mem r h0 h1 (univ.erase (r b)) x).1
  have : deriv (h a) (x a) * (∏ c ∈ ((rowF r (r b)).erase b).erase a, h c (x c)) *
      ∏ l ∈ univ.erase (r b), (1 - pQ r h l x) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg d2 k1) k2
  nlinarith [mul_nonneg_of_nonpos_of_nonpos d1 this]

/-- Different rows: `∂_a∂_b F ≥ 0`. -/
lemma pF_diff {a b : Fin m} (hr : r a ≠ r b) (x : Fin m → ℝ) : 0 ≤ pd (pd (pF r h) b) a x := by
  have hab : a ≠ b := fun e => hr (e ▸ rfl)
  rw [pd_pd_pF r hc]
  unfold pHv
  simp only [hab, hr, ite_false]
  have d1 := (hanti b).deriv_nonpos (x := x b)
  have d2 := (hanti a).deriv_nonpos (x := x a)
  have k0 := (prodh_mem h0 h1 ((rowF r (r b)).erase b) x).1
  have k2 := (prodh_mem h0 h1 ((rowF r (r a)).erase a) x).1
  have k3 := (prodQ_mem r h0 h1 ((univ.erase (r b)).erase (r a)) x).1
  have : 0 ≤ (∏ c ∈ (rowF r (r b)).erase b, h c (x c)) *
      ((-(deriv (h a) (x a) * ∏ c ∈ (rowF r (r a)).erase a, h c (x c))) *
        ∏ l ∈ (univ.erase (r b)).erase (r a), (1 - pQ r h l x)) :=
    mul_nonneg k0 (mul_nonneg (by nlinarith [mul_nonpos_of_nonpos_of_nonneg d2 k2]) k3)
  nlinarith [mul_nonpos_of_nonpos_of_nonneg d1 this]

variable {M : ℝ} (hM1 : ∀ c t, |deriv (h c) t| ≤ M) (hM2 : ∀ c t, |deriv (deriv (h c)) t| ≤ M)
include hM1 hM2

omit hc hanti in
lemma abs_pHv_le (b a : Fin m) (x : Fin m → ℝ) : |pHv r h b a x| ≤ M + M * M := by
  have hM : 0 ≤ M := (abs_nonneg _).trans (hM1 a 0)
  have u := hM1 b (x b)
  have v := hM1 a (x a)
  unfold pHv
  split_ifs with hab hr
  · have k := pR_mem r h0 h1 b x
    rw [abs_neg, abs_mul, abs_of_nonneg k.1]
    nlinarith [hM2 b (x b), abs_nonneg (deriv (deriv (h b)) (x b))]
  · have k1 := prodh_mem h0 h1 (((rowF r (r b)).erase b).erase a) x
    have k2 := prodQ_mem r h0 h1 (univ.erase (r b)) x
    rw [abs_neg, abs_mul, abs_mul, abs_mul, abs_of_nonneg k1.1, abs_of_nonneg k2.1]
    have : |deriv (h b) (x b)| * (|deriv (h a) (x a)| * (∏ c ∈ ((rowF r (r b)).erase b).erase a, h c (x c)) *
        ∏ l ∈ univ.erase (r b), (1 - pQ r h l x)) ≤ M * (M * 1 * 1) := by
      have k1a := k1.1; have k1b := k1.2; have k2a := k2.1; have k2b := k2.2
      gcongr
      all_goals first | linarith | apply_rules [mul_nonneg, abs_nonneg]
    nlinarith
  · have k0 := prodh_mem h0 h1 ((rowF r (r b)).erase b) x
    have k2 := prodh_mem h0 h1 ((rowF r (r a)).erase a) x
    have k3 := prodQ_mem r h0 h1 ((univ.erase (r b)).erase (r a)) x
    rw [abs_neg, abs_mul, abs_mul, abs_mul, abs_neg, abs_mul, abs_of_nonneg k0.1, abs_of_nonneg k2.1,
      abs_of_nonneg k3.1]
    have : |deriv (h b) (x b)| * ((∏ c ∈ (rowF r (r b)).erase b, h c (x c)) *
        (|deriv (h a) (x a)| * (∏ c ∈ (rowF r (r a)).erase a, h c (x c)) *
          ∏ l ∈ (univ.erase (r b)).erase (r a), (1 - pQ r h l x))) ≤ M * (1 * (M * 1 * 1)) := by
      have k0a := k0.1; have k0b := k0.2; have k2a := k2.1; have k2b := k2.2
      have k3a := k3.1; have k3b := k3.2
      gcongr
      all_goals first | linarith | apply_rules [mul_nonneg, abs_nonneg]
    nlinarith

/-- **Gordon's comparison for the product test function**: `E F(X) ≤ E F(Y)`. -/
theorem gordon_prod {n : ℕ} (A B : Matrix (Fin m) (Fin (n + 1)) ℝ)
    (hdiag : ∀ a, ∑ i, A a i * A a i = ∑ i, B a i * B a i)
    (hsame : ∀ a b, a ≠ b → r a = r b → ∑ i, B a i * B b i ≤ ∑ i, A a i * A b i)
    (hdiff : ∀ a b, r a ≠ r b → ∑ i, A a i * A b i ≤ ∑ i, B a i * B b i) :
    ∫ x, pF r h (A *ᵥ x) ∂(gaussPi (n + 1)) ≤ ∫ x, pF r h (B *ᵥ x) ∂(gaussPi (n + 1)) := by
  refine gordon_smooth (contDiff_pF r hc) ⟨1, 0, fun x => by simpa using abs_pF_le r h0 h1 x⟩
    (fun a => ⟨M, 0, fun x => by
      rw [pd_pF r hc, pow_zero, mul_one]; unfold pG
      have k := pR_mem r h0 h1 a x
      rw [abs_neg, abs_mul, abs_of_nonneg k.1]
      nlinarith [hM1 a (x a), abs_nonneg (deriv (h a) (x a))]⟩)
    (fun a b => ⟨M + M * M, 0, fun x => by
      rw [pd_pd_pF r hc, pow_zero, mul_one]; exact abs_pHv_le r h0 h1 hM1 hM2 a b x⟩)
    A B r hdiag hsame hdiff (fun z a b hab hrr => ?_) (fun z a b hrr => ?_)
  · exact pF_same r hc h0 h1 hanti (Ne.symm hab) hrr.symm z
  · exact pF_diff r hc h0 h1 hanti (Ne.symm hrr) z

end Prod

/-! ### Smooth cutoffs -/

section Cut

/-- The smooth cutoff `t ↦ ψ(1 − κ(t − λ))` (`ψ` the smooth transition): `1` for `t ≤ λ`, `0` for `t ≥ λ + 1/κ`. -/
noncomputable def cut (κ lam t : ℝ) : ℝ := Real.smoothTransition (1 - κ * (t - lam))

lemma bdd_of_supp {f : ℝ → ℝ} (hf : Continuous f) (h0 : ∀ t, t < 0 → f t = 0)
    (h1 : ∀ t, 1 < t → f t = 0) : ∃ C, ∀ t, |f t| ≤ C := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_bound_of_continuousOn hf.continuousOn
  refine ⟨max C 0, fun t => ?_⟩
  by_cases ht0 : t < 0
  · rw [h0 t ht0, abs_zero]; exact le_max_right _ _
  by_cases ht1 : 1 < t
  · rw [h1 t ht1, abs_zero]; exact le_max_right _ _
  push_neg at ht0 ht1
  have := hC t ⟨ht0, ht1⟩
  rw [Real.norm_eq_abs] at this
  exact this.trans (le_max_left _ _)

lemma deriv_eq_zero_of_ev {f : ℝ → ℝ} {t c : ℝ} (h : ∀ᶠ y in 𝓝 t, f y = c) : deriv f t = 0 := by
  rw [Filter.EventuallyEq.deriv_eq (f := fun _ => c) h]; simp

lemma contDiff_st3 : ContDiff ℝ 3 Real.smoothTransition := by
  exact_mod_cast Real.smoothTransition.contDiff (n := 3)

lemma contDiff_dst : ContDiff ℝ 2 (deriv Real.smoothTransition) := by
  have h3 : ContDiff ℝ (2 + 1) Real.smoothTransition := by norm_num; exact contDiff_st3
  exact (contDiff_succ_iff_deriv.1 h3).2.2

lemma dst_zero (t : ℝ) (ht : t < 0 ∨ 1 < t) : deriv Real.smoothTransition t = 0 := by
  rcases ht with ht | ht
  · exact deriv_eq_zero_of_ev (Filter.eventually_of_mem (Iio_mem_nhds ht) fun y hy =>
      Real.smoothTransition.zero_of_nonpos (le_of_lt hy))
  · exact deriv_eq_zero_of_ev (Filter.eventually_of_mem (Ioi_mem_nhds ht) fun y hy =>
      Real.smoothTransition.one_of_one_le (le_of_lt hy))

lemma ddst_zero (t : ℝ) (ht : t < 0 ∨ 1 < t) : deriv (deriv Real.smoothTransition) t = 0 := by
  rcases ht with ht | ht
  · exact deriv_eq_zero_of_ev (Filter.eventually_of_mem (Iio_mem_nhds ht) fun y hy => dst_zero y (Or.inl hy))
  · exact deriv_eq_zero_of_ev (Filter.eventually_of_mem (Ioi_mem_nhds ht) fun y hy => dst_zero y (Or.inr hy))

lemma st_bounds : ∃ B, ∀ t, |deriv Real.smoothTransition t| ≤ B ∧
    |deriv (deriv Real.smoothTransition) t| ≤ B := by
  obtain ⟨B1, h1⟩ := bdd_of_supp (contDiff_dst.continuous) (fun t ht => dst_zero t (Or.inl ht))
    (fun t ht => dst_zero t (Or.inr ht))
  obtain ⟨B2, h2⟩ := bdd_of_supp (contDiff_dst.continuous_deriv (by norm_num))
    (fun t ht => ddst_zero t (Or.inl ht)) (fun t ht => ddst_zero t (Or.inr ht))
  exact ⟨max B1 B2, fun t => ⟨(h1 t).trans (le_max_left _ _), (h2 t).trans (le_max_right _ _)⟩⟩

lemma hasDerivAt_affine (κ lam t : ℝ) : HasDerivAt (fun t => 1 - κ * (t - lam)) (-κ) t := by
  simpa using (((hasDerivAt_id t).sub_const lam).const_mul κ).const_sub 1

lemma deriv_cut (κ lam : ℝ) :
    deriv (cut κ lam) = fun t => -(κ * deriv Real.smoothTransition (1 - κ * (t - lam))) := by
  funext t
  have := ((contDiff_st3.differentiable (by norm_num)) (1 - κ * (t - lam))).hasDerivAt.comp t
    (hasDerivAt_affine κ lam t)
  rw [show cut κ lam = Real.smoothTransition ∘ fun t => 1 - κ * (t - lam) from rfl, this.deriv]; ring

lemma deriv_deriv_cut (κ lam t : ℝ) :
    deriv (deriv (cut κ lam)) t = κ * κ * deriv (deriv Real.smoothTransition) (1 - κ * (t - lam)) := by
  rw [deriv_cut]
  have := (((contDiff_dst.differentiable (by norm_num)) (1 - κ * (t - lam))).hasDerivAt.comp t
    (hasDerivAt_affine κ lam t)).const_mul κ |>.fun_neg
  rw [show (fun t => -(κ * deriv Real.smoothTransition (1 - κ * (t - lam)))) =
    fun t => -(κ * (deriv Real.smoothTransition ∘ fun t => 1 - κ * (t - lam)) t) from rfl, this.deriv]; ring

lemma cut_bounds (κ : ℝ) : ∃ M, ∀ lam t, |deriv (cut κ lam) t| ≤ M ∧ |deriv (deriv (cut κ lam)) t| ≤ M := by
  obtain ⟨B, hB⟩ := st_bounds
  refine ⟨|κ| * B + κ * κ * B, fun lam t => ?_⟩
  have b1 := (hB (1 - κ * (t - lam))).1
  have b2 := (hB (1 - κ * (t - lam))).2
  have hB0 : 0 ≤ B := (abs_nonneg _).trans b1
  constructor
  · rw [deriv_cut, abs_neg, abs_mul]
    nlinarith [mul_le_mul_of_nonneg_left b1 (abs_nonneg κ), mul_self_nonneg κ]
  · rw [deriv_deriv_cut, abs_mul, abs_mul_self]
    nlinarith [mul_le_mul_of_nonneg_left b2 (mul_self_nonneg κ), abs_nonneg κ]

lemma contDiff_cut (κ lam : ℝ) : ContDiff ℝ 2 (cut κ lam) :=
  (contDiff_st3.of_le (by norm_num)).comp (contDiff_const.sub (contDiff_const.mul (contDiff_id.sub contDiff_const)))

lemma cut_nonneg (κ lam t : ℝ) : 0 ≤ cut κ lam t := Real.smoothTransition.nonneg _

lemma cut_le_one (κ lam t : ℝ) : cut κ lam t ≤ 1 := Real.smoothTransition.le_one _

lemma antitone_cut {κ : ℝ} (hκ : 0 ≤ κ) (lam : ℝ) : Antitone (cut κ lam) := fun s t hst =>
  Real.smoothTransition.monotone (by nlinarith)

lemma cut_eq_one {κ lam t : ℝ} (hκ : 0 ≤ κ) (ht : t ≤ lam) : cut κ lam t = 1 :=
  Real.smoothTransition.one_of_one_le (by nlinarith)

lemma cut_eq_zero {κ lam t : ℝ} (ht : 1 ≤ κ * (t - lam)) : cut κ lam t = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

end Cut

/-! ### Gordon's inequality in probability form -/

section Prob

variable {m : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] (r : Fin m → ι)

lemma pF_ind {h : Fin m → ℝ → ℝ} (lam x : Fin m → ℝ)
    (hx : ∀ c, h c (x c) = if x c ≤ lam c then 1 else 0) :
    pF r h x = if ∀ i, ∃ a, r a = i ∧ lam a < x a then 1 else 0 := by
  unfold pF pQ
  simp_rw [hx, Finset.prod_boole]
  split_ifs with H
  · refine Finset.prod_eq_one fun i _ => ?_
    obtain ⟨a, ha, hlt⟩ := H i
    rw [if_neg fun hall => (not_le.2 hlt) (hall a ((mem_rowF r).2 ha))]; ring
  · push_neg at H
    obtain ⟨i, hi⟩ := H
    exact Finset.prod_eq_zero (mem_univ i)
      (by rw [if_pos fun c hc => hi c ((mem_rowF r).1 hc)]; ring)

lemma ev_cut (lam y : Fin m → ℝ) :
    ∀ᶠ k : ℕ in atTop, ∀ c, cut (k + 1) (lam c) (y c) = if y c ≤ lam c then 1 else 0 := by
  refine Filter.eventually_all.2 fun c => ?_
  by_cases hy : y c ≤ lam c
  · exact Filter.Eventually.of_forall fun k => by rw [if_pos hy]; exact cut_eq_one (by positivity) hy
  · push_neg at hy
    have hd : 0 < y c - lam c := by linarith
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / (y c - lam c))
    refine Filter.eventually_atTop.2 ⟨N, fun k hk => ?_⟩
    rw [if_neg (not_le.2 hy)]
    apply cut_eq_zero
    have h1 : 1 < (N:ℝ) * (y c - lam c) := (div_lt_iff₀ hd).1 hN
    have h2 : (N:ℝ) ≤ k := Nat.cast_le.2 hk
    nlinarith

lemma tendsto_pF {n : ℕ} (lam : Fin m → ℝ) (C : Matrix (Fin m) (Fin (n + 1)) ℝ) :
    Tendsto (fun k : ℕ => ∫ x, pF r (fun c => cut (k + 1) (lam c)) (C *ᵥ x) ∂(gaussPi (n + 1))) atTop
      (𝓝 ((gaussPi (n + 1)).real {x | ∀ i, ∃ a, r a = i ∧ lam a < (C *ᵥ x) a})) := by
  have hm : ∀ a, Measurable fun x : Fin (n + 1) → ℝ => (C *ᵥ x) a := fun a =>
    ((continuous_apply a).comp (Continuous.matrix_mulVec continuous_const continuous_id)).measurable
  have hE : MeasurableSet {x : Fin (n + 1) → ℝ | ∀ i, ∃ a, r a = i ∧ lam a < (C *ᵥ x) a} :=
    measurableSet_setOf.2 (Measurable.forall fun i => Measurable.exists fun a =>
      measurable_const.and (measurableSet_setOf.1 (measurableSet_lt measurable_const (hm a))))
  rw [← integral_indicator_one hE]
  refine tendsto_integral_of_dominated_convergence (fun _ => (1:ℝ)) (fun k => ?_) (integrable_const 1)
    (fun k => ae_of_all _ fun x => ?_) (ae_of_all _ fun x => ?_)
  · exact ((contDiff_pF r (fun c => contDiff_cut _ _)).continuous.comp
      (Continuous.matrix_mulVec continuous_const continuous_id)).aestronglyMeasurable
  · rw [Real.norm_eq_abs]
    exact abs_pF_le r (fun c t => cut_nonneg _ _ t) (fun c t => cut_le_one _ _ t) _
  · refine tendsto_const_nhds.congr' ((ev_cut lam (C *ᵥ x)).mono fun k hk => ?_)
    show _ = pF r (fun c => cut (k + 1) (lam c)) (C *ᵥ x)
    rw [pF_ind r lam (C *ᵥ x) hk, Set.indicator_apply]
    simp only [Set.mem_setOf_eq, Pi.one_apply]

/-- **Gordon's inequality, probability form** (Gordon 1985). Under the covariance conditions of
`gordon_minmax`, for all thresholds `λ`:
`P(∀ i, ∃ a, r a = i ∧ X_a > λ_a) ≤ P(∀ i, ∃ a, r a = i ∧ Y_a > λ_a)`. -/
theorem gordon_prob {n : ℕ} (lam : Fin m → ℝ) (A B : Matrix (Fin m) (Fin (n + 1)) ℝ)
    (hdiag : ∀ a, ∑ i, A a i * A a i = ∑ i, B a i * B a i)
    (hsame : ∀ a b, a ≠ b → r a = r b → ∑ i, B a i * B b i ≤ ∑ i, A a i * A b i)
    (hdiff : ∀ a b, r a ≠ r b → ∑ i, A a i * A b i ≤ ∑ i, B a i * B b i) :
    (gaussPi (n + 1)).real {x | ∀ i, ∃ a, r a = i ∧ lam a < (A *ᵥ x) a} ≤
      (gaussPi (n + 1)).real {x | ∀ i, ∃ a, r a = i ∧ lam a < (B *ᵥ x) a} := by
  refine le_of_tendsto_of_tendsto' (tendsto_pF r lam A) (tendsto_pF r lam B) fun k => ?_
  obtain ⟨M, hM⟩ := cut_bounds ((k:ℝ) + 1)
  exact gordon_prod r (fun c => contDiff_cut _ _) (fun c t => cut_nonneg _ _ t) (fun c t => cut_le_one _ _ t)
    (fun c => antitone_cut (by positivity) _) (fun c t => (hM _ t).1) (fun c t => (hM _ t).2)
    A B hdiag hsame hdiff

/-- **Gordon's inequality for the min–max, probability form**: `P(mm X > c) ≤ P(mm Y > c)`. -/
theorem gordon_prob_mm (hr : Function.Surjective r) [Nonempty ι] {n : ℕ} (c : ℝ)
    (A B : Matrix (Fin m) (Fin (n + 1)) ℝ)
    (hdiag : ∀ a, ∑ i, A a i * A a i = ∑ i, B a i * B a i)
    (hsame : ∀ a b, a ≠ b → r a = r b → ∑ i, B a i * B b i ≤ ∑ i, A a i * A b i)
    (hdiff : ∀ a b, r a ≠ r b → ∑ i, A a i * A b i ≤ ∑ i, B a i * B b i) :
    (gaussPi (n + 1)).real {x | c < mmF hr (A *ᵥ x)} ≤ (gaussPi (n + 1)).real {x | c < mmF hr (B *ᵥ x)} := by
  have e : ∀ y : Fin m → ℝ, c < mmF hr y ↔ ∀ i, ∃ a, r a = i ∧ (fun _ => c) a < y a := by
    intro y
    unfold mmF rowMax
    simp only [Finset.lt_inf'_iff, Finset.lt_sup'_iff, mem_univ, true_implies, mem_rowF]
  simp_rw [e]
  exact gordon_prob r (fun _ => c) A B hdiag hsame hdiff

/-! ### Gordon's min–max theorem: primary versus auxiliary problem -/

/-- `A` with its last column (the coordinate `γ`) set to zero. -/
def dropLast {N : ℕ} (A : Matrix (Fin m) (Fin (N + 1)) ℝ) : Matrix (Fin m) (Fin (N + 1)) ℝ :=
  fun a j => if j = Fin.last N then 0 else A a j

omit [Fintype ι] [DecidableEq ι] in
lemma mulVec_eq_dropLast {N : ℕ} (A : Matrix (Fin m) (Fin (N + 1)) ℝ) (x : Fin (N + 1) → ℝ) (a : Fin m) :
    (A *ᵥ x) a = (dropLast A *ᵥ x) a + A a (Fin.last N) * x (Fin.last N) := by
  simp only [mulVec, dotProduct, dropLast, Fin.sum_univ_castSucc, Fin.castSucc_ne_last, ite_false, ite_true,
    zero_mul, add_zero]

omit [Fintype ι] [DecidableEq ι] in
lemma dropLast_insertNth {N : ℕ} (A : Matrix (Fin m) (Fin (N + 1)) ℝ) (x : Fin (N + 1) → ℝ) (t : ℝ) :
    dropLast A *ᵥ (Fin.insertNth (Fin.last N) t fun j => x (Fin.castSucc j)) = dropLast A *ᵥ x := by
  funext a
  simp only [mulVec, dotProduct, dropLast, Fin.sum_univ_castSucc, Fin.castSucc_ne_last, ite_false, ite_true,
    zero_mul, add_zero, Fin.insertNth_last', Fin.snoc_castSucc]

lemma mmF_mono (hr : Function.Surjective r) [Nonempty ι] {x y : Fin m → ℝ} (hxy : ∀ a, x a ≤ y a) :
    mmF hr x ≤ mmF hr y := by
  unfold mmF
  refine Finset.le_inf' _ _ fun i _ => (Finset.inf'_le _ (mem_univ i)).trans ?_
  unfold rowMax
  exact Finset.sup'_le _ _ fun a ha => (hxy a).trans (Finset.le_sup' y ha)

lemma lt_mmF_iff (hr : Function.Surjective r) [Nonempty ι] (ψ y : Fin m → ℝ) (c : ℝ) :
    c < mmF hr (y + ψ) ↔ ∀ i, ∃ a, r a = i ∧ c - ψ a < y a := by
  unfold mmF rowMax
  simp only [Finset.lt_inf'_iff, Finset.lt_sup'_iff, mem_univ, true_implies, mem_rowF, Pi.add_apply,
    sub_lt_iff_lt_add]

lemma measurableSet_rows {n : ℕ} (lam : Fin m → ℝ) (C : Matrix (Fin m) (Fin n) ℝ) :
    MeasurableSet {x : Fin n → ℝ | ∀ i, ∃ a, r a = i ∧ lam a < (C *ᵥ x) a} := by
  have hm : ∀ a, Measurable fun x : Fin n → ℝ => (C *ᵥ x) a := fun a =>
    ((continuous_apply a).comp (Continuous.matrix_mulVec continuous_const continuous_id)).measurable
  exact measurableSet_setOf.2 (Measurable.forall fun i => Measurable.exists fun a =>
    measurable_const.and (measurableSet_setOf.1 (measurableSet_lt measurable_const (hm a))))

lemma half_le_gauss_Iic : (1:ℝ) / 2 ≤ (gaussianReal 0 1).real (Set.Iic 0) := by
  have hsym : (gaussianReal 0 1).real (Set.Ici 0) = (gaussianReal 0 1).real (Set.Iic 0) := by
    have hm : (gaussianReal 0 1).map (fun x => -x) = gaussianReal 0 1 := by
      rw [gaussianReal_map_neg, neg_zero]
    have : Set.Ici (0:ℝ) = (fun x : ℝ => -x) ⁻¹' Set.Iic 0 := by ext x; simp
    rw [this, ← map_measureReal_apply (by fun_prop) measurableSet_Iic, hm]
  have hu := measureReal_union_le (μ := gaussianReal 0 1) (Set.Iic (0:ℝ)) (Set.Ici 0)
  rw [Set.Iic_union_Ici, probReal_univ, hsym] at hu
  linarith

/-- **Gordon's min–max theorem, finite form.** Let `X = A g` and `Y = B g` with `g` standard Gaussian, and
let the last coordinate `γ = g_last` enter `X` with a nonnegative weight: `X_a = X⁰_a + w_a γ`, `w_a ≥ 0`, where
`X⁰ = (dropLast A) g` does not involve `γ`. Assume `E X_a² = E Y_a²`, `E X_aX_b ≤ E Y_aY_b` for distinct `a, b` in one
row and `E X_aX_b ≥ E Y_aY_b` across rows. Then for every deterministic `ψ` and every `c`,
`P(min_i max_{r a = i} (X⁰_a + ψ_a) ≤ c) ≤ 2 P(min_i max_{r a = i} (Y_a + ψ_a) ≤ c)`. -/
theorem gordon_po_ao (hr : Function.Surjective r) [Nonempty ι] {N : ℕ} (ψ : Fin m → ℝ) (c : ℝ)
    (A B : Matrix (Fin m) (Fin (N + 1)) ℝ) (hw : ∀ a, 0 ≤ A a (Fin.last N))
    (hdiag : ∀ a, ∑ i, B a i * B a i = ∑ i, A a i * A a i)
    (hsame : ∀ a b, a ≠ b → r a = r b → ∑ i, A a i * A b i ≤ ∑ i, B a i * B b i)
    (hdiff : ∀ a b, r a ≠ r b → ∑ i, B a i * B b i ≤ ∑ i, A a i * A b i) :
    (gaussPi (N + 1)).real {x | mmF hr (dropLast A *ᵥ x + ψ) ≤ c} ≤
      2 * (gaussPi (N + 1)).real {x | mmF hr (B *ᵥ x + ψ) ≤ c} := by
  set μ := gaussPi (N + 1)
  -- the comparison `P(mm(X + ψ) ≤ c) ≤ P(mm(Y + ψ) ≤ c)`
  have compl : ∀ C : Matrix (Fin m) (Fin (N + 1)) ℝ, {x | mmF hr (C *ᵥ x + ψ) ≤ c} =
      {x : Fin (N + 1) → ℝ | ∀ i, ∃ a, r a = i ∧ c - ψ a < (C *ᵥ x) a}ᶜ := fun C => by
    ext x; simp only [Set.mem_setOf_eq, Set.mem_compl_iff, ← lt_mmF_iff r hr, not_lt]
  have key : μ.real {x | mmF hr (A *ᵥ x + ψ) ≤ c} ≤ μ.real {x | mmF hr (B *ᵥ x + ψ) ≤ c} := by
    have g := gordon_prob r (fun a => c - ψ a) B A hdiag hsame hdiff
    rw [compl A, compl B, probReal_compl_eq_one_sub (measurableSet_rows r _ A),
      probReal_compl_eq_one_sub (measurableSet_rows r _ B)]
    linarith
  -- `{mm(X⁰ + ψ) ≤ c} ∩ {γ ≤ 0} ⊆ {mm(X + ψ) ≤ c}`
  set E0 := {x : Fin (N + 1) → ℝ | mmF hr (dropLast A *ᵥ x + ψ) ≤ c}
  have hsub : E0 ∩ {x | x (Fin.last N) ≤ 0} ⊆ {x | mmF hr (A *ᵥ x + ψ) ≤ c} := fun x ⟨h1, h2⟩ =>
    (mmF_mono r hr fun a => by
      simp only [Pi.add_apply, mulVec_eq_dropLast A x a]
      nlinarith [hw a, mul_nonpos_of_nonneg_of_nonpos (hw a) (h2 : x (Fin.last N) ≤ 0)]).trans h1
  -- independence of `γ`
  set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (N + 1) => ℝ) (Fin.last N)
  have hmp : MeasurePreserving e μ ((gaussianReal 0 1).prod (gaussPi N)) :=
    measurePreserving_piFinSuccAbove (fun _ => gaussianReal 0 1) (Fin.last N)
  have hcont : Continuous fun x : Fin (N + 1) → ℝ => mmF hr (dropLast A *ᵥ x + ψ) :=
    (continuous_mmF hr).comp ((Continuous.matrix_mulVec continuous_const continuous_id).add continuous_const)
  have hE0 : MeasurableSet E0 := measurableSet_le hcont.measurable measurable_const
  set S := {y : Fin N → ℝ | e.symm (0, y) ∈ E0}
  have hS : MeasurableSet S := (e.symm.measurable.comp (measurable_const.prodMk measurable_id)) hE0
  have hmem : ∀ x, x ∈ E0 ↔ (e x).2 ∈ S := fun x => by
    have h2' : (e x).2 = fun j => x (Fin.castSucc j) := by
      funext j; show x (Fin.succAbove (Fin.last N) j) = _; rw [Fin.succAbove_last]
    show x ∈ E0 ↔ e.symm (0, (e x).2) ∈ E0
    rw [h2']
    show _ ↔ mmF hr (dropLast A *ᵥ (Fin.insertNth (Fin.last N) 0 fun j => x (Fin.castSucc j)) + ψ) ≤ c
    rw [dropLast_insertNth]; rfl
  have h1 : E0 = e ⁻¹' (Set.univ ×ˢ S) := by ext x; simp [hmem x]
  have h2 : E0 ∩ {x | x (Fin.last N) ≤ 0} = e ⁻¹' (Set.Iic 0 ×ˢ S) := by
    ext x; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_prod, Set.mem_Iic, Set.mem_setOf_eq, hmem x]
    constructor
    · rintro ⟨a, b⟩; exact ⟨b, a⟩
    · rintro ⟨a, b⟩; exact ⟨b, a⟩
  have hprod : μ.real (E0 ∩ {x | x (Fin.last N) ≤ 0}) = (gaussianReal 0 1).real (Set.Iic 0) * μ.real E0 := by
    rw [h2, h1, measureReal_def, measureReal_def, measureReal_def,
      hmp.measure_preimage (measurableSet_Iic.prod hS).nullMeasurableSet,
      hmp.measure_preimage (MeasurableSet.univ.prod hS).nullMeasurableSet, Measure.prod_prod, Measure.prod_prod,
      measure_univ, one_mul, ENNReal.toReal_mul]
  have hhalf := half_le_gauss_Iic
  have hmono := measureReal_mono (μ := μ) hsub
  have hE0nn : 0 ≤ μ.real E0 := measureReal_nonneg
  nlinarith

end Prob

end FrozenCGMT.Gauss
