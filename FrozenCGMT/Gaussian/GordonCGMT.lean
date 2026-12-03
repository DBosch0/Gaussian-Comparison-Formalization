/-
**Gordon's Gaussian min–max theorem** in its classical form (Gordon 1988; Thrampoulidis–Oymak–Hassibi 2015,
Theorem 3(i)), for finite index sets.

Let `G ∈ ℝ^{n×p}`, `g ∈ ℝ^p`, `h ∈ ℝ^n` be independent standard Gaussians, here coordinates of one standard
Gaussian vector `x` (`iG`, `ig`, `ih`). For finite families `v_k ∈ ℝ^p` (min), `u_l ∈ ℝ^n` (max) and deterministic
`ψ_{kl}`, put
  `Φ = min_k max_l [u_lᵀ G v_k + ψ_{kl}]`,  `φ = min_k max_l [‖u_l‖ gᵀv_k + ‖v_k‖ hᵀu_l + ψ_{kl}]`.
Then `P(Φ ≤ c) ≤ 2 P(φ ≤ c)` for every `c` (`gordon_cgmt`). This is `gordon_po_ao` with
`X_{kl} = u_lᵀGv_k + ‖u_l‖‖v_k‖γ`, `Y_{kl} = ‖u_l‖gᵀv_k + ‖v_k‖hᵀu_l`, for which
`E X X' − E Y Y' = (‖u‖‖u'‖ − ⟨u,u'⟩)(‖v‖‖v'‖ − ⟨v,v'⟩)`, `≥ 0` and `= 0` when `v = v'`.
-/
import FrozenCGMT.Gaussian.GordonProb

open MeasureTheory ProbabilityTheory Real Finset Matrix

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace FrozenCGMT.Gauss

section CGMT

/-- The Euclidean norm. -/
noncomputable def enrm {d : ℕ} (u : Fin d → ℝ) : ℝ := √(∑ i, u i ^ 2)

lemma enrm_nonneg {d : ℕ} (u : Fin d → ℝ) : 0 ≤ enrm u := Real.sqrt_nonneg _

lemma enrm_mul_self {d : ℕ} (u : Fin d → ℝ) : enrm u * enrm u = ∑ i, u i * u i := by
  unfold enrm
  rw [Real.mul_self_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)]
  simp_rw [sq]

lemma inner_le_enrm {d : ℕ} (u u' : Fin d → ℝ) : ∑ i, u i * u' i ≤ enrm u * enrm u' :=
  Real.sum_mul_le_sqrt_mul_sqrt _ u u'

variable {n p : ℕ}

/-- Coordinates of `G_{ij}`, `g_j`, `h_i` and `γ` in `Fin (n p + p + n + 1)`. -/
def iG (i : Fin n) (j : Fin p) : Fin (n * p + p + n + 1) :=
  Fin.castSucc (Fin.castAdd n (Fin.castAdd p (finProdFinEquiv (i, j))))

def ig (n : ℕ) {p : ℕ} (j : Fin p) : Fin (n * p + p + n + 1) := Fin.castSucc (Fin.castAdd n (Fin.natAdd (n * p) j))

def ih {n : ℕ} (p : ℕ) (i : Fin n) : Fin (n * p + p + n + 1) := Fin.castSucc (Fin.natAdd (n * p + p) i)

/-- A vector on `Fin (n p + p + n + 1)` from its `G`, `g`, `h` and `γ` blocks. -/
def rowVec (fG : Fin n → Fin p → ℝ) (fg : Fin p → ℝ) (fh : Fin n → ℝ) (fγ : ℝ) : Fin (n * p + p + n + 1) → ℝ :=
  Fin.snoc (α := fun _ => ℝ)
    (Fin.append (Fin.append (fun q => fG (finProdFinEquiv.symm q).1 (finProdFinEquiv.symm q).2) fg) fh) fγ

@[simp] lemma rowVec_iG (fG fg fh fγ) (i : Fin n) (j : Fin p) : rowVec fG fg fh fγ (iG i j) = fG i j := by
  simp only [rowVec, iG, Fin.snoc_castSucc, Fin.append_left, Equiv.symm_apply_apply]
@[simp] lemma rowVec_ig (fG fg fh fγ) (j : Fin p) : rowVec (n := n) fG fg fh fγ (ig n j) = fg j := by
  simp only [rowVec, ig, Fin.snoc_castSucc, Fin.append_left, Fin.append_right]
@[simp] lemma rowVec_ih (fG fg fh fγ) (i : Fin n) : rowVec (p := p) fG fg fh fγ (ih p i) = fh i := by
  simp only [rowVec, ih, Fin.snoc_castSucc, Fin.append_right]
@[simp] lemma rowVec_last (fG fg fh fγ) : rowVec (n := n) (p := p) fG fg fh fγ (Fin.last _) = fγ := by
  simp only [rowVec, Fin.snoc_last]

lemma sum_rowVec (fG : Fin n → Fin p → ℝ) (fg fh fγ) (y : Fin (n * p + p + n + 1) → ℝ) :
    ∑ j, rowVec fG fg fh fγ j * y j = ∑ i, ∑ j, fG i j * y (iG i j) + ∑ j, fg j * y (ig n j) +
      ∑ i, fh i * y (ih p i) + fγ * y (Fin.last _) := by
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_add, Fin.sum_univ_add]
  simp only [rowVec, Fin.snoc_castSucc, Fin.snoc_last, Fin.append_left, Fin.append_right]
  rw [← (finProdFinEquiv (m := n) (n := p)).sum_comp, Fintype.sum_prod_type]
  simp only [Equiv.symm_apply_apply, iG, ig, ih]

/-- `min_k max_l F_{kl}`. -/
noncomputable def mm2 {K L : ℕ} [NeZero K] [NeZero L] (F : Fin K → Fin L → ℝ) : ℝ :=
  univ.inf' univ_nonempty fun k => univ.sup' univ_nonempty fun l => F k l

variable {K L : ℕ} [NeZero K] [NeZero L]

/-- The row label `a = (k, l) ↦ k`. -/
def rowK (a : Fin (K * L)) : Fin K := (finProdFinEquiv.symm a).1

lemma rowK_surj : Function.Surjective (rowK (K := K) (L := L)) := fun k =>
  ⟨finProdFinEquiv (k, 0), by simp [rowK]⟩

lemma mmF_eq_mm2 (y : Fin (K * L) → ℝ) :
    mmF (rowK_surj (K := K) (L := L)) y = mm2 fun k l => y (finProdFinEquiv (k, l)) := by
  unfold mmF mm2 rowMax
  congr 1; funext k
  apply le_antisymm
  · refine Finset.sup'_le _ _ fun a ha => ?_
    have hk : (finProdFinEquiv.symm a).1 = k := (mem_rowF _).1 ha
    have := Finset.le_sup' (fun l => y (finProdFinEquiv (k, l))) (mem_univ (finProdFinEquiv.symm a).2)
    convert this
    rw [← hk, Prod.mk.eta, Equiv.apply_symm_apply]
  · refine Finset.sup'_le _ _ fun l _ => ?_
    exact Finset.le_sup' y ((mem_rowF _).2 (by simp [rowK]))

/-- **Gordon's min–max theorem** (finite index sets): `P(Φ ≤ c) ≤ 2 P(φ ≤ c)`. -/
theorem gordon_cgmt (u : Fin L → Fin n → ℝ) (v : Fin K → Fin p → ℝ) (ψ : Fin K → Fin L → ℝ) (c : ℝ) :
    (gaussPi (n * p + p + n + 1)).real
        {x | mm2 (fun k l => ∑ i, ∑ j, u l i * x (iG i j) * v k j + ψ k l) ≤ c} ≤
      2 * (gaussPi (n * p + p + n + 1)).real
        {x | mm2 (fun k l => enrm (u l) * ∑ j, x (ig n j) * v k j +
          enrm (v k) * ∑ i, x (ih p i) * u l i + ψ k l) ≤ c} := by
  let A : Matrix (Fin (K * L)) (Fin (n * p + p + n + 1)) ℝ := fun a =>
    rowVec (fun i j => u ((finProdFinEquiv (m := K) (n := L)).symm a).2 i * v ((finProdFinEquiv (m := K) (n := L)).symm a).1 j) 0 0 (enrm (u ((finProdFinEquiv (m := K) (n := L)).symm a).2) * enrm (v ((finProdFinEquiv (m := K) (n := L)).symm a).1))
  let B : Matrix (Fin (K * L)) (Fin (n * p + p + n + 1)) ℝ := fun a =>
    rowVec 0 (fun j => enrm (u ((finProdFinEquiv (m := K) (n := L)).symm a).2) * v ((finProdFinEquiv (m := K) (n := L)).symm a).1 j) (fun i => enrm (v ((finProdFinEquiv (m := K) (n := L)).symm a).1) * u ((finProdFinEquiv (m := K) (n := L)).symm a).2 i) 0
  let ψ' : Fin (K * L) → ℝ := fun a => ψ ((finProdFinEquiv (m := K) (n := L)).symm a).1 ((finProdFinEquiv (m := K) (n := L)).symm a).2
  -- covariances
  have ip : ∀ (f g : Fin n → Fin p → ℝ), ∑ i, ∑ j, f i j * g i j = ∑ i, ∑ j, f i j * g i j := fun _ _ => rfl
  have cAA : ∀ a b, ∑ i, A a i * A b i =
      (∑ i, u ((finProdFinEquiv (m := K) (n := L)).symm a).2 i * u ((finProdFinEquiv (m := K) (n := L)).symm b).2 i) * (∑ j, v ((finProdFinEquiv (m := K) (n := L)).symm a).1 j * v ((finProdFinEquiv (m := K) (n := L)).symm b).1 j) +
        enrm (u ((finProdFinEquiv (m := K) (n := L)).symm a).2) * enrm (v ((finProdFinEquiv (m := K) (n := L)).symm a).1) * (enrm (u ((finProdFinEquiv (m := K) (n := L)).symm b).2) * enrm (v ((finProdFinEquiv (m := K) (n := L)).symm b).1)) := by
    intro a b
    rw [sum_rowVec]
    simp only [A, rowVec_iG, rowVec_ig, rowVec_ih, rowVec_last, Pi.zero_apply, zero_mul, sum_const_zero, add_zero]
    rw [Finset.sum_mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have cBB : ∀ a b, ∑ i, B a i * B b i =
      enrm (u ((finProdFinEquiv (m := K) (n := L)).symm a).2) * enrm (u ((finProdFinEquiv (m := K) (n := L)).symm b).2) * (∑ j, v ((finProdFinEquiv (m := K) (n := L)).symm a).1 j * v ((finProdFinEquiv (m := K) (n := L)).symm b).1 j) +
        enrm (v ((finProdFinEquiv (m := K) (n := L)).symm a).1) * enrm (v ((finProdFinEquiv (m := K) (n := L)).symm b).1) * (∑ i, u ((finProdFinEquiv (m := K) (n := L)).symm a).2 i * u ((finProdFinEquiv (m := K) (n := L)).symm b).2 i) := by
    intro a b
    rw [sum_rowVec]
    simp only [B, rowVec_iG, rowVec_ig, rowVec_ih, rowVec_last, Pi.zero_apply, zero_mul, sum_const_zero,
      zero_add, mul_zero, add_zero, Finset.mul_sum]
    congr 1 <;> refine Finset.sum_congr rfl fun i _ => by ring
  have hw : ∀ a, 0 ≤ A a (Fin.last _) := fun a => by
    simp only [A, rowVec_last]; exact mul_nonneg (enrm_nonneg _) (enrm_nonneg _)
  have hdiag : ∀ a, ∑ i, B a i * B a i = ∑ i, A a i * A a i := fun a => by
    rw [cAA, cBB, ← enrm_mul_self, ← enrm_mul_self]; ring
  have hsame : ∀ a b, a ≠ b → rowK a = rowK b → ∑ i, A a i * A b i ≤ ∑ i, B a i * B b i := by
    intro a b _ hk
    simp only [rowK] at hk
    rw [cAA, cBB, ← hk, ← enrm_mul_self]; exact le_of_eq (by ring)
  have hdiff : ∀ a b, rowK a ≠ rowK b → ∑ i, B a i * B b i ≤ ∑ i, A a i * A b i := by
    intro a b _
    rw [cAA, cBB]
    have h1 := inner_le_enrm (u ((finProdFinEquiv (m := K) (n := L)).symm a).2) (u ((finProdFinEquiv (m := K) (n := L)).symm b).2)
    have h2 := inner_le_enrm (v ((finProdFinEquiv (m := K) (n := L)).symm a).1) (v ((finProdFinEquiv (m := K) (n := L)).symm b).1)
    nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2)]
  have G := gordon_po_ao rowK rowK_surj ψ' c A B hw hdiag hsame hdiff
  -- identify the two events
  have eA : ∀ x, mmF rowK_surj (dropLast A *ᵥ x + ψ') =
      mm2 (fun k l => ∑ i, ∑ j, u l i * x (iG i j) * v k j + ψ k l) := fun x => by
    rw [mmF_eq_mm2]
    congr 1; funext k l
    have := mulVec_eq_dropLast A x (finProdFinEquiv (k, l))
    simp only [Pi.add_apply, ψ', Equiv.symm_apply_apply]
    rw [show (dropLast A *ᵥ x) (finProdFinEquiv (k, l)) = (A *ᵥ x) (finProdFinEquiv (k, l)) - A (finProdFinEquiv (k, l)) (Fin.last _) * x (Fin.last _) by
      linarith]
    simp only [mulVec, dotProduct]
    rw [sum_rowVec]
    simp only [A, Equiv.symm_apply_apply, rowVec_last, Pi.zero_apply, zero_mul, sum_const_zero, add_zero]
    rw [add_sub_cancel_right]
    congr 1
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have eB : ∀ x, mmF rowK_surj (B *ᵥ x + ψ') = mm2 (fun k l => enrm (u l) * ∑ j, x (ig n j) * v k j +
      enrm (v k) * ∑ i, x (ih p i) * u l i + ψ k l) := fun x => by
    rw [mmF_eq_mm2]
    congr 1; funext k l
    simp only [Pi.add_apply, ψ', Equiv.symm_apply_apply, mulVec, dotProduct]
    rw [sum_rowVec]
    simp only [B, Equiv.symm_apply_apply, Pi.zero_apply, zero_mul, sum_const_zero, zero_add, add_zero,
      Finset.mul_sum]
    congr 1; congr 1 <;> refine Finset.sum_congr rfl fun i _ => by ring
  simp_rw [eA, eB] at G
  exact G

end CGMT

end FrozenCGMT.Gauss
