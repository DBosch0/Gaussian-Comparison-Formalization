/-
**`lem:mask`, the covariance formula.** With `X` having independent `N(0, v)` entries (`v = 1/p` in the paper),
`E Z_B(L,R) Z_B(L',R') = v Σ_{i,j} Σ_{a,b} (B_a)_{ij}(B_b)_{ij} L_{ia}L'_{ib}R_{ja}R'_{jb}` (`maskedForm_cov`). The
coordinate covariance `E X_e X_{e'} = v·[e = e']` is `cov_coord`.
-/
import FrozenCGMT.Mask

open MeasureTheory ProbabilityTheory Finset
open scoped NNReal

set_option linter.unusedSectionVars false

namespace FrozenCGMT

variable {ι κ α : Type*} [Fintype ι] [Fintype κ] [Fintype α] [DecidableEq ι] [DecidableEq κ]

section Cov

variable {E : Type*} [Fintype E] [DecidableEq E] (v : ℝ≥0)

/-- The product of centred Gaussians `N(0, v)` on `E → ℝ`. -/
noncomputable abbrev gaussV : Measure (E → ℝ) := Measure.pi fun _ => gaussianReal 0 v

lemma memLp_coord (e : E) : MemLp (fun x : E → ℝ => x e) 2 (gaussV v) :=
  (memLp_id_gaussianReal (μ := 0) (v := v) 2).comp_measurePreserving
    (measurePreserving_eval (fun _ : E => gaussianReal 0 v) e)

lemma integrable_coord_mul (e e' : E) : Integrable (fun x : E → ℝ => x e * x e') (gaussV v) :=
  (memLp_coord v e).integrable_mul (memLp_coord v e')

lemma cov_coord (e e' : E) : ∫ x, x e * x e' ∂(gaussV v) = if e = e' then (v : ℝ) else 0 := by
  split_ifs with h
  · subst h
    have mp := measurePreserving_eval (fun _ : E => gaussianReal 0 v) e
    have hm := integral_map (μ := gaussV v) mp.measurable.aemeasurable (f := fun t : ℝ => t * t)
      (by rw [mp.map_eq]; fun_prop)
    rw [mp.map_eq] at hm
    have hv := variance_eq_sub (memLp_id_gaussianReal (μ := 0) (v := v) 2)
    have h0 : ∫ t, id t ∂(gaussianReal 0 v) = 0 := integral_id_gaussianReal
    rw [variance_id_gaussianReal, h0] at hv
    have h2 : ∫ t, (id ^ 2 : ℝ → ℝ) t ∂(gaussianReal 0 v) = ∫ t, t * t ∂(gaussianReal 0 v) := by
      congr 1; ext t; simp [sq]
    rw [← hm, ← h2]
    linarith
  · set f : E → ℝ → ℝ := fun i t => if i = e ∨ i = e' then t else 1
    have hprod : ∀ x : E → ℝ, ∏ i, f i (x i) = x e * x e' := fun x => by
      rw [Finset.prod_eq_mul e e' h (fun c _ hc => by simp [f, hc.1, hc.2]) (by simp) (by simp)]
      simp [f]
    have := integral_fintype_prod_eq_prod (μ := fun _ : E => gaussianReal 0 v) f
    simp only [hprod] at this
    rw [this, Finset.prod_eq_mul e e' h (fun c _ hc => by simp [f, hc.1, hc.2]) (by simp) (by simp)]
    simp [f, integral_id_gaussianReal]

end Cov

/-- `Z_B` as a linear form in the entries of `X`. -/
lemma maskedForm_eq_sum (B : α → Matrix ι κ ℝ) (X : Matrix ι κ ℝ) (L : Matrix ι α ℝ) (R : Matrix κ α ℝ) :
    maskedForm B X L R = ∑ e : ι × κ, (∑ a, L e.1 a * B a e.1 e.2 * R e.2 a) * X e.1 e.2 := by
  rw [Fintype.sum_prod_type]
  simp only [maskedForm, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun a _ => by ring

/-- **`lem:mask`, covariance**: `E Z_B(L,R) Z_B(L',R') = v Σ_{ij} Σ_{ab} (B_a)_{ij}(B_b)_{ij} L_{ia}L'_{ib}R_{ja}R'_{jb}`. -/
theorem maskedForm_cov (v : ℝ≥0) (B : α → Matrix ι κ ℝ) (L L' : Matrix ι α ℝ) (R R' : Matrix κ α ℝ) :
    ∫ x, maskedForm B (Matrix.of fun i j => x (i, j)) L R * maskedForm B (Matrix.of fun i j => x (i, j)) L' R' ∂(gaussV v) =
      v * ∑ i, ∑ j, ∑ a, ∑ b, B a i j * B b i j * L i a * L' i b * R j a * R' j b := by
  set c : ι × κ → ℝ := fun e => ∑ a, L e.1 a * B a e.1 e.2 * R e.2 a
  set c' : ι × κ → ℝ := fun e => ∑ a, L' e.1 a * B a e.1 e.2 * R' e.2 a
  have hZ : ∀ x : ι × κ → ℝ, maskedForm B (Matrix.of fun i j => x (i, j)) L R * maskedForm B (Matrix.of fun i j => x (i, j)) L' R' =
      ∑ e, ∑ e', c e * c' e' * (x e * x e') := fun x => by
    rw [maskedForm_eq_sum, maskedForm_eq_sum, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun e' _ => by
      simp only [c, c', Matrix.of_apply]; ring
  simp_rw [hZ]
  rw [integral_finsetSum _ fun e _ => integrable_finsetSum _ fun e' _ =>
    (integrable_coord_mul v e e').const_mul _]
  simp_rw [integral_finsetSum _ fun e' _ => (integrable_coord_mul v _ e').const_mul _, integral_const_mul,
    cov_coord, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  rw [Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [c, c', Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

end FrozenCGMT
