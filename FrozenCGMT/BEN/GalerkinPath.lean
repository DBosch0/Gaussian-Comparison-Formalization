/-
**`lem:galerkin` for the BEN action on its path space**, in weak form.

`dAct T z ζ` is the first variation of `𝓘_r` at `z`, with the sign of the max variables flipped (the monotone
operator of the paper, paired with `ζ`).
* `dAct_flow`: the gradient flow is a zero, `dAct T z ζ = 0` for every admissible `ζ`.
* `galerkin_path`: if `e = z_K − ẑ`, `δ = z − ẑ`, `dAct z_K e = dAct z e`, the derivative couplings
  `∫ δ_ρ·e_w'`, `∫ e_ρ·δ_w'` vanish and `δ_w(T) = 0`, then
  `μ/2 ∫|e|² + |e_w(T)|² ≤ (L + s)²/(2μ) ∫|δ|²`,
  where `ψ_i'`, `r'` are `μ`-monotone and `L`-Lipschitz and `‖X‖ ≤ s`.
-/
import FrozenCGMT.BEN.Principle

open MeasureTheory intervalIntegral Set

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace FrozenCGMT.BENP

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

namespace Path

/-- The difference of two paths. -/
def sub (z z' : Path ι κ) : Path ι κ :=
  ⟨fun j t => z.a j t - z'.a j t, fun i t => z.v2 i t - z'.v2 i t, fun i t => z.v1 i t - z'.v1 i t,
    fun j t => z.ρ j t - z'.ρ j t⟩

/-- `|z(t)|² = |w|² + |v₂|² + |v₁|² + |ρ|²`. -/
noncomputable def sq (z : Path ι κ) (t : ℝ) : ℝ :=
  ∑ j, z.w j t ^ 2 + ∑ i, z.v2 i t ^ 2 + ∑ i, z.v1 i t ^ 2 + ∑ j, z.ρ j t ^ 2

lemma sq_nonneg' (z : Path ι κ) (t : ℝ) : 0 ≤ z.sq t := by unfold sq; positivity

lemma Adm.sub {z z' : Path ι κ} {T : ℝ} (h : z.Adm T) (h' : z'.Adm T) : (z.sub z').Adm T :=
  ⟨fun j => (h.a j).sub (h'.a j), fun i => (h.v2 i).sub (h'.v2 i), fun i => (h.v1 i).sub (h'.v1 i),
    fun j => (h.ρ j).sub (h'.ρ j)⟩

lemma w_sub {z z' : Path ι κ} {T : ℝ} (hT : 0 < T) (h : z.Adm T) (h' : z'.Adm T) (j : κ) {t : ℝ}
    (ht : t ∈ Icc 0 T) : (z.sub z').w j t = z.w j t - z'.w j t := by
  have hsub : uIcc 0 t ⊆ uIcc 0 T := by
    rw [uIcc_of_le ht.1, uIcc_of_le hT.le]; exact Icc_subset_Icc_right ht.2
  exact intervalIntegral.integral_sub ((ii_memLp hT (h.a j)).mono_set hsub)
    ((ii_memLp hT (h'.a j)).mono_set hsub)

lemma int_sq {z : Path ι κ} {T : ℝ} (hT : 0 < T) (h : z.Adm T) : Integrable z.sq (μT T) :=
  (((integrable_finsetSum _ fun j _ => (memLp_prim hT (h.a j)).integrable_sq).add
    (integrable_finsetSum _ fun i _ => (h.v2 i).integrable_sq)).add
    (integrable_finsetSum _ fun i _ => (h.v1 i).integrable_sq)).add
    (integrable_finsetSum _ fun j _ => (h.ρ j).integrable_sq)

end Path

variable (X : ι → κ → ℝ) (ψ' : ι → ℝ → ℝ) (r' : ℝ → ℝ)

/-- `u · Xx`. -/
def bil (u : ι → ℝ) (x : κ → ℝ) : ℝ := ∑ i, u i * ∑ j, X i j * x j

/-- The non-derivative part of the first variation. -/
noncomputable def dlag0 (z ζ : Path ι κ) (t : ℝ) : ℝ :=
  bil X (fun i => z.v1 i t) (fun j => ζ.w j t) + bil X (fun i => ζ.v2 i t) (fun j => z.ρ j t)
    - bil X (fun i => ζ.v1 i t) (fun j => z.w j t) - bil X (fun i => z.v2 i t) (fun j => ζ.ρ j t)
    + (∑ j, r' (z.w j t) * ζ.w j t + ∑ i, ψ' i (z.v2 i t) * ζ.v2 i t
      + ∑ i, ψ' i (z.v1 i t) * ζ.v1 i t - ∑ j, r' (-z.ρ j t) * ζ.ρ j t)

/-- The derivative coupling `ρ·ζ_w' − ζ_ρ·w'`. -/
noncomputable def dcpl (z ζ : Path ι κ) (t : ℝ) : ℝ :=
  ∑ j, z.ρ j t * ζ.a j t - ∑ j, ζ.ρ j t * z.a j t

/-- The first variation of `𝓘_r` at `z`, with the sign of the max variables flipped. -/
noncomputable def dAct (T : ℝ) (z ζ : Path ι κ) : ℝ :=
  (∫ t in (0:ℝ)..T, (dlag0 X ψ' r' z ζ t + dcpl z ζ t)) + ∑ j, z.w j T * ζ.w j T

variable {X ψ' r'} {μ L s T : ℝ}

/-- `f` is `μ`-monotone and `L`-Lipschitz. -/
structure ML (f : ℝ → ℝ) (μ L : ℝ) : Prop where
  mono : ∀ a b, μ * (a - b) ^ 2 ≤ (f a - f b) * (a - b)
  lip : ∀ a b, |f a - f b| ≤ L * |a - b|

lemma ML.cont {f : ℝ → ℝ} (h : ML f μ L) : Continuous f := by
  refine (LipschitzWith.of_dist_le_mul (K := L.toNNReal) fun a b => ?_).continuous
  rw [Real.dist_eq, Real.dist_eq]
  exact (h.lip a b).trans (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal L) (abs_nonneg _))

lemma ML.memLp {f : ℝ → ℝ} (h : ML f μ L) {u : ℝ → ℝ} (hu : MemLp u 2 (μT T)) :
    MemLp (fun t => f (u t)) 2 (μT T) := by
  have h1 : MemLp (fun t => |f 0| + |L| * |u t|) 2 (μT T) :=
    (memLp_const |f 0|).add (hu.abs.const_mul |L|)
  refine h1.mono' (h.cont.comp_aestronglyMeasurable hu.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun t => ?_)
  have h2 := h.lip (u t) 0
  rw [sub_zero] at h2
  have h3 : |f (u t)| ≤ |f (u t) - f 0| + |f 0| := by
    have := abs_add_le (f (u t) - f 0) (f 0); simpa using this
  have h4 : L * |u t| ≤ |L| * |u t| := mul_le_mul_of_nonneg_right (le_abs_self L) (abs_nonneg _)
  rw [Real.norm_eq_abs]; linarith

lemma int_bil {u : ι → ℝ → ℝ} {x : κ → ℝ → ℝ} (hu : ∀ i, MemLp (u i) 2 (μT T))
    (hx : ∀ j, MemLp (x j) 2 (μT T)) :
    Integrable (fun t => bil X (fun i => u i t) (fun j => x j t)) (μT T) :=
  integrable_finsetSum _ fun i _ => (hu i).integrable_mul
    (memLp_finsetSum _ fun j _ => (hx j).const_mul (X i j))

lemma int_pair {τ : Type*} [Fintype τ] {f g : τ → ℝ → ℝ} (hf : ∀ j, MemLp (f j) 2 (μT T))
    (hg : ∀ j, MemLp (g j) 2 (μT T)) : Integrable (fun t => ∑ j, f j t * g j t) (μT T) :=
  integrable_finsetSum _ fun j _ => (hf j).integrable_mul (hg j)

lemma int_dlag0 (hψ : ∀ i, ML (ψ' i) μ L) (hr : ML r' μ L) (hT : 0 < T) {z ζ : Path ι κ} (hz : z.Adm T)
    (hζ : ζ.Adm T) : Integrable (dlag0 X ψ' r' z ζ) (μT T) := by
  have w1 : ∀ j, MemLp (z.w j) 2 (μT T) := fun j => memLp_prim hT (hz.a j)
  have w2 : ∀ j, MemLp (ζ.w j) 2 (μT T) := fun j => memLp_prim hT (hζ.a j)
  exact ((((int_bil hz.v1 w2).add (int_bil hζ.v2 hz.ρ)).sub (int_bil hζ.v1 w1)).sub (int_bil hz.v2 hζ.ρ)).add
    ((((int_pair (fun j => hr.memLp (w1 j)) w2).add
      (int_pair (fun i => (hψ i).memLp (hz.v2 i)) hζ.v2)).add
      (int_pair (fun i => (hψ i).memLp (hz.v1 i)) hζ.v1)).sub
      (int_pair (f := fun j t => r' (-z.ρ j t)) (fun j => hr.memLp (hz.ρ j).neg) hζ.ρ))

lemma int_dcpl {z ζ : Path ι κ} (hz : z.Adm T) (hζ : ζ.Adm T) : Integrable (dcpl z ζ) (μT T) :=
  (int_pair hz.ρ hζ.a).sub (int_pair hζ.ρ hz.a)

lemma bil_swap (u : ι → ℝ) (x : κ → ℝ) : bil X u x = ∑ j, (∑ i, X i j * u i) * x j := by
  rw [bil, swap]; exact Finset.sum_congr rfl fun j _ => mul_comm _ _

lemma bil_neg (u : ι → ℝ) (x : κ → ℝ) : bil X u (fun j => -x j) = -bil X u x := by
  simp only [bil, mul_neg, Finset.sum_neg_distrib]

/-- **The gradient flow is a zero of the operator.** -/
theorem dAct_flow (hT : 0 < T) {z ζ : Path ι κ} (hz : Flow X ψ' r' T z) (hζ : ζ.Adm T) :
    dAct X ψ' r' T z ζ = 0 := by
  have e : ∀ t ∈ Ioc 0 T, dlag0 X ψ' r' z ζ t + dcpl z ζ t =
      -∑ j, (z.a j t * prim (ζ.a j) t + prim (z.a j) t * ζ.a j t) := by
    intro t ht
    have hρ : (fun j => z.ρ j t) = fun j => -z.w j t := funext fun j => hz.ρw j t
    have b1 : bil X (fun i => z.v1 i t) (fun j => ζ.w j t) + ∑ j, r' (z.w j t) * ζ.w j t =
        -∑ j, z.a j t * ζ.w j t := by
      rw [bil_swap, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun j _ => by rw [hz.grad t ht j, hz.v12]; ring
    have b2 : bil X (fun i => ζ.v2 i t) (fun j => z.ρ j t) + ∑ i, ψ' i (z.v2 i t) * ζ.v2 i t = 0 := by
      rw [hρ, bil_neg, bil, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_eq_zero fun i _ => by rw [hz.dual t ht i]; ring
    have b3 : -bil X (fun i => ζ.v1 i t) (fun j => z.w j t) + ∑ i, ψ' i (z.v1 i t) * ζ.v1 i t = 0 := by
      rw [bil, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_eq_zero fun i _ => by rw [hz.v12, hz.dual t ht i]; ring
    have b4 : -bil X (fun i => z.v2 i t) (fun j => ζ.ρ j t) - ∑ j, r' (-z.ρ j t) * ζ.ρ j t -
        ∑ j, ζ.ρ j t * z.a j t = 0 := by
      rw [bil_swap, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_eq_zero fun j _ => by rw [hz.grad t ht j, hz.ρw, neg_neg]; ring
    have b5 : ∑ j, z.ρ j t * ζ.a j t = -∑ j, z.w j t * ζ.a j t := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun j _ => by rw [hz.ρw]; ring
    have b6 : ∑ j, (z.a j t * prim (ζ.a j) t + prim (z.a j) t * ζ.a j t) =
        ∑ j, z.a j t * ζ.w j t + ∑ j, z.w j t * ζ.a j t := Finset.sum_add_distrib
    rw [b6]
    simp only [dlag0, dcpl]
    linarith
  have h1 : ∫ t in (0:ℝ)..T, (dlag0 X ψ' r' z ζ t + dcpl z ζ t) =
      ∫ t in (0:ℝ)..T, -∑ j, (z.a j t * prim (ζ.a j) t + prim (z.a j) t * ζ.a j t) := by
    refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun t ht => ?_)
    rw [uIoc_of_le hT.le] at ht
    exact e t ht
  rw [dAct, h1, intervalIntegral.integral_neg, sum_ibp hT hz.adm.a hζ.a]
  simp [Path.w]

/-- Young's inequality for the coupling. -/
lemma bil_young (hs : 0 ≤ s) (hX : ∀ (u : ι → ℝ) (x : κ → ℝ), bil X u x ^ 2 ≤ s ^ 2 * (∑ i, u i ^ 2) * ∑ j, x j ^ 2)
    {τ : ℝ} (hτ : 0 < τ) (u : ι → ℝ) (x : κ → ℝ) :
    |bil X u x| ≤ s * (τ / 2 * ∑ j, x j ^ 2 + 1 / (2 * τ) * ∑ i, u i ^ 2) ∧
    |bil X u x| ≤ s * (τ / 2 * ∑ i, u i ^ 2 + 1 / (2 * τ) * ∑ j, x j ^ 2) := by
  have hu : 0 ≤ ∑ i, u i ^ 2 := by positivity
  have hx : 0 ≤ ∑ j, x j ^ 2 := by positivity
  have key : ∀ A B : ℝ, 0 ≤ A → 0 ≤ B → A * B ≤ (τ / 2 * A + 1 / (2 * τ) * B) ^ 2 := by
    intro A B hA hB
    have : (τ / 2 * A + 1 / (2 * τ) * B) ^ 2 - A * B = (τ / 2 * A - 1 / (2 * τ) * B) ^ 2 := by
      field_simp; ring
    nlinarith [sq_nonneg (τ / 2 * A - 1 / (2 * τ) * B)]
  constructor
  · refine abs_le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow]
    refine (hX u x).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (by rw [mul_comm]; exact key _ _ hx hu) (sq_nonneg s)
  · refine abs_le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow]
    refine (hX u x).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (key _ _ hu hx) (sq_nonneg s)

/-- Young's inequality for the diagonal terms. -/
lemma diag_young {τ' : Type*} [Fintype τ'] (hL : 0 ≤ L) {f : τ' → ℝ → ℝ} (hf : ∀ i, ML (f i) μ L) {τ : ℝ}
    (hτ : 0 < τ) (p q e : τ' → ℝ) :
    |∑ i, (f i (p i) - f i (q i)) * e i| ≤
      L * (τ / 2 * ∑ i, e i ^ 2 + 1 / (2 * τ) * ∑ i, (p i - q i) ^ 2) := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [abs_mul]
  refine (mul_le_mul_of_nonneg_right ((hf i).lip _ _) (abs_nonneg _)).trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hL
  rw [← sq_abs (e i), ← sq_abs (p i - q i)]
  have : τ / 2 * |e i| ^ 2 + 1 / (2 * τ) * |p i - q i| ^ 2 - |p i - q i| * |e i| =
      1 / (2 * τ) * (τ * |e i| - |p i - q i|) ^ 2 := by field_simp; ring
  have h2 : 0 ≤ 1 / (2 * τ) * (τ * |e i| - |p i - q i|) ^ 2 := by positivity
  linarith

lemma bil_sub_left (u u' : ι → ℝ) (x : κ → ℝ) : bil X (fun i => u i - u' i) x = bil X u x - bil X u' x := by
  simp only [bil, sub_mul, Finset.sum_sub_distrib]

lemma bil_sub_right (u : ι → ℝ) (x x' : κ → ℝ) : bil X u (fun j => x j - x' j) = bil X u x - bil X u x' := by
  simp only [bil, mul_sub, Finset.sum_sub_distrib]

/-- Reflecting an `ML` function. -/
lemma ML.refl {f : ℝ → ℝ} (h : ML f μ L) : ML (fun x => -f (-x)) μ L :=
  ⟨fun a b => by have := h.mono (-b) (-a); nlinarith [this],
   fun a b => by
    have := h.lip (-b) (-a)
    rw [show -f (-a) - -f (-b) = f (-b) - f (-a) by ring]
    rwa [show -b - -a = a - b by ring] at this⟩

/-- **Strong monotonicity, pointwise.** -/
lemma mono_pt (hψ : ∀ i, ML (ψ' i) μ L) (hr : ML r' μ L) (hT : 0 < T) {z z' : Path ι κ} (hz : z.Adm T)
    (hz' : z'.Adm T) {t : ℝ} (ht : t ∈ Icc 0 T) :
    μ * (z.sub z').sq t ≤ dlag0 X ψ' r' z (z.sub z') t - dlag0 X ψ' r' z' (z.sub z') t := by
  have hw : (fun j => (z.sub z').w j t) = fun j => z.w j t - z'.w j t := funext fun j => Path.w_sub hT hz hz' j ht
  have hwj : ∀ j, (z.sub z').w j t = z.w j t - z'.w j t := fun j => Path.w_sub hT hz hz' j ht
  have m1 := Finset.sum_le_sum fun j (_ : j ∈ (Finset.univ : Finset κ)) => hr.mono (z.w j t) (z'.w j t)
  have m4 := Finset.sum_le_sum fun j (_ : j ∈ (Finset.univ : Finset κ)) => hr.refl.mono (z.ρ j t) (z'.ρ j t)
  have m2 := Finset.sum_le_sum fun i (_ : i ∈ (Finset.univ : Finset ι)) => (hψ i).mono (z.v2 i t) (z'.v2 i t)
  have m3 := Finset.sum_le_sum fun i (_ : i ∈ (Finset.univ : Finset ι)) => (hψ i).mono (z.v1 i t) (z'.v1 i t)
  rw [← Finset.mul_sum] at m1 m2 m3 m4
  simp only [sub_mul, neg_mul, Finset.sum_sub_distrib, Finset.sum_neg_distrib] at m1 m2 m3 m4
  simp only [dlag0, Path.sq, hwj]
  simp only [Path.sub, bil_sub_left, bil_sub_right]
  linarith

/-- **Consistency, pointwise.** -/
lemma cons_pt (hL : 0 ≤ L) (hs : 0 ≤ s) (hψ : ∀ i, ML (ψ' i) μ L) (hr : ML r' μ L)
    (hX : ∀ (u : ι → ℝ) (x : κ → ℝ), bil X u x ^ 2 ≤ s ^ 2 * (∑ i, u i ^ 2) * ∑ j, x j ^ 2)
    (hT : 0 < T) {z z' : Path ι κ} (ζ : Path ι κ) (hz : z.Adm T) (hz' : z'.Adm T) {t : ℝ} (ht : t ∈ Icc 0 T)
    {τ : ℝ} (hτ : 0 < τ) :
    dlag0 X ψ' r' z ζ t - dlag0 X ψ' r' z' ζ t ≤
      (L + s) * (τ / 2 * ζ.sq t + 1 / (2 * τ) * (z.sub z').sq t) := by
  have hwj : ∀ j, (z.sub z').w j t = z.w j t - z'.w j t := fun j => Path.w_sub hT hz hz' j ht
  have b1 := (abs_le.1 (bil_young hs hX hτ (fun i => z.v1 i t - z'.v1 i t) (fun j => ζ.w j t)).1).2
  have b2 := (abs_le.1 (bil_young hs hX hτ (fun i => ζ.v2 i t) (fun j => z.ρ j t - z'.ρ j t)).2).2
  have b3 := (abs_le.1 (bil_young hs hX hτ (fun i => ζ.v1 i t) (fun j => z.w j t - z'.w j t)).2).1
  have b4 := (abs_le.1 (bil_young hs hX hτ (fun i => z.v2 i t - z'.v2 i t) (fun j => ζ.ρ j t)).1).1
  have d1 := (abs_le.1 (diag_young hL (fun _ : κ => hr) hτ (fun j => z.w j t) (fun j => z'.w j t)
    fun j => ζ.w j t)).2
  have d2 := (abs_le.1 (diag_young hL hψ hτ (fun i => z.v2 i t) (fun i => z'.v2 i t) fun i => ζ.v2 i t)).2
  have d3 := (abs_le.1 (diag_young hL hψ hτ (fun i => z.v1 i t) (fun i => z'.v1 i t) fun i => ζ.v1 i t)).2
  have d4 := (abs_le.1 (diag_young hL (fun _ : κ => hr.refl) hτ (fun j => z.ρ j t) (fun j => z'.ρ j t)
    fun j => ζ.ρ j t)).2
  simp only [bil_sub_left, bil_sub_right] at b1 b2 b3 b4
  simp only [sub_mul, neg_mul, Finset.sum_sub_distrib, Finset.sum_neg_distrib] at d1 d2 d3 d4
  have e : (L + s) * (τ / 2 * ζ.sq t + 1 / (2 * τ) * (z.sub z').sq t) =
      s * (τ / 2 * ∑ j, ζ.w j t ^ 2 + 1 / (2 * τ) * ∑ i, (z.v1 i t - z'.v1 i t) ^ 2) +
      s * (τ / 2 * ∑ i, ζ.v2 i t ^ 2 + 1 / (2 * τ) * ∑ j, (z.ρ j t - z'.ρ j t) ^ 2) +
      s * (τ / 2 * ∑ i, ζ.v1 i t ^ 2 + 1 / (2 * τ) * ∑ j, (z.w j t - z'.w j t) ^ 2) +
      s * (τ / 2 * ∑ j, ζ.ρ j t ^ 2 + 1 / (2 * τ) * ∑ i, (z.v2 i t - z'.v2 i t) ^ 2) +
      L * (τ / 2 * ∑ j, ζ.w j t ^ 2 + 1 / (2 * τ) * ∑ j, (z.w j t - z'.w j t) ^ 2) +
      L * (τ / 2 * ∑ i, ζ.v2 i t ^ 2 + 1 / (2 * τ) * ∑ i, (z.v2 i t - z'.v2 i t) ^ 2) +
      L * (τ / 2 * ∑ i, ζ.v1 i t ^ 2 + 1 / (2 * τ) * ∑ i, (z.v1 i t - z'.v1 i t) ^ 2) +
      L * (τ / 2 * ∑ j, ζ.ρ j t ^ 2 + 1 / (2 * τ) * ∑ j, (z.ρ j t - z'.ρ j t) ^ 2) := by
    simp only [Path.sq, hwj]
    simp only [Path.sub]
    ring
  rw [e]
  simp only [dlag0]
  linarith

/-- **`lem:galerkin`, the Céa estimate on the path space**, with the terminal bound. -/
theorem galerkin_path (hμ : 0 < μ) (hL : 0 < L) (hs : 0 ≤ s) (hψ : ∀ i, ML (ψ' i) μ L) (hr : ML r' μ L)
    (hX : ∀ (u : ι → ℝ) (x : κ → ℝ), bil X u x ^ 2 ≤ s ^ 2 * (∑ i, u i ^ 2) * ∑ j, x j ^ 2)
    (hT : 0 < T) {zK z zh : Path ι κ} (hK : zK.Adm T) (hz : z.Adm T) (hh : zh.Adm T)
    (horth : dAct X ψ' r' T zK (zK.sub zh) = dAct X ψ' r' T z (zK.sub zh))
    (hD : ∫ t in (0:ℝ)..T, dcpl (z.sub zh) (zK.sub zh) t = 0) (hB : ∀ j, z.w j T = zh.w j T) :
    μ / 2 * (∫ t in (0:ℝ)..T, (zK.sub zh).sq t) + ∑ j, (zK.w j T - z.w j T) ^ 2 ≤
      (L + s) ^ 2 / (2 * μ) * ∫ t in (0:ℝ)..T, (z.sub zh).sq t := by
  set e := zK.sub zh
  set δ := z.sub zh
  have he : e.Adm T := hK.sub hh
  have hδ : δ.Adm T := hz.sub hh
  have hC : 0 < L + s := by linarith
  set τ := μ / (L + s)
  have hτ : 0 < τ := by positivity
  have c1 : (L + s) * (τ / 2) = μ / 2 := by simp only [τ]; field_simp
  have c2 : (L + s) * (1 / (2 * τ)) = (L + s) ^ 2 / (2 * μ) := by simp only [τ]; field_simp
  -- pointwise
  have hpt : ∀ t ∈ Icc 0 T, μ / 2 * e.sq t - (L + s) ^ 2 / (2 * μ) * δ.sq t ≤
      (dlag0 X ψ' r' zK e t + dcpl zK e t) - (dlag0 X ψ' r' z e t + dcpl z e t) + dcpl δ e t := by
    intro t ht
    have h1 := mono_pt (X := X) hψ hr hT hK hh ht
    have h2 := cons_pt hL.le hs hψ hr hX hT e hz hh ht hτ
    have h3 : dcpl zK e t - dcpl z e t + dcpl δ e t = 0 := by
      have q1 : ∑ j, e.ρ j t * e.a j t = ∑ j, zK.ρ j t * e.a j t - ∑ j, zh.ρ j t * e.a j t := by
        rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun j _ => by simp only [e, Path.sub]; ring
      have q2 : ∑ j, e.ρ j t * e.a j t = ∑ j, e.ρ j t * zK.a j t - ∑ j, e.ρ j t * zh.a j t := by
        rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun j _ => by simp only [e, Path.sub]; ring
      have q3 : ∑ j, δ.ρ j t * e.a j t = ∑ j, z.ρ j t * e.a j t - ∑ j, zh.ρ j t * e.a j t := by
        rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun j _ => by simp only [δ, Path.sub]; ring
      have q4 : ∑ j, e.ρ j t * δ.a j t = ∑ j, e.ρ j t * z.a j t - ∑ j, e.ρ j t * zh.a j t := by
        rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun j _ => by simp only [δ, Path.sub]; ring
      simp only [dcpl]; linarith
    have h4 : (L + s) * (τ / 2 * e.sq t + 1 / (2 * τ) * δ.sq t) =
        μ / 2 * e.sq t + (L + s) ^ 2 / (2 * μ) * δ.sq t := by rw [← c1, ← c2]; ring
    rw [h4] at h2
    linarith
  have i1 := Path.int_sq hT he
  have i2 := Path.int_sq hT hδ
  have j1 := (int_dlag0 (X := X) hψ hr hT hK he).add (int_dcpl hK he)
  have j2 := (int_dlag0 (X := X) hψ hr hT hz he).add (int_dcpl hz he)
  have j3 := int_dcpl hδ he
  have hint : ∫ t in (0:ℝ)..T, (μ / 2 * e.sq t - (L + s) ^ 2 / (2 * μ) * δ.sq t) ≤
      ∫ t in (0:ℝ)..T, ((dlag0 X ψ' r' zK e t + dcpl zK e t) - (dlag0 X ψ' r' z e t + dcpl z e t) + dcpl δ e t) :=
    intervalIntegral.integral_mono_on hT.le (ii_of hT ((i1.const_mul _).sub (i2.const_mul _)))
      (ii_of hT ((j1.sub j2).add j3)) hpt
  have l1 : ∫ t in (0:ℝ)..T, (μ / 2 * e.sq t - (L + s) ^ 2 / (2 * μ) * δ.sq t) =
      μ / 2 * (∫ t in (0:ℝ)..T, e.sq t) - (L + s) ^ 2 / (2 * μ) * ∫ t in (0:ℝ)..T, δ.sq t := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_sub (ii_of hT (i1.const_mul _)) (ii_of hT (i2.const_mul _))
  have l2 : ∫ t in (0:ℝ)..T, ((dlag0 X ψ' r' zK e t + dcpl zK e t) - (dlag0 X ψ' r' z e t + dcpl z e t) +
      dcpl δ e t) = (∫ t in (0:ℝ)..T, (dlag0 X ψ' r' zK e t + dcpl zK e t)) -
        (∫ t in (0:ℝ)..T, (dlag0 X ψ' r' z e t + dcpl z e t)) + ∫ t in (0:ℝ)..T, dcpl δ e t := by
    have k1 := intervalIntegral.integral_add (ii_of hT (j1.sub j2)) (ii_of hT j3)
    have k2 := intervalIntegral.integral_sub (ii_of hT j1) (ii_of hT j2)
    calc _ = _ := k1
      _ = _ := by rw [add_left_inj]; exact k2
  rw [l1, l2, hD, add_zero] at hint
  have hb : ∑ j, zK.w j T * e.w j T - ∑ j, z.w j T * e.w j T = ∑ j, (zK.w j T - z.w j T) ^ 2 := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Path.w_sub hT hK hh j ⟨hT.le, le_rfl⟩, ← hB j]; ring
  simp only [dAct] at horth
  linarith

end FrozenCGMT.BENP
