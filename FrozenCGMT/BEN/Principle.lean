/-
**`prop:ben-principle`: the Brezis–Ekeland–Nayroles principle in dualised form**, on the paper's path spaces
`{w ∈ H¹(0,T), w(0) = 0} × L²(v₂)` (min) and `L²(v₁) × L²(ρ)` (max).

A path is coded by `(a, v₂, v₁, ρ)` with `a = w' ∈ L²` and `w(t) = ∫₀ᵗ a`; `act` is the functional `𝓘_r`
(the labels are absorbed in `ψ_i`: `ψ_i(v) = ψ*(v) + y_i v`). If `(w, v)` solves the gradient-flow system
`ψ_i'(v_i) = (Xw)_i`, `w' = −Xᵀv − r'(w)` (i.e. `v = ℓ'(Xw)`), then at `z* = (w, v, v, −w)`:
* `ben_min`, `ben_max`: the two saddle inequalities, with the strong-convexity remainders;
* `ben_value`: `𝓘_r(z*) = 0`;
* `ben_saddle`: `z*` is a saddle point; `ben_unique`: it is the only one if `ψ_i` and `r` are strongly convex.
-/
import Mathlib

open MeasureTheory intervalIntegral Set

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace FrozenCGMT.BENP

/-- Lebesgue measure on `(0, T]`. -/
noncomputable abbrev μT (T : ℝ) : Measure ℝ := volume.restrict (Ioc 0 T)

/-- The primitive `∫₀ᵗ a`. -/
noncomputable def prim (a : ℝ → ℝ) (t : ℝ) : ℝ := ∫ s in (0:ℝ)..t, a s

section Basic

variable {T : ℝ} (hT : 0 < T)
include hT

lemma ii_of {f : ℝ → ℝ} (h : Integrable f (μT T)) : IntervalIntegrable f volume 0 T :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).2 h

lemma ii_memLp {f : ℝ → ℝ} (h : MemLp f 2 (μT T)) : IntervalIntegrable f volume 0 T :=
  ii_of hT (h.integrable (by norm_num))

lemma cont_prim {a : ℝ → ℝ} (h : MemLp a 2 (μT T)) : ContinuousOn (prim a) (Icc 0 T) := by
  have := continuousOn_primitive_interval' (ii_memLp hT h) (a := 0) (by simp)
  rwa [uIcc_of_le hT.le] at this

lemma memLp_cont {f : ℝ → ℝ} (h : ContinuousOn f (Icc 0 T)) : MemLp f 2 (μT T) := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn h
  refine MemLp.of_bound ((h.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc) C ?_
  exact (ae_restrict_iff' measurableSet_Ioc).2 (Filter.Eventually.of_forall fun t ht =>
    hC t (Ioc_subset_Icc_self ht))

lemma memLp_prim {a : ℝ → ℝ} (h : MemLp a 2 (μT T)) : MemLp (prim a) 2 (μT T) :=
  memLp_cont hT (cont_prim hT h)

/-- Integration by parts for two primitives of `L²` functions. -/
lemma prim_ibp {a b : ℝ → ℝ} (ha : MemLp a 2 (μT T)) (hb : MemLp b 2 (μT T)) :
    ∫ t in (0:ℝ)..T, (a t * prim b t + prim a t * b t) = prim a T * prim b T := by
  have ia := ii_memLp hT ha
  have ib := ii_memLp hT hb
  have h0 : (0:ℝ) ∈ uIcc (0:ℝ) T := by simp
  have h := (ia.absolutelyContinuousOnInterval_intervalIntegral h0).integral_deriv_mul_eq_sub
    (ib.absolutelyContinuousOnInterval_intervalIntegral h0)
  have e : ∫ t in (0:ℝ)..T, (a t * prim b t + prim a t * b t) =
      ∫ x in (0:ℝ)..T, deriv (fun x => ∫ v in (0:ℝ)..x, a v) x * (∫ v in (0:ℝ)..x, b v) +
        (∫ v in (0:ℝ)..x, a v) * deriv (fun x => ∫ v in (0:ℝ)..x, b v) x := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [ia.ae_hasDerivAt_integral, ib.ae_hasDerivAt_integral] with x h1 h2 hx
    have hx' := uIoc_subset_uIcc hx
    rw [(h1 hx' 0 h0).deriv, (h2 hx' 0 h0).deriv]; rfl
  rw [e, h]; simp [prim]

end Basic

/-- `f` is continuous, of quadratic growth, and `c`-strongly convex with derivative `f'` (`c = 0`: convex). -/
structure SC (f f' : ℝ → ℝ) (c : ℝ) : Prop where
  cont : Continuous f
  low : ∀ a b, f a + f' a * (b - a) + c / 2 * (b - a) ^ 2 ≤ f b
  growth : ∃ C : ℝ, ∀ u, |f u| ≤ C * (1 + u ^ 2)

lemma SC.int {f f' : ℝ → ℝ} {c : ℝ} (h : SC f f' c) {T : ℝ} {u : ℝ → ℝ} (hu : MemLp u 2 (μT T)) :
    Integrable (fun t => f (u t)) (μT T) := by
  obtain ⟨C, hC⟩ := h.growth
  have hsq : Integrable (fun t => u t ^ 2) (μT T) := hu.integrable_sq
  refine Integrable.mono' (((integrable_const 1).add hsq).const_mul C)
    (h.cont.comp_aestronglyMeasurable hu.aestronglyMeasurable) (Filter.Eventually.of_forall fun t => ?_)
  rw [Real.norm_eq_abs]; exact hC (u t)

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- A path `(a = w', v₂, v₁, ρ)`. -/
structure Path (ι κ : Type*) where
  a : κ → ℝ → ℝ
  v2 : ι → ℝ → ℝ
  v1 : ι → ℝ → ℝ
  ρ : κ → ℝ → ℝ

namespace Path

/-- The component `w = ∫₀ᵗ a`. -/
noncomputable def w (z : Path ι κ) (j : κ) : ℝ → ℝ := prim (z.a j)

/-- Admissible paths: `w ∈ H¹`, `w(0) = 0`, and `v₂, v₁, ρ ∈ L²`. -/
structure Adm (z : Path ι κ) (T : ℝ) : Prop where
  a : ∀ j, MemLp (z.a j) 2 (μT T)
  v2 : ∀ i, MemLp (z.v2 i) 2 (μT T)
  v1 : ∀ i, MemLp (z.v1 i) 2 (μT T)
  ρ : ∀ j, MemLp (z.ρ j) 2 (μT T)

/-- The min variables of `z` with the max variables of `z'`. -/
def mix (z z' : Path ι κ) : Path ι κ := ⟨z.a, z.v2, z'.v1, z'.ρ⟩

lemma Adm.mix {z z' : Path ι κ} {T : ℝ} (h : z.Adm T) (h' : z'.Adm T) : (z.mix z').Adm T :=
  ⟨h.a, h.v2, h'.v1, h'.ρ⟩

end Path

variable (X : ι → κ → ℝ) (ψ : ι → ℝ → ℝ) (r : ℝ → ℝ)

/-- The integrand of `𝓘_r`. -/
noncomputable def lag (z : Path ι κ) (t : ℝ) : ℝ :=
  ∑ i, z.v1 i t * ∑ j, X i j * z.w j t + ∑ i, z.v2 i t * ∑ j, X i j * z.ρ j t
    - ∑ i, ψ i (z.v1 i t) + ∑ i, ψ i (z.v2 i t) + ∑ j, r (z.w j t) - ∑ j, r (-z.ρ j t)
    + ∑ j, z.ρ j t * z.a j t

/-- **The BEN functional** `𝓘_r`. -/
noncomputable def act (T : ℝ) (z : Path ι κ) : ℝ :=
  (∫ t in (0:ℝ)..T, lag X ψ r z t) + 1 / 2 * ∑ j, z.w j T ^ 2

/-- `z` is a saddle point of `𝓘_r`, min over `(w, v₂)`, max over `(v₁, ρ)`. -/
def IsSaddle (T : ℝ) (z : Path ι κ) : Prop :=
  z.Adm T ∧ ∀ z' : Path ι κ, z'.Adm T →
    act X ψ r T z ≤ act X ψ r T (z'.mix z) ∧ act X ψ r T (z.mix z') ≤ act X ψ r T z

variable {X ψ r} {ψ' : ι → ℝ → ℝ} {r' : ℝ → ℝ} {cψ cr T : ℝ}

lemma int_lag (hψ : ∀ i, SC (ψ i) (ψ' i) cψ) (hr : SC r r' cr) (hT : 0 < T) {z : Path ι κ} (hz : z.Adm T) :
    Integrable (lag X ψ r z) (μT T) := by
  have hw : ∀ j, MemLp (z.w j) 2 (μT T) := fun j => memLp_prim hT (hz.a j)
  have s1 : ∀ i, MemLp (fun t => ∑ j, X i j * z.w j t) 2 (μT T) := fun i =>
    memLp_finsetSum _ fun j _ => (hw j).const_mul _
  have s2 : ∀ i, MemLp (fun t => ∑ j, X i j * z.ρ j t) 2 (μT T) := fun i =>
    memLp_finsetSum _ fun j _ => (hz.ρ j).const_mul _
  have i1 : Integrable (fun t => ∑ i, z.v1 i t * ∑ j, X i j * z.w j t) (μT T) :=
    integrable_finsetSum _ fun i _ => (hz.v1 i).integrable_mul (s1 i)
  have i2 : Integrable (fun t => ∑ i, z.v2 i t * ∑ j, X i j * z.ρ j t) (μT T) :=
    integrable_finsetSum _ fun i _ => (hz.v2 i).integrable_mul (s2 i)
  have i3 : Integrable (fun t => ∑ i, ψ i (z.v1 i t)) (μT T) :=
    integrable_finsetSum _ fun i _ => (hψ i).int (hz.v1 i)
  have i4 : Integrable (fun t => ∑ i, ψ i (z.v2 i t)) (μT T) :=
    integrable_finsetSum _ fun i _ => (hψ i).int (hz.v2 i)
  have i5 : Integrable (fun t => ∑ j, r (z.w j t)) (μT T) := integrable_finsetSum _ fun j _ => hr.int (hw j)
  have i6 : Integrable (fun t => ∑ j, r (-z.ρ j t)) (μT T) :=
    integrable_finsetSum _ fun j _ => hr.int (hz.ρ j).neg
  have i7 : Integrable (fun t => ∑ j, z.ρ j t * z.a j t) (μT T) :=
    integrable_finsetSum _ fun j _ => (hz.ρ j).integrable_mul (hz.a j)
  exact (((((i1.add i2).sub i3).add i4).add i5).sub i6).add i7

/-- The gradient-flow system on `(0, T]`: `ψ_i'(v_i) = (Xw)_i` (i.e. `v_i = ℓ_i'((Xw)_i)`) and
`w_j' = −(Xᵀv)_j − r'(w_j)`, with `z = (w, v, v, −w)`. -/
structure Flow (X : ι → κ → ℝ) (ψ' : ι → ℝ → ℝ) (r' : ℝ → ℝ) (T : ℝ) (z : Path ι κ) : Prop where
  adm : z.Adm T
  dual : ∀ t ∈ Ioc 0 T, ∀ i, ψ' i (z.v2 i t) = ∑ j, X i j * z.w j t
  grad : ∀ t ∈ Ioc 0 T, ∀ j, z.a j t = -(∑ i, X i j * z.v2 i t) - r' (z.w j t)
  v12 : z.v1 = z.v2
  ρw : ∀ j t, z.ρ j t = -z.w j t

/-- Swap of the coupling. -/
lemma swap (u : ι → ℝ) (x : κ → ℝ) : ∑ i, u i * ∑ j, X i j * x j = ∑ j, x j * ∑ i, X i j * u i := by
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring

/-- `Σ_j (∫₀ᵀ …)`: the sum of `prim_ibp` over the coordinates. -/
lemma sum_ibp (hT : 0 < T) {f g : κ → ℝ → ℝ} (hf : ∀ j, MemLp (f j) 2 (μT T)) (hg : ∀ j, MemLp (g j) 2 (μT T)) :
    ∫ t in (0:ℝ)..T, ∑ j, (f j t * prim (g j) t + prim (f j) t * g j t) = ∑ j, prim (f j) T * prim (g j) T := by
  have h := intervalIntegral.integral_finsetSum (μ := volume) (a := 0) (b := T) (s := Finset.univ)
    (f := fun j t => f j t * prim (g j) t + prim (f j) t * g j t) fun j _ => ii_of hT
    (((hf j).integrable_mul (memLp_prim hT (hg j))).add ((memLp_prim hT (hf j)).integrable_mul (hg j)))
  rw [h]
  exact Finset.sum_congr rfl fun j _ => prim_ibp hT (hf j) (hg j)

/-- **The value is `0`.** -/
theorem ben_value (hT : 0 < T) {z : Path ι κ} (hz : Flow X ψ' r' T z) : act X ψ r T z = 0 := by
  have e : ∀ t, lag X ψ r z t = (-1 / 2) * ∑ j, (z.a j t * prim (z.a j) t + prim (z.a j) t * z.a j t) := by
    intro t
    have h1 : ∑ i, z.v2 i t * ∑ j, X i j * z.ρ j t = -∑ i, z.v2 i t * ∑ j, X i j * z.w j t := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← mul_neg, ← Finset.sum_neg_distrib]
      congr 1
      exact Finset.sum_congr rfl fun j _ => by rw [hz.ρw]; ring
    have h2 : ∑ j, r (-z.ρ j t) = ∑ j, r (z.w j t) :=
      Finset.sum_congr rfl fun j _ => by rw [hz.ρw, neg_neg]
    simp only [lag, h1, h2, hz.v12]
    rw [Finset.mul_sum]
    have h3 : ∑ j, z.ρ j t * z.a j t =
        ∑ j, (-1 / 2) * (z.a j t * prim (z.a j) t + prim (z.a j) t * z.a j t) :=
      Finset.sum_congr rfl fun j _ => by rw [hz.ρw, Path.w]; ring
    rw [h3]; ring
  simp only [act, e]
  rw [intervalIntegral.integral_const_mul, sum_ibp hT hz.adm.a hz.adm.a]
  simp only [Path.w, sq]; ring

/-- The remainder of the min inequality. -/
noncomputable def remMin (cψ cr T : ℝ) (z z' : Path ι κ) : ℝ :=
  ∫ t in (0:ℝ)..T, (cψ / 2 * ∑ i, (z'.v2 i t - z.v2 i t) ^ 2 + cr / 2 * ∑ j, (z'.w j t - z.w j t) ^ 2)

/-- The remainder of the max inequality. -/
noncomputable def remMax (cψ cr T : ℝ) (z z' : Path ι κ) : ℝ :=
  ∫ t in (0:ℝ)..T, (cψ / 2 * ∑ i, (z'.v1 i t - z.v1 i t) ^ 2 + cr / 2 * ∑ j, (z'.ρ j t - z.ρ j t) ^ 2)

lemma int_sqdiff {τ : Type*} [Fintype τ] {f g : τ → ℝ → ℝ} (hf : ∀ j, MemLp (f j) 2 (μT T))
    (hg : ∀ j, MemLp (g j) 2 (μT T)) : Integrable (fun t => ∑ j, (f j t - g j t) ^ 2) (μT T) :=
  integrable_finsetSum _ fun j _ => ((hf j).sub (hg j)).integrable_sq

/-- **Minimality in `(w, v₂)`**, with the strong-convexity remainder and the boundary term. -/
theorem ben_min (hψ : ∀ i, SC (ψ i) (ψ' i) cψ) (hr : SC r r' cr) (hT : 0 < T) {z : Path ι κ}
    (hz : Flow X ψ' r' T z) {z' : Path ι κ} (hz' : z'.Adm T) :
    act X ψ r T z + remMin cψ cr T z z' + 1 / 2 * ∑ j, (z'.w j T - z.w j T) ^ 2 ≤
      act X ψ r T (z'.mix z) := by
  have hw : ∀ j, MemLp (z.w j) 2 (μT T) := fun j => memLp_prim hT (hz.adm.a j)
  have hw' : ∀ j, MemLp (z'.w j) 2 (μT T) := fun j => memLp_prim hT (hz'.a j)
  have hd : ∀ j, MemLp (fun t => z'.a j t - z.a j t) 2 (μT T) := fun j => (hz'.a j).sub (hz.adm.a j)
  have hprim : ∀ j, ∀ t ∈ Icc 0 T, prim (fun t => z'.a j t - z.a j t) t = z'.w j t - z.w j t := by
    intro j t ht
    have hsub : uIcc 0 t ⊆ uIcc 0 T := by
      rw [uIcc_of_le ht.1, uIcc_of_le hT.le]; exact Icc_subset_Icc_right ht.2
    exact intervalIntegral.integral_sub ((ii_memLp hT (hz'.a j)).mono_set hsub)
      ((ii_memLp hT (hz.adm.a j)).mono_set hsub)
  set rem : ℝ → ℝ := fun t => cψ / 2 * ∑ i, (z'.v2 i t - z.v2 i t) ^ 2 + cr / 2 * ∑ j, (z'.w j t - z.w j t) ^ 2
  set ib : ℝ → ℝ := fun t => ∑ j, (z.a j t * prim (fun t => z'.a j t - z.a j t) t +
    prim (z.a j) t * (z'.a j t - z.a j t))
  have irem : Integrable rem (μT T) :=
    ((int_sqdiff hz'.v2 hz.adm.v2).const_mul _).add ((int_sqdiff hw' hw).const_mul _)
  have iib : Integrable ib (μT T) := integrable_finsetSum _ fun j _ =>
    ((hz.adm.a j).integrable_mul (memLp_prim hT (hd j))).add
      ((memLp_prim hT (hz.adm.a j)).integrable_mul (hd j))
  have ilag := int_lag (X := X) hψ hr hT hz.adm
  have ilag' := int_lag (X := X) hψ hr hT (hz'.mix hz.adm)
  -- the pointwise inequality
  have hpt : ∀ t ∈ Ioc 0 T, lag X ψ r z t + rem t - ib t ≤ lag X ψ r (z'.mix z) t := by
    intro t ht
    have a1 : ∑ i, ψ i (z.v2 i t) + ∑ i, ψ' i (z.v2 i t) * (z'.v2 i t - z.v2 i t) +
        cψ / 2 * ∑ i, (z'.v2 i t - z.v2 i t) ^ 2 ≤ ∑ i, ψ i (z'.v2 i t) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun i _ => (hψ i).low _ _
    have a2 : ∑ j, r (z.w j t) + ∑ j, r' (z.w j t) * (z'.w j t - z.w j t) +
        cr / 2 * ∑ j, (z'.w j t - z.w j t) ^ 2 ≤ ∑ j, r (z'.w j t) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun j _ => hr.low _ _
    -- the linear terms
    have b1 : ∑ i, z'.v2 i t * ∑ j, X i j * z.ρ j t - ∑ i, z.v2 i t * ∑ j, X i j * z.ρ j t =
        -∑ i, ψ' i (z.v2 i t) * (z'.v2 i t - z.v2 i t) := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      have : ∑ j, X i j * z.ρ j t = -ψ' i (z.v2 i t) := by
        rw [hz.dual t ht i, ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun j _ => by rw [hz.ρw]; ring
      rw [this]; ring
    have b2 : ∑ i, z.v1 i t * ∑ j, X i j * z'.w j t - ∑ i, z.v1 i t * ∑ j, X i j * z.w j t +
        ∑ j, r' (z.w j t) * (z'.w j t - z.w j t) = -∑ j, z.a j t * (z'.w j t - z.w j t) := by
      rw [swap (fun i => z.v1 i t) (fun j => z'.w j t), swap (fun i => z.v1 i t) (fun j => z.w j t),
        ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hz.grad t ht j, hz.v12]; ring
    have b3 : ∑ j, z.ρ j t * z'.a j t - ∑ j, z.ρ j t * z.a j t =
        -∑ j, z.w j t * (z'.a j t - z.a j t) := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun j _ => by rw [hz.ρw]; ring
    have b4 : ib t = ∑ j, z.a j t * (z'.w j t - z.w j t) + ∑ j, z.w j t * (z'.a j t - z.a j t) := by
      simp only [ib]
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by rw [hprim j t (Ioc_subset_Icc_self ht)]; rfl
    rw [b4]
    have ew : ∀ j, (z'.mix z).w j t = z'.w j t := fun j => rfl
    simp only [lag, rem, ew]
    simp only [Path.mix]
    linarith
  have hint : ∫ t in (0:ℝ)..T, (lag X ψ r z t + rem t - ib t) ≤ ∫ t in (0:ℝ)..T, lag X ψ r (z'.mix z) t := by
    refine intervalIntegral.integral_mono_on_of_le_Ioo hT.le (ii_of hT ((ilag.add irem).sub iib))
      (ii_of hT ilag') fun t ht => hpt t (Ioo_subset_Ioc_self ht)
  have e1 : ∫ t in (0:ℝ)..T, (lag X ψ r z t + rem t - ib t) =
      (∫ t in (0:ℝ)..T, lag X ψ r z t) + (∫ t in (0:ℝ)..T, rem t) - ∫ t in (0:ℝ)..T, ib t := by
    rw [← intervalIntegral.integral_add (ii_of hT ilag) (ii_of hT irem)]
    exact intervalIntegral.integral_sub (ii_of hT (ilag.add irem)) (ii_of hT iib)
  have e2 : ∫ t in (0:ℝ)..T, ib t = ∑ j, prim (z.a j) T * prim (fun t => z'.a j t - z.a j t) T :=
    sum_ibp hT hz.adm.a hd
  rw [e1, e2] at hint
  have hb : ∑ j, prim (z.a j) T * prim (fun t => z'.a j t - z.a j t) T =
      ∑ j, z.w j T * (z'.w j T - z.w j T) :=
    Finset.sum_congr rfl fun j _ => by rw [hprim j T ⟨hT.le, le_rfl⟩]; rfl
  rw [hb] at hint
  have hsq : 1 / 2 * ∑ j, z'.w j T ^ 2 = 1 / 2 * ∑ j, z.w j T ^ 2 + ∑ j, z.w j T * (z'.w j T - z.w j T) +
      1 / 2 * ∑ j, (z'.w j T - z.w j T) ^ 2 := by
    simp_rw [Finset.mul_sum]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  have ew : ∀ j, (z'.mix z).w j T = z'.w j T := fun j => rfl
  simp only [act, remMin, ew]
  linarith

/-- **Maximality in `(v₁, ρ)`**, with the strong-convexity remainder. -/
theorem ben_max (hψ : ∀ i, SC (ψ i) (ψ' i) cψ) (hr : SC r r' cr) (hT : 0 < T) {z : Path ι κ}
    (hz : Flow X ψ' r' T z) {z' : Path ι κ} (hz' : z'.Adm T) :
    act X ψ r T (z.mix z') + remMax cψ cr T z z' ≤ act X ψ r T z := by
  set rem : ℝ → ℝ := fun t => cψ / 2 * ∑ i, (z'.v1 i t - z.v1 i t) ^ 2 + cr / 2 * ∑ j, (z'.ρ j t - z.ρ j t) ^ 2
  have irem : Integrable rem (μT T) :=
    ((int_sqdiff hz'.v1 hz.adm.v1).const_mul _).add ((int_sqdiff hz'.ρ hz.adm.ρ).const_mul _)
  have ilag := int_lag (X := X) hψ hr hT hz.adm
  have ilag' := int_lag (X := X) hψ hr hT (hz.adm.mix hz')
  have hpt : ∀ t ∈ Ioc 0 T, lag X ψ r (z.mix z') t + rem t ≤ lag X ψ r z t := by
    intro t ht
    have a1 : ∑ i, ψ i (z.v1 i t) + ∑ i, ψ' i (z.v1 i t) * (z'.v1 i t - z.v1 i t) +
        cψ / 2 * ∑ i, (z'.v1 i t - z.v1 i t) ^ 2 ≤ ∑ i, ψ i (z'.v1 i t) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun i _ => (hψ i).low _ _
    have a2 : ∑ j, r (-z.ρ j t) - ∑ j, r' (z.w j t) * (z'.ρ j t - z.ρ j t) +
        cr / 2 * ∑ j, (z'.ρ j t - z.ρ j t) ^ 2 ≤ ∑ j, r (-z'.ρ j t) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun j _ => ?_
      have h := hr.low (-z.ρ j t) (-z'.ρ j t)
      have e : -z.ρ j t = z.w j t := by rw [hz.ρw]; ring
      have e2 : r' (-z.ρ j t) = r' (z.w j t) := by rw [e]
      rw [e2] at h
      nlinarith [h]
    have b1 : ∑ i, z'.v1 i t * ∑ j, X i j * z.w j t - ∑ i, z.v1 i t * ∑ j, X i j * z.w j t =
        ∑ i, ψ' i (z.v1 i t) * (z'.v1 i t - z.v1 i t) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← hz.dual t ht i, hz.v12]; ring
    have b2 : ∑ i, z.v2 i t * ∑ j, X i j * z'.ρ j t - ∑ i, z.v2 i t * ∑ j, X i j * z.ρ j t +
        (∑ j, z'.ρ j t * z.a j t - ∑ j, z.ρ j t * z.a j t) = -∑ j, r' (z.w j t) * (z'.ρ j t - z.ρ j t) := by
      rw [swap (fun i => z.v2 i t) (fun j => z'.ρ j t), swap (fun i => z.v2 i t) (fun j => z.ρ j t),
        ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib,
        ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hz.grad t ht j]; ring
    have ew : ∀ j, (z.mix z').w j t = z.w j t := fun j => rfl
    simp only [lag, rem, ew]
    simp only [Path.mix]
    linarith
  have hint : ∫ t in (0:ℝ)..T, (lag X ψ r (z.mix z') t + rem t) ≤ ∫ t in (0:ℝ)..T, lag X ψ r z t :=
    intervalIntegral.integral_mono_on_of_le_Ioo hT.le (ii_of hT (ilag'.add irem))
      (ii_of hT ilag) fun t ht => hpt t (Ioo_subset_Ioc_self ht)
  rw [intervalIntegral.integral_add (ii_of hT ilag') (ii_of hT irem)] at hint
  have ew : ∀ j, (z.mix z').w j T = z.w j T := fun j => rfl
  simp only [act, remMax, ew]
  linarith

lemma remMin_nonneg (hc : 0 ≤ cψ) (hc' : 0 ≤ cr) (hT : 0 < T) (z z' : Path ι κ) : 0 ≤ remMin cψ cr T z z' :=
  intervalIntegral.integral_nonneg hT.le fun t _ => add_nonneg
    (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
    (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _))

lemma remMax_nonneg (hc : 0 ≤ cψ) (hc' : 0 ≤ cr) (hT : 0 < T) (z z' : Path ι κ) : 0 ≤ remMax cψ cr T z z' :=
  intervalIntegral.integral_nonneg hT.le fun t _ => add_nonneg
    (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
    (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _))

/-- **`prop:ben-principle`**: the gradient flow gives a saddle point, with value `0` (`ψ_i`, `r` convex). -/
theorem ben_saddle (hψ : ∀ i, SC (ψ i) (ψ' i) cψ) (hr : SC r r' cr) (hc : 0 ≤ cψ) (hc' : 0 ≤ cr) (hT : 0 < T)
    {z : Path ι κ} (hz : Flow X ψ' r' T z) : IsSaddle X ψ r T z ∧ act X ψ r T z = 0 := by
  refine ⟨⟨hz.adm, fun z' hz' => ⟨?_, ?_⟩⟩, ben_value hT hz⟩
  · have h := ben_min hψ hr hT hz hz'
    have h1 := remMin_nonneg hc hc' hT z z'
    have h2 : 0 ≤ ∑ j, (z'.w j T - z.w j T) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    linarith
  · have h := ben_max hψ hr hT hz hz'
    have h1 := remMax_nonneg hc hc' hT z z'
    linarith

/-- From a vanishing sum of two integrals of squares to a.e. equality. -/
lemma ae_of_rem {τ τ' : Type*} [Fintype τ] [Fintype τ'] {f g : τ → ℝ → ℝ} {f' g' : τ' → ℝ → ℝ}
    (hf : ∀ j, MemLp (f j) 2 (μT T)) (hg : ∀ j, MemLp (g j) 2 (μT T))
    (hf' : ∀ j, MemLp (f' j) 2 (μT T)) (hg' : ∀ j, MemLp (g' j) 2 (μT T)) (hT : 0 < T)
    {c c' : ℝ} (hc : 0 < c) (hc' : 0 < c')
    (h : ∫ t in (0:ℝ)..T, (c / 2 * ∑ j, (f j t - g j t) ^ 2 + c' / 2 * ∑ j, (f' j t - g' j t) ^ 2) ≤ 0) :
    (∀ j, f j =ᵐ[μT T] g j) ∧ ∀ j, f' j =ᵐ[μT T] g' j := by
  have hs : ∀ t, 0 ≤ ∑ j, (f j t - g j t) ^ 2 := fun t => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hs' : ∀ t, 0 ≤ ∑ j, (f' j t - g' j t) ^ 2 := fun t => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hn : ∀ t, 0 ≤ c / 2 * ∑ j, (f j t - g j t) ^ 2 + c' / 2 * ∑ j, (f' j t - g' j t) ^ 2 := fun t =>
    add_nonneg (mul_nonneg (by positivity) (hs t)) (mul_nonneg (by positivity) (hs' t))
  rw [intervalIntegral.integral_of_le hT.le] at h
  have h0 := le_antisymm h (integral_nonneg hn)
  have hi : Integrable (fun t => c / 2 * ∑ j, (f j t - g j t) ^ 2 + c' / 2 * ∑ j, (f' j t - g' j t) ^ 2) (μT T) :=
    ((int_sqdiff hf hg).const_mul _).add ((int_sqdiff hf' hg').const_mul _)
  have hae := (integral_eq_zero_iff_of_nonneg hn hi).1 h0
  constructor
  · intro j
    filter_upwards [hae] with t ht
    have ht' : c / 2 * ∑ j, (f j t - g j t) ^ 2 + c' / 2 * ∑ j, (f' j t - g' j t) ^ 2 = 0 := ht
    have h1 : ∑ j, (f j t - g j t) ^ 2 = 0 := by
      nlinarith [hs t, hs' t, mul_nonneg hc.le (hs t), mul_nonneg hc'.le (hs' t)]
    have := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg _).1 h1 j (Finset.mem_univ j)
    exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 this)
  · intro j
    filter_upwards [hae] with t ht
    have ht' : c / 2 * ∑ j, (f j t - g j t) ^ 2 + c' / 2 * ∑ j, (f' j t - g' j t) ^ 2 = 0 := ht
    have h1 : ∑ j, (f' j t - g' j t) ^ 2 = 0 := by
      nlinarith [hs t, hs' t, mul_nonneg hc.le (hs t), mul_nonneg hc'.le (hs' t)]
    have := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg _).1 h1 j (Finset.mem_univ j)
    exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 this)

/-- **`prop:ben-principle`, uniqueness**: if `ψ_i` and `r` are strongly convex, every saddle point agrees a.e. with
the one given by the gradient flow. -/
theorem ben_unique (hψ : ∀ i, SC (ψ i) (ψ' i) cψ) (hr : SC r r' cr) (hc : 0 < cψ) (hc' : 0 < cr) (hT : 0 < T)
    {z : Path ι κ} (hz : Flow X ψ' r' T z) {z' : Path ι κ} (hz' : IsSaddle X ψ r T z') :
    (∀ j, z'.w j =ᵐ[μT T] z.w j) ∧ (∀ i, z'.v2 i =ᵐ[μT T] z.v2 i) ∧ (∀ i, z'.v1 i =ᵐ[μT T] z.v1 i) ∧
      ∀ j, z'.ρ j =ᵐ[μT T] z.ρ j := by
  have h1 := ben_min hψ hr hT hz hz'.1
  have h2 := ben_max hψ hr hT hz hz'.1
  have h3 := (hz'.2 z hz.adm).1
  have h4 := (hz'.2 z hz.adm).2
  have hb : 0 ≤ ∑ j, (z'.w j T - z.w j T) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have r1 := remMin_nonneg hc.le hc'.le hT z z'
  have r2 := remMax_nonneg hc.le hc'.le hT z z'
  have hw : ∀ j, MemLp (z.w j) 2 (μT T) := fun j => memLp_prim hT (hz.adm.a j)
  have hw' : ∀ j, MemLp (z'.w j) 2 (μT T) := fun j => memLp_prim hT (hz'.1.a j)
  obtain ⟨e1, e2⟩ := ae_of_rem (c := cψ) (c' := cr) hz'.1.v2 hz.adm.v2 hw' hw hT hc hc'
    (show remMin cψ cr T z z' ≤ 0 by linarith)
  obtain ⟨e3, e4⟩ := ae_of_rem (c := cψ) (c' := cr) hz'.1.v1 hz.adm.v1 hz'.1.ρ hz.adm.ρ hT hc hc'
    (show remMax cψ cr T z z' ≤ 0 by linarith)
  exact ⟨e2, e1, e3, e4⟩

end FrozenCGMT.BENP
