/-
**`prop:ben-principle` with strictly convex `ψ_i` / `r` and `L²(0, T)` sources `h^L, h^R`**:

Extends `BEN/Principle.lean` in two directions from the paper:
1. **Sources** `h^L_i, h^R_j ∈ L²(0, T)` in the BEN functional
   `𝓘_{r,h}(z) = 𝓘_r(z) + ∫₀ᵀ [∑_i h^L_i (v₁_i − v₂_i) + ∑_j h^R_j (w_j + ρ_j)] dt`.
2. **Strict convexity** (`StrictConv`, no strong convexity constant `c > 0` needed):
   using the exact Bregman-divergence identity
   `𝓘_{r,h}(z'.mix z) − 𝓘_{r,h}(z) = ∫₀ᵀ [∑_i D_{ψ_i}(z.v2, z'.v2) + ∑_j D_r(z.w, z'.w)] + ½ ∑_j (z'.w_j(T) − z.w_j(T))²`,
   we obtain:
   * `ben_value_src`: `𝓘_{r,h}(z) = 0`;
   * `ben_saddle_src`: `z` is a saddle point under convexity (`SC · · 0`) with sources;
   * `ben_unique_strict_src`: uniqueness a.e. under **strict convexity** alone (`StrictConv`) with sources.
-/
import FrozenCGMT.BEN.Principle

open MeasureTheory intervalIntegral Set

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace FrozenCGMT.BENP

/-- `f` is continuous, of quadratic growth, and strictly convex with derivative `f'`. -/
structure StrictConv (f f' : ℝ → ℝ) : Prop extends SC f f' 0 where
  strict : ∀ a b, f a + f' a * (b - a) = f b → a = b

/-- Bregman divergence `D_f(a, b) = f(b) − f(a) − f'(a)(b − a)`. -/
def breg (f f' : ℝ → ℝ) (a b : ℝ) : ℝ := f b - f a - f' a * (b - a)

lemma breg_nonneg {f f' : ℝ → ℝ} (h : SC f f' 0) (a b : ℝ) : 0 ≤ breg f f' a b := by
  have := h.low a b
  simp only [breg, zero_div, zero_mul, add_zero] at this ⊢
  linarith

lemma eq_of_breg_eq_zero {f f' : ℝ → ℝ} (h : StrictConv f f') {a b : ℝ} (hb : breg f f' a b = 0) :
    a = b :=
  h.strict a b (by simp only [breg] at hb; linarith)

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
variable (X : ι → κ → ℝ) (ψ : ι → ℝ → ℝ) (r : ℝ → ℝ)
  (hL : ι → ℝ → ℝ) (hR : κ → ℝ → ℝ)

/-- The integrand of `𝓘_r` with sources `h^L, h^R`. -/
noncomputable def lagSrc (z : Path ι κ) (t : ℝ) : ℝ :=
  lag X ψ r z t + ∑ i, hL i t * (z.v1 i t - z.v2 i t) + ∑ j, hR j t * (z.w j t + z.ρ j t)

/-- **The BEN functional with sources** `h^L, h^R`. -/
noncomputable def actSrc (T : ℝ) (z : Path ι κ) : ℝ :=
  (∫ t in (0 : ℝ)..T, lagSrc X ψ r hL hR z t) + 1 / 2 * ∑ j, z.w j T ^ 2

/-- `z` is a saddle point of `actSrc`, min over `(w, v₂)`, max over `(v₁, ρ)`. -/
def IsSaddleSrc (T : ℝ) (z : Path ι κ) : Prop :=
  z.Adm T ∧ ∀ z' : Path ι κ, z'.Adm T →
    actSrc X ψ r hL hR T z ≤ actSrc X ψ r hL hR T (z'.mix z) ∧
    actSrc X ψ r hL hR T (z.mix z') ≤ actSrc X ψ r hL hR T z

/-- The gradient-flow system on `(0, T]` with sources `h^L, h^R`:
`ψ_i'(v_i) = (Xw)_i + h^L_i` and `w_j' = −(Xᵀv)_j − r'(w_j) − h^R_j`, with `z = (w, v, v, −w)`. -/
structure FlowSrc (X : ι → κ → ℝ) (ψ' : ι → ℝ → ℝ) (r' : ℝ → ℝ)
    (hL : ι → ℝ → ℝ) (hR : κ → ℝ → ℝ) (T : ℝ) (z : Path ι κ) : Prop where
  adm : z.Adm T
  dual : ∀ t ∈ Ioc 0 T, ∀ i, ψ' i (z.v2 i t) = (∑ j, X i j * z.w j t) + hL i t
  grad : ∀ t ∈ Ioc 0 T, ∀ j, z.a j t = -(∑ i, X i j * z.v2 i t) - r' (z.w j t) - hR j t
  v12 : z.v1 = z.v2
  ρw : ∀ j t, z.ρ j t = -z.w j t

variable {X ψ r hL hR} {ψ' : ι → ℝ → ℝ} {r' : ℝ → ℝ} {T : ℝ}

lemma int_lagSrc (hψ : ∀ i, SC (ψ i) (ψ' i) 0) (hr : SC r r' 0)
    (hhL : ∀ i, MemLp (hL i) 2 (μT T)) (hhR : ∀ j, MemLp (hR j) 2 (μT T))
    (hT : 0 < T) {z : Path ι κ} (hz : z.Adm T) :
    Integrable (lagSrc X ψ r hL hR z) (μT T) := by
  have il := int_lag (X := X) hψ hr hT hz
  have hw : ∀ j, MemLp (z.w j) 2 (μT T) := fun j => memLp_prim hT (hz.a j)
  have iL : Integrable (fun t => ∑ i, hL i t * (z.v1 i t - z.v2 i t)) (μT T) :=
    integrable_finsetSum _ fun i _ => (hhL i).integrable_mul ((hz.v1 i).sub (hz.v2 i))
  have iR : Integrable (fun t => ∑ j, hR j t * (z.w j t + z.ρ j t)) (μT T) :=
    integrable_finsetSum _ fun j _ => (hhR j).integrable_mul ((hw j).add (hz.ρ j))
  exact (il.add iL).add iR

/-- **The value with sources is still `0`.** -/
theorem ben_value_src (hT : 0 < T) {z : Path ι κ} (hz : FlowSrc X ψ' r' hL hR T z) :
    actSrc X ψ r hL hR T z = 0 := by
  have e : ∀ t, lagSrc X ψ r hL hR z t =
      (-1 / 2) * ∑ j, (z.a j t * prim (z.a j) t + prim (z.a j) t * z.a j t) := fun t => by
    have h1 : ∑ i, z.v2 i t * ∑ j, X i j * z.ρ j t = -∑ i, z.v2 i t * ∑ j, X i j * z.w j t := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← mul_neg, ← Finset.sum_neg_distrib]
      congr 1
      exact Finset.sum_congr rfl fun j _ => by rw [hz.ρw]; ring
    have h2 : ∑ j, r (-z.ρ j t) = ∑ j, r (z.w j t) :=
      Finset.sum_congr rfl fun j _ => by rw [hz.ρw, neg_neg]
    have hs1 : ∑ i, hL i t * (z.v1 i t - z.v2 i t) = 0 := by
      simp [hz.v12]
    have hs2 : ∑ j, hR j t * (z.w j t + z.ρ j t) = 0 := by
      simp [hz.ρw]
    simp only [lagSrc, lag, h1, h2, hs1, hs2, hz.v12, add_zero]
    rw [Finset.mul_sum]
    have h3 : ∑ j, z.ρ j t * z.a j t =
        ∑ j, (-1 / 2) * (z.a j t * prim (z.a j) t + prim (z.a j) t * z.a j t) :=
      Finset.sum_congr rfl fun j _ => by rw [hz.ρw, Path.w]; ring
    rw [h3]; simp
  simp only [actSrc, e]
  rw [intervalIntegral.integral_const_mul, sum_ibp hT hz.adm.a hz.adm.a]
  simp only [Path.w, sq]; ring

/-- **Exact Bregman identity for the min direction** (with sources). -/
theorem ben_min_bregman (hψ : ∀ i, SC (ψ i) (ψ' i) 0) (hr : SC r r' 0)
    (hhL : ∀ i, MemLp (hL i) 2 (μT T)) (hhR : ∀ j, MemLp (hR j) 2 (μT T))
    (hT : 0 < T) {z : Path ι κ} (hz : FlowSrc X ψ' r' hL hR T z) {z' : Path ι κ} (hz' : z'.Adm T) :
    Integrable (fun t => ∑ i, breg (ψ i) (ψ' i) (z.v2 i t) (z'.v2 i t) +
        ∑ j, breg r r' (z.w j t) (z'.w j t)) (μT T) ∧
    actSrc X ψ r hL hR T (z'.mix z) - actSrc X ψ r hL hR T z =
      (∫ t in (0 : ℝ)..T, (∑ i, breg (ψ i) (ψ' i) (z.v2 i t) (z'.v2 i t) +
        ∑ j, breg r r' (z.w j t) (z'.w j t))) +
      1 / 2 * ∑ j, (z'.w j T - z.w j T) ^ 2 := by
  have hd : ∀ j, MemLp (fun t => z'.a j t - z.a j t) 2 (μT T) := fun j => (hz'.a j).sub (hz.adm.a j)
  have hprim : ∀ j, ∀ t ∈ Icc 0 T, prim (fun t => z'.a j t - z.a j t) t = z'.w j t - z.w j t := by
    intro j t ht
    have hsub : uIcc 0 t ⊆ uIcc 0 T := by
      rw [uIcc_of_le ht.1, uIcc_of_le hT.le]; exact Icc_subset_Icc_right ht.2
    exact intervalIntegral.integral_sub ((ii_memLp hT (hz'.a j)).mono_set hsub)
      ((ii_memLp hT (hz.adm.a j)).mono_set hsub)
  set bfun : ℝ → ℝ := fun t => ∑ i, breg (ψ i) (ψ' i) (z.v2 i t) (z'.v2 i t) +
    ∑ j, breg r r' (z.w j t) (z'.w j t)
  set ib : ℝ → ℝ := fun t => ∑ j, (z.a j t * prim (fun t => z'.a j t - z.a j t) t +
    prim (z.a j) t * (z'.a j t - z.a j t))
  have iib : Integrable ib (μT T) := integrable_finsetSum _ fun j _ =>
    ((hz.adm.a j).integrable_mul (memLp_prim hT (hd j))).add
      ((memLp_prim hT (hz.adm.a j)).integrable_mul (hd j))
  have ilag := int_lagSrc (X := X) hψ hr hhL hhR hT hz.adm
  have ilag' := int_lagSrc (X := X) hψ hr hhL hhR hT (hz'.mix hz.adm)
  have hpt : ∀ t ∈ Ioc 0 T, bfun t = lagSrc X ψ r hL hR (z'.mix z) t - lagSrc X ψ r hL hR z t + ib t := by
    intro t ht
    have b1 : ∑ i, z'.v2 i t * ∑ j, X i j * z.ρ j t - ∑ i, z.v2 i t * ∑ j, X i j * z.ρ j t -
        ∑ i, hL i t * (z'.v2 i t - z.v2 i t) =
        -∑ i, ψ' i (z.v2 i t) * (z'.v2 i t - z.v2 i t) := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hρ : ∑ j, X i j * z.ρ j t = -∑ j, X i j * z.w j t := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun j _ => by rw [hz.ρw]; ring
      rw [hρ, hz.dual t ht i]; ring
    have b2 : ∑ i, z.v1 i t * ∑ j, X i j * z'.w j t - ∑ i, z.v1 i t * ∑ j, X i j * z.w j t +
        (∑ j, z.ρ j t * z'.a j t - ∑ j, z.ρ j t * z.a j t) +
        ∑ j, hR j t * (z'.w j t - z.w j t) + ib t =
        -∑ j, r' (z.w j t) * (z'.w j t - z.w j t) := by
      rw [swap (fun i => z.v1 i t) (fun j => z'.w j t), swap (fun i => z.v1 i t) (fun j => z.w j t),
        ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib,
        ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hp := hprim j t (Ioc_subset_Icc_self ht)
      rw [hz.v12, hz.ρw, hp, hz.grad t ht j]
      simp only [Path.w]; ring
    have hLdiff : ∑ i, hL i t * (z.v1 i t - z'.v2 i t) - ∑ i, hL i t * (z.v1 i t - z.v2 i t) =
        -∑ i, hL i t * (z'.v2 i t - z.v2 i t) := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    have hRdiff : ∑ j, hR j t * (z'.w j t + z.ρ j t) - ∑ j, hR j t * (z.w j t + z.ρ j t) =
        ∑ j, hR j t * (z'.w j t - z.w j t) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    have hbr1 : ∑ i, breg (ψ i) (ψ' i) (z.v2 i t) (z'.v2 i t) =
        ∑ i, ψ i (z'.v2 i t) - ∑ i, ψ i (z.v2 i t) - ∑ i, ψ' i (z.v2 i t) * (z'.v2 i t - z.v2 i t) := by
      simp only [breg, Finset.sum_sub_distrib]
    have hbr2 : ∑ j, breg r r' (z.w j t) (z'.w j t) =
        ∑ j, r (z'.w j t) - ∑ j, r (z.w j t) - ∑ j, r' (z.w j t) * (z'.w j t - z.w j t) := by
      simp only [breg, Finset.sum_sub_distrib]
    have ew : ∀ j, (z'.mix z).w j t = z'.w j t := fun j => rfl
    simp only [bfun, hbr1, hbr2, lagSrc, lag, ew, Path.mix] at *
    linarith
  have ibfun : Integrable bfun (μT T) :=
    ((ilag'.sub ilag).add iib).congr ((ae_restrict_iff' measurableSet_Ioc).2
      (Filter.Eventually.of_forall fun t ht => (hpt t ht).symm))
  refine ⟨ibfun, ?_⟩
  have hint : ∫ t in (0 : ℝ)..T, bfun t =
      (∫ t in (0 : ℝ)..T, lagSrc X ψ r hL hR (z'.mix z) t) -
      (∫ t in (0 : ℝ)..T, lagSrc X ψ r hL hR z t) + ∫ t in (0 : ℝ)..T, ib t := by
    have h1 : ∫ t in (0 : ℝ)..T, bfun t =
        ∫ t in (0 : ℝ)..T, (lagSrc X ψ r hL hR (z'.mix z) t - lagSrc X ψ r hL hR z t + ib t) :=
      intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun t ht =>
        hpt t (by rwa [uIoc_of_le hT.le] at ht))
    rw [h1, intervalIntegral.integral_add (f := fun t => lagSrc X ψ r hL hR (z'.mix z) t - lagSrc X ψ r hL hR z t)
        (ii_of hT (ilag'.sub ilag)) (ii_of hT iib),
      intervalIntegral.integral_sub (ii_of hT ilag') (ii_of hT ilag)]
  have hib : ∫ t in (0 : ℝ)..T, ib t = ∑ j, z.w j T * (z'.w j T - z.w j T) := by
    rw [sum_ibp hT hz.adm.a hd]
    exact Finset.sum_congr rfl fun j _ => by simp only [hprim j T ⟨hT.le, le_rfl⟩, Path.w]
  have hbd : 1 / 2 * ∑ j, z'.w j T ^ 2 - 1 / 2 * ∑ j, z.w j T ^ 2 -
      ∑ j, z.w j T * (z'.w j T - z.w j T) = 1 / 2 * ∑ j, (z'.w j T - z.w j T) ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  have ewT : ∀ j, (z'.mix z).w j T = z'.w j T := fun j => rfl
  simp only [actSrc, ewT]
  linarith

/-- **Exact Bregman identity for the max direction** (with sources). -/
theorem ben_max_bregman (hψ : ∀ i, SC (ψ i) (ψ' i) 0) (hr : SC r r' 0)
    (hhL : ∀ i, MemLp (hL i) 2 (μT T)) (hhR : ∀ j, MemLp (hR j) 2 (μT T))
    (hT : 0 < T) {z : Path ι κ} (hz : FlowSrc X ψ' r' hL hR T z) {z' : Path ι κ} (hz' : z'.Adm T) :
    Integrable (fun t => ∑ i, breg (ψ i) (ψ' i) (z.v1 i t) (z'.v1 i t) +
        ∑ j, breg r r' (-z.ρ j t) (-z'.ρ j t)) (μT T) ∧
    actSrc X ψ r hL hR T z - actSrc X ψ r hL hR T (z.mix z') =
      ∫ t in (0 : ℝ)..T, (∑ i, breg (ψ i) (ψ' i) (z.v1 i t) (z'.v1 i t) +
        ∑ j, breg r r' (-z.ρ j t) (-z'.ρ j t)) := by
  set bfun : ℝ → ℝ := fun t => ∑ i, breg (ψ i) (ψ' i) (z.v1 i t) (z'.v1 i t) +
    ∑ j, breg r r' (-z.ρ j t) (-z'.ρ j t)
  have ilag := int_lagSrc (X := X) hψ hr hhL hhR hT hz.adm
  have ilag' := int_lagSrc (X := X) hψ hr hhL hhR hT (hz.adm.mix hz')
  have hpt : ∀ t ∈ Ioc 0 T, bfun t = lagSrc X ψ r hL hR z t - lagSrc X ψ r hL hR (z.mix z') t := by
    intro t ht
    have b1 : ∑ i, z'.v1 i t * ∑ j, X i j * z.w j t - ∑ i, z.v1 i t * ∑ j, X i j * z.w j t +
        ∑ i, hL i t * (z'.v1 i t - z.v1 i t) =
        ∑ i, ψ' i (z.v1 i t) * (z'.v1 i t - z.v1 i t) := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hz.v12, hz.dual t ht i]; ring
    have b2 : ∑ i, z.v2 i t * ∑ j, X i j * z'.ρ j t - ∑ i, z.v2 i t * ∑ j, X i j * z.ρ j t +
        (∑ j, z'.ρ j t * z.a j t - ∑ j, z.ρ j t * z.a j t) +
        ∑ j, hR j t * (z'.ρ j t - z.ρ j t) =
        -∑ j, r' (z.w j t) * (z'.ρ j t - z.ρ j t) := by
      rw [swap (fun i => z.v2 i t) (fun j => z'.ρ j t), swap (fun i => z.v2 i t) (fun j => z.ρ j t),
        ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib,
        ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hz.grad t ht j]; ring
    have hLdiff : ∑ i, hL i t * (z'.v1 i t - z.v2 i t) - ∑ i, hL i t * (z.v1 i t - z.v2 i t) =
        ∑ i, hL i t * (z'.v1 i t - z.v1 i t) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    have hRdiff : ∑ j, hR j t * (z.w j t + z'.ρ j t) - ∑ j, hR j t * (z.w j t + z.ρ j t) =
        ∑ j, hR j t * (z'.ρ j t - z.ρ j t) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    have hbr1 : ∑ i, breg (ψ i) (ψ' i) (z.v1 i t) (z'.v1 i t) =
        ∑ i, ψ i (z'.v1 i t) - ∑ i, ψ i (z.v1 i t) - ∑ i, ψ' i (z.v1 i t) * (z'.v1 i t - z.v1 i t) := by
      simp only [breg, Finset.sum_sub_distrib]
    have hbr2 : ∑ j, breg r r' (-z.ρ j t) (-z'.ρ j t) =
        ∑ j, r (-z'.ρ j t) - ∑ j, r (-z.ρ j t) + ∑ j, r' (z.w j t) * (z'.ρ j t - z.ρ j t) := by
      simp only [breg]
      rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib]
      have heq : ∑ j, r' (-z.ρ j t) * (-z'.ρ j t - -z.ρ j t) =
          -∑ j, r' (z.w j t) * (z'.ρ j t - z.ρ j t) := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun j _ => by rw [hz.ρw, neg_neg]; ring
      rw [heq]; ring
    have ew : ∀ j, (z.mix z').w j t = z.w j t := fun j => rfl
    simp only [bfun, hbr1, hbr2, lagSrc, lag, ew, Path.mix] at *
    linarith
  have ibfun : Integrable bfun (μT T) :=
    (ilag.sub ilag').congr ((ae_restrict_iff' measurableSet_Ioc).2
      (Filter.Eventually.of_forall fun t ht => (hpt t ht).symm))
  refine ⟨ibfun, ?_⟩
  have hint : ∫ t in (0 : ℝ)..T, bfun t =
      (∫ t in (0 : ℝ)..T, lagSrc X ψ r hL hR z t) -
      ∫ t in (0 : ℝ)..T, lagSrc X ψ r hL hR (z.mix z') t := by
    have h1 : ∫ t in (0 : ℝ)..T, bfun t =
        ∫ t in (0 : ℝ)..T, (lagSrc X ψ r hL hR z t - lagSrc X ψ r hL hR (z.mix z') t) :=
      intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun t ht =>
        hpt t (by rwa [uIoc_of_le hT.le] at ht))
    rw [h1, intervalIntegral.integral_sub (ii_of hT ilag) (ii_of hT ilag')]
  have ewT : ∀ j, (z.mix z').w j T = z.w j T := fun j => rfl
  simp only [actSrc, ewT]
  linarith

/-- **`prop:ben-principle` with sources**: `z` is a saddle point of `actSrc` with value `0`. -/
theorem ben_saddle_src (hψ : ∀ i, SC (ψ i) (ψ' i) 0) (hr : SC r r' 0)
    (hhL : ∀ i, MemLp (hL i) 2 (μT T)) (hhR : ∀ j, MemLp (hR j) 2 (μT T))
    (hT : 0 < T) {z : Path ι κ} (hz : FlowSrc X ψ' r' hL hR T z) :
    IsSaddleSrc X ψ r hL hR T z ∧ actSrc X ψ r hL hR T z = 0 := by
  refine ⟨⟨hz.adm, fun z' hz' => ⟨?_, ?_⟩⟩, ben_value_src hT hz⟩
  · have hmin := (ben_min_bregman hψ hr hhL hhR hT hz hz').2
    have hnn : 0 ≤ ∫ t in (0 : ℝ)..T, (∑ i, breg (ψ i) (ψ' i) (z.v2 i t) (z'.v2 i t) +
        ∑ j, breg r r' (z.w j t) (z'.w j t)) :=
      intervalIntegral.integral_nonneg hT.le fun t _ => add_nonneg
        (Finset.sum_nonneg fun i _ => breg_nonneg (hψ i) _ _)
        (Finset.sum_nonneg fun j _ => breg_nonneg hr _ _)
    have hbd : 0 ≤ ∑ j, (z'.w j T - z.w j T) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    linarith
  · have hmax := (ben_max_bregman hψ hr hhL hhR hT hz hz').2
    have hnn : 0 ≤ ∫ t in (0 : ℝ)..T, (∑ i, breg (ψ i) (ψ' i) (z.v1 i t) (z'.v1 i t) +
        ∑ j, breg r r' (-z.ρ j t) (-z'.ρ j t)) :=
      intervalIntegral.integral_nonneg hT.le fun t _ => add_nonneg
        (Finset.sum_nonneg fun i _ => breg_nonneg (hψ i) _ _)
        (Finset.sum_nonneg fun j _ => breg_nonneg hr _ _)
    linarith

/-- **`prop:ben-principle`, uniqueness under strict convexity alone** (and with sources):
if `ψ_i` and `r` are strictly convex (`StrictConv`, no strong convexity needed), every saddle point
of `actSrc` agrees a.e. with the gradient-flow path `z`. -/
theorem ben_unique_strict_src (hψ : ∀ i, StrictConv (ψ i) (ψ' i)) (hr : StrictConv r r')
    (hhL : ∀ i, MemLp (hL i) 2 (μT T)) (hhR : ∀ j, MemLp (hR j) 2 (μT T))
    (hT : 0 < T) {z : Path ι κ} (hz : FlowSrc X ψ' r' hL hR T z)
    {z' : Path ι κ} (hz' : IsSaddleSrc X ψ r hL hR T z') :
    (∀ j, z'.w j =ᵐ[μT T] z.w j) ∧ (∀ i, z'.v2 i =ᵐ[μT T] z.v2 i) ∧
    (∀ i, z'.v1 i =ᵐ[μT T] z.v1 i) ∧ (∀ j, z'.ρ j =ᵐ[μT T] z.ρ j) := by
  have ⟨imin, hmin⟩ := ben_min_bregman (fun i => (hψ i).toSC) hr.toSC hhL hhR hT hz hz'.1
  have ⟨imax, hmax⟩ := ben_max_bregman (fun i => (hψ i).toSC) hr.toSC hhL hhR hT hz hz'.1
  have h3 := (hz'.2 z hz.adm).1
  have h4 := (hz'.2 z hz.adm).2
  have hbd : 0 ≤ ∑ j, (z'.w j T - z.w j T) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hnn_min : ∀ t, 0 ≤ ∑ i, breg (ψ i) (ψ' i) (z.v2 i t) (z'.v2 i t) +
      ∑ j, breg r r' (z.w j t) (z'.w j t) := fun t => add_nonneg
    (Finset.sum_nonneg fun i _ => breg_nonneg (hψ i).toSC _ _)
    (Finset.sum_nonneg fun j _ => breg_nonneg hr.toSC _ _)
  have hnn_max : ∀ t, 0 ≤ ∑ i, breg (ψ i) (ψ' i) (z.v1 i t) (z'.v1 i t) +
      ∑ j, breg r r' (-z.ρ j t) (-z'.ρ j t) := fun t => add_nonneg
    (Finset.sum_nonneg fun i _ => breg_nonneg (hψ i).toSC _ _)
    (Finset.sum_nonneg fun j _ => breg_nonneg hr.toSC _ _)
  have hnn_min_int : 0 ≤ ∫ t in (0 : ℝ)..T, (∑ i, breg (ψ i) (ψ' i) (z.v2 i t) (z'.v2 i t) +
      ∑ j, breg r r' (z.w j t) (z'.w j t)) :=
    intervalIntegral.integral_nonneg hT.le fun t _ => hnn_min t
  have hnn_max_int : 0 ≤ ∫ t in (0 : ℝ)..T, (∑ i, breg (ψ i) (ψ' i) (z.v1 i t) (z'.v1 i t) +
      ∑ j, breg r r' (-z.ρ j t) (-z'.ρ j t)) :=
    intervalIntegral.integral_nonneg hT.le fun t _ => hnn_max t
  have hint_min : ∫ t, (∑ i, breg (ψ i) (ψ' i) (z.v2 i t) (z'.v2 i t) +
      ∑ j, breg r r' (z.w j t) (z'.w j t)) ∂(μT T) = 0 := by
    rw [← intervalIntegral.integral_of_le hT.le]
    exact le_antisymm (by linarith) hnn_min_int
  have hint_max : ∫ t, (∑ i, breg (ψ i) (ψ' i) (z.v1 i t) (z'.v1 i t) +
      ∑ j, breg r r' (-z.ρ j t) (-z'.ρ j t)) ∂(μT T) = 0 := by
    rw [← intervalIntegral.integral_of_le hT.le]
    exact le_antisymm (by linarith) hnn_max_int
  have hae_min := (integral_eq_zero_iff_of_nonneg hnn_min imin).1 hint_min
  have hae_max := (integral_eq_zero_iff_of_nonneg hnn_max imax).1 hint_max
  refine ⟨fun j => ?_, fun i => ?_, fun i => ?_, fun j => ?_⟩
  · filter_upwards [hae_min] with t ht
    have hs1 : 0 ≤ ∑ i, breg (ψ i) (ψ' i) (z.v2 i t) (z'.v2 i t) :=
      Finset.sum_nonneg fun i _ => breg_nonneg (hψ i).toSC _ _
    have hs2 : 0 ≤ ∑ j, breg r r' (z.w j t) (z'.w j t) :=
      Finset.sum_nonneg fun j _ => breg_nonneg hr.toSC _ _
    have h0 : ∑ j, breg r r' (z.w j t) (z'.w j t) = 0 := by
      have : ∑ i, breg (ψ i) (ψ' i) (z.v2 i t) (z'.v2 i t) + ∑ j, breg r r' (z.w j t) (z'.w j t) = 0 := ht
      linarith
    have hj := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => breg_nonneg hr.toSC _ _).1 h0 j (Finset.mem_univ j)
    exact (eq_of_breg_eq_zero hr hj).symm
  · filter_upwards [hae_min] with t ht
    have hs1 : 0 ≤ ∑ i, breg (ψ i) (ψ' i) (z.v2 i t) (z'.v2 i t) :=
      Finset.sum_nonneg fun i _ => breg_nonneg (hψ i).toSC _ _
    have hs2 : 0 ≤ ∑ j, breg r r' (z.w j t) (z'.w j t) :=
      Finset.sum_nonneg fun j _ => breg_nonneg hr.toSC _ _
    have h0 : ∑ i, breg (ψ i) (ψ' i) (z.v2 i t) (z'.v2 i t) = 0 := by
      have : ∑ i, breg (ψ i) (ψ' i) (z.v2 i t) (z'.v2 i t) + ∑ j, breg r r' (z.w j t) (z'.w j t) = 0 := ht
      linarith
    have hi := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => breg_nonneg (hψ i).toSC _ _).1 h0 i (Finset.mem_univ i)
    exact (eq_of_breg_eq_zero (hψ i) hi).symm
  · filter_upwards [hae_max] with t ht
    have hs1 : 0 ≤ ∑ i, breg (ψ i) (ψ' i) (z.v1 i t) (z'.v1 i t) :=
      Finset.sum_nonneg fun i _ => breg_nonneg (hψ i).toSC _ _
    have hs2 : 0 ≤ ∑ j, breg r r' (-z.ρ j t) (-z'.ρ j t) :=
      Finset.sum_nonneg fun j _ => breg_nonneg hr.toSC _ _
    have h0 : ∑ i, breg (ψ i) (ψ' i) (z.v1 i t) (z'.v1 i t) = 0 := by
      have : ∑ i, breg (ψ i) (ψ' i) (z.v1 i t) (z'.v1 i t) + ∑ j, breg r r' (-z.ρ j t) (-z'.ρ j t) = 0 := ht
      linarith
    have hi := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => breg_nonneg (hψ i).toSC _ _).1 h0 i (Finset.mem_univ i)
    exact (eq_of_breg_eq_zero (hψ i) hi).symm
  · filter_upwards [hae_max] with t ht
    have hs1 : 0 ≤ ∑ i, breg (ψ i) (ψ' i) (z.v1 i t) (z'.v1 i t) :=
      Finset.sum_nonneg fun i _ => breg_nonneg (hψ i).toSC _ _
    have hs2 : 0 ≤ ∑ j, breg r r' (-z.ρ j t) (-z'.ρ j t) :=
      Finset.sum_nonneg fun j _ => breg_nonneg hr.toSC _ _
    have h0 : ∑ j, breg r r' (-z.ρ j t) (-z'.ρ j t) = 0 := by
      have : ∑ i, breg (ψ i) (ψ' i) (z.v1 i t) (z'.v1 i t) + ∑ j, breg r r' (-z.ρ j t) (-z'.ρ j t) = 0 := ht
      linarith
    have hj := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => breg_nonneg hr.toSC _ _).1 h0 j (Finset.mem_univ j)
    have hneg := eq_of_breg_eq_zero hr hj
    linarith

end FrozenCGMT.BENP
