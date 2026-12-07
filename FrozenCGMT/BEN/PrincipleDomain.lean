/-
**`prop:ben-principle` with restricted-domain `ψ*` (no global quadratic growth) and `L²(0, T)` sources.**

Closes the two remaining gaps of `prop:ben-principle`:
1. **Restricted-domain `ψ*` (no finiteness or quadratic growth on all of `ℝ`)**:
   * `ConvexOnDom D₀ D f f'`, `StrictConvOnDom D₀ D f f'`: convexity / strict convexity on a domain
     `D ⊆ ℝ` with derivative `f'` on `D₀ ⊆ D`.
   * `Path.AdmDom DL DR ψ r T z`: `z.Adm T` together with `ψ_i ∘ v₁_i, ψ_i ∘ v₂_i, r ∘ w_j, r ∘ (-ρ_j) ∈ L¹(0, T)`
     and a.e. membership in the domains `DL_i, DR`.
   * **`ben_saddle_dom_src`**, **`ben_unique_dom_src`**: every `FlowSrc` path in the domain is a saddle
     point of `actSrc` on `AdmDom` with value `0`, and unique a.e. under strict convexity on the domain.
2. **Part (b) with `L²(0, T)` sources and restricted-domain `ψ*`**:
   * **`gs_principle_L2`**: for `ℓ` convex `C²` with `ℓ'' ≤ A`, `r` convex `C²` with `r'' ≤ L`,
     `ψ*` convex on `D ⊇ D₀ ⊇ range ℓ'` with `(ψ*)' ∘ ℓ' = id`, and **`L²(0, T)` sources** `hsL, hsR`:
     the Carathéodory `H¹(0, T)` gradient flow `γ` exists and is unique (`gs_exists_L2`), its path is a
     saddle point of `actSrc` on `AdmDom` with value `0`, and is unique a.e. under strict convexity.
   * **`gs_principle_logistic`**: concrete instantiation for the **logistic loss** `ℓ(z) = log(1 + e^z)`
     with conjugate `ψ*(v) = v log v + (1 - v) log(1 - v)` on `D = [0, 1]`, `D₀ = (0, 1)` and `L²(0, T)`
     sources (covering both `r ≡ 0` and strictly convex `r`).
-/
import FrozenCGMT.BEN.PicardGlobal
import FrozenCGMT.BEN.PrincipleStrict

open MeasureTheory intervalIntegral Set
open scoped NNReal

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace FrozenCGMT.BENP

/-! ### Convexity on a restricted domain -/

/-- `f` is convex on `D` with derivative `f'` on `D₀ ⊆ D` (no global finiteness or growth). -/
structure ConvexOnDom (D₀ D : Set ℝ) (f f' : ℝ → ℝ) : Prop where
  breg_nonneg : ∀ a ∈ D₀, ∀ b ∈ D, 0 ≤ breg f f' a b

/-- `f` is strictly convex on `D` with derivative `f'` on `D₀ ⊆ D`. -/
structure StrictConvOnDom (D₀ D : Set ℝ) (f f' : ℝ → ℝ) : Prop extends ConvexOnDom D₀ D f f' where
  strict : ∀ a ∈ D₀, ∀ b ∈ D, breg f f' a b = 0 → a = b

lemma SC.convexOnDom {f f' : ℝ → ℝ} (h : SC f f' 0) : ConvexOnDom univ univ f f' :=
  ⟨fun a _ b _ => breg_nonneg h a b⟩

lemma StrictConv.strictConvOnDom {f f' : ℝ → ℝ} (h : StrictConv f f') :
    StrictConvOnDom univ univ f f' :=
  ⟨h.toSC.convexOnDom, fun a _ b _ hb => eq_of_breg_eq_zero h hb⟩

lemma breg_add_linear (f f' : ℝ → ℝ) (c a b : ℝ) :
    breg (fun v => f v + c * v) (fun v => f' v + c) a b = breg f f' a b := by
  simp only [breg]; ring

lemma ConvexOnDom.add_linear {D₀ D : Set ℝ} {f f' : ℝ → ℝ} (h : ConvexOnDom D₀ D f f') (c : ℝ) :
    ConvexOnDom D₀ D (fun v => f v + c * v) (fun v => f' v + c) :=
  ⟨fun a ha b hb => by rw [breg_add_linear]; exact h.breg_nonneg a ha b hb⟩

lemma StrictConvOnDom.add_linear {D₀ D : Set ℝ} {f f' : ℝ → ℝ} (h : StrictConvOnDom D₀ D f f') (c : ℝ) :
    StrictConvOnDom D₀ D (fun v => f v + c * v) (fun v => f' v + c) :=
  ⟨h.toConvexOnDom.add_linear c, fun a ha b hb h0 => by
    rw [breg_add_linear] at h0; exact h.strict a ha b hb h0⟩

/-! ### Domain-admissible paths and saddle-point principle -/

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- A path `z` is domain-admissible on `(0, T]` for `(DL, DR, ψ, r)` if it is `L²`-admissible,
the nonlinear terms `ψ_i ∘ v₁_i, ψ_i ∘ v₂_i, r ∘ w_j, r ∘ (-ρ_j)` are integrable on `(0, T]`,
and the values lie a.e. in `DL_i, DR`. -/
structure Path.AdmDom (DL : ι → Set ℝ) (DR : Set ℝ) (ψ : ι → ℝ → ℝ) (r : ℝ → ℝ)
    (T : ℝ) (z : Path ι κ) : Prop where
  adm : z.Adm T
  int_v1 : ∀ i, Integrable (fun t => ψ i (z.v1 i t)) (μT T)
  int_v2 : ∀ i, Integrable (fun t => ψ i (z.v2 i t)) (μT T)
  int_w : ∀ j, Integrable (fun t => r (z.w j t)) (μT T)
  int_ρ : ∀ j, Integrable (fun t => r (-z.ρ j t)) (μT T)
  mem_v1 : ∀ i, ∀ᵐ t ∂(μT T), z.v1 i t ∈ DL i
  mem_v2 : ∀ i, ∀ᵐ t ∂(μT T), z.v2 i t ∈ DL i
  mem_w : ∀ j, ∀ᵐ t ∂(μT T), z.w j t ∈ DR
  mem_ρ : ∀ j, ∀ᵐ t ∂(μT T), -z.ρ j t ∈ DR

lemma Path.AdmDom.mix {DL : ι → Set ℝ} {DR : Set ℝ} {ψ : ι → ℝ → ℝ} {r : ℝ → ℝ} {T : ℝ}
    {z₁ z₂ : Path ι κ} (h₁ : z₁.AdmDom DL DR ψ r T) (h₂ : z₂.AdmDom DL DR ψ r T) :
    (z₁.mix z₂).AdmDom DL DR ψ r T where
  adm := h₁.adm.mix h₂.adm
  int_v1 := h₂.int_v1
  int_v2 := h₁.int_v2
  int_w := h₁.int_w
  int_ρ := h₂.int_ρ
  mem_v1 := h₂.mem_v1
  mem_v2 := h₁.mem_v2
  mem_w := h₁.mem_w
  mem_ρ := h₂.mem_ρ

/-- `z` is a saddle point of `actSrc` on domain-admissible paths `AdmDom`. -/
def IsSaddleDom (X : ι → κ → ℝ) (DL : ι → Set ℝ) (DR : Set ℝ) (ψ : ι → ℝ → ℝ) (r : ℝ → ℝ)
    (hL : ι → ℝ → ℝ) (hR : κ → ℝ → ℝ) (T : ℝ) (z : Path ι κ) : Prop :=
  z.AdmDom DL DR ψ r T ∧ ∀ z' : Path ι κ, z'.AdmDom DL DR ψ r T →
    actSrc X ψ r hL hR T z ≤ actSrc X ψ r hL hR T (z'.mix z) ∧
    actSrc X ψ r hL hR T (z.mix z') ≤ actSrc X ψ r hL hR T z

variable {X : ι → κ → ℝ} {DL D₀L : ι → Set ℝ} {DR D₀R : Set ℝ}
  {ψ ψ' : ι → ℝ → ℝ} {r r' : ℝ → ℝ} {hL : ι → ℝ → ℝ} {hR : κ → ℝ → ℝ} {T : ℝ}

lemma int_lagSrc_dom (hhL : ∀ i, MemLp (hL i) 2 (μT T)) (hhR : ∀ j, MemLp (hR j) 2 (μT T))
    (hT : 0 < T) {z : Path ι κ} (hz : z.AdmDom DL DR ψ r T) :
    Integrable (lagSrc X ψ r hL hR z) (μT T) := by
  have hw : ∀ j, MemLp (z.w j) 2 (μT T) := fun j => memLp_prim hT (hz.adm.a j)
  have i1 : Integrable (fun t => ∑ i, z.v1 i t * ∑ j, X i j * z.w j t) (μT T) :=
    integrable_finsetSum _ fun i _ =>
      (hz.adm.v1 i).integrable_mul (memLp_finsetSum _ fun j _ => (hw j).const_mul _)
  have i2 : Integrable (fun t => ∑ i, z.v2 i t * ∑ j, X i j * z.ρ j t) (μT T) :=
    integrable_finsetSum _ fun i _ =>
      (hz.adm.v2 i).integrable_mul (memLp_finsetSum _ fun j _ => (hz.adm.ρ j).const_mul _)
  have i3 : Integrable (fun t => ∑ i, ψ i (z.v1 i t)) (μT T) :=
    integrable_finsetSum _ fun i _ => hz.int_v1 i
  have i4 : Integrable (fun t => ∑ i, ψ i (z.v2 i t)) (μT T) :=
    integrable_finsetSum _ fun i _ => hz.int_v2 i
  have i5 : Integrable (fun t => ∑ j, r (z.w j t)) (μT T) :=
    integrable_finsetSum _ fun j _ => hz.int_w j
  have i6 : Integrable (fun t => ∑ j, r (-z.ρ j t)) (μT T) :=
    integrable_finsetSum _ fun j _ => hz.int_ρ j
  have i7 : Integrable (fun t => ∑ j, z.ρ j t * z.a j t) (μT T) :=
    integrable_finsetSum _ fun j _ => (hz.adm.ρ j).integrable_mul (hz.adm.a j)
  have iL : Integrable (fun t => ∑ i, hL i t * (z.v1 i t - z.v2 i t)) (μT T) :=
    integrable_finsetSum _ fun i _ => (hhL i).integrable_mul ((hz.adm.v1 i).sub (hz.adm.v2 i))
  have iR : Integrable (fun t => ∑ j, hR j t * (z.w j t + z.ρ j t)) (μT T) :=
    integrable_finsetSum _ fun j _ => (hhR j).integrable_mul ((hw j).add (hz.adm.ρ j))
  exact ((((((((i1.add i2).sub i3).add i4).add i5).sub i6).add i7).add iL).add iR)

/-- **Exact Bregman identity for the min direction** (restricted domain, `L²` sources). -/
theorem ben_min_bregman_dom (hhL : ∀ i, MemLp (hL i) 2 (μT T)) (hhR : ∀ j, MemLp (hR j) 2 (μT T))
    (hT : 0 < T) {z : Path ι κ} (hz : FlowSrc X ψ' r' hL hR T z)
    (hzd : z.AdmDom DL DR ψ r T) {z' : Path ι κ} (hz' : z'.AdmDom DL DR ψ r T) :
    Integrable (fun t => ∑ i, breg (ψ i) (ψ' i) (z.v2 i t) (z'.v2 i t) +
        ∑ j, breg r r' (z.w j t) (z'.w j t)) (μT T) ∧
    actSrc X ψ r hL hR T (z'.mix z) - actSrc X ψ r hL hR T z =
      (∫ t in (0 : ℝ)..T, (∑ i, breg (ψ i) (ψ' i) (z.v2 i t) (z'.v2 i t) +
        ∑ j, breg r r' (z.w j t) (z'.w j t))) +
      1 / 2 * ∑ j, (z'.w j T - z.w j T) ^ 2 := by
  have hd : ∀ j, MemLp (fun t => z'.a j t - z.a j t) 2 (μT T) := fun j => (hz'.adm.a j).sub (hz.adm.a j)
  have hprim : ∀ j, ∀ t ∈ Icc 0 T, prim (fun t => z'.a j t - z.a j t) t = z'.w j t - z.w j t := by
    intro j t ht
    have hsub : uIcc 0 t ⊆ uIcc 0 T := by
      rw [uIcc_of_le ht.1, uIcc_of_le hT.le]; exact Icc_subset_Icc_right ht.2
    exact intervalIntegral.integral_sub ((ii_memLp hT (hz'.adm.a j)).mono_set hsub)
      ((ii_memLp hT (hz.adm.a j)).mono_set hsub)
  set bfun : ℝ → ℝ := fun t => ∑ i, breg (ψ i) (ψ' i) (z.v2 i t) (z'.v2 i t) +
    ∑ j, breg r r' (z.w j t) (z'.w j t)
  set ib : ℝ → ℝ := fun t => ∑ j, (z.a j t * prim (fun t => z'.a j t - z.a j t) t +
    prim (z.a j) t * (z'.a j t - z.a j t))
  have iib : Integrable ib (μT T) := integrable_finsetSum _ fun j _ =>
    ((hz.adm.a j).integrable_mul (memLp_prim hT (hd j))).add
      ((memLp_prim hT (hz.adm.a j)).integrable_mul (hd j))
  have ilag := int_lagSrc_dom (X := X) hhL hhR hT hzd
  have ilag' := int_lagSrc_dom (X := X) hhL hhR hT (hz'.mix hzd)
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

/-- **Exact Bregman identity for the max direction** (restricted domain, `L²` sources). -/
theorem ben_max_bregman_dom (hhL : ∀ i, MemLp (hL i) 2 (μT T)) (hhR : ∀ j, MemLp (hR j) 2 (μT T))
    (hT : 0 < T) {z : Path ι κ} (hz : FlowSrc X ψ' r' hL hR T z)
    (hzd : z.AdmDom DL DR ψ r T) {z' : Path ι κ} (hz' : z'.AdmDom DL DR ψ r T) :
    Integrable (fun t => ∑ i, breg (ψ i) (ψ' i) (z.v1 i t) (z'.v1 i t) +
        ∑ j, breg r r' (-z.ρ j t) (-z'.ρ j t)) (μT T) ∧
    actSrc X ψ r hL hR T z - actSrc X ψ r hL hR T (z.mix z') =
      ∫ t in (0 : ℝ)..T, (∑ i, breg (ψ i) (ψ' i) (z.v1 i t) (z'.v1 i t) +
        ∑ j, breg r r' (-z.ρ j t) (-z'.ρ j t)) := by
  set bfun : ℝ → ℝ := fun t => ∑ i, breg (ψ i) (ψ' i) (z.v1 i t) (z'.v1 i t) +
    ∑ j, breg r r' (-z.ρ j t) (-z'.ρ j t)
  have ilag := int_lagSrc_dom (X := X) hhL hhR hT hzd
  have ilag' := int_lagSrc_dom (X := X) hhL hhR hT (hzd.mix hz')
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

/-- **`prop:ben-principle` (a) with restricted-domain `ψ*` and `L²(0, T)` sources**:
`z` is a saddle point of `actSrc` on `AdmDom` with value `0`. -/
theorem ben_saddle_dom_src (hψ : ∀ i, ConvexOnDom (D₀L i) (DL i) (ψ i) (ψ' i))
    (hr : ConvexOnDom D₀R DR r r')
    (hhL : ∀ i, MemLp (hL i) 2 (μT T)) (hhR : ∀ j, MemLp (hR j) 2 (μT T))
    (hT : 0 < T) {z : Path ι κ} (hz : FlowSrc X ψ' r' hL hR T z) (hzd : z.AdmDom DL DR ψ r T)
    (hzL : ∀ i, ∀ᵐ t ∂(μT T), z.v2 i t ∈ D₀L i) (hzR : ∀ j, ∀ᵐ t ∂(μT T), z.w j t ∈ D₀R) :
    IsSaddleDom X DL DR ψ r hL hR T z ∧ actSrc X ψ r hL hR T z = 0 := by
  refine ⟨⟨hzd, fun z' hz' => ⟨?_, ?_⟩⟩, ben_value_src hT hz⟩
  · have ⟨_, hmin⟩ := ben_min_bregman_dom (DL := DL) (DR := DR) hhL hhR hT hz hzd hz'
    have hnn_ae : ∀ᵐ t ∂(μT T), 0 ≤ ∑ i, breg (ψ i) (ψ' i) (z.v2 i t) (z'.v2 i t) +
        ∑ j, breg r r' (z.w j t) (z'.w j t) := by
      have hL1 := ae_all_iff.2 hzL
      have hL2 := ae_all_iff.2 hz'.mem_v2
      have hR1 := ae_all_iff.2 hzR
      have hR2 := ae_all_iff.2 hz'.mem_w
      filter_upwards [hL1, hL2, hR1, hR2] with t ha1 ha2 hb1 hb2
      exact add_nonneg
        (Finset.sum_nonneg fun i _ => (hψ i).breg_nonneg _ (ha1 i) _ (ha2 i))
        (Finset.sum_nonneg fun j _ => hr.breg_nonneg _ (hb1 j) _ (hb2 j))
    have hnn : 0 ≤ ∫ t in (0 : ℝ)..T, (∑ i, breg (ψ i) (ψ' i) (z.v2 i t) (z'.v2 i t) +
        ∑ j, breg r r' (z.w j t) (z'.w j t)) := by
      rw [intervalIntegral.integral_of_le hT.le]
      exact integral_nonneg_of_ae hnn_ae
    have hbd : 0 ≤ ∑ j, (z'.w j T - z.w j T) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    linarith
  · have ⟨_, hmax⟩ := ben_max_bregman_dom (DL := DL) (DR := DR) hhL hhR hT hz hzd hz'
    have hnn_ae : ∀ᵐ t ∂(μT T), 0 ≤ ∑ i, breg (ψ i) (ψ' i) (z.v1 i t) (z'.v1 i t) +
        ∑ j, breg r r' (-z.ρ j t) (-z'.ρ j t) := by
      have hL1 := ae_all_iff.2 hzL
      have hL2 := ae_all_iff.2 hz'.mem_v1
      have hR1 := ae_all_iff.2 hzR
      have hR2 := ae_all_iff.2 hz'.mem_ρ
      filter_upwards [hL1, hL2, hR1, hR2] with t ha1 ha2 hb1 hb2
      exact add_nonneg
        (Finset.sum_nonneg fun i _ => by rw [hz.v12]; exact (hψ i).breg_nonneg _ (ha1 i) _ (ha2 i))
        (Finset.sum_nonneg fun j _ => by rw [hz.ρw, neg_neg]; exact hr.breg_nonneg _ (hb1 j) _ (hb2 j))
    have hnn : 0 ≤ ∫ t in (0 : ℝ)..T, (∑ i, breg (ψ i) (ψ' i) (z.v1 i t) (z'.v1 i t) +
        ∑ j, breg r r' (-z.ρ j t) (-z'.ρ j t)) := by
      rw [intervalIntegral.integral_of_le hT.le]
      exact integral_nonneg_of_ae hnn_ae
    linarith

/-- **`prop:ben-principle` (a), uniqueness under strict convexity on a restricted domain**
(with `L²(0, T)` sources). -/
theorem ben_unique_dom_src (hψ : ∀ i, StrictConvOnDom (D₀L i) (DL i) (ψ i) (ψ' i))
    (hr : StrictConvOnDom D₀R DR r r')
    (hhL : ∀ i, MemLp (hL i) 2 (μT T)) (hhR : ∀ j, MemLp (hR j) 2 (μT T))
    (hT : 0 < T) {z : Path ι κ} (hz : FlowSrc X ψ' r' hL hR T z) (hzd : z.AdmDom DL DR ψ r T)
    (hzL : ∀ i, ∀ᵐ t ∂(μT T), z.v2 i t ∈ D₀L i) (hzR : ∀ j, ∀ᵐ t ∂(μT T), z.w j t ∈ D₀R)
    {z' : Path ι κ} (hz' : IsSaddleDom X DL DR ψ r hL hR T z') :
    (∀ j, z'.w j =ᵐ[μT T] z.w j) ∧ (∀ i, z'.v2 i =ᵐ[μT T] z.v2 i) ∧
    (∀ i, z'.v1 i =ᵐ[μT T] z.v1 i) ∧ (∀ j, z'.ρ j =ᵐ[μT T] z.ρ j) := by
  have ⟨imin, hmin⟩ := ben_min_bregman_dom (DL := DL) (DR := DR) hhL hhR hT hz hzd hz'.1
  have ⟨imax, hmax⟩ := ben_max_bregman_dom (DL := DL) (DR := DR) hhL hhR hT hz hzd hz'.1
  have h3 := (hz'.2 z hzd).1
  have h4 := (hz'.2 z hzd).2
  have hbd : 0 ≤ ∑ j, (z'.w j T - z.w j T) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hL1 := ae_all_iff.2 hzL
  have hR1 := ae_all_iff.2 hzR
  have hL2_v2 := ae_all_iff.2 hz'.1.mem_v2
  have hL2_v1 := ae_all_iff.2 hz'.1.mem_v1
  have hR2_w := ae_all_iff.2 hz'.1.mem_w
  have hR2_ρ := ae_all_iff.2 hz'.1.mem_ρ
  have hnn_min : ∀ᵐ t ∂(μT T), 0 ≤ ∑ i, breg (ψ i) (ψ' i) (z.v2 i t) (z'.v2 i t) +
      ∑ j, breg r r' (z.w j t) (z'.w j t) := by
    filter_upwards [hL1, hL2_v2, hR1, hR2_w] with t ha1 ha2 hb1 hb2
    exact add_nonneg
      (Finset.sum_nonneg fun i _ => (hψ i).breg_nonneg _ (ha1 i) _ (ha2 i))
      (Finset.sum_nonneg fun j _ => hr.breg_nonneg _ (hb1 j) _ (hb2 j))
  have hnn_max : ∀ᵐ t ∂(μT T), 0 ≤ ∑ i, breg (ψ i) (ψ' i) (z.v1 i t) (z'.v1 i t) +
      ∑ j, breg r r' (-z.ρ j t) (-z'.ρ j t) := by
    filter_upwards [hL1, hL2_v1, hR1, hR2_ρ] with t ha1 ha2 hb1 hb2
    exact add_nonneg
      (Finset.sum_nonneg fun i _ => by rw [hz.v12]; exact (hψ i).breg_nonneg _ (ha1 i) _ (ha2 i))
      (Finset.sum_nonneg fun j _ => by rw [hz.ρw, neg_neg]; exact hr.breg_nonneg _ (hb1 j) _ (hb2 j))
  have hnn_min_int : 0 ≤ ∫ t in (0 : ℝ)..T, (∑ i, breg (ψ i) (ψ' i) (z.v2 i t) (z'.v2 i t) +
      ∑ j, breg r r' (z.w j t) (z'.w j t)) := by
    rw [intervalIntegral.integral_of_le hT.le]
    exact integral_nonneg_of_ae hnn_min
  have hnn_max_int : 0 ≤ ∫ t in (0 : ℝ)..T, (∑ i, breg (ψ i) (ψ' i) (z.v1 i t) (z'.v1 i t) +
      ∑ j, breg r r' (-z.ρ j t) (-z'.ρ j t)) := by
    rw [intervalIntegral.integral_of_le hT.le]
    exact integral_nonneg_of_ae hnn_max
  have hint_min : ∫ t, (∑ i, breg (ψ i) (ψ' i) (z.v2 i t) (z'.v2 i t) +
      ∑ j, breg r r' (z.w j t) (z'.w j t)) ∂(μT T) = 0 := by
    rw [← intervalIntegral.integral_of_le hT.le]
    exact le_antisymm (by linarith) hnn_min_int
  have hint_max : ∫ t, (∑ i, breg (ψ i) (ψ' i) (z.v1 i t) (z'.v1 i t) +
      ∑ j, breg r r' (-z.ρ j t) (-z'.ρ j t)) ∂(μT T) = 0 := by
    rw [← intervalIntegral.integral_of_le hT.le]
    exact le_antisymm (by linarith) hnn_max_int
  have hae_min := (integral_eq_zero_iff_of_nonneg_ae hnn_min imin).1 hint_min
  have hae_max := (integral_eq_zero_iff_of_nonneg_ae hnn_max imax).1 hint_max
  refine ⟨fun j => ?_, fun i => ?_, fun i => ?_, fun j => ?_⟩
  · filter_upwards [hae_min, hL1, hL2_v2, hR1, hR2_w] with t ht ha1 ha2 hb1 hb2
    have hs1 : 0 ≤ ∑ i, breg (ψ i) (ψ' i) (z.v2 i t) (z'.v2 i t) :=
      Finset.sum_nonneg fun i _ => (hψ i).breg_nonneg _ (ha1 i) _ (ha2 i)
    have hs2 : 0 ≤ ∑ j, breg r r' (z.w j t) (z'.w j t) :=
      Finset.sum_nonneg fun j _ => hr.breg_nonneg _ (hb1 j) _ (hb2 j)
    have h0 : ∑ j, breg r r' (z.w j t) (z'.w j t) = 0 := by
      have : ∑ i, breg (ψ i) (ψ' i) (z.v2 i t) (z'.v2 i t) + ∑ j, breg r r' (z.w j t) (z'.w j t) = 0 := ht
      linarith
    have hj := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => hr.breg_nonneg _ (hb1 j) _ (hb2 j)).1
      h0 j (Finset.mem_univ j)
    exact (hr.strict _ (hb1 j) _ (hb2 j) hj).symm
  · filter_upwards [hae_min, hL1, hL2_v2, hR1, hR2_w] with t ht ha1 ha2 hb1 hb2
    have hs1 : 0 ≤ ∑ i, breg (ψ i) (ψ' i) (z.v2 i t) (z'.v2 i t) :=
      Finset.sum_nonneg fun i _ => (hψ i).breg_nonneg _ (ha1 i) _ (ha2 i)
    have hs2 : 0 ≤ ∑ j, breg r r' (z.w j t) (z'.w j t) :=
      Finset.sum_nonneg fun j _ => hr.breg_nonneg _ (hb1 j) _ (hb2 j)
    have h0 : ∑ i, breg (ψ i) (ψ' i) (z.v2 i t) (z'.v2 i t) = 0 := by
      have : ∑ i, breg (ψ i) (ψ' i) (z.v2 i t) (z'.v2 i t) + ∑ j, breg r r' (z.w j t) (z'.w j t) = 0 := ht
      linarith
    have hi := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => (hψ i).breg_nonneg _ (ha1 i) _ (ha2 i)).1
      h0 i (Finset.mem_univ i)
    exact ((hψ i).strict _ (ha1 i) _ (ha2 i) hi).symm
  · filter_upwards [hae_max, hL1, hL2_v1, hR1, hR2_ρ] with t ht ha1 ha2 hb1 hb2
    have hs1 : 0 ≤ ∑ i, breg (ψ i) (ψ' i) (z.v1 i t) (z'.v1 i t) :=
      Finset.sum_nonneg fun i _ => by rw [hz.v12]; exact (hψ i).breg_nonneg _ (ha1 i) _ (ha2 i)
    have hs2 : 0 ≤ ∑ j, breg r r' (-z.ρ j t) (-z'.ρ j t) :=
      Finset.sum_nonneg fun j _ => by rw [hz.ρw, neg_neg]; exact hr.breg_nonneg _ (hb1 j) _ (hb2 j)
    have h0 : ∑ i, breg (ψ i) (ψ' i) (z.v1 i t) (z'.v1 i t) = 0 := by
      have : ∑ i, breg (ψ i) (ψ' i) (z.v1 i t) (z'.v1 i t) + ∑ j, breg r r' (-z.ρ j t) (-z'.ρ j t) = 0 := ht
      linarith
    have hi := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => by
      rw [hz.v12]; exact (hψ i).breg_nonneg _ (ha1 i) _ (ha2 i)).1 h0 i (Finset.mem_univ i)
    rw [hz.v12] at hi ⊢
    exact ((hψ i).strict _ (ha1 i) _ (ha2 i) hi).symm
  · filter_upwards [hae_max, hL1, hL2_v1, hR1, hR2_ρ] with t ht ha1 ha2 hb1 hb2
    have hs1 : 0 ≤ ∑ i, breg (ψ i) (ψ' i) (z.v1 i t) (z'.v1 i t) :=
      Finset.sum_nonneg fun i _ => by rw [hz.v12]; exact (hψ i).breg_nonneg _ (ha1 i) _ (ha2 i)
    have hs2 : 0 ≤ ∑ j, breg r r' (-z.ρ j t) (-z'.ρ j t) :=
      Finset.sum_nonneg fun j _ => by rw [hz.ρw, neg_neg]; exact hr.breg_nonneg _ (hb1 j) _ (hb2 j)
    have h0 : ∑ j, breg r r' (-z.ρ j t) (-z'.ρ j t) = 0 := by
      have : ∑ i, breg (ψ i) (ψ' i) (z.v1 i t) (z'.v1 i t) + ∑ j, breg r r' (-z.ρ j t) (-z'.ρ j t) = 0 := ht
      linarith
    have hj := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => by
      rw [hz.ρw, neg_neg]; exact hr.breg_nonneg _ (hb1 j) _ (hb2 j)).1 h0 j (Finset.mem_univ j)
    rw [hz.ρw, neg_neg] at hj
    have hneg := hr.strict _ (hb1 j) _ (hb2 j) hj
    rw [hz.ρw]; linarith

end FrozenCGMT.BENP

/-! ### Part (b) with `L²(0, T)` sources & restricted-domain `ψ*`, and the logistic loss -/

namespace FrozenCGMT.BENRow

open FrozenCGMT.BENP

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

local notation "Ew" => EuclideanSpace ℝ κ

/-- **`prop:ben-principle` (b) with `L²(0, T)` sources and restricted-domain `ψ*`**:
for `ℓ` convex `C²` with `ℓ'' ≤ A`, `r` convex `C²` with `r'' ≤ L`, `ψ*` convex on `D ⊇ D₀ ⊇ range ℓ'`
with `(ψ*)' ∘ ℓ' = id` (no finiteness or quadratic growth on all of `ℝ`), and **`L²(0, T)` sources**:
the Carathéodory `H¹(0, T)` gradient flow `γ` exists and is unique, its path is a saddle point of
`actSrc` on `AdmDom` with value `0`, and is unique a.e. under strict convexity on `(D₀, D)`. -/
theorem gs_principle_L2 {X : ι → κ → ℝ} {s A μ L T : ℝ} {ψ dψ lp r r' : ℝ → ℝ}
    {D₀ D : Set ℝ} (hD : D₀ ⊆ D)
    (H : DLossHyp lp A) (hrange : ∀ u, lp u ∈ D₀) (hlp : ∀ u, dψ (lp u) = u) (ξ : ι → ℝ)
    (hψ : ConvexOnDom D₀ D ψ dψ)
    (hψ_int : ∀ v : ℝ → ℝ, MemLp v 2 (μT T) → (∀ t, v t ∈ D₀) → Integrable (fun t => ψ (v t)) (μT T))
    (hs : 0 ≤ s) (hX : OpB X s) (hL : 0 ≤ L) (hr : ML r' μ L) (hrs : SC r r' 0)
    {hsL : ι → ℝ → ℝ} {hsR : κ → ℝ → ℝ}
    (hhL : ∀ i, MemLp (hsL i) 2 (μT T)) (hhR : ∀ j, MemLp (hsR j) 2 (μT T)) (hT : 0 < T) :
    ∃ γ : ℝ → Ew, Continuous γ ∧ γ 0 = 0 ∧
      (∀ t ∈ Icc (0 : ℝ) T, γ t = ∫ u in (0 : ℝ)..t, -Gs X lp r' ξ hsL hsR u (γ u)) ∧
      (∀ γ' : ℝ → Ew, ContinuousOn γ' (Icc 0 T) →
        (∀ t ∈ Icc (0 : ℝ) T, γ' t = ∫ u in (0 : ℝ)..t, -Gs X lp r' ξ hsL hsR u (γ' u)) →
        EqOn γ' γ (Icc 0 T)) ∧
      FlowSrc X (fun i v => dψ v + ξ i) r' hsL hsR T (gsPathL2 X lp r' ξ hsL hsR γ) ∧
      IsSaddleDom X (fun _ => D) univ (fun i v => ψ v + ξ i * v) r hsL hsR T (gsPathL2 X lp r' ξ hsL hsR γ) ∧
      actSrc X (fun i v => ψ v + ξ i * v) r hsL hsR T (gsPathL2 X lp r' ξ hsL hsR γ) = 0 ∧
      (StrictConvOnDom D₀ D ψ dψ → StrictConv r r' →
        ∀ z', IsSaddleDom X (fun _ => D) univ (fun i v => ψ v + ξ i * v) r hsL hsR T z' →
        (∀ j, z'.w j =ᵐ[μT T] (gsPathL2 X lp r' ξ hsL hsR γ).w j) ∧
        (∀ i, z'.v2 i =ᵐ[μT T] (gsPathL2 X lp r' ξ hsL hsR γ).v2 i) ∧
        (∀ i, z'.v1 i =ᵐ[μT T] (gsPathL2 X lp r' ξ hsL hsR γ).v1 i) ∧
        ∀ j, z'.ρ j =ᵐ[μT T] (gsPathL2 X lp r' ξ hsL hsR γ).ρ j) := by
  obtain ⟨γ, hγc, h0, hγeq, hγuniq, hflow⟩ := gs_exists_L2 H hlp ξ hs hX hL hr hT hhL hhR
  set z := gsPathL2 X lp r' ξ hsL hsR γ
  have hv2_D0 : ∀ i t, z.v2 i t ∈ D₀ := fun i t => hrange _
  have hv1_D0 : ∀ i t, z.v1 i t ∈ D₀ := fun i t => hrange _
  have hint_r : ∀ f : ℝ → ℝ, MemLp f 2 (μT T) → Integrable (fun t => r (f t)) (μT T) := fun f hf => by
    obtain ⟨C, hgr⟩ := hrs.growth
    have hdom : Integrable (fun t => C * (1 + f t ^ 2)) (μT T) :=
      ((integrable_const (1 : ℝ)).add (hf.integrable_sq)).const_mul C
    refine hdom.mono' (hrs.cont.comp_aestronglyMeasurable hf.aestronglyMeasurable) ?_
    filter_upwards with t
    rw [Real.norm_eq_abs]
    exact hgr (f t)
  have hzd : z.AdmDom (fun _ => D) univ (fun i v => ψ v + ξ i * v) r T :=
    { adm := hflow.adm
      int_v1 := fun i =>
        (hψ_int (z.v1 i) (hflow.adm.v1 i) (hv1_D0 i)).add
          (((hflow.adm.v1 i).integrable one_le_two).const_mul (ξ i))
      int_v2 := fun i =>
        (hψ_int (z.v2 i) (hflow.adm.v2 i) (hv2_D0 i)).add
          (((hflow.adm.v2 i).integrable one_le_two).const_mul (ξ i))
      int_w := fun j => hint_r (z.w j) (memLp_prim hT (hflow.adm.a j))
      int_ρ := fun j => hint_r (fun t => -z.ρ j t) (hflow.adm.ρ j).neg
      mem_v1 := fun i => Filter.Eventually.of_forall fun t => hD (hv1_D0 i t)
      mem_v2 := fun i => Filter.Eventually.of_forall fun t => hD (hv2_D0 i t)
      mem_w := fun _ => Filter.Eventually.of_forall fun _ => trivial
      mem_ρ := fun _ => Filter.Eventually.of_forall fun _ => trivial }
  have hψL : ∀ i, ConvexOnDom D₀ D (fun v => ψ v + ξ i * v) (fun v => dψ v + ξ i) :=
    fun i => hψ.add_linear (ξ i)
  have hzL : ∀ i, ∀ᵐ t ∂(μT T), z.v2 i t ∈ D₀ := fun i => Filter.Eventually.of_forall (hv2_D0 i)
  have hzR : ∀ j, ∀ᵐ t ∂(μT T), z.w j t ∈ (univ : Set ℝ) := fun _ => Filter.Eventually.of_forall fun _ => trivial
  obtain ⟨hsad, hval⟩ := ben_saddle_dom_src hψL hrs.convexOnDom hhL hhR hT hflow hzd hzL hzR
  refine ⟨γ, hγc, h0, hγeq, hγuniq, hflow, hsad, hval, fun hψs hrs' z' hz' => ?_⟩
  exact ben_unique_dom_src (fun i => hψs.add_linear (ξ i)) hrs'.strictConvOnDom
    hhL hhR hT hflow hzd hzL hzR hz'

/-! ### Concrete instance: logistic loss `ℓ(z) = log(1 + e^z)` with `ψ*` on `[0, 1]` -/

/-- Derivative of the logistic loss `ℓ(z) = log(1 + e^z)`: the sigmoid `σ(z) = (1 + e^{-z})⁻¹`. -/
noncomputable def logLp (z : ℝ) : ℝ := (1 + Real.exp (-z))⁻¹

/-- Legendre conjugate of the logistic loss on `[0, 1]`: binary negative entropy
`ψ*(v) = v log v + (1 - v) log(1 - v)` (with `0 log 0 = 0`). -/
noncomputable def logPsi (v : ℝ) : ℝ := v * Real.log v + (1 - v) * Real.log (1 - v)

/-- Derivative of `logPsi` on `(0, 1)`: the logit `log(v / (1 - v))`. -/
noncomputable def logDPsi (v : ℝ) : ℝ := Real.log (v / (1 - v))

lemma logLp_mem_Ioo (z : ℝ) : logLp z ∈ Ioo (0 : ℝ) 1 := by
  have he : 0 < Real.exp (-z) := Real.exp_pos (-z)
  refine ⟨inv_pos.2 (by linarith), ?_⟩
  rw [logLp, inv_lt_one_iff₀]
  right; linarith

lemma logDPsi_logLp (z : ℝ) : logDPsi (logLp z) = z := by
  have h1 : 0 < 1 + Real.exp (-z) := by linarith [Real.exp_pos (-z)]
  have hsub : 1 - logLp z = Real.exp (-z) / (1 + Real.exp (-z)) := by
    simp only [logLp]; field_simp; ring
  have hdiv : logLp z / (1 - logLp z) = Real.exp z := by
    rw [hsub, logLp, Real.exp_neg]
    have he : Real.exp z ≠ 0 := (Real.exp_pos z).ne'
    field_simp
  simp only [logDPsi, hdiv, Real.log_exp]

lemma hasDerivAt_logLp (z : ℝ) : HasDerivAt logLp (logLp z * (1 - logLp z)) z := by
  have h1 : 0 < 1 + Real.exp (-z) := by linarith [Real.exp_pos (-z)]
  have hd1 : HasDerivAt (fun x => 1 + Real.exp (-x)) (-Real.exp (-z)) z := by
    have := (Real.hasDerivAt_exp (-z)).comp z (hasDerivAt_neg z)
    simpa using this.const_add (1 : ℝ)
  have hd2 : HasDerivAt logLp (-(-Real.exp (-z)) / (1 + Real.exp (-z)) ^ 2) z := hd1.inv h1.ne'
  have heq : -(-Real.exp (-z)) / (1 + Real.exp (-z)) ^ 2 = logLp z * (1 - logLp z) := by
    simp only [logLp]; field_simp; ring
  rwa [heq] at hd2

lemma logLp_dLossHyp : DLossHyp logLp (1 / 4) where
  hA := by norm_num
  cd := (contDiff_const.add (Real.contDiff_exp.comp contDiff_neg)).inv fun x =>
    (by linarith [Real.exp_pos (-x)] : 1 + Real.exp (-x) ≠ 0)
  mono a b := by
    have hmono : Monotone logLp :=
      monotone_of_deriv_nonneg (fun x => (hasDerivAt_logLp x).differentiableAt) fun x => by
        rw [(hasDerivAt_logLp x).deriv]
        have hm := logLp_mem_Ioo x
        exact mul_nonneg hm.1.le (sub_nonneg.2 hm.2.le)
    rcases le_total a b with hab | hba
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 (hmono hab)) (sub_nonpos.2 hab)
    · exact mul_nonneg (sub_nonneg.2 (hmono hba)) (sub_nonneg.2 hba)
  lip a b := by
    have hbd : ∀ x, ‖deriv logLp x‖ ≤ 1 / 4 := fun x => by
      rw [(hasDerivAt_logLp x).deriv]
      have hm := logLp_mem_Ioo x
      have hnn : 0 ≤ logLp x * (1 - logLp x) := mul_nonneg hm.1.le (sub_nonneg.2 hm.2.le)
      rw [Real.norm_of_nonneg hnn]
      nlinarith [sq_nonneg (logLp x - 1 / 2)]
    have hlip := Convex.lipschitzOnWith_of_nnNorm_deriv_le (fun x _ => (hasDerivAt_logLp x).differentiableAt)
      (C := (1 / 4 : ℝ≥0)) (fun x _ => by exact_mod_cast hbd x) convex_univ
    simpa [Real.dist_eq] using hlip.dist_le_mul a (mem_univ a) b (mem_univ b)

lemma strictConvOnDom_logPsi : StrictConvOnDom (Ioo (0 : ℝ) 1) (Icc (0 : ℝ) 1) logPsi logDPsi := by
  -- Helper: `breg logPsi logDPsi a b ≥ 0` and `= 0 → a = b` for `a ∈ (0, 1)`, `b ∈ [0, 1]`.
  have hmain : ∀ a ∈ Ioo (0 : ℝ) 1, ∀ b ∈ Icc (0 : ℝ) 1,
      0 ≤ breg logPsi logDPsi a b ∧ (breg logPsi logDPsi a b = 0 → a = b) := by
    intro a ha b hb
    have ha0 : 0 < a := ha.1
    have ha1 : 0 < 1 - a := sub_pos.2 ha.2
    by_cases hb0 : b = 0
    · subst hb0
      have heq : breg logPsi logDPsi a 0 = -Real.log (1 - a) := by
        simp only [breg, logPsi, logDPsi, Real.log_zero, mul_zero, sub_zero, Real.log_one, zero_add]
        rw [Real.log_div ha0.ne' ha1.ne']; ring
      have hpos : 0 < -Real.log (1 - a) := neg_pos.2 (Real.log_neg ha1 (by linarith))
      exact ⟨by linarith, fun h => by linarith⟩
    · by_cases hb1 : b = 1
      · subst hb1
        have heq : breg logPsi logDPsi a 1 = -Real.log a := by
          simp only [breg, logPsi, logDPsi, Real.log_one, mul_zero, sub_self, Real.log_zero, add_zero]
          rw [Real.log_div ha0.ne' ha1.ne']; ring
        have hpos : 0 < -Real.log a := neg_pos.2 (Real.log_neg ha0 ha.2)
        exact ⟨by linarith, fun h => by linarith⟩
      · have hb0' : 0 < b := lt_of_le_of_ne hb.1 (Ne.symm hb0)
        have hb1' : 0 < 1 - b := sub_pos.2 (lt_of_le_of_ne hb.2 hb1)
        have heq : breg logPsi logDPsi a b =
            -(b * Real.log (a / b) + (1 - b) * Real.log ((1 - a) / (1 - b))) := by
          simp only [breg, logPsi, logDPsi]
          rw [Real.log_div ha0.ne' ha1.ne', Real.log_div ha0.ne' hb0'.ne', Real.log_div ha1.ne' hb1'.ne']
          ring
        have h1 : Real.log (a / b) ≤ a / b - 1 := Real.log_le_sub_one_of_pos (div_pos ha0 hb0')
        have h2 : Real.log ((1 - a) / (1 - b)) ≤ (1 - a) / (1 - b) - 1 :=
          Real.log_le_sub_one_of_pos (div_pos ha1 hb1')
        have hm1 : b * Real.log (a / b) ≤ a - b := by
          have := mul_le_mul_of_nonneg_left h1 hb0'.le
          have e : b * (a / b - 1) = a - b := by field_simp
          linarith
        have hm2 : (1 - b) * Real.log ((1 - a) / (1 - b)) ≤ b - a := by
          have := mul_le_mul_of_nonneg_left h2 hb1'.le
          have e : (1 - b) * ((1 - a) / (1 - b) - 1) = b - a := by field_simp; ring
          linarith
        refine ⟨by linarith, fun h0 => ?_⟩
        have hsum : b * Real.log (a / b) + (1 - b) * Real.log ((1 - a) / (1 - b)) = 0 := by linarith
        have he1 : b * Real.log (a / b) = a - b := by linarith
        have hlog1 : Real.log (a / b) = a / b - 1 := by
          have : b * Real.log (a / b) = b * (a / b - 1) := by field_simp; linarith
          exact mul_left_cancel₀ hb0'.ne' this
        have hrat : a / b = 1 := by
          by_contra hne
          exact (Real.log_lt_sub_one_of_pos (div_pos ha0 hb0') hne).ne hlog1
        exact (div_eq_one_iff_eq hb0'.ne').1 hrat
  exact ⟨⟨fun a ha b hb => (hmain a ha b hb).1⟩, fun a ha b hb => (hmain a ha b hb).2⟩

lemma abs_logPsi_le_two {v : ℝ} (hv : v ∈ Ioo (0 : ℝ) 1) : |logPsi v| ≤ 2 := by
  have hx : ∀ x ∈ Ioo (0 : ℝ) 1, |x * Real.log x| ≤ 1 := fun x hx => by
    have hneg : Real.log x < 0 := Real.log_neg hx.1 hx.2
    have hlow : -1 ≤ x * Real.log x := by
      have h1 : Real.log (x⁻¹) ≤ x⁻¹ - 1 := Real.log_le_sub_one_of_pos (inv_pos.2 hx.1)
      rw [Real.log_inv] at h1
      have h2 := mul_le_mul_of_nonneg_left h1 hx.1.le
      have hxne : x ≠ 0 := hx.1.ne'
      have e : x * (x⁻¹ - 1) = 1 - x := by field_simp
      linarith [hx.1]
    rw [abs_le]
    exact ⟨hlow, le_trans (mul_nonpos_of_nonneg_of_nonpos hx.1.le hneg.le) (by norm_num)⟩
  have h1 := hx v hv
  have h2 := hx (1 - v) ⟨sub_pos.2 hv.2, by linarith [hv.1]⟩
  calc |logPsi v| ≤ |v * Real.log v| + |(1 - v) * Real.log (1 - v)| := abs_add_le _ _
    _ ≤ 1 + 1 := add_le_add h1 h2
    _ = 2 := by norm_num

/-- **`prop:ben-principle` (b) for the logistic loss `ℓ(z) = log(1 + e^z)` with `L²(0, T)` sources**:
`ψ*(v) = v log v + (1 - v) log(1 - v)` has domain `D = [0, 1]` (not finite on `ℝ`), is strictly
convex on `[0, 1]`, and for any convex `C²` regularizer `r` with bounded `r''` (including `r ≡ 0`
or `r(w) = λ w² / 2`), the Carathéodory `H¹(0, T)` gradient flow `γ` exists and is unique, its path
is a saddle point of `actSrc` on `AdmDom` with value `0`, and is unique a.e. whenever `r` is
strictly convex. -/
theorem gs_principle_logistic {X : ι → κ → ℝ} {s μ L T : ℝ} {r r' : ℝ → ℝ}
    (ξ : ι → ℝ) (hs : 0 ≤ s) (hX : OpB X s) (hL : 0 ≤ L) (hr : ML r' μ L) (hrs : SC r r' 0)
    {hsL : ι → ℝ → ℝ} {hsR : κ → ℝ → ℝ}
    (hhL : ∀ i, MemLp (hsL i) 2 (μT T)) (hhR : ∀ j, MemLp (hsR j) 2 (μT T)) (hT : 0 < T) :
    ∃ γ : ℝ → Ew, Continuous γ ∧ γ 0 = 0 ∧
      (∀ t ∈ Icc (0 : ℝ) T, γ t = ∫ u in (0 : ℝ)..t, -Gs X logLp r' ξ hsL hsR u (γ u)) ∧
      (∀ γ' : ℝ → Ew, ContinuousOn γ' (Icc 0 T) →
        (∀ t ∈ Icc (0 : ℝ) T, γ' t = ∫ u in (0 : ℝ)..t, -Gs X logLp r' ξ hsL hsR u (γ' u)) →
        EqOn γ' γ (Icc 0 T)) ∧
      FlowSrc X (fun i v => logDPsi v + ξ i) r' hsL hsR T (gsPathL2 X logLp r' ξ hsL hsR γ) ∧
      IsSaddleDom X (fun _ => Icc (0 : ℝ) 1) univ (fun i v => logPsi v + ξ i * v) r hsL hsR T
        (gsPathL2 X logLp r' ξ hsL hsR γ) ∧
      actSrc X (fun i v => logPsi v + ξ i * v) r hsL hsR T (gsPathL2 X logLp r' ξ hsL hsR γ) = 0 ∧
      (StrictConv r r' →
        ∀ z', IsSaddleDom X (fun _ => Icc (0 : ℝ) 1) univ (fun i v => logPsi v + ξ i * v) r hsL hsR T z' →
        (∀ j, z'.w j =ᵐ[μT T] (gsPathL2 X logLp r' ξ hsL hsR γ).w j) ∧
        (∀ i, z'.v2 i =ᵐ[μT T] (gsPathL2 X logLp r' ξ hsL hsR γ).v2 i) ∧
        (∀ i, z'.v1 i =ᵐ[μT T] (gsPathL2 X logLp r' ξ hsL hsR γ).v1 i) ∧
        ∀ j, z'.ρ j =ᵐ[μT T] (gsPathL2 X logLp r' ξ hsL hsR γ).ρ j) := by
  have hψ_int : ∀ v : ℝ → ℝ, MemLp v 2 (μT T) → (∀ t, v t ∈ Ioo (0 : ℝ) 1) →
      Integrable (fun t => logPsi (v t)) (μT T) := fun v hv hv0 => by
    have hm : Measurable logPsi :=
      (measurable_id.mul Real.measurable_log).add
        ((measurable_const.sub measurable_id).mul (Real.measurable_log.comp (measurable_const.sub measurable_id)))
    have hae : AEStronglyMeasurable (fun t => logPsi (v t)) (μT T) :=
      hm.comp_aemeasurable hv.aestronglyMeasurable.aemeasurable |>.aestronglyMeasurable
    have : IsFiniteMeasure (μT T) := ⟨by simp [μT]⟩
    exact Integrable.of_bound hae 2 (Filter.Eventually.of_forall fun t => by
      rw [Real.norm_eq_abs]; exact abs_logPsi_le_two (hv0 t))
  obtain ⟨γ, hc, h0, heq, huniq, hflow, hsad, hval, hun⟩ :=
    gs_principle_L2 Ioo_subset_Icc_self logLp_dLossHyp logLp_mem_Ioo logDPsi_logLp ξ
      strictConvOnDom_logPsi.toConvexOnDom hψ_int hs hX hL hr hrs hhL hhR hT
  exact ⟨γ, hc, h0, heq, huniq, hflow, hsad, hval, fun hrs' => hun strictConvOnDom_logPsi hrs'⟩

end FrozenCGMT.BENRow
