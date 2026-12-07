/-
**General smooth convex parametric losses `ℓ(z; y)` for `thm:convex` and fixed-`K` `thm:reg`.**

Extends the regularised-conjugate construction (`Convex/Conj`) and Galerkin BEN formulation (`BEN/RowLGen`)
from residual losses `l(z − y)` and binary margin losses `φ(y z)` to arbitrary smooth convex parametric
losses `ℓ : Ξ → ℝ → ℝ` over any topological label space `Ξ` with `0 ≤ ∂²_z ℓ ≤ A` and uniformly bounded
third and fourth derivatives (`GenLossHyp`).

* `GenLossHyp`: uniform `LossHyp (ℓ y) A B₃ B₄` across `y ∈ Ξ` + joint continuity of `ℓ, ℓ', ℓ''`.
* `psiGenD`: the exact Legendre conjugate `ψ_δ(y, v) = v · g_δ(y, v) − ℓ_δ(y, g_δ(y, v))` of the
  `c_y = 0` regularised loss `ℓ_δ(y, z) = ℓ(y, z) + (δ/2) z²`.
* `psiGenD_famHyp`: `PsiFamHyp (psiGenD Hl hδ) (A + δ) (1/δ) (B₃/δ³) (B₄/δ⁴ + 3 B₃²/δ⁵)` — including
  joint continuity of `ψ_δ, ψ_δ', ψ_δ''` via `δ`-strong monotonicity of `ℓ_δ'`.
* `genLoss_fixedK_exists`, `genLoss_fixedK_concl`, `genLoss_fixedK_unique`: for every `(ε, δ, K)`,
  the regularised Galerkin problem satisfies `(A1)`–`(A3)`, has a unique population fixed point, and
  satisfies `PopSol.concl` (`thm:main`, `cor:rowlaw`, `thm:obs`, `cor:obs-smooth`).
* `glmLogLoss`: concrete non-residual GLM logistic loss `ℓ(y, z) = log(1 + e^z) − y z` with arbitrary
  continuous labels `y ∈ ℝ` (`glmLogLoss_genLossHyp`, `glmLogLoss_fixedK_exists`).
-/
import FrozenCGMT.BEN.RowLGen
import FrozenCGMT.Convex.Conj
import FrozenCGMT.Convex.Core
import FrozenCGMT.Convex.Logistic

open MeasureTheory Filter Topology Set RealInnerProductSpace FrozenCGMT.Bridge

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000

namespace FrozenCGMT.BENRow

/-! ### General parametric convex losses -/

/-- A parametric family of convex `C⁴` losses `ℓ : Ξ → ℝ → ℝ` with uniform bounds
`0 ≤ ∂²_z ℓ ≤ A`, `|∂³_z ℓ| ≤ B₃`, `|∂⁴_z ℓ| ≤ B₄`, and jointly continuous `ℓ, ℓ', ℓ''`. -/
structure GenLossHyp {Ξ : Type*} [TopologicalSpace Ξ] (ℓ : Ξ → ℝ → ℝ) (A B₃ B₄ : ℝ) : Prop where
  hA : 0 ≤ A
  pt : ∀ y, LossHyp (ℓ y) A B₃ B₄
  c0 : Continuous fun p : Ξ × ℝ => ℓ p.1 p.2
  c1 : Continuous fun p : Ξ × ℝ => iteratedDeriv 1 (ℓ p.1) p.2
  c2 : Continuous fun p : Ξ × ℝ => iteratedDeriv 2 (ℓ p.1) p.2

section GenConj

variable {Ξ : Type*} [TopologicalSpace Ξ] {ℓ : Ξ → ℝ → ℝ} {A B₃ B₄ : ℝ}
  (Hl : GenLossHyp ℓ A B₃ B₄) {δ : ℝ} (hδ : 0 < δ)

/-- The exact Legendre conjugate of `ℓ_δ(y, z) = ℓ(y, z) + (δ/2) z²`, normalised so that
`ψ_δ(y, v) = v · ψ_δ'(y, v) − ℓ_δ(y, ψ_δ'(y, v))`. -/
noncomputable def psiGenD (y : Ξ) (v : ℝ) : ℝ :=
  psiD (Hl.pt y) hδ v - psiD (Hl.pt y) hδ 0 -
    regl (ℓ y) δ (iteratedDeriv 1 (psiD (Hl.pt y) hδ) 0)

/-- `psiGenD` differs from `psiD` by a constant in `v`, so all derivatives of order `k ≥ 1` agree. -/
lemma iteratedDeriv_psiGenD (k : ℕ) (hk : 1 ≤ k) (y : Ξ) :
    iteratedDeriv k (psiGenD Hl hδ y) = iteratedDeriv k (psiD (Hl.pt y) hδ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  induction m with
  | zero =>
    rw [zero_add, iteratedDeriv_one, iteratedDeriv_one]
    funext v
    have h1 := ((psiD_hyp (Hl.pt y) hδ).hd0 v).sub_const
      (psiD (Hl.pt y) hδ 0 + regl (ℓ y) δ (iteratedDeriv 1 (psiD (Hl.pt y) hδ) 0))
    have e : psiGenD Hl hδ y = fun u =>
        psiD (Hl.pt y) hδ u - (psiD (Hl.pt y) hδ 0 + regl (ℓ y) δ (iteratedDeriv 1 (psiD (Hl.pt y) hδ) 0)) := by
      funext u; simp only [psiGenD]; ring
    rw [e, h1.deriv, iteratedDeriv_one]
  | succ m ih =>
    rw [iteratedDeriv_succ, ih (by omega), ← iteratedDeriv_succ]

/-- `psiGenD` satisfies `PsiHyp` at every `y ∈ Ξ` with the paper's `(A + δ, 1/δ, B₃/δ³, …)` bounds. -/
theorem psiGenD_hyp (y : Ξ) :
    PsiHyp (psiGenD Hl hδ y) (A + δ) (1 / δ) (B₃ * (1 / δ) ^ 3)
      (B₄ * (1 / δ) ^ 4 + 3 * B₃ ^ 2 * (1 / δ) ^ 5) where
  hc := ((psiD_hyp (Hl.pt y) hδ).hc.sub contDiff_const).sub contDiff_const
  hA := (psiD_hyp (Hl.pt y) hδ).hA
  lo v := by rw [iteratedDeriv_psiGenD Hl hδ 2 (by norm_num) y]; exact (psiD_hyp (Hl.pt y) hδ).lo v
  hi v := by rw [iteratedDeriv_psiGenD Hl hδ 2 (by norm_num) y]; exact (psiD_hyp (Hl.pt y) hδ).hi v
  b3 v := by rw [iteratedDeriv_psiGenD Hl hδ 3 (by norm_num) y]; exact (psiD_hyp (Hl.pt y) hδ).b3 v
  b4 v := by rw [iteratedDeriv_psiGenD Hl hδ 4 (by norm_num) y]; exact (psiD_hyp (Hl.pt y) hδ).b4 v

/-- Left inverse: `ψ_δ'(y, ℓ_δ'(y, u)) = u`. -/
theorem psiGenD_inv (y : Ξ) (u : ℝ) :
    iteratedDeriv 1 (psiGenD Hl hδ y) (iteratedDeriv 1 (regl (ℓ y) δ) u) = u := by
  rw [iteratedDeriv_psiGenD Hl hδ 1 le_rfl y]
  exact psiD_inv (Hl.pt y) hδ u

/-- Right inverse: `ℓ_δ'(y, ψ_δ'(y, v)) = v`. -/
theorem psiGenD_right_inv (y : Ξ) (v : ℝ) :
    iteratedDeriv 1 (regl (ℓ y) δ) (iteratedDeriv 1 (psiGenD Hl hδ y) v) = v := by
  obtain ⟨g, hg⟩ := ((Hl.pt y).reg hδ).exists_lp
  have h1 : iteratedDeriv 1 (psiGenD Hl hδ y) v = g v := by
    have := psiGenD_inv Hl hδ y (g v)
    rwa [hg v] at this
  rw [h1, hg v]

/-- Exact Legendre identity: `ψ_δ(y, v) = v · ψ_δ'(y, v) − ℓ_δ(y, ψ_δ'(y, v))`. -/
theorem psiGenD_eq (y : Ξ) (v : ℝ) :
    psiGenD Hl hδ y v =
      v * iteratedDeriv 1 (psiGenD Hl hδ y) v -
        regl (ℓ y) δ (iteratedDeriv 1 (psiGenD Hl hδ y) v) := by
  set g : ℝ → ℝ := iteratedDeriv 1 (psiGenD Hl hδ y)
  set f : ℝ → ℝ := fun u => psiGenD Hl hδ y u - (u * g u - regl (ℓ y) δ (g u))
  have hΨ := psiGenD_hyp Hl hδ y
  have hΦ := (Hl.pt y).reg hδ
  have hd : ∀ u, HasDerivAt f 0 u := fun u => by
    have hg : HasDerivAt g (iteratedDeriv 2 (psiGenD Hl hδ y) u) u := hΨ.hd 1 (by norm_num) u
    have h1 : HasDerivAt (psiGenD Hl hδ y) (g u) u := hΨ.hd0 u
    have h2 : HasDerivAt (fun x => x * g x) (1 * g u + u * iteratedDeriv 2 (psiGenD Hl hδ y) u) u :=
      (hasDerivAt_id u).mul hg
    have h3 : HasDerivAt (fun x => regl (ℓ y) δ (g x))
        (iteratedDeriv 1 (regl (ℓ y) δ) (g u) * iteratedDeriv 2 (psiGenD Hl hδ y) u) u :=
      (hΦ.hd0 (g u)).comp u hg
    have hri : iteratedDeriv 1 (regl (ℓ y) δ) (g u) = u := psiGenD_right_inv Hl hδ y u
    refine (h1.sub (h2.sub h3)).congr_deriv ?_
    rw [hri]; ring
  have hconst : f v = f 0 :=
    is_const_of_deriv_eq_zero (fun u => (hd u).differentiableAt) (fun u => (hd u).deriv) v 0
  have hf0 : f 0 = 0 := by
    simp only [f, psiGenD, g, iteratedDeriv_psiGenD Hl hδ 1 le_rfl y, sub_self, zero_sub, zero_mul]
  rw [hf0] at hconst
  linarith [hconst]

/-- Derivative formula `ψ_δ''(y, v) = (ℓ''(y, ψ_δ'(y, v)) + δ)⁻¹`. -/
lemma psiGenD_deriv2_eq (y : Ξ) (v : ℝ) :
    iteratedDeriv 2 (psiGenD Hl hδ y) v =
      (iteratedDeriv 2 (ℓ y) (iteratedDeriv 1 (psiGenD Hl hδ y) v) + δ)⁻¹ := by
  have hΨ := psiGenD_hyp Hl hδ y
  have hΦ := (Hl.pt y).reg hδ
  set g := iteratedDeriv 1 (psiGenD Hl hδ y)
  have hcomp : HasDerivAt (fun x => iteratedDeriv 1 (regl (ℓ y) δ) (g x))
      (iteratedDeriv 2 (regl (ℓ y) δ) (g v) * iteratedDeriv 2 (psiGenD Hl hδ y) v) v :=
    (hΦ.hd 1 (by norm_num) (g v)).comp v (hΨ.hd 1 (by norm_num) v)
  have hid : (fun x => iteratedDeriv 1 (regl (ℓ y) δ) (g x)) = id :=
    funext (psiGenD_right_inv Hl hδ y)
  rw [hid] at hcomp
  have h1 : iteratedDeriv 2 (regl (ℓ y) δ) (g v) * iteratedDeriv 2 (psiGenD Hl hδ y) v = 1 :=
    hcomp.unique (hasDerivAt_id v)
  rw [(Hl.pt y).reg2 δ] at h1
  have hpos : 0 < iteratedDeriv 2 (ℓ y) (g v) + δ := by linarith [(Hl.pt y).lo (g v)]
  exact eq_inv_of_mul_eq_one_right h1

/-- Joint continuity of `(y, v) ↦ ψ_δ'(y, v)` via `δ`-strong monotonicity of `ℓ_δ'`. -/
lemma continuous_psiGenD_deriv1 :
    Continuous fun p : Ξ × ℝ => iteratedDeriv 1 (psiGenD Hl hδ p.1) p.2 := by
  set g : Ξ → ℝ → ℝ := fun y v => iteratedDeriv 1 (psiGenD Hl hδ y) v
  rw [continuous_iff_continuousAt]
  intro ⟨y₀, v₀⟩
  change Tendsto (fun p : Ξ × ℝ => g p.1 p.2) (𝓝 (y₀, v₀)) (𝓝 (g y₀ v₀))
  refine Metric.tendsto_nhds.2 fun r hr => ?_
  have h1 : ∀ᶠ y in 𝓝 y₀, |iteratedDeriv 1 (ℓ y) (g y₀ v₀) - iteratedDeriv 1 (ℓ y₀) (g y₀ v₀)| < δ * r / 2 := by
    have hcy : Continuous (fun y : Ξ => iteratedDeriv 1 (ℓ y) (g y₀ v₀)) :=
      Hl.c1.comp (Continuous.prodMk continuous_id (continuous_const : Continuous fun _ : Ξ => g y₀ v₀))
    have ht := Metric.tendsto_nhds.1 (hcy.continuousAt (x := y₀)) (δ * r / 2) (by positivity)
    filter_upwards [ht] with y hy
    simpa [Real.dist_eq] using hy
  have h2 : ∀ᶠ v in 𝓝 v₀, |v - v₀| < δ * r / 2 := by
    filter_upwards [Metric.ball_mem_nhds v₀ (by positivity : 0 < δ * r / 2)] with v hv
    simpa [Real.dist_eq] using hv
  rw [nhds_prod_eq]
  filter_upwards [h1.prod_mk h2] with ⟨y, v⟩ ⟨hy, hv⟩
  rw [Real.dist_eq]
  -- `δ * |g y v - g y₀ v₀| ≤ |φ'(y, g y v) - φ'(y, g y₀ v₀)|`
  have hmono := ((Hl.pt y).reg hδ).ml.mono (g y v) (g y₀ v₀)
  rw [one_div_one_div] at hmono
  have hphi_v : iteratedDeriv 1 (regl (ℓ y) δ) (g y v) = v := psiGenD_right_inv Hl hδ y v
  have hphi_0 : iteratedDeriv 1 (regl (ℓ y₀) δ) (g y₀ v₀) = v₀ := psiGenD_right_inv Hl hδ y₀ v₀
  have hdiff : |iteratedDeriv 1 (regl (ℓ y) δ) (g y v) - iteratedDeriv 1 (regl (ℓ y) δ) (g y₀ v₀)| < δ * r := by
    rw [hphi_v]
    have h0' : v₀ = iteratedDeriv 1 (ℓ y₀) (g y₀ v₀) + δ * g y₀ v₀ :=
      hphi_0.symm.trans (by rw [(Hl.pt y₀).reg1 δ])
    have h1' : iteratedDeriv 1 (regl (ℓ y) δ) (g y₀ v₀) = iteratedDeriv 1 (ℓ y) (g y₀ v₀) + δ * g y₀ v₀ := by
      rw [(Hl.pt y).reg1 δ]
    have e : v - iteratedDeriv 1 (regl (ℓ y) δ) (g y₀ v₀) =
        (v - v₀) - (iteratedDeriv 1 (ℓ y) (g y₀ v₀) - iteratedDeriv 1 (ℓ y₀) (g y₀ v₀)) := by
      linarith
    rw [e]
    exact (abs_sub _ _).trans_lt (by linarith)
  have hab : δ * |g y v - g y₀ v₀| ≤
      |iteratedDeriv 1 (regl (ℓ y) δ) (g y v) - iteratedDeriv 1 (regl (ℓ y) δ) (g y₀ v₀)| := by
    by_cases h0 : g y v - g y₀ v₀ = 0
    · rw [h0, abs_zero, mul_zero]; exact abs_nonneg _
    · have hpos : 0 < |g y v - g y₀ v₀| := abs_pos.2 h0
      have hsq : δ * |g y v - g y₀ v₀| ^ 2 ≤
          |iteratedDeriv 1 (regl (ℓ y) δ) (g y v) - iteratedDeriv 1 (regl (ℓ y) δ) (g y₀ v₀)| *
            |g y v - g y₀ v₀| := by
        rw [sq_abs]
        exact hmono.trans (by rw [← abs_mul]; exact le_abs_self _)
      nlinarith
  nlinarith

/-- **`psiGenD` satisfies `PsiFamHyp`**, with the paper's `(A + δ, 1/δ, B₃/δ³, …)` constants. -/
theorem psiGenD_famHyp :
    PsiFamHyp (psiGenD Hl hδ) (A + δ) (1 / δ) (B₃ * (1 / δ) ^ 3)
      (B₄ * (1 / δ) ^ 4 + 3 * B₃ ^ 2 * (1 / δ) ^ 5) where
  hA := by linarith [Hl.hA]
  hκ := one_div_pos.2 hδ
  pt := psiGenD_hyp Hl hδ
  c0 := by
    have hc1 := continuous_psiGenD_deriv1 Hl hδ
    have e : (fun p : Ξ × ℝ => psiGenD Hl hδ p.1 p.2) =
        fun p => p.2 * iteratedDeriv 1 (psiGenD Hl hδ p.1) p.2 -
          (ℓ p.1 (iteratedDeriv 1 (psiGenD Hl hδ p.1) p.2) +
            δ / 2 * (iteratedDeriv 1 (psiGenD Hl hδ p.1) p.2) ^ 2) := by
      funext p; exact psiGenD_eq Hl hδ p.1 p.2
    rw [e]
    exact (continuous_snd.mul hc1).sub
      ((Hl.c0.comp (continuous_fst.prodMk hc1)).add (continuous_const.mul (hc1.pow 2)))
  c1 := continuous_psiGenD_deriv1 Hl hδ
  c2 := by
    have hc1 := continuous_psiGenD_deriv1 Hl hδ
    have e : (fun p : Ξ × ℝ => iteratedDeriv 2 (psiGenD Hl hδ p.1) p.2) =
        fun p => (iteratedDeriv 2 (ℓ p.1) (iteratedDeriv 1 (psiGenD Hl hδ p.1) p.2) + δ)⁻¹ := by
      funext p; exact psiGenD_deriv2_eq Hl hδ p.1 p.2
    rw [e]
    exact ((Hl.c2.comp (continuous_fst.prodMk hc1)).add continuous_const).inv₀
      fun p => (by linarith [(Hl.pt p.1).lo (iteratedDeriv 1 (psiGenD Hl hδ p.1) p.2)] :
        0 < iteratedDeriv 2 (ℓ p.1) (iteratedDeriv 1 (psiGenD Hl hδ p.1) p.2) + δ).ne'

/-- `|ψ_δ'(y, 0)| ≤ |ℓ'(y, 0)| / δ`. -/
lemma abs_psiGenD_deriv1_zero_le (y : Ξ) :
    |iteratedDeriv 1 (psiGenD Hl hδ y) 0| ≤ |iteratedDeriv 1 (ℓ y) 0| / δ := by
  set u := iteratedDeriv 1 (psiGenD Hl hδ y) 0
  have hmono := ((Hl.pt y).reg hδ).ml.mono u 0
  rw [sub_zero, psiGenD_right_inv Hl hδ y 0, (Hl.pt y).reg1 δ] at hmono
  dsimp only at hmono
  rw [mul_zero, add_zero, zero_sub] at hmono
  have hinv : 1 / (1 / δ) = δ := one_div_one_div δ
  rw [hinv] at hmono
  by_cases hu : u = 0
  · rw [hu, abs_zero]; positivity
  · have hpos : 0 < |u| := abs_pos.2 hu
    have hsq : δ * |u| ^ 2 ≤ |iteratedDeriv 1 (ℓ y) 0| * |u| := by
      rw [sq_abs]
      exact hmono.trans (by rw [← abs_neg (iteratedDeriv 1 (ℓ y) 0), ← abs_mul]; exact le_abs_self _)
    rw [le_div_iff₀ hδ]
    nlinarith

/-- `|ψ_δ(y, 0)| ≤ |ℓ(y, 0)| + (2/δ + A / δ²) |ℓ'(y, 0)|²`. -/
lemma abs_psiGenD_zero_le (y : Ξ) :
    |psiGenD Hl hδ y 0| ≤
      |ℓ y 0| + (2 / δ + A / δ ^ 2) * |iteratedDeriv 1 (ℓ y) 0| ^ 2 := by
  set u := iteratedDeriv 1 (psiGenD Hl hδ y) 0
  have hu : |u| ≤ |iteratedDeriv 1 (ℓ y) 0| / δ := abs_psiGenD_deriv1_zero_le Hl hδ y
  rw [psiGenD_eq Hl hδ y 0, zero_mul, zero_sub, abs_neg]
  have hlip : ∀ x, |iteratedDeriv 1 (ℓ y) x - iteratedDeriv 1 (ℓ y) 0| ≤ A * |x| := fun x => by
    simpa [sub_zero] using (Hl.pt y).ml.lip x 0
  have hd0 : ∀ x, HasDerivAt (ℓ y) (iteratedDeriv 1 (ℓ y) x) x := fun x => by
    simpa [iteratedDeriv_zero] using (Hl.pt y).hd 0 (by norm_num) x
  have hℓ : |ℓ y u - ℓ y 0| ≤ |iteratedDeriv 1 (ℓ y) 0| * |u| + A * u ^ 2 := by
    set φ : ℝ → ℝ := fun x => ℓ y x - iteratedDeriv 1 (ℓ y) 0 * x
    have hφ : ∀ x, HasDerivAt φ (iteratedDeriv 1 (ℓ y) x - iteratedDeriv 1 (ℓ y) 0) x := fun x =>
      ((hd0 x).sub ((hasDerivAt_id' x).const_mul (iteratedDeriv 1 (ℓ y) 0))).congr_deriv (by ring)
    have hm := Convex.norm_image_sub_le_of_norm_deriv_le (f := φ) (C := A * |u|) (s := Set.Icc (-|u|) |u|)
      (fun x _ => (hφ x).differentiableAt)
      (fun x hx => by
        rw [(hφ x).deriv, Real.norm_eq_abs]
        exact (hlip x).trans (mul_le_mul_of_nonneg_left (abs_le.2 hx) Hl.hA))
      (convex_Icc _ _) (x := 0) ⟨by simp, abs_nonneg _⟩ (y := u) ⟨neg_abs_le u, le_abs_self u⟩
    simp only [φ, Real.norm_eq_abs, sub_zero, mul_zero] at hm
    have e : ℓ y u - ℓ y 0 = iteratedDeriv 1 (ℓ y) 0 * u + ((ℓ y u - iteratedDeriv 1 (ℓ y) 0 * u) - ℓ y 0) := by ring
    rw [e]
    calc |iteratedDeriv 1 (ℓ y) 0 * u + ((ℓ y u - iteratedDeriv 1 (ℓ y) 0 * u) - ℓ y 0)|
        ≤ |iteratedDeriv 1 (ℓ y) 0 * u| + |(ℓ y u - iteratedDeriv 1 (ℓ y) 0 * u) - ℓ y 0| := abs_add_le _ _
      _ ≤ |iteratedDeriv 1 (ℓ y) 0| * |u| + A * |u| * |u| := by rw [abs_mul]; linarith
      _ = _ := by rw [mul_assoc, ← sq, sq_abs]
  have hreg : |regl (ℓ y) δ u| ≤ |ℓ y 0| + |iteratedDeriv 1 (ℓ y) 0| * |u| + (A + δ / 2) * u ^ 2 := by
    have e : regl (ℓ y) δ u = ℓ y 0 + (ℓ y u - ℓ y 0) + δ / 2 * u ^ 2 := by simp [regl]
    rw [e]
    have hnn : 0 ≤ δ / 2 * u ^ 2 := by positivity
    calc |ℓ y 0 + (ℓ y u - ℓ y 0) + δ / 2 * u ^ 2|
        ≤ |ℓ y 0| + |ℓ y u - ℓ y 0| + |δ / 2 * u ^ 2| := abs_add_three _ _ _
      _ = |ℓ y 0| + |ℓ y u - ℓ y 0| + δ / 2 * u ^ 2 := by rw [abs_of_nonneg hnn]
      _ ≤ _ := by linarith
  have hu2 : u ^ 2 ≤ |iteratedDeriv 1 (ℓ y) 0| ^ 2 / δ ^ 2 := by
    rw [← sq_abs, ← div_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hu 2
  have hlin : |iteratedDeriv 1 (ℓ y) 0| * |u| ≤ |iteratedDeriv 1 (ℓ y) 0| ^ 2 / δ := by
    calc |iteratedDeriv 1 (ℓ y) 0| * |u| ≤ |iteratedDeriv 1 (ℓ y) 0| * (|iteratedDeriv 1 (ℓ y) 0| / δ) :=
          mul_le_mul_of_nonneg_left hu (abs_nonneg _)
      _ = |iteratedDeriv 1 (ℓ y) 0| ^ 2 / δ := by ring
  have h1 : (A + δ / 2) * u ^ 2 ≤ (A + δ / 2) * (|iteratedDeriv 1 (ℓ y) 0| ^ 2 / δ ^ 2) :=
    mul_le_mul_of_nonneg_left hu2 (by linarith [Hl.hA])
  have hcoef : |iteratedDeriv 1 (ℓ y) 0| ^ 2 / δ + (A + δ / 2) * (|iteratedDeriv 1 (ℓ y) 0| ^ 2 / δ ^ 2) ≤
      (2 / δ + A / δ ^ 2) * |iteratedDeriv 1 (ℓ y) 0| ^ 2 := by
    have heq : |iteratedDeriv 1 (ℓ y) 0| ^ 2 / δ + (A + δ / 2) * (|iteratedDeriv 1 (ℓ y) 0| ^ 2 / δ ^ 2) =
        (3 / (2 * δ) + A / δ ^ 2) * |iteratedDeriv 1 (ℓ y) 0| ^ 2 := by
      field_simp; ring
    rw [heq]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    have : 3 / (2 * δ) ≤ 2 / δ := by rw [div_le_div_iff₀ (by positivity) hδ]; linarith
    linarith
  linarith

end GenConj

/-! ### Fixed-`K` `thm:reg` / `thm:convex` regularised Galerkin problems for general losses `ℓ(y, z)` -/

section FixedK

variable {Kg : ℕ} {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  {Ξ : Type*} [TopologicalSpace Ξ] [MeasurableSpace Ξ] [OpensMeasurableSpace Ξ] [SecondCountableTopology Ξ]
  {ℓ : Ξ → ℝ → ℝ} {A B₃ B₄ : ℝ} (Hl : GenLossHyp ℓ A B₃ B₄)
  {r : ℝ → ℝ} {L C₃ C₄ : ℝ} (Hr : LossHyp r L C₃ C₄)
  {T : ℝ} (hT : 0 < T) (PL : Measure Ξ) [IsProbabilityMeasure PL]

local notation "Ib" => Fin Kg ⊕ Fin Kg

lemma integrable_psiGenD_deriv1_pow {δ : ℝ} (hδ : 0 < δ) (p : ℕ)
    (hp : Integrable (fun y => |iteratedDeriv 1 (ℓ y) 0| ^ p) PL) :
    Integrable (fun y => |iteratedDeriv 1 (psiGenD Hl hδ y) 0| ^ p) PL := by
  have hcont : Continuous fun y : Ξ => |iteratedDeriv 1 (psiGenD Hl hδ y) 0| ^ p :=
    ((psiGenD_famHyp Hl hδ).c1.comp (continuous_id.prodMk continuous_const)).abs.pow p
  refine (hp.div_const (δ ^ p)).mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun y => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (abs_nonneg _) p), ← div_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_psiGenD_deriv1_zero_le Hl hδ y) p

lemma memLp_psiGenD_zero {δ : ℝ} (hδ : 0 < δ)
    (h0 : MemLp (fun y => ℓ y 0) 2 PL)
    (h4 : Integrable (fun y => |iteratedDeriv 1 (ℓ y) 0| ^ 4) PL) :
    MemLp (fun y => psiGenD Hl hδ y 0) 2 PL := by
  have hcont0 : Continuous fun y : Ξ => psiGenD Hl hδ y 0 :=
    (psiGenD_famHyp Hl hδ).c0.comp (f := fun y : Ξ => (y, (0 : ℝ))) (continuous_id.prodMk continuous_const)
  have hcont1 : Continuous fun y : Ξ => |iteratedDeriv 1 (ℓ y) 0| ^ 2 :=
    (Hl.c1.comp (f := fun y : Ξ => (y, (0 : ℝ))) (continuous_id.prodMk continuous_const)).abs.pow 2
  have hm1 : MemLp (fun y => |ℓ y 0|) 2 PL := by simpa only [Real.norm_eq_abs] using h0.norm
  have hm2 : MemLp (fun y => |iteratedDeriv 1 (ℓ y) 0| ^ 2) 2 PL :=
    (memLp_two_iff_integrable_sq hcont1.aestronglyMeasurable).2
      (h4.congr (Filter.Eventually.of_forall fun y => by ring))
  have hdom : MemLp (fun y => |ℓ y 0| + (2 / δ + A / δ ^ 2) * |iteratedDeriv 1 (ℓ y) 0| ^ 2) 2 PL :=
    hm1.add (hm2.const_mul _)
  refine hdom.mono' hcont0.aestronglyMeasurable (Filter.Eventually.of_forall fun y => ?_)
  rw [Real.norm_eq_abs]
  exact abs_psiGenD_zero_le Hl hδ y

/-- **Fixed-`K` existence of the population fixed point** for any merely convex parametric loss `ℓ(y, z)`
and merely convex regulariser `r`, at every regularisation `(ε, δ) > 0`. -/
theorem genLoss_fixedK_exists {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) (Q : Est.Consts ι κ)
    (hμ : Q.μ = min (1 / (1 / ε)) (1 / (A + δ)))
    (h3L : c3L T (B₃ * (1 / δ) ^ 3) (Kg := Kg) ≤ Q.c₃)
    (h4L : c4L T (B₄ * (1 / δ) ^ 4 + 3 * B₃ ^ 2 * (1 / δ) ^ 5) (Kg := Kg) ≤ Q.c₄)
    (h3R : c3R (Kg := Kg) T C₃ ≤ Q.c₃) (h4R : c4R (Kg := Kg) T C₄ ≤ Q.c₄) (hQ : RowData.QOk Q)
    (h2 : Integrable (fun y => |iteratedDeriv 1 (ℓ y) 0| ^ 2) PL) :
    Nonempty (PopSol Q
      (sideLGen (psiGenD_famHyp Hl hδ) hT (Hr.reg hε).inv_pos (Kg := Kg))
      (sideRreg (Hr.reg hε) T (psiGenD_famHyp Hl hδ).hA hT (Kg := Kg)) PL (Measure.dirac ())) :=
  regGen_exists (Hr.reg hε) T (psiGenD_famHyp Hl hδ) hT Q hμ h3L h4L h3R h4R hQ PL
    (integrable_psiGenD_deriv1_pow Hl PL hδ 2 h2)

/-- **All fixed-`K` conclusions (`Concl`)** for any merely convex parametric loss `ℓ(y, z)` and merely
convex regulariser `r`, at every regularisation `(ε, δ) > 0`. -/
theorem genLoss_fixedK_concl [Nonempty Ib] [Nonempty ι] [Nonempty κ]
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) (Q : Est.Consts ι κ)
    (hμ : Q.μ = min (1 / (1 / ε)) (1 / (A + δ)))
    (h3L : c3L T (B₃ * (1 / δ) ^ 3) (Kg := Kg) ≤ Q.c₃)
    (h4L : c4L T (B₄ * (1 / δ) ^ 4 + 3 * B₃ ^ 2 * (1 / δ) ^ 5) (Kg := Kg) ≤ Q.c₄)
    (h3R : c3R (Kg := Kg) T C₃ ≤ Q.c₃) (h4R : c4R (Kg := Kg) T C₄ ≤ Q.c₄) (hQ : RowData.QOk Q)
    (h0 : MemLp (fun y => ℓ y 0) 2 PL)
    (h2 : Integrable (fun y => |iteratedDeriv 1 (ℓ y) 0| ^ 2) PL)
    (h4 : Integrable (fun y => |iteratedDeriv 1 (ℓ y) 0| ^ 4) PL)
    (S : PopSol Q
      (sideLGen (psiGenD_famHyp Hl hδ) hT (Hr.reg hε).inv_pos (Kg := Kg))
      (sideRreg (Hr.reg hε) T (psiGenD_famHyp Hl hδ).hA hT (Kg := Kg)) PL (Measure.dirac ()))
    (w₀ : (ι → Ξ) × (κ → Unit)) :
    Concl (S.family (popHypRegGen (Hr.reg hε) T (psiGenD_famHyp Hl hδ) hT Q hμ h3L h4L h3R h4R hQ PL
      (integrable_psiGenD_deriv1_pow Hl PL hδ 2 h2)) w₀) PL (Measure.dirac ()) :=
  regGen_concl (Hr.reg hε) T (psiGenD_famHyp Hl hδ) hT Q hμ h3L h4L h3R h4R hQ PL
    (memLp_psiGenD_zero Hl PL hδ h0 h4)
    (integrable_psiGenD_deriv1_pow Hl PL hδ 2 h2)
    (integrable_psiGenD_deriv1_pow Hl PL hδ 4 h4) S w₀

/-- **Uniqueness of the population fixed point** (`cor:fp-unique`) for any merely convex parametric loss
`ℓ(y, z)` and merely convex regulariser `r`, at every regularisation `(ε, δ) > 0`. -/
theorem genLoss_fixedK_unique [Nonempty Ib] [Nonempty ι] [Nonempty κ]
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) (Q : Est.Consts ι κ)
    (hμ : Q.μ = min (1 / (1 / ε)) (1 / (A + δ)))
    (h3L : c3L T (B₃ * (1 / δ) ^ 3) (Kg := Kg) ≤ Q.c₃)
    (h4L : c4L T (B₄ * (1 / δ) ^ 4 + 3 * B₃ ^ 2 * (1 / δ) ^ 5) (Kg := Kg) ≤ Q.c₄)
    (h3R : c3R (Kg := Kg) T C₃ ≤ Q.c₃) (h4R : c4R (Kg := Kg) T C₄ ≤ Q.c₄) (hQ : RowData.QOk Q)
    (h2 : Integrable (fun y => |iteratedDeriv 1 (ℓ y) 0| ^ 2) PL)
    (h4 : Integrable (fun y => |iteratedDeriv 1 (ℓ y) 0| ^ 4) PL)
    (S S' : PopSol Q
      (sideLGen (psiGenD_famHyp Hl hδ) hT (Hr.reg hε).inv_pos (Kg := Kg))
      (sideRreg (Hr.reg hε) T (psiGenD_famHyp Hl hδ).hA hT (Kg := Kg)) PL (Measure.dirac ())) :
    S.QL = S'.QL ∧ S.QR = S'.QR ∧ S.tL = S'.tL ∧ S.tR = S'.tR :=
  regGen_unique (Hr.reg hε) T (psiGenD_famHyp Hl hδ) hT Q hμ h3L h4L h3R h4R hQ PL
    (integrable_psiGenD_deriv1_pow Hl PL hδ 2 h2)
    (integrable_psiGenD_deriv1_pow Hl PL hδ 4 h4) S S'

end FixedK

/-! ### Concrete non-residual GLM logistic loss `ℓ(y, z) = log(1 + e^z) − y z` -/

/-- Canonical GLM logistic loss `ℓ(y, z) = log(1 + e^z) − y z` for arbitrary real labels `y ∈ ℝ`
(neither residual `l(z − y)` nor binary margin `φ(y z)`). -/
noncomputable def glmLogLoss (y z : ℝ) : ℝ := logistic (-z) - y * z

private lemma glmLogLoss_deriv1 (y : ℝ) :
    iteratedDeriv 1 (glmLogLoss y) = fun z => -iteratedDeriv 1 logistic (-z) - y := by
  rw [iteratedDeriv_one]
  funext z
  have h1 : HasDerivAt (fun x => logistic (-x)) (iteratedDeriv 1 logistic (-z) * (-1)) z :=
    (by simpa [iteratedDeriv_zero] using logistic_lossHyp.hd 0 (by norm_num) (-z) :
      HasDerivAt logistic _ (-z)).comp z (hasDerivAt_id z).neg
  have h2 : HasDerivAt (fun x => y * x) (y * 1) z := (hasDerivAt_id z).const_mul y
  exact ((h1.sub h2).congr_deriv (by ring)).deriv

private lemma glmLogLoss_deriv2 (y : ℝ) :
    iteratedDeriv 2 (glmLogLoss y) = fun z => iteratedDeriv 2 logistic (-z) := by
  rw [iteratedDeriv_succ, glmLogLoss_deriv1]
  funext z
  have h1 : HasDerivAt (fun x => iteratedDeriv 1 logistic (-x)) (iteratedDeriv 2 logistic (-z) * (-1)) z :=
    (logistic_lossHyp.hd 1 (by norm_num) (-z)).comp z (hasDerivAt_id z).neg
  exact ((h1.neg.sub_const y).congr_deriv (by ring)).deriv

private lemma glmLogLoss_deriv3 (y : ℝ) :
    iteratedDeriv 3 (glmLogLoss y) = fun z => -iteratedDeriv 3 logistic (-z) := by
  rw [iteratedDeriv_succ, glmLogLoss_deriv2]
  funext z
  have h1 : HasDerivAt (fun x => iteratedDeriv 2 logistic (-x)) (iteratedDeriv 3 logistic (-z) * (-1)) z :=
    (logistic_lossHyp.hd 2 (by norm_num) (-z)).comp z (hasDerivAt_id z).neg
  exact (h1.congr_deriv (by ring)).deriv

private lemma glmLogLoss_deriv4 (y : ℝ) :
    iteratedDeriv 4 (glmLogLoss y) = fun z => iteratedDeriv 4 logistic (-z) := by
  rw [iteratedDeriv_succ, glmLogLoss_deriv3]
  funext z
  have h1 : HasDerivAt (fun x => iteratedDeriv 3 logistic (-x)) (iteratedDeriv 4 logistic (-z) * (-1)) z :=
    (logistic_lossHyp.hd 3 (by norm_num) (-z)).comp z (hasDerivAt_id z).neg
  exact (h1.neg.congr_deriv (by ring)).deriv

/-- **The GLM logistic loss `log(1 + e^z) − y z` satisfies `GenLossHyp` with `A = B₃ = B₄ = 1/4`.** -/
theorem glmLogLoss_genLossHyp : GenLossHyp glmLogLoss (1 / 4) (1 / 4) (1 / 4) where
  hA := by norm_num
  pt y := {
    hc := (logistic_lossHyp.hc.comp contDiff_neg).sub (contDiff_const.mul contDiff_id)
    lo z := by rw [glmLogLoss_deriv2]; exact logistic_lossHyp.lo (-z)
    hi z := by rw [glmLogLoss_deriv2]; exact logistic_lossHyp.hi (-z)
    b3 z := by rw [glmLogLoss_deriv3, abs_neg]; exact logistic_lossHyp.b3 (-z)
    b4 z := by rw [glmLogLoss_deriv4]; exact logistic_lossHyp.b4 (-z)
  }
  c0 := (logistic_lossHyp.hc.continuous.comp continuous_snd.neg).sub (continuous_fst.mul continuous_snd)
  c1 := by
    have : (fun p : ℝ × ℝ => iteratedDeriv 1 (glmLogLoss p.1) p.2) =
        fun p => -iteratedDeriv 1 logistic (-p.2) - p.1 := by
      funext p; rw [glmLogLoss_deriv1]
    rw [this]
    exact ((logistic_lossHyp.hc.continuous_iteratedDeriv 1 (by norm_num)).comp continuous_snd.neg).neg.sub
      continuous_fst
  c2 := by
    have : (fun p : ℝ × ℝ => iteratedDeriv 2 (glmLogLoss p.1) p.2) =
        fun p => iteratedDeriv 2 logistic (-p.2) := by
      funext p; rw [glmLogLoss_deriv2]
    rw [this]
    exact (logistic_lossHyp.hc.continuous_iteratedDeriv 2 (by norm_num)).comp continuous_snd.neg

end FrozenCGMT.BENRow
