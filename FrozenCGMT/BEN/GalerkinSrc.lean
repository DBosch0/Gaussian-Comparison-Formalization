/-
**`lem:galerkin` with sources.**

The continuous problem is the BEN flow with sources `h^L_i(t)`, `h^R_j(t)` (`FlowSrc`: `ψ'(v_i) = (Xw)_i + h^L_i`,
`w_j' = −(Xᵀv)_j − r'(w_j) − h^R_j`); continuous sources, as for `H¹(0,T)` sources. The Galerkin problem is the
restriction of the BEN functional with sources to `V_K`: its row equations carry the source vectors `bLs`, `bRs`, the
Riesz representatives (up to the signs `J`) of `η ↦ ∫₀ᵀ h^L_i (v₁ + v₂)(η)` and `η ↦ ∫₀ᵀ h^R_j (ρ − w)(η)`.
* `dAct_cpath`: on Galerkin paths, the first variation is the pairing of the row-equation residuals with `Jη`
  (this generalises `crit_dAct`).
* `dAct_flowSrc`: the flow with sources satisfies `dAct z ζ = src(ζ)`, a linear functional of `ζ` not depending on `z`.
* `src_cpath`, `inner_bLs`, `inner_bRs`: on Galerkin paths `src` is the pairing with the source vectors, so the source terms
  cancel in Galerkin orthogonality.
* **`galerkin_rate_path_src`**: the bounds of `galerkin_rate_path` (`lem:galerkin`) hold verbatim with sources.
-/
import FrozenCGMT.BEN.GalerkinConcrete
import FrozenCGMT.BEN.PrincipleStrict
import FrozenCGMT.BEN.Shift

open MeasureTheory intervalIntegral RealInnerProductSpace Polynomial Matrix Set

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 1000000

namespace FrozenCGMT.BENRow

open FrozenCGMT.Legendre FrozenCGMT.BENP

variable {Kg : ℕ}

local notation "Ib" => Fin Kg ⊕ Fin Kg
local notation "EB" => EuclideanSpace ℝ (Fin Kg ⊕ Fin Kg)

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-! ### The first variation on Galerkin paths -/

theorem dAct_cpath {X : ι → κ → ℝ} {ψ : ℝ → ℝ} (hψ : Continuous (iteratedDeriv 1 ψ)) {r' : ℝ → ℝ}
    (hr : Continuous r') {gR : EB → EB} {T : ℝ} (hT : 0 < T) (hR : RPair T gR r') (ξ : ι → ℝ) {yL : ι → EB}
    {yR : κ → EB} (ηL : ι → EB) (ηR : κ → EB) :
    dAct X (fun i v => iteratedDeriv 1 ψ v + ξ i) r' T (cpath T yL yR) (cpath T ηL ηR) =
      (∑ i, ⟪(∑ j, X i j • yR j) + gL ψ T (ξ i) (yL i), Jd sL (ηL i)⟫) +
        ∑ j, ⟪(∑ i, X i j • yL i) + gR (yR j), Jd sR (ηR j)⟫ := by
  have cs := fun c : Fin Kg → ℝ => continuous_ser T c
  have cw := fun c : Fin Kg → ℝ => continuous_wpath hT c
  -- the two sums of row equations
  set RL := ∑ i, ⟪(∑ j, X i j • yR j) + gL ψ T (ξ i) (yL i), Jd sL (ηL i)⟫
  set RR := ∑ j, ⟪(∑ i, X i j • yL i) + gR (yR j), Jd sR (ηR j)⟫
  have hL : ∑ i, ∑ j, X i j * ⟪yR j, Jd sL (ηL i)⟫ + ∑ i, ⟪gL ψ T (ξ i) (yL i), Jd sL (ηL i)⟫ = RL := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [inner_add_left, sum_inner, real_inner_smul_left]
  have hRr : ∑ j, ∑ i, X i j * ⟪yL i, Jd sR (ηR j)⟫ + ∑ j, ⟪gR (yR j), Jd sR (ηR j)⟫ = RR := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [inner_add_left, sum_inner, real_inner_smul_left]
  rw [Finset.sum_comm] at hRr
  -- the coupling
  have c1 := int_bil_cont X T (fun i => cs (Lc (yL i))) fun j => cw (Ac T (ηR j))
  have c2 := int_bil_cont X T (fun i => cs (Rc (ηL i))) fun j => cs (Rc (yR j))
  have c3 := int_bil_cont X T (fun i => cs (Lc (ηL i))) fun j => cw (Ac T (yR j))
  have c4 := int_bil_cont X T (fun i => cs (Rc (yL i))) fun j => cs (Rc (ηR j))
  simp_rw [int_ser_w hT] at c1 c3
  simp_rw [int_ser_mul hT] at c2 c4
  have p1 : ∑ i, ∑ j, X i j * ⟪yR j, Jd sL (ηL i)⟫ =
      ∑ i, ∑ j, X i j * (Rc (ηL i) ⬝ᵥ Rc (yR j)) - ∑ i, ∑ j, X i j * (Lc (ηL i) ⬝ᵥ Lc (yR j)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [inner_blocks, Lc_JL, Rc_JL, dotProduct_neg, dotProduct_comm (Lc (yR j)), dotProduct_comm (Rc (yR j))]
    ring
  have p2 : ∑ i, ∑ j, X i j * ⟪yL i, Jd sR (ηR j)⟫ =
      ∑ i, ∑ j, X i j * (Lc (yL i) ⬝ᵥ Lc (ηR j)) - ∑ i, ∑ j, X i j * (Rc (yL i) ⬝ᵥ Rc (ηR j)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [inner_blocks, Lc_JR, Rc_JR, dotProduct_neg]
    ring
  -- the rows
  set fl : ι → ℝ → ℝ := fun i t => (iteratedDeriv 1 ψ (ser T (Rc (yL i)) t) + ξ i) * ser T (Rc (ηL i)) t +
        (iteratedDeriv 1 ψ (ser T (Lc (yL i)) t) + ξ i) * ser T (Lc (ηL i)) t
  set fr : κ → ℝ → ℝ := fun j t => r' (wpath T (Ac T (yR j)) t) * wpath T (Ac T (ηR j)) t -
      r' (-ser T (Rc (yR j)) t) * ser T (Rc (ηR j)) t +
      (ser T (Rc (yR j)) t * ser T (Ac T (ηR j)) t - ser T (Rc (ηR j)) t * ser T (Ac T (yR j)) t)
  have cfl : ∀ i, Continuous (fl i) := fun i =>
    (((hψ.comp (cs _)).add continuous_const).mul (cs _)).add (((hψ.comp (cs _)).add continuous_const).mul (cs _))
  have cfr : ∀ j, Continuous (fr j) := fun j =>
    (((hr.comp (cw _)).mul (cw _)).sub ((hr.comp (cs _).neg).mul (cs _))).add
      (((cs _).mul (cs _)).sub ((cs _).mul (cs _)))
  have r1 : ∑ i, ⟪gL ψ T (ξ i) (yL i), Jd sL (ηL i)⟫ = ∫ t in (0:ℝ)..T, ∑ i, fl i t := by
    rw [intervalIntegral.integral_finsetSum (f := fl) fun i _ => (cfl i).intervalIntegrable _ _]
    exact Finset.sum_congr rfl fun i _ => gL_pair hψ hT _ _ _
  have r2 : ∑ j, ⟪gR (yR j), Jd sR (ηR j)⟫ = (∫ t in (0:ℝ)..T, ∑ j, fr j t) +
      ∑ j, wpath T (Ac T (yR j)) T * wpath T (Ac T (ηR j)) T := by
    rw [intervalIntegral.integral_finsetSum (f := fr) fun i _ => (cfr i).intervalIntegrable _ _,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => hR _ _
  -- assembling
  set B1 := fun t => bil X (fun i => ser T (Lc (yL i)) t) fun j => wpath T (Ac T (ηR j)) t
  set B2 := fun t => bil X (fun i => ser T (Rc (ηL i)) t) fun j => ser T (Rc (yR j)) t
  set B3 := fun t => bil X (fun i => ser T (Lc (ηL i)) t) fun j => wpath T (Ac T (yR j)) t
  set B4 := fun t => bil X (fun i => ser T (Rc (yL i)) t) fun j => ser T (Rc (ηR j)) t
  have b1 : Continuous B1 := cont_bil X (fun i => cs _) fun j => cw _
  have b2 : Continuous B2 := cont_bil X (fun i => cs _) fun j => cs _
  have b3 : Continuous B3 := cont_bil X (fun i => cs _) fun j => cw _
  have b4 : Continuous B4 := cont_bil X (fun i => cs _) fun j => cs _
  have sl : Continuous fun t => ∑ i, fl i t := continuous_finsetSum _ fun i _ => cfl i
  have sr : Continuous fun t => ∑ j, fr j t := continuous_finsetSum _ fun j _ => cfr j
  have e : ∀ t, dlag0 X (fun i v => iteratedDeriv 1 ψ v + ξ i) r' (cpath T yL yR) (cpath T ηL ηR) t +
      dcpl (cpath T yL yR) (cpath T ηL ηR) t =
      ((B1 t + B2 t) - (B3 t + B4 t)) + (∑ i, fl i t + ∑ j, fr j t) := by
    intro t
    simp only [dlag0, dcpl, cpath_w, fl, fr, Finset.sum_add_distrib, Finset.sum_sub_distrib, B1, B2, B3, B4]
    simp only [cpath]
    ring
  rw [dAct]
  simp_rw [e]
  rw [int_add (f := fun t => (B1 t + B2 t) - (B3 t + B4 t)) (g := fun t => ∑ i, fl i t + ∑ j, fr j t)
      ((b1.add b2).sub (b3.add b4)) (sl.add sr),
    int_sub (f := fun t => B1 t + B2 t) (g := fun t => B3 t + B4 t) (b1.add b2) (b3.add b4),
    int_add b1 b2, int_add b3 b4, int_add sl sr]
  have c1' : ∫ t in (0:ℝ)..T, B1 t = _ := c1
  have c2' : ∫ t in (0:ℝ)..T, B2 t = _ := c2
  have c3' : ∫ t in (0:ℝ)..T, B3 t = _ := c3
  have c4' : ∫ t in (0:ℝ)..T, B4 t = _ := c4
  rw [c1', c2', c3', c4']
  simp only [cpath_w]
  linarith


/-! ### The source functionals -/

/-- `η ↦ ∫₀ᵀ h (v₁ + v₂)(η)` on an `L`-row. -/
noncomputable def lL (T : ℝ) (h : ℝ → ℝ) (hc : Continuous h) : EB →ₗ[ℝ] ℝ where
  toFun η := ∫ t in (0:ℝ)..T, h t * (ser T (Lc η) t + ser T (Rc η) t)
  map_add' η η' := by
    have e1 : Lc (η + η') = Lc η + Lc η' := rfl
    have e2 : Rc (η + η') = Rc η + Rc η' := rfl
    simp only [e1, e2, ser_add]
    rw [← intervalIntegral.integral_add]
    · exact intervalIntegral.integral_congr fun t _ => by ring
    · exact (hc.mul ((continuous_ser _ _).add (continuous_ser _ _))).intervalIntegrable _ _
    · exact (hc.mul ((continuous_ser _ _).add (continuous_ser _ _))).intervalIntegrable _ _
  map_smul' c η := by
    have e1 : Lc (c • η) = c • Lc η := rfl
    have e2 : Rc (c • η) = c • Rc η := rfl
    simp only [e1, e2, ser_smul_s, RingHom.id_apply, smul_eq_mul]
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun t _ => by ring

/-- `η ↦ ∫₀ᵀ h (ρ − w)(η)` on an `R`-row. -/
noncomputable def lR {T : ℝ} (hT : 0 < T) (h : ℝ → ℝ) (hc : Continuous h) : EB →ₗ[ℝ] ℝ where
  toFun η := ∫ t in (0:ℝ)..T, h t * (ser T (Rc η) t - wpath T (Ac T η) t)
  map_add' η η' := by
    have e2 : Rc (η + η') = Rc η + Rc η' := rfl
    simp only [e2, ser_add, Ac_add, wpath_add]
    rw [← intervalIntegral.integral_add]
    · exact intervalIntegral.integral_congr fun t _ => by ring
    · exact (hc.mul ((continuous_ser _ _).sub (continuous_wpath hT _))).intervalIntegrable _ _
    · exact (hc.mul ((continuous_ser _ _).sub (continuous_wpath hT _))).intervalIntegrable _ _
  map_smul' c η := by
    have e2 : Rc (c • η) = c • Rc η := rfl
    have e3 : Ac T (c • η) = c • Ac T η := by rw [Ac, Ac, ← mulVec_smul]; rfl
    simp only [e2, e3, ser_smul_s, wpath_smul_s, RingHom.id_apply, smul_eq_mul]
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun t _ => by ring

/-- The `L`-row source vector. -/
noncomputable def bLs (T : ℝ) (h : ℝ → ℝ) (hc : Continuous h) : EB := -Jd sL (riesz (lL (Kg := Kg) T h hc))

/-- The `R`-row source vector. -/
noncomputable def bRs {T : ℝ} (hT : 0 < T) (h : ℝ → ℝ) (hc : Continuous h) : EB :=
  -Jd sR (riesz (lR (Kg := Kg) hT h hc))

lemma inner_bLs (T : ℝ) (h : ℝ → ℝ) (hc : Continuous h) (η : EB) :
    ⟪-bLs T h hc, Jd sL η⟫ = lL (Kg := Kg) T h hc η := by
  rw [bLs, neg_neg, inner_Jd, Jd_Jd sL_sq, inner_riesz]

lemma inner_bRs {T : ℝ} (hT : 0 < T) (h : ℝ → ℝ) (hc : Continuous h) (η : EB) :
    ⟪-bRs hT h hc, Jd sR η⟫ = lR (Kg := Kg) hT h hc η := by
  rw [bRs, neg_neg, inner_Jd, Jd_Jd sR_sq, inner_riesz]

/-- The source functional on paths. -/
noncomputable def src (T : ℝ) (hsL : ι → ℝ → ℝ) (hsR : κ → ℝ → ℝ) (ζ : Path ι κ) : ℝ :=
  ∫ t in (0:ℝ)..T, ((∑ i, hsL i t * (ζ.v1 i t + ζ.v2 i t)) + ∑ j, hsR j t * (ζ.ρ j t - ζ.w j t))

lemma src_cpath {T : ℝ} (hT : 0 < T) {hsL : ι → ℝ → ℝ} {hsR : κ → ℝ → ℝ} (chL : ∀ i, Continuous (hsL i))
    (chR : ∀ j, Continuous (hsR j)) (ηL : ι → EB) (ηR : κ → EB) :
    src T hsL hsR (cpath T ηL ηR) = (∑ i, lL (Kg := Kg) T (hsL i) (chL i) (ηL i)) +
      ∑ j, lR (Kg := Kg) hT (hsR j) (chR j) (ηR j) := by
  have c1 : ∀ i, Continuous fun t => hsL i t * (ser T (Lc (ηL i)) t + ser T (Rc (ηL i)) t) := fun i =>
    (chL i).mul ((continuous_ser _ _).add (continuous_ser _ _))
  have c2 : ∀ j, Continuous fun t => hsR j t * (ser T (Rc (ηR j)) t - wpath T (Ac T (ηR j)) t) := fun j =>
    (chR j).mul ((continuous_ser _ _).sub (continuous_wpath hT _))
  have e : ∀ t, (∑ i, hsL i t * ((cpath T ηL ηR).v1 i t + (cpath T ηL ηR).v2 i t)) +
      ∑ j, hsR j t * ((cpath T ηL ηR).ρ j t - (cpath T ηL ηR).w j t) =
      (∑ i, hsL i t * (ser T (Lc (ηL i)) t + ser T (Rc (ηL i)) t)) +
      ∑ j, hsR j t * (ser T (Rc (ηR j)) t - wpath T (Ac T (ηR j)) t) := fun t => by
    simp only [cpath_w]; rfl
  unfold src
  simp_rw [e]
  rw [int_add (f := fun t => ∑ i, hsL i t * (ser T (Lc (ηL i)) t + ser T (Rc (ηL i)) t))
      (continuous_finsetSum _ fun i _ => c1 i) (continuous_finsetSum _ fun j _ => c2 j),
    intervalIntegral.integral_finsetSum fun i _ => (c1 i).intervalIntegrable _ _,
    intervalIntegral.integral_finsetSum fun j _ => (c2 j).intervalIntegrable _ _]
  rfl

/-! ### The flow with sources -/

theorem dAct_flowSrc {X : ι → κ → ℝ} {ψ' : ι → ℝ → ℝ} {r' : ℝ → ℝ} {hsL : ι → ℝ → ℝ} {hsR : κ → ℝ → ℝ}
    {T : ℝ} (hT : 0 < T) {z ζ : Path ι κ} (hz : FlowSrc X ψ' r' hsL hsR T z)
    (mL : ∀ i, MemLp (hsL i) 2 (μT T)) (mR : ∀ j, MemLp (hsR j) 2 (μT T)) (hζ : ζ.Adm T) :
    dAct X ψ' r' T z ζ = src T hsL hsR ζ := by
  set S : ℝ → ℝ := fun t => (∑ i, hsL i t * (ζ.v1 i t + ζ.v2 i t)) + ∑ j, hsR j t * (ζ.ρ j t - ζ.w j t)
  have e : ∀ t ∈ Ioc 0 T, dlag0 X ψ' r' z ζ t + dcpl z ζ t =
      -∑ j, (z.a j t * prim (ζ.a j) t + prim (z.a j) t * ζ.a j t) + S t := by
    intro t ht
    have hρ : (fun j => z.ρ j t) = fun j => -z.w j t := funext fun j => hz.ρw j t
    have b1 : bil X (fun i => z.v1 i t) (fun j => ζ.w j t) + ∑ j, r' (z.w j t) * ζ.w j t =
        -∑ j, z.a j t * ζ.w j t - ∑ j, hsR j t * ζ.w j t := by
      rw [bil_swap, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by rw [hz.grad t ht j, hz.v12]; ring
    have b2 : bil X (fun i => ζ.v2 i t) (fun j => z.ρ j t) + ∑ i, ψ' i (z.v2 i t) * ζ.v2 i t =
        ∑ i, hsL i t * ζ.v2 i t := by
      rw [hρ, bil_neg, bil, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by rw [hz.dual t ht i]; ring
    have b3 : -bil X (fun i => ζ.v1 i t) (fun j => z.w j t) + ∑ i, ψ' i (z.v1 i t) * ζ.v1 i t =
        ∑ i, hsL i t * ζ.v1 i t := by
      rw [bil, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by rw [hz.v12, hz.dual t ht i]; ring
    have b4 : -bil X (fun i => z.v2 i t) (fun j => ζ.ρ j t) - ∑ j, r' (-z.ρ j t) * ζ.ρ j t -
        ∑ j, ζ.ρ j t * z.a j t = ∑ j, hsR j t * ζ.ρ j t := by
      rw [bil_swap, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by rw [hz.grad t ht j, hz.ρw, neg_neg]; ring
    have b5 : ∑ j, z.ρ j t * ζ.a j t = -∑ j, z.w j t * ζ.a j t := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun j _ => by rw [hz.ρw]; ring
    have b6 : ∑ j, (z.a j t * prim (ζ.a j) t + prim (z.a j) t * ζ.a j t) =
        ∑ j, z.a j t * ζ.w j t + ∑ j, z.w j t * ζ.a j t := Finset.sum_add_distrib
    have hS : S t = (∑ i, hsL i t * ζ.v1 i t + ∑ i, hsL i t * ζ.v2 i t) +
        (∑ j, hsR j t * ζ.ρ j t - ∑ j, hsR j t * ζ.w j t) := by
      simp only [S, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    rw [b6, hS]
    simp only [dlag0, dcpl]
    linarith
  have hw : ∀ j, MemLp (ζ.w j) 2 (μT T) := fun j => memLp_prim hT (hζ.a j)
  have iA : Integrable (fun t => -∑ j, (z.a j t * prim (ζ.a j) t + prim (z.a j) t * ζ.a j t)) (μT T) :=
    (integrable_finsetSum _ fun j _ => ((hz.adm.a j).integrable_mul (memLp_prim hT (hζ.a j))).add
      ((memLp_prim hT (hz.adm.a j)).integrable_mul (hζ.a j))).neg
  have iS : Integrable S (μT T) :=
    (integrable_finsetSum _ fun i _ => (mL i).integrable_mul ((hζ.v1 i).add (hζ.v2 i))).add
      (integrable_finsetSum _ fun j _ => (mR j).integrable_mul ((hζ.ρ j).sub (hw j)))
  have h1 : ∫ t in (0:ℝ)..T, (dlag0 X ψ' r' z ζ t + dcpl z ζ t) =
      ∫ t in (0:ℝ)..T, (-∑ j, (z.a j t * prim (ζ.a j) t + prim (z.a j) t * ζ.a j t) + S t) := by
    refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun t ht => ?_)
    rw [uIoc_of_le hT.le] at ht
    exact e t ht
  rw [dAct, h1, intervalIntegral.integral_add (ii_of hT iA) (ii_of hT iS), intervalIntegral.integral_neg,
    sum_ibp hT hz.adm.a hζ.a]
  simp only [Path.w, src, S]
  ring

/-! ### `lem:galerkin` with sources -/

theorem galerkin_rate_path_src {μ L s T : ℝ} (hμ : 0 < μ) (hL : 0 < L) (hs : 0 ≤ s) (hT : 0 < T) (hK : 1 ≤ Kg)
    {X : ι → κ → ℝ} (hX : ∀ (u : ι → ℝ) (x : κ → ℝ), bil X u x ^ 2 ≤ s ^ 2 * (∑ i, u i ^ 2) * ∑ j, x j ^ 2)
    {ψ : ℝ → ℝ} {r' : ℝ → ℝ} (ξ : ι → ℝ) (hψ : ML (iteratedDeriv 1 ψ) μ L) (hr : ML r' μ L)
    {gR : EB → EB} (hR : RPair T gR r') {hsL : ι → ℝ → ℝ} {hRs : κ → ℝ → ℝ} (chL : ∀ i, Continuous (hsL i))
    (chR : ∀ j, Continuous (hRs j)) {yL : ι → EB} {yR : κ → EB}
    (hcL : ∀ i, (∑ j, X i j • yR j) + gL ψ T (ξ i) (yL i) + bLs T (hsL i) (chL i) = 0)
    (hcR : ∀ j, (∑ i, X i j • yL i) + gR (yR j) + bRs hT (hRs j) (chR j) = 0) {z d : Path ι κ}
    (hz : FlowSrc X (fun i v => iteratedDeriv 1 ψ v + ξ i) r' hsL hRs T z) (hd : Smooth z d) :
    (∫ t in (0:ℝ)..T, ((cpath T yL yR).sub z).sq t) ≤ (2 * ((L + s) ^ 2 / μ ^ 2) + 2) * Dapp Kg T d ∧
      ∑ j, ((cpath T yL yR).w j T - z.w j T) ^ 2 ≤ (L + s) ^ 2 / (2 * μ) * Dapp Kg T d := by
  set ψ' : ι → ℝ → ℝ := fun i v => iteratedDeriv 1 ψ v + ξ i
  have hψ' : ∀ i, ML (ψ' i) μ L := fun i =>
    ⟨fun a b => by simpa [ψ'] using hψ.mono a b, fun a b => by simpa [ψ'] using hψ.lip a b⟩
  set zK := cpath T yL yR
  set zh := cpath T (hatL (Kg := Kg) T z) (hatR T z)
  have aK : zK.Adm T := cpath_adm hT _ _
  have ah : zh.Adm T := cpath_adm hT _ _
  have hsub : zK.sub zh = cpath T (yL - hatL T z) (yR - hatR T z) := cpath_sub _ _ _ _ _
  have orth : dAct X ψ' r' T zK (zK.sub zh) = dAct X ψ' r' T z (zK.sub zh) := by
    rw [dAct_flowSrc hT hz (fun i => memLp_cont hT (chL i).continuousOn)
      (fun j => memLp_cont hT (chR j).continuousOn) (aK.sub ah), hsub,
      dAct_cpath hψ.cont hr.cont hT hR ξ, src_cpath hT chL chR]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [eq_neg_of_add_eq_zero_left (hcL i), inner_bLs]
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [eq_neg_of_add_eq_zero_left (hcR j), inner_bRs]
  have hD : ∫ t in (0:ℝ)..T, dcpl (z.sub zh) (zK.sub zh) t = 0 := by
    have hzh := hat_eq (Kg := Kg) hT z
    rw [hsub]
    have k1 : ∀ j, Continuous fun t => (z.ρ j t - ser T (cf (Kg := Kg) T (z.ρ j)) t) *
        ser T (Ac T (yR j - hatR T z j)) t := fun j =>
      ((cont_of_deriv (hd.ρ j)).sub (continuous_ser _ _)).mul (continuous_ser _ _)
    have k2 : ∀ j, Continuous fun t => (z.a j t - ser T (cf (Kg := Kg) T (z.a j)) t) *
        ser T (Rc (yR j - hatR T z j)) t := fun j =>
      ((cont_of_deriv (hd.a j)).sub (continuous_ser _ _)).mul (continuous_ser _ _)
    have e : ∀ t, dcpl (z.sub zh) (cpath T (yL - hatL T z) (yR - hatR T z)) t =
        (∑ j, (z.ρ j t - ser T (cf (Kg := Kg) T (z.ρ j)) t) * ser T (Ac T (yR j - hatR T z j)) t) -
        ∑ j, (z.a j t - ser T (cf (Kg := Kg) T (z.a j)) t) * ser T (Rc (yR j - hatR T z j)) t := by
      intro t
      simp only [zh, hzh]
      simp only [dcpl, Path.sub, cpath]
      congr 1
      exact Finset.sum_congr rfl fun j _ => mul_comm _ _
    simp_rw [e]
    rw [int_sub (continuous_finsetSum _ fun j _ => k1 j) (continuous_finsetSum _ fun j _ => k2 j),
      intervalIntegral.integral_finsetSum fun j _ => (k1 j).intervalIntegrable _ _,
      intervalIntegral.integral_finsetSum fun j _ => (k2 j).intervalIntegrable _ _,
      Finset.sum_eq_zero fun j _ => orth_ser hT (cont_of_deriv (hd.ρ j)) _,
      Finset.sum_eq_zero fun j _ => orth_ser hT (cont_of_deriv (hd.a j)) _, sub_zero]
  have hB : ∀ j, z.w j T = zh.w j T := by
    intro j
    have h0 := boundary_T hT (cont_of_deriv (hd.a j)).continuousOn hK
    simp_rw [PT_ser hT] at h0
    rw [int_sub (cont_of_deriv (hd.a j)) (continuous_ser _ _)] at h0
    have h1 : zh.a j = ser T (cf (Kg := Kg) T (z.a j)) := by simp only [zh, hat_eq hT]
    show prim (z.a j) T = prim (zh.a j) T
    rw [h1]
    exact sub_eq_zero.1 h0
  have main := galerkin_path hμ hL hs hψ' hr hX hT aK hz.adm ah orth hD hB
  have happ := approx_path hT hK hd
  set D := ∫ t in (0:ℝ)..T, (z.sub zh).sq t
  set E := ∫ t in (0:ℝ)..T, (zK.sub zh).sq t
  have hE : 0 ≤ E := intervalIntegral.integral_nonneg hT.le fun t _ => Path.sq_nonneg' _ _
  have hW : 0 ≤ ∑ j, (zK.w j T - z.w j T) ^ 2 := by positivity
  have hcD : (L + s) ^ 2 / (2 * μ) * D ≤ (L + s) ^ 2 / (2 * μ) * Dapp Kg T d :=
    mul_le_mul_of_nonneg_left happ (by positivity)
  refine ⟨?_, by nlinarith [mul_nonneg hμ.le hE]⟩
  have hEb : E ≤ (L + s) ^ 2 / μ ^ 2 * Dapp Kg T d := by
    have h1 : μ / 2 * E ≤ (L + s) ^ 2 / (2 * μ) * Dapp Kg T d := by linarith
    have h2 : (L + s) ^ 2 / μ ^ 2 * Dapp Kg T d = 2 / μ * ((L + s) ^ 2 / (2 * μ) * Dapp Kg T d) := by
      field_simp
    have h3 : E = 2 / μ * (μ / 2 * E) := by field_simp
    rw [h2, h3]
    exact mul_le_mul_of_nonneg_left h1 (by positivity)
  -- `|z_K − z|² ≤ 2|e|² + 2|δ|²`
  have hpt : ∀ t ∈ Set.Icc 0 T, (zK.sub z).sq t ≤ 2 * (zK.sub zh).sq t + 2 * (z.sub zh).sq t := by
    intro t ht
    have q : ∀ a b c : ℝ, (a - b) ^ 2 ≤ 2 * (a - c) ^ 2 + 2 * (b - c) ^ 2 := fun a b c => by
      nlinarith [sq_nonneg ((a - c) + (b - c))]
    simp only [Path.sq, Path.w_sub hT aK hz.adm _ ht, Path.w_sub hT aK ah _ ht, Path.w_sub hT hz.adm ah _ ht]
    simp only [Path.sub, mul_add, Finset.mul_sum]
    have l1 := Finset.sum_le_sum fun j (_ : j ∈ (Finset.univ : Finset κ)) => q (zK.w j t) (z.w j t) (zh.w j t)
    have l2 := Finset.sum_le_sum fun j (_ : j ∈ (Finset.univ : Finset ι)) => q (zK.v2 j t) (z.v2 j t) (zh.v2 j t)
    have l3 := Finset.sum_le_sum fun j (_ : j ∈ (Finset.univ : Finset ι)) => q (zK.v1 j t) (z.v1 j t) (zh.v1 j t)
    have l4 := Finset.sum_le_sum fun j (_ : j ∈ (Finset.univ : Finset κ)) => q (zK.ρ j t) (z.ρ j t) (zh.ρ j t)
    rw [Finset.sum_add_distrib] at l1 l2 l3 l4
    linarith
  have i1 := Path.int_sq hT (aK.sub hz.adm)
  have i2 := Path.int_sq hT (aK.sub ah)
  have i3 := Path.int_sq hT (hz.adm.sub ah)
  have hi := intervalIntegral.integral_mono_on hT.le (ii_of hT i1)
    (ii_of hT ((i2.const_mul 2).add (i3.const_mul 2))) hpt
  have hadd : ∫ t in (0:ℝ)..T, (2 * (zK.sub zh).sq t + 2 * (z.sub zh).sq t) = 2 * E + 2 * D := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_add (ii_of hT (i2.const_mul 2)) (ii_of hT (i3.const_mul 2))
  have hi' := hi.trans_eq hadd
  linarith

end FrozenCGMT.BENRow
