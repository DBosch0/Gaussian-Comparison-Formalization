/-
**The Galerkin saddle is the BEN saddle on `V_K`, and `lem:galerkin` with its rate.**

`cpath T yL yR` is the path with the coordinates `(yL, yR)` (`v₁, v₂, ρ, w'` in the span of the first `K` Legendre
polynomials on `[0, T]`).
* `coupling_eq`: `Σ_ij X_ij ⟪ℓ_i, r_j⟫ = ∫₀ᵀ (v₁·Xw + v₂·Xρ) dt`, i.e. `tr(LᵀXR)`.
* `crit_dAct`: if `(yL, yR)` solves the row equations of the Galerkin problem, the first variation of `𝓘_r` at
  `cpath T yL yR` vanishes on every `cpath`.
* `galerkin_rate_path`: `∫₀ᵀ |z_K − z|² ≤ (2(L+s)²/μ² + 2) D` and `|w_K(T) − w(T)|² ≤ (L+s)²/(2μ) D` with
  `D = T²(T²‖w''‖² + ‖v₂'‖² + ‖v₁'‖² + ‖ρ'‖²)/((2K−1)(2K+1))`.
-/
import FrozenCGMT.BEN.Action
import FrozenCGMT.BEN.GalerkinPath
import FrozenCGMT.GalerkinBEN

open MeasureTheory intervalIntegral RealInnerProductSpace Polynomial Matrix

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option maxSynthPendingDepth 3

namespace FrozenCGMT.BENRow

open FrozenCGMT.Legendre FrozenCGMT.BENP

variable {Kg : ℕ}

local notation "Ib" => Fin Kg ⊕ Fin Kg
local notation "EB" => EuclideanSpace ℝ (Fin Kg ⊕ Fin Kg)

/-! ### Linearity of the coordinates -/

lemma ser_sub (T : ℝ) (c d : Fin Kg → ℝ) (t : ℝ) : ser T (c - d) t = ser T c t - ser T d t := by
  simp only [ser, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

lemma ser_add (T : ℝ) (c d : Fin Kg → ℝ) (t : ℝ) : ser T (c + d) t = ser T c t + ser T d t := by
  simp only [ser, Pi.add_apply, add_mul, Finset.sum_add_distrib]

lemma wpath_sub (T : ℝ) (c d : Fin Kg → ℝ) (t : ℝ) : wpath T (c - d) t = wpath T c t - wpath T d t := by
  simp only [wpath, ser_sub]; exact int_sub (continuous_ser T c) (continuous_ser T d) _ _

lemma wpath_add (T : ℝ) (c d : Fin Kg → ℝ) (t : ℝ) : wpath T (c + d) t = wpath T c t + wpath T d t := by
  simp only [wpath, ser_add]; exact int_add (continuous_ser T c) (continuous_ser T d) _ _

/-- The coordinates of `w'`. -/
noncomputable def Ac (T : ℝ) (y : EB) : Fin Kg → ℝ := Gam T *ᵥ Wc y
/-- The first and second blocks. -/
def Lc (y : EB) : Fin Kg → ℝ := fun l => y (Sum.inl l)
def Rc (y : EB) : Fin Kg → ℝ := fun l => y (Sum.inr l)

lemma Ac_sub (T : ℝ) (y y' : EB) : Ac T (y - y') = Ac T y - Ac T y' := by
  rw [Ac, Ac, Ac, ← mulVec_sub]; rfl
lemma Ac_add (T : ℝ) (y y' : EB) : Ac T (y + y') = Ac T y + Ac T y' := by
  rw [Ac, Ac, Ac, ← mulVec_add]; rfl

/-- `∫ (Σ c_l φ_l) w = c·W`. -/
lemma int_ser_w {T : ℝ} (hT : 0 < T) (c : Fin Kg → ℝ) (y : EB) :
    ∫ t in (0:ℝ)..T, ser T c t * wpath T (Ac T y) t = c ⬝ᵥ Lc y := by
  have hc : ∀ l : Fin Kg, Continuous fun t => c l * (wpath T (Ac T y) t * phiT T l t) := fun l =>
    continuous_const.mul ((continuous_wpath hT _).mul (continuous_phiT T l))
  have e : ∀ t, ser T c t * wpath T (Ac T y) t = ∑ l : Fin Kg, c l * (wpath T (Ac T y) t * phiT T l t) :=
    fun t => by rw [ser, Finset.sum_mul]; exact Finset.sum_congr rfl fun l _ => by ring
  simp_rw [e]
  rw [intervalIntegral.integral_finsetSum (f := fun (l : Fin Kg) t => c l * (wpath T (Ac T y) t * phiT T l t))
    fun l _ => (hc l).intervalIntegrable _ _, dotProduct]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [intervalIntegral.integral_const_mul]
  congr 1
  exact (W_eq hT (Wc y) l).symm

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- The path with the coordinates `(yL, yR)`. -/
noncomputable def cpath (T : ℝ) (yL : ι → EB) (yR : κ → EB) : Path ι κ :=
  ⟨fun j => ser T (Ac T (yR j)), fun i => ser T (Rc (yL i)), fun i => ser T (Lc (yL i)),
    fun j => ser T (Rc (yR j))⟩

lemma cpath_w (T : ℝ) (yL : ι → EB) (yR : κ → EB) (j : κ) : (cpath T yL yR).w j = wpath T (Ac T (yR j)) := rfl

lemma cpath_adm {T : ℝ} (hT : 0 < T) (yL : ι → EB) (yR : κ → EB) : (cpath T yL yR).Adm T :=
  ⟨fun _ => memLp_cont hT (continuous_ser _ _).continuousOn, fun _ => memLp_cont hT (continuous_ser _ _).continuousOn,
   fun _ => memLp_cont hT (continuous_ser _ _).continuousOn, fun _ => memLp_cont hT (continuous_ser _ _).continuousOn⟩

lemma path_ext {z z' : Path ι κ} (h1 : z.a = z'.a) (h2 : z.v2 = z'.v2) (h3 : z.v1 = z'.v1) (h4 : z.ρ = z'.ρ) :
    z = z' := by
  cases z; cases z'; simp_all

lemma cpath_sub (T : ℝ) (yL yL' : ι → EB) (yR yR' : κ → EB) :
    (cpath T yL yR).sub (cpath T yL' yR') = cpath T (yL - yL') (yR - yR') := by
  refine path_ext ?_ ?_ ?_ ?_ <;> funext i t
  · show ser T (Ac T (yR i)) t - ser T (Ac T (yR' i)) t = ser T (Ac T (yR i - yR' i)) t
    rw [Ac_sub, ser_sub]
  · exact (ser_sub T _ _ t).symm
  · exact (ser_sub T _ _ t).symm
  · exact (ser_sub T _ _ t).symm

/-- Integrating the coupling. -/
lemma int_bil_cont (X : ι → κ → ℝ) (T : ℝ) {u : ι → ℝ → ℝ} {x : κ → ℝ → ℝ} (hu : ∀ i, Continuous (u i))
    (hx : ∀ j, Continuous (x j)) :
    ∫ t in (0:ℝ)..T, bil X (fun i => u i t) (fun j => x j t) =
      ∑ i, ∑ j, X i j * ∫ t in (0:ℝ)..T, u i t * x j t := by
  have e : ∀ t, bil X (fun i => u i t) (fun j => x j t) = ∑ i, ∑ j, X i j * (u i t * x j t) := fun t => by
    simp only [bil, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hc : ∀ i j, Continuous fun t => X i j * (u i t * x j t) := fun i j =>
    continuous_const.mul ((hu i).mul (hx j))
  simp_rw [e]
  rw [intervalIntegral.integral_finsetSum (f := fun i t => ∑ j, X i j * (u i t * x j t))
    fun i _ => (continuous_finsetSum _ fun j _ => hc i j).intervalIntegrable _ _]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [intervalIntegral.integral_finsetSum (f := fun j t => X i j * (u i t * x j t))
    fun j _ => (hc i j).intervalIntegrable _ _]
  exact Finset.sum_congr rfl fun j _ => intervalIntegral.integral_const_mul _ _

lemma cont_bil (X : ι → κ → ℝ) {u : ι → ℝ → ℝ} {x : κ → ℝ → ℝ} (hu : ∀ i, Continuous (u i))
    (hx : ∀ j, Continuous (x j)) : Continuous fun t => bil X (fun i => u i t) (fun j => x j t) :=
  continuous_finsetSum _ fun i _ => (hu i).mul (continuous_finsetSum _ fun j _ => continuous_const.mul (hx j))

lemma inner_blocks (y η : EB) : ⟪y, η⟫ = Lc y ⬝ᵥ Lc η + Rc y ⬝ᵥ Rc η := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fintype.sum_sum_type, dotProduct, Lc, Rc]
  congr 1 <;> exact Finset.sum_congr rfl fun i _ => mul_comm _ _

/-- **The coupling identity**: `tr(LᵀXR) = ∫₀ᵀ (v₁·Xw + v₂·Xρ) dt`. -/
theorem coupling_eq {T : ℝ} (hT : 0 < T) (X : ι → κ → ℝ) (yL : ι → EB) (yR : κ → EB) :
    ∑ i, ∑ j, X i j * ⟪yL i, yR j⟫ =
      ∫ t in (0:ℝ)..T, (bil X (fun i => (cpath T yL yR).v1 i t) (fun j => (cpath T yL yR).w j t) +
        bil X (fun i => (cpath T yL yR).v2 i t) (fun j => (cpath T yL yR).ρ j t)) := by
  have cs := fun c : Fin Kg → ℝ => continuous_ser T c
  have cw := fun c : Fin Kg → ℝ => continuous_wpath hT c
  refine Eq.trans ?_ (int_add (cont_bil X (fun i => cs (Lc (yL i))) fun j => cw (Ac T (yR j)))
    (cont_bil X (fun i => cs (Rc (yL i))) fun j => cs (Rc (yR j))) 0 T).symm
  have h1 := int_bil_cont X T (fun i => cs (Lc (yL i))) fun j => cw (Ac T (yR j))
  have h2 := int_bil_cont X T (fun i => cs (Rc (yL i))) fun j => cs (Rc (yR j))
  simp_rw [int_ser_w hT] at h1
  simp_rw [int_ser_mul hT] at h2
  refine Eq.trans ?_ (congrArg₂ (· + ·) h1 h2).symm
  simp only [inner_blocks, mul_add, Finset.sum_add_distrib]

/-! ### The row gradients, paired with `Jη` -/

/-- `⟪∫ h(⟪Φ, y⟫) Φ, η⟫ = ∫ h(⟪Φ, y⟫)⟪Φ, η⟫`. -/
lemma inner_G1 {h : ℝ → ℝ} (hh : Continuous h) {Φ : ℝ → EB} (hΦ : Continuous Φ) (y η : EB) :
    ⟪G h Φ Φ y, η⟫ = ∫ s in (0:ℝ)..1, h ⟪Φ s, y⟫ * ⟪Φ s, η⟫ := by
  have hi : IntervalIntegrable (fun s => h ⟪Φ s, y⟫ • Φ s) volume 0 1 :=
    ((hh.comp (hΦ.inner continuous_const)).smul hΦ).intervalIntegrable _ _
  rw [G, real_inner_comm, ← innerSL_apply_apply (𝕜 := ℝ),
    ← ContinuousLinearMap.intervalIntegral_comp_comm (innerSL ℝ η) (f := fun s => h ⟪Φ s, y⟫ • Φ s) hi]
  refine integral_congr fun s _ => ?_
  simp only [innerSL_apply_apply, real_inner_smul_right]
  rw [real_inner_comm η]

/-- The same on `[0, T]`. -/
lemma inner_G1_T {T : ℝ} (hT : 0 < T) {h : ℝ → ℝ} (hh : Continuous h) {Φ : ℝ → EB} (hΦ : Continuous Φ)
    (y η : EB) : T * ⟪G h Φ Φ y, η⟫ = ∫ t in (0:ℝ)..T, h ⟪Φ (t / T), y⟫ * ⟪Φ (t / T), η⟫ := by
  rw [inner_G1 hh hΦ, cv hT (fun s => h ⟪Φ s, y⟫ * ⟪Φ s, η⟫)]

lemma Lc_JL (η : EB) : Lc (Jd sL η) = -Lc η := by funext l; simp [Lc, sL]
lemma Rc_JL (η : EB) : Rc (Jd sL η) = Rc η := by funext l; simp [Rc, sL]
lemma Lc_JR (η : EB) : Lc (Jd sR η) = Lc η := by funext l; simp [Lc, sL, sR]
lemma Rc_JR (η : EB) : Rc (Jd sR η) = -Rc η := by funext l; simp [Rc, sL, sR]
lemma Ac_JR (T : ℝ) (η : EB) : Ac T (Jd sR η) = Ac T η := by
  have : Wc (Jd sR η) = Wc η := Lc_JR η
  rw [Ac, this]; rfl

lemma ser_neg (T : ℝ) (c : Fin Kg → ℝ) (t : ℝ) : ser T (-c) t = -ser T c t := by
  simp only [ser, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]

/-- **The `L`-row gradient.** -/
lemma gL_pair {ψ : ℝ → ℝ} (hψ : Continuous (iteratedDeriv 1 ψ)) {T : ℝ} (hT : 0 < T) (ξ : ℝ) (y η : EB) :
    ⟪gL ψ T ξ y, Jd sL η⟫ = ∫ t in (0:ℝ)..T,
      ((iteratedDeriv 1 ψ (ser T (Rc y) t) + ξ) * ser T (Rc η) t +
        (iteratedDeriv 1 ψ (ser T (Lc y) t) + ξ) * ser T (Lc η) t) := by
  have hr := continuous_Phi T (Sum.inr : Fin Kg → Ib)
  have hl := continuous_Phi T (Sum.inl : Fin Kg → Ib)
  have cs := fun c : Fin Kg → ℝ => continuous_ser T c
  set η' := Jd sL η
  have hc : ⟪(cL T : EB), η'⟫ = ∫ t in (0:ℝ)..T, (ser T (Rc η) t + ser T (Lc η) t) := by
    have e : ∫ t in (0:ℝ)..T, (ser T (Rc η) t + ser T (Lc η) t) =
        T * ∫ s in (0:ℝ)..1, (⟪Phi T (Sum.inr : Fin Kg → Ib) s, η'⟫ - ⟪Phi T (Sum.inl : Fin Kg → Ib) s, η'⟫) := by
      rw [← cv hT (fun s => ⟪Phi T (Sum.inr : Fin Kg → Ib) s, η'⟫ - ⟪Phi T (Sum.inl : Fin Kg → Ib) s, η'⟫)]
      refine integral_congr fun t _ => ?_
      simp only [inner_Phi_ser]
      rw [show (fun l => η' (Sum.inr l)) = Rc η from Rc_JL η,
        show (fun l => η' (Sum.inl l)) = -Lc η from Lc_JL η, ser_neg]
      ring
    rw [e, cL, real_inner_smul_left, real_inner_comm, ← innerSL_apply_apply (𝕜 := ℝ),
      ← ContinuousLinearMap.intervalIntegral_comp_comm (innerSL ℝ η')
        (f := fun s => Phi T (Sum.inr : Fin Kg → Ib) s - Phi T Sum.inl s) ((hr.sub hl).intervalIntegrable _ _)]
    congr 1
    refine integral_congr fun s _ => ?_
    simp only [innerSL_apply_apply, inner_sub_right]
    rw [real_inner_comm η', real_inner_comm η']
  have h1 : T * ⟪G (iteratedDeriv 1 ψ) (Phi T Sum.inr) (Phi T Sum.inr) y, η'⟫ =
      ∫ t in (0:ℝ)..T, iteratedDeriv 1 ψ (ser T (Rc y) t) * ser T (Rc η) t := by
    rw [inner_G1_T hT hψ hr]
    refine integral_congr fun t _ => ?_
    simp only [inner_Phi_ser]
    rw [show (fun l => η' (Sum.inr l)) = Rc η from Rc_JL η]; rfl
  have h2 : T * ⟪G (iteratedDeriv 1 ψ) (Phi T Sum.inl) (Phi T Sum.inl) y, η'⟫ =
      ∫ t in (0:ℝ)..T, -(iteratedDeriv 1 ψ (ser T (Lc y) t) * ser T (Lc η) t) := by
    rw [inner_G1_T hT hψ hl]
    refine integral_congr fun t _ => ?_
    simp only [inner_Phi_ser]
    rw [show (fun l => η' (Sum.inl l)) = -Lc η from Lc_JL η, ser_neg, mul_neg]; rfl
  have k1 : Continuous fun t => iteratedDeriv 1 ψ (ser T (Rc y) t) * ser T (Rc η) t := (hψ.comp (cs _)).mul (cs _)
  have k2 : Continuous fun t => iteratedDeriv 1 ψ (ser T (Lc y) t) * ser T (Lc η) t := (hψ.comp (cs _)).mul (cs _)
  have k3 : Continuous fun t => ξ * (ser T (Rc η) t + ser T (Lc η) t) := continuous_const.mul ((cs _).add (cs _))
  have e : ∀ t, (iteratedDeriv 1 ψ (ser T (Rc y) t) + ξ) * ser T (Rc η) t +
      (iteratedDeriv 1 ψ (ser T (Lc y) t) + ξ) * ser T (Lc η) t =
      (iteratedDeriv 1 ψ (ser T (Rc y) t) * ser T (Rc η) t +
        iteratedDeriv 1 ψ (ser T (Lc y) t) * ser T (Lc η) t) + ξ * (ser T (Rc η) t + ser T (Lc η) t) :=
    fun t => by ring
  simp_rw [e]
  rw [int_add (f := fun t => iteratedDeriv 1 ψ (ser T (Rc y) t) * ser T (Rc η) t +
      iteratedDeriv 1 ψ (ser T (Lc y) t) * ser T (Lc η) t) (k1.add k2) k3, int_add k1 k2,
    intervalIntegral.integral_const_mul, ← hc, ← h1]
  rw [intervalIntegral.integral_neg] at h2
  have h2' : ∫ t in (0:ℝ)..T, iteratedDeriv 1 ψ (ser T (Lc y) t) * ser T (Lc η) t =
      -(T * ⟪G (iteratedDeriv 1 ψ) (Phi T Sum.inl) (Phi T Sum.inl) y, η'⟫) := by rw [h2, neg_neg]
  rw [h2', gL, Dk, inner_add_left, real_inner_smul_left, inner_sub_left, real_inner_smul_left]
  ring

/-- The pairing of an `R`-row gradient with the derivative `r'`. -/
def RPair (T : ℝ) (gR : EB → EB) (r' : ℝ → ℝ) : Prop :=
  ∀ y η : EB, ⟪gR y, Jd sR η⟫ = (∫ t in (0:ℝ)..T,
    (r' (wpath T (Ac T y) t) * wpath T (Ac T η) t - r' (-ser T (Rc y) t) * ser T (Rc η) t +
      (ser T (Rc y) t * ser T (Ac T η) t - ser T (Rc η) t * ser T (Ac T y) t))) +
    wpath T (Ac T y) T * wpath T (Ac T η) T

/-- **The quadratic `R`-rows.** -/
theorem rpair_quad (lam : ℝ) {T : ℝ} (hT : 0 < T) : RPair (Kg := Kg) T (Mop (Mbig lam T)) (fun x => lam * x) := by
  intro y η₀
  set η := Jd sR η₀
  have cs := fun c : Fin Kg → ℝ => continuous_ser T c
  have cw := fun c : Fin Kg → ℝ => continuous_wpath hT c
  have hp : ⟪Mop (Mbig lam T) y, η⟫ =
      1 / 2 * (1 / 2 * ⟪Mop (Mbig lam T) (y + η), y + η⟫ - 1 / 2 * ⟪Mop (Mbig lam T) (y - η), y - η⟫) := by
    have h1 := Mop_symm (Mbig_symm lam T) y η
    have h2 := real_inner_comm (Mop (Mbig lam T) η) y
    simp only [map_add, map_sub, inner_add_left, inner_add_right, inner_sub_left, inner_sub_right]
    linarith
  set f : EB → ℝ → ℝ := fun y t => lam / 2 * (wpath T (Ac T y) t * wpath T (Ac T y) t)
        - lam / 2 * (ser T (Rc y) t * ser T (Rc y) t) + ser T (Rc y) t * ser T (Ac T y) t
  have hf : ∀ y, Continuous (f y) := fun y =>
    ((continuous_const.mul ((cw _).mul (cw _))).sub (continuous_const.mul ((cs _).mul (cs _)))).add
      ((cs _).mul (cs _))
  have q : ∀ y : EB, 1 / 2 * ⟪Mop (Mbig lam T) y, y⟫ = (∫ t in (0:ℝ)..T, f y t) + wpath T (Ac T y) T ^ 2 / 2 :=
    fun y => fR_eq lam hT y
  have hRa : ∀ y y' : EB, Rc (y + y') = Rc y + Rc y' := fun _ _ => rfl
  have hRs : ∀ y y' : EB, Rc (y - y') = Rc y - Rc y' := fun _ _ => rfl
  rw [hp, q, q]
  have e : (∫ t in (0:ℝ)..T, f (y + η) t) - ∫ t in (0:ℝ)..T, f (y - η) t =
      2 * ∫ t in (0:ℝ)..T, ((fun x => lam * x) (wpath T (Ac T y) t) * wpath T (Ac T η₀) t -
        (fun x => lam * x) (-ser T (Rc y) t) * ser T (Rc η₀) t +
      (ser T (Rc y) t * ser T (Ac T η₀) t - ser T (Rc η₀) t * ser T (Ac T y) t)) := by
    rw [← int_sub (hf _) (hf _), ← intervalIntegral.integral_const_mul]
    refine integral_congr fun t _ => ?_
    simp only [f, Ac_add, Ac_sub, hRa, hRs, ser_add, ser_sub, wpath_add, wpath_sub, η, Ac_JR, Rc_JR, ser_neg]
    ring
  have e2 : wpath T (Ac T (y + η)) T ^ 2 / 2 - wpath T (Ac T (y - η)) T ^ 2 / 2 =
      2 * (wpath T (Ac T y) T * wpath T (Ac T η₀) T) := by
    simp only [Ac_add, Ac_sub, wpath_add, wpath_sub, η, Ac_JR]; ring
  linarith

/-- **The regularised `R`-rows.** -/
theorem rpair_reg {r : ℝ → ℝ} (hr : Continuous (iteratedDeriv 1 r)) {T : ℝ} (hT : 0 < T) :
    RPair (Kg := Kg) T (gReg r T) (iteratedDeriv 1 r) := by
  intro y η
  have cs := fun c : Fin Kg → ℝ => continuous_ser T c
  have cw := fun c : Fin Kg → ℝ => continuous_wpath hT c
  have cΨ : Continuous (Psi (Kg := Kg) T) := (contDiff_Psi T (n := 0)).continuous
  have cΦ : Continuous (Phin (Kg := Kg) T) := (contDiff_Phin T (n := 0)).continuous
  have hM := rpair_quad (Kg := Kg) 0 hT y η
  simp only [zero_mul, sub_zero, zero_add] at hM
  have iΦ : ∀ (y : EB) t, ⟪Phin T (t / T), y⟫ = -ser T (Rc y) t := fun y t => by
    rw [Phin, inner_neg_left, inner_Phi_ser]; rfl
  have iΨ : ∀ (y : EB) t, ⟪Psi T (t / T), y⟫ = wpath T (Ac T y) t := fun y t => inner_Psi_w hT y t
  have h1 : T * ⟪G (iteratedDeriv 1 r) (Psi T) (Psi T) y, Jd sR η⟫ =
      ∫ t in (0:ℝ)..T, iteratedDeriv 1 r (wpath T (Ac T y) t) * wpath T (Ac T η) t := by
    rw [inner_G1_T hT hr cΨ]
    refine integral_congr fun t _ => ?_
    simp only [iΨ, Ac_JR]
  have h2 : T * ⟪G (iteratedDeriv 1 r) (Phin T) (Phin T) y, Jd sR η⟫ =
      ∫ t in (0:ℝ)..T, iteratedDeriv 1 r (-ser T (Rc y) t) * ser T (Rc η) t := by
    rw [inner_G1_T hT hr cΦ]
    refine integral_congr fun t _ => ?_
    simp only [iΦ, Rc_JR, ser_neg, neg_neg]
  have k1 : Continuous fun t => iteratedDeriv 1 r (wpath T (Ac T y) t) * wpath T (Ac T η) t :=
    (hr.comp (cw _)).mul (cw _)
  have k2 : Continuous fun t => iteratedDeriv 1 r (-ser T (Rc y) t) * ser T (Rc η) t :=
    (hr.comp (cs _).neg).mul (cs _)
  have k3 : Continuous fun t => ser T (Rc y) t * ser T (Ac T η) t - ser T (Rc η) t * ser T (Ac T y) t :=
    ((cs _).mul (cs _)).sub ((cs _).mul (cs _))
  rw [int_sub_add k1 k2 k3, ← h1, ← h2, gReg, inner_add_left, hM, P2, real_inner_smul_left, inner_sub_left]
  ring

/-! ### The saddle equations give Galerkin orthogonality -/

/-- The row equations of the Galerkin problem. -/
structure Crit (X : ι → κ → ℝ) (gLr : ι → EB → EB) (gR : EB → EB) (yL : ι → EB) (yR : κ → EB) : Prop where
  l : ∀ i, ∑ j, X i j • yR j + gLr i (yL i) = 0
  r : ∀ j, ∑ i, X i j • yL i + gR (yR j) = 0

/-- **The Galerkin saddle is a zero of the BEN operator on `V_K`.** -/
theorem crit_dAct {X : ι → κ → ℝ} {ψ : ℝ → ℝ} (hψ : Continuous (iteratedDeriv 1 ψ)) {r' : ℝ → ℝ}
    (hr : Continuous r') {gR : EB → EB} {T : ℝ} (hT : 0 < T) (hR : RPair T gR r') (ξ : ι → ℝ) {yL : ι → EB}
    {yR : κ → EB} (h : Crit X (fun i => gL ψ T (ξ i)) gR yL yR) (ηL : ι → EB) (ηR : κ → EB) :
    dAct X (fun i v => iteratedDeriv 1 ψ v + ξ i) r' T (cpath T yL yR) (cpath T ηL ηR) = 0 := by
  have cs := fun c : Fin Kg → ℝ => continuous_ser T c
  have cw := fun c : Fin Kg → ℝ => continuous_wpath hT c
  -- the two sums of row equations
  have hL : ∑ i, ∑ j, X i j * ⟪yR j, Jd sL (ηL i)⟫ + ∑ i, ⟪gL ψ T (ξ i) (yL i), Jd sL (ηL i)⟫ = 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun i _ => ?_
    have := congrArg (fun v => ⟪v, Jd sL (ηL i)⟫) (h.l i)
    simpa [inner_add_left, sum_inner, real_inner_smul_left] using this
  have hRr : ∑ j, ∑ i, X i j * ⟪yL i, Jd sR (ηR j)⟫ + ∑ j, ⟪gR (yR j), Jd sR (ηR j)⟫ = 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun j _ => ?_
    have := congrArg (fun v => ⟪v, Jd sR (ηR j)⟫) (h.r j)
    simpa [inner_add_left, sum_inner, real_inner_smul_left] using this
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

/-! ### The projection -/

/-- The Legendre coefficients. -/
noncomputable def cf (T : ℝ) (g : ℝ → ℝ) : Fin Kg → ℝ :=
  fun l => √T * (√(2 * (l : ℕ) + 1) * mom (fun s => g (T * s)) l)

lemma PT_ser {T : ℝ} (hT : 0 < T) (g : ℝ → ℝ) (t : ℝ) : PT T g Kg t = ser T (cf (Kg := Kg) T g) t := by
  have hs := (Real.sqrt_pos.2 hT).ne'
  rw [PT, Pp, ser, eval_finsetSum, Finset.sum_range]
  refine Finset.sum_congr rfl fun l _ => ?_
  have h2 : √(2 * ((l : ℕ) : ℝ) + 1) * √(2 * ((l : ℕ) : ℝ) + 1) = 2 * ((l : ℕ) : ℝ) + 1 :=
    Real.mul_self_sqrt (by positivity)
  simp only [eval_mul, eval_C, cf, phiT, phi]
  generalize √(2 * ((l : ℕ) : ℝ) + 1) = q at h2 ⊢
  rw [← h2]
  field_simp

lemma ser_poly (T : ℝ) (c : Fin Kg → ℝ) :
    ∃ q : ℝ[X], (q.natDegree < Kg ∨ q = 0) ∧ ∀ t, ser T c t = q.eval (t / T) := by
  refine ⟨∑ l : Fin Kg, C (c l * (√T)⁻¹ * √(2 * (l : ℕ) + 1)) * Lp l, ?_, fun t => ?_⟩
  · rcases Kg with _ | K
    · right; simp
    · left
      refine Nat.lt_succ_of_le (natDegree_sum_le_of_forall_le _ _ fun l _ => ?_)
      exact (natDegree_C_mul_le _ _).trans (by rw [natDegree_Lp]; omega)
  · simp only [ser, phiT, phi, eval_finsetSum, eval_mul, eval_C]
    exact Finset.sum_congr rfl fun l _ => by ring

/-- `(I − P)g ⊥ V_K`. -/
lemma orth_ser {T : ℝ} (hT : 0 < T) {g : ℝ → ℝ} (hg : Continuous g) (c : Fin Kg → ℝ) :
    ∫ t in (0:ℝ)..T, (g t - ser T (cf (Kg := Kg) T g) t) * ser T c t = 0 := by
  obtain ⟨q, hq, he⟩ := ser_poly T c
  simp_rw [he, ← PT_ser hT]
  exact orth_T hT hg.continuousOn hq

/-- Every coefficient vector is the derivative of some `w`. -/
lemma Ac_surj {T : ℝ} (hT : 0 < T) (c : Fin Kg → ℝ) : Gam T *ᵥ (T • (G0 *ᵥ c)) = c := by
  have h := G0_Gam T (T • (G0 *ᵥ c))
  rw [smul_smul, inv_mul_cancel₀ hT.ne', one_smul] at h
  exact G0_inj h

/-- The projection of a path. -/
noncomputable def hatL (T : ℝ) (z : Path ι κ) (i : ι) : EB :=
  WithLp.toLp 2 (Sum.elim (cf T (z.v1 i)) (cf T (z.v2 i)))
noncomputable def hatR (T : ℝ) (z : Path ι κ) (j : κ) : EB :=
  WithLp.toLp 2 (Sum.elim (T • (G0 *ᵥ cf T (z.a j))) (cf T (z.ρ j)))

lemma hat_eq {T : ℝ} (hT : 0 < T) (z : Path ι κ) : cpath T (hatL (Kg := Kg) T z) (hatR T z) =
    ⟨fun j => ser T (cf (Kg := Kg) T (z.a j)), fun i => ser T (cf (Kg := Kg) T (z.v2 i)),
      fun i => ser T (cf (Kg := Kg) T (z.v1 i)), fun j => ser T (cf (Kg := Kg) T (z.ρ j))⟩ := by
  have h : ∀ j, Ac T (hatR (Kg := Kg) T z j) = cf T (z.a j) := fun j => Ac_surj hT _
  simp only [cpath, h]
  rfl

/-- A path with `C¹` components (everywhere), `d` being the derivatives. -/
structure Smooth (z d : Path ι κ) : Prop where
  a : ∀ j t, HasDerivAt (z.a j) (d.a j t) t
  v2 : ∀ i t, HasDerivAt (z.v2 i) (d.v2 i t) t
  v1 : ∀ i t, HasDerivAt (z.v1 i) (d.v1 i t) t
  ρ : ∀ j t, HasDerivAt (z.ρ j) (d.ρ j t) t
  ca : ∀ j, Continuous (d.a j)
  cv2 : ∀ i, Continuous (d.v2 i)
  cv1 : ∀ i, Continuous (d.v1 i)
  cρ : ∀ j, Continuous (d.ρ j)

lemma cont_of_deriv {f f' : ℝ → ℝ} (h : ∀ t, HasDerivAt f (f' t) t) : Continuous f :=
  continuous_iff_continuousAt.2 fun t => (h t).continuousAt

lemma Smooth.adm {z d : Path ι κ} (h : Smooth z d) {T : ℝ} (hT : 0 < T) : z.Adm T :=
  ⟨fun j => memLp_cont hT (cont_of_deriv (h.a j)).continuousOn,
   fun j => memLp_cont hT (cont_of_deriv (h.v2 j)).continuousOn,
   fun j => memLp_cont hT (cont_of_deriv (h.v1 j)).continuousOn,
   fun j => memLp_cont hT (cont_of_deriv (h.ρ j)).continuousOn⟩

/-- `‖w''‖² T² + ‖v₂'‖² + ‖v₁'‖² + ‖ρ'‖²`. -/
noncomputable def dsq (T : ℝ) (d : Path ι κ) : ℝ :=
  T ^ 2 * (∑ j, ∫ t in (0:ℝ)..T, d.a j t * d.a j t) + (∑ i, ∫ t in (0:ℝ)..T, d.v2 i t * d.v2 i t) +
    (∑ i, ∫ t in (0:ℝ)..T, d.v1 i t * d.v1 i t) + ∑ j, ∫ t in (0:ℝ)..T, d.ρ j t * d.ρ j t

/-- The squared approximation error `D`. -/
noncomputable def Dapp (Kg : ℕ) (T : ℝ) (d : Path ι κ) : ℝ := T ^ 2 * dsq T d / ((2 * Kg - 1) * (2 * Kg + 1))

/-- **The approximation error of the projection.** -/
theorem approx_path {T : ℝ} (hT : 0 < T) (hK : 1 ≤ Kg) {z d : Path ι κ} (h : Smooth z d) :
    ∫ t in (0:ℝ)..T, (z.sub (cpath T (hatL (Kg := Kg) T z) (hatR T z))).sq t ≤ Dapp Kg T d := by
  rw [hat_eq hT]
  set zh : Path ι κ := ⟨fun j => ser T (cf (Kg := Kg) T (z.a j)), fun i => ser T (cf (Kg := Kg) T (z.v2 i)),
      fun i => ser T (cf (Kg := Kg) T (z.v1 i)), fun j => ser T (cf (Kg := Kg) T (z.ρ j))⟩
  set δ := z.sub zh
  have rate : ∀ {τ : Type _} [Fintype τ] (g g' : τ → ℝ → ℝ), (∀ c t, HasDerivAt (g c) (g' c t) t) →
      (∀ c, Continuous (g' c)) → ∑ c, ∫ t in (0:ℝ)..T, (g c t - ser T (cf (Kg := Kg) T (g c)) t) ^ 2 ≤
        T ^ 2 * (∑ c, ∫ x in (0:ℝ)..T, g' c x * g' c x) / ((2 * Kg - 1) * (2 * Kg + 1)) := by
    intro τ _ g g' hd hc
    have := rate_coords Finset.univ hT (fun c _ x _ => hd c x) (fun c _ => (hc c).continuousOn) hK
    simp_rw [PT_ser hT] at this
    simpa only [pow_two] using this
  have ra := rate z.a d.a h.a h.ca
  have rρ := rate z.ρ d.ρ h.ρ h.cρ
  have rate' : ∀ (g g' : ι → ℝ → ℝ), (∀ c t, HasDerivAt (g c) (g' c t) t) →
      (∀ c, Continuous (g' c)) → ∑ c, ∫ t in (0:ℝ)..T, (g c t - ser T (cf (Kg := Kg) T (g c)) t) ^ 2 ≤
        T ^ 2 * (∑ c, ∫ x in (0:ℝ)..T, g' c x * g' c x) / ((2 * Kg - 1) * (2 * Kg + 1)) := by
    intro g g' hd hc
    have := rate_coords Finset.univ hT (fun c _ x _ => hd c x) (fun c _ => (hc c).continuousOn) hK
    simp_rw [PT_ser hT] at this
    simpa only [pow_two] using this
  have r2 := rate' z.v2 d.v2 h.v2 h.cv2
  have r1 := rate' z.v1 d.v1 h.v1 h.cv1
  have ca : ∀ j, Continuous (δ.a j) := fun j => (cont_of_deriv (h.a j)).sub (continuous_ser _ _)
  have c2 : ∀ i, Continuous (δ.v2 i) := fun j => (cont_of_deriv (h.v2 j)).sub (continuous_ser _ _)
  have c1 : ∀ i, Continuous (δ.v1 i) := fun j => (cont_of_deriv (h.v1 j)).sub (continuous_ser _ _)
  have cρ : ∀ j, Continuous (δ.ρ j) := fun j => (cont_of_deriv (h.ρ j)).sub (continuous_ser _ _)
  have cw : ∀ j, Continuous (δ.w j) := fun j =>
    continuous_primitive (fun a b => (ca j).intervalIntegrable a b) 0
  have isum : ∀ {τ : Type _} [Fintype τ] (f : τ → ℝ → ℝ), (∀ c, Continuous (f c)) →
      ∫ t in (0:ℝ)..T, ∑ c, f c t ^ 2 = ∑ c, ∫ t in (0:ℝ)..T, f c t ^ 2 := fun f hf =>
    intervalIntegral.integral_finsetSum (f := fun c t => f c t ^ 2) fun c _ => ((hf c).pow 2).intervalIntegrable _ _
  have isum' : ∀ (f : ι → ℝ → ℝ), (∀ c, Continuous (f c)) →
      ∫ t in (0:ℝ)..T, ∑ c, f c t ^ 2 = ∑ c, ∫ t in (0:ℝ)..T, f c t ^ 2 := fun f hf =>
    intervalIntegral.integral_finsetSum (f := fun c t => f c t ^ 2) fun c _ => ((hf c).pow 2).intervalIntegrable _ _
  have sw : Continuous fun t => ∑ j, δ.w j t ^ 2 := continuous_finsetSum _ fun j _ => (cw j).pow 2
  have s2 : Continuous fun t => ∑ j, δ.v2 j t ^ 2 := continuous_finsetSum _ fun j _ => (c2 j).pow 2
  have s1 : Continuous fun t => ∑ j, δ.v1 j t ^ 2 := continuous_finsetSum _ fun j _ => (c1 j).pow 2
  have sρ : Continuous fun t => ∑ j, δ.ρ j t ^ 2 := continuous_finsetSum _ fun j _ => (cρ j).pow 2
  have e : ∫ t in (0:ℝ)..T, δ.sq t = (∑ j, ∫ t in (0:ℝ)..T, δ.w j t ^ 2) + (∑ i, ∫ t in (0:ℝ)..T, δ.v2 i t ^ 2) +
      (∑ i, ∫ t in (0:ℝ)..T, δ.v1 i t ^ 2) + ∑ j, ∫ t in (0:ℝ)..T, δ.ρ j t ^ 2 := by
    rw [← isum _ cw, ← isum _ cρ, ← isum' _ c2, ← isum' _ c1]
    simp only [Path.sq]
    rw [int_add (f := fun t => ∑ j, δ.w j t ^ 2 + ∑ i, δ.v2 i t ^ 2 + ∑ i, δ.v1 i t ^ 2) ((sw.add s2).add s1) sρ,
      int_add (f := fun t => ∑ j, δ.w j t ^ 2 + ∑ i, δ.v2 i t ^ 2) (sw.add s2) s1, int_add sw s2]
  have hw : ∑ j, ∫ t in (0:ℝ)..T, δ.w j t ^ 2 ≤ T ^ 2 * ∑ j, ∫ t in (0:ℝ)..T, δ.a j t ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => prim_bound hT (ca j)
  have hw2 := hw.trans (mul_le_mul_of_nonneg_left ra (sq_nonneg T))
  rw [e]
  refine (add_le_add (add_le_add (add_le_add hw2 r2) r1) rρ).trans (le_of_eq ?_)
  simp only [Dapp, dsq]
  ring

/-- **`lem:galerkin` for a Galerkin saddle and a smooth gradient flow**: the squared `L²` distance and the terminal
bound. -/
theorem galerkin_rate_path {μ L s T : ℝ} (hμ : 0 < μ) (hL : 0 < L) (hs : 0 ≤ s) (hT : 0 < T) (hK : 1 ≤ Kg)
    {X : ι → κ → ℝ} (hX : ∀ (u : ι → ℝ) (x : κ → ℝ), bil X u x ^ 2 ≤ s ^ 2 * (∑ i, u i ^ 2) * ∑ j, x j ^ 2)
    {ψ : ℝ → ℝ} {r' : ℝ → ℝ} (ξ : ι → ℝ) (hψ : ML (iteratedDeriv 1 ψ) μ L) (hr : ML r' μ L)
    {gR : EB → EB} (hR : RPair T gR r') {yL : ι → EB} {yR : κ → EB}
    (h : Crit X (fun i => gL ψ T (ξ i)) gR yL yR) {z d : Path ι κ}
    (hz : Flow X (fun i v => iteratedDeriv 1 ψ v + ξ i) r' T z) (hd : Smooth z d) :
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
    rw [dAct_flow hT hz (aK.sub ah), hsub]
    exact crit_dAct hψ.cont hr.cont hT hR ξ h _ _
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
