/-
**`thm:reg` with the teacher shift and with arbitrary linear sources: the `R`-rows are affine row inputs.**

A linear teacher `y = Xw* + ε` is removed by `u = w − w*` (`sec:convex`): the loss becomes `ℓ(Xu − ε)`, the regulariser
`r(· + w*_j)` and the initial value `u(0) = −w*`. The BEN functional of the shifted flow (with `½|u(T)|² − ½|u(0)|²`, so that
its value at the gradient flow is `0`) has, on the `R`-row `j` with `θ = w*_j`, the row action
\[ A_θ(y) = ∫₀ᵀ [r(u + θ) − r(−ρ + θ) + ρu'] dt + u(T)²/2 − θ²/2, \]
where `u = −θ + w̃`, the coordinates `W` of `y` are the Legendre coefficients of `u` (`coef_shift`), and `ρ` is the path of
the `ρ`-coordinates. `actTeach_eq`: **`A_θ(y) = f^R(y − θ(c_ρ − c_W))`**, the unshifted regularised row action at a shifted
point (`c_W`, `c_ρ` the coefficients of the constant path `1`). So the teacher shift is exactly the affine row input
`a(θ) = θ(c_ρ − c_W)`, with no extra term. Linear sources (any `b ∈ ℝ^{2K}`, i.e. any source paths projected on the
Galerkin space, time-dependent or not) add `⟪b, y⟫`.

`gReg_lip`: `∇f^R` is Lipschitz, so the moments hold for any law of `(w*_j, b_j)` with second moments, and
`reg_teach_popHyp`, `reg_teach_exists` give `prop:reg-bd` and `thm:reg` (fixed `K`) with teacher shift and sources;
`ben_src2_popHyp` does the same for ridge BEN with an initial value and arbitrary `R`-row sources.
-/
import FrozenCGMT.BEN.Shift

open MeasureTheory intervalIntegral RealInnerProductSpace Polynomial Matrix FrozenCGMT.Bridge

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000

namespace FrozenCGMT.BENRow

open FrozenCGMT.Legendre

variable {Kg : ℕ}

local notation "Ib" => Fin Kg ⊕ Fin Kg
local notation "EB" => EuclideanSpace ℝ (Fin Kg ⊕ Fin Kg)

/-- `c_ρ = √T e_{ρ,0}`: the `ρ`-coefficients of the constant path `1`. -/
noncomputable def cR (T : ℝ) (h : 0 < Kg) : EB := EuclideanSpace.single (Sum.inr ⟨0, h⟩) (√T)

lemma ser_e0 {T : ℝ} (hT : 0 < T) (h : 0 < Kg) (t : ℝ) :
    ser T (fun l : Fin Kg => if l = ⟨0, h⟩ then √T else 0) t = 1 := by
  rw [ser, Finset.sum_eq_single ⟨0, h⟩ (fun l _ hl => by simp [hl]) (by simp)]
  simp only [if_true, phiT, phi_zero_eval]
  have := Real.sqrt_pos.2 hT
  field_simp

lemma aOf_cR (T : ℝ) (h : 0 < Kg) (y : EB) (c : ℝ) : aOf T (y + c • cR T h) = aOf T y := by
  have : Wc (y + c • cR T h) = Wc y := by funext l; simp [Wc, cR, PiLp.single_apply]
  rw [aOf, aOf, this]

lemma rOf_cR (T : ℝ) (h : 0 < Kg) (y : EB) (c : ℝ) :
    rOf (y + c • cR T h) = rOf y + c • (fun l : Fin Kg => if l = ⟨0, h⟩ then √T else 0) := by
  funext l; simp [rOf, cR, PiLp.single_apply]

lemma rOf_cW (T : ℝ) (h : 0 < Kg) (y : EB) (c : ℝ) : rOf (y + c • cW T h) = rOf y := by
  funext l; simp [rOf, cW, PiLp.single_apply]

/-- The `R`-row action of the teacher-shifted problem with `θ = w*_j`: `u = −θ + w̃`, `w̃` the path of
`y + θc_W` (so `W(y)` are the coefficients of `u`, `coef_shift` with `u₀ = −θ`). -/
noncomputable def actTeach (r : ℝ → ℝ) (T : ℝ) (h : 0 < Kg) (θ : ℝ) (y : EB) : ℝ :=
  (∫ t in (0:ℝ)..T, (r (-θ + wpath T (aOf T (y + θ • cW T h)) t + θ) - r (-ser T (rOf y) t + θ)
      + ser T (rOf y) t * ser T (aOf T (y + θ • cW T h)) t)) +
    (-θ + wpath T (aOf T (y + θ • cW T h)) T) ^ 2 / 2 - θ ^ 2 / 2

/-- **The teacher shift is a pure shift of the row variable**: `A_θ(y) = f^R(y − θ(c_ρ − c_W))`. -/
theorem actTeach_eq {r : ℝ → ℝ} (hr : Continuous r) {T : ℝ} (hT : 0 < T) (h : 0 < Kg) (θ : ℝ) (y : EB) :
    actTeach r T h θ y = fReg r T (y - θ • (cR T h - cW T h)) := by
  unfold actTeach
  have ey : y - θ • (cR T h - cW T h) = (y + θ • cW T h) + (-θ) • cR T h := by
    rw [smul_sub, neg_smul]; abel
  set a := aOf T (y + θ • cW T h)
  set ρ := rOf y
  have ha : aOf T (y - θ • (cR T h - cW T h)) = a := by rw [ey, aOf_cR]
  have hρ : ∀ t, ser T (rOf (y - θ • (cR T h - cW T h))) t = ser T ρ t - θ := fun t => by
    rw [ey, rOf_cR, rOf_cW, ser_add_s, ser_smul_s, ser_e0 hT]; ring
  have hf : fReg r T (y - θ • (cR T h - cW T h)) =
      (∫ t in (0:ℝ)..T, (r (wpath T (aOf T (y - θ • (cR T h - cW T h))) t)
        - r (-ser T (rOf (y - θ • (cR T h - cW T h))) t)
        + ser T (rOf (y - θ • (cR T h - cW T h))) t * ser T (aOf T (y - θ • (cR T h - cW T h))) t)) +
      wpath T (aOf T (y - θ • (cR T h - cW T h))) T ^ 2 / 2 := fReg_eq hr hT _
  rw [ha] at hf
  simp only [hρ] at hf
  rw [hf]
  have cw := continuous_wpath hT a
  have cρ := continuous_ser T ρ
  have ca := continuous_ser T a
  have e : ∀ t, r (-θ + wpath T a t + θ) - r (-ser T ρ t + θ) + ser T ρ t * ser T a t =
      (r (wpath T a t) - r (-(ser T ρ t - θ)) + (ser T ρ t - θ) * ser T a t) + θ * ser T a t := fun t => by
    rw [show -θ + wpath T a t + θ = wpath T a t by ring, show -(ser T ρ t - θ) = -ser T ρ t + θ by ring]; ring
  simp_rw [e]
  have c1 : Continuous fun t => r (wpath T a t) - r (-(ser T ρ t - θ)) + (ser T ρ t - θ) * ser T a t := by
    have h1 : Continuous fun t => r (wpath T a t) := hr.comp cw
    have h2 : Continuous fun t => r (-(ser T ρ t - θ)) := hr.comp (cρ.sub continuous_const).neg
    exact (h1.sub h2).add ((cρ.sub continuous_const).mul ca)
  rw [intervalIntegral.integral_add (f := fun t => r (wpath T a t) - r (-(ser T ρ t - θ)) +
      (ser T ρ t - θ) * ser T a t) (g := fun t => θ * ser T a t) (c1.intervalIntegrable _ _)
      ((continuous_const.mul ca).intervalIntegrable _ _), intervalIntegral.integral_const_mul]
  have hw : (∫ t in (0:ℝ)..T, ser T a t) = wpath T a T := rfl
  rw [hw]; ring

/-! ### The row sides -/

section Sides

variable {r : ℝ → ℝ} {Ar Mr B₃ B₄ : ℝ} (Hr : PsiHyp r Ar Mr B₃ B₄) {T : ℝ} (hT : 0 < T) (h : 0 < Kg)

/-- `‖∇g^R‖ ≤ L_R` (from `r'' ≤ M_r`). -/
noncomputable def LReg (Mr T : ℝ) : ℝ :=
  T * (Mr * (∫ t in (0:ℝ)..1, ‖up (Psi (Kg := Kg) T) (Psi (Kg := Kg) T) t‖) +
    Mr * ∫ t in (0:ℝ)..1, ‖up (Phin (Kg := Kg) T) (Phin (Kg := Kg) T) t‖) + ‖Mop (Kg := Kg) (Mbig 0 T)‖

include Hr hT in
/-- **`∇f^R` is Lipschitz** for the regularised `R`-rows. -/
theorem gReg_lip (y z : EB) : ‖gReg r T y - gReg r T z‖ ≤ LReg (Kg := Kg) Mr T * ‖y - z‖ := by
  have hb : ∀ x ∈ (Set.univ : Set EB), ‖fderiv ℝ (gReg r T) x‖ ≤ LReg (Kg := Kg) Mr T := fun x _ => by
    rw [Hr.fderiv_gReg T]
    refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
    exact Hr.norm_P2_le T 1 (by norm_num) hT.le Hr.b2 (cPsi T) (cPhin T)
      (continuous_up (cPsi T) (cPsi T)) (continuous_up (cPhin T) (cPhin T)) x
  exact convex_univ.norm_image_sub_le_of_norm_fderiv_le
    (fun x _ => ((Hr.contDiff_gReg T).differentiable (by norm_num)) x) hb (Set.mem_univ z) (Set.mem_univ y)

include Hr hT in
lemma LReg_nonneg : 0 ≤ LReg (Kg := Kg) Mr T := by
  have := Hr.b2 0
  have hM : 0 ≤ Mr := (abs_nonneg _).trans this
  unfold LReg
  have i1 := intervalIntegral.integral_nonneg (μ := volume) zero_le_one
    (fun t _ => norm_nonneg (up (Psi (Kg := Kg) T) (Psi (Kg := Kg) T) t))
  have i2 := intervalIntegral.integral_nonneg (μ := volume) zero_le_one
    (fun t _ => norm_nonneg (up (Phin (Kg := Kg) T) (Phin (Kg := Kg) T) t))
  have := hT.le
  positivity

lemma continuous_aTeach : Continuous fun ς : ℝ × EB => ς.1 • (cR (Kg := Kg) T h - cW T h) := by fun_prop

/-- **The regularised `R`-row side with teacher shift and sources**: row input `ς = (w*_j, b_j)`, objective
`f^R(y − w*_j(c_ρ − c_W)) + ⟪b_j, y⟫`. -/
noncomputable def sideRregT {A : ℝ} (hA : 0 < A) : RowSide (ℝ × EB) Ib :=
  (sideRreg Hr T hA hT (Kg := Kg)).affine (fun _ => ()) (fun ς => ς.1 • (cR T h - cW T h)) Prod.snd
    continuous_const (continuous_aTeach h) continuous_snd

/-- (A1) for `sideRregT`. -/
theorem regRregT {A : ℝ} (hA : 0 < A) {c₃ c₄ : ℝ} (hR : RowReg (sideRreg Hr T hA hT (Kg := Kg)) c₃ c₄) :
    RowReg (sideRregT Hr hT h hA) c₃ c₄ :=
  RowReg.affine (Ξ' := ℝ × EB) hR (fun _ : ℝ × EB => ()) (fun ς : ℝ × EB => ς.1 • (cR T h - cW T h))
    (fun ς : ℝ × EB => ς.2) continuous_const (continuous_aTeach h) continuous_snd

/-- **The row objective is the teacher-shifted BEN action plus the source term.** -/
theorem action_teach {A : ℝ} (hA : 0 < A) (ς : ℝ × EB) (y : EB) :
    (sideRregT Hr hT h hA).f ς y = actTeach r T h ς.1 y + ⟪ς.2, y⟫ := by
  rw [actTeach_eq Hr.hc.continuous hT]; rfl

/-- **The ridge `R`-row side with initial value and arbitrary sources**: row input `(u₀, b)`, objective
`½⟪𝕄(y − u₀c_W), y − u₀c_W⟫ + u₀(λ∫w̃ + w̃(T)) + ⟪b, y⟫` (by `actShift_eq`, the ridge action with `w(0) = u₀` plus `⟪b, y⟫`,
up to a row constant). -/
noncomputable def sideRsrc {ψ : ℝ → ℝ} {A κ B₃' B₄' : ℝ} (H : PsiHyp ψ A κ B₃' B₄') {lam : ℝ} (hlam : 0 < lam) :
    RowSide (ℝ × EB) Ib :=
  (sideR H hT hlam (Kg := Kg)).affine (fun _ => ()) (fun ς => ς.1 • cW T h)
    (fun ς => ς.1 • (lam • riesz (lwL (Kg := Kg) hT) + riesz (leL (Kg := Kg) T)) + ς.2) continuous_const
    (by fun_prop) (by fun_prop)

/-- (A1) for `sideRsrc`. -/
theorem regRsrc {ψ : ℝ → ℝ} {A κ B₃' B₄' : ℝ} (H : PsiHyp ψ A κ B₃' B₄') {lam : ℝ} (hlam : 0 < lam) {c₃ c₄ : ℝ}
    (hR : RowReg (sideR H hT hlam (Kg := Kg)) c₃ c₄) : RowReg (sideRsrc hT h H hlam) c₃ c₄ :=
  RowReg.affine (Ξ' := ℝ × EB) hR (fun _ : ℝ × EB => ()) (fun ς : ℝ × EB => ς.1 • cW T h)
    (fun ς : ℝ × EB => ς.1 • (lam • riesz (lwL (Kg := Kg) hT) + riesz (leL (Kg := Kg) T)) + ς.2) continuous_const
    (by fun_prop) (by fun_prop)

theorem action_src {ψ : ℝ → ℝ} {A κ B₃' B₄' : ℝ} (H : PsiHyp ψ A κ B₃' B₄') {lam : ℝ} (hlam : 0 < lam)
    (ς : ℝ × EB) (y : EB) :
    actShift lam T ς.1 0 0 (y - ς.1 • cW T h) + ⟪ς.2, y⟫ = (sideRsrc hT h H hlam).f ς y +
      (lam * T * ς.1 ^ 2 / 2 - ς.1 * ⟪ς.1 • (lam • riesz (lwL (Kg := Kg) hT) + riesz (leL (Kg := Kg) T)), cW T h⟫) := by
  rw [actShift_eq lam hT]
  show _ = (1 / 2 * ⟪QR lam T (y - ς.1 • cW T h), y - ς.1 • cW T h⟫ +
    ⟪ς.1 • (lam • riesz (lwL (Kg := Kg) hT) + riesz (leL (Kg := Kg) T)) + ς.2, y⟫) + _
  have hb : bShift hT lam (ς.1, 0, 0) = ς.1 • (lam • riesz (lwL (Kg := Kg) hT) + riesz (leL (Kg := Kg) T)) := by
    simp only [bShift, add_zero, zero_smul, smul_add, smul_smul]; ring_nf
  rw [hb, inner_add_left, inner_sub_right (x := ς.1 • (lam • riesz (lwL (Kg := Kg) hT) + riesz (leL (Kg := Kg) T))),
    real_inner_smul_right (x := ς.1 • (lam • riesz (lwL (Kg := Kg) hT) + riesz (leL (Kg := Kg) T)))]
  ring

end Sides

/-! ### Population hypotheses -/

lemma integrable_sq_of_lin {Ω : Type*} [NormedAddCommGroup Ω] [MeasurableSpace Ω] [OpensMeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {u : Ω → EB} (hu : Continuous u) {c C : ℝ} (hc : 0 ≤ c) (hC : 0 ≤ C)
    (hb : ∀ x, ‖u x‖ ≤ c + C * ‖x‖) (h2 : Integrable (fun x => ‖x‖ ^ 2) P) :
    Integrable (fun x => ‖u x‖ ^ 2) P := by
  refine Integrable.mono' ((integrable_const (2 * c ^ 2)).add (h2.const_mul (2 * C ^ 2)))
    (hu.norm.pow 2).aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_)
  rw [norm_pow, norm_norm]
  have h0 := norm_nonneg (u x)
  have := hb x
  have hx := norm_nonneg x
  have : ‖u x‖ ^ 2 ≤ (c + C * ‖x‖) ^ 2 := pow_le_pow_left₀ h0 this 2
  show _ ≤ 2 * c ^ 2 + 2 * C ^ 2 * ‖x‖ ^ 2
  nlinarith [sq_nonneg (c - C * ‖x‖)]

section Pop

variable {ι κ' : Type*} [Fintype ι] [Fintype κ'] [DecidableEq ι] [DecidableEq κ']
  {r : ℝ → ℝ} {Ar Mr B₃ B₄ : ℝ} (Hr : PsiHyp r Ar Mr B₃ B₄) {T : ℝ} (hT : 0 < T) (h : 0 < Kg)
  {ψ : ℝ → ℝ} {A κ B₃' B₄' : ℝ} (H : PsiHyp ψ A κ B₃' B₄')

/-- **`prop:reg-bd` with the teacher shift and sources** (population hypotheses of `thm:reg` at fixed `K`): for any
label law with `E ξ² < ∞` and any law of `(w*_j, b_j)` with second moments. -/
theorem reg_teach_popHyp (Q : Est.Consts ι κ') (hμ : Q.μ = min (1 / Ar) (1 / A))
    (h3L : c3L T B₃' (Kg := Kg) ≤ Q.c₃) (h4L : c4L T B₄' (Kg := Kg) ≤ Q.c₄)
    (h3R : c3R (Kg := Kg) T B₃ ≤ Q.c₃) (h4R : c4R (Kg := Kg) T B₄ ≤ Q.c₄) (hQ : RowData.QOk Q)
    (PL : Measure ℝ) [IsProbabilityMeasure PL] (h2 : Integrable (fun ξ : ℝ => ξ ^ 2) PL)
    (PR : Measure (ℝ × EB)) [IsProbabilityMeasure PR] (hR2 : Integrable (fun ς : ℝ × EB => ‖ς‖ ^ 2) PR) :
    PopHyp Q (sideL H hT (one_div_pos.2 Hr.hA) (Kg := Kg)) (sideRregT Hr hT h H.hA) PL PR := by
  have P0 := popHypReg Hr T H hT Q hμ h3L h4L h3R h4R hQ PL h2
  have hL0 := LReg_nonneg (Kg := Kg) Hr hT
  have hg : Integrable (fun ς => ‖(sideRregT Hr hT h H.hA).g ς 0‖ ^ 2) PR := by
    refine integrable_sq_of_lin (sideRregT Hr hT h H.hA).continuous_gz
      (norm_nonneg (gReg (Kg := Kg) r T 0)) (C := LReg (Kg := Kg) Mr T * ‖cR (Kg := Kg) T h - cW T h‖ + 1)
      (by positivity) (fun ς => ?_) hR2
    show ‖gReg (Kg := Kg) r T (0 - ς.1 • (cR T h - cW T h)) + ς.2‖ ≤ _
    have l := gReg_lip Hr hT (0 - ς.1 • (cR T h - cW T h)) 0
    have n1 : ‖ς.1‖ ≤ ‖ς‖ := norm_fst_le ς
    have n2 : ‖ς.2‖ ≤ ‖ς‖ := norm_snd_le ς
    have l' : ‖(0 - ς.1 • (cR (Kg := Kg) T h - cW T h)) - 0‖ = ‖ς.1‖ * ‖cR (Kg := Kg) T h - cW T h‖ := by
      rw [sub_zero, zero_sub, norm_neg, norm_smul]
    rw [l'] at l
    have hc0 := norm_nonneg (cR (Kg := Kg) T h - cW T h)
    have e1 : ‖gReg (Kg := Kg) r T (0 - ς.1 • (cR T h - cW T h))‖ ≤ ‖gReg (Kg := Kg) r T 0‖ +
        LReg (Kg := Kg) Mr T * ‖cR (Kg := Kg) T h - cW T h‖ * ‖ς‖ := by
      have := norm_le_norm_sub_add (gReg (Kg := Kg) r T (0 - ς.1 • (cR T h - cW T h))) (gReg (Kg := Kg) r T 0)
      have : LReg (Kg := Kg) Mr T * (‖ς.1‖ * ‖cR (Kg := Kg) T h - cW T h‖) ≤
          LReg (Kg := Kg) Mr T * ‖cR (Kg := Kg) T h - cW T h‖ * ‖ς‖ := by
        rw [mul_comm ‖ς.1‖, ← mul_assoc]; exact mul_le_mul_of_nonneg_left n1 (by positivity)
      linarith
    calc _ ≤ ‖gReg (Kg := Kg) r T (0 - ς.1 • (cR T h - cW T h))‖ + ‖ς.2‖ := norm_add_le _ _
      _ ≤ _ := by nlinarith
  have rR : RowReg (sideRregT Hr hT h H.hA) Q.c₃ Q.c₄ := regRregT Hr hT h H.hA P0.regR
  exact ⟨P0.regL, rR, P0.hμL, P0.hμR, P0.hJ, inferInstance, inferInstance, P0.hgL, hg, hQ⟩

/-- **`thm:reg` at fixed `K` with the teacher shift and sources: existence of the fixed point.** With
`reg_teach_popHyp`, every consequence of `PopHyp` applies. -/
theorem reg_teach_exists (Q : Est.Consts ι κ') (hμ : Q.μ = min (1 / Ar) (1 / A))
    (h3L : c3L T B₃' (Kg := Kg) ≤ Q.c₃) (h4L : c4L T B₄' (Kg := Kg) ≤ Q.c₄)
    (h3R : c3R (Kg := Kg) T B₃ ≤ Q.c₃) (h4R : c4R (Kg := Kg) T B₄ ≤ Q.c₄) (hQ : RowData.QOk Q)
    (PL : Measure ℝ) [IsProbabilityMeasure PL] (h2 : Integrable (fun ξ : ℝ => ξ ^ 2) PL)
    (PR : Measure (ℝ × EB)) [IsProbabilityMeasure PR] (hR2 : Integrable (fun ς : ℝ × EB => ‖ς‖ ^ 2) PR) :
    Nonempty (PopSol Q (sideL H hT (one_div_pos.2 Hr.hA) (Kg := Kg)) (sideRregT Hr hT h H.hA) PL PR) :=
  popSol_exists (reg_teach_popHyp Hr hT h H Q hμ h3L h4L h3R h4R hQ PL h2 PR hR2)

/-- **`prop:ben-bd` with an initial value and arbitrary `R`-row sources** (population hypotheses of `thm:ben-K`): for
any label law with `E ξ² < ∞` and any law of `(u₀, b)` with second moments. -/
theorem ben_src2_popHyp {lam : ℝ} (hlam : 0 < lam) (Q : Est.Consts ι κ') (hμ : Q.μ = min lam (1 / A))
    (h3 : c3L T B₃' (Kg := Kg) ≤ Q.c₃) (h4 : c4L T B₄' (Kg := Kg) ≤ Q.c₄) (hQ : RowData.QOk Q)
    (PL : Measure ℝ) [IsProbabilityMeasure PL] (h2 : Integrable (fun ξ : ℝ => ξ ^ 2) PL)
    (PR : Measure (ℝ × EB)) [IsProbabilityMeasure PR] (hR2 : Integrable (fun ς : ℝ × EB => ‖ς‖ ^ 2) PR) :
    PopHyp Q (sideL H hT hlam (Kg := Kg)) (sideRsrc hT h H hlam) PL PR := by
  have P0 := popHyp H hT hlam Q hμ h3 h4 hQ PL h2
  set d : EB := lam • riesz (lwL (Kg := Kg) hT) + riesz (leL (Kg := Kg) T)
  have hg : Integrable (fun ς => ‖(sideRsrc hT h H hlam).g ς 0‖ ^ 2) PR := by
    refine integrable_sq_of_lin (sideRsrc hT h H hlam).continuous_gz le_rfl
      (C := ‖QR (Kg := Kg) lam T‖ * ‖cW (Kg := Kg) T h‖ + ‖d‖ + 1) (by positivity) (fun ς => ?_) hR2
    show ‖QR (Kg := Kg) lam T (0 - ς.1 • cW T h) + (ς.1 • d + ς.2)‖ ≤ _
    have n1 : ‖ς.1‖ ≤ ‖ς‖ := norm_fst_le ς
    have n2 : ‖ς.2‖ ≤ ‖ς‖ := norm_snd_le ς
    have e1 : ‖QR (Kg := Kg) lam T (0 - ς.1 • cW T h)‖ ≤ ‖QR (Kg := Kg) lam T‖ * ‖cW (Kg := Kg) T h‖ * ‖ς‖ := by
      refine ((QR (Kg := Kg) lam T).le_opNorm _).trans ?_
      rw [zero_sub, norm_neg, norm_smul, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      rw [mul_comm]; exact mul_le_mul_of_nonneg_left n1 (norm_nonneg _)
    have e2 : ‖ς.1 • d‖ ≤ ‖d‖ * ‖ς‖ := by
      rw [norm_smul, mul_comm]; exact mul_le_mul_of_nonneg_left n1 (norm_nonneg _)
    have e3 := norm_add_le (QR (Kg := Kg) lam T (0 - ς.1 • cW T h)) (ς.1 • d + ς.2)
    have e4 := norm_add_le (ς.1 • d) ς.2
    have := norm_nonneg ς
    nlinarith
  have rR : RowReg (sideRsrc hT h H hlam) Q.c₃ Q.c₄ := regRsrc hT h H hlam P0.regR
  exact ⟨P0.regL, rR, P0.hμL, P0.hμR, P0.hJ, inferInstance, inferInstance, P0.hgL, hg, hQ⟩

/-- **`thm:ben-K` with an initial value and arbitrary `R`-row sources: existence of the fixed point.** -/
theorem ben_src2_exists {lam : ℝ} (hlam : 0 < lam) (Q : Est.Consts ι κ') (hμ : Q.μ = min lam (1 / A))
    (h3 : c3L T B₃' (Kg := Kg) ≤ Q.c₃) (h4 : c4L T B₄' (Kg := Kg) ≤ Q.c₄) (hQ : RowData.QOk Q)
    (PL : Measure ℝ) [IsProbabilityMeasure PL] (h2 : Integrable (fun ξ : ℝ => ξ ^ 2) PL)
    (PR : Measure (ℝ × EB)) [IsProbabilityMeasure PR] (hR2 : Integrable (fun ς : ℝ × EB => ‖ς‖ ^ 2) PR) :
    Nonempty (PopSol Q (sideL H hT hlam (Kg := Kg)) (sideRsrc hT h H hlam) PL PR) :=
  popSol_exists (ben_src2_popHyp hT h H hlam Q hμ h3 h4 hQ PL h2 PR hR2)

/-- **`prop:reg-bd` with `L`-row sources and the teacher shift (with `R`-row sources) together**: for any joint law of
(label, `L`-source) with second moments and any law of `(w*_j, b_j)` with second moments. -/
theorem reg_teach_src_popHyp (Q : Est.Consts ι κ') (hμ : Q.μ = min (1 / Ar) (1 / A))
    (h3L : c3L T B₃' (Kg := Kg) ≤ Q.c₃) (h4L : c4L T B₄' (Kg := Kg) ≤ Q.c₄)
    (h3R : c3R (Kg := Kg) T B₃ ≤ Q.c₃) (h4R : c4R (Kg := Kg) T B₄ ≤ Q.c₄) (hQ : RowData.QOk Q)
    (PL : Measure (ℝ × EB)) [IsProbabilityMeasure PL] (h2 : Integrable (fun x : ℝ × EB => x.1 ^ 2) PL)
    (hb2 : Integrable (fun x : ℝ × EB => ‖x.2‖ ^ 2) PL)
    (PR : Measure (ℝ × EB)) [IsProbabilityMeasure PR] (hR2 : Integrable (fun ς : ℝ × EB => ‖ς‖ ^ 2) PR) :
    PopHyp Q (sideLsrc H hT (one_div_pos.2 Hr.hA)) (sideRregT Hr hT h H.hA) PL PR := by
  have P1 := reg_teach_popHyp Hr hT h H Q hμ h3L h4L h3R h4R hQ (PL.map Prod.fst)
    (by rw [integrable_map_measure (by fun_prop) (by fun_prop)]; exact h2) PR hR2
  have hg := (sideL H hT (one_div_pos.2 Hr.hA) (Kg := Kg)).integrable_src PL
    ((sideL H hT (one_div_pos.2 Hr.hA) (Kg := Kg)).integrable_fst PL P1.hgL) hb2
  unfold sideLsrc
  exact { regL := P1.regL.affine Prod.fst (fun _ => 0) Prod.snd continuous_fst continuous_const continuous_snd
          regR := P1.regR
          hμL := P1.hμL
          hμR := P1.hμR
          hJ := P1.hJ
          probL := inferInstance
          probR := inferInstance
          hgL := hg
          hgR := P1.hgR
          hQ := hQ }

/-- **`thm:reg` at fixed `K` with sources on both sides and the teacher shift: existence of the fixed point.** -/
theorem reg_teach_src_exists (Q : Est.Consts ι κ') (hμ : Q.μ = min (1 / Ar) (1 / A))
    (h3L : c3L T B₃' (Kg := Kg) ≤ Q.c₃) (h4L : c4L T B₄' (Kg := Kg) ≤ Q.c₄)
    (h3R : c3R (Kg := Kg) T B₃ ≤ Q.c₃) (h4R : c4R (Kg := Kg) T B₄ ≤ Q.c₄) (hQ : RowData.QOk Q)
    (PL : Measure (ℝ × EB)) [IsProbabilityMeasure PL] (h2 : Integrable (fun x : ℝ × EB => x.1 ^ 2) PL)
    (hb2 : Integrable (fun x : ℝ × EB => ‖x.2‖ ^ 2) PL)
    (PR : Measure (ℝ × EB)) [IsProbabilityMeasure PR] (hR2 : Integrable (fun ς : ℝ × EB => ‖ς‖ ^ 2) PR) :
    Nonempty (PopSol Q (sideLsrc H hT (one_div_pos.2 Hr.hA)) (sideRregT Hr hT h H.hA) PL PR) :=
  popSol_exists (reg_teach_src_popHyp Hr hT h H Q hμ h3L h4L h3R h4R hQ PL h2 hb2 PR hR2)

end Pop

end FrozenCGMT.BENRow
