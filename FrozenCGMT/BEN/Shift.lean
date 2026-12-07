/-
**BEN with a nonzero initial condition and constant sources: the `R`-rows are affine row inputs.**

For the ridge BEN action on `[0, T]` with initial value `w(0) = u₀` and linear sources `β_w w + β_ρ ρ`,
\[ A(y) = ∫₀ᵀ [λ(u₀ + w̃)²/2 − λρ²/2 + ρw̃' + β_w(u₀ + w̃) + β_ρρ] dt + (u₀ + w̃(T))²/2 − u₀²/2, \]
where the coordinates `y = (W, ρ)` hold the Legendre coefficients `W` of the whole path `w = u₀ + w̃` (`coef_shift`), so
that `X` still couples to `W` bilinearly, and `w̃ = ∫₀ᵗ w̃'` is the path of `ỹ = y − u₀ c_W` with `c_W = √T e_{W,0}`.
`action_shift`: `A(y) = f^R_ς(y) + κ₀(ς)`, where `f^R_ς(y) = ½⟪𝕄(y − u₀c_W), y − u₀c_W⟫ + ⟪b(ς), y⟫` is the row objective of
`(sideR …).affine` with row input `ς = (u₀, β_w, β_ρ)`. So the row gradients agree, the saddle points agree, and the
values differ by the row constants `κ₀`.

The teacher shift of `rem:ridge-noreg` (labels `y = Xw* + ε`, `u = w − w*`) is this problem with `u₀ = −w*_j`,
`β_w = λw*_j`, `β_ρ = λw*_j` (up to row constants, from `λ(u + w*)²/2` and `−λ(−ρ + w*)²/2`): `R`-row input `ς_j = w*_j`.
`ben_shift_popHyp` gives the population hypotheses for any law of `ς` with finite second moments, so `thm:ben-K`
(`popSol_exists`, `PopSol.first`, `PopSol.joint_order`) holds with sources and teacher shift (`ben_shift_exists`).
-/
import FrozenCGMT.BEN.Action
import FrozenCGMT.BEN.Instance
import FrozenCGMT.Frozen.AffineInput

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

/-! ### Linearity of the paths in the coefficients -/

lemma ser_add_s (T : ℝ) (c d : Fin Kg → ℝ) (t : ℝ) : ser T (c + d) t = ser T c t + ser T d t := by
  simp [ser, add_mul, Finset.sum_add_distrib]

lemma ser_smul_s (T : ℝ) (r : ℝ) (c : Fin Kg → ℝ) (t : ℝ) : ser T (r • c) t = r * ser T c t := by
  simp [ser, Finset.mul_sum, mul_assoc]

lemma wpath_add_s (T : ℝ) (c d : Fin Kg → ℝ) (t : ℝ) : wpath T (c + d) t = wpath T c t + wpath T d t := by
  simp only [wpath, ser_add_s]
  exact intervalIntegral.integral_add ((continuous_ser T c).intervalIntegrable _ _)
    ((continuous_ser T d).intervalIntegrable _ _)

lemma wpath_smul_s (T : ℝ) (r : ℝ) (c : Fin Kg → ℝ) (t : ℝ) : wpath T (r • c) t = r * wpath T c t := by
  simp only [wpath, ser_smul_s]; exact intervalIntegral.integral_const_mul _ _

/-- `a(y) = Γ W(y)`, the coefficients of `w̃'`. -/
noncomputable def aOf (T : ℝ) (y : EB) : Fin Kg → ℝ := Gam T *ᵥ Wc y

/-- The `ρ`-coefficients. -/
def rOf (y : EB) : Fin Kg → ℝ := fun l => y (Sum.inr l)

lemma aOf_add (T : ℝ) (y z : EB) : aOf T (y + z) = aOf T y + aOf T z := by
  rw [aOf, aOf, aOf, ← mulVec_add]; rfl
lemma aOf_smul (T : ℝ) (r : ℝ) (y : EB) : aOf T (r • y) = r • aOf T y := by
  rw [aOf, aOf, ← mulVec_smul]; rfl

/-- `y ↦ ∫₀ᵀ w̃`. -/
noncomputable def lwL {T : ℝ} (hT : 0 < T) : EB →ₗ[ℝ] ℝ where
  toFun y := ∫ t in (0:ℝ)..T, wpath T (aOf T y) t
  map_add' y z := by
    simp only [aOf_add, wpath_add_s]
    exact intervalIntegral.integral_add ((continuous_wpath hT _).intervalIntegrable _ _)
      ((continuous_wpath hT _).intervalIntegrable _ _)
  map_smul' r y := by
    simp only [aOf_smul, wpath_smul_s, RingHom.id_apply, smul_eq_mul]
    exact intervalIntegral.integral_const_mul _ _

/-- `y ↦ w̃(T)`. -/
noncomputable def leL (T : ℝ) : EB →ₗ[ℝ] ℝ where
  toFun y := wpath T (aOf T y) T
  map_add' y z := by simp only [aOf_add, wpath_add_s]
  map_smul' r y := by simp only [aOf_smul, wpath_smul_s, RingHom.id_apply, smul_eq_mul]

/-- `y ↦ ∫₀ᵀ ρ`. -/
noncomputable def lrL (T : ℝ) : EB →ₗ[ℝ] ℝ where
  toFun y := ∫ t in (0:ℝ)..T, ser T (rOf y) t
  map_add' y z := by
    have : rOf (y + z) = rOf y + rOf z := rfl
    simp only [this, ser_add_s]
    exact intervalIntegral.integral_add ((continuous_ser T _).intervalIntegrable _ _)
      ((continuous_ser T _).intervalIntegrable _ _)
  map_smul' r y := by
    have : rOf (r • y) = r • rOf y := rfl
    simp only [this, ser_smul_s, RingHom.id_apply, smul_eq_mul]
    exact intervalIntegral.integral_const_mul _ _

/-- The Riesz vector of a linear functional on `EB`. -/
noncomputable def riesz (l : EB →ₗ[ℝ] ℝ) : EB := (InnerProductSpace.toDual ℝ EB).symm (LinearMap.toContinuousLinearMap l)

lemma inner_riesz (l : EB →ₗ[ℝ] ℝ) (y : EB) : ⟪riesz l, y⟫ = l y := by
  rw [riesz, InnerProductSpace.toDual_symm_apply]; rfl

/-- `c_W = √T e_{W,0}`: the coefficients of the constant path `1`. -/
noncomputable def cW (T : ℝ) (h : 0 < Kg) : EB := EuclideanSpace.single (Sum.inl ⟨0, h⟩) (√T)

/-- `b(ς) = (λu₀ + β_w) d_I + u₀ d_E + β_ρ d_ρ`. -/
noncomputable def bShift {T : ℝ} (hT : 0 < T) (lam : ℝ) (ς : ℝ × ℝ × ℝ) : EB :=
  (lam * ς.1 + ς.2.1) • riesz (lwL (Kg := Kg) hT) + ς.1 • riesz (leL T) + ς.2.2 • riesz (lrL T)

lemma continuous_bShift {T : ℝ} (hT : 0 < T) (lam : ℝ) : Continuous (bShift (Kg := Kg) hT lam) := by
  unfold bShift; fun_prop

lemma continuous_aShift (T : ℝ) (h : 0 < Kg) : Continuous fun ς : ℝ × ℝ × ℝ => ς.1 • cW (Kg := Kg) T h := by
  fun_prop

/-- The shifted ridge BEN `R`-row action. -/
noncomputable def actShift (lam T u₀ βw βρ : ℝ) (yt : EB) : ℝ :=
  (∫ t in (0:ℝ)..T, (lam / 2 * ((u₀ + wpath T (aOf T yt) t) * (u₀ + wpath T (aOf T yt) t))
      - lam / 2 * (ser T (rOf yt) t * ser T (rOf yt) t) + ser T (rOf yt) t * ser T (aOf T yt) t
      + βw * (u₀ + wpath T (aOf T yt) t) + βρ * ser T (rOf yt) t)) +
    (u₀ + wpath T (aOf T yt) T) ^ 2 / 2 - u₀ ^ 2 / 2

/-- **The shifted action is the quadratic action plus linear terms**:
`A = ½⟪𝕄ỹ, ỹ⟫ + ⟪b(ς), ỹ⟫ + λTu₀²/2 + β_w u₀ T`. -/
theorem actShift_eq (lam : ℝ) {T : ℝ} (hT : 0 < T) (u₀ βw βρ : ℝ) (yt : EB) :
    actShift lam T u₀ βw βρ yt = 1 / 2 * ⟪Mop (Mbig lam T) yt, yt⟫ + ⟪bShift hT lam (u₀, βw, βρ), yt⟫ +
      (lam * T * u₀ ^ 2 / 2 + βw * u₀ * T) := by
  unfold actShift
  set a := aOf T yt
  set ρ := rOf yt
  have cw := continuous_wpath hT a
  have cρ := continuous_ser T ρ
  have ca := continuous_ser T a
  have hq : 1 / 2 * ⟪Mop (Mbig lam T) yt, yt⟫ = (∫ t in (0:ℝ)..T, (lam / 2 * (wpath T a t * wpath T a t)
      - lam / 2 * (ser T ρ t * ser T ρ t) + ser T ρ t * ser T a t)) + wpath T a T ^ 2 / 2 := fR_eq lam hT yt
  have ib : ⟪bShift hT lam (u₀, βw, βρ), yt⟫ = (lam * u₀ + βw) * (∫ t in (0:ℝ)..T, wpath T a t) +
      u₀ * wpath T a T + βρ * ∫ t in (0:ℝ)..T, ser T ρ t := by
    simp only [bShift, inner_add_left, real_inner_smul_left, inner_riesz]; rfl
  rw [ib, hq]
  have e : ∀ t, lam / 2 * ((u₀ + wpath T a t) * (u₀ + wpath T a t)) - lam / 2 * (ser T ρ t * ser T ρ t)
      + ser T ρ t * ser T a t + βw * (u₀ + wpath T a t) + βρ * ser T ρ t =
      (lam / 2 * (wpath T a t * wpath T a t) - lam / 2 * (ser T ρ t * ser T ρ t) + ser T ρ t * ser T a t) +
      ((lam * u₀ + βw) * wpath T a t + βρ * ser T ρ t + (lam / 2 * u₀ ^ 2 + βw * u₀)) := fun t => by ring
  have c1 : Continuous fun t => lam / 2 * (wpath T a t * wpath T a t) - lam / 2 * (ser T ρ t * ser T ρ t)
      + ser T ρ t * ser T a t := by fun_prop
  have c2 : Continuous fun t => (lam * u₀ + βw) * wpath T a t + βρ * ser T ρ t := by fun_prop
  simp_rw [e]
  rw [intervalIntegral.integral_add (f := fun t => lam / 2 * (wpath T a t * wpath T a t) -
      lam / 2 * (ser T ρ t * ser T ρ t) + ser T ρ t * ser T a t)
      (g := fun t => (lam * u₀ + βw) * wpath T a t + βρ * ser T ρ t + (lam / 2 * u₀ ^ 2 + βw * u₀))
      (c1.intervalIntegrable _ _) ((c2.add continuous_const).intervalIntegrable _ _),
    intervalIntegral.integral_add (f := fun t => (lam * u₀ + βw) * wpath T a t + βρ * ser T ρ t)
      (g := fun _ => lam / 2 * u₀ ^ 2 + βw * u₀) (c2.intervalIntegrable _ _) intervalIntegrable_const,
    intervalIntegral.integral_add (f := fun t => (lam * u₀ + βw) * wpath T a t) (g := fun t => βρ * ser T ρ t)
      ((continuous_const.mul cw).intervalIntegrable _ _) ((continuous_const.mul cρ).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const]
  ring

/-! ### The coefficients of the whole path -/

lemma phi_zero_eval (x : ℝ) : (phi 0).eval x = 1 := by
  rw [phi, eval_mul, eval_C, FrozenCGMT.Legendre.eval_Lp]
  simp [shiftedLegendre]

/-- `∫₀ᵀ φ^T_l = √T δ_{l0}`. -/
lemma int_phiT {T : ℝ} (hT : 0 < T) (l : ℕ) : ∫ t in (0:ℝ)..T, phiT T l t = if l = 0 then √T else 0 := by
  have e : ∀ t, phiT T l t = (fun s => (√T)⁻¹ * ((phi l).eval s * (phi 0).eval s)) (t / T) := fun t => by
    simp [phiT, phi_zero_eval]
  simp_rw [e]
  rw [cv hT (fun s => (√T)⁻¹ * ((phi l).eval s * (phi 0).eval s)), intervalIntegral.integral_const_mul,
    orthonormal]
  have hs := Real.sqrt_pos.2 hT
  split_ifs
  · field_simp; rw [Real.sq_sqrt hT.le]
  · simp

/-- **The coordinates `W` of `y` are the Legendre coefficients of the whole path `u₀ + w̃`**, where `w̃` is the path
of `ỹ = y − u₀c_W` (with `w̃(0) = 0`). -/
theorem coef_shift {T : ℝ} (hT : 0 < T) (h : 0 < Kg) (u₀ : ℝ) (y : EB) (l : Fin Kg) :
    y (Sum.inl l) = ∫ t in (0:ℝ)..T, (u₀ + wpath T (aOf T (y - u₀ • cW T h)) t) * phiT T l t := by
  have hW := W_eq hT (Wc (y - u₀ • cW T h)) l
  have e : ∀ t, (u₀ + wpath T (aOf T (y - u₀ • cW T h)) t) * phiT T l t =
      u₀ * phiT T l t + wpath T (Gam T *ᵥ Wc (y - u₀ • cW T h)) t * phiT T l t := fun t => by
    rw [aOf]; ring
  simp_rw [e]
  rw [intervalIntegral.integral_add (f := fun t => u₀ * phiT T l t)
    (g := fun t => wpath T (Gam T *ᵥ Wc (y - u₀ • cW T h)) t * phiT T l t)
    ((continuous_const.mul (continuous_phiT T l)).intervalIntegrable _ _)
    (((continuous_wpath hT _).mul (continuous_phiT T l)).intervalIntegrable _ _),
    ← hW, intervalIntegral.integral_const_mul, int_phiT hT]
  simp only [Wc, cW, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply]
  by_cases hl : (l : ℕ) = 0
  · have : l = ⟨0, h⟩ := Fin.ext hl
    subst this; simp
  · have : (Sum.inl l : Ib) ≠ Sum.inl ⟨0, h⟩ := fun h' => hl (by simpa using congrArg Fin.val (Sum.inl_injective h'))
    simp [hl, this]

lemma rOf_shift (h : 0 < Kg) (T u₀ : ℝ) (y : EB) : rOf (y - u₀ • cW T h) = rOf y := by
  funext l; simp [rOf, cW, PiLp.single_apply]

/-! ### The row side and `thm:ben-K` with shift and sources -/

variable {ψ : ℝ → ℝ} {A κ B₃ B₄ : ℝ} (H : PsiHyp ψ A κ B₃ B₄) {T lam : ℝ} (hT : 0 < T) (hlam : 0 < lam)
  (h : 0 < Kg)

/-- **The `R`-row side with initial value and sources**: row input `ς = (u₀, β_w, β_ρ)`. -/
noncomputable def sideRshift : RowSide (ℝ × ℝ × ℝ) Ib :=
  (sideR H hT hlam (Kg := Kg)).affine (fun _ => ()) (fun ς => ς.1 • cW T h) (bShift hT lam) continuous_const
    (continuous_aShift T h) (continuous_bShift hT lam)

/-- **The row objective is the shifted BEN action, up to a row constant**: with `ỹ = y − u₀c_W`,
`A(ỹ) = f^R_ς(y) + κ₀(ς)` where `κ₀ = λTu₀²/2 + β_wu₀T − u₀⟪b(ς), c_W⟫`. -/
theorem action_shift (ς : ℝ × ℝ × ℝ) (y : EB) :
    actShift lam T ς.1 ς.2.1 ς.2.2 (y - ς.1 • cW T h) =
      (sideRshift H hT hlam h).f ς y +
        (lam * T * ς.1 ^ 2 / 2 + ς.2.1 * ς.1 * T - ς.1 * ⟪bShift hT lam ς, cW T h⟫) := by
  rw [actShift_eq lam hT]
  show _ = (1 / 2 * ⟪QR lam T (y - ς.1 • cW T h), y - ς.1 • cW T h⟫ + ⟪bShift hT lam ς, y⟫) + _
  rw [inner_sub_right (x := bShift hT lam ς), real_inner_smul_right]
  ring

/-- **(A1)–(A3) and the population hypotheses with sources and initial values** (`prop:ben-bd` with sources and the
teacher shift): for any label law with `E ξ² < ∞` and any law of `ς = (u₀, β_w, β_ρ)` with `E‖ς‖² < ∞`. -/
theorem ben_shift_popHyp {ι κ' : Type*} [Fintype ι] [Fintype κ'] [DecidableEq ι] [DecidableEq κ']
    (Q : Est.Consts ι κ') (hμ : Q.μ = min lam (1 / A)) (h3 : c3L T B₃ (Kg := Kg) ≤ Q.c₃)
    (h4 : c4L T B₄ (Kg := Kg) ≤ Q.c₄) (hQ : RowData.QOk Q) (PL : Measure ℝ) [IsProbabilityMeasure PL]
    (h2 : Integrable (fun ξ : ℝ => ξ ^ 2) PL) (PR : Measure (ℝ × ℝ × ℝ)) [IsProbabilityMeasure PR]
    (hR2 : Integrable (fun ς : ℝ × ℝ × ℝ => ‖ς‖ ^ 2) PR) :
    PopHyp Q (sideL H hT hlam (Kg := Kg)) (sideRshift H hT hlam h) PL PR := by
  have P0 := popHyp H hT hlam Q hμ h3 h4 hQ PL h2
  have e : sideL H hT hlam (Kg := Kg) = (sideL H hT hlam).affine id (fun _ => 0) (fun _ => 0) continuous_id
      continuous_const continuous_const := by
    unfold RowSide.affine; simp
  -- a bound `‖ℓ ς‖ ≤ C‖ς‖` for continuous linear-in-`ς` maps
  have lin2 : ∀ (u : ℝ × ℝ × ℝ → EB), Continuous u → (∃ C, ∀ ς, ‖u ς‖ ≤ C * ‖ς‖) →
      Integrable (fun ς => ‖u ς‖ ^ 2) PR := fun u hu ⟨C, hC⟩ => by
    refine Integrable.mono' (hR2.const_mul (C ^ 2)) (hu.norm.pow 2).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ς => ?_)
    rw [norm_pow, norm_norm]
    have h0 := norm_nonneg (u ς)
    have := hC ς
    have hC0 : ‖u ς‖ ≤ |C| * ‖ς‖ := this.trans (mul_le_mul_of_nonneg_right (le_abs_self C) (norm_nonneg _))
    calc ‖u ς‖ ^ 2 ≤ (|C| * ‖ς‖) ^ 2 := pow_le_pow_left₀ h0 hC0 2
      _ = C ^ 2 * ‖ς‖ ^ 2 := by rw [mul_pow, sq_abs]
  have hn : ∀ ς : ℝ × ℝ × ℝ, |ς.1| ≤ ‖ς‖ ∧ |ς.2.1| ≤ ‖ς‖ ∧ |ς.2.2| ≤ ‖ς‖ := fun ς =>
    ⟨norm_fst_le ς, (norm_fst_le ς.2).trans (norm_snd_le ς), (norm_snd_le ς.2).trans (norm_snd_le ς)⟩
  rw [e]
  refine PopHyp.affine P0.regL P0.regR P0.hμL P0.hμR P0.hJ hQ _ _ _ _ _ _ _ _ _ _ _ _ PL PR ?_ ?_ ?_ ?_
  · simpa using P0.hgL
  · -- `g(−u₀c_W) = −u₀ 𝕄c_W`
    refine lin2 (fun ς => (sideR H hT hlam (Kg := Kg)).g () (-(ς.1 • cW T h)))
      ((sideR H hT hlam).hcont.comp (continuous_const.prodMk (continuous_aShift T h).neg)) ⟨‖QR (Kg := Kg) lam T‖ *
        ‖cW (Kg := Kg) T h‖, fun ς => ?_⟩
    show ‖QR lam T (-(ς.1 • cW T h))‖ ≤ _
    refine ((QR (Kg := Kg) lam T).le_opNorm _).trans ?_
    rw [norm_neg, norm_smul, Real.norm_eq_abs, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    rw [mul_comm]; exact mul_le_mul_of_nonneg_left (hn ς).1 (norm_nonneg (cW (Kg := Kg) T h))
  · simp
  · refine lin2 _ (continuous_bShift hT lam) ⟨(|lam| + 1) * ‖riesz (lwL (Kg := Kg) hT)‖ +
      ‖riesz (leL (Kg := Kg) T)‖ + ‖riesz (lrL (Kg := Kg) T)‖, fun ς => ?_⟩
    obtain ⟨h1, h2', h3'⟩ := hn ς
    have hς := norm_nonneg ς
    unfold bShift
    refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
    simp only [norm_smul, Real.norm_eq_abs]
    have k1 : |lam * ς.1 + ς.2.1| ≤ (|lam| + 1) * ‖ς‖ := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul]; nlinarith [abs_nonneg lam]
    have n1 := norm_nonneg (riesz (lwL (Kg := Kg) hT))
    have n2 := norm_nonneg (riesz (leL (Kg := Kg) T))
    have n3 := norm_nonneg (riesz (lrL (Kg := Kg) T))
    nlinarith [mul_le_mul_of_nonneg_right k1 n1, mul_le_mul_of_nonneg_right h1 n2,
      mul_le_mul_of_nonneg_right h3' n3]

/-- **`thm:ben-K` with sources and teacher shift (existence of the fixed point)**. With `ben_shift_popHyp`, also
`PopSol.first`, `PopSol.joint_order` and the other consequences of `PopHyp` apply to `sideRshift`. -/
theorem ben_shift_exists {ι κ' : Type*} [Fintype ι] [Fintype κ'] [DecidableEq ι] [DecidableEq κ']
    (Q : Est.Consts ι κ') (hμ : Q.μ = min lam (1 / A)) (h3 : c3L T B₃ (Kg := Kg) ≤ Q.c₃)
    (h4 : c4L T B₄ (Kg := Kg) ≤ Q.c₄) (hQ : RowData.QOk Q) (PL : Measure ℝ) [IsProbabilityMeasure PL]
    (h2 : Integrable (fun ξ : ℝ => ξ ^ 2) PL) (PR : Measure (ℝ × ℝ × ℝ)) [IsProbabilityMeasure PR]
    (hR2 : Integrable (fun ς : ℝ × ℝ × ℝ => ‖ς‖ ^ 2) PR) :
    Nonempty (PopSol Q (sideL H hT hlam (Kg := Kg)) (sideRshift H hT hlam h) PL PR) :=
  popSol_exists (ben_shift_popHyp H hT hlam h Q hμ h3 h4 hQ PL h2 PR hR2)

/-- **The `L`-row side with sources**: row input `(ξ, b)`, label `ξ` and the source coefficients `b ∈ ℝ^{2K}` of
`(v₁, v₂)`; objective `f^L(ξ; y) + ⟪b, y⟫`. -/
noncomputable def sideLsrc : RowSide (ℝ × EB) Ib :=
  (sideL H hT hlam (Kg := Kg)).affine Prod.fst (fun _ => 0) Prod.snd continuous_fst continuous_const continuous_snd

/-- **(A1)–(A3) and the population hypotheses with sources on both sides and initial values** (`prop:ben-bd`):
for any joint law of (label, `L`-source) with second moments, and any law of `ς = (u₀, β_w, β_ρ)` with second moments. -/
theorem ben_src_popHyp {ι κ' : Type*} [Fintype ι] [Fintype κ'] [DecidableEq ι] [DecidableEq κ']
    (Q : Est.Consts ι κ') (hμ : Q.μ = min lam (1 / A)) (h3 : c3L T B₃ (Kg := Kg) ≤ Q.c₃)
    (h4 : c4L T B₄ (Kg := Kg) ≤ Q.c₄) (hQ : RowData.QOk Q) (PL : Measure (ℝ × EB)) [IsProbabilityMeasure PL]
    (h2 : Integrable (fun x : ℝ × EB => x.1 ^ 2) PL) (hb2 : Integrable (fun x : ℝ × EB => ‖x.2‖ ^ 2) PL)
    (PR : Measure (ℝ × ℝ × ℝ)) [IsProbabilityMeasure PR]
    (hR2 : Integrable (fun ς : ℝ × ℝ × ℝ => ‖ς‖ ^ 2) PR) :
    PopHyp Q (sideLsrc H hT hlam) (sideRshift H hT hlam h) PL PR := by
  have P1 := ben_shift_popHyp H hT hlam h Q hμ h3 h4 hQ (PL.map Prod.fst)
    (by rw [integrable_map_measure (by fun_prop) (by fun_prop)]; exact h2) PR hR2
  have hg := (sideL H hT hlam (Kg := Kg)).integrable_src PL
    ((sideL H hT hlam (Kg := Kg)).integrable_fst PL P1.hgL) hb2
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

/-- **`thm:ben-K` with sources on both sides and the teacher shift (existence of the fixed point).** -/
theorem ben_src_exists {ι κ' : Type*} [Fintype ι] [Fintype κ'] [DecidableEq ι] [DecidableEq κ']
    (Q : Est.Consts ι κ') (hμ : Q.μ = min lam (1 / A)) (h3 : c3L T B₃ (Kg := Kg) ≤ Q.c₃)
    (h4 : c4L T B₄ (Kg := Kg) ≤ Q.c₄) (hQ : RowData.QOk Q) (PL : Measure (ℝ × EB)) [IsProbabilityMeasure PL]
    (h2 : Integrable (fun x : ℝ × EB => x.1 ^ 2) PL) (hb2 : Integrable (fun x : ℝ × EB => ‖x.2‖ ^ 2) PL)
    (PR : Measure (ℝ × ℝ × ℝ)) [IsProbabilityMeasure PR]
    (hR2 : Integrable (fun ς : ℝ × ℝ × ℝ => ‖ς‖ ^ 2) PR) :
    Nonempty (PopSol Q (sideLsrc H hT hlam) (sideRshift H hT hlam h) PL PR) :=
  popSol_exists (ben_src_popHyp H hT hlam h Q hμ h3 h4 hQ PL h2 hb2 PR hR2)

end FrozenCGMT.BENRow
