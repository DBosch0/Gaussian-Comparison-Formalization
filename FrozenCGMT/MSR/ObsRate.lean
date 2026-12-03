/-
**`thm:obs`, `cor:obs-smooth` and tail bounds for the order parameters, for MSR actions** (`thm:nonconvex`, `thm:sgd`).

* `MProb.moments`: `E W_s^{4r}` is bounded for every `r`, with a constant independent of `n` (`Moments` has `r = 1`).
* **`PopProb.obs_msr`** (`thm:obs`): on the good row inputs, `|E ζ(x₁) − E ζ(x₀)| ≤ C (M₁ + √n M₂)`, with the `L⁴` norm of
  `‖∇ζ(x_s)‖` and the `L²` norm of `‖∇²ζ(x_s)‖`, as in the paper. The observable may depend on the row inputs, which are fixed.
* **`PopProb.obs_smooth_msr`** (`cor:obs-smooth`): if `‖∇ζ(x)‖ ≤ C_ζ n^{-1/2}(1 + ‖x‖/√n)^q` and
  `‖∇²ζ(x)‖ ≤ C_ζ n⁻¹(1 + ‖x‖/√n)^q`, then the transfer error is at most `K/√n`, `Var ζ(x₁) ≤ K'/n`, and `ζ(x₁)` is within
  `(K + t)/√n` of `E ζ(x₀)` up to probability `K'/t²`.
* **`PopProb.order_tail`**: each entry of `(Γ_L, Γ_R, χ_L, χ_R)` at `s = 1` is within `(K + t)/√n` of its target up to
  probability `K'/t²`, for fixed good row inputs. **`PopProb.order_joint`**: the same jointly over `X` and the row inputs
  (the bad inputs add `O(1/d²)`), so that all the order parameters are `O_P(n^{-1/2})`-close to their limits.

All constants depend on `n` through nothing: the numerical constants in `Q` are the same for all sizes. In `order_tail`,
`order_joint` and the rest, the bad row inputs have probability at most `errG d = O(1/d²)` (`goodS_prob`).
-/
import FrozenCGMT.MSR.Quenched
import FrozenCGMT.Mask.ObsGen

open Matrix Finset RealInnerProductSpace FrozenCGMT.Gauss MeasureTheory WithLp ProbabilityTheory

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000

namespace FrozenCGMT.MSR

open FrozenCGMT.Bridge
open FrozenCGMT.Est (fro Consts)

variable {ι κ K τ : Type*} [Fintype ι] [Fintype κ] [Fintype K] [Fintype τ]
  [DecidableEq ι] [DecidableEq κ] [DecidableEq K]

local notation "nR" => (Fintype.card ι : ℝ)
local notation "pR" => (Fintype.card κ : ℝ)
local notation "kR" => (Fintype.card K : ℝ)
local notation "θs" => Frozen.Core.thS
local notation "Sp" => EuclideanSpace ℝ ((ι ⊕ κ) × K)

/-! ### All the moments of `W` -/

/-- The constant of the bound on `E W^{4r}`. -/
noncomputable def momR (A G c₀ α k : ℝ) (m r : ℕ) : ℝ :=
  2 ^ r * (2 ^ (2 * (qe m * r)) * (A ^ (2 * (qe m * r)) +
      (2 * k) ^ (2 * (qe m * r)) * (2 * 16 ^ (qe m * r) * gm (qe m * r) * (α ^ (qe m * r) + 1))) +
    2 ^ (8 * r) * ((1 + c₀) ^ (8 * r) + Real.sqrt G ^ (8 * r) * ((1 + (1 + α⁻¹) * k) ^ (4 * r) * gm (4 * r))))

lemma momR_mono {A A' G c₀ α k : ℝ} {m r : ℕ} (h0 : 0 ≤ A) (h : A ≤ A') :
    momR A G c₀ α k m r ≤ momR A' G c₀ α k m r := by
  unfold momR; gcongr

lemma gψ_moments (Q : Consts ι κ) {r : ℕ} (hr : 0 < r) :
    Integrable (fun g => Real.sqrt (gψ (ι := ι) (κ := κ) (K := K) g / nR) ^ (8 * r))
      (gaussPi (NC ι κ K + 1)) ∧
    ∫ g, Real.sqrt (gψ (ι := ι) (κ := κ) (K := K) g / nR) ^ (8 * r) ∂(gaussPi (NC ι κ K + 1)) ≤
      (1 + (1 + Q.α⁻¹) * kR) ^ (4 * r) * gm (4 * r) := by
  have hn := nR_pos Q
  have hp := pR_pos Q
  have hα := Q.hα
  set d := Fintype.card (Option ((ι ⊕ κ) × K))
  set f : Fin d → Fin (NC ι κ K + 1) := fun l => eC.symm (Sum.inr ((Fintype.equivFin _).symm l))
  obtain ⟨h1, h2⟩ := chi_moment f (q := 4 * r) (by omega)
  have e : ∀ g : Fin (NC ι κ K + 1) → ℝ, Real.sqrt (gψ (ι := ι) (κ := κ) (K := K) g / nR) ^ (8 * r) =
      (nR ^ (4 * r))⁻¹ * enrm (fun j => g (f j)) ^ (2 * (4 * r)) := fun g => by
    have hg : gψ (ι := ι) (κ := κ) (K := K) g = enrm (fun j => g (f j)) ^ 2 := by
      rw [enrm_sq]
      exact (Equiv.sum_comp (Fintype.equivFin (Option ((ι ⊕ κ) × K))).symm
        fun l => g (eC.symm (Sum.inr l)) ^ 2).symm
    have h0 : 0 ≤ gψ (ι := ι) (κ := κ) (K := K) g / nR :=
      div_nonneg (sum_nonneg fun l _ => sq_nonneg _) hn.le
    rw [show 8 * r = 2 * (4 * r) by ring, pow_mul, Real.sq_sqrt h0, hg, div_pow, pow_mul (enrm _)]
    ring
  simp_rw [e]
  refine ⟨h1.const_mul _, ?_⟩
  rw [integral_const_mul]
  have hd : (d : ℝ) ≤ nR * (1 + (1 + Q.α⁻¹) * kR) := by
    have e1 : (d : ℝ) = (nR + pR) * kR + 1 := by
      simp [d, Fintype.card_option, Fintype.card_prod, Fintype.card_sum]
    have e2 : pR = Q.α⁻¹ * nR := by rw [Q.hnp]; field_simp
    rw [e1, e2]
    nlinarith [Q.hn]
  have hgm := gm_nonneg (4 * r)
  calc (nR ^ (4 * r))⁻¹ * _ ≤ (nR ^ (4 * r))⁻¹ * ((d:ℝ) ^ (4 * r) * gm (4 * r)) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ ≤ (nR ^ (4 * r))⁻¹ * ((nR * (1 + (1 + Q.α⁻¹) * kR)) ^ (4 * r) * gm (4 * r)) := by gcongr
    _ = _ := by rw [mul_pow]; field_simp

/-- **`E W_s^{4r} ≤ M_r`, with `M_r` independent of `n`.** -/
theorem MProb.moments (P : MProb ι κ K τ) (Q : Consts ι κ) {c₀ : ℝ} (hc₀ : 0 ≤ c₀)
    (h0 : ‖P.base.gf 0‖ ≤ c₀ * Real.sqrt nR) {r : ℕ} (hr : 0 < r) {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) :
    ∫ g, Mask.Wt P.core (θs s g) ^ (4 * r) ∂(gaussPi (NC ι κ K + 1)) ≤
      momR P.Ac (Mask.G0C P.coords) c₀ Q.α kR P.S.YL.m r := by
  set q := qe P.S.YL.m * r with hq
  have hq0 : 0 < q := Nat.mul_pos (by unfold qe; omega) hr
  obtain ⟨i1, m1⟩ := MProb.hX_moment (K := K) Q hq0
  obtain ⟨i2, m2⟩ := gψ_moments (K := K) Q hr
  have hA : 0 ≤ P.Ac := zero_le_one.trans P.one_le_Ac
  have hW0 : ∀ θ, 0 ≤ Mask.Wt P.core θ := fun θ => by
    unfold Mask.Wt; have := P.core.κb_nonneg θ; positivity
  have hpt : ∀ g, Mask.Wt P.core (θs s g) ^ (4 * r) ≤ 2 ^ r * (
      2 ^ (2 * q) * (P.Ac ^ (2 * q) + (2 * kR) ^ (2 * q) * hX g ^ (2 * q)) +
      2 ^ (8 * r) * ((1 + c₀) ^ (8 * r) +
        Real.sqrt (Mask.G0C P.coords) ^ (8 * r) * Real.sqrt (gψ g / nR) ^ (8 * r))) := fun g => by
    have hh := hX_nonneg (K := K) g
    set B := P.Ac + 2 * kR * hX g with hB
    set Y := 1 + c₀ + Real.sqrt (Mask.G0C P.coords) * Real.sqrt (gψ g / nR) with hY
    have hB0 : 0 ≤ B := by positivity
    have hY0 : 0 ≤ Y := by positivity
    calc Mask.Wt P.core (θs s g) ^ (4 * r) = (Mask.Wt P.core (θs s g) ^ 4) ^ r := pow_mul _ _ _
      _ ≤ (B ^ (2 * qe P.S.YL.m) + 1 * Y ^ 8) ^ r := by
          rw [one_mul]
          exact pow_le_pow_left₀ (pow_nonneg (hW0 _) 4) (P.Wt_le Q hc₀ h0 hs g) r
      _ ≤ 2 ^ r * ((B ^ (2 * qe P.S.YL.m)) ^ r + 1 ^ r * (Y ^ 8) ^ r) :=
          add_pow_le' (by positivity) zero_le_one (by positivity) r
      _ = 2 ^ r * (B ^ (2 * q) + Y ^ (8 * r)) := by
          rw [one_pow, one_mul, ← pow_mul, ← pow_mul, hq, mul_assoc]
      _ ≤ _ := by
          have e1 := add_pow_le' hA (show 0 ≤ 2 * kR by positivity) hh (2 * q)
          have e2 := add_pow_le' (show 0 ≤ 1 + c₀ by positivity) (Real.sqrt_nonneg (Mask.G0C P.coords))
            (Real.sqrt_nonneg (gψ (K := K) g / nR)) (8 * r)
          exact mul_le_mul_of_nonneg_left (add_le_add e1 e2) (by positivity)
  have j1 := ((integrable_const (P.Ac ^ (2 * q))).add (i1.const_mul ((2 * kR) ^ (2 * q)))).const_mul (2 ^ (2 * q))
  have j2 := ((integrable_const ((1 + c₀) ^ (8 * r))).add
    (i2.const_mul (Real.sqrt (Mask.G0C P.coords) ^ (8 * r)))).const_mul (2 ^ (8 * r))
  have hW := (Mask.pg_Wt_s P.core s (4 * r)).integrable
    (Mask.continuous_Wt_s P.core s (4 * r)).aestronglyMeasurable
  refine (integral_mono hW ((j1.add j2).const_mul (2 ^ r)) hpt).trans ?_
  have e1 : ∫ g, 2 ^ r * (2 ^ (2 * q) * (P.Ac ^ (2 * q) + (2 * kR) ^ (2 * q) * hX g ^ (2 * q)) +
      2 ^ (8 * r) * ((1 + c₀) ^ (8 * r) +
        Real.sqrt (Mask.G0C P.coords) ^ (8 * r) * Real.sqrt (gψ g / nR) ^ (8 * r)))
      ∂(gaussPi (NC ι κ K + 1)) =
      2 ^ r * (2 ^ (2 * q) * (P.Ac ^ (2 * q) + (2 * kR) ^ (2 * q) *
        ∫ g, hX g ^ (2 * q) ∂(gaussPi (NC ι κ K + 1))) +
      2 ^ (8 * r) * ((1 + c₀) ^ (8 * r) + Real.sqrt (Mask.G0C P.coords) ^ (8 * r) *
        ∫ g, Real.sqrt (gψ g / nR) ^ (8 * r) ∂(gaussPi (NC ι κ K + 1)))) := by
    rw [integral_const_mul]
    congr 1
    refine (integral_add j1 j2).trans ?_
    simp only [Pi.add_apply]
    rw [integral_const_mul, integral_const_mul,
      integral_add (integrable_const _) (i1.const_mul _), integral_add (integrable_const _) (i2.const_mul _),
      integral_const_mul, integral_const_mul]
    simp
  refine (le_of_eq e1).trans ?_
  unfold momR
  rw [← hq]
  have k1 := mul_le_mul_of_nonneg_left m1 (show (0:ℝ) ≤ (2 * kR) ^ (2 * q) by positivity)
  have k2 := mul_le_mul_of_nonneg_left m2 (show 0 ≤ Real.sqrt (Mask.G0C P.coords) ^ (8 * r) by positivity)
  gcongr

/-! ### The theorems on the good row inputs -/

variable {ΞL ΞR : Type*} [TopologicalSpace ΞL] [MeasurableSpace ΞL] [OpensMeasurableSpace ΞL]
  [SecondCountableTopology ΞL] [TopologicalSpace ΞR] [MeasurableSpace ΞR] [OpensMeasurableSpace ΞR]
  [SecondCountableTopology ΞR]

namespace PopProb

variable {S : Cols K} (P : PopProb S τ ΞL ΞR) (V : KP S)

/-- The bound on `E W^{4r}` on the good row inputs. -/
noncomputable def MoR (d : ℝ) (r : ℕ) : ℝ := momR (P.A0 V) (P.G0 V) (P.c0 d) P.α (Fintype.card K) S.YL.m r

/-- The constant `K` of the mean of the order parameters: `‖β(s)‖ + n^{-1/2} ≤ E_b n^{-1/2}`. -/
noncomputable def Ebd (Q : Consts ι κ) (d : ℝ) : ℝ := (1 + d) * Real.exp (P.Ko V Q d)

/-- The constant of `thm:obs`. -/
noncomputable def KObs (Q : Consts ι κ) (d : ℝ) : ℝ :=
  Mask.cObsC Q K (Real.sqrt (Real.sqrt (P.Mo V d))) (Cvar Q K (P.Vb V Q d) * P.Ebd V Q d)
    (Real.sqrt (Real.sqrt (Mask.cΔ4 Q K ((4 * Q.α + P.G0 V) * Q.φ₁ ^ 2) (P.MoR V d 2) (P.Ebd V Q d))))

/-- The constant of the variance bound. -/
noncomputable def KVar (Q : Consts ι κ) (d : ℝ) : ℝ := (4 * Q.α + P.G0 V) * Real.sqrt (P.Mo V d)

/-- **The constants do not depend on `n`.** -/
lemma KObs_congr {ι' κ' : Type*} [Fintype ι'] [Fintype κ'] [DecidableEq ι'] [DecidableEq κ'] {Q : Consts ι κ}
    {Q' : Consts ι' κ'} (h : SameScalars Q Q') (d : ℝ) :
    P.KObs V Q d = P.KObs V Q' d ∧ P.KVar V Q d = P.KVar V Q' d ∧ P.Ebd V Q d = P.Ebd V Q' d := by
  have e1 : cO1 Q.base K = cO1 Q'.base K := by
    have a : Q.base.α = Q'.base.α := h.hα
    have c : Q.base.c₃ = Q'.base.c₃ := h.hc₃
    simp only [cO1, a, c, Consts.base_μ]
  have e2 : cO2 Q.base K = cO2 Q'.base K := by
    have a : Q.base.α = Q'.base.α := h.hα
    have c : Q.base.c₃ = Q'.base.c₃ := h.hc₃
    simp only [cO2, a, c, Consts.base_μ, Consts.β]
  have e3 : P.Ebd V Q d = P.Ebd V Q' d := by simp only [Ebd, P.Ko_congr V h]
  refine ⟨?_, by simp only [KVar, h.hα], e3⟩
  simp only [KObs, Mask.cObsC, Mask.cΔ4, e1, e2, e3, P.Vb_congr V h, Cvar_congr h, h.hα, h.hφ₁]

section Good

variable {V} {Q : Consts ι κ} {ξ : ι → ΞL} {ς : κ → ΞR} {d : ℝ}

lemma G0C_inst (hα : Q.α = P.α) : Mask.G0C (P.inst V ξ ς).coords = P.G0 V := by
  have hr : (Fintype.card ι : ℝ) / (Fintype.card κ : ℝ) = P.α := by rw [← hα]; exact np_ratio Q
  show fro V.QR + (Fintype.card ι : ℝ) / (Fintype.card κ : ℝ) * fro V.QL = _
  rw [hr]; rfl

/-- All the moments of `W` on the good row inputs. -/
theorem moments_good (hα : Q.α = P.α) (hd : 0 ≤ d) (G : P.GoodS V Q d (ξ, ς)) {r : ℕ} (hr : 0 < r) {s : ℝ}
    (hs : s ∈ Set.Icc (0:ℝ) 1) : ∫ g, Mask.Wt (P.inst V ξ ς).core (θs s g) ^ (4 * r)
      ∂(gaussPi (NC ι κ K + 1)) ≤ P.MoR V d r := by
  have hn' : (Fintype.card ι : ℝ) / (Fintype.card κ : ℝ) = P.α := by rw [← hα]; exact np_ratio Q
  have hs1 : Q.s⁻¹ ≤ 1 := inv_le_one_of_one_le₀ Q.s_one
  have hδd : d * Q.s⁻¹ ≤ d := mul_le_of_le_one_right hd hs1
  have hf0 := P.gf0_le V hα ξ ς (G.1.h0.trans hδd) (G.2.h0.trans hδd)
  have hAc : (P.inst V ξ ς).Ac ≤ P.A0 V := by
    have h := (P.inst V ξ ς).norm_S0_le
    rw [hn'] at h
    have h' : ‖(clm (P.inst V ξ ς).S0m : EuclideanSpace ℝ ((ι ⊕ κ) × K) →L[ℝ] _)‖ ≤
      ‖(mclm V.χR : EuclideanSpace ℝ K →L[ℝ] EuclideanSpace ℝ K)‖ +
      P.α * ‖(mclm V.χL : EuclideanSpace ℝ K →L[ℝ] EuclideanSpace ℝ K)‖ := h
    exact add_le_add_right h' _
  refine ((P.inst V ξ ς).moments Q (Real.sqrt_nonneg _) hf0 hr hs).trans ?_
  rw [P.G0C_inst hα, hα]
  exact momR_mono (zero_le_one.trans (P.inst V ξ ς).one_le_Ac) hAc

/-- The fourth moment on the good row inputs. -/
theorem moment4_good (hα : Q.α = P.α) (hd : 0 ≤ d) (G : P.GoodS V Q d (ξ, ς)) {s : ℝ}
    (hs : s ∈ Set.Icc (0:ℝ) 1) : ∫ g, Mask.Wt (P.inst V ξ ς).core (θs s g) ^ 4
      ∂(gaussPi (NC ι κ K + 1)) ≤ P.Mo V d := by
  have hn' : (Fintype.card ι : ℝ) / (Fintype.card κ : ℝ) = P.α := by rw [← hα]; exact np_ratio Q
  have hs1 : Q.s⁻¹ ≤ 1 := inv_le_one_of_one_le₀ Q.s_one
  have hδd : d * Q.s⁻¹ ≤ d := mul_le_of_le_one_right hd hs1
  have hf0 := P.gf0_le V hα ξ ς (G.1.h0.trans hδd) (G.2.h0.trans hδd)
  have hAc : (P.inst V ξ ς).Ac ≤ P.A0 V := by
    have h := (P.inst V ξ ς).norm_S0_le
    rw [hn'] at h
    have h' : ‖(clm (P.inst V ξ ς).S0m : EuclideanSpace ℝ ((ι ⊕ κ) × K) →L[ℝ] _)‖ ≤
      ‖(mclm V.χR : EuclideanSpace ℝ K →L[ℝ] EuclideanSpace ℝ K)‖ +
      P.α * ‖(mclm V.χL : EuclideanSpace ℝ K →L[ℝ] EuclideanSpace ℝ K)‖ := h
    exact add_le_add_right h' _
  refine ((P.inst V ξ ς).moment Q (Real.sqrt_nonneg _) hf0 hs).trans ?_
  rw [P.G0C_inst hα, hα]
  exact MProb.momC_mono (zero_le_one.trans (P.inst V ξ ς).one_le_Ac) hAc

lemma Vb_inst (hα : Q.α = P.α) : (Mask.KΦC (P.inst V ξ ς).coords Q + Mask.KΨC (P.inst V ξ ς).coords Q) * P.Mo V d =
    P.Vb V Q d := by
  unfold Mask.KΦC Mask.KΨC Vb
  rw [P.G0C_inst hα]

lemma beta_good (H : P.QHyps Q) (hA : S.A.Nonempty) (hV : P.Φ V = V) (hd : 0 ≤ d)
    (G : P.GoodS V Q d (ξ, ς)) {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) :
    ‖Mask.βC (P.inst V ξ ς).coords s‖ + Q.s⁻¹ ≤ P.Ebd V Q d * Q.s⁻¹ := by
  have h := P.order V H.hα H.h3 H.h4 H.hQ hA hV hd G.1 G.2 s hs
  unfold Ebd
  linarith

/-- **`thm:obs` for MSR actions**: `|E ζ(x₁) − E ζ(x₀)| ≤ C (M₁ + √n M₂)` on the good row inputs. The observable may
depend on them. -/
theorem obs_msr (H : P.QHyps Q) (hA : S.A.Nonempty) (hV : P.Φ V = V) (hd : 0 ≤ d)
    (G : P.GoodS V Q d (ξ, ς)) (o : Frozen.Obs Sp) {M₁ M₂ : ℝ} (hM1 : 0 ≤ M₁) (hM2 : 0 ≤ M₂)
    (h1 : ∀ s ∈ Set.Ioo (0:ℝ) 1, ∫ g, ‖o.gΦ ((P.inst V ξ ς).core.X (θs s g))‖ ^ 4
      ∂(gaussPi (NC ι κ K + 1)) ≤ M₁ ^ 4)
    (h2 : ∀ s ∈ Set.Ioo (0:ℝ) 1, ∫ g, ‖fderiv ℝ o.gΦ ((P.inst V ξ ς).core.X (θs s g))‖ ^ 2
      ∂(gaussPi (NC ι κ K + 1)) ≤ M₂ ^ 2) :
    |∫ g, o.Φ ((P.inst V ξ ς).core.X (θs 1 g)) ∂(gaussPi (NC ι κ K + 1)) -
      ∫ g, o.Φ ((P.inst V ξ ς).core.X (θs 0 g)) ∂(gaussPi (NC ι κ K + 1))| ≤
      P.KObs V Q d * (M₁ + Q.s * M₂) := by
  have h := Mask.obsC_general ((P.inst V ξ ς).bhyps H.h3 H.h4 H.hQ) (P.inst V ξ ς).g4
    (fun s hs => P.moment4_good H.hα hd G (Set.Ioo_subset_Icc_self hs))
    (fun s hs => P.moments_good H.hα hd G (r := 2) (by norm_num) (Set.Ioo_subset_Icc_self hs))
    (fun s hs => P.beta_good H hA hV hd G (Set.Ioo_subset_Icc_self hs)) o hM1 hM2 h1 h2
  have hK : Mask.KΦC (P.inst V ξ ς).coords Q = (4 * Q.α + P.G0 V) * Q.φ₁ ^ 2 := by
    unfold Mask.KΦC; rw [P.G0C_inst H.hα]
  rw [P.Vb_inst H.hα, hK] at h
  exact h

/-- **The variance of an observable for MSR actions.** -/
theorem obs_var_msr (H : P.QHyps Q) (hd : 0 ≤ d) (G : P.GoodS V Q d (ξ, ς)) (o : Frozen.Obs Sp) {M₁ s : ℝ}
    (hs : s ∈ Set.Icc (0:ℝ) 1) (hM1 : 0 ≤ M₁)
    (h1 : ∫ g, ‖o.gΦ ((P.inst V ξ ς).core.X (θs s g))‖ ^ 4 ∂(gaussPi (NC ι κ K + 1)) ≤ M₁ ^ 4) :
    ∫ g, o.Φ ((P.inst V ξ ς).core.X (θs s g)) ^ 2 ∂(gaussPi (NC ι κ K + 1)) -
      (∫ g, o.Φ ((P.inst V ξ ς).core.X (θs s g)) ∂(gaussPi (NC ι κ K + 1))) ^ 2 ≤ P.KVar V Q d * M₁ ^ 2 := by
  have h := Mask.obsC_var_general ((P.inst V ξ ς).bhyps H.h3 H.h4 H.hQ) hs (P.moment4_good H.hα hd G hs) o hM1 h1
  rw [P.G0C_inst H.hα] at h
  refine h.trans (le_of_eq ?_)
  unfold KVar; ring

/-- A power of `1 + ‖x‖/√n` in `L⁴`. -/
lemma growth_L4 (H : P.QHyps Q) (hd : 0 ≤ d) (G : P.GoodS V Q d (ξ, ς)) (q : ℕ) {F : Sp → ℝ}
    {c : ℝ} (hc : 0 ≤ c) (hF0 : ∀ z, 0 ≤ F z) (hb : ∀ z, F z ≤ c * (1 + ‖z‖ / Q.s) ^ q)
    {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) :
    ∫ g, F ((P.inst V ξ ς).core.X (θs s g)) ^ 4 ∂(gaussPi (NC ι κ K + 1)) ≤
      (c * Real.sqrt (Real.sqrt (P.MoR V d (q + 1)))) ^ 4 := by
  set m := (P.inst V ξ ς).core with hm
  have hB := (P.inst V ξ ς).bhyps H.h3 H.h4 H.hQ
  have hW := P.moments_good H.hα hd G (Nat.succ_pos q) hs
  have hR : 0 ≤ P.MoR V d (q + 1) := by
    refine le_trans (integral_nonneg fun g => ?_) hW
    exact pow_nonneg (zero_le_one.trans (Mask.one_le_Wt hB _)) _
  have e : (c * Real.sqrt (Real.sqrt (P.MoR V d (q + 1)))) ^ 4 = c ^ 4 * P.MoR V d (q + 1) := by
    have e4 : ∀ x : ℝ, x ^ 4 = (x ^ 2) ^ 2 := fun x => by ring
    rw [mul_pow, e4 (Real.sqrt _), Real.sq_sqrt (Real.sqrt_nonneg _), Real.sq_sqrt hR]
  rw [e]
  have hi := (Mask.pg_Wt_s m s (4 * (q + 1))).integrable
    (Mask.continuous_Wt_s m s (4 * (q + 1))).aestronglyMeasurable
  refine (integral_mono_of_nonneg (Filter.Eventually.of_forall fun g => pow_nonneg (hF0 _) 4)
    (hi.const_mul (c ^ 4)) (Filter.Eventually.of_forall fun g => ?_)).trans ?_
  · show F (m.X (θs s g)) ^ 4 ≤ c ^ 4 * Mask.Wt m (θs s g) ^ (4 * (q + 1))
    have hW1 := Mask.one_le_Wt hB (θs s g)
    have hk : 1 ≤ m.κb (θs s g) ^ 5 := one_le_pow₀ (hB.hκ _)
    have hZ0 : 0 ≤ 1 + ‖m.X (θs s g)‖ / Q.s := by
      have := Q.s_pos; positivity
    have hZ : 1 + ‖m.X (θs s g)‖ / Q.s ≤ Mask.Wt m (θs s g) := le_mul_of_one_le_left hZ0 hk
    calc F (m.X (θs s g)) ^ 4 ≤ (c * (1 + ‖m.X (θs s g)‖ / Q.s) ^ q) ^ 4 := pow_le_pow_left₀ (hF0 _) (hb _) 4
      _ ≤ (c * Mask.Wt m (θs s g) ^ q) ^ 4 := by gcongr
      _ = c ^ 4 * Mask.Wt m (θs s g) ^ (q * 4) := by rw [mul_pow, ← pow_mul]
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hW1 (by omega)) (by positivity)
  · rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left hW (by positivity)

/-- **`cor:obs-smooth` for MSR actions**, on the good row inputs: the transfer of the mean at rate `n^{-1/2}`, the variance
at rate `1/n`, and the fluctuations. The observable may depend on the row inputs. -/
theorem obs_smooth_msr (H : P.QHyps Q) (hA : S.A.Nonempty) (hV : P.Φ V = V) (hd : 0 ≤ d)
    (G : P.GoodS V Q d (ξ, ς)) (o : Frozen.Obs Sp) {Cζ : ℝ} (hC : 0 ≤ Cζ) (q : ℕ)
    (h1 : ∀ z, ‖o.gΦ z‖ ≤ Cζ / Q.s * (1 + ‖z‖ / Q.s) ^ q)
    (h2 : ∀ z, ‖fderiv ℝ o.gΦ z‖ ≤ Cζ / nR * (1 + ‖z‖ / Q.s) ^ q) :
    let R := Cζ * Real.sqrt (Real.sqrt (P.MoR V d (q + 1)))
    |∫ g, o.Φ ((P.inst V ξ ς).core.X (θs 1 g)) ∂(gaussPi (NC ι κ K + 1)) -
      ∫ g, o.Φ ((P.inst V ξ ς).core.X (θs 0 g)) ∂(gaussPi (NC ι κ K + 1))| ≤ P.KObs V Q d * (2 * R) / Q.s ∧
    (∀ s ∈ Set.Icc (0:ℝ) 1, ∫ g, o.Φ ((P.inst V ξ ς).core.X (θs s g)) ^ 2 ∂(gaussPi (NC ι κ K + 1)) -
      (∫ g, o.Φ ((P.inst V ξ ς).core.X (θs s g)) ∂(gaussPi (NC ι κ K + 1))) ^ 2 ≤ P.KVar V Q d * R ^ 2 / nR) ∧
    ∀ t : ℝ, 0 < t → gaussPi (NC ι κ K + 1) {g | (P.KObs V Q d * (2 * R) + t) / Q.s ≤
      |o.Φ ((P.inst V ξ ς).core.X (θs 1 g)) -
        ∫ g, o.Φ ((P.inst V ξ ς).core.X (θs 0 g)) ∂(gaussPi (NC ι κ K + 1))|} ≤
      ENNReal.ofReal (P.KVar V Q d * R ^ 2 / t ^ 2) := by
  intro R
  have hs0 := Q.s_pos
  have hn := nR_pos Q
  have hR : 0 ≤ R := mul_nonneg hC (Real.sqrt_nonneg _)
  have m1 : ∀ s ∈ Set.Icc (0:ℝ) 1, ∫ g, ‖o.gΦ ((P.inst V ξ ς).core.X (θs s g))‖ ^ 4
      ∂(gaussPi (NC ι κ K + 1)) ≤ (R / Q.s) ^ 4 := fun s hs => by
    refine (P.growth_L4 H hd G q (F := fun z => ‖o.gΦ z‖) (div_nonneg hC hs0.le)
      (fun z => norm_nonneg _) h1 hs).trans (le_of_eq ?_)
    simp only [R]; ring
  have m2 : ∀ s ∈ Set.Icc (0:ℝ) 1, ∫ g, ‖fderiv ℝ o.gΦ ((P.inst V ξ ς).core.X (θs s g))‖ ^ 4
      ∂(gaussPi (NC ι κ K + 1)) ≤ (R / nR) ^ 4 := fun s hs => by
    refine (P.growth_L4 H hd G q (F := fun z => ‖fderiv ℝ o.gΦ z‖)
      (div_nonneg hC hn.le)
      (fun z => norm_nonneg _) h2 hs).trans (le_of_eq ?_)
    simp only [R]; ring
  have m2' : ∀ s ∈ Set.Icc (0:ℝ) 1, ∫ g, ‖fderiv ℝ o.gΦ ((P.inst V ξ ς).core.X (θs s g))‖ ^ 2
      ∂(gaussPi (NC ι κ K + 1)) ≤ (R / nR) ^ 2 := fun s hs => by
    have ch : Continuous fun g => ‖fderiv ℝ o.gΦ ((P.inst V ξ ς).core.X (θs s g))‖ :=
      ((o.hgΦ.continuous_fderiv one_ne_zero).comp
        ((P.inst V ξ ς).core.contDiff_X.continuous.comp (Frozen.Core.continuous_th _ _))).norm
    have ph := (P.inst V ξ ς).core.pg_comp_X (Real.sqrt s) (Real.sqrt (1 - s)) o.p2
    have h := cs_pg (ch.pow 2) (ph.pow 2) (continuous_const (y := (1:ℝ))) (polyGrowth_const 1)
      (fun g => sq_nonneg _) (fun g => zero_le_one) (sq_nonneg (R / nR)) zero_le_one
      (by
        refine le_trans (le_of_eq (integral_congr_ae (Filter.Eventually.of_forall fun g => ?_)))
          ((m2 s hs).trans (le_of_eq (by ring)))
        exact (pow_mul _ 2 2).symm) (by simp)
    simpa using h
  have a1 := P.obs_msr H hA hV hd G o (div_nonneg hR hs0.le) (div_nonneg hR hn.le)
    (fun s hs => m1 s (Set.Ioo_subset_Icc_self hs)) (fun s hs => m2' s (Set.Ioo_subset_Icc_self hs))
  have a1' : |∫ g, o.Φ ((P.inst V ξ ς).core.X (θs 1 g)) ∂(gaussPi (NC ι κ K + 1)) -
      ∫ g, o.Φ ((P.inst V ξ ς).core.X (θs 0 g)) ∂(gaussPi (NC ι κ K + 1))| ≤
      P.KObs V Q d * (2 * R) / Q.s := by
    refine a1.trans (le_of_eq ?_)
    rw [← Q.s_sq]; field_simp; ring
  have a2 : ∀ s ∈ Set.Icc (0:ℝ) 1, ∫ g, o.Φ ((P.inst V ξ ς).core.X (θs s g)) ^ 2
      ∂(gaussPi (NC ι κ K + 1)) - (∫ g, o.Φ ((P.inst V ξ ς).core.X (θs s g))
      ∂(gaussPi (NC ι κ K + 1))) ^ 2 ≤ P.KVar V Q d * R ^ 2 / nR := fun s hs => by
    refine (P.obs_var_msr H hd G o hs (div_nonneg hR hs0.le) (m1 s hs)).trans (le_of_eq ?_)
    rw [div_pow, Q.s_sq]; ring
  refine ⟨a1', a2, fun t ht => ?_⟩
  refine cheb_step (memLp_of_pg ((P.inst V ξ ς).core.contDiff_FΦ o _ _).continuous
    ((P.inst V ξ ς).core.pg_FΦ o _ _)) hs0 ht a1' ?_
  rw [Q.s_sq]
  exact a2 1 (by simp)

/-- **Tail bound for the order parameters**, on the good row inputs. -/
theorem order_tail (H : P.QHyps Q) (hA : S.A.Nonempty) (hV : P.Φ V = V) (hd : 0 ≤ d)
    (G : P.GoodS V Q d (ξ, ς)) (i : Fin 4 × K × K) {t : ℝ} (ht : 0 < t) :
    gaussPi (NC ι κ K + 1) {g | (P.Ebd V Q d + t) / Q.s ≤
      |Mask.entC (P.inst V ξ ς).core S.A i (θs 1 g) - Mask.tgtC (P.inst V ξ ς).coords i|} ≤
      ENNReal.ofReal (P.Vb V Q d / t ^ 2) := by
  have h1 : (1:ℝ) ∈ Set.Icc (0:ℝ) 1 := by simp
  have hs0 := Q.s_pos
  have hc := (Mask.continuous_entC (m := (P.inst V ξ ς).core) (A := S.A) i).comp
    (Frozen.Core.continuous_th (N := NC ι κ K) (Real.sqrt 1) (Real.sqrt (1 - 1)))
  have hp := (Mask.pgP_entC (m := (P.inst V ξ ς).core) (A := S.A) i).comp
    (Frozen.Core.norm_th_le (N := NC ι κ K) (Real.sqrt 1) (Real.sqrt (1 - 1)))
  refine cheb_step (Y := fun g => Mask.entC (P.inst V ξ ς).core S.A i (θs 1 g))
    (memLp_of_pg hc hp) hs0 ht ?_ ?_
  · have h := P.beta_good H hA hV hd G h1
    have h' : |Mask.βC (P.inst V ξ ς).coords 1 i| ≤ ‖Mask.βC (P.inst V ξ ς).coords 1‖ := by
      rw [← Real.norm_eq_abs]; exact norm_le_pi_norm _ i
    have h0 : 0 ≤ Q.s⁻¹ := inv_nonneg.2 hs0.le
    rw [div_eq_mul_inv]
    exact h'.trans (by linarith)
  · have h := Mask.varC_ent ((P.inst V ξ ς).bhyps H.h3 H.h4 H.hQ) (P.inst V ξ ς).g4 h1
      (P.moment4_good H.hα hd G h1) i
    rw [P.Vb_inst H.hα] at h
    rw [Q.s_sq]
    exact h

end Good

/-! ### Joint continuity of the responses, and the joint bound -/

/-- **`H⁻¹` at `s = 1` is jointly continuous in the row inputs and the Gaussian variables.** -/
theorem continuous_HiX : Continuous fun q : ((ι → ΞL) × (κ → ΞR)) × (Fin (NC ι κ K + 1) → ℝ) =>
    (P.inst V q.1.1 q.1.2).core.HiX (θs 1 q.2) := by
  rcases isEmpty_or_nonempty ((ι → ΞL) × (κ → ΞR)) with h | ⟨⟨w⟩⟩
  · exact continuous_of_const fun x => (h.false x.1).elim
  set m₀ := (P.inst V w.1 w.2).core with hm₀
  have hX := P.continuous_X V (ι := ι) (κ := κ)
  have e : ∀ q : ((ι → ΞL) × (κ → ΞR)) × (Fin (NC ι κ K + 1) → ℝ),
      (P.inst V q.1.1 q.1.2).core.Hop (θs 1 q.2) ((P.inst V q.1.1 q.1.2).core.X (θs 1 q.2)) =
      (∑ c, q.2 c • m₀.M c) + ∑ r : ι ⊕ κ, embL r ∘L (fderiv ℝ ((P.inst V q.1.1 q.1.2).rw r).gr
        ((S.side r).Pr (rowL r ((P.inst V q.1.1 q.1.2).core.X (θs 1 q.2)))) ∘L rowL r) := fun q => by
    have e1 : (θs 1 q.2 : Frozen.Par (NC ι κ K)) = (1, 0, q.2) := by
      simp [Frozen.Core.thS, Frozen.Core.th]
    have hp : (S.glay ι κ).Pr ((P.inst V q.1.1 q.1.2).core.X (θs 1 q.2)) =
        (P.inst V q.1.1 q.1.2).core.X (θs 1 q.2) := (P.inst V q.1.1 q.1.2).cdata.X_dual _
    ext1 v
    rw [Frozen.Data.Hop_apply]
    have e2 : fderiv ℝ (P.inst V q.1.1 q.1.2).core.gf ((P.inst V q.1.1 q.1.2).core.X (θs 1 q.2)) v =
        ∑ r : ι ⊕ κ, embL r (fderiv ℝ ((P.inst V q.1.1 q.1.2).rw r).gr
        ((S.side r).Pr (rowL r ((P.inst V q.1.1 q.1.2).core.X (θs 1 q.2)))) (rowL r v)) := by
      rw [← sum_embL_rowL (fderiv ℝ (P.inst V q.1.1 q.1.2).core.gf
        ((P.inst V q.1.1 q.1.2).core.X (θs 1 q.2)) v)]
      refine sum_congr rfl fun r _ => ?_
      have h1 := (P.inst V q.1.1 q.1.2).base.rowL_D1 r ((P.inst V q.1.1 q.1.2).core.X (θs 1 q.2)) v
      rw [← S.rowL_Pr, hp]
      exact congrArg _ h1
    rw [e2]
    simp only [e1, one_mul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_smul, add_zero,
      _root_.add_apply, _root_.sum_apply, _root_.smul_apply, ContinuousLinearMap.comp_apply]
    rfl
  have hH : Continuous fun q : ((ι → ΞL) × (κ → ΞR)) × (Fin (NC ι κ K + 1) → ℝ) =>
      (P.inst V q.1.1 q.1.2).core.Hop (θs 1 q.2) ((P.inst V q.1.1 q.1.2).core.X (θs 1 q.2)) := by
    simp_rw [e]
    refine (continuous_finsetSum _ fun c _ =>
      ((continuous_apply c).comp continuous_snd).smul continuous_const).add
      (continuous_finsetSum _ fun r _ => continuous_const.clm_comp (Continuous.clm_comp ?_ continuous_const))
    have hr := (rowL (K := K) r).continuous.comp hX
    rcases r with i | j
    · exact Continuous.comp (g := fun p : ΞL × EuclideanSpace ℝ K => fderiv ℝ (P.FL.R p.1).gr (S.YL.Pr p.2))
        (f := fun q : ((ι → ΞL) × (κ → ΞR)) × (Fin (NC ι κ K + 1) → ℝ) =>
          (q.1.1 i, rowL (Sum.inl i) ((P.inst V q.1.1 q.1.2).core.X (θs 1 q.2)))) P.FL.cont_d
        (((continuous_apply i).comp (continuous_fst.comp continuous_fst)).prodMk hr)
    · exact Continuous.comp (g := fun p : ΞR × EuclideanSpace ℝ K => fderiv ℝ (P.FR.R p.1).gr (S.YR.Pr p.2))
        (f := fun q : ((ι → ΞL) × (κ → ΞR)) × (Fin (NC ι κ K + 1) → ℝ) =>
          (q.1.2 j, rowL (Sum.inr j) ((P.inst V q.1.1 q.1.2).core.X (θs 1 q.2)))) P.FR.cont_d
        (((continuous_apply j).comp (continuous_snd.comp continuous_fst)).prodMk hr)
  exact continuous_inv_of hH fun q => (P.inst V q.1.1 q.1.2).core.HopX_invertible _

/-- The order parameters are jointly continuous in the row inputs and the Gaussian variables. -/
theorem continuous_order (i : Fin 4 × K × K) :
    Continuous fun q : ((ι → ΞL) × (κ → ΞR)) × (Fin (NC ι κ K + 1) → ℝ) =>
      Mask.entC (P.inst V q.1.1 q.1.2).core S.A i (θs 1 q.2) := by
  have hx : Continuous fun q : ((ι → ΞL) × (κ → ΞR)) × (Fin (NC ι κ K + 1) → ℝ) =>
      Mask.xcp (P.inst V q.1.1 q.1.2).core S.A (θs 1 q.2) :=
    continuous_const.matrix_mulVec ((PiLp.continuous_ofLp 2 _).comp (P.continuous_X V))
  have hG : Continuous fun q : ((ι → ΞL) × (κ → ΞR)) × (Fin (NC ι κ K + 1) → ℝ) =>
      Mask.Gcp (P.inst V q.1.1 q.1.2).core S.A (θs 1 q.2) :=
    (continuous_const.matrix_mul (continuous_mat.comp (P.continuous_HiX V))).matrix_mul continuous_const
  obtain ⟨j, a, b⟩ := i
  have ev : ∀ {f : ((ι → ΞL) × (κ → ΞR)) × (Fin (NC ι κ K + 1) → ℝ) → Matrix K K ℝ}, Continuous f →
      Continuous fun q => f q a b := fun hf => hf.matrix_elem a b
  fin_cases j
  · exact ev (Mask.continuous_ΓL.comp hx)
  · exact ev (Mask.continuous_ΓR.comp hx)
  · exact ev (Mask.continuous_χL.comp hG)
  · exact ev (Mask.continuous_χR.comp hG)

/-- **The order parameters jointly over `X` and the row inputs**: every entry of `(Γ_L, Γ_R, χ_L, χ_R)` is within
`(E_b + t)/√n` of its target, up to probability `errG d + V_b/t²`, where `errG d = O(1/d²)`. -/
theorem order_joint [Nonempty ι] [Nonempty κ] {Q : Consts ι κ} (H : P.QHyps Q) (hA : S.A.Nonempty) (hV : P.Φ V = V)
    (mL : MemLp (g0sq P.FL) 2 P.PL) (mR : MemLp (g0sq P.FR) 2 P.PR) {d : ℝ} (hd : 0 < d)
    (i : Fin 4 × K × K) {t : ℝ} (ht : 0 < t) :
    P.PJ ι κ {q | (P.Ebd V Q d + t) / Q.s ≤ |Mask.entC (P.inst V q.1.1 q.1.2).core S.A i (θs 1 q.2) -
      ![V.QL i.2.1 i.2.2, V.QR i.2.1 i.2.2, V.χL i.2.1 i.2.2, V.χR i.2.1 i.2.2] i.1|} ≤
      P.errG V d + ENNReal.ofReal (P.Vb V Q d / t ^ 2) := by
  have := P.pL
  have := P.pR
  have hm : MeasurableSet {q : ((ι → ΞL) × (κ → ΞR)) × (Fin (NC ι κ K + 1) → ℝ) |
      (P.Ebd V Q d + t) / Q.s ≤ |Mask.entC (P.inst V q.1.1 q.1.2).core S.A i (θs 1 q.2) -
      ![V.QL i.2.1 i.2.2, V.QR i.2.1 i.2.2, V.χL i.2.1 i.2.2, V.χR i.2.1 i.2.2] i.1|} :=
    measurableSet_le measurable_const (((P.continuous_order V i).sub continuous_const).abs).measurable
  refine (prod_le_of_sections _ (gaussPi (NC ι κ K + 1)) hm {w | P.GoodS V Q d w}
    (ε := ENNReal.ofReal (P.Vb V Q d / t ^ 2)) fun w hw => ?_).trans ?_
  · exact P.order_tail H hA hV hd.le (ξ := w.1) (ς := w.2) hw i ht
  · exact add_le_add (P.goodS_prob V Q H.hα mL mR hd) le_rfl

end PopProb

end FrozenCGMT.MSR
