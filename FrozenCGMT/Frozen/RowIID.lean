/-
**Random row inputs: the row-level law of large numbers** (the passage from row averages to the row law in
`def:fp`, `thm:main`, `cor:rowlaw`).

The row inputs `ξ_i` (`L`-rows) and `ς_j` (`R`-rows) enter through `RowSide` families: `∇f_r = g(ξ_r, ·)` and
`f_r = f(ξ_r, ·)` (`RowInputs`). For a fixed realisation of the inputs:
* the noise of every `L`-row has law `N(0, Q_R)`, of every `R`-row `N(0, αQ_L)` (`noiseCov_L`, `noiseCov_R`, via
  `map_noise`), and the row saddle point and response are `sol(ξ_r, noise)`, `resp(ξ_r, noise)` (`xr_L`, `HiX_L`, …);
* hence `β(0)` is a vector of row averages `n⁻¹Σ_i Y(ξ_i) − E Y`, `p⁻¹Σ_j Y(ς_j) − E Y` (`beta0_*`) when `(Q, χ⁰)` is the
  fixed point of `def:fp` for the row-input laws (`PopFP`).
With i.i.d. inputs, `lln_cheb` makes these averages `O_P(n^{-1/2})`; on the event where they are at most `d n^{-1/2}`
(`goodL`, `goodR`), `thm:main` and `cor:rowlaw` hold with `e^K` replaced by `(1+d)e^K` (`iid_first`, `iid_rowlaw_L`, …).
-/
import FrozenCGMT.Frozen.RowSide
import FrozenCGMT.Frozen.RowLLN

open Matrix Finset RealInnerProductSpace FrozenCGMT.Gauss MeasureTheory WithLp ProbabilityTheory

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxSynthPendingDepth 3

namespace FrozenCGMT.Bridge

open FrozenCGMT.Est (bd vn OpLe Consts)

variable {ι κ K : Type*} [Fintype ι] [Fintype κ] [Fintype K]
  [DecidableEq ι] [DecidableEq κ] [DecidableEq K]

local notation "Ix" => (ι ⊕ κ) × K
local notation "Sp" => EuclideanSpace ℝ ((ι ⊕ κ) × K)
local notation "EK" => EuclideanSpace ℝ K
local notation "nR" => (Fintype.card ι : ℝ)
local notation "pR" => (Fintype.card κ : ℝ)
local notation "kR" => (Fintype.card K : ℝ)

variable {N : ℕ} {Λ : Type*} [Fintype Λ]

local notation "γ" => gaussPi (N + 1)
local notation "θs" => Frozen.Core.thS
local notation "𝔾[" m' "]" => Gm (ι := ι) (κ := κ) (K := K) m'

variable {ΞL ΞR : Type*} [TopologicalSpace ΞL] [TopologicalSpace ΞR]

/-- The rows of the model are the row problems of `FL`, `FR` at the inputs `ξ`, `ς`. -/
structure RowInputs {m : Frozen.Model Sp N} {C : Coords m Λ} (R : RowSep C)
    (FL : RowSide ΞL K) (FR : RowSide ΞR K) (ξ : ι → ΞL) (ς : κ → ΞR) : Prop where
  hgL : ∀ i, R.gr (Sum.inl i) = FL.g (ξ i)
  hgR : ∀ j, R.gr (Sum.inr j) = FR.g (ς j)
  hfL : ∀ i, R.fr (Sum.inl i) = FL.f (ξ i)
  hfR : ∀ j, R.fr (Sum.inr j) = FR.f (ς j)
  hSL : ∀ i, S0r C (Sum.inl i) = FL.S
  hSR : ∀ j, S0r C (Sum.inr j) = FR.S

/-! ### The noise of a row -/

/-- The noise vectors of row `r`: `u_c = rowL_r(n_c)`. -/
noncomputable def un (m : Frozen.Model Sp N) (r : ι ⊕ κ) : Fin (N + 1) → EK := fun c => rowL r (m.nv c)

lemma thS0_snd (g : Fin (N + 1) → ℝ) : (θs 0 g).2.1 = 1 := by
  simp [Frozen.Core.thS, Frozen.Core.th]

lemma thS0_g (g : Fin (N + 1) → ℝ) : (θs 0 g).2.2 = g := rfl

lemma rowGrad {m : Frozen.Model Sp N} {C : Coords m Λ} (R : RowSep C) (r : ι ⊕ κ)
    (g : Fin (N + 1) → ℝ) (y : EK) :
    (R.rowModel r).gradΩ (θs 0 g) y = noiseMap (un m r) g + R.gr r y + S0r C r y := by
  simp only [Frozen.Data.gradΩ, RowSep.rowModel, Frozen.BD.toModel, thS0_fst, thS0_snd, thS0_g, zero_mul, zero_smul,
    Finset.sum_const_zero, zero_add, one_mul, one_pow, one_smul, noiseMap, un,
    ContinuousLinearMap.zero_apply]

lemma noiseCov_entry (m : Frozen.Model Sp N) (C : Coords m Λ) (r : ι ⊕ κ) (a b : K) :
    noiseCov (un m r) a b = ∑ l, C.w l (r, a) * C.w l (r, b) := by
  simp only [noiseCov, Matrix.sum_apply, vecMulVec_apply, un, rowL_apply]
  rw [← Equiv.sum_comp C.e.symm, Fintype.sum_sum_type]
  simp [C.hnX, C.hnψ]

lemma noiseCov_L {m : Frozen.Model Sp N} (C : Coords m Λ) (i : ι) : noiseCov (un m (Sum.inl i : ι ⊕ κ)) = C.QR := by
  ext a b
  rw [noiseCov_entry m C]
  have h := congrFun (congrFun C.hw (Sum.inl i, a)) (Sum.inl i, b)
  simpa [Matrix.sum_apply, vecMulVec_apply, bd] using h

lemma noiseCov_R {m : Frozen.Model Sp N} (C : Coords m Λ) (j : κ) :
    noiseCov (un m (Sum.inr j : ι ⊕ κ)) = (nR / pR) • C.QL := by
  ext a b
  rw [noiseCov_entry m C]
  have h := congrFun (congrFun C.hw (Sum.inr j, a)) (Sum.inr j, b)
  simpa [Matrix.sum_apply, vecMulVec_apply, bd] using h

/-! ### Rows as row problems -/

section Ident

lemma xr_L {m : Frozen.Model Sp N} {C : Coords m Λ} {R : RowSep C} {FL : RowSide ΞL K} {FR : RowSide ΞR K}
    {ξ : ι → ΞL} {ς : κ → ΞR} (RI : RowInputs R FL FR ξ ς) (i : ι) (g : Fin (N + 1) → ℝ) :
    xr R (Sum.inl i) g = FL.sol (ξ i) (noiseMap (un m (Sum.inl i : ι ⊕ κ)) g) := by
  refine FL.sol_unique ?_
  have h := ((R.rowModel (Sum.inl i)).X_spec (θs 0 g)).1
  rwa [rowGrad, RI.hgL, RI.hSL] at h

lemma xr_R {m : Frozen.Model Sp N} {C : Coords m Λ} {R : RowSep C} {FL : RowSide ΞL K} {FR : RowSide ΞR K}
    {ξ : ι → ΞL} {ς : κ → ΞR} (RI : RowInputs R FL FR ξ ς) (j : κ) (g : Fin (N + 1) → ℝ) :
    xr R (Sum.inr j) g = FR.sol (ς j) (noiseMap (un m (Sum.inr j : ι ⊕ κ)) g) := by
  refine FR.sol_unique ?_
  have h := ((R.rowModel (Sum.inr j)).X_spec (θs 0 g)).1
  rwa [rowGrad, RI.hgR, RI.hSR] at h

lemma rowHop {m : Frozen.Model Sp N} {C : Coords m Λ} (R : RowSep C) (r : ι ⊕ κ)
    (g : Fin (N + 1) → ℝ) (y : EK) :
    (R.rowModel r).Hop (θs 0 g) y = fderiv ℝ (R.gr r) y + S0r C r := by
  ext1 w
  rw [Frozen.Data.Hop_apply]
  simp only [RowSep.rowModel, Frozen.BD.toModel, thS0_fst, thS0_snd, zero_mul, zero_smul, Finset.sum_const_zero, zero_add,
    one_pow, one_smul, ContinuousLinearMap.add_apply, ContinuousLinearMap.zero_apply]

lemma HiX_L {m : Frozen.Model Sp N} {C : Coords m Λ} {R : RowSep C} {FL : RowSide ΞL K} {FR : RowSide ΞR K}
    {ξ : ι → ΞL} {ς : κ → ΞR} (RI : RowInputs R FL FR ξ ς) (i : ι) (g : Fin (N + 1) → ℝ) :
    (R.rowModel (Sum.inl i)).HiX (θs 0 g) = FL.resp (ξ i) (noiseMap (un m (Sum.inl i : ι ⊕ κ)) g) := by
  rw [Frozen.Core.HiX_eq, Frozen.Core.Hinv, rowHop, ← xr, xr_L RI, RI.hgL, RI.hSL]; rfl

lemma HiX_R {m : Frozen.Model Sp N} {C : Coords m Λ} {R : RowSep C} {FL : RowSide ΞL K} {FR : RowSide ΞR K}
    {ξ : ι → ΞL} {ς : κ → ΞR} (RI : RowInputs R FL FR ξ ς) (j : κ) (g : Fin (N + 1) → ℝ) :
    (R.rowModel (Sum.inr j)).HiX (θs 0 g) = FR.resp (ς j) (noiseMap (un m (Sum.inr j : ι ⊕ κ)) g) := by
  rw [Frozen.Core.HiX_eq, Frozen.Core.Hinv, rowHop, ← xr, xr_R RI, RI.hgR, RI.hSR]; rfl

lemma omega_L {m : Frozen.Model Sp N} {C : Coords m Λ} {R : RowSep C} {FL : RowSide ΞL K} {FR : RowSide ΞR K}
    {ξ : ι → ΞL} {ς : κ → ΞR} (RI : RowInputs R FL FR ξ ς) (i : ι) (g : Fin (N + 1) → ℝ) :
    (R.rowModel (Sum.inl i)).Ω (R.fr (Sum.inl i)) (θs 0 g) (xr R (Sum.inl i) g) =
      FL.omega (ξ i) (noiseMap (un m (Sum.inl i : ι ⊕ κ)) g) := by
  rw [RowSide.omega, ← xr_L RI, RI.hfL, ← RI.hSL i]
  simp only [Frozen.Core.Ω, RowSep.rowModel, Frozen.BD.toModel, thS0_fst, thS0_snd, thS0_g, zero_mul,
    Finset.sum_const_zero, zero_add, one_mul, one_pow, noiseMap, un, sum_inner, real_inner_smul_left]

lemma omega_R {m : Frozen.Model Sp N} {C : Coords m Λ} {R : RowSep C} {FL : RowSide ΞL K} {FR : RowSide ΞR K}
    {ξ : ι → ΞL} {ς : κ → ΞR} (RI : RowInputs R FL FR ξ ς) (j : κ) (g : Fin (N + 1) → ℝ) :
    (R.rowModel (Sum.inr j)).Ω (R.fr (Sum.inr j)) (θs 0 g) (xr R (Sum.inr j) g) =
      FR.omega (ς j) (noiseMap (un m (Sum.inr j : ι ⊕ κ)) g) := by
  rw [RowSide.omega, ← xr_R RI, RI.hfR, ← RI.hSR j]
  simp only [Frozen.Core.Ω, RowSep.rowModel, Frozen.BD.toModel, thS0_fst, thS0_snd, thS0_g, zero_mul,
    Finset.sum_const_zero, zero_add, one_mul, one_pow, noiseMap, un, sum_inner, real_inner_smul_left]

end Ident

/-! ### Row expectations -/

/-- `ξ ↦ ∫ Φ(ξ, z) dN(0, Σ)(z)`. -/
noncomputable def rE {Ξ : Type*} (Sg : Matrix K K ℝ) (Φ : Ξ → EK → ℝ) (ξ : Ξ) : ℝ :=
  ∫ z, Φ ξ z ∂(multivariateGaussian 0 Sg)

lemma int_rowNoise {Ξ : Type*} [TopologicalSpace Ξ] {Φ : Ξ → EK → ℝ}
    (hΦ : Continuous (fun p : Ξ × EK => Φ p.1 p.2)) (x : Ξ) (u : Fin (N + 1) → EK) :
    ∫ g, Φ x (noiseMap u g) ∂γ = rE (noiseCov u) Φ x := by
  have hc : Continuous (Φ x) := hΦ.comp (continuous_const.prodMk continuous_id)
  exact integral_noise u (F := Φ x) hc.aestronglyMeasurable

lemma cont_solmul {Ξ : Type*} [TopologicalSpace Ξ] (F : RowSide Ξ K) (a b : K) :
    Continuous (fun p : Ξ × EK => F.sol p.1 p.2 a * F.sol p.1 p.2 b) :=
  (continuous_coord_mul a b).comp F.continuous_sol

lemma cont_solφ {Ξ : Type*} [TopologicalSpace Ξ] (F : RowSide Ξ K) (φ : RowFn K) :
    Continuous (fun p : Ξ × EK => φ.φ (F.sol p.1 p.2)) :=
  (continuous_rowFn φ).comp F.continuous_sol

/-- The row-level targets: `Y^Q_ab(ξ) = E sol_a sol_b`, `Y^χ_ab(ξ) = E resp_ab`. -/
noncomputable def YQ {Ξ : Type*} [TopologicalSpace Ξ] (F : RowSide Ξ K) (Sg : Matrix K K ℝ) (a b : K) :
    Ξ → ℝ := rE Sg (fun ξ z => F.sol ξ z a * F.sol ξ z b)
noncomputable def Yχ {Ξ : Type*} [TopologicalSpace Ξ] (F : RowSide Ξ K) (Sg : Matrix K K ℝ) (a b : K) :
    Ξ → ℝ := rE Sg (fun ξ z => F.respEnt ξ z a b)

lemma np_ratio (Q : Consts ι κ) : nR / pR = Q.α := by
  have hp := pR_pos Q; rw [Q.hnp]; field_simp

section Beta0

/-- `β(0)` for `Γ_L`: `n⁻¹ Σ_i Y^Q_ab(ξ_i) − Q_L`. -/
lemma beta0_QL {m : Frozen.Model Sp N} {C : Coords m Λ} {R : RowSep C} {FL : RowSide ΞL K}
    {FR : RowSide ΞR K} {ξ : ι → ΞL} {ς : κ → ΞR} (RI : RowInputs R FL FR ξ ς) (a b : K) :
    βv C 0 (0, a, b) = nR⁻¹ * ∑ i, YQ FL C.QR a b (ξ i) - C.QL a b := by
  rw [βv_0]
  simp only [Est.ΓL, X_entry R]
  rw [integral_const_mul, integral_finsetSum _ fun i _ => int_xr_mul R _ a b]
  congr 3; ext i
  simp_rw [xr_L RI]
  refine (int_rowNoise (Φ := fun x z => FL.sol x z a * FL.sol x z b) (cont_solmul FL a b) (ξ i) _).trans ?_
  rw [noiseCov_L C]; rfl

lemma beta0_QR {m : Frozen.Model Sp N} {C : Coords m Λ} {R : RowSep C} {FL : RowSide ΞL K}
    {FR : RowSide ΞR K} {ξ : ι → ΞL} {ς : κ → ΞR} (RI : RowInputs R FL FR ξ ς) (a b : K) :
    βv C 0 (1, a, b) = pR⁻¹ * ∑ j, YQ FR ((nR / pR) • C.QL) a b (ς j) - C.QR a b := by
  rw [βv_1]
  simp only [Est.ΓR, X_entry R]
  rw [integral_const_mul, integral_finsetSum _ fun i _ => int_xr_mul R _ a b]
  congr 3; ext j
  simp_rw [xr_R RI]
  refine (int_rowNoise (Φ := fun x z => FR.sol x z a * FR.sol x z b) (cont_solmul FR a b) (ς j) _).trans ?_
  rw [noiseCov_R C]; rfl

lemma beta0_χL {m : Frozen.Model Sp N} {C : Coords m Λ} {R : RowSep C} {FL : RowSide ΞL K}
    {FR : RowSide ΞR K} {ξ : ι → ΞL} {ς : κ → ΞR} (RI : RowInputs R FL FR ξ ς) (a b : K) :
    βv C 0 (2, a, b) = nR⁻¹ * ∑ i, Yχ FL C.QR a b (ξ i) - C.χ0L a b := by
  rw [βv_2]
  simp only [Est.χL, Gm_rows R _ (thS0_fst _)]
  rw [integral_const_mul, integral_finsetSum _ fun i _ => int_HiX_r R _ a b]
  congr 3; ext i
  simp_rw [HiX_L RI]
  refine (int_rowNoise (Φ := fun x z => FL.respEnt x z a b) (FL.continuous_respEnt a b) (ξ i) _).trans ?_
  rw [noiseCov_L C]; rfl

lemma beta0_χR {m : Frozen.Model Sp N} {C : Coords m Λ} {R : RowSep C} {FL : RowSide ΞL K}
    {FR : RowSide ΞR K} {ξ : ι → ΞL} {ς : κ → ΞR} (RI : RowInputs R FL FR ξ ς) (a b : K) :
    βv C 0 (3, a, b) = pR⁻¹ * ∑ j, Yχ FR ((nR / pR) • C.QL) a b (ς j) - C.χ0R a b := by
  rw [βv_3]
  simp only [Est.χR, Gm_rows R _ (thS0_fst _)]
  rw [integral_const_mul, integral_finsetSum _ fun i _ => int_HiX_r R _ a b]
  congr 3; ext j
  simp_rw [HiX_R RI]
  refine (int_rowNoise (Φ := fun x z => FR.respEnt x z a b) (FR.continuous_respEnt a b) (ς j) _).trans ?_
  rw [noiseCov_R C]; rfl

end Beta0

/-! ### The population fixed point and the good events -/

variable [MeasurableSpace ΞL] [MeasurableSpace ΞR]

/-- **`def:fp` with random row inputs** of laws `P_L`, `P_R`: `Q_L = E_ξ Y^Q(ξ)` etc. -/
structure PopFP {m : Frozen.Model Sp N} (C : Coords m Λ) (Q : Consts ι κ) (FL : RowSide ΞL K)
    (FR : RowSide ΞR K) (PL : Measure ΞL) (PR : Measure ΞR) : Prop where
  hQL : ∀ a b, ∫ x, YQ FL C.QR a b x ∂PL = C.QL a b
  hQR : ∀ a b, ∫ x, YQ FR (Q.α • C.QL) a b x ∂PR = C.QR a b
  hχL : ∀ a b, ∫ x, Yχ FL C.QR a b x ∂PL = C.χ0L a b
  hχR : ∀ a b, ∫ x, Yχ FR (Q.α • C.QL) a b x ∂PR = C.χ0R a b

/-- The event that the `L`-row averages are within `d n^{-1/2}` of their means. -/
def GoodL {m : Frozen.Model Sp N} (C : Coords m Λ) (Q : Consts ι κ) (FL : RowSide ΞL K)
    (PL : Measure ΞL) (d : ℝ) (ξ : ι → ΞL) : Prop :=
  ∀ a b, |nR⁻¹ * ∑ i, YQ FL C.QR a b (ξ i) - ∫ x, YQ FL C.QR a b x ∂PL| ≤ d * Q.s⁻¹ ∧
    |nR⁻¹ * ∑ i, Yχ FL C.QR a b (ξ i) - ∫ x, Yχ FL C.QR a b x ∂PL| ≤ d * Q.s⁻¹

/-- The event that the `R`-row averages are within `d n^{-1/2}` of their means. -/
def GoodR {m : Frozen.Model Sp N} (C : Coords m Λ) (Q : Consts ι κ) (FR : RowSide ΞR K)
    (PR : Measure ΞR) (d : ℝ) (ς : κ → ΞR) : Prop :=
  ∀ a b, |pR⁻¹ * ∑ j, YQ FR (Q.α • C.QL) a b (ς j) - ∫ x, YQ FR (Q.α • C.QL) a b x ∂PR| ≤ d * Q.s⁻¹ ∧
    |pR⁻¹ * ∑ j, Yχ FR (Q.α • C.QL) a b (ς j) - ∫ x, Yχ FR (Q.α • C.QL) a b x ∂PR| ≤ d * Q.s⁻¹

/-- On the good events, `‖β(0)‖ ≤ d n^{-1/2}`. -/
theorem beta0_le {m : Frozen.Model Sp N} {C : Coords m Λ} {Q : Consts ι κ} {R : RowSep C}
    {FL : RowSide ΞL K} {FR : RowSide ΞR K} {ξ : ι → ΞL} {ς : κ → ΞR} {PL : Measure ΞL}
    {PR : Measure ΞR} (RI : RowInputs R FL FR ξ ς) (fp : PopFP C Q FL FR PL PR) {d : ℝ} (hd : 0 ≤ d)
    (hL : GoodL C Q FL PL d ξ) (hR : GoodR C Q FR PR d ς) : ‖βv C 0‖ ≤ d * Q.s⁻¹ := by
  have hsi : 0 ≤ Q.s⁻¹ := inv_nonneg.2 Q.s_pos.le
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun ⟨k, a, b⟩ => ?_
  rw [Real.norm_eq_abs]
  have hr := np_ratio Q
  fin_cases k
  · simp only [Fin.zero_eta]; rw [beta0_QL RI, ← fp.hQL a b]; exact (hL a b).1
  · simp only [Fin.mk_one]; rw [beta0_QR RI, hr, ← fp.hQR a b]; exact (hR a b).1
  · simp only [Fin.reduceFinMk]; rw [beta0_χL RI, ← fp.hχL a b]; exact (hL a b).2
  · simp only [Fin.reduceFinMk]; rw [beta0_χR RI, hr, ← fp.hχR a b]; exact (hR a b).2

/-- The first display from `‖β(0)‖ ≤ d n^{-1/2}`: `‖β(s)‖ + n^{-1/2} ≤ (1+d)e^K n^{-1/2}`. -/
theorem hB_of_start [Nonempty K] {m : Frozen.Model Sp N} {C : Coords m Λ} {Q : Consts ι κ}
    (H : MHyps C Q) {c₀ : ℝ} (hc₀ : 0 ≤ c₀) (hf0 : ‖m.gf 0‖ ≤ c₀ * Real.sqrt nR) {d : ℝ}
    (hd : 0 ≤ d) (h0 : ‖βv C 0‖ ≤ d * Q.s⁻¹) :
    ∀ s ∈ Set.Icc (0:ℝ) 1, ‖βv C s‖ + Q.s⁻¹ ≤ ((1 + d) * Real.exp (Kbc C Q K c₀)) * Q.s⁻¹ := by
  intro s hs
  have h : ‖βv C s‖ + Q.s⁻¹ ≤ (‖βv C 0‖ + Q.s⁻¹) * Real.exp (Kbc C Q K c₀ * s) :=
    frozen_comparison_full_start H hc₀ hf0 s hs
  have hK := Kbc_nonneg C Q (K := K) hc₀
  have he : Real.exp (Kbc C Q K c₀ * s) ≤ Real.exp (Kbc C Q K c₀) :=
    Real.exp_le_exp.2 (by nlinarith [hs.1, hs.2])
  have hsi : 0 ≤ Q.s⁻¹ := inv_nonneg.2 Q.s_pos.le
  calc ‖βv C s‖ + Q.s⁻¹ ≤ (‖βv C 0‖ + Q.s⁻¹) * Real.exp (Kbc C Q K c₀ * s) := h
    _ ≤ (d * Q.s⁻¹ + Q.s⁻¹) * Real.exp (Kbc C Q K c₀) :=
        mul_le_mul (by linarith) he (Real.exp_pos _).le (by positivity)
    _ = _ := by ring

/-- `‖∇f(0)‖ ≤ c₀√n` from the row gradients. -/
lemma gf0_of_rows {m : Frozen.Model Sp N} {C : Coords m Λ} (Q : Consts ι κ) {R : RowSep C}
    {FL : RowSide ΞL K} {FR : RowSide ΞR K} {ξ : ι → ΞL} {ς : κ → ΞR} (RI : RowInputs R FL FR ξ ς)
    {c₀ : ℝ} (hc₀ : 0 ≤ c₀)
    (h : ∑ i, ‖FL.g (ξ i) 0‖ ^ 2 + ∑ j, ‖FR.g (ς j) 0‖ ^ 2 ≤ c₀ ^ 2 * nR) :
    ‖m.gf 0‖ ≤ c₀ * Real.sqrt nR := by
  have hn := nR_pos Q
  have e : m.gf 0 = ∑ r, embL r (R.gr r 0) := by rw [R.hgf 0]; simp
  have hsq : ‖m.gf 0‖ ^ 2 ≤ (c₀ * Real.sqrt nR) ^ 2 := by
    rw [e, norm_sum_embL_sq, Fintype.sum_sum_type, mul_pow, Real.sq_sqrt hn.le]
    simp only [RI.hgL, RI.hgR]; exact h
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 hsq

/-! ### The probability of the good events -/

lemma sq_s_inv (Q : Consts ι κ) : Q.s⁻¹ ^ 2 = nR⁻¹ := by rw [inv_pow, Q.s_sq]

/-- **`P_L(not GoodL) ≤ Σ_ab (Var Y^Q_ab + Var Y^χ_ab)/d²`.** -/
theorem goodL_prob [Nonempty ι] {m : Frozen.Model Sp N} (C : Coords m Λ) (Q : Consts ι κ)
    (FL : RowSide ΞL K) (PL : Measure ΞL) [IsProbabilityMeasure PL]
    (hQ : ∀ a b, MemLp (YQ FL C.QR a b) 2 PL) (hχ : ∀ a b, MemLp (Yχ FL C.QR a b) 2 PL)
    {d : ℝ} (hd : 0 < d) :
    (Measure.pi fun _ : ι => PL) {ξ | ¬ GoodL C Q FL PL d ξ} ≤
      ENNReal.ofReal (∑ a, ∑ b, (variance (YQ FL C.QR a b) PL + variance (Yχ FL C.QR a b) PL) / d ^ 2) := by
  set μ := Measure.pi fun _ : ι => PL
  have hn := nR_pos Q
  have hc : 0 < d * Q.s⁻¹ := mul_pos hd (inv_pos.2 Q.s_pos)
  have e : nR * (d * Q.s⁻¹) ^ 2 = d ^ 2 := by rw [mul_pow, sq_s_inv]; field_simp
  set A := fun (Y : ΞL → ℝ) => {ξ : ι → ΞL | d * Q.s⁻¹ ≤ |nR⁻¹ * ∑ i, Y (ξ i) - ∫ x, Y x ∂PL|}
  have hA : ∀ Y, MemLp Y 2 PL → μ (A Y) ≤ ENNReal.ofReal (variance Y PL / d ^ 2) := fun Y hY => by
    have := lln_cheb (τ := ι) PL hY hc
    rwa [e] at this
  have hsub : {ξ | ¬ GoodL C Q FL PL d ξ} ⊆
      ⋃ a, ⋃ b, (A (YQ FL C.QR a b) ∪ A (Yχ FL C.QR a b)) := by
    intro ξ hξ
    simp only [GoodL, not_forall, not_and_or, not_le, Set.mem_setOf_eq] at hξ
    obtain ⟨a, b, h⟩ := hξ
    simp only [Set.mem_iUnion, Set.mem_union]
    exact ⟨a, b, h.imp (fun h => le_of_lt h) (fun h => le_of_lt h)⟩
  calc μ {ξ | ¬ GoodL C Q FL PL d ξ} ≤ μ (⋃ a, ⋃ b, (A (YQ FL C.QR a b) ∪ A (Yχ FL C.QR a b))) :=
        measure_mono hsub
    _ ≤ ∑ a, μ (⋃ b, (A (YQ FL C.QR a b) ∪ A (Yχ FL C.QR a b))) := measure_iUnion_fintype_le _ _
    _ ≤ ∑ a, ∑ b, μ (A (YQ FL C.QR a b) ∪ A (Yχ FL C.QR a b)) :=
        Finset.sum_le_sum fun a _ => measure_iUnion_fintype_le _ _
    _ ≤ ∑ a, ∑ b, (ENNReal.ofReal (variance (YQ FL C.QR a b) PL / d ^ 2) +
          ENNReal.ofReal (variance (Yχ FL C.QR a b) PL / d ^ 2)) :=
        Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ =>
          (measure_union_le _ _).trans (add_le_add (hA _ (hQ a b)) (hA _ (hχ a b)))
    _ = _ := by
        rw [ENNReal.ofReal_sum_of_nonneg fun a _ => Finset.sum_nonneg fun b _ =>
          div_nonneg (add_nonneg (variance_nonneg _ _) (variance_nonneg _ _)) (sq_nonneg _)]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [ENNReal.ofReal_sum_of_nonneg fun b _ =>
          div_nonneg (add_nonneg (variance_nonneg _ _) (variance_nonneg _ _)) (sq_nonneg _)]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [← ENNReal.ofReal_add (div_nonneg (variance_nonneg _ _) (sq_nonneg _))
          (div_nonneg (variance_nonneg _ _) (sq_nonneg _)), add_div]

/-- **`P_R(not GoodR) ≤ α Σ_ab (Var Y^Q_ab + Var Y^χ_ab)/d²`.** -/
theorem goodR_prob [Nonempty κ] {m : Frozen.Model Sp N} (C : Coords m Λ) (Q : Consts ι κ)
    (FR : RowSide ΞR K) (PR : Measure ΞR) [IsProbabilityMeasure PR]
    (hQ : ∀ a b, MemLp (YQ FR (Q.α • C.QL) a b) 2 PR) (hχ : ∀ a b, MemLp (Yχ FR (Q.α • C.QL) a b) 2 PR)
    {d : ℝ} (hd : 0 < d) :
    (Measure.pi fun _ : κ => PR) {ς | ¬ GoodR C Q FR PR d ς} ≤
      ENNReal.ofReal (∑ a, ∑ b, Q.α * (variance (YQ FR (Q.α • C.QL) a b) PR +
        variance (Yχ FR (Q.α • C.QL) a b) PR) / d ^ 2) := by
  set μ := Measure.pi fun _ : κ => PR
  have hn := nR_pos Q
  have hp := pR_pos Q
  have hα := Q.hα
  have hc : 0 < d * Q.s⁻¹ := mul_pos hd (inv_pos.2 Q.s_pos)
  have e : pR * (d * Q.s⁻¹) ^ 2 = d ^ 2 / Q.α := by
    rw [mul_pow, sq_s_inv, ← np_ratio Q]; field_simp
  set A := fun (Y : ΞR → ℝ) => {ς : κ → ΞR | d * Q.s⁻¹ ≤ |pR⁻¹ * ∑ j, Y (ς j) - ∫ x, Y x ∂PR|}
  have hA : ∀ Y, MemLp Y 2 PR → μ (A Y) ≤ ENNReal.ofReal (Q.α * variance Y PR / d ^ 2) := fun Y hY => by
    have := lln_cheb (τ := κ) PR hY hc
    rw [e] at this
    refine this.trans (le_of_eq ?_); congr 1; field_simp
  have hsub : {ς | ¬ GoodR C Q FR PR d ς} ⊆
      ⋃ a, ⋃ b, (A (YQ FR (Q.α • C.QL) a b) ∪ A (Yχ FR (Q.α • C.QL) a b)) := by
    intro ς hς
    simp only [GoodR, not_forall, not_and_or, not_le, Set.mem_setOf_eq] at hς
    obtain ⟨a, b, h⟩ := hς
    simp only [Set.mem_iUnion, Set.mem_union]
    exact ⟨a, b, h.imp (fun h => le_of_lt h) (fun h => le_of_lt h)⟩
  have hv : ∀ Y : ΞR → ℝ, 0 ≤ Q.α * variance Y PR / d ^ 2 := fun Y =>
    div_nonneg (mul_nonneg hα.le (variance_nonneg _ _)) (sq_nonneg _)
  calc μ {ς | ¬ GoodR C Q FR PR d ς} ≤
        μ (⋃ a, ⋃ b, (A (YQ FR (Q.α • C.QL) a b) ∪ A (Yχ FR (Q.α • C.QL) a b))) := measure_mono hsub
    _ ≤ ∑ a, μ (⋃ b, (A (YQ FR (Q.α • C.QL) a b) ∪ A (Yχ FR (Q.α • C.QL) a b))) :=
        measure_iUnion_fintype_le _ _
    _ ≤ ∑ a, ∑ b, μ (A (YQ FR (Q.α • C.QL) a b) ∪ A (Yχ FR (Q.α • C.QL) a b)) :=
        Finset.sum_le_sum fun a _ => measure_iUnion_fintype_le _ _
    _ ≤ ∑ a, ∑ b, (ENNReal.ofReal (Q.α * variance (YQ FR (Q.α • C.QL) a b) PR / d ^ 2) +
          ENNReal.ofReal (Q.α * variance (Yχ FR (Q.α • C.QL) a b) PR / d ^ 2)) :=
        Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ =>
          (measure_union_le _ _).trans (add_le_add (hA _ (hQ a b)) (hA _ (hχ a b)))
    _ = _ := by
        rw [ENNReal.ofReal_sum_of_nonneg fun a _ => Finset.sum_nonneg fun b _ =>
          div_nonneg (mul_nonneg hα.le (add_nonneg (variance_nonneg _ _) (variance_nonneg _ _)))
            (sq_nonneg _)]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [ENNReal.ofReal_sum_of_nonneg fun b _ =>
          div_nonneg (mul_nonneg hα.le (add_nonneg (variance_nonneg _ _) (variance_nonneg _ _)))
            (sq_nonneg _)]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [← ENNReal.ofReal_add (hv _) (hv _), mul_add, add_div]

/-! ### The main results with random row inputs

All statements below hold for every realisation `(ξ, ς)` of the row inputs in the good events `GoodL`, `GoodR`
(of probability `≥ 1 − O(1/d²)` by `goodL_prob`, `goodR_prob`), with the Gaussian probability `γ` over `X`, `ψ`,
and with `e^K` replaced by `E_d = (1+d)e^K`. -/

/-- **`thm:main`, first display, random row inputs**: `‖β(s)‖ ≤ n^{-1/2}((1+d)e^K − 1)`. -/
theorem iid_first [Nonempty K] {m : Frozen.Model Sp N} {C : Coords m Λ} {Q : Consts ι κ}
    (H : MHyps C Q) {R : RowSep C} {FL : RowSide ΞL K} {FR : RowSide ΞR K} {ξ : ι → ΞL} {ς : κ → ΞR}
    {PL : Measure ΞL} {PR : Measure ΞR} (RI : RowInputs R FL FR ξ ς) (fp : PopFP C Q FL FR PL PR)
    {c₀ : ℝ} (hc₀ : 0 ≤ c₀) (hg0 : ∑ i, ‖FL.g (ξ i) 0‖ ^ 2 + ∑ j, ‖FR.g (ς j) 0‖ ^ 2 ≤ c₀ ^ 2 * nR)
    {d : ℝ} (hd : 0 ≤ d) (hL : GoodL C Q FL PL d ξ) (hR : GoodR C Q FR PR d ς) :
    ∀ s ∈ Set.Icc (0:ℝ) 1, ‖βv C s‖ ≤ Q.s⁻¹ * ((1 + d) * Real.exp (Kbc C Q K c₀) - 1) := by
  intro s hs
  have h := (hB_of_start H hc₀ (gf0_of_rows Q RI hc₀ hg0) hd (beta0_le RI fp hd hL hR)) s hs
  linarith

/-- **`cor:rowlaw`, order parameters, random row inputs.** -/
theorem iid_order [Nonempty K] {m : Frozen.Model Sp N} {C : Coords m Λ} {Q : Consts ι κ}
    (H : MHyps C Q) {R : RowSep C} {FL : RowSide ΞL K} {FR : RowSide ΞR K} {ξ : ι → ΞL} {ς : κ → ΞR}
    {PL : Measure ΞL} {PR : Measure ΞR} (RI : RowInputs R FL FR ξ ς) (fp : PopFP C Q FL FR PL PR)
    {c₀ : ℝ} (hc₀ : 0 ≤ c₀) (hg0 : ∑ i, ‖FL.g (ξ i) 0‖ ^ 2 + ∑ j, ‖FR.g (ς j) 0‖ ^ 2 ≤ c₀ ^ 2 * nR)
    {d : ℝ} (hd : 0 ≤ d) (hL : GoodL C Q FL PL d ξ) (hR : GoodR C Q FR PR d ς) (i : Fin 4 × K × K) {t : ℝ} (ht : 0 < t) :
    γ {g | ((1 + d) * Real.exp (Kbc C Q K c₀) - 1 + t) / Q.s ≤ |ent m i (θs 1 g) - tgt C i|} ≤
      ENNReal.ofReal (Vc C Q c₀ / t ^ 2) :=
  order_paramsE H hc₀ (gf0_of_rows Q RI hc₀ hg0) (hB_of_start H hc₀ (gf0_of_rows Q RI hc₀ hg0) hd (beta0_le RI fp hd hL hR)) i ht

/-- The row-level target of `cor:rowlaw`: `Φ̄(ξ) = E φ(sol(ξ, z))`. -/
noncomputable def Φbar {Ξ : Type*} [TopologicalSpace Ξ] (F : RowSide Ξ K) (Sg : Matrix K K ℝ)
    (φ : RowFn K) : Ξ → ℝ := rE Sg (fun x z => φ.φ (F.sol x z))

/-- **`cor:rowlaw`, `L`-rows, random row inputs**: if moreover `|n⁻¹Σ_i Φ̄(ξ_i) − E Φ̄| ≤ d' n^{-1/2}`, then
`P(|n⁻¹Σ_i φ(ℓ_i(x₁)) − E_ξ Φ̄(ξ)| ≥ (K_O + t + d')/√n) ≤ K_Φ M₄/t²`, where `E_ξ Φ̄ = Eφ(ℓ*)`. -/
theorem iid_rowlaw_L [Nonempty K] {m : Frozen.Model Sp N} {C : Coords m Λ} {Q : Consts ι κ}
    (H : MHyps C Q) {R : RowSep C} {FL : RowSide ΞL K} {FR : RowSide ΞR K} {ξ : ι → ΞL} {ς : κ → ΞR}
    {PL : Measure ΞL} {PR : Measure ΞR} (RI : RowInputs R FL FR ξ ς) (fp : PopFP C Q FL FR PL PR)
    {c₀ : ℝ} (hc₀ : 0 ≤ c₀) (hg0 : ∑ i, ‖FL.g (ξ i) 0‖ ^ 2 + ∑ j, ‖FR.g (ς j) 0‖ ^ 2 ≤ c₀ ^ 2 * nR)
    {d : ℝ} (hd : 0 ≤ d) (hL : GoodL C Q FL PL d ξ) (hR : GoodR C Q FR PR d ς)
    (φ : RowFn K) (hF1 : Real.sqrt 2 * φ.h₁ ≤ Q.φ₁) (hF2 : Real.sqrt 2 * φ.h₂ ≤ Q.φ₁)
    (hF3 : φ.h₂ ≤ Q.φ₂) {d' : ℝ}
    (hφ : |nR⁻¹ * ∑ i, Φbar FL C.QR φ (ξ i) - ∫ x, Φbar FL C.QR φ x ∂PL| ≤ d' * Q.s⁻¹)
    {t : ℝ} (ht : 0 < t) :
    γ {g | (KOE C Q K c₀ ((1 + d) * Real.exp (Kbc C Q K c₀)) + t + d') / Q.s ≤
        |nR⁻¹ * ∑ i, φ.φ (rowL (Sum.inl i) (m.X (θs 1 g))) - ∫ x, Φbar FL C.QR φ x ∂PL|} ≤
      ENNReal.ofReal (KΦ C Q * M4c C c₀ / t ^ 2) := by
  have h := rowlaw_LE H hc₀ (gf0_of_rows Q RI hc₀ hg0) (hB_of_start H hc₀ (gf0_of_rows Q RI hc₀ hg0) hd (beta0_le RI fp hd hL hR)) φ hF1 hF2 hF3 ht
  have e := E_rows R φ nR⁻¹ (univ.map ⟨Sum.inl, Sum.inl_injective⟩)
  simp only [Finset.sum_map, Function.Embedding.coeFn_mk] at e
  have e2 : ∀ i, ∫ g, φ.φ (xr R (Sum.inl i) g) ∂γ = Φbar FL C.QR φ (ξ i) := fun i => by
    simp_rw [xr_L RI]
    refine (int_rowNoise (Φ := fun x z => φ.φ (FL.sol x z)) (cont_solφ FL φ) (ξ i) _).trans ?_
    rw [noiseCov_L C]; rfl
  simp_rw [e2] at e
  rw [e] at h
  have hs := Q.s_pos
  refine (measure_mono fun g hg => ?_).trans h
  simp only [Set.mem_setOf_eq] at hg ⊢
  have := abs_sub_le (nR⁻¹ * ∑ i, φ.φ (rowL (Sum.inl i) (m.X (θs 1 g))))
    (nR⁻¹ * ∑ i, Φbar FL C.QR φ (ξ i)) (∫ x, Φbar FL C.QR φ x ∂PL)
  rw [add_div] at hg
  rw [div_eq_mul_inv] at hg ⊢
  rw [div_eq_mul_inv] at hg
  nlinarith

/-- **`cor:rowlaw`, `R`-rows, random row inputs.** -/
theorem iid_rowlaw_R [Nonempty K] {m : Frozen.Model Sp N} {C : Coords m Λ} {Q : Consts ι κ}
    (H : MHyps C Q) {R : RowSep C} {FL : RowSide ΞL K} {FR : RowSide ΞR K} {ξ : ι → ΞL} {ς : κ → ΞR}
    {PL : Measure ΞL} {PR : Measure ΞR} (RI : RowInputs R FL FR ξ ς) (fp : PopFP C Q FL FR PL PR)
    {c₀ : ℝ} (hc₀ : 0 ≤ c₀) (hg0 : ∑ i, ‖FL.g (ξ i) 0‖ ^ 2 + ∑ j, ‖FR.g (ς j) 0‖ ^ 2 ≤ c₀ ^ 2 * nR)
    {d : ℝ} (hd : 0 ≤ d) (hL : GoodL C Q FL PL d ξ) (hR : GoodR C Q FR PR d ς)
    (φ : RowFn K) (hF1 : Real.sqrt 2 * Real.sqrt Q.α * φ.h₁ ≤ Q.φ₁)
    (hF2 : Real.sqrt 2 * Q.α * φ.h₂ ≤ Q.φ₁) (hF3 : Q.α * φ.h₂ ≤ Q.φ₂) {d' : ℝ}
    (hφ : |pR⁻¹ * ∑ j, Φbar FR (Q.α • C.QL) φ (ς j) - ∫ x, Φbar FR (Q.α • C.QL) φ x ∂PR| ≤ d' * Q.s⁻¹)
    {t : ℝ} (ht : 0 < t) :
    γ {g | (KOE C Q K c₀ ((1 + d) * Real.exp (Kbc C Q K c₀)) + t + d') / Q.s ≤
        |pR⁻¹ * ∑ j, φ.φ (rowL (Sum.inr j) (m.X (θs 1 g))) - ∫ x, Φbar FR (Q.α • C.QL) φ x ∂PR|} ≤
      ENNReal.ofReal (KΦ C Q * M4c C c₀ / t ^ 2) := by
  have h := rowlaw_RE H hc₀ (gf0_of_rows Q RI hc₀ hg0) (hB_of_start H hc₀ (gf0_of_rows Q RI hc₀ hg0) hd (beta0_le RI fp hd hL hR)) φ hF1 hF2 hF3 ht
  have e := E_rows R φ pR⁻¹ (univ.map ⟨Sum.inr, Sum.inr_injective⟩)
  simp only [Finset.sum_map, Function.Embedding.coeFn_mk] at e
  have e2 : ∀ j, ∫ g, φ.φ (xr R (Sum.inr j) g) ∂γ = Φbar FR (Q.α • C.QL) φ (ς j) := fun j => by
    simp_rw [xr_R RI]
    refine (int_rowNoise (Φ := fun x z => φ.φ (FR.sol x z)) (cont_solφ FR φ) (ς j) _).trans ?_
    rw [noiseCov_R C, np_ratio Q]; rfl
  simp_rw [e2] at e
  rw [e] at h
  have hs := Q.s_pos
  refine (measure_mono fun g hg => ?_).trans h
  simp only [Set.mem_setOf_eq] at hg ⊢
  have := abs_sub_le (pR⁻¹ * ∑ j, φ.φ (rowL (Sum.inr j) (m.X (θs 1 g))))
    (pR⁻¹ * ∑ j, Φbar FR (Q.α • C.QL) φ (ς j)) (∫ x, Φbar FR (Q.α • C.QL) φ x ∂PR)
  rw [add_div] at hg
  rw [div_eq_mul_inv] at hg ⊢
  rw [div_eq_mul_inv] at hg
  nlinarith

/-! ### The value with random row inputs -/

/-- The row values `ω̄_L(ξ) = E ω_L(ξ, z)`, `ω̄_R(ς) = E ω_R(ς, z)`. -/
noncomputable def ωL {Ξ : Type*} [TopologicalSpace Ξ] (F : RowSide Ξ K) (Sg : Matrix K K ℝ) : Ξ → ℝ :=
  rE Sg (fun x z => F.omega x z)

lemma vbar_eq {m : Frozen.Model Sp N} {C : Coords m Λ} (Q : Consts ι κ) {R : RowSep C}
    {FL : RowSide ΞL K} {FR : RowSide ΞR K} {ξ : ι → ΞL} {ς : κ → ΞR} (RI : RowInputs R FL FR ξ ς) :
    vbar R = nR⁻¹ * (∑ i, ωL FL C.QR (ξ i) + ∑ j, ωL FR (Q.α • C.QL) (ς j)) := by
  rw [vbar, Fintype.sum_sum_type]
  congr 2
  · refine Finset.sum_congr rfl fun i _ => ?_
    simp_rw [omega_L RI]
    refine (int_rowNoise (Φ := fun x z => FL.omega x z) FL.continuous_omega (ξ i) _).trans ?_
    rw [noiseCov_L C]; rfl
  · refine Finset.sum_congr rfl fun j _ => ?_
    simp_rw [omega_R RI]
    refine (int_rowNoise (Φ := fun x z => FR.omega x z) FR.continuous_omega (ς j) _).trans ?_
    rw [noiseCov_R C, np_ratio Q]; rfl

/-- `v₀ = E ω̄_L + α⁻¹ E ω̄_R`. -/
noncomputable def v0 {m : Frozen.Model Sp N} (C : Coords m Λ) (Q : Consts ι κ) (FL : RowSide ΞL K)
    (FR : RowSide ΞR K) (PL : Measure ΞL) (PR : Measure ΞR) : ℝ :=
  ∫ x, ωL FL C.QR x ∂PL + Q.α⁻¹ * ∫ x, ωL FR (Q.α • C.QL) x ∂PR

/-- If the row values average to within `d' n^{-1/2}` of their means, `|v̄₀ − v₀| ≤ (1+α⁻¹) d' n^{-1/2}`. -/
lemma vbar_sub_v0 {m : Frozen.Model Sp N} {C : Coords m Λ} (Q : Consts ι κ) {R : RowSep C}
    {FL : RowSide ΞL K} {FR : RowSide ΞR K} {ξ : ι → ΞL} {ς : κ → ΞR} {PL : Measure ΞL}
    {PR : Measure ΞR} (RI : RowInputs R FL FR ξ ς) {d' : ℝ}
    (hωL : |nR⁻¹ * ∑ i, ωL FL C.QR (ξ i) - ∫ x, ωL FL C.QR x ∂PL| ≤ d' * Q.s⁻¹)
    (hωR : |pR⁻¹ * ∑ j, ωL FR (Q.α • C.QL) (ς j) - ∫ x, ωL FR (Q.α • C.QL) x ∂PR| ≤ d' * Q.s⁻¹) :
    |vbar R - v0 C Q FL FR PL PR| ≤ (1 + Q.α⁻¹) * (d' * Q.s⁻¹) := by
  have hn := nR_pos Q
  have hp := pR_pos Q
  have hα := Q.hα
  have hpn : nR⁻¹ = Q.α⁻¹ * pR⁻¹ := by rw [← np_ratio Q]; field_simp
  have e : vbar R - v0 C Q FL FR PL PR =
      (nR⁻¹ * ∑ i, ωL FL C.QR (ξ i) - ∫ x, ωL FL C.QR x ∂PL) +
        Q.α⁻¹ * (pR⁻¹ * ∑ j, ωL FR (Q.α • C.QL) (ς j) - ∫ x, ωL FR (Q.α • C.QL) x ∂PR) := by
    rw [vbar_eq Q RI, v0, mul_add, hpn]; ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_of_pos (inv_pos.2 hα)]
  have := mul_le_mul_of_nonneg_left hωR (inv_pos.2 hα).le
  nlinarith

/-- The value constant with `E_d` in place of `e^K`. -/
noncomputable def CvE {m : Frozen.Model Sp N} (C : Coords m Λ) (Q : Consts ι κ) (K : Type*)
    [Fintype K] [DecidableEq K] (c₀ Eb : ℝ) : ℝ :=
  Cvar Q K ((KΦ C Q + KΨ C Q) * Frozen.Model.M4 m.μ c₀ (trace C.QR + trace C.QL)) ^ 2 * Eb ^ 2 / Q.α +
    Q.μ⁻¹ * kR * Q.α * Frozen.Model.M4 m.μ c₀ (trace C.QR + trace C.QL)

/-- **`thm:main`, value, random row inputs**: `|E V(1)/n − v₀ − c⋆| ≤ C_E/n + (1+α⁻¹)d'/√n`. -/
theorem iid_value [Nonempty K] {m : Frozen.Model Sp N} {C : Coords m Λ} {Q : Consts ι κ}
    (H : MHyps C Q) {R : RowSep C} {FL : RowSide ΞL K} {FR : RowSide ΞR K} {ξ : ι → ΞL} {ς : κ → ΞR}
    {PL : Measure ΞL} {PR : Measure ΞR} (RI : RowInputs R FL FR ξ ς) (fp : PopFP C Q FL FR PL PR)
    {c₀ : ℝ} (hc₀ : 0 ≤ c₀) (hg0 : ∑ i, ‖FL.g (ξ i) 0‖ ^ 2 + ∑ j, ‖FR.g (ς j) 0‖ ^ 2 ≤ c₀ ^ 2 * nR)
    {d : ℝ} (hd : 0 ≤ d) (hL : GoodL C Q FL PL d ξ) (hR : GoodR C Q FR PR d ς) {d' : ℝ}
    (hωL : |nR⁻¹ * ∑ i, ωL FL C.QR (ξ i) - ∫ x, ωL FL C.QR x ∂PL| ≤ d' * Q.s⁻¹)
    (hωR : |pR⁻¹ * ∑ j, ωL FR (Q.α • C.QL) (ς j) - ∫ x, ωL FR (Q.α • C.QL) x ∂PR| ≤ d' * Q.s⁻¹) :
    |nR⁻¹ * ∫ g, m.Ω (fsum R) (θs 1 g) (m.X (θs 1 g)) ∂γ - (v0 C Q FL FR PL PR + cstar C)| ≤
      CvE C Q K c₀ ((1 + d) * Real.exp (Kbc C Q K c₀)) / nR + (1 + Q.α⁻¹) * (d' * Q.s⁻¹) := by
  have hn := nR_pos Q
  have h : |∫ g, m.Ω (fsum R) (θs 1 g) (m.X (θs 1 g)) ∂γ - ∫ g, m.Ω (fsum R) (θs 0 g) (m.X (θs 0 g)) ∂γ -
      nR * cstar C| ≤ CvE C Q K c₀ ((1 + d) * Real.exp (Kbc C Q K c₀)) :=
    frozen_valueE H hc₀ (gf0_of_rows Q RI hc₀ hg0) (hB_of_start H hc₀ (gf0_of_rows Q RI hc₀ hg0) hd (beta0_le RI fp hd hL hR)) (hasFDerivAt_fsum R) (pg_fsum R)
  rw [EV0_eq R Q] at h
  have hv := vbar_sub_v0 Q RI hωL hωR
  have e : nR⁻¹ * ∫ g, m.Ω (fsum R) (θs 1 g) (m.X (θs 1 g)) ∂γ - (v0 C Q FL FR PL PR + cstar C) =
      nR⁻¹ * (∫ g, m.Ω (fsum R) (θs 1 g) (m.X (θs 1 g)) ∂γ - nR * vbar R - nR * cstar C) +
        (vbar R - v0 C Q FL FR PL PR) := by field_simp; ring
  rw [e]
  refine (abs_add_le _ _).trans (add_le_add ?_ hv)
  rw [abs_mul, abs_of_pos (inv_pos.2 hn), inv_mul_eq_div]
  exact div_le_div_of_nonneg_right h hn.le

/-- **`thm:main`, value fluctuation, random row inputs**:
`P(|V(1)/n − v₀ − c⋆| ≥ (C_E/√n + (1+α⁻¹)d' + t)/√n) ≤ K_V/t²`. -/
theorem iid_value_fluct [Nonempty K] {m : Frozen.Model Sp N} {C : Coords m Λ} {Q : Consts ι κ}
    (H : MHyps C Q) {R : RowSep C} {FL : RowSide ΞL K} {FR : RowSide ΞR K} {ξ : ι → ΞL} {ς : κ → ΞR}
    {PL : Measure ΞL} {PR : Measure ΞR} (RI : RowInputs R FL FR ξ ς) (fp : PopFP C Q FL FR PL PR)
    {c₀ : ℝ} (hc₀ : 0 ≤ c₀) (hg0 : ∑ i, ‖FL.g (ξ i) 0‖ ^ 2 + ∑ j, ‖FR.g (ς j) 0‖ ^ 2 ≤ c₀ ^ 2 * nR)
    {d : ℝ} (hd : 0 ≤ d) (hL : GoodL C Q FL PL d ξ) (hR : GoodR C Q FR PR d ς) {d' : ℝ}
    (hωL : |nR⁻¹ * ∑ i, ωL FL C.QR (ξ i) - ∫ x, ωL FL C.QR x ∂PL| ≤ d' * Q.s⁻¹)
    (hωR : |pR⁻¹ * ∑ j, ωL FR (Q.α • C.QL) (ς j) - ∫ x, ωL FR (Q.α • C.QL) x ∂PR| ≤ d' * Q.s⁻¹)
    {t : ℝ} (ht : 0 < t) :
    γ {g | (CvE C Q K c₀ ((1 + d) * Real.exp (Kbc C Q K c₀)) / Q.s + (1 + Q.α⁻¹) * d' + t) / Q.s ≤
        |m.Ω (fsum R) (θs 1 g) (m.X (θs 1 g)) / nR - (v0 C Q FL FR PL PR + cstar C)|} ≤
      ENNReal.ofReal (KV C Q (Frozen.Model.M4 m.μ c₀ (trace C.QR + trace C.QL)) / t ^ 2) := by
  have hn := nR_pos Q
  have hs := Q.s_pos
  have hs2 : Q.s ^ 2 = nR := Q.s_sq
  have hf0 := gf0_of_rows Q RI hc₀ hg0
  have hY := (memLp_V m (hasFDerivAt_fsum R) (pg_fsum R) 1).const_mul nR⁻¹
  have e : ∀ g, m.Ω (fsum R) (θs 1 g) (m.X (θs 1 g)) / nR =
      nR⁻¹ * m.Ω (fsum R) (θs 1 g) (m.X (θs 1 g)) := fun g => by rw [div_eq_inv_mul]
  simp_rw [e]
  refine cheb_step hY hs ht ?_ ?_
  · rw [integral_const_mul]
    refine (iid_value H RI fp hc₀ hg0 hd hL hR hωL hωR).trans (le_of_eq ?_)
    rw [← hs2]; field_simp
  · have hv := var_V_le H hc₀ hf0 (hasFDerivAt_fsum R) (pg_fsum R) (s := 1) ⟨zero_le_one, le_rfl⟩
    simp_rw [mul_pow]
    rw [integral_const_mul, integral_const_mul, hs2, mul_pow, ← mul_sub]
    calc (nR⁻¹) ^ 2 * (∫ g, m.Ω (fsum R) (θs 1 g) (m.X (θs 1 g)) ^ 2 ∂γ -
          (∫ g, m.Ω (fsum R) (θs 1 g) (m.X (θs 1 g)) ∂γ) ^ 2) ≤
          (nR⁻¹) ^ 2 * (KV C Q (Frozen.Model.M4 m.μ c₀ (trace C.QR + trace C.QL)) * nR) :=
          mul_le_mul_of_nonneg_left hv (by positivity)
      _ = _ := by field_simp

/-- The gradient condition from the two row averages: if `Σ_i ‖g_L(ξ_i, 0)‖² < c_L² n` and
`Σ_j ‖g_R(ς_j, 0)‖² < c_R² p`, then `Σ_r ‖∇f_r(0)‖² ≤ (c_L² + c_R²/α) n`
(the complements have probability `≤ E‖g_L(ξ,0)‖²/c_L²`, `≤ E‖g_R(ς,0)‖²/c_R²` by `markov_sum`). -/
lemma hg0_of {Q : Consts ι κ} {FL : RowSide ΞL K} {FR : RowSide ΞR K} {ξ : ι → ΞL} {ς : κ → ΞR}
    {cL cR : ℝ} (hLc : ∑ i, ‖FL.g (ξ i) 0‖ ^ 2 < cL ^ 2 * nR) (hRc : ∑ j, ‖FR.g (ς j) 0‖ ^ 2 < cR ^ 2 * pR) :
    ∑ i, ‖FL.g (ξ i) 0‖ ^ 2 + ∑ j, ‖FR.g (ς j) 0‖ ^ 2 ≤
      Real.sqrt (cL ^ 2 + cR ^ 2 / Q.α) ^ 2 * nR := by
  have hα := Q.hα
  rw [Real.sq_sqrt (by positivity)]
  have hp : pR = nR / Q.α := by
    rw [← np_ratio Q]; have := pR_pos Q; have := nR_pos Q; field_simp
  rw [hp] at hRc
  have : cR ^ 2 * (nR / Q.α) = cR ^ 2 / Q.α * nR := by ring
  nlinarith

end FrozenCGMT.Bridge
