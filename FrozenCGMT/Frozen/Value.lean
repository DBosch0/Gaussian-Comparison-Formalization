/-
**`thm:main`, second display** (the value bound) in Paper I's model.

In coordinates the right-hand side of `prop:V` is, pointwise,
`RHSV = n c⋆ − (n/2)[tr(Δ_R δχ_L) + tr(Δ_L δχ_R)] − ½ tr(𝓡 H⁻¹)` (`RHSV_eq`), with
`c⋆ = ½[tr(χ⁰_R Q_L) + tr(χ⁰_L Q_R)]`: the terms linear in `(δχ, Δ)` cancel exactly. The bilinear term is
`≤ p ‖δχ‖‖Δ‖` and the `𝓡`-term is `≤ k‖x‖²/(pμ)`, so with the first display and `lem:apriori`,
`|E RHSV(s) − n c⋆| ≤ C` on `(0,1)`, and `|E V(1) − E V(0) − n c⋆| ≤ C`.
-/
import FrozenCGMT.Frozen.VarBound

open Matrix Finset RealInnerProductSpace FrozenCGMT.Gauss MeasureTheory WithLp

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxSynthPendingDepth 3

namespace FrozenCGMT.Bridge

open FrozenCGMT.Est (Emat bd Smat Wmat Somat Rmat χL χR ΓL ΓR D4m Sym3 wv vn OpLe TriB QuadB fro Consts)

variable {ι κ K : Type*} [Fintype ι] [Fintype κ] [Fintype K]
  [DecidableEq ι] [DecidableEq κ] [DecidableEq K]

local notation "Ix" => (ι ⊕ κ) × K
local notation "Sp" => EuclideanSpace ℝ ((ι ⊕ κ) × K)
local notation "nR" => (Fintype.card ι : ℝ)
local notation "pR" => (Fintype.card κ : ℝ)
local notation "kR" => (Fintype.card K : ℝ)
local notation "𝔾[" m' "]" => Gm (ι := ι) (κ := κ) (K := K) m'

/-! ### Matrix identities -/

lemma sum3_swap {α : Type*} [Fintype α] (F : α → K → K → ℝ) :
    ∑ i, ∑ c, ∑ d, F i c d = ∑ c, ∑ d, ∑ i, F i c d := by
  rw [Finset.sum_comm]; exact sum_congr rfl fun c _ => Finset.sum_comm

/-- `tr(uvᵀG) = vᵀGu`. -/
lemma trace_vmv {α : Type*} [Fintype α] (u v : α → ℝ) (G : Matrix α α ℝ) :
    trace (vecMulVec u v * G) = v ⬝ᵥ (G *ᵥ u) := by
  simp only [trace, diag_apply, Matrix.mul_apply, vecMulVec_apply, dotProduct, mulVec, mul_sum]
  rw [Finset.sum_comm]
  exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by ring

/-- `tr((I⊗A ⊕ I⊗B) G) = n tr(A χ_L(G)) + p tr(B χ_R(G))`. -/
lemma trace_bd_mul_χ (hn : nR ≠ 0) (hp : pR ≠ 0) (A B : Matrix K K ℝ) (G : Matrix Ix Ix ℝ) :
    trace (bd (ι := ι) (κ := κ) A B * G) = nR * trace (A * χL G) + pR * trace (B * χR G) := by
  rw [trace_bd, sum3_swap, sum3_swap]
  simp only [trace, diag_apply, Matrix.mul_apply, χL, χR, Finset.mul_sum]
  congr 1 <;> refine sum_congr rfl fun c _ => sum_congr rfl fun d _ => sum_congr rfl fun i _ => ?_ <;>
    field_simp

/-- `xᵀ(I⊗A ⊕ I⊗B)x = n tr(A Γ_L(x)) + p tr(B Γ_R(x))`. -/
lemma quad_bd_Γ (hn : nR ≠ 0) (hp : pR ≠ 0) (A B : Matrix K K ℝ) (x : Ix → ℝ) :
    x ⬝ᵥ (bd (ι := ι) (κ := κ) A B *ᵥ x) = nR * trace (A * ΓL x) + pR * trace (B * ΓR x) := by
  rw [quad_bd, sum3_swap, sum3_swap]
  simp only [trace, diag_apply, Matrix.mul_apply, ΓL, ΓR, Finset.mul_sum]
  congr 1 <;> refine sum_congr rfl fun c _ => sum_congr rfl fun d _ => sum_congr rfl fun i _ => ?_ <;>
    field_simp

/-- `|tr(AB)| ≤ ‖A‖_F ‖B‖_F`. -/
lemma abs_trace_mul_le (A B : Matrix K K ℝ) : |trace (A * B)| ≤ fro A * fro B := by
  have h : trace (A * B) = ∑ p : K × K, A p.1 p.2 * B p.2 p.1 := by
    simp only [trace, diag_apply, Matrix.mul_apply, Fintype.sum_prod_type]
  have hA : Est.froSq A = ∑ p : K × K, A p.1 p.2 ^ 2 := by
    simp only [Est.froSq, Fintype.sum_prod_type]
  have hB : Est.froSq B = ∑ p : K × K, B p.2 p.1 ^ 2 := by
    simp only [Est.froSq, Fintype.sum_prod_type]; exact Finset.sum_comm
  have cs := Finset.sum_mul_sq_le_sq_mul_sq univ (fun p : K × K => A p.1 p.2) (fun p => B p.2 p.1)
  rw [← h, ← hA, ← hB] at cs
  unfold fro
  rw [← Real.sqrt_mul (Est.froSq_nonneg A)]
  exact Real.abs_le_sqrt cs

variable {N : ℕ} {Λ : Type*} [Fintype Λ]

/-! ### `prop:V` in coordinates -/

/-- `c⋆ = ½[tr(χ⁰_R Q_L) + tr(χ⁰_L Q_R)]`. -/
noncomputable def cstar {m : Frozen.Model Sp N} (C : Coords m Λ) : ℝ :=
  (trace (C.χ0R * C.QL) + trace (C.χ0L * C.QR)) / 2

lemma RHSV_mat {m : Frozen.Model Sp N} (C : Coords m Λ) (θ : Frozen.Par N) :
    m.RHSV θ = -(1 / 2) * trace (Wmat (ofLp (m.X θ)) * 𝔾[m] θ) +
      1 / 2 * trace (bd C.QR ((nR / pR) • C.QL) * 𝔾[m] θ) +
      1 / 2 * (ofLp (m.X θ) ⬝ᵥ (bd C.χ0R ((nR / pR) • C.χ0L) *ᵥ ofLp (m.X θ))) := by
  set x := ofLp (m.X θ)
  set G := 𝔾[m] θ
  unfold Frozen.Core.RHSV
  rw [sum_coords C]
  have hX : ∀ i j, m.TV θ (C.e.symm (Sum.inl (i, j))) =
      -(1 / 2) * (pR⁻¹ * ((Emat i j *ᵥ x) ⬝ᵥ (G *ᵥ (Emat i j *ᵥ x)))) := fun i j => by
    unfold Frozen.Core.TV
    rw [C.hnX, inner_zero_left, zero_div, add_zero, Hinv_X, inner_eq, ofLp_HiX, ofLp_apply, C.hMX,
      mat_clm, smul_mulVec, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
      ← hc_sqrt (κ := κ)]
    ring
  have hψ : ∀ l, m.TV θ (C.e.symm (Sum.inr l)) = 1 / 2 * (C.w l ⬝ᵥ (G *ᵥ C.w l)) := fun l => by
    unfold Frozen.Core.TV
    rw [C.hMψ, zero_apply, inner_zero_left, zero_div, neg_zero, zero_add, C.hnψ,
      Hinv_X, inner_eq, ofLp_HiX, ofLp_toLp]
    ring
  have hS : ⟪m.S0 (m.X θ), m.X θ⟫ = -(x ⬝ᵥ (bd C.χ0R ((nR / pR) • C.χ0L) *ᵥ x)) := by
    rw [inner_eq, ofLp_apply, C.hS0, mat_clm, neg_mulVec, neg_dotProduct, dotProduct_comm]
  have hW : trace (Wmat x * G) = pR⁻¹ * ∑ i, ∑ j, (Emat i j *ᵥ x) ⬝ᵥ (G *ᵥ (Emat i j *ᵥ x)) := by
    simp only [Wmat, Matrix.smul_mul, trace_smul, Matrix.sum_mul, trace_sum, trace_vmv, smul_eq_mul]
  have hQ : trace (bd C.QR ((nR / pR) • C.QL) * G) = ∑ l, C.w l ⬝ᵥ (G *ᵥ C.w l) := by
    rw [← C.hw, Matrix.sum_mul, trace_sum]; simp_rw [trace_vmv]
  simp_rw [hX, hψ]
  rw [hS, hW, hQ]
  simp only [Finset.mul_sum]
  ring

/-- **`prop:V`, second form, pointwise**: `RHSV = n c⋆ − (n/2)[tr(Δ_R δχ_L) + tr(Δ_L δχ_R)] − ½tr(𝓡H⁻¹)`. -/
theorem RHSV_eq {m : Frozen.Model Sp N} (C : Coords m Λ) (Q : Consts ι κ) (θ : Frozen.Par N) :
    m.RHSV θ = nR * cstar C -
      nR / 2 * (trace (dΓR C (ofLp (m.X θ)) * dχL C (𝔾[m] θ)) +
        trace (dΓL C (ofLp (m.X θ)) * dχR C (𝔾[m] θ))) -
      trace (Rmat pR (ofLp (m.X θ)) * 𝔾[m] θ) / 2 := by
  have hn : nR ≠ 0 := (nR_pos Q).ne'
  have hp : pR ≠ 0 := (pR_pos Q).ne'
  set x := ofLp (m.X θ)
  set G := 𝔾[m] θ
  rw [RHSV_mat C θ, Est.Wmat_eq hn, Matrix.add_mul, trace_add, trace_bd_mul_χ hn hp,
    trace_bd_mul_χ hn hp, quad_bd_Γ hn hp]
  simp only [Matrix.smul_mul, trace_smul, smul_eq_mul]
  have e1 : ΓL x = C.QL + dΓL C x := by simp [dΓL]
  have e2 : ΓR x = C.QR + dΓR C x := by simp [dΓR]
  have e3 : χL G = C.χ0L + dχL C G := by simp [dχL]
  have e4 : χR G = C.χ0R + dχR C G := by simp [dχR]
  rw [e1, e2, e3, e4]
  simp only [Matrix.mul_add, Matrix.add_mul, trace_add]
  rw [trace_mul_comm (dΓR C x) C.χ0L, trace_mul_comm (dΓL C x) C.χ0R, trace_mul_comm C.QR C.χ0L,
    trace_mul_comm C.QL C.χ0R]
  unfold cstar
  field_simp
  ring

/-! ### Bounds -/

local notation "γ" => gaussPi (N + 1)
local notation "θs" => Frozen.Core.thS

/-- The trace against `H⁻¹` as a linear functional. -/
noncomputable def trG (G : Matrix Ix Ix ℝ) : Matrix Ix Ix ℝ →ₗ[ℝ] ℝ where
  toFun A := trace (A * G)
  map_add' A B := by simp [Matrix.add_mul, trace_add]
  map_smul' c A := by simp [Matrix.smul_mul, trace_smul]

/-- `|RHSV − n c⋆| ≤ p ‖δχ‖‖Δ‖ + k α Z⁴/μ` pointwise. -/
theorem abs_RHSV_sub_le {m : Frozen.Model Sp N} {C : Coords m Λ} {Q : Consts ι κ} (H : MHyps C Q)
    (θ : Frozen.Par N) :
    |m.RHSV θ - nR * cstar C| ≤ pR * eχ C (𝔾[m] θ) * eΔ C (ofLp (m.X θ)) +
      Q.μ⁻¹ * kR * Q.α * (1 + ‖m.X θ‖ / Real.sqrt nR) ^ 4 := by
  have hn := nR_pos Q
  have hp := pR_pos Q
  have hμ : 0 < Q.μ := Q.hμ
  set x := ofLp (m.X θ)
  set G := 𝔾[m] θ
  have hG : OpLe G Q.μ⁻¹ := by rw [H.hμ]; exact opLe_mat (m.norm_HiX_le θ)
  -- the 𝓡-term
  have hφ : ∀ a b : Ix → ℝ, |trG G (vecMulVec a b)| ≤ Q.μ⁻¹ * vn a * vn b := fun a b => by
    show |trace (vecMulVec a b * G)| ≤ _
    rw [trace_vmv]
    refine (Est.abs_dot_le b (G *ᵥ a)).trans ?_
    have := hG a
    have := Est.vn_nonneg b
    nlinarith
  have hR := Est.phi_R_le (trG G) (inv_nonneg.2 hμ.le) hp hφ x
  change |trace (Rmat pR x * G)| ≤ _ at hR
  obtain ⟨-, e2, hZ⟩ := Z_facts Q ‖m.X θ‖ (norm_nonneg _)
  set Z := 1 + ‖m.X θ‖ / Real.sqrt nR
  have hZ24 : Z ^ 2 ≤ Z ^ 4 := pow_le_pow_right₀ hZ (by norm_num)
  have hvx : vn x = ‖m.X θ‖ := vn_ofLp _
  have hR' : |trace (Rmat pR x * G)| / 2 ≤ Q.μ⁻¹ * kR * Q.α * Z ^ 4 := by
    rw [hvx] at hR
    have hx2 : ‖m.X θ‖ ^ 2 / pR ≤ Q.α * Z ^ 4 := by
      rw [div_le_iff₀ hp, ← np_eq Q]
      calc ‖m.X θ‖ ^ 2 ≤ nR * Z ^ 4 := e2.trans (mul_le_mul_of_nonneg_left hZ24 hn.le)
        _ = nR / pR * Z ^ 4 * pR := by field_simp
    have hk : 0 ≤ Q.μ⁻¹ * kR := by positivity
    calc |trace (Rmat pR x * G)| / 2 ≤ 2 * Q.μ⁻¹ * kR * ‖m.X θ‖ ^ 2 / pR / 2 := by gcongr
      _ = Q.μ⁻¹ * kR * (‖m.X θ‖ ^ 2 / pR) := by ring
      _ ≤ Q.μ⁻¹ * kR * (Q.α * Z ^ 4) := mul_le_mul_of_nonneg_left hx2 hk
      _ = _ := by ring
  -- the bilinear term
  set u1 := fro (dχR C G); set u2 := fro (dχL C G)
  set v1 := fro (dΓR C x); set v2 := fro (dΓL C x)
  have hu1 : 0 ≤ u1 := Est.fro_nonneg _; have hu2 : 0 ≤ u2 := Est.fro_nonneg _
  have hv1 : 0 ≤ v1 := Est.fro_nonneg _; have hv2 : 0 ≤ v2 := Est.fro_nonneg _
  have b1 := abs_trace_mul_le (dΓR C x) (dχL C G)
  have b2 := abs_trace_mul_le (dΓL C x) (dχR C G)
  have hexp : pR * eχ C G * eΔ C x =
      pR * u1 * v1 + nR * (u1 * v2) + nR * (u2 * v1) + nR * (nR / pR) * (u2 * v2) := by
    simp only [eχ, eΔ, u1, u2, v1, v2]; field_simp; ring
  have hB : nR / 2 * (|trace (dΓR C x * dχL C G)| + |trace (dΓL C x * dχR C G)|) ≤
      pR * eχ C G * eΔ C x := by
    rw [hexp]
    have : 0 ≤ nR / pR := by positivity
    have h1 : 0 ≤ pR * u1 * v1 := by positivity
    have h2 : 0 ≤ nR * (nR / pR) * (u2 * v2) := by positivity
    have h3 : 0 ≤ nR * (u1 * v2) := by positivity
    have h4 : 0 ≤ nR * (u2 * v1) := by positivity
    nlinarith [mul_le_mul_of_nonneg_left b1 hn.le, mul_le_mul_of_nonneg_left b2 hn.le]
  rw [RHSV_eq C Q θ]
  have : nR * cstar C - nR / 2 * (trace (dΓR C x * dχL C G) + trace (dΓL C x * dχR C G)) -
      trace (Rmat pR x * G) / 2 - nR * cstar C =
      -(nR / 2 * (trace (dΓR C x * dχL C G) + trace (dΓL C x * dχR C G))) +
        -(trace (Rmat pR x * G) / 2) := by ring
  rw [this]
  refine (abs_add_le _ _).trans ?_
  rw [abs_neg, abs_neg, abs_mul, abs_of_pos (by positivity : (0:ℝ) < nR / 2), abs_div, abs_two]
  have := abs_add_le (trace (dΓR C x * dχL C G)) (trace (dΓL C x * dχR C G))
  nlinarith [mul_le_mul_of_nonneg_left this (by positivity : (0:ℝ) ≤ nR / 2)]

/-- `s ↦ RHSV(θ_s)` is integrable for `s ∈ (0,1)`. -/
lemma int_RHSV (m : Frozen.Model Sp N) {s : ℝ} (hs : s ∈ Set.Ioo (0:ℝ) 1) :
    Integrable (fun g => m.RHSV (θs s g)) γ := by
  set a := Real.sqrt s
  set b := Real.sqrt (1 - s)
  have ha : 0 < a := Real.sqrt_pos.2 hs.1
  have hb : 0 < b := Real.sqrt_pos.2 (by linarith [hs.2])
  set α := 1 / (2 * a)
  set β := -(1 / (2 * b))
  have hα : α * a = 1 / 2 := by simp only [α]; field_simp
  have hβ : β * b = -1 / 2 := by simp only [β]; field_simp
  have hS : PolyGrowth (fun z : Sp => ⟪m.S0 z, z⟫ / 2) := by
    refine ((polyGrowth_norm.pow 2).const_mul (‖m.S0‖ / 2)).of_le fun z => ?_
    rw [abs_div, abs_two]
    have := (abs_real_inner_le_norm (m.S0 z) z).trans
      (mul_le_mul_of_nonneg_right (m.S0.le_opNorm z) (norm_nonneg z))
    have h0 := norm_nonneg m.S0
    calc |⟪m.S0 z, z⟫| / 2 ≤ ‖m.S0‖ * ‖z‖ * ‖z‖ / 2 := by gcongr
      _ = _ := by ring
  have hcX : Continuous fun g => m.X (Frozen.Core.th a b g) :=
    m.contDiff_X.continuous.comp (Frozen.Core.continuous_th _ _)
  have i1 : Integrable (fun g => ∑ c, m.Gd α β a b c g) γ :=
    integrable_finsetSum _ fun c _ =>
      (m.pg_Gd α β a b c).integrable (m.continuous_Gd α β a b c).aestronglyMeasurable
  have i2 : Integrable (fun g => ⟪m.S0 (m.X (Frozen.Core.th a b g)), m.X (Frozen.Core.th a b g)⟫ / 2) γ :=
    (m.pg_comp_X a b hS).integrable
      ((((m.S0.continuous.comp hcX).inner hcX)).div_const 2).aestronglyMeasurable
  refine (i1.sub i2).congr (Filter.Eventually.of_forall fun g => ?_)
  show (∑ c, m.Gd α β a b c g) - _ = _
  simp only [Frozen.Core.RHSV, Frozen.Core.thS]
  rw [sum_congr rfl fun c _ => m.Gd_eq α β a b hα hβ c g]

/-- `|E RHSV(s) − n c⋆| ≤ p (E‖δχ‖²)^{1/2}(E‖Δ‖²)^{1/2} + kαM₄/μ`. -/
theorem E_RHSV_le [Nonempty K] {m : Frozen.Model Sp N} {C : Coords m Λ} {Q : Consts ι κ}
    (H : MHyps C Q) {c₀ : ℝ} (hc₀ : 0 ≤ c₀) (hf0 : ‖m.gf 0‖ ≤ c₀ * Real.sqrt nR)
    {s : ℝ} (hs : s ∈ Set.Ioo (0:ℝ) 1) :
    |∫ g, m.RHSV (θs s g) ∂γ - nR * cstar C| ≤
      pR * (Real.sqrt (∫ g, eχ C (𝔾[m] (θs s g)) ^ 2 ∂γ) *
        Real.sqrt (∫ g, eΔ C (ofLp (m.X (θs s g))) ^ 2 ∂γ)) +
      Q.μ⁻¹ * kR * Q.α * Frozen.Model.M4 m.μ c₀ (trace C.QR + trace C.QL) := by
  have hn := nR_pos Q
  have hp := pR_pos Q
  have hμ : 0 < Q.μ := Q.hμ
  obtain ⟨a⟩ := (inferInstance : Nonempty K)
  have H' := hyps_obs H a a 0
  have hχ : MemLp (fun g => eχ C (𝔾[m] (θs s g))) 2 γ :=
    memLp_of_pg (continuous_δχ H' s) (pg_δχ H' s)
  have hΔ : MemLp (fun g => eΔ C (ofLp (m.X (θs s g)))) 2 γ :=
    memLp_of_pg (continuous_δΔ H' s) (pg_δΔ H' s)
  have hχ0 : ∀ g, 0 ≤ eχ C (𝔾[m] (θs s g)) := fun g =>
    add_nonneg (Est.fro_nonneg _) (mul_nonneg (by positivity) (Est.fro_nonneg _))
  have hΔ0 : ∀ g, 0 ≤ eΔ C (ofLp (m.X (θs s g))) := fun g =>
    add_nonneg (Est.fro_nonneg _) (mul_nonneg (by positivity) (Est.fro_nonneg _))
  have hprod : Integrable (fun g => eχ C (𝔾[m] (θs s g)) * eΔ C (ofLp (m.X (θs s g)))) γ :=
    hχ.integrable_mul hΔ
  have hZ := int_Z4 m s nR
  have hT : Tv m.nv ≤ (trace C.QR + trace C.QL) * nR := by rw [Tv_eq C (Q := Q), mul_comm]
  have hM := m.apriori4 hn hc₀ hf0 hT (Set.Ioo_subset_Icc_self hs)
  have hH := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := γ) Real.HolderConjugate.two_two
    (Filter.Eventually.of_forall hχ0) (Filter.Eventually.of_forall hΔ0)
    (by simpa using hχ) (by simpa using hΔ)
  simp only [Real.rpow_two] at hH
  rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow] at hH
  have hint := int_RHSV m hs
  have hbd : Integrable (fun g => pR * eχ C (𝔾[m] (θs s g)) * eΔ C (ofLp (m.X (θs s g))) +
      Q.μ⁻¹ * kR * Q.α * (1 + ‖m.X (θs s g)‖ / Real.sqrt nR) ^ 4) γ := by
    refine Integrable.add ?_ (hZ.const_mul _)
    exact (hprod.const_mul pR).congr (Filter.Eventually.of_forall fun g => by
      beta_reduce; exact (mul_assoc _ _ _).symm)
  have hk : 0 ≤ Q.μ⁻¹ * kR * Q.α := by have := Q.hα; positivity
  calc |∫ g, m.RHSV (θs s g) ∂γ - nR * cstar C| = |∫ g, (m.RHSV (θs s g) - nR * cstar C) ∂γ| := by
        rw [integral_sub hint (integrable_const _)]; simp
    _ ≤ ∫ g, |m.RHSV (θs s g) - nR * cstar C| ∂γ := abs_integral_le_integral_abs
    _ ≤ ∫ g, (pR * eχ C (𝔾[m] (θs s g)) * eΔ C (ofLp (m.X (θs s g))) +
          Q.μ⁻¹ * kR * Q.α * (1 + ‖m.X (θs s g)‖ / Real.sqrt nR) ^ 4) ∂γ :=
        integral_mono (hint.sub (integrable_const _)).abs hbd fun g => abs_RHSV_sub_le H _
    _ = pR * ∫ g, eχ C (𝔾[m] (θs s g)) * eΔ C (ofLp (m.X (θs s g))) ∂γ +
          Q.μ⁻¹ * kR * Q.α * ∫ g, (1 + ‖m.X (θs s g)‖ / Real.sqrt nR) ^ 4 ∂γ := by
        rw [integral_add ((hprod.const_mul pR).congr (Filter.Eventually.of_forall fun g => by
            beta_reduce; exact (mul_assoc _ _ _).symm)) (hZ.const_mul _),
          ← integral_const_mul, ← integral_const_mul]
        simp only [mul_assoc]
    _ ≤ _ := by gcongr

/-! ### The value bound -/

/-- **`thm:main`, second display, in Paper I's model**: under the hypotheses of
`frozen_comparison_full`, for any `f` with `∇f = m.gf` and polynomial growth,
`|E V(1) − E V(0) − n c⋆| ≤ C` with `C = C_v² e^{2K}/α + kαM₄/μ` independent of `n`. -/
theorem frozen_value [Nonempty K] {m : Frozen.Model Sp N} {C : Coords m Λ}
    {Q : Consts ι κ} (H : MHyps C Q) {c₀ : ℝ} (hc₀ : 0 ≤ c₀) (hf0 : ‖m.gf 0‖ ≤ c₀ * Real.sqrt nR)
    (h0 : βv C 0 = 0) {f : Sp → ℝ} (hf : ∀ z, HasFDerivAt f (innerSL ℝ (m.gf z)) z)
    (pf : PolyGrowth f) :
    let M := Frozen.Model.M4 m.μ c₀ (trace C.QR + trace C.QL)
    let V := (KΦ C Q + KΨ C Q) * M
    let Kb := Kc Q K M M (Cvar Q K V)
    |∫ g, m.Ω f (θs 1 g) (m.X (θs 1 g)) ∂γ - ∫ g, m.Ω f (θs 0 g) (m.X (θs 0 g)) ∂γ - nR * cstar C| ≤
      Cvar Q K V ^ 2 * Real.exp Kb ^ 2 / Q.α + Q.μ⁻¹ * kR * Q.α * M := by
  intro M V Kb
  have hn := nR_pos Q
  have hp := pR_pos Q
  have hα := Q.hα
  have hM0 : 0 ≤ M := by
    have := m.hμ
    simp only [M, Frozen.Model.M4]
    have : 0 ≤ (1 + c₀ / m.μ) := by positivity
    positivity
  have hV : 0 ≤ V := mul_nonneg (add_nonneg (KΦ_nonneg C Q) (KΨ_nonneg C Q)) hM0
  have hCv : 0 ≤ Cvar Q K V := by unfold Cvar; positivity
  have hKb : 0 ≤ Kb := by
    obtain ⟨a1, b1, c1, a2, b2, c2⟩ := Est.Frozen.consts_nonneg (K := K) (Q := Q)
    simp only [Kb, Kc]; have := Real.sqrt_nonneg M; positivity
  have hsi : 0 ≤ Q.s⁻¹ := inv_nonneg.2 (Real.sqrt_nonneg _)
  refine value_increment (m.continuousOn_EV hf pf) (fun s hs => m.prop_V hf pf hs.1 hs.2)
    fun s hs => ?_
  have hs' := Set.Ioo_subset_Icc_self hs
  -- the first display at `s`
  have hβ : ‖βv C s‖ + Q.s⁻¹ ≤ Real.exp Kb * Q.s⁻¹ := by
    have h1 := frozen_comparison_full H hc₀ hf0 h0 s hs'
    have h2 : Real.exp (Kb * s) ≤ Real.exp Kb :=
      Real.exp_le_exp.2 (by nlinarith [hs.2, hs.1])
    have h1' : ‖βv C s‖ ≤ Q.s⁻¹ * (Real.exp (Kb * s) - 1) := h1
    nlinarith
  have hvar : ∀ i : Fin 4 × K × K,
      ∫ g, ent m i (θs s g) ^ 2 ∂γ - (∫ g, ent m i (θs s g) ∂γ) ^ 2 ≤ V / nR := fun i => by
    have := var_ent H (g4_of_coords H) hc₀ hf0 hs' i
    simpa [V, M, mul_div_assoc] using this
  have hE1 : Real.sqrt (∫ g, eχ C (𝔾[m] (θs s g)) ^ 2 ∂γ) ≤ Cvar Q K V * (Real.exp Kb * Q.s⁻¹) :=
    (combined_aux C s hV 3 2 hvar (D := fun θ => eχ C (𝔾[m] θ)) (fun θ => rfl)
      ((continuous_eχ C).comp (continuous_G s))).trans (mul_le_mul_of_nonneg_left hβ hCv)
  have hE2 : Real.sqrt (∫ g, eΔ C (ofLp (m.X (θs s g))) ^ 2 ∂γ) ≤
      Cvar Q K V * (Real.exp Kb * Q.s⁻¹) :=
    (combined_aux C s hV 1 0 hvar (D := fun θ => eΔ C (ofLp (m.X θ))) (fun θ => rfl)
      ((continuous_eΔ C).comp (continuous_x s))).trans (mul_le_mul_of_nonneg_left hβ hCv)
  have hmain := E_RHSV_le H hc₀ hf0 hs
  have hsq : Q.s⁻¹ ^ 2 = nR⁻¹ := by
    show (Real.sqrt nR)⁻¹ ^ 2 = nR⁻¹
    rw [inv_pow, Real.sq_sqrt hn.le]
  have hpn : pR * nR⁻¹ = Q.α⁻¹ := by rw [← np_eq Q]; field_simp
  have hprod : pR * (Real.sqrt (∫ g, eχ C (𝔾[m] (θs s g)) ^ 2 ∂γ) *
      Real.sqrt (∫ g, eΔ C (ofLp (m.X (θs s g))) ^ 2 ∂γ)) ≤
      Cvar Q K V ^ 2 * Real.exp Kb ^ 2 / Q.α := by
    calc _ ≤ pR * ((Cvar Q K V * (Real.exp Kb * Q.s⁻¹)) * (Cvar Q K V * (Real.exp Kb * Q.s⁻¹))) := by
          have := (Real.sqrt_nonneg _).trans hE1
          gcongr
      _ = Cvar Q K V ^ 2 * Real.exp Kb ^ 2 * (pR * Q.s⁻¹ ^ 2) := by ring
      _ = _ := by rw [hsq, hpn, div_eq_mul_inv]
  have hμM : Q.μ⁻¹ * kR * Q.α * Frozen.Model.M4 m.μ c₀ (trace C.QR + trace C.QL) =
      Q.μ⁻¹ * kR * Q.α * M := rfl
  linarith

/-- `frozen_value` with the first display as a hypothesis `‖β(s)‖ + n^{-1/2} ≤ E n^{-1/2}`. -/
theorem frozen_valueE [Nonempty K] {m : Frozen.Model Sp N} {C : Coords m Λ}
    {Q : Consts ι κ} (H : MHyps C Q) {c₀ : ℝ} (hc₀ : 0 ≤ c₀) (hf0 : ‖m.gf 0‖ ≤ c₀ * Real.sqrt nR)
    {Eb : ℝ} (hB : ∀ s ∈ Set.Icc (0:ℝ) 1, ‖βv C s‖ + Q.s⁻¹ ≤ Eb * Q.s⁻¹) {f : Sp → ℝ} (hf : ∀ z, HasFDerivAt f (innerSL ℝ (m.gf z)) z)
    (pf : PolyGrowth f) :
    let M := Frozen.Model.M4 m.μ c₀ (trace C.QR + trace C.QL)
    let V := (KΦ C Q + KΨ C Q) * M
    |∫ g, m.Ω f (θs 1 g) (m.X (θs 1 g)) ∂γ - ∫ g, m.Ω f (θs 0 g) (m.X (θs 0 g)) ∂γ - nR * cstar C| ≤
      Cvar Q K V ^ 2 * Eb ^ 2 / Q.α + Q.μ⁻¹ * kR * Q.α * M := by
  intro M V
  have hn := nR_pos Q
  have hp := pR_pos Q
  have hα := Q.hα
  have hM0 : 0 ≤ M := by
    have := m.hμ
    simp only [M, Frozen.Model.M4]
    have : 0 ≤ (1 + c₀ / m.μ) := by positivity
    positivity
  have hV : 0 ≤ V := mul_nonneg (add_nonneg (KΦ_nonneg C Q) (KΨ_nonneg C Q)) hM0
  have hCv : 0 ≤ Cvar Q K V := by unfold Cvar; positivity
  have hsi : 0 ≤ Q.s⁻¹ := inv_nonneg.2 (Real.sqrt_nonneg _)
  refine value_increment (m.continuousOn_EV hf pf) (fun s hs => m.prop_V hf pf hs.1 hs.2)
    fun s hs => ?_
  have hs' := Set.Ioo_subset_Icc_self hs
  -- the first display at `s`
  have hβ : ‖βv C s‖ + Q.s⁻¹ ≤ Eb * Q.s⁻¹ := hB s hs'
  have hvar : ∀ i : Fin 4 × K × K,
      ∫ g, ent m i (θs s g) ^ 2 ∂γ - (∫ g, ent m i (θs s g) ∂γ) ^ 2 ≤ V / nR := fun i => by
    have := var_ent H (g4_of_coords H) hc₀ hf0 hs' i
    simpa [V, M, mul_div_assoc] using this
  have hE1 : Real.sqrt (∫ g, eχ C (𝔾[m] (θs s g)) ^ 2 ∂γ) ≤ Cvar Q K V * (Eb * Q.s⁻¹) :=
    (combined_aux C s hV 3 2 hvar (D := fun θ => eχ C (𝔾[m] θ)) (fun θ => rfl)
      ((continuous_eχ C).comp (continuous_G s))).trans (mul_le_mul_of_nonneg_left hβ hCv)
  have hE2 : Real.sqrt (∫ g, eΔ C (ofLp (m.X (θs s g))) ^ 2 ∂γ) ≤
      Cvar Q K V * (Eb * Q.s⁻¹) :=
    (combined_aux C s hV 1 0 hvar (D := fun θ => eΔ C (ofLp (m.X θ))) (fun θ => rfl)
      ((continuous_eΔ C).comp (continuous_x s))).trans (mul_le_mul_of_nonneg_left hβ hCv)
  have hmain := E_RHSV_le H hc₀ hf0 hs
  have hsq : Q.s⁻¹ ^ 2 = nR⁻¹ := by
    show (Real.sqrt nR)⁻¹ ^ 2 = nR⁻¹
    rw [inv_pow, Real.sq_sqrt hn.le]
  have hpn : pR * nR⁻¹ = Q.α⁻¹ := by rw [← np_eq Q]; field_simp
  have hprod : pR * (Real.sqrt (∫ g, eχ C (𝔾[m] (θs s g)) ^ 2 ∂γ) *
      Real.sqrt (∫ g, eΔ C (ofLp (m.X (θs s g))) ^ 2 ∂γ)) ≤
      Cvar Q K V ^ 2 * Eb ^ 2 / Q.α := by
    calc _ ≤ pR * ((Cvar Q K V * (Eb * Q.s⁻¹)) * (Cvar Q K V * (Eb * Q.s⁻¹))) := by
          have := (Real.sqrt_nonneg _).trans hE1
          gcongr
      _ = Cvar Q K V ^ 2 * Eb ^ 2 * (pR * Q.s⁻¹ ^ 2) := by ring
      _ = _ := by rw [hsq, hpn, div_eq_mul_inv]
  have hμM : Q.μ⁻¹ * kR * Q.α * Frozen.Model.M4 m.μ c₀ (trace C.QR + trace C.QL) =
      Q.μ⁻¹ * kR * Q.α * M := rfl
  linarith

end FrozenCGMT.Bridge
