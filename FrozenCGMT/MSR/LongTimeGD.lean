/-
**`thm:longtime` and `prop:Scrit` for gradient descent, with all inputs proved.**

Setting: the trajectory `w_t` of `MSR/GDLimit` on the space `Ωg = (y, w₀, G)`, `X = G/√p`, with `p = q_k → ∞` and
`n = αp` (`SizesQ`). `T₀` is fixed.

* `pg_le_gauss`: an event on the Gaussian vector of `lem:gedge`/`lem:opnorm` that only depends on the matrix
  coordinates has at least the probability of the corresponding event on `Ωg` (for arbitrary sets).
* `gΦ`, `hΦ`: `∇Φ` and `∇²Φ`; `wv_succ`: `w_{t+1} = w_t - η∇Φ(w_t)`.
* `gD2`: `(g_t^DMFT)² = η⁻² E_DMFT(w_{t+1} - w_t)²`. **`grad_conv`: `g_t² = p⁻¹‖∇Φ(w_t)‖² → (g_t^DMFT)²`** in
  probability.
* `lawAt`: the DMFT law of `w_t`. `emp_conv`: the empirical law of `w_t` converges weakly to it.
* **`scrit_gd`**: `prop:Scrit`. `AO*(ν^♭) > μ` with `ν = r''_#(DMFT law of w_{T₀})` implies (S).
* **`longtime_gd_i`**: `thm:longtime`(i) from (S) and `g^DMFT_{T₀} < μϱ`.
* **`longtime_gd`**: `thm:longtime`(ii)-(iii): the DMFT laws `L_T` of `(w_0, w_T)` converge in `W₂` at rate
  `ϱ(1-ημ)^{T-T₀}`, the empirical law of `(w_{0,j}, w_{∞,j})` converges in `W₂` to the limit `L_∞`, and the averages
  of continuous `ζ` of quadratic growth converge.
* **`longtime_gd_scrit`**: both conditions at time `T₀` are conditions on the DMFT.
-/
import FrozenCGMT.MSR.GDLimit
import FrozenCGMT.LongTime.Concrete
import FrozenCGMT.W2.Test

open Finset RealInnerProductSpace FrozenCGMT.Gauss MeasureTheory WithLp ProbabilityTheory Filter Topology Metric
open FrozenCGMT.LongTime FrozenCGMT.Bridge
open scoped ENNReal

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000

namespace FrozenCGMT.MSR

/-! ### The Gaussian vector -/

/-- Selecting coordinates preserves products of standard Gaussian laws. -/
theorem mp_sel {σ τ : Type*} [Fintype σ] [Fintype τ] {e : τ → σ} (he : Function.Injective e) :
    MeasurePreserving (fun (g : σ → ℝ) (t : τ) => g (e t)) (Measure.pi fun _ : σ => gaussianReal 0 1)
      (Measure.pi fun _ : τ => gaussianReal 0 1) := by
  refine ⟨measurable_pi_iff.2 fun t => measurable_pi_apply (e t), ?_⟩
  have h0 : iIndepFun (fun (c : σ) (g : σ → ℝ) => g c) (Measure.pi fun _ : σ => gaussianReal 0 1) :=
    iIndepFun_pi (μ := fun _ : σ => gaussianReal 0 1) (X := fun _ x => x) fun _ => aemeasurable_id
  have h1 := h0.precomp he
  have h2 := (iIndepFun_iff_map_fun_eq_pi_map fun t => (measurable_pi_apply (e t)).aemeasurable).1 h1
  refine h2.trans ?_
  congr 1
  funext t
  exact (measurePreserving_eval (fun _ : σ => gaussianReal 0 1) (e t)).map_eq

section Vec

variable {n p : ℕ}

/-- The matrix coordinates of the Gaussian vector of `lem:gedge`. -/
def jG (ij : Fin n × Fin p) : Fin (n * p + p + n + 1) := iG ij.1 ij.2

lemma jG_inj : Function.Injective (jG (n := n) (p := p)) := fun a b h => by
  have h1 := Fin.castSucc_injective _ h
  have h2 := Fin.castAdd_injective _ _ h1
  have h3 := Fin.castAdd_injective _ _ h2
  exact finProdFinEquiv.injective h3

/-- A Gaussian vector with the matrix `G`. The other coordinates are zero. -/
noncomputable def xg (G : Fin n × Fin p → ℝ) : Fin (n * p + p + n + 1) → ℝ := Function.extend jG G 0

lemma xg_iG (G : Fin n × Fin p → ℝ) (i : Fin n) (j : Fin p) : xg G (iG i j) = G (i, j) :=
  jG_inj.extend_apply G 0 (i, j)

/-- Events that only depend on the matrix coordinates. No measurability is needed. -/
theorem xg_le (B : Set (Fin (n * p + p + n + 1) → ℝ))
    (hB : ∀ x x', (∀ i j, x (iG i j) = x' (iG i j)) → x ∈ B → x' ∈ B) :
    (Measure.pi fun _ : Fin n × Fin p => gaussianReal 0 1) {G | xg G ∈ B} ≤ gaussPi (n * p + p + n + 1) B := by
  classical
  let N := n * p + p + n + 1
  let σ : Fin N → (Fin n × Fin p) ⊕ Fin N := fun k =>
    if h : ∃ ij, jG ij = k then Sum.inl h.choose else Sum.inr k
  have hσ : Function.Injective σ := fun k l h => by
    simp only [σ] at h
    split_ifs at h with h1 h2 h2
    · rw [← h1.choose_spec, ← h2.choose_spec, Sum.inl_injective h]
    · exact Sum.inr_injective h
  have h1 := (measurePreserving_sumPiEquivProdPi_symm
    (fun _ : (Fin n × Fin p) ⊕ Fin N => gaussianReal 0 1))
  have h2 := (mp_sel hσ).comp h1
  set e : ((Fin n × Fin p → ℝ) × (Fin N → ℝ)) → (Fin N → ℝ) :=
    (fun (g : (Fin n × Fin p) ⊕ Fin N → ℝ) (t : Fin N) => g (σ t)) ∘
      (MeasurableEquiv.sumPiEquivProdPi (fun _ : (Fin n × Fin p) ⊕ Fin N => ℝ)).symm with he
  have hc : ∀ a i j, e a (iG i j) = a.1 (i, j) := fun a i j => by
    have hx : ∃ ij : Fin n × Fin p, jG ij = iG i j := ⟨(i, j), rfl⟩
    have hs : σ (iG i j) = Sum.inl (i, j) := by
      simp only [σ]
      rw [dif_pos hx]
      exact congrArg Sum.inl (jG_inj hx.choose_spec)
    show (MeasurableEquiv.sumPiEquivProdPi (fun _ : (Fin n × Fin p) ⊕ Fin N => ℝ)).symm a (σ (iG i j)) = _
    rw [hs]
    rfl
  have hsub : ({G | xg G ∈ B} ×ˢ (Set.univ : Set (Fin N → ℝ))) ⊆ e ⁻¹' B := fun a ha =>
    hB _ _ (fun i j => by rw [xg_iG, hc]) ha.1
  calc (Measure.pi fun _ : Fin n × Fin p => gaussianReal 0 1) {G | xg G ∈ B}
      = ((Measure.pi fun _ : Fin n × Fin p => gaussianReal 0 1).prod
          (Measure.pi fun _ : Fin N => gaussianReal 0 1)) ({G | xg G ∈ B} ×ˢ Set.univ) := by
        rw [Measure.prod_prod, measure_univ, mul_one]
    _ ≤ ((Measure.pi fun _ : Fin n × Fin p => gaussianReal 0 1).prod
          (Measure.pi fun _ : Fin N => gaussianReal 0 1)) (e ⁻¹' B) := measure_mono hsub
    _ ≤ (((Measure.pi fun _ : Fin n × Fin p => gaussianReal 0 1).prod
          (Measure.pi fun _ : Fin N => gaussianReal 0 1)).map e) B :=
        Measure.le_map_apply h2.measurable.aemeasurable B
    _ = gaussPi N B := by rw [h2.map_eq]

end Vec

namespace GDPop

variable (D : GDPop)

/-- The same for events on `Ωg`. -/
theorem pg_le_gauss {n p : ℕ} (B : Set (Fin (n * p + p + n + 1) → ℝ))
    (hB : ∀ x x', (∀ i j, x (iG i j) = x' (iG i j)) → x ∈ B → x' ∈ B) :
    (D.Pg (Fin n) (Fin p)).real {ω | xg ω.2 ∈ B} ≤ (gaussPi (n * p + p + n + 1)).real B := by
  have := D.pL
  have := D.pR
  refine ENNReal.toReal_mono (measure_ne_top _ _) ?_
  have e : {ω : Ωg (Fin n) (Fin p) | xg ω.2 ∈ B} = Set.univ ×ˢ {G | xg G ∈ B} := by ext ω; simp
  rw [e, Measure.prod_prod, measure_univ, one_mul]
  exact xg_le B hB

/-! ### The gradient and the Hessian -/

section Grad

variable {n p : ℕ}

/-- The iterate `w_t` as a vector. -/
noncomputable def wv (ω : Ωg (Fin n) (Fin p)) (t : ℕ) : EuclideanSpace ℝ (Fin p) :=
  WithLp.toLp 2 fun j => D.wt ω t j

/-- `∇Φ`, for `Φ(w) = Σ_i ℓ((Xw)_i; y_i) + Σ_j r(w_j)` (`hasFDerivAt_Φ`). -/
noncomputable def gΦ (ω : Ωg (Fin n) (Fin p)) : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p) :=
  Fc (xg ω.2) (1 / √p) (fun i => D.G.lp (ω.1.1 i)) D.G.rp

/-- `∇²Φ` (`hasFDerivAt_gΦ`). -/
noncomputable def hΦ (ω : Ωg (Fin n) (Fin p)) :
    EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin p) :=
  DFc (xg ω.2) (1 / √p) (fun i => deriv (D.G.lp (ω.1.1 i))) (deriv D.G.rp)

lemma zc_xg (ω : Ωg (Fin n) (Fin p)) (i : Fin n) (w : EuclideanSpace ℝ (Fin p)) :
    zc (xg ω.2) (1 / √p) i w = ∑ k, Xg ω i k * w k := by
  rw [zc, inner_grow, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [xg_iG, Xg, Fintype.card_fin]
  ring

/-- `∇Φ` is the gradient of `Φ`. -/
theorem hasFDerivAt_Φ (ω : Ωg (Fin n) (Fin p)) {ℓ : ℝ → ℝ → ℝ} {r : ℝ → ℝ}
    (hℓ : ∀ y t, HasDerivAt (ℓ y) (D.G.lp y t) t) (hr : ∀ t, HasDerivAt r (D.G.rp t) t)
    (w : EuclideanSpace ℝ (Fin p)) :
    HasFDerivAt (fun w : EuclideanSpace ℝ (Fin p) =>
      ∑ i, ℓ (ω.1.1 i) (∑ k, Xg ω i k * w k) + ∑ j, r (w j)) (innerSL ℝ (D.gΦ ω w)) w := by
  have h := hasFDerivAt_Φc (xg ω.2) (1 / √p) (ℓ1 := fun i => D.G.lp (ω.1.1 i)) (r1 := D.G.rp)
    (ℓ0 := fun i => ℓ (ω.1.1 i)) (r0 := r) (fun i t => hℓ _ t) hr w
  simp only [zc_xg] at h
  exact h

lemma hasDerivAt_lp (y t : ℝ) : HasDerivAt (D.G.lp y) (deriv (D.G.lp y) t) t :=
  ((D.G.hlp y).differentiable (by norm_num) t).hasDerivAt

lemma hasDerivAt_rp (t : ℝ) : HasDerivAt D.G.rp (deriv D.G.rp t) t :=
  (D.G.hrp.differentiable (by norm_num) t).hasDerivAt

theorem hasFDerivAt_gΦ (ω : Ωg (Fin n) (Fin p)) (w : EuclideanSpace ℝ (Fin p)) :
    HasFDerivAt (D.gΦ ω) (D.hΦ ω w) w :=
  hasFDerivAt_Fc _ _ (fun i t => D.hasDerivAt_lp _ t) D.hasDerivAt_rp w

lemma cont_drp : Continuous (deriv D.G.rp) := D.G.hrp.continuous_deriv (by norm_num)

lemma continuous_hΦ (ω : Ωg (Fin n) (Fin p)) : Continuous (D.hΦ ω) :=
  continuous_DFc _ _ (fun i => (D.G.hlp _).continuous_deriv (by norm_num)) D.cont_drp

/-- **Gradient descent on `Φ`.** -/
theorem wv_succ (ω : Ωg (Fin n) (Fin p)) (t : ℕ) : D.wv ω (t + 1) = D.wv ω t - D.G.η • D.gΦ ω (D.wv ω t) := by
  ext j
  have hF : D.gΦ ω (D.wv ω t) j = ∑ i, Xg ω i j * D.G.lp (ω.1.1 i) (∑ k, Xg ω i k * D.wt ω t k) +
      D.G.rp (D.wt ω t j) := by
    rw [← inner_ebas j (D.gΦ ω (D.wv ω t)), gΦ, Fc, inner_add_right, inner_sum, inner_sum]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [inner_smul_right, inner_ebas, zc_xg]
      show _ * xg ω.2 (iG i j) = _
      rw [xg_iG, Xg, Fintype.card_fin]
      simp only [wv]
      ring
    · rw [Finset.sum_eq_single j]
      · rw [inner_smul_right, inner_ebas]; simp [wv]
      · intro k _ hk
        rw [inner_smul_right, inner_ebas]; simp [hk.symm]
      · simp
  show D.wt ω (t + 1) j = D.wt ω t j - D.G.η * D.gΦ ω (D.wv ω t) j
  rw [hF, wt_succ]
  ring

end Grad

/-! ### Sizes -/

/-- `n = ⌈αp⌉`. -/
noncomputable def Nn (p : ℕ) : ℕ := ⌈D.α * p⌉₊

/-- The sizes `p = q_k → ∞`, with `αq_k` an integer, so `n = αp`. -/
structure SizesQ (q : ℕ → ℕ) : Prop where
  hα : 1 ≤ D.α
  pos : ∀ k, 0 < q k
  lim : Tendsto q atTop atTop
  hn : ∀ k, (D.Nn (q k) : ℝ) = D.α * q k

variable {D} {q : ℕ → ℕ}

lemma SizesQ.ratio (Z : D.SizesQ q) : Tendsto (fun p : ℕ => (D.Nn p : ℝ) / p) atTop (𝓝 D.α) :=
  (tendsto_nat_ceil_mul_div_atTop (zero_le_one.trans Z.hα)).comp tendsto_natCast_atTop_atTop

lemma SizesQ.grow (Z : D.SizesQ q) : D.Grow (fun k => Fin (D.Nn (q k))) (fun k => Fin (q k)) where
  hα := zero_lt_one.trans_le Z.hα
  hnp k := by simpa using Z.hn k
  hn := by
    simp only [Fintype.card_fin, Z.hn]
    exact (tendsto_natCast_atTop_atTop.comp Z.lim).const_mul_atTop (zero_lt_one.trans_le Z.hα)

lemma SizesQ.neκ (Z : D.SizesQ q) (k : ℕ) : Nonempty (Fin (q k)) := ⟨⟨0, Z.pos k⟩⟩

lemma SizesQ.neι (Z : D.SizesQ q) (k : ℕ) : Nonempty (Fin (D.Nn (q k))) := by
  refine ⟨⟨0, ?_⟩⟩
  have h : (0:ℝ) < D.Nn (q k) := by
    rw [Z.hn]
    exact mul_pos (zero_lt_one.trans_le Z.hα) (by exact_mod_cast Z.pos k)
  exact_mod_cast h

/-- The law on `Ωg` at step `k`. -/
noncomputable abbrev Pq (D : GDPop) (q : ℕ → ℕ) (k : ℕ) : Measure (Ωg (Fin (D.Nn (q k))) (Fin (q k))) :=
  D.Pg (Fin (D.Nn (q k))) (Fin (q k))

/-- `thm:nonconvex` for test functions of quadratic growth of the trajectory, as averages. -/
lemma avg_conv (Z : D.SizesQ q) {M : ℕ} (hM : 0 < M) {f : EuclideanSpace ℝ (Fin (M + 1)) → ℝ} {C : ℝ}
    (hf : Continuous f) (hC : 0 ≤ C) (hb : ∀ x, |f x| ≤ C * (1 + ‖x‖ ^ 2)) {t : ℝ} (ht : 0 < t) :
    Tendsto (fun k => (D.Pq q k).real {ω | t ≤ |(q k : ℝ)⁻¹ * ∑ j, f (D.tv M ω j) - ∫ x, f x ∂(D.dmft M)|})
      atTop (𝓝 0) := by
  have := Z.neκ
  have := Z.neι
  have h := (traj_weak Z.grow hM).2 f C hf hC hb t ht
  simp only [integral_empM, Fintype.card_fin] at h
  have h' := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h
  rw [ENNReal.toReal_zero] at h'
  exact h'

/-! ### The normalised gradient -/

variable (D) in
/-- `(g_t^DMFT)² = η⁻² E(w_{t+1} - w_t)²` under the DMFT law. -/
noncomputable def gD2 (t : ℕ) : ℝ :=
  ∫ y, (D.G.η⁻¹ * (y (Fin.last (t + 1)) - y (Fin.last t).castSucc)) ^ 2 ∂(D.dmft (t + 1))

/-- **`g_t² = p⁻¹‖∇Φ(w_t)‖²` converges to `(g_t^DMFT)²`** in probability. -/
theorem grad_conv (Z : D.SizesQ q) (hη : 0 < D.G.η) (T : ℕ) {t : ℝ} (ht : 0 < t) :
    Tendsto (fun k => (D.Pq q k).real {ω | t ≤ |(q k : ℝ)⁻¹ * ‖D.gΦ ω (D.wv ω T)‖ ^ 2 - D.gD2 T|})
      atTop (𝓝 0) := by
  have hb : ∀ y : EuclideanSpace ℝ (Fin (T + 1 + 1)),
      |(D.G.η⁻¹ * (y (Fin.last (T + 1)) - y (Fin.last T).castSucc)) ^ 2| ≤
        4 * (D.G.η⁻¹) ^ 2 * (1 + ‖y‖ ^ 2) := fun y => by
    have h1 : |y (Fin.last (T + 1))| ≤ ‖y‖ := PiLp.norm_apply_le y _
    have h2 : |y (Fin.last T).castSucc| ≤ ‖y‖ := PiLp.norm_apply_le y _
    have h3 : |y (Fin.last (T + 1)) - y (Fin.last T).castSucc| ≤ 2 * ‖y‖ := (abs_sub _ _).trans (by linarith)
    rw [abs_of_nonneg (sq_nonneg _), mul_pow]
    have h4 : (y (Fin.last (T + 1)) - y (Fin.last T).castSucc) ^ 2 ≤ 4 * (1 + ‖y‖ ^ 2) := by
      rw [← sq_abs]
      nlinarith [pow_le_pow_left₀ (abs_nonneg _) h3 2]
    calc _ ≤ D.G.η⁻¹ ^ 2 * (4 * (1 + ‖y‖ ^ 2)) := mul_le_mul_of_nonneg_left h4 (sq_nonneg _)
      _ = _ := by ring
  have h := avg_conv Z (Nat.succ_pos T)
    (f := fun y => (D.G.η⁻¹ * (y (Fin.last (T + 1)) - y (Fin.last T).castSucc)) ^ 2)
    (by fun_prop) (by positivity) hb ht
  refine h.congr fun k => ?_
  congr 1
  ext ω
  have e : ‖D.gΦ ω (D.wv ω T)‖ ^ 2 =
      ∑ j, (D.G.η⁻¹ * (D.tv (T + 1) ω j (Fin.last (T + 1)) - D.tv (T + 1) ω j (Fin.last T).castSucc)) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h1 : D.wt ω (T + 1) j = D.wt ω T j - D.G.η * D.gΦ ω (D.wv ω T) j :=
      congrArg (fun v : EuclideanSpace ℝ (Fin (q k)) => v j) (D.wv_succ ω T)
    show ‖D.gΦ ω (D.wv ω T) j‖ ^ 2 = (D.G.η⁻¹ * (D.wt ω (T + 1) j - D.wt ω T j)) ^ 2
    have h2 : D.G.η⁻¹ * (D.wt ω (T + 1) j - D.wt ω T j) = -D.gΦ ω (D.wv ω T) j := by
      rw [h1]
      field_simp
      ring
    rw [h2, Real.norm_eq_abs, sq_abs, neg_sq]
  simp only [Set.mem_setOf_eq, e]
  rfl

/-- `g_{T₀} ≤ μϱ` with probability tending to one, if `g^DMFT_{T₀} < μϱ`. -/
theorem grad_small (Z : D.SizesQ q) (hη : 0 < D.G.η) {T : ℕ} {c : ℝ} (hg : √(D.gD2 T) < c) :
    Tendsto (fun k => (D.Pq q k).real {ω | ¬ ‖D.gΦ ω (D.wv ω T)‖ ≤ c * √(q k)}) atTop (𝓝 0) := by
  have hc : 0 < c := (Real.sqrt_nonneg _).trans_lt hg
  have hlt : D.gD2 T < c ^ 2 := (Real.sqrt_lt' hc).1 hg
  refine squeeze_zero (fun _ => measureReal_nonneg) (fun k => measureReal_mono fun ω hω => ?_)
    (grad_conv Z hη T (sub_pos.2 hlt))
  have hp : (0:ℝ) < q k := by exact_mod_cast Z.pos k
  simp only [Set.mem_setOf_eq, not_le] at hω ⊢
  have h1 := pow_lt_pow_left₀ hω (by positivity) two_ne_zero
  rw [mul_pow, Real.sq_sqrt hp.le] at h1
  have h2 : c ^ 2 ≤ (q k : ℝ)⁻¹ * ‖D.gΦ ω (D.wv ω T)‖ ^ 2 := by
    rw [inv_mul_eq_div, le_div_iff₀ hp]; exact h1.le
  exact le_trans (by linarith) (le_abs_self _)

/-! ### The law of `w_t`, and `prop:Scrit` -/

variable (D) in
/-- The DMFT law of `w_t`. -/
noncomputable def lawAt (t : ℕ) : Measure ℝ := (D.dmft (t + 1)).map fun y => y (Fin.last t).castSucc

lemma meas_coord {m : ℕ} (i : Fin m) : Continuous fun y : EuclideanSpace ℝ (Fin m) => y i := by fun_prop

instance lawAt_prob (t : ℕ) : IsProbabilityMeasure (D.lawAt t) :=
  (Measure.isProbabilityMeasure_map_iff (meas_coord _).measurable.aemeasurable).2 inferInstance

/-- The empirical law of `w_t` converges weakly to `lawAt t`, in probability. -/
theorem emp_conv (Z : D.SizesQ q) (T : ℕ) (φ : ℝ → ℝ) (hφ : Continuous φ) (hb : ∀ t, 0 ≤ φ t ∧ φ t ≤ 1)
    (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun k => (D.Pq q k).real {ω | ε < |(q k : ℝ)⁻¹ * ∑ j, φ (D.wt ω T j) - ∫ t, φ t ∂(D.lawAt T)|})
      atTop (𝓝 0) := by
  have h := avg_conv Z (Nat.succ_pos T) (f := fun y => φ (y (Fin.last T).castSucc)) (C := 1)
    (hφ.comp (meas_coord _)) zero_le_one (fun x => by
      rw [abs_of_nonneg (hb _).1]
      have := (hb (x (Fin.last T).castSucc)).2
      nlinarith [sq_nonneg ‖x‖]) hε
  have e : ∫ t, φ t ∂(D.lawAt T) = ∫ y, φ (y (Fin.last T).castSucc) ∂(D.dmft (T + 1)) :=
    integral_map (meas_coord _).measurable.aemeasurable hφ.aestronglyMeasurable
  refine squeeze_zero (fun _ => measureReal_nonneg) (fun k => measureReal_mono fun ω hω => ?_) h
  simp only [Set.mem_setOf_eq, e] at hω ⊢
  exact hω.le

variable (D q) in
/-- **Hypothesis (S)**: with probability tending to one, `∇²Φ ≥ μ` on the ball of radius `ϱ√p` around `w_{T₀}`. -/
def HypS (T : ℕ) (ϱ μ : ℝ) : Prop :=
  Tendsto (fun k => (D.Pq q k).real {ω | ¬ ∀ w ∈ closedBall (D.wv ω T) (ϱ * √(q k)), ∀ v,
    μ * ‖v‖ ^ 2 ≤ ⟪D.hΦ ω w v, v⟫}) atTop (𝓝 0)

lemma quadH_congr {n p : ℕ} (s : ℝ) (d : Fin n → ℝ) (lam : Fin p → ℝ) {x x' : Fin (n * p + p + n + 1) → ℝ}
    (h : ∀ i j, x (iG i j) = x' (iG i j)) (v : Fin p → ℝ) : quadH s d lam x v = quadH s d lam x' v := by
  simp only [quadH, h]

/-- **`prop:Scrit` for gradient descent.** `ν = r''_#(DMFT law of w_{T₀})`. If `AO*(ν^♭) > μ`, then (S) holds. -/
theorem scrit_gd (Z : D.SizesQ q) {T : ℕ} {d0 μ a Λ L3 δ δ' ε' ϱ : ℝ} (hd0 : 0 < d0)
    (hℓ0 : ∀ y t, d0 ≤ deriv (D.G.lp y) t) (hL3 : 0 ≤ L3)
    (hL : ∀ s t, |deriv D.G.rp s - deriv D.G.rp t| ≤ L3 * |s - t|)
    (ha : ∀ t, -a ≤ deriv D.G.rp t) (hΛ : ∀ t, deriv D.G.rp t ≤ Λ) (hδ : 0 < δ) (hδ' : 0 < δ') (hε' : 0 < ε')
    (hc : (μ : EReal) < AOstar d0 D.α (-a) (Mcoup (flatMeasure ((D.lawAt T).map (deriv D.G.rp)) a (L3 * δ + δ')
      (by positivity : 0 ≤ (ϱ / δ) ^ 2 + ε')))) :
    D.HypS q T ϱ μ := by
  set ν := (D.lawAt T).map (deriv D.G.rp)
  have hκ : 0 ≤ (ϱ / δ) ^ 2 + ε' := by positivity
  have hm : flatMeasure ν a (L3 * δ + δ') hκ (Set.Iio (-a)) = 0 := flat_Iio ν a _ hκ
  have hΛf : cdf (flatMeasure ν a (L3 * δ + δ') hκ) Λ = 1 :=
    cdf_flat_top ν a _ hκ (by positivity) (cdf_map_top (D.lawAt T) hΛ D.cont_drp le_rfl) ((ha 0).trans (hΛ 0))
  have hG := (gedge_AO (flatMeasure ν a (L3 * δ + δ') hκ) D.Nn Z.hα hd0 hm hΛf hc Z.ratio).comp Z.lim
  have hLv := levy_event (D.lawAt T) (fun k => D.Pq q k) q (fun k ω j => D.wt ω T j) (emp_conv Z T) D.cont_drp
    ha hΛ hδ' hε'
  have hsum := hLv.add hG
  rw [zero_add] at hsum
  refine squeeze_zero (fun _ => measureReal_nonneg) (fun k => ?_) hsum
  set B : Set (Fin (D.Nn (q k) * q k + q k + D.Nn (q k) + 1) → ℝ) :=
    {x | ∃ lam : Fin (q k) → ℝ, (∀ j, lam j ≤ Λ) ∧ Dom (flatMeasure ν a (L3 * δ + δ') hκ) lam ∧
      ∃ v : Fin (q k) → ℝ, enrm v = 1 ∧ ∃ d : Fin (D.Nn (q k)) → ℝ, (∀ i, d0 ≤ d i) ∧
        quadH (1 / √(q k)) d lam x v < μ} with hBdef
  have hB : ∀ x x', (∀ i j, x (iG i j) = x' (iG i j)) → x ∈ B → x' ∈ B := by
    rintro x x' h ⟨lam, h1, h2, v, h3, d, h4, h5⟩
    exact ⟨lam, h1, h2, v, h3, d, h4, by rwa [← quadH_congr _ _ _ h]⟩
  refine le_trans ?_ (add_le_add_right (D.pg_le_gauss B hB) _)
  refine (measureReal_mono ?_).trans (measureReal_union_le _ _)
  intro ω hω
  by_contra hno
  simp only [Set.mem_union, not_or] at hno
  refine hω (hess_lower (deriv D.G.rp) (x := xg ω.2) (d0 := d0) (fun w v =>
    ⟨fun i => deriv (D.G.lp (ω.1.1 i)) (zc (xg ω.2) (1 / √(q k)) i w), fun i => hℓ0 _ _, DFc_quad _ _ _ _ w v⟩) ?_)
  exact scrit_det (D.lawAt T) (Z.pos k) hδ hL3 hL ha hΛ hε' (fun j => D.wt ω T j) (not_exists.1 hno.1) hno.2

/-! ### `thm:longtime`(i) -/

/-- `∇²Φ ≤ L_Φ` with probability tending to one. -/
theorem hess_upper (Z : D.SizesQ q) {d1 Λ : ℝ} (hd1 : 0 ≤ d1) (hℓ1 : ∀ y t, deriv (D.G.lp y) t ≤ d1)
    (hΛ : ∀ t, deriv D.G.rp t ≤ Λ) :
    Tendsto (fun k => (D.Pq q k).real {ω | ¬ ∀ w v,
      ⟪D.hΦ ω w v, v⟫ ≤ (d1 * (√D.α + 2) ^ 2 + Λ) * ‖v‖ ^ 2}) atTop (𝓝 0) := by
  refine squeeze_zero (fun _ => measureReal_nonneg) (fun k => ?_)
    ((opnorm_tail D.Nn (zero_lt_one.trans_le Z.hα) Z.ratio one_pos).comp Z.lim)
  set B : Set (Fin (D.Nn (q k) * q k + q k + D.Nn (q k) + 1) → ℝ) :=
    {x | ∃ v ∈ Sph (q k), (√D.α + 1 + 1) * √(q k) < enrm (Gv x v)}
  have hB : ∀ x x', (∀ i j, x (iG i j) = x' (iG i j)) → x ∈ B → x' ∈ B := by
    rintro x x' h ⟨v, h1, h2⟩
    have e : Gv x v = Gv x' v := by funext i; simp only [Gv, h]
    exact ⟨v, h1, by rwa [← e]⟩
  refine le_trans (measureReal_mono fun ω hω => ?_) (D.pg_le_gauss B hB)
  by_contra hc
  refine hω fun w v => DFc_upper _ _ (Z.pos k) hd1 (fun i t => hℓ1 _ t) hΛ rfl (fun u hu => ?_) w v
  by_contra h'
  refine hc ⟨u, hu, ?_⟩
  rw [show √D.α + 1 + 1 = √D.α + 2 by ring]
  exact lt_of_not_ge h'

/-- **`thm:longtime`(i) for gradient descent.** Under (S) and `g^DMFT_{T₀} < μϱ`, with probability tending to one, for
all `t` (counted from `T₀`): `‖∇Φ(w_t)‖ ≤ (1-ημ)^t‖∇Φ(w_{T₀})‖`, `w_t → w_∞` with `‖w_t - w_∞‖ ≤ (1-ημ)^tϱ√p`,
`∇Φ(w_∞) = 0`, `w_∞` is the only critical point in the ball, and `∇²Φ(w_∞) ≥ μ` (`GDConcl`). -/
theorem longtime_gd_i (Z : D.SizesQ q) {T : ℕ} {d1 Λ μ ϱ : ℝ} (hd1 : 0 ≤ d1)
    (hℓ1 : ∀ y t, deriv (D.G.lp y) t ≤ d1) (hΛ : ∀ t, deriv D.G.rp t ≤ Λ) (hμ : 0 < μ) (hϱ : 0 < ϱ)
    (hη : 0 < D.G.η) (hηL : D.G.η * (d1 * (√D.α + 2) ^ 2 + Λ) ≤ 1) (hS : D.HypS q T ϱ μ)
    (hg : √(D.gD2 T) < μ * ϱ) :
    Tendsto (fun k => (D.Pq q k).real {ω | ¬ GDConcl (D.gΦ ω) (D.hΦ ω) (D.wv ω T) (ϱ * √(q k)) μ D.G.η
      (fun t => D.wv ω (T + t))}) atTop (𝓝 0) := by
  have hsum := (hS.add (hess_upper Z hd1 hℓ1 hΛ)).add (grad_small Z hη hg)
  simp only [add_zero] at hsum
  refine squeeze_zero (fun _ => measureReal_nonneg) (fun k => ?_) hsum
  refine le_trans (measureReal_mono (s₂ := ({ω | ¬ ∀ w ∈ closedBall (D.wv ω T) (ϱ * √(q k)), ∀ v,
      μ * ‖v‖ ^ 2 ≤ ⟪D.hΦ ω w v, v⟫} ∪ {ω | ¬ ∀ w v,
      ⟪D.hΦ ω w v, v⟫ ≤ (d1 * (√D.α + 2) ^ 2 + Λ) * ‖v‖ ^ 2}) ∪
      {ω | ¬ ‖D.gΦ ω (D.wv ω T)‖ ≤ μ * ϱ * √(q k)}) fun ω hω => ?_)
    ((measureReal_union_le _ _).trans (add_le_add_left (measureReal_union_le _ _) _))
  by_contra hno
  simp only [Set.mem_union, not_or, Set.mem_setOf_eq, not_not] at hno
  obtain ⟨⟨hl, hu⟩, hgr⟩ := hno
  have hp : (0:ℝ) < q k := by exact_mod_cast Z.pos k
  have hR : 0 ≤ ϱ * √(q k) := by positivity
  -- `μ ≤ L_Φ` follows from the two bounds
  have hμL : μ ≤ d1 * (√D.α + 2) ^ 2 + Λ := by
    have h1 := hl _ (mem_closedBall_self hR) (ebas ⟨0, Z.pos k⟩)
    have h2 := hu (D.wv ω T) (ebas ⟨0, Z.pos k⟩)
    have h3 : ‖(ebas ⟨0, Z.pos k⟩ : EuclideanSpace ℝ (Fin (q k)))‖ = 1 := by simp [ebas]
    rw [h3] at h1 h2
    linarith
  obtain ⟨h1, winf, hwm, hlim, hrate, hF0, huniq, hH⟩ :=
    gd_ball (D.hasFDerivAt_gΦ ω) (D.continuous_hΦ ω) (fun w u v => DFc_sym _ _ _ _ w u v) hμ hμL hl
      (fun w _ v => hu w v) hη hηL (by rw [← mul_assoc]; exact hgr) (fun t => D.wv ω (T + t)) rfl
      (fun t => D.wv_succ ω (T + t))
  refine hω ⟨h1, winf, hwm, hlim, fun t => (hrate t).trans ?_, hF0, huniq, hH⟩
  have hq0 : 0 ≤ 1 - D.G.η * μ := by nlinarith
  rw [mul_div_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hq0 _)
  rw [div_le_iff₀ hμ]; linarith

/-! ### `thm:longtime`(ii)-(iii) -/

/-- The pair `(w_0, w_T)` of a trajectory. -/
noncomputable def pr2 (T : ℕ) (y : EuclideanSpace ℝ (Fin (T + 1 + 1))) : EuclideanSpace ℝ (Fin 2) :=
  !₂[y 0, y (Fin.last T).castSucc]

lemma continuous_pr2 (T : ℕ) : Continuous (pr2 T) := by unfold pr2; fun_prop

lemma norm_pr2_sq (T : ℕ) (y : EuclideanSpace ℝ (Fin (T + 1 + 1))) : ‖pr2 T y‖ ^ 2 ≤ 2 * ‖y‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  have h1 := pow_le_pow_left₀ (norm_nonneg _) (PiLp.norm_apply_le y 0) 2
  have h2 := pow_le_pow_left₀ (norm_nonneg _) (PiLp.norm_apply_le y (Fin.last T).castSucc) 2
  simp only [pr2]
  simpa [two_mul] using add_le_add h1 h2

variable (D) in
/-- **The DMFT law `L_T` of `(w_0, w_T)`.** -/
noncomputable def lawPair (T : ℕ) : Measure (EuclideanSpace ℝ (Fin 2)) := (D.dmft (T + 1)).map (pr2 T)

instance lawPair_prob (T : ℕ) : IsProbabilityMeasure (D.lawPair T) :=
  (Measure.isProbabilityMeasure_map_iff (continuous_pr2 T).measurable.aemeasurable).2 inferInstance

lemma integrable_sq_lawPair (T : ℕ) : Integrable (fun x => ‖x‖ ^ 2) (D.lawPair T) := by
  unfold lawPair
  rw [integrable_map_measure (by fun_prop) (continuous_pr2 T).measurable.aemeasurable]
  have hc : Continuous fun y => ‖pr2 T y‖ ^ 2 := (continuous_pr2 T).norm.pow 2
  refine ((D.integrable_sq_dmft (T + 1)).const_mul 2).mono' hc.aestronglyMeasurable (ae_of_all _ fun y => ?_)
  rw [Function.comp_apply, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact norm_pr2_sq T y

section Emp

variable {n p : ℕ}

variable (D) in
/-- The empirical law of `(w_{0,j}, w_{T,j})`. -/
noncomputable def empPair (T : ℕ) (ω : Ωg (Fin n) (Fin p)) : Measure (EuclideanSpace ℝ (Fin 2)) :=
  empM fun j : Fin p => !₂[D.wt ω 0 j, D.wt ω T j]

variable (D) in
/-- The limit `w_∞` of gradient descent (an arbitrary vector if there is none). -/
noncomputable def winf (ω : Ωg (Fin n) (Fin p)) : EuclideanSpace ℝ (Fin p) := limUnder atTop (D.wv ω)

variable (D) in
/-- The empirical law of `(w_{0,j}, w_{∞,j})`. -/
noncomputable def empInf (ω : Ωg (Fin n) (Fin p)) : Measure (EuclideanSpace ℝ (Fin 2)) :=
  empM fun j : Fin p => !₂[D.wt ω 0 j, D.winf ω j]

lemma winf_eq {ω : Ωg (Fin n) (Fin p)} {T : ℕ} {w : EuclideanSpace ℝ (Fin p)}
    (h : Tendsto (fun t => D.wv ω (T + t)) atTop (𝓝 w)) : D.winf ω = w := by
  have h' : Tendsto (D.wv ω) atTop (𝓝 w) := by
    rw [← tendsto_add_atTop_iff_nat T]
    simpa only [add_comm] using h
  exact h'.limUnder_eq

/-- The diagonal coupling. -/
lemma W2_pair_le (hp : 0 < p) (ω : Ωg (Fin n) (Fin p)) (T : ℕ) {c : ℝ} (hc : 0 ≤ c)
    (h : ‖D.wv ω T - D.winf ω‖ ≤ c * √p) : W2.W2 (D.empPair T ω) (D.empInf ω) ≤ ENNReal.ofReal c := by
  have hp' : (0:ℝ) < p := by exact_mod_cast hp
  have h1 := W2.W2sq_emp_le (fun j : Fin p => (!₂[D.wt ω 0 j, D.wt ω T j] : EuclideanSpace ℝ (Fin 2)))
    (fun j : Fin p => !₂[D.wt ω 0 j, D.winf ω j])
  have e : ∀ j : Fin p, ‖(!₂[D.wt ω 0 j, D.wt ω T j] : EuclideanSpace ℝ (Fin 2)) -
      !₂[D.wt ω 0 j, D.winf ω j]‖ₑ ^ 2 = ENNReal.ofReal ((D.wv ω T - D.winf ω) j ^ 2) := fun j => by
    rw [← ofReal_norm_eq_enorm, ← ENNReal.ofReal_pow (norm_nonneg _), EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [wv]
  simp only [e] at h1
  rw [← ENNReal.ofReal_sum_of_nonneg fun j _ => sq_nonneg _] at h1
  have e2 : ∑ j, (D.wv ω T - D.winf ω) j ^ 2 = ‖D.wv ω T - D.winf ω‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; simp [sq_abs]
  have h2 : ‖D.wv ω T - D.winf ω‖ ^ 2 ≤ c ^ 2 * p := by
    have := pow_le_pow_left₀ (norm_nonneg _) h 2
    rwa [mul_pow, Real.sq_sqrt hp'.le] at this
  have h3 : W2.W2sq (D.empPair T ω) (D.empInf ω) ≤ ENNReal.ofReal c ^ 2 := by
    refine h1.trans ?_
    rw [e2, Fintype.card_fin, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_inv_of_pos hp',
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_pow hc]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [inv_mul_eq_div, div_le_iff₀ hp']
    exact h2
  have h4 := ENNReal.rpow_le_rpow h3 (by norm_num : (0:ℝ) ≤ 1 / 2)
  rwa [W2.sqrt_sq_enn] at h4

end Emp

lemma lint_of_int {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] {μ : Measure E}
    (h : Integrable (fun x => ‖x‖ ^ 2) μ) : ∫⁻ x, ‖x‖ₑ ^ 2 ∂μ ≠ ⊤ := by
  have h1 := h.2
  unfold HasFiniteIntegral at h1
  simp only [enorm_pow, enorm_norm] at h1
  exact h1.ne

/-- From `W₂²` events to `W₂` events. -/
lemma W2_of_W2sq {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {ν : ∀ n, Ω n → Measure E} {μ : Measure E}
    (h : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => P n {ω : Ω n | ENNReal.ofReal ε ≤ W2.W2sq (ν n ω) μ}) atTop (𝓝 0))
    (ε : ℝ≥0∞) (hε : 0 < ε) : Tendsto (fun n => (P n).real {ω | ε < W2.W2 (ν n ω) μ}) atTop (𝓝 0) := by
  set e := min ε 1
  have he : 0 < e := lt_min hε one_pos
  have het : e ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _)
  have hr : 0 < e.toReal := ENNReal.toReal_pos he.ne' het
  have h1 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (h (e.toReal ^ 2) (by positivity))
  rw [ENNReal.toReal_zero] at h1
  refine squeeze_zero (g := fun n => (P n).real {ω | ENNReal.ofReal (e.toReal ^ 2) ≤ W2.W2sq (ν n ω) μ})
    (fun _ => measureReal_nonneg) (fun n => measureReal_mono fun ω hω => ?_) h1
  have h2 : e ≤ W2.W2 (ν n ω) μ := (min_le_left _ _).trans (le_of_lt hω)
  show ENNReal.ofReal (e.toReal ^ 2) ≤ W2.W2sq (ν n ω) μ
  rw [ENNReal.ofReal_pow hr.le, ENNReal.ofReal_toReal het]
  have h3 : W2.W2sq (ν n ω) μ = W2.W2 (ν n ω) μ ^ 2 := by
    rw [W2.W2, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num
  rw [h3]
  gcongr

/-- **The empirical law of `(w_{0,j}, w_{T,j})` converges in `W₂` to `L_T`**, in probability. -/
theorem pair_w2 (Z : D.SizesQ q) (T : ℕ) (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun k => D.Pq q k {ω | ENNReal.ofReal ε ≤ W2.W2sq (D.empPair T ω) (D.lawPair T)}) atTop (𝓝 0) := by
  have := Z.neκ
  have := Z.neι
  refine W2.w2_of_convP (fun k ω => empM_prob _) (fun k ω => integrable_empM _ _) (integrable_sq_lawPair T)
    (fun f hf hb t ht => ?_) ε hε
  have h := (traj_weak Z.grow (Nat.succ_pos T)).2 (fun y => f (pr2 T y)) 2 (hf.comp (continuous_pr2 T))
    zero_le_two (fun y => (hb _).trans (by linarith [norm_pr2_sq T y])) t ht
  refine h.congr fun k => ?_
  have e : ∫ x, f x ∂(D.lawPair T) = ∫ y, f (pr2 T y) ∂(D.dmft (T + 1)) :=
    integral_map (continuous_pr2 T).measurable.aemeasurable hf.aestronglyMeasurable
  simp only [empPair, integral_empM, e]
  rfl

/-- **`thm:longtime`(ii)-(iii) for gradient descent.** Under (S) and `g^DMFT_{T₀} < μϱ` there is a law `L_∞` with
* `W₂(L_{T₀+s}, L_∞) ≤ ϱ(1-ημ)^s` for all `s`;
* `W₂(L̂_∞, L_∞) → 0` in probability, where `L̂_∞` is the empirical law of `(w_{0,j}, w_{∞,j})`;
* for continuous `ζ` of quadratic growth: `∫ζ dL̂_∞ → ∫ζ dL_∞` and `∫ζ dL̂_T → ∫ζ dL_T` in probability, and
  `∫ζ dL_T → ∫ζ dL_∞`. -/
theorem longtime_gd (Z : D.SizesQ q) {T : ℕ} {d1 Λ μ ϱ : ℝ} (hd1 : 0 ≤ d1)
    (hℓ1 : ∀ y t, deriv (D.G.lp y) t ≤ d1) (hΛ : ∀ t, deriv D.G.rp t ≤ Λ) (hμ : 0 < μ) (hϱ : 0 < ϱ)
    (hη : 0 < D.G.η) (hηL : D.G.η * (d1 * (√D.α + 2) ^ 2 + Λ) ≤ 1) (hS : D.HypS q T ϱ μ)
    (hg : √(D.gD2 T) < μ * ϱ) :
    ∃ Linf : ProbabilityMeasure (EuclideanSpace ℝ (Fin 2)),
      (∀ s, W2.W2 (D.lawPair (T + s)) Linf ≤ ENNReal.ofReal ((1 - D.G.η * μ) ^ s * ϱ)) ∧
      (∀ ε : ℝ≥0∞, 0 < ε → Tendsto (fun k => (D.Pq q k).real {ω | ε < W2.W2 (D.empInf ω) Linf}) atTop (𝓝 0)) ∧
      ∀ (ζ : EuclideanSpace ℝ (Fin 2) → ℝ), Continuous ζ → ∀ C : ℝ, 0 ≤ C → (∀ x, |ζ x| ≤ C * (1 + ‖x‖ ^ 2)) →
        W2.ConvP (D.Pq q) (fun k ω => D.empInf ω) (Linf : Measure _) ζ ∧
        (∀ s, W2.ConvP (D.Pq q) (fun k ω => D.empPair (T + s) ω) (D.lawPair (T + s)) ζ) ∧
        Tendsto (fun s => ∫ x, ζ x ∂(D.lawPair (T + s))) atTop (𝓝 (∫ x, ζ x ∂(Linf : Measure _))) := by
  have := Z.neκ
  have := Z.neι
  have hGD := longtime_gd_i Z hd1 hℓ1 hΛ hμ hϱ hη hηL hS hg
  -- `0 ≤ 1 - ημ < 1`
  have hμL : μ ≤ d1 * (√D.α + 2) ^ 2 + Λ := by
    have hs := hS.add (hess_upper Z hd1 hℓ1 hΛ)
    rw [add_zero] at hs
    obtain ⟨k, hk⟩ := (hs.eventually (gt_mem_nhds one_pos)).exists
    have h1 := lt_of_le_of_lt (measureReal_union_le _ _) hk
    obtain ⟨ω, hω⟩ : ∃ ω, ω ∉ ({ω | ¬ ∀ w ∈ closedBall (D.wv ω T) (ϱ * √(q k)), ∀ v,
        μ * ‖v‖ ^ 2 ≤ ⟪D.hΦ ω w v, v⟫} ∪ {ω | ¬ ∀ w v,
        ⟪D.hΦ ω w v, v⟫ ≤ (d1 * (√D.α + 2) ^ 2 + Λ) * ‖v‖ ^ 2} : Set (Ωg (Fin (D.Nn (q k))) (Fin (q k)))) := by
      by_contra hno
      rw [Set.eq_univ_of_forall fun ω => not_not.1 (not_exists.1 hno ω), probReal_univ] at h1
      exact lt_irrefl _ h1
    simp only [Set.mem_union, not_or, Set.mem_setOf_eq, not_not] at hω
    have h2 := hω.1 _ (mem_closedBall_self (by positivity)) (ebas ⟨0, Z.pos k⟩)
    have h3 := hω.2 (D.wv ω T) (ebas ⟨0, Z.pos k⟩)
    have h4 : ‖(ebas ⟨0, Z.pos k⟩ : EuclideanSpace ℝ (Fin (q k)))‖ = 1 := by simp [ebas]
    rw [h4] at h2 h3
    linarith
  have hr0 : 0 ≤ 1 - D.G.η * μ := by nlinarith
  have hr1 : 1 - D.G.η * μ < 1 := by nlinarith [mul_pos hη hμ]
  have hcA : Antitone fun s : ℕ => ENNReal.ofReal ((1 - D.G.η * μ) ^ s * ϱ) := fun s s' hs =>
    ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hr0 hr1.le hs) hϱ.le)
  have hc : Tendsto (fun s : ℕ => ENNReal.ofReal ((1 - D.G.η * μ) ^ s * ϱ)) atTop (𝓝 0) := by
    have h := ENNReal.tendsto_ofReal ((tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).mul_const ϱ)
    simpa using h
  have hPr : ∀ s k (ω : Ωg (Fin (D.Nn (q k))) (Fin (q k))), IsProbabilityMeasure (D.empPair (T + s) ω) :=
    fun s k ω => empM_prob _
  have hPi : ∀ k (ω : Ωg (Fin (D.Nn (q k))) (Fin (q k))), IsProbabilityMeasure (D.empInf ω) :=
    fun k ω => empM_prob _
  have hmi : ∀ k (ω : Ωg (Fin (D.Nn (q k))) (Fin (q k))), Integrable (fun x => ‖x‖ ^ 2) (D.empInf ω) :=
    fun k ω => integrable_empM _ _
  have hm1 : ∀ s k (ω : Ωg (Fin (D.Nn (q k))) (Fin (q k))), ∫⁻ x, ‖x‖ₑ ^ 2 ∂(D.empPair (T + s) ω) ≠ ⊤ :=
    fun s k ω => lint_of_int (integrable_empM _ _)
  have h1 : ∀ s, Tendsto (fun k => (D.Pq q k).real {ω | ¬ W2.W2 (D.empPair (T + s) ω) (D.empInf ω) ≤
      ENNReal.ofReal ((1 - D.G.η * μ) ^ s * ϱ)}) atTop (𝓝 0) := fun s => by
    refine squeeze_zero (fun _ => measureReal_nonneg) (fun k => measureReal_mono fun ω hω => ?_) hGD
    intro hcon
    obtain ⟨-, w, -, hlim, hrate, -⟩ := hcon
    refine hω (W2_pair_le (Z.pos k) ω (T + s) (by positivity) ?_)
    rw [winf_eq hlim, mul_assoc]
    exact hrate s
  have h2 : ∀ s, ∀ ε : ℝ≥0∞, 0 < ε → Tendsto (fun k => (D.Pq q k).real
      {ω | ε < W2.W2 (D.empPair (T + s) ω) (D.lawPair (T + s))}) atTop (𝓝 0) := fun s =>
    W2_of_W2sq (pair_w2 Z (T + s))
  obtain ⟨Linf, hb, hζ⟩ := W2.longtime_zeta (D.Pq q) (fun s k ω => D.empPair (T + s) ω) (fun k ω => D.empInf ω)
    hPr hPi hm1 (fun k ω => lint_of_int (hmi k ω)) (fun s => D.lawPair (T + s))
    (fun s => ENNReal.ofReal ((1 - D.G.η * μ) ^ s * ϱ)) hcA ENNReal.ofReal_ne_top hc
    (lint_of_int (integrable_sq_lawPair _)) h1 h2
  obtain ⟨-, hB⟩ := W2.longtime_W2 (D.Pq q) (fun s k ω => D.empPair (T + s) ω) (fun k ω => D.empInf ω)
    hPr hPi (fun s => D.lawPair (T + s)) (fun s => ENNReal.ofReal ((1 - D.G.η * μ) ^ s * ϱ)) h1 h2
  refine ⟨Linf, hb, (hB Linf ?_ hc).2, hζ⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hc (fun _ => bot_le) hb

/-- **`thm:longtime` from the two finite-time DMFT conditions** (`prop:Scrit`): `AO*(ν^♭) > μ` and
`g^DMFT_{T₀} < μϱ` give (S), hence the hypotheses and conclusions of `longtime_gd_i` and `longtime_gd`. Here is (i). -/
theorem longtime_gd_scrit (Z : D.SizesQ q) {T : ℕ} {d0 d1 μ a Λ L3 δ δ' ε' ϱ : ℝ} (hd0 : 0 < d0)
    (hℓ0 : ∀ y t, d0 ≤ deriv (D.G.lp y) t) (hℓ1 : ∀ y t, deriv (D.G.lp y) t ≤ d1) (hL3 : 0 ≤ L3)
    (hL : ∀ s t, |deriv D.G.rp s - deriv D.G.rp t| ≤ L3 * |s - t|)
    (ha : ∀ t, -a ≤ deriv D.G.rp t) (hΛ : ∀ t, deriv D.G.rp t ≤ Λ) (hδ : 0 < δ) (hδ' : 0 < δ') (hε' : 0 < ε')
    (hc : (μ : EReal) < AOstar d0 D.α (-a) (Mcoup (flatMeasure ((D.lawAt T).map (deriv D.G.rp)) a (L3 * δ + δ')
      (by positivity : 0 ≤ (ϱ / δ) ^ 2 + ε')))) (hμ : 0 < μ) (hϱ : 0 < ϱ)
    (hη : 0 < D.G.η) (hηL : D.G.η * (d1 * (√D.α + 2) ^ 2 + Λ) ≤ 1) (hg : √(D.gD2 T) < μ * ϱ) :
    D.HypS q T ϱ μ ∧
    Tendsto (fun k => (D.Pq q k).real {ω | ¬ GDConcl (D.gΦ ω) (D.hΦ ω) (D.wv ω T) (ϱ * √(q k)) μ D.G.η
      (fun t => D.wv ω (T + t))}) atTop (𝓝 0) := by
  have hS : D.HypS q T ϱ μ := scrit_gd Z hd0 hℓ0 hL3 hL ha hΛ hδ hδ' hε' hc
  exact ⟨hS, longtime_gd_i Z (hd0.le.trans ((hℓ0 0 0).trans (hℓ1 0 0))) hℓ1 hΛ hμ hϱ hη hηL hS hg⟩

end GDPop

end FrozenCGMT.MSR
