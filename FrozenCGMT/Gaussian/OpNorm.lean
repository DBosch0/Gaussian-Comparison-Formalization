/-
**The operator norm of a Gaussian matrix** (Davidson–Szarek, `davidson2001` Theorem 2.13, in the form used in Paper I:
`‖X‖ ≤ √α + 2` with probability → 1).

* `slepian_net` (Slepian via `gordon_prob` with a single row): for unit vectors `u_a`, `v_a`,
  `P(∃a, c < u_aᵀGv_a + γ) ≤ P(∃a, c < gᵀv_a + hᵀu_a)`. Here `X_a = u_aᵀGv_a + γ` and `Y_a = gᵀv_a + hᵀu_a` have
  equal variances `2` and `E X_aX_b − E Y_aY_b = (1 − ⟨u_a,u_b⟩)(1 − ⟨v_a,v_b⟩) ≥ 0`.
* `net_bound` (deterministic): with `δ`-nets `U`, `V` of the unit spheres, every unit `v` has `l, k` with
  `(1 − 2δ)‖Gv‖ ≤ U_lᵀ G V_k`.
* `opnorm_tail`: if `n(p)/p → α > 0`, then for every `ε > 0`, `P(∃ unit v, (√α + 1 + ε)√p < ‖Gv‖) → 0`.
-/
import FrozenCGMT.Gaussian.GedgeLimit

open MeasureTheory ProbabilityTheory Real Finset Matrix Filter Topology Metric

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace FrozenCGMT.Gauss

variable {n p : ℕ}

/-- The bilinear form `uᵀGv`. -/
noncomputable def bil (x : Fin (n * p + p + n + 1) → ℝ) (u : Fin n → ℝ) (v : Fin p → ℝ) : ℝ :=
  ∑ i, ∑ j, u i * x (iG i j) * v j

/-- The vector `Gv`. -/
noncomputable def Gv (x : Fin (n * p + p + n + 1) → ℝ) (v : Fin p → ℝ) : Fin n → ℝ :=
  fun i => ∑ j, x (iG i j) * v j

/-! ### Slepian on finite families -/

theorem slepian_net {m : ℕ} (u : Fin m → Fin n → ℝ) (v : Fin m → Fin p → ℝ)
    (hu : ∀ a, enrm (u a) = 1) (hv : ∀ a, enrm (v a) = 1) (c : ℝ) :
    (gaussPi (n * p + p + n + 1)).real {x | ∃ a, c < bil x (u a) (v a) + x (Fin.last _)} ≤
      (gaussPi (n * p + p + n + 1)).real
        {x | ∃ a, c < ∑ j, x (ig n j) * v a j + ∑ i, x (ih p i) * u a i} := by
  let A : Matrix (Fin m) (Fin (n * p + p + n + 1)) ℝ := fun a => rowVec (fun i j => u a i * v a j) 0 0 1
  let B : Matrix (Fin m) (Fin (n * p + p + n + 1)) ℝ := fun a => rowVec 0 (v a) (u a) 0
  have cAA : ∀ a b, ∑ i, A a i * A b i = (∑ i, u a i * u b i) * (∑ j, v a j * v b j) + 1 := by
    intro a b
    rw [sum_rowVec]
    simp only [A, rowVec_iG, rowVec_ig, rowVec_ih, rowVec_last, Pi.zero_apply, zero_mul, sum_const_zero,
      add_zero, one_mul]
    rw [Finset.sum_mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have cBB : ∀ a b, ∑ i, B a i * B b i = (∑ j, v a j * v b j) + ∑ i, u a i * u b i := by
    intro a b
    rw [sum_rowVec]
    simp only [B, rowVec_iG, rowVec_ig, rowVec_ih, rowVec_last, Pi.zero_apply, zero_mul, sum_const_zero,
      zero_add, add_zero]
  have hdiag : ∀ a, ∑ i, A a i * A a i = ∑ i, B a i * B a i := fun a => by
    rw [cAA, cBB, ← enrm_mul_self, ← enrm_mul_self, hu, hv]; norm_num
  have hsame : ∀ a b, a ≠ b → (fun _ => ()) a = (fun _ : Fin m => ()) b →
      ∑ i, B a i * B b i ≤ ∑ i, A a i * A b i := by
    intro a b _ _
    rw [cAA, cBB]
    have h1 := inner_le_enrm (u a) (u b)
    have h2 := inner_le_enrm (v a) (v b)
    rw [hu, hu, mul_one] at h1
    rw [hv, hv, mul_one] at h2
    nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2)]
  have hdiff : ∀ a b, (fun _ => ()) a ≠ (fun _ : Fin m => ()) b →
      ∑ i, A a i * A b i ≤ ∑ i, B a i * B b i := fun a b h => absurd rfl h
  have G := gordon_prob (fun _ : Fin m => ()) (fun _ => c) A B hdiag hsame hdiff
  have eA : ∀ x : Fin (n * p + p + n + 1) → ℝ, (A *ᵥ x) = fun a => bil x (u a) (v a) + x (Fin.last _) := by
    intro x; ext a
    show ∑ j, A a j * x j = _
    rw [sum_rowVec]
    simp only [bil, Pi.zero_apply, zero_mul, sum_const_zero, add_zero, one_mul]
    congr 1
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have eB : ∀ x : Fin (n * p + p + n + 1) → ℝ, (B *ᵥ x) =
      fun a => ∑ j, x (ig n j) * v a j + ∑ i, x (ih p i) * u a i := by
    intro x; ext a
    show ∑ j, B a j * x j = _
    rw [sum_rowVec]
    simp only [Pi.zero_apply, zero_mul, sum_const_zero, zero_add, add_zero]
    congr 1 <;> exact Finset.sum_congr rfl fun j _ => by ring
  simp only [eA, eB] at G
  convert G using 2 <;> ext x <;> simp

/-! ### The net bound (deterministic) -/

lemma bil_smul_left (x : Fin (n * p + p + n + 1) → ℝ) (c : ℝ) (u : Fin n → ℝ) (v : Fin p → ℝ) :
    bil x (c • u) v = c * bil x u v := by
  simp only [bil, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

lemma bil_smul_right (x : Fin (n * p + p + n + 1) → ℝ) (c : ℝ) (u : Fin n → ℝ) (v : Fin p → ℝ) :
    bil x u (c • v) = c * bil x u v := by
  simp only [bil, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

lemma bil_sub_left (x : Fin (n * p + p + n + 1) → ℝ) (u u' : Fin n → ℝ) (v : Fin p → ℝ) :
    bil x u v = bil x u' v + bil x (u - u') v := by
  simp only [bil, Pi.sub_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

lemma bil_sub_right (x : Fin (n * p + p + n + 1) → ℝ) (u : Fin n → ℝ) (v v' : Fin p → ℝ) :
    bil x u v = bil x u v' + bil x u (v - v') := by
  simp only [bil, Pi.sub_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

lemma eq_zero_of_enrm {d : ℕ} {w : Fin d → ℝ} (h : enrm w = 0) : w = 0 := by
  ext i; have := abs_le_enrm w i; rw [h] at this; simpa using abs_nonpos_iff.1 this

lemma continuous_bil (x : Fin (n * p + p + n + 1) → ℝ) :
    Continuous fun q : (Fin n → ℝ) × (Fin p → ℝ) => bil x q.1 q.2 := by
  unfold bil; fun_prop

lemma sph_nonempty {d : ℕ} (hd : 0 < d) : (Sph d).Nonempty := by
  refine ⟨Pi.single ⟨0, hd⟩ 1, ?_⟩
  have h2 : enrm (Pi.single (⟨0, hd⟩ : Fin d) (1:ℝ)) ^ 2 = 1 := by
    rw [enrm_sq]
    simp [Pi.single_apply]
  have h0 := enrm_nonneg (Pi.single (⟨0, hd⟩ : Fin d) (1:ℝ))
  show enrm _ = 1
  nlinarith

/-- The maximiser of `uᵀGv` on the product of unit spheres. -/
lemma exists_max (hn : 0 < n) (hp : 0 < p) (x : Fin (n * p + p + n + 1) → ℝ) :
    ∃ M, 0 ≤ M ∧ (∀ u ∈ Sph n, ∀ v ∈ Sph p, bil x u v ≤ M) ∧ (∃ u ∈ Sph n, ∃ v ∈ Sph p, bil x u v = M) := by
  obtain ⟨⟨u0, v0⟩, ⟨hu0, hv0⟩, hmax⟩ := (isCompact_Sph.prod isCompact_Sph).exists_isMaxOn
    ((sph_nonempty hn).prod (sph_nonempty hp)) (continuous_bil x).continuousOn
  refine ⟨bil x u0 v0, ?_, fun u hu v hv => hmax (Set.mk_mem_prod hu hv), u0, hu0, v0, hv0, rfl⟩
  have h1 : (-1 : ℝ) • u0 ∈ Sph n := by
    show enrm _ = 1; rw [enrm_smul, (hu0 : enrm u0 = 1)]; norm_num
  have := hmax (Set.mk_mem_prod h1 hv0)
  simp only [Set.mem_setOf_eq, bil_smul_left] at this
  linarith

lemma bil_le_left {x : Fin (n * p + p + n + 1) → ℝ} {M : ℝ}
    (hM : ∀ u ∈ Sph n, ∀ v ∈ Sph p, bil x u v ≤ M) (w : Fin n → ℝ) {v : Fin p → ℝ} (hv : v ∈ Sph p) :
    bil x w v ≤ enrm w * M := by
  rcases (enrm_nonneg w).eq_or_lt with h | h
  · rw [eq_zero_of_enrm h.symm]; simp [bil, enrm]
  · have hw : w = enrm w • ((enrm w)⁻¹ • w) := by rw [smul_smul, mul_inv_cancel₀ h.ne', one_smul]
    have hs : (enrm w)⁻¹ • w ∈ Sph n := by
      show enrm _ = 1; rw [enrm_smul, abs_inv, abs_of_pos h, inv_mul_cancel₀ h.ne']
    rw [hw, bil_smul_left, ← hw]
    exact mul_le_mul_of_nonneg_left (hM _ hs v hv) h.le

lemma bil_le_right {x : Fin (n * p + p + n + 1) → ℝ} {M : ℝ}
    (hM : ∀ u ∈ Sph n, ∀ v ∈ Sph p, bil x u v ≤ M) {u : Fin n → ℝ} (hu : u ∈ Sph n) (w : Fin p → ℝ) :
    bil x u w ≤ enrm w * M := by
  rcases (enrm_nonneg w).eq_or_lt with h | h
  · rw [eq_zero_of_enrm h.symm]; simp [bil, enrm]
  · have hw : w = enrm w • ((enrm w)⁻¹ • w) := by rw [smul_smul, mul_inv_cancel₀ h.ne', one_smul]
    have hs : (enrm w)⁻¹ • w ∈ Sph p := by
      show enrm _ = 1; rw [enrm_smul, abs_inv, abs_of_pos h, inv_mul_cancel₀ h.ne']
    rw [hw, bil_smul_right, ← hw]
    exact mul_le_mul_of_nonneg_left (hM u hu _ hs) h.le

lemma enrm_Gv_le {x : Fin (n * p + p + n + 1) → ℝ} {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ u ∈ Sph n, ∀ v ∈ Sph p, bil x u v ≤ M) {v : Fin p → ℝ} (hv : v ∈ Sph p) : enrm (Gv x v) ≤ M := by
  have h1 : enrm (Gv x v) ^ 2 = bil x (Gv x v) v := by
    rw [enrm_sq]; unfold bil Gv
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [sq, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  have h2 := bil_le_left hM (Gv x v) hv
  rw [← h1] at h2
  rcases (enrm_nonneg (Gv x v)).eq_or_lt with h | h
  · rw [← h]; exact hM0
  · nlinarith

/-- **Net bound.** -/
theorem net_bound (hn : 0 < n) (hp : 0 < p) (x : Fin (n * p + p + n + 1) → ℝ) {δ : ℝ} (hδ : 0 ≤ δ)
    (hδ1 : 2 * δ < 1) {L K : ℕ} (U : Fin L → Fin n → ℝ) (V : Fin K → Fin p → ℝ)
    (hU : ∀ u ∈ Sph n, ∃ l, enrm (u - U l) ≤ δ) (hV : ∀ v ∈ Sph p, ∃ k, enrm (v - V k) ≤ δ)
    (hUs : ∀ l, U l ∈ Sph n) (hVs : ∀ k, V k ∈ Sph p) :
    ∀ v ∈ Sph p, ∃ l k, (1 - 2 * δ) * enrm (Gv x v) ≤ bil x (U l) (V k) := by
  obtain ⟨M, hM0, hM, u0, hu0, v0, hv0, hMeq⟩ := exists_max hn hp x
  obtain ⟨l, hl⟩ := hU u0 hu0
  obtain ⟨k, hk⟩ := hV v0 hv0
  have e1 := bil_sub_left x u0 (U l) v0
  have e2 := bil_sub_right x (U l) v0 (V k)
  have b1 := bil_le_left hM (u0 - U l) hv0
  have b2 := bil_le_right hM (hUs l) (v0 - V k)
  have hkey : (1 - 2 * δ) * M ≤ bil x (U l) (V k) := by
    have : M ≤ bil x (U l) (V k) + δ * M + δ * M := by
      nlinarith [mul_le_mul_of_nonneg_right hl hM0, mul_le_mul_of_nonneg_right hk hM0]
    linarith
  intro v hv
  refine ⟨l, k, le_trans ?_ hkey⟩
  exact mul_le_mul_of_nonneg_left (enrm_Gv_le hM0 hM hv) (by linarith)

/-! ### Nets in the Euclidean norm -/

lemma enrm_le_sqrt_mul_norm {d : ℕ} (w : Fin d → ℝ) : enrm w ≤ √d * ‖w‖ := by
  unfold enrm
  rw [← Real.sqrt_sq (norm_nonneg w), ← Real.sqrt_mul (Nat.cast_nonneg d)]
  refine Real.sqrt_le_sqrt ?_
  calc ∑ i, w i ^ 2 ≤ ∑ _i : Fin d, ‖w‖ ^ 2 := Finset.sum_le_sum fun i _ => by
        rw [← sq_abs, ← Real.norm_eq_abs]
        exact pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm w i) 2
    _ = d * ‖w‖ ^ 2 := by simp

lemma exists_enet {d : ℕ} (hd : 0 < d) {δ : ℝ} (hδ : 0 < δ) :
    ∃ L : ℕ, ∃ U : Fin L → Fin d → ℝ, (∀ l, U l ∈ Sph d) ∧ ∀ u ∈ Sph d, ∃ l, enrm (u - U l) ≤ δ := by
  have hne : (Sph d).Nonempty := sph_nonempty hd
  have hsd : 0 < √(d:ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hd)
  obtain ⟨L, -, U, hU, hcov⟩ := exists_net isCompact_Sph hne (δ := δ / √d) (by positivity)
  refine ⟨L, U, hU, fun u hu => ?_⟩
  obtain ⟨l, hl⟩ := hcov u hu
  refine ⟨l, (enrm_le_sqrt_mul_norm _).trans ?_⟩
  rw [dist_eq_norm] at hl
  calc √d * ‖u - U l‖ ≤ √d * (δ / √d) := mul_le_mul_of_nonneg_left hl.le hsd.le
    _ = δ := by field_simp

/-! ### The tail bound -/

lemma memLp_coord_gauss {D : ℕ} (a : Fin D) : MemLp (fun x : Fin D → ℝ => x a) 2 (gaussPi D) :=
  (memLp_id_gaussianReal (μ := 0) (v := 1) 2).comp_measurePreserving
    (measurePreserving_eval (fun _ : Fin D => gaussianReal 0 1) a)

/-- **Chebyshev for one coordinate**: `P(t ≤ |x_a|) ≤ 1/t²`. -/
lemma coord_tail {D : ℕ} (a : Fin D) {t : ℝ} (ht : 0 < t) :
    (gaussPi D).real {x | x a < -t} ≤ 1 / t ^ 2 := by
  have hm := mul_meas_ge_le_integral_of_nonneg (μ := gaussPi D)
    (Filter.Eventually.of_forall fun x => sq_nonneg (x a)) (memLp_coord_gauss a).integrable_sq (t ^ 2)
  rw [integral_coord_sq] at hm
  have hsub : {x : Fin D → ℝ | x a < -t} ⊆ {x | t ^ 2 ≤ x a ^ 2} := fun x (hx : x a < -t) => by
    show t ^ 2 ≤ x a ^ 2; nlinarith
  refine (measureReal_mono hsub).trans ?_
  rw [le_div_iff₀ (by positivity)]; linarith

/-- **Operator norm tail**: `P(∃ unit v, (√α + 1 + ε)√p < ‖Gv‖) → 0`. -/
theorem opnorm_tail (nseq : ℕ → ℕ) {α : ℝ} (hα : 0 < α)
    (hr : Tendsto (fun p : ℕ => (nseq p : ℝ) / p) atTop (𝓝 α)) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun p => (gaussPi (nseq p * p + p + nseq p + 1)).real
      {x | ∃ v ∈ Sph p, (√α + 1 + ε) * √p < enrm (Gv x v)}) atTop (𝓝 0) := by
  have hsα := Real.sqrt_pos.2 hα
  set δ := ε / (4 * (√α + 1 + ε))
  have hδ : 0 < δ := by positivity
  have hδ1 : 2 * δ < 1 := by
    simp only [δ]; rw [← mul_div_assoc, div_lt_one (by positivity)]; linarith
  have h1 := H1_of_ratio nseq hα hr (ε / 8) (by positivity)
  have h2 := H2_auto nseq (ε / 8) (by positivity)
  have h3 : Tendsto (fun p : ℕ => 1 / (ε * √p / 4) ^ 2) atTop (𝓝 0) := by
    have := tendsto_one_div_atTop_nhds_zero_nat.const_mul (16 / ε ^ 2)
    rw [mul_zero] at this
    refine this.congr' (Filter.eventually_gt_atTop 0 |>.mono fun p hp => ?_)
    have hp0 : (0:ℝ) < p := by exact_mod_cast hp
    show _ = 1 / (ε * √(p:ℝ) / 4) ^ 2
    rw [show (ε * √(p:ℝ) / 4) ^ 2 = ε ^ 2 * p / 16 by rw [div_pow, mul_pow, Real.sq_sqrt hp0.le]; ring]
    field_simp
  have hsum := (h1.add h2).add h3
  simp only [add_zero] at hsum
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ => measureReal_nonneg) ?_ hsum
  have hnpos : ∀ᶠ p : ℕ in atTop, 0 < nseq p := by
    have : ∀ᶠ p : ℕ in atTop, α / 2 < (nseq p : ℝ) / p := hr.eventually (lt_mem_nhds (by linarith))
    filter_upwards [this] with p hp
    by_contra h0
    push Not at h0
    have : nseq p = 0 := by omega
    rw [this] at hp; simp at hp; linarith
  filter_upwards [hnpos, Filter.eventually_gt_atTop 0] with p hn hp
  set n := nseq p
  set μ := gaussPi (n * p + p + n + 1)
  have hp' : (0:ℝ) < p := by exact_mod_cast hp
  have hsp : 0 < √(p:ℝ) := Real.sqrt_pos.2 hp'
  obtain ⟨L, U, hUs, hU⟩ := exists_enet hn hδ
  obtain ⟨K, V, hVs, hV⟩ := exists_enet hp hδ
  let e := (finProdFinEquiv (m := L) (n := K))
  set u' : Fin (L * K) → Fin n → ℝ := fun a => U (e.symm a).1
  set v' : Fin (L * K) → Fin p → ℝ := fun a => V (e.symm a).2
  set t := ε * √p / 4
  set c := (√α + 1 + ε / 4) * √p
  have hS := slepian_net u' v' (fun a => hUs _) (fun a => hVs _) c
  -- event inclusions
  have i1 : {x | ∃ v ∈ Sph p, (√α + 1 + ε) * √p < enrm (Gv x v)} ⊆
      {x | ∃ a, c < bil x (u' a) (v' a) + x (Fin.last _)} ∪ {x | x (Fin.last _) < -t} := by
    intro x ⟨v, hv, hlt⟩
    by_cases hγ : x (Fin.last _) < -t
    · exact Or.inr hγ
    · left
      obtain ⟨l, k, hlk⟩ := net_bound hn hp x hδ.le hδ1 U V hU hV hUs hVs v hv
      refine ⟨e (l, k), ?_⟩
      simp only [u', v', Equiv.symm_apply_apply]
      have hc1 : (1 - 2 * δ) * ((√α + 1 + ε) * √p) = (√α + 1 + ε / 2) * √p := by
        simp only [δ]; field_simp; ring
      have : (√α + 1 + ε / 2) * √p < bil x (U l) (V k) := by
        rw [← hc1]; exact lt_of_lt_of_le (mul_lt_mul_of_pos_left hlt (by linarith)) hlk
      have : c + t = (√α + 1 + ε / 2) * √p := by simp only [c, t]; ring
      push Not at hγ
      linarith
  have i2 : {x : Fin (n * p + p + n + 1) → ℝ | ∃ a, c < ∑ j, x (ig n j) * v' a j + ∑ i, x (ih p i) * u' a i} ⊆
      {x | ε / 8 < |enrm (hB (n := n) p x) / √p - √α|} ∪ {x | 1 + ε / 8 < enrm (gB n x) / √p} := by
    intro x ⟨a, ha⟩
    have hg : ∑ j, x (ig n j) * v' a j ≤ enrm (gB n x) := by
      have := inner_le_enrm (gB n x) (v' a); rw [hVs _, mul_one] at this; exact this
    have hh : ∑ i, x (ih p i) * u' a i ≤ enrm (hB (n := n) p x) := by
      have := inner_le_enrm (hB (n := n) p x) (u' a); rw [hUs _, mul_one] at this; exact this
    by_contra hc
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_lt] at hc
    have a1 : enrm (hB (n := n) p x) ≤ (√α + ε / 8) * √p := by
      have := (abs_le.1 hc.1).2
      rw [← div_le_iff₀ hsp]; linarith
    have a2 : enrm (gB n x) ≤ (1 + ε / 8) * √p := by rw [← div_le_iff₀ hsp]; exact hc.2
    have h5 : c < (√α + ε / 8) * √p + (1 + ε / 8) * √p := by linarith
    have h6 : (√α + ε / 8) * √p + (1 + ε / 8) * √p = c := by simp only [c]; ring
    rw [h6] at h5; exact lt_irrefl _ h5
  calc μ.real {x | ∃ v ∈ Sph p, (√α + 1 + ε) * √p < enrm (Gv x v)}
      ≤ μ.real {x | ∃ a, c < bil x (u' a) (v' a) + x (Fin.last _)} + μ.real {x | x (Fin.last _) < -t} :=
        (measureReal_mono i1).trans (measureReal_union_le _ _)
    _ ≤ (μ.real {x | ε / 8 < |enrm (hB (n := n) p x) / √p - √α|} +
          μ.real {x | 1 + ε / 8 < enrm (gB n x) / √p}) + 1 / t ^ 2 := by
        gcongr
        · exact hS.trans ((measureReal_mono i2).trans (measureReal_union_le _ _))
        · exact coord_tail _ (by positivity)

end FrozenCGMT.Gauss
