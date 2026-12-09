[← Back to README](../README.md)

<a id="paper-II"></a>
# Paper II — A Matrix Gordon Inequality for Non-Convex Min–Max Problems via Nested Gibbs Measures

**Status.** In progress (ninth pass, 9 December 2026). The files are in `FrozenCGMT/Static/`. The finite-`n` core is
proved, with no `sorry` and no added axioms:
- the covariance computation (`lem:cov`) and the linear algebra on Gram shells (`lem:mcs`, `rem:rsb` (a), the orbit
  model);
- the two-level identity (`prop:rsb`), all steps, and the comparison of values that follows from it (`thm:rsb`,
  `cor:rsb-gap`), with no hypothesis on the identity;
- the exact skew decomposition (`lem:skewdec`, `cor:intra`);
- `thm:rsb` (b) and (c) in their Gaussian form, and `cor:intra` integrated over the disorder and `t`;
- the exact off-shell identity of `lem:offshell`, the covariance of `G̃`, and the indefinite example;
- **`thm:panchenko`** (`prop:sym`, all steps), with `fact:sync` as the hypothesis `SyncFact`; the extension of the GG
  identities to all test functions (`gg_extend`);
- **`lem:gg`** (the GG identities from a small Gaussian perturbation), all steps;
- the concrete model on finite index sets has the law of the `GaussRep` form (`gaussRep_concrete`);
- **`thm:mgordon`**, all steps, with `fact:sync` as the hypothesis `SyncFact`: nets of the shells, comparison of values
  on sets and nets, the expected modulus of `H_t`, the Schur-product facts, the Gaussian maximal inequality, Gaussian
  concentration in the `L¹` form, the symmetrization (Steps 1–4, `Static/MGordon`), and the quantitative final display
  `mgordon_quant` with `thm_mgordon` (Step 5, `Static/MGordonQuant`);
- `rem:rsb-mult` (c): `thm:rsb` (a) for `k = 1` on compact subsets of the shells;
- **`thm:offshell`**, all steps (`Static/OffShell`, `Static/MaureyPisier`): Lipschitz square root (`sqrt_sub_le`), projection onto a shell (`proj_shell`), the expected minimum of Euclidean-Lipschitz functions of a Gaussian vector (`expect_min_ge`), and the off-shell asymptotic matrix Gordon inequality `thm_offshell` (with `fact:sync` as `hsync`);
- **`prop:crossing`**, **`rem:crossing-size`** and **`cor:spacing`** (`Static/Crossing`): the zero-temperature level-crossing identity `prop_crossing`, the jittered identity `prop_crossing_jitter` (together with `interp_C2`, `spacing_small_le`, `continuous_EVmm`, the size bounds `crossing_size_card`, `crossing_size_affine`, and `jitter_value_le`), and `cor_spacing`;
- **`prop:counter`**, all steps: the reduction of the orbit model to six i.i.d. `N(0, 2)` coefficients
  (`orbit_reduction`), `rem:frozen`, the expansion `prop_counter` (with `max_cos_pert` for Step 2), the gap
  `prop_counter_gap`, and the case `k > 2` (`prop_counter_k`).

Every claim of Paper II is now **proved** with no `sorry` and no added axioms (with `fact:sync` entering as the
hypothesis `SyncFact`). Zero stubs remain. All files are imported by `FrozenCGMT.lean`, build cleanly, and every
theorem is verified in `scratch/Axioms.lean`. [Outline of Paper II](#paper-II-outline) lists every claim with its
status, and [Not formalised](#paper-II-todo) lists the material that is not stated in Lean.

**How the Lean statements are formulated.**
- *Sizes.* `n` and `p` are positive reals, not tied to the numbers of rows. A Gram shell is `OnShell c Q L : LᵀL = cQ`,
  and a cross-Gram is `cg c L L' = c⁻¹LᵀL'`. Only `lem:cov` ties `p` to the variance `1/p` of the entries of `X`, and
  `α = n/p` to the factor `√α` of `Ψ_Q`.
- *Operator norms.* `‖Q_L‖` is replaced by any `λ_L` with `Q_L ⪯ λ_L I` (`wᵀQ_Lw ≤ λ_L‖w‖²`), and `‖Σ_L‖` in
  `lem:skewdec` by any `λ_L` with `vᵀΣ_Lv ≤ λ_L‖v‖²`. Taking `λ` equal to the norm gives the paper's statements.
- *Square roots.* `Ψ_Q` is defined with any factors `Â`, `B̂` with `ÂÂᵀ = Q_L`, `B̂B̂ᵀ = Q_R`; the symmetric square roots
  are one choice.
- *Finite measures.* A measure `ν` with finite support (`lem:skewdec`) is a family of points with weights
  `w : S → ℝ`, `w ≥ 0`, `Σ w = 1`.
- *The nested free energy.* `Fnest β m H` is the nested free energy of one realisation `H : I_L × I_R → ℝ`;
  `F_{β,m}(t)` of the paper is its expectation at `H = H_t`.
- *The Gaussian processes* (`Static/Interp`, `Static/RsbGauss`). `Z` and `Ψ_Q` are written as `Z = Ag` and `Ψ_Q = Bg`
  for one standard Gaussian vector `g` (`gaussPi`) and matrices `A`, `B` with `ABᵀ = 0` (independence). The structure
  `GaussRep` asks that `AAᵀ` and `BBᵀ` be the covariances of `lem:cov` (`cov_Z`, `cov_Psi`). The law of a centred
  Gaussian vector is determined by its covariance, so this is the paper's setting. `gaussRep_concrete` (`Static/Model`)
  constructs such `A`, `B` from the concrete model and shows that `g ↦ (Ag, Bg)` has the law of
  `ω ↦ (tr(LᵀXR), Ψ_Q)` on the space of `(X, g, h)`. The landscape `f` is fixed: the paper conditions on it.
- *The concrete model* (`Static/Model`, used by the asymptotic stubs). The noise is one standard Gaussian vector on
  `(n × p) ⊕ ((p × k) ⊕ (n × k))`, read as `(√p X, g, h)`. `Zc`, `PsiC`, `Hc` are `Z`, `Ψ_Q` and `H_t`, and
  `mmSet S_L S_R H = inf_{R ∈ S_R} sup_{L ∈ S_L} H(L,R)` is the min–max value on arbitrary (compact) sets.
  `gaussRep_concrete` links it to the `GaussRep` form on finite index sets.
- *Asymptotic statements.* A sequence of problems is indexed by `j : ℕ`, with sizes `n j`, `p j`. The conclusion
  `liminf_n a_n ≥ c` is written `∀ ε > 0, ∀ᶠ j in atTop, c − ε ≤ a_j`.
- *Cited results enter as hypotheses.* `fact:sync` (Panchenko's synchronization theorem) is the `Prop` `SyncFact`
  (`Static/Panchenko`). Every theorem that depends on it (`prop:sym`, `thm:panchenko`, `thm:mgordon`, `thm:offshell`)
  takes `hsync : SyncFact` as an argument. Of the standard tools the paper uses, the Gaussian maximal inequality
  (`gauss_max_le`), the covering numbers of a ball (`net_exists`, by a volume argument) and Gaussian concentration in
  the `L¹` form `E|F − EF| ≤ K` (`fluct_le_lipschitz`, from the Gaussian Poincaré inequality of Paper I after
  mollification) are proved, and so is the bound on the expected minimum of Lipschitz functions (`expect_min_ge`, with
  `c = 3`: sub-Gaussian moment generating functions by the Maurey–Pisier argument, `Static/MaureyPisier`).
- *Limits of overlap arrays.* "A limit in distribution of overlap arrays on `𝕊_R(Q)`" enters through the properties the
  proof uses (`OverlapArray`): measurable entries, diagonal `Q`, `𝓡_{ℓ'ℓ} = 𝓡_{ℓℓ'}ᵀ`, positive semi-definite
  `kM × kM` Gram matrices, and invariance of the law under transpositions of two replicas. The hypotheses of
  `fact:sync` are replaced in the same way (`ScalarGG`).
- *`fact:sync` checked against the source* (9 December 2026; `citations/`). `panchenko2015`, Theorem 4, is stated for
  the species overlaps of the multi-species SK model: diagonal `1`, weights `λ_s > 0` with `Σλ_s = 1`, conclusion
  `R^s = L_s(Σ_t λ_t R^t)` with `L_s` non-decreasing and `(1/λ_s)`-Lipschitz on `[0,1]`. Its proof uses only
  exchangeability, positive semi-definiteness with constant diagonal (for the ultrametricity theorem and the positivity
  principle) and the multi-species GG identities (38). Panchenko restates it in this general form, with `1`-Lipschitz
  functions of the unweighted sum, in `panchenko2018potts`, Lemma 10 (ii). `SyncFact` is that form. It follows from
  Theorem 4 by rescaling `R^j = Λ^j/c_j`, `λ_j = c_j/Σ_i c_i`, which needs **positive** diagonals `c_j`. So
  `ScalarGG` now requires a positive constant diagonal, and `scalarGG_lam`, `sym_step2`, `prop_sym`, `thm_panchenko`
  take `Q ≻ 0` (and `q ≥ 1`, `λʲ ≠ 0` for `scalarGG_lam`), as in the paper's applications. `SyncFact` asks for the
  structural properties at every `ω` and concludes only for `ℓ ≠ ℓ'`. Both changes make the assumed fact weaker, not
  stronger. The details are in the header of `Static/Panchenko`.
- *The perturbation of `lem:gg`* has finitely many terms, `Θ = Fin T` with `j(θ) = θ + 1`, and `u` uniform on
  `[1,2]^T`. The paper's `Θ` is countable. The bound of `lem:gg` does not depend on `T`, so the proof of
  `thm:mgordon` (`mgordon_quant`) takes `T = j` at the `j`-th size. The countable family of covariances is an
  enumeration `thetaEnum` of the monomials `(q, r, λ, n)` with rational `λ`; slot `i` carries the normalised kernel
  `C_θ(Γ_R)/C_θ(Q_R)` of the `i`-th monomial (`Kslot`; it is `0` when `C_θ(Q_R) = 0`, in which case `C_θ` vanishes on
  the shell). The law of `u` is that of the first `j` coordinates of one `u ∼ U[1,2]^ℕ` (`infinitePi_map_fin`), so
  that `mgordon_step4` sees one probability space `U[0,1] ⊗ U[1,2]^ℕ` of `(t, u)` for all sizes. As in the paper,
  `m = 1` and `τ = n^{3/8}`.

<a id="paper-II-outline"></a>
### Outline of Paper II

Every lemma, proposition, theorem and corollary of Paper II, and every remark that states something to be proved.
"proved" means the claim is formalised with no `sorry` (details in [What is formalised](#paper-II-done)); "stub" means
the statement is in Lean with proof `sorry` (details in [Stubbed](#paper-II-stubs)); "cited" means a result from the
literature that enters as a hypothesis.

| Paper II | Content | Status |
|---|---|---|
| `lem:cov` | covariances of `Z`, `Ψ_Q`, and `D` | proved |
| `rem:frozen` | the Onsager term is constant on the shells | proved (`onsager_const`) |
| `sec:orbit` | orbit algebra; reduction to six i.i.d. `N(0,2)` coefficients | proved (`Static/Orbit`; `orbit_reduction`) |
| `prop:rsb` | the two-level identity, Steps 0–5 | proved |
| `lem:mcs` | matrix Cauchy–Schwarz on shells | proved |
| `thm:rsb` | both displays, (a) `k = 1` | proved |
| `thm:rsb` (b) | symmetric cross-Grams on one side | proved (`thm_rsb_b`) |
| `thm:rsb` (c) | bound by `c_Q sup_t E⟨d_Ld_R⟩_t` | proved (`thm_rsb_c`) |
| `cor:rsb-gap` | gap formula | proved (with a uniform bound `S` on `\|Π\|`) |
| `rem:rsb-mult` (c) | (a) on compact subsets of the shells | proved (`thm_rsb_k1_compact`, for continuous `f`) |
| `rem:rsb-mult` (d) | `k = 1` Gordon bracket `≥ 0` | sign proved; the rest is classical Gordon (Paper I, `Gaussian/Gordon*`) and `lem:offshell` |
| `rem:rsb` (a) | the skew kernel is not a covariance | proved |
| `lem:skewdec` | exact skew decomposition and bound | proved |
| `cor:intra` | within one basin the skew term is `O(1)` | proved, pointwise and integrated (`cor_intra_int`) |
| `prop:crossing` | zero-temperature level-crossing identity | proved (`prop_crossing`, plus `interp_C2`, `spacing_small_le`, `continuous_EVmm`) |
| `rem:crossing-size` | size bounds; jittered identity | proved (`crossing_size_card`, `crossing_size_affine`, `jitter_value_le`, `prop_crossing_jitter`) |
| `cor:spacing` | spacing criterion | proved (`cor_spacing`) |
| `thm:panchenko` | symmetry of GG overlap arrays | proved (`thm_panchenko`), with `fact:sync` as hypothesis |
| `thm:mgordon` | asymptotic matrix Gordon inequality on shells | proved, all steps (Step 3: `fluct_le_lipschitz`, `lem_gg`, `gg_slot`; Step 4: `mgordon_step4`; Step 5: `mgordon_quant`, `thm_mgordon`); depends on `fact:sync` |
| `prop:counter` | finite-`n` counterexample for `k ≥ 2` | proved: Step 1 (`orbit_reduction`), Step 2 (`max_cos_pert`), Steps 3–5 (`prop_counter`), the gap (`prop_counter_gap`) and the case `k > 2` (`prop_counter_k`) |
| `thm:offshell` | off-shell asymptotic Gordon inequality | proved (`thm_offshell`, with `sqrt_sub_le`, `proj_shell`, `expect_min_ge`); depends on `fact:sync` |
| `lem:offshell` (remark) | exact off-shell identity; loss of sign for `k > 1` | proved (`cov_Gtilde`, `offshell_identity`, `symPart_mul_posDef_indef`) |
| `lem:gg` | GG identities from a constant-variance perturbation | proved, all steps (`gg_ibp`, `convex_deriv_diff_le`, `lem_gg`) |
| `lem:near` | near-equal configurations | proved |
| `fact:sync` | Panchenko's synchronization theorem | cited: hypothesis `SyncFact` (checked against `panchenko2015`, Thm 4, and `panchenko2018potts`, Lemma 10) |
| `lem:tourn` | transitive subtournaments | proved |
| `prop:sym` | symmetry (proof of `thm:panchenko`) | proved, all steps (`prop_sym`), with `fact:sync` as hypothesis |
| `app:sync`, verification | extension of the GG identities to all test functions | proved (`gg_extend`) |

<a id="paper-II-done"></a>
### What is formalised

#### Setting and the covariances

| Paper II | Lean (file : theorem) | Coverage |
|---|---|---|
| `lem:cov`, the process `Z`: with `X_ij` i.i.d. `N(0, 1/p)`, `E[Z(x)Z(y)] = p⁻¹⟨LᵀL', RᵀR'⟩_F = n⟨Γ_L^{xy}, Γ_R^{xy}⟩_F` | `Static/Cov`: `linform_cov`, `trace_eq_frob`, `cov_Z`, `cov_Z_cg` | full |
| `lem:cov`, the process `Ψ_Q`: `E[Ψ_Q(x)Ψ_Q(y)] = α⟨Q_L, RᵀR'⟩_F + ⟨LᵀL', Q_R⟩_F` | `Static/Cov`: `PsiQ`, `cov_Psi` | full, with `(g, h)` one standard Gaussian vector on `(p×k) ⊕ (n×k)` |
| `lem:cov`, `eq:D`: `D(x,y) = n⟨Γ_L^{xy} − Q_L, Γ_R^{xy} − Q_R⟩_F − n⟨Q_L, Q_R⟩_F` | `Static/Shell`: `covD_eq` (the algebra); `Static/Cov`: **`lem_cov`** | full |
| `sec:setting`: symmetric and skew matrices are Frobenius-orthogonal | `Static/Shell`: `frob_skew_of_symm`, `symPart_add_skewPart` | full |
| `sec:setting`: on finite index sets, `g ↦ (Ag, Bg)` has the law of the concrete `ω ↦ (Z, Ψ_Q)` for some `A`, `B` with `GaussRep` | `Static/Model`: `mp_sel'` (selecting coordinates preserves the standard Gaussian law), **`gaussRep_concrete`** | full (`A`, `B` are the coefficients of `Z`, `Ψ_Q` in the noise, reindexed by `Fin (N + 1)`) |
| `sec:orbit`: the orbits lie on the shells, `O_θᵀO_φ = O_{φ−θ}`, `Γ¹² = O_{Δθ}`, `Π_sym = 2(1 − cos Δθ)(1 − cos Δφ)`, `Π_skew = 2 sin Δθ sin Δφ`; `tr(L_θᵀXR_φ) = tr(G O_{φ−θ})` with `tr(G O_ψ) = g₁ cos ψ + g₂ sin ψ` | `Static/Orbit`: `rot_T_mul`, `orbit_onShell`, `orbit_cg`, `orbit_piSym`, `orbit_piSkew`, `orbit_bracket`, `orbit_field`, `trace_mul_rot` | the algebra. The law of the six coefficients (i.i.d. `N(0, 2)`) is not formalised |

#### The two-level identity and the scalar case

| Paper II | Lean (file : theorem) | Coverage |
|---|---|---|
| `prop:rsb`, Step 0: the weights are `C¹` in the landscape, `\|∂w(x)/∂H(y)\| ≤ \|β\|(1 + \|m\|)`, and `F` is `1`-Lipschitz for the sup norm; `t ↦ E F(H_t)` is continuous on `[0,1]` and differentiable on `(0,1)` (differentiation under the integral) | `Static/Interp`: `contDiff_wt`, `abs_dw_le`, `norm_DFnest_le`, `Fnest_lipschitz`, `norm_Fnest_Ht_le`, **`prop_rsb`** | full |
| `prop:rsb`, Step 1: `∂F/∂H(y) = w(y)` with `w(L,R) = π(R)ω_R(L)` | `Static/Nested`: `lz`, `om`, `pw`, `wt`, `Fnest`, **`hasFDerivAt_Fnest`** | full (Fréchet derivative) |
| `prop:rsb`, Step 3: `∂ω_R(L)/∂H(y) = βδ_{RR'}(δ_{LL'} − ω_R(L'))ω_R(L)`, `∂π(R)/∂H(y) = −mβω_{R'}(L')(δ_{RR'} − π(R'))π(R)` | `Static/Nested`: `hasFDerivAt_om`, `hasFDerivAt_pw`, `hasFDerivAt_wt`, `Dom_single`, `Dpw_single`, `Dwt_single` | full |
| `prop:rsb`, Step 2: `E[Σ_x w(x)∂_tH_t(x)] = ½ Σ_{x,y} D(x,y) E ∂w(x)/∂H(y)`, by Gaussian integration by parts in `(Z, Ψ_Q)` | `Static/Interp`: `ibp_cross` (`E[(Ag)_x G(Cg+f)] = Σ_y (ACᵀ)_{xy} E ∂_yG`), `ibp_wt`, **`expect_deriv`** | full |
| `prop:rsb`, Step 4: `Σ_{x,y} D(x,y) ∂w(x)/∂H(y) = β(⟨D(x¹,x¹)⟩ − (1+m)⟨D(x¹,x¹′)⟩_same + m⟨D(x¹,x²)⟩)` | `Static/Nested`: `avgDiag`, `avgSame`, `avgPair`, **`collect`** | full, for any kernel `D` |
| `prop:rsb`, Step 5: on the shells only `(βnm/2)⟨Π⟩` survives | `Static/Nested`: **`collect_shell`** (`D = nΠ − c` with `Π(x,y) = 0` when `x`, `y` share `R`); `Static/Shell`: `bracket_shared_R` (`Π = 0` for a shared `R`, since `Γ_R^{xy} = Q_R`); `Static/RsbGauss`: `shell_D` (`D = nΠ − n⟨Q_L, Q_R⟩_F` from `lem:cov`), `Pi2_shared` | full |
| `prop:rsb`, the identity `d/dt F_{β,m}(t) = (βnm/2) E⟨Π⟩_t`, integrated: `E F(H₁) − E F(H₀) = (βnm/2) ∫₀¹ E⟨Π⟩_t dt` | `Static/Interp`: **`prop_rsb_shell`**, `continuous_EavgPair`, **`rsb_identity`** | full |
| `lem:mcs`: `Q_L − sym Γ_L¹² = Δ_LᵀΔ_L/(2n)`, `skew Γ_L¹² = (Δ_LᵀL¹ − L¹ᵀΔ_L)/(2n)`, `Π = Π_sym + Π_skew`, `Π_sym = ‖Δ_LΔ_Rᵀ‖_F²/(4np) ∈ [0, ¼d_L²d_R²]`, `\|Π_skew\| ≤ ‖Q_L‖^{1/2}‖Q_R‖^{1/2}d_Ld_R`, and `Π = ¼d_L²d_R²` for `k = 1` | `Static/Shell`: `mcs_sym`, `mcs_skew`, `skew_cg_eq`, `bracket_split`, `piSym_eq`, `piSym_nonneg`, `piSym_le`, `piSkew_sq_le`, `abs_piSkew_le`, `piSkew_unique`, `bracket_unique` | full. The skew bound needs only `L¹`, `R¹` on the shells |
| `thm:rsb`, Step 1: `V_t − log\|I_R\|/(βm) ≤ F ≤ V_t + log\|I_L\|/β` for every realisation, and in expectation | `Static/Rsb`: `lse_lower`, `lse_upper`, **`Fnest_bounds`**, `integrable_Fnest`, `expect_Fnest_bounds` | full |
| `thm:rsb`, both displays and (a)–(c), for an abstract identity | `Static/Rsb`: `rsb_value`, `rsb_lower`, `rsb_nonneg` (`β → ∞`), `rsb_skew`; (b): `piSkew_of_symm`, `symm_of_orth_cols` (`Static/Shell`) | the passage from the identity to the values (the identity is the hypothesis `hid`; see below) |
| `thm:rsb` on the shells: first display `\|E V₁ − E V₀ − (βnm/2)∫₀¹E⟨Π⟩_t dt\| ≤ ε_{β,m}`; second display `E V₁ ≥ E V₀ − (βnm/2)I₋ − ε_{β,m}`; (a) for `k = 1`: `E V₀ ≤ E V₁` | `Static/Interp`: `rsb_value_gauss`, `rsb_nonneg_gauss`, `integrable_Vmm`; `Static/RsbGauss`: **`thm_rsb`**, **`thm_rsb_lower`** (`skewNeg` is `(Π_skew)₋`), **`thm_rsb_k1`** | full (Gaussian processes as described above) |
| `cor:rsb-gap`: `\|E v₁ − E v₀\| ≤ (βm/2) sup_t E⟨¼d_L²d_R² + c_Q d_Ld_R⟩_t + ε_{β,m}/n`, `d_L ≤ 2(tr Q_L)^{1/2}`, the limit | `Static/Rsb`: `rsb_gap`, `dd_le`, `rsb_gap_tendsto`; `Static/Shell`: `abs_bracket_le`, `frob_sub_le_shell`; `Static/RsbGauss`: **`cor_rsb_gap`** | full, with `sup_t E⟨·⟩_t` replaced by a bound `S` on `\|Π\|` over all pairs of configurations (which `abs_bracket_le` and `frob_sub_le_shell` give) |
| `thm:rsb` (b): if `cg(L¹, L²)` or `cg(R¹, R²)` is symmetric for all pairs, then `E V₀ ≤ E V₁` | `Static/RsbCases`: **`thm_rsb_b`** | full |
| `thm:rsb` (c): `E V₁ ≥ E V₀ − (βnm/2)√λ_L√λ_R sup_t E⟨d_Ld_R⟩_t − ε_{β,m}` | `Static/RsbCases`: `dLdR`, **`thm_rsb_c`** | full (operator norms replaced by Loewner bounds `λ_L`, `λ_R`) |
| `rem:frozen`: `tr(LSLᵀ) = n tr(SQ)` on the shell | `Static/Model`: `onsager_const` | full |
| `prop:counter` (`k > 2`): adding a constant shifts the min–max value | `Static/Model`: `mmSet_add_const` | full (`f` bounded on the whole space, non-empty sets). `prop_counter_k` uses instead `iInf_iSup_add_const` (`Static/Counter`), which needs the bound on the orbits only |
| `prop:counter`, Step 2: for `2π`-periodic `C²` `q` with `\|q\|, \|q'\|, \|q''\| ≤ κ` and `εκ` small, `max_η [c cos η + εq(η)] = c + εq(0) + ε²q'(0)²/(2c) + O((εκ)³)`, with a unique maximiser `η* ∈ (−π/3, π/3)`, `η* = εq'(0)/c + O((εκ)²)` | `Static/Counter`: **`max_cos_pert`** | full |
| `prop:counter`, Steps 3–5: `E V_t = n(c₁ − c₂) + 1/c₁ − (2+2t)/c₂ + O(n^{-1/2})`, uniformly in `t ∈ [0,1]` | `Static/Counter`: `zc` derivatives (`hasDerivAt_zc_comp`), `Ksum` (`K = Σ\|ω_i\|`), `qin` (inner objective in `η = θ+φ`), **`inner_step`** (Step 3, by `max_cos_pert`, uniformly in `φ`), `inner_shift`, `rt`, `wf` (`ρ̃(φ) = ρ_t(−φ,φ)`, `w(φ) = ∂_θρ_t(−φ,φ)`) and their derivatives, `Qf` (`Q = ρ̃ + εw²/(2c₁)`), **`value_expansion`** (Step 4: on `εK ≤ ε₁`, `V_t/n = c₁ − c₂ + εQ(0) − ε²Q'(0)²/(2c₂) + O((εK)³)`), `Lprox`, **`Vorb_sub_Lprox`** (`\|V_t − Lprox\| ≤ C(1+K)⁵/√n` for every coefficient vector), `continuous_Vorb`, `integrable_onePlusK_pow`, `lin6_props`, **`prop_counter`** | full, following the paper's proof: Step 4 compares the inner value in sup norm with the explicit trigonometric polynomial `c₁ − c₂cos φ + εQ(φ)` and applies `max_cos_pert` to it; Step 5 uses the pointwise bound `eq:counter-pointwise` (`K = Σ\|ω_i\|` here, the maximum in the paper; the two differ by a factor at most 6) |
| `prop:counter`: `E V₁ − E V₀ = −2/c₂ + O(n^{-1/2})`, so `E V₁ < E V₀` for large `n` | `Static/Counter`: **`prop_counter_gap`** | full |
| `sec:orbit`, reduction to six coefficients (`prop:counter`, Step 1): on the rotation orbits of the shells with `Q = I`, `k = 2`, `Â = B̂ = I`, and `f = n c₁cos(θ+φ) − n c₂cos φ`, `E V_t` equals `E Vorb` under six i.i.d. `N(0, 2)` coefficients. The coefficients are linear forms `Mω` in the noise with `MMᵀ = 2I` on the shells, and `√t Z + √(1−t) Ψ_Q = √n ρ_t(θ,φ)` on the orbits | `Static/Counter`: `integral_exp_lin_gaussV`, **`map_lin_gaussV`** (`MMᵀ = vI` ⇒ `M_*N(0,1)^{⊗E} = N(0,v)^{⊗F}`, by characteristic functions), `Jm`, `rot_eq_cos_sin`, `rot_mul_rot_T`, `lf`, `orbM`, `orbM_mulVec`, `frob_mul_gram`, `frob_mul_gram2`, `orbM_gram`, `Zc_orbit`, `PsiC_orbit`, **`field_orbit`**, `mmSet_range`, `Worb`, `Worb_props`, `integrable_Worb`, `EVc_orbit`, **`EVc_orbit_gauss6`**, `gram_rot`, **`orbit_reduction`** | full. `EVc_orbit_gauss6` holds for any landscape bounded on the orbits. Measurability of the min–max value comes from its continuity in the coefficients: `iInf_iSup_le_add`, `abs_iInf_iSup_sub_le`, `iInf_iSup_add_const`, `lip_iInf_iSup` (inf–sup values of uniformly bounded families, Lipschitz in a parameter) |
| `prop:counter`, `k > 2`: with `Q = I_k`, fixed columns `L₁`, `R₁` appended (on the shells) and a landscape of the first two columns bounded on the orbits, `E V_t` is that of the case `k = 2` | `Static/Counter`: `embN`, `embN_injective`, `take2_appendCols`, `appendCols_mul_T`, `lf_appendCols`, `onShell_left`, `Yextra`, **`Hc_append`** (`H_t` is the `k = 2` field of the first-two-column noise plus `Yextra`), `integral_coord_gaussV`, `lf_coord_props`, `Yextra_props` (`Yextra` is integrable and centred), `abs_rhoT_le`, **`prop_counter_k`** | full. Orthogonality of the fixed columns to the first two is not used, only the shell condition for `L₀`, `R₀` |
| `rem:rsb-mult` (d): for `k = 1` the Gordon bracket `(⟨ℓ¹,ℓ²⟩ − \|ℓ¹\|\|ℓ²\|)(⟨r¹,r²⟩ − \|r¹\|\|r²\|)` is `≥ 0` | `Static/Shell`: `gordon_bracket_nonneg` | the sign |

#### Locating the skew term

| Paper II | Lean (file : theorem) | Coverage |
|---|---|---|
| `rem:rsb` (a): a positive semi-definite kernel with vanishing diagonal is zero; the skew kernel `K` is symmetric and vanishes on the diagonal of the shells; on the orbit model `K = 2` at a pair of points, so neither `K` nor `−K` is a covariance | `Static/Shell`: `kernel_zero_of_psd`, `skewKernel_symm`, `skewKernel_diag`, `skewKernel_not_cov`; `Static/Orbit`: `skewKernel_orbit`, **`skewKernel_not_psd`** | full |
| `lem:skewdec`, Step 1: `skew((L̄+ℓ¹)ᵀ(L̄+ℓ²)) = skew(L̄ᵀℓ²) − skew(L̄ᵀℓ¹) + skew(ℓ¹ᵀℓ²)` | `Static/SkewDec`: `skew_gram_decomp` | full |
| `lem:skewdec`, the identity `⟨Π_skew⟩ = (2/√(np)) tr Cov(A_L, A_R) + (1/(2np)) Σ_{ab}(⟨C_aa,C_bb⟩ − ⟨C_ab,C_ba⟩)` | `Static/SkewDec`: `second_order`, **`skewdec`** | full, for any finitely supported `ν` (no shell constraint is needed) |
| `lem:skewdec`, the bound (Step 3) | `Static/SkewDec`: `wcs`, `cross_le` (`(k+1)‖C‖_F²`), `flat_C_le`, `C_le` (`‖C‖_F² ≤ ‖Σ_L‖ tr Σ_R`), **`skewdec_bound`** | full (stated as `(n/2)\|⟨Π_skew⟩\| ≤ …`; multiply by `βm`) |
| `cor:intra` | `Static/SkewDec`: **`cor_intra`**; `Static/RsbCases`: **`cor_intra_int`** | full, for each realisation and each `t` (`cor_intra`), and integrated over the disorder and `t ∈ [0,1]` (`cor_intra_int`) |

#### Off the shells and level crossings

| Paper II | Lean (file : theorem) | Coverage |
|---|---|---|
| `lem:offshell`: `E[tr(G̃ᵀA)tr(G̃ᵀB)] = ⟨A,B⟩_F` | `Static/OffShell`: `cov_Gtilde` | full |
| `lem:offshell`: the exact off-shell identity `E V₁ − E V₀ ≈ (βnm/2)∫E⟨Π_off⟩_t dt` | `Static/OffShell`: `GaussRepOff`, `bracketOff`, **`offshell_identity`** | full (from `rsb_identity` with `c = 0`; `Π_off = 0` for a shared `R` when `N_R(R)N_R(R)ᵀ = Γ_R`) |
| `lem:offshell`: `sym(P₁P₂)` is indefinite for `P₁ = diag(1, 9)`, `P₂ = [[1,1],[1,2]]` (both `≻ 0`) | `Static/OffShell`: **`symPart_mul_posDef_indef`** | full |
| `rem:crossing-size`: non-degeneracy forces `\|I_L\|\|I_R\| ≤ N + 1` | `Static/Crossing`: `crossing_size_card` | full (rank of `MMᵀ`) |
| `rem:crossing-size`: affinely dependent `I_R` (`Σc_R R = 0`, `Σc_R = 0`, `c ≠ 0`) makes the covariance singular for every `t` | `Static/Crossing`: `frob_gram_comb`, **`crossing_size_affine`** | full |
| `rem:crossing-size`: `E\|V^η − V\| ≤ η√(2 log(2\|I\|))` for the jittered value | `Static/Crossing`: **`jitter_value_le`** | full (from `gauss_max_le`) |
| `prop:crossing`, Step 5: `P(G_t < h) ≤ h Σ_{x ≠ x'} 2/√(2πσ²_{xx'})` | `Static/Crossing`: `law_linform` (`⟨a,g⟩ ∼ N(0,\|a\|²)`), `prob_window`, `phiIn_eq`, `R2star_ne`, `spacing_nonneg`, **`spacing_small_le`** | full (union bound over the pairs `x ≠ x'`) |
| `prop:crossing`, Step 6: `t ↦ E V_t` is continuous on `[0,1]` | `Static/Crossing`: `Vmm_le_add`, `abs_Vmm_sub_le`, `abs_Vmm_le`, `integrable_abs_linform`, **`continuous_EVmm`** | full (dominated convergence) |
| `prop:crossing`, Step 1: `E V(H_{t₁}) − E V(H_{t₀}) = ½∫_{t₀}^{t₁} E⟨D, ∇²V(H_t)⟩ dt` for `C²` functions `V` with bounded second derivative, `0 < t₀ ≤ t₁ < 1` | `Static/Crossing`: `ibp_cross_pg` (cross Gaussian IBP for `C¹` functions of polynomial growth), **`interp_C2`** | full (differentiation under the integral, then integration by parts) |
| `prop:crossing`: under non-degeneracy, `J(t) = lim_{h↓0} h⁻¹ E[Π(x₁*, x₂*) 1{G_t < h}]` exists on `(0,1)` and `E V₁ − E V₀ = (n/2) ∫₀¹ J(t) dt` (improper at both ends) | `Static/Crossing`: **`prop_crossing`** | full (via `prop_rsb_shell` at `m = 1` on `[t₀, t₁] ⊂ (0,1)` as `β → ∞`, dominated convergence against the explicit tie-hyperplane surface integral `crossingJ`, and `continuous_EVmm`) |
| `rem:crossing-size`: the jittered identity for all non-empty finite index sets (no non-degeneracy hypothesis) | `Static/Crossing`: **`prop_crossing_jitter`** | full (3-block Gaussian lifting `[A | ηC | 0]` / `[B | 0 | ηC]` with `Σ_t^η ⪰ η² I ≻ 0` on `[0,1]`, then `η ↓ 0` via `jitter_value_le`) |
| `cor:spacing` | `Static/Crossing`: `abs_tieRatio_le`, **`cor_spacing`** | full (`\|J(t)\| ≤ Π̄ρ(t)`, then the limit of the truncated integrals. No measurability of `{G_t < h}` is needed) |
| `thm:offshell`, Step 2: `‖√A − √B‖_F ≤ ‖A − B‖_F/(2√λ₀)` on `{A, B ⪰ λ₀}` | `Static/OffShell`: `sqrt_lower` (`a² ⪰ l ⇒ a ⪰ √l`, by eigenvalues), `frob_mul_cols`, **`sqrt_sub_le`** | full |
| `thm:offshell`, Step 2: projection onto an exact shell moves `L` by at most `C δ √n` | `Static/OffShell`: `entry_le_of_quad`, **`proj_shell`** | full, with `C = k/(2√λ₀)`; the upper Loewner bound `Λ` of the paper is not needed |
| `thm:offshell`, Step 4 (the outer union): for `F_j` `K`-Lipschitz in the Euclidean norm of a standard Gaussian vector, `j` in a finite set `J`, `E min_j F_j ≥ min_j E F_j − cK√(log(2\|J\|))` | `Static/MaureyPisier`: `ofReal_exp_integral_le` (Jensen for `exp`, in `ℝ≥0∞`), `lintegral_exp_dual`, `lintegral_exp_dirD_le`, `exp_sub_le_avg` (Jensen in the angle), **`lintegral_exp_sub_le`** (`E exp(λ(F(y) − F(x))) ≤ exp(λ²π²K²/8)` for `C¹` `F`, `‖F'‖ ≤ K`, via `rotP`, `lintegral_rotP` of `Annealed/Poincare`), `lintegral_exp_centred_le`, `integrable_isLip`, **`lintegral_exp_lip_le`** (Lipschitz `F`, by mollification), **`lintegral_exp_lip_pi`** (on `gaussPi`), **`expect_min_ge_three`**; `Static/OffShell`: **`expect_min_ge`** | full, with `c = 3` (the argument gives `17π/24 ≈ 2.23`). Restated on 9 December 2026 with the Euclidean Lipschitz constant: the sup-norm form is too weak for `thm:offshell`, where the Lipschitz constant is `C√n` in the Frobenius norm |
| `thm:offshell`: off-shell asymptotic matrix Gordon inequality `liminf_j (EV1 j - EVaux j) / n j ≥ 0` on compact `K_L, K_R ⊂ {Q ≻ 0}` | `Static/OffShell`: **`thm_offshell`** | full, given `SyncFact` (finite `δ`-nets on `K_L, K_R`, `proj_shell`, `mgordon_quant` on each exact-shell pair, and `expect_min_ge` for the outer union over `R`-slices) |

#### Synchronization

| Paper II | Lean (file : theorem) | Coverage |
|---|---|---|
| `lem:gg`, Step 3: for convex `φ, ψ`, `\|φ'(ξ) − ψ'(ξ)\| ≤ ψ'(ξ+y) − ψ'(ξ−y) + y⁻¹Σ_{z∈{ξ−y,ξ,ξ+y}}\|φ(z) − ψ(z)\|` | `Static/GG`: **`convex_deriv_diff_le`** | full |
| `lem:near`: under the GG identities, `P(ζ_{ℓℓ'} ∈ A for all ℓ ≠ ℓ' ≤ M) ≥ P(ζ₁₂ ∈ A)^{M−1}`, and the positivity statement | `Static/Near`: `GGArray`, `gg_first`, `gg_any`, `near_step`, **`lem_near`**, **`lem_near_pos`** | full. Exchangeability is used only for transpositions of two replicas; the GG identities are assumed for all bounded measurable `Φ` of the off-diagonal entries and all bounded measurable `ψ` |
| `lem:tourn` (Stearns): a tournament on `2^{r−1}` vertices has a transitive subtournament on `r` vertices | `Static/Tournament`: **`exists_transitive`**, `exists_transitive'` | full (only totality of the tournament is used) |
| `prop:sym`, Step 2: `2((𝓡^{ab})² + (𝓡^{ba})²) − (𝓡^{ab} + 𝓡^{ba})² = (𝓡^{ab} − 𝓡^{ba})²` | `Static/Sym`: `sq_asym` | the identity |
| `prop:sym`, Step 5: `‖U_i^c‖² ≤ κ + η`, `‖U_1^c − U_2^c‖² ≤ 4κ/r + 4η`, and `x̄ − ȳ ≥ ā/2` forces `ā/2 ≤ 2√(κ+η)(4κ/r + 4η)^{1/2}` | `Static/Sym`: `avgv`, `avg_bounds`, **`asym_avg_le`** | full, for Gram vectors in any real inner product space |
| `prop:sym`, Step 1: Gram vectors `ρ^ℓ_a` with `𝓡^{ab}_{ℓℓ'} = ⟨ρ^ℓ_a, ρ^{ℓ'}_b⟩` | `Static/Panchenko`: `sym_step1` | full (`B = √G` from the C*-algebra structure of matrices) |
| `prop:sym`, Step 2: the arrays `Λ^{q,λ}` (`q ≥ 1`, `λ ∈ [−1,1]^k ∖ {0}`) satisfy the hypotheses of `fact:sync`; the diagonal `(Q^{∘q}λ,λ) > 0` by the Schur product theorem | `Static/Panchenko`: `posSemidef_hpow`, `posDef_hpow`, `lamCompress_psd`, **`scalarGG_lam`** | full |
| `prop:sym`, Step 2: three applications of `fact:sync`: `𝓡^{cc} = 𝖫_c(T)`, `𝓡^{ab} + 𝓡^{ba} = S_{ab}(T)`, `(𝓡^{ab})² + (𝓡^{ba})² = P_{ab}(T)`, so `\|𝓡^{ab} − 𝓡^{ba}\| = 𝒜_{ab}(T)` with `𝒜_{ab} = √((2P_{ab} − S_{ab}²)₊)` continuous | `Static/Panchenko`: **`sym_step2`** | full, given `SyncFact` |
| `prop:sym`, Step 3: the trace array satisfies the hypotheses of `lem:near` (`T = Σ_c Λ^{1,e_c}`) | `Static/Panchenko`: **`trace_ggArray`** | full |
| `prop:sym`, Steps 3–5: the asymmetry function vanishes a.s. on `T₁₂` (positive-probability level `δ`, a short interval of traces by a rational cover, `lem:near`, then `sym_core`) | `Static/Panchenko`: `ae_swap`, `ae_pair`, **`asym_null`** | full |
| `prop:sym`, `thm:panchenko`: `𝓡_{ℓℓ'} = 𝓡_{ℓℓ'}ᵀ` a.s. for `ℓ ≠ ℓ'` | `Static/Panchenko`: **`prop_sym`**, **`thm_panchenko`** | full, given `SyncFact`. Symmetry of `𝓡₀₁` is moved to every pair by exchangeability (two transpositions) |
| `thm:mgordon`, Step 2: `C_θ(Γ) = ∏_j (Γ^{∘q}λʲ, λʲ)^{n_j}` is a positive semi-definite kernel on the configurations, with a positive constant diagonal on the shell when `Q ≻ 0` | `Static/Panchenko`: `posSemidef_prod_hpow`; `Static/MGordon`: `covMono_psd`, `covMono_diag_pos` | full |
| `lem:gg`, Step 1: Gaussian integration by parts for Gibbs averages, `E⟨Φ Y_θ(σ₀)⟩ = ξ E⟨Φ(Σ_{ℓ<s} K_θ(σ₀,σ_ℓ) − sK_θ(σ₀,σ_s))⟩` | `Static/GGPert`: **`gg_ibp`** | full |
| `lem:gg`: `E_u\|Δ^GG\| ≤ 22·2^{j(θ)}(1 + √v)/τ` (Steps 2–4) | `Static/GGPert`: **`lem_gg`** | full. The Lean statement also assumes that each `H(·, σ)` is integrable (`hHint`), which the paper uses implicitly to define `E𝓕` |
| `app:sync`, verification: GG identities for the monomial covariances with rational `λ` and continuous `Φ` imply `GGMat` (all bounded measurable test functions) | `Static/Panchenko`: **`gg_extend`** | full |

#### The matrix Gordon inequality

| Paper II | Lean (file : theorem) | Coverage |
|---|---|---|
| `thm:mgordon`, Step 1: a subset of a shell has a `δ`-net inside it (in `‖L − L'‖_F/√n`) with at most `(C/δ)^{nk}` points | `Static/MGordon`: `card_sep_le` (volume bound for separated sets), `net_of_bounded` (greedy net), `vecE`, `net_exists'`, **`net_exists`** | full, with `C = 1 + 2√(tr Q)` |
| `thm:mgordon`, Step 1: the values on the sets and on `δ`-nets differ by at most the modulus at scale `δ` | `Static/MGordon`: **`mmSet_net_le`** | full |
| `thm:mgordon`, Step 1: `E ω_t(δ) ≤ n(Cδ + ϖ(δ))` | `Static/MGordon`: `opn`, `abs_trace_le_opn` (`\|tr(AᵀWB)\| ≤ ‖W‖‖A‖_F‖B‖_F`), `abs_frob_mul_le`, `integral_le_sqrt`, `opn_sq_integral_le` (`E‖W‖² ≤ 32c₁(n+p)`, from Paper I's `opnorm_moment`), `noise_expect`, `modulus_pt`, **`modulus_expect_le`** | full. The statement assumes that `ϖ` is a `Modulus` (non-decreasing), as in the paper; `C` is uniform in `j` because `p_j/n_j` is bounded |
| `thm:mgordon`, Step 2: Gaussian maximal inequality `E max_x \|Y_x\| ≤ σ√(2 log 2\|I\|)` | `Static/MGordon`: `mgf_linform`, `integrable_exp_linform`, **`gauss_max_le`** | full |
| `thm:mgordon`, Step 3: `E\|F − EF\| ≤ K` for `F` `K`-Lipschitz in a standard Gaussian vector | `Static/MGordon`: **`fluct_le_euclid_lip`** (Euclidean norm), **`fluct_le_lipschitz`** (sup norm, a special case) | full: mollify `F` (`W2/Mollify`), apply the Gaussian Poincaré inequality (Paper I) to the mollification, then `\|x\| ≤ x²/(2K) + K/2` |
| `thm:mgordon`, Step 4: if the GG defects of random weights on configurations on `𝕊_R(Q)` tend to `0` (averaged over `u`) for every rational monomial covariance and every continuous `\|Φ\| ≤ 1`, then `E_uE⟨‖skew Γ_R^{12}‖_F⟩ → 0` | `Static/MGordon`: `ovAvg`, `ggDefectOv`, **`mgordon_step4`** | full, given `SyncFact`: the overlap arrays are realised on one compact space of arrays (by the inverse CDF of i.i.d. uniform variables), their laws have a cluster point (the probability measures on a compact space form a compact space), the limit satisfies `GGMat` (`gg_extend`), and `thm_panchenko` gives a contradiction |
| `rem:rsb-mult` (c): for `k = 1`, `E V₀ ≤ E V₁` on compact non-empty subsets of the shells | `Static/MGordon`: **`thm_rsb_k1_compact`** | full, for continuous `f` (`thm_rsb_k1` on `δ`-nets, then `δ → 0`) |
| `thm:mgordon`, Step 2: independent Gaussian processes `Y_θ`, `θ < T`, on the outer net with covariances `K_θ`, for any positive semi-definite `K_θ` with `\|K_θ\| ≤ 1` and constant diagonal; `Y_u` is linear in the Gaussian vector with row norms `≤ 2` for `\|u\| ≤ 3` | `Static/MGordonQuant`: `psd_factor`, `blockB`, `exists_pertCov`, `thetaEnum`, `Kslot`, **`exists_pert`**, `Yu_mat`, `Yu_lip` | full |
| `thm:mgordon`, Step 3: the perturbed free energy has `E\|F − EF\| ≤ a + 2τ` when the landscape is `a`-Lipschitz in its Gaussian vector; the GG defects of the perturbed outer measure, averaged over `(t, u)`, are `O((1 + √(βρ + 2τ))/τ)` with `ρ² = 3n⟨Q_L, Q_R⟩_F` the row norm on the shells | `Static/MGordonQuant`: **`fluct_Fpert`**, `rows_shell`, **`gg_fixed`**, **`gg_avg`**, **`gg_slot`** | full |
| `thm:mgordon`, Step 5 on the nets: `E V₀ − E V₁ ≤ 2(τ/β)·2√(2 log(2\|𝒩_R\|)) + (βn/2) tr Q_L · E_{t,u}E⟨‖skew Γ_R^{12}‖_F⟩ + ε_{β,1}` | `Static/MGordonQuant`: `skewNeg_le` (`(Π_skew)₋ ≤ tr Q_L ‖skew Γ_R^{12}‖_F`), `avgPair_le_outer`, **`chain_u`**, `J_eq`, **`chain_avg`** | full: `thm_rsb_lower` for the perturbed landscape, `V` 1-Lipschitz in sup norm, `gauss_max_le` |
| `thm:mgordon`, Step 1 for general `k`: integrability of the min–max, `\|E V_t(S) − E V_t(𝒩)\| ≤ δE_n + nϖ(δ)`, and `E V_t(𝒩)` in the `GaussRep` form | `Static/MGordonQuant`: **`integrable_mmSet_shell`**, **`EVc_net_le`**, **`EVc_net_eq`**, `f_bdd_net`, `En_le` | full; `f` need not be continuous (it is bounded on the shell sets by its modulus and its values on a net) |
| `thm:mgordon`, the quantitative final display (Step 5) and the theorem | `Static/MGordonQuant`: **`quant_j`**, **`mgordon_quant`**, **`thm_mgordon`** | full, given `SyncFact`. `C = max(C_L, C_R, C_m, 1)` with `C_L`, `C_R` the net constants and `C_m` the noise constant; the perturbation term divided by `n` and the averaged GG defects are both `O(n^{-1/8})` |
| `prop:sym`, Steps 4–5 together: `2^{2r−1}` replicas with nearly constant diagonal overlaps and asymmetry `≥ δ` give `δ ≤ 2√(κ+η)(4κ/r + 4η)^{1/2}`; this is `< δ` for `r` large and `η` small | `Static/Sym`: **`sym_core`**, **`sym_contra`** | full. The bound `\|𝖫_c(q)\| ≤ κ` is a hypothesis (the paper gets it from the support of `T₁₂`) |

### How the identity of `prop:rsb` enters

`Static/Rsb` proves the comparison of values for any random landscapes `H₀`, `H₁` that satisfy the integrated identity
`E F(H₁) − E F(H₀) = (βnm/2) I` (hypothesis `hid`), together with a sign or size condition on `I` (`I ≥ 0`, `I ≥ −I₋`,
`I ≥ −c_Q S`, `|I| ≤ S`). `Static/Interp` proves the identity for the Gaussian interpolation
`H_t = √t Z + √(1−t) Ψ_Q + f` (`rsb_identity`), and `Static/RsbGauss` combines the two on the Gram shells.

<a id="paper-II-stubs"></a>
### Stubbed

None — all stubs (`prop_crossing`, `prop_crossing_jitter`, `thm_offshell`) have been proved with no `sorry`.

<a id="paper-II-todo"></a>
### Not formalised

- `fact:sync` (Panchenko's synchronization theorem, `panchenko2015`, Theorem 4, in the form of `panchenko2018potts`,
  Lemma 10 (ii)) is cited and enters as the hypothesis `SyncFact`.
- The second form of `prop:crossing` (density of the spacing at `0⁺` times a conditional expectation) is a rewriting
  of the first, by definition of the conditional expectation as a limit of ratios; it is not stated separately.
- The random landscape `f` (independent of `(X, g, h)`, `E max|f| < ∞`) of `sec:two-level`: the Lean statements fix
  `f`, as the paper's proofs condition on it; integrating over `f` is not written out.
- Heuristic or numerical remarks: `rem:rsb-mult` (a)–(b), `rem:rsb` (b)–(c), `rem:regimes`, the heuristic link after
  `rem:crossing-size`, `rem:mgordon`, `rem:remaining`, the Laplace computation after `cor:intra`, and the numerical
  experiments (`sec:numerics`).
