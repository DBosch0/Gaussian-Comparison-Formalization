# Lean 4 Formalisation of Gaussian Comparison Papers

Lean 4 (`leanprover/lean4:v4.37.0-rc1`) + Mathlib formalisation of two companion papers on Gaussian comparison for high-dimensional matrix variables:

1. **Paper I — *A Frozen Gaussian Comparison for High-Dimensional Training Dynamics*** ([detailed claim map & notes](docs/paper1.md))
2. **Paper II — *A Matrix Gordon Inequality for Non-Convex Min–Max Problems via Nested Gibbs Measures*** ([detailed claim map & notes](docs/paper2.md))

**Verification status.** Every rigorous theorem, proposition, lemma, and corollary of both papers is formally proved with **zero `sorry`s** and **zero custom axioms** (only Lean's standard `{propext, Classical.choice, Quot.sound}`). In Paper II, the one published structural result cited from the literature — Panchenko's synchronization theorem (`fact:sync`) — enters explicitly as the hypothesis `SyncFact` (`FrozenCGMT/Static/Panchenko.lean`).

---

## Building and Verifying

Requires [elan](https://github.com/leanprover/elan) (Lean 4 toolchain manager). From this directory (`lean/`):

```sh
lake exe cache get   # once: fetch prebuilt Mathlib oleans
lake build           # build all modules in FrozenCGMT
```

To audit every formalised theorem for `sorryAx` or custom axioms:

```sh
lake lean scratch/Axioms.lean | grep -vE "propext|Classical\.choice|Quot\.sound|depends on axioms: \[\]|does not depend on any axioms"
```

Expected output: **empty** (exit code 0).

---

## Main Results at a Glance

### Paper I — Frozen Gaussian Comparison for Training Dynamics

See [docs/paper1.md](docs/paper1.md) for the complete theorem-by-theorem reference, coverage notes, and architecture details.

| Paper I Claim | Lean Module | Key Theorems |
|---|---|---|
| Block-definite saddle points & frozen path (`lem:B`, `thm:blockdef`) | [`BlockDefinite.lean`](FrozenCGMT/BlockDefinite.lean), [`Existence.lean`](FrozenCGMT/Existence.lean), [`SaddleSmooth.lean`](FrozenCGMT/SaddleSmooth.lean) | `existsUnique_zero_of_deriv`, `saddle_contDiff`, `inv_fromBlocks_schur` |
| Fixed-point existence & uniqueness (`prop:fp-exist`, `cor:fp-unique`) | [`Frozen/FPExist.lean`](FrozenCGMT/Frozen/FPExist.lean), [`W2/PopSeq.lean`](FrozenCGMT/W2/PopSeq.lean) | `FPData.fp_exist_sym`, `PopSol.unique`, `fp_unique_of_eqs` |
| Exact IBP identities (`prop:O1`, `prop:O2`, `prop:V`) | [`Frozen/O1.lean`](FrozenCGMT/Frozen/O1.lean), [`Frozen/O2.lean`](FrozenCGMT/Frozen/O2.lean), [`Frozen/V.lean`](FrozenCGMT/Frozen/V.lean) | `prop_O1`, `prop_O2`, `prop_V` |
| Main frozen comparison & row laws (`thm:main`, `cor:rowlaw`) | [`Frozen/VarBound.lean`](FrozenCGMT/Frozen/VarBound.lean), [`Frozen/RowJoint.lean`](FrozenCGMT/Frozen/RowJoint.lean), [`General/ValueCubic.lean`](FrozenCGMT/General/ValueCubic.lean) | `frozen_comparison_full`, `joint_order`, `joint_rowlaw_L`, `joint_value_fluct_cubic` |
| Smooth observables, `W₂`, & chaos (`thm:obs`, `cor:obs-smooth`, `thm:obs-w2`, `cor:chaos`) | [`Annealed/Paper.lean`](FrozenCGMT/Annealed/Paper.lean), [`W2/RatesPaper.lean`](FrozenCGMT/W2/RatesPaper.lean), [`W2/ChaosJoint.lean`](FrozenCGMT/W2/ChaosJoint.lean), [`Annealed/BlockES.lean`](FrozenCGMT/Annealed/BlockES.lean) | `PopSol.obs_paper`, `PopSol.obs_smooth_paper`, `obs_w2_paper`, `chaos_joint`, `PopSol.obs_smooth_paper_block` |
| Non-convex GD & SGD (`thm:nonconvex`, `thm:sgd`) | [`MSR/NonConvex.lean`](FrozenCGMT/MSR/NonConvex.lean), [`MSR/SGD.lean`](FrozenCGMT/MSR/SGD.lean), [`MSR/SGDLimit.lean`](FrozenCGMT/MSR/SGDLimit.lean), [`MSR/ObsVarBlockLam.lean`](FrozenCGMT/MSR/ObsVarBlockLam.lean) | `thm_nonconvex`, `thm_sgd`, `sgd_limit`, `obs_var_tail_ann_sgd_lam` |
| Long-time limit & Gordon edge (`thm:longtime`, `lem:gedge`, `prop:Scrit`) | [`MSR/LongTimeGD.lean`](FrozenCGMT/MSR/LongTimeGD.lean), [`Gaussian/GedgeLimit.lean`](FrozenCGMT/Gaussian/GedgeLimit.lean), [`Gaussian/Scrit.lean`](FrozenCGMT/Gaussian/Scrit.lean) | `longtime_W2_full`, `gedge_AO`, `scrit_AO` |
| Convex dynamics: BEN, Galerkin, merely convex (`prop:ben-principle`, `lem:galerkin`, `thm:ben-ct`, `thm:reg`, `thm:convex`) | [`BEN/PrincipleDomain.lean`](FrozenCGMT/BEN/PrincipleDomain.lean), [`BEN/GalerkinH1.lean`](FrozenCGMT/BEN/GalerkinH1.lean), [`BEN/CtInstances.lean`](FrozenCGMT/BEN/CtInstances.lean), [`Convex/ClassA.lean`](FrozenCGMT/Convex/ClassA.lean), [`Convex/ClassB.lean`](FrozenCGMT/Convex/ClassB.lean), [`Convex/ClassBBlock.lean`](FrozenCGMT/Convex/ClassBBlock.lean) | `gs_principle_L2`, `galerkin_rate_H1`, `ben_ct`, `reg_ct`, `convex_a`, `convex_b`, `convex_b_block`, `convexGen_b_block` |
| Ridge cross-check & Marchenko–Pastur (`thm:ridge`, `prop:svd`, `prop:mp`) | [`Ridge/Action.lean`](FrozenCGMT/Ridge/Action.lean), [`Ridge/MPAS.lean`](FrozenCGMT/Ridge/MPAS.lean), [`Ridge/MPIdentLow.lean`](FrozenCGMT/Ridge/MPIdentLow.lean) | `ridge_concl`, `marchenko_pastur_ae`, `ridge_mp_all` |
| Classical Gordon auxiliary problem (`lem:psiold`, `lem:reduction`, `prop:gordon`) | [`Gaussian/GordonAux.lean`](FrozenCGMT/Gaussian/GordonAux.lean), [`Gaussian/GordonValue.lean`](FrozenCGMT/Gaussian/GordonValue.lean) | `gordon_reduction`, `prop_gordon` |

### Paper II — Matrix Gordon Inequality via Nested Gibbs Measures

See [docs/paper2.md](docs/paper2.md) for the complete claim-by-claim outline, coverage tables, and formulation notes.

| Paper II Claim | Lean Module | Key Theorems |
|---|---|---|
| Covariances & matrix Cauchy–Schwarz (`lem:cov`, `lem:mcs`) | [`Static/Cov.lean`](FrozenCGMT/Static/Cov.lean), [`Static/Shell.lean`](FrozenCGMT/Static/Shell.lean) | `lem_cov`, `mcs_sym`, `mcs_skew`, `abs_piSkew_le` |
| Two-level nested identity & scalar Gordon (`prop:rsb`, `thm:rsb`, `cor:rsb-gap`) | [`Static/Interp.lean`](FrozenCGMT/Static/Interp.lean), [`Static/RsbGauss.lean`](FrozenCGMT/Static/RsbGauss.lean), [`Static/RsbCases.lean`](FrozenCGMT/Static/RsbCases.lean) | `prop_rsb_shell`, `rsb_identity`, `thm_rsb`, `thm_rsb_k1`, `cor_rsb_gap` |
| Exact skew decomposition & intra-basin bound (`lem:skewdec`, `cor:intra`) | [`Static/SkewDec.lean`](FrozenCGMT/Static/SkewDec.lean), [`Static/RsbCases.lean`](FrozenCGMT/Static/RsbCases.lean) | `skewdec`, `skewdec_bound`, `cor_intra`, `cor_intra_int` |
| Level-crossing & jittered identities, spacing (`prop:crossing`, `rem:crossing-size`, `cor:spacing`) | [`Static/Crossing.lean`](FrozenCGMT/Static/Crossing.lean) | `prop_crossing`, `prop_crossing_jitter`, `cor_spacing` |
| GG identities & Panchenko symmetry (`lem:gg`, `lem:near`, `lem:tourn`, `thm:panchenko`) | [`Static/GGPert.lean`](FrozenCGMT/Static/GGPert.lean), [`Static/Near.lean`](FrozenCGMT/Static/Near.lean), [`Static/Tournament.lean`](FrozenCGMT/Static/Tournament.lean), [`Static/Panchenko.lean`](FrozenCGMT/Static/Panchenko.lean) | `lem_gg`, `lem_near`, `exists_transitive`, `thm_panchenko` |
| Asymptotic matrix Gordon on shells (`thm:mgordon`) | [`Static/MGordon.lean`](FrozenCGMT/Static/MGordon.lean), [`Static/MGordonQuant.lean`](FrozenCGMT/Static/MGordonQuant.lean) | `mgordon_step4`, `mgordon_quant`, `thm_mgordon` |
| Finite-`n` counterexample for `k ≥ 2` (`prop:counter`) | [`Static/Orbit.lean`](FrozenCGMT/Static/Orbit.lean), [`Static/Counter.lean`](FrozenCGMT/Static/Counter.lean) | `orbit_reduction`, `prop_counter`, `prop_counter_gap`, `prop_counter_k` |
| Off-shell asymptotic Gordon & identity (`thm:offshell`, `lem:offshell`) | [`Static/OffShell.lean`](FrozenCGMT/Static/OffShell.lean), [`Static/MaureyPisier.lean`](FrozenCGMT/Static/MaureyPisier.lean) | `sqrt_sub_le`, `proj_shell`, `expect_min_ge`, `offshell_identity`, `thm_offshell` |

---

## Repository Structure

```text
lean/
├── README.md                  # This overview
├── docs/
│   ├── paper1.md              # Full theorem-by-theorem reference for Paper I
│   └── paper2.md              # Full outline and reference for Paper II
├── python/                    # Python scripts and outputs used for numerical simulations in the papers
├── lakefile.toml              # Lake build configuration
├── lean-toolchain             # Lean 4 version (v4.37.0-rc1)
├── FrozenCGMT.lean            # Root module importing every file in FrozenCGMT/
├── scratch/
│   └── Axioms.lean            # Axiom & sorry audit (#print axioms for all theorems)
└── FrozenCGMT/
    ├── *.lean                 # Core building blocks (BlockDefinite, Sylvester, Gronwall, Stein, ...)
    ├── Gaussian/              # IBP, Poincaré, Kahane/Gordon/CGMT, operator-norm tails, Gordon form
    ├── Topology/              # Brouwer fixed-point theorem & homotopy continuation
    ├── W2/                    # Wasserstein-2 metric, gluing, completeness, chaos, rates
    ├── Frozen/                # Paper I: abstract frozen-path model, IBP identities, fixed-point existence
    ├── Estimates/             # Paper I: block-definite crossing & first-order estimates
    ├── Annealed/              # Paper I: annealed expectations, Poincaré over row inputs, observables
    ├── General/               # Paper I: cubic value bounds, C¹ regularity, annealed gaps
    ├── Mask/ & MSR/           # Paper I: causal/masked models, non-convex GD, SGD, long-time limit
    ├── LongTime/              # Paper I: abstract gradient-descent contraction & Moore–Osgood
    ├── Legendre/ & BEN/       # Paper I: shifted Legendre polynomials, BEN principle, Galerkin, CT limit
    ├── Convex/                # Paper I: gradient-flow stability, regularised conjugates, merely convex limits
    ├── Ridge/                 # Paper I: quadratic SVD reduction, Stieltjes transforms, Marchenko–Pastur
    └── Static/                # Paper II: nested Gibbs measures, crossings, synchronization, matrix Gordon, off-shell
```
