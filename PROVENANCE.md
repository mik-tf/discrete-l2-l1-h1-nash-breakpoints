# Provenance

Author model family: Gemini (Google)
Referee model family: ChatGPT (OpenAI)
Priority auditor model family: ChatGPT (OpenAI)

## Commit log

| Date (UTC) | Milestone |
|:--|:--|
| 2026-12-30 | Literature, Lean Zulip, and news priority checks completed across all six bibliographic sources and local archives. |
| 2026-12-30 | Zero-libm C99 certifier (`certify_discrete_nash.c`), 50-digit Python verifier (`verify.py`), and collision-free figures (`make_figures.py`). |
| 2026-12-30 | Standalone Lean 4 development (`lean/Challenge.lean`, `lean/DiscreteNash/`) built cleanly with `leanchecker` and `lean-challenge-check`. |
| 2026-12-30 | Manuscript (`paper.md`), companion introduction (`intro/intro.md`), cross-family refereeing, and Part A verification. |

## Authorship

- Idea and mathematical direction: Michaël Perreault.
- AI assistance: disclosed in the paper's `Use of AI` section using canonical product-family names (`Gemini (Google)`, `ChatGPT (OpenAI)`, `Qwen (Alibaba)`), verified by an independent cross-family referee (`MT-431`).

## Unformalized-Prose Lemma Inventory

| Lemma / Result | Status | Why not in Lean/C99 | Checked by independent referee family |
|:--|:--|:--|:--|
| Theorem 2(1) equality characterization (`u` monotone in modulus and constant-sign on active block) | new | Energy drop `abs_energy_le`, `abs_energy_lt_of_sign_change`, and `monotone_rearrangement_energy_le` are in Lean 4; equality characterization via absence of downward gap crossings is elementary prose | ChatGPT (OpenAI) |
| Lemma 1 (Compactness on `S_N`, Euler-Lagrange equation (13), and one-sided tail bound `x_s <= h` for `s < N`) | new | Sphere compactness and directional-derivative KKT variation on `R_+^N` are prose | ChatGPT (OpenAI) |
| Lemma 2 (General-`s` inductive positivity `d_j > 0` and all-`N` exclusion for `lambda >= 2/sqrt(5)`) | new | Conditional `s = 3` and `s >= 4` algebraic exclusions (`s3_exclusion` without unused `hx3_le`, `s4_ge_exclusion`) and finite C99 rational checks are formalized; `s = 1` disposal and finite-induction propagation of `d_j > 0` for arbitrary `s` are prose | ChatGPT (OpenAI) |
| Theorem 1(1)-(3) (`N >= 3` general uniqueness up to sign/scale; `N = 2` branch on `(0, t_*]` including `L_2` eigenproblem at `lambda = 0`) | new | `twoSite_lambda_strictAnti`, `twoSite_breakpoints`, `twoSite_attains`, `n1_sharp_eq`, `n2_branch_ineq`, and `n2_breakpoint_ineq` are in Lean 4; general-`N` global uniqueness, `(0, t_*)` branch, and `lambda = 0` `L_2` spectral proof are prose (`verify.py` samples finite trials and optimization) | ChatGPT (OpenAI) |
| Proposition 3 (`N >= 3` negative Rayleigh quotient of `M_v` on `w = (e_2 + e_3)/sqrt(2)`) | new | Exact `N = 2, t = 1/4` trace `-1/3` and eigenvector identities are in Lean 4 (`psd_obstruction_trace`) and C99 (with orthogonal eigenvector status by symmetry in prose); `N >= 3` universal witness `w = (e_2 + e_3)/sqrt(2)` in reverse coordinates is prose (`make_figures.py` plots `lambda_min(M_v)` at `N = 12`) | ChatGPT (OpenAI) |
| Remark 4 (Candidate trigonometric thresholds `lambda_s` for `s >= 3`) | new | Outlook remark outside proved scope (optimality below `2/sqrt(5)` not proved); matches direct Euler-Lagrange evaluations to `< 1e-46` for `s = 1..30` in `verify.py` | ChatGPT (OpenAI) |
| Classical Nash, Carlen-Loss, GN, compressed modes, and discrete lattice background (`[Nas58]`, `[CL93]`, `[DD02]`, `[Dol21]`, `[OLCO13]`, `[BCO17]`, `[ILZ15]`, `[Eri26]`) | cited | Classical and external cited literature | ChatGPT (OpenAI) |

## Cross-Family Adversarial Priority Audit

- Auditor model family: ChatGPT (OpenAI)
- Adjacent works audited: `[Nas58]` (`doi:10.2307/2372841`, full continuous Fourier proof inspected), `[CL93]` (`doi:10.1155/S1073792893000224`, verified via publication metadata and Dolbeault's Section 4.4 proof reconstruction), `[DD02]` (`doi:10.1016/S0021-7824(02)01266-7`, proof body inspected), `[Dol21]` (`doi:10.1007/s00032-021-00341-y`, proof body inspected), `[OLCO13]` (`doi:10.1073/pnas.1318679110`, compressed modes / `L^1`-penalized Dirichlet energy minimization inspected), `[BCO17]` (`doi:10.1137/140956725`, compact support of compressed modes), `[ILZ15]` (`doi:10.1007/s13373-014-0060-8`, `arXiv:1407.0675`, proof body inspected), `[Eri26]` (`https://github.com/lluiseriksson/discrete-nash-gagliardo-nirenberg-zd`, main TeX and Appendix A source files inspected).
- Verdict: CLEAR for the combined finite-chain result. `[Nas58]` and `[CL93]` treat continuous Euclidean Nash inequalities; `[DD02]` and `[Dol21]` address continuous Gagliardo-Nirenberg inequalities via entropy and flows; `[OLCO13]` and `[BCO17]` study continuous `L^1`-penalized PDE eigenfunctions (compressed modes); `[ILZ15]` optimizes `L^infty` point evaluation via lattice Green's functions; `[Eri26]` shares modulus contraction and symmetric nearest-neighbor energy slopes on `Z^d` (including `(t,1,t)` with energy `2(1-2t+2t^2)`). None of the examined proof bodies or intermediate estimates establishes the combined finite-path `{0, ..., N}` (`u_0 = 0`, free right end) additive `L^2-L^1-H^1` breakpoints `lambda_1 = 2` and `lambda_2 = 2/sqrt(5)` with difference-propagation support exclusion.

## Not done

- No human referee has examined the proof.
- Full all-support classification below `2/sqrt(5)` for `N >= 3`, higher-dimensional lattices, and periodic boundary conditions lie outside the proved scope.
- Numerical checks in `code/` test finite ranges only and are not part of any proof.
