# Sharp Discrete L2-L1-H1 Nash / Gagliardo-Nirenberg Inequality and Exact Free-Boundary Breakpoints

Michaël Perreault, ORCID [0009-0003-0017-7658](https://orcid.org/0009-0003-0017-7658), Independent researcher.

Version 1.0.1, 2026-12-31. Research paper (DOI: [10.5281/zenodo.25837400](https://doi.org/10.5281/zenodo.25837400)).

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25837400.svg)](https://doi.org/10.5281/zenodo.25837400)

On the finite lattice `{0, 1, ..., N}` (`N >= 1`) with left Dirichlet condition `u_0 = 0` and free right endpoint, this research paper establishes the exact sharp constants and unique extremizers (up to sign and scaling) for the scale-invariant additive Nash / Gagliardo-Nirenberg inequality `||u||_2^2 <= C_N(lambda) (E(u) + lambda ||u||_2 ||u||_1)` across all `N >= 1` and `lambda >= 2/sqrt(5)`.

## Main results

- **One-site regime (`N = 1` for all `lambda >= 0`; `N >= 2` for `lambda >= 2`).** `C_N(lambda) = 1 / (1 + lambda)`, uniquely attained up to sign and scaling by the Kronecker delta `(0, ..., 0, 1)`.
- **Two-site regime (`N >= 2`, `lambda in [2/sqrt(5), 2]`).** Parameterized bijectively by the tail ratio `t = u_{N-1} / u_N in [0, 1/2]` via `lambda(t) = 2(1 - t - t^2) / ((1 - t) sqrt(1 + t^2))` and `F(t) = (3 - 3t - 4t^3) / ((1 - t)(1 + t^2))`, yielding the `N`-independent sharp constant `C_N(lambda(t)) = 1 / F(t)`, uniquely attained up to sign and scaling by `(0, ..., 0, t, 1)`. At the second breakpoint `t = 1/2`, `lambda(1/2) = 2/sqrt(5)`, `F(1/2) = 8/5`, and `C_N(2/sqrt(5)) = 5/8`. (For `N = 2` alone, the two-site branch extends down to `lambda = 0` at `t = (sqrt(5) - 1)/2`.)
- **Global all-N proof and PSD obstruction.** Discrete monotone rearrangement (gap-crossing energy inequality) reduces signed sequences to reverse-sorted nonnegative profiles, while first-variation Euler-Lagrange equations and difference propagation exclude every support size `s >= 3` for `lambda >= 2/sqrt(5)` via `1 = sum x_j^2 > 5 h^2`. An explicit negative-eigenvalue obstruction (`tr(M_v) = -1/3` at `N = s = 2, t = 1/4`) shows why naive fixed-size PSD relaxations fail.

Finite one-dimensional chains with `u_0 = 0` and `lambda >= 2/sqrt(5)` define the proved scope of this work; full all-support classification below `2/sqrt(5)` for `N >= 3` (whose trigonometric onset formula is noted as an outlook), higher-dimensional lattices, and periodic boundary conditions lie outside the proved scope.

## Contents

| Path | What it is |
|:--|:--|
| `paper.md`, `discrete-l2-l1-h1-nash-breakpoints.pdf` | the research paper |
| `intro/intro.md`, `intro/intro.pdf` | an introduction for non-specialists |
| `lean/` | Lean 4 project on Mathlib v4.36.0 with `Challenge.lean` audit boundary |
| `code/` | zero-libm C99 certifier, 50-digit Python verifier, and figure script |
| `figures/` | the two figures, as PDF and PNG |
| `results/` | outputs of the checks, C99 parity, Lean build, and file checksums |
| `PROVENANCE.md` | how the paper was made, unformalized-prose inventory, and priority audit |

## Verification

```text
pip install -r code/requirements.txt
make check      # 50-digit mpmath + exact rational + 12,400 signed trials + N=12 optimization
make c99        # zero-libm C99 certifier (-O0 == -O2 == UBSan+ASan on GCC 15.2; -O0 == -O2 on GCC 13.3)
make figures    # redraws the two figures
make pdf        # compiles PDFs via mdtexpdf
make lean       # builds Lean 4 project on Mathlib v4.36.0
```

The Lean 4 project builds with zero `sorry` and standard axioms only (`propext`, `Classical.choice`, `Quot.sound`), proving the discrete absolute-value and monotone-rearrangement energy inequalities, strict anti-monotonicity, breakpoints, and attainment of `lambda(t)` on `[0, 1/2]`, explicit `N = 1` identity and `N = 2` inequality on `[0, 1/2]`, conditional `s = 3` and `s >= 4` support-exclusion inequalities, and the `-1/3` PSD trace and Rayleigh identities (see `PROVENANCE.md` for the exact formalized vs prose scope). Numerical checks are finite-range sanity tests and are not part of any proof.

## Cite as

Michaël Perreault, *Sharp Discrete L2-L1-H1 Nash / Gagliardo-Nirenberg Inequality and Exact Free-Boundary Breakpoints*, research paper, version 1.0.1, 2026. See `CITATION.cff`.

## Licenses

The text and figures are licensed under CC BY 4.0 (`LICENSE-paper.md`). The code and the Lean project are licensed under the MIT License (`LICENSE`).
