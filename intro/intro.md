---
title: "When does a chain hold its tail to just two beads? An introduction to discrete Nash breakpoints"
description: "A plain-language introduction to the paper: on a finite chain tied down at one end, balancing slope energy, Euclidean spread, and total weight creates two sharp breakpoints at lambda = 2 and 2/sqrt(5) where the optimal profile holds on one or two beads regardless of chain length."
author: "Michaël Perreault"
date: "2026-12-31"
format: "article"
mainfont: "Latin Modern Roman"
mainfontoptions: "SmallCapsFont=Latin Modern Roman Caps"
sansfont: "Latin Modern Sans"
monofont: "Latin Modern Mono"
greekfont: "cmunrm.otf"
greekfontoptions: "BoldFont=cmunbx.otf,ItalicFont=cmunti.otf,BoldItalicFont=cmunbi.otf"
toc: false
header_footer_policy: "all"
footer: "© 2026 Michaël Perreault · CC BY 4.0"
pageof: true
date_footer: "YYYY-MM-DD"
header-includes:
  - \usepackage{float}
  - \floatplacement{figure}{H}
header_title: "When does a chain hold its tail to just two beads?"
---

**Abstract.** Imagine a row of beads tied to height zero at its left end while the remaining beads can move freely. Smooth profiles prefer gradual ramps to keep jump energy small, whereas profiles with a heavy weight penalty prefer hugging zero and spiking near the far end. Balancing jump energy against total weight scaled by Euclidean norm produces two exact breakpoints on chains of any length: above $\lambda = 2$ (and for all $\lambda \ge 0$ when $N = 1$), only the final bead moves; for $N \ge 2$ and $\lambda \in [2/\sqrt{5}, 2]$, at most two beads near the right end lift off zero (strictly two beads for $\lambda < 2$) in an explicit algebraic ratio $t \in [0, 1/2]$, yielding a sharp constant independent of the chain length. The explanation uses elementary algebra and pictures only. It accompanies a research paper that contains the proofs.

**Keywords.** Discrete Nash inequality; discrete Gagliardo-Nirenberg inequality; sharp constants; free-boundary breakpoints; monotone rearrangement.

*Version 1.0.1, 2026-12-31. DOI: [10.5281/zenodo.25837400](https://doi.org/10.5281/zenodo.25837400). This text is licensed under CC BY 4.0.*

# A chain tied at one end {#sec.chain}

Picture a chain of $N + 1$ beads labeled $0, 1, \dots, N$. The leftmost bead is pinned at height $u_0 = 0$, while the heights $u_1, \dots, u_N$ can be any real numbers, not all zero. Three numbers capture the shape of the chain:

- its *slope energy* $E(u) = \sum_{k=1}^N (u_k - u_{k-1})^2$, which measures squared jumps between neighbors;
- its *squared Euclidean norm* $\|u\|_2^2 = \sum_{k=1}^N u_k^2$, whose square root $\|u\|_2$ sets the natural amplitude scale;
- its *total weight* $\|u\|_1 = \sum_{k=1}^N |u_k|$, which rewards staying close to zero.

To compare shapes fairly across scales, we ask for the sharpest constant $C_N(\lambda)$ in
$$\|u\|_2^2 \le C_N(\lambda)\bigl(E(u) + \lambda \|u\|_2 \|u\|_1\bigr).$$
Because multiplying every height by the same nonzero factor scales both sides identically, we may fix $\|u\|_2 = 1$ and minimize $E(u) + \lambda \|u\|_1$.

The research paper finds $C_N(\lambda)$ and the exact optimal shapes for every chain length $N \ge 1$ and every penalty $\lambda \ge 2/\sqrt{5} \approx 0.894427$, uncovering two sharp phase transitions that stay identical no matter how long the chain becomes.

# Why sorting lowers energy {#sec.sorting}

Before solving for any optimal profile, two simple geometric moves clean up any candidate chain without hurting its total weight or spread. First, replacing every height $u_k$ by $|u_k|$ keeps $\|u\|_2$ and $\|u\|_1$ unchanged while shrinking any jump that crossed zero. Second, sorting those nonnegative heights from smallest near the pinned end to largest at the free end lowers the slope energy even further.

Why? Because any walk from height $0$ up to the maximum height must cross every gap between consecutive sorted levels at least once. Squaring the sum of several gaps merged into one big step always exceeds the sum of their squares, so merging or backtracking wastes energy. As a result, any optimal chain rises monotonically from zero in a single contiguous block at the far right end.

# The one-site and two-site regimes {#sec.regimes}

Once the optimal shape is nonnegative and nondecreasing, only the final $s$ beads at the right end are nonzero. Above the first breakpoint $\lambda_1 = 2$, the weight penalty is strong enough that lifting even the second-to-last bead costs more than it saves in jump energy, so the optimal shape is the single spike $(0, \dots, 0, 1)$ with sharp constant $C_N(\lambda) = 1 / (1 + \lambda)$.

Across the interval $[2/\sqrt{5}, 2)$ and for every chain length $N \ge 2$, exactly two beads lift off zero in the ratio $t = u_{N-1}/u_N \in (0, 1/2]$, governed by
$$\lambda(t) = \frac{2(1 - t - t^2)}{(1 - t)\sqrt{1 + t^2}}, \qquad F(t) = \frac{3 - 3t - 4t^3}{(1 - t)(1 + t^2)},$$
with sharp constant $C_N(\lambda(t)) = 1/F(t)$ for every $N \ge 2$ (meeting the one-site regime at $t = 0$, $\lambda(0) = 2$). At the second breakpoint $t = 1/2$, we reach $\lambda_2 = 2/\sqrt{5}$ and $C_N(2/\sqrt{5}) = 5/8$. Figure \ref{fig:intro_regimes} displays the exact constant across the proved regimes, candidate lower curves below $\lambda_2$, and the two-site curves $\lambda(t)$ and $F(t)$.

![As the penalty rises, the next-to-last bead drops to zero at 2 (left). The right panel shows how the penalty and cost change as that bead rises relative to the last one.\label{fig:intro_regimes}](../figures/fig1_nash_constant_regimes.png){width=96%}

<!-- audio-description
Figure 1 has two panels. Panel (a) plots C_N(lambda) against lambda from 0 to 3.35, marking lambda_2 = 2/sqrt(5) (C = 5/8) and lambda_1 = 2 (C = 1/3). Panel (b) plots lambda(t) and F(t) versus t, highlighting [0, 1/2] and the sample point F(1/4) = 140/51.
-->

Notice that for $N = 2$ alone, there are no earlier beads to wake up, so the two-site branch continues all the way down to $\lambda = 0$ at $t = (\sqrt{5}-1)/2$.

# Why three or more beads cannot win above $2/\sqrt{5}$ {#sec.exclusion}

Why does the chain never awaken a third bead before $\lambda$ drops below $2/\sqrt{5}$? The first-order balance conditions require the step differences from the right end inward to remain strictly positive, which forces the energy-weight multiplier $\mu$ below $1$ for $s \ge 3$ and below $3/5$ (specifically $5\mu^2 < 2$) for $s \ge 4$. That pushes the two rightmost amplitudes above $2h$ and $h$ (for $s = 3$) or above $h/\mu$ (for $s \ge 4$), where $h = \lambda/2$. Since the sum of squared amplitudes is $1$, we obtain $1 > 5 h^2$ in both cases, forcing $\lambda < 2/\sqrt{5}$.

One might hope for an even shorter proof using a fixed quadratic matrix ansatz $M_v$ anchored at the two-site solution. Surprisingly, that matrix relaxation already develops a negative eigenvalue $-1/3$ at $N = 2$, $t = 1/4$ and stays strictly negative for $N = 12$, as shown in Figure \ref{fig:intro_profiles}, ruling out that ansatz as a uniform certificate.

![The left panel compares shapes with one, two or three raised beads. The three-bead shape is a candidate only. Wherever a curve on the right dips below zero, the proposed shortcut fails.\label{fig:intro_profiles}](../figures/fig2_profiles_and_psd_obstruction.png){width=96%}

<!-- audio-description
Figure 2 has two panels. Panel (a) shows unit-norm profiles across sites 0..8 for one-site, two-site, and candidate three-site shapes. Panel (b) shows the minimum eigenvalue of the matrix relaxation M_v on [0, 1/2] for N = 2 (passing through (1/4, -1/3) and zero on [1/3, 1/2]) and N = 12 (between -4.91 and -2.25).
-->

With the fixed-matrix ansatz $M_v$ ruled out, the combination of sorting and difference propagation gives a self-contained proof valid for every chain length $N$.

# Scope {#sec.scope}

The theorems proved in the research paper apply to finite one-dimensional paths $\{0, 1, \dots, N\}$ with left Dirichlet condition $u_0 = 0$, free right endpoint, and penalty $\lambda \ge 2/\sqrt{5}$ (and all $\lambda \ge 0$ for $N \in \{1, 2\}$). Lower supports below $2/\sqrt{5}$ on longer chains, higher-dimensional lattices, and periodic chains lie outside the proved scope.

# Acknowledgements {#sec.ack .unnumbered}

We are grateful to John Nash, Eric Carlen, and Michael Loss, whose foundational continuous Nash inequality and sharp constant analysis in *Continuity of solutions of parabolic and elliptic equations* [Nas58] and *Sharp constant in Nash's inequality* [CL93], together with the discrete interpolation methods of Alexei Ilyin, Ari Laptev, and Sergey Zelik [ILZ15] and Lluis Eriksson [Eri26], led us to investigate free-boundary breakpoints and support exclusion on finite one-dimensional paths.

# Use of AI {#sec.ai .unnumbered}

Gemini (Google), ChatGPT (OpenAI) and Qwen (Alibaba) were used in December 2026, under the author's direction, for drafting, figures and checks.

# Read the research paper {#sec.read .unnumbered}

*Sharp Discrete L2-L1-H1 Nash / Gagliardo-Nirenberg Inequality and Exact Free-Boundary Breakpoints*, Michaël Perreault. Research paper, version 1.0, 2026-12-30 (in the same archive as this text). It contains the exact statements, proofs, Lean 4 formalization, C99 certifier, and numerical scripts.

# References {#sec.refs .unnumbered}

- **[CL93]** E. A. Carlen, M. Loss, *Sharp constant in Nash's inequality*, Int. Math. Res. Not. **1993** (1993), no. 7, 213-215.
- **[Eri26]** L. Eriksson, *Sharp discrete Nash and $L^1$-interpolated Gagliardo-Nirenberg inequalities on $\mathbb{Z}^d$*, GitHub repository, https://github.com/lluiseriksson/discrete-nash-gagliardo-nirenberg-zd (2026).
- **[ILZ15]** A. Ilyin, A. Laptev, S. Zelik, *Sharp interpolation inequalities for discrete operators and applications*, Bull. Math. Sci. **5** (2015), no. 1, 19-57, doi:10.1007/s13373-014-0060-8, arXiv:1407.0675.
- **[Nas58]** J. F. Nash, *Continuity of solutions of parabolic and elliptic equations*, Amer. J. Math. **80** (1958), no. 4, 931-954, doi:10.2307/2372841.
