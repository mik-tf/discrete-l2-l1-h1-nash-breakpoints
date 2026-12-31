---
title: "Sharp Discrete L2-L1-H1 Nash / Gagliardo-Nirenberg Inequality and Exact Free-Boundary Breakpoints"
description: "We determine exact sharp constants and unique extremizers for the scale-invariant discrete L2-L1-H1 Nash / Gagliardo-Nirenberg inequality on finite paths {0,...,N} with u_0 = 0 across all N >= 1 and lambda >= 2/sqrt(5), proving exact one-site (lambda >= 2) and two-site ([2/sqrt(5), 2]) regimes via discrete monotone rearrangement and difference-propagation support exclusion."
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
header_title: "Discrete L2-L1-H1 Nash breakpoints"
---

Michaël Perreault, ORCID 0009-0003-0017-7658, Independent researcher.

**Abstract.** On the finite lattice $\{0, 1, \dots, N\}$ ($N \ge 1$) with left Dirichlet condition $u_0 = 0$ and free right endpoint, we establish the exact sharp constants and unique extremizers (up to sign and scaling) for the scale-invariant additive Nash / Gagliardo-Nirenberg inequality $\|u\|_2^2 \le C_N(\lambda)\bigl(E(u) + \lambda \|u\|_2 \|u\|_1\bigr)$ across all $N \ge 1$ and $\lambda \ge 2/\sqrt{5}$, where $E(u) = \sum_{k=1}^N (u_k - u_{k-1})^2$. For $N = 1$ ($\lambda \ge 0$) and for all $N \ge 2$ with $\lambda \ge 2$, the sharp constant is $C_N(\lambda) = 1/(1 + \lambda)$, uniquely attained by the Kronecker delta $(0, \dots, 0, 1)$. Across the intermediate window $\lambda \in [2/\sqrt{5}, 2]$ for every $N \ge 2$, the extremal family is parameterized bijectively by the tail ratio $t = u_{N-1}/u_N \in [0, 1/2]$, yielding an $N$-independent sharp constant $C_N(\lambda(t)) = 1/F(t)$ terminating at the second breakpoint $\lambda(1/2) = 2/\sqrt{5}$ with $C_N(2/\sqrt{5}) = 5/8$ (and continuing to $\lambda = 0$ for $N = 2$ alone). We prove the global all-$N$ bound by combining a gap-crossing discrete monotone rearrangement inequality with a first-variation tail bound and difference-propagation support exclusion showing that any active support size $s \ge 3$ forces $\lambda < 2/\sqrt{5}$. We also exhibit an explicit negative-eigenvalue obstruction ($\mathrm{tr}(M_v) = -1/3$ at $N = s = 2$, $t = 1/4$) explaining why naive fixed-size positive-semidefinite matrix relaxations fail.

**Keywords.** Discrete Nash inequality; discrete Gagliardo-Nirenberg inequality; sharp constants; free-boundary breakpoints; monotone rearrangement; difference propagation.

**MSC 2020.** 26D10 (primary); 39A12, 46E35, 49K21 (secondary).

*Version 1.0.1, 2026-12-31. DOI: [10.5281/zenodo.25837400](https://doi.org/10.5281/zenodo.25837400). Research paper. The text is licensed under CC BY 4.0; the accompanying code is MIT-licensed.*

```{=latex}
\newtheorem{proposition}[theorem]{Proposition}
\theoremstyle{remark}
\newtheorem{remark}[theorem]{Remark}
```

# Introduction {#sec.intro}

## Setting and main results {#sec.results}

Let $N \ge 1$ be an integer, and consider real vectors $u = (u_0, u_1, \dots, u_N) \in \mathbb{R}^{N+1}$ satisfying the left Dirichlet boundary condition $u_0 = 0$ with an unconstrained right endpoint $u_N$. Define the discrete Dirichlet energy, Euclidean norm, and $\ell^1$ norm by
$$E(u) := \sum_{k=1}^N (u_k - u_{k-1})^2, \qquad \|u\|_2 := \left(\sum_{k=1}^N u_k^2\right)^{1/2}, \qquad \|u\|_1 := \sum_{k=1}^N |u_k|. \tag{1}$$
For every penalty parameter $\lambda \ge 0$, we study the sharp constant $C_N(\lambda)$ in the homogeneous, scale-invariant additive Nash / Gagliardo-Nirenberg interpolation inequality
$$\|u\|_2^2 \le C_N(\lambda)\bigl(E(u) + \lambda \|u\|_2 \|u\|_1\bigr). \tag{2}$$
By homogeneity under $u \mapsto c u$ ($c \neq 0$), minimizing the right-hand side for nonzero vectors reduces to minimizing the functional $F_\lambda(u) := E(u) + \lambda \|u\|_1$ over the compact unit sphere $S_N := \{u \in \mathbb{R}^{N+1} : u_0 = 0,\ \|u\|_2 = 1\}$, giving $C_N(\lambda) = 1 / \min_{u \in S_N} F_\lambda(u)$.

Our first main theorem gives the complete, $N$-independent solution of (2) across all chain lengths $N \ge 1$ and all penalty parameters $\lambda \ge 2/\sqrt{5}$, identifying two exact free-boundary regimes separated by the breakpoints $\lambda_1 = 2$ and $\lambda_2 = 2/\sqrt{5}$.

```{=latex}
\begin{theorem}[Exact one-site and two-site regimes]\label{thm:main}
```

Let $N \ge 1$ and let $u = (u_0, \dots, u_N) \in \mathbb{R}^{N+1}$ with $u_0 = 0$.

1. **One-site regime ($N = 1$ for all $\lambda \ge 0$; $N \ge 2$ for $\lambda \ge 2$).** The sharp constant in (2) is
   $$C_N(\lambda) = \frac{1}{1 + \lambda}, \tag{3}$$
   and for $u \neq 0$ equality holds if and only if $u$ is a nonzero scalar multiple of the Kronecker delta $u^{(1)} := (0, \dots, 0, 1)$.
2. **Two-site regime ($N \ge 2$, $\lambda \in [2/\sqrt{5}, 2]$).** Define for $t \in [0, 1/2]$ the strictly decreasing algebraic map and inverse constant
   $$\lambda(t) := \frac{2(1 - t - t^2)}{(1 - t)\sqrt{1 + t^2}}, \qquad F(t) := \frac{1 - 2t + 2t^2}{1 + t^2} + \lambda(t)\frac{1 + t}{\sqrt{1 + t^2}} = \frac{3 - 3t - 4t^3}{(1 - t)(1 + t^2)}. \tag{4}$$
   The map $t \mapsto \lambda(t)$ is a bijection from $[0, 1/2]$ onto $[2/\sqrt{5}, 2]$. For every $N \ge 2$ and $\lambda = \lambda(t) \in [2/\sqrt{5}, 2]$, the sharp constant in (2) is independent of $N$ and equals
   $$C_N(\lambda(t)) = \frac{1}{F(t)}, \tag{5}$$
   and for $u \neq 0$ equality holds if and only if $u$ is a nonzero scalar multiple of $u^{(2)}(t) := (0, \dots, 0, t, 1)$. At the second breakpoint $t = 1/2$, we have $\lambda(1/2) = 2/\sqrt{5}$, $F(1/2) = 8/5$, and $C_N(2/\sqrt{5}) = 5/8$.
3. **Extended $N = 2$ branch.** When $N = 2$, the two-site parameterization (4)-(5) remains sharp and bijective on $t \in [0, (\sqrt{5}-1)/2]$, reaching $\lambda = 0$ at $t_* = (\sqrt{5}-1)/2$ with $F(t_*) = (3 - \sqrt{5})/2$ and $C_2(0) = (3 + \sqrt{5})/2$.

```{=latex}
\end{theorem}
```

<!-- statement
id: thm.main
label: PROVED
-->

Our second theorem supplies the global all-$N$ proof structure on which Theorem \ref{thm:main} rests, reducing arbitrary signed vectors to monotone nonnegative profiles and excluding every support length $s \ge 3$ for $\lambda \ge 2/\sqrt{5}$.

```{=latex}
\begin{theorem}[Monotone rearrangement and difference-propagation support exclusion]\label{thm:exclusion}
```

Let $N \ge 1$ and $\lambda > 0$.

1. **Gap-crossing rearrangement.** For any $u \in \mathbb{R}^{N+1}$ with $u_0 = 0$, let $u^{\uparrow} = (0, x_N, x_{N-1}, \dots, x_1)$ be the unique nondecreasing rearrangement of $(|u_1|, \dots, |u_N|)$, where $x_1 \ge x_2 \ge \dots \ge x_N \ge 0$. Then $\|u^\uparrow\|_2 = \|u\|_2$, $\|u^\uparrow\|_1 = \|u\|_1$, and $E(u^\uparrow) \le E(u)$, with equality if and only if $u$ is already monotone in modulus ($|u_1| \le \dots \le |u_N|$) and has constant sign on its nonzero block $\{k : u_k \neq 0\}$.
2. **First-variation tail condition and support exclusion.** Every minimizer $u^* \in S_N$ of $F_\lambda$ on $S_N$ may be taken nonnegative and nondecreasing ($x_1 \ge \dots \ge x_s > 0$ with $x_{s+1} = \dots = x_N = 0$ in reverse indexing). Setting $h := \lambda/2$ and $\mu := E(x) + h \sum_{j=1}^s x_j$, the coordinates satisfy $(2 - \mu) x_j - x_{j-1} - x_{j+1} = -h$ ($1 \le j \le s$, with $x_0 = x_1$, $x_{s+1} = 0$) and the one-sided tail inequality $x_s \le h$ whenever $s < N$. Consequently, the differences $d_j := x_j - x_{j+1}$ satisfy $d_j > 0$ for $1 \le j \le s$, and any support size $s \ge 3$ forces $1 = \sum_{j=1}^s x_j^2 > 5 h^2$, i.e., $\lambda < 2/\sqrt{5}$.

```{=latex}
\end{theorem}
```

<!-- statement
id: thm.exclusion
label: PROVED
-->

A natural question is whether the sharp constant $C_N(\lambda(t)) = 1/F(t)$ in Theorem \ref{thm:main} can be proved directly by replacing the nonlinear $\ell^1$-$\ell^2$ penalty with a fixed quadratic matrix $M_v := L_N + h(\mathbf{1} v^T + v \mathbf{1}^T) - F I_N$ anchored at the extremizer $v$. The next proposition rules out that approach even for $N = 2$.

```{=latex}
\begin{proposition}[Failure of fixed-size PSD matrix relaxations]\label{prop:psd}
```

Let $L_N$ denote the $N \times N$ tridiagonal Dirichlet-Neumann path Laplacian satisfying $E(x) = x^T L_N x$ in reverse-indexed coordinates $(x_1, \dots, x_N)$ (so $(L_N)_{11} = 1$, $(L_N)_{kk} = 2$ for $k \ge 2$, and off-diagonal entries $-1$). At $N = s = 2$, $t = 1/4$, $v = (4, 1)^T / \sqrt{17}$, $\lambda = 22/(3\sqrt{17})$, $h = \lambda/2$, and $F = 140/51$, the symmetric matrix
$$M_v := L_2 + h(\mathbf{1} v^T + v \mathbf{1}^T) - F I_2 \tag{6}$$
annihilates $v$ ($M_v v = 0$), satisfies $\mathrm{tr}(M_v) = -1/3$, and has a strictly negative eigenvalue $-1/3$ attained on $w = (-1, 4)^T / \sqrt{17}$. Furthermore, for every $N \ge 3$, padding the reverse-indexed extremizer as $v = (1, t, 0, \dots, 0)^T / \sqrt{1 + t^2}$ (equivalently $(0, \dots, 0, t, 1)^T / \sqrt{1 + t^2}$ in forward order) yields $\lambda_{\min}(M_v) < 0$ across all $t \in [0, 1/2]$.

```{=latex}
\end{proposition}
```

<!-- statement
id: prop.psd
label: PROVED
-->

Table \ref{tab:regimes} summarizes the exact parameter values, breakpoints, and extremal constants across the proved regimes.

| Regime | Support $s$ | Ratio $t$ | Penalty $\lambda$ | Sharp constant $C_N(\lambda)$ |
|:--|:--:|:---:|:---:|:---:|
| One-site ($N = 1$, all $\lambda \ge 0$) | $1$ | $0$ | $\ge 0$ | $1/(1 + \lambda)$ |
| One-site ($N \ge 2$) | $1$ | $0$ | $\ge 2$ | $1/(1 + \lambda)$ |
| First breakpoint ($N \ge 2$) | $1$ | $0$ | $2$ | $1/3$ |
| Interior two-site sample ($N \ge 2$) | $2$ | $1/4$ | $22/(3\sqrt{17})$ | $51/140$ |
| Second breakpoint ($N \ge 2$) | $2$ | $1/2$ | $2/\sqrt{5}$ | $5/8$ |
| Extended $N = 2$ zero-penalty limit | $2$ | $(\sqrt{5}-1)/2$ | $0$ | $(3 + \sqrt{5})/2$ |

: Summary of exact regimes, breakpoints, and sharp constants in Theorem \ref{thm:main}.\label{tab:regimes}

For every chain length $N \ge 2$, the sharp constant $C_N(\lambda)$ on $[2/\sqrt{5}, 2]$ is completely independent of $N$, whereas for $N = 2$ alone the two-site curve continues down to $\lambda = 0$.

## Literature context {#sec.lit}

Nash [Nas58] introduced the continuous $\mathbb{R}^d$ interpolation inequality $\|u\|_2^{2 + 4/d} \le C \|\nabla u\|_2^2 \|u\|_1^{4/d}$ via Fourier estimates for parabolic regularity, and Carlen and Loss [CL93] computed its sharp constant and characterized its radial Bessel extremizers. Sharp continuous Gagliardo-Nirenberg inequalities and nonlinear flow methods were further developed by Del Pino and Dolbeault [DD02] and Dolbeault [Dol21]. Separately, Ozoliņš, Lai, Caflisch, and Osher [OLCO13] and Barekat, Caflisch, and Osher [BCO17] analyzed $L^1$-penalized Dirichlet energy minimization at fixed $L^2$ norm (compressed modes) to produce compactly supported variational bases on continuous domains. On discrete graphs and infinite lattices $\mathbb{Z}^d$, Ilyin, Laptev, and Zelik [ILZ15] proved sharp discrete $L^\infty$-$\ell^2$-$H^1$ interpolation bounds via lattice Green's functions and periodic comparisons, while Eriksson [Eri26] recently established single-site Kronecker-delta rigidity ($1 \le d \le 18$) and localization phase transitions for discrete Nash and $L^1$-interpolated Gagliardo-Nirenberg inequalities on the translation-invariant infinite lattice $\mathbb{Z}^d$ (where modulus contraction and nearest-neighbor energy slopes also appear, though without finite-path free-boundary breakpoints or support-exclusion recurrences).

To check whether the combined finite-chain free-boundary inequality (2), its exact breakpoints $\lambda_1 = 2$ and $\lambda_2 = 2/\sqrt{5}$, and the difference-propagation support exclusion had appeared in prior literature, we searched arXiv, OpenAlex, Crossref, Zenodo, GitHub, and Hexagon on 2026-12-30 (`lit-check`) together with the local Lean Zulip archive through 2026-10-25 (`zulip-search`, 62,530 topics; MathSciNet and zbMATH live subscriptions were not searched, and [CL93] was verified via publication metadata and Dolbeault's proof reconstruction). None of the examined sources establishes this combined finite-path $\{0, \dots, N\}$ ($u_0 = 0$, free right endpoint) additive $\ell^2$-$\ell^1$-$H^1$ theorem with its exact $N$-independent breakpoints $\lambda_1 = 2$, $\lambda_2 = 2/\sqrt{5}$ and difference-propagation exclusion proof.

# Monotone rearrangement and variational reduction {#sec.rearrangement}

## Discrete monotone rearrangement {#sec.rearrange-proof}

We begin with the proof of Theorem \ref{thm:exclusion}(1). First, for any real numbers $a, b$, expanding squares gives
$$(|a| - |b|)^2 = a^2 + b^2 - 2|ab| \le a^2 + b^2 - 2ab = (a - b)^2, \tag{7}$$
with equality if and only if $ab \ge 0$. Summing (7) over $k = 1, \dots, N$ gives $E(|u|) \le E(u)$ while preserving $\|u\|_2$ and $\|u\|_1$, with strict inequality whenever $u_{k-1} u_k < 0$ for some $k \in \{1, \dots, N\}$.

Set $y_k := |u_k| \ge 0$ for $0 \le k \le N$ (so $y_0 = 0$), and let $0 = x_{N+1} \le x_N \le \dots \le x_1$ be the nondecreasing rearrangement of $(y_1, \dots, y_N)$, indexed in reverse from the free end so that $u^\uparrow_k = x_{N+1-k}$ for $1 \le k \le N$ and $u^\uparrow_0 = 0$. Write $z_m := u^\uparrow_m$ ($0 \le m \le N$), so $0 = z_0 \le z_1 \le \dots \le z_N$ and there is a bijection $\sigma$ on $\{1, \dots, N\}$ with $z_m = y_{\sigma(m)}$. For each $1 \le k, m \le N$, define the gap-crossing indicator
$$c_{k,m} := \begin{cases} 1, & \text{if } \min(y_{k-1}, y_k) \le z_{m-1} \text{ and } z_m \le \max(y_{k-1}, y_k), \\ 0, & \text{otherwise.} \end{cases} \tag{8}$$
Because every value $y_r$ belongs to $\{z_0, \dots, z_N\}$, no value lies strictly inside $(z_{m-1}, z_m)$, and zero gaps ($z_m = z_{m-1}$) contribute nothing. Writing $\min(y_{k-1}, y_k) = z_p$ and $\max(y_{k-1}, y_k) = z_q$ ($0 \le p \le q \le N$), all nontrivial terms in (8) telescope across $p < m \le q$:
$$|y_k - y_{k-1}| = z_q - z_p = \sum_{m=1}^N c_{k,m} (z_m - z_{m-1}). \tag{9}$$
Since $c_{k,m}(z_m - z_{m-1}) \ge 0$ and $c_{k,m}^2 = c_{k,m}$, squaring (9) and dropping cross terms gives
$$(y_k - y_{k-1})^2 \ge \sum_{m=1}^N c_{k,m} (z_m - z_{m-1})^2, \tag{10}$$
with equality if and only if at most one index $m$ satisfies $c_{k,m} = 1$ and $z_m > z_{m-1}$. Summing (10) over $k = 1, \dots, N$ and exchanging the order of summation yields
$$E(y) \ge \sum_{m=1}^N \left(\sum_{k=1}^N c_{k,m}\right) (z_m - z_{m-1})^2. \tag{11}$$
For every $m \in \{1, \dots, N\}$ with $z_{m-1} < z_m$, we have $y_0 = 0 \le z_{m-1}$ and $y_{\sigma(m)} = z_m$. Taking $k \in \{1, \dots, N\}$ to be the smallest index with $y_k \ge z_m$, we have $y_{k-1} < z_m$, and since $y_{k-1} \in \{z_0, \dots, z_N\}$ while $z$ is nondecreasing, necessarily $y_{k-1} \le z_{m-1}$. Hence $c_{k,m} = 1$, so $\sum_{k=1}^N c_{k,m} \ge 1$ for every nontrivial gap $z_{m-1} < z_m$, proving $E(u^\uparrow) = E(z) \le E(y) \le E(u)$.

To characterize equality $E(u^\uparrow) = E(u)$, suppose $E(u^\uparrow) = E(y) = E(u)$. Then $\sum_{k=1}^N c_{k,m} = 1$ whenever $z_{m-1} < z_m$. If $y$ failed to be nondecreasing, there would exist $k \in \{1, \dots, N\}$ with $y_{k-1} > y_k$ (and necessarily $k \ge 2$ since $y_0 = 0 \le y_1$), so any descent recrosses a positive gap previously crossed upward. Specifically, writing $y_k = z_p < z_q = y_{k-1}$, there is some $m$ with $z_p \le z_{m-1} < z_m \le z_q$, so $c_{k,m} = 1$. Yet $y_0 = 0 \le z_{m-1}$ and $y_{k-1} \ge z_m$ imply, by the first-crossing argument on $\{1, \dots, k-1\}$, that there exists $k' < k$ with $c_{k',m} = 1$, giving $\sum_{r=1}^N c_{r,m} \ge 2$, a contradiction. Thus $y = z = u^\uparrow$ identically, so $|u_1| \le \dots \le |u_N|$, and the nonzero entries form a contiguous terminal block $\{N - s + 1, \dots, N\}$. Any sign change on this block must occur across an adjacent pair $(u_{k-1}, u_k)$ with $u_{k-1} u_k < 0$, which is impossible by (7) when $E(|u|) = E(u)$. Conversely, if $|u_1| \le \dots \le |u_N|$ and $u$ has constant sign on $\{k : u_k \neq 0\}$ (including the empty block when $u = 0$), then $u$ is a scalar multiple of $u^\uparrow$ (or $0$) and every edge square is preserved, giving $E(u^\uparrow) = E(u)$ and completing the proof of Theorem \ref{thm:exclusion}(1).

## Compactness and first-variation tail condition {#sec.kkt}

Since $S_N$ is compact and nonempty and $E(u) > 0$ on $S_N$ (because $u_0 = 0$ and $\|u\|_2 = 1$), continuity of $F_\lambda(u) = E(u) + \lambda \|u\|_1$ on $S_N$ guarantees that $F_\lambda$ attains its global minimum on $S_N$. By Theorem \ref{thm:exclusion}(1), every minimizer (up to sign) is nonnegative and nondecreasing from the Dirichlet endpoint $u_0 = 0$ to the free endpoint $u_N$. We now pass to the reverse-indexed coordinates $x_j := u_{N+1-j}$ ($1 \le j \le N$), so that $x$ is nonincreasing ($x_1 \ge x_2 \ge \dots \ge x_N \ge 0$), $\|x\|_2 = 1$, and
$$E(u) = \sum_{j=1}^{N-1} (x_j - x_{j+1})^2 + x_N^2, \qquad \|u\|_1 = \sum_{j=1}^N x_j. \tag{12}$$
Let $s \in \{1, \dots, N\}$ be the active support size of a nonnegative nonincreasing reverse minimizer $x$, so $x_1 \ge \dots \ge x_s > 0$ and $x_j = 0$ for all $j > s$.

```{=latex}
\begin{lemma}[First-variation equations and tail bound]\label{lem:kkt}
```

Let $\lambda > 0$, let $u^* \in S_N$ be a nonnegative nondecreasing minimizer of $F_\lambda$, and let $x = (u^*_N, \dots, u^*_1)$ be its nonnegative nonincreasing reverse-indexed image (identifying $S_N$ with the unit sphere in $\mathbb{R}^N$ and $E(u^*)$ with (12)) with active support $\{1, \dots, s\}$. Set $h := \lambda/2 > 0$ and $\mu := E(x) + h \sum_{j=1}^s x_j > 0$, and adopt the ghost convention $x_0 := x_1$ and $x_{s+1} := 0$. Then
$$(2 - \mu) x_j - x_{j-1} - x_{j+1} = -h \qquad (1 \le j \le s), \tag{13}$$
and whenever $s < N$, the last positive coordinate satisfies the one-sided tail inequality
$$x_s \le h. \tag{14}$$

```{=latex}
\end{lemma}
```

<!-- statement
id: lem.kkt
label: PROVED
-->

*Proof.* Consider perturbations in the unconstrained nonnegative orthant $\mathbb{R}_+^N$ (ignoring the monotonicity constraint, which is permissible because $x$ minimizes $F_\lambda$ over the entire sphere $S_N$). For $1 \le j \le s$, we have $x_j > 0$, so two-sided normalized perturbations $\tilde x(\varepsilon) := (x + \varepsilon e_j) / \|x + \varepsilon e_j\|_2$ remain in $S_N \cap \mathbb{R}_+^N$ for $|\varepsilon|$ small. Using $\frac{d}{d\varepsilon} \|x + \varepsilon e_j\|_2^{-1}\big|_{\varepsilon=0} = -x_j$, $\frac{d}{d\varepsilon} E(x + \varepsilon e_j)\big|_{\varepsilon=0} = 2(L_N x)_j = 2(2 x_j - x_{j-1} - x_{j+1})$ (with the ghost convention $x_0 = x_1$), and $\frac{d}{d\varepsilon} (\mathbf{1}^T (x + \varepsilon e_j))\big|_{\varepsilon=0} = 1$, stationarity of $F_\lambda(\tilde x(\varepsilon))$ at $\varepsilon = 0$ yields
$$2(2 x_j - x_{j-1} - x_{j+1}) + \lambda - 2\bigl(E(x) + \tfrac{\lambda}{2} \mathbf{1}^T x\bigr) x_j = 0. \tag{15}$$
Dividing (15) by $2$ and substituting $h = \lambda/2$ and $\mu = E(x) + h \sum_{j=1}^s x_j$ gives (13).

When $s < N$, the vacant coordinate $x_{s+1} = 0$ admits only nonnegative perturbations $\tilde x(\varepsilon) = (x + \varepsilon e_{s+1}) / \|x + \varepsilon e_{s+1}\|_2$ with $\varepsilon \ge 0$ (at full support $s = N$, no such vacant site exists). Since $x_{s+1} = 0$, the normalization derivative vanishes at $\varepsilon = 0$, while $\frac{d}{d\varepsilon} E(x + \varepsilon e_{s+1})\big|_{\varepsilon=0^+} = -2 x_s$ and $\frac{d}{d\varepsilon} (\lambda \mathbf{1}^T (x + \varepsilon e_{s+1}))\big|_{\varepsilon=0^+} = \lambda = 2h$. Hence the right derivative of $F_\lambda(\tilde x(\varepsilon))$ at $\varepsilon = 0^+$ is $2(h - x_s) \ge 0$, which gives (14). $\square$

# Difference-propagation support exclusion and proof of the main theorems {#sec.exclusion}

## Exclusion of supports $s \ge 3$ for $\lambda \ge 2/\sqrt{5}$ {#sec.s34}

The key structural mechanism of the proof is that the forward differences of a minimizer propagate positively from the free end inward, forcing a strict upper bound on $\lambda$ whenever $s \ge 3$.

```{=latex}
\begin{lemma}[Difference propagation and exclusion of $s \ge 3$]\label{lem:s34}
```

Under the hypotheses of Lemma \ref{lem:kkt}, define $d_j := x_j - x_{j+1}$ for $0 \le j \le s$ (so $d_0 = 0$ and $d_s = x_s > 0$). Then:
1. $d_j > 0$ for every $1 \le j \le s$, i.e., $x_1 > x_2 > \dots > x_s > 0$.
2. If $s \ge 3$, then $\mu < 1$ and $5 h^2 < 1$, so $\lambda = 2h < 2/\sqrt{5}$.

```{=latex}
\end{lemma}
```

<!-- statement
id: lem.s34
label: PROVED
-->

*Proof.* When $s = 1$, we have $x_1 = 1$, so $d_1 = x_1 = 1 > 0$ holds directly (note that in this case $2 - \mu = 1 - h$ can be negative for large $\lambda$, e.g., $\mu = 3$ at $N = 2, \lambda = 4$, and no difference equation is needed).

Assume now that $s \ge 2$. Subtracting the $(j+1)$-st equation in (13) from the $j$-th equation for $1 \le j \le s - 1$ eliminates the constant $-h$ and yields the difference recurrence
$$(2 - \mu) d_j = d_{j-1} + d_{j+1} \qquad (1 \le j \le s - 1). \tag{16}$$
Suppose for contradiction that $d_j = 0$ for some $j \in \{1, \dots, s - 1\}$. Because $d_s = x_s > 0$, let $j_1$ be the largest index in $\{1, \dots, s - 1\}$ with $d_{j_1} = 0$. Then $d_{j_1 + 1} > 0$, while (16) at $j = j_1$ gives $0 = d_{j_1 - 1} + d_{j_1 + 1} \ge d_{j_1 + 1} > 0$ (since $d_0 = 0$ and $d_{j_1 - 1} \ge 0$), a contradiction. Hence $d_j > 0$ for every $1 \le j \le s$.

In particular, since $s \ge 2$, (16) at $j = 1$ gives $2 - \mu = d_2 / d_1 > 0$. For $s \ge 3$, (16) at $j = 2$ gives $(2 - \mu) d_2 = d_1 + d_3 > d_1$, so
$$(2 - \mu)^2 d_1 = (2 - \mu) d_2 = d_1 + d_3 > d_1 \implies (2 - \mu)^2 > 1. \tag{17}$$
Since $2 - \mu > 0$, (17) forces $2 - \mu > 1$, i.e., $\mu < 1$. We now exclude $s = 3$ and $s \ge 4$ separately.

*Case $s = 3$.* Notice this step uses only (13) and requires no tail constraint (so it holds even when $N = s = 3$). The third equation of (13) reads $(2 - \mu) x_3 - x_2 = -h$, so $x_2 = h + (2 - \mu) x_3 > h$. The second equation gives $x_1 = h + (2 - \mu) x_2 - x_3$. Substituting $x_2 = h + (2 - \mu) x_3$ yields
$$x_1 = (3 - \mu) h + \bigl((2 - \mu)^2 - 1\bigr) x_3 > 2 h, \tag{18}$$
because $3 - \mu > 2$, $(2 - \mu)^2 - 1 > 0$, and $h, x_3 > 0$. Since $x_1^2 + x_2^2 + x_3^2 = 1$, we obtain
$$1 > x_1^2 + x_2^2 > (2h)^2 + h^2 = 5 h^2. \tag{19}$$

*Case $s \ge 4$.* Equation (16) at $j = 3$ gives $(2 - \mu) d_3 = d_2 + d_4 > d_2$. Multiplying $(2 - \mu)^2 d_1 = d_1 + d_3$ by $(2 - \mu)$ and substituting $(2 - \mu) d_1 = d_2$ yields
$$(2 - \mu)^3 d_1 = (2 - \mu) d_1 + (2 - \mu) d_3 > (2 - \mu) d_1 + d_2 = 2(2 - \mu) d_1,$$
so dividing by $(2 - \mu) d_1 > 0$ gives $(2 - \mu)^2 > 2$. Because $2 - \mu > 0$, if $2 - \mu \le 7/5$ then $(2 - \mu)^2 \le 49/25 < 2$, a contradiction. Thus $2 - \mu > 7/5$, so $\mu < 3/5$, and consequently $5\mu^2 < 9/5 < 2$. Next, the first equation of (13) reads $(1 - \mu) x_1 - x_2 = -h$, i.e., $x_2 = h + (1 - \mu) x_1$. Since $1 - \mu > 0$ and $x_1 > x_2$, we obtain $x_2 > h + (1 - \mu) x_2$, whence $\mu x_2 > h$ and $x_1 > x_2 > h / \mu$. Therefore,
$$1 = \sum_{j=1}^s x_j^2 \ge x_1^2 + x_2^2 > \frac{2 h^2}{\mu^2} > 5 h^2, \tag{20}$$
since $5 \mu^2 < 2$. In both cases ($s = 3$ and $s \ge 4$), $5 h^2 < 1$, hence $\lambda = 2h < 2/\sqrt{5}$. $\square$

## Exact classification of the one-site and two-site branches {#sec.branches}

*Proof of Theorems \ref{thm:main} and \ref{thm:exclusion}.* Theorem \ref{thm:exclusion}(1) was proved in Section \ref{sec.rearrange-proof}, and Lemma \ref{lem:kkt} together with Lemma \ref{lem:s34} establishes Theorem \ref{thm:exclusion}(2).

To prove Theorem \ref{thm:main}, when $u = 0$ both sides of (2) vanish. For $u \neq 0$, normalize to $\|u\|_2 = 1$, let $u^* \in S_N$ be a nonnegative nondecreasing minimizer of $F_\lambda$, and let $x = (u^*_N, \dots, u^*_1)$ be its nonnegative nonincreasing reverse-indexed image with active support $\{1, \dots, s\}$.

If $N = 1$, then $s = 1$, $x = (1)$ (equivalently $u^* = (0, 1)$), and $E(u) + \lambda \|u\|_2 \|u\|_1 = (1 + \lambda) u_1^2$ identically for all $\lambda \ge 0$, proving Theorem \ref{thm:main}(1) for $N = 1$.

Now assume $N \ge 2$ and $\lambda > 0$. Whenever $\lambda \ge 2/\sqrt{5}$, Lemma \ref{lem:s34} rules out every active support $s \ge 3$, leaving only $s \in \{1, 2\}$; when $N = 2$, $s \in \{1, 2\}$ holds for all $\lambda > 0$ by dimension alone.

- **Case $s = 1$:** Then $x_1 = 1$, $\mu = E(x) + h x_1 = 1 + h$, and $F_\lambda(x) = 1 + \lambda$. Since $s = 1 < N$, the tail condition (14) requires $1 = x_1 \le h = \lambda/2$, i.e., $\lambda \ge 2$.
- **Case $s = 2$:** Then $x_1 > x_2 > 0$ with $x_1^2 + x_2^2 = 1$. Setting $t := x_2 / x_1 \in (0, 1)$, we have $x_1 = (1 + t^2)^{-1/2}$ and $x_2 = t(1 + t^2)^{-1/2}$. Subtracting the second equation of (13), $(2 - \mu) x_2 - x_1 = -h$, from the first, $(1 - \mu) x_1 - x_2 = -h$, gives $(2 - \mu)(x_1 - x_2) = x_2$, so
  $$2 - \mu = \frac{t}{1 - t}, \qquad \mu = \frac{2 - 3t}{1 - t}. \tag{21}$$
  Substituting (21) back into $(2 - \mu) x_2 - x_1 = -h$ yields
  $$h = x_1 - \frac{t}{1 - t} t x_1 = \frac{1 - t - t^2}{(1 - t)\sqrt{1 + t^2}}, \qquad \lambda = 2h = \lambda(t). \tag{22}$$
  Since $h > 0$, we must have $1 - t - t^2 > 0$, i.e., $t \in (0, t_*)$ where $t_* := (\sqrt{5}-1)/2$. Evaluating $E(x) + \lambda(t) \|x\|_1$ produces $F(t)$ in (4), and cross-multiplying verifies
  $$F(t) = \frac{(1 - t)(1 - 2t + 2t^2) + 2(1 + t)(1 - t - t^2)}{(1 - t)(1 + t^2)} = \frac{3 - 3t - 4t^3}{(1 - t)(1 + t^2)}. \tag{23}$$
  For $N \ge 3$ ($s = 2 < N$), the tail condition (14) reads $x_2 \le h$, which is equivalent to $t(1 - t) \le 1 - t - t^2$, i.e., $t \le 1/2$. On $[0, t_*]$, write $\lambda(t) = 2 \cdot \frac{1 - t - t^2}{1 - t} \cdot (1 + t^2)^{-1/2}$. Both factors are nonnegative (strictly positive on $[0, t_*)$) and strictly decreasing on $[0, t_*]$, since for $0 \le t_1 < t_2 \le t_*$,
  $$\frac{1 - t_1 - t_1^2}{1 - t_1} - \frac{1 - t_2 - t_2^2}{1 - t_2} = \frac{(t_2 - t_1)(t_1 + t_2 - t_1 t_2)}{(1 - t_1)(1 - t_2)} > 0$$
  and $\sqrt{1 + t_1^2} < \sqrt{1 + t_2^2}$. Thus $t \mapsto \lambda(t)$ maps $[0, 1/2]$ bijectively onto $[\lambda(1/2), \lambda(0)] = [2/\sqrt{5}, 2]$, and maps $[0, t_*]$ bijectively onto $[0, 2]$ when $N = 2$.

Combining the two cases:
1. For $\lambda > 2$, $s = 2$ cannot occur since $\lambda(t) < 2$ for all $t \in (0, t_*]$; thus $s = 1$ is the unique candidate, proving (3) and uniqueness up to sign and scaling. At $\lambda = 2$, $s = 2$ forces $t = 0$, where $u^{(2)}(0) = u^{(1)}$ and $F(0) = 3 = 1 + \lambda(0)$, so uniqueness again holds.
2. For $\lambda \in [2/\sqrt{5}, 2]$ ($N \ge 2$), $s = 1$ is excluded by (14) when $\lambda < 2$, and for each $\lambda$ there is a unique $t \in [0, 1/2]$ with $\lambda(t) = \lambda$, forcing $(u^*)^\uparrow = u^{(2)}(t) / \sqrt{1 + t^2}$ (and hence $u^* = u^{(2)}(t) / \sqrt{1 + t^2}$). By Theorem \ref{thm:exclusion}(1), every minimizer is a nonzero scalar multiple of $u^{(2)}(t)$, with $C_N(\lambda(t)) = 1/F(t)$. Evaluating (4) at $t = 1/2$ gives $\lambda(1/2) = 2/\sqrt{5}$, $F(1/2) = 8/5$, and $C_N(2/\sqrt{5}) = 5/8$.
3. When $N = 2$ and $\lambda \in (0, 2)$, the tail condition (14) excludes $s = 1$ ($1 > h$) and dimension forces $s = 2$, so the branch (22)-(23) remains uniquely optimal on $(0, t_*)$ with $C_2(\lambda(t)) = 1/F(t)$. At $\lambda = 0$, minimizing $E(u) = x^T L_2 x$ over $S_2$ reduces directly to the $2 \times 2$ Dirichlet-Neumann Laplacian $L_2 = \begin{pmatrix} 1 & -1 \\ -1 & 2 \end{pmatrix}$, which has distinct eigenvalues $(3 \pm \sqrt{5})/2$ and lowest unit eigenline proportional to $(1, t_*)^T$ in reverse order (equivalently $(0, t_*, 1)$ in forward coordinates). Hence $F_0(u) \ge (3 - \sqrt{5})/2 = F(t_*)$ with equality if and only if $u$ is a nonzero multiple of $(0, t_*, 1)$, giving $C_2(0) = (3 + \sqrt{5})/2$ and completing the bijective branch on $[0, t_*]$.

Figure \ref{fig:regimes} illustrates the sharp constant $C_N(\lambda)$ across the proved regimes together with the candidate lower curves for $s = 3, 4$ and the exact parameterization $(\lambda(t), F(t))$.

![Sharp constants and two-site parameterization. (a) Exact sharp constant $C_N(\lambda)$ for $N = 1$, $N = 2$ down to $\lambda = 0$, and $N \ge 2$ above $\lambda_2 = 2/\sqrt{5}$, together with candidate $s = 3, 4$ curves below $\lambda_2$. (b) Exact rational-algebraic curves $\lambda(t)$ and $F(t) = 1/C_N(\lambda(t))$ against $t = u_{N-1}/u_N$, highlighting $[0, 1/2]$ ($N \ge 2$) and the $N = 2$ continuation for $t > 1/2$, with interior check $F(1/4) = 140/51$.\label{fig:regimes}](figures/fig1_nash_constant_regimes.png){width=96%}

<!-- audio-description
Figure 1 has two panels. Panel (a) plots the sharp constant C_N(lambda) against lambda from 0 to 3.35, marking the two breakpoints lambda_2 = 2/sqrt(5) with C = 5/8 and lambda_1 = 2 with C = 1/3, along with the N = 1 dashed curve, the N = 2 extension down to lambda = 0, and candidate s = 3, 4 curves below 2/sqrt(5). Panel (b) plots lambda(t) and F(t) versus t in [0, (sqrt(5)-1)/2], shading [0, 1/2] and marking t = 0, t = 1/4 (F = 140/51), and t = 1/2.
-->

The plotted curves exhibit the continuous transition between the one-site and two-site regimes at the first breakpoint together with the departure of candidate three-site and four-site branches below the second breakpoint.

## Negative-eigenvalue obstruction to fixed-size PSD relaxations {#sec.psd}

Why cannot (2) be certified by a single linear matrix inequality $u^T M_v u \ge 0$ anchored at the extremizer $v$? Because $\|u\|_2 \|u\|_1 \ge (\mathbf{1}^T |u|)(v^T |u|)$ whenever $\|v\|_2 = 1$, any positive-semidefinite matrix $M_v = L_N + h(\mathbf{1} v^T + v \mathbf{1}^T) - F I_N$ would immediately prove $E(u) + \lambda \|u\|_2 \|u\|_1 \ge F \|u\|_2^2$. Proposition \ref{prop:psd} shows that $M_v$ fails to be positive semidefinite even at $N = 2$.

*Proof of Proposition \ref{prop:psd}.* At $N = s = 2$, $t = 1/4$, we have $v = (4, 1)^T/\sqrt{17}$, $h = 11/(3\sqrt{17})$, and $F = 140/51$, so $h(\mathbf{1} v^T + v \mathbf{1}^T) = \frac{11}{51} \begin{pmatrix} 8 & 5 \\ 5 & 2 \end{pmatrix}$ and $L_2 = \begin{pmatrix} 1 & -1 \\ -1 & 2 \end{pmatrix}$. Direct matrix multiplication gives $M_v v = 0$, while
$$\mathrm{tr}(M_v) = \mathrm{tr}(L_2) + \lambda (\mathbf{1}^T v) - 2F = 3 + \frac{110}{51} - \frac{280}{51} = -\frac{1}{3}. \tag{24}$$
Since $0$ is an eigenvalue of $M_v$ with eigenvector $v$, the orthogonal vector $w = (-1, 4)^T / \sqrt{17}$ is an eigenvector of $M_v$ with eigenvalue $\mathrm{tr}(M_v) = -1/3 < 0$. The failure occurs because $v^T w = 0$ annihilates the cross term $2h(\mathbf{1}^T w)(v^T w)$ in $w^T M_v w$, leaving $w^T L_2 w - F = 123/51 - 140/51 = -1/3 < 0$, whereas the true nonlinear functional retains $\lambda \|w\|_2 \|w\|_1 > 0$. For $N \ge 3$ and any $t \in [0, 1/2]$, padding in reverse coordinates gives $v = (1, t, 0, \dots, 0)^T / \sqrt{1 + t^2}$. Choosing the unit vector $w = (e_2 + e_3) / \sqrt{2}$ (which has $w^T L_N w = 1$, $v^T w = t / \sqrt{2(1 + t^2)}$, and $\mathbf{1}^T w = \sqrt{2}$) yields
$$w^T M_v w = 1 + \frac{2 h t}{\sqrt{1 + t^2}} - F(t) = -\frac{2 - 4t + t^2(1 - t)}{(1 - t)(1 + t^2)} < 0$$
for every $t \in [0, 1/2]$ (since $2 - 4t \ge 0$ and $t^2(1 - t) \ge 0$ are not simultaneously zero). $\square$

Figure \ref{fig:profiles} contrasts the extremal profiles on $N = 8$ with the minimum eigenvalue $\lambda_{\min}(M_v)$ of this fixed-matrix ansatz for $N = 2$ and $N = 12$.

![Extremal profiles and PSD obstruction. (a) Unit-norm extremal profiles on $N = 8$ for $s = 1$ ($\lambda \ge 2$), $s = 2$ at $t = 1/4$ and $t = 1/2$, and the candidate $s = 3$ profile. (b) Minimum eigenvalue $\lambda_{\min}(M_v)$ of the naive matrix ansatz $M_v$ across $t \in [0, 1/2]$ for $N = 2$ (passing through $-1/3$ at $t = 1/4$ and vanishing for $t \ge 1/3$) and $N = 12$ (strictly negative everywhere, down to $-4.901$ at $t = 0$).\label{fig:profiles}](figures/fig2_profiles_and_psd_obstruction.png){width=96%}

<!-- audio-description
Figure 2 has two panels. Panel (a) shows normalized extremal profiles u_k / ||u||_2 versus lattice site k = 0..8 for s = 1, s = 2 (t = 1/4 and t = 1/2), and the candidate s = 3 profile. Panel (b) plots the minimum eigenvalue of M_v over t in [0, 1/2] for N = 2 (equal to min(0, tr(M_v)), passing through (1/4, -1/3) and vanishing on [1/3, 1/2]) and N = 12 (strictly negative between -4.91 and -2.25 across the full interval).
-->

Thus no fixed quadratic matrix certificate $M_v$ of the form (6) can establish (2) uniformly in $N$, motivating the direct rearrangement and difference-propagation analysis of Sections \ref{sec.rearrangement} and \ref{sec.exclusion}.

## Outlook on lower breakpoints $s \ge 3$ {#sec.outlook}

For completeness, we record the exact trigonometric candidate switching thresholds associated with the tail-equality condition at smaller positive penalty parameters beyond the proved regime $\lambda \ge 2/\sqrt{5}$.

```{=latex}
\begin{remark}[Trigonometric candidate thresholds for lower supports]\label{rem:outlook}
```

When $\lambda \in (0, 2/\sqrt{5})$ on chains of length $N \ge 3$, the Euler-Lagrange recurrence (13) with $0 < \mu < 2$ can be parameterized by $\mu = 2 - 2\cos\theta$ ($\theta \in (\pi/(2s+1), \pi/s)$), where $x_j / h = \bigl(1 - \cos((j - 1/2)\theta)/\cos((s + 1/2)\theta)\bigr)/\mu$ ($1 \le j \le s$). At the tail equality $x_s = h$ ($s < N$) corresponding to $\theta = \pi/(s + 1)$, direct normalization yields the candidate trigonometric switching thresholds
$$\lambda_s = \frac{4\sqrt{2}\sin(\pi/(s+1))\sin(\pi/(2(s+1)))}{\sqrt{(s+1)(2 + \cos(\pi/(s+1)))}} \qquad (s \ge 1), \tag{25}$$
which recover $\lambda_1 = 2$ and $\lambda_2 = 2/\sqrt{5}$ and agree with direct Euler-Lagrange evaluations to $10^{-46}$ across $1 \le s \le 30$. Proving global optimality and non-coexistence for these candidate branches below $\lambda_2 = 2/\sqrt{5}$ is not carried out here.

```{=latex}
\end{remark}
```

# Verification and certification {#sec.verification}

Core algebraic, rearrangement, and conditional support-exclusion steps of the paper are formalized without `sorry` in Lean 4.36.0 (`DiscreteNash`) and cross-checked independently by a zero-`libm` checked `__int128` rational C99 certifier and a Python verification suite (Table \ref{tab:checks}). Specifically, the Lean development proves the discrete absolute-value and monotone-rearrangement energy inequalities, strict anti-monotonicity, breakpoints, and attainment of the two-site branch on $[0, 1/2]$, the explicit $N = 1$ identity and $N = 2$ inequality on $[0, 1/2]$, the conditional algebraic exclusion steps for $s = 3$ and $s \ge 4$, and the scalar PSD trace/Rayleigh identities (12 audited declarations in `lean/Challenge.lean`), whereas sphere compactness, first-variation KKT derivation, general-$s$ difference-propagation induction, global uniqueness for $N \ge 3$, and the extended $N = 2$ branch to $\lambda = 0$ are proved in prose.

| Backend | Scope and invariants checked | Status |
|:--|:--|:---:|
| Lean 4.36.0 (`DiscreteNash`) | 12 audited partial-scope lemmas (`Challenge.lean`, standard axioms only) | Pass (`0` `sorry` in `DiscreteNash`) |
| C99 (`zero-libm` certifier) | 13 two-site grid points, 61 $s \ge 3$ checks, 47 $N=1,2$ checks, 4 mutants | Pass (3-way) |
| Python (`verify.py`) | 50-digit algebra, breakpoints, $s=1..30$; `binary64` trials and $N=12$ opt. | Pass (`0` violations) |

: Summary of formal, exact rational, and numerical verification checks.\label{tab:checks}

The numerical checks and finite-range C99 sweeps serve as independent sanity checks and are not invoked by any proof in the paper.

# Concluding remarks {#sec.concluding}

We have determined the exact sharp constant $C_N(\lambda)$ and unique extremizers (up to sign and scaling) for the scale-invariant discrete $\ell^2$-$\ell^1$-$H^1$ Nash / Gagliardo-Nirenberg inequality (2) across all chain lengths $N \ge 1$ and penalty parameters $\lambda \ge 2/\sqrt{5}$. Above $\lambda_1 = 2$ (and for all $\lambda \ge 0$ when $N = 1$), the single-site Kronecker delta is uniquely optimal with $C_N(\lambda) = 1/(1 + \lambda)$. Across the window $[2/\sqrt{5}, 2]$ ($N \ge 2$), the two-site profile $(0, \dots, 0, t, 1)$ parameterized by $t \in [0, 1/2]$ produces an $N$-independent sharp constant terminating at $\lambda_2 = 2/\sqrt{5}$ with $C_N(2/\sqrt{5}) = 5/8$. The proof combines a gap-crossing discrete monotone rearrangement with positive difference propagation from the free end, while our analysis of $M_v$ rules out naive fixed-size quadratic matrix relaxations of the form (6).

## Scope {#sec.scope}

The theorems proved here apply to finite one-dimensional paths $\{0, 1, \dots, N\}$ ($N \ge 1$) with left Dirichlet zero $u_0 = 0$, free right endpoint, and unnormalized discrete norms (1), covering all $\lambda \ge 2/\sqrt{5}$ for general $N \ge 2$ and all $\lambda \ge 0$ for $N \in \{1, 2\}$. Full all-support classification below $2/\sqrt{5}$ for $N \ge 3$ (noted in Remark \ref{rem:outlook}), higher-dimensional lattices $\mathbb{Z}^d$, periodic or two-sided Dirichlet boundary conditions, and higher-order difference seminorms lie outside the scope of this work.

# Code and data {#sec.code}

This archive contains the Lean 4 project in `lean/` (including the compact statement-only audit boundary `lean/Challenge.lean`), the zero-`libm` C99 certifier and Python verification/figure scripts in `code/`, archived logs and boundary scans in `results/`, rendered figures in `figures/`, and a plain-language companion introduction in `intro/`. Verification commands from the paper root:

```text
python3 code/verify.py
python3 code/make_figures.py
gcc -std=c99 -O2 -Wall -Wextra -Werror -pedantic \
  -ffp-contract=off -mno-fma -fno-builtin \
  code/certify_discrete_nash.c -o cert && ./cert
./cert --selftest
(cd lean && lake build)
(cd lean && lake env leanchecker DiscreteNash.Defs)
(cd lean && lake env leanchecker DiscreteNash.Rearrangement)
(cd lean && lake env leanchecker DiscreteNash.TwoSite)
(cd lean && lake env leanchecker DiscreteNash.Exclusion)
```

On the primary GCC 15.2.0 build, the C99 certifier produced byte-identical output across `-O0`, `-O2`, and `-fsanitize=undefined,address` with 0 FMA instructions (`objdump`), and passed secondary `-O0 == -O2` parity and `--selftest` mutation checks on GCC 13.3.0. The code and data are archived at https://github.com/mik-tf/discrete-l2-l1-h1-nash-breakpoints (DOI: 10.5281/zenodo.25837400).

# Acknowledgements {#sec.ack .unnumbered}

We are grateful to John Nash, Eric Carlen, and Michael Loss, whose foundational continuous Nash inequality and sharp constant analysis in *Continuity of solutions of parabolic and elliptic equations* [Nas58] and *Sharp constant in Nash's inequality* [CL93], together with the discrete interpolation methods of Alexei Ilyin, Ari Laptev, and Sergey Zelik [ILZ15] and Lluis Eriksson [Eri26], led us to investigate free-boundary breakpoints and support exclusion on finite one-dimensional paths.

# Use of AI {#sec.ai .unnumbered}

Gemini (Google), ChatGPT (OpenAI) and Qwen (Alibaba) were used in December 2026, under the author's direction, for exploratory computation, derivations, code, checks, literature search and drafting.

# References {#sec.refs .unnumbered}

- **[BCO17]** F. Barekat, R. Caflisch, S. Osher, *On the Support of Compressed Modes*, SIAM J. Math. Anal. **49** (2017), no. 4, 2573-2590, doi:10.1137/140956725.
- **[CL93]** E. A. Carlen, M. Loss, *Sharp constant in Nash's inequality*, Int. Math. Res. Not. **1993** (1993), no. 7, 213-215.
- **[DD02]** M. Del Pino, J. Dolbeault, *Best constants for Gagliardo-Nirenberg inequalities and applications to nonlinear diffusions*, J. Math. Pures Appl. **81** (2002), no. 9, 847-875, doi:10.1016/S0021-7824(02)01266-7.
- **[Dol21]** J. Dolbeault, *Functional inequalities: nonlinear flows and entropy methods as a tool for obtaining sharp and constructive results*, Milan J. Math. **89** (2021), no. 2, 355-386, doi:10.1007/s00032-021-00341-y.
- **[Eri26]** L. Eriksson, *Sharp discrete Nash and $L^1$-interpolated Gagliardo-Nirenberg inequalities on $\mathbb{Z}^d$*, GitHub repository, https://github.com/lluiseriksson/discrete-nash-gagliardo-nirenberg-zd (2026).
- **[ILZ15]** A. Ilyin, A. Laptev, S. Zelik, *Sharp interpolation inequalities for discrete operators and applications*, Bull. Math. Sci. **5** (2015), no. 1, 19-57, doi:10.1007/s13373-014-0060-8, arXiv:1407.0675.
- **[Nas58]** J. F. Nash, *Continuity of solutions of parabolic and elliptic equations*, Amer. J. Math. **80** (1958), no. 4, 931-954, doi:10.2307/2372841.
- **[OLCO13]** V. Ozoliņš, R. Lai, R. Caflisch, S. Osher, *Compressed modes for variational problems in mathematics and physics*, Proc. Natl. Acad. Sci. **110** (2013), no. 46, 18368-18373, doi:10.1073/pnas.1318679110.
