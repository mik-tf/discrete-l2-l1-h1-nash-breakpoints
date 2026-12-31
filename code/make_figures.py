#!/usr/bin/env python3
"""Generate publication figures (PNG + PDF) for:
  Sharp Discrete L2-L1-H1 Nash / Gagliardo-Nirenberg Inequality
  and Exact Free-Boundary Breakpoints.

Uses pure NumPy and Matplotlib (zero scipy).
Designed for zero legend/annotation collisions (figure_collision_check.py clean).
"""
from __future__ import annotations

from pathlib import Path
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

FIG_DIR = Path(__file__).resolve().parent.parent / "figures"
FIG_DIR.mkdir(parents=True, exist_ok=True)

OKABE = {
    "blue": "#0072B2",
    "orange": "#D55E00",
    "green": "#009E73",
    "purple": "#CC79A7",
    "sky": "#56B4E9",
    "amber": "#E69F00",
    "black": "#222222",
    "gray": "#666666",
}

plt.rcParams.update({
    "font.family": "serif",
    "font.size": 10,
    "axes.titlesize": 11,
    "axes.labelsize": 10,
    "xtick.labelsize": 9,
    "ytick.labelsize": 9,
    "legend.fontsize": 8.2,
    "axes.linewidth": 0.9,
    "savefig.dpi": 240,
})


def lambda_of_t(t: np.ndarray) -> np.ndarray:
    return 2.0 * (1.0 - t - t**2) / ((1.0 - t) * np.sqrt(1.0 + t**2))


def F_of_t(t: np.ndarray) -> np.ndarray:
    return (3.0 - 3.0 * t - 4.0 * t**3) / ((1.0 - t) * (1.0 + t**2))


def lower_branch_curve(s: int, npts: int = 200) -> tuple[np.ndarray, np.ndarray]:
    """Exact Euler-Lagrange lower branch (s >= 3) for outlook visualization."""
    thetas = np.linspace(np.pi / (s + 1), np.pi / s, npts)
    lams = np.empty(npts)
    Cs = np.empty(npts)
    j = np.arange(1, s + 1, dtype=float)
    for idx, th in enumerate(thetas):
        mu = 2.0 - 2.0 * np.cos(th)
        c = np.cos((s + 0.5) * th)
        raw = (1.0 - np.cos((j - 0.5) * th) / c) / mu
        norm2 = np.sqrt(np.sum(raw**2))
        x = raw / norm2
        h = 1.0 / norm2
        lam = 2.0 * h
        E = np.sum((x[:-1] - x[1:]) ** 2) + x[-1] ** 2
        F = E + lam * np.sum(x)
        lams[idx] = lam
        Cs[idx] = 1.0 / F
    return lams, Cs


def make_fig1() -> None:
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(11.2, 4.3), constrained_layout=True)

    # Panel (a): Sharp constant C_N(lambda) across regimes
    lam_onesite = np.linspace(2.0, 3.3, 150)
    C_onesite = 1.0 / (1.0 + lam_onesite)

    t_main = np.linspace(0.0, 0.5, 250)
    lam_two = lambda_of_t(t_main)
    C_two = 1.0 / F_of_t(t_main)

    t_gold = (np.sqrt(5.0) - 1.0) / 2.0
    t_n2_ext = np.linspace(0.5, t_gold, 150)
    lam_n2_ext = lambda_of_t(t_n2_ext)
    C_n2_ext = 1.0 / F_of_t(t_n2_ext)

    lam_n1 = np.linspace(0.0, 3.3, 250)
    C_n1 = 1.0 / (1.0 + lam_n1)

    ax1.plot(lam_n1, C_n1, color=OKABE["gray"], ls="--", lw=1.4, label=r"$N=1$: $1/(1+\lambda)$")
    ax1.plot(lam_n2_ext, C_n2_ext, color=OKABE["sky"], ls="-.", lw=1.8, label=r"$N=2$ ext. ($s=2$, $\lambda < 2/\sqrt{5}$)")
    for s, col in [(3, OKABE["purple"]), (4, OKABE["green"])]:
        ls_lam, ls_C = lower_branch_curve(s)
        lbl = r"Candidate $s=3,4$ curves" if s == 3 else None
        ax1.plot(ls_lam, ls_C, color=col, lw=1.5, alpha=0.85, label=lbl)

    ax1.plot(lam_two, C_two, color=OKABE["blue"], lw=2.5, label=r"$N \geq 2$ two-site ($s=2$)")
    ax1.plot(lam_onesite, C_onesite, color=OKABE["orange"], lw=2.5, label=r"$N \geq 2$ one-site ($s=1$)")

    lam_b2 = 2.0 / np.sqrt(5.0)
    ax1.scatter([lam_b2, 2.0], [5.0 / 8.0, 1.0 / 3.0], color=OKABE["black"], s=32, zorder=6)
    ax1.axvline(lam_b2, color=OKABE["gray"], ls=":", lw=0.9, alpha=0.7)
    ax1.axvline(2.0, color=OKABE["gray"], ls=":", lw=0.9, alpha=0.7)

    ax1.text(2.02, 0.48, r"$\lambda_1 = 2$" "\n" r"$C = 1/3$", fontsize=8.5, color=OKABE["black"])
    ax1.text(lam_b2 + 0.05, 0.72, r"$\lambda_2 = 2/\sqrt{5}$" "\n" r"$C = 5/8$", fontsize=8.5, color=OKABE["black"])

    ax1.set_xlim(0.0, 3.35)
    ax1.set_ylim(0.0, 2.85)
    ax1.set_xlabel(r"Penalty parameter $\lambda$")
    ax1.set_ylabel(r"Sharp constant $C_N(\lambda)$")
    ax1.set_title(r"(a) Sharp constant $C_N(\lambda)$ and breakpoints")
    ax1.legend(loc="upper right", frameon=True, framealpha=0.95, edgecolor="#cccccc")

    # Panel (b): Parameterization lambda(t) and F(t) on [0, t_gold]
    t_all = np.linspace(0.0, t_gold, 300)
    ax2.plot(t_all, lambda_of_t(t_all), color=OKABE["blue"], lw=2.2, label=r"$\lambda(t)$")
    ax2.plot(t_all, F_of_t(t_all), color=OKABE["orange"], lw=2.2, label=r"$F(t) = 1/C_N(\lambda(t))$")

    ax2.axvspan(0.0, 0.5, color=OKABE["sky"], alpha=0.10, label=r"$N \geq 2$ two-site $[0, 1/2]$")
    ax2.axvline(0.5, color=OKABE["gray"], ls=":", lw=1.0)
    ax2.scatter([0.0, 0.25, 0.5], [2.0, 22.0 / (3.0 * np.sqrt(17.0)), 2.0 / np.sqrt(5.0)], color=OKABE["blue"], s=28, zorder=6)
    ax2.scatter([0.0, 0.25, 0.5], [3.0, 140.0 / 51.0, 1.6], color=OKABE["orange"], s=28, zorder=6)

    ax2.text(0.255, 2.82, r"$F(1/4)=\frac{140}{51}$", fontsize=8.3, color=OKABE["orange"])
    ax2.text(0.51, 1.65, r"$t=\frac{1}{2}$", fontsize=8.5, color=OKABE["black"])

    ax2.set_xlim(-0.02, 0.66)
    ax2.set_ylim(-0.05, 3.35)
    ax2.set_xlabel(r"Tail ratio $t = u_{N-1}/u_N$")
    ax2.set_ylabel(r"Parameter $\lambda(t)$ and inverse constant $F(t)$")
    ax2.set_title(r"(b) Exact rational-algebraic parameterization")
    ax2.legend(loc="lower left", frameon=True, framealpha=0.95, edgecolor="#cccccc")

    fig.savefig(FIG_DIR / "fig1_nash_constant_regimes.png", bbox_inches="tight")
    fig.savefig(FIG_DIR / "fig1_nash_constant_regimes.pdf", bbox_inches="tight")
    plt.close(fig)


def make_fig2() -> None:
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(11.2, 4.3), constrained_layout=True)

    # Panel (a): Unit-norm extremal profiles on N = 8
    N = 8
    ks = np.arange(0, N + 1)
    u_s1 = np.zeros(N + 1)
    u_s1[-1] = 1.0

    u_t14 = np.zeros(N + 1)
    u_t14[-2:] = np.array([1.0, 4.0]) / np.sqrt(17.0)

    u_t12 = np.zeros(N + 1)
    u_t12[-2:] = np.array([1.0, 2.0]) / np.sqrt(5.0)

    # Candidate s = 3 threshold profile at theta = pi/4
    th3 = np.pi / 4.0
    mu3 = 2.0 - 2.0 * np.cos(th3)
    c3 = np.cos(3.5 * th3)
    raw3 = np.array([(1.0 - np.cos((j - 0.5) * th3) / c3) / mu3 for j in range(1, 4)])
    lam3_val = 2.0 / float(np.linalg.norm(raw3))
    raw3 = raw3 / np.linalg.norm(raw3)
    u_s3 = np.zeros(N + 1)
    u_s3[-3:] = raw3[::-1]

    ax1.plot(ks, u_s1, "o-", color=OKABE["orange"], lw=2.0, ms=4.5, label=r"$s=1$ ($\lambda \geq 2$, $t=0$)")
    ax1.plot(ks, u_t14, "s-", color=OKABE["blue"], lw=2.0, ms=4.5, label=r"$s=2$ ($t=1/4$)")
    ax1.plot(ks, u_t12, "^-", color=OKABE["green"], lw=2.0, ms=5.0, label=r"$s=2$ ($t=1/2$, $\lambda_2=2/\sqrt{5}$)")
    ax1.plot(ks, u_s3, "d--", color=OKABE["purple"], lw=1.6, ms=4.5, label=rf"Candidate $s=3$ ($\lambda_3 \approx {lam3_val:.3f}$)")

    ax1.set_xlim(-0.2, 8.3)
    ax1.set_ylim(-0.04, 1.12)
    ax1.set_xticks(ks)
    ax1.set_xlabel(r"Lattice site $k$")
    ax1.set_ylabel(r"Normalized amplitude $u_k / \|u\|_2$")
    ax1.set_title(r"(a) Free-boundary extremal profiles ($N=8$)")
    ax1.legend(loc="upper left", frameon=True, framealpha=0.95, edgecolor="#cccccc")

    # Panel (b): Minimum eigenvalue of naive PSD matrix M_v
    ts = np.linspace(0.0, 0.5, 200)
    lam2_eval = np.empty_like(ts)
    lam12_eval = np.empty_like(ts)
    L2 = np.array([[1.0, -1.0], [-1.0, 2.0]])
    ones2 = np.ones((2, 1))
    L12 = np.diag([2.0] * 11 + [1.0]) - np.diag(np.ones(11), 1) - np.diag(np.ones(11), -1)
    ones12 = np.ones((12, 1))

    for i, t in enumerate(ts):
        lam = 2.0 * (1.0 - t - t**2) / ((1.0 - t) * np.sqrt(1.0 + t**2))
        F = (3.0 - 3.0 * t - 4.0 * t**3) / ((1.0 - t) * (1.0 + t**2))

        v2 = np.array([[1.0], [t]]) / np.sqrt(1.0 + t**2)
        M2 = L2 + (lam / 2.0) * (ones2 @ v2.T + v2 @ ones2.T) - F * np.eye(2)
        lam2_eval[i] = float(np.min(np.linalg.eigvalsh(M2)))

        v12 = np.zeros((12, 1))
        v12[11, 0] = 1.0 / np.sqrt(1.0 + t**2)
        v12[10, 0] = t / np.sqrt(1.0 + t**2)
        M12 = L12 + (lam / 2.0) * (ones12 @ v12.T + v12 @ ones12.T) - F * np.eye(12)
        lam12_eval[i] = float(np.min(np.linalg.eigvalsh(M12)))

    ax2.axhline(0.0, color=OKABE["black"], lw=1.0, ls="--")
    ax2.plot(ts, lam2_eval, color=OKABE["blue"], lw=2.2, label=r"$N=2$ ($\lambda_{\min}(M_v)$)")
    ax2.plot(ts, lam12_eval, color=OKABE["orange"], lw=2.2, label=r"$N=12$ ($\lambda_{\min}(M_v)$)")
    ax2.scatter([0.25], [-1.0 / 3.0], color=OKABE["black"], s=34, zorder=6)
    ax2.text(0.265, -0.78, r"$(1/4,\,-1/3)$", fontsize=8.5, color=OKABE["black"])

    ax2.set_xlim(-0.02, 0.52)
    ax2.set_ylim(-5.35, 0.65)
    ax2.set_xlabel(r"Tail ratio $t \in [0, 1/2]$")
    ax2.set_ylabel(r"Minimum eigenvalue of $M_v$")
    ax2.set_title(r"(b) Failure of naive fixed-size PSD relaxation $M_v$")
    ax2.legend(loc="lower right", frameon=True, framealpha=0.95, edgecolor="#cccccc")

    fig.savefig(FIG_DIR / "fig2_profiles_and_psd_obstruction.png", bbox_inches="tight")
    fig.savefig(FIG_DIR / "fig2_profiles_and_psd_obstruction.pdf", bbox_inches="tight")
    plt.close(fig)


def main() -> int:
    make_fig1()
    make_fig2()
    print("Generated 2 figures (PNG + PDF) in", FIG_DIR)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
