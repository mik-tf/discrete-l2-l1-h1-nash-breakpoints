#!/usr/bin/env python3
"""High-precision and exact rational verification for:
  Sharp Discrete L2-L1-H1 Nash / Gagliardo-Nirenberg Inequality
  and Exact Free-Boundary Breakpoints.

Uses pure Python (fractions, random), NumPy, SymPy, and mpmath (50 digits).
Zero scipy.
"""
from __future__ import annotations

from fractions import Fraction
import random
import sys
import numpy as np
import sympy as sp
import mpmath as mp

mp.mp.dps = 50


def energy(u):
    return sum((u[k] - u[k - 1]) ** 2 for k in range(1, len(u)))


def l1_norm(u):
    return sum(abs(u[k]) for k in range(1, len(u)))


def l2_sq(u):
    return sum(u[k] ** 2 for k in range(1, len(u)))


def lambda_of_t_mp(t: mp.mpf) -> mp.mpf:
    return 2 * (1 - t - t**2) / ((1 - t) * mp.sqrt(1 + t**2))


def F_of_t_mp(t: mp.mpf) -> mp.mpf:
    lam = lambda_of_t_mp(t)
    return (1 - 2 * t + 2 * t**2) / (1 + t**2) + lam * (1 + t) / mp.sqrt(1 + t**2)


def F_rational_mp(t: mp.mpf) -> mp.mpf:
    return (3 - 3 * t - 4 * t**3) / ((1 - t) * (1 + t**2))


def t_from_lambda_mp(lam: mp.mpf, N: int) -> mp.mpf:
    """Invert lambda(t) strictly decreasing on [0, t_max] by 50-digit bisection."""
    if lam >= 2:
        return mp.mpf(0)
    t_hi = (mp.sqrt(5) - 1) / 2 if N == 2 else mp.mpf("0.5")
    if lam <= lambda_of_t_mp(t_hi):
        return t_hi
    lo, hi = mp.mpf(0), t_hi
    for _ in range(220):
        mid = (lo + hi) / 2
        if lambda_of_t_mp(mid) > lam:
            lo = mid
        else:
            hi = mid
    return (lo + hi) / 2


def sharp_C_mp(N: int, lam: mp.mpf) -> mp.mpf:
    if N == 1 or lam >= 2:
        return 1 / (1 + lam)
    t = t_from_lambda_mp(lam, N)
    return 1 / F_of_t_mp(t)


def check_algebra_and_breakpoints() -> None:
    print("[1/6] Symbolic and 50-digit algebraic verification of Theorem 1...")
    t = sp.Symbol("t", real=True)
    lam_expr = 2 * (1 - t - t**2) / ((1 - t) * sp.sqrt(1 + t**2))
    F_expr = (1 - 2 * t + 2 * t**2) / (1 + t**2) + lam_expr * (1 + t) / sp.sqrt(1 + t**2)
    F_simp = sp.simplify(F_expr - (3 - 3 * t - 4 * t**3) / ((1 - t) * (1 + t**2)))
    assert F_simp == 0, f"F algebraic mismatch: {F_simp}"

    mu_expr = (1 - 2 * t + 2 * t**2) / (1 + t**2) + (lam_expr / 2) * (1 + t) / sp.sqrt(1 + t**2)
    mu_simp = sp.simplify(mu_expr - (2 - 3 * t) / (1 - t))
    assert mu_simp == 0, f"mu algebraic mismatch: {mu_simp}"

    for q in range(0, 25):
        tf = Fraction(q, 48)
        lam2 = Fraction(4 * (1 - tf - tf**2) ** 2, 1) / ((1 - tf) ** 2 * (1 + tf**2))
        F_rat = (3 - 3 * tf - 4 * tf**3) / ((1 - tf) * (1 + tf**2))
        mu_rat = (2 - 3 * tf) / (1 - tf)
        assert lam2 > 0 if tf < Fraction(1, 2) else lam2 == Fraction(4, 5)
        assert F_rat > 0 and mu_rat >= 1

    t0 = mp.mpf(0)
    assert abs(lambda_of_t_mp(t0) - 2) < mp.mpf("1e-48")
    assert abs(F_of_t_mp(t0) - 3) < mp.mpf("1e-48")

    t14 = mp.mpf(1) / 4
    assert abs(lambda_of_t_mp(t14) - mp.mpf(22) / (3 * mp.sqrt(17))) < mp.mpf("1e-48")
    assert abs(F_of_t_mp(t14) - mp.mpf(140) / 51) < mp.mpf("1e-48")
    assert abs(F_rational_mp(t14) - mp.mpf(140) / 51) < mp.mpf("1e-48")

    t12 = mp.mpf(1) / 2
    assert abs(lambda_of_t_mp(t12) - 2 / mp.sqrt(5)) < mp.mpf("1e-48")
    assert abs(F_of_t_mp(t12) - mp.mpf(8) / 5) < mp.mpf("1e-48")

    t_gold = (mp.sqrt(5) - 1) / 2
    assert abs(lambda_of_t_mp(t_gold)) < mp.mpf("1e-48")
    assert abs(F_of_t_mp(t_gold) - (3 - mp.sqrt(5)) / 2) < mp.mpf("1e-48")

    grid = [mp.mpf(k) / 200 for k in range(101)]
    lams = [lambda_of_t_mp(x) for x in grid]
    Fs = [F_of_t_mp(x) for x in grid]
    assert all(lams[i] > lams[i + 1] for i in range(len(grid) - 1))
    assert all(Fs[i] > Fs[i + 1] for i in range(len(grid) - 1))
    print("  OK: 50-digit breakpoints, algebraic identities, and strict monotonicity verified.")


def check_psd_obstruction() -> None:
    print("[2/6] Verifying negative-eigenvalue PSD obstruction at N = s = 2, t = 1/4...")
    v = mp.matrix([[4], [1]]) / mp.sqrt(17)
    ones = mp.matrix([[1], [1]])
    L2 = mp.matrix([[1, -1], [-1, 2]])
    lam = mp.mpf(22) / (3 * mp.sqrt(17))
    h = lam / 2
    F = mp.mpf(140) / 51
    Mv = L2 + h * (ones * v.T + v * ones.T) - F * mp.eye(2)
    resid = Mv * v
    assert max(abs(resid[0]), abs(resid[1])) < mp.mpf("1e-48")
    tr = Mv[0, 0] + Mv[1, 1]
    assert abs(tr + mp.mpf(1) / 3) < mp.mpf("1e-48")
    w = mp.matrix([[-1], [4]]) / mp.sqrt(17)
    quad = (w.T * Mv * w)[0, 0]
    assert abs(quad + mp.mpf(1) / 3) < mp.mpf("1e-48")
    print(f"  OK: M_v v = 0, tr(M_v) = {float(tr):.6f} = -1/3, w^T M_v w = -1/3 < 0.")


def check_lower_breakpoints() -> None:
    print("[3/6] Verifying lower-regime outlook trigonometric breakpoints lambda_s (s = 1..30)...")
    lam2_thresh = 2 / mp.sqrt(5)
    prev_lam = mp.mpf("1e9")
    for s in range(1, 31):
        theta = mp.pi / (s + 1)
        lam_trig = (
            4 * mp.sqrt(2) * mp.sin(theta) * mp.sin(theta / 2)
            / mp.sqrt((s + 1) * (2 + mp.cos(theta)))
        )
        mu = 2 - 2 * mp.cos(theta)
        c = mp.cos((s + mp.mpf("0.5")) * theta)
        raw = [(1 - mp.cos((j - mp.mpf("0.5")) * theta) / c) / mu for j in range(1, s + 1)]
        norm2 = mp.sqrt(sum(r**2 for r in raw))
        h_direct = 1 / norm2
        lam_direct = 2 * h_direct
        assert abs(lam_trig - lam_direct) < mp.mpf("1e-46"), f"Mismatch at s={s}"
        if s == 1:
            assert abs(lam_trig - 2) < mp.mpf("1e-48")
        elif s == 2:
            assert abs(lam_trig - lam2_thresh) < mp.mpf("1e-48")
        else:
            assert lam_trig < lam2_thresh
        assert lam_trig < prev_lam
        prev_lam = lam_trig
    print("  OK: Trig formula matches direct Euler-Lagrange to < 1e-46 for s = 1..30.")


def check_monotone_rearrangement_trials() -> None:
    print("[4/6] Testing discrete monotone rearrangement on 4,500 random signed vectors...")
    rng = random.Random(20261230)
    for N in range(1, 16):
        for _ in range(300):
            u = [0.0] + [rng.uniform(-3.0, 3.0) for _ in range(N)]
            u_sorted = [0.0] + sorted(abs(x) for x in u[1:])
            assert energy(u_sorted) <= energy(u) + 1e-12
            assert abs(l1_norm(u_sorted) - l1_norm(u)) < 1e-12
            assert abs(l2_sq(u_sorted) - l2_sq(u)) < 1e-12
    print("  OK: 4,500 rearrangement checks passed.")


def check_adversarial_inequality_trials() -> None:
    print("[5/6] Adversarial signed inequality trials (12,400 vectors)...")
    rng = random.Random(424242)
    lam_grid_N2plus = [
        mp.mpf(2) / mp.sqrt(5),
        mp.mpf("0.95"),
        mp.mpf("1.2"),
        mp.mpf(22) / (3 * mp.sqrt(17)),
        mp.mpf("1.8"),
        mp.mpf(2),
        mp.mpf("2.5"),
        mp.mpf(4),
    ]
    total_trials = 0
    min_slack = 1e9

    for N in range(1, 16):
        lams = ([mp.mpf(0), mp.mpf("0.5")] if N <= 2 else []) + lam_grid_N2plus
        for lam in lams:
            C = float(sharp_C_mp(N, lam))
            lam_f = float(lam)
            for trial in range(100):
                kind = trial % 5
                if kind == 0:
                    vec = [rng.gauss(0.0, 1.0) for _ in range(N)]
                elif kind == 1:
                    vec = [((-1) ** k) * rng.uniform(0.1, 2.0) for k in range(N)]
                elif kind == 2:
                    t = float(t_from_lambda_mp(lam, N)) if N >= 2 else 0.0
                    vec = [0.0] * N
                    if N >= 2 and lam < 2:
                        vec[-2] = t + rng.uniform(-0.08, 0.08)
                        vec[-1] = 1.0 + rng.uniform(-0.08, 0.08)
                    else:
                        vec[-1] = 1.0
                    for k in range(max(0, N - 2)):
                        vec[k] = rng.uniform(-0.05, 0.05)
                elif kind == 3:
                    vec = sorted([abs(rng.gauss(0.0, 1.0)) for _ in range(N)])
                else:
                    vec = [0.0] * N
                    for _ in range(min(3, N)):
                        vec[rng.randrange(N)] = rng.uniform(-2.0, 2.0)
                if all(abs(v) < 1e-12 for v in vec):
                    vec[-1] = 1.0
                u = [0.0] + vec
                n2sq = l2_sq(u)
                n2 = float(np.sqrt(n2sq))
                rhs = C * (energy(u) + lam_f * n2 * l1_norm(u))
                slack = (rhs - n2sq) / n2sq
                assert slack >= -1e-12, f"Violation at N={N}, lam={lam_f}: slack={slack}"
                if slack < min_slack:
                    min_slack = slack
                total_trials += 1

    print(f"  OK: {total_trials} adversarial trials passed with 0 violations (min_slack={min_slack:.3e}).")


def projected_grad_min(N: int, lam: float, x0: np.ndarray, iters: int = 8000) -> float:
    x = x0.copy()
    x /= np.linalg.norm(x)

    def val_and_grad_smooth(z: np.ndarray) -> tuple[float, float, np.ndarray]:
        diffs = np.empty(N)
        diffs[0] = z[0]
        diffs[1:] = z[1:] - z[:-1]
        E = float(np.dot(diffs, diffs))
        L = float(np.sum(np.abs(z)))
        gE = np.zeros(N)
        gE[0] = 2.0 * diffs[0]
        if N > 1:
            gE[1:] += 2.0 * diffs[1:]
            gE[:-1] -= 2.0 * diffs[1:]
        return E + lam * L, E, gE

    f_cur, E_cur, gE_cur = val_and_grad_smooth(x)
    step = 0.08
    for _ in range(iters):
        # Project smooth gradient onto tangent plane, then proximal soft-threshold for lam * ||z||_1
        rgE = gE_cur - np.dot(gE_cur, x) * x
        ok = False
        s = step
        for _ in range(25):
            y = x - s * rgE
            cand = np.sign(y) * np.maximum(np.abs(y) - s * lam, 0.0)
            nrm = np.linalg.norm(cand)
            if nrm < 1e-15:
                s *= 0.5
                continue
            cand /= nrm
            f_cand, E_cand, gE_cand = val_and_grad_smooth(cand)
            if f_cand < f_cur - 1e-13:
                x, f_cur, E_cur, gE_cur = cand, f_cand, E_cand, gE_cand
                step = min(0.25, s * 1.3)
                ok = True
                break
            s *= 0.5
        if not ok:
            step *= 0.5
            if step < 1e-14:
                break
    return f_cur


def check_n12_optimization() -> None:
    print("[6/6] N = 12 multi-start spherical projected-gradient check (pure NumPy)...")
    N = 12
    rng = np.random.default_rng(123456)
    test_cases = [
        ("t=0.0 (lam=2)", 2.0, 3.0),
        ("t=0.1", float(lambda_of_t_mp(mp.mpf("0.1"))), float(F_of_t_mp(mp.mpf("0.1")))),
        ("t=0.25", float(lambda_of_t_mp(mp.mpf("0.25"))), float(F_of_t_mp(mp.mpf("0.25")))),
        ("t=0.4", float(lambda_of_t_mp(mp.mpf("0.4"))), float(F_of_t_mp(mp.mpf("0.4")))),
        ("t=0.5 (lam=2/sqrt(5))", float(lambda_of_t_mp(mp.mpf("0.5"))), 1.6),
        ("lam=3.0 (one-site)", 3.0, 4.0),
    ]
    for label, lam, F_exact in test_cases:
        best = float("inf")
        for s_idx in range(6):
            if s_idx == 0:
                x0 = np.linspace(0.05, 1.0, N)
            elif s_idx == 1:
                x0 = np.zeros(N)
                x0[-2:] = [0.25, 1.0]
            else:
                x0 = np.abs(rng.normal(size=N)) + 0.01
            val = projected_grad_min(N, lam, x0)
            if val < best:
                best = val
        err = abs(best - F_exact)
        assert err < 1e-8, f"N=12 opt mismatch for {label}: best={best}, exact={F_exact}, err={err}"
        print(f"  {label}: num={best:.11f}, exact={F_exact:.11f}, err={err:.2e}")


def main() -> int:
    check_algebra_and_breakpoints()
    check_psd_obstruction()
    check_lower_breakpoints()
    check_monotone_rearrangement_trials()
    check_adversarial_inequality_trials()
    check_n12_optimization()
    print("ALL VERIFY CHECKS PASSED")
    return 0


if __name__ == "__main__":
    sys.exit(main())
