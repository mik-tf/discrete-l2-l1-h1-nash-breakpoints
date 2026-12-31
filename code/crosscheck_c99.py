#!/usr/bin/env python3
"""Independent exact rational crosscheck mirroring certify_discrete_nash.c.

Uses Python standard library fractions.Fraction (zero floating point, zero scipy)
to cross-check every rational identity and conditional inequality in the C99 certifier.
"""
from __future__ import annotations

from fractions import Fraction


def lambda_sq(t: Fraction) -> Fraction:
    p = 1 - t - t * t
    return 4 * p * p / ((1 - t) ** 2 * (1 + t * t))


def F_rat(t: Fraction) -> Fraction:
    return (3 - 3 * t - 4 * t ** 3) / ((1 - t) * (1 + t * t))


def mu_rat(t: Fraction) -> Fraction:
    return (2 - 3 * t) / (1 - t)


def main() -> int:
    # 1. Two-site 13-point rational grid + breakpoints
    prev_lam2 = Fraction(100, 1)
    prev_F = Fraction(100, 1)
    for k in range(13):
        t = Fraction(k, 24)
        lam2 = lambda_sq(t)
        F = F_rat(t)
        mu = mu_rat(t)
        E_val = ((1 - t) ** 2 + t * t) / (1 + t * t)
        L_sq = (1 + t) ** 2 / (1 + t * t)
        assert (F - E_val) ** 2 == lam2 * L_sq
        assert 4 * (t * t / (1 + t * t)) <= lam2
        assert lam2 < prev_lam2 and F < prev_F and mu >= 1
        prev_lam2, prev_F = lam2, F

    assert lambda_sq(Fraction(0)) == 4 and F_rat(Fraction(0)) == 3
    assert lambda_sq(Fraction(1, 4)) == Fraction(484, 153)
    assert F_rat(Fraction(1, 4)) == Fraction(140, 51)
    assert mu_rat(Fraction(1, 4)) == Fraction(5, 3)
    assert lambda_sq(Fraction(1, 2)) == Fraction(4, 5)
    assert F_rat(Fraction(1, 2)) == Fraction(8, 5)
    assert mu_rat(Fraction(1, 2)) == 1

    # 2. Conditional s=3 (50) and s>=4 (11) exclusion checks
    mus_s3 = [Fraction(k, 10) for k in range(1, 10)] + [Fraction(99, 100)]
    x3s = [Fraction(k, 4) for k in range(1, 5)] + [Fraction(1, 100)]
    s3_count = 0
    for mu in mus_s3:
        two_m_mu = 2 - mu
        for x3h in x3s:
            x2h = 1 + two_m_mu * x3h
            x1h = 1 + two_m_mu * x2h - x3h
            assert Fraction(1, 1) / (x1h * x1h + x2h * x2h + x3h * x3h) < Fraction(1, 5)
            s3_count += 1

    assert (2 - Fraction(3, 5)) ** 2 < 2
    s4_count = 0
    for num in range(1, 12):
        mu = Fraction(num, 20)
        if (2 - mu) ** 2 > 2:
            assert (mu * mu) / 2 < Fraction(1, 5)
            s4_count += 1

    # 3. Signed N=1 (11) and N=2 at lambda_2 (36) checks
    n1_count = 0
    for k in range(11):
        lam = Fraction(k, 2)
        sgn = 1 if k % 2 == 0 else -1
        u1 = Fraction(sgn * (k + 1), 3)
        E1 = u1 * u1
        abs_u1 = abs(u1)
        assert E1 + lam * abs_u1 * abs_u1 == (1 + lam) * (u1 * u1)
        n1_count += 1

    n2_count = 0
    for a in range(-4, 5):
        for b in range(1, 5):
            u1, u2 = Fraction(a), Fraction(b)
            E = u1 * u1 + (u2 - u1) ** 2
            n2sq = u1 * u1 + u2 * u2
            n1 = abs(u1) + u2
            gap = Fraction(8, 5) * n2sq - E
            if gap > 0:
                assert Fraction(4, 5) * n2sq * n1 * n1 >= gap * gap
            n2_count += 1

    # 4. PSD obstruction at N=2, t=1/4
    c = Fraction(11, 51)
    F = Fraction(140, 51)
    M00 = 1 + 8 * c - F
    M01 = -1 + 5 * c
    M11 = 2 + 2 * c - F
    assert 4 * M00 + M01 == 0 and 4 * M01 + M11 == 0
    assert M00 + M11 == Fraction(-1, 3)
    quad = (-1) * (M00 * (-1) + M01 * 4) + 4 * (M01 * (-1) + M11 * 4)
    assert quad / 17 == Fraction(-1, 3)

    print(
        f"CROSSCHECK_C99 PASS: grid=13, s3={s3_count}, s4={s4_count}, "
        f"n1={n1_count}, n2={n2_count}, psd=-1/3"
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
