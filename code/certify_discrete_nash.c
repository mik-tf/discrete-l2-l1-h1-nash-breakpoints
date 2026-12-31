/*
 * Zero-libm C99 exact rational and integer-interval certifier for:
 *   Sharp Discrete L2-L1-H1 Nash / Gagliardo-Nirenberg Inequality
 *   and Exact Free-Boundary Breakpoints.
 *
 * Verifies with strictly checked __int128 rational arithmetic (zero libm,
 * zero floating point in theorem checks):
 *   1. Exact two-site parameterization:
 *        lambda(t)^2 (1-t)^2 (1+t^2) = 4 (1-t-t^2)^2,
 *        F(t) = (3 - 3t - 4t^3) / ((1-t)(1+t^2)),
 *        mu(t) = (2 - 3t) / (1-t)
 *      on rational grid t in [0, 1/2], including t = 0, t = 1/4, t = 1/2.
 *   2. Finite-grid comparison of monotone decrease of lambda(t)^2 and F(t) > 0
 *      across 13 rational points on [0, 1/2] (sanity check; general monotonicity
 *      is proved in Lean 4 and prose).
 *   3. Conditional difference-propagation checks for s = 3 (50 rational samples)
 *      and s >= 4 (49/25 < 2 and 11 sampled mu > 0 values), confirming 5*h^2 < 1
 *      on all tested points.
 *   4. Finite-grid N = 1 (11 signed cases computing E and lam*|u1|^2 separately)
 *      and N = 2 (36 breakpoint inequality checks at lambda_2) sanity tests.
 *   5. Negative-eigenvalue obstruction at N = s = 2, t = 1/4:
 *        M_v v = 0, tr(M_v) = -1/3 < 0, w^T M_v w / ||w||_2^2 = -1/3 < 0.
 *   6. --selftest: positive control + 4 explicit sabotage mutants (MT-424).
 */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

__extension__ typedef __int128 i128;

typedef struct {
    i128 num;
    i128 den; /* strictly positive */
} Rat;

static i128 abs_i128(i128 a) {
    return a < 0 ? -a : a;
}

static i128 gcd_i128(i128 a, i128 b) {
    a = abs_i128(a);
    b = abs_i128(b);
    while (b != 0) {
        i128 t = a % b;
        a = b;
        b = t;
    }
    return a == 0 ? 1 : a;
}

static i128 checked_mul_i128(i128 a, i128 b) {
    i128 out = 0;
    if (__builtin_mul_overflow(a, b, &out)) {
        fprintf(stderr, "FATAL: i128 multiplication overflow\n");
        abort();
    }
    return out;
}

static i128 checked_add_i128(i128 a, i128 b) {
    i128 out = 0;
    if (__builtin_add_overflow(a, b, &out)) {
        fprintf(stderr, "FATAL: i128 addition overflow\n");
        abort();
    }
    return out;
}

static i128 checked_sub_i128(i128 a, i128 b) {
    i128 out = 0;
    if (__builtin_sub_overflow(a, b, &out)) {
        fprintf(stderr, "FATAL: i128 subtraction overflow\n");
        abort();
    }
    return out;
}

static Rat rat_norm(i128 num, i128 den) {
    Rat r;
    if (den == 0) {
        fprintf(stderr, "FATAL: zero denominator\n");
        abort();
    }
    if (den < 0) {
        num = -num;
        den = -den;
    }
    i128 g = gcd_i128(num, den);
    r.num = num / g;
    r.den = den / g;
    return r;
}

static Rat rat_add(Rat a, Rat b) {
    return rat_norm(
        checked_add_i128(checked_mul_i128(a.num, b.den), checked_mul_i128(b.num, a.den)),
        checked_mul_i128(a.den, b.den)
    );
}

static Rat rat_sub(Rat a, Rat b) {
    return rat_norm(
        checked_sub_i128(checked_mul_i128(a.num, b.den), checked_mul_i128(b.num, a.den)),
        checked_mul_i128(a.den, b.den)
    );
}

static Rat rat_mul(Rat a, Rat b) {
    return rat_norm(checked_mul_i128(a.num, b.num), checked_mul_i128(a.den, b.den));
}

static Rat rat_div(Rat a, Rat b) {
    return rat_norm(checked_mul_i128(a.num, b.den), checked_mul_i128(a.den, b.num));
}

static int rat_cmp(Rat a, Rat b) {
    i128 lhs = checked_mul_i128(a.num, b.den);
    i128 rhs = checked_mul_i128(b.num, a.den);
    if (lhs < rhs) return -1;
    if (lhs > rhs) return 1;
    return 0;
}

typedef struct {
    int mutate_lambda_sq;
    int mutate_F_formula;
    int mutate_s34_threshold;
    int mutate_psd_trace;
} Mutants;

static Rat lambda_sq_of_t(Rat t, const Mutants *mut) {
    Rat one = rat_norm(1, 1);
    Rat t2 = rat_mul(t, t);
    Rat p = rat_sub(rat_sub(one, t), t2);
    Rat num = rat_mul(rat_norm(4, 1), rat_mul(p, p));
    Rat om_t = rat_sub(one, t);
    Rat den = rat_mul(rat_mul(om_t, om_t), rat_add(one, t2));
    Rat res = rat_div(num, den);
    if (mut->mutate_lambda_sq) {
        res = rat_add(res, rat_norm(1, 100));
    }
    return res;
}

static Rat F_of_t(Rat t, const Mutants *mut) {
    Rat one = rat_norm(1, 1);
    Rat t2 = rat_mul(t, t);
    Rat t3 = rat_mul(t2, t);
    Rat num = rat_sub(rat_sub(rat_norm(3, 1), rat_mul(rat_norm(3, 1), t)),
                      rat_mul(rat_norm(4, 1), t3));
    Rat den = rat_mul(rat_sub(one, t), rat_add(one, t2));
    Rat res = rat_div(num, den);
    if (mut->mutate_F_formula) {
        res = rat_add(res, rat_norm(1, 500));
    }
    return res;
}

static Rat mu_of_t(Rat t) {
    Rat one = rat_norm(1, 1);
    Rat num = rat_sub(rat_norm(2, 1), rat_mul(rat_norm(3, 1), t));
    Rat den = rat_sub(one, t);
    return rat_div(num, den);
}

static int verify_two_site_branch(const Mutants *mut, int verbose) {
    int count = 0;
    Rat prev_lam2 = rat_norm(100, 1);
    Rat prev_F = rat_norm(100, 1);

    for (int k = 0; k <= 12; k++) {
        Rat t = rat_norm(k, 24);
        Rat lam2 = lambda_sq_of_t(t, mut);
        Rat F = F_of_t(t, mut);
        Rat mu = mu_of_t(t);

        Rat one = rat_norm(1, 1);
        Rat t2 = rat_mul(t, t);
        Rat om_t = rat_sub(one, t);
        Rat p = rat_sub(om_t, t2);
        Rat lhs = rat_mul(lam2, rat_mul(rat_mul(om_t, om_t), rat_add(one, t2)));
        Rat rhs = rat_mul(rat_norm(4, 1), rat_mul(p, p));
        if (rat_cmp(lhs, rhs) != 0) {
            return -1;
        }

        Rat E_val = rat_div(rat_add(rat_mul(om_t, om_t), t2), rat_add(one, t2));
        Rat diff_F_E = rat_sub(F, E_val);
        if (rat_cmp(diff_F_E, rat_norm(0, 1)) <= 0) {
            return -2;
        }
        Rat L_sq = rat_div(rat_mul(rat_add(one, t), rat_add(one, t)), rat_add(one, t2));
        if (rat_cmp(rat_mul(diff_F_E, diff_F_E), rat_mul(lam2, L_sq)) != 0) {
            return -3;
        }

        Rat four_h2 = lam2;
        Rat x2_sq = rat_div(t2, rat_add(one, t2));
        if (rat_cmp(rat_mul(rat_norm(4, 1), x2_sq), four_h2) > 0) {
            return -4;
        }

        if (rat_cmp(lam2, prev_lam2) >= 0 || rat_cmp(F, prev_F) >= 0) {
            return -5;
        }
        if (rat_cmp(mu, one) < 0) {
            return -6;
        }
        prev_lam2 = lam2;
        prev_F = F;
        count++;
    }

    Rat t0 = rat_norm(0, 1);
    if (rat_cmp(lambda_sq_of_t(t0, mut), rat_norm(4, 1)) != 0) return -10;
    if (rat_cmp(F_of_t(t0, mut), rat_norm(3, 1)) != 0) return -11;

    Rat t14 = rat_norm(1, 4);
    if (rat_cmp(lambda_sq_of_t(t14, mut), rat_norm(484, 153)) != 0) return -12;
    if (rat_cmp(F_of_t(t14, mut), rat_norm(140, 51)) != 0) return -13;
    if (rat_cmp(mu_of_t(t14), rat_norm(5, 3)) != 0) return -14;

    Rat t12 = rat_norm(1, 2);
    if (rat_cmp(lambda_sq_of_t(t12, mut), rat_norm(4, 5)) != 0) return -15;
    if (rat_cmp(F_of_t(t12, mut), rat_norm(8, 5)) != 0) return -16;
    if (rat_cmp(mu_of_t(t12), rat_norm(1, 1)) != 0) return -17;

    if (verbose) {
        printf("[1/4] Two-site branch: %d grid points + breakpoints (0, 1/4, 1/2) exact.\n", count);
    }
    return count;
}

static int verify_s34_exclusion(const Mutants *mut, int verbose) {
    int count = 0;
    Rat thresh = rat_norm(1, 5);

    /* s = 3 exclusion: for any mu in (0, 1) and x3 in (0, h], x2 = h + (2-mu)*x3,
       x1 = h + (2-mu)*x2 - x3 = (3-mu)*h + ((2-mu)^2 - 1)*x3 > 2*h,
       x2 > h, so x1^2 + x2^2 + x3^2 > 5*h^2 => h^2 < 1/5.
       Include boundary-hugging test (mu = 99/100, x3/h = 1/100) where h^2 = 0.1979... < 1/5. */
    const int mus_num[] = {1, 2, 3, 4, 5, 6, 7, 8, 9, 99};
    const int mus_den[] = {10, 10, 10, 10, 10, 10, 10, 10, 10, 100};
    const int x3_num[] = {1, 2, 3, 4, 1};
    const int x3_den[] = {4, 4, 4, 4, 100};
    for (int mi = 0; mi < 10; mi++) {
        Rat mu = rat_norm(mus_num[mi], mus_den[mi]);
        Rat two_m_mu = rat_sub(rat_norm(2, 1), mu);
        for (int ri = 0; ri < 5; ri++) {
            Rat x3_over_h = rat_norm(x3_num[ri], x3_den[ri]);
            Rat x2_over_h = rat_add(rat_norm(1, 1), rat_mul(two_m_mu, x3_over_h));
            Rat x1_over_h = rat_sub(rat_add(rat_norm(1, 1), rat_mul(two_m_mu, x2_over_h)), x3_over_h);
            Rat sum_sq = rat_add(rat_add(rat_mul(x1_over_h, x1_over_h), rat_mul(x2_over_h, x2_over_h)),
                                 rat_mul(x3_over_h, x3_over_h));
            Rat h2_upper = rat_div(rat_norm(1, 1), sum_sq);
            if (mut->mutate_s34_threshold && mi == 9 && ri == 4) {
                h2_upper = rat_add(h2_upper, rat_norm(1, 100));
            }
            if (rat_cmp(h2_upper, thresh) >= 0) {
                return -20;
            }
            count++;
        }
    }

    Rat three_fifths = rat_norm(3, 5);
    if (rat_cmp(rat_mul(rat_sub(rat_norm(2, 1), three_fifths), rat_sub(rat_norm(2, 1), three_fifths)),
                rat_norm(2, 1)) >= 0) {
        return -21;
    }
    for (int num = 1; num < 12; num++) {
        Rat mu = rat_norm(num, 20);
        if (rat_cmp(mu, rat_norm(0, 1)) <= 0) {
            return -23;
        }
        Rat twom_sq = rat_mul(rat_sub(rat_norm(2, 1), mu), rat_sub(rat_norm(2, 1), mu));
        if (rat_cmp(twom_sq, rat_norm(2, 1)) <= 0) {
            continue;
        }
        Rat h2_upper = rat_div(rat_mul(mu, mu), rat_norm(2, 1));
        if (rat_cmp(h2_upper, thresh) >= 0) {
            return -22;
        }
        count++;
    }

    if (verbose) {
        printf("[2/4] Exclusion of s = 3 and s >= 4: %d rational checks confirm h^2 < 1/5.\n", count);
    }
    return count;
}

static int verify_n1_n2_explicit(int verbose) {
    int count = 0;
    for (int k = 0; k <= 10; k++) {
        Rat lam = rat_norm(k, 2);
        int sgn = (k % 2 == 0) ? 1 : -1;
        Rat u1 = rat_norm(sgn * (k + 1), 3);
        Rat E1 = rat_mul(u1, u1);
        Rat abs_u1 = u1.num < 0 ? rat_norm(-u1.num, u1.den) : u1;
        Rat n2_sq = rat_mul(u1, u1);
        Rat lhs_energy_plus_pen = rat_add(E1, rat_mul(lam, rat_mul(abs_u1, abs_u1)));
        Rat rhs_scaled = rat_mul(rat_add(rat_norm(1, 1), lam), n2_sq);
        if (rat_cmp(lhs_energy_plus_pen, rhs_scaled) != 0) return -30;
        count++;
    }

    Rat F_half = rat_norm(8, 5);
    Rat lam2_half = rat_norm(4, 5);
    for (int a = -4; a <= 4; a++) {
        for (int b = 1; b <= 4; b++) {
            Rat u1 = rat_norm(a, 1);
            Rat u2 = rat_norm(b, 1);
            Rat E = rat_add(rat_mul(u1, u1), rat_mul(rat_sub(u2, u1), rat_sub(u2, u1)));
            Rat n2sq = rat_add(rat_mul(u1, u1), rat_mul(u2, u2));
            Rat abs_u1 = a < 0 ? rat_norm(-a, 1) : u1;
            Rat n1 = rat_add(abs_u1, u2);
            Rat gap = rat_sub(rat_mul(F_half, n2sq), E);
            if (rat_cmp(gap, rat_norm(0, 1)) > 0) {
                Rat lhs = rat_mul(lam2_half, rat_mul(n2sq, rat_mul(n1, n1)));
                Rat rhs = rat_mul(gap, gap);
                if (rat_cmp(lhs, rhs) < 0) {
                    return -31;
                }
            }
            count++;
        }
    }
    if (verbose) {
        printf("[3/4] Explicit N = 1 and N = 2 rational checks: %d cases exact.\n", count);
    }
    return count;
}

static int verify_psd_obstruction(const Mutants *mut, int verbose) {
    Rat c = rat_norm(11, 51);
    Rat F = rat_norm(140, 51);
    Rat M00 = rat_sub(rat_add(rat_norm(1, 1), rat_mul(c, rat_norm(8, 1))), F);
    Rat M01 = rat_add(rat_norm(-1, 1), rat_mul(c, rat_norm(5, 1)));
    Rat M10 = M01;
    Rat M11 = rat_sub(rat_add(rat_norm(2, 1), rat_mul(c, rat_norm(2, 1))), F);

    Rat mv0 = rat_add(rat_mul(M00, rat_norm(4, 1)), M01);
    Rat mv1 = rat_add(rat_mul(M10, rat_norm(4, 1)), M11);
    if (rat_cmp(mv0, rat_norm(0, 1)) != 0 || rat_cmp(mv1, rat_norm(0, 1)) != 0) {
        return -40;
    }

    Rat tr = rat_add(M00, M11);
    if (mut->mutate_psd_trace) {
        tr = rat_add(tr, rat_norm(1, 3));
    }
    if (rat_cmp(tr, rat_norm(-1, 3)) != 0) {
        return -41;
    }

    Rat w0 = rat_norm(-1, 1);
    Rat w1 = rat_norm(4, 1);
    Rat quad = rat_add(
        rat_mul(w0, rat_add(rat_mul(M00, w0), rat_mul(M01, w1))),
        rat_mul(w1, rat_add(rat_mul(M10, w0), rat_mul(M11, w1)))
    );
    Rat rayleigh = rat_div(quad, rat_norm(17, 1));
    if (rat_cmp(rayleigh, rat_norm(-1, 3)) != 0) {
        return -42;
    }

    if (verbose) {
        printf("[4/4] PSD obstruction at N = 2, t = 1/4: M_v v = 0, tr(M_v) = -1/3, w^T M_v w / ||w||^2 = -1/3.\n");
    }
    return 1;
}

static int run_all(const Mutants *mut, int verbose) {
    if (verify_two_site_branch(mut, verbose) < 0) return 1;
    if (verify_s34_exclusion(mut, verbose) < 0) return 2;
    if (verify_n1_n2_explicit(verbose) < 0) return 3;
    if (verify_psd_obstruction(mut, verbose) < 0) return 4;
    return 0;
}

static int run_selftest(void) {
    Mutants clean_control = {0, 0, 0, 0};
    int clean_control_rc = run_all(&clean_control, 0);
    if (clean_control_rc != 0) return 1;
    for (int m = 0; m < 4; m++) {
        Mutants mutant = {0, 0, 0, 0};
        if (m == 0) mutant.mutate_lambda_sq = 1;
        if (m == 1) mutant.mutate_F_formula = 1;
        if (m == 2) mutant.mutate_s34_threshold = 1;
        if (m == 3) mutant.mutate_psd_trace = 1;
        int mutant_rc = run_all(&mutant, 0);
        if (mutant_rc == 0) return 1;
    }
    printf("SELFTEST PASS: positive control accepted, 4/4 sabotage mutants rejected.\n");
    return 0;
}

int main(int argc, char **argv) {
    if (argc == 2 && strcmp(argv[1], "--selftest") == 0) {
        return run_selftest();
    }
    Mutants clean = {0, 0, 0, 0};
    int rc = run_all(&clean, 1);
    if (rc != 0) {
        printf("CERTIFY FAIL (code %d)\n", rc);
        return rc;
    }
    printf("C99 CERTIFICATION PASS (zero libm, exact checked i128 rationals)\n");
    return 0;
}
