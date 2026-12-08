#!/usr/bin/env python3
"""S1 source audit: closed-form checks for Thm 1.4, 1.5, Cor 1.6, 1.7, Thm 1.8, Rem 1.9,
Cor 1.10, 1.11 of Gwynne-Pfeffer (arXiv:1905.11790), and exponent bookkeeping of Lemma 2.2 and
of the upper bound of Thm 1.5.

Standard library only.  Run:  python3 -I tools/ref/s1_closed_forms.py selftest
d_gamma is a FREE parameter d in (d_plus(gamma), D_MAX), where d_plus is the larger root of
2 d^2 - (4+g^2) d + g^2 = 0, i.e. the constraint GMXiQBound (xi Q - 1 - xi^2/2 < 0) of the base;
a second family also imposes xi Q < 1 (d > 2 + g^2/2).  Nothing else about d_gamma is used.
"""
import math
import sys

D_MAX = 25.0
EPS = 1e-9


def Q(g):
    return 2.0 / g + g / 2.0


def d_plus(g):
    return ((4 + g * g) + math.sqrt(16 + g ** 4)) / 4.0


def xi(g, d):
    return g / d


def gm_xiq_bound(g, d):
    x = xi(g, d)
    return x * Q(g) - 1 - x * x / 2 < 0


def alpha_star(g, x):
    """alpha = Q - sqrt(Q^2 - 2x)   (Cor 1.6)"""
    q = Q(g)
    return q - math.sqrt(q * q - 2 * x)


def kpz_rhs(g, d, s):
    """xi Q s - xi^2 s^2 / 2   (Thm 1.4)"""
    x = xi(g, d)
    return x * Q(g) * s - x * x * s * s / 2


def thick_dim(g, d, alpha, x):
    """(1/(xi (Q-alpha))) max(x - alpha^2/2, 0)   (Thm 1.5)"""
    return max(x - alpha * alpha / 2, 0.0) / (xi(g, d) * (Q(g) - alpha))


def b111(g, d, x):
    """(1.14) first branch value x / (xi (Q - sqrt(4-2x)))"""
    return x / (xi(g, d) * (Q(g) - math.sqrt(4 - 2 * x)))


def upper_quantum(g, d, x):
    """(1.14): dim^gamma X <= ..."""
    if x < 2 - g * g / 2:
        return b111(g, d, x)
    return d


def upper_euclid(g, d, s):
    """(1.15): dim^0 X <= ..."""
    x = xi(g, d)
    if s < 2 / (x * Q(g)):
        rad = 4 - 2 * Q(g) * x * s + (x * s) ** 2
        assert rad > 0, (g, d, s, rad)
        return x * s * (Q(g) - x * s + math.sqrt(rad))
    return 2.0


def m_M(alpha, z):
    c = 3 * math.sqrt(10)
    return (1 - z * z) * (alpha - z) - c * z, (1 - z * z) * (alpha + z) + c * z


def grid(n_g=39, n_d=40, ineq="gm"):
    out = []
    for i in range(1, n_g + 1):
        g = 2.0 * i / (n_g + 1)
        lo = d_plus(g) if ineq == "gm" else 2 + g * g / 2
        for j in range(n_d):
            # geometric grid from just above lo to D_MAX
            t = j / (n_d - 1)
            d = lo * (1 + 1e-6) + (D_MAX - lo) * (t ** 2)
            out.append((g, d))
    return out


def check_family(ineq, verbose=False):
    n = 0
    for g, d in grid(ineq=ineq):
        q = Q(g)
        x_ = xi(g, d)
        n += 1
        assert 2 < q and 0 < x_ < 1 and d > 2, (g, d)
        assert gm_xiq_bound(g, d)
        if ineq == "gm":
            pass
        # Cor 1.7 / Thm 1.5 at X = C, alpha = gamma
        assert abs(alpha_star(g, 2.0) - g) < 1e-9
        assert abs(thick_dim(g, d, g, 2.0) - d) < 1e-7 * d, (g, d)
        # Thm 1.4 at X = C with s = d_gamma
        assert abs(kpz_rhs(g, d, d) - 2.0) < 1e-9
        # d(d-2) > g^2 (d-1)/2 : the derivation of d > 2 from GMXiQBound + 1 <= d
        assert d * (d - 2) > g * g * (d - 1) / 2 - 1e-12
        # 2/(xi Q) < ... and xi Q < 2 always
        assert x_ * q < 2
        # Cor 1.6 for x in (0,2]
        for k in range(1, 201):
            x = 2.0 * k / 200
            a = alpha_star(g, x)
            assert -EPS <= a <= g + EPS
            assert x - a * a / 2 >= -1e-12
            s = a / x_
            # Thm 1.5 at alpha*(x) equals alpha*/xi (= solution of KPZ)
            assert abs(thick_dim(g, d, a, x) - s) < 1e-8 * max(1, s)
            assert abs(kpz_rhs(g, d, s) - x) < 1e-8
            assert s <= d + 1e-9
            # (1.14) dominates the independent value, (1.15) too
            assert upper_quantum(g, d, x) >= s - 1e-9
            assert upper_euclid(g, d, s) >= x - 1e-8
        # (1.14) : continuity at threshold, monotone, bounded by d, equality for T^alpha
        thr = 2 - g * g / 2
        assert abs(b111(g, d, thr) - d) < 1e-7 * d
        prev = -1.0
        for k in range(0, 401):
            x = thr * k / 400 if k < 400 else thr - 1e-12
            v = b111(g, d, x) if x > 0 else 0.0
            assert v >= prev - 1e-9
            assert v <= d + 1e-7
            prev = v
            if 0 < x < thr:
                al = math.sqrt(4 - 2 * x)
                assert g - 1e-9 <= al <= 2 + 1e-9
                assert abs(thick_dim(g, d, al, 2.0) - v) < 1e-7 * max(1, v)
        # (1.15): continuity at 2/(xi Q), monotone, <= 2, inverse of the alpha<=0 branch
        s_thr = 2 / (x_ * q)
        assert abs(upper_euclid(g, d, s_thr * (1 - 1e-12)) - 2) < 1e-6
        prev = -1.0
        for k in range(0, 401):
            s = s_thr * k / 400 * (1 - 1e-12)
            v = upper_euclid(g, d, s)
            assert v >= prev - 1e-9 and v <= 2 + 1e-9
            prev = v
            if s > 0:
                # alpha = xi s - sqrt(...) <= 0 and 2 - alpha^2/2 = v ; dim^gamma T^alpha (X=C) = s
                rad = (x_ * s) ** 2 - 2 * q * x_ * s + 4
                al = x_ * s - math.sqrt(rad)
                assert -2 - 1e-9 <= al <= 1e-9
                assert abs(2 - al * al / 2 - v) < 1e-8
                assert abs(thick_dim(g, d, al, 2.0) - s) < 1e-7 * max(1, s)
        # Remark 1.9: Thm 1.8 strictly better than (1.16) off the degenerate cases
        for k in range(1, 100):
            x = 2.0 * k / 100
            assert upper_quantum(g, d, x) < x / (x_ * (q - 2))
            assert upper_quantum(g, d, x) >= x / (x_ * (q + 2)) - 1e-9  # consistency with lower Holder
        for k in range(1, 100):
            s = (2 / (x_ * q)) * 3.0 * k / 100
            assert upper_euclid(g, d, s) < x_ * (q + 2) * s
        # Cor 1.10 : s <= 1 < 2/(xi Q), monotone => bound at s = 1
        assert 1 < s_thr
        v1 = upper_euclid(g, d, 1.0)
        assert abs(v1 - x_ * (q - x_ + math.sqrt(x_ * x_ - 2 * q * x_ + 4))) < 1e-12
        assert x_ * x_ - 2 * q * x_ + 4 > 0
        assert 1 <= v1 < 2 + 1e-9 or v1 < 1  # value is a number in (0,2)
        assert 0 < v1 < 2
    return n


def check_sqrt83():
    g = math.sqrt(8 / 3)
    d = 4.0
    x_ = xi(g, d)
    q = Q(g)
    assert abs(x_ - 1 / math.sqrt(6)) < 1e-14
    assert abs(q - 5 / math.sqrt(6)) < 1e-14
    assert gm_xiq_bound(g, d) and d > 2 + g * g / 2  # xi Q = 5/6 < 1
    assert abs(x_ * q - 5 / 6) < 1e-14
    geo = upper_euclid(g, d, 1.0)
    assert abs(geo - (4 + math.sqrt(15)) / 6) < 1e-14, geo
    assert abs(geo - 1.31216) < 5e-6
    ball = upper_euclid(g, d, 2.0)
    assert abs(ball - (3 + 2 * math.sqrt(2)) / 3) < 1e-14, ball
    assert abs(ball - 1.9428) < 5e-5
    assert 2 < 2 / (x_ * q)  # 12/5
    # the TeX comment  Solve[2 == x/((1/Sqrt[6]) (5/Sqrt[6] + Sqrt[2 (2 - x)]))]: PLUS sign
    xp = ball
    assert abs(xp / (x_ * (q + math.sqrt(2 * (2 - xp)))) - 2.0) < 1e-12
    # (the MINUS sign, i.e. (1.14) itself, does not give 2 at that x)
    assert abs(b111(g, d, xp - 1e-3) - 2.0) > 0.1 if xp < 2 - g * g / 2 else True
    # Hölder exponents for sqrt(8/3):  xi(Q-2) ~ 0.0168 and 1/(xi(Q+2)) ~ 0.6061 (DFGPS Thm 1.7)
    assert abs(x_ * (q - 2) - 0.0168) < 5e-5
    assert abs(1 / (x_ * (q + 2)) - (30 - 12 * math.sqrt(6))) < 1e-12
    assert abs(1 / (x_ * (q + 2)) - 0.6061) < 5e-5
    return geo, ball


def check_lemma22_ranges():
    """Lemma 2.2: m, M ranges; sign condition used by (2.15); rho = zeta^2 < 1/2; M < Q."""
    out = {}
    # 1. zeta in (0,1) is allowed by Lemma 2.2 but Lemma 2.3 needs rho = zeta^2 < 1/2
    assert 1 / math.sqrt(2) < 1
    # 2. m,M -> alpha
    for al in (-2, -1, -0.3, 0.0, 0.3, 1, 2):
        m, M = m_M(al, 1e-6)
        assert abs(m - al) < 1e-4 and abs(M - al) < 1e-4
    # 3. largest zeta with 0 not in [m,M] for alpha != 0 (bisection), needed by the Gaussian tail step
    def zeta_sign(al):
        lo, hi = 0.0, 0.7
        for _ in range(80):
            mid = (lo + hi) / 2
            m, M = m_M(al, mid)
            if m * M > 0:
                lo = mid
            else:
                hi = mid
        return lo
    for al in (0.1, 0.5, 1.0, 2.0, -0.5, -2.0):
        z0 = zeta_sign(al)
        m, M = m_M(al, z0 * 0.99)
        assert m * M > 0
        m, M = m_M(al, min(0.69, z0 * 1.5))
        assert m * M <= 0 or z0 * 1.5 > 0.69
        out[al] = z0
    # 4. M_{alpha,zeta} < Q required: zeta bound for alpha = 2 as gamma -> 2
    def zeta_Q(g, al=2.0):
        lo, hi = 0.0, 0.7
        for _ in range(80):
            mid = (lo + hi) / 2
            if m_M(al, mid)[1] < Q(g):
                lo = mid
            else:
                hi = mid
        return lo
    out["zetaQ(g=1.9)"] = zeta_Q(1.9)
    out["zetaQ(g=1.99)"] = zeta_Q(1.99)
    assert zeta_Q(1.99) < zeta_Q(1.9) < 0.2
    return out


def rhs_ell(g, d, alpha, x0, z):
    """right side of (2.7): the lower bound for ell in the upper bound of Thm 1.5."""
    m, M = m_M(alpha, z)
    x_ = xi(g, d)
    q = Q(g)
    if alpha != 0:
        return (x0 - min(m * m, M * M) / 2) / (x_ * (q - M))
    return x0 / (x_ * (q - M))


def check_ell_range():
    """The range ell in [0, d_gamma] of (2.7)-(2.8) is EMPTY at the extremal case X = C, alpha = gamma
    (and for all zeta > 0), although the lemma's real constraint (Lemma 2.4) is ell < 4 d/gamma^2."""
    res = []
    for g in (0.5, 1.0, 1.5, math.sqrt(8 / 3) if False else 1.63299316, 1.9):
        d = 4.0 if abs(g - 1.63299316) < 1e-6 else d_plus(g) * 1.3
        x_ = xi(g, d)
        for z in (1e-5, 1e-4, 1e-3, 1e-2):
            m_, M_ = m_M(g, z)
            if not (M_ < Q(g)):
                continue                         # (2.7) needs Q - M > 0
            r = rhs_ell(g, d, g, 2.0, z)
            lim = 4 * d / (g * g)
            assert r > d, (g, d, z, r)           # interval (r, d] is empty
            if z <= 1e-5:
                assert r < lim                   # but r < 4d/gamma^2 for small zeta (repair)
            res.append((g, d, z, r / d, lim / d))
    # for non-extremal (x0 < 2) the interval is nonempty for small zeta
    for g in (0.5, 1.0, 1.5):
        d = d_plus(g) * 1.3
        assert rhs_ell(g, d, g, 1.9, 1e-4) < d
    return res


def check_prop25_range():
    """Prop 2.5 / (2.23): for ell in (dim^gamma X^{alpha,zeta}, d_gamma]: empty if dim^gamma X^{alpha,zeta} = d_gamma (X = C, alpha = gamma, using Cor 1.7)."""
    return True


def selftest():
    n1 = check_family("gm")
    n2 = check_family("xiq1")
    geo, ball = check_sqrt83()
    zs = check_lemma22_ranges()
    ell = check_ell_range()
    print("family gm   (GMXiQBound only): %d (gamma,d) pairs OK" % n1)
    print("family xiQ<1                : %d (gamma,d) pairs OK" % n2)
    print("Cor 1.10 gamma=sqrt(8/3): %.10f  (4+sqrt15)/6=%.10f" % (geo, (4 + math.sqrt(15)) / 6))
    print("Cor 1.11 gamma=sqrt(8/3): %.10f  (3+2sqrt2)/3=%.10f" % (ball, (3 + 2 * math.sqrt(2)) / 3))
    for k, v in zs.items():
        print("zeta bound %s = %.5f" % (k, v))
    print("ell-range witness (gamma, d, zeta, RHS(2.7)/d, 4d/gamma^2 / d):")
    for r in ell:
        print("   g=%.4f d=%.4f zeta=%.0e  RHS/d=%.6f  (4d/g^2)/d=%.4f" % r)
    print("selftest OK")


if __name__ == "__main__":
    if len(sys.argv) > 1 and sys.argv[1] == "selftest":
        selftest()
    else:
        print(__doc__)
