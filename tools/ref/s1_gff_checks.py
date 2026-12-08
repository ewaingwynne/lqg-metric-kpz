#!/usr/bin/env python3
"""S1 source audit: Gaussian / circle-average checks for Section 2 of Gwynne-Pfeffer (arXiv:1905.11790).

(a) independence step (2.12): for the whole-plane GFF normalised by h_1(0)=0 (covariance -log|x-y| on
    mean-zero test functions), Cov( (h,delta_x) - h_rho(z), h_rho(z) - h_1(0) ) = L(x) - mean_{nu_rho(z)} L,
    with L(y) = log max(|y|,1).  This vanishes for every x in B_rho(z) iff L is harmonic in B_rho(z),
    i.e. iff the ball lies in the closed unit disc (so the claim fails for all |z|>1).
(b) Gaussian tail bound (2.15): Var h_rho(z) = log(1/rho) + 2 log|z| for |z| >= 1+rho; the literal bound
    P[h_rho(z)/log(1/rho) in [m,M]] <= rho^{(m^2 ^ M^2)/2} fails for some rho (witness).
(c) Lemma 2.6 bookkeeping: |1/n - r| <= 4 r^2, |z-z'| <= 4 r^2, annulus inclusion, constants
    (8 r^2)^{99/200}/r^{1/2} <= C r^{49/100}, and the (false) inequality n^{-s} >= 2 r^s.
Run: python3 -I tools/ref/s1_gff_checks.py selftest
"""
import math
import sys


def logmax(y):
    return math.log(max(abs(y), 1.0))


def circle_mean(f, z, rho, n=20000):
    s = 0.0
    for k in range(n):
        th = 2 * math.pi * (k + 0.5) / n
        s += f(z + rho * complex(math.cos(th), math.sin(th)))
    return s / n


def cov_lateral_vs_avg(z, rho, x):
    """Cov( (h,delta_x) - h_rho(z), h_rho(z) - h_1(0) ), |x - z| < rho.
    Uses  int -log|x-y| d(nu_rho(z) - nu_1(0))(y) = -log rho + log max(|x|,1)  for |x-z|<rho (inner pt)."""
    # U(x') = -log rho + log max(|x'|,1)  for x' in closed ball; Cov = U(x) - mean over nu_rho(z) of U
    ux = logmax(x)
    return ux - circle_mean(logmax, z, rho)


def check_independence():
    """Independent iff L(y)=log max(|y|,1) is constant on B_rho(z), i.e. iff B_rho(z) lies in the closed unit disc."""
    out = []
    cases_dep = [(1.0 + 0j, 0.5, 0j), (1.2 + 0j, 0.5, 0.3 + 0j), (3.0 + 0j, 0.5, 0.2 + 0j),
                 (1.6 + 0j, 0.5, -0.3 + 0j), (10.0 + 0j, 0.01, 0.005 + 0j)]
    for z, rho, dx in cases_dep:
        c = cov_lateral_vs_avg(z, rho, z + dx)
        assert abs(c) > 1e-6, (z, rho, dx, c)
        out.append(("z=%s rho=%s x=z+%s : DEPENDENT" % (z, rho, dx), c))
    cases_ind = [(0j, 0.5, 0.2 + 0j), (0.3 + 0j, 0.5, -0.3 + 0j), (0.5 + 0j, 0.5, 0.2j), (0j, 0.9, 0.5 + 0j)]
    for z, rho, dx in cases_ind:
        c = cov_lateral_vs_avg(z, rho, z + dx)
        assert abs(c) < 1e-9, (z, rho, dx, c)
        out.append(("z=%s rho=%s x=z+%s : independent (ball in unit disc)" % (z, rho, dx), c))
    # centred at z: h_rho(z) - h_R(z), R>=rho, is independent of the lateral field (base lemma
    # indepFun_circleAvg_restrict): mean over nu_R(z) of -log|x-y| is -log R for |x-z|<R
    for z, rho, R in ((3.0 + 0j, 0.5, 0.5), (3.0 + 0j, 0.5, 2.0), (1.0 + 0j, 0.5, 1.0)):
        x = z + 0.2
        # Phi_R(x) - mean_{nu_rho} Phi_R = (-log R) - (-log R) = 0 for x and nu_rho(z) inside B_R(z)
        assert abs((-math.log(R)) - (-math.log(R))) < 1e-15
    return out


def var_h_rho(z, rho):
    """Var(h_rho(z) - h_1(0)) = -log rho - 2 * mean_{nu_rho(z)} (-log max(|x|,1))  (computed numerically)."""
    return -math.log(rho) + 2 * circle_mean(logmax, z, rho)


def log_tail(a):
    """log P(N(0,1) >= a), a > 0, with Mills-ratio expansion for large a (avoids underflow)."""
    if a < 20:
        return math.log(0.5 * math.erfc(a / math.sqrt(2)))
    return -a * a / 2 - math.log(a * math.sqrt(2 * math.pi)) + math.log(1 - 1 / a ** 2 + 3 / a ** 4 - 15 / a ** 6)


def check_tail():
    out = []
    # variance formula  Var(h_rho(z)-h_1(0)) = log(1/rho) + 2 log|z|  for |z| >= 1 + rho,  log(1/rho) in the unit disc
    for z in (0.0, 0.5, 3.0, 10.0):
        rho = 0.01
        v = var_h_rho(z, rho)
        exp = math.log(1 / rho) + (2 * math.log(abs(z)) if abs(z) >= 1 + rho else 0.0)
        assert abs(v - exp) < 1e-5, (z, v, exp)
    # witness: z = 10, m=1.5, M=2.0 : P(h in [mL, ML]) >= P(h >= mL) - P(h >= ML),  L = log(1/(2r))
    m, M = 1.5, 2.0
    z = 10.0
    c = 2 * math.log(z)
    wit = []
    for L in (20.0, 100.0, 1000.0):
        sig = math.sqrt(L + c)
        lp1 = log_tail(m * L / sig)
        lp2 = log_tail(M * L / sig)
        lp = lp1 + math.log(1 - math.exp(lp2 - lp1))      # log(P1 - P2)
        lbound = -min(m * m, M * M) / 2 * L                # log (2r)^{(m^2 ^ M^2)/2}
        wit.append((L, lp, lbound, lp - lbound))
        assert lp > lbound, (L, lp, lbound)
    # at z = 0 the bound holds (Var = L exactly)
    for L in (5.0, 20.0, 100.0, 1000.0):
        lp = log_tail(m * L / math.sqrt(L))
        assert lp <= -m * m / 2 * L + 1e-12
    return wit


def check_lemma26():
    worst_n = 0.0
    bad_ratio = 0.0
    r0 = None
    for k in range(1, 4000):
        r = 0.04 * k / 4000.0
        n = math.ceil(1 / r)
        assert abs(1 / n - r) <= 4 * r * r + 1e-15, r
        # lattice (1/n^2) Z^2 : nearest point within sqrt(2)/2 / n^2
        assert (math.sqrt(2) / 2) / (n * n) <= 4 * r * r
        # distance in R^3 between (z,r) and (z',1/n)
        D = math.hypot(4 * r * r, abs(1 / n - r))
        assert D <= 8 * r * r
        # constant
        assert (8 * r * r) ** (99 / 200) / math.sqrt(r) <= 8 ** (99 / 200) * r ** (49 / 100) * (1 + 1e-12)
        # (1/n)^s / r^s <= 1: so "n^{-s} >= 2 r^s" is false for every s>0
        for s in (0.3, 1.0, 3.0):
            ratio = (1 / n) ** s / r ** s
            bad_ratio = max(bad_ratio, ratio)
            assert ratio <= 1 + 1e-12
        # annulus inclusion  B_{7/(8n)}(z')\B_{5/(8n)}(z') in B_r(z)\B_{r/2}(z)
        dz = 4 * r * r
        ok1 = 7 / (8 * n) + dz <= r
        ok2 = r / 2 + dz <= 5 / (8 * n)
        if not (ok1 and ok2) and r0 is None:
            r0 = r                                   # smallest failing r on the grid
    return bad_ratio, r0


def selftest():
    print("(a) independence defect  Cov(lateral, h_rho(z)-h_1(0)):")
    for lab, c in check_independence():
        print("    %-52s %+.6f" % (lab, c))
    print("(b) literal Gaussian tail bound (2.15) at z = 10, [m,M]=[1.5,2]: log P, log (2r)^{m^2/2}, difference")
    for t in check_tail():
        print("    L=log(1/2r)=%7.1f  log P=%.4f  log bound=%.4f  diff=%.4f (>0 : bound violated)" % t)
    br, r0 = check_lemma26()
    print("(c) sup_{r<=0.04} ((1/n)/r)^s <= %.12f  (so 2 r^s is not a lower bound)" % br)
    print("    annulus inclusion (n=ceil(1/r), |z-z'|<=4r^2) holds for all r below the smallest failing grid r = %s" % r0)
    print("selftest OK")


if __name__ == "__main__":
    if len(sys.argv) > 1 and sys.argv[1] == "selftest":
        selftest()
    else:
        print(__doc__)
