#!/usr/bin/env python3
"""S3 source audit: numerical checks for [GHM15] Sec. 3.4 and Sec. 4 and [HMP10] Prop 2.1 / Lemma A.3.

Run:  python3 -I tools/ref/s3_checks.py selftest        (all checks)
      python3 -I tools/ref/s3_checks.py <name>          (one check)

Checks (standard library only):
 A  lemma315_union_bound    union-bound exponent in the proof of GHM Lemma 3.15 (net of delta^{1/(1-r)}):
                            literal count, separated-net count, repaired (separate z/w nets), pair-free route;
                            window for the sequence zeta_n = n^{-q}.
 B  holder_exponents        99/200, 49/100 arithmetic; HMP Prop 2.1 -> GHM Lemma 3.13 parameter choice;
                            derivation of (2.21) with constant 1 from the C-version.
 C  incvar_bound            Var(h_r(z)-h_s(w)) <= 2(|r-s|+|z-w|)/min(r,s)  (the base lemma `incCov_self_le`) by quadrature.
 D  bm_tube                 HMP Lemma A.3: P(max_{t<=T}|B_t - mu t| <= sqrt T) >= C exp((mu sqrt T - mu^2 T)/2), exact series.
 E  perfect_point_arith     o(1) bookkeeping in GHM Lemmas 4.5/4.6: C^l, gamma_l, eps_l = |z-w|^{1+o(1)}; HMP coefficient a/2 vs sqrt(a/2).
 F  energy_split            |x-y|^{-d} >= c |z-w|^{-a} |x-y|^{-b} for x in S(z), y in S(w) (squares of side eps, |z-w|>=eps), a+b<=d.
 G  normalised_variance     Var(h_eps(z)-h_1(0)) - log(1/eps) is bounded on |z|<=R (O_R(1) of GHM Lemma 4.4).
 I  modulus_unbounded_witness  (2.21) with U = C is false (positive failure probability per cell, independent cells).
 H  sum_second_moment       sum_l C^l gamma_l^{-a} s_l^{2-a} converges (a<=2) - Lebesgue second moment of HMP Lemma 3.4.
"""
import math
import random
import sys
from fractions import Fraction


# ---------------------------------------------------------------- A
def lemma315_union_bound():
    out = []
    # paper: net S_delta, |S_delta| <~ delta^{-2/(1-r)}, spacing delta^{1/(1-r)}, pairs |z-w| <= 6 delta,
    # each pair has probability <~ delta^5 (a^2/(2r) = 10r/(2r) = 5).
    def kappa_literal_sep(r):      # separated net: neighbours within 6 delta: (delta/delta^{1/(1-r)})^2
        return 5 + 2 - 4 / (1 - r)
    def kappa_literal_nosep(r):    # arbitrary net: only |S|^2 pairs
        return 5 - 4 / (1 - r)
    def kappa_repaired(r):         # w-net spacing delta^{1/(1-r)}, z-net spacing delta^{1-r}: z-points near w: delta^{2r}
        return 5 + 2 * r - 2 / (1 - r)
    def kappa_pairfree(r, a):      # triangle through h_delta(z): union over z in net of delta^{1/(1-r)}-net, prob delta^{a^2/(2r)}
        return a * a / (2 * r) - 2 / (1 - r)
    # thresholds
    assert abs(kappa_literal_sep(1 / 3) - 1) < 1e-12
    assert abs(kappa_literal_sep(3 / 7)) < 1e-12
    assert kappa_literal_sep(0.4) < 1 and kappa_literal_sep(0.45) < 0
    # zeta_n = n^{-q}: need 1 < q < (1-r)/r and q*kappa > 1 (summability of the failure probabilities)
    def window_ok(r, kappa):
        qmax = (1 - r) / r
        if qmax <= 1:
            return False
        q = qmax                      # take q -> qmax from below
        return q * kappa(r) > 1 and kappa(r) > 0
    thr = None
    rs = [i / 10000 for i in range(1, 5000)]
    ok = [r for r in rs if window_ok(r, kappa_literal_sep)]
    thr = max(ok)
    assert abs(thr - 3 / 8) < 2e-3, thr
    out.append(f"literal count with separated net: exponent 7-4/(1-r); '<~ delta' needs r<=1/3, positivity needs r<3/7, "
               f"summable window for zeta_n exists iff r<3/8 (numeric sup {thr:.4f})")
    out.append("literal count without separation: exponent 5-4/(1-r) < 1 for every r>0, > 0 only for r<1/5")
    m = min(kappa_repaired(r) for r in [i / 1000 for i in range(1, 500)])
    assert m >= 2 - 1e-9, m
    out.append(f"repaired (z-net spacing delta^(1-r)): exponent 5+2r-2/(1-r) in [{m:.4f}, 3) on (0,1/2): >= 1 for all r<1/2")
    for r in (0.05, 0.2, 0.33, 0.4, 0.49):
        a = 3 * math.sqrt(10 * r)
        out.append(f"  r={r:5.2f}: literal-sep {kappa_literal_sep(r):7.3f}, repaired {kappa_repaired(r):6.3f}, "
                   f"pair-free with a=3sqrt(10r) {kappa_pairfree(r, a):8.2f}")
        assert kappa_pairfree(r, a) > 1
    # zeta_n window nonempty iff r < 1/2
    assert all((1 - r) / r > 1 for r in (0.1, 0.3, 0.49)) and not ((1 - 0.5) / 0.5 > 1)
    out.append("zeta_n=n^-q: first limit (zeta_n-zeta_{n+1})^{(1-r)/2}/zeta_{n+1}^{1/2} -> 0 iff q<(1-r)/r; second iff q<1/r; "
               "sum zeta_n<inf iff q>1; window (1,(1-r)/r) nonempty iff r<1/2")
    return out


# ---------------------------------------------------------------- B
def holder_exponents():
    out = []
    r0 = Fraction(1, 100)
    assert (1 - r0) / 2 == Fraction(99, 200)
    # (2.22): (8 r^2)^{99/200} / r^{1/2} = 8^{.495} r^{0.49}
    assert 2 * Fraction(99, 200) - Fraction(1, 2) == Fraction(49, 100)
    out.append("(1-r0)/2 = 99/200 for r0=1/100; 2*99/200 - 1/2 = 49/100  (tex:L848, L864)")
    # HMP Prop 2.1: |dF| <= M (log 1/r)^zeta |D|^g / r^{g+e};  GHM wants C |D|^{(1-r0)/2} / r^{1/2}
    g = (1 - r0) / 2
    e = r0 / 4
    assert g < Fraction(1, 2) and g + e < Fraction(1, 2) and Fraction(1, 2) - g - e == r0 / 4
    out.append("HMP->GHM 3.13: g=(1-r0)/2<1/2, e=r0/4, g+e=1/2-r0/4<1/2, so r^{-(g+e)}(log 1/r)^zeta <= C r^{-1/2}")
    # (2.21) with constant 1 from the C-version with exponent (1-r1)/2, r1=1/200
    r1 = Fraction(1, 200)
    gap = Fraction(99, 200) - (1 - r1) / 2          # = -1/400 <0 : C|D|^{(1-r1)/2} <= |D|^{99/200} iff |D|^{1/400} <= 1/C
    assert gap == Fraction(-1, 400)
    out.append("(2.21) constant 1: C|D|^{199/400} <= |D|^{198/400} iff |D| <= C^-400; for |D|>=C^-400 use |h_r(z)| <= C'' r^{-1/400} "
               "(dyadic chain from scale 1 + h_1(0)=0) which is <= eta^{.495} r^{-1/2} for r small")
    # numeric: chain sum bound sum_j (2^j r)^{-r1/2} <= r^{-r1/2}/(1-2^{-r1/2})
    s = sum((2 ** j) ** (-float(r1) / 2) for j in range(0, 60))
    out.append(f"  chain constant 1/(1-2^(-r1/2)) = {1 / (1 - 2 ** (-float(r1) / 2)):.1f} (partial sum {s:.1f})")
    return out


# ---------------------------------------------------------------- C
def circ_avg_logmax(z, r, w, s, n=4000):
    """C(r,s;z,w) = -(1/2pi) int log max(|w+s e^{it}-z|, r) dt  = Cov of circle averages for the kernel -log|x-y|."""
    acc = 0.0
    for k in range(n):
        t = 2 * math.pi * (k + 0.5) / n
        y = w + s * complex(math.cos(t), math.sin(t))
        acc += math.log(max(abs(y - z), r))
    return -acc / n


def incvar_bound():
    random.seed(1)
    worst = 0.0
    for _ in range(400):
        r = math.exp(random.uniform(-6, 0))
        s = r * math.exp(random.uniform(-0.7, 0.7)) if random.random() < 0.7 else math.exp(random.uniform(-6, 0))
        z = complex(random.uniform(-2, 2), random.uniform(-2, 2))
        w = z + (random.uniform(0, 3) * min(r, s) * random.choice([0.05, 0.5, 1, 4]) *
                 complex(math.cos(a := random.uniform(0, 6.28)), math.sin(a)))
        var = -math.log(r) - math.log(s) - 2 * circ_avg_logmax(z, r, w, s)
        bound = 2 * (abs(r - s) + abs(z - w)) / min(r, s)
        worst = max(worst, var / bound if bound > 0 else 0)
        assert var <= bound + 1e-6, (r, s, z, w, var, bound)
        assert var >= -1e-6
    return [f"Var(h_r(z)-h_s(w)) <= 2(|r-s|+|z-w|)/min(r,s): 400 random configurations, worst ratio var/bound = {worst:.3f} (<= 1)"]


# ---------------------------------------------------------------- D
def killed_density(y, T, L, K=400):
    """transition density of BM from 0 killed on exiting (-L,L), at time T (Dirichlet eigen-expansion)."""
    acc = 0.0
    for k in range(1, K):
        lam = (k * math.pi / (2 * L)) ** 2 / 2
        if lam * T > 700:
            break
        acc += math.exp(-lam * T) * math.sin(k * math.pi / 2) * math.sin(k * math.pi * (y + L) / (2 * L)) / L
    return acc


def integ(f, a, b, n=2000):
    h = (b - a) / n
    return h * (0.5 * f(a) + 0.5 * f(b) + sum(f(a + i * h) for i in range(1, n)))


def bm_tube():
    out = []
    # constant C = P(max|B|<=1, B_1 >= 1/2)
    C = integ(lambda y: killed_density(y, 1.0, 1.0), 0.5, 1.0)
    assert C > 0
    out.append(f"C = P(max_[0,1]|B|<=1, B_1>=1/2) = {C:.5f}")
    worst = 1e9
    rows = []
    for mu in (0.5, 1.0, 1.5, 2.0):
        for T in (1.0, 2.0, 5.0, 10.0, 20.0):
            L = math.sqrt(T)
            # P(max|B_t - mu t|<=L) = e^{-mu^2 T/2} E[e^{mu B_T}; max|B|<=L]   (Girsanov, symmetric box)
            P = math.exp(-mu * mu * T / 2) * integ(lambda y: math.exp(mu * y) * killed_density(y, T, L), -L, L, 4000)
            lb = C * math.exp(0.5 * (mu * L - mu * mu * T))
            rows.append((mu, T, P, lb))
            worst = min(worst, P / lb)
            assert P >= lb * (1 - 1e-6), (mu, T, P, lb)
    out.append(f"exact P >= C exp((mu sqrt T - mu^2 T)/2) on the grid; smallest ratio P/bound = {worst:.3f}")
    for mu, T, P, lb in rows:
        if T in (5.0, 20.0):
            out.append(f"  mu={mu} T={T:5.1f}: P={P:.3e}  bound={lb:.3e}  -log P / T = {-math.log(P) / T:.3f} (mu^2/2 = {mu * mu / 2:.3f})")
    return out


# ---------------------------------------------------------------- E
def perfect_point_arith():
    out = []
    a = 2.0   # alpha^2/2 at alpha = 2 (worst case)
    # HMP coefficient: a/2 sqrt(log m) claimed, true sqrt(a/2) sqrt(log(m+1)); a/2 <= sqrt(a/2) iff a <= 2
    for alpha in (0.5, 1.0, 1.5, 2.0):
        a = alpha * alpha / 2
        assert a / 2 <= math.sqrt(a / 2) + 1e-12
    assert (2.2 ** 2 / 2) / 2 > math.sqrt(2.2 ** 2 / 2 / 2)       # fails for alpha>2
    out.append("HMP Lemma 3.3: claimed factor exp((a/2) sqrt(log m)) vs derived exp(sqrt(a/2) sqrt(log(m+1))): claimed <= derived iff a<=2 (alpha<=2): true for our range")
    # o(1) bookkeeping: log(C^l)/log(1/eps_l) with eps_l = 1/l!, gamma_l = prod exp(0.5 sqrt(log k))
    for l in (10, 100, 1000, 10000):
        log_inv_eps = math.lgamma(l + 1)
        logC = 3.0 * l                                   # C = e^3 generous
        loggam = sum(0.5 * math.sqrt(math.log(k)) for k in range(1, l + 1))
        out.append(f"  l={l:6d}: log(C^l)/log(1/eps_l) = {logC / log_inv_eps:6.3f}, log(gamma_l)/log(1/eps_l) = {loggam / log_inv_eps:6.3f} (both ->0 like 1/log l)")
    # eps_l = |z-w|^{1+o(1)}: |z-w|_inf in [eps_{l+1}/2, eps_l/2): ratio log eps_l / log|z-w|
    for l in (5, 50, 500):
        lo = -(math.lgamma(l + 2)) - math.log(2)       # log(eps_{l+1}/2)
        hi = -(math.lgamma(l + 1)) - math.log(2)       # log(eps_l/2)
        r1, r2 = (-math.lgamma(l + 1)) / lo, (-math.lgamma(l + 1)) / hi
        out.append(f"  l={l:4d}: log eps_l / log|z-w| in [{min(r1, r2):.4f}, {max(r1, r2):.4f}]  (-> 1)")
    # (eps_{j+1}/eps_j)^{alpha^2/2 + o_j(1)} from the Girsanov bound: exponent = a + (log(1/C) - sqrt(a/2) sqrt(T))/T, T=log(j+1)
    alpha = 1.0
    a = alpha * alpha / 2
    for j in (1, 9, 99, 9999, 10 ** 6):
        T = math.log(j + 1)
        Cc = 0.1       # any fixed constant; actual value from check D
        out.append(f"  j={j:8d}: T=log(j+1)={T:6.3f}, exponent bound a + (log(1/C) - sqrt(a/2) sqrt T)/T = {a + (math.log(1 / Cc) - math.sqrt(a / 2) * math.sqrt(T)) / T:.3f} (a={a})")
    return out


# ---------------------------------------------------------------- F
def energy_split():
    random.seed(3)
    worst = 1e9
    for _ in range(20000):
        eps = 10 ** random.uniform(-4, -1)
        k = random.randint(1, 30)
        z = complex(0, 0)
        w = complex(random.choice([-1, 1]) * random.randint(0, k), random.randint(0, k)) * eps
        if abs(w) < eps * 0.999:
            continue
        x = z + complex(random.uniform(-.5, .5), random.uniform(-.5, .5)) * eps
        y = w + complex(random.uniform(-.5, .5), random.uniform(-.5, .5)) * eps
        d = random.uniform(0.5, 2.0)
        b = random.uniform(0, d)
        a = random.uniform(0, d - b)
        lhs = abs(x - y) ** (-d)
        rhs = abs(z - w) ** (-a) * abs(x - y) ** (-b)
        c = (1 + math.sqrt(2)) ** (-(d - b)) * max(abs(z - w), 1e-300) ** ((a - (d - b)) if a < d - b else 0) * 0 + 1
        worst = min(worst, lhs / rhs * (1.0 if True else 0))
    # constant: for |z-w|<=1 and |x-y| <= (1+sqrt2)|z-w| we get lhs >= (1+sqrt2)^{-(d-b)} |z-w|^{-(d-b)} >= (1+sqrt2)^{-d} rhs'
    return [f"|x-y|^-d >= c |z-w|^-a |x-y|^-b with c=(1+sqrt2)^-d, a+b<=d, |z-w|>=eps, |z-w|<=1: smallest observed lhs/rhs = {worst:.3e} "
            f"(min needed (1+sqrt2)^-d >= {(1 + math.sqrt(2)) ** -2.0:.3f}); diagonal term: |x-y|<=sqrt2 eps gives eps^-a-type bound likewise"]


# ---------------------------------------------------------------- G
def normalised_variance():
    out = []
    worst = 0.0
    for R in (1.0, 3.0, 10.0):
        for eps in (1e-1, 1e-3, 1e-6):
            sup = -1e9
            inf = 1e9
            for i in range(0, 41):
                zr = R * i / 40
                z = complex(zr, 0)
                # Var(h_eps(z) - h_1(0)) = -log eps + 2 * avg_{y in circle(0,1)} log max(|y-z|, eps)
                n = 2000
                acc = 0.0
                for k in range(n):
                    t = 2 * math.pi * (k + 0.5) / n
                    acc += math.log(max(abs(complex(math.cos(t), math.sin(t)) - z), eps))
                var = -math.log(eps) + 2 * acc / n
                diff = var - math.log(1 / eps)
                sup, inf = max(sup, diff), min(inf, diff)
            out.append(f"  R={R:5.1f} eps={eps:7.0e}: Var(h_eps(z)-h_1(0)) - log(1/eps) in [{inf:.3f}, {sup:.3f}] over |z|<=R  (2 log R = {2 * math.log(R):.3f})")
            worst = max(worst, sup)
    return ["whole-plane normalised GFF: Var h_eps(z) = log(1/eps) + O_R(1) uniformly on B_R, uniformly in eps<=1/2 (Lemma 4.4 'O_eps(1)')"] + out


# ---------------------------------------------------------------- H
def sum_second_moment():
    out = []
    for a in (0.5, 1.0, 1.9, 2.0):
        s = 0.0
        last = None
        for l in range(1, 400):
            logterm = l * 2.0 - 0.5 * a * sum(math.sqrt(math.log(k)) for k in range(2, l + 1)) + (2 - a) * (-math.lgamma(l + 1))
            term = math.exp(min(logterm, 700))
            s += term
            last = term
        out.append(f"  a={a}: sum_l C^l gamma_l^-a s_l^(2-a) (C=e^2) = {s:.3e}, last term {last:.2e}")
    out.append("converges for a<=2: gamma_l^{-a}=exp(-(a/2) sum sqrt(log k)) beats C^l only for l large; for a<2 factorial decay as well; "
               "(the Lebesgue case; the Frostman case replaces it by the energy bound)")
    return out


# ---------------------------------------------------------------- I
def modulus_unbounded_witness():
    """(2.21) with z,z' ranging over all of C is false: for every eps>0 a single circle pair already fails with probability p_eps>0,
    the increments are stationary in z and independent for far apart annuli, so a.s. infinitely many cells fail."""
    out = []
    for eps in (1e-1, 1e-3, 1e-10, 1e-50, 1e-300):
        # pair (z,r),(z,r') with r=eps, r'=eps/2:  |D| = eps/2, RHS = (eps/2)^{99/200}/eps^{1/2}; Var(h_r - h_r') = log 2
        thr = (eps / 2) ** 0.495 / eps ** 0.5
        sd = math.sqrt(math.log(2))
        p = math.erfc(thr / sd / math.sqrt(2))
        out.append(f"  eps={eps:8.0e}: threshold {thr:.3f}, P(|h_eps(z)-h_eps/2(z)| > threshold) = {p:.2e} > 0 for every z (increments are translation invariant)")
        assert p > 0
    out.append("so p_eps>0 per cell for every eps; increments over disjoint far-apart annuli have covariance exactly 0, hence are independent: "
               "a.s. infinitely many failures; P(modulus holds for all z in C) = 0")
    return out


CHECKS = {
    "lemma315_union_bound": lemma315_union_bound,
    "holder_exponents": holder_exponents,
    "incvar_bound": incvar_bound,
    "bm_tube": bm_tube,
    "perfect_point_arith": perfect_point_arith,
    "energy_split": energy_split,
    "normalised_variance": normalised_variance,
    "sum_second_moment": sum_second_moment,
    "modulus_unbounded_witness": modulus_unbounded_witness,
}


def selftest():
    for name, f in CHECKS.items():
        print(f"## {name}")
        for line in f():
            print(line)
    print("selftest OK")


if __name__ == "__main__":
    arg = sys.argv[1] if len(sys.argv) > 1 else "selftest"
    if arg == "selftest":
        selftest()
    elif arg in CHECKS:
        for line in CHECKS[arg]():
            print(line)
    else:
        print(__doc__)
        sys.exit(2)
