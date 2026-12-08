#!/usr/bin/env python3
"""S2 source audit: numerical checks for sections 3 and 4 of Gwynne-Pfeffer (arXiv:1905.11790):
Lemma 3.1, the proof of the lower bound of Thm 1.4, Lemmas 4.1-4.3 and the proofs of (1.14), (1.15).

Standard library only.  Run:  python3 -I tools/ref/s2_closed_forms.py selftest
Individual checks:  python3 -I tools/ref/s2_closed_forms.py <name>   (see CHECKS below)

d_gamma is a FREE parameter d in (d_plus(gamma), D_MAX), d_plus = larger root of
2 d^2 - (4+g^2) d + g^2 = 0 (this is `GMXiQBound`, xi Q - 1 - xi^2/2 < 0); nothing else about d_gamma is
used.  Dimensions are treated as real parameters.
"""
import math
import random
import sys

D_MAX = 25.0


def Q(g):
    return 2.0 / g + g / 2.0


def d_plus(g):
    return ((4 + g * g) + math.sqrt(16 + g ** 4)) / 4.0


def grid(n_g=19, n_d=12):
    out = []
    for i in range(1, n_g + 1):
        g = 2.0 * i / (n_g + 1)
        lo = d_plus(g) + 1e-6
        for j in range(n_d):
            d = lo + (D_MAX - lo) * (j / (n_d - 1)) ** 2
            out.append((g, d, g / d))
    return out


def ok(cond, msg):
    if not cond:
        raise AssertionError(msg)


# ---------------------------------------------------------------------------------------------
# (A) Thm 1.4: the function F(s) = xi Q s - xi^2 s^2 / 2 and the range of l in the lower bound proof
# ---------------------------------------------------------------------------------------------
def check_thm14_range():
    n = 0
    for g, d, xi in grid():
        q = Q(g)
        F = lambda s: xi * q * s - xi * xi * s * s / 2
        # F(d) = 2 = F(4d/g^2): the two roots of F(s) = 2
        ok(abs(F(d) - 2) < 1e-9, ("F(d)", g, d))
        ok(abs(F(4 * d / g ** 2) - 2) < 1e-8, ("F(4d/g^2)", g, d))
        # F > 2 strictly between, F <= 2 on [0,d]
        for k in range(1, 50):
            s = d * k / 50
            ok(F(s) < 2 + 1e-12, ("F<=2 on [0,d]", g, d, s))
            s2 = d + (4 * d / g ** 2 - d) * k / 50
            ok(F(s2) > 2 - 1e-12, ("F>2 on (d,4d/g^2)", g, d, s2))
        # the maximiser Q/xi lies strictly between d and 4d/g^2
        ok(d < q / xi < 4 * d / g ** 2, ("max location", g, d))
        # alpha*(x)/xi inverts F on [0, Q/xi]; (laststep) gives s >= alpha*/xi.  F(s) >= x holds only
        # while s <= (2Q - alpha*)/xi (reflection of alpha*/xi about Q/xi).
        for x in [0.1, 0.7, 1.3, 1.9, 2.0]:
            a = q - math.sqrt(q * q - 2 * x)
            ok(abs(F(a / xi) - x) < 1e-9, ("alpha* inverse", g, d, x))
            refl = (2 * q - a) / xi
            ok(abs(F(refl) - x) < 1e-8, ("reflection", g, d, x))
            ok(refl > d - 1e-9, ("reflection >= d", g, d, x))  # so s <= d keeps F(s) >= x
            # witness that an a-priori bound on s is needed in the 'upper bound' half of Thm 1.4
            ok(F(refl * 1.01) < x, ("F decreases past reflection", g, d, x))
        n += 1
    return n


# ---------------------------------------------------------------------------------------------
# (B) Lemma 3.1: the Holder step (q -> 1 slowly)
# ---------------------------------------------------------------------------------------------
def holder_log_bound(g, d, p, q, V, L):
    """log of the bound  exp(xi^2 p^2 q V/(2(q-1))) * r^{xi Q p - xi^2 p^2 q/2}, r = e^{-L}, divided by L.
    V = sup variance of h_1(z).  Correct Holder constant has p^2 (the TeX display omits p)."""
    xi = g / d
    const = xi * xi * p * p * q * V / (2 * (q - 1))
    expo = xi * Q(g) * p - xi * xi * p * p * q / 2
    return (const - expo * L) / L  # = log(bound)/L ; want -> -(xi Q p - xi^2 p^2/2)


def check_lemma31():
    cnt = 0
    for g, d, xi in grid(9, 5):
        q0 = Q(g)
        pmax = 4 * d / g ** 2
        for frac in [0.1, 0.5, 0.9, 0.999]:
            p = pmax * frac
            target = xi * q0 * p - xi * xi * p * p / 2
            prev = None
            for L in [1e2, 1e4, 1e6, 1e8, 1e12]:
                q_cap = pmax / p  # need q p < 4d/g^2
                q = min(1 + 1.0 / math.sqrt(L), 1 + (q_cap - 1) / 2)  # slow rate, capped
                ok(q < q_cap, ("q below cap", g, d, frac, L))
                val = holder_log_bound(g, d, p, q, 3.0, L)
                err = abs(val + target)
                if prev is not None:
                    ok(err <= prev + 1e-12, ("error decreasing", g, d, frac, L))
                prev = err
            ok(prev < 1e-3 * max(1, target) + 1e-3, ("converges to -target", g, d, frac, prev))
            cnt += 1
        # exponent of Prop 3.9 vs paper (diam-moment-scaled): (c_{2r}/c_1)^p (2r)^{-xi^2 p^2/2}
        p = 1.0
        # r^{xi Q p} * r^{-xi^2 p^2/2} = r^{F(p)} for r->0 up to constants (2^..): fine
    # constant blow-up as q->1 with fixed r (why q must go to 1 slowly): at q = 1+1e-3, V=3
    xi = 0.3
    ok(holder_log_bound(1.0, 3.0, 1.0, 1.001, 3.0, 10.0) > 0, "fixed q near 1 gives a useless bound at moderate r")
    return cnt


# ---------------------------------------------------------------------------------------------
# (C) Lemma 4.1 and the proof of (1.14)
# ---------------------------------------------------------------------------------------------
def e41(g, d, s):
    """2 - (xi Q - s)^2/(2 xi^2): exponent of the square count in Lemma 4.1 (without +zeta)"""
    xi = g / d
    return 2 - (xi * Q(g) - s) ** 2 / (2 * xi * xi)


def check_lemma41():
    cnt = 0
    for g, d, xi in grid():
        q = Q(g)
        s0 = xi * (q - 2)
        ok(s0 > 0, "xi(Q-2) > 0")
        ok(abs(e41(g, d, s0)) < 1e-9, ("e(xi(Q-2)) = 0", g, d))
        ok(abs(e41(g, d, xi * q) - 2) < 1e-12, "e(xi Q) = 2")
        for k in range(1, 100):
            s = xi * q * k / 100
            neg = e41(g, d, s) < 0
            ok(neg == (s < s0 - 1e-12) or abs(s - s0) < 1e-9, ("negativity iff s < xi(Q-2)", g, d, s))
        cnt += 1
    return cnt


def partition(g, d, zeta):
    xi = g / d
    q = Q(g)
    s0 = xi * (q - 2) - zeta
    ok(s0 > 0, "zeta too large: s_0 <= 0 (Lemma 4.1 needs s > 0)")
    K = math.ceil((xi * q - s0) / zeta)
    return [s0 + (xi * q - s0) * k / K for k in range(K + 1)]  # s_0..s_K, max step <= zeta


def check_14_chain():
    """x < 2 - g^2/2 => a := sqrt(4-2x) in (g, 2], x/(Q-a) < a (equiv. l xi < a, i.e. s_{k(x)} < s*),
    equality exactly at the threshold; then the discrete k(x), exponents, and the corrected worst case."""
    cnt = 0
    for g, d, xi in grid(15, 6):
        q = Q(g)
        thr = 2 - g * g / 2
        for frac in [0.02, 0.2, 0.5, 0.8, 0.95, 0.999]:
            x = thr * frac
            a = math.sqrt(4 - 2 * x)
            ok(g < a <= 2, ("a range", g, x))
            ok(x / (q - a) < a, ("l xi < a at ell = bound", g, d, x))
            # the quadratic identity  x/(Q-a) < a  <=>  a^2 - 2Qa + 4 < 0
            ok((a * a - 2 * q * a + 4 < 0), ("quadratic", g, x))
            bound = x / (xi * (q - a))
            for eta in [1e-3, 1e-2]:
                ell = bound * (1 + eta)
                if ell * xi >= a:  # eta too big for x close to threshold
                    continue
                sstar = xi * (q - ell * xi)
                for zeta in [0.02, 0.005]:
                    if xi * (q - 2) - zeta <= 0:
                        continue
                    if xi * (q - math.sqrt(4 - 2 * x + 2 * zeta)) + zeta >= xi * q - 1e-12 or \
                            xi * (q - math.sqrt(4 - 2 * x + 2 * zeta)) - xi * (q - 2) <= zeta:
                        continue  # zeta not small enough for x (paper: 'zeta sufficiently small, depending on x')
                    s = partition(g, d, zeta)
                    K = len(s) - 1
                    e = [2 - (xi * q - sk) ** 2 / (2 * xi * xi) + zeta for sk in s]
                    # k(x) = smallest k in [0,K] with e_k > x
                    kx = next(k for k in range(K + 1) if e[k] > x)
                    ok(kx >= 1, ("k(x) >= 1", g, d, x, zeta))
                    ok(kx < K, ("k(x) < K", g, d, x, zeta))
                    ok(s[kx] < xi * q, "s_k(x) < xi Q")
                    sig = xi * (q - math.sqrt(4 - 2 * x + 2 * zeta))
                    ok(sig < s[kx] <= sig + zeta + 1e-12, ("s_k(x) = sigma + O(zeta)", g, d, x, zeta))
                    if s[kx] < sstar:  # needs zeta small relative to the margin
                        f = lambda t: 2 - (xi * q - t) ** 2 / (2 * xi * xi) - ell * t
                        for k in range(1, kx):
                            ok(f(s[k]) < f(s[k + 1]) + 1e-12, ("f increasing below s*", k))
                    # Lipschitz bound for e: e_{k(x)} <= x + (Q/xi) zeta
                    ok(e[kx] <= x + (q / xi) * zeta + 1e-9, ("e_{k(x)} <= x + L zeta", g, d, x, zeta))
                    # final exponent negative
                    ok(x - ell * xi * (q - a) < 0, ("final exponent < 0", g, d, x))
                    cnt += 1
        # at and above the threshold the inequality fails: l xi >= a for l >= x/(xi (Q-a))
        a = g
        x = thr
        ok(abs(x / (q - a) - a) < 1e-9, ("equality at threshold", g, d))
        ok(abs(x / (xi * (q - a)) - d) < 1e-8 * d, ("g(thr) = d", g, d))
        for x in [thr + 0.01 * (2 - thr), thr + 0.5 * (2 - thr)]:
            a = math.sqrt(4 - 2 * x)
            ok(x / (q - a) > a, ("fails above threshold", g, d, x))
    return cnt


def worst_case_rate(g, d, ell, x, s, zeta, n, counts_mode):
    """Exponent rate (log2(sum)/n) of the adversary's best sum_{S in top floor(2^{xn}) squares} diam^ell,
    given only the constraints of (eqn-use-eucl-square-count):
       #D_{n,k} <= 2^{e_k n} (k=1..K), D_{n,K+1} arbitrary (<= 4^n), total = 4^n squares.
    A square of class k has diameter <= 2^{-s_{k-1} n} (k<=K) or < 2^{-s_K n} (class K+1).
    counts_mode = 'greedy' : fill classes in decreasing diameter, capacity 2^{e_k n}, total M = 2^{xn}.
    Returns (rate_greedy, rate_paper_RHS) where paper's RHS = sum_{k<=k(x)} 2^{-ell s_{k-1} n} 2^{e_k n}
    evaluated at the counts allowed (all classes full)."""
    xi = g / d
    q = Q(g)
    K = len(s) - 1
    e = [None] + [2 - (xi * q - s[k]) ** 2 / (2 * xi * xi) + zeta for k in range(1, K + 1)]
    M = 2.0 ** (x * n)
    remaining = M
    total = 0.0
    kx = next(k for k in range(1, K + 1) if e[k] > x)
    rhs_paper = 0.0
    for k in range(1, K + 2):
        cap = 2.0 ** (e[k] * n) if k <= K else 4.0 ** n
        w = 2.0 ** (-ell * (s[k - 1] if k <= K else s[K]) * n)
        take = min(cap, remaining)
        if counts_mode == "skip_low":  # adversary leaves classes <= k(x) empty (allowed by the event)
            take = 0.0 if k <= kx else min(cap, remaining)
        total += take * w
        remaining -= take
        if k <= kx:
            rhs_paper += cap * w
    return math.log2(total) / n if total > 0 else float("-inf"), (
        math.log2(rhs_paper) / n if rhs_paper > 0 else float("-inf"))


def check_wc_lower_sum():
    """(F1) the display (eqn-wc-lower-sum) is false: the classes k > k(x) can be among the top 2^{xn}
    squares.  Witness: all classes <= k(x) empty.  Also checks that the corrected bound
        sum_{k<k(x)} 2^{(e_k - l s_{k-1}) n} + 2^{(x - l s_{k(x)-1}) n}
    is valid and has rate <= x - l s_{k(x)} + (l+1)zeta, which is negative."""
    g, d = 1.2, 5.0
    xi = g / d
    q = Q(g)
    x = 0.9
    a = math.sqrt(4 - 2 * x)
    ell = x / (xi * (q - a)) * 1.05
    zeta = 0.0005
    s = partition(g, d, zeta)
    K = len(s) - 1
    e = [None] + [2 - (xi * q - s[k]) ** 2 / (2 * xi * xi) + zeta for k in range(1, K + 1)]
    kx = next(k for k in range(1, K + 1) if e[k] > x)
    n = 300
    rate_skip, rhs = worst_case_rate(g, d, ell, x, s, zeta, n, "skip_low")
    # paper's RHS for the adversary configuration with classes <= k(x) EMPTY is 0 (no squares there)
    paper_rhs_empty = 0.0
    lhs_rate = rate_skip
    ok(lhs_rate > -1e9 and paper_rhs_empty == 0.0, "witness: LHS > 0 = RHS")
    rate_greedy, _ = worst_case_rate(g, d, ell, x, s, zeta, n, "greedy")
    corrected = max(max(e[k] - ell * s[k - 1] for k in range(1, kx)), x - ell * s[kx - 1])
    ok(rate_greedy <= corrected + math.log2(K + 2) / n + 1e-9, ("corrected bound valid", rate_greedy, corrected))
    target = x - ell * s[kx]
    ok(corrected <= target + ell * zeta + 1e-9, ("corrected <= x - l s_k(x) + l zeta", corrected, target))
    ok(corrected < 0, ("corrected rate negative", corrected))
    print("  (1.14) F-witness: gamma=%.2f d=%.1f x=%.2f l=%.4f zeta=%.4f K=%d k(x)=%d" % (g, d, x, ell, zeta, K, kx))
    print("    adversary with classes <= k(x) empty: LHS rate = %.5f (> -inf), paper RHS = 0" % lhs_rate)
    print("    greedy worst-case rate = %.5f, corrected bound = %.5f, paper's target x - l s_k(x) = %.5f" %
          (rate_greedy, corrected, target))
    return 1


# ---------------------------------------------------------------------------------------------
# (D) Lemma 4.3 and the proof of (1.15)
# ---------------------------------------------------------------------------------------------
def phi_exp(g, d, t):
    xi = g / d
    return 2 * t - (1 - t * xi * Q(g)) ** 2 / (2 * xi * xi * t)


def check_lemma43():
    cnt = 0
    for g, d, xi in grid():
        q = Q(g)
        tmax = 1 / (xi * q)
        t_thr = 1 / (xi * (q + 2))
        ok(0 < t_thr < tmax, "t_thr < 1/(xi Q)")
        ok(abs(phi_exp(g, d, t_thr)) < 1e-9, ("phi(1/(xi(Q+2))) = 0", g, d))
        for k in range(1, 60):
            t = tmax * k / 60
            ok((phi_exp(g, d, t) < 0) == (t < t_thr - 1e-12) or abs(t - t_thr) < 1e-9, ("sign", g, d, t))
        # s = 1/t, eps = 2^{-tm}: t (1/t - xi Q)^2/(2 xi^2) = (1 - t xi Q)^2/(2 xi^2 t)
        for t in [0.3 * tmax, 0.7 * tmax]:
            lhs = t * (1 / t - xi * q) ** 2 / (2 * xi * xi)
            ok(abs(lhs - (1 - t * xi * q) ** 2 / (2 * xi * xi * t)) < 1e-9, "s=1/t identity")
        # n-uniformity: g(n) = (m - n xi Q)^2/(2 xi^2 n) decreasing, 2n - g(n) increasing on (0, t m]
        m = 1000.0
        t = 0.6 * tmax
        prev_g, prev_h = None, None
        for k in range(1, 201):
            n = t * m * k / 200
            gn = (m - n * xi * q) ** 2 / (2 * xi * xi * n)
            hn = 2 * n - gn
            if prev_g is not None:
                ok(gn < prev_g and hn > prev_h, ("monotone in n", g, d, n))
            prev_g, prev_h = gn, hn
        ok(abs(prev_h - m * phi_exp(g, d, t) * 1.0) < 1e-6 * m or abs(prev_h / m - phi_exp(g, d, t)) < 1e-9,
           ("end value = m phi(t)", prev_h / m, phi_exp(g, d, t)))
        # why 'easily seen' needs the exact s' = m/n: the fixed-s bound P <= 2^{-n c}, c=(1/t-xi Q)^2/(2xi^2),
        # has Sigma_n 4^n 2^{-n c} dominated by n = 0 when c >= 2, i.e. exactly t <= 1/(xi (Q+2)).
        for t in [0.5 * t_thr, 0.9 * t_thr, 1.1 * t_thr, 0.9 * tmax]:
            c = (1 / t - xi * q) ** 2 / (2 * xi * xi)
            ok((c >= 2) == (t <= t_thr + 1e-12), ("c>=2 iff t <= t_thr", g, d, t))
        cnt += 1
    return cnt


def check_15_chain():
    cnt = 0
    for g, d, xi in grid(15, 6):
        q = Q(g)
        tmax = 1 / (xi * q)
        for x in [0.1, 0.9, 1.7, 1.99]:
            # phi_x(t) = 2t - (1-t xi Q)^2/(2 xi^2 t) - x t is increasing on (0,1/(xi Q)); phi' = 2-x-Q^2/2+1/(2 xi^2 t^2)
            for k in range(1, 100):
                t = tmax * k / 100
                dphi = 2 - x - q * q / 2 + 1 / (2 * xi * xi * t * t)
                num = (phi_exp(g, d, t * (1 + 1e-6)) - x * t * (1 + 1e-6) - (phi_exp(g, d, t) - x * t)) / (t * 1e-6)
                ok(abs(num - dphi) < 1e-3 * max(1, abs(dphi)), ("derivative formula", g, d, t, num, dphi))
                ok(dphi > 2 - x - 1e-12, ("phi' > 2 - x > 0", g, d, x, t))
        # t(l) = 1/(xi (Q - l xi + sqrt(4 - 2 l xi Q + l^2 xi^2))) solves 2t - (1 - t xi Q)^2/(2 xi^2 t) = l
        for frac in [0.05, 0.3, 0.6, 0.9, 0.999]:
            ell = frac * 2 / (xi * q)
            rad = 4 - 2 * ell * xi * q + (ell * xi) ** 2
            ok(rad > 0, "radicand")
            t = 1 / (xi * (q - ell * xi + math.sqrt(rad)))
            ok(abs(phi_exp(g, d, t) - ell) < 1e-9, ("t(l) solves", g, d, ell))
            ok(1 / (xi * (q + 2)) < t < tmax, ("t_0 < t(l) < 1/(xi Q)", g, d, ell))
            # x > l/t(l) = h(l) makes the final exponent l - x t negative; and h(l) < 2 for l < 2/(xi Q)
            hl = ell / t
            ok(hl < 2 + 1e-9, ("h(l) < 2", g, d, ell))
            ok(abs(hl - ell * xi * (q - ell * xi + math.sqrt(rad))) < 1e-9, "h formula")
        cnt += 1
    # F-witness for '#(S cap R_m) <= 2^{l m + 1}': needs l <= 1.  With l > 1: A's of diameter exactly
    # 2^{-(m+1)} contribute 2^{-l(m+1)} each, so the count is only <= 2^{l(m+1)} = 2^{lm + l}.
    for ell in [0.5, 1.0, 1.5, 2.4]:
        m = 20
        contrib = 2.0 ** (-ell * (m + 1))
        paper = 2.0 ** (-ell * m - 1)
        if ell <= 1:
            ok(contrib >= paper - 1e-18, "paper bound ok for l <= 1")
        else:
            ok(contrib < paper, ("paper's 2^{-lm-1} lower bound for the contribution fails for l > 1", ell))
    # 2/(xi Q) = 4d/(4+g^2) > 1 as soon as d > 1 + g^2/4: always here (d>2)
    for g, d, xi in grid():
        ok(2 / (xi * Q(g)) > 1, ("range of l reaches beyond 1", g, d))
    return cnt


# ---------------------------------------------------------------------------------------------
# (E) the random tiling R_m: 1-d analogue shows 'R_m is a tiling' (disjoint interiors) is not implied
# ---------------------------------------------------------------------------------------------
def tiling_1d(rho, lev, theta):
    """1-d analogue.  Dyadic intervals of [0,1] at levels 0..lev, rho = positive weight on the cells of
    level `lev` (piecewise constant, extended by 1 outside [0,1]).  D(S, boundary of the |S|-neighbourhood)
    = min(cost from S to the left end, cost from S to the right end) of the neighbourhood.
    R_m = {S : f(S) <= theta and f(parent) > theta}.  Returns the set of (level, index) in R_m."""
    N = 2 ** lev

    def cost(a, b):  # integral of rho over [a,b], a<=b, a,b multiples of 1/N possibly outside [0,1]
        total = 0.0
        ia, ib = round(a * N), round(b * N)
        for i in range(ia, ib):
            total += rho[i] / N if 0 <= i < N else 1.0 / N
        return total

    def f(l, i):
        s = 2.0 ** (-l)
        a, b = i * s, (i + 1) * s
        return min(cost(a - s, a), cost(b, b + s))

    R = []
    for l in range(0, lev + 1):
        for i in range(2 ** l):
            if l == 0:
                par = 0.0  # parent [0,2] (or [-1,1]) : use the same rule with outside weight 1
                s = 2.0
                par_f = min(cost(-2.0, 0.0), cost(1.0, 3.0)) if False else 10 ** 9
            else:
                par_f = f(l - 1, i // 2)
            if f(l, i) <= theta and par_f > theta:
                R.append((l, i))
    return R


def check_tiling_1d(seed=7, trials=20000, lev=6):
    rnd = random.Random(seed)
    found = None
    for _ in range(trials):
        N = 2 ** lev
        rho = [rnd.choice([0.05, 0.3, 1.0, 4.0, 20.0]) for _ in range(N)]
        theta = rnd.choice([0.05, 0.1, 0.2, 0.4])
        R = tiling_1d(rho, lev, theta)
        for (l1, i1) in R:
            for (l2, i2) in R:
                if l2 > l1 and (i2 >> (l2 - l1)) == i1:  # I2 strictly inside I1
                    found = (rho, theta, (l1, i1), (l2, i2))
                    break
            if found:
                break
        if found:
            break
    ok(found is not None, "no overlap found (search budget)")
    rho, theta, A, B = found
    print("  1-d analogue: R_m contains nested intervals %s (outer) and %s (inner), theta=%.2f" % (A, B, theta))
    print("    rho on level-%d cells: %s" % (lev, ["%.2g" % v for v in rho]))
    return 1


# ---------------------------------------------------------------------------------------------
# (F) geometry facts used in Lemma 4.2 / Lemma 4.3 (squares vs balls)
# ---------------------------------------------------------------------------------------------
def check_geometry():
    rnd = random.Random(3)
    s = 1.0
    # (i) closed square S of side s centred at 0 lies in closedBall(0, 3s/4): half-diagonal s/sqrt2 = 0.7071 s
    ok(s / math.sqrt(2) <= 0.75 * s, "S in closedBall(z, 3s/4)")
    # (ii) every point at Euclidean distance exactly s from S has norm >= 3s/2
    def dist_to_S(x, y):
        a = max(abs(x) - s / 2, 0.0)
        b = max(abs(y) - s / 2, 0.0)
        return math.hypot(a, b)
    worst = 1e9
    for _ in range(200000):
        th = rnd.uniform(0, 2 * math.pi)
        # find r with dist_to_S(r cos, r sin) = s by bisection
        lo, hi = 0.0, 5.0
        for _ in range(60):
            mid = (lo + hi) / 2
            if dist_to_S(mid * math.cos(th), mid * math.sin(th)) < s:
                lo = mid
            else:
                hi = mid
        worst = min(worst, lo)
    ok(worst >= 1.5 * s - 1e-9, ("boundary of B_s(S) outside closedBall(0,1.5 s)", worst))
    # (iii) Lemma 4.2: B_{|S'|}(S') subset B_{4|S|}(S): farthest point of S' from S is at distance sqrt2 |S|
    ok(2 + math.sqrt(2) < 4, "2|S| + sqrt2|S| < 4|S|")
    # (iv) Lemma 4.3: monotone inclusion  n <= tm  =>  2^{-m} <= (2^{-n})^{1/t};  and floor(tm)/t <= m
    for t in [0.13, 0.5, 0.77]:
        for m in range(1, 60):
            ok(math.floor(t * m) / t <= m + 1e-12, "floor(tm)/t <= m")
    return 1


CHECKS = [
    ("thm14_range", check_thm14_range),
    ("lemma31", check_lemma31),
    ("lemma41", check_lemma41),
    ("chain14", check_14_chain),
    ("wc_lower_sum", check_wc_lower_sum),
    ("lemma43", check_lemma43),
    ("chain15", check_15_chain),
    ("tiling_1d", check_tiling_1d),
    ("geometry", check_geometry),
]


def selftest():
    for name, fn in CHECKS:
        r = fn()
        print("%-14s OK (%s)" % (name, r))
    print("selftest OK")


if __name__ == "__main__":
    if len(sys.argv) > 1 and sys.argv[1] == "selftest":
        selftest()
    elif len(sys.argv) > 1:
        for name, fn in CHECKS:
            if name == sys.argv[1]:
                print(fn())
                break
        else:
            print("unknown check; available:", [n for n, _ in CHECKS])
    else:
        print(__doc__)
