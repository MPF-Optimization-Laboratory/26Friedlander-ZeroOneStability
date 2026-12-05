"""Fig 5 (Figure 4.1): the Hamming margin against the theorem's guaranteed scale.

Theorem-facing companion to Theorem 3.1.  For a cost matrix C with a
unique optimal permutation pi*, the Hamming margin is

    m_H(C) = min_{rho != pi*}  <C, P_rho - P_pi*> / k(rho),
    k(rho) = #{i : rho(i) != pi*(i)} >= 2,

the per-unit-Hamming-distance price paid by the cheapest competitor.  On the
event M_t of Theorem 3.1 every competitor pays at least sigma t k/2, so
M_t is exactly {m_H >= sigma t / 2}; at t = n^{-3/2} and sigma = 1 the
guaranteed scale is m_H >= n^{-3/2}/2.  The paper's l-infinity stability
radius is m_H(C)/2.

(a) Shape: empirical survival functions of the normalized margin
    x = E[Y_n] m_H(C) at n in {4, 16, 64, 200}, where Y_n is the Gaussian
    assignment maximum of fig5_yn.py and E[Y_n] its sample mean over the
    same instances, against the exact two-sided bound of
    (4.4) read at t = 2x/E[Y_n]:
        exp(-x - x^2 (n-1) / (2 E[Y_n]^2))  <=  P[x >= .]  <=  exp(-x).
    The upper envelope e^{-x} is the limit law of Corollary 4.1(ii);
    the lower envelope (dotted, one per n) is the Rayleigh slack, wide at
    n = 4 and invisible by n = 200.  Bands are pointwise 95% percentile
    bootstraps over instances, resampling the normalization E[Y_n] and the
    margins jointly.
(b) Rate: the ratio E[Y_n] / B_n, B_n = sqrt(2(n-1) log n!), with bootstrap
    95% intervals, against its limit 1 (Mordant-Segers, Thm 2.3).  This is
    the finite-n slack of the maximal inequality, the only loss in the
    theorem's exponent at first order.
(c) Coverage: the empirical frequency of {m_H(C) >= n^{-3/2}/2} with 95%
    Wilson intervals, against the exact lower bound
    exp(-(t/2) sqrt(2(n-1) log n!) - t^2 (n-1)/8) at t = n^{-3/2} and its
    linearization 1 - delta(n), delta(n) = sqrt(log n/(2n)) + 1/(8 n^2).
    Both curves are guaranteed lower bounds on the probability, not
    predictions of it.  The exact bound lies within a few points of the
    empirical frequency because both exponents are small at t = n^{-3/2},
    so at small M the point estimate can dip below it inside its own
    confidence interval.

Data: per-instance margins from this script's cache (fig5.npz) and
per-instance maxima from fig5_yn.py (fig5_yn.npz), same seeded instances
(cm.rng_for(5, n, m), first draw).  Replotting never recomputes either.

Exact computation of m_H.  Since <J, P_rho - P_pi*> = 0 for every rho, the
shift C_mu := C + (mu/2)(2 P_pi* - J) obeys

    <C_mu, P_rho - P_pi*> = <C, P_rho - P_pi*> - mu k(rho),

so pi* is optimal for C_mu exactly when mu <= m_H(C); dropping the -(mu/2) J
term shifts every assignment cost of C_mu by the same amount and is therefore
invisible to the argmin, so the implementation uses C_mu = C + mu P_pi*.  The
predicate mu -> "pi* is optimal for C_mu" is monotone and each evaluation is
one Hungarian solve, so bisection on [0, mu_hi] returns m_H, with the
transposition bound mu_hi = min_{i != j} (c_{tau_ij} - c_{pi*}) / 2 (an O(n^2)
scan; transpositions have k = 2, hence mu_hi >= m_H).  The bracket is then
closed by Dinkelbach steps -- the argmin rho at the upper end names the exact
ratio <C, P_rho - P_pi*> / k(rho) -- so the returned value carries no
bisection error.  The routine is verified against brute-force enumeration of
S_n for n = 3..7 on 20 seeded instances each, and the worst relative
disagreement is reported on every run.
"""

from __future__ import annotations

import math
import sys
from itertools import permutations

import numpy as np
from scipy.optimize import linear_sum_assignment
from scipy.special import gammaln

import common as cm
import figutil as fu
import fig5_yn

FIG_ID = 5
SURVIVAL_NS = (4, 16, 64, 200)   # sizes shown in panel (a)
TICK_NS = (4, 8, 16, 32, 64, 128, 200)   # labelled ticks in ratio_panel
BOOT = 400

# Brute-force verification grid (selftest and every compute run).
BRUTE_NS = (3, 4, 5, 6, 7)
BRUTE_M = 20
BRUTE_SEED_BASE = 900_000        # instance offset, disjoint from the figure's

Z95 = 1.959963984540054


# ----------------------------------------------------------------------------
# The Hamming margin
# ----------------------------------------------------------------------------

def _tol_for(C: np.ndarray) -> float:
    """Absolute tolerance on assignment-cost comparisons (n-term sums)."""
    n = C.shape[0]
    return 1e-12 * n * max(1.0, float(np.abs(C).max()))


def transposition_bound(C: np.ndarray, perm: np.ndarray) -> float:
    """mu_hi = min over transpositions of pi* of (c_tau - c_pi*) / 2.

    Transpositions have Hamming distance 2, so this upper-bounds m_H(C).
    """
    n = C.shape[0]
    base = C[np.arange(n), perm]
    W = C[:, perm] - base[:, None]        # W[i, j] = C[i, perm[j]] - C[i, perm[i]]
    T = W + W.T                            # cost change of swapping rows i and j
    np.fill_diagonal(T, np.inf)
    return 0.5 * float(T.min())


def _is_optimal_shifted(C: np.ndarray, perm: np.ndarray, opt: float,
                        mu: float, tol: float) -> bool:
    """Is pi* optimal for C_mu = C + mu P_pi*?  (One Hungarian solve.)"""
    n = C.shape[0]
    rows = np.arange(n)
    C_mu = C.copy()
    C_mu[rows, perm] += mu
    r, c = linear_sum_assignment(C_mu)
    return float(C_mu[r, c].sum()) >= opt + mu * n - tol


def _ratio_step(C: np.ndarray, perm: np.ndarray, opt: float,
                mu: float, tol: float):
    """One parametric solve at C_mu = C + mu P_pi*.

    Returns (True, None) if pi* is optimal for C_mu (equivalently mu <= m_H),
    else (False, r) where r = <C, P_rho - P_pi*> / k(rho) for the argmin rho;
    then m_H <= r < mu.  This is the Dinkelbach step for the ratio minimum.
    """
    n = C.shape[0]
    rows = np.arange(n)
    C_mu = C.copy()
    C_mu[rows, perm] += mu
    r, c = linear_sum_assignment(C_mu)
    if float(C_mu[r, c].sum()) >= opt + mu * n - tol:
        return True, None
    rho = np.empty(n, dtype=np.int64)
    rho[r] = c
    k = int(np.count_nonzero(rho != perm))
    return False, (float(C[rows, rho].sum()) - opt) / k


def hamming_margin(C: np.ndarray, perm: np.ndarray, opt: float,
                   max_iter: int = 60, rtol: float = 1e-10) -> float:
    """m_H(C) by bisection on the monotone predicate above, then polished.

    The bisection brackets m_H to relative width `rtol`; the closing
    Dinkelbach steps replace the bracket by the exact ratio
    <C, P_rho - P_pi*> / k(rho) of the competitor that attains it, so the
    returned value is a competitor ratio, exact up to the optimality
    tolerance, rather than a bisection midpoint.
    """
    tol = _tol_for(C)
    hi = transposition_bound(C, perm)
    if not (hi > 0.0):                     # degenerate (measure-zero) instance
        return 0.0
    if _is_optimal_shifted(C, perm, opt, hi, tol):
        return hi                          # a transposition attains the minimum
    lo = 0.0
    for _ in range(max_iter):
        mid = 0.5 * (lo + hi)
        if _is_optimal_shifted(C, perm, opt, mid, tol):
            lo = mid
        else:
            hi = mid
        if hi - lo <= rtol * hi:
            break
    mu = hi                                # pi* is not optimal at hi
    for _ in range(max_iter):
        done, ratio = _ratio_step(C, perm, opt, mu, tol)
        if done:
            return mu
        mu = ratio
    return mu


def hamming_margin_brute(C: np.ndarray, perm: np.ndarray, opt: float) -> float:
    """m_H(C) by enumeration of S_n (n <= 8 only)."""
    n = C.shape[0]
    rows = np.arange(n)
    P = np.array(list(permutations(range(n))), dtype=np.int64)
    costs = C[rows[None, :], P].sum(axis=1)
    k = (P != perm[None, :]).sum(axis=1)
    keep = k > 0
    return float(np.min((costs[keep] - opt) / k[keep]))


def brute_force_check(ns=BRUTE_NS, M=BRUTE_M) -> tuple[float, np.ndarray]:
    """Bisection vs enumeration; returns (worst relative error, per-n worst)."""
    worst = np.zeros(len(ns))
    for a, n in enumerate(ns):
        for m in range(M):
            rng = cm.rng_for(FIG_ID, n, BRUTE_SEED_BASE + m)
            C = rng.standard_normal((n, n))
            perm, opt = cm.hungarian(C)
            mb = hamming_margin_brute(C, perm, opt)
            mv = hamming_margin(C, perm, opt)
            worst[a] = max(worst[a], abs(mv - mb) / max(abs(mb), 1e-300))
    return float(worst.max()), worst


# ----------------------------------------------------------------------------
# Guarantees
# ----------------------------------------------------------------------------

def exact_bound(n: int) -> float:
    """P[M_t] lower bound of (3.1) at t = n^{-3/2} (sigma = 1)."""
    t = float(n) ** -1.5
    log_nfact = float(gammaln(n + 1))
    return math.exp(-0.5 * t * math.sqrt(2.0 * (n - 1) * log_nfact)
                    - 0.125 * t * t * (n - 1))


def wilson(k: int, M: int, z: float = Z95) -> tuple[float, float]:
    """Wilson score interval for a binomial proportion."""
    if M == 0:
        return 0.0, 1.0
    p = k / M
    d = 1.0 + z * z / M
    c = (p + z * z / (2 * M)) / d
    h = z / d * math.sqrt(p * (1 - p) / M + z * z / (4 * M * M))
    return max(0.0, c - h), min(1.0, c + h)


# ----------------------------------------------------------------------------
# Data
# ----------------------------------------------------------------------------

def build_config(pilot: bool) -> dict:
    if pilot:
        return dict(ns=[4, 8, 16, 32, 64], M_small=60, M_large=30,
                    large_cut=64, max_iter=60, rtol=1e-10,
                    brute_ns=list(BRUTE_NS), brute_M=BRUTE_M, seed0=cm.SEED0)
    return dict(ns=[4, 6, 8, 12, 16, 24, 32, 48, 64, 96, 128, 200],
                M_small=1000, M_large=2000, large_cut=128,
                max_iter=60, rtol=1e-10,
                brute_ns=list(BRUTE_NS), brute_M=BRUTE_M, seed0=cm.SEED0)


def compute_factory(config):
    def compute():
        berr, bper = brute_force_check(tuple(config["brute_ns"]),
                                       config["brute_M"])
        print(f"fig5: bisection vs enumeration, worst relative error {berr:.2e}")

        ns = config["ns"]
        Ms = [config["M_large"] if n >= config["large_cut"] else config["M_small"]
              for n in ns]
        Mmax = max(Ms)
        mh = np.full((len(ns), Mmax), np.nan)
        for a, (n, M) in enumerate(zip(ns, Ms)):
            for m in range(M):
                rng = cm.rng_for(FIG_ID, n, m)
                C = rng.standard_normal((n, n))
                perm, opt = cm.hungarian(C)
                mh[a, m] = hamming_margin(C, perm, opt,
                                          max_iter=config["max_iter"],
                                          rtol=config["rtol"])
            print(f"fig5: n={n} done ({M} instances)")
        return dict(mh=mh, ns=np.array(ns), Ms=np.array(Ms),
                    brute_err=np.float64(berr),
                    brute_ns=np.array(config["brute_ns"]),
                    brute_per_n=bper)
    return compute


def coverage(mh: np.ndarray, ns: np.ndarray) -> tuple[np.ndarray, np.ndarray]:
    """(#successes, #instances) for the event {m_H >= n^{-3/2}/2} per size."""
    hits = np.empty(len(ns), dtype=np.int64)
    tot = np.empty(len(ns), dtype=np.int64)
    for a, n in enumerate(ns):
        v = mh[a][~np.isnan(mh[a])]
        tot[a] = len(v)
        hits[a] = int(np.sum(v >= 0.5 * float(n) ** -1.5))
    return hits, tot


# ----------------------------------------------------------------------------
# Figure
# ----------------------------------------------------------------------------

def paired_samples(data, yn_data, n: int):
    """(m_H, Y_n) over the same instances of size n, NaN padding removed."""
    a = int(np.where(data["ns"] == n)[0][0])
    b = int(np.where(yn_data["ns"] == n)[0][0])
    m = data["mh"][a][~np.isnan(data["mh"][a])]
    y = yn_data["yn"][b][~np.isnan(yn_data["yn"][b])]
    assert len(m) == len(y), f"fig5 and fig5_yn caches disagree at n={n}"
    return m, y


def survival_data(data, yn_data, sizes=SURVIVAL_NS):
    """Per size n: the empirical survival of E[Y_n] m_H (steps at x, S), the
    pointwise 95% bootstrap band (lo, hi) and the lower envelope env on xs."""
    xs = np.linspace(0.0, 5.0, 501)
    rng = np.random.default_rng([cm.SEED0, FIG_ID, 7])
    out = []
    for n in sizes:
        m, y = paired_samples(data, yn_data, n)
        M = len(m)
        EY = float(y.mean())
        x = np.sort(EY * m)
        S = 1.0 - np.arange(M) / M                 # P[X >= x_(i)]
        boots = np.empty((BOOT, len(xs)))
        for b in range(BOOT):
            idx = rng.integers(0, M, M)
            xb = float(y[idx].mean()) * m[idx]
            boots[b] = (xb[None, :] >= xs[:, None]).mean(axis=1)
        lo, hi = np.quantile(boots, [0.025, 0.975], axis=0)
        env = np.exp(-xs - xs ** 2 * (n - 1) / (2.0 * EY ** 2))
        out.append(dict(n=n, x=x, S=S, xs=xs, lo=np.maximum(lo, 1e-4), hi=hi, env=env))
    return out


def survival_panel(ax, data, yn_data, sizes=SURVIVAL_NS):
    """(a): survival of E[Y_n] m_H against the two-sided bound and e^{-x}."""
    colors = [fu.OKABE_ITO[k] for k in (1, 2, 3, 5)]
    for color, d in zip(colors, survival_data(data, yn_data, sizes)):
        xs = d["xs"]
        ax.fill_between(xs, d["lo"], d["hi"], color=color, alpha=0.22, lw=0)
        ax.step(d["x"], d["S"], where="post", color=color, lw=1.1, label=f"$n={d['n']}$")
        ax.plot(xs, d["env"], color=color, ls=":", lw=0.9)
    ax.plot(xs, np.exp(-xs), color="black", ls="--", lw=1.2, label=r"$e^{-x}$")
    ax.plot([], [], color="gray", ls=":", lw=0.9, label="lower envelope")
    ax.set_yscale("log")
    ax.set_xlim(0.0, 5.0)
    ax.set_ylim(1e-2, 1.05)
    ax.set_xlabel(r"$x$")
    ax.set_ylabel(r"$\mathbb{P}[\,\mathbb{E}Y_n\, m_H(C) \geq x\,]$")
    leg = ax.legend(loc="lower left", fontsize=7, frameon=True,
                    framealpha=0.85, edgecolor="none", borderpad=0.3)
    leg.get_frame().set_facecolor("white")
    ax.set_title("(a) normalized margin vs. exponential law", fontsize=8)


def ratio_panel(ax, yn_data):
    """(b): E[Y_n]/B_n with bootstrap 95% intervals, against the limit 1."""
    tab = fig5_yn.ratio_table(yn_data)
    ns = np.array(tab["n"], dtype=float)
    r = np.array(tab["ratio"])
    lo = np.array(tab["lo"])
    hi = np.array(tab["hi"])
    ax.axhline(1.0, color="black", ls="--", lw=1.2, label="limit $1$")
    ax.errorbar(ns, r, yerr=[r - lo, hi - r], color=fu.OKABE_ITO[5], lw=1.4,
                marker="o", ms=3, elinewidth=0.8, capsize=2,
                label=r"$\mathbb{E}Y_n / B_n$")
    ax.set_xscale("log")
    ax.set_xlabel(r"$n$")
    ax.set_ylabel(r"$\mathbb{E}Y_n / B_n$")
    ax.set_ylim(0.7, 1.03)
    ax.set_xticks(TICK_NS)
    ax.set_xticklabels([f"{n}" for n in TICK_NS], fontsize=7)
    ax.tick_params(axis="x", which="minor", length=0)
    leg = ax.legend(loc="lower right", fontsize=7, frameon=True,
                    framealpha=0.85, edgecolor="none", borderpad=0.3)
    leg.get_frame().set_facecolor("white")
    ax.set_title("(b) maximal-inequality slack", fontsize=8)


def plot(data, yn_data):
    """The diagnostic figure: panel (a) only.

    ratio_panel and the coverage table stay for the console summary and
    for talk figures; they are no longer drawn here.
    """
    plt = fu.setup_style()
    fig, ax = plt.subplots(1, 1, figsize=(3.6, 2.5))
    survival_panel(ax, data, yn_data)
    ax.set_title("")
    fig.subplots_adjust(left=0.2, bottom=0.18, right=0.97, top=0.97)
    return fig


# ----------------------------------------------------------------------------
# Selftest
# ----------------------------------------------------------------------------

def _selftest() -> int:
    failures = 0

    def check(name, ok, detail=""):
        nonlocal failures
        status = "ok " if ok else "FAIL"
        print(f"[{status}] {name}" + (f"  ({detail})" if detail else ""))
        failures += 0 if ok else 1

    # 1. Bisection vs brute-force enumeration, n = 3..7, 20 instances each.
    worst, per_n = brute_force_check()
    for a, n in enumerate(BRUTE_NS):
        check(f"bisection vs enumeration n={n} ({BRUTE_M} instances)",
              per_n[a] <= 1e-9, f"worst rel err {per_n[a]:.2e}")

    # 2. Structural sanity: Delta/n <= m_H <= Delta/2 <= mu_hi.
    ok = True
    for t in range(20):
        n = int(np.random.default_rng([cm.SEED0, FIG_ID, 1, t]).integers(4, 12))
        rng = cm.rng_for(FIG_ID, n, 800_000 + t)
        C = rng.standard_normal((n, n))
        perm, opt = cm.hungarian(C)
        d = cm.gap(C, perm, opt)
        m = hamming_margin(C, perm, opt)
        hi = transposition_bound(C, perm)
        ok &= (d / n <= m * (1 + 1e-9) and m <= d / 2 * (1 + 1e-9)
               and m <= hi * (1 + 1e-9))
    check("Delta/n <= m_H <= Delta/2 <= mu_hi", ok)

    # 3. The shift identity: <(mu/2)(2 P_pi* - J), P_rho - P_pi*> = -mu k(rho).
    rng = cm.rng_for(FIG_ID, 6, 700_000)
    n, mu = 6, 0.37
    perm = rng.permutation(n)
    Ppi = np.zeros((n, n))
    Ppi[np.arange(n), perm] = 1.0
    S = 0.5 * mu * (2 * Ppi - np.ones((n, n)))
    ok = True
    for p in permutations(range(n)):
        Pr = np.zeros((n, n))
        Pr[np.arange(n), list(p)] = 1.0
        k = int(np.sum(np.asarray(p) != perm))
        ok &= abs(float(np.sum(S * (Pr - Ppi))) + mu * k) <= 1e-12
    check("shift identity <S, P_rho - P_pi*> = -mu k(rho)", ok)

    # 4. Margin certifies optimality of pi* under any perturbation of
    #    l-infinity norm below m_H/2 (the box-stability reading).
    ok = True
    for t in range(10):
        n = 7
        rng = cm.rng_for(FIG_ID, n, 600_000 + t)
        C = rng.standard_normal((n, n))
        perm, opt = cm.hungarian(C)
        m = hamming_margin(C, perm, opt)
        r = 0.49 * m
        for s in range(5):
            E = cm.rng_for(FIG_ID, n, 610_000 + 10 * t + s).uniform(-r, r, (n, n))
            p2, _ = cm.hungarian(C + E)
            ok &= bool(np.array_equal(p2, perm))
    check("pi* stable under ||E||_inf < m_H/2", ok)

    # 5. Guarantee curves: exact bound dominates its linearization.
    ns = [4, 6, 8, 12, 16, 24, 32, 48, 64, 96, 128, 200]
    dom = all(exact_bound(n) >= 1.0 - cm.delta_fn(n) - 1e-12 for n in ns)
    check("exact bound >= 1 - delta(n) on the figure's sizes", dom)

    # 6. The exact n = 2 law: P[m_H >= s] = 2 Phi(-s) (the n = 2 case of
    #    (4.3), with Y_2 = |Z|), checked at s = 0.5 and 1.0.
    from scipy.stats import norm as _norm
    rng = np.random.default_rng([cm.SEED0, FIG_ID, 2, 0])
    M2 = 40_000
    m2 = np.empty(M2)
    for i in range(M2):
        C = rng.standard_normal((2, 2))
        perm, opt = cm.hungarian(C)
        m2[i] = hamming_margin(C, perm, opt)
    ok = True
    detail = []
    for s in (0.5, 1.0):
        p = 2.0 * float(_norm.cdf(-s))
        emp = float(np.mean(m2 >= s))
        se = math.sqrt(p * (1 - p) / M2)
        ok &= abs(emp - p) <= 4 * se
        detail.append(f"s={s}: {emp:.4f} vs {p:.4f}")
    check("n=2 exact law P[m_H >= s] = 2 Phi(-s)", ok, "; ".join(detail))

    print("fig5 selftest:", "PASS" if failures == 0 else f"{failures} FAILURES")
    return failures


def main():
    if "--selftest" in sys.argv:
        sys.exit(1 if _selftest() else 0)
    fl = fu.flags()
    config = build_config(fl["pilot"])
    name = "fig5" + ("_pilot" if fl["pilot"] else "")
    data = fu.load_or_compute(name, config, compute_factory(config),
                              force=fl["force"])
    yn_data = fig5_yn.load(fl["pilot"], force=fl["force"])

    berr = float(data["brute_err"])
    print(f"fig5: bisection vs enumeration (n=3..7, {BRUTE_M} instances each): "
          f"worst relative error {berr:.2e} "
          f"({'OK' if berr <= 1e-9 else 'VIOLATION'})")

    ns_i = data["ns"]
    ns = ns_i.astype(float)
    mh = data["mh"]
    norm = mh * (ns ** 1.5)[:, None]
    hits, tot = coverage(mh, ns_i)
    freq = hits / tot
    print(f"{'n':>5} {'M':>5} {'q05':>8} {'med':>8} {'q95':>8} "
          f"{'cover':>7} {'wilson-lo':>10} {'wilson-hi':>10} "
          f"{'exact':>8} {'1-delta':>8}")
    wl = np.empty(len(ns))
    wh = np.empty(len(ns))
    for a, n in enumerate(ns_i):
        wl[a], wh[a] = wilson(int(hits[a]), int(tot[a]))
        print(f"{int(n):>5} {int(tot[a]):>5} "
              f"{np.nanquantile(norm[a], 0.05):>8.3f} "
              f"{np.nanquantile(norm[a], 0.50):>8.3f} "
              f"{np.nanquantile(norm[a], 0.95):>8.3f} "
              f"{freq[a]:>7.3f} {wl[a]:>10.3f} {wh[a]:>10.3f} "
              f"{exact_bound(int(n)):>8.3f} "
              f"{1.0 - cm.delta_fn(int(n)):>8.3f}")
    exact = np.array([exact_bound(int(n)) for n in ns_i])
    # The bound is a guaranteed lower bound on the probability; the column
    # `cover` is a finite-sample estimate of it.  Inconsistency means the
    # whole 95% interval lies below the bound, not a dip of the point estimate.
    ok = bool(np.all(wh >= exact - 1e-12))
    print(f"fig5: lower bound inside the 95% Wilson intervals: "
          f"{'OK' if ok else 'VIOLATION'}")
    dips = [int(n) for a, n in enumerate(ns_i) if freq[a] < exact[a]]
    if dips:
        print(f"fig5: point estimate below the bound (sampling noise) at "
              f"n = {dips}")

    tab = fig5_yn.ratio_table(yn_data)
    print(f"fig5: E Y_n / B_n runs from {tab['ratio'][0]:.3f} (n={tab['n'][0]}) "
          f"to {tab['ratio'][-1]:.3f} (n={tab['n'][-1]}); "
          f"exponent of (3.1) overstates the true one by "
          f"{100 * (1 / tab['ratio'][-1] - 1):.0f}-{100 * (1 / tab['ratio'][0] - 1):.0f}%")
    for n in SURVIVAL_NS:
        m, y = paired_samples(data, yn_data, n)
        x = float(y.mean()) * m
        print(f"fig5: n={n:>3}  mean(E Y_n m_H) = {x.mean():.3f}  "
              f"median = {np.median(x):.3f}  (Exp(1): 1, {math.log(2):.3f})")

    fig = plot(data, yn_data)
    fu.save_fig(fig, "fig5_margin.pdf")


if __name__ == "__main__":
    main()
