"""Companion data for Fig 5 (Figure 4.1): the Gaussian assignment maximum Y_n.

For centered costs C = G the post-proof identity of Theorem 3.1 reads

    P[m_H(G) >= s] = exp(-s^2 (n-1)/2) * E exp(-s Y_n),
    Y_n = max_pi (-H_pi),  H_pi = <G, P_pi - J/n>,

so the finite-n law of the Hamming margin is governed by Y_n, and the theorem's
bound replaces E Y_n by B_n = sqrt(2(n-1) log n!) (the maximal inequality).
Because J/n is common to every permutation, Y_n = J-average minus the optimal
assignment cost: one Hungarian solve per instance,

    Y_n = (1/n) sum_ij G_ij - min_pi <G, P_pi>.

This script regenerates the very instances of fig5_margin.py (same seed
convention cm.rng_for(5, n, m), same first draw) and stores Y_n per instance,
so that fig5_margin.py can normalize the margins by the sample mean of Y_n and
draw the exact two-sided bound of (4.4), and so that the
ratio E Y_n / B_n quoted in the manuscript is script-backed.  It never touches
the fig5 cache: the margin bisection is expensive, the Hungarian solve is not.
"""

from __future__ import annotations

import math
import sys
from itertools import permutations

import numpy as np
from scipy.special import gammaln

import common as cm
import figutil as fu

FIG_ID = 5                      # same instances as fig5_margin.py
Z95 = 1.959963984540054
BOOT = 400
BOOT_SEED = 5_000_001


def B_n(n: int) -> float:
    """B_n = sqrt(2(n-1) log n!), the maximal-inequality bound on E Y_n."""
    return math.sqrt(2.0 * (n - 1) * float(gammaln(n + 1)))


def y_max(G: np.ndarray) -> float:
    """Y_n = max_pi (-H_pi) = (1/n) sum G - min assignment cost (one solve)."""
    n = G.shape[0]
    _, opt = cm.hungarian(G)
    return float(G.sum()) / n - opt


def y_max_brute(G: np.ndarray) -> float:
    n = G.shape[0]
    rows = np.arange(n)
    J = G.sum() / n
    return max(J - float(G[rows, list(p)].sum()) for p in permutations(range(n)))


# ----------------------------------------------------------------------------
# Data
# ----------------------------------------------------------------------------

def build_config(pilot: bool) -> dict:
    # Mirror fig5_margin.build_config's (ns, M) so instance m of size n is the
    # same G in both caches; keep this dict independent so neither cache hash
    # depends on the other script.
    if pilot:
        return dict(ns=[4, 8, 16, 32, 64], M_small=60, M_large=30,
                    large_cut=64, seed0=cm.SEED0, quantity="Y_n")
    return dict(ns=[4, 6, 8, 12, 16, 24, 32, 48, 64, 96, 128, 200],
                M_small=1000, M_large=2000, large_cut=128,
                seed0=cm.SEED0, quantity="Y_n")


def compute_factory(config):
    def compute():
        ns = config["ns"]
        Ms = [config["M_large"] if n >= config["large_cut"] else config["M_small"]
              for n in ns]
        yn = np.full((len(ns), max(Ms)), np.nan)
        for a, (n, M) in enumerate(zip(ns, Ms)):
            for m in range(M):
                G = cm.rng_for(FIG_ID, n, m).standard_normal((n, n))
                yn[a, m] = y_max(G)
            print(f"fig5_yn: n={n} done ({M} instances)")
        return dict(yn=yn, ns=np.array(ns), Ms=np.array(Ms))
    return compute


def load(pilot: bool, force: bool = False) -> dict:
    config = build_config(pilot)
    name = "fig5_yn" + ("_pilot" if pilot else "")
    return fu.load_or_compute(name, config, compute_factory(config), force=force)


def ratio_table(data: dict) -> dict:
    """Per size: mean Y_n, B_n, ratio, and a percentile-bootstrap 95% CI."""
    ns = data["ns"]
    out = dict(n=[], M=[], EY=[], Bn=[], ratio=[], lo=[], hi=[])
    rng = np.random.default_rng([cm.SEED0, FIG_ID, BOOT_SEED])
    for a, n in enumerate(ns):
        y = data["yn"][a][~np.isnan(data["yn"][a])]
        M = len(y)
        b = B_n(int(n))
        boots = np.array([y[rng.integers(0, M, M)].mean() for _ in range(BOOT)]) / b
        out["n"].append(int(n))
        out["M"].append(M)
        out["EY"].append(float(y.mean()))
        out["Bn"].append(b)
        out["ratio"].append(float(y.mean()) / b)
        out["lo"].append(float(np.quantile(boots, 0.025)))
        out["hi"].append(float(np.quantile(boots, 0.975)))
    return out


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

    # 1. n = 2: Y_2 = |Z| with Z standard normal; mean sqrt(2/pi).
    rng = np.random.default_rng([cm.SEED0, FIG_ID, 42])
    M = 40_000
    ys = np.array([y_max(rng.standard_normal((2, 2))) for _ in range(M)])
    mean_exact = math.sqrt(2.0 / math.pi)
    se = math.sqrt(1.0 - 2.0 / math.pi) / math.sqrt(M)
    check("n=2: E Y_2 = sqrt(2/pi)", abs(ys.mean() - mean_exact) <= 4 * se,
          f"mean {ys.mean():.4f} vs {mean_exact:.4f}, se {se:.1e}")
    check("n=2: Y_2 >= 0 always", bool(np.all(ys >= -1e-12)))

    # 2. Hungarian Y_n vs enumeration, n = 3..6.
    ok = True
    worst = 0.0
    for n in (3, 4, 5, 6):
        for m in range(10):
            G = cm.rng_for(FIG_ID, n, 950_000 + m).standard_normal((n, n))
            a, b = y_max(G), y_max_brute(G)
            worst = max(worst, abs(a - b))
            ok &= abs(a - b) <= 1e-10
    check("Hungarian Y_n vs enumeration n=3..6", ok, f"worst abs err {worst:.1e}")

    # 3. Maximal inequality: sample mean of Y_n below B_n (n = 8, 500 draws).
    n = 8
    ys = np.array([y_max(cm.rng_for(FIG_ID, n, 960_000 + m).standard_normal((n, n)))
                   for m in range(500)])
    check("E Y_8 <= B_8 (maximal inequality)", ys.mean() <= B_n(n),
          f"ratio {ys.mean() / B_n(n):.3f}")

    print("fig5_yn selftest:", "PASS" if failures == 0 else f"{failures} FAILURES")
    return failures


def main():
    if "--selftest" in sys.argv:
        sys.exit(1 if _selftest() else 0)
    fl = fu.flags()
    data = load(fl["pilot"], force=fl["force"])
    tab = ratio_table(data)
    print(f"{'n':>5} {'M':>5} {'E Y_n':>9} {'B_n':>9} {'ratio':>7} "
          f"{'boot-lo':>8} {'boot-hi':>8}")
    for i in range(len(tab["n"])):
        print(f"{tab['n'][i]:>5} {tab['M'][i]:>5} {tab['EY'][i]:>9.3f} "
              f"{tab['Bn'][i]:>9.3f} {tab['ratio'][i]:>7.3f} "
              f"{tab['lo'][i]:>8.3f} {tab['hi'][i]:>8.3f}")


if __name__ == "__main__":
    main()
