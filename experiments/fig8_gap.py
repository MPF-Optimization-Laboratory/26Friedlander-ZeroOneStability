"""Fig 8 (Figure 5.1): the optimality gap at Cbar = 0 and its place in its window.

Sits in Section 5.  sigma = 1 throughout.

(a) 5th, 50th, 95th percentiles of Delta(C) over instances, against the gap
    level 4 rbar_eps of Corollary 3.4 (fig6_curves.csv, eps = 0.05).
(b) The same percentiles of Delta(C) / dist_inf(C), which lies in [4, 2n]
    by (2.5).  By (2.2), this ratio lies between
    h(v, v*) = 2k for the competitors v attaining Delta and dist_inf, where k
    is the number of rows that a competitor moves.  The numbers k, and whether
    one competitor attains both, are recorded and printed but not plotted;
    every run checks the inequality on all instances.

Instances are fig5's (cm.rng_for(5, n, m), first draw), so the radii are those
of Figure 3.1; every compute run checks them against the fig5 cache.

Method.  Exchange digraph on rows, W[u, v] = C[u, pi*(v)] - C[u, pi*(u)],
u != v: a cycle u_0 -> ... -> u_{k-1} -> u_0 is the competitor in which row u_t
takes column pi*(u_{t+1}); its excess is the cycle weight and its Hamming
distance is k.  Every competitor is a union of disjoint cycles with positive
weights, so Delta is the minimum cycle weight (Floyd-Warshall with successor
tracking) and m_H the minimum cycle mean (Karp).  The radius witness is a
zero-weight cycle of W - m_H, extracted the same way and checked to have mean
m_H.  Verified against enumeration of S_n for n = 3..7 and against the n
forbidden-edge re-solves of cm.gap.

Writes figs/fig8_window.csv; ../figures/gap.tex draws the figure.
"""

from __future__ import annotations

import math
import sys
from itertools import permutations

import numpy as np

import common as cm
import figutil as fu
import fig5_margin

FIG_ID = 5                      # fig5's instances, deliberately
BRUTE_NS = (3, 4, 5, 6, 7)
BAND = (0.05, 0.5, 0.95)


# ----------------------------------------------------------------------------
# Gap and radius from the exchange digraph
# ----------------------------------------------------------------------------

def exchange(C: np.ndarray, perm: np.ndarray) -> np.ndarray:
    n = C.shape[0]
    W = C[:, perm] - C[np.arange(n), perm][:, None]
    np.fill_diagonal(W, np.inf)
    return W


def shortest_cycle(W: np.ndarray) -> tuple[float, list[int]]:
    """Minimum cycle weight and one cycle attaining it (as a row list)."""
    n = W.shape[0]
    D = W.copy()
    nxt = np.tile(np.arange(n), (n, 1))
    for k in range(n):
        cand = D[:, [k]] + D[[k], :]
        better = cand < D
        D = np.where(better, cand, D)
        nxt = np.where(better, nxt[:, [k]], nxt)
    i = int(np.argmin(np.diag(D)))
    cyc, v = [i], int(nxt[i, i])
    while v != i and len(cyc) <= n:
        cyc.append(v)
        v = int(nxt[v, i])
    return float(D[i, i]), cyc


def karp(W: np.ndarray) -> float:
    """Minimum cycle mean."""
    n = W.shape[0]
    Dk = np.full((n + 1, n), np.inf)
    Dk[0] = 0.0
    for k in range(1, n + 1):
        Dk[k] = np.min(Dk[k - 1][:, None] + W, axis=0)
    ks = np.arange(n)[:, None]
    with np.errstate(invalid="ignore"):
        ratios = (Dk[n][None, :] - Dk[:n]) / (n - ks)
    ratios = np.where(np.isfinite(ratios), ratios, -np.inf)
    return float(np.min(np.max(ratios, axis=0)))


def cycle_weight(W: np.ndarray, cyc: list[int]) -> float:
    return float(sum(W[cyc[t], cyc[(t + 1) % len(cyc)]] for t in range(len(cyc))))


def arcs(cyc: list[int]) -> frozenset:
    return frozenset((cyc[t], cyc[(t + 1) % len(cyc)]) for t in range(len(cyc)))


def gap_and_radius(C: np.ndarray) -> dict:
    perm, _ = cm.hungarian(C)
    W = exchange(C, perm)
    delta, cg = shortest_cycle(W)
    mh = karp(W)
    _, cm_ = shortest_cycle(W - mh)
    mean_m = cycle_weight(W, cm_) / len(cm_)
    return dict(delta=delta, dist=mh / 2, k_gap=len(cg), k_rad=len(cm_),
                same=arcs(cg) == arcs(cm_),
                witness_err=abs(mean_m - mh) / max(abs(mh), 1e-300))


def enumerate_competitors(C: np.ndarray) -> tuple[np.ndarray, np.ndarray, np.ndarray]:
    """(k, excess, perm) for every rho != pi*, by enumeration of S_n."""
    n = C.shape[0]
    P = np.array(list(permutations(range(n))), dtype=np.int64)
    costs = C[np.arange(n)[None, :], P].sum(axis=1)
    s = int(np.argmin(costs))
    k = (P != P[s][None, :]).sum(axis=1)
    keep = k > 0
    return k[keep], costs[keep] - costs[s], P[keep]


def brute(C: np.ndarray) -> dict:
    k, ex, _ = enumerate_competitors(C)
    ig, ir = int(np.argmin(ex)), int(np.argmin(ex / k))
    return dict(delta=float(ex[ig]), dist=float(ex[ir] / k[ir]) / 2,
                k_gap=int(k[ig]), k_rad=int(k[ir]), same=ig == ir)


def brute_check(M: int = 40) -> dict:
    worst, mism = 0.0, 0
    for n in BRUTE_NS:
        for t in range(M):
            C = cm.rng_for(8, n, 900_000 + t).standard_normal((n, n))
            a, b = gap_and_radius(C), brute(C)
            worst = max(worst, abs(a["delta"] - b["delta"]) / b["delta"],
                        abs(a["dist"] - b["dist"]) / b["dist"])
            mism += sum(a[key] != b[key] for key in ("k_gap", "k_rad", "same"))
    return dict(worst=worst, mismatches=mism, count=M * len(BRUTE_NS))


# ----------------------------------------------------------------------------
# Compute
# ----------------------------------------------------------------------------

def build_config(pilot: bool) -> dict:
    base = fig5_margin.build_config(pilot)
    return dict(ns=base["ns"], M_small=base["M_small"], M_large=base["M_large"],
                large_cut=base["large_cut"], fig5_id=FIG_ID, seed0=cm.SEED0,
                brute_ns=list(BRUTE_NS), version=2)


def compute_factory(config):
    def compute():
        bc = brute_check()
        print(f"fig8: vs enumeration, worst rel err {bc['worst']:.1e}, "
              f"{bc['mismatches']} witness mismatches over {bc['count']} instances")
        ns = config["ns"]
        Ms = [config["M_large"] if n >= config["large_cut"] else config["M_small"]
              for n in ns]
        shape = (len(ns), max(Ms))
        out = {key: np.full(shape, np.nan) for key in
               ("delta", "dist", "k_gap", "k_rad", "same", "witness_err")}
        for a, (n, M) in enumerate(zip(ns, Ms)):
            for m in range(M):
                C = cm.rng_for(FIG_ID, n, m).standard_normal((n, n))
                for key, v in gap_and_radius(C).items():
                    out[key][a, m] = float(v)
            print(f"fig8: n={n} done ({M} instances)", flush=True)
        out.update(ns=np.array(ns), Ms=np.array(Ms),
                   brute_worst=np.float64(bc["worst"]),
                   brute_mismatch=np.int64(bc["mismatches"]))
        return out
    return compute


# ----------------------------------------------------------------------------
# Output
# ----------------------------------------------------------------------------

def rows(data, a):
    M = int(data["Ms"][a])
    return {key: data[key][a, :M] for key in
            ("delta", "dist", "k_gap", "k_rad", "same")}


def write_csv(data):
    fu.FIGS.mkdir(exist_ok=True)
    ns = [int(n) for n in data["ns"]]

    path = fu.FIGS / "fig8_window.csv"
    with path.open("w") as f:
        f.write("n,ratio_q05,ratio_q50,ratio_q95,delta_q05,delta_q50,delta_q95,"
                "dist_q05,dist_q50,dist_q95,p_same,p_kgap2,krad_mean\n")
        for a, n in enumerate(ns):
            r = rows(data, a)
            ratio = r["delta"] / r["dist"]
            q = lambda x: [float(np.quantile(x, p)) for p in BAND]
            vals = q(ratio) + q(r["delta"]) + q(r["dist"]) + [
                float(np.mean(r["same"])), float(np.mean(r["k_gap"] == 2)),
                float(np.mean(r["k_rad"]))]
            f.write(f"{n}," + ",".join(f"{v:.6e}" for v in vals) + "\n")
    print(f"wrote {path}")


def _selftest() -> int:
    failures = 0

    def check(name, ok, detail=""):
        nonlocal failures
        print(f"[{'ok ' if ok else 'FAIL'}] {name}" + (f"  ({detail})" if detail else ""))
        failures += 0 if ok else 1

    bc = brute_check(M=20)
    check("gap, radius and witnesses match enumeration (n = 3..7)",
          bc["worst"] < 1e-12 and bc["mismatches"] == 0,
          f"worst rel err {bc['worst']:.1e}, {bc['mismatches']} mismatches")
    worst = 0.0
    for n in (16, 32):
        for t in range(5):
            C = cm.rng_for(8, n, 800_000 + t).standard_normal((n, n))
            perm, opt = cm.hungarian(C)
            d = gap_and_radius(C)["delta"]
            worst = max(worst, abs(d - cm.gap(C, perm, opt)) / d)
    check("gap matches n forbidden-edge re-solves (n = 16, 32)", worst < 1e-10,
          f"worst rel err {worst:.1e}")
    worst = 0.0
    for n in (12, 48):
        for t in range(5):
            C = cm.rng_for(8, n, 810_000 + t).standard_normal((n, n))
            perm, opt = cm.hungarian(C)
            worst = max(worst, abs(2 * gap_and_radius(C)["dist"]
                                   - fig5_margin.hamming_margin(C, perm, opt))
                        / fig5_margin.hamming_margin(C, perm, opt))
    check("Karp margin matches fig5's bisection (n = 12, 48)", worst < 1e-9,
          f"worst rel err {worst:.1e}")
    print("fig8 selftest:", "PASS" if failures == 0 else f"{failures} FAILURES")
    return failures


def main():
    if "--selftest" in sys.argv:
        sys.exit(1 if _selftest() else 0)
    fl = fu.flags()
    config = build_config(fl["pilot"])
    name = "fig8_pilot" if fl["pilot"] else "fig8"
    data = fu.load_or_compute(name, config, compute_factory(config), force=fl["force"])
    print(f"fig8: vs enumeration, worst rel err {float(data['brute_worst']):.1e}, "
          f"{int(data['brute_mismatch'])} witness mismatches")
    if not fl["pilot"]:
        z5 = fu.load_cached("fig5", fig5_margin.build_config(False))
        worst = 0.0
        for a in range(len(data["ns"])):
            M = int(data["Ms"][a])
            worst = max(worst, float(np.max(np.abs(2 * data["dist"][a, :M]
                                                   - z5["mh"][a, :M]) / z5["mh"][a, :M])))
        print(f"fig8: radii vs fig5 cache, worst rel err {worst:.1e}")
    print(f"fig8: worst witness-mean error {np.nanmax(data['witness_err']):.1e}")
    bad = 0
    for a in range(len(data["ns"])):
        r = rows(data, a)
        ratio = r["delta"] / r["dist"]
        bad += int(np.sum((ratio < 2 * r["k_gap"] * (1 - 1e-9))
                          | (ratio > 2 * r["k_rad"] * (1 + 1e-9))))
    print(f"fig8: 2 k_gap <= Delta/dist_inf <= 2 k_rad (2.2): "
          f"{'OK' if bad == 0 else f'{bad} VIOLATIONS'}")
    print(f"{'n':>5} {'M':>5} {'med D/dist':>10} {'q05':>6} {'q95':>6} {'[4,2n]':>9} "
          f"{'P same':>7} {'P kgap=2':>8} {'E k_rad':>8} {'sqrt n':>7}")
    for a, n in enumerate(data["ns"]):
        r = rows(data, a)
        ratio = r["delta"] / r["dist"]
        print(f"{int(n):>5} {len(ratio):>5} {np.median(ratio):>10.2f} "
              f"{np.quantile(ratio, .05):>6.2f} {np.quantile(ratio, .95):>6.2f} "
              f"{f'[4,{2 * int(n)}]':>9} {np.mean(r['same']):>7.3f} "
              f"{np.mean(r['k_gap'] == 2):>8.3f} {np.mean(r['k_rad']):>8.2f} "
              f"{math.sqrt(n):>7.2f}")
    write_csv(data)


if __name__ == "__main__":
    main()
