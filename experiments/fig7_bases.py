"""Fig 7 (Figure 4.1): the margin tail across base costs, and at the floor.

(a) n = 8, sigma = 1.  Plain frequencies of the margin event
    {m_H(Cbar + G) >= x / B_n} over M = 100,000 draws of G shared by seven
    base costs, against the uniform lower bound exp(-x - x^2/(4 log n!)) of
    (3.9).  Bases: additive (Cbar = 0); planted
    lambda (11^T - I) with lambda = 0.5, 1, 2; anti-planted 10 I; dense s H
    with s = 1, 3, H one fixed standard Gaussian matrix.  By
    Corollary 4.1(i) the additive curve is the floor.
(b) fig5_margin.survival_data (additive base costs, normalized by the
    sample mean of Y_n over the same instances, against the envelopes of
    (4.4)).  Its data are fig5_margin's.

Writes figs/fig7_*.csv; ../figures/margin.tex draws the figure.

m_H is Karp's minimum cycle mean of the exchange digraph
W[u, v] = C[u, pi*(v)] - C[u, pi*(u)], self-loops excluded (Section 1.2),
vectorized over instances; pi* is one assignment solve per instance.  Every
compute run checks it against enumeration of S_n, n = 3..7.

Seeds: G = rng_for(7, 8, 0).standard_normal((M, 8, 8));
H = rng_for(7, 8, 1).standard_normal((8, 8)); enumeration checks use
rng_for(7, n, 900_000 + t).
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
import fig5_margin
import fig5_yn

FIG_ID = 7
N = 8
XMAX = 6.0
BRUTE_NS = (3, 4, 5, 6, 7)


# ----------------------------------------------------------------------------
# Margins
# ----------------------------------------------------------------------------

def karp_batch(C: np.ndarray) -> np.ndarray:
    """m_H for a batch C (M, n, n): pi* by assignment, then Karp's minimum
    cycle mean of the exchange digraph."""
    M, n, _ = C.shape
    perm = np.empty((M, n), dtype=np.int64)
    for m in range(M):
        r, c = linear_sum_assignment(C[m])
        perm[m, r] = c
    W = np.take_along_axis(C, perm[:, None, :].repeat(n, axis=1), axis=2)
    W = W - np.take_along_axis(C, perm[:, :, None], axis=2)
    W[:, np.arange(n), np.arange(n)] = np.inf
    D = np.zeros((M, n + 1, n))
    for k in range(1, n + 1):
        D[:, k, :] = (D[:, k - 1, :, None] + W).min(axis=1)
    ratios = (D[:, n, None, :] - D[:, :n, :]) / (n - np.arange(n))[None, :, None]
    return ratios.max(axis=1).min(axis=1)


def margin_enum(C: np.ndarray) -> float:
    """m_H by enumeration of S_n."""
    n = C.shape[0]
    P = np.array(list(permutations(range(n))))
    c = C[np.arange(n), P].sum(axis=1)
    s = int(np.argmin(c))
    k = (P != P[s]).sum(axis=1)
    return float(np.min((c[k > 0] - c[s]) / k[k > 0]))


def bases(n: int, config: dict) -> list[tuple[str, np.ndarray]]:
    J1 = np.ones((n, n)) - np.eye(n)
    H = cm.rng_for(FIG_ID, n, 1).standard_normal((n, n))
    out = [("additive", np.zeros((n, n)))]
    out += [(f"planted {lam:g}", lam * J1) for lam in config["planted"]]
    out += [("anti-planted", config["anti"] * np.eye(n))]
    out += [(f"dense ×{s:g}", s * H) for s in config["dense"]]
    return out


def brute_check(config: dict) -> float:
    """Worst |Karp - enumeration| over all base types, n = 3..7."""
    worst = 0.0
    for n in config["brute_ns"]:
        for t in range(config["brute_M"]):
            G = cm.rng_for(FIG_ID, n, 900_000 + t).standard_normal((n, n))
            for _, Cb in bases(n, config):
                C = Cb + G
                worst = max(worst, abs(float(karp_batch(C[None])[0]) - margin_enum(C)))
    return worst


# ----------------------------------------------------------------------------
# Data
# ----------------------------------------------------------------------------

def build_config(pilot: bool) -> dict:
    return dict(n=N, M=4000 if pilot else 100_000, planted=[0.5, 1.0, 2.0],
                anti=10.0, dense=[1.0, 3.0], brute_ns=list(BRUTE_NS), brute_M=20,
                chunk=20_000, seed0=cm.SEED0)


def compute_factory(config):
    def compute():
        berr = brute_check(config)
        print(f"fig7: Karp vs enumeration (n=3..7), worst abs error {berr:.2e}")
        n, M = config["n"], config["M"]
        G = cm.rng_for(FIG_ID, n, 0).standard_normal((M, n, n))
        names, mats, mh = [], [], []
        for name, Cb in bases(n, config):
            v = np.concatenate([karp_batch(Cb + G[s:s + config["chunk"]])
                                for s in range(0, M, config["chunk"])])
            names.append(name); mats.append(Cb); mh.append(v)
            print(f"fig7: {name} done")
        return dict(names=np.array(names), cbar=np.array(mats), mh=np.array(mh),
                    brute_err=np.float64(berr))
    return compute


def bound(x: np.ndarray, n: int = N) -> np.ndarray:
    return np.exp(-x - x ** 2 / (4.0 * float(gammaln(n + 1))))


# ----------------------------------------------------------------------------
# Plot data for ../figures/margin.tex, which draws the figure
# ----------------------------------------------------------------------------

def write_csv(data, data5, yn_data):
    """(a) fig7_bases.csv: survival of 2 B_n dist_inf on a grid of x, per base
    cost, and the bound.  (b) fig7_floor_steps.csv: the empirical survival steps
    of 2 EY_n dist_inf per n; fig7_floor_bands.csv: their bootstrap bands and
    lower envelopes on a grid (fig5_margin.survival_data)."""
    fu.FIGS.mkdir(exist_ok=True)
    B = math.sqrt(2.0 * (N - 1) * float(gammaln(N + 1)))
    xs = np.linspace(0.0, XMAX, 121)
    names = [str(k) for k in data["names"]]
    surv = [(B * v[None, :] >= xs[:, None]).mean(axis=1) for v in data["mh"]]
    paths = [fu.FIGS / f for f in ("fig7_bases.csv", "fig7_floor_steps.csv",
                                   "fig7_floor_bands.csv")]
    with paths[0].open("w") as f:
        f.write(",".join(["x", "bound"] + names) + "\n")
        for i, x in enumerate(xs):
            f.write(",".join([f"{x:.6g}", f"{bound(x):.6e}"]
                             + [f"{s[i]:.6e}" for s in surv]) + "\n")
    floor = fig5_margin.survival_data(data5, yn_data)
    with paths[1].open("w") as f:
        f.write("n,x,S\n")
        for d in floor:
            for x, S in zip(d["x"], d["S"]):
                f.write(f"{d['n']},{x:.6e},{S:.6e}\n")
    with paths[2].open("w") as f:
        f.write("n,x,lo,hi,env\n")
        for d in floor:
            for row in zip(d["xs"], d["lo"], d["hi"], d["env"]):
                f.write(f"{d['n']}," + ",".join(f"{v:.6e}" for v in row) + "\n")
    for path in paths:
        print(f"wrote {path}")


# ----------------------------------------------------------------------------
# Selftest
# ----------------------------------------------------------------------------

def _selftest() -> int:
    failures = 0

    def check(name, ok, detail=""):
        nonlocal failures
        print(f"[{'ok ' if ok else 'FAIL'}] {name}" + (f"  ({detail})" if detail else ""))
        failures += 0 if ok else 1

    cfg = build_config(True)
    worst = brute_check(cfg)
    check("Karp vs enumeration, n = 3..7, seven base types", worst <= 1e-9,
          f"worst abs err {worst:.1e}")

    # Karp agrees with fig5's parametric bisection at a size enumeration can't reach.
    worst = 0.0
    for t in range(10):
        C = cm.rng_for(FIG_ID, 12, 950_000 + t).standard_normal((12, 12))
        perm, opt = cm.hungarian(C)
        a, b = float(karp_batch(C[None])[0]), fig5_margin.hamming_margin(C, perm, opt)
        worst = max(worst, abs(a - b) / b)
    check("Karp vs fig5_margin.hamming_margin, n = 12", worst <= 1e-8,
          f"worst rel err {worst:.1e}")

    # Additive base costs leave m_H unchanged (Section 4).
    G = cm.rng_for(FIG_ID, 6, 960_000).standard_normal((50, 6, 6))
    ab = np.add.outer(np.arange(6.0), 3.0 * np.arange(6.0))
    ok = np.allclose(karp_batch(G), karp_batch(G + ab), rtol=1e-9, atol=1e-12)
    check("m_H invariant under additive base costs", bool(ok))

    print("fig7 selftest:", "PASS" if failures == 0 else f"{failures} FAILURES")
    return failures


def main():
    if "--selftest" in sys.argv:
        sys.exit(1 if _selftest() else 0)
    fl = fu.flags()
    config = build_config(fl["pilot"])
    name = "fig7" + ("_pilot" if fl["pilot"] else "")
    data = fu.load_or_compute(name, config, compute_factory(config), force=fl["force"])
    print(f"fig7: Karp vs enumeration worst abs error {float(data['brute_err']):.2e}")

    B = math.sqrt(2.0 * (N - 1) * float(gammaln(N + 1)))
    xs = np.linspace(0.0, XMAX, 121)[1:]
    M = data["mh"].shape[1]
    surv = {str(k): (B * v[None, :] >= xs[:, None]).mean(axis=1)
            for k, v in zip(data["names"], data["mh"])}
    floor = surv["additive"]
    ok_bound, ok_floor = True, True
    for k, s in surv.items():
        se = np.sqrt(np.maximum(s * (1 - s), 1e-12) / M)
        zb = float(np.min((s - bound(xs)) / se))
        ok_bound &= zb > -4
        if k != "additive":
            ok_floor &= bool(np.all(s >= floor - 4 * np.sqrt(2) * se))
        print(f"fig7: {k:<13} mean B_n m_H = {B * data['mh'][list(surv).index(k)].mean():.3f}"
              f"  min (S - bound)/SE = {zb:7.1f}")
    print(f"fig7: bound below every curve: {'OK' if ok_bound else 'VIOLATION'}; "
          f"additive lowest within 4 SE: {'OK' if ok_floor else 'VIOLATION'}")

    data5 = fu.load_cached("fig5", fig5_margin.build_config(False))
    yn_data = fu.load_cached("fig5_yn", fig5_yn.build_config(False))
    write_csv(data, data5, yn_data)


if __name__ == "__main__":
    main()
