"""Fig 6 (Figure 3.1): the guaranteed l-infinity stability radius against n.

Sits in Section 3 after the Beier--Vocking comparison.  sigma = 1 and
epsilon = 0.05 throughout.

- Guarantee (solid): the radius level rbar_eps(n, sigma) = sigma x_eps / (2 B_n),
  with x_eps = 2 L / (1 + sqrt(1 + L / log n!)) and L = -log(1 - eps), from
  Corollary 3.4 (3.10): the event
  {dist_inf(C) >= rbar_eps} has probability >= 1 - eps uniformly in Cbar.
- Band: 5th-95th percentiles of the realized radius m_H(C)/2 at Cbar = 0,
  where the margin is stochastically smallest (Corollary 4.1(i)).
- Dashed: the radius that (1.5) gives at the same eps through
  dist_inf(C) >= Delta(C)/(2n), i.e. eps sigma sqrt(2 pi) / (2 n^2) / (2n).

Data: the fig5 cache (fig5.npz), read-only; a stale or pilot cache is refused.
Nothing is computed here.  Run `make fig5` first.  Writes figs/fig6_curves.csv
and figs/fig6_band.csv; ../figures/tolerance.tex draws the figure.
"""

from __future__ import annotations

import math
import sys

import numpy as np
from scipy.special import gammaln

import figutil as fu
import fig5_margin

EPS = 0.05
BAND = (0.05, 0.95)


def B_n(n: float) -> float:
    return math.sqrt(2.0 * (n - 1) * float(gammaln(n + 1)))


def x_eps(n: float, eps: float = EPS) -> float:
    L = -math.log1p(-eps)
    return 2.0 * L / (1.0 + math.sqrt(1.0 + L / float(gammaln(n + 1))))


def guarantee(n: float, eps: float = EPS, sigma: float = 1.0) -> float:
    """rbar_eps(n, sigma): the radius level of Corollary 3.4."""
    return sigma * x_eps(n, eps) / (2.0 * B_n(n))


def bv_radius(n: float, eps: float = EPS, sigma: float = 1.0) -> float:
    """(1.5) at failure probability eps, divided by 2n."""
    return eps * sigma * math.sqrt(2.0 * math.pi) / (2.0 * n ** 2) / (2.0 * n)


def load_fig5():
    """(ns, per-size radii m_H/2 at Cbar = 0) from the full fig5 cache."""
    z = fu.load_cached("fig5", fig5_margin.build_config(False))
    return z["ns"], [z["mh"][a, :z["Ms"][a]] / 2.0 for a in range(len(z["ns"]))]


def write_csv(ns, lo, hi):
    """Plot data for ../figures/tolerance.tex, which draws the figure."""
    nn = np.geomspace(4, 200, 200)
    fu.FIGS.mkdir(exist_ok=True)
    curves = fu.FIGS / "fig6_curves.csv"
    with curves.open("w") as f:
        f.write("n,guarantee,bv\n")
        for n in nn:
            f.write(f"{n:.6g},{guarantee(n):.6e},{bv_radius(n):.6e}\n")
    band = fu.FIGS / "fig6_band.csv"
    with band.open("w") as f:
        f.write("n,q05,q95\n")
        for n, a, b in zip(ns, lo, hi):
            f.write(f"{int(n)},{a:.6e},{b:.6e}\n")
    print(f"wrote {curves}\nwrote {band}")


def _selftest() -> int:
    failures = 0

    def check(name, ok, detail=""):
        nonlocal failures
        print(f"[{'ok ' if ok else 'FAIL'}] {name}" + (f"  ({detail})" if detail else ""))
        failures += 0 if ok else 1

    # 1. x_eps solves x + x^2/(4 log n!) = L (proof of Corollary 3.4).
    worst = 0.0
    for n in (2, 4, 16, 200, 10_000):
        for eps in (0.01, 0.05, 0.5, 0.9):
            x, L = x_eps(n, eps), -math.log1p(-eps)
            worst = max(worst, abs(x + x * x / (4 * float(gammaln(n + 1))) - L) / L)
    check("x_eps solves the scale-free tail at level 1 - eps", worst < 1e-12,
          f"worst rel err {worst:.1e}")

    # 2. The guarantee is rbar_eps from (3.10).
    ok = True
    for n in (4, 16, 200):
        L = -math.log1p(-EPS)
        rbar = (1 / B_n(n)) * L / (1 + math.sqrt(1 + L / float(gammaln(n + 1))))
        ok &= abs(guarantee(n) - rbar) <= 1e-15 * rbar
    check("guarantee = rbar_eps(n, 1)", ok)

    # 3. The Beier-Vocking line inverts P[Delta < s] <= 2 n^2 s / (sigma sqrt(2 pi)).
    ok = all(abs(2 * n ** 2 * (2 * n * bv_radius(n)) / math.sqrt(2 * math.pi) - EPS)
             < 1e-15 for n in (4, 16, 200))
    check("Beier-Vocking radius has failure bound eps", ok)

    print("fig6 selftest:", "PASS" if failures == 0 else f"{failures} FAILURES")
    return failures


def main():
    if "--selftest" in sys.argv:
        sys.exit(1 if _selftest() else 0)
    ns, radii = load_fig5()
    lo = np.array([np.quantile(r, BAND[0]) for r in radii])
    hi = np.array([np.quantile(r, BAND[1]) for r in radii])
    print(f"{'n':>5} {'M':>5} {'guar':>10} {'q05':>10} {'guar/q05':>9} "
          f"{'fail':>6} {'guar/BV':>9}")
    ok = True
    for a, n in enumerate(ns):
        g, r = guarantee(int(n)), radii[a]
        fail = float(np.mean(r < g))
        se = math.sqrt(EPS * (1 - EPS) / len(r))
        ok &= fail <= EPS + 3 * se
        print(f"{int(n):>5} {len(r):>5} {g:>10.3e} {lo[a]:>10.3e} {g / lo[a]:>9.3f} "
              f"{fail:>6.3f} {g / bv_radius(int(n)):>9.1f}")
    print(f"fig6: realized failure at the guarantee within eps + 3 SE: "
          f"{'OK' if ok else 'VIOLATION'}")
    write_csv(ns, lo, hi)


if __name__ == "__main__":
    main()
