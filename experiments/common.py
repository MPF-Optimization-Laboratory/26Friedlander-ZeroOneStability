"""Shared helpers for the figure scripts: seeding and assignment solves.

Every random instance is drawn from numpy's default_rng seeded with
[SEED0, fig_id, n, instance], so each script regenerates the same instances.
"""

from __future__ import annotations

import math

import numpy as np
from scipy.optimize import linear_sum_assignment

SEED0 = 20260717


def rng_for(fig_id: int, n: int, instance: int) -> np.random.Generator:
    return np.random.default_rng([SEED0, fig_id, n, instance])


def hungarian(C: np.ndarray) -> tuple[np.ndarray, float]:
    """Optimal permutation (row i -> column perm[i]) and its cost."""
    rows, cols = linear_sum_assignment(C)
    perm = np.empty(C.shape[0], dtype=np.int64)
    perm[rows] = cols
    return perm, float(C[rows, cols].sum())


def gap(C: np.ndarray, perm: np.ndarray, opt_cost: float) -> float:
    """Optimality gap Delta(C) via n forbidden-edge re-solves."""
    n = C.shape[0]
    best = np.inf
    for i in range(n):
        C2 = C.copy()
        C2[i, perm[i]] = np.inf
        _, cost2 = hungarian(C2)
        best = min(best, cost2 - opt_cost)
    return float(best)


def delta_fn(n: int) -> float:
    """delta(n) = sqrt(log n / (2n)) + 1/(8 n^2): a closed-form upper bound on
    one minus the bound of (3.1) at t = n^{-3/2} and sigma = 1."""
    return math.sqrt(math.log(n) / (2 * n)) + 1.0 / (8 * n * n)
