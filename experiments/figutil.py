"""Figure plumbing: style activation, compute-and-cache, CLI flags."""

from __future__ import annotations

import hashlib
import json
import pathlib
import sys

import numpy as np

HERE = pathlib.Path(__file__).resolve().parent
DATA = HERE / "data"
FIGS = HERE / "figs"
# Optional matplotlib style for the diagnostic plots; used if present.
STYLE = HERE / "publication.mplstyle"

# Okabe-Ito, matching the bundled style's cycle (black first).
OKABE_ITO = ["#000000", "#E69F00", "#56B4E9", "#009E73",
             "#F0E442", "#0072B2", "#D55E00", "#CC79A7"]


def setup_style():
    import matplotlib.pyplot as plt
    if STYLE.exists():
        plt.style.use(str(STYLE))
    return plt


def flags():
    return dict(pilot="--pilot" in sys.argv, force="--force" in sys.argv)


def config_hash(config: dict) -> str:
    return hashlib.sha256(json.dumps(config, sort_keys=True).encode()).hexdigest()[:16]


def load_or_compute(name: str, config: dict, compute, force: bool = False) -> dict:
    """npz cache keyed by config hash; compute() returns a dict of arrays."""
    DATA.mkdir(exist_ok=True)
    path = DATA / f"{name}.npz"
    h = config_hash(config)
    if path.exists() and not force:
        with np.load(path, allow_pickle=False) as z:
            if z.get("config_hash") is not None and str(z["config_hash"]) == h:
                return {k: z[k] for k in z.files}
    out = compute()
    out["config_hash"] = np.str_(h)
    np.savez_compressed(path, **out)
    return out


def load_cached(name: str, config: dict) -> dict:
    """Read a cache written by another script; refuse (never recompute) if it
    is missing or its config hash differs."""
    path = DATA / f"{name}.npz"
    if path.exists():
        with np.load(path, allow_pickle=False) as z:
            if str(z["config_hash"]) == config_hash(config):
                return {k: z[k] for k in z.files}
    raise SystemExit(f"{path} is missing or stale; regenerate it with its own script")


def save_fig(fig, name: str):
    FIGS.mkdir(exist_ok=True)
    path = FIGS / name
    fig.savefig(path)
    print(f"wrote {path}")
