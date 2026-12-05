"""Annotation anchors for the pgfplots figures in ../figures/*.tex.

Reads the plot CSVs in figs/ and writes figs/anchors.tex: one \\def per point where a
leader line meets a curve, and the spread end-label heights of Figure 4.1(a).  The
figures then compute nothing.  Standard library only; rerun after fig6, fig7 or fig8.
"""

import csv
import math
from pathlib import Path

FIGS = Path(__file__).resolve().parent / "figs"


def load(name):
    with open(FIGS / name, newline="", encoding="utf8") as f:
        return list(csv.DictReader(f))


def first_at_least(rows, key, x0, col):
    """Value of `col` at the first row whose `key` is at least x0."""
    return next(float(r[col]) for r in rows if float(r[key]) >= x0)


def at(rows, key, x0, col):
    return next(float(r[col]) for r in rows if float(r[key]) == x0)


def spread(ys, gap):
    """Label heights at least `gap` apart, as close to `ys` as possible."""
    order = sorted(range(len(ys)), key=lambda i: ys[i])
    out = [ys[i] for i in order]
    for _ in range(200):
        for i in range(1, len(out)):
            if out[i] - out[i - 1] < gap:
                mid = (out[i] + out[i - 1]) / 2
                out[i - 1], out[i] = mid - gap / 2, mid + gap / 2
    res = [0.0] * len(ys)
    for k, i in enumerate(order):
        res[i] = out[k]
    return res


def main():
    curves, band = load("fig6_curves.csv"), load("fig6_band.csv")
    win, bases = load("fig8_window.csv"), load("fig7_bases.csv")
    d = {}
    # Figure 3.1
    d["TolSimY"] = math.sqrt(at(band, "n", 32, "q05") * at(band, "n", 32, "q95")) * 3
    d["TolGuarY"] = first_at_least(curves, "n", 48, "guarantee")
    d["TolBvY"] = first_at_least(curves, "n", 32, "bv")
    # Figure 5.1
    d["GapSimY"] = at(win, "n", 48, "delta_q95") * 1.1
    d["GapGuarY"] = 4 * first_at_least(curves, "n", 16, "guarantee")
    d["WinSimY"] = at(win, "n", 128, "ratio_q95") * 1.05
    # Figure 4.1(a): the bound's leader, and the end labels of the seven curves
    d["BoundX"] = first_at_least(bases, "x", 5.2, "x")
    d["BoundY"] = first_at_least(bases, "x", 5.2, "bound")
    names = ["additive", "planted 0.5", "planted 1", "planted 2", "anti-planted",
             "dense ×1", "dense ×3"]
    macros = ["Add", "PrefA", "PrefB", "PrefC", "Pen", "DenseA", "DenseB"]
    ends = [float(bases[-1][k]) for k in names]
    # Two label sets, in decades between neighbours: Lab for \scriptsize labels
    # and LabWide for \footnotesize ones.
    logs = [math.log10(y) for y in ends]
    d["Xmax"] = float(bases[-1]["x"])
    for m, y, yl, yw in zip(macros, ends, spread(logs, 0.2), spread(logs, 0.25)):
        d[f"End{m}"] = y
        d[f"Lab{m}"] = 10**yl
        d[f"LabWide{m}"] = 10**yw
    lines = ["% Written by experiments/fig_anchors.py; do not edit."]
    lines += [f"\\def\\anchor{k}{{{v:.6e}}}" for k, v in d.items()]
    (FIGS / "anchors.tex").write_text("\n".join(lines) + "\n", encoding="utf8")
    print(f"wrote {FIGS / 'anchors.tex'} ({len(d)} anchors)")


if __name__ == "__main__":
    main()
