# Smoothed analysis of stability radii over 0/1 polytopes

[![Lean](https://github.com/MPF-Optimization-Laboratory/26Friedlander-ZeroOneStability/actions/workflows/lean.yml/badge.svg)](https://github.com/MPF-Optimization-Laboratory/26Friedlander-ZeroOneStability/actions/workflows/lean.yml)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24851696.svg)](https://doi.org/10.5281/zenodo.24851696)

This repository accompanies the paper

> Michael P. Friedlander, *Smoothed analysis of stability radii over 0/1
> polytopes*, 2026. [arXiv:2611.01584](https://arxiv.org/abs/2611.01584)

It contains a Lean 4 formalization of the paper's theorems, lemmas, and corollaries,
and the code and data that produce its figures.

## Summary

A linear program over a polytope can tolerate small changes to its costs and
still return a solution of the original problem. The *stability radius* is the
size of the largest change in the costs that leaves the optimal vertex in place.
Classical sensitivity analysis obtains the radius only after the solution is computed.
This paper instead provides _a priori_ bounds. 

The setting is linear optimization over a polytope whose vertices are 0/1
vectors, which includes shortest paths, spanning trees, matchings, assignments.

## Contents

| Folder | Contents |
| --- | --- |
| [`lean/`](lean/) | Lean 4 + Mathlib formalization. Start with [`lean/README.md`](lean/README.md) and `lean/StabilityRadius/Paper.lean`. |
| [`experiments/`](experiments/) | Python scripts that compute the simulated radii and gaps, with their cached results in `experiments/data/`. |
| [`figures/`](figures/) | pgfplots sources of the paper's figures, the data they plot (`figures/data/`), and rendered copies (`figures/rendered/`). |

Theorem, equation and figure numbers in this repository refer to the arXiv
version of the paper, linked above.

## Check the Lean proofs

Install [elan](https://github.com/leanprover/elan), which reads the toolchain
version from `lean/lean-toolchain`. Then:

```sh
cd lean
lake exe cache get     # download Mathlib's compiled files
lake build             # check every proof
lake env lean Audit.lean
```

The formalization establishes the following:

- The paper's numbered theorems, lemmas and corollaries are stated in
  `StabilityRadius/Paper.lean` and proved in Lean 4 with Mathlib.
- No proof uses `sorry`, and the development depends only on Lean's three
  standard axioms (`propext`, `Classical.choice`, `Quot.sound`). `Audit.lean`
  checks this for every declaration in the project.
- Results that the paper cites from the literature are not formalized. Each
  one enters as an explicit hypothesis of the statements that use it. Among
  the numbered statements, only part (ii) of Corollary 4.1 and Corollary 4.2
  take such a hypothesis: the Gaussian concentration inequality of Boucheron,
  Lugosi and Massart (*Concentration Inequalities*, Theorem 5.5). Two more
  enter the supplementary statements: the width asymptotic of Mordant and
  Segers for the assignment problem, and the isolating lemma of Beier and
  Vöcking. `lean/README.md` lists all three with their sources.

A machine-checked proof establishes that a Lean statement follows from its
hypotheses. Establishing the fidelity of each Lean transcription to the paper's
statement requires a manual check; `lean/README.md` maps one to the other.

## Reproduce the figures

You need [uv](https://docs.astral.sh/uv/) for the Python scripts, and a TeX
distribution with pgfplots, `latexmk` and poppler's `pdftoppm` for the
figures.

```sh
make -C experiments    # rebuild figures/data/ from the cached results
make -C figures        # typeset the figures and render figures/rendered/
```

`make -C experiments` reads the cached simulation results in
`experiments/data/` and takes a few seconds. To recompute everything from the
random seeds, run `make -C experiments force`; the largest job computes the
radius of about fourteen thousand assignment instances, each by a bisection
over assignment solves, and takes much longer. Each script's
docstring describes its method, its seeds, and the brute-force checks it runs
against enumeration for small $n$.

## How to cite

The paper:

```bibtex
@misc{Friedlander2026StabilityRadii,
  author = {Friedlander, Michael P.},
  title  = {Smoothed analysis of stability radii over 0/1 polytopes},
  year   = {2026},
  eprint = {2611.01584},
  archivePrefix = {arXiv},
}
```

This repository (formalization, code and data): use the metadata in
`CITATION.cff`, or GitHub's "Cite this repository" button.
Release v1.0.0 is archived on Zenodo as
[doi:10.5281/zenodo.24851697](https://doi.org/10.5281/zenodo.24851697);
[doi:10.5281/zenodo.24851696](https://doi.org/10.5281/zenodo.24851696)
resolves to the latest release.



## Licence

Code (Lean, Python, and the TeX sources of the figures) is released under the
[Apache License 2.0](LICENSE). Text, rendered figures and data are released
under [Creative Commons Attribution 4.0](LICENSE-CC-BY-4.0). Both ask that you
credit the author when you reuse the material.

## Use of AI tools

The author used Claude (Anthropic) to propose and test proof strategies, to
look for errors in proofs, to write and run the code for the computations in
the figures, and to copyedit and proofread the manuscript. The author used
Claude and GPT models (OpenAI) to write and check the Lean formalization. The
author verified the proofs, read the cited works, tested the code, and takes
full responsibility for all content.

## Contact

Michael P. Friedlander, University of British Columbia,
<https://friedlander.io>. Corrections and questions are welcome as GitHub
issues.
