# StabilityRadius

**Start with [Paper.lean](StabilityRadius/Paper.lean).** It states every part of the eleven numbered theorem, lemma and corollary statements in M. P. Friedlander, "Smoothed analysis of stability radii over 0/1 polytopes", 2026, [arXiv:2611.01584](https://arxiv.org/abs/2611.01584). Docstrings explain differences in form or generality and identify statements by their numbers in version 2 of that preprint.

[Dictionary.lean](StabilityRadius/Dictionary.lean) maps notation to Lean definitions and provides checked recaps. [Supplement.lean](StabilityRadius/Supplement.lean) contains selected unnumbered displays and applications. [Cited.lean](StabilityRadius/Cited.lean) inventories the literature inputs supplied as explicit hypotheses.

The declarations below are in `StabilityRadius.Paper`.

| Statement | Title | Lean declarations | Cited hypotheses |
| --- | --- | --- | --- |
| Lemma 2.1 | Hamming identities | `lem_hamming_identities`, `lem_hamming_identities_sphere` | none |
| Lemma 2.2 | Stability radius and distance to non-uniqueness | `lem_nonuniqueness_distance_formula`, `lem_nonuniqueness_distance_radius`, `lem_nonuniqueness_distance_adjacent`, `lem_nonuniqueness_distance_weakSharp` | none |
| Corollary 2.3 | Gap and radius | `cor_gap_radius` | none |
| Lemma 2.4 | Radius regions and quadratic exactness | `lem_margin_forms` | none |
| Theorem 3.1 | Uniform lower tail for the stability radius | `thm_probably_exact` | none |
| Lemma 3.2 | Gaussian radius identity | `lem_margin_identity` | none |
| Corollary 3.3 | Random base costs and anisotropic noise | `cor_random_base`, `cor_random_base_gaussian` | none |
| Corollary 3.4 | Radius tail and prescribed confidence | `cor_fixed_confidence_i`, `cor_fixed_confidence_ii` | none |
| Corollary 3.5 | Stability radius with vanishing failure probability | `cor_safe_scale_bound`, `cor_safe_scale_iff` | none |
| Corollary 4.1 | Extremal base costs and exponential limit | `cor_extremal_base_i`, `cor_extremal_base_ii_rate`, `cor_extremal_base_ii_limit`, `cor_extremal_base_ii_mean` | `Cited.GaussianLipschitzMGF` for part (ii) |
| Corollary 4.2 | Nearly neutral base costs | `cor_near_neutral_bound`, `cor_near_neutral_limit`, `cor_near_neutral_mean` | `Cited.GaussianLipschitzMGF` |

Conclusions taking a cited hypothesis are conditional on it. In particular, Corollary 4.1 (ii) and Corollary 4.2 require the Gaussian concentration input cited in their manuscript proofs.

The input names below are in `StabilityRadius.Cited`.

| Input | Source | Where used |
| --- | --- | --- |
| [GaussianLipschitzMGF](StabilityRadius/Cited/General.lean) | Boucheron, Lugosi and Massart, *Concentration Inequalities* (2013), Theorem 5.5 | Corollary 4.1 (ii), Corollary 4.2, centered sandwiches and sharpness applications |
| [MordantSegers](StabilityRadius/Cited/Assignment.lean) | Mordant and Segers, *Maxima and near-maxima of a Gaussian random assignment field* (2021), Theorem 2.3 | Assignment width asymptotic, survival limits, sharpness and mean threshold |
| [BeierVocking](StabilityRadius/Cited/General.lean) | Beier and Vöcking, *Typical properties of winners and losers in discrete optimization* (2006), Lemma 5 | Gaussian specialization in (1.5) |

With elan installed, run from this project directory:

```sh
lake exe cache get
lake build
lake env lean Audit.lean
```

`lean-toolchain` and `lake-manifest.json` pin the dependencies. The default build includes `Audit`. The explicit audit prints the axioms of all Paper declarations, checks every project declaration against `{propext, Classical.choice, Quot.sound}`, requires every Lean source under `StabilityRadius/` to be imported, and rejects references to the option for skipping kernel type checking.

Coverage includes all numbered statements and selected displays and applications for assignment, cubes and coordinate vectors. The spanning-tree row of Table 1, general matroid-base claims, unlisted literature comparisons, figures and empirical claims are outside the formalization. The zero-on-ties gap, covariance domination and survival-probability formulations are explained in the relevant docstrings.
