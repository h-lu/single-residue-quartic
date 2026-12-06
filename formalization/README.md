# Lean 4 formalization

This directory contains the machine-checked companion to Haibo Lu's [preprint v1.0.1](../paper.pdf) ([Zenodo](https://doi.org/10.5281/zenodo.24890298)). The reference snapshot used during formalization is retained under [reference/](reference/). The mathematical blocks underlying the results below were compared against the published v1.0.1 text.

## What is proved

| Manuscript result | Lean entry point |
| --- | --- |
| Theorem 1.2: quartic order in the genuine and relaxed single-residue classes | [`Lower.genuine_quartic_growth` and `Lower.relaxed_quartic_growth`](SingleResidueQuartic/LowerGrowth.lean) |
| Lower construction: actual nested hyperbolic limit cycles, not just zeros of the first variation | [`exists_frozen_quartic_cycles`](SingleResidueQuartic/LowerQuarticCycles.lean) and [count asymptotics](SingleResidueQuartic/LowerCountLimit.lean) |
| Proposition 2.1: multiplicity and disjoint sign-changing-interval counts | [Multiplicity bound](SingleResidueQuartic/UpperBound.lean) and [sign-change bound](SingleResidueQuartic/UpperSignChanges.lean) |
| Lemma 3.1 and Proposition 3.2: trace lift and physical transfer for arbitrary parameter degree | [Trace lift](SingleResidueQuartic/LowerTraceLift.lean) and [`Lower.polynomial_moving_oval_transfer`](SingleResidueQuartic/LowerPolynomialOval.lean) |
| Lemma 4.1: marked root branch and oscillating readout | [Root branch](SingleResidueQuartic/LowerBranch.lean), [readout](SingleResidueQuartic/LowerReadout.lean) and [finite witness](SingleResidueQuartic/LowerMilestone.lean) |
| §6: degree-24 example at the literal perturbation ε = 2⁻⁷⁵⁰ | [`Finite24.fixed24_isolated_attracting_cycle`](SingleResidueQuartic/Finite24Cycle.lean) |

For every sufficiently large integer degree, the construction gives one rational-coefficient polynomial family whose fields have that exact degree and quartically many genuine nested hyperbolic cycles for every sufficiently small positive perturbation. The upper bound applies to the class defined in the paper (via reference-orbit hypotheses in Lean), not to all planar polynomial vector fields. The exponent, rather than the leading constant, is optimal. Not every unnumbered argument is formalized; in particular, the §7 regularization discussion is outside this companion's scope.

## Replay

Install [elan](https://github.com/leanprover/elan) and use Bash, Git, Python 3 and the standard SHA-256 utilities. The [toolchain file](lean-toolchain) pins Lean 4.36.0; the [Lake manifest](lake-manifest.json) pins all dependencies. Run the following **from this directory**:

```sh
sha256sum -c SHA256SUMS
bash replay-r11.sh
bash replay-r12.sh
```

The first replay includes the main theorem and the degree-24 certificate; it calls the earlier proof replays in sequence. The second checks the arbitrary-degree transfer in Proposition 3.2 and the sign-changing-interval clause of Proposition 2.1. The checks compile the Lean sources, replay the listed proof modules with `leanchecker`, run the regression files, and compare the resulting axiom reports with the [expected records](audit/). The audited declarations use only Lean's standard `propext`, `Classical.choice`, and `Quot.sound`. The first replay can take substantial time on a clean machine; dependency checkout may require internet access. Keep the supplied manifest unchanged for a pinned replay.

The `vendor/` subdirectories retain their upstream license notices and source provenance: [PaperLib](vendor/paperlib/PROVENANCE.md), [PlanarDynamics](vendor/planar/PROVENANCE.md).
