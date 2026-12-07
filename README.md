# Quartic growth for first variations given by one moving residue

[![Lean proof checks](https://github.com/h-lu/single-residue-quartic/actions/workflows/lean-ci.yml/badge.svg?branch=main)](https://github.com/h-lu/single-residue-quartic/actions/workflows/lean-ci.yml)

**Haibo Lu · Shanghai Institute of Technology · Preprint v1.0.1 · 6 December 2026**

[Read the 10-page preprint](paper.pdf) · [Zenodo DOI](https://doi.org/10.5281/zenodo.24890298) · [Lean 4 formalization](formalization/README.md) · [Finite certificate](check.py) · [Expected replay output](expected.txt) · [File checksums](SHA256SUMS)

**Main result:** for the single-residue classes defined in the paper, quartic growth is sharp. A single moving pole produces nested hyperbolic limit cycles, and Lean 4 checks the upper and lower bounds of quartic order in Theorem 1.2.

## The question and the answer

A first-return displacement measures how far a perturbed orbit moves after one circuit. Its first variation is a function of the unperturbed orbit's energy. This paper asks how many zeros that function can have when, throughout a regular energy interval, it is a positive analytic multiple of one fixed real level of a single analytically marked moving residue.

In the class in Definition 1.1, with the paper's explicit degree budget for the field, rational one-form and first integral, the maximum zero count with multiplicity grows as **Θ(D⁴)** (Theorem 1.2). The upper bound is 4D³(D+1). For each sufficiently large D the lower construction yields quartically many simple zeros from one moving pole and, at sufficiently small nonzero perturbation, that many same-nest hyperbolic limit cycles of one polynomial field. Rational coefficients can be used. The paper does not assert a general Hilbert-number upper bound or optimize the leading constant.

## How the argument works

- **Upper bound (§2):** pair the marked pole with its complex conjugate and turn the residue level into a polynomial equation. A local intersection multiplicity records the order of a real zero; Bézout bounds the total multiplicity.
- **Construction (§§3–5):** arrange for the single marked pole to move across alternating directions as energy varies, then amplify the angular variation in the numerator. The lift realizes the required signs and the degree budget in a polynomial vector field.
- **Finite replay (§6):** in a degree-24 field, at a specified nonzero perturbation, the certificate proves opposite return-displacement signs at the endpoints of an explicit bracket, exactly one fixed point on that bracket, and a multiplier in (0,1). This is a finite-instance check, not the all-degree proof or a claim about orbits elsewhere.
- **Regularization (§7):** a positive regularization preserves selected cycles in the indicated regime, while the displayed exact single-residue representation generally changes.

## Machine-checked results in Lean 4

**Theorem 1.2 is formalized in Lean 4.** The proof covers both versions of the single-residue class and establishes quartic-order lower and upper bounds. The lower bound counts actual same-nest hyperbolic limit cycles, not merely zeros of the first variation.

The numbered supporting results are also covered, including Proposition 3.2 for arbitrary parameter degree. In the separate degree-24 example of §6, Lean verifies an actual isolated attracting limit cycle at the stipulated perturbation ε = 2⁻⁷⁵⁰. The formalization does not cover the §7 regularization discussion or every unnumbered argument.

[Proof map and replay commands](formalization/README.md) · [Lean sources](formalization/SingleResidueQuartic/) · [Pinned project](formalization/lean-toolchain)

GitHub Actions replays the pinned Lean proofs and checks the expected axiom records. The badge above links to the run history.

## Reproduce the Python finite certificate

From the root, with Python (tested on 3.14.4), install the two pinned dependencies in a virtual environment, then run:

```sh
python3 -m pip install -r requirements.txt
python3 -B check.py > replay.txt
diff -u expected.txt replay.txt
sha256sum -c SHA256SUMS
```

Keep Python assertions enabled. The PDF also embeds the same `check.py`; Poppler's `pdfdetach -savefile check.py -o check.py paper.pdf` extracts it if you only have the PDF.

## Rebuild the PDF

Run `python3 -m pip install -r requirements-build.txt`, then `make pdf`. This also needs NumPy and Matplotlib (pinned in that file), DejaVu Serif, and a TeX installation with latexmk, pdfLaTeX, AMS-LaTeX, Latin Modern, geometry, graphicx, microtype and hyperref. The rebuild produces a separate `build/paper.pdf` without replacing the published copy. To rerun both the build and finite certificate, use `make replay`.

## Related preprints

The paper compares the mechanism and its scope with [Lundberg's preprint](https://arxiv.org/abs/2612.01169v1), the [two-edge quartic construction](https://doi.org/10.5281/zenodo.24739282), and the [single-edge waterdrop construction](https://doi.org/10.5281/zenodo.24818843). These are lower-bound comparisons, not instances of the upper bound without matching Definition 1.1.

**Version note:** v1.0.1 adds the author, date and an AI-use declaration (OpenAI GPT-6.2) to the PDF. The mathematical text, figures, references and certificate are unchanged.

**Suggested citation:** Haibo Lu, *Quartic growth for first variations given by one moving residue*, preprint, v1.0.1 (2026). [Zenodo DOI](https://doi.org/10.5281/zenodo.24890298).
