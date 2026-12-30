# Fields of definition and finite detection of local parameters

**[Read the paper (PDF)](LocalParameters.pdf)** · [TeX source](paper/main.tex) · [Lean source index](formal/MODULES.md) · [Verification and scope](supplement/Research-status.md)

**tongxuanzhe** · Research preprint · 31 December 2026

Two abelian threefolds over the rational numbers have the same untwisted Euler polynomial at 2. Every twist of dimension below six with rational inertia trace gives identical Euler factors, conductors and local constants for the pair. One complex test of dimension three distinguishes them. A rational test of dimension six gives the two polynomials

$$
1-2T^3+8T^6 \qquad\text{and}\qquad 1+5T^3+8T^6.
$$

The first local parameter requires three copies to admit a model over the rationals. The second admits a model with one copy.

## What the paper proves and what it assumes

- **Theorem A** prescribes finitely many local descent multiplicities on a single hyperelliptic Jacobian with full symplectic similitude monodromy. The construction determines exactly when several copies descend to a given number field.
- **Theorem B** recovers a pure parameter of fixed weight and rank from bounded-rank Artin tests with a specified field of inertia traces.
- **Theorem C** realizes the sharp bounds on a family of dyadic examples. It computes the thresholds after arbitrary finite extensions of the local field.
- **Sections 6–7** give a conditional Brauer identity for supercuspidal transfers and analyze the graded crystalline comparison it requires. **Section 8** treats reconstruction over number fields. **Section 9** spells out additional analytic hypotheses for deductions about zeros.

The paper is unrefereed. It does not establish the full motivic Riemann hypothesis. The formal checks concern specified steps. All three main proofs are given in ordinary mathematical language. Research, writing and code preparation used AI assistance.

## Reproduction

### Check the distribution

From the repository root, using Python 3.10 or newer, run

```sh
python -B tools/verify.py
```

This compares the published file digests, the source index, the recorded axiom reports and both dependency ledgers. The checks use the standard library. After editing files, use `--working-copy` to skip comparison to the original digests. To recompute the two numerical examples and compare every row with the records, run

```sh
python -m pip install -r computations/requirements.txt
python -B tools/verify.py --examples
```

The [Jacobi calculation](computations/check_jacobi.py) uses an unramified ring modulo the square of the residue prime. The [dyadic calculation](computations/check_thresholds.py) counts points and checks residual inertia orbits. The expected reports are [21 Jacobi cases](computations/jacobi_run.txt) and [220 nontrivial orbit cases plus the point counts](computations/threshold_run.txt).

### Check the four core Lean files

The [Lake configuration](formal/lakefile.toml) pins Mathlib. With Lean's toolchain manager and Git available, use the following commands from the repository root. Fetching the Mathlib cache on a new machine can be substantial.

```sh
cd formal
lake update
lake exe cache get
lake build LocalIndex TwistSeparation
lake env lean LocalIndexAudit.lean
lake env lean TwistSeparationAudit.lean
```

Compare the output with [IndexAx.out](formal/records/IndexAx.out) and [RotationAx.out](formal/records/RotationAx.out). Appendix C explains the inputs to each calculation. The [research directory](formal/research) contains 98 additional modules. Eleven transitively require external project environments. They are intentionally outside the default Lake build. The [verification record](supplement/Research-status.md) identifies the statement interface containing placeholder dependencies and records which checks were completed.

### Typeset the paper

The five pages of Lean listings are included as a generated [PDF asset](paper/assets/lean-listings.pdf). A TeX installation with XeLaTeX, TeX Gyre Pagella, Latin Modern and the packages named in the preamble suffices to compile the article. From the repository root run

```sh
cd paper
xelatex -no-shell-escape -interaction=nonstopmode -halt-on-error main.tex
xelatex -no-shell-escape -interaction=nonstopmode -halt-on-error main.tex
```

The resulting `paper/main.pdf` is the article with the listings. If a core source changes, regenerate the listings first with `python tools/build_listings.py` from the root, using ReportLab 4.4 or later. The script reads installed fonts. Set `LEAN_MONO` and `LEAN_SYMBOL` to suitable TrueType files on systems without the Windows defaults. It checks the original line ranges, so a change in source length requires a pagination adjustment.

## Citation and provenance

tongxuanzhe. *Fields of definition and finite detection of local parameters*. Research preprint, 31 December 2026. See [CITATION.cff](CITATION.cff), [source acknowledgements](supplement/Sources.md) and the [release digests](SHA256SUMS).
