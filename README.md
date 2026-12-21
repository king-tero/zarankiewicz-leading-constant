# Improving the leading constant in the Zarankiewicz problem

Bernardo Quintero

[![Verify the article package](https://github.com/king-tero/zarankiewicz-leading-constant/actions/workflows/verify.yml/badge.svg)](https://github.com/king-tero/zarankiewicz-leading-constant/actions/workflows/verify.yml)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25502447.svg)](https://doi.org/10.5281/zenodo.25502447)

**DOI:** [`10.5281/zenodo.25502447`](https://doi.org/10.5281/zenodo.25502447) · **certXiv:** [certxiv:2612.00152](https://certxiv.org/abs/certxiv:2612.00152) · **Author:** Bernardo Quintero ([ORCID: 0009-0001-4667-150X](https://orcid.org/0009-0001-4667-150X))

[Article and supplement](charlier-with-supplement.pdf) · [Article](charlier.pdf) · [Guide to the Lean proof](supplement.pdf)

How dense can a zero-one matrix be if every $t$ rows have fewer than $s$ ones in common? For fixed $t\ge 4$ and $s\ge t+2$, the paper rules out asymptotic equality in [Füredi's bound](https://doi.org/10.1017/S0963548300001814) for square matrices. Writing $L=s-t+3$, we prove

$$
z(n,n;t,s)\le (L-\sqrt L)^{1/t}n^{2-1/t}
          +O_{t,s}(n^{2-2/t}).
$$

The previous coefficient was $(L-2)^{1/t}$. The same change improves [Nikiforov's spectral bound](https://arxiv.org/abs/0903.5350). For ordinary graphs the edge coefficient is half the matrix coefficient. In the rectangular convention the forbidden submatrix has **$t$ rows and $s$ columns**.

## Reading the paper

Fix $t-2$ rows and restrict the remaining rows to the columns they share. The new sets may have different sizes. Lemma 3 controls the total size of this family by centring each row at its own mean. Theorem 4 averages the resulting inequality over the fixed rows.

Proposition 6 takes advantage of integral intersection sizes. For $K_{4,7}$ it lowers the coefficient from $\sqrt 2$ to less than $1.369576$. The cubic, the two quintics and the relevant moment thresholds come from [Kraaijevanger's work on absolute monotonicity](https://doi.org/10.1007/BF01389477). Sections 4–6 explain why strict positivity of the Charlier coefficients lets us transfer those thresholds to matrices and graphs. Optimality statements refer to the indicated polynomial tests. The sharp extremal constant for $K_{4,7}$ remains open.

## What is formalized

The [Lean sources](lean/Zara.lean) give a second proof of the leading coefficients. For every fixed coefficient strictly larger than the stated bound, they give the corresponding eventual inequality. For rectangles, $n$ and $m/n^{1-1/t}$ must both be sufficiently large. The article proves the quantitative errors, the general operator estimate, the higher-degree results and the limits of the method by hand.

| Statement | Entry point in `Zara` |
|---|---|
| Rectangular, graph and spectral leading coefficients | `zarankiewicz`, `turan`, `spectral` |
| Strict comparison with the old coefficient | `strict_improvement` |
| Integer cubic for all stated parameters | `integer_refinement` |
| Rational bound for the case $K_{4,7}$ | `four_seven_all` |

Start with the [printed definitions and statements](validation/report/statements.txt). The [replay guide](validation/README.md) describes the 51 exported targets, their dependencies, the external checkers and the negative controls.

## Reproduction

Run these commands at the repository root with Bash, GNU coreutils, Python 3 and zstd. The numerical verifier uses only the Python standard library and exact rational arithmetic.

~~~bash
set -euo pipefail
sha256sum --strict -c SHA256SUMS
python3 -B -O verify.py | diff -u verify.log -
mkdir -p results
zstd -dc validation/r34.1.ndjson.zst > results/r34.1.ndjson
(cd results && sha256sum -c ../validation/export.sha256)
python3 -B validation/coverage.py results/r34.1.ndjson validation/targets.txt \
  | diff -u validation/report/coverage.log -
~~~

The [workflow](.github/workflows/verify.yml) runs the lightweight checks on pushes and pull requests. The Lean build is available by manual dispatch. The external kernel checks have separate [instructions](validation/README.md).

To rebuild the PDFs, use pdfLaTeX with Latin Modern, AMS, geometry, booktabs, microtype and hyperref. Install `pypdf==7.4.1` in your Python environment for the merge. The archived PDFs used pdfTeX 1.40.28. Other installations can produce different bytes.

~~~bash
set -euo pipefail
export SOURCE_DATE_EPOCH=1797724800 FORCE_SOURCE_DATE=1 TZ=UTC
for name in charlier supplement
do
  for pass in 1 2 3
  do
    pdflatex -file-line-error -no-shell-escape -interaction=nonstopmode -halt-on-error "$name.tex"
  done
done
python3 combine.py
~~~

## Disclosure and license

The author used AI in the research, Lean formalization, verification and writing of this work.

[Apache License 2.0](LICENSE)
