# Rational Quadratic Multipliers and Sum-of-Squares Lengths for the Robinson Sextic

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24735762.svg)](https://doi.org/10.5281/zenodo.24735762)

**Haohe Chen** · Independent Researcher · 2 December 2026

For the fixed Robinson sextic $R$, this paper classifies every homogeneous rational quadratic multiplier $q_Q(X)=X^TQX$ for which $q_QR$ is a finite sum of rational polynomial squares. The proofs also determine individual square budgets in several families. [Read the paper (PDF)](paper/robinson-sextic-sos-lean4.pdf) · [LaTeX source](paper/main.tex) · [Theorem-to-Lean audit](AUDIT.md)

## Main results

1. For every symmetric $3\times3$ rational matrix $Q$, the product $q_QR$ is SOS in $\mathbb Q[x,y,z]$ exactly when $\mathrm{tr}Q\ge0$ and $2\mathrm{tr}(Q^2)\le(\mathrm{tr}Q)^2$. Equality, singular matrices and the zero multiplier are included. [Cone target](lean/PureMathNicheDiscovery/Target.lean)
2. Conjugating $Q$ by a rational $U$ with $U^TU=I$ preserves every budget for the fixed $R$. On $Q=\lambda\mathrm{diag}(a^2,b^2,c^2)$ with $\lambda,a,b,c>0$ rational, at most $k$ squares suffice exactly when $k\ge4$ and $\lambda(a+b+c)(-a+b+c)(a-b+c)(a+b-c)$ is a sum of at most $k-4$ rational squares. For each positive even integer $n$, the multiplier $x^2+n^2y^2+n^2z^2$ gives minimum eight. [Budget target](lean/DeepDiveExpansionFollowup3/Target.lean)
3. Let $M$ and $C$ be the Motzkin and cyclic Choi–Lam sextics. Every budget for $q_QM$ agrees with that for $q_QR$, and every budget for $q_QC$ agrees with that for $q_{\tau Q}R$. Here $\tau$ fixes the diagonal and sends $(Q_{yz},Q_{zx},Q_{xy})$ to $(Q_{xy},Q_{yz},Q_{zx})$. All three families share the unrestricted trace test. Write $N(v)=(v^Tv)I-vv^T$. At most three rational squares suffice for $q_QM$ exactly when $Q=N(v)$ for rational $v$, and for $q_QC$ exactly when $\tau Q=N(v)$. On $Q=N(v)$, $\det(\tau Q)=C(v)$ and both three-square tests hold on the coordinate axes and the four projective body diagonals, including the zero normal before projectivizing. At $(x-y)^2+2z^2$ the two minima are **3 for Motzkin** and **4 for cyclic Choi–Lam**. [Transfer target](lean/DeepDiveExpansionFollowup7/Target.lean)

The pre-lock searches compare the results with Reznick's real diagonal criterion, Saunderson's trace-free pencil, and the real and rational Gram literature. Each search record and its limits are linked in the [audit](AUDIT.md#literature-and-scope-of-the-novelty-search).

## Reproduce the Lean verification

Install Lean's toolchain manager `elan` and Git. Run the following in the directory containing `lakefile.toml`. The toolchain file selects Lean 4.36.0. The manifest pins Mathlib to `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` and fixes all transitive package revisions.

```sh
lake exe cache get
lake build
lake env lean lean/PureMathNicheDiscovery/Verify.lean
lake env lean lean/DeepDiveExpansionFollowup3/Verify.lean
lake env lean lean/DeepDiveExpansionFollowup7/Verify.lean
```

Each verifier exits successfully and reports the transitive axioms `[propext, Classical.choice, Quot.sound]`. The third verifier prints a module-private name and wraps the axiom list across lines. Each `Verify.lean` imports the corresponding proof. The default build includes all definition, sanity, target and proof files. [Full transcript and line counts](AUDIT.md#verification-record)

## Reproduce the polynomial computations

With Python 3.13 in a virtual environment, install the versions used in the audit and run the scripts from this repository root. The first script uses CLARABEL to locate numerical endpoints and then checks the reconstructed certificates exactly. These scripts are optional for the Lean build.

```sh
python -m pip install numpy==2.5.5 sympy==1.14.0 cvxpy==1.9.4 clarabel==0.11.1 z3-solver==5.4.1.0
python lean/PureMathNicheDiscovery/explore.py
python lean/DeepDiveExpansionFollowup3/explore.py
python lean/DeepDiveExpansionFollowup7/explore.py
```

The entry points recover the Gram matrices, check the scalar reduction and denominator obstruction, and enumerate small rational-length examples. The shared rational Gram helper is included in [scripts/sos_toolkit.py](scripts/sos_toolkit.py).

## Rebuild the PDF

With pdfLaTeX and a standard TeX Live installation, run the two passes in `paper/`. The output is `main.pdf`. The checked distribution copy is [robinson-sextic-sos-lean4.pdf](paper/robinson-sextic-sos-lean4.pdf).

```sh
cd paper
pdflatex -interaction=nonstopmode -halt-on-error main.tex
pdflatex -interaction=nonstopmode -halt-on-error main.tex
cp main.pdf robinson-sextic-sos-lean4.pdf
```

## Citation and license

Cite the preprint as Haohe Chen, *Rational Quadratic Multipliers and Sum-of-Squares Lengths for the Robinson Sextic* (2026). The paper and accompanying repository are distributed under the MIT license. [Citation metadata](CITATION.cff) · [Zenodo metadata](.zenodo.json) · [License](LICENSE)
