# Audit of the rational Robinson multiplier paper

Haohe Chen · 2 December 2026

## Statement correspondence

The three numbered theorems in [the paper](paper/main.tex) follow the three locked targets in order. The tables identify each target, its proof, and the exact theorem on which the verifier runs `#print axioms`. The symbols `V₁`, `V₂` and `V₃` in the second table abbreviate the verifier names as written inside their respective files. The first two verifier declarations are public. The third is module-private, and its full printed name appears in the verification transcript below.

| Key | Target file and declaration | Proof file and declaration | Verifier file and declaration |
| --- | --- | --- | --- |
| V₁ | [Target.lean](lean/PureMathNicheDiscovery/Target.lean) · `PureMathNicheDiscovery.PureMathNicheDiscoveryTarget` | [Proof.lean](lean/PureMathNicheDiscovery/Proof.lean) · `PureMathNicheDiscovery.solution` | [Verify.lean](lean/PureMathNicheDiscovery/Verify.lean) · `puremathnichediscovery_verified` |
| V₂ | [Target.lean](lean/DeepDiveExpansionFollowup3/Target.lean) · `DeepDiveExpansionFollowup3.DeepDiveExpansionFollowup3Target` | [Proof.lean](lean/DeepDiveExpansionFollowup3/Proof.lean) · `DeepDiveExpansionFollowup3.solution` | [Verify.lean](lean/DeepDiveExpansionFollowup3/Verify.lean) · `deepdiveexpansionfollowup3_verified` |
| V₃ | [Target.lean](lean/DeepDiveExpansionFollowup7/Target.lean) · `DeepDiveExpansionFollowup7.DeepDiveExpansionFollowup7Target` | [Proof.lean](lean/DeepDiveExpansionFollowup7/Proof.lean) · `DeepDiveExpansionFollowup7.solution` | [Verify.lean](lean/DeepDiveExpansionFollowup7/Verify.lean) · `deepdiveexpansionfollowup7_verified` |

In the table, $q_Q=X^TQX$, $T=\operatorname{tr}Q$, $D=T^2-2\operatorname{tr}(Q^2)$, and $\mathcal K$ means $T\ge0$ and $D\ge0$. Every $Q$ ranges over **all six** rational entries of a symmetric $3\times3$ matrix. $S_k$ uses a family indexed by `Fin k`, with zero padding. Polynomial summands are arbitrary elements of $\mathbb Q[x,y,z]$. Scalar summands are elements of $\mathbb Q$. Unrestricted SOS means a finite sum with no prescribed bound. A least budget is an attained minimum in $\mathbb N$.

| Paper | Verified projection | Exact hypotheses and conclusion |
| --- | --- | --- |
| 1 | `V₁ q` | Every `q : QuadraticMultiplier`. `IsSumSq (q.polynomial * robinson)` iff $0\le T$ and $2\operatorname{tr}(Q^2)\le T^2$. Includes $Q=0$, singular $Q$, and $D=0$. |
| 2(a) | `V₂.1 q U hU k` | Every $Q$, every $U\in\mathbb Q^{3\times3}$ satisfying exactly $U^TU=I$, every $k\in\mathbb N$. $S_k(q_{U^TQU}R)\iff S_k(q_QR)$. The variables of $R$ stay fixed. |
| 2(b) | `V₂.2.1 scale a b c hs ha hb hc k` | $\lambda,a,b,c\in\mathbb Q$ with $\lambda,a,b,c>0$ separately, and every $k\in\mathbb N$. For $Q=\lambda\operatorname{diag}(a^2,b^2,c^2)$, $S_k(q_QR)\iff 4\le k\ \land\ S_{k-4}(\lambda H(a,b,c))$. `k - 4` is natural subtraction. No triangle assumption. |
| 2(c) | `V₂.2.2 n hn he` | Every `n : ℕ` with `0 < n` and `Even n`. For `diagonalMultiplier 1 1 n n` the set of feasible polynomial budgets for $q_QR$ has least element $8$. |
| 3(a) | `(V₃.1 q n).1` and `(V₃.1 q n).2` | Every $Q$ and every $n\in\mathbb N$. $S_n(q_QM)\iff S_n(q_QR)$ and $S_n(q_QC)\iff S_n(q_{\tau Q}R)$. Only the three mixed entries are cycled, in the order specified below. |
| 3(b) | `(V₃.2.1 q).1` and `(V₃.2.1 q).2` | Every $Q$. `IsSumSq` of $q_QM$ iff $Q\in\mathcal K$, and `IsSumSq` of $q_QC$ iff $Q\in\mathcal K$. Both tests use the original $Q$. |
| 3(c) | `(V₃.2.2.1 q).1` and `(V₃.2.2.1 q).2` | Every $Q$. $S_3(q_QM)\iff\exists v\in\mathbb Q^3,\ Q=N(v)$ and $S_3(q_QC)\iff\exists v\in\mathbb Q^3,\ \tau Q=N(v)$. Equality is of actual matrices. $v=0$ is allowed. |
| 3(d) | `(V₃.2.2.2.1 i j k).1` and `(V₃.2.2.2.1 i j k).2` | Every $v=(i,j,k)\in\mathbb Q^3$, with $Q=N(v)$. $\det(\tau Q)=C(i,j,k)$ and $S_3(q_QC)$ iff two coordinates of $v$ vanish or $i^2=j^2=k^2$. The seven projective directions count only nonzero $v$. |
| 3(e) | `V₃.2.2.2.2.1` and `V₃.2.2.2.2.2` | Fixed `q := normalMultiplier 1 1 0`, hence $q_Q=(x-y)^2+2z^2$. `IsLeast` of the feasible budget set holds at $3$ for $q_QM$ and at $4$ for $q_QC$. |

The conventions above were checked against the following definitions.

- `PureMathNicheDiscovery.QuadraticMultiplier` stores `xx, yy, zz, yz, zx, xy`. Its `polynomial` doubles each mixed matrix entry. `traceOfSquare` counts the squares of the three mixed entries twice. `TernaryPolynomial` is `MvPolynomial (Fin 3) ℚ`. [Definitions](lean/PureMathNicheDiscovery/Defs.lean)
- `DeepDiveExpansionFollowup3.SumOfSquaresWithin` is defined over a commutative semiring by `∃ f : Fin k → R, p = ∑ i, (f i) ^ 2`. The targets instantiate it in the two rings specified above. `heron a b c` is $(a+b+c)(-a+b+c)(a-b+c)(a+b-c)$. [Definitions](lean/DeepDiveExpansionFollowup3/Defs.lean)
- `DeepDiveExpansionFollowup7.cycleMixed` takes $(Q_{yz},Q_{zx},Q_{xy})$ to $(Q_{xy},Q_{yz},Q_{zx})$ and fixes the diagonal. `normalMultiplier` is $N(v)=(v^Tv)I-vv^T$. `cyclicChoiLam` has cyclic part $x^4y^2+y^4z^2+z^4x^2$. [Definitions](lean/DeepDiveExpansionFollowup7/Defs.lean)

Inside the second proof file, the three component lemmas are `conjugate_budget`, `diagonal_budget` and `even_minimum`. In the third proof file, `transfer`, `cone_transfer`, `three_criterion`, the pair `cycled_det` and `common_directions`, and `exact_lengths` supply parts (a) through (e), respectively.

The intermediate identities and examples in Section 3 explain these numbered results. In particular the Robinson three-square locus follows by composing 3(a) with 3(c), and the degenerate-triangle minimum in the positive diagonal family follows from 2(b) and $S_0(0)$. The displayed three- and four-square witnesses at $(1,1,0)$ also occur as explicit polynomial identities in the third module. [Certificate checks](lean/DeepDiveExpansionFollowup7/SanityCheck.lean)

## Literature and scope of the novelty search

Each pre-lock record is dated 2 December 2026 and classified `OPEN_REFINEMENT`. This is the selection status before proof. The recorded searches found no previous statement of the full fixed-form rational cone, the stated arithmetic budget reduction, or the budget transfers and rational normal loci in these targets. This assessment is limited to the indexes, terms and dates documented in those records.

| Pre-lock record | Closest result located | Scope of the refinement and sequence checks |
| --- | --- | --- |
| [Robinson cone](lean/PureMathNicheDiscovery/NOVELTY_CHECK.md) | Reznick gives the real diagonal triangle test for the three sextics and credits Robinson's earlier diagonal calculation. Saunderson gives the abstract trace-free pencil for a derivative relaxation. | Identification with multipliers of the fixed Robinson form, including mixed terms and the boundary over $\mathbb Q$. The equal-diagonal counts had no literal OEIS hit. They are a subsequence of the lattice-ball counts A117609. |
| [Rational budgets](lean/DeepDiveExpansionFollowup3/NOVELTY_CHECK.md) | Real ternary SOS octics need at most five squares by Blekherman, Dunbar and Sinn. Rational Gram realization and the four-square identity are established tools. | Conjugacy at each rational budget, a scalar test for positive scaled square-diagonals, and the infinite positive even family of length eight. Searches of the primitive-triangle count gave no exact match. Short alternating isosceles fingerprints gave many matches. |
| [Transfer and three squares](lean/DeepDiveExpansionFollowup7/NOVELTY_CHECK.md) | Reznick's diagonal feasibility test already applies across the three families. Choi, Lam and Reznick develop the Gram approach. | Transfer with the mixed-entry cycle at every budget, exact rational scale on the three-square loci, and their common normal directions. The primitive-normal counts transform into A175549 and differences into A007434. |

All three records give arXiv, Zenodo, OEIS and local Mathlib checks as well as searches of Formal Conjectures, the Erdős Problems catalog and PhysLean/Physlib. Google Scholar verification pages supplied no usable bibliography. In the third search arXiv's Atom endpoint returned HTTP 403 and the official web search supplied the results. Several OEIS JSON requests returned `null` and the records report follow-up text queries. Mathlib's dehomogenized Motzkin example establishes a different statement. Historical workspace links and solver invocations in the immutable records refer to the larger discovery project. The standalone commands are in the [README](README.md).

Reznick's final example records the real diagonal criterion and cites Robinson's 1973 computation on p. 273. Our attribution of that computation follows Reznick. Saunderson's Theorem 2 gives the matrix representation, and Chua, Plaumann, Sinn and Vinzant's Lemma 1.6 gives rational Gram realization. The paper credits both ingredients. [Reznick](https://arxiv.org/pdf/math/0306163#page=5) · [Saunderson](https://arxiv.org/abs/1707.09150) · [Chua et al.](https://arxiv.org/pdf/1608.00234#page=5) · [Choi, Lam and Reznick](https://www.math.ucdavis.edu/~deloera/MISC/LA-BIBLIO/trunk/ReznickBruce/choilamreznicksosrealgrammatrix.pdf) · [Blekherman, Dunbar and Sinn](https://arxiv.org/abs/2410.17123)

## Verification record

Physical lines include blank lines and comments. Each row counts only the five named Lean source files in the distributed module.

| Module | Defs | SanityCheck | Target | Proof | Verify | Total |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| `PureMathNicheDiscovery` | 48 | 79 | 15 | 430 | 13 | 585 |
| `DeepDiveExpansionFollowup3` | 39 | 60 | 23 | 690 | 13 | 825 |
| `DeepDiveExpansionFollowup7` | 43 | 77 | 37 | 687 | 10 | 854 |
| Total | 130 | 216 | 75 | 1,807 | 36 | 2,264 |

Source inspection covered all 15 Lean files. The scan found zero `sorry`, `admit` or custom `axiom` declarations, and zero occurrences of `unsafe`, `native_decide`, `Lean.trustCompiler` or the `extern` and `implemented_by` attributes. The pinned toolchain is `leanprover/lean4:v4.36.0`. The Mathlib revision in `lake-manifest.json` is `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.

The reproduction started with no artifact-local `.lake` directory. From this repository root, `lake exe cache get` fetched all nine dependency checkouts at the manifest revisions and decompressed the available Mathlib cache. The package's Lean search path contained only its own build, its dependency builds and the pinned toolchain. `lake build` compiled all twelve local roots, including every proof and sanity file. The following three `lake env lean lean/<module>/Verify.lean` invocations each exited with status 0. The axiom lists are transitive. Line wrapping below follows the third verifier.

```text
'puremathnichediscovery_verified' depends on axioms: [propext, Classical.choice, Quot.sound]
'deepdiveexpansionfollowup3_verified' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.lean.DeepDiveExpansionFollowup7.Verify.0.deepdiveexpansionfollowup7_verified' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

SHA-256 comparisons before and after the cache, build and verifier runs covered every distributed Lean file, all three novelty records, the toolchain, the Lake configuration and the manifest. All 21 digests matched. The five locked module files per directory also matched the original workspace lock records. The standalone Lake configuration defines this package's twelve roots.

All three distributed `explore.py` entry points ran to completion with the included `scripts/sos_toolkit.py`. The first recovered the five quartics and tested 15,625 integer multipliers. The second re-expanded nine diagonal certificates and checked the parity obstruction. The third tested 8,000 integer matrices for each of the two transferred families. An independent exact expansion in the paper's three bases checked every product identity, the printed determinants of the three quartic-product coefficient matrices (`det(KᵀK)`), the Heron change of coordinates, and both displayed witnesses. At the separating multiplier the indicated principal minors are 4 and 1. These calculations check the explanatory formulas. The universal statements are the three Lean verifiers above.

The following SymPy calculation reproduces the three integer independence certificates of Section 3.1, using its exact choice of basis and ordinary monomial coefficients.

```python
from itertools import combinations_with_replacement
from sympy import Matrix, Poly, factorint, symbols

x, y, z = symbols("x y z")
alpha, beta, gamma = x**2 - y**2, x**2 - z**2, y**2 - z**2
bases = {
    "R": [-x*y*alpha, -x*z*beta, alpha*(x**2 + y**2 - z**2),
          -y*z*gamma, gamma*(x**2 - y**2 - z**2)],
    "M": [z**4 - x**2*y**2, -y*z*beta, x*y*(gamma + beta), x*z*gamma, x*y*gamma],
    "C": [-x*z*gamma, y*z*alpha, y**2*beta - z**2*alpha, x*y*beta, y**2*beta],
}
exponents = [(i, j, 8-i-j) for i in range(9) for j in range(9-i)]
for name, basis in bases.items():
    products = [Poly(u*v, x, y, z) for u, v in combinations_with_replacement(basis, 2)]
    K = Matrix([[p.coeff_monomial(e) for p in products] for e in exponents])
    print(name, factorint((K.T * K).det()))
```

## Publication files

The final two pdfLaTeX passes succeeded. The final log contained zero errors, warnings or overfull/underfull box diagnostics. The six bibliography entries and all cross-references resolved. The eight-page PDF was rendered with Poppler and each page was inspected, including the quartic bases, the determinant table, the separating certificates and the Lean source table. The distribution copy is byte-identical to the compiled PDF. Its SHA-256 is `9d7dba61de11efe100186f602b980c0b44e36c355981b932e037591f2e6d63c9`. [Distributed paper](paper/robinson-sextic-sos-lean4.pdf)

The Zenodo metadata and CFF file passed local validation against the respective official JSON schemas. The title and author also agree with the embedded PDF metadata. The three Python entry points passed again in an isolated Python 3.13 environment using the versions listed in the README. [Zenodo schema](https://github.com/zenodo/zenodo/blob/master/zenodo/modules/deposit/jsonschemas/deposits/records/legacyrecord.json) · [CFF 1.2.0 schema](https://github.com/citation-file-format/citation-file-format/blob/1.2.0/schema.json)
