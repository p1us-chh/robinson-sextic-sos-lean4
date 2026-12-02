# Rational quadratic multipliers of the Robinson sextic

- **Status**: `OPEN_REFINEMENT`
- **Domain** — Pure mathematics, real algebraic geometry and exact sums of squares
- **Date checked** — 2026-12-02 (Asia/Shanghai)

## The proposed refinement

Fix the ternary Robinson sextic

$$R(x,y,z)=x^6+y^6+z^6-\sum_{i\ne j}x_i^4x_j^2+3x^2y^2z^2,$$

where $(x_1,x_2,x_3)=(x,y,z)$. For every symmetric rational $3\times3$ matrix $Q$, put $v=(x,y,z)^T$, $q=v^TQv$, $T=\operatorname{tr}Q$, and $D=T^2-2\operatorname{tr}(Q^2)$. The proposed classification is

$$qR\text{ is a finite sum of squares in }\mathbb Q[x,y,z]
\quad\Longleftrightarrow\quad T\ge0\ \text{and}\ D\ge0.$$

All six entries vary independently. The equivalence includes singular matrices and equality on the boundary. Lean uses Mathlib's `IsSumSq` directly on the polynomial ring.

## Literature and synonym searches

Reznick classified **diagonal** quadratic multipliers of the Motzkin, Robinson and Choi–Lam sextics over the reals. For the Robinson form his triangle condition gives exactly $D\ge0$ on the nonnegative diagonal slice. He also describes Robinson's earlier diagonal calculation on p. 273 of the 1973 paper. The new question keeps $R$ fixed and admits all three cross terms. Diagonalizing $Q$ changes the sextic in general. For example, $R(1,0,0)=1$ and $R(3/5,4/5,0)=49/625$ at two rational unit vectors. The comparison with the 1973 calculation uses Reznick's account. [Reznick, final page](https://www.ams.org/proc/2005-133-10/S0002-9939-05-07879-2/S0002-9939-05-07879-2.pdf#page=5)

I searched under *Robinson sextic*, *Robinson form/polynomial*, *Schur sextic*, *quadratic multiplier*, *Hilbert–Artin denominator*, *Gram spectrahedron*, *off-diagonal multiplier*, *Heron/triangle condition*, and *first derivative relaxation of the PSD cone*. Web searches combined these names with sums of squares, trace, Frobenius norm and rational coefficients. MathOverflow's search for `Robinson sextic multiplier` returned no items. Google Scholar presented a verification page. An OpenAlex forward-citation search on Reznick supplied 30 titles for screening. [OpenAlex citing works](https://api.openalex.org/works?filter=cites:W1584486196&per_page=100)

The following queries used `uv run python scripts/novelty_probe.py`. Quoted phrases are single arguments. Multiple arguments are combined with AND.

| Source | Queries | Findings |
| --- | --- | --- |
| arXiv | `"uniform denominators" Hilbert` | Two results, Reznick and Guo–Kaltofen–Zhi. The latter develop degree obstructions for Hilbert–Artin representations and give examples in four and five variables. [Guo–Kaltofen–Zhi](https://arxiv.org/abs/1203.0253) |
| arXiv | `"Robinson polynomial"`, `"Robinson form" "sums of squares"` | The first returned Brüser–Kummer on determinantal representations and an unrelated Gale–Robinson paper. The second returned Ghasemi–Kuhlmann on mean-polynomial certificates. [Brüser–Kummer](https://arxiv.org/abs/2412.02319) · [Ghasemi–Kuhlmann, §5](https://arxiv.org/html/2608.22739v1#S5) |
| arXiv | `"Robinson sextic"`, `Robinson multiplier sextic`, `Schur sextic multiplier`, `"quadratic multipliers" "sums of squares"` | Each strict metadata query returned zero. The positive hits above and full-text searches cover papers indexed under other terminology. |
| Zenodo | `"Robinson polynomial"`, `"Robinson sextic"`, `"Robinson form"` | The first returned Brüser–Kummer's computational supplement. Each of the other two returned Kriebel's obstruction for sums of squares modulo a tangency ideal. [Computational supplement](https://zenodo.org/records/16924807) · [Tangency-ideal result](https://zenodo.org/records/23333002) |
| Zenodo | `Robinson multiplier sextic`, `sextic "quadratic multiplier"`, `Robinson "sums of squares" Lean` | Each returned zero records. No matching Lean upload surfaced. |

The trace inequalities themselves have prior art in convex algebraic geometry. For $P=TI-2Q$, the first two elementary symmetric functions of the eigenvalues of $P$ are $T,D$. Saunderson's Theorem 2 gives a matrix representation of this derivative relaxation. The identification of the Robinson multiplier problem with that matrix cone is the specific refinement proposed here. [Saunderson, Theorem 2](https://arxiv.org/html/1707.09150)

## Exact exploration and the OEIS fingerprint

`uv run python lean/PureMathNicheDiscovery/explore.py` starts from all 15 quartic monomials. Evaluation at ten rational projective zeros has rank 10. All 15 pairwise products with repetition of the five resulting basis quartics are linearly independent in degree eight. Matching all 45 octic coefficients therefore gives a unique rational Gram matrix $G(Q)$ in this basis. The script checks the polynomial identity and $4\det G=\det(Q)D$. For $h=(u,v,w,s,t)$ it also verifies

$$2h^TG(Q)h=\operatorname{tr}(P Y^2),\qquad
Y=\begin{pmatrix}t&u&-v\\u&w-t&s\\-v&s&-w\end{pmatrix}.$$

Here $Y$ runs through every traceless symmetric matrix. Comparing the highest and lowest homogeneous parts of a sum of squares over an ordered field forces each nonzero summand of the octic to be the square of a homogeneous quartic. Each quartic then vanishes at the ten zeros. A rational positive semidefinite Gram matrix yields rational squares by rational square completion and Lagrange's four-square theorem on its positive rational weights.

All 31 principal minors agreed with the proposed criterion for all **15,625** matrices with diagonals in $[-1,3]$ and off-diagonals in $[-2,2]$ (integer entries, 587 accepted). With diagonal $(2,2,2)$ and common off-diagonal $t$, CLARABEL located endpoints $-1,1$. The script reconstructed rational Gram matrices of ranks 3 and 4 respectively and re-expanded both square decompositions exactly. With diagonal $(4,4,4)$ and common off-diagonal 3, the multiplier is positive definite but an integer vector gives $h^TGh=-6$.

For a sequence fingerprint, fix diagonal $(n,n,n)$ and count ordered integral off-diagonal triples for which $G$ is positive semidefinite. Three principal $2\times2$ minors bound each coordinate by $n$ in absolute value, so the enumeration is exhaustive for each slice.

| OEIS probe input | Exact terms |
| --- | --- |
| Count, $n=1,\ldots,7$ | `1,27,81,179,341,619,925` |
| Count minus one | `0,26,80,178,340,618,924` |
| First differences | `26,54,98,162,278,306` |

The repository's `oeis` probe was run on all three inputs. OEIS returned HTTP 200 with JSON `null` each time, which the probe could not parse. The official text API reported “No results.” for all three. A contiguous-term search of all 402,218 entries in the official stripped file dated 2026-12-01 also found zero matches. [Count query](https://oeis.org/search?fmt=text&q=1,27,81,179,341,619,925) · [Shifted query](https://oeis.org/search?fmt=text&q=0,26,80,178,340,618,924) · [Difference query](https://oeis.org/search?fmt=text&q=26,54,98,162,278,306) · [OEIS data](https://oeis.org/stripped.gz)

There is a meaningful **subsequence match**. The cone slice predicts $d^2+e^2+f^2\le\lfloor 3n^2/4\rfloor$. Direct ball counts at squared radii $0,3,6,12,18,27,36$ reproduce all seven values. The unmodified probe returned A117609 on the positive control `1,7,19,27,33,57,81`. That entry counts ordinary lattice points in a ball. The research question is what makes these counts arise from rational SOS multipliers of $R$. [OEIS A117609](https://oeis.org/A117609)

## Formal libraries and problem repositories

- **Mathlib v4.36.0** at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. The local `mathlib` probe returned zero lines for `(?i)robinson.{0,20}(form|sextic|polynomial)|(quartic|sextic|polynomial).{0,15}robinson|reznick|choi.lam`. A control search located `IsSumSq` and the homogeneous-polynomial definitions. [Mathlib sums of squares](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Ring/SumsOfSquares.lean)
- **DeepMind formal-conjectures**. In 2,218 Lean files, case-insensitive searches found zero occurrences of Robinson or the multiplier phrases. The Hilbert 17 file treats general rational-function representations and Hilbert's degree/dimension classification. The Reznick hit is a Pythagoras-number reference. [Hilbert 17 at the scanned revision](https://github.com/google-deepmind/formal-conjectures/blob/b95b16ced8e2afdb809f0f4ce26f54d78ed680e5/FormalConjectures/HilbertProblems/17.lean)
- **PhysLean / Physlib**. In 1,710 Lean files, the 15 Robinson occurrences were operator-algebra references. Reznick, Hilbert 17 and the multiplier phrases returned zero. [Scanned Physlib revision](https://github.com/leanprover-community/physlib/tree/74dc1613b0d09d41deea6675c12799c51872b503)
- **Erdős Problems**. The site's own search returned zero results for each of `Robinson sextic`, `quadratic multiplier`, and `Reznick`. [Sextic search](https://www.erdosproblems.com/search/Robinson%20sextic) · [Multiplier search](https://www.erdosproblems.com/search/quadratic%20multiplier)

## Verdict

The searches located the real diagonal classification, the abstract matrix cone and the lattice-point sequence. They located no publication or Lean formalization identifying the **entire rational quadratic multiplier cone of the fixed Robinson sextic** by the two trace inequalities. This is a search-based open refinement. The exact computations and the matrix identity support selecting it for formal proof in Phase B.
