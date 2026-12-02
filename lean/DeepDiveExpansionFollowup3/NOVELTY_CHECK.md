# Rational square lengths for quadratic multiples of the Robinson sextic

- **Status**: `OPEN_REFINEMENT`
- **Domain** — Pure mathematics, real algebraic geometry and arithmetic of quadratic forms
- **Date checked** — 2026-12-02, Asia/Shanghai

## The proposed result

Let \(R\) be the ternary Robinson sextic. For \(p\) in \(\mathbb Q[x,y,z]\), write \(S_k(p)\) when \(p\) is a sum of at most \(k\) polynomial squares over \(\mathbb Q\). Use the same convention for a rational scalar, with summands in \(\mathbb Q\). In particular \(S_0(p)\) means \(p=0\). The target has three clauses. [Definitions](Defs.lean) · [Lean statement](Target.lean)

1. For every rational symmetric matrix \(Q\), rational orthogonal \(U\) and budget \(k\), \(S_k((x^TU^TQUx)R)\) is equivalent to \(S_k((x^TQx)R)\). Only the quadratic multiplier is conjugated.
2. Let \(\lambda,a,b,c\) be positive rationals and set \(H=(a+b+c)(-a+b+c)(a-b+c)(a+b-c)\). Then
   \[
   S_k\!\left(\lambda(a^2x^2+b^2y^2+c^2z^2)R\right)
   \quad\Longleftrightarrow\quad k\ge4\ \land\ S_{k-4}(\lambda H).
   \]
   A degenerate triangle has minimum four. For a strict triangle the minimum is four plus the scalar length. A negative \(H\) excludes every budget.
3. For **every positive even integer \(n\)**, \((x^2+n^2y^2+n^2z^2)R\) has minimum **eight** rational polynomial squares. These primitive integral multipliers have distinct eigenvalue ratios as \(n\) varies.

The five initial wins gave seven-fermion chiral lines, the rank-four fermion interval, the spin-parity optimum, a Hückel cycle-count counterexample, and the full rational Robinson multiplier cone. The subsequent verified deep dives classified a two-parameter chiral locus, obtained an arbitrary-rank minimum recurrence, and characterized labelled Majorana weight budgets. I selected the Robinson result because its certificate determines a rational quadratic form on five variables. That structure yields an exact minimum throughout a family and an infinite set attaining eight. The earlier proposition asks only whether some finite sum exists. [Marathon report](../../runs/MARATHON_REPORT.md) · [Verified Robinson target](../PureMathNicheDiscovery/Target.lean)

## Closest prior art

| Source | Established result relevant to this target |
| --- | --- |
| Reznick, *On the absence of uniform denominators in Hilbert's 17th problem*, final section | For the Motzkin, Robinson and Choi–Lam sextics, the real SOS condition for a multiplier with diagonal \(a^2,b^2,c^2\) is exactly \(H\ge0\). He credits Robinson's earlier calculation for general diagonal coefficients on p. 273 of the 1973 paper. The triangle criterion and its factorization are prior art. The account of the 1973 calculation here is from Reznick. [Paper, p. 5](https://arxiv.org/pdf/math/0306163#page=5) |
| Blekherman, Dunbar and Sinn, *Pythagoras Numbers for Ternary Forms* | Every real ternary SOS octic admits five squares. In our strict-triangle family the Gram form has rank five, so the real minimum is five even for the examples with rational minimum eight. [Paper](https://arxiv.org/abs/2410.17123) |
| Chua, Plaumann, Sinn and Vinzant, *Gram Spectrahedra*, Lemma 1.6 | A rational positive semidefinite Gram matrix yields a rational polynomial SOS. Their four-square construction gives an upper bound of four times the matrix rank. [Lemma 1.6](https://arxiv.org/pdf/1608.00234#page=5) |
| Saunderson, *A spectrahedral representation of the first derivative relaxation of the positive semidefinite cone*, Theorems 1–2 | Gives the trace-zero symmetric-matrix pencil used below. Its covariance under orthogonal conjugation supplies the linear algebra for the first clause. [Theorems 1–2](https://arxiv.org/html/1707.09150) |

### Search coverage

All four modes were invoked with `uv run python scripts/novelty_probe.py`. Web queries crossed *Robinson form / Schur sextic*, *quadratic multiplier / Hilbert–Artin denominator*, *rational Gram factorization / Pythagoras number / minimum SOS length*, *Heron product / rational triangle*, and *orthogonal conjugacy / trace-zero pencil*.

- **arXiv.** The strict queries `"Robinson polynomial" squares`, `"Robinson sextic" length` and `Robinson Heron squares` each returned zero. `"uniform denominators" Hilbert` returned Reznick and Guo–Kaltofen–Zhi on degree obstructions. `"Pythagoras numbers" "ternary forms"` found Blekherman–Dunbar–Sinn. `"Gram spectrahedra" rational` returned Vill on Hilbert functions. Full-text web searches located the Gram and trace-pencil papers above. The MathOverflow API returned no items for `Robinson sextic multiplier`. The Scholar query `"Robinson sextic" "squares" length` supplied no extractable titles. [Degree obstructions](https://arxiv.org/abs/1203.0253) · [Vill](https://arxiv.org/abs/2304.02332)
- **Zenodo.** `"Robinson polynomial"` returned Brüser and Kummer's computational supplement for positive determinantal representations. `"Robinson sextic"` returned Kriebel's tangency-ideal counterexample. `Robinson "quadratic multiplier"` and `"Robinson sextic" "rational length"` each returned zero. [Determinantal supplement](https://zenodo.org/records/16924807) · [Tangency-ideal record](https://zenodo.org/records/23333002)
- **Mathlib.** The local v4.36.0 queries `(?i)Robinson.sextic|Robinson.polynomial|ternary.sextic|multiplier.cone|Pythagoras.number` and `(?i)Heron.{0,30}(octic|rational.squares)|Robinson.{0,24}(sextic|multiplier)|square.length.*multiplier` each found zero lines. A positive control located `Nat.sum_four_squares`. [Four-square theorem](https://github.com/leanprover-community/mathlib4/blob/v4.36.0/Mathlib/NumberTheory/SumFourSquares.lean)
- **Open-problem repositories.** Searches of 2,218 Lean files in Formal Conjectures and 1,710 in PhysLean/Physlib found no matching Robinson sextic/form/polynomial, quadratic multiplier, or Heron–octic/squares phrase. Formal Conjectures contains the general Hilbert 17 problem. The Erdős catalog metadata covered 1,221 numbered entries with no match. The live Erdős searches for `Robinson sextic` and `quadratic multiplier` both returned zero results. [Formal Conjectures snapshot](https://github.com/google-deepmind/formal-conjectures/tree/b95b16ced8e2afdb809f0f4ce26f54d78ed680e5) · [Physlib snapshot](https://github.com/leanprover-community/physlib/tree/74dc1613b0d09d41deea6675c12799c51872b503) · [Erdős catalog](https://github.com/teorth/erdosproblems/blob/602f474596d89c7b6cf731f7ad9b5e893871d406/data/problems.yaml) · [Erdős sextic search](https://www.erdosproblems.com/search/Robinson%20sextic)

## Exact arithmetic behind the formulation

An SOS for a nonzero homogeneous octic over \(\mathbb Q\) consists of homogeneous quartics after zero summands are removed. Comparing the least and greatest occurring homogeneous degrees gives this directly because a sum of squares vanishes identically over \(\mathbb Q\) only when every summand does. Each quartic vanishes at the ten rational projective zeros of \(R\). Evaluation at those points has rank ten on the fifteen quartic monomials. The fifteen pairwise products of a basis of the remaining five quartics are linearly independent. Consequently, every \(k\)-square decomposition gives a factorization \(G_Q=B^TB\) of the **same** five-by-five matrix by a \(k\)-by-five rational matrix. Conversely each such factorization gives \(k\) quartic squares. This applies to arbitrary polynomial summands allowed by the target. [Gram reconstruction](../PureMathNicheDiscovery/explore.py)

In the reconstructed quartic basis the quadratic form has value \(\tfrac12\operatorname{tr}((\operatorname{tr}(Q)I-2Q)Y^2)\), where \(Y\) ranges linearly and bijectively over rational trace-zero symmetric matrices. Conjugating \(Y\) by \(U\) therefore gives a rational congruence between the two Gram matrices in clause 1. For the diagonal family, completing one square gives the rational congruence
\[
  G_Q \simeq \lambda\,\mathrm{diag}(1,1,1,1,H).
\]
The five-coordinate change has determinant of absolute value \(abc/2\), including when \(H=0\). Euler's four-square identity and Lagrange's theorem give a rational change taking \(\lambda I_4\) to \(I_4\). In any \(k\)-row factor the first four columns are then orthonormal. Successive rational reflections take them to the first four coordinate vectors, fixing the preceding vectors at each step. The fifth column lies in the remaining \(k-4\) coordinates and has squared norm \(\lambda H\). Conversely, append any scalar witness there. This proves the arithmetic reduction on paper and explains the separate condition \(k\ge4\). [Explicit change and checks](explore.py)

For \(a=1,\ b=c=n\), \(H=4n^2-1\). At even \(n\) it is \(7\bmod 8\). Clearing denominators in a putative rational three-square expression and dividing by the common gcd would give a primitive solution of \(x^2+y^2+z^2\equiv7d^2\bmod 8\). No such residue tuple has an odd entry. Four squares suffice by Lagrange. On the equilateral ray, scales \(1/3,2/3,1,7/3\) instead leave scalar remainders \(1,2,3,7\) and attain lengths five, six, seven and eight. [Scalar obstruction](https://cmjpapers.math.cas.cz/full/72/4/cmj72_4_15.pdf#page=2)

## Reproduction and OEIS

Run `uv run python lean/DeepDiveExpansion/explore.py --followup3`. SymPy reconstructs the Gram matrix by coefficient matching, checks the diagonal change symbolically, and re-expands nine rational certificates of lengths four through eight. It checks a tenth certificate for an off-diagonal multiplier and recovers scalar witnesses from the nine padded certificates after mixing their summands. For the reflection identity it checks all six independent multiplier coefficients on a \(9\times9\) interpolation grid. After denominators are cleared the identity has degree at most eight in each normal parameter, so this grid determines it. Z3 rules out the primitive residue tuples modulo eight. The Lean sanity file independently checks two exact polynomial certificates and a nontrivial rotation. [Solver](explore.py) · [Sanity checks](SanityCheck.lean)

For the first sequence, count unordered primitive strict integer triangles \(1\le a\le b\le c\le h\) for which the unscaled octic has minimum eight. The second uses the minimum for \((1,h,h)\). The solver computed both through \(h=9\) before querying OEIS. It used exact scalar square decompositions and the classical one-, two- and three-square obstructions. The counts at \(h=9\) by lengths \(5,6,7,8\) were \(3,10,30,31\).

| Fingerprint | Values for \(h=1,\ldots,9\) | Values minus one | First differences |
| --- | --- | --- | --- |
| Count with minimum eight | `0,1,2,5,7,12,16,26,31` | `-1,0,1,4,6,11,15,25,30` | `1,1,3,2,5,4,10,5` |
| Isosceles minimum | `7,8,7,8,7,8,7,8,7` | `6,7,6,7,6,7,6,7,6` | `1,-1,1,-1,1,-1,1,-1` |

All six lists were passed to `novelty_probe.py oeis`. The three triangle-count queries returned HTTP 200 with JSON `null`, which the probe could not parse. The official OEIS text endpoint independently returned “No results.” for each. The three isosceles queries each returned ten records on the first page. A064289 (Recamán sequence height), A049108 (totient iteration), and A033999 (alternating signs) illustrate the short periodic matches. [Count](https://oeis.org/search?fmt=text&q=0,1,2,5,7,12,16,26,31) · [Shift](https://oeis.org/search?fmt=text&q=-1,0,1,4,6,11,15,25,30) · [Differences](https://oeis.org/search?fmt=text&q=1,1,3,2,5,4,10,5) · [A064289](https://oeis.org/A064289) · [A049108](https://oeis.org/A049108) · [A033999](https://oeis.org/A033999)

## Verdict

I found no earlier statement of the exact rational budget equivalence for these Robinson octics, the fixed-sextic symmetry at each rational square budget, or the primitive even family with minimum eight. Priority remains a search-based assessment. The verified multiplier cone, the real triangle criterion, and the scalar sum-of-squares theorems are established inputs. Phase B must supply the Lean proof of the universal statement. [Formal target](Target.lean)
