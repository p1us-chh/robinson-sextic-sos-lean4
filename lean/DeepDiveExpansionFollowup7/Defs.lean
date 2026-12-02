module

public import DeepDiveExpansionFollowup3.Defs

@[expose] public section

namespace DeepDiveExpansionFollowup7

open MvPolynomial PureMathNicheDiscovery

/-- Motzkin's homogeneous ternary sextic in the same variables as the Robinson sextic. -/
noncomputable def motzkin : TernaryPolynomial :=
  let x : TernaryPolynomial := X 0
  let y : TernaryPolynomial := X 1
  let z : TernaryPolynomial := X 2
  x ^ 4 * y ^ 2 + x ^ 2 * y ^ 4 + z ^ 6 - 3 * x ^ 2 * y ^ 2 * z ^ 2

/-- The cyclic ternary Choi–Lam sextic, with the order x → y → z → x fixed. -/
noncomputable def cyclicChoiLam : TernaryPolynomial :=
  let x : TernaryPolynomial := X 0
  let y : TernaryPolynomial := X 1
  let z : TernaryPolynomial := X 2
  x ^ 4 * y ^ 2 + y ^ 4 * z ^ 2 + z ^ 4 * x ^ 2 - 3 * x ^ 2 * y ^ 2 * z ^ 2

/-- Cycle the mixed matrix entries (yz,zx,xy) to (xy,yz,zx), fixing the diagonal. -/
def cycleMixed (q : QuadraticMultiplier) : QuadraticMultiplier :=
  ⟨q.xx, q.yy, q.zz, q.xy, q.yz, q.zx⟩

/-- For the column v = (i,j,k), the matrix of this quadratic is (vᵀv)I − vvᵀ. -/
def normalMultiplier (i j k : ℚ) : QuadraticMultiplier :=
  ⟨j ^ 2 + k ^ 2, i ^ 2 + k ^ 2, i ^ 2 + j ^ 2, -j * k, -k * i, -i * j⟩

/-- For a nonzero normal these are the three coordinate axes and the four projective
body diagonals of the cube. The origin is included for the zero multiplier. -/
def axisOrBodyDiagonal (i j k : ℚ) : Prop :=
  (i = 0 ∧ j = 0) ∨ (j = 0 ∧ k = 0) ∨ (k = 0 ∧ i = 0) ∨
    (i ^ 2 = j ^ 2 ∧ j ^ 2 = k ^ 2)

/-- The multiplier cone expressed directly in its six rational entries. -/
def inMultiplierCone (q : QuadraticMultiplier) : Prop :=
  0 ≤ q.trace ∧ 2 * q.traceOfSquare ≤ q.trace ^ 2

end DeepDiveExpansionFollowup7
