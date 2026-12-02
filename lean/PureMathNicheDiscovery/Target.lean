module

public import PureMathNicheDiscovery.Defs

@[expose] public section

namespace PureMathNicheDiscovery

/-- Classify every rational quadratic multiplier of the Robinson sextic, including the boundary.
The squares in `IsSumSq` are polynomials in ℚ[x,y,z], with any finite number of summands. -/
def PureMathNicheDiscoveryTarget : Prop :=
  ∀ q : QuadraticMultiplier, IsSumSq (q.polynomial * robinson) ↔
    0 ≤ q.trace ∧ 2 * q.traceOfSquare ≤ q.trace ^ 2

end PureMathNicheDiscovery
