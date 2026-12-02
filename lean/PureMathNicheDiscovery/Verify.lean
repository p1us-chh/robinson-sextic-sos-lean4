module

public import PureMathNicheDiscovery.Target
import PureMathNicheDiscovery.Proof

open PureMathNicheDiscovery

/-- Audit the full equivalence obtained from the solution. -/
public theorem puremathnichediscovery_verified (q : QuadraticMultiplier) :
    IsSumSq (q.polynomial * robinson) ↔ 0 ≤ q.trace ∧ 2 * q.traceOfSquare ≤ q.trace ^ 2 :=
  solution q

#print axioms puremathnichediscovery_verified
