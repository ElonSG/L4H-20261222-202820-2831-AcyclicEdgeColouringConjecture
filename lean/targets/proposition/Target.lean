import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.SimpleGraph.Finite

def acyclicEdgeColouring {V : Type} (G : SimpleGraph V) {k : ℕ}
    (f : Sym2 V → Fin k) : Prop :=
  (∀ u v w : V, G.Adj u v → G.Adj u w → v ≠ w → f s(u, v) ≠ f s(u, w)) ∧
  (∀ (v : V) (p : G.Walk v v), p.IsCycle → 3 ≤ (p.edges.map f).toFinset.card)

def wishpool_target_prop : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
    ∃ f : Sym2 V → Fin (G.maxDegree + 2), acyclicEdgeColouring G f
