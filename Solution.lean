module

public import Erdos944DiracComposite
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Data.Set.Card
public import Mathlib.Data.Nat.Prime.Defs

@[expose] public section

universe u

namespace Erdos944

theorem erdos_944.variants.dirac_conjecture.k_sub_one_not_prime (k : ℕ) (hk : 4 ≤ k)
    (h : ¬ (k - 1).Prime) : ∃ (V : Type u) (G : SimpleGraph V), Erdos944.SimpleGraph.IsErdos944 G k 1 :=
  Erdos944DiracComposite.main k hk h

end Erdos944
