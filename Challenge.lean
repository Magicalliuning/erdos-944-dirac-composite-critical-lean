module

public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Data.Set.Card
public import Mathlib.Data.Nat.Prime.Defs

@[expose] public section

universe u

namespace SimpleGraph

variable {V : Type*} (G : SimpleGraph V)

def IsCriticalEdges (edges : Set (Sym2 V)) : Prop :=
  (G.deleteEdges edges).chromaticNumber < G.chromaticNumber

def Subgraph.IsCriticalVerts {G : SimpleGraph V} (verts : Set V) (G' : G.Subgraph) : Prop :=
  (G'.deleteVerts verts).coe.chromaticNumber < G'.coe.chromaticNumber

def Subgraph.IsCriticalVertex {G : SimpleGraph V} (v : V) (G' : G.Subgraph) : Prop :=
  G'.IsCriticalVerts {v}

def IsCritical (k : ℕ) : Prop := G.chromaticNumber = k ∧ ∀ v, (⊤ : G.Subgraph).IsCriticalVertex v

end SimpleGraph

namespace Erdos944

def SimpleGraph.IsErdos944 {V : Type u} (G : SimpleGraph V) (k r : ℕ) : Prop :=
  G.IsCritical k ∧ (∀ (edges : Set (Sym2 V)), G.IsCriticalEdges edges → r < edges.ncard)

theorem erdos_944.variants.dirac_conjecture.k_sub_one_not_prime (k : ℕ) (hk : 4 ≤ k)
    (h : ¬ (k - 1).Prime) : ∃ (V : Type u) (G : SimpleGraph V), Erdos944.SimpleGraph.IsErdos944 G k 1 := by
  sorry

end Erdos944
