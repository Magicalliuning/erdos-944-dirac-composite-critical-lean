# Vertex-Critical Graphs Without Critical Edges for Composite k - 1 (Lattanzio 2002)

Pure-Mathlib Lean 4 formalization of `Erdos944.erdos_944.variants.dirac_conjecture.k_sub_one_not_prime` from [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/944.lean).

## Overview

Unconditional pure-Mathlib Lean 4 formalization of Erdos944.erdos_944.variants.dirac_conjecture.k_sub_one_not_prime: for every k >= 4 with k - 1 composite, there exists a k-vertex-critical graph with no critical edge (Lattanzio 2002).

## Proof Summary

Explicit circulant-complement construction on ULift (ZMod (4*a*b + 1)) for k - 1 = a * b (a, b >= 2) with connection set {+-1, +-(2a-1), +-2a, +-(2a+1)}, proving independence number 4, explicit (ab)-coloring of G - v, and non-existence of 5-cliques after adding any single non-edge.

## Verification

- Toolchain: `leanprover/lean4:v4.35.0`
- Mathlib revision: `56a005855ea17e0b0958f73ec801ae140b0a1679`
- Permitted axioms: `propext`, `Quot.sound`, `Classical.choice`

```bash
lake build
./scripts/verify-comparator.sh
```
