module

public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Data.Set.Card
public import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Card
import Mathlib.Tactic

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

end Erdos944

namespace Erdos944DiracComposite

open SimpleGraph Finset

/-! ### Part 1: Circulant base graph `H` on `ZMod (4 * a * b + 1)` and its complement `G` -/

private def inStep (a b : ℕ) (d : ZMod (4 * a * b + 1)) : Prop :=
  d = 1 ∨ d = -1 ∨
  d = ((2 * a - 1 : ℕ) : ZMod (4 * a * b + 1)) ∨ d = -((2 * a - 1 : ℕ) : ZMod (4 * a * b + 1)) ∨
  d = ((2 * a : ℕ) : ZMod (4 * a * b + 1)) ∨ d = -((2 * a : ℕ) : ZMod (4 * a * b + 1)) ∨
  d = ((2 * a + 1 : ℕ) : ZMod (4 * a * b + 1)) ∨ d = -((2 * a + 1 : ℕ) : ZMod (4 * a * b + 1))

private lemma inStep_neg {a b : ℕ} {d : ZMod (4 * a * b + 1)} (h : inStep a b d) :
    inStep a b (-d) := by
  unfold inStep at h ⊢
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

private lemma val_neg_of_pos {n : ℕ} [NeZero n] {x : ZMod n} (hx : 0 < x.val) :
    (-x).val = n - x.val := by
  have hne : x ≠ 0 := fun h => by rw [h, ZMod.val_zero] at hx; omega
  simp only [ZMod.neg_val, hne, ↓reduceIte]

private lemma inStep_iff_val {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b)
    (d : ZMod (4 * a * b + 1)) :
    inStep a b d ↔
      d.val = 1 ∨ d.val = 4 * a * b ∨
      d.val = 2 * a - 1 ∨ d.val = 4 * a * b + 2 - 2 * a ∨
      d.val = 2 * a ∨ d.val = 4 * a * b + 1 - 2 * a ∨
      d.val = 2 * a + 1 ∨ d.val = 4 * a * b - 2 * a := by
  have h8a : 8 * a ≤ 4 * a * b := by nlinarith
  have h1 : 1 < 4 * a * b + 1 := by omega
  have h2m : 2 * a - 1 < 4 * a * b + 1 := by omega
  have h2 : 2 * a < 4 * a * b + 1 := by omega
  have h2p : 2 * a + 1 < 4 * a * b + 1 := by omega
  have hv1 : (1 : ZMod (4 * a * b + 1)).val = 1 := by
    rw [show (1 : ZMod (4 * a * b + 1)) = ((1 : ℕ) : ZMod (4 * a * b + 1)) by simp,
      ZMod.val_natCast_of_lt h1]
  have hv1n : (-1 : ZMod (4 * a * b + 1)).val = 4 * a * b := by
    rw [val_neg_of_pos (by omega : 0 < (1 : ZMod (4 * a * b + 1)).val), hv1]; omega
  have hv2m : ((2 * a - 1 : ℕ) : ZMod (4 * a * b + 1)).val = 2 * a - 1 :=
    ZMod.val_natCast_of_lt h2m
  have hv2mn : (-((2 * a - 1 : ℕ) : ZMod (4 * a * b + 1))).val = 4 * a * b + 2 - 2 * a := by
    rw [val_neg_of_pos (by rw [hv2m]; omega), hv2m]; omega
  have hv2 : ((2 * a : ℕ) : ZMod (4 * a * b + 1)).val = 2 * a :=
    ZMod.val_natCast_of_lt h2
  have hv2n : (-((2 * a : ℕ) : ZMod (4 * a * b + 1))).val = 4 * a * b + 1 - 2 * a := by
    rw [val_neg_of_pos (by rw [hv2]; omega), hv2]
  have hv2p : ((2 * a + 1 : ℕ) : ZMod (4 * a * b + 1)).val = 2 * a + 1 :=
    ZMod.val_natCast_of_lt h2p
  have hv2pn : (-((2 * a + 1 : ℕ) : ZMod (4 * a * b + 1))).val = 4 * a * b - 2 * a := by
    rw [val_neg_of_pos (by rw [hv2p]; omega), hv2p]; omega
  unfold inStep
  simp only [← (ZMod.val_injective (4 * a * b + 1)).eq_iff, hv1, hv1n, hv2m, hv2mn, hv2, hv2n,
    hv2p, hv2pn]

private lemma val_sub_zmod {n : ℕ} [NeZero n] (x y : ZMod n) :
    (x - y).val = if y.val ≤ x.val then x.val - y.val else x.val + n - y.val := by
  have hx := x.val_lt
  have hy := y.val_lt
  split_ifs with h
  · have hmod : (x - y).val = (x.val - y.val) % n := by
      have hcast : x - y = ((x.val - y.val : ℕ) : ZMod n) := by
        rw [Nat.cast_sub h, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
      rw [hcast, ZMod.val_natCast]
    rw [hmod, Nat.mod_eq_of_lt (by omega)]
  · have hmod : (x - y).val = (x.val + n - y.val) % n := by
      have hcast : x - y = ((x.val + n - y.val : ℕ) : ZMod n) := by
        rw [Nat.cast_sub (by omega), Nat.cast_add, ZMod.natCast_zmod_val, ZMod.natCast_self,
          add_zero, ZMod.natCast_zmod_val]
      rw [hcast, ZMod.val_natCast]
    rw [hmod, Nat.mod_eq_of_lt (by omega)]

private lemma not_inStep_zero {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) :
    ¬ inStep a b (0 : ZMod (4 * a * b + 1)) := by
  have h8a : 8 * a ≤ 4 * a * b := by nlinarith
  rw [inStep_iff_val ha hb, ZMod.val_zero]
  omega

/-! ### Part 2: Key structural lemma — unique common neighbor `0` for every triangle in `N_H(0)` -/

private lemma step_val_diff_of_lt {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b)
    {u v : ZMod (4 * a * b + 1)} (huv : u.val < v.val) (h : inStep a b (v - u)) :
    v.val - u.val = 1 ∨ v.val - u.val = 4 * a * b ∨
    v.val - u.val = 2 * a - 1 ∨ v.val - u.val = 4 * a * b + 2 - 2 * a ∨
    v.val - u.val = 2 * a ∨ v.val - u.val = 4 * a * b + 1 - 2 * a ∨
    v.val - u.val = 2 * a + 1 ∨ v.val - u.val = 4 * a * b - 2 * a := by
  have h1 := (inStep_iff_val ha hb (v - u)).mp h
  rw [val_sub_zmod] at h1
  simp only [huv.le, ↓reduceIte] at h1
  exact h1

private lemma pair_step_cases {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b)
    {x y : ZMod (4 * a * b + 1)} (hxy_lt : x.val < y.val)
    (hx : inStep a b x) (hy : inStep a b y) (hxy : inStep a b (y - x)) :
    (x.val = 1 ∧ y.val = 2 * a) ∨ (x.val = 1 ∧ y.val = 2 * a + 1) ∨
    (x.val = 1 ∧ y.val = 4 * a * b + 1 - 2 * a) ∨ (x.val = 1 ∧ y.val = 4 * a * b + 2 - 2 * a) ∨
    (x.val = 2 * a - 1 ∧ y.val = 2 * a) ∨ (x.val = 2 * a - 1 ∧ y.val = 4 * a * b) ∨
    (x.val = 2 * a ∧ y.val = 2 * a + 1) ∨ (x.val = 2 * a ∧ y.val = 4 * a * b) ∨
    (x.val = 4 * a * b - 2 * a ∧ y.val = 4 * a * b + 1 - 2 * a) ∨
    (x.val = 4 * a * b - 2 * a ∧ y.val = 4 * a * b) ∨
    (x.val = 4 * a * b + 1 - 2 * a ∧ y.val = 4 * a * b + 2 - 2 * a) ∨
    (x.val = 4 * a * b + 1 - 2 * a ∧ y.val = 4 * a * b) := by
  have hMa : 8 * a ≤ 4 * a * b := by nlinarith
  have hvx := (inStep_iff_val ha hb x).mp hx
  have hvy := (inStep_iff_val ha hb y).mp hy
  have hdyx := step_val_diff_of_lt ha hb hxy_lt hxy
  rcases hvx with h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 <;>
  rcases hvy with h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 <;>
  (first
    | (simp only [h1, h2, and_self, or_true, true_or]; done)
    | (exfalso; clear hdyx; omega)
    | (exfalso; rcases hdyx with hd | hd | hd | hd | hd | hd | hd | hd <;> omega))

private lemma sorted_triangle_cases {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b)
    {x y z : ZMod (4 * a * b + 1)} (hxy_lt : x.val < y.val) (hyz_lt : y.val < z.val)
    (hx : inStep a b x) (hy : inStep a b y) (hz : inStep a b z)
    (hxy : inStep a b (y - x)) (hyz : inStep a b (z - y)) (hxz : inStep a b (z - x)) :
    (x.val = 1 ∧ y.val = 2 * a ∧ z.val = 2 * a + 1) ∨
    (x.val = 1 ∧ y.val = 4 * a * b + 1 - 2 * a ∧ z.val = 4 * a * b + 2 - 2 * a) ∨
    (x.val = 2 * a - 1 ∧ y.val = 2 * a ∧ z.val = 4 * a * b) ∨
    (x.val = 4 * a * b - 2 * a ∧ y.val = 4 * a * b + 1 - 2 * a ∧ z.val = 4 * a * b) := by
  have hMa : 8 * a ≤ 4 * a * b := by nlinarith
  have hpair := pair_step_cases ha hb hxy_lt hx hy hxy
  have hvz := (inStep_iff_val ha hb z).mp hz
  have hdzy := step_val_diff_of_lt ha hb hyz_lt hyz
  have hdzx := step_val_diff_of_lt ha hb (hxy_lt.trans hyz_lt) hxz
  rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
      ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
  rcases hvz with h3 | h3 | h3 | h3 | h3 | h3 | h3 | h3 <;>
  (first
    | (simp only [h1, h2, h3, and_self, or_true, true_or]; done)
    | (exfalso; clear hdzy hdzx; omega)
    | (exfalso; clear hdzx; rcases hdzy with hd | hd | hd | hd | hd | hd | hd | hd <;> omega)
    | (exfalso; clear hdzy; rcases hdzx with hd | hd | hd | hd | hd | hd | hd | hd <;> omega))

private lemma w_val_of_sub_one {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b)
    {x w : ZMod (4 * a * b + 1)} (hx : x.val = 1) (hwx : inStep a b (w - x)) :
    w.val = 0 ∨ w.val = 2 ∨ w.val = 2 * a ∨ w.val = 2 * a + 1 ∨ w.val = 2 * a + 2 ∨
    w.val = 4 * a * b + 1 - 2 * a ∨ w.val = 4 * a * b + 2 - 2 * a ∨
    w.val = 4 * a * b + 3 - 2 * a := by
  have hMa : 8 * a ≤ 4 * a * b := by nlinarith
  have hwlt : w.val < 4 * a * b + 1 := w.val_lt
  have hvwx := (inStep_iff_val ha hb (w - x)).mp hwx
  rw [val_sub_zmod, hx] at hvwx
  split_ifs at hvwx with hle
  · rcases hvwx with h | h | h | h | h | h | h | h <;>
      first
      | exact Or.inr (Or.inl (by omega))
      | exact Or.inr (Or.inr (Or.inl (by omega)))
      | exact Or.inr (Or.inr (Or.inr (Or.inl (by omega))))
      | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))
      | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))
      | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))
      | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by omega)))))))
  · left; omega

private lemma w_val_of_sub_M {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b)
    {z w : ZMod (4 * a * b + 1)} (hz : z.val = 4 * a * b) (hwz : inStep a b (w - z)) :
    w.val = 0 ∨ w.val = 4 * a * b - 1 ∨ w.val = 2 * a - 2 ∨ w.val = 4 * a * b + 1 - 2 * a ∨
    w.val = 2 * a - 1 ∨ w.val = 4 * a * b - 2 * a ∨ w.val = 2 * a ∨
    w.val = 4 * a * b - 2 * a - 1 := by
  have hMa : 8 * a ≤ 4 * a * b := by nlinarith
  have hwlt : w.val < 4 * a * b + 1 := w.val_lt
  have hvwz := (inStep_iff_val ha hb (w - z)).mp hwz
  rw [val_sub_zmod, hz] at hvwz
  split_ifs at hvwz with hle
  · exfalso; rcases hvwz with h | h | h | h | h | h | h | h <;> omega
  · rcases hvwz with h | h | h | h | h | h | h | h <;>
      first
      | exact Or.inl (by omega)
      | exact Or.inr (Or.inl (by omega))
      | exact Or.inr (Or.inr (Or.inl (by omega)))
      | exact Or.inr (Or.inr (Or.inr (Or.inl (by omega))))
      | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))
      | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))
      | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))
      | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by omega)))))))

private lemma common_nbhd_zero_of_sorted {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b)
    {x y z w : ZMod (4 * a * b + 1)}
    (hcases :
      (x.val = 1 ∧ y.val = 2 * a ∧ z.val = 2 * a + 1) ∨
      (x.val = 1 ∧ y.val = 4 * a * b + 1 - 2 * a ∧ z.val = 4 * a * b + 2 - 2 * a) ∨
      (x.val = 2 * a - 1 ∧ y.val = 2 * a ∧ z.val = 4 * a * b) ∨
      (x.val = 4 * a * b - 2 * a ∧ y.val = 4 * a * b + 1 - 2 * a ∧ z.val = 4 * a * b))
    (hwx : inStep a b (w - x)) (hwy : inStep a b (w - y)) (hwz : inStep a b (w - z)) :
    w = 0 := by
  have hMa : 8 * a ≤ 4 * a * b := by nlinarith
  have hvwx := (inStep_iff_val ha hb (w - x)).mp hwx
  have hvwy := (inStep_iff_val ha hb (w - y)).mp hwy
  have hvwz := (inStep_iff_val ha hb (w - z)).mp hwz
  rw [val_sub_zmod] at hvwx hvwy hvwz
  apply ZMod.val_injective (4 * a * b + 1)
  rw [ZMod.val_zero]
  rcases hcases with ⟨hx, hy, hz⟩ | ⟨hx, hy, hz⟩ | ⟨hx, hy, hz⟩ | ⟨hx, hy, hz⟩
  · have hw := w_val_of_sub_one ha hb hx hwx
    rw [hy] at hvwy; rw [hz] at hvwz
    rcases hw with hw | hw | hw | hw | hw | hw | hw | hw
    · exact hw
    all_goals
      first
      | (rw [hw] at hvwy; split_ifs at hvwy <;> (rcases hvwy with h | h | h | h | h | h | h | h <;> omega))
      | (rw [hw] at hvwz; split_ifs at hvwz <;> (rcases hvwz with h | h | h | h | h | h | h | h <;> omega))
  · have hw := w_val_of_sub_one ha hb hx hwx
    rw [hy] at hvwy; rw [hz] at hvwz
    rcases hw with hw | hw | hw | hw | hw | hw | hw | hw
    · exact hw
    all_goals
      first
      | (rw [hw] at hvwy; split_ifs at hvwy <;> (rcases hvwy with h | h | h | h | h | h | h | h <;> omega))
      | (rw [hw] at hvwz; split_ifs at hvwz <;> (rcases hvwz with h | h | h | h | h | h | h | h <;> omega))
  · have hw := w_val_of_sub_M ha hb hz hwz
    rw [hx] at hvwx; rw [hy] at hvwy
    rcases hw with hw | hw | hw | hw | hw | hw | hw | hw
    · exact hw
    all_goals
      first
      | (rw [hw] at hvwx; split_ifs at hvwx <;> (rcases hvwx with h | h | h | h | h | h | h | h <;> omega))
      | (rw [hw] at hvwy; split_ifs at hvwy <;> (rcases hvwy with h | h | h | h | h | h | h | h <;> omega))
  · have hw := w_val_of_sub_M ha hb hz hwz
    rw [hx] at hvwx; rw [hy] at hvwy
    rcases hw with hw | hw | hw | hw | hw | hw | hw | hw
    · exact hw
    all_goals
      first
      | (rw [hw] at hvwx; split_ifs at hvwx <;> (rcases hvwx with h | h | h | h | h | h | h | h <;> omega))
      | (rw [hw] at hvwy; split_ifs at hvwy <;> (rcases hvwy with h | h | h | h | h | h | h | h <;> omega))

private lemma triangle_in_nbhd_unique_common {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b)
    {x y z w : ZMod (4 * a * b + 1)}
    (hx : inStep a b x) (hy : inStep a b y) (hz : inStep a b z)
    (hxy : inStep a b (x - y)) (hyz : inStep a b (y - z)) (hxz : inStep a b (x - z))
    (hwx : inStep a b (w - x)) (hwy : inStep a b (w - y)) (hwz : inStep a b (w - z)) :
    w = 0 := by
  have hsym : ∀ {u v : ZMod (4 * a * b + 1)}, inStep a b (u - v) → inStep a b (v - u) :=
    fun h => by simpa using inStep_neg h
  have hne : ∀ {u v : ZMod (4 * a * b + 1)}, inStep a b (u - v) → u.val ≠ v.val := by
    intro u v h heq
    have huv : u = v := ZMod.val_injective _ heq
    rw [huv, sub_self] at h
    exact not_inStep_zero ha hb h
  have solve : ∀ {p q r : ZMod (4 * a * b + 1)}, p.val < q.val → q.val < r.val →
      inStep a b p → inStep a b q → inStep a b r →
      inStep a b (q - p) → inStep a b (r - q) → inStep a b (r - p) →
      inStep a b (w - p) → inStep a b (w - q) → inStep a b (w - r) → w = 0 :=
    fun hpq hqr hp hq hr hpqs hqrs hprs hwp hwq hwr =>
      common_nbhd_zero_of_sorted ha hb
        (sorted_triangle_cases ha hb hpq hqr hp hq hr hpqs hqrs hprs) hwp hwq hwr
  have h1 : x.val ≠ y.val := hne hxy
  have h2 : y.val ≠ z.val := hne hyz
  have h3 : x.val ≠ z.val := hne hxz
  rcases lt_or_gt_of_ne h1 with hxy' | hyx'
  · rcases lt_or_gt_of_ne h2 with hyz' | hzy'
    · exact solve hxy' hyz' hx hy hz (hsym hxy) (hsym hyz) (hsym hxz) hwx hwy hwz
    · rcases lt_or_gt_of_ne h3 with hxz' | hzx'
      · exact solve hxz' hzy' hx hz hy (hsym hxz) hyz (hsym hxy) hwx hwz hwy
      · exact solve hzx' hxy' hz hx hy hxz (hsym hxy) hyz hwz hwx hwy
  · rcases lt_or_gt_of_ne h3 with hxz' | hzx'
    · exact solve hyx' hxz' hy hx hz hxy (hsym hxz) (hsym hyz) hwy hwx hwz
    · rcases lt_or_gt_of_ne h2 with hyz' | hzy'
      · exact solve hyz' hzx' hy hz hx (hsym hyz) hxz hxy hwy hwz hwx
      · exact solve hzy' hyx' hz hy hx hyz hxy hxz hwz hwy hwx

/-! ### Part 3: Circulant complement graph `G_base` on `ZMod (4 * a * b + 1)` -/

private def Gbase (a b : ℕ) : SimpleGraph (ZMod (4 * a * b + 1)) where
  Adj u v := u ≠ v ∧ ¬ inStep a b (u - v)
  symm := ⟨fun u v h => ⟨h.1.symm, fun hs => h.2 (by simpa using inStep_neg hs)⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private lemma card_indep_le_four_of_delete_edge {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b)
    (e_opt : Option (Sym2 (ZMod (4 * a * b + 1))))
    (S : Finset (ZMod (4 * a * b + 1)))
    (hind : ∀ u ∈ S, ∀ v ∈ S, u ≠ v →
      ¬ ((Gbase a b).deleteEdges (e_opt.elim ∅ ({·}))).Adj u v) :
    S.card ≤ 4 := by
  by_contra hgt
  have h5 : 5 ≤ S.card := by omega
  obtain ⟨v₀, hv₀⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
  let S₁ := S.erase v₀
  have hS1 : 4 ≤ S₁.card := by
    have hcard : S₁.card = S.card - 1 := Finset.card_erase_of_mem hv₀
    omega
  -- Helper: any 4-element subset of S not hitting e_opt's endpoints...
  -- Even simpler: if some pair {u, v} ⊆ S has s(u, v) = e, put u as base, v as w!
  -- Otherwise pick ANY v₀ ∈ S as base; all pairs in S are inStep!
  have hpair_or : ∀ u ∈ S, ∀ v ∈ S, u ≠ v →
      inStep a b (u - v) ∨ (∃ e, e_opt = some e ∧ s(u, v) = e) := by
    intro u hu v hv hne
    have hna := hind u hu v hv hne
    rw [SimpleGraph.deleteEdges_adj] at hna
    push Not at hna
    by_cases hst : inStep a b (u - v)
    · exact Or.inl hst
    · right
      have hmem := hna ⟨hne, hst⟩
      cases e_opt with
      | none => exact absurd hmem (Set.notMem_empty _)
      | some e => exact ⟨e, rfl, Set.mem_singleton_iff.mp hmem⟩
  -- Pick base `u₀ ∈ S` and special vertex `w₀ ∈ S` (with `w₀ ≠ u₀`):
  -- If ∃ u ∈ S, v ∈ S, u ≠ v with ¬ inStep (u - v), pick that (u, v); else pick any two distinct vertices of S.
  have hex_pair : ∃ u₀ ∈ S, ∃ w₀ ∈ S, u₀ ≠ w₀ ∧
      ∀ a' ∈ S, ∀ b' ∈ S, a' ≠ b' → s(a', b') ≠ s(u₀, w₀) → inStep a b (a' - b') := by
    by_cases hbad : ∃ u ∈ S, ∃ v ∈ S, u ≠ v ∧ ¬ inStep a b (u - v)
    · obtain ⟨u₀, hu₀, w₀, hw₀, hne, hns⟩ := hbad
      obtain ⟨e, heq, hse⟩ := (hpair_or u₀ hu₀ w₀ hw₀ hne).resolve_left hns
      refine ⟨u₀, hu₀, w₀, hw₀, hne, fun a' ha' b' hb' hab hne_s => ?_⟩
      rcases hpair_or a' ha' b' hb' hab with hst | ⟨e', heq', hs'⟩
      · exact hst
      · rw [heq] at heq'
        cases heq'
        exact absurd (hs'.trans hse.symm) hne_s
    · push Not at hbad
      obtain ⟨w₀, hw₀⟩ := Finset.card_pos.mp (by omega : 0 < S₁.card)
      exact ⟨v₀, hv₀, w₀, Finset.mem_of_mem_erase hw₀, (Finset.ne_of_mem_erase hw₀).symm,
        fun a' ha' b' hb' hab _ => hbad a' ha' b' hb' hab⟩
  obtain ⟨u₀, hu₀, w₀, hw₀, huw, hgood⟩ := hex_pair
  -- Remove u₀ and w₀ from S: at least 3 vertices x, y, z remain!
  let R := (S.erase u₀).erase w₀
  have hR3 : 3 ≤ R.card := by
    have h1 : (S.erase u₀).card = S.card - 1 := Finset.card_erase_of_mem hu₀
    have hw1 : w₀ ∈ S.erase u₀ := Finset.mem_erase.mpr ⟨huw.symm, hw₀⟩
    have h2 : R.card = (S.erase u₀).card - 1 := Finset.card_erase_of_mem hw1
    omega
  obtain ⟨x, hxR⟩ := Finset.card_pos.mp (by omega : 0 < R.card)
  let R₁ := R.erase x
  have hR2 : 2 ≤ R₁.card := by
    have hcard : R₁.card = R.card - 1 := Finset.card_erase_of_mem hxR
    omega
  obtain ⟨y, hyR1⟩ := Finset.card_pos.mp (by omega : 0 < R₁.card)
  let R₂ := R₁.erase y
  have hR1' : 1 ≤ R₂.card := by
    have hcard : R₂.card = R₁.card - 1 := Finset.card_erase_of_mem hyR1
    omega
  obtain ⟨z, hzR2⟩ := Finset.card_pos.mp (by omega : 0 < R₂.card)
  have hyR : y ∈ R := Finset.mem_of_mem_erase hyR1
  have hzR1 : z ∈ R₁ := Finset.mem_of_mem_erase hzR2
  have hzR : z ∈ R := Finset.mem_of_mem_erase hzR1
  have hxS : x ∈ S := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hxR)
  have hyS : y ∈ S := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hyR)
  have hzS : z ∈ S := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hzR)
  have hxu : x ≠ u₀ := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hxR)
  have hxw : x ≠ w₀ := Finset.ne_of_mem_erase hxR
  have hyu : y ≠ u₀ := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hyR)
  have hyw : y ≠ w₀ := Finset.ne_of_mem_erase hyR
  have hzu : z ≠ u₀ := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hzR)
  have hzw : z ≠ w₀ := Finset.ne_of_mem_erase hzR
  have hxy : x ≠ y := (Finset.ne_of_mem_erase hyR1).symm
  have hxz : x ≠ z := (Finset.ne_of_mem_erase hzR1).symm
  have hyz : y ≠ z := (Finset.ne_of_mem_erase hzR2).symm
  have hstep : ∀ p ∈ S, ∀ q ∈ S, p ≠ q → (p ≠ u₀ ∧ p ≠ w₀ ∨ q ≠ u₀ ∧ q ≠ w₀) → inStep a b (p - q) := by
    intro p hp q hq hpq hdisj
    refine hgood p hp q hq hpq fun hsym => ?_
    rw [Sym2.eq, Sym2.rel_iff'] at hsym
    rcases hsym with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> tauto
  have h1 : inStep a b (x - u₀) := hstep x hxS u₀ hu₀ hxu (Or.inl ⟨hxu, hxw⟩)
  have h2 : inStep a b (y - u₀) := hstep y hyS u₀ hu₀ hyu (Or.inl ⟨hyu, hyw⟩)
  have h3 : inStep a b (z - u₀) := hstep z hzS u₀ hu₀ hzu (Or.inl ⟨hzu, hzw⟩)
  have h4 : inStep a b ((x - u₀) - (y - u₀)) := by
    rw [sub_sub_sub_cancel_right]; exact hstep x hxS y hyS hxy (Or.inl ⟨hxu, hxw⟩)
  have h5' : inStep a b ((y - u₀) - (z - u₀)) := by
    rw [sub_sub_sub_cancel_right]; exact hstep y hyS z hzS hyz (Or.inl ⟨hyu, hyw⟩)
  have h6 : inStep a b ((x - u₀) - (z - u₀)) := by
    rw [sub_sub_sub_cancel_right]; exact hstep x hxS z hzS hxz (Or.inl ⟨hxu, hxw⟩)
  have h7 : inStep a b ((w₀ - u₀) - (x - u₀)) := by
    rw [sub_sub_sub_cancel_right]; exact hstep w₀ hw₀ x hxS hxw.symm (Or.inr ⟨hxu, hxw⟩)
  have h8 : inStep a b ((w₀ - u₀) - (y - u₀)) := by
    rw [sub_sub_sub_cancel_right]; exact hstep w₀ hw₀ y hyS hyw.symm (Or.inr ⟨hyu, hyw⟩)
  have h9 : inStep a b ((w₀ - u₀) - (z - u₀)) := by
    rw [sub_sub_sub_cancel_right]; exact hstep w₀ hw₀ z hzS hzw.symm (Or.inr ⟨hzu, hzw⟩)
  have hw0 := triangle_in_nbhd_unique_common ha hb h1 h2 h3 h4 h5' h6 h7 h8 h9
  exact huw (sub_eq_zero.mp hw0).symm

private lemma not_colorable_ab_delete_edge {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b)
    (e_opt : Option (Sym2 (ZMod (4 * a * b + 1)))) :
    ¬ ((Gbase a b).deleteEdges (e_opt.elim ∅ ({·}))).Colorable (a * b) := by
  rintro ⟨c⟩
  have hcard_sum : ∑ col : Fin (a * b),
      (Finset.univ.filter fun v : ZMod (4 * a * b + 1) => c v = col).card = 4 * a * b + 1 := by
    rw [← Finset.card_eq_sum_card_fiberwise (f := fun v => c v) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _), Finset.card_univ, ZMod.card]
  have hle4 : ∀ col : Fin (a * b),
      (Finset.univ.filter fun v : ZMod (4 * a * b + 1) => c v = col).card ≤ 4 := by
    intro col
    refine card_indep_le_four_of_delete_edge ha hb e_opt _ fun u hu v hv _ hadj => ?_
    have hcu := (Finset.mem_filter.mp hu).2
    have hcv := (Finset.mem_filter.mp hv).2
    exact c.valid hadj (hcu.trans hcv.symm)
  have hsum_le : ∑ col : Fin (a * b),
      (Finset.univ.filter fun v : ZMod (4 * a * b + 1) => c v = col).card ≤ 4 * a * b := by
    calc _ ≤ ∑ _col : Fin (a * b), 4 := Finset.sum_le_sum fun col _ => hle4 col
      _ = 4 * a * b := by simp; ring
  omega

/-! ### Part 4: Explicit `(a * b)`-coloring of `Gbase a b - v` -/

private lemma same_color_diff_inStep {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b)
    (base h1 h2 b1 b2 : ℕ) (hh1 : h1 ≤ 1) (hh2 : h2 ≤ 1) (hb1 : b1 < 2) (hb2 : b2 < 2)
    (hneq : base + 2 * a * h1 + b1 ≠ base + 2 * a * h2 + b2) :
    let xv := base + 2 * a * h1 + b1
    let yv := base + 2 * a * h2 + b2
    let d := if yv ≤ xv then xv - yv else xv + (4 * a * b + 1) - yv
    d = 1 ∨ d = 4 * a * b ∨ d = 2 * a - 1 ∨ d = 4 * a * b + 2 - 2 * a ∨
    d = 2 * a ∨ d = 4 * a * b + 1 - 2 * a ∨ d = 2 * a + 1 ∨ d = 4 * a * b - 2 * a := by
  have h8a : 8 * a ≤ 4 * a * b := by nlinarith
  dsimp only
  rcases (by omega : h1 = 0 ∨ h1 = 1) with rfl | rfl <;>
  rcases (by omega : h2 = 0 ∨ h2 = 1) with rfl | rfl <;>
  rcases (by omega : b1 = 0 ∨ b1 = 1) with rfl | rfl <;>
  rcases (by omega : b2 = 0 ∨ b2 = 1) with rfl | rfl <;>
  (split_ifs <;> omega)

private lemma colorable_deleteVert {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b)
    (v₀ : ZMod (4 * a * b + 1)) :
    (((⊤ : (Gbase a b).Subgraph).deleteVerts {v₀}).coe).Colorable (a * b) := by
  have hab_pos : 0 < a * b := Nat.mul_pos (by omega) (by omega)
  let colFn : {u : ZMod (4 * a * b + 1) // u ∈ ((⊤ : (Gbase a b).Subgraph).deleteVerts {v₀}).verts} →
      Fin (a * b) := fun u =>
    let x := u.1 - v₀
    let m := x.val - 1
    let block := m / (4 * a)
    let rem := m % (4 * a)
    let j := (rem % (2 * a)) / 2
    ⟨block * a + j, by
      have hxne : x ≠ 0 := by
        intro h0
        have hu : u.1 = v₀ := sub_eq_zero.mp h0
        have hnot : u.1 ∉ ({v₀} : Set (ZMod (4 * a * b + 1))) := u.2.2
        exact hnot hu
      have hxpos : 1 ≤ x.val := Nat.pos_of_ne_zero fun h0 => hxne ((ZMod.val_eq_zero x).mp h0)
      have hxlt : x.val < 4 * a * b + 1 := x.val_lt
      have hm_lt : m < 4 * a * b := by omega
      have hblk_lt : block < b := by
        have : 4 * a * block ≤ m := Nat.mul_div_le m (4 * a)
        nlinarith
      have hj_lt : j < a := by
        have : rem % (2 * a) < 2 * a := Nat.mod_lt rem (by omega)
        omega
      nlinarith⟩
  refine ⟨Coloring.mk colFn ?_⟩
  intro u w huw heq
  have hadj : (Gbase a b).Adj u.1 w.1 := huw.2.2
  have huw_ne : u.1 ≠ w.1 := hadj.1
  have hnotstep : ¬ inStep a b (u.1 - w.1) := hadj.2
  -- Put x = u.1 - v₀, y = w.1 - v₀; note x - y = u.1 - w.1!
  set x := u.1 - v₀
  set y := w.1 - v₀
  have hxy_sub : x - y = u.1 - w.1 := by simp only [x, y]; ring
  have hxne : x ≠ 0 := fun h0 => u.2.2 (sub_eq_zero.mp h0)
  have hyne : y ≠ 0 := fun h0 => w.2.2 (sub_eq_zero.mp h0)
  have hxpos : 1 ≤ x.val := Nat.pos_of_ne_zero fun h0 => hxne ((ZMod.val_eq_zero x).mp h0)
  have hypos : 1 ≤ y.val := Nat.pos_of_ne_zero fun h0 => hyne ((ZMod.val_eq_zero y).mp h0)
  have hxlt : x.val < 4 * a * b + 1 := x.val_lt
  have hylt : y.val < 4 * a * b + 1 := y.val_lt
  have hval_eq : (x.val - 1) / (4 * a) * a + ((x.val - 1) % (4 * a) % (2 * a)) / 2 =
      (y.val - 1) / (4 * a) * a + ((y.val - 1) % (4 * a) % (2 * a)) / 2 :=
    congrArg Fin.val heq
  have hjx_lt : ((x.val - 1) % (4 * a) % (2 * a)) / 2 < a := by
    have := Nat.mod_lt ((x.val - 1) % (4 * a)) (by omega : 0 < 2 * a); omega
  have hjy_lt : ((y.val - 1) % (4 * a) % (2 * a)) / 2 < a := by
    have := Nat.mod_lt ((y.val - 1) % (4 * a)) (by omega : 0 < 2 * a); omega
  -- Same block and same j!
  set qx := (x.val - 1) / (4 * a)
  set qy := (y.val - 1) / (4 * a)
  set rx := (x.val - 1) % (4 * a)
  set ry := (y.val - 1) % (4 * a)
  set hx2 := rx / (2 * a)
  set hy2 := ry / (2 * a)
  set jx := (rx % (2 * a)) / 2
  set jy := (ry % (2 * a)) / 2
  set bx := (rx % (2 * a)) % 2
  set by' := (ry % (2 * a)) % 2
  have hblk_eq : qx = qy := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · have : (qx + 1) * a ≤ qy * a := Nat.mul_le_mul_right a h
      have h1 : qx * a + a ≤ qy * a := by linarith
      omega
    · have : (qy + 1) * a ≤ qx * a := Nat.mul_le_mul_right a h
      have h1 : qy * a + a ≤ qx * a := by linarith
      omega
  have hj_eq : jx = jy := by
    change qx * a + jx = qy * a + jy at hval_eq
    rw [hblk_eq] at hval_eq
    omega
  have hrx_lt : rx < 4 * a := Nat.mod_lt _ (by omega)
  have hry_lt : ry < 4 * a := Nat.mod_lt _ (by omega)
  have hmodx : 4 * a * qx + rx = x.val - 1 := Nat.div_add_mod (x.val - 1) (4 * a)
  have hmody : 4 * a * qy + ry = y.val - 1 := Nat.div_add_mod (y.val - 1) (4 * a)
  have hrx2 : 2 * a * hx2 + rx % (2 * a) = rx := Nat.div_add_mod rx (2 * a)
  have hry2 : 2 * a * hy2 + ry % (2 * a) = ry := Nat.div_add_mod ry (2 * a)
  have hrx_bit : 2 * jx + bx = rx % (2 * a) := Nat.div_add_mod (rx % (2 * a)) 2
  have hry_bit : 2 * jy + by' = ry % (2 * a) := Nat.div_add_mod (ry % (2 * a)) 2
  have hbx_lt : bx < 2 := Nat.mod_lt _ (by omega)
  have hby_lt : by' < 2 := Nat.mod_lt _ (by omega)
  have hhx_le : hx2 ≤ 1 := by
    by_contra h
    have : 2 * a * 2 ≤ 2 * a * hx2 := Nat.mul_le_mul_left (2 * a) (by omega)
    omega
  have hhy_le : hy2 ≤ 1 := by
    by_contra h
    have : 2 * a * 2 ≤ 2 * a * hy2 := Nat.mul_le_mul_left (2 * a) (by omega)
    omega
  have hne_val : x.val ≠ y.val := fun hv => huw_ne (by
    have hxy0 : x = y := ZMod.val_injective _ hv
    exact sub_left_inj.mp hxy0)
  have hx_eq : x.val = 1 + 4 * a * qy + 2 * jy + 2 * a * hx2 + bx := by
    rw [hblk_eq] at hmodx
    rw [hj_eq] at hrx_bit
    omega
  have hy_eq : y.val = 1 + 4 * a * qy + 2 * jy + 2 * a * hy2 + by' := by omega
  apply hnotstep
  rw [← hxy_sub, inStep_iff_val ha hb, val_sub_zmod, hx_eq, hy_eq]
  exact same_color_diff_inStep ha hb (1 + 4 * a * qy + 2 * jy) hx2 hy2 bx by'
    hhx_le hhy_le hbx_lt hby_lt (by rw [← hx_eq, ← hy_eq]; exact hne_val)

private lemma colorable_succ {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) :
    (Gbase a b).Colorable (a * b + 1) := by
  obtain ⟨c⟩ := colorable_deleteVert ha hb 0
  let colFn : ZMod (4 * a * b + 1) → Fin (a * b + 1) := fun v =>
    if hv : v = 0 then Fin.last (a * b)
    else (c ⟨v, trivial, hv⟩).castSucc
  refine ⟨Coloring.mk colFn ?_⟩
  intro u w huw
  dsimp only [colFn]
  by_cases hu : u = 0 <;> by_cases hw : w = 0
  · subst hu hw; exact absurd rfl huw.1
  · simp only [hu, hw, ↓reduceDIte]
    exact (Fin.castSucc_lt_last _).ne'
  · simp only [hu, hw, ↓reduceDIte]
    exact (Fin.castSucc_lt_last _).ne
  · simp only [hu, hw, ↓reduceDIte]
    intro heq
    have hc : c ⟨u, trivial, hu⟩ = c ⟨w, trivial, hw⟩ := Fin.castSucc_injective _ heq
    exact c.valid (show ((⊤ : (Gbase a b).Subgraph).deleteVerts {0}).coe.Adj
      ⟨u, trivial, hu⟩ ⟨w, trivial, hw⟩ from ⟨⟨trivial, hu⟩, ⟨trivial, hw⟩, huw⟩) hc

/-! ### Part 5: Lift to arbitrary universe `u` and prove `IsErdos944` -/

private def GbaseLift (a b : ℕ) : SimpleGraph (ULift.{u} (ZMod (4 * a * b + 1))) :=
  (Gbase a b).comap ULift.down

private def liftIso (a b : ℕ) : GbaseLift.{u} a b ≃g Gbase a b where
  toEquiv := Equiv.ulift
  map_rel_iff' := Iff.rfl

theorem main (k : ℕ) (hk : 4 ≤ k) (h : ¬ (k - 1).Prime) :
    ∃ (V : Type u) (G : SimpleGraph V), Erdos944.SimpleGraph.IsErdos944 G k 1 := by
  have hk1_ge : 4 ≤ k - 1 := by
    by_contra hlt
    have heq : k - 1 = 3 := by omega
    rw [heq] at h
    exact h Nat.prime_three
  obtain ⟨a, ha_dvd, ha2, ha_lt⟩ := Nat.exists_dvd_of_not_prime2 (by omega : 2 ≤ k - 1) h
  obtain ⟨b, hab⟩ := ha_dvd
  have hb2 : 2 ≤ b := by
    by_contra hb_lt
    rcases (by omega : b = 0 ∨ b = 1) with rfl | rfl <;> omega
  have hk_eq : k = a * b + 1 := by omega
  refine ⟨ULift.{u} (ZMod (4 * a * b + 1)), GbaseLift.{u} a b, ?_, ?_⟩
  · -- G.IsCritical k
    have hiso := liftIso.{u} a b
    have hcol_le : (GbaseLift.{u} a b).Colorable (a * b + 1) := by
      obtain ⟨c⟩ := colorable_succ ha2 hb2
      exact ⟨c.comp hiso.toHom⟩
    have hcol_not : ¬ (GbaseLift.{u} a b).Colorable (a * b) := by
      rintro ⟨c⟩
      have hc' : (Gbase a b).Colorable (a * b) := ⟨c.comp hiso.symm.toHom⟩
      have h0 := not_colorable_ab_delete_edge ha2 hb2 none
      rw [Option.elim_none, SimpleGraph.deleteEdges_empty] at h0
      exact h0 hc'
    have hchi : (GbaseLift.{u} a b).chromaticNumber = k := by
      rw [hk_eq]
      apply le_antisymm
      · exact SimpleGraph.chromaticNumber_le_iff_colorable.mpr hcol_le
      · by_contra hlt
        push Not at hlt
        have hle : (GbaseLift.{u} a b).chromaticNumber ≤ (a * b : ℕ) :=
          Order.le_of_lt_add_one (by simpa using hlt)
        exact hcol_not (SimpleGraph.chromaticNumber_le_iff_colorable.mp hle)
    refine ⟨hchi, fun v => ?_⟩
    -- Vertex criticality: (⊤.deleteVerts {v}).coe.chromaticNumber < (⊤).coe.chromaticNumber
    have htop_iso : (⊤ : (GbaseLift.{u} a b).Subgraph).coe ≃g GbaseLift.{u} a b :=
      SimpleGraph.Subgraph.topIso
    have htop_chi : (⊤ : (GbaseLift.{u} a b).Subgraph).coe.chromaticNumber = k := by
      rw [hk_eq]
      apply le_antisymm
      · refine SimpleGraph.chromaticNumber_le_iff_colorable.mpr ?_
        obtain ⟨c⟩ := hcol_le
        exact ⟨c.comp htop_iso.toHom⟩
      · by_contra hlt
        push Not at hlt
        have hle : (⊤ : (GbaseLift.{u} a b).Subgraph).coe.chromaticNumber ≤ (a * b : ℕ) :=
          Order.le_of_lt_add_one (by simpa using hlt)
        obtain ⟨c⟩ := SimpleGraph.chromaticNumber_le_iff_colorable.mp hle
        exact hcol_not ⟨c.comp htop_iso.symm.toHom⟩
    have hdel_col : ((⊤ : (GbaseLift.{u} a b).Subgraph).deleteVerts {v}).coe.Colorable (a * b) := by
      obtain ⟨c⟩ := colorable_deleteVert ha2 hb2 v.down
      refine ⟨Coloring.mk (fun w => c ⟨w.1.down, trivial, fun h0 => w.2.2 (ULift.ext h0)⟩) ?_⟩
      intro x y hxy
      exact c.valid ⟨⟨trivial, fun h0 => x.2.2 (ULift.ext h0)⟩,
        ⟨trivial, fun h0 => y.2.2 (ULift.ext h0)⟩, hxy.2.2⟩
    have hdel_le : ((⊤ : (GbaseLift.{u} a b).Subgraph).deleteVerts {v}).coe.chromaticNumber ≤ (a * b : ℕ) :=
      SimpleGraph.chromaticNumber_le_iff_colorable.mpr hdel_col
    show ((⊤ : (GbaseLift.{u} a b).Subgraph).deleteVerts {v}).coe.chromaticNumber <
      (⊤ : (GbaseLift.{u} a b).Subgraph).coe.chromaticNumber
    rw [htop_chi, hk_eq]
    exact lt_of_le_of_lt hdel_le (by exact_mod_cast Nat.lt_succ_self (a * b))
  · -- No critical edge: edges.IsCriticalEdges → 1 < edges.ncard
    intro edges hcrit
    have hiso := liftIso.{u} a b
    have hcol_le : (GbaseLift.{u} a b).Colorable (a * b + 1) := by
      obtain ⟨c⟩ := colorable_succ ha2 hb2
      exact ⟨c.comp hiso.toHom⟩
    have hcol_not : ¬ (GbaseLift.{u} a b).Colorable (a * b) := by
      rintro ⟨c⟩
      have hc' : (Gbase a b).Colorable (a * b) := ⟨c.comp hiso.symm.toHom⟩
      have h0 := not_colorable_ab_delete_edge ha2 hb2 none
      rw [Option.elim_none, SimpleGraph.deleteEdges_empty] at h0
      exact h0 hc'
    have hchi : (GbaseLift.{u} a b).chromaticNumber = (a * b + 1 : ℕ) := by
      apply le_antisymm
      · exact SimpleGraph.chromaticNumber_le_iff_colorable.mpr hcol_le
      · by_contra hlt
        push Not at hlt
        have hle : (GbaseLift.{u} a b).chromaticNumber ≤ (a * b : ℕ) :=
          Order.le_of_lt_add_one (by simpa using hlt)
        exact hcol_not (SimpleGraph.chromaticNumber_le_iff_colorable.mp hle)
    have hdel_col : ((GbaseLift.{u} a b).deleteEdges edges).Colorable (a * b) := by
      have hlt : ((GbaseLift.{u} a b).deleteEdges edges).chromaticNumber < (a * b + 1 : ℕ) :=
        hchi ▸ hcrit
      have hle : ((GbaseLift.{u} a b).deleteEdges edges).chromaticNumber ≤ (a * b : ℕ) :=
        Order.le_of_lt_add_one (by simpa using hlt)
      exact SimpleGraph.chromaticNumber_le_iff_colorable.mp hle
    by_contra hle1
    push Not at hle1
    have hfin : edges.Finite := Set.toFinite edges
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle1 with h0 | h1
    · have hempty : edges = ∅ := (Set.ncard_eq_zero hfin).mp h0
      rw [hempty, SimpleGraph.deleteEdges_empty] at hdel_col
      exact hcol_not hdel_col
    · obtain ⟨e, rfl⟩ := (Set.ncard_eq_one (s := edges)).mp h1
      let eBase : Sym2 (ZMod (4 * a * b + 1)) := Sym2.map ULift.down e
      obtain ⟨c⟩ := hdel_col
      have hc' : ((Gbase a b).deleteEdges {eBase}).Colorable (a * b) := by
        refine ⟨Coloring.mk (fun x => c (ULift.up x)) ?_⟩
        intro x y hxy
        apply c.valid
        rw [SimpleGraph.deleteEdges_adj] at hxy ⊢
        refine ⟨hxy.1, fun hmem => hxy.2 ?_⟩
        rw [Set.mem_singleton_iff] at hmem ⊢
        dsimp only [eBase]
        rw [← hmem]
        rfl
      exact not_colorable_ab_delete_edge ha2 hb2 (some eBase) hc'

end Erdos944DiracComposite
