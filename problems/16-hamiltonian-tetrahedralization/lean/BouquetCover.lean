import Std

namespace BouquetCover

/-- Consecutive entries in a walk must be joined by a graph edge. -/
def Walk {V : Type} (edge : V → V → Prop) : List V → Prop
  | a :: b :: tail => edge a b ∧ Walk edge (b :: tail)
  | _ => True

private theorem dropHead {V} {edge : V → V → Prop} {a : V} {tail : List V}
    (h : Walk edge (a :: tail)) : Walk edge tail := by
  cases tail with
  | nil => trivial
  | cons b rest => exact h.2

/-- In a bipartite walk the larger color class has at most one excess occurrence. -/
theorem oneWalk {V} (color : V → Bool) (edge : V → V → Prop)
    (cross : ∀ a b, edge a b → color a ≠ color b) :
    ∀ w, Walk edge w → w.countP color ≤ w.countP (fun v => !(color v)) + 1
  | [], _ => by simp
  | [a], _ => by cases h : color a <;> simp [List.countP_cons,h]
  | a :: b :: tail, h => by
    have neq := cross a b h.1
    have bound := oneWalk color edge cross tail (dropHead h.2)
    cases ha : color a <;> cases hb : color b <;> simp_all [List.countP_cons] <;> omega

private theorem sumWalks {V} (color : V → Bool) (edge : V → V → Prop)
    (cross : ∀ a b, edge a b → color a ≠ color b)
    (parts : List (List V)) (walks : ∀ p ∈ parts, Walk edge p) :
    parts.flatten.countP color ≤ parts.flatten.countP (fun v => !(color v)) + parts.length := by
  induction parts with
  | nil => simp
  | cons p ps ih =>
    have hp := oneWalk color edge cross p (walks p (by simp))
    have hs := ih (fun q hq => walks q (by simp [hq]))
    simp only [List.flatten_cons, List.countP_append, List.length_cons]
    omega

/-- The enumeration may be in any order. When it lists each vertex once,
the permutation hypothesis expresses a disjoint cover of the full vertex set. -/
theorem imbalance {V} (color : V → Bool) (edge : V → V → Prop)
    (cross : ∀ a b, edge a b → color a ≠ color b)
    (vertices : List V) (parts : List (List V)) (cover : parts.flatten.Perm vertices)
    (walks : ∀ p ∈ parts, Walk edge p) :
    vertices.countP color - vertices.countP (fun v => !(color v)) ≤ parts.length := by
  have h := sumWalks color edge cross parts walks
  rw [List.Perm.countP_eq _ cover, List.Perm.countP_eq _ cover] at h
  omega

#print axioms imbalance

end BouquetCover
