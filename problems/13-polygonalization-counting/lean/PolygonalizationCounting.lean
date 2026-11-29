import Std

namespace PolygonalizationCounting

/- A rooted order omits the fixed vertex, whose label is zero. Reversing the
remaining list swaps the two neighbors of zero and reverses the traversal. -/
abbrev RootedOrder := List Nat

def canonical (order : RootedOrder) : Bool :=
  match order.head?, order.getLast? with
  | some first, some last => decide (first < last)
  | _, _ => false

private theorem endpoints_ne {order : RootedOrder}
    (distinct : order.Nodup) (long : 2 ≤ order.length) :
    ∃ first last : Nat, order.head? = some first ∧
      order.getLast? = some last ∧ first ≠ last := by
  cases order with
  | nil => simp at long
  | cons first rest =>
    have nonempty : rest ≠ [] := by
      intro empty
      simp [empty] at long
    let last := rest.getLast nonempty
    have absent := (List.nodup_cons.mp distinct).1
    have different : first ≠ last := by
      intro eq
      apply absent
      rw [eq]
      exact List.getLast_mem nonempty
    refine ⟨first, last, rfl, ?_, different⟩
    rw [show first :: rest = [first] ++ rest from rfl, List.getLast?_append,
      List.getLast?_eq_getLast nonempty]
    rfl

/-- Exactly one direction around a duplicate-free rooted order is canonical. -/
theorem canonical_reverse {order : RootedOrder}
    (distinct : order.Nodup) (long : 2 ≤ order.length) :
    canonical order.reverse = !(canonical order) := by
  obtain ⟨first, last, head, tail, different⟩ := endpoints_ne distinct long
  simp only [canonical, List.head?_reverse, List.getLast?_reverse, head, tail]
  by_cases ascending : first < last
  · have descending : ¬last < first := by omega
    simp [ascending, descending]
  · have descending : last < first := by omega
    simp [ascending, descending]

private theorem length_split (orders : List RootedOrder) :
    orders.length =
      (orders.filter canonical).length + (orders.filter fun o => !(canonical o)).length := by
  induction orders with
  | nil => rfl
  | cons order rest ih =>
    cases h : canonical order <;> simp [h] <;> omega

private theorem length_filter_congr (orders : List RootedOrder)
    (p q : RootedOrder → Bool) (agree : ∀ o ∈ orders, p o = q o) :
    (orders.filter p).length = (orders.filter q).length := by
  induction orders with
  | nil => rfl
  | cons order rest ih =>
    have head := agree order (by simp)
    have tail := ih (fun o ho => agree o (by simp [ho]))
    cases h : q order <;> simp [head, h, tail]

/-- A reversal-closed enumeration has exactly twice as many directed orders as
canonical orders. Closure is up to permutation, so it accounts for multiplicity. -/
theorem length_eq_twice_canonical (orders : List RootedOrder)
    (closed : (orders.map List.reverse).Perm orders)
    (valid : ∀ o ∈ orders, o.Nodup ∧ 2 ≤ o.length) :
    orders.length = 2 * (orders.filter canonical).length := by
  have same := (closed.filter canonical).length_eq
  rw [List.filter_map, List.length_map] at same
  have complement :=
    length_filter_congr orders (canonical ∘ List.reverse) (fun o => !(canonical o))
      (fun o ho => canonical_reverse (valid o ho).1 (valid o ho).2)
  rw [complement] at same
  rw [length_split orders, same]
  omega

/-- Reversal-invariant acceptance preserves the two-to-one normalization. -/
theorem accepted_length_eq_twice_canonical
    (orders : List RootedOrder) (accept : RootedOrder → Bool)
    (closed : (orders.map List.reverse).Perm orders)
    (invariant : ∀ o, accept o.reverse = accept o)
    (valid : ∀ o ∈ orders, o.Nodup ∧ 2 ≤ o.length) :
    (orders.filter accept).length =
      2 * ((orders.filter accept).filter canonical).length := by
  have acceptedClosed := closed.filter accept
  rw [List.filter_map] at acceptedClosed
  have predicateEq : accept ∘ List.reverse = accept := funext invariant
  rw [predicateEq] at acceptedClosed
  exact length_eq_twice_canonical _ acceptedClosed
    (fun o ho => valid o (List.mem_filter.mp ho).1)

private theorem count_of_distinct {α : Type} [BEq α] [LawfulBEq α]
    [DecidableEq α] (orders : List α) (o : α)
    (distinct : orders.Nodup) :
    orders.count o = if o ∈ orders then 1 else 0 := by
  induction orders with
  | nil => simp
  | cons first rest ih =>
    obtain ⟨absent, tailDistinct⟩ := List.nodup_cons.mp distinct
    by_cases eq : first = o
    · subst o
      simp [List.count_eq_zero_of_not_mem absent]
    · simp [List.count_cons_of_ne eq, ih tailDistinct, Ne.symm eq]

/-- Complete enumerations without repeats satisfy the reversal-closure hypothesis. -/
theorem complete_orders_reverse_perm
    (vertices : RootedOrder) (orders : List RootedOrder)
    (distinct : orders.Nodup)
    (complete : ∀ o, o ∈ orders ↔ o.Perm vertices) :
    (orders.map List.reverse).Perm orders := by
  have preservesDistinct : (orders.map List.reverse).Nodup := by
    apply List.pairwise_map.mpr
    apply distinct.imp
    intro a b different same
    apply different
    simpa using congrArg List.reverse same
  apply List.perm_iff_count.mpr
  intro o
  have same : o ∈ orders.map List.reverse ↔ o ∈ orders := by
    constructor
    · rintro membership
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp membership
      exact (complete _).mpr ((List.reverse_perm a).trans ((complete a).mp ha))
    · intro membership
      have reverseMember : o.reverse ∈ orders :=
        (complete _).mpr ((List.reverse_perm o).trans ((complete o).mp membership))
      exact List.mem_map.mpr ⟨o.reverse, reverseMember, List.reverse_reverse o⟩
  have mappedCount := @count_of_distinct _ instBEqOfDecidableEq _ _ _ o preservesDistinct
  have originalCount := @count_of_distinct _ instBEqOfDecidableEq _ _ _ o distinct
  by_cases member : o ∈ orders
  · simp [same.mpr member] at mappedCount
    simp [member] at originalCount
    exact mappedCount.trans originalCount.symm
  · simp [mt same.mp member] at mappedCount
    simp [member] at originalCount
    exact mappedCount.trans originalCount.symm

/-- The directed accepted count for all permutations of the non-root vertices
is twice the count restricted to the smaller of the two directions. -/
theorem complete_orders_accepted_length
    (vertices : RootedOrder) (orders : List RootedOrder)
    (verticesDistinct : vertices.Nodup) (long : 2 ≤ vertices.length)
    (ordersDistinct : orders.Nodup)
    (complete : ∀ o, o ∈ orders ↔ o.Perm vertices)
    (accept : RootedOrder → Bool) (invariant : ∀ o, accept o.reverse = accept o) :
    (orders.filter accept).length =
      2 * ((orders.filter accept).filter canonical).length := by
  apply accepted_length_eq_twice_canonical orders accept
    (complete_orders_reverse_perm vertices orders ordersDistinct complete) invariant
  intro o member
  have perm := (complete o).mp member
  exact ⟨perm.symm.nodup verticesDistinct, perm.length_eq ▸ long⟩

end PolygonalizationCounting
