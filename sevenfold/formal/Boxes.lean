import Angles
/-! Count distinct dimension triples through the spectrum of graph distances.
For a cuboid, the graph distances from any one corner to the other seven
are exactly the nonempty subset sums of the side lengths. -/
namespace Nets

structure Box where
  a : Nat
  b : Nat
  c : Nat
  deriving DecidableEq

def Sorted (d : Box) : Prop := 0 < d.a ∧ d.a ≤ d.b ∧ d.b ≤ d.c

def spectrum (d : Box) : List Nat :=
  [d.a, d.b, min d.c (d.a+d.b), max d.c (d.a+d.b), d.a+d.c, d.b+d.c, d.a+d.b+d.c]

theorem spectrum_ordered {d : Box} (h : Sorted d) :
    (spectrum d).Pairwise (· ≤ ·) := by
  obtain ⟨pa,ab,bc⟩ := h
  simp [spectrum] <;> omega

def recover : List Nat → Box
  | [x,y,_,_,_,_,z] => ⟨x,y,z-x-y⟩
  | _ => ⟨0,0,0⟩

theorem recover_box (b : Box) : recover (spectrum b) = b := by
  cases b with
  | mk a b c =>
    simp only [spectrum,recover]
    congr 1
    omega

theorem nodup_size {α : Type} (l a : List α)
    (n : l.Nodup) (sub : ∀ x, x ∈ l → x ∈ a) : l.length ≤ a.length := by
  induction l generalizing a with
  | nil => simp
  | cons x l ih =>
    obtain ⟨u,v,rfl⟩ := List.append_of_mem (sub x (by simp))
    obtain ⟨h,t⟩ := List.nodup_cons.mp n
    have ub : ∀ y, y ∈ l → y ∈ u++v := by
      intro y hy
      have k := sub y (List.mem_cons_of_mem _ hy)
      have e : y ≠ x := by intro f; subst y; exact h hy
      simpa [e] using k
    have r := ih (u++v) t ub
    simp only [List.length_append,List.length_cons] at r ⊢
    omega

/-- The geometry supplies one intrinsic distance measurement per placed plan.
    Plans that do not give a cuboid may be assigned any list. -/
structure Sheet where
  w : Word
  F : Word
  P : Nat
  hf : Prim w F
  turn : ∀ s, F (s+P)-F s=4
  distances : Placement → List Nat

def Realizes (S : Sheet) (d : Box) : Prop :=
  Sorted d ∧ ∃ t : Placement,
     (0 ≤ t.s ∧ t.s < (S.P:Int) ∧ t.p.width=S.P ∧ LeafWalk S.w t.s t.p)
       ∧ S.distances t = spectrum d

theorem few_boxes (S : Sheet) : Few cap13 (Realizes S) := by
  apply (sector_bound S.w S.F S.P S.hf S.turn).image (fun t => recover (S.distances t))
  rintro d ⟨_,t,h,dist⟩
  exact ⟨t,h,by rw [dist]; exact recover_box d⟩

private theorem obstruction (K : Nat) (cap : ∀ S, Few K (Realizes S)) :
    ¬ ∀ k : Nat, ∃ (S : Sheet) (l : List Box),
      l.Nodup ∧ k ≤ l.length ∧ ∀ d ∈ l, Realizes S d := by
  intro all
  obtain ⟨s,l,n,b,f⟩ := all (K + 1)
  obtain ⟨a,small,covers⟩ := cap s
  have h := nodup_size l a n (fun x hx => covers x (f x hx))
  exact Nat.not_succ_le_self K (Nat.le_trans b (Nat.le_trans h small))

theorem not_arbitrary :
    ¬ ∀ k : Nat, ∃ (S : Sheet) (l : List Box),
      l.Nodup ∧ k ≤ l.length ∧ ∀ d ∈ l, Realizes S d :=
  obstruction cap13 few_boxes

theorem fewer_than_googol (S : Sheet) (l : List Box)
    (nodup : l.Nodup) (targets : ∀ d ∈ l, Realizes S d) : l.length < 10^100 := by
  obtain ⟨a,ha,cover⟩ := few_boxes S
  have h := nodup_size l a nodup (fun x hx => cover x (targets x hx))
  exact Nat.lt_of_le_of_lt (Nat.le_trans h ha) googol

#print axioms fewer_than_googol
#print axioms not_arbitrary
end Nets
