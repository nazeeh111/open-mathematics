import Direct.FairScan

/-!
Block i is omitted, every other block has its own limit i.
The two exceptional block indices and the cutoff are fixed by the
blocks alone. They work for all addresses and all starting values.
-/
namespace Direct.Omission
set_option maxHeartbeats 1400000

abbrev Block := ℕ × List Bool
abbrev Blocks := List Block

def paint (a : Block) := word true a.2
def level (a : Block) := inside (paint a)
def empty (l : Blocks) : Prop := ∀ a ∈ l, paint a = []

structure Reply where
  bit : Bool
  probes : ℕ

def add (n : ℕ) (r : Reply) := Reply.mk r.bit (n + r.probes)

def go (i : ℕ) (s : Bool) : Blocks → Reply
  | [] => ⟨s,0⟩
  | a :: l =>
    if a.1 = i then go i s l
    else
      let first := scan i s true a.2
      match first.value with
      | none => ⟨false, first.probes⟩
      | some y => add first.probes (go i y l)

theorem zero (l : Blocks) (h : empty l) (i : ℕ) (s : Bool) :
    (go i s l).bit = s := by
  induction l generalizing s with
  | nil => rfl
  | cons a l ih =>
    have e : word true a.2 = [] := h a (by simp)
    have t : empty l := fun k hk => h k (by simp [hk])
    by_cases a0 : a.1 = i <;>
      simp [go,a0,formula,e,changes,last,add,ih t]

theorem low (l : Blocks) (a : Block) (ha : a ∈ l) (i : ℕ)
    (skip : a.1 ≠ i) (short : i < level a) (s : Bool) :
    (go i s l).bit = false := by
  induction l generalizing s with
  | nil => simp at ha
  | cons x l ih =>
    rcases List.mem_cons.mp ha with eq | mem
    · subst x
      simp [go,skip,overshoot (l := a.2) (q := i) s true short]
    rw [go]
    by_cases e : x.1 = i
    · simp [e,ih mem]
    rw [if_neg e]
    cases a : (scan i s true x.2).value <;> simp [a,add,ih mem]

theorem high (l : Blocks) (ne : ¬empty l) :
    ∃ K : ℕ, ∃ v : Bool, ∀ i : ℕ, K ≠ i →
      (∀ a ∈ l, level a < i) → ∀ s, (go i s l).bit = v := by
  induction l with
  | nil => exact (ne (by simp [empty])).elim
  | cons a l ih =>
    by_cases t : empty l
    · have w : paint a ≠ [] := by
        intro e
        apply ne
        intro x hx
        rcases List.mem_cons.mp hx with h | h
        · exact h.symm ▸ e
        · exact t x h
      obtain ⟨b,bs,h⟩ := List.exists_cons_of_ne_nil w
      refine ⟨a.1,last b bs,?_⟩
      intro i hk bound s
      have e : (scan i s true a.2).value = some (last s (paint a)) :=
        finish s true (bound a (by simp))
      simp [go,hk,e,h,last,add,zero _ t]
    obtain ⟨k,v,tail⟩ := ih t
    refine ⟨k,v,?_⟩
    intro i hk bound s
    have z := tail i hk (fun x h => bound x (by simp [h]))
    have e : (scan i s true a.2).value = some (last s (paint a)) :=
      finish s true (bound a (by simp))
    by_cases h : a.1 = i <;> simp [go,h,e,add,z]

theorem exceptions (l : Blocks) (ne : ¬empty l) :
    ∃ C J K : ℕ, ∃ v : Bool, ∀ i, i ≠ C → i ≠ J → i ≠ K →
      ∀ s, (go i s l).bit = if C < i then v else false := by
  obtain ⟨K,v,tail⟩ := high l ne
  have h : l.toFinset.Nonempty := by
    by_contra no
    exact ne (fun a ha => (no ⟨a,List.mem_toFinset.mpr ha⟩).elim)
  obtain ⟨x,hx,mx⟩ := Finset.exists_max_image l.toFinset level h
  refine ⟨level x,x.1,K,v,?_⟩
  intro i hi hj hk s
  split
  · rename_i hlt
    exact tail i hk.symm (fun a ha => lt_of_le_of_lt
      (mx a (List.mem_toFinset.mpr ha)) hlt) s
  exact low l x (List.mem_toFinset.mp hx) i hj.symm (by omega) s

end Direct.Omission
