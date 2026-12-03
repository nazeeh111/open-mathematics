import Std
namespace Adam.CutVertex

variable {V : Type} [DecidableEq V]
-- In the base tournament A is the true side of side, and B the false side.
-- The apex is represented separately by its outgoing/incoming predicates.
structure Word (V : Type) where
  head : V
  tail : List V

def chain (E : V → V → Bool) (h : V) : List V → Bool
  | [] => true
  | t :: ts => E h t && chain E t ts

def last (h : V) : List V → V
  | [] => h
  | t :: ts => last t ts

def simple (E : V → V → Bool) (w : Word V) :=
  decide (w.head :: w.tail).Nodup && chain E w.head w.tail

-- Given a directed path ending in A, forbid any occurrence of B by induction.
theorem stay (E : V → V → Bool) (side : V → Bool)
    (back : ∀ i j, E i j = true → side j = true → side i = true)
    (h : V) (ts : List V) (walk : chain E h ts = true)
    (endA : side (last h ts) = true) : ((h :: ts).all side) = true := by
  induction ts generalizing h with
  | nil => simpa [last] using endA
  | cons t ts ih =>
    simp only [chain, Bool.and_eq_true] at walk
    obtain ⟨edge, more⟩ := walk
    have allA := ih t more endA
    have headA : side t = true := List.all_eq_true.mp allA t List.mem_cons_self
    simp [List.all_cons, back h t edge headA, allA]

def U (E : V → V → Bool) (side O : V → Bool) (w : Word V) :=
  simple E w && O w.head && (w.head :: w.tail).all side

def Bpaths (E : V → V → Bool) (side I : V → Bool) (w : Word V) :=
  simple E w && (w.head :: w.tail).all (fun i => !(side i)) && I (last w.head w.tail)

-- A gained cycle is x,head,...,a,x after reversal; the word includes a.
def gained (E : V → V → Bool) (O : V → Bool) (a : V) (w : Word V) :=
  simple E w && O w.head && (last w.head w.tail == a) && !w.tail.isEmpty

-- A lost cycle is x,a,head,...,last,x before reversal; the word omits a.
def lost (E : V → V → Bool) (I : V → Bool) (a : V) (w : Word V) :=
  simple E w && E a w.head && decide (a ∉ w.head :: w.tail) && I (last w.head w.tail)

theorem gained_in_U (E : V → V → Bool) (side O : V → Bool) (a : V)
    (aa : side a = true)
    (back : ∀ i j, E i j = true → side j = true → side i = true)
    (w : Word V) (g : gained E O a w = true) : U E side O w = true := by
  simp only [gained, Bool.and_eq_true, beq_iff_eq] at g
  have hw := g.1.1.1
  simp only [simple, Bool.and_eq_true] at hw
  have stays := stay E side back w.head w.tail hw.2
    (g.1.2 ▸ aa)
  simp [U, g.1.1.1, g.1.1.2, stays]

theorem B_in_lost (E : V → V → Bool) (side I : V → Bool) (a : V)
    (aa : side a = true)
    (forward : ∀ i j, side i = true → side j = false → E i j = true)
    (w : Word V) (b : Bpaths E side I w = true) : lost E I a w = true := by
  simp only [Bpaths, Bool.and_eq_true] at b
  have allB := List.all_eq_true.mp b.1.2
  have headB : side w.head = false := by simpa using allB w.head List.mem_cons_self
  have absent : a ∉ w.head :: w.tail := by
    intro mem
    have := allB a mem
    simp [aa] at this
  simp [lost, b.1.1, forward a w.head aa headB, absent, b.2]

private theorem compare {W : Type} (g u : W → Bool)
    (sub : ∀ w, g w = true → u w = true) (ws : List W) :
    (ws.filter g).length ≤ (ws.filter u).length ∧
    ((∃ w ∈ ws, g w = false ∧ u w = true) →
      (ws.filter g).length < (ws.filter u).length) := by
  induction ws with
  | nil => simp
  | cons w t ih =>
    cases hg : g w <;> cases hu : u w <;> simp_all [List.filter_cons, List.mem_cons] <;> grind

theorem bounds (E : V → V → Bool) (side O I : V → Bool) (a : V)
    (aa : side a = true) (oa : O a = true)
    (back : ∀ i j, E i j = true → side j = true → side i = true)
    (forward : ∀ i j, side i = true → side j = false → E i j = true)
    (ws : List (Word V)) (singleton : ⟨a,[]⟩ ∈ ws) :
    (ws.filter (gained E O a)).length < (ws.filter (U E side O)).length ∧
    (ws.filter (Bpaths E side I)).length ≤ (ws.filter (lost E I a)).length := by
  constructor
  · apply (compare _ _ (gained_in_U E side O a aa back) ws).2
    exact ⟨⟨a,[]⟩,singleton,by simp [gained],by simp [U,simple,chain,aa,oa]⟩
  · exact (compare _ _ (B_in_lost E side I a aa forward) ws).1

private theorem chainSnoc (E : V → V → Bool) (h b : V) (ts : List V)
    (walk : chain E h ts = true) (edge : E (last h ts) b = true) :
    chain E h (ts ++ [b]) = true := by
  induction ts generalizing h with
  | nil => simpa [chain,last] using edge
  | cons t ts ih =>
    simp only [chain, Bool.and_eq_true] at walk
    simp [chain, walk.1, ih t walk.2 edge]

private theorem lastMember (h : V) (ts : List V) : last h ts ∈ h :: ts := by
  induction ts generalizing h with
  | nil => simp [last]
  | cons t ts ih => exact List.mem_cons_of_mem _ (ih t)

private theorem freshEnd (ts : List V) (b : V) (nd : ts.Nodup) (absent : b ∉ ts) :
    (ts ++ [b]).Nodup := by
  induction ts with
  | nil => simp
  | cons v ts ih =>
    simp only [List.nodup_cons] at nd
    simp_all [List.nodup_cons, eq_comm]

-- A prefix lying in A can receive any B vertex as its last member.
theorem prefixCompletion (E : V → V → Bool) (side : V → Bool)
    (forward : ∀ i j, side i = true → side j = false → E i j = true)
    (h b : V) (ts : List V) (hb : side b = false)
    (allA : ∀ v ∈ h :: ts, side v = true)
    (walk : simple E ⟨h,ts⟩ = true) :
    simple E ⟨h,ts ++ [b]⟩ = true := by
  have memLast := lastMember h ts
  have absent : b ∉ h :: ts := fun mem => by simpa [hb] using allA b mem
  simp only [simple, Bool.and_eq_true, decide_eq_true_eq] at walk ⊢
  constructor
  · change ((h :: ts) ++ [b]).Nodup
    exact freshEnd _ b walk.1 absent
  · exact chainSnoc E h b ts walk.2 (forward _ b (allA _ memLast) hb)

#print axioms prefixCompletion
#print axioms bounds
end Adam.CutVertex
