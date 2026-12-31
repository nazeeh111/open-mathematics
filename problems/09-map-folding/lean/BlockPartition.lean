import BlockBounds

/-! A division partitions all surviving steps. Exactly one interval
keeps the signs on the original path. Every interval has the same
ranks as before, and the sign that makes it active is unique. -/
namespace Morgan.Bank.Road
open Arches Comb Sweep DiskWords

variable {r : Road} {i j k n z : Nat} {a b : Bool}


variable {v : List Nat} {x y p q : Nat}

theorem InRun.lower (d : r.InRun x y) (c : r.Core)
    (s : ∀ k ∈ v, r.Branch k) (u : x≤r.len) (b : y≤r.len)
    (h : r.FlatLower v x) : r.FlatLower v y := by
  have w := d.move_wind c.good u b
  have f (i) (e : i∈v) : r.lowerAt x i=r.lowerAt y i := by
    have a := s i e
    have t := d i a.within a.pulse
    rw [lowerAt,lowerAt,w _ a.within a.pulse]
    split <;> split <;> omega
  intro i a j b
  rw [← f i a,← f j b]
  exact h _ a _ b

theorem DivisionBlock.last (a : r.DivisionBlock v i j)
    (b : r.DivisionBlock v i k) (d : r.BySplits x v) (c : r.Core) :
    k≤j := by
  apply Nat.le_of_not_gt
  intro o
  have g := (d.tour c).steps
  have t := g k b.right
  have f := g j a.right
  obtain ⟨l,⟨e,s⟩,m⟩ := pick_first (fun l => j<l ∧ r.straight l) ⟨k,o,t.pulse⟩
  have u : l≤k := Nat.le_of_not_gt (fun z => m k z ⟨o,t.pulse⟩)
  have y := a.order
  have n : r.InRun (j+1) l := by
    intro q _ w
    exact ⟨fun p => Nat.le_of_not_gt (fun z => m q z ⟨p,w⟩),fun _ => by omega⟩
  exact b.inner l (b.full d c (by omega) u s) (by omega) u
    (n.lower c g f.within (Nat.le_trans u (Nat.le_of_lt t.within)) a.stop)

theorem DivisionBlock.separate (a : r.DivisionBlock v i j)
    (b : r.DivisionBlock v p q) (d : r.BySplits x v) (c : r.Core) :
    (i=p ∧ j=q) ∨ j<p ∨ q<i := by
  by_cases o : i=p
  · subst p
    exact .inl ⟨rfl,Nat.le_antisymm (b.last a d c) (a.last b d c)⟩
  have t := a.inner _ b.left
  have h := b.inner _ a.left
  have := b.start
  have := a.start
  rcases Nat.lt_or_gt_of_ne o with g|g
  · exact .inr (.inl (Nat.lt_of_not_ge (fun e => t g e b.start)))
  exact .inr (.inr (Nat.lt_of_not_ge (fun e => h g e a.start)))

theorem Active.exclusive (a : r.Active) (m : i<r.len)
    (s : r.straight i) : ¬r.otherSign.Active := by
  intro h
  have v := (a _ m s).2
  have t := (h i m ((other_straight _ _).mpr s)).2
  rw [other_total,other_weight] at t
  change total (r.signal i) r.len = _ at v
  change -total (r.signal i) r.len =
    (if (!r.dir i) then -(-r.weight i) else 0) at t
  apply nonzero_weight r i
  cases x : r.dir i <;> simp [x] at t v <;> omega

/-- The distinguished block is [i,j]. Both the order of its indices
and all subpath restrictions are with respect to the original map. -/
structure BlockPartition (r : Road) (v : List Nat) (i j : Nat) : Prop where
  covers : ∀ k ∈ v, ∃ p q, r.DivisionBlock v p q ∧ p≤k ∧ k≤q
  separate : ∀ {p q k n}, r.DivisionBlock v p q → r.DivisionBlock v k n →
    (p=k ∧ q=n) ∨ q<k ∨ n<p
  entire : ∀ {p q k}, r.DivisionBlock v p q → p≤k → k≤q → r.straight k → k∈v
  center : r.DivisionBlock v i j
  exists_leaf : ∃ p, r.TipIn v p
  leaves : ∀ p, r.TipIn v p → i≤p ∧ p≤j
  exact_sign : ∀ {p q}, r.DivisionBlock v p q →
    ((r.sectionAt p (q+1)).Active ↔ p=i ∧ q=j) ∧
    ((r.sectionAt p (q+1)).otherSign.Active ↔ ¬(p=i ∧ q=j))

theorem BySplits.partition (d : r.BySplits x v) (c : r.Core) (m : v≠[]) :
    ∃ i j, r.BlockPartition v i j := by
  obtain ⟨k,u⟩ := List.exists_mem_of_ne_nil v m
  have s := d.tour c
  obtain ⟨l,f⟩ := s.find_tip c u
  obtain ⟨i,j,w,b,h⟩ := d.block_at c f.1
  refine ⟨i,j,?_⟩
  constructor
  · exact fun _ e => d.block_at c e
  · exact fun a b => a.separate b d c
  · exact fun a => a.full d c
  · exact w
  · exact ⟨l,f⟩
  · exact fun _ e => (w.leaves s c f e).mp ⟨b,h⟩
  intro p q a
  have same : l≥p ∧ l≤q ↔ p=i ∧ q=j := by
    rcases a.separate w d c with r|r|r <;> omega
  have g := a.classify d c f
  have e := (s.steps p a.left).pulse
  have x1 := a.order
  have n : 0<(r.sectionAt p (q+1)).len := by rw [section_size];omega
  have t : (r.sectionAt p (q+1)).straight 0 := by
    change r.straight (p+0)
    rwa [Nat.add_zero]
  have y : (r.sectionAt p (q+1)).Active → ¬(r.sectionAt p (q+1)).otherSign.Active :=
    fun z => z.exclusive n t
  by_cases eq : p=i ∧ q=j
  · have z := g.1 (same.mpr eq)
    exact ⟨⟨fun _ => eq,fun _ => z⟩,iff_of_false (y z) (fun t => t eq)⟩
  have z := g.2 (fun t => eq (same.mp t))
  exact ⟨iff_of_false (fun e => y e z) eq,⟨fun _ => eq,fun _ => z⟩⟩

#print axioms BySplits.partition
end Morgan.Bank.Road
