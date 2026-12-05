import CapLeg

namespace BipyramidPocket

/-- An oriented walk starting at v and continuing along the given list. -/
def From {α} (edge : α → α → Prop) : α → List α → Prop
  | _, [] => True
  | a, b::rest => edge a b ∧ From edge b rest

def Walk {α} (edge : α → α → Prop) : List α → Prop
  | [] => True
  | a::rest => From edge a rest

private theorem join {α} (e : α → α → Prop) (a b : α) (via tail : List α)
    (h : From e a (via++[b])) (k : From e b tail) :
    From e a (via++b::tail) := by
  induction via generalizing a with
  | nil => exact ⟨h.1,k⟩
  | cons x via ih => exact ⟨h.1,ih x h.2⟩

def expanded {α β} (cell : β → α) (extra : β → List α) (core : List β) :=
  core.flatMap (fun v => cell v :: extra v)

private theorem liftWalk {α β} (cell : β → α) (extra : β → List α)
    (e : α → α → Prop) (links : β → β → Prop)
    (inside : ∀ v, From e (cell v) (extra v))
    (between : ∀ v w, links v w → From e (cell v) (extra v ++ [cell w])) :
    ∀ core, Walk links core → Walk e (expanded cell extra core)
  | [],_ => trivial
  | [a],_ => by simpa [expanded,Walk] using inside a
  | a::b::rest,h => by
    have tail := liftWalk cell extra e links inside between (b::rest) h.2
    exact join e (cell a) (cell b) (extra a) _ (between a b h.1) tail

private theorem indexWalk {α} (e : α → α → Prop) :
    ∀ {m} (f : Fin m → α), (∀ i j, i.val+1=j.val → e (f i) (f j)) →
      Walk e (List.ofFn f) := by
  intro m
  induction m with
  | zero => intro f h; simp [Walk]
  | succ m ih =>
    intro f h
    cases m with
    | zero => simp [Walk,From]
    | succ k =>
      let g := fun (i : Fin (k+1)) => f i.succ
      have tail : Walk e (List.ofFn g) := ih g (fun i j hij =>
        h i.succ j.succ (by dsimp; omega))
      rw [List.ofFn_succ] at tail
      rw [List.ofFn_succ,List.ofFn_succ]
      exact ⟨h 0 (Fin.succ 0) rfl,tail⟩

private theorem nodupIndex {m} {α} {f : Fin m → α}
    (inj : ∀ i j, f i=f j → i=j) : (List.ofFn f).Nodup := by
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj lt
  simp only [List.getElem_ofFn]
  intro eq
  have same := congrArg Fin.val (inj _ _ eq)
  change i=j at same
  omega

private theorem first_expanded {α β} {cell : β → α} {extra : β → List α}
    {core : List β} {a : β} (h : core.head?=some a) :
    (expanded cell extra core).head?=some (cell a) := by
  obtain ⟨tail,rfl⟩ := List.head?_eq_some_iff.mp h
  simp [expanded]

private theorem last_expanded {α β} {cell : β → α} {extra : β → List α}
    {core : List β} {a : β} (h : core.getLast?=some a) (finalEmpty : extra a = []) :
    (expanded cell extra core).getLast?=some (cell a) := by
  obtain ⟨pre,rfl⟩ := List.getLast?_eq_some_iff.mp h
  simp [expanded,List.flatMap_append,finalEmpty]

/-- Number the columns starting at the pocket's closing chord (column 0).
Visit the upper row to its far end, cross the end rung, and return along
the lower row to column 0. The list extra(v) stores the outside cells
encountered immediately after central cell v, oriented along that step.
An unmarked contact has an empty list. -/
theorem pocket {α : Type} {n : Nat} (positive : 0<n)
    (cell : Bool × Fin n → α) (extra : Bool × Fin n → List α) (edge : α → α → Prop)
    (inside : ∀ v, From edge (cell v) (extra v))
    (link : ∀ i j : Fin (n+n), i.val+1=j.val →
      From edge (cell (CapLeg.visit i)) (extra (CapLeg.visit i) ++ [cell (CapLeg.visit j)]))
    (individual : ∀ v, (cell v :: extra v).Nodup)
    (disjoint : ∀ v w, v ≠ w → ∀ x ∈ cell v :: extra v, x ∉ cell w :: extra w)
    (ends : extra (true,⟨0,positive⟩)=[]) :
    let p := expanded cell extra (List.ofFn (CapLeg.visit (n:=n)))
    p.Nodup ∧ Walk edge p ∧
      p.head?=some (cell (false,⟨0,positive⟩)) ∧ p.getLast?=some (cell (true,⟨0,positive⟩)) ∧
      ∀ x, x ∈ p ↔ ∃ v, x=cell v ∨ x ∈ extra v := by
  let core := List.ofFn (CapLeg.visit (n:=n))
  have nd : core.Nodup := nodupIndex (fun _ _ => CapLeg.distinct)
  let next (v w : Bool × Fin n) := ∃ i j : Fin (n+n),
    i.val+1=j.val ∧ CapLeg.visit i=v ∧ CapLeg.visit j=w
  have hcore : Walk next core := indexWalk next _ (fun i j hij => ⟨i,j,hij,rfl,rfl⟩)
  have hne : core ≠ [] := by simp [core]; omega
  have hfirst := List.head_ofFn (f:=CapLeg.visit (n:=n)) hne
  have hlast := List.getLast_ofFn (f:=CapLeg.visit (n:=n)) hne
  have ep := CapLeg.endpoints positive
  dsimp only
  refine ⟨?_, liftWalk cell extra edge next inside (by
    rintro v w ⟨i,j,hij,rfl,rfl⟩
    exact link i j hij) _ hcore, ?_, ?_, ?_⟩
  · apply List.pairwise_flatMap.mpr
    refine ⟨fun v _ => individual v,nd.imp ?_⟩
    intro v w ne x hx y hy
    change x ≠ y
    rintro rfl
    exact disjoint v w ne x hx hy
  · apply first_expanded
    exact (List.head?_eq_head hne).trans (congrArg some (hfirst.trans ep.1))
  · apply last_expanded _ ends
    exact (List.getLast?_eq_getLast hne).trans (congrArg some (hlast.trans ep.2))
  · intro x
    constructor
    · rintro h
      obtain ⟨v,_,hx⟩ := List.mem_flatMap.mp h
      exact ⟨v,List.mem_cons.mp hx⟩
    · rintro ⟨v,hx⟩
      exact List.mem_flatMap.mpr ⟨v,List.mem_ofFn.mpr (CapLeg.covers v),List.mem_cons.mpr hx⟩

private theorem walk_join {α} (e : α → α → Prop) (pre tail : List α) (v : α)
    (left : Walk e (pre++[v])) (right : From e v tail) :
    Walk e (pre++v::tail) := by
  cases pre with
  | nil => exact right
  | cons x xs => exact join e x v xs tail left right

/-- Alternating pole of entry at fan column i. -/
def layer (i : Nat) := i%2 == 1

theorem layer_step (i : Nat) : layer (i+1) = !(layer i) := by
  by_cases odd : i%2=1
  · simp [layer,odd,show (i+1)%2 ≠ 1 by omega]
  · simp [layer,odd,show (i+1)%2 = 1 by omega]

def entry {α n} (cell : Bool × Fin n → α) (i : Fin n) := cell (layer i.val,i)
def leave {α n} (cell : Bool × Fin n → α) (i : Fin n) := cell (!(layer i.val),i)
def column {α n} (cell : Bool × Fin n → α) (rung : Fin n → List α) (i : Fin n) :=
  entry cell i :: (rung i ++ [leave cell i])

/-- In each central column an arbitrarily long path crosses from its
entry pole to its other pole. The first and last extra intervals (possibly
empty) are oriented toward and away from the contact cells respectively.
Even a single column permits both extra end intervals. -/
theorem central_fan {α n} (hn : 0<n) (edge : α → α → Prop)
    (cell : Bool × Fin n → α) (rung : Fin n → List α) (pre post : List α)
    (rungs : ∀ i, From edge (entry cell i) (rung i ++ [leave cell i]))
    (rail : ∀ (i j : Fin n), i.val+1=j.val → ∀ row,
      edge (cell (row,i)) (cell (row,j)))
    (start : Walk edge (pre ++ [entry cell ⟨0,hn⟩]))
    (finish : From edge (leave cell ⟨n-1,by omega⟩) post)
    (unit : ∀ i, (column cell rung i).Nodup)
    (apart : ∀ i j, i ≠ j → ∀ v ∈ column cell rung i, v ∉ column cell rung j)
    (preUnique : pre.Nodup) (postUnique : post.Nodup)
    (preApart : ∀ v ∈ pre, v ∉ post ∧ ∀ i, v ∉ column cell rung i)
    (postApart : ∀ v ∈ post, ∀ i, v ∉ column cell rung i) :
    let all := pre ++ ((List.finRange n).flatMap (column cell rung)) ++ post
    all.Nodup ∧ Walk edge all ∧
      ∀ v, v ∈ all ↔ v ∈ pre ∨ v ∈ post ∨ ∃ i,
        v=cell (false,i) ∨ v=cell (true,i) ∨ v ∈ rung i := by
  let part := (List.finRange n).flatMap (column cell rung)
  have inpart {v} : v ∈ part ↔ ∃ i, v ∈ column cell rung i := by
    simp [part,List.mem_flatMap,List.finRange]
  have nd : (List.finRange n).Nodup := nodupIndex (f:=fun i : Fin n => i) (fun _ _ h => h)
  have allDistinct : part.Nodup := by
    apply List.pairwise_flatMap.mpr
    refine ⟨fun i _ => unit i,nd.imp ?_⟩
    intro i j ne x hx y hy
    change x ≠ y
    rintro rfl
    exact apart i j ne x hx hy
  let follows (i j : Fin n) := i.val+1=j.val
  have ordered : Walk follows (List.finRange n) := indexWalk _ _ (fun _ _ h => h)
  have trip : Walk edge part := by
    apply liftWalk (entry cell) (fun i => rung i ++ [leave cell i]) edge follows rungs _ _ ordered
    intro i j h
    have eq : layer j.val = !(layer i.val) := by rw [← h]; exact layer_step _
    have step : edge (leave cell i) (entry cell j) := by
      dsimp [entry,leave]
      rw [eq]
      exact rail i j h _
    simpa only [List.append_assoc,List.singleton_append] using
      join edge (entry cell i) (leave cell i) (rung i) [entry cell j] (rungs i) (⟨step,trivial⟩)
  have nonempty : (List.finRange n) ≠ [] := by simp [List.finRange]; omega
  have first : (List.finRange n).head?=some (⟨0,hn⟩ : Fin n) :=
    (List.head?_eq_head nonempty).trans (congrArg some (List.head_ofFn nonempty))
  have last : (List.finRange n).getLast?=some (⟨n-1,by omega⟩ : Fin n) :=
    (List.getLast?_eq_getLast nonempty).trans (congrArg some (List.getLast_ofFn nonempty))
  have hfirst : part.head? = some (entry cell ⟨0,hn⟩) :=
    first_expanded (extra:=fun i=>rung i++[leave cell i]) first
  have hlast : part.getLast? = some (leave cell ⟨n-1,by omega⟩) := by
    obtain ⟨before,eq⟩ := List.getLast?_eq_some_iff.mp last
    simp [part,eq,List.flatMap_append,column]
    exact List.getLast?_eq_some_iff.mpr ⟨_ :: _,rfl⟩
  have walkPre : Walk edge (pre++part) := by
    obtain ⟨tail,eq⟩ := List.head?_eq_some_iff.mp hfirst
    rw [eq] at trip ⊢
    exact walk_join edge _ _ _ start trip
  have fullWalk : Walk edge (pre++part++post) := by
    have beforeLast : (pre++part).getLast?=some (leave cell ⟨n-1,by omega⟩) := by simp [hlast]
    obtain ⟨before,eq⟩ := List.getLast?_eq_some_iff.mp beforeLast
    rw [eq] at walkPre ⊢
    simpa only [List.append_assoc,List.singleton_append] using walk_join edge _ _ _ walkPre finish
  refine ⟨?_,fullWalk,?_⟩
  · apply List.pairwise_append.mpr
    refine ⟨List.pairwise_append.mpr ⟨preUnique,allDistinct,?_⟩,postUnique,?_⟩
    · intro x hx y hy
      rintro rfl
      obtain ⟨i,hi⟩ := inpart.mp hy
      exact (preApart x hx).2 i hi
    · intro x hx y hy
      rintro rfl
      rcases List.mem_append.mp hx with h | h
      · exact (preApart x h).1 hy
      · obtain ⟨i,hi⟩ := inpart.mp h
        exact postApart x hy i hi
  · intro v
    change v ∈ pre++part++post ↔ _
    simp only [List.mem_append,inpart]
    have h (i : Fin n) : v ∈ column cell rung i ↔
        v=cell (false,i) ∨ v=cell (true,i) ∨ v ∈ rung i := by
      cases he : layer i.val <;> simp [column,entry,leave,he,or_comm,or_left_comm,or_assoc]
    simp only [h,or_comm,or_left_comm,or_assoc]

#print axioms pocket
#print axioms central_fan
end BipyramidPocket
