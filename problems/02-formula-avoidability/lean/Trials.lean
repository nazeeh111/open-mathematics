import CompileRows

/-!
Local consistency tests on the compiled gaps. An entry in the search
order chooses a descriptor slot. The only tests made at that point concern
contiguous sublists whose slots have already been filled in. The order is
an untrusted hint. A successful leaf must have filled in every slot.
-/

namespace FormulaAvoidability.B5.Marked

open Descent

abbrev Clips := List (List Part)
abbrev Palette := Slot → List Event
abbrev Known := Slot → Bool

def Row.clips : Row Part → Clips
  | .last u => [u]
  | .step u _ r => u :: r.clips

def lines (q : List (Row Part)) : Clips := q.flatMap Row.clips

def Placed (B : Board β) (R : Values) (s : List Part) : Prop :=
  ∃ i, (run B R s).mask.testBit i = true

variable {B : Board β} {R R' : Values} {s t : List Part}

theorem Placed.nonzero (h : Placed B R s) : (run B R s).mask != 0 := by
  obtain ⟨i,h⟩ := h
  apply bne_iff_ne.mpr
  intro eq
  simp [eq] at h

theorem Placed.tail {x : Part} (h : Placed B R (x :: s)) : Placed B R s := by
  obtain ⟨i,h⟩ := h
  exact ⟨_, ((Piece.test_cat _ _ _).mp h).2⟩

private theorem placed_prefix {i : Nat}
    (h : (run B R (s ++ t)).mask.testBit i = true) :
    (run B R s).mask.testBit i = true := by
  induction s generalizing i with
  | nil =>
    induction t generalizing i with
    | nil => exact h
    | cons x t ih =>
      obtain ⟨-,e⟩ := (Piece.test_cat _ _ _).mp h
      have h₁ := ih (i := i + (atom R x).span) e
      change B.full.testBit _ = true at h₁ ⊢
      rw [Board.full, Nat.testBit_two_pow_sub_one, decide_eq_true_eq] at h₁ ⊢
      omega
  | cons x s ih =>
    obtain ⟨b,e⟩ := (Piece.test_cat _ _ _).mp h
    exact (Piece.test_cat _ _ _).mpr ⟨b,ih e⟩

theorem Placed.clip (h : Placed B R s) (ht : t <:+: s) : Placed B R t := by
  obtain ⟨u,v,rfl⟩ := ht
  rw [List.append_assoc] at h
  induction u with
  | nil =>
    obtain ⟨i,h⟩ := h
    exact ⟨i,placed_prefix h⟩
  | cons a u ih => exact ih h.tail

def visible (known : Known) : Part → Bool
  | .inl _ => true
  | .inr z => known z

def mentions (v : Slot) : Part → Bool
  | .inl _ => false
  | .inr z => z == v

/-- At each scan position, include the longest available subinterval
starting here if it begins at a component boundary and uses the new slot. -/
def sweep (known : Known) (v : Slot) : Bool → List Part → Clips
  | _, [] => []
  | start, x :: xs =>
    if visible known x then
      let rest := sweep known v false xs
      if start then
        let u := x :: xs.takeWhile (visible known)
        if u.any (mentions v) then u :: rest else rest
      else rest
    else sweep known v true xs

def tests (known : Known) (v : Slot) (clips : Clips) : Clips :=
  clips.flatMap (sweep known v true)

private theorem sweep_sound {known : Known} {v : Slot} {flag : Bool}
    (h : t ∈ sweep known v flag s) :
    t <:+: s ∧ ∀ a ∈ t, visible known a = true := by
  induction s generalizing flag with
  | nil => simp [sweep] at h
  | cons x s ih =>
    have sub (f : Bool) (g : t ∈ sweep known v f s) :
        t <:+: x :: s ∧ ∀ a ∈ t, visible known a = true := by
      obtain ⟨inside,all⟩ := ih g
      exact ⟨inside.trans (List.suffix_cons x s).isInfix,all⟩
    rw [sweep] at h
    split at h
    · rename_i yes
      dsimp only at h
      split at h
      · split at h
        · rcases List.mem_cons.mp h with rfl | h
          · constructor
            · obtain ⟨r,e⟩ := List.takeWhile_prefix (l := s) (visible known)
              exact ⟨[],r,by simp only [List.nil_append,List.cons_append,e]⟩
            · intro a ha
              rcases List.mem_cons.mp ha with rfl | ha
              · exact yes
              · have kept (z : List Part) (e : a ∈ z.takeWhile (visible known)) :
                    visible known a = true := by
                  induction z with
                  | nil => simp at e
                  | cons p z hz =>
                    by_cases hp : visible known p = true
                    · rw [List.takeWhile_cons_of_pos hp] at e
                      rcases List.mem_cons.mp e with rfl | hh
                      · exact hp
                      · exact hz hh
                    · simp [List.takeWhile, hp] at e
                exact kept _ ha
          · exact sub _ h
        · exact sub _ h
      · exact sub _ h
    · exact sub _ h

theorem Placed.congr {known : Known}
    (h : Placed B R s)
    (agrees : ∀ v, known v = true → R v = R' v)
    (ok : ∀ a ∈ s, visible known a = true) : Placed B R' s := by
  have e : run B R' s = run B R s := by
    clear h
    induction s with
    | nil => rfl
    | cons x s ih =>
      have eq : atom R' x = atom R x := by
        cases x with
        | inl => rfl
        | inr z => rw [atom, atom, agrees z (ok _ List.mem_cons_self)]
      rw [run, run, eq, ih (fun _ mem => ok _ (List.mem_cons_of_mem _ mem))]
  unfold Placed
  rw [e]
  exact h

def passes (B : Board β) (R : Values) (tests : Clips) : Bool :=
  tests.all fun s => (run B R s).mask != 0

theorem passes_of_placed {known : Known} {clips : Clips}
    (placed : ∀ s ∈ clips, Placed B R s) (v : Slot)
    (agrees : ∀ j, known j = true → R j = R' j) :
    passes B R' (tests known v clips) = true := by
  apply List.all_eq_true.mpr
  intro t ht
  obtain ⟨s,hs,h⟩ := List.mem_flatMap.mp ht
  obtain ⟨inside,hz⟩ := sweep_sound h
  exact (((placed _ hs).clip inside).congr agrees hz).nonzero

def everySlot : List Slot :=
  [(0,false),(0,true),(1,false),(1,true),(2,false),(2,true),(3,false),(3,true)]

theorem every_slot (v : Slot) : v ∈ everySlot :=
  (show ∀ i b, (i,b) ∈ everySlot by decide) v.1 v.2

def put (f : Slot → α) (i : Slot) (x : α) : Slot → α := fun j => if j = i then x else f j

def explore (B : Board β) (dom : Palette) (clips : Clips) (done : Values → Bool) :
    List Slot → Known → Values → Bool
  | [], known, R => everySlot.all known && done R
  | i :: is, known, R =>
    let now := put known i true
    let runTests := tests now i clips
    (dom i).all fun x =>
      let R' := put R i x
      if passes B R' runTests then explore B dom clips done is now R' else true

def Belongs (R : Values) (dom : Palette) := ∀ i, R i ∈ dom i

theorem explore_sound {dom : Palette} {clips : Clips} {done : Values → Bool}
    {seq : List Slot} {known : Known} (mem : Belongs R dom)
    (placed : ∀ s ∈ clips, Placed B R s) (agrees : ∀ j, known j = true → R j = R' j)
    (passed : explore B dom clips done seq known R' = true) : done R = true := by
  induction seq generalizing known R' with
  | nil =>
    rw [explore, Bool.and_eq_true] at passed
    have e : R = R' := funext fun i => agrees i (List.all_eq_true.mp passed.1 _ (every_slot i))
    rw [e]
    exact passed.2
  | cons i is ih =>
    have more : ∀ j, put known i true j = true → R j = put R' i (R i) j := by
      intro j hi
      by_cases eq : j = i
      · simp [put,eq]
      · exact (agrees j (by simpa [put,eq] using hi)).trans (by simp [put,eq])
    rw [explore] at passed
    have branch := List.all_eq_true.mp passed _ (mem i)
    apply ih more
    exact (if_pos (passes_of_placed placed i more)).symm.trans branch

def single (dom : Palette) : Known := fun i => (dom i).length == 1

def initial (dom : Palette) : Values := fun i => (dom i).headD ⟨0,⟨0,0⟩⟩

def tryOrder (B : Board β) (dom : Palette) (clips : Clips) (seq : List Slot)
    (done : Values → Bool) : Bool :=
  if everySlot.any (fun i => (dom i).isEmpty) then true
  else if passes B (initial dom) (clips.flatMap (fun s =>
      if s.all (visible (single dom)) then [s] else [])) then
    explore B dom clips done seq (single dom) (initial dom)
  else true

theorem tryOrder_sound {dom : Palette} {clips : Clips} {done : Values → Bool}
    {seq : List Slot} (mem : Belongs R dom) (placed : ∀ s ∈ clips, Placed B R s)
    (ok : tryOrder B dom clips seq done = true) : done R = true := by
  have first (i : Slot) (one : single dom i = true) : R i = initial dom i := by
    have member := mem i
    simp only [single,beq_iff_eq] at one
    unfold initial
    cases eq : dom i with
    | nil => simp [eq] at one
    | cons a t =>
      simp [eq] at one
      simpa [eq,one] using member
  rw [tryOrder] at ok
  split at ok
  · rename_i empty
    obtain ⟨i,_,hi⟩ := List.any_eq_true.mp empty
    have := mem i
    simp [List.isEmpty_iff.mp hi] at this
  · split at ok
    · exact explore_sound mem placed first ok
    · rename_i bad
      exfalso
      apply bad
      apply List.all_eq_true.mpr
      intro s hs
      obtain ⟨t,ht,h⟩ := List.mem_flatMap.mp hs
      split at h
      · simp at h
        subst t
        exact ((placed s ht).congr first (List.all_eq_true.mp (by assumption))).nonzero
      · simp at h

#print axioms tryOrder_sound

end FormulaAvoidability.B5.Marked
