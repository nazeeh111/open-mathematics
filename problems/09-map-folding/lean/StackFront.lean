import Reserve

namespace Morgan.Stack
open Sweep

def Walkway (P : Pages) (w : Ranks) (a b : Nat) (s : Int) :=
  a ≠ 0 → b ≠ 0 → Door P (w a) (w b) s

def Hold (U : Live) (w : Ranks) (P : Pages) (i : Nat) :=
  i ≠ 0 → U i ∧ (w i).clear P

structure Valid (U : Live) (w : Ranks) (P : Pages) (g : Gap) : Prop where
  above : Hold U w P g.up
  below : Hold U w P g.dn
  conn : Walkway P w g.up g.dn g.debt

def View (U : Live) (w : Ranks) (P : Pages) (L : List Gap) :=
  ∀ g ∈ L, Valid U w P g

variable {U V : Live} {P Q : Pages} {w v : Ranks} {g : Gap} {i j a b l r : Nat}
  {s : Int} {C D : List Gap} {X Y : List Event} {f : Nat → Nat}

theorem Valid.link (h : Valid U w P (gap i j s)) : Walkway P w i j s := by
  intro n m
  have b := h.conn n m
  simpa [gap,n,m] using b

theorem valid (t : Hold U w P i) (u : Hold U w P j) (h : Walkway P w i j s) :
    Valid U w P (gap i j s) := by
  refine ⟨t,u,?_⟩
  intro hi hj
  change i ≠ 0 at hi
  change j ≠ 0 at hj
  simpa [gap,hi,hj] using h hi hj

theorem held (h : U i) (k : (w i).clear P) : Hold U w P i := fun _ => ⟨h,k⟩

theorem view_cons : View U w P (g::C) ↔ Valid U w P g ∧ View U w P C :=
  ⟨fun t => ⟨t g List.mem_cons_self,fun _ m => t _ (List.mem_cons_of_mem _ m)⟩,
    fun t _ m => (List.mem_cons.mp m).elim (fun e => e.symm ▸ t.1) (t.2 _)⟩

theorem view_append : View U w P (C++D) ↔ View U w P C ∧ View U w P D :=
  ⟨fun t => ⟨fun _ m => t _ (List.mem_append.mpr (.inl m)),
    fun _ m => t _ (List.mem_append.mpr (.inr m))⟩,
    fun t _ m => (List.mem_append.mp m).elim (t.1 _) (t.2 _)⟩

theorem Valid.map (h : Valid U w P g) (m : Strict f) :
    Valid U (fun k => (w k).map f) (lift f P) g :=
  ⟨fun z => ⟨(h.above z).1,Room.map (h.above z).2 m⟩,
   fun z => ⟨(h.below z).1,Room.map (h.below z).2 m⟩,
   fun i j => (h.conn i j).map m⟩

theorem View.map (h : View U w P C) (m : Strict f) :
    View U (fun k => (w k).map f) (lift f P) C :=
  fun _ p => (h _ p).map m

def Keeps (U : Live) (w : Ranks) (V : Live) (v : Ranks) :=
  ∀ i, U i → V i ∧ v i = w i

theorem Hold.keep (h : Hold U w P i) (m : Keeps U w V v) : Hold V v P i := by
  intro n
  obtain ⟨t,z⟩ := h n
  obtain ⟨v1,v2⟩ := m i t
  exact ⟨v1,by rw [v2]; exact z⟩

theorem Valid.keep (h : Valid U w P g) (m : Keeps U w V v) : Valid V v P g := by
  refine ⟨Hold.keep h.above m,Hold.keep h.below m,?_⟩
  intro i j
  rw [(m _ (h.above i).1).2,(m _ (h.below j).1).2]
  exact h.conn i j

theorem View.keep (h : View U w P C) (m : Keeps U w V v) : View V v P C :=
  fun _ p => (h _ p).keep m

def Protect (P : Pages) (w : Wall) (l r : Nat) :=
  w.lo < l ∧ r < w.hi ∧ w.clear P

theorem clear_add {u : Wall} (h : u.clear P) (k : Within Q l r) (low : u.lo < l)
    (high : r < u.hi) : u.clear (union P Q) :=
  Room.add (Q := Q) h (remote_room (P := Q) (p := u.page) k (.inl low) (.inr high))

theorem prefix_area (track : Path i C a) (view : View U w P C) (k : Within Q l r)
    (ea : a ≠ 0) (al : (w a).lo < l) (ar : r < (w a).hi) :
    View U w (union P Q) C ∧ (i ≠ 0 → (w i).lo < l ∧ r < (w i).hi) := by
  induction track with
  | nil => exact ⟨fun _ h => False.elim (List.not_mem_nil h),fun _ => ⟨al,ar⟩⟩
  | @cons g K b t nz ih =>
    obtain ⟨v,vis⟩ := view_cons.mp view
    have p : g.dn ≠ 0 := by
      intro n
      have := nz n
      subst K
      exact ea (t.end_eq.symm.trans n)
    obtain ⟨later,h⟩ := ih vis ea al ar
    obtain ⟨dl,dr⟩ := h p
    have above (u : g.up ≠ 0) : (w g.up).lo < l ∧ r < (w g.up).hi := by
      obtain ⟨x,y⟩ := (v.conn u p).wrap
      omega
    refine ⟨view_cons.mpr ⟨⟨?_,?_,?_⟩,later⟩,above⟩
    · intro u
      exact ⟨(v.above u).1,clear_add (v.above u).2 k (above u).1 (above u).2⟩
    · exact fun n => ⟨(v.below n).1,clear_add (v.below n).2 k dl dr⟩
    exact fun u n => (v.conn u n).outside k dl dr

theorem Part_above {L R} (w0 : Part a b L R) (view : View U w P L)
    (k : Within Q l r) (bound : a ≠ 0 → (w a).lo < l ∧ r < (w a).hi) :
    View U w (union P Q) L := by
  by_cases e : a = 0
  · rw [w0.high e]; exact fun _ h => False.elim (List.not_mem_nil h)
  exact (prefix_area w0.upper view k e (bound e).1 (bound e).2).1

theorem suffix_area (track : Path b C j) (view : View U w P C) (cl : Clean U w P)
    (strict : b = 0 → C = [])
    (pres : ∀ p x y, (w b).lo ≤ x → x ≤ (w b).hi → (w b).lo ≤ y → y ≤ (w b).hi →
        Room P p x y → Room Q p x y) :
    View U w Q C := by
  induction track with
  | nil => exact fun _ h => False.elim (List.not_mem_nil h)
  | @cons g K z t nz ih =>
    obtain ⟨v,V⟩ := view_cons.mp view
    have p : g.up ≠ 0 := fun n => by have := strict n; contradiction
    have ok := cl.ok (v.above p).1
    unfold Wall.ok at ok
    have sub (n : g.dn ≠ 0) := (v.conn p n).wrap
    have next : View U w Q K := by
      by_cases e : g.dn = 0
      · rw [nz e]
        exact fun _ h => False.elim (List.not_mem_nil h)
      apply ih V nz
      intro q x y lx hx ly hy a
      obtain ⟨u,v⟩ := sub e
      exact pres q x y (by omega) (by omega) (by omega) (by omega) a
    refine view_cons.mpr ⟨⟨?_,?_,?_⟩,next⟩
    · intro u
      exact ⟨(v.above u).1,pres _ _ _ (by omega) (by omega) (by omega) (by omega) (v.above u).2⟩
    · intro n
      have := sub n
      unfold Wall.wrap at this
      have kd := cl.ok (v.below n).1
      unfold Wall.ok at kd
      exact ⟨(v.below n).1,pres _ _ _ (by omega) (by omega) (by omega) (by omega) (v.below n).2⟩
    · intro u n
      have kd := cl.ok (v.below n).1
      unfold Wall.ok at kd
      exact Walk.confined (v.conn u n) (Nat.le_refl _) (Nat.le_of_lt kd)
        (fun q x y lx hx ly hy => pres q x y lx (Nat.le_of_lt hx) ly (Nat.le_of_lt hy))

end Morgan.Stack
