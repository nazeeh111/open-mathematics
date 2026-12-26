import StackExtend

namespace Morgan.Stack
open Sweep

variable {X : List Event} {L R : List Gap} {P : Pages} {w : Ranks} {a b i j : Nat} {s : Int}

/-- Terminating one end or joining a nested pair on the forward page.
A single end uses two degenerate reservations which can be forgotten. -/
theorem close (part : Part a b L R)
    (hi : i ≠ 0) (hj : j ≠ 0)
    (st : Sound X (L++(expanded a i j b s++R))) :
    Sound (X++[.turn false i j]) (L++([gap a b s]++R)) := by
  obtain ⟨w,P,d,v⟩ := st
  obtain ⟨l,p⟩ := view_append.mp v
  obtain ⟨e,r⟩ := view_append.mp p
  have start : Valid (born X) w P (gap a i s) := by
    apply e; unfold expanded; split <;> simp
  have stop : Valid (born X) w P (gap j b 0) := by
    apply e; unfold expanded; split <;> simp_all
  have u := start.below hi
  have t := stop.above hj
  have oi := d.clean.ok u.1
  have oj := d.clean.ok t.1
  have mid (ne : i ≠ j) : Door P (w i) (w j) 0 := by
    have m := e (gap i j 0) (by simp [expanded,ne])
    exact m.link hi hj
  have aux : (w i).lo ≤ (w j).lo ∧ (w j).hi ≤ (w i).hi ∧
      (w j).page = (w i).page ∧ Room P (w i).page (w j).lo (w i).lo := by
    by_cases ne : i = j
    · subst j
      exact ⟨Nat.le_refl _,Nat.le_refl _,rfl,Room.left u.2⟩
    obtain ⟨lt,gt⟩ := (mid ne).wrap
    obtain ⟨eq,pr⟩ := (mid ne).clear
    rw [eq] at pr
    exact ⟨Nat.le_of_lt lt,Nat.le_of_lt gt,eq,pr⟩
  obtain ⟨low,high,eq,pr⟩ := aux
  let Y : List Event := [.turn false i j]
  let F := link (w i).page (w i) (w j)
  have keep : Keeps (born X) w (born (X++Y)) w := fun _ m => ⟨retained m,rfl⟩
  have add : Plane (union P F) := by
    refine Plane.add (P := P) (Q := F) d.clean.plane (plane_link (p := (w i).page) low high oj) ?_
    rintro _ _ _ ⟨rfl,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
    · exact Room.symm pr
    have tt : (w j).clear P := t.2
    unfold Wall.clear at tt
    rw [eq] at tt
    intro c h hh
    exact Room.trans (Room.symm u.2) (Room.trans (Room.symm pr) tt) hh
  have old (k) (m : born (X++Y) k) : born X k := by
    rcases born_append.mp m with h|h
    · exact h
    simp [born,Y,gave] at h
  have dg : Done (X++Y) w (union P F) := by
    apply d.extend keep
    · exact ⟨fun h => d.clean.ok (old _ h),
        fun h k => d.clean.distinct (old _ h) (old _ k),add⟩
    · intro z hz
      have := List.mem_singleton.mp hz
      subst z
      exact fun ne => ⟨(mid ne).wrap,eq.symm,.inr ⟨rfl,.inl ⟨rfl,rfl⟩⟩,
        .inr ⟨rfl,.inr ⟨rfl,rfl⟩⟩⟩
    · intro z hz k hk
      have := List.mem_singleton.mp hz
      subst z
      rcases hk with e|e
      · subst k; exact retained u.1
      subst k; exact retained t.1
  have size : Within F (w i).lo (w i).hi := link_size low high oj
  have upper (ha : a ≠ 0) := (start.link ha hi).wrap
  have lower (hb : b ≠ 0) := (stop.link hj hb).wrap
  have left : View (born X) w (union P F) L := Part_above (Q := F) part l size upper
  have interior {x y : Nat} {q : Bool} (lx : (w j).lo < x) (rx : x < (w j).hi)
      (ly : (w j).lo < y) (ry : y < (w j).hi) (h : Room P q x y) :
      Room (union P F) q x y :=
    Room.add h (link_far (p := (w i).page) (q := q) low high oj (.inr (.inr ⟨lx,rx⟩))
      (.inr (.inr ⟨ly,ry⟩)))
  have right : View (born X) w (union P F) R := by
    by_cases z : b = 0
    · rw [part.low z]; exact fun _ h => False.elim (List.not_mem_nil h)
    apply suffix_area part.lower r d.clean part.low
    intro q x y lx rx ly ry h
    obtain ⟨l1,l2⟩ := lower z
    exact interior (by omega) (by omega) (by omega) (by omega) h
  refine ⟨w,union P F,dg,View.keep ?_ keep⟩
  apply view_append.mpr
  refine ⟨left,view_cons.mpr ⟨valid ?_ ?_ ?_,right⟩⟩
  · intro ha
    exact ⟨(start.above ha).1,clear_add (start.above ha).2 size (upper ha).1 (upper ha).2⟩
  · intro hb
    have bot : born X b ∧ (w b).clear P := stop.below hb
    have ok := d.clean.ok bot.1
    unfold Wall.ok at ok
    obtain ⟨k1,k2⟩ := lower hb
    exact ⟨bot.1,interior k1 (by omega) (by omega) k2 bot.2⟩
  · intro ha hb
    obtain ⟨kb,cell⟩ := (stop.link hj hb).clear
    have ok : (w b).ok := d.clean.ok (stop.below hb).1
    unfold Wall.ok at ok
    obtain ⟨k1,k2⟩ := lower hb
    have hq := kb.trans eq
    rw [hq] at cell
    apply Door.rebase (a := w a) (b := w i) (f := id) (start.link ha hi)
      (fun h => h) ⟨fun _ h => by dsimp; omega,fun _ h => by dsimp; omega⟩ hq
    · intro z remote pz
      apply Room.add (Room.trans (Room.trans cell pr) pz)
      exact link_far (p := (w i).page) (q := (w i).page) low high oj
        (.inr (.inr ⟨k1,by omega⟩)) (by unfold Remote at remote; unfold beyond; omega)
    intro q y z ry rz h
    apply Room.add h
    exact remote_room (P := F) (p := q) size ry rz

end Morgan.Stack
