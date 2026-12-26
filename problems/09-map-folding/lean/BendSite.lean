import StackSpacing

namespace Morgan.Stack
open Sweep

def UnitStep (d : Int) := d = 1 ∨ d = -1

theorem change_dir {d : Int} (h : UnitStep d) (p : Bool) :
    right (-d) (!p) = right d p := by
  rcases h with rfl|rfl <;> cases p <;> rfl

theorem debt_choice (s : Int) {d : Int} (h : UnitStep d) :
    (s ≠ 0 ∧ -stepSign s = d) ∨ (s+d ≠ 0 ∧ stepSign (s+d) = d) := by
  unfold UnitStep at h
  unfold stepSign
  (repeat' split) <;> omega

def flank (p : Bool) (b : Wall) := if p then b.hi else b.lo

def insideSpan (l r x : Nat) := l ≤ x ∧ x ≤ r

def zoneL (f : Nat → Nat) (b c : Wall) := min (f b.lo) c.lo
def zoneR (f : Nat → Nat) (b c : Wall) := max (f b.hi) c.hi

structure Land (b : Wall) (d : Int) (z : Nat) (f : Nat → Nat) (c : Wall) (Q : Pages) : Prop where
  inc : Strict f
  dir : if right d b.page then f z < c.lo else c.hi < f z
  proper : c.ok
  reverse : c.page = !b.page
  lo : Near f z c.lo
  hi : Near f z c.hi
  extra : ∃ t, Near f z t ∧ if right d b.page then c.hi < t else t < c.lo
  area : Within Q (zoneL f b c) (zoneR f b c)
  only : ∀ {p x y}, Q p x y → p = b.page

variable {b c a : Wall} {P Q : Pages} {d s : Int} {f : Nat → Nat}
  {l r x y z : Nat} {p : Bool}

theorem Land.opposite (w : Land b d z f c Q)
    (h : Room (lift f P) (!b.page) x y) :
    Room (union (lift f P) Q) (!b.page) x y := by
  apply Room.add (Q := Q) h
  intro i j t
  have := w.only t
  cases e : b.page <;> simp [e] at this

theorem Land.remote (h : Land b d z f c Q) (e : insideSpan l r z)
    (u : l ≤ b.lo) (v : b.hi ≤ r) (k : Remote l r x) :
    Remote (zoneL f b c) (zoneR f b c) (f x) := by
  unfold zoneL zoneR Remote
  unfold insideSpan at e
  rcases k with k|k
  · have := h.lo.low x (by omega)
    have : f x < f b.lo := h.inc (by omega)
    omega
  have := h.hi.high x (by omega)
  have : f b.hi < f x := h.inc (by omega)
  omega

theorem Land.outside (h : Land b d z f c Q) (e : insideSpan l r z)
    (u : l ≤ b.lo) (v : b.hi ≤ r) (k : Remote l r x) (j : Remote l r y)
    (t : Room P p x y) : Room (union (lift f P) Q) p (f x) (f y) :=
  Room.add (Q := Q) (Room.map t h.inc)
    (remote_room (P := Q) (p := p) h.area (h.remote e u v k) (h.remote e u v j))

theorem Land.escape (h : Land b d z f c Q) (ok : b.ok)
    (e : if right d b.page then b.hi ≤ z else z ≤ b.lo)
    (t : if right d b.page then c.hi < x else x < c.lo) :
    Remote (zoneL f b c) (zoneR f b c) x := by
  have side := h.dir
  have cb := h.proper
  unfold Wall.ok at ok cb
  unfold Remote zoneL zoneR
  have l := Strict.lt (f := f) h.inc (a := z) (b := b.hi)
  have r := Strict.lt (f := f) h.inc (a := b.lo) (b := z)
  split at e <;> rename_i p0
  · rw [if_pos p0] at t side; omega
  rw [if_neg p0] at t side; omega

theorem push_door (w : Door P a b s) (h : Land b d z f c Q)
    (ok : b.ok) (cl : b.clear P) (atEnd : z = flank (right d b.page) b)
    (sign : UnitStep d) (nz : s+d ≠ 0) (k : stepSign (s+d) = d) :
    Door (union (lift f P) Q) (a.map f) c (s+d) := by
  obtain ⟨t,nt,gt⟩ := h.extra
  have same : right (-stepSign (s+d)) c.page = right d b.page := by
    rw [h.reverse,k,change_dir sign]
  have nd := h.dir
  have cq := h.proper
  unfold Wall.ok at cq ok
  have zb : insideSpan b.lo b.hi z := by
    rw [atEnd]; unfold insideSpan flank; split <;> omega
  have ez : if right d b.page then b.hi ≤ z else z ≤ b.lo := by
    rw [atEnd]; unfold flank; split <;> omega
  have s1 : Side c.page (s+d) c.lo c.hi t := by unfold Side; rw [same]; exact gt
  have rt : Room (union (lift f P) Q) c.page c.lo t := by
    rw [h.reverse]
    apply h.opposite
    apply Room.window h.lo nt
    split at nd <;> rename_i v
    · rw [if_pos v] at gt; omega
    rw [if_neg v] at gt; omega
  apply Walk.via nz s1 rt
  rw [h.reverse,Bool.not_not,k,Int.add_sub_cancel]
  have bd : Bounds f b.lo b.hi (min c.lo t) (max c.hi t) := by
    unfold insideSpan at zb
    constructor
    · intro j hj
      have := h.lo.low j (by omega)
      have := nt.low j (by omega)
      omega
    intro j hj
    have := h.hi.high j (by omega)
    have := nt.high j (by omega)
    omega
  refine Walk.rebase w h.inc bd ?_ ?_
  · intro u hu pz
    have vz : Room P b.page z b.lo := by
      rw [atEnd]; unfold flank
      split
      · exact Room.symm cl
      exact Room.left cl
    apply Room.add (Q := Q) (Room.near (Room.trans vz pz) nt (Strict.near h.inc u))
    exact remote_room (P := Q) (p := b.page) h.area (h.escape ok ez gt)
      (h.remote zb (Nat.le_refl _) (Nat.le_refl _) hu)
  exact fun _ _ _ hy hx e => h.outside zb (Nat.le_refl _) (Nat.le_refl _) hy hx e

theorem pop_door (w : Walk P a (!b.page) (min b.lo z) (max b.hi z) z (s+d))
    (h : Land b d z f c Q) : Door (union (lift f P) Q) (a.map f) c (s+d) := by
  unfold Door
  rw [h.reverse]
  refine Walk.rebase w h.inc ?_ ?_ ?_
  · exact ⟨fun _ e => h.lo.low _ (by omega),fun _ e => h.hi.high _ (by omega)⟩
  · exact fun i _ hi => h.opposite (Room.near hi h.lo (Strict.near h.inc i))
  have e : insideSpan (min b.lo z) (max b.hi z) z := by unfold insideSpan; omega
  exact fun _ _ _ hy hx k => h.outside e (by omega) (by omega) hy hx k

theorem choose_site (ok : b.ok) (cl : b.clear P) (w : Door P a b s) (sign : UnitStep d) :
    ∃ z, (if right d b.page then b.hi ≤ z else z ≤ b.lo) ∧
      Room P b.page b.lo z ∧ a.lo < z ∧ z < a.hi ∧
      ∀ f c Q, Land b d z f c Q → Door (union (lift f P) Q) (a.map f) c (s+d) := by
  rcases debt_choice s sign with ⟨nz,eq⟩|⟨nz,eq⟩
  · obtain ⟨z,hz,reach,next⟩ := Walk.first w nz
    have bd := next.bounds
    have s' : s-stepSign s = s+d := by omega
    rw [s'] at next
    refine ⟨z,?_,reach,by omega,by omega,fun _ _ _ h => pop_door next h⟩
    unfold Side at hz
    rw [eq] at hz
    split at hz <;> rename_i k
    · rw [if_pos k]; omega
    rw [if_neg k]; omega
  let z := flank (right d b.page) b
  obtain ⟨lo,hi⟩ := w.wrap
  have r : b.lo < b.hi := ok
  refine ⟨z,?_,?_,?_,?_,fun _ _ _ h => push_door w h ok cl rfl sign nz eq⟩
  · unfold z flank; split <;> omega
  · unfold z flank; split
    · exact cl
    exact Room.left cl
  · unfold z flank; split <;> omega
  · unfold z flank; split <;> omega

end Morgan.Stack
