import Weave

/-! Exposed markers on an upper bank lie on its own or either neighboring
level. A lower bank has only its own level available. -/
namespace Morgan.DiskWords
open Sweep

def High (a : Pulse) := -1 ≤ a.h ∧ a.h ≤ 1 ∧ a.mark < 2
def Low (a : Pulse) := a.h = -1 ∧ a.mark < 2

variable {a : Pulse} {u v : List Pulse} {x : Word}

theorem High.read (h : High a) : ∃ w, Track 0 w 0 [a] ∧ Upper w := by
  rcases a with ⟨i,b⟩
  change -1 ≤ i ∧ i ≤ 1 ∧ b < 2 at h
  obtain ⟨_,_,m⟩ := h
  rcases (show i = -1 ∨ i = 0 ∨ i = 1 by omega) with rfl|rfl|rfl
  · exact ⟨[3,b,2],.step (u:=[3]) (.down .nil) m (.turns (.up .nil)),
      Upper.before .nil (Cap.skip .leaf m)⟩
  · exact ⟨[b],.singleton (a:=⟨0,b⟩) m,.mark .nil m⟩
  exact ⟨[2,b,3],.step (u:=[2]) (.up .nil) m (.turns (.down .nil)),
    Upper.after .nil (Cap.skip .leaf m)⟩

theorem High.list (h : ∀ a ∈ u, High a) : ∃ w, Track 0 w 0 u ∧ Upper w := by
  induction u with
  | nil => exact ⟨[],.turns .nil,.nil⟩
  | cons a u ih =>
    obtain ⟨x,d,m⟩ := (h a (by simp)).read
    obtain ⟨y,b,n⟩ := ih (fun p v => h p (by simp [v]))
    exact ⟨_,d.app b,m.join n⟩

theorem Low.list (h : ∀ a ∈ u, Low a) : ∃ w s, Track (-1) w (-1) u ∧ Loose w s := by
  induction u with
  | nil => exact ⟨[],0,.turns .nil,.nil⟩
  | cons a u ih =>
    obtain ⟨e,m⟩ := h a (by simp)
    obtain ⟨w,s,b,q⟩ := ih (fun p v => h p (by simp [v]))
    have d := Track.singleton (a:=a) m
    rw [e] at d
    exact ⟨_,_,d.app b,(Loose.mark .nil m).join q⟩

theorem Weave.upper (h : Weave u v) (small : ∀ a ∈ u, High a)
    (t : Track 0 x 0 v) : Upper x := by
  obtain ⟨_,l,a⟩ := High.list small
  exact (show Change true _ _ from h.change l t).upper a

theorem Weave.floor (h : Weave u v) (small : ∀ a ∈ u, Low a)
    (t : Track (-1) x (-1) v) : Floor x := by
  obtain ⟨_,_,l,a⟩ := Low.list small
  exact ((show Change false _ _ from h.change l t).floor a).floor

theorem Weave.cap (h : Weave [] v) (t : Track 0 x 1 v) : Cap x 0 :=
  (show Change true [2] x from h.change (.turns (.up .nil)) t).cap .leaf

end Morgan.DiskWords
