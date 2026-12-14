import RectangleLink

/-! Six changed labels are necessary between different locally
admissible maps with the same seams and the same number of mountains
in a longitudinal row. A fold implies local admissibility. -/
namespace ThreeRows.CutMinimum
open MapFolding Rectangles

variable {n : Nat} {m p : Assignment n}

def left (c : Fin (n-1)) : Fin n := ⟨c.val,by omega⟩
def right (c : Fin (n-1)) : Fin n := ⟨c.val+1,by omega⟩

/-- Odd mountain parity on each unit cycle of four cells. -/
def Admissible (m : Assignment n) :=
  ∀ r : Fin 2, ∀ c : Fin (n-1),
    (m.verticalMountain (r.castSucc,c) = m.verticalMountain (r.succ,c) ↔
      m.horizontalMountain (r,left c) ≠ m.horizontalMountain (r,right c))

private theorem odd {s : Sheet} {w : Layers} (h : Valid s w)
    {r c : Nat} (hr : r+1 < s.height) (hc : c+1 < s.width) :
    (s.east r c = s.east (r+1) c ↔ s.south r c ≠ s.south r (c+1)) := by
  have ab := Edge.across (m := s) (r := r) (by omega) hc
  have cd := Edge.across (m := s) hr hc
  have ac := Edge.down (m := s) (c := c) hr (by omega)
  have bd := Edge.down (m := s) hr hc
  have e := h.rises _ _ _ ab
  have f := h.rises _ _ _ cd
  have g := h.rises _ _ _ ac
  have j := h.rises _ _ _ bd
  have a := h.pages _ _ _ _ _ ab cd
  have b := h.pages _ _ _ _ _ cd ab
  have u := h.pages _ _ _ _ _ ac bd
  have v := h.pages _ _ _ _ _ bd ac
  have r0 : r < s.height := by omega
  have c0 : c < s.width := by omega
  have d : w ⟨r,c⟩ ≠ w ⟨r+1,c+1⟩ := by
    intro eq
    have z := h.unique _ _ ⟨r0,c0⟩ ⟨hr,hc⟩ eq
    simp at z
  have i : w ⟨r,c+1⟩ ≠ w ⟨r+1,c⟩ := by
    intro eq
    have z := h.unique _ _ ⟨r0,hc⟩ ⟨hr,c0⟩ eq
    simp at z
  clear ab cd ac bd
  revert e f g j a b u v
  cases s.east r c <;> cases s.east (r+1) c <;> cases s.south r c <;> cases s.south r (c+1) <;>
    simp [early,late] <;> omega

private theorem parity (r c : Nat) :
    ((r+1+c)%2 == 0) = !((r+c)%2 == 0) ∧
    ((r+(c+1))%2 == 0) = !((r+c)%2 == 0) := by
  by_cases e : (r+c)%2 = 0
  · simp [e,show (r+1+c)%2 = 1 by omega,show (r+(c+1))%2 = 1 by omega]
  · simp [show (r+c)%2 = 1 by omega,show (r+1+c)%2 = 0 by omega,
      show (r+(c+1))%2 = 0 by omega]

private theorem restore (a b c d e : Bool)
    (h : ((e == a) = ((!e) == b) ↔ (e == c) ≠ ((!e) == d))) :
    (a = b ↔ c ≠ d) := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> simp_all

theorem of_stack (h : ∃ o, ValidStack m o) : Admissible m := by
  obtain ⟨w,v⟩ := (sheet_equivalence m).mpr h
  intro r c
  have e := odd v (r := r.val) (c := c.val) (by change r.val+1 < 3; omega)
    (by change c.val+1 < n; omega)
  simp only [asSheet,(parity r.val c.val).1,(parity r.val c.val).2] at e
  have h1 : r.val+1 < 3 := by omega
  have h2 : c.val+1 < n := by omega
  simp only [Physical.eastBit,Physical.southBit,
    dif_pos (show r.val < 3 ∧ c.val < n-1 by omega),dif_pos (And.intro h1 c.isLt),
    dif_pos (show r.val < 2 ∧ c.val < n by omega),dif_pos (And.intro r.isLt h2)] at e
  exact restore _ _ _ _ _ e

theorem all_rows (a : Admissible m) (b : Admissible p)
    (fixed : m.horizontalMountain = p.horizontalMountain) (c : Fin (n-1)) (i : Fin 3) :
    (m.verticalMountain (i,c) ≠ p.verticalMountain (i,c) ↔
      m.verticalMountain (0,c) ≠ p.verticalMountain (0,c)) := by
  have step (j : Fin 2) :
      (m.verticalMountain (j.succ,c) ≠ p.verticalMountain (j.succ,c) ↔
        m.verticalMountain (j.castSucc,c) ≠ p.verticalMountain (j.castSucc,c)) := by
    have eq := a j c
    rw [fixed,← b j c] at eq
    revert eq
    generalize m.verticalMountain (j.castSucc,c) = u
    generalize m.verticalMountain (j.succ,c) = v
    generalize p.verticalMountain (j.castSucc,c) = w
    generalize p.verticalMountain (j.succ,c) = z
    cases u <;> cases v <;> cases w <;> cases z <;> decide
  have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases this with rfl|rfl|rfl
  · rfl
  · exact step 0
  · exact (step 1).trans (step 0)

def weight (m : Assignment n) :=
  ((List.finRange (n-1)).map fun i => (m.verticalMountain (0,i)).toNat).sum

private theorem different_sums {X : Type} {f g : X → Nat} {c : X}
    (l : List X) (h : c ∈ l) (lt : f c < g c) (elsewhere : ∀ i, i ≠ c → f i = g i) :
    (l.map f).sum < (l.map g).sum := by
  have le (a : List X) : (a.map f).sum ≤ (a.map g).sum := by
    induction a with
    | nil => exact Nat.le_refl _
    | cons x xs ih =>
      have hx : f x ≤ g x := by
        by_cases e : x = c
        · subst x; omega
        · exact Nat.le_of_eq (elsewhere _ e)
      exact Nat.add_le_add hx ih
  induction l with
  | nil => contradiction
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons]
    by_cases e : x = c
    · subst x
      have := le xs
      omega
    · rw [elsewhere x e]
      exact Nat.add_lt_add_left (ih ((List.mem_cons.mp h).resolve_left (Ne.symm e))) _

theorem minimum (a : Admissible m) (b : Admissible p)
    (fixed : m.horizontalMountain = p.horizontalMountain) (same : weight m = weight p)
    (different : m ≠ p) :
    ∃ c d : Fin (n-1), c ≠ d ∧ ∀ r : Fin 3,
      m.verticalMountain (r,c) ≠ p.verticalMountain (r,c) ∧
      m.verticalMountain (r,d) ≠ p.verticalMountain (r,d) := by
  obtain ⟨c,hc⟩ : ∃ c, m.verticalMountain (0,c) ≠ p.verticalMountain (0,c) := by
    apply Classical.byContradiction
    intro h
    have e : m.verticalMountain = p.verticalMountain := by
      funext x
      exact Classical.byContradiction fun ne => h ⟨_,(all_rows a b fixed x.2 x.1).mp ne⟩
    apply different
    cases m; cases p
    simp_all
  have mem : c ∈ List.finRange (n-1) := List.mem_ofFn.mpr ⟨c,rfl⟩
  obtain ⟨d,ne,hd⟩ : ∃ d, d ≠ c ∧ m.verticalMountain (0,d) ≠ p.verticalMountain (0,d) := by
    apply Classical.byContradiction
    intro h
    let u := fun j => (m.verticalMountain (0,j)).toNat
    let v := fun j => (p.verticalMountain (0,j)).toNat
    have e (j) (d : j ≠ c) : u j = v j :=
      congrArg Bool.toNat (Classical.byContradiction fun g => h ⟨j,d,g⟩)
    have sep : u c ≠ v c := by
      unfold u v
      revert hc
      cases m.verticalMountain (0,c) <;> cases p.verticalMountain (0,c) <;> decide
    rcases Nat.lt_or_gt_of_ne sep with l|l
    · exact Nat.ne_of_lt (different_sums _ mem l e) same
    · exact Nat.ne_of_lt (different_sums _ mem l (fun j q => (e j q).symm)) same.symm
  exact ⟨c,d,Ne.symm ne,fun r =>
    ⟨(all_rows a b fixed c r).mpr hc,(all_rows a b fixed d r).mpr hd⟩⟩

end ThreeRows.CutMinimum
