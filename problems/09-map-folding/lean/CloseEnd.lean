import MinimumStack

/-! Restore a discarded end turn by placing each new wall directly
beside its old neighbor. The new column does not create a ray. -/
namespace Ribbon

noncomputable section
open Classical
variable {n i j k l x y z u v p a b c d : Nat} {w : Order}
variable {B : SetN} {s t : Bool}

variable {M P : SetN} {w' : Order} {K : Nat} {r u' : Bool}

def old (z : Nat) := 4*z+1
def beside (z : Nat) (p : Prop) := if p then 4*z+2 else 4*z

theorem next_bounds (z : Nat) (p : Prop) :
    4*z≤beside z p ∧ beside z p≤4*z+2 ∧ beside z p≠old z ∧
    (old z<beside z p ↔ p) ∧ ∀ x, ¬mid (old z) (beside z p) x := by
  unfold beside old mid
  split
  next h => simp [h]; intro z;omega
  next h => simp [h]; intro z;omega

theorem next_ne (a b : Nat) (p : Prop) : old a≠beside b p := by
  unfold old beside;split <;> omega

theorem next_eq (a b : Nat) (p t : Prop) (e : beside a p=beside b t) : a=b := by
  have := next_bounds a p;have := next_bounds b t;omega

theorem old_lt (a b : Nat) : old a<old b ↔ a<b := by unfold old;omega
theorem old_mid (a b c : Nat) : mid (old a) (old b) (old c) ↔ mid a b c := by
  simp only [mid,old_lt]

theorem old_next (p : Prop) (u : a≠c) (v : b≠c) :
    mid (old a) (old b) (beside c p) ↔ mid a b c := by
  have := next_bounds c p
  unfold mid old;omega

def added (w v : Order) (n : Nat) : Order := fun i s =>
  if i=n+1 then beside (v n s) (w n s<w (n+1) s) else old (v i s)

variable {v : Order}

theorem before (l : i≤n) : added w v n i s=old (v i s) := if_neg (by omega)
theorem add_last (w v : Order) (n : Nat) (s : Bool) :
    added w v n (n+1) s=beside (v n s) (w n s<w (n+1) s) := if_pos rfl

theorem add_inj (g : Legal n v) (a : i≤n+1) (b : j≤n+1)
    (e : added w v n i s=added w v n j t) : i=j ∧ s=t := by
  by_cases f : i=n+1
  · subst i
    rw [add_last] at e
    by_cases p : j=n+1
    · subst j;rw [add_last] at e
      exact ⟨rfl,(g.inj (Nat.le_refl _) (Nat.le_refl _) (next_eq _ _ _ _ e)).2⟩
    rw [before (by omega)] at e
    exact False.elim (next_ne _ _ _ e.symm)
  rw [before (by omega)] at e
  by_cases p : j=n+1
  · subst j;rw [add_last] at e;exact False.elim (next_ne _ _ _ e)
  rw [before (by omega)] at e
  unfold old at e
  exact g.inj (by omega) (by omega) (by omega)

theorem add_same (h : Legal (n+1) w) (g : Legal n v)
    (a : Same n w v) (d : ¬ray w n) : Same (n+1) w (added w v n) := by
  constructor
  · intro i l
    by_cases eq : i=n+1
    · subst i
      have b := h.arrow (Nat.lt_succ_self n)
      have v1 := g.ne (s:=false) (t:=true) (Nat.le_refl n) (Nat.le_refl n) (.inr (by decide))
      have y := a.seam (Nat.le_refl n)
      have p := next_bounds (v n false) (w n false<w (n+1) false)
      have q := next_bounds (v n true) (w n true<w (n+1) true)
      have u := not_not.mp (mt b.mpr d)
      rw [add_last,add_last,← u,← y];omega
    rw [before (by omega),before (by omega),old_lt,a.seam (by omega)]
  intro i l s
  by_cases d : i=n
  · subst i;rw [before (Nat.le_refl _),add_last];exact (next_bounds ..).2.2.2.1
  rw [before (by omega),before (by omega),old_lt,a.links (by omega)]

theorem turn_free {a b c d x y : Nat} (g : (a<c ∧ d<b) ∨ (c<a ∧ b<d) ∨
      (b<d ∧ c<a) ∨ (d<b ∧ a<c)) :
    free (old x) (old y) (beside x (a<c)) (beside y (b<d)) := by
  have q := next_bounds x (a<c)
  have r := next_bounds y (b<d)
  unfold free mid
  unfold old at *
  omega

theorem close_free (h : Legal (n+1) w) (g : Legal n v)
    (d : ¬ray w n) (l : i≤n) :
    free (added w v n i false) (added w v n i true)
      (added w v n (n+1) false) (added w v n (n+1) true) := by
  rw [before l,before l,add_last,add_last]
  by_cases z : i=n
  · subst i
    apply turn_free
    have t := h.links (s:=false) (t:=true) (Nat.lt_succ_self n) (Nat.lt_succ_self n) rfl (.inr (by decide))
    have p := h.seam (Nat.le_succ n) (Nat.le_refl _) (by omega)
    have y := h.other (Nat.le_succ n) (Nat.le_refl _) (by omega)
    have b := h.arrow (Nat.lt_succ_self n)
    have u := not_not.mp (mt b.mpr d)
    have r := h.ne (s:=false) (t:=true) (Nat.le_succ n) (Nat.le_succ n) (.inr (by decide))
    have q := h.ne (s:=false) (t:=true) (Nat.le_refl _) (Nat.le_refl _) (.inr (by decide))
    unfold free mid at t p
    simp only [Nat.succ_eq_add_one] at *
    omega
  have t := g.other l (Nat.le_refl n) z
  unfold free
  rw [old_next _ t.1 t.2.2.1,old_next _ t.2.1 t.2.2.2]
  exact g.seam l (Nat.le_refl n) z

theorem add_good (h : Legal (n+1) w) (g : Legal n v)
    (d : ¬ray w n) : Legal (n+1) (added w v n) := by
  let u := added w v n
  have ne {i j s t} (l : i≤n+1) (b : j≤n+1) (z : i≠j ∨ s≠t) : u i s≠u j t := by
    intro e
    have r := add_inj g l b e
    exact z.elim (· r.1) (· r.2)
  refine ⟨fun l b e => add_inj g l b e,?_,?_⟩
  · intro i j l b f
    by_cases t : j=n+1
    · subst j;exact close_free h g d (by omega)
    by_cases y : i=n+1
    · subst i
      apply (close_free h g d (i:=j) (by omega)).swap <;> exact ne b l (.inl t)
    unfold free
    rw [before (by omega),before (by omega),before (by omega),before (by omega),old_mid,old_mid]
    exact g.seam (by omega) (by omega) f
  intro i j s t l b c v1
  have last (r : Bool) (x y : Nat) : free (u n r) (u (n+1) r) x y := by
    unfold u
    rw [before (Nat.le_refl _),add_last]
    exact iff_of_false ((next_bounds ..).2.2.2.2 x) ((next_bounds ..).2.2.2.2 y)
  by_cases p : i=n
  · subst i;exact last _ _ _
  by_cases f : j=n
  · subst j
    apply (last t (u i s) (u (i+1) s)).swap <;> apply ne <;>
      first | omega | (rcases v1 with v1|v1;exact .inl (by omega);exact .inr (Ne.symm v1))
  unfold free
  rw [before (by omega),before (by omega),before (by omega),before (by omega),old_mid,old_mid]
  exact g.links (by omega) (by omega) c v1

#print axioms add_good

end

end Ribbon
