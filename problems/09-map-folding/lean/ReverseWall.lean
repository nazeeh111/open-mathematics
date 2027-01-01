import MinimumStack

/-! Reversing a path exchanges the two endpoints. Both pages are
renamed uniformly. No physical comparison is changed. -/
namespace Ribbon

noncomputable section
open Classical
variable {n i j k l x y z u v p a b c d : Nat} {w : Order}
variable {B : SetN} {s t : Bool}

variable {M P : SetN} {w' : Order} {K : Nat} {r u' : Bool}

def mirror (n : Nat) (w : Order) : Order := fun i s => w (n-i) s
def flip (n i : Nat) := n-(i+1)

theorem down_flip (a : i<n) : flip n i<n := by unfold flip;omega

theorem mirror_sep (a : i<n) : ray (mirror n w) i ↔ ray w (flip n i) := by
  rw [ray,ray,flip,show n-(i+1)+1=n-i by omega]
  exact ⟨sep.rev,sep.rev⟩

theorem mirror_split (a : i<n) (b : j<n) :
    split (mirror n w) i j ↔ split w (flip n i) (flip n j) := by
  have l : ∀ x y, encl (mirror n w) x y = encl w (n-x) (n-y) := fun _ _ => rfl
  have k : i%2=j%2 ↔ (n-(i+1))%2=(n-(j+1))%2 := by omega
  simp only [split,spans,flip,l,show n-(i+1)+1=n-i by omega,
    show n-(j+1)+1=n-j by omega,k,and_comm]

theorem Legal.mirror (h : Legal n w) : Legal n (Ribbon.mirror n w) := by
  constructor
  · intro i j s t a b e
    have l := h.inj (i:=n-i) (j:=n-j) (s:=s) (t:=t) (by omega) (by omega) e
    exact ⟨by omega,l.2⟩
  · intro i j a b e
    exact h.seam (i:=n-i) (j:=n-j) (by omega) (by omega) (by omega)
  intro i j s t a b p e
  have u := h.links (s:=s) (t:=t) (down_flip a) (down_flip b)
    (by unfold flip;omega) (e.imp_left fun d => by unfold flip;omega)
  unfold flip at u
  rw [show n-(i+1)+1=n-i by omega,show n-(j+1)+1=n-j by omega] at u
  exact u.rev₁.rev₂

theorem Clear.mirror (u : Clear n w) : Clear n (Ribbon.mirror n w) := by
  intro p i j a h b c x y
  rw [mirror_split a b] at x
  rw [mirror_split a c] at y
  rw [mirror_split b c,mirror_split c b]
  exact (u _ _ _ (down_flip a) ((mirror_sep a).mp h) (down_flip b) (down_flip c) x y).imp_left
    (fun t => by unfold flip at t;omega)

theorem Same.reflect (e : Same n w w') (h : Legal n w) (g : Legal n w') :
    Same n (mirror n w) (mirror n w') := by
  refine ⟨fun _ => e.seam (Nat.sub_le _ _),?_⟩
  intro i a s
  have u := e.links (down_flip a) s
  have v := h.ne (s:=s) (t:=s) (Nat.le_of_lt (down_flip a)) (down_flip a) (.inl (by omega))
  have z := g.ne (s:=s) (t:=s) (Nat.le_of_lt (down_flip a)) (down_flip a) (.inl (by omega))
  unfold flip at u v z
  simp only [Nat.succ_eq_add_one,show n-(i+1)+1=n-i by omega] at u v z
  unfold mirror;omega

def Solved (n : Nat) (w : Order) := ∃ v, Legal n v ∧ Same n w v ∧ Clear n v

theorem Solved.back (a : Solved n (mirror n w)) (h : Legal n w) : Solved n w := by
  obtain ⟨v,g,m,f⟩ := a
  refine ⟨_,g.mirror,Same.trans ?_ (m.reflect h.mirror g),f.mirror⟩
  constructor
  · intro i l
    unfold mirror
    rw [Nat.sub_sub_self l]
  intro i l s
  unfold mirror
  rw [Nat.sub_sub_self l,Nat.sub_sub_self (Nat.le_of_lt l)]

theorem Legal.front (h : Legal (n+1) w) : Legal n w where
  inj := fun a b => h.inj (Nat.le.step a) (Nat.le.step b)
  seam := fun a b => h.seam (Nat.le.step a) (Nat.le.step b)
  links := fun a b => h.links (Nat.lt.step a) (Nat.lt.step b)

#print axioms Solved.back

end

end Ribbon
