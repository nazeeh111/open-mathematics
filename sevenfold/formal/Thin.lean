import Std

/-! A physical interpretation of the signed torus. A box of thickness
    one has side lengths 1, a-1 and b-1. A panel address on either large
    face has two interior indices and a choice of layer. On a thin face
    one index is at an end and the layer is suppressed.

    We show exactly which residues give any panel and verify the four
    vertex images by a single formula on the paper lattice. -/
namespace Nets.Thin

abbrev Cell := Nat × Nat
abbrev Point := Bool × Nat × Nat

def seam (a i : Nat) : Bool := i == 0 || i == a
def indexAt (a t : Nat) := if t ≤ a then t else 2*a-t
def negAt (a t : Nat) := (2*a-t)%(2*a)
def reverseAt (a t : Nat) : Bool := decide (a < t)
def back (a t : Nat) : Bool := t == 0 || reverseAt a t
def position (a t : Nat) := if t ≤ a then t-1 else 2*a-t

structure Panel where
  x : Nat
  y : Nat
  layer : Bool
  deriving DecidableEq

def Surface (a b : Nat) (f : Panel) :=
  f.x ≤ a ∧ f.y ≤ b ∧ ¬(seam a f.x ∧ seam b f.y) ∧
  ((seam a f.x ∨ seam b f.y) → f.layer=false)

def addressed (a b : Nat) (p : Cell) := p.1 < 2*a ∧ p.2 < 2*b

def Legal (a b : Nat) (p : Cell) :=
  addressed a b p ∧ ¬(seam a p.1 ∧ seam b p.2)

def opposite (a b : Nat) (p : Cell) : Cell := (negAt a p.1, negAt b p.2)

def face (a b : Nat) (p : Cell) : Panel :=
  ⟨indexAt a p.1, indexAt b p.2,
   if seam a p.1 || seam b p.2 then false else back a p.1 ^^ back b p.2⟩

theorem negAt_eq {a t : Nat} (h : t < 2*a) :
    negAt a t = if t = 0 then 0 else 2*a-t := by
  unfold negAt
  split
  · subst t
    simp
  · exact Nat.mod_eq_of_lt (by omega)

theorem side_eq {a t : Nat} (h : t < 2*a) :
    seam a (indexAt a t) = seam a t := by
  apply Bool.eq_iff_iff.mpr
  simp [seam,indexAt]
  split <;> omega

theorem panel_ok {a b : Nat} {p : Cell} (h : Legal a b p) :
    Surface a b (face a b p) := by
  obtain ⟨⟨hx,hy⟩,no⟩ := h
  simp only [Surface,face,side_eq hx,side_eq hy]
  refine ⟨?_,?_,no,?_⟩
  · unfold indexAt
    split <;> omega
  · unfold indexAt
    split <;> omega
  · rintro (h|h) <;> simp [h]

theorem face_onto {a b : Nat} {f : Panel} (ha : 1 < a) (hb : 1 < b)
    (h : Surface a b f) : ∃ p, Legal a b p ∧ face a b p = f := by
  rcases f with ⟨x,y,l⟩
  simp only [Surface] at h
  obtain ⟨hx,hy,hno,hside⟩ := h
  cases l
  · refine ⟨(x,y), ⟨⟨by dsimp; omega,by dsimp; omega⟩,hno⟩,?_⟩
    simp only [face,indexAt,if_pos hx,if_pos hy,back,reverseAt,decide_eq_false
      (Nat.not_lt_of_ge hx),decide_eq_false (Nat.not_lt_of_ge hy)]
    by_cases u : x=0
    · simp [u,seam]
    by_cases v : y=0
    · simp [v,seam]
    simp [show (x == 0)=false from by simpa using u,show (y == 0)=false from by simpa using v]
  · have hs : ¬(seam a x ∨ seam b y) := fun e => Bool.noConfusion (hside e)
    simp [seam] at hs
    have h1 : a < 2*a-x := by omega
    have h2 : 2*a-x < 2*a := by omega
    have h3 : 2*a-(2*a-x)=x := by omega
    refine ⟨(2*a-x,y), ⟨⟨h2,by dsimp; omega⟩,?_⟩,?_⟩
    · simp [seam]
      omega
    · simp [face,indexAt,h3,Nat.not_le.mpr h1,hy,seam,back,reverseAt,
        h1,Nat.not_lt.mpr hy,show 2*a-x≠0 by omega,show 2*a-x≠a by omega,
        show y≠0 by omega,show y≠b by omega]

theorem same_axis {a t u : Nat} (ht : t < 2*a) (hu : u < 2*a)
    (h : indexAt a t=indexAt a u) :
    (t=u ∨ negAt a t=u) ∧
    ((seam a t = true ∨ back a t=back a u) → t=u) ∧
    ((seam a t = true ∨ back a t≠back a u) → negAt a t=u) := by
  rw [negAt_eq ht]
  have hb : back a t = back a u ↔ (t=0 ∨ a<t ↔ u=0 ∨ a<u) := by
    rw [Bool.eq_iff_iff]
    simp [back,reverseAt]
  simp only [seam,Bool.or_eq_true,beq_iff_eq,ne_eq,hb]
  unfold indexAt at h
  split at h <;> split at h <;> split <;> omega

theorem panel_unique {a b : Nat} {p q : Cell} (hp : Legal a b p) (hq : Legal a b q)
    (h : face a b p=face a b q) : p=q ∨ opposite a b p=q := by
  simp only [face,Panel.mk.injEq] at h
  obtain ⟨ex,ey,ec⟩ := h
  obtain ⟨sx,pp,nn⟩ := same_axis hp.1.1 hq.1.1 ex
  obtain ⟨sy,rr,ss⟩ := same_axis hp.1.2 hq.1.2 ey
  by_cases x : seam a p.1=true
  · rcases sy with s|s
    · exact Or.inl (Prod.ext (pp (.inl x)) s)
    · exact Or.inr (Prod.ext (nn (.inl x)) s)
  by_cases y : seam b p.2=true
  · rcases sx with s|s
    · exact Or.inl (Prod.ext s (rr (.inl y)))
    · exact Or.inr (Prod.ext s (ss (.inl y)))
  have xq : seam a q.1=seam a p.1 := by rw [← side_eq hq.1.1,← ex,side_eq hp.1.1]
  have yq : seam b q.2=seam b p.2 := by rw [← side_eq hq.1.2,← ey,side_eq hp.1.2]
  simp [xq,yq,x,y] at ec
  have same : back a p.1=back a q.1 ↔ back b p.2=back b q.2 := by
    revert ec
    cases back a p.1 <;> cases back a q.1 <;> cases back b p.2 <;>
      cases back b q.2 <;> decide
  by_cases t : back a p.1=back a q.1
  · exact Or.inl (Prod.ext (pp (.inr t)) (rr (.inr (same.mp t))))
  · exact Or.inr (Prod.ext (nn (.inr t)) (ss (.inr (mt same.mpr t))))


theorem neg_axis {a t : Nat} (h : t<2*a) :
    negAt a t < 2*a ∧ indexAt a (negAt a t)=indexAt a t ∧
    seam a (negAt a t)=seam a t ∧
    (seam a t=false → back a (negAt a t)= !back a t) := by
  rw [negAt_eq h]
  refine ⟨by split <;> omega,?_,?_,?_⟩
  · unfold indexAt
    split <;> split <;> split <;> omega
  · apply Bool.eq_iff_iff.mpr
    simp [seam]
    split <;> omega
  · intro e
    apply Bool.eq_iff_iff.mpr
    simp [seam] at e
    simp [back,reverseAt]
    split <;> omega

theorem opposite_face {a b : Nat} {p : Cell} (h : Legal a b p) :
    face a b (opposite a b p)=face a b p := by
  obtain ⟨_,ex,sx,bx⟩ := neg_axis h.1.1
  obtain ⟨_,ey,sy,by'⟩ := neg_axis h.1.2
  simp only [face,opposite,ex,ey,sx,sy]
  split
  · rfl
  · next h =>
      simp at h
      rw [bx h.1,by' h.2]
      cases back a p.1 <;> cases back b p.2 <;> rfl

variable {I : Type}

def Has (a b : Nat) (z : I → Cell) (i : I) (p : Cell) :=
  z i=p ∨ opposite a b (z i)=p

structure Signed (a b : Nat) (z : I → Cell) : Prop where
  legal : ∀ i, Legal a b (z i)
  onto : ∀ p, Legal a b p → ∃ i, Has a b z i p
  unique : ∀ i j p, Has a b z i p → Has a b z j p → i=j

structure Panels (a b : Nat) (f : I → Panel) : Prop where
  valid : ∀ i, Surface a b (f i)
  onto : ∀ r, Surface a b r → ∃ i, f i=r
  unique : ∀ i j, f i=f j → i=j

theorem Signed.panel_bijection {a b : Nat} {z : I → Cell}
    (h : Signed a b z) (ha : 1<a) (hb : 1<b) :
    Panels a b (fun i => face a b (z i)) := by
  refine ⟨fun i => panel_ok (h.legal i),?_,?_⟩
  · intro r e
    obtain ⟨p,lp,rfl⟩ := face_onto ha hb e
    obtain ⟨i,eq⟩ := h.onto _ lp
    refine ⟨i,?_⟩
    rcases eq with e|e
    · rw [e]
    · rw [← e,opposite_face (h.legal i)]
  · intro i j eq
    exact h.unique i j _ (panel_unique (h.legal i) (h.legal j) eq) (Or.inl rfl)

#print axioms Signed.panel_bijection
end Nets.Thin
