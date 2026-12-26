import StepRun
import LongMultiples

/-! Replacing the rectangles in a disjoint layout by any certified
local layouts. The four-move family needs just grids and staircases. -/
namespace PalletLoading.Blocks
open Grids Lines Samples Finset

variable {a b d W H n : ℕ}

structure Part (a b : ℕ) where
  rect : Box
  count : ℕ
  fill : ∃ k, Cert rect.w rect.h a b k (count*(a*b))

def flat (a b x y c r : ℕ) : Part a b where
  rect := ⟨x,y,c*b,r*a⟩
  count := c*r
  fill := by
    refine ⟨1,?_⟩
    have h := one (a:=a) (b:=b) (W:=c*b) (H:=r*a) ⟨0,0,c*b,r*a⟩
      (Or.inr ⟨dvd_mul_left _ _,dvd_mul_left _ _⟩)
      (by simp [Within])
    dsimp only at h ⊢
    rw [show c*b*(r*a)=c*r*(a*b) by ring] at h
    exact h

def upright (a b x y c r : ℕ) : Part a b where
  rect := ⟨x,y,c*a,r*b⟩
  count := c*r
  fill := by
    obtain ⟨k,h⟩ := (flat a b y x r c).fill
    simp only [flat] at h
    rw [Nat.mul_comm r c] at h
    exact ⟨k,h.turn⟩

/-- A box with exactly t vacancies. Reflection inside the box
is unnecessary when the objective is just the count. -/
def rise (side : b=d*a+1) (x y t : ℕ) : Part a b where
  rect := ⟨x,y,t*d*a+b,t*b+d*a⟩
  count := (t+1)*(t*d+d)
  fill := by
    by_cases pos : 0<t
    · have h := StepRun.capped (s:=1) (P:=t*d) pos side (by simp)
      rw [one_mul,one_mul] at h
      exact ⟨_,h⟩
    · have tz : t=0 := by omega
      subst t
      simpa [flat] using (flat a b x y 1 d).fill

def Valid (W H : ℕ) (L : List (Part a b)) : Prop :=
  (∀ v ∈ L, Within W H v.rect) ∧
     L.Pairwise fun v w => Apart v.rect w.rect

private def shift (u p : Box) : Box := ⟨u.x+p.x,u.y+p.y,p.w,p.h⟩

private theorem joined (p q v w : Box) (a1 : Within v.w v.h p)
    (a2 : Within w.w w.h q) (outside : Apart v w) :
    Apart (shift v p) (shift w q) := by
  unfold Within at a1 a2
  simp only [Apart,shift] at *
  omega

theorem assemble (L : List (Part a b)) (fit : Valid W H L) :
    ∃ k, Cert W H a b k ((L.map Part.count).sum*(a*b)) := by
  let I := Fin L.length
  let v (i : I) := (L.get i).rect
  have small : ∀ i : I, ∃ (J : Type) (_ : Fintype J) (p : J → Box),
      (∀ r, Aligned a b (p r)) ∧ (∀ r, Within (v i).w (v i).h (p r)) ∧
      (∀ r s, r ≠ s → Apart (p r) (p s)) ∧
      (L.get i).count*(a*b) ≤ ∑ r, (p r).w*(p r).h := by
    intro i
    obtain ⟨_,J,t,p,_,al,f,sep,wt⟩ := (L.get i).fill
    exact ⟨J,t,p,al,f,sep,wt⟩
  choose J t p g using small
  letI : ∀ i, Fintype (J i) := t
  let f (z : Sigma J) := shift (v z.1) (p z.1 z.2)
  refine ⟨Fintype.card (Sigma J),Sigma J,inferInstance,f,le_refl _,?_,?_,?_,?_⟩
  · rintro ⟨i,r⟩
    exact (g i).1 r
  · rintro ⟨i,r⟩
    have inW : Within W H (v i) := fit.1 _ (L.get_mem i)
    have inV := (g i).2.1 r
    simp only [Within,f,shift] at inW inV ⊢
    omega
  · rintro ⟨i,r⟩ ⟨j,s⟩ ne
    by_cases h : i=j
    · subst j
      have sep := (g i).2.2.1 r s (fun e => ne (by rw [e]))
      simp only [Apart,f,shift] at sep ⊢
      omega
    have sep : Apart (v i) (v j) := by
      rcases lt_or_gt_of_ne h with l|r'
      · exact List.pairwise_iff_get.mp fit.2 i j l
      · have o : Apart (v j) (v i) := List.pairwise_iff_get.mp fit.2 j i r'
        unfold Apart at *
        omega
    exact joined _ _ _ _ ((g i).2.1 r) ((g j).2.1 s) sep
  · rw [Fintype.sum_sigma]
    have count : (L.map Part.count).sum = ∑ i : I, (L.get i).count :=
      (Fin.sum_univ_fun_getElem L Part.count).symm
    rw [count,Finset.sum_mul]
    exact sum_le_sum fun i _ => (g i).2.2.2

theorem criterion (L : List (Part a b)) (fit : Valid W H L)
    (ap : 0<a) (bp : 0<b) (tight : W*H < ((L.map Part.count).sum+1)*(a*b)) :
    RealPacks W H a b n ↔ n ≤ (L.map Part.count).sum := by
  constructor
  · intro h
    obtain ⟨Z,g⟩ := integer_boxes h
    have c := card_le_card g.sub
    unfold cover at c
    rw [card_biUnion (by intro i _ j _ ne; exact g.sep i j ne)] at c
    have ac (i : Fin n) : (Z i).cells.card = a*b := by
      rw [Box.size]
      rcases g.dir i with ⟨s,t⟩|⟨s,t⟩ <;> simp [s,t,Nat.mul_comm]
    rw [sum_congr rfl (fun i _ => ac i)] at c
    have bound : n*(a*b) ≤ W*H := by simpa [board] using c
    by_contra! bad
    exact (not_lt_of_ge ((Nat.mul_le_mul_right (a*b) bad).trans bound)) tight
  · obtain ⟨_,c⟩ := assemble _ fit
    exact restrict (c.sound ap bp)

/-- Integer indices of the two horizontal and two vertical cuts. -/
structure Window where
  left : ℕ
  bottom : ℕ
  right : ℕ
  top : ℕ

def frame (p : Part a b) : Window :=
  ⟨p.rect.x,p.rect.y,p.rect.x+p.rect.w,p.rect.y+p.rect.h⟩

def Ordered (W H : ℕ) (S : List Window) : Prop :=
  (∀ z ∈ S, z.right ≤ W ∧ z.top ≤ H) ∧ S.Pairwise fun p q =>
    p.right≤q.left ∨ q.right≤p.left ∨ p.top≤q.bottom ∨ q.top≤p.bottom

def locate (X Y : ℕ → ℕ) (s : Window) : Window :=
  ⟨X s.left,Y s.bottom,X s.right,Y s.top⟩

theorem by_index (L : List (Part a b)) (S : List Window)
    {X Y : ℕ → ℕ} {w h : ℕ} (mx : Monotone X) (my : Monotone Y)
    (ok : Ordered w h S) (agree : L.map frame=S.map (locate X Y)) :
    Valid (X w) (Y h) L := by
  have t : Ordered (X w) (Y h) (S.map (locate X Y)) := by
    constructor
    · intro z mem
      obtain ⟨p,hp,rfl⟩ := List.mem_map.mp mem
      exact ⟨mx (ok.1 p hp).1,my (ok.1 p hp).2⟩
    · rw [List.pairwise_map]
      refine ok.2.imp ?_
      rintro p q (u|u|u|u)
      · exact .inl (mx u)
      · exact .inr (.inl (mx u))
      · exact .inr (.inr (.inl (my u)))
      · exact .inr (.inr (.inr (my u)))
  rw [← agree] at t
  constructor
  · intro p hp
    exact t.1 (frame p) (List.mem_map_of_mem hp)
  · have pair := t.2
    rw [List.pairwise_map] at pair
    exact pair

/-- A list of nonnegative distances gives a monotone coordinate chart. -/
def axis : List ℕ → ℕ → ℕ
  | [], _ => 0
  | _::_, 0 => 0
  | h::t, i+1 => h + axis t i

theorem increasing (L : List ℕ) : Monotone (axis L) := by
  intro i j le
  induction L generalizing i j with
  | nil => simp [axis]
  | cons h t ih =>
    cases i with
    | zero => exact Nat.zero_le _
    | succ i =>
      cases j with
      | zero => omega
      | succ j =>
        simp only [axis]
        exact Nat.add_le_add_left (ih (by omega)) _

#print axioms by_index
#print axioms rise
#print axioms assemble
#print axioms criterion
end PalletLoading.Blocks
