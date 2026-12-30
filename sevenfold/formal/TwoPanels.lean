import Markers
import ManySizes
import ThinResidues

/-! Apply the physical panel theorem directly to the two congruent strips.
    A paper square is specified by the copy and its coordinates in the
    first strip. The chart offset is zero in both copies. -/
namespace Strips
open Nets.Thin

structure Tile (m : Nat) where
  i : Int
  x : Int
  y : Int
  shift : i=0 ∨ i=3*(m:Int)
  here : Piece m x y

def loc {m : Nat} (d e : Nat) (r : Tile m) :=
  residue (3*d) (2*e) (r.x+r.i) r.y

def Lift (m d e : Nat) (p : Cell) (i x y : Int) :=
  Hit m d e p.1 p.2 i x y

variable {m d e : Nat}

theorem classes (hd : 1<3*d) (he : 1<2*e) {p : Cell}
    (b : addressed (3*d) (2*e) p) :
    Exceptional d e p.1 p.2 ↔ seam (3*d) p.1 ∧ seam (2*e) p.2 := by
  rw [seam_iff hd b.1,seam_iff he b.2]
  simp [Exceptional]

theorem represented (hd : 1<3*d) (he : 1<2*e) {p : Cell}
    (b : addressed (3*d) (2*e) p) (x y : Int) :
    residue (3*d) (2*e) x y=p ↔
      6*(d:Int) ∣ (p.1:Int)-x ∧ 4*(e:Int) ∣ (p.2:Int)-y := by
  rw [Prod.ext_iff]
  simp only [residue,reduce_iff hd b.1,reduce_iff he b.2,
    show 2*(↑(3*d):Int)=6*(d:Int) by omega, show 2*(↑(2*e):Int)=4*(e:Int) by omega]

theorem neg_shift (hm : m=d*e) (hd : 1<3*d) (he : 1<2*e) (r : Tile m) :
    opposite (3*d) (2*e) (loc d e r) = residue (3*d) (2*e) (-r.x+r.i) (-r.y) := by
  subst m
  have h : 2*(↑(3*d):Int) ∣ -(r.x+r.i)-(-r.x+r.i) := by
    rcases r.shift with hi|hi
    · exact ⟨0,by rw [hi,Int.mul_zero]; omega⟩
    · refine ⟨-(e:Int),?_⟩
      rw [hi,Int.natCast_mul,Int.natCast_mul,Int.mul_neg,Int.mul_assoc,Int.mul_assoc]
      omega
  simp only [opposite,loc,residue,reduce_neg hd,reduce_neg he,reduce_congr h]

theorem tag {p : Cell} (hd : 1<3*d) (he : 1<2*e) (hm : m=d*e) (r : Tile m)
    (b : addressed (3*d) (2*e) p) (matchp : Has (3*d) (2*e) (loc d e) r p) :
    Lift m d e p r.i r.x r.y ∨ Lift m d e p r.i (-r.x) (-r.y) := by
  rcases matchp with en|en
  · exact Or.inl ⟨r.shift,Or.inl r.here,(represented hd he b _ _).mp en⟩
  · rw [neg_shift hm hd he] at en
    exact Or.inr ⟨r.shift,Or.inr (by simp [r.here]),(represented hd he b _ _).mp en⟩

theorem tiles_eq (p q : Tile m) (hi : p.i=q.i) (hx : p.x=q.x) (hy : p.y=q.y) : p=q := by
  cases p
  cases q
  simp_all

theorem tiles_exclude (p q : Tile m) (hx : p.x= -q.x) (hy : p.y= -q.y) : False := by
  have a := p.here
  have b := q.here
  unfold Piece at a b
  omega

theorem signed_pieces (hm : m=d*e) (odd : m%2=1) (large : m>1)
    (cop : d.gcd e=1) (hd : 1<3*d) (he : 1<2*e) :
    Signed (3*d) (2*e) (fun r : Tile m => loc d e r) := by
  subst m
  have bounds (r : Tile (d*e)) : addressed (3*d) (2*e) (loc d e r) :=
    ⟨reduce_lt hd _,reduce_lt he _⟩
  constructor
  · intro r
    have h := (actualCover d e odd large cop (loc d e r).1 (loc d e r).2).1
    refine ⟨bounds r,?_⟩
    rw [← classes hd he (bounds r)]
    apply h.mp
    exact ⟨r.i,r.x,r.y,r.shift,Or.inl r.here,(represented hd he (bounds r) _ _).mp rfl⟩
  · intro p hp
    have n := hp.2
    rw [← classes hd he hp.1] at n
    obtain ⟨i,x,y,hi,q,u,v⟩ := (actualCover d e odd large cop p.1 p.2).1.mpr n
    have e1 := (represented hd he hp.1 (x+i) y).mpr ⟨u,v⟩
    rcases q with a|a
    · exact ⟨⟨i,x,y,hi,a⟩,Or.inl e1⟩
    · let r : Tile (d*e) := ⟨i,-x,-y,hi,a⟩
      refine ⟨r,Or.inr ?_⟩
      rw [neg_shift rfl hd he]
      simpa only [r,Int.neg_neg] using e1
  · intro r s p f g
    have bp : addressed (3*d) (2*e) p := by
      rcases f with e1|e1
      · rw [← e1]; exact bounds _
      · rw [← e1]
        exact ⟨(neg_axis (bounds r).1).1,(neg_axis (bounds r).2).1⟩
    have u := (actualCover d e odd large cop p.1 p.2).2
    rcases tag hd he rfl r bp f with a|a <;> rcases tag hd he rfl s bp g with b|b <;>
      obtain ⟨hi,hx,hy⟩ := u _ _ _ _ _ _ a b
    · exact tiles_eq _ _ hi hx hy
    · exact False.elim (tiles_exclude _ _ hx hy)
    · exact False.elim (tiles_exclude r s (by omega) (by omega))
    · exact tiles_eq _ _ hi (by omega) (by omega)

def TwoMaps (m d e : Nat) :=
  1<3*d ∧ 1<2*e ∧
  Panels (3*d) (2*e) (fun r : Tile m => face (3*d) (2*e) (loc d e r)) ∧
  ∀ r : Tile m, ∃ h k : Bool, ∀ u v : Bool,
    vertex (3*d) (2*e) (r.x+r.i+Nets.Thin.unit u) (r.y+Nets.Thin.unit v) =
      panelPoint (3*d) (2*e) (face (3*d) (2*e) (loc d e r)) (u ^^ h) (v ^^ k)

theorem true_maps (hm : m=d*e) (odd : m%2=1) (large : m>1)
    (cop : d.gcd e=1) : TwoMaps m d e := by
  have hd : 1<3*d := by
    have := odd_index hm odd
    omega
  have he : 1<2*e := by
    have := odd_index (hm.trans (Nat.mul_comm _ _)) odd
    omega
  have h := signed_pieces hm odd large cop hd he
  exact ⟨hd,he,h.panel_bijection hd he,fun r => four_corners hd he _ _ (h.legal r)⟩

/-- One pair of strips admits k distinct sorted dimensions after the
    common thickness 1, with full panel and vertex verification. -/
theorem unbounded_pieces (k : Nat) :
    ∃ m : Nat, ∃ sizes : List (Nat × Nat), m>1 ∧ m%2=1 ∧
      sizes.length=k ∧ sizes.Nodup ∧
      ∀ p∈sizes, ∃ d e, p=dims d e ∧ m=d*e ∧ d.gcd e=1 ∧ TwoMaps m d e := by
  obtain ⟨m,l,h,o,len,nd,g⟩ := many_sizes k
  refine ⟨m,l,h,o,len,nd,?_⟩
  intro p hp
  obtain ⟨d,e,t,f,c⟩ := g p hp
  exact ⟨d,e,t,f,c,true_maps f o h c⟩

#print axioms unbounded_pieces
end Strips
