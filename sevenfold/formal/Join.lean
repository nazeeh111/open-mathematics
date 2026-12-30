import Strips

/-! A single glued side distinguishes the original charts.
    Given the displacement computed at a common side (see displacement),
    at most one positive factor pair can satisfy its chart congruences.
    The local identification of the surface edge is a geometric step. -/
namespace Strips

def height (p : Int × Int) := 2*p.1 - 3*p.2

def normal (n : Int × Int) :=
  n = (1,0) ∨ n = (0,1) ∨ n = (-1,0) ∨ n = (0,-1)

/-- The first two cases are opposite or parallel outward normals. The
    last case is a side along the designated thickness, between the narrow
    faces of the cuboid at one exceptional address. Each copy uses its
    coordinates in the untranslated strip. -/
def displacement (u v n t : Int × Int) : Int × Int :=
  if t= (-n.1,-n.2) then (u.1+n.1-v.1,u.2+n.2-v.2)
  else if t=n then (u.1+n.1+v.1,u.2+n.2+v.2)
  else (u.1+n.1-(v.1+t.1),u.2+n.2-(v.2+t.2))

def Congruent (m d e : Int) (q : Int × Int) :=
  6*d ∣ q.1-3*m ∧ 4*e ∣ q.2

theorem bounded_normal {n : Int × Int} (hn : normal n) :
    -3 ≤ height n ∧ height n ≤ 3 := by
  rcases hn with rfl|rfl|rfl|rfl <;> decide

theorem bounded_cell {m : Int} {p : Int × Int} (hp : Piece m p.1 p.2) :
    -3 ≤ height p ∧ height p ≤ 3 := by
  unfold Piece at hp
  unfold height
  omega

theorem contact_size {m : Int} {u v n t : Int × Int}
    (a : Piece m u.1 u.2) (b : Piece m v.1 v.2)
    (c : normal n) (f : normal t) :
    -12 ≤ height (displacement u v n t) ∧ height (displacement u v n t) ≤ 12 := by
  have e1 := bounded_cell (p:=u) a
  have e2 := bounded_cell (p:=v) b
  have e3 := bounded_normal c
  have e4 := bounded_normal f
  unfold height at *
  unfold displacement
  split <;> (try split) <;> dsimp <;> omega

theorem consecutive {m d e : Int} {q : Int × Int}
    (odd : m%2=1) (hm : m=d*e)
    (b : -12 ≤ height q ∧ height q ≤ 12) (p : Congruent m d e q) :
    d ∣ q.1/3 ∧ e ∣ q.2/2 ∧ (q.1/3-q.2/2=1 ∨ q.1/3-q.2/2= -1) := by
  obtain ⟨⟨k,h⟩,⟨l,g⟩⟩ := p
  rw [Int.mul_assoc] at h g
  unfold height at b
  refine ⟨⟨e+2*k,?_⟩,⟨2*l,?_⟩,?_⟩
  · rw [Int.mul_add,Int.mul_left_comm d 2,← hm]
    omega
  · rw [Int.mul_left_comm e 2]
    omega
  · omega

theorem divides_first {m d e i j a : Int}
    (hm : m=d*e) (r : i-j=1 ∨ i-j= -1) (ej : e ∣ j)
    (ai : a ∣ i) (am : a ∣ m) : a ∣ d := by
  obtain ⟨l,h⟩ := ej
  have t : a ∣ d*(i-j) := by
    rw [Int.mul_sub,h,← Int.mul_assoc,← hm]
    exact Int.dvd_sub (Int.dvd_trans ai (Int.dvd_mul_left d i)) (Int.dvd_trans am (Int.dvd_mul_right m l))
  rcases r with p|p
  · simpa [p] using t
  · simpa [p] using t

theorem one_original_chart {m d e d' e' : Int} {u v n t : Int × Int}
    (odd : m%2=1) (hm : m=d*e) (hm' : m=d'*e')
    (pd : 0<d) (pd' : 0<d')
    (a : Piece m u.1 u.2) (b : Piece m v.1 v.2)
    (c : normal n) (f : normal t)
    (first : Congruent m d e (displacement u v n t))
    (second : Congruent m d' e' (displacement u v n t)) :
    d=d' ∧ e=e' := by
  have s := contact_size (u:=u) (v:=v) a b c f
  obtain ⟨di,ej,r⟩ := consecutive odd hm s first
  obtain ⟨ai,bj,_⟩ := consecutive odd hm' s second
  have w := divides_first hm r ej ai (show d'∣m from ⟨e',hm'⟩)
  have z := divides_first hm' r bj di (show d∣m from ⟨e,hm⟩)
  have eq : d=d' := by
    have := Int.le_of_dvd pd w
    have := Int.le_of_dvd pd' z
    omega
  subst d'
  exact ⟨rfl,Int.eq_of_mul_eq_mul_left (by omega) (hm.symm.trans hm')⟩

#print axioms one_original_chart
end Strips
