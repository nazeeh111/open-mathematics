import SupportBound
import ArrayArithmetic
import CyclicPacking

/-! Two opposed partition prices.  The real-coordinate conclusions use
the original RealPacks predicate.  The packet indices are compressed
a second time by the gcd of the row multiplicities. -/

namespace PalletLoading.Partition
open AxisChange Support

variable {a b W H M N q p r s k l X Y Z T n m : ℕ}

theorem subcount (fit : RealPacks W H a b n) (bound : m ≤ n) :
    RealPacks W H a b m := by
  obtain ⟨w,h,ok,x,y,inside,apart⟩ := fit
  let f : Fin m → Fin n := Fin.castLE bound
  refine ⟨w ∘ f,h ∘ f,fun i => ok (f i), x ∘ f,y ∘ f,fun i => inside (f i),?_⟩
  intro i j ne
  apply apart (f i) (f j)
  intro eq
  apply ne
  have hv : (f i).val = (f j).val := congrArg Fin.val eq
  exact Fin.ext hv

/-- Equations (1) and (3) on an ordinary real packing, with k counting
width-a tiles.  The capacities need only be valid upper bounds. -/
theorem prices (ha : 0 < a) (hb : 0 < b)
    (row : FitsInto W a b M q p) (col : FitsInto H a b N s r)
    (fit : RealPacks W H a b n) :
    ∃ k l : ℕ, k+l=n ∧
      q*b*k + p*a*l ≤ M*H ∧ r*a*k + s*b*l ≤ N*W := by
  obtain ⟨o,_,h⟩ := compatible ha hb fit
  refine ⟨count o true, count o false, (Nat.add_comm _ _).trans (split o), ?_, ?_⟩
  · have y : FitsInto H a b H a b := fun _ _ g => g
    have L := h M H q p a b 1 (by decide) row y (Or.inl (one_dvd _)) (Or.inl (one_dvd _))
    exact le_trans (le_of_eq (by ring)) ((Nat.le_add_right _ _).trans L)
  · have x : FitsInto W a b W a b := fun _ _ g => g
    have L := h W N a b s r 1 (by decide) x col (Or.inl (one_dvd _)) (Or.inl (one_dvd _))
    rw [Nat.mul_comm N W]
    exact le_trans (le_of_eq (by ring)) ((Nat.le_add_right _ _).trans L)

private theorem prefer {A B i j u v : ℕ}
    (lt : A<B) (total : i+j≤u+v) (up : A*u+B*v ≤ A*i+B*j) :
    v≤j := by
  obtain ⟨e,he⟩ := Nat.exists_eq_add_of_le lt.le
  have pos : 0<e := by omega
  have h := Nat.mul_le_mul_left A total
  by_contra bad
  have g := Nat.mul_lt_mul_of_pos_left (Nat.lt_of_not_ge bad) pos
  rw [he, Nat.add_mul, Nat.add_mul A e j] at up
  rw [Nat.mul_add,Nat.mul_add] at h
  omega

/-- The two prices certify the optimum once a layout with their
simultaneous equality split has been supplied. -/
theorem upper (ha : 0<a) (hb : 0<b)
    (row : FitsInto W a b M q p) (col : FitsInto H a b N s r)
    (west : q*b<p*a) (south : s*b<r*a)
    (tightX : q*b*k + p*a*l = M*H)
    (tightY : r*a*k + s*b*l = N*W) (fit : RealPacks W H a b n) :
    n≤k+l := by
  obtain ⟨x,y,sum,hx,hy⟩ := prices ha hb row col fit
  rw [← tightX] at hx
  rw [← tightY, Nat.add_comm, Nat.add_comm (r*a*k)] at hy
  by_contra bad
  have c₁ := prefer west (show k+l≤x+y by omega) hx
  have c₂ := prefer south (show l+k≤y+x by omega) hy
  omega

/-- The positive packet data of (8) admit an actual packing.
Here X,Y are counts across a row and Z,T across a column.
Regroup consecutive equal packets before using the square array. -/
theorem layout (hx : 0<X) (hy : 0<Y)
    (balance : (X+Y)*Z=(Z+T)*X)
    (west : q*b≤p*a) (south : s*b≤r*a) :
    RealPacks (X*(p*a)+Y*(q*b)) (Z*(s*b)+T*(r*a)) a b
      (p*s*(X+Y)*Z+q*r*(Z+T)*Y) := by
  have rel : X*T=Y*Z := by
    rw [Nat.add_mul,Nat.add_mul,Nat.mul_comm Z X,Nat.mul_comm T X] at balance
    omega
  obtain ⟨g,h,u,v,_,_,_,_,ix,iy,iz,it⟩ := Lines.factor hx hy rel
  obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le west
  obtain ⟨e,he⟩ := Nat.exists_eq_add_of_le south
  have hw : g*p*a=g*q*b+g*d := by
    calc
      _ = g*(p*a) := by ring
      _ = _ := by rw [hd]; ring
  have hh : h*r*a=h*s*b+h*e := by
    calc
      _ = h*(r*a) := by ring
      _ = _ := by rw [he]; ring
  rw [ix,iy,iz,it]
  convert Cyclic.cyclic_real u v (g*p) (h*s) (g*q) (h*r) a b (g*d) (h*e) hw hh using 1 <;> ring

/-- A two-price certificate for the exact decision at every request.
No assumption on the dimensions relative to the area of one tile. -/
theorem exact_count (ha : 0<a) (hb : 0<b)
    (hx : 0<X) (hy : 0<Y) (balance : (X+Y)*Z=(Z+T)*X)
    (west : q*b<p*a) (south : s*b<r*a)
    (width : W=X*(p*a)+Y*(q*b)) (height : H=Z*(s*b)+T*(r*a))
    (row : FitsInto W a b (p*q*(X+Y)) q p)
    (col : FitsInto H a b (r*s*(Z+T)) s r) (n : ℕ) :
    RealPacks W H a b n ↔ n≤p*s*(X+Y)*Z+q*r*(Z+T)*Y := by
  constructor
  · apply upper ha hb row col west south
    · rw [height]
      have rel : (Z+T)*Y=(X+Y)*T := by
        rw [Nat.add_mul,Nat.add_mul,Nat.mul_comm Z X] at balance
        rw [Nat.add_mul,Nat.add_mul,Nat.mul_comm Z Y,Nat.mul_comm T Y,Nat.mul_comm X T]
        omega
      rw [Nat.mul_assoc (q*r) (Z+T), rel]
      ring
    · rw [width,Nat.mul_assoc (p*s) (X+Y),balance]
      ring
  · intro rle
    rw [width,height]
    exact subcount (layout hx hy balance west.le south.le) rle

#print axioms prices
#print axioms upper
#print axioms layout
#print axioms exact_count

end PalletLoading.Partition
