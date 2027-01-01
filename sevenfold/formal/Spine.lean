import Torus

/-!
The residual cells of a diagonal strip are indexed by s. Their signed
addresses are ±(s, 2*s+2) modulo (2*d, 4*e). A subset selects one member
of each opposite pair and never takes a pole. We prove that three
different coprime splits cannot share this choice. The geometric
reduction to these addresses is separate.
-/

namespace Nets.Spine

/-- On each legal pair exactly one index is chosen, and on a pole
neither is chosen. The predicate S may be read modulo 2*d*e. -/
def Fills (S : Int → Prop) (d e : Int) : Prop :=
  ∀ x y, 2*d ∣ x+y → 2*e ∣ x+y+2 →
    ((S x ∨ S y) ↔ ¬ (d ∣ x ∧ e ∣ x+1)) ∧ ¬ (S x ∧ S y)

structure Split (m : Int) where
  d : Int
  e : Int
  p : Int
  pos : 0 < d
  mul : m = d*e
  cop : d.natAbs.gcd e.natAbs = 1
  left : d ∣ p
  right : e ∣ p+1

variable {m : Int} {S : Int → Prop}

theorem build (d e : Nat) (hd : 0 < d) (g : d.gcd e = 1) :
    ∃ a : Split ((d:Int)*e), a.d = d ∧ a.e = e := by
  obtain ⟨u,v,h⟩ := Strips.coefficients d e
  rw [g] at h
  refine ⟨⟨d,e,-((d:Int)*u),by omega,rfl,by simpa using g,?_,?_⟩,rfl,rfl⟩
  · exact ⟨-u,by rw [Int.mul_neg]⟩
  · exact ⟨v,by omega⟩

private theorem combine (a : Split m) {x : Int}
    (h : a.d ∣ x) (k : a.e ∣ x) : m ∣ x := by
  have t := Nat.gcd_mul_lcm a.d.natAbs a.e.natAbs
  rw [a.cop,Nat.one_mul] at t
  rw [a.mul,← Int.natAbs_dvd_natAbs,Int.natAbs_mul,← t]
  exact Nat.lcm_dvd (Int.natAbs_dvd_natAbs.mpr h) (Int.natAbs_dvd_natAbs.mpr k)

private theorem pole (a : Split m) {x : Int}
    (h : a.d ∣ x ∧ a.e ∣ x+1) : m ∣ x-a.p := by
  apply combine a (Int.dvd_sub h.1 a.left)
  rw [show x-a.p = (x+1)-(a.p+1) by omega]
  exact Int.dvd_sub h.2 a.right

private theorem recover (a b : Split m) (h : m ∣ a.p-b.p) : b.d ∣ a.d := by
  have t : b.d ∣ m := ⟨b.e,b.mul⟩
  have l : b.d ∣ a.p := by
    rw [show a.p = (a.p-b.p)+b.p by omega]
    exact Int.dvd_add (Int.dvd_trans t h) b.left
  obtain ⟨z,hz⟩ := a.right
  have w : b.d ∣ (a.p+1)*a.d := by
    rw [Int.mul_comm,hz,← Int.mul_assoc,← a.mul]
    exact Int.dvd_trans t (Int.dvd_mul_right _ _)
  have z' := Int.dvd_trans l (Int.dvd_mul_right a.p a.d)
  rw [Int.add_mul,Int.one_mul] at w
  have r := Int.dvd_sub w z'
  rw [show a.p*a.d+a.d-a.p*a.d = a.d by omega] at r
  exact r

private theorem distinct (a b : Split m) (ne : a.d ≠ b.d) :
    ¬ m ∣ a.p-b.p := by
  intro h
  have ht : m ∣ b.p-a.p := by
    rw [show b.p-a.p = -(a.p-b.p) by omega, Int.dvd_neg]
    exact h
  exact ne (Int.dvd_antisymm (by have := a.pos; omega) (by have := b.pos; omega)
    (recover b a ht) (recover a b h))

private theorem twice (a : Split m) (x : Int) (h : Fills S a.d a.e) :
    ((S x ∨ S (2*a.p-x)) ↔ ¬ (a.d ∣ x ∧ a.e ∣ x+1)) ∧ ¬ (S x ∧ S (2*a.p-x)) := by
  apply h
  · rw [show x+(2*a.p-x) = 2*a.p by omega,
        Int.mul_dvd_mul_iff_left (by decide : (2:Int) ≠ 0)]
    exact a.left
  · rw [show x+(2*a.p-x)+2 = 2*(a.p+1) by omega,
        Int.mul_dvd_mul_iff_left (by decide : (2:Int) ≠ 0)]
    exact a.right

private theorem shifted (a b c : Split m) (fa : Fills S a.d a.e)
    (fb : Fills S b.d b.e) (fc : Fills S c.d c.e) (ca : c.d ≠ a.d) :
    ¬ S (c.p+2*(b.p-a.p)) := by
  have empty : ¬ S c.p := fun t =>
    (twice c c.p fc).1.mp (.inl t) ⟨c.left,c.right⟩
  have nh : ¬ (a.d ∣ c.p ∧ a.e ∣ c.p+1) := fun t => distinct c a ca (pole a t)
  have other := ((twice a c.p fa).1.mpr nh).resolve_left empty
  rw [show c.p+2*(b.p-a.p) = 2*b.p-(2*a.p-c.p) by omega]
  exact fun t => (twice b (2*a.p-c.p) fb).2 ⟨other,t⟩

private theorem odd_cancel {x : Int} (odd : m%2=1) (h : m ∣ 2*x) : m ∣ x := by
  obtain ⟨n,hn⟩ := h
  have hn' := congrArg (fun y : Int => y%2) hn
  change 2*x%2 = m*n%2 at hn'
  rw [Int.mul_emod m n 2,odd] at hn'
  have t : n = 2*(n/2) := by omega
  refine ⟨n/2,?_⟩
  calc
    x = (m*n)/2 := by rw [← hn]; omega
    _ = m*(n/2) := by
      conv => lhs; arg 1; arg 2; rw [t]
      rw [Int.mul_left_comm]; omega

/-- No predicate on the signed column indices fills three distinct
residual matchings at the same odd product. -/
theorem at_most_two (a b c : Split m) (odd : m%2=1) (fa : Fills S a.d a.e)
    (fb : Fills S b.d b.e) (fc : Fills S c.d c.e) :
    a.d=b.d ∨ b.d=c.d ∨ c.d=a.d := by
  by_cases ab : a.d=b.d
  · exact .inl ab
  by_cases bc : b.d=c.d
  · exact .inr (.inl bc)
  by_cases ca : c.d=a.d
  · exact .inr (.inr ca)
  have h := shifted a b c fa fb fc ca
  have k := shifted b a c fb fa fc (Ne.symm bc)
  let x := c.p+2*(b.p-a.p)
  have q : ¬ (c.d ∣ x ∧ c.e ∣ x+1) := by
    intro t
    have u := pole c t
    rw [show x-c.p = 2*(b.p-a.p) by unfold x; omega] at u
    exact distinct b a (Ne.symm ab) (odd_cancel odd u)
  have v := ((twice c x fc).1.mpr q).resolve_left h
  rw [show 2*c.p-x = c.p+2*(a.p-b.p) by unfold x; omega] at v
  exact False.elim (k v)

/-- The coprime factors suffice. No centers or coprimality witnesses
beyond the three gcd equalities have to be supplied. -/
theorem no_three_splits {a b c d e f : Nat}
    (ha : 0 < a) (hc : 0 < c) (he : 0 < e)
    (ga : a.gcd b = 1) (gc : c.gcd d = 1) (ge : e.gcd f = 1)
    (odd : (a*b)%2=1) (cd : c*d=a*b) (ef : e*f=a*b)
    (fa : Fills S a b) (fc : Fills S c d) (fe : Fills S e f) :
    a=c ∨ c=e ∨ e=a := by
  have u : (c:Int)*d = (a:Int)*b := by
    rw [← Int.natCast_mul, ← Int.natCast_mul, cd]
  have v : (e:Int)*f = (a:Int)*b := by
    rw [← Int.natCast_mul, ← Int.natCast_mul, ef]
  have ct := build c d hc gc
  have et := build e f he ge
  rw [u] at ct
  rw [v] at et
  obtain ⟨A,ad,ae⟩ := build a b ha ga
  obtain ⟨C,cd',ce⟩ := ct
  obtain ⟨E,ed,ee⟩ := et
  have h : ((a:Int)*b)%2=1 := by rw [← Int.natCast_mul]; omega
  have w := at_most_two (S:=S) A C E h
  rw [ad,ae,cd',ce,ed,ee] at w
  have := w fa fc fe
  omega

#print axioms no_three_splits
end Nets.Spine
