import Torus
namespace Strips

/-- An exceptional position is an intersection of the two sets of seams. -/
def Exceptional (d e u v : Int) : Prop := 3*d ∣ u ∧ 2*e ∣ v

/-- (x,y) is an actual signed paper square, and i selects a copy. -/
def Hit (m d e u v i x y : Int) : Prop :=
  (i = 0 ∨ i = 3*m) ∧ (Piece m x y ∨ Piece m (-x) (-y)) ∧
    6*d ∣ u - (x+i) ∧ 4*e ∣ v-y

theorem hitsBand {m d e u v i x y : Int} (hm : m > 1) (ho : m%2=1)
    (hit : Hit m d e u v i x y) : Represents m d e u v i x y := by
  obtain ⟨hi,z,p,q⟩ := hit
  exact ⟨hi,(partition hm ho).mpr (z.imp_right Or.inl),p,q⟩

theorem mirror {m d e u v i x y : Int} (me : m=d*e)
    (exc : Exceptional d e u v) (hit : Hit m d e u v i x y) :
    Hit m d e u v i (-x) (-y) := by
  obtain ⟨hi,z,p,q⟩ := hit
  obtain ⟨⟨a,h⟩,⟨b,k⟩⟩ := exc
  have du : 6*d ∣ 2*u := by
    refine ⟨a,?_⟩
    rw [h,Int.mul_assoc 6,Int.mul_assoc 3]
    omega
  have dv : 4*e ∣ 2*v := by
    refine ⟨b,?_⟩
    rw [k,Int.mul_assoc 4,Int.mul_assoc 2]
    omega
  have di : 6*d ∣ 2*i := by
    rcases hi with c|c
    · exact ⟨0,by rw [c,Int.mul_zero,Int.mul_zero]⟩
    · exact ⟨e,by rw [Int.mul_assoc,← me]; omega⟩
  refine ⟨hi,?_,?_,?_⟩
  · rw [Int.neg_neg,Int.neg_neg]
    exact Or.symm z
  · rw [show u-(-x+i) = 2*u - (u-(x+i)) - 2*i by omega]
    exact Int.dvd_sub (Int.dvd_sub du p) di
  · rw [show v - -y = 2*v - (v-y) by omega]
    exact Int.dvd_sub dv q

theorem markersExceptional {m d e u v i x y : Int} (me : m=d*e)
    (r : Represents m d e u v i x y) (mark : Padding m x y) :
    Exceptional d e u v := by
  obtain ⟨hi,_,⟨a,ha⟩,⟨b,hb⟩⟩ := r
  rw [Int.mul_assoc] at ha hb
  have l : 3*d ∣ 3*m := ⟨e,by rw [Int.mul_assoc,← me]⟩
  have p : 2*e ∣ 2*m := ⟨d,by rw [Int.mul_assoc,Int.mul_comm e d,← me]⟩
  have c : 3*d ∣ i := by rcases hi with h|h <;> rw [h]; exact Int.dvd_zero _; exact l
  have f : 3*d ∣ x ∧ 2*e ∣ y := by
    rcases mark with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨Int.dvd_zero _,Int.dvd_zero _⟩
    · exact ⟨l,p⟩
  have ga : 3*d ∣ u-(x+i) := by
    refine ⟨2*a,?_⟩
    rw [Int.mul_assoc,Int.mul_left_comm d 2]
    omega
  have gb : 2*e ∣ v-y := by
    refine ⟨2*b,?_⟩
    rw [Int.mul_assoc,Int.mul_left_comm e 2]
    omega
  constructor
  · rw [show u = (u-(x+i))+(x+i) by omega]
    exact Int.dvd_add ga (Int.dvd_add f.1 c)
  · rw [show v = (v-y)+y by omega]
    exact Int.dvd_add gb f.2

theorem actualCover (d e : Nat) (odd : (d*e)%2=1) (large : d*e>1)
    (g : d.gcd e = 1) (u v : Int) :
    ((∃ i x y, Hit (d*e) d e u v i x y) ↔ ¬ Exceptional d e u v) ∧
      (∀ i x y j x' y', Hit (d*e) d e u v i x y →
        Hit (d*e) d e u v j x' y' → i=j ∧ x=x' ∧ y=y') := by
  have hm : (d:Int)*e>1 := by rw [← Int.natCast_mul]; omega
  have ho : ((d:Int)*e)%2=1 := by rw [← Int.natCast_mul]; omega
  have gg : (d:Int).natAbs.gcd (e:Int).natAbs = 1 := by simpa using g
  have same : ∀ i x y j x' y', Hit (d*e) d e u v i x y →
      Hit (d*e) d e u v j x' y' → i=j ∧ x=x' ∧ y=y' := by
    intro i x y j x' y' a b
    exact unique ho rfl gg (hitsBand hm ho a) (hitsBand hm ho b)
  refine ⟨⟨?_,?_⟩,same⟩
  · rintro ⟨i,x,y,h⟩ ex
    obtain ⟨_,hx,hy⟩ := same _ _ _ _ _ _ h (mirror rfl ex h)
    obtain ⟨_,t,_⟩ := h
    unfold Piece at t
    omega
  · intro no
    obtain ⟨i,x,y,h,_⟩ := signedCover d e odd large g u v
    have noPad : ¬Padding (d*e) x y := fun hp => no (markersExceptional rfl h hp)
    obtain ⟨hi,q,p,r⟩ := h
    have z := (partition hm ho).mp q
    exact ⟨i,x,y,hi,z.imp_right (fun a => a.resolve_right noPad),p,r⟩

end Strips
