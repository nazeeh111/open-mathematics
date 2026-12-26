import ThreeSquares

/-! The two line profiles with one extra short side, and their common
area bound. Both transformations start from real two-orientation packings. -/
namespace PalletLoading.OneChange
open AxisChange Lines Finset

/-- On this axis, the extra unit in the number of available short sides
first appears when at least p long sides are omitted. -/
structure Wall (a c Q x p : ℕ) : Prop where
  first : 0 < p
  before : (p-1)*c + x < a
  atStep : a ≤ p*c + x
  last : Q*c + x < 2*a
  reaches : p ≤ Q

variable {a b c d Q R x y p q s t i j n : ℕ}

theorem profile (wa : Wall a c Q x p) (ac : a < b)
    (side : b = d*a+c) :
    i*a+j*b ≤ Q*b+x ↔ j ≤ Q ∧ i ≤ d*(Q-j)+(if p≤Q-j then 1 else 0) := by
  have ha := wa.before
  have xa : x<a := by omega
  by_cases l : j≤Q
  · let u := Q-j
    have eq : Q*b+x = u*d*a+(u*c+x)+j*b := by
      calc
        _ = (u+j)*b+x := by rw [show u+j=Q by unfold u; omega]
        _ = _ := by rw [side]; ring
    have lu : u*c+x<2*a :=
      lt_of_le_of_lt (Nat.add_le_add_right (Nat.mul_le_mul_right c (Nat.sub_le Q j)) x) wa.last
    rw [eq, Nat.add_le_add_iff_right, and_iff_right l, Nat.mul_comm u d]
    change i*a ≤ d*u*a+(u*c+x) ↔ i ≤ d*u+(if p≤u then 1 else 0)
    by_cases th : p≤u
    · rw [if_pos th]
      have ge : a≤u*c+x := wa.atStep.trans
        (Nat.add_le_add_right (Nat.mul_le_mul_right c th) x)
      constructor
      · intro h
        by_contra! bad
        have z := Nat.mul_le_mul_right a (show d*u+2 ≤ i by omega)
        rw [Nat.add_mul] at z
        omega
      · intro h
        have z := Nat.mul_le_mul_right a h
        rw [Nat.add_mul, one_mul] at z
        omega
    · rw [if_neg th, add_zero]
      have lt : u*c+x<a := lt_of_le_of_lt
        (Nat.add_le_add_right (Nat.mul_le_mul_right c (show u≤p-1 by omega)) x) ha
      constructor
      · intro h
        by_contra! bad
        have z := Nat.mul_le_mul_right a bad
        rw [Nat.succ_mul] at z
        omega
      · intro h
        exact (Nat.mul_le_mul_right a h).trans (Nat.le_add_right _ _)
  · have z := Nat.mul_le_mul_right b (show Q+1 ≤ j by omega)
    rw [Nat.succ_mul] at z
    omega

theorem common (wa : Wall a c Q x p) (ac : a < b)
    (side : b = d*a+c) {z : ℕ} (le : p≤z) :
    FitsInto (Q*b+x) a b (Q*(d*z+1)+(z-p)) z (d*z+1) := by
  intro i j h
  obtain ⟨l,g⟩ := (profile wa ac side).mp h
  let u := Q-j
  have mul := Nat.mul_le_mul_right z g
  change i*z ≤ (d*u+(if p≤u then 1 else 0))*z at mul
  rw [Nat.add_mul] at mul
  have sum : Q*(d*z+1)+(z-p) = d*u*z+j*(d*z+1)+u+(z-p) := by
    calc
      _ = (u+j)*(d*z+1)+(z-p) := by rw [show u+j=Q by unfold u; omega]
      _ = _ := by ring
  rw [sum]
  split at mul
  · rw [one_mul] at mul
    omega
  · rw [zero_mul] at mul
    omega

private theorem area {W H : ℕ} (pack : RealPacks W H a b n) :
    n*(a*b) ≤ W*H := by
  obtain ⟨Z,g⟩ := integer_boxes pack
  have h := card_le_card g.sub
  unfold cover at h
  rw [card_biUnion (by intro i _ j _ ne; exact g.sep i j ne)] at h
  have ac (i : Fin n) : (Z i).cells.card = a*b := by
    rw [Box.size]
    rcases g.dir i with ⟨s,t⟩|⟨s,t⟩ <;> simp [s,t,Nat.mul_comm]
  rw [sum_congr rfl (fun i _ => ac i)] at h
  simpa [board] using h

/-- The upper bound before the cap at q. A common change to tile
sides p, dp+1 leaves slack p-q at the second wall. -/
theorem upper (wa : Wall a c (p+s) x p) (ha : Wall a c (q+t) y q)
    (ac : a<b) (side : b=d*a+c) (ord : q≤p)
    (pack : RealPacks ((p+s)*b+x) ((q+t)*b+y) a b n) :
    n ≤ d*(p+s)*(q+t) + (p+s) + t + s*t/p := by
  have a0 : 0<a := by have := wa.before; omega
  have left := common wa ac side (le_refl p)
  rw [Nat.sub_self,add_zero] at left
  have cpack := transfer a0 (by omega) left (common ha ac side ord) pack
  have am := area cpack
  let D := d*p+1
  have small : n*p ≤ (p+s)*((q+t)*D+(p-q)) := by
    apply Nat.le_of_mul_le_mul_right _ (show 0<D by unfold D; omega)
    calc
      _ = n*(p*D) := by ring
      _ ≤ (p+s)*D*((q+t)*D+(p-q)) := am
      _ = _ := by ring
  have exp : (p+s)*((q+t)*D+(p-q)) = (d*(p+s)*(q+t)+(p+s)+t)*p+s*t := by
    rw [show (q+t)*D+(p-q) = (q+t)*(d*p)+(p+t) by
      unfold D
      rw [mul_add, mul_one]
      omega]
    ring
  rw [exp] at small
  have div := (Nat.le_div_iff_mul_le wa.first).mpr small
  rw [Nat.add_comm _ (s*t), Nat.add_mul_div_right _ _ wa.first, Nat.add_comm] at div
  exact div

/-- The separate quotient bound is tight enough to cap the gain at q
when the long side is at least two short sides. -/
theorem cap (wa : Wall a c Q x p) (ha : Wall a c R y q)
    (ac : a<b) (side : b=d*a+c) (hd : 2≤d)
    (pack : RealPacks (Q*b+x) (R*b+y) a b n) :
    n ≤ d*Q*R+Q+R := by
  have proj {L r u : ℕ} (w : Wall a c L r u) :
      FitsInto (L*b+r) a b (d*L+1) 1 d := by
    intro i j h
    obtain ⟨l,e⟩ := (profile w ac side).mp h
    have g : d*(L-j)+j*d=d*L := by
      rw [Nat.mul_comm j d,← Nat.mul_add,Nat.sub_add_cancel l]
    rw [mul_one]
    split at e <;> omega
  have a0 : 0<a := by have := wa.before; omega
  have lim := area (transfer a0 (by omega) (proj wa) (proj ha) pack)
  rw [one_mul, show (d*Q+1)*(d*R+1) = (d*Q*R+Q+R)*d+1 by ring] at lim
  by_contra! lt
  have g := Nat.mul_le_mul_right d lt
  rw [Nat.succ_mul] at g
  omega

/-- Equality of the two threshold profiles transfers every copy count. -/
theorem same {a' b' c' x' y' : ℕ}
    (wa : Wall a c Q x p) (ha : Wall a c R y q) (ac : a<b) (side : b=d*a+c)
    (wa' : Wall a' c' Q x' p) (ha' : Wall a' c' R y' q)
    (ac' : a'<b') (side' : b'=d*a'+c') :
    RealPacks (Q*b+x) (R*b+y) a b n ↔ RealPacks (Q*b'+x') (R*b'+y') a' b' n := by
  have h1 := wa.before
  have h2 := wa'.before
  apply equivalent (by omega) (by omega) (by omega) (by omega)
  · intro i j
    exact (profile wa ac side).trans (profile wa' ac' side').symm
  · intro i j
    exact (profile ha ac side).trans (profile ha' ac' side').symm

theorem upper_original {A B U V g : ℕ} (hg : 0<g) (hu : g ∣ U) (hv : g ∣ V)
    (width : A/g=(p+s)*b+x) (height : B/g=(q+t)*b+y)
    (short : U/g=a) (long : V/g=b)
    (wa : Wall a c (p+s) x p) (ha : Wall a c (q+t) y q)
    (ac : a<b) (side : b=d*a+c) (ord : q≤p) (pack : RealPacks A B U V n) :
    n ≤ d*(p+s)*(q+t) + (p+s) + t + s*t/p := by
  rw [normalize_factor hg hu hv,width,height,short,long] at pack
  exact upper wa ha ac side ord pack

#print axioms profile
#print axioms upper
#print axioms cap
#print axioms same
#print axioms upper_original

end PalletLoading.OneChange
