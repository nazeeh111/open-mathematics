import TwinHinges

namespace Morgan.Bank
open Comb DiskWords

namespace Road
variable {r : Road} {i : Nat}

theorem Good.out_step (g : r.Good) (l : i < r.len) :
    r.doubled.read i (i+1) = r.read i (i+1) := by
  have u : r.ix i = i := if_pos (Nat.le_of_lt l)
  have w : r.ix (i+1) = i+1 := if_pos l
  rw [g.read_copy (by omega),u,w]
  simp only [doubled,if_pos (Nat.le_of_lt l),if_pos (show i+1≤r.len from l)]
  rfl

theorem Good.in_step (g : r.Good) (l : i < r.len) :
    r.doubled.read (r.last-(i+1)) (r.last-i) =
      if r.dir i = r.dir (i+1) then r.read i (i+1)
      else if r.read i (i+1) = 2 then 3 else 2 := by
  have t : r.len < r.last-(i+1) := by unfold last; omega
  have u : r.len < r.last-i := by unfold last; omega
  have x : r.ix (r.last-i)=i := by
    unfold ix
    rw [if_neg (Nat.not_le_of_lt u),Nat.sub_sub_self (by omega)]
  have y : r.ix (r.last-(i+1))=i+1 := by
    unfold ix
    rw [if_neg (Nat.not_le_of_lt t),Nat.sub_sub_self (by omega)]
  have d : r.doubled.dir (r.last-i) = !r.dir i := by
    simp only [doubled,if_neg (Nat.not_le_of_lt u),Nat.sub_sub_self (show i ≤ r.last by omega)]
  have e : r.doubled.dir (r.last-(i+1)) = !r.dir (i+1) := by
    simp only [doubled,if_neg (Nat.not_le_of_lt t),Nat.sub_sub_self (show i+1 ≤ r.last by omega)]
  rw [g.read_copy (by omega),x,y,d,e,← g.backwards l]
  unfold read
  cases r.dir i <;> cases r.dir (i+1) <;>
    cases (decide (r.wall (i+1) false < r.wall i false) == !r.face (i+1)) <;> rfl

theorem Good.bend (g : r.Good) :
    r.doubled.read r.len (r.len+1) = 3 := by
  have l : r.last-(r.len+1)=r.len := by unfold last; omega
  unfold read
  rw [g.dual_face]
  simp only [doubled,ix,phase,if_pos (Nat.le_refl _),if_neg (show ¬r.len+1≤r.len by omega),l]
  unfold side
  cases r.dir r.len <;> cases r.face r.len <;> simp [twin,glyph]

end Road

variable {v : Strip} {i k : Nat}

theorem Rooted.inward (a : Rooted v) (l : i < a.road.len) :
    a.road.doubled.read (a.road.last-(i+1)) (a.road.last-i) =
      glyph false (v.dir i) (v.dir (i+1)) (v.hit i) := by
  rw [a.good.in_step l,a.code l]
  change (if v.dir i = v.dir (i+1) then _ else _) = _
  cases v.dir i <;> cases v.dir (i+1) <;> cases v.hit i <;> rfl

theorem Rooted.across (a : Rooted v) (l : i+k = a.road.len) :
    a.road.doubled.letters i (2*k+1) = journey v i k := by
  induction k generalizing i with
  | zero =>
    have m : i = a.road.len := by omega
    subst i
    rw [journey,show 2*0+1=1 by decide,Road.letters,a.good.bend]
    rfl
  | succ k ih =>
    have u : i < a.road.len := by omega
    have endpos : i+1+(2*k+1)=a.road.last-(i+1) := by unfold Road.last; omega
    have e : a.road.last-(i+1)+1=a.road.last-i := by unfold Road.last; omega
    rw [show 2*(k+1)+1=(2*k+1+1)+1 by omega,Road.letters,
      Road.letters_split _ _ (2*k+1) 1,ih (by omega),Road.letters,endpos,e,
      a.inward u,a.good.out_step u,a.code u,journey]
    rfl

theorem Rooted.doubled_word (a : Rooted v) :
    a.road.doubled.word = segment v :=
  a.across (i:=0) (k:=v.n-1) (Nat.zero_add _)

end Morgan.Bank
