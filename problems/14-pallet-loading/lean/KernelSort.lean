import KernelRelay

/-! Sort bands by adjacent unlike exchanges. This uses a serial
quadratic bound. It avoids any assumption about parallel scheduling. -/

namespace PalletLoading.Waste.Relay
open Fronts

def wides : Bands → List ℕ
  | [] => []
  | .wid i::w => i::wides w
  | .tal _::w => wides w

def talls : Bands → List ℕ
  | [] => []
  | .wid _::w => talls w
  | .tal i::w => i::talls w

def height (a b : ℕ) (w : Bands) := (wides w).length*a+(talls w).length*b

variable {a b : ℕ}

theorem lengths (w : Bands) : (wides w).length+(talls w).length=w.length := by
  induction w with
  | nil => rfl
  | cons t w ih => cases t <;> simp only [wides,talls,List.length_cons] <;> omega

theorem occupied (a b x : ℕ) (w : Bands) : (front a b x w).length=height a b w := by
  induction w with
  | nil => simp [front,height,wides,talls]
  | cons t w ih =>
    change (front a b x w).length=(wides w).length*a+(talls w).length*b at ih
    cases t <;> simp only [height,wides,talls,List.length_cons,front,List.flatMap_cons,
      List.length_append,col,List.length_replicate,Nat.succ_mul] at ih ⊢ <;> omega

theorem size_le (ha : 0<a) (hb : 0<b) (w : Bands) : w.length≤height a b w := by
  rw [← lengths w]
  exact Nat.add_le_add (Nat.le_mul_of_pos_right _ ha) (Nat.le_mul_of_pos_right _ hb)

private theorem slide (ha : 0<a) (hb : 0<b) (cop : a.Coprime b) (i : ℕ) (X : List ℕ) :
    Both a b (.tal i::Wide X) (Wide X++[.tal i]) (2*X.length) := by
  induction X with
  | nil => exact (Both.same _).pad (by simp)
  | cons j X ih =>
    have left := (exchange ha hb cop j i).back.right (Wide X)
    have right := ih.left [.wid j]
    exact (left.join right).pad (by rw [List.length_cons]; omega)

theorem exchange_many (ha : 0<a) (hb : 0<b) (cop : a.Coprime b) (X Y : List ℕ) :
    Both a b (Tall Y++Wide X) (Wide X++Tall Y) (2*X.length*Y.length) := by
  induction Y with
  | nil => simpa [Tall] using (Both.same (a:=a) (b:=b) (Wide X))
  | cons i Y ih =>
    have f := ih.left [.tal i]
    have g := (slide ha hb cop i X).right (Tall Y)
    rw [List.append_assoc] at g
    exact (f.join g).pad (by rw [List.length_cons,Nat.mul_succ])

theorem sort (ha : 0<a) (hb : 0<b) (cop : a.Coprime b) (w : Bands) :
    Both a b w (Wide (wides w)++Tall (talls w)) (2*w.length^2) := by
  induction w with
  | nil => exact (Both.same _).pad (Nat.zero_le _)
  | cons t w ih =>
    have bound : 2*w.length^2+2*(wides w).length≤2*(t::w).length^2 := by
      have z := lengths w
      rw [List.length_cons,show 2*(w.length+1)^2=2*w.length^2+4*w.length+2 by ring]
      omega
    cases t with
    | wid i => exact (ih.left [.wid i]).pad ((Nat.le_add_right _ _).trans bound)
    | tal i =>
      have f := ih.left [.tal i]
      have g := (slide ha hb cop i (wides w)).right (Tall (talls w))
      rw [List.append_assoc] at g
      exact (f.join g).pad bound

/-- The reserve is k bands of height ab, presented as wide tiles of
phase zero. The two remaining words retain their internal order. -/
def canon (b : ℕ) (X Y : List ℕ) (k : ℕ) :=
  Wide X ++ Wide (List.replicate (k*b) 0) ++ Tall Y

def delay (m : ℕ) := 2*m*m+4

theorem drop_wide (ha : 0<a) (hb : 0<b) (cop : a.Coprime b)
    (pre post Y : List ℕ) (k i m : ℕ) (size : post.length≤m) (side : a≤m) :
    Both a b (canon b (pre++(List.replicate b i++post)) Y k)
      (canon b (pre++post) Y (k+1)) (delay m) := by
  have f := (convert ha hb cop i 0).right (Wide post)
  have g := exchange_many ha hb cop post (List.replicate a 0)
  have j := (convert ha hb cop 0 0).back.left (Wide post)
  have h := ((f.join g).join j).left (Wide pre)
  have whole := (h.right (Wide (List.replicate (k*b) 0))).right (Tall Y)
  have time : 2+2*post.length*(List.replicate a (0:ℕ)).length+2≤delay m := by
    rw [List.length_replicate]
    have le := Nat.mul_le_mul (Nat.mul_le_mul_left 2 size) side
    unfold delay
    omega
  have eq : List.replicate ((k+1)*b) (0:ℕ) =
      List.replicate b 0++List.replicate (k*b) 0 := by
    rw [List.replicate_append_replicate,Nat.succ_mul,add_comm b]
  simpa only [canon,eq,Wide,List.map_append,List.append_assoc] using whole.pad time

theorem drop_tall (ha : 0<a) (hb : 0<b) (cop : a.Coprime b)
    (pre post X : List ℕ) (k i m : ℕ) (size : pre.length≤m) (side : b≤m) :
    Both a b (canon b X (pre++(List.replicate a i++post)) k)
      (canon b X (pre++post) (k+1)) (delay m) := by
  have f := (convert ha hb cop 0 i).back.left (Tall pre)
  have g := exchange_many ha hb cop (List.replicate b 0) pre
  have h := (f.join g).right (Tall post)
  have whole := h.left (Wide X++Wide (List.replicate (k*b) 0))
  have time : 2+2*(List.replicate b (0:ℕ)).length*pre.length≤delay m := by
    rw [List.length_replicate]
    have le := Nat.mul_le_mul (Nat.mul_le_mul_left 2 side) size
    unfold delay
    omega
  have eq : List.replicate ((k+1)*b) (0:ℕ) =
      List.replicate (k*b) 0++List.replicate b 0 := by
    rw [List.replicate_append_replicate,Nat.succ_mul]
  simpa only [canon,eq,Wide,Tall,List.map_append,List.append_assoc] using whole.pad time

#print axioms occupied
#print axioms exchange_many
#print axioms sort
#print axioms drop_wide
#print axioms drop_tall
end PalletLoading.Waste.Relay
