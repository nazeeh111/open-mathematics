import WordCheck
import ToThreeSAT

/-!
A numerical form of the existing verifier. The two segment families
are scanned in physical coordinates. The subsequent bounded program
uses these same loops on the input word and an array of ranks.
-/
namespace ThreeRows.Scan
open MapFolding Physical

abbrev Buf := Array Nat

def get (v : Buf) (i : Nat) := v[i]?.getD 0
def cols (w : Buf) := (w.size+3)/5
def limit (w : Buf) := 3*cols w

theorem get_at {v : Buf} {i : Nat} (h : i < v.size) : get v i = v[i] := by
  simp [get,h]

theorem get_eq (v : Buf) (i : Nat) : v[i]! = get v i := by
  rw [Array.getElem!_eq_getD]
  by_cases h : i < v.size
  · simp [Array.getD,get,h]
  · simp [Array.getD,get,h,Array.getElem?_eq_none (Nat.le_of_not_gt h)]
    rfl

def place (a b s p : Nat) (m : Bool) : Arrow :=
  if (s%2 == 0) == m then ⟨a,b,p⟩ else ⟨b,a,p⟩

def bit (w : Buf) (i : Nat) := min (get w i) 2 == 0
def down (n : Nat) (w : Buf) (r c : Nat) :=
  place (r*n+c) ((r+1)*n+c) (r+c) (if r%2 == 0 then 2 else 3)
    (bit w (r*(2*n-1)+2*c+(if c+1 < n then 1 else 0)))
def right (n : Nat) (w : Buf) (r c : Nat) :=
  place (r*n+c) (r*n+(c+1)) (r+c) (if c%2 == 0 then 0 else 1)
    (bit w (r*(2*n-1)+(if r < 2 then 2*c else c)))

theorem bit_eq (w : Buf) (i : Nat) : bit w i = (w[i]! == 0) := by
  rw [get_eq,bit]
  cases get w i <;> simp <;> omega

theorem down_eq {n} (w : Buf) (r : Fin 2) (c : Fin n) :
    down n w r.val c.val = arrow ((readLabels n w).segment (.inl (r,c))) := by
  unfold down
  rw [bit_eq]
  let a : Cell n := (r.castSucc,c)
  let b : Cell n := (r.succ,c)
  let p : Side := if r.val%2 == 0 then .bottom else .top
  let m := (readLabels n w).horizontalMountain (r,c)
  change place _ _ (r.val+c.val) _ m = arrow
    (if (r.val+c.val)%2 == 0 then
      if m then ⟨a,b,p⟩ else ⟨b,a,p⟩
     else if m then ⟨b,a,p⟩ else ⟨a,b,p⟩)
  unfold place
  cases hr : (r.val%2 == 0) <;> cases ((r.val+c.val)%2 == 0) <;> cases m <;>
    simp only [p,hr] <;> rfl

theorem right_eq {n} (w : Buf) (r : Fin 3) (c : Fin (n-1)) :
    right n w r.val c.val = arrow ((readLabels n w).segment (.inr (r,c))) := by
  unfold right
  rw [bit_eq]
  let a : Cell n := (r,⟨c.val,by have := c.isLt; omega⟩)
  let b : Cell n := (r,⟨c.val+1,by have := c.isLt; omega⟩)
  let p : Side := if c.val%2 == 0 then .right else .left
  let m := (readLabels n w).verticalMountain (r,c)
  change place _ _ (r.val+c.val) _ m = arrow
    (if (r.val+c.val)%2 == 0 then
      if m then ⟨a,b,p⟩ else ⟨b,a,p⟩
     else if m then ⟨b,a,p⟩ else ⟨a,b,p⟩)
  unfold place
  cases hc : (c.val%2 == 0) <;> cases ((r.val+c.val)%2 == 0) <;> cases m <;>
    simp only [p,hc] <;> rfl

def Every (w : Buf) (P : Arrow → Prop) :=
  (∀ r, r < 2 → ∀ c, c < cols w → P (down (cols w) w r c)) ∧
  (∀ r, r < 3 → ∀ c, c < cols w - 1 → P (right (cols w) w r c))

theorem every_iff (w : Buf) (P : Arrow → Prop) :
    Every w P ↔ ∀ e, P (arrow ((readLabels (cols w) w).segment e)) := by
  constructor
  · intro h e
    rcases e with ⟨r,c⟩|⟨r,c⟩
    · rw [←down_eq]; exact h.1 _ r.isLt _ c.isLt
    · rw [←right_eq]; exact h.2 _ r.isLt _ c.isLt
  · intro h
    constructor
    · intro r hr c hc
      exact (down_eq w ⟨r,hr⟩ ⟨c,hc⟩).symm ▸ h (.inl (⟨r,hr⟩,⟨c,hc⟩))
    · intro r hr c hc
      exact (right_eq (n := cols w) w ⟨r,hr⟩ ⟨c,hc⟩).symm ▸ h (.inr (⟨r,hr⟩,⟨c,hc⟩))

def value (w z : Buf) (i : Nat) := min (get z i) (limit w)

def Orders (w z : Buf) :=
  let a := value w z
  (∀ i, i < limit w → ∀ j, j < limit w → a i = a j → i = j) ∧
  Every w (fun e => a e.a < a e.b) ∧
  Every w (fun e => Every w (fun f => e.page = f.page →
    ¬ (a e.a < a f.a ∧ a f.a < a e.b ∧ a e.b < a f.b)))

theorem orders_iff (w z : Buf) (hn : 0 < cols w) :
    Orders w z ↔ ValidStack (readLabels (cols w) w)
      (fun x y => value w z (index x) < value w z (index y)) := by
  simp only [Orders,every_iff,arrow]
  constructor
  · rintro ⟨inj,dir,pairs⟩
    refine ⟨fun _ => Nat.lt_irrefl _,fun {_ _ _} h j => Nat.lt_trans h j,?_,dir,?_⟩
    · intro x y ne
      apply Nat.lt_or_gt_of_ne
      intro e
      have eq := inj _ (ToSAT.index_bound x) _ (ToSAT.index_bound y) e
      apply ne
      simpa using congrArg (vertex hn) eq
    · intro e f same alt
      exact alt.elim (pairs e f (congrArg side same))
        (pairs f e (congrArg side same.symm))
  · rintro ⟨_,_,total,dir,nc⟩
    refine ⟨?_,dir,fun e f same h => nc e f (side_inj same) (.inl h)⟩
    intro i hi j hj eq
    have ei := index_vertex hn hi
    have ej := index_vertex hn hj
    by_cases ne : vertex hn i = vertex hn j
    · rw [←ei,ne,ej]
    have h := total _ _ ne
    dsimp only at h
    rw [ei,ej,eq] at h
    exact False.elim (h.elim (Nat.lt_irrefl _) (Nat.lt_irrefl _))

def Proper (w z : Buf) :=
  w.size = 5*cols w-3 ∧
  (∀ i, i < w.size → min (get w i) 2 < 2) ∧
  min z.size (limit w+1) = limit w ∧
  ∀ i, i < limit w → value w z i < limit w

theorem proper_iff (w z : Buf) : Proper w z ↔ Witness.wellFormed (cols w) w z := by
  unfold Proper Witness.wellFormed
  change _ ↔ _ ∧ _ ∧ z.size = limit w ∧ ∀ a ∈ z, a < limit w
  constructor
  · rintro ⟨d,b,s,u⟩
    have sz : z.size = limit w := by omega
    refine ⟨d,?_,sz,?_⟩
    · intro a ha
      obtain ⟨i,hi,rfl⟩ := Array.mem_iff_getElem.mp ha
      have e := b i hi
      rw [get_at hi] at e
      omega
    · intro a ha
      obtain ⟨i,hi,rfl⟩ := Array.mem_iff_getElem.mp ha
      have e := u i (by omega)
      rw [value,get_at hi] at e
      omega
  · rintro ⟨d,b,s,u⟩
    refine ⟨d,?_,by omega,?_⟩
    · intro i hi
      have e := b w[i] (Array.getElem_mem _)
      rw [get_at hi]; omega
    · intro i hi
      have h : i < z.size := by omega
      have e := u z[i] (Array.getElem_mem _)
      rw [value,get_at h]; omega

def Accept (w z : Buf) := 0 < cols w ∧ Proper w z ∧ Orders w z

theorem verify (w z : Buf) : Accept w z ↔ Witness.verify w z = true := by
  unfold Accept Witness.verify
  rw [proper_iff]
  change _ ↔ (@dite Bool (0 < cols w) _ _ _) = true
  by_cases hn : 0 < cols w
  · rw [dif_pos hn,Bool.and_eq_true,decide_eq_true_eq,check_iff,orders_iff _ _ hn]
    rw [and_iff_right hn]
    apply and_congr_right
    intro good
    have eq (x : Cell (cols w)) :
        (Witness.ranks (cols w) hn z x).val = value w z (index x) := by
      have b := ToSAT.index_bound x
      have lt : index x < z.size := by rw [good.2.2.1]; exact b
      have h := good.2.2.2 z[index x] (Array.getElem_mem _)
      change get z (index x) % limit w = min (get z (index x)) (limit w)
      rw [get_at lt,limit,Nat.mod_eq_of_lt h,Nat.min_eq_left (Nat.le_of_lt h)]
    change _ ↔ ValidStack _ (fun a b => (Witness.ranks (cols w) hn z a).val <
      (Witness.ranks (cols w) hn z b).val)
    simp only [eq]
    rfl
  · rw [dif_neg hn]; simp [hn]

end ThreeRows.Scan
