import ProfilePacket
import ProfileCutoff

/-! The two queries use a single Boolean selector. If the second
candidate is outside its domain, the request is disabled. -/

namespace PalletLoading.Support.Sampling.Profile.Packet
open AxisChange Progression

variable {W H a b P R m k l : ℕ}

def plusQuery (H a b P R m l : ℕ) (second : Bool) :=
  let s := primary R m l
  let δ := b-m*a
  let r := secondary H a δ s
  if second then (lower H b P m l r).mask
      (decide (level H a δ s<H/a ∧ 0<s-r ∧ gain m (s-r)≤P-2))
  else lower H b P m l s

def minusQuery (H a b P R m l : ℕ) (second : Bool) :=
  let s := firstCap H b R m l
  let δ := m*a-b
  let r := nextCap H a δ s
  if second then (upper H b m l r).mask (decide (0<r-s ∧ gain m (r-s)≤P-2))
  else upper H b m l s

def query (H a b P R l : ℕ) (second : Bool) :=
  if R%P=0 then lower H b P (R/P) l 0
  else if R%P=1 then plusQuery H a b P R (R/P) l second
  else minusQuery H a b P R (R/P+1) l second

theorem query_height (second : Bool) : (query H a b P R l second).H≤H := by
  unfold query
  split
  · exact Nat.sub_le _ _
  split
  · cases second <;> exact Nat.sub_le _ _
  · cases second <;> exact le_rfl

private theorem two (f : Bool → Prop) : (∃ b, f b) ↔ f false ∨ f true := by
  constructor
  · rintro ⟨b,h⟩
    cases b
    · exact Or.inl h
    · exact Or.inr h
  · rintro (h|h)
    · exact ⟨false,h⟩
    · exact ⟨true,h⟩

theorem plus_iff (t : Triangle W a b P R m) (p : 2≤P) (eq : R=m*P+1) :
    RealSplit W H a b k l ↔ ∃ c, (plusQuery H a b P R m l c).works a b P k := by
  rw [two,t.plus_sharp p eq]
  simp [plusQuery,lower_iff,Request.mask_iff,Eligible,and_assoc]

theorem minus_iff (t : OneLess W a b P R m) (p : 2≤P) (mult : 2≤m) :
    RealSplit W H a b k l ↔ ∃ c, (minusQuery H a b P R m l c).works a b P k := by
  rw [two,t.minus_sharp p mult]
  simp [minusQuery,upper_iff,Request.mask_iff,Eligible,and_assoc]

theorem query_iff (ha : 0<a) (hb : 0<b) (hp : 0<P) (le : P≤R)
    (x : P*b≤W) (y : R*a≤W) (fits : FitsInto W b a (P*R) R P)
    (rem : Supported P R) :
    RealSplit W H a b k l ↔ ∃ c, (query H a b P R l c).works a b P k := by
  let m := R/P
  have hm : 0<m := (Nat.le_div_iff_mul_le hp).mpr (by simpa using le)
  have mod := Nat.mod_lt R hp
  have decomp : m*P+R%P=R := by rw [mul_comm]; exact Nat.div_add_mod _ _
  by_cases zero : R%P=0
  · have eq : R=m*P := by omega
    have t : Triangle W a b P R m := ⟨ha,hb,hp,hm,x,y,fits,Or.inl eq⟩
    rw [t.proportional eq,supply_hull ha hb hp hm]
    simp [query,zero,lower_iff,m]
  have large : 2≤P := by omega
  by_cases one : R%P=1
  · have eq : R=m*P+1 := by omega
    have t : Triangle W a b P R m := ⟨ha,hb,hp,hm,x,y,fits,Or.inr eq⟩
    simpa only [query,if_neg zero,if_pos one] using plus_iff (H:=H) (k:=k) (l:=l) t large eq
  unfold Supported at rem
  have eq : R+1=(m+1)*P := by rw [add_mul,one_mul]; omega
  have t : OneLess W a b P R (m+1) :=
    ⟨ha,hb,hp,hp.trans_le le,Nat.succ_pos _,x,y,fits,eq⟩
  simpa only [query,if_neg zero,if_neg one] using
    minus_iff (H:=H) (k:=k) (l:=l) t large (by omega)

#print axioms query_height
#print axioms plus_iff
#print axioms minus_iff
#print axioms query_iff
end PalletLoading.Support.Sampling.Profile.Packet
