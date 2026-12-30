import ProfileRequest
import ProfileSeven

/-! End-to-end positive certificate for the three remainders. The
verifier checks the width support itself. No lists or tile placements
are expanded. Its accepted inputs have a real packing in seven grids. -/

namespace PalletLoading.Support.Sampling.Profile.Packet
open AxisChange Progression

variable {W H a b k l n : ℕ} {second : Bool} {w : Witness}

def Board (W a b : ℕ) : Prop :=
  0<a ∧ a≤b ∧ b≤W ∧
  FitsInto W b a (W/b*(W/a)) (W/a) (W/b) ∧ Supported (W/b) (W/a)

def guard (W a b : ℕ) :=
  let P := W/b
  let R := W/a
  decide (0<a ∧ a≤b ∧ b≤W ∧ wall W b a R P≤P*R ∧
    (R%P=0 ∨ R%P=1 ∨ R%P+1=P))

def verify (W H a b k l : ℕ) (second : Bool) (w : Witness) : Bool :=
  guard W a b && (query H a b (W/b) (W/a) l second).accept a b (W/b) k w

theorem guard_iff : guard W a b=true ↔ Board W a b := by
  simp only [guard,decide_eq_true_eq,Board,Supported]
  apply and_congr_right
  intro ha
  apply and_congr_right
  intro ab
  rw [wall_le_iff (ha.trans_le ab) ha]

private theorem requests (f : Board W a b) :
    RealSplit W H a b k l ↔
      ∃ second w, (query H a b (W/b) (W/a) l second).accept a b (W/b) k w=true := by
  obtain ⟨ha,ab,wide,support,rem⟩ := f
  have hb := ha.trans_le ab
  have hp : 0<W/b := (Nat.le_div_iff_mul_le hb).mpr (by simpa using wide)
  have le := (Nat.le_div_iff_mul_le ha).mpr
    ((Nat.mul_le_mul_left (W/b) ab).trans (Nat.div_mul_le_self W b))
  simp only [Request.accept_iff ha hp]
  exact query_iff ha hb hp le (Nat.div_mul_le_self W b) (Nat.div_mul_le_self W a) support rem

/-- Completeness includes every split on a supported board. The
implication from acceptance to a packing has no assumptions. -/
theorem verify_iff :
    (∃ second w, verify W H a b k l second w=true) ↔
    Board W a b ∧ RealSplit W H a b k l := by
  simp only [verify,Bool.and_eq_true,guard_iff]
  constructor
  · rintro ⟨s,v,f,h⟩
    exact ⟨f,(requests f).mpr ⟨s,v,h⟩⟩
  · rintro ⟨f,p⟩
    obtain ⟨s,v,h⟩ := (requests f).mp p
    exact ⟨s,v,f,h⟩

theorem sound (ok : verify W H a b k l second w=true) : RealSplit W H a b k l :=
  (verify_iff.mp ⟨second,w,ok⟩).2

theorem grids (ok : verify W H a b k l second w=true) :
    ∃ c≤7, GridPlan a b W H c k l := by
  obtain ⟨⟨ha,ab,wide,f,rem⟩,p⟩ := verify_iff.mp ⟨second,w,ok⟩
  exact (seven ha ab wide f rem).mp p

/-- The three multiplicities are at most the number of horizontal
slots. Each of the six profile coordinates is at most the height. -/
theorem size (ok : verify W H a b k l second w=true) : w.bounded (W/b) H := by
  rw [verify,Bool.and_eq_true,guard_iff] at ok
  obtain ⟨⟨ha,ab,_⟩,hit⟩ := ok
  exact Request.bounded ha (ha.trans_le ab) (query_height second) hit

private theorem labels (p : RealPacks W H a b n) :
    ∃ k l, k+l=n ∧ RealSplit W H a b k l := by
  obtain ⟨o,f⟩ := original.mp p
  refine ⟨count o false,count o true,split o,?_⟩
  apply real_split_iff.mpr
  generalize hx : count o false=k
  generalize hy : count o true=l
  have total := split o
  rw [hx,hy] at total
  subst n
  exact ⟨o,hx,hy,f⟩

theorem verify_count :
    (∃ k l second w, k+l=n ∧ verify W H a b k l second w=true) ↔
    Board W a b ∧ RealPacks W H a b n := by
  constructor
  · rintro ⟨k,l,s,v,total,ok⟩
    obtain ⟨f,p⟩ := verify_iff.mp ⟨s,v,ok⟩
    exact ⟨f,total ▸ p.packs⟩
  · rintro ⟨f,p⟩
    obtain ⟨k,l,total,h⟩ := labels p
    obtain ⟨s,v,ok⟩ := verify_iff.mpr ⟨f,h⟩
    exact ⟨k,l,s,v,total,ok⟩

#print axioms guard_iff
#print axioms verify_iff
#print axioms sound
#print axioms grids
#print axioms size
#print axioms verify_count
end PalletLoading.Support.Sampling.Profile.Packet
