import PartitionBound
import SupportPeak

/-! An executable reader for the positive two-price case.
The inputs are the original dimensions. The proof checks wall compaction
and the two price inequalities with the Euclidean maximum from SupportPeak. -/

namespace PalletLoading.Partition
open AxisChange Support

variable {W H a b n : ℕ}

private theorem fits (ha : 0<a) (hb : 0<b) (W i j : ℕ) :
    i*a+j*b ≤ W ↔ i*a+j*b ≤ wall W a b a b :=
  ⟨(wall_le_iff ha hb).mp le_rfl i j,
    fun f => f.trans ((wall_le_iff ha hb).mpr (fun _ _ h => h))⟩

theorem compact (ha : 0<a) (hb : 0<b) :
    RealPacks W H a b n ↔ RealPacks (wall W a b a b) (wall H a b a b) a b n :=
  equivalent ha hb ha hb (fits ha hb W) (fits ha hb H)

/-- Labels follow equation (8) with X,Y horizontal multiplicities,
Z,T vertical multiplicities and d=X+Y, e=Z+T. -/
structure Plan where
  q : ℕ
  p : ℕ
  r : ℕ
  s : ℕ
  X : ℕ
  Y : ℕ
  Z : ℕ
  T : ℕ

def Plan.total (f : Plan) :=
  f.p*f.s*(f.X+f.Y)*f.Z+f.q*f.r*(f.Z+f.T)*f.Y

def check (W H a b : ℕ) (f : Plan) : Bool :=
  decide (0<a ∧ 0<b ∧ 0<f.X ∧ 0<f.Y ∧ (f.X+f.Y)*f.Z=(f.Z+f.T)*f.X ∧
    f.q*b<f.p*a ∧ f.s*b<f.r*a ∧
    wall W a b a b=f.X*(f.p*a)+f.Y*(f.q*b) ∧
    wall H a b a b=f.Z*(f.s*b)+f.T*(f.r*a) ∧
    wall W a b f.q f.p≤f.p*f.q*(f.X+f.Y) ∧
    wall H a b f.s f.r≤f.r*f.s*(f.Z+f.T))

theorem check_sound {f : Plan} (hc : check W H a b f = true) (n : ℕ) :
    RealPacks W H a b n ↔ n≤f.total := by
  simp only [check,decide_eq_true_eq] at hc
  obtain ⟨ha,hb,hx,hy,bal,w,s,m,h,r,c⟩ := hc
  rw [compact ha hb]
  exact exact_count ha hb hx hy bal w s m h
    (fun i j g => (wall_le_iff ha hb).mp r i j ((fits ha hb W i j).mpr g))
    (fun i j g => (wall_le_iff ha hb).mp c i j ((fits ha hb H i j).mpr g)) n

private theorem turn (h : RealPacks W H a b n) : RealPacks W H b a n := by
  obtain ⟨w,z,shape,fit⟩ := h
  exact ⟨w,z,fun i => (shape i).symm,fit⟩

/-- A successful plan settles all requests for the same input dimensions.
Failure to certify the plan has no implication for feasibility. -/
def readPlan (W H a b n : ℕ) (f : Plan) : Option Bool :=
  if check W H a b f || check W H b a f then some (decide (n≤f.total)) else none

theorem readPlan_sound {f : Plan} {v : Bool} (yes : readPlan W H a b n f = some v) :
    RealPacks W H a b n ↔ v=true := by
  unfold readPlan at yes
  split at yes
  · rename_i pass
    have e := Option.some.inj yes
    rw [← e,decide_eq_true_eq]
    rcases Bool.or_eq_true_iff.mp pass with h|h
    · exact check_sound h n
    · exact Iff.trans ⟨turn,turn⟩ (check_sound h n)
  · contradiction

private def sample : Plan := ⟨1,2,3,2,1,2,1,2⟩

theorem sample_checked : readPlan 64 116 13 19 30 sample = some true ∧
    readPlan 714 1286 209 143 31 sample = some false ∧
    readPlan 64 115 13 19 30 sample = none := by
  decide

/-- Exercise the binary reader without generating any coordinates. -/
def large (h : ℕ) : Option Bool :=
  readPlan (6*h^2+3*h+1) (12*h^2+3*h-1) (4*h+1) (6*h+1) (3*h^2+h)
    ⟨1,2,3,2,1,h-1,1,h-1⟩

#eval large (2^4096)

#print axioms compact
#print axioms check_sound
#print axioms readPlan_sound
#print axioms sample_checked

end PalletLoading.Partition
