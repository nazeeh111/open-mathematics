import FlatClip

/-! We index a cut by the column to its right. At a straight step
the cut moves on every strict ancestor and, for a positive step,
on the step itself. -/
namespace Morgan.Bank.Road
open Sweep DiskWords

def crossing (r : Road) (i k : Nat) : Int :=
  if i < k then total (r.signal i) k - total (r.signal i) r.len
  else total (r.signal i) k

def wind (r : Road) (k i : Nat) := r.paint i * r.crossing i k

def lid (r : Road) (k : Nat) : Int := if r.dir k then 1 else 0

def traceAt (r : Road) (k i : Nat) :=
  total (r.around k) (i+1) + if k≤i then r.lid k else 0

def indexAt (r : Road) (k : Nat) :=
  r.base k - r.level k + 2*(total (r.around k) k + r.lid k)

variable {r : Road} {i j k : Nat}

theorem shadow_tail (r : Road) (k i : Nat) :
    total (r.around k) (k+i) = total (r.around k) k +
      total ((r.rest k).around 0) i := by
  induction i with
  | zero => simp [total]
  | succ i ih =>
    rw [← Nat.add_assoc,total_step,ih,total_step _ i,Int.add_assoc]
    simp [around,rest,lo,hi]

theorem Good.forward_wind (g : r.Good) (a : r.Active) (l : i<r.len)
    (p : r.straight i) (u : k≤i) :
    2*(r.wind k i + r.traceAt k i) = r.indexAt k := by
  have w := Nat.add_sub_of_le u
  have y : (r.rest k).straight (i-k) := by
    change r.dir (k+(i-k))=r.dir (k+(i-k+1))
    rwa [← Nat.add_assoc,w]
  have e := (g.rest (show k≤r.len by omega)).measured (by change i-k<r.len-k; omega) y
  have b : (r.rest k).base (i-k)=r.base i := by change r.base (k+(i-k))=_;rw [w]
  have h : (r.rest k).paint (i-k)=r.paint i := by
    change r.paint (k+(i-k))=_
    rw [w]
  have z := r.rest_level k (i-k)
  rw [w] at z
  have t : (r.rest k).level (i-k) = r.base k + (r.level i - r.level k) := by
    change r.base (k+0) + _ = _
    rw [Nat.add_zero,z];omega
  rw [t,b,h] at e
  have f := r.total_rest k (i-k) (i-k)
  rw [w] at f
  have x := r.shadow_tail k (i-k+1)
  rw [← Nat.add_assoc,w] at x
  have m := (a i l p).1
  rw [f,Int.mul_add] at m
  unfold shadow at e
  rw [wind,crossing,if_neg (Nat.not_lt_of_le u),traceAt,if_pos u,indexAt,x]
  omega

theorem Good.level_back (g : r.Good) (u : k≤r.len) :
    r.rev.level (r.len-k) + r.level k = r.grade := by
  have w := g.back (show 0+(r.len-k)≤r.len by omega) 0
  unfold level grade Road.rev
  rw [w,turn_rev,Nat.zero_add,Nat.sub_sub_self u,splice u,turn_app,word,word,front_letters,rest_letters,Nat.add_zero]
  change r.base r.len + turn (r.letters k (r.len-k)) +
    (r.base 0 + _) = r.base 0 + (turn (r.letters 0 k) + turn (r.letters k (r.len-k))) + r.base r.len
  omega

end Morgan.Bank.Road
