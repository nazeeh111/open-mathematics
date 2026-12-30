import Direct

/-! A concrete check of both boundary pairings of the 34-cell disk.
    The data are taken from the spatial seed replay in edges.py. -/
namespace Nets.Rim
namespace Small

def take (l : List Nat) (i : Nat) : Nat := l[i]?.getD 0

def ts : List Int :=
  [1,-1,0,0,1,1,0,-1,1,-1,0,1,0,-1,-1,1,0,1,0,-1,1,-1,1,1,-1,0,1,1,0,-1,0,-1,1,1,0,-1,0,1,-1,1,0,-1,0,1]

def w (s : Int) := ts[(s%44).toNat]?.getD 0

def one : Glue where
  mate := take [43,42,13,12,11,10,9,8,7,6,5,4,3,2,41,40,39,38,37,36,35,24,23,22,21,34,33,32,31,30,29,28,27,26,25,20,19,18,17,16,15,14,1,0]
  last := take [0,43,42,13,12,11,10,9,8,9,10,11,12,13,42,41,40,39,38,37,36,35,24,23,24,35,34,33,32,31,30,31,32,33,34,35,36,37,38,39,40,41,42,43]

def two : Glue where
  mate := take [43,42,41,40,39,38,37,36,35,34,33,32,31,30,29,28,27,26,25,20,19,24,23,22,21,18,17,16,15,14,13,12,11,10,9,8,7,6,5,4,3,2,1,0]
  last := take [0,43,42,41,40,39,38,37,36,35,34,33,32,31,30,29,28,27,26,25,20,25,24,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43]

def test (g : Glue) (i : Nat) :=
   g.mate i<44 ∧ g.mate (g.mate i)=i ∧ g.mate i≠i ∧ g.last i<44 ∧
   i≤g.last i ∧ g.last (g.last i)=g.last i ∧
   (i+1<44 → g.last (i+1)=g.last (g.mate i)) ∧
   (-1 ≤ w (1+i) ∧ w (1+i) ≤ 1) ∧
   (g.last i=i → prefixSum w 1 g i 44=3 ∨ prefixSum w 1 g i 44=4)

instance (g : Glue) (i : Nat) : Decidable (test g i) := by
  unfold test
  infer_instance

def passes (g : Glue) :=
  (∀ i : Fin 44, test g i.val) ∧ g.last 0=0 ∧ g.mate 0=43 ∧
  tally 44 (fun i => 4*tip g i - prefixSum w 1 g i 44)=8

instance (g : Glue) : Decidable (passes g) := by
  unfold passes
  infer_instance

theorem sound (g : Glue) (h : passes g) : Valid w 1 44 g := by
  obtain ⟨all,r,m,d⟩ := h
  have ok : ∀ i, i<44 → test g i := fun i l => all ⟨i,l⟩
  refine ⟨by decide,fun i l => (ok i l).1,fun i l => (ok i l).2.1,
    fun i l => (ok i l).2.2.1,fun i l => (ok i l).2.2.2.1,
    fun i l => (ok i l).2.2.2.2.1,fun i l => (ok i l).2.2.2.2.2.1,
    fun i l => (ok i (by omega)).2.2.2.2.2.2.1 l,r,by omega,
    fun i l => (ok i l).2.2.2.2.2.2.2.1,
    fun i l => (ok i l).2.2.2.2.2.2.2.2,d⟩

set_option maxRecDepth 8000
set_option maxHeartbeats 3000000

theorem firstPattern : Valid w 1 44 one := sound one (by decide +kernel)
theorem secondPattern : Valid w 1 44 two := sound two (by decide +kernel)

example : one.mate 2 ≠ two.mate 2 := by decide
example : ¬ passes {one with mate := fun i => if i=2 then 41 else one.mate i} := by
  decide +kernel

#print axioms firstPattern
#print axioms secondPattern
end Small
end Nets.Rim
