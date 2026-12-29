import RAMReader

/-! Guard arithmetic is charged even if the code is rejected before
a board is constructed. A passed guard allows board initialization
by two ranges and their Cartesian product. -/

namespace PalletLoading.Waste.RAM.Scan
open Word Finset

variable {Q : Board} {i K : ℕ} {w : List Letter} {r : Outcome}

def header (t K s : ℕ) (Q : Board) := Trace.row t
  [s,Q.W,Q.H,Q.a,Q.b,Q.n,K,Q.W*Q.H,Q.a*Q.b,Q.n*(Q.a*Q.b),Q.n*(Q.a*Q.b)+K,
    Q.n+K,Q.W+Q.H,Q.W+Q.H+Q.W*Q.H]

def geometry (K : ℕ) (w : List Letter) (Q : Board) : Bool × Trace :=
  if 0<Q.a ∧ 0<Q.b ∧ Q.W*Q.H=Q.n*(Q.a*Q.b)+K ∧ w.length=Q.n+K then
    let S := range Q.W ×ˢ range Q.H
    let e := read Q.a Q.b w S Q.n
    (e.1,(header (24+8*(Q.W+Q.H+S.card)) K w.length Q).join e.2)
  else (false,header 24 K w.length Q)

theorem geometry_eq (K : ℕ) (w : List Letter) (Q : Board) :
    (geometry K w Q).1=(Quick.geometry K w Q).1 ∧
    (geometry K w Q).2.steps=24+8*(Quick.geometry K w Q).2 := by
  rw [geometry,Quick.geometry]
  split
  · let S := range Q.W ×ˢ range Q.H
    obtain ⟨ok,visits⟩ := read_eq Q.a Q.b w S Q.n
    refine ⟨ok,?_⟩
    change 24+8*(Q.W+Q.H+S.card)+(read Q.a Q.b w S Q.n).2.steps =
      24+8*(Q.W+Q.H+S.card+(Quick.meter Q.a Q.b w S Q.n).2)
    rw [visits]
    ring
  · exact ⟨rfl,rfl⟩

theorem geometry_peak (pos : 0<i) (bound : Fits i (mag Q)) (hk : Fits i K)
    (hw : Fits i w.length) : Fits (8*(i+1)) (geometry K w Q).2.peak := by
  rw [board_mag] at bound
  have x : Fits i Q.W := bound.down (by omega)
  have y : Fits i Q.H := bound.down (by omega)
  have a : Fits i Q.a := bound.down (by omega)
  have b : Fits i Q.b := bound.down (by omega)
  have n : Fits i Q.n := bound.down (by omega)
  have start (t : ℕ) : Fits (8*(i+1)) (header t K w.length Q).peak := by
    refine Trace.row_bound ?_
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
    have p := n.times (a.times b)
    exact ⟨hw.up (by omega),x.up (by omega),y.up (by omega),a.up (by omega),
      b.up (by omega),n.up (by omega),hk.up (by omega),(x.times y).up (by omega),
      (a.times b).up (by omega),p.up (by omega),(p.plus hk).up (by omega),
      (n.plus hk).up (by omega),(x.plus y).up (by omega),
      ((x.plus y).plus (x.times y)).up (by omega)⟩
  rw [geometry]
  split
  · exact Trace.join_bound (start _) (read_peak pos x y a b w n (fun _ h => h))
  · exact start _

def light (K s : ℕ) := Trace.row 24 [K,s,1]

def dispatch (K : ℕ) (w : List Letter) : Outcome → Bool × Trace
  | .yes => (decide (w=[]),light K w.length)
  | .no => (false,light K w.length)
  | .search Q => geometry K w Q

theorem dispatch_eq (K : ℕ) (w : List Letter) (r : Outcome) :
    (dispatch K w r).1=(Quick.measured K w r).1 ∧
    (dispatch K w r).2.steps=24+8*(Quick.measured K w r).2 := by
  cases r with
  | yes => exact ⟨rfl,rfl⟩
  | no => exact ⟨rfl,rfl⟩
  | search P => exact geometry_eq _ _ _

theorem light_peak {s : ℕ} (pos : 0<i) (hk : Fits i K) (hs : Fits i s) :
    Fits (8*(i+1)) (light K s).peak := by
  refine Trace.row_bound ?_
  simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨hk.up (by omega),hs.up (by omega),one_fit (by omega)⟩

theorem dispatch_peak (pos : 0<i) (bound : Fits i (mag r)) (hk : Fits i K)
    (hw : Fits i w.length) : Fits (8*(i+1)) (dispatch K w r).2.peak := by
  cases r with
  | yes => exact light_peak pos hk hw
  | no => exact light_peak pos hk hw
  | search P => exact geometry_peak pos (Q:=P) bound hk hw

#print axioms geometry_eq
#print axioms geometry_peak
#print axioms dispatch_eq
#print axioms dispatch_peak
end PalletLoading.Waste.RAM.Scan
