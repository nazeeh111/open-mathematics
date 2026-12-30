import KernelSize
import KernelReader

/-! Reduce the remaining wall problem. An arithmetic answer may be
represented by one of two constant instances. All other outputs retain
the input waste and have quartic numerical bounds. -/

namespace PalletLoading.Waste
open Lines Grids

variable {P : Board} {K : ℕ} {p : Plan}

inductive Outcome where
  | yes
  | no
  | search (P : Board)
  deriving Repr, DecidableEq

def Outcome.Fits : Outcome → Prop
  | .yes => True
  | .no => False
  | .search P => P.Fits

def Outcome.board : Outcome → Board
  | .yes => ⟨1,1,1,1,1⟩
  | .no => ⟨1,1,1,1,2⟩
  | .search P => P

def Board.Small (P : Board) (K : ℕ) :=
  P.W≤budget K ∧ P.H≤budget K ∧ P.n≤budget K ∧ P.b≤6*K

def Outcome.Valid (K : ℕ) : Outcome → Prop
  | .search P => P.Ok K ∧ P.Small K
  | _ => True

theorem Outcome.original (r : Outcome) : r.Fits ↔ r.board.Fits := by
  cases r with
  | yes =>
    have g : Cert 1 1 1 1 1 (1*(1*1)) :=
      one ⟨0,0,1,1⟩ (Or.inl ⟨dvd_rfl,dvd_rfl⟩) ⟨le_rfl,le_rfl⟩
    exact iff_of_true trivial (g.sound (by decide) (by decide))
  | no =>
    refine iff_of_false (fun h => h) ?_
    intro h
    have g := Regions.upper (show RealPacks 1 1 1 1 2 from h) (by decide)
    omega
  | search P => exact Iff.rfl

theorem Outcome.bounds {r : Outcome} (hk : 0<K) (ok : Valid K r) :
    0<r.board.W ∧ 0<r.board.H ∧ 0<r.board.a ∧ r.board.a≤r.board.b ∧
      0<r.board.n ∧ r.board.Small K := by
  have ct : 2≤budget K := by
    have h : 0<(6*K)^4 := Nat.pow_pos (by omega)
    unfold budget
    omega
  cases r with
  | yes => simp only [board,Board.Small]; omega
  | no => simp only [board,Board.Small]; omega
  | search P =>
    obtain ⟨⟨x,y,ha,ab,_,n,_⟩,small⟩ := ok
    exact ⟨x,y,ha,ab,n,small⟩

instance (P : Board) : Decidable P.Long := by
  unfold Board.Long
  dsimp only
  infer_instance

def Board.sort (P : Board) : Board :=
  ⟨max P.W P.H,min P.W P.H,P.a,P.b,P.n⟩

theorem Board.sorted (h : P.Ok K) :
    P.sort.Ok K ∧ P.sort.H≤P.sort.W ∧ (P.Fits ↔ P.sort.Fits) := by
  obtain ⟨wp,hp,ha,ab,cop,hn,area⟩ := h
  refine ⟨⟨by unfold sort; dsimp; omega,by unfold sort; dsimp; omega,ha,ab,cop,hn,?_⟩,
    by unfold sort; dsimp; omega,?_⟩
  · change max P.W P.H * min P.W P.H = _
    rcases le_total P.W P.H with low|high
    · rw [max_eq_right low,min_eq_left low,mul_comm]
      exact area
    · rw [max_eq_left high,min_eq_right high]
      exact area
  · have e := Fronts.sorted_iff (W:=P.W) (H:=P.H) (a:=P.a) (b:=P.b) (n:=P.n)
    rw [min_eq_left ab,max_eq_right ab] at e
    exact e

def Board.cut (P : Board) (K : ℕ) : Outcome :=
  if P.Easy K then .yes
  else if P.Long then .no
  else if 3*(P.a*P.b)≤P.H then .search P
  else if periods P.W P.H P.a P.b K=0 ∨ filling P.a P.b P.H=true then
    .search ⟨reducedWidth P.W P.H P.a P.b K,P.H,P.a,P.b,
      reducedCount P.W P.H P.a P.b P.n K⟩
  else .no

theorem Board.cut_spec (hk : 0<K) (ok : P.Ok K) (order : P.H≤P.W) (size : P.b≤6*K) :
    Outcome.Valid K (P.cut K) ∧ (P.Fits ↔ (P.cut K).Fits) := by
  unfold cut
  split
  · rename_i easy
    exact ⟨trivial,iff_of_true (easy_fits ok easy) trivial⟩
  rename_i hard
  have facts := ok
  obtain ⟨wp,hp,ha,ab,cop,hn,area⟩ := facts
  have hb := ha.trans_le ab
  split
  · rename_i long
    refine ⟨trivial,iff_of_false ?_ (fun h => h)⟩
    intro h
    exact hard (Or.inr ⟨long,bar_lower h area (Or.inl rfl) ha,bar_lower h area (Or.inr rfl) hb⟩)
  rename_i short
  split
  · rename_i tall
    obtain ⟨x,y,t⟩ := dense_count ha ab size tall order short area
    exact ⟨⟨ok,x,y,t,size⟩,Iff.rfl⟩
  rename_i narrow
  obtain ⟨rp,tp,new,same⟩ := reduce_width ha ab cop hp wp hn area
  have small := short_count hk ha ab size (lt_of_not_ge narrow) new
  split
  · rename_i fill
    refine ⟨⟨⟨rp,hp,ha,ab,cop,tp,new⟩,small.1,small.2.1,small.2.2,size⟩,?_⟩
    exact same.trans (and_iff_right fill)
  · rename_i fail
    exact ⟨trivial,iff_of_false (fun h => fail (same.mp h).1) (fun h => h)⟩

def Plan.outcome (p : Plan) (P : Board) (K : ℕ) := (p.result P K).sort.cut K

theorem Plan.outcome_spec (hk : 0<K) (h : P.Ok K) (valid : p.Valid P K) :
    Outcome.Valid K (p.outcome P K) ∧ (P.Fits ↔ (p.outcome P K).Fits) := by
  obtain ⟨ok,size,_,_,eq⟩ := p.spec hk h valid
  obtain ⟨sorted,order,flip⟩ := Board.sorted ok
  obtain ⟨small,answer⟩ := Board.cut_spec hk sorted order size
  exact ⟨small,eq.trans (flip.trans answer)⟩

def Outcome.read (K : ℕ) (word : List Word.Letter) : Outcome → Bool
  | .yes => decide (word=[])
  | .no => false
  | .search Q => Word.check Q.W Q.H Q.a Q.b Q.n K word

theorem Outcome.sound {r : Outcome} {w : List Word.Letter} (yes : read K w r=true) :
    r.Fits := by
  cases r with
  | yes => trivial
  | no => contradiction
  | search Q => exact Word.sound yes

theorem Outcome.complete {r : Outcome} (ok : Valid K r) (h : r.Fits) :
    ∃ w : List Word.Letter, w.length≤budget K+K ∧ read K w r=true := by
  cases r with
  | yes => exact ⟨[],Nat.zero_le _,rfl⟩
  | no => exact h.elim
  | search Q =>
    obtain ⟨⟨_,_,ha,ab,_,_,area⟩,_,_,count,_⟩ := ok
    obtain ⟨w,e,yes⟩ := Word.complete ha (ha.trans_le ab) area h
    exact ⟨w,by omega,yes⟩

#print axioms Outcome.original
#print axioms Outcome.bounds
#print axioms Board.cut_spec
#print axioms Plan.outcome_spec
#print axioms Outcome.sound
#print axioms Outcome.complete
end PalletLoading.Waste
