import Cycles

/-! The signed graph on two 5-cycles with two parallel edges in each column. -/
namespace Removal.Pairs
open Quartic

abbrev V := Bool × Fin 5
abbrev E := Fin 4 × Fin 5
abbrev Vector := Chain E

def slot (v : V) : Fin 4 → E
  | 0 => if v.1 then (1, v.2 + 3) else (0, v.2 + 4)
  | 1 => if v.1 then (1, v.2) else (0, v.2)
  | 2 => (2, v.2)
  | 3 => (3, v.2)

def G : System V E where
  slot := slot
  edges := (List.finRange 4).flatMap (fun i => (List.finRange 5).map (Prod.mk i))
  covers := by
    rintro ⟨i,j⟩
    simp only [List.mem_flatMap, List.mem_map]
    exact ⟨i, by simp, j, by simp, rfl⟩

def h (x : Vector) :=
  x (0,0) ^^ x (3,0) ^^ x (3,1) ^^ x (3,2) ^^ x (3,3) ^^ x (3,4)

theorem evenTotal : h total = false := by decide

def ends (e : E) : V × V :=
  match e.1 with
  | 0 => ((false,e.2),(false,e.2+1))
  | 1 => ((true,e.2),(true,e.2+2))
  | _ => ((false,e.2),(true,e.2))

set_option maxRecDepth 4000
set_option maxHeartbeats 2000000

theorem graph : G.Graph := by
  have inc : ∀ v e, G.Meets v e ↔ v = (ends e).1 ∨ v = (ends e).2 := by
    simp only [System.Meets, Prod.forall]
    decide
  have ne : ∀ e, (ends e).1 ≠ (ends e).2 := by simp only [Prod.forall]; decide
  refine ⟨by simp only [Prod.forall]; decide,?_,?_⟩
  · intro v i
    let e := G.slot v i
    have hv := (inc v e).mp ⟨i,rfl⟩
    rcases hv with a|a
    · refine ⟨(ends e).2, fun b => ne e (a.symm.trans b.symm), ?_⟩
      intro u
      exact (inc u e).trans (by rw [a])
    · refine ⟨(ends e).1, fun b => ne e (b.trans a), ?_⟩
      intro u
      exact (inc u e).trans (by rw [a,or_comm])
  · intro e
    exact ⟨(ends e).1,(inc _ e).mpr (.inl rfl)⟩

def doubleEdge (i : Fin 5) : Vector :=
  fun e => decide (e = (2,i) ∨ e = (3,i))

theorem doubleWeight : ∀ i, h (doubleEdge i) = true := by decide

def two (a b : Bool) := a.toNat + b.toNat
def inner (x : Vector) (i : Fin 5) := two (x (2,i)) (x (3,i))
def outer (x : Vector) (v : V) := two (x (slot v 0)) (x (slot v 1))

theorem degree (x : Vector) (v : V) : G.degree x v = outer x v + inner x v.2 := by
  have step : ∀ a b c d : Bool, ([a,b,c,d].filter id).length = two a b + two c d := by decide
  exact step (x (slot v 0)) (x (slot v 1)) (x (2,v.2)) (x (3,v.2))

theorem noDouble {x : Vector} (cyc : G.Cycle x) (balance : h x = false)
    (i : Fin 5) : inner x i ≤ 1 := by
  apply Classical.byContradiction
  intro bad
  have both : x (2,i) = true ∧ x (3,i) = true := by
    unfold inner two at bad
    revert bad
    cases x (2,i) <;> cases x (3,i) <;> decide
  have sub : Within (doubleEdge i) x := by
    simp only [Within,doubleEdge,decide_eq_true_eq]
    rintro e (rfl|rfl)
    · exact both.1
    · exact both.2
  have ne : doubleEdge i ≠ zero := by
    intro eq
    have := congrFun eq (2,i)
    simp [doubleEdge,zero] at this
  have eq := cyc.connected _ sub ne
  have localRule : ∀ i v k j, doubleEdge i (G.slot v k) = true →
       v.2 = i ∧ (j = 0 ∨ j = 1 ∨ doubleEdge i (G.slot v j) = true) := by
    simp only [Prod.forall]
    decide
  have same : doubleEdge i = x := by
    apply eq
    intro v k j g t
    obtain ⟨q,b⟩ := localRule i v k j g
    have d := cyc.simple v
    rw [degree, q] at d
    have low : outer x v = 0 := by omega
    unfold outer two at low
    rcases b with rfl|rfl|r
    · change x (slot v 0) = true at t
      simp [t] at low
    · change x (slot v 1) = true at t
      simp [t] at low
    · exact r
  rw [← same,doubleWeight] at balance
  contradiction

end Removal.Pairs
