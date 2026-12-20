import BoundaryParser
import HeightLanguage
import TunnelDiagram

/-! The two sides of the outstanding equivalence, on precisely the
same physical inputs. Invalid lengths cannot separate the predicates. -/
namespace Morgan.Boundary
open Indexed Uniform ThreeRows ThreeRows.Bounded ThreeRows.Bounded.Bits
open ThreeRows.Bounded.Tableau ThreeRows.Rectangles

def marked (w : Word) := language (system parser) w

theorem clock : Deterministic marked := polynomial

theorem unfold_port (g : System) (w : Word) (p : Fin (g.size w)) :
    Derives (rules g w) p ↔ ∃ a, a < g.choices w ∧ g.enable w p.val a = true ∧
      ∀ j : Fin (g.size w), g.uses w p.val a j.val = true → Derives (rules g w) j := by
  constructor
  · rintro ⟨mem,ok,h⟩
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp mem
    refine ⟨a,List.mem_range.mp ha,ok,fun j hj => h j ?_⟩
    exact List.mem_filter.mpr ⟨List.mem_ofFn.mpr ⟨j,rfl⟩,hj⟩
  · rintro ⟨a,ha,ok,h⟩
    refine .node (List.mem_map.mpr ⟨a,List.mem_range.mpr ha,rfl⟩) ok (fun j m => ?_)
    exact h j (List.mem_filter.mp m).2

theorem form (w : Word) (h : marked w) :
    let n := (w.size+2)/3
    0 < n ∧ w.size = 3*n-2 := by
  obtain ⟨a,_,ok,_⟩ := (unfold_port (system parser) w ⟨0,(system parser).pos w⟩).mp h
  change (parser.check.eval w 0 a 0 == 1) = true at ok
  have root : parser.check.eval w 0 a 0 = initialMove.ok.eval w 0 a 0 := by
    rfl
  rw [root,beq_iff_eq] at ok
  change ((shape * E.lt E.alt period * E.eq (corner E.alt) 3 * rightward E.alt) : E).eval w 0 a 0 = 1 at ok
  have l (x y : E) : (x*y).eval w 0 a 0 = x.eval w 0 a 0 * y.eval w 0 a 0 := by rfl
  have good (x y : Nat) (e : x*y = 1) : x = 1 := by
    cases y with
    | zero => simp at e
    | succ j =>
      rw [Nat.mul_succ] at e
      by_cases hx : x = 0
      · simp [hx] at e
      · omega
  rw [l,l,l] at ok
  have sh := good _ _ (good _ _ (good _ _ ok))
  have eq : shape.eval w 0 a 0 =
      (if 0 < (w.size+2)/3 then 1 else 0) *
      (if w.size = 3*((w.size+2)/3)-2 then 1 else 0) := by rfl
  rw [eq] at sh
  dsimp
  split at sh <;> split at sh <;> omega

def separates (w : Word) :=
  let n := (w.size+2)/3
  ∃ t, Tunnels.Diagram (sheetAt 2 n (labels w)) t

theorem physical (w : Word) :
    atHeight 2 w ↔ (0 < (w.size+2)/3 ∧ w.size = 3*((w.size+2)/3)-2) ∧ separates w := by
  rw [at_two]
  dsimp only [separates]
  rw [Tunnels.equivalence (m := sheetAt 2 _ _) rfl, and_assoc]

theorem exact_target :
    (marked = atHeight 2) ↔
      ∀ w : Word, 0 < (w.size+2)/3 → w.size = 3*((w.size+2)/3)-2 →
        (marked w ↔ separates w) := by
  constructor
  · intro e w pos len
    rw [e,physical]
    exact and_iff_right ⟨pos,len⟩
  · intro h
    funext w
    apply propext
    rw [physical]
    constructor
    · intro yes
      have q := form w yes
      exact ⟨q,(h w q.1 q.2).mp yes⟩
    · rintro ⟨⟨pos,len⟩,s⟩
      exact (h w pos len).mpr s

#print axioms exact_target
end Morgan.Boundary
