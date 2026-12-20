import WeightedPhase

/-!
The proposed schedule of Theorem 15.1, before agreement tests.
An address can have a different law at every phase. Its observation
may be absent. The four explicit menus at the end are the ones
used to extract the submatrix in Proposition 16.1.
-/
namespace C7.FourPhases
open Phases WeightedPhase

structure Address where
  menu : Fin 4 → Law Nat
  observe : Option Nat

def phases : Law (Fin 4) :=
  [(0,331730466397045), (1,178625356372334),
   (2,200669880905659), (3,288974296324962)]

theorem totals : mass phases = 10^15 ∧
    tickets phases 0 = 331730466397045 ∧ tickets phases 1 = 178625356372334 ∧
    tickets phases 2 = 200669880905659 ∧ tickets phases 3 = 288974296324962 := by
  decide +kernel

-- Use the fixed-branch calculation of Phases, with the selected menu
-- in both slots. No extra coin is drawn by arrays.
def choose (b : Fin 4) (a : Address) : Axis := ⟨fun _ => a.menu b, a.observe⟩
def draw (l : List Address) (b : Fin 4) := arrays false (l.map (choose b))
def proposed (l : List Address) (b : Fin 4) :=
  WeightedPhase.probe b (test (l.map (choose b)))

theorem count (l : List Address) (b : Fin 4) :
    sum (mix phases (draw l)) (proposed l b) =
      tickets phases b * (l.map (fun a => sum (a.menu b) (indicator a.observe))).prod := by
  rw [proposed, weight, draw, independent]
  simp only [List.map_map, Function.comp_def, choose]

theorem normalization {l : List Address} {D : Nat}
    (h : ∀ a ∈ l, ∀ b, mass (a.menu b) = D) :
    mass (mix phases (draw l)) = 10^15 * D^l.length := by
  rw [← totals.1]
  apply total
  intro b
  have ok : ∀ a ∈ l.map (choose b), ∀ t, mass (a.menu t) = D := by
    intro a ha t
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ha
    exact h x hx b
  simpa only [draw, List.length_map] using Phases.size ok false

theorem emptyTest (b : Fin 4) :
    sum (mix phases (draw [])) (proposed [] b) = tickets phases b := by
  rw [count]
  simp

theorem noDoubleCount {l r : List Address} {b c : Fin 4} {s : Fin 4 × List Nat}
    (first : proposed l b s ≠ 0) (second : proposed r c s ≠ 0) : b = c :=
  WeightedPhase.unique first second

theorem rounding (b : Fin 4) (rightWeight other : Nat) :
    10^15 * ((tickets phases b * rightWeight / 10^15) * other) ≤
      tickets phases b * rightWeight * other :=
  rounded _ _ _ _

-- All counts for policies 3, 12, 87, 92 have a common factor 10^27.
-- Entries in each of these four lists are in order of the phases.
def choices : List (List (List Nat)) :=
  [
    [[535232996116899,464767003883101], [10^15,0], [0,10^15], [0,10^15]],
    [[0,0,0,0,10^15,0], [0,0,0,0,10^15,0],
     [757987,0,0,151565859358,0,999848433382655],
     [0,0,0,670605549083601,329394450916399,0]],
    [[0,249536079058385,750463920941615,0],
     [567878996462849,0,432121003537151,0], [0,10^15,0,0], [0,10^15,0,0]],
    [[50594093836,999949405906164,0,0,0,0,0], [10^15,0,0,0,0,0,0],
     [0,0,0,0,0,528178089136103,471821910863897],
     [0,0,386148551454962,436197018765730,177653951675202,0,478104106]]
  ]

def leftPairs : List (Nat × Nat) := [(0,4),(1,4),(1,3),(1,5)]
def rightPairs : List (Nat × Nat) := [(0,0),(2,1),(1,3),(1,5)]

def cell (i j : Nat × Nat) :=
  sum phases fun b =>
    (List.zipWith (fun rows k => (rows[b.val]?.getD [])[k]?.getD 0)
      choices [i.1,i.2,j.1,j.2]).prod

def matrix := leftPairs.map fun i => rightPairs.map (cell i)
set_option maxRecDepth 5000
set_option maxHeartbeats 2500000

theorem menuSums :
    choices.map (fun rows => rows.map List.sum) =
      List.replicate 4 (List.replicate 4 (10^15)) := by decide +kernel

theorem floors :
    matrix.map (fun row => row.map fun n => 10^6*n/(10^15)^5) =
      [[101437,133240,0,0], [0,115698,41520,0],
       [0,0,84529,16], [0,0,0,105973]] := by decide +kernel

theorem support :
    matrix.map (fun row => row.map fun n => decide (0 < n)) =
      [[true,true,false,false], [false,true,true,false],
       [false,false,true,true], [false,false,false,true]] := by decide +kernel

#print axioms C7.FourPhases.totals
#print axioms C7.FourPhases.count
#print axioms C7.FourPhases.normalization
#print axioms C7.FourPhases.emptyTest
#print axioms C7.FourPhases.noDoubleCount
#print axioms C7.FourPhases.rounding
#print axioms C7.FourPhases.menuSums
#print axioms C7.FourPhases.floors
#print axioms C7.FourPhases.support
end C7.FourPhases
