import Generic.PairedFrame
import Generic.RootPath

/-!
# Exact local certificates at 11

Each data set includes integer directions, an approximate positive solution
and a scaled approximate right inverse. All bounds are kernel checked.
-/

namespace AJT.Weights.Path.At11
open Finset

set_option maxHeartbeats 2000000
set_option maxRecDepth 12000

instance : Fact (Nat.Prime 11) := ⟨by decide⟩

def den : ℤ := 10000000000000000000000000000000000000000000000000000000
def left : ℤ := 16825070656623623377236232978387354350265849968410757972
def center (k : ℕ) : ℤ :=
  ([20000000000000000000000000000000000000000000000000000000,
      16825070656623623377236232978387354350265849968410757972,
      8308300260037728510585482984592464070480098209290736245,
      -2846296765465702808875853372327393375821027222519686575,
      -13097214678905701281138501449325871063675823986738568560,
      -19189859472289947797807361141326553981249096968443239107] : List ℤ).getD k 0
def error (k : ℕ) : ℤ :=
  ([0, 1, 5, 14, 36, 89] : List ℤ).getD k 0

theorem bounds : (allF fun k : Fin 4 =>
    decide (stepBound left den center error k.val)) = true := by decide +kernel

theorem leftSign : den*num left den 5 < num left den 6 := by decide +kernel
theorem rightSign : num (left+1) den 6 < den*num (left+1) den 5 := by decide +kernel

def base1 : Fin 5 → Fin 3 → ℤ :=
  fun a j =>
    (([[0, 0, 0], [-2, -1, -1], [100, 0, 0], [0, 100, 0], [0, 0, 7]] : List (List ℤ)).getD a.val []).getD j.val 0

def trial1 : Witness 5 4 where
  w := fun a => ([44746316440784852147277314712, 1000000000000000000000000000000,
      18379718944579895595614722283, 12036156237755650606683214514, 461243916445652129699226608438] : List ℤ).getD a.val 0
  N := fun a j =>
    (([[1188702288874280818002870964331, 0, 0, 0, 0], [1580620456725880861871876795, 0,
      9343386532418170541547382430, 0, 0], [9525884500196728254119261948, 0, 0,
      12237233924307710320324494365, 0], [534861076674344467686061128784, 0, 0, 0,
      468949520944551300537416470159]] : List (List ℤ)).getD a.val []).getD j.val 0

theorem checked1 : Paired.check den center error 1 base1 trial1 = true := by
  decide +kernel

def base2 : Fin 5 → Fin 3 → ℤ :=
  fun a j =>
    (([[-2, -1, -1], [0, 100, 0], [0, 0, -7], [-100, 0, 0], [0, 0, 0]] : List (List ℤ)).getD a.val []).getD j.val 0

def trial2 : Witness 5 4 where
  w := fun a => ([1000000000000000000000000000000, 12036156237755650606683214514,
      461243916445652129699226608438, 18379718944579895595614722283, 44746316440784852147277314712] : List ℤ).getD a.val 0
  N := fun a j =>
    (([[0, 0, 0, 0, 1188702288874280818002870964331], [0, 0, 0, 9343386532418170541547382430,
      1580620456725880861871876795], [0, 12237233924307710320324494365, 0, 0,
      9525884500196728254119261948], [0, 0, 468949520944551300537416470159, 0,
      534861076674344467686061128784]] : List (List ℤ)).getD a.val []).getD j.val 0

theorem checked2 : Paired.check den center error 2 base2 trial2 = true := by
  decide +kernel

def base3 : Fin 5 → Fin 3 → ℤ :=
  fun a j =>
    (([[100, 0, 0], [0, 0, -7], [2, 1, 1], [0, 0, 0], [0, 100, 0]] : List (List ℤ)).getD a.val []).getD j.val 0

def trial3 : Witness 5 4 where
  w := fun a => ([18379718944579895595614722283, 461243916445652129699226608438,
      1000000000000000000000000000000, 44746316440784852147277314712, 12036156237755650606683214514] : List ℤ).getD a.val 0
  N := fun a j =>
    (([[0, 0, 0, 1188702288874280818002870964331, 0], [9343386532418170541547382430, 0, 0,
      1580620456725880861871876795, 0], [0, 0, 0, 9525884500196728254119261948,
      12237233924307710320324494365], [0, 468949520944551300537416470159, 0,
      534861076674344467686061128784, 0]] : List (List ℤ)).getD a.val []).getD j.val 0

theorem checked3 : Paired.check den center error 3 base3 trial3 = true := by
  decide +kernel

def base4 : Fin 5 → Fin 3 → ℤ :=
  fun a j =>
    (([[0, 100, 0], [-100, 0, 0], [0, 0, 0], [0, 0, 7], [2, 1, 1]] : List (List ℤ)).getD a.val []).getD j.val 0

def trial4 : Witness 5 4 where
  w := fun a => ([12036156237755650606683214514, 18379718944579895595614722283, 44746316440784852147277314712,
      461243916445652129699226608438, 1000000000000000000000000000000] : List ℤ).getD a.val 0
  N := fun a j =>
    (([[0, 0, 1188702288874280818002870964331, 0, 0], [0, 9343386532418170541547382430,
      1580620456725880861871876795, 0, 0], [12237233924307710320324494365, 0,
      9525884500196728254119261948, 0, 0], [0, 0, 534861076674344467686061128784,
      468949520944551300537416470159, 0]] : List (List ℤ)).getD a.val []).getD j.val 0

theorem checked4 : Paired.check den center error 4 base4 trial4 = true := by
  decide +kernel

def base5 : Fin 5 → Fin 3 → ℤ :=
  fun a j =>
    (([[0, 0, 7], [0, 0, 0], [0, 100, 0], [2, 1, 1], [100, 0, 0]] : List (List ℤ)).getD a.val []).getD j.val 0

def trial5 : Witness 5 4 where
  w := fun a => ([461243916445652129699226608438, 44746316440784852147277314712, 12036156237755650606683214514,
      1000000000000000000000000000000, 18379718944579895595614722283] : List ℤ).getD a.val 0
  N := fun a j =>
    (([[0, 1188702288874280818002870964331, 0, 0, 0], [0, 1580620456725880861871876795, 0, 0,
      9343386532418170541547382430], [0, 9525884500196728254119261948,
      12237233924307710320324494365, 0, 0], [468949520944551300537416470159,
      534861076674344467686061128784, 0, 0, 0]] : List (List ℤ)).getD a.val []).getD j.val 0

theorem checked5 : Paired.check den center error 5 base5 trial5 = true := by
  decide +kernel

def bases (i : Fin 5) : Fin 5 → Fin 3 → ℤ :=
  [base1, base2, base3, base4, base5].getD i.val base1

def trials (i : Fin 5) : Witness 5 4 :=
  [trial1, trial2, trial3, trial4, trial5].getD i.val trial1

theorem checked (j : Fin 5) :
    Paired.check den center error (↑(j.val+1)) (bases j) (trials j) = true := by
  fin_cases j
  · exact checked1
  · exact checked2
  · exact checked3
  · exact checked4
  · exact checked5

theorem frame : Nonempty (Frame (ZMod 11) (Fin (1024+5) × Paired.Slot) (Paired.Space × Fin 1024)) := by
  obtain ⟨z,ne,eq,good⟩ := from_table (a:=left) (q:=den) (h:=5)
    (c:=center) (e:=error) (by decide) (by decide) (by decide)
    leftSign rightSign (by decide) (by decide) (by decide) (by decide) bounds
  exact Paired.system (q:=den) (by decide) z ne eq center error good bases trials checked

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem affine (M : Matrix ι ι (ZMod 11)) (inv : IsUnit M) (a b : ι → ZMod 11) :
    ∃ x : ι → ZMod 11, (∀ i, x i ≠ a i) ∧ (∀ i, M.mulVec x i ≠ b i) := by
  obtain ⟨f⟩ := frame
  exact f.matrix (by
    simp only [Paired.Slot, Paired.Space, Fintype.card_sum, Fintype.card_unit,
      ZMod.card, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    decide) M inv a b

#print axioms checked
#print axioms frame
#print axioms affine
end AJT.Weights.Path.At11
