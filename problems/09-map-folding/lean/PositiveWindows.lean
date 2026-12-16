import StampTemplates

/-! Constructive order data of the link and comparison blocks. -/

namespace ThreeRows
open Block Stamps

def place (word : List Nat) : Rank := fun i => word.idxOf i

def Exposed (w : List Nat) (es : List Arrow) (page : Nat) (ports : List Nat) : Prop :=
  ∀ x ∈ ports, ∀ e ∈ es, e.page = page →
    place w x < place w e.a ∨ place w e.b < place w x

instance (w : List Nat) (es : List Arrow) (p : Nat) (ps : List Nat) :
    Decidable (Exposed w es p ps) := by unfold Exposed; infer_instance

def guardEdges := (Panel.mk [G] 0).edges
def jointEdges := (Panel.mk [X] 0).edges ++ (Panel.mk [Y] 42).edges
def ports := [70,28,14,56,42,0,13,55,69,27,41,83]

set_option maxRecDepth 60000
set_option maxHeartbeats 40000000

theorem guard_positive :
    guardWord.length = 21 ∧ (∀ i : Fin 21, i.val ∈ guardWord) ∧
    Fits guardEdges (place guardWord) ∧
    guardWord.take 3 = [0,7,14] ∧ guardWord.drop 18 = [6,13,20] ∧
    Exposed guardWord guardEdges 1 [0,7,14] ∧
    Exposed guardWord guardEdges 0 [6,13,20] := by decide +kernel

theorem joint_positive :
    jointWord.length = 84 ∧ (∀ i : Fin 84, i.val ∈ jointWord) ∧
    Fits jointEdges (place jointWord) ∧
    jointWord.filter (fun x => x%14 == 0 || x%14 == 13) = ports ∧
    Exposed jointWord jointEdges 1 ports := by decide +kernel

def tripled (d : Block) (j : Nat) : List Nat × List Nat :=
  (d.east.take j ++ [5,5] ++ d.east.drop j,
   d.south.take j ++ [d.south[j]!,d.south[j]!] ++ d.south.drop j)

theorem tripling :
    tripled X 7 = (Z.east,Z.south) ∧ tripled Y 1 = (Z.east,Z.south) := by decide +kernel

theorem row_reflection :
    (G.east.map (fun d => d%2*4 + d/2%2*2 + d/4)) = g.east ∧
    (G.south.map (fun d => 3 - (d%2*2 + d/2))) = g.south := by decide +kernel

end ThreeRows
