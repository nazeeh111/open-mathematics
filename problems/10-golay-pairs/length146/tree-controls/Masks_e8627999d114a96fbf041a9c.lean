import ExactCharacterTree
import BinaryWitness
namespace Masks_e8627999d114a96fbf041a9c
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 50000

open GenericWalsh ExactCharacterTree
def sources : List Source := [(3,0x4008200),(6,0x400c300),(7,0x4080020),(11,0x4800002),(18,0xcc0033),(22,0x4c00003)]
def edges8 : List Claim := [
  ((1,9),0x202,0x0),
  ((15,23),0x202,0x9),
  ((0,8),0x101,0x0),
  ((14,22),0x101,0x2b)]
def edges14 : List Claim := [
  ((1,15),0x4000202,0x1),
  ((5,19),0x4000000,0x4),
  ((9,23),0x4000202,0x8),
  ((0,14),0x101,0x3),
  ((4,18),0x0,0x34),
  ((8,22),0x101,0x28)]
def lags : List RowCase := [(8,edges8),(14,edges14)]
def tree0 : Tree := .leaf 0
def tree1 : Tree := .leaf 1
def tree2 : Tree := .branch 8 tree0 tree1
def tree3 : Tree := .branch 8 tree1 tree0
def tree4 : Tree := .branch 0 tree2 tree3
def tree5 : Tree := .branch 0 tree3 tree2
def tree6 : Tree := .branch 9 tree4 tree5
def tree7 : Tree := .branch 9 tree5 tree4
def tree8 : Tree := .branch 1 tree6 tree7
private theorem checked : ExactCharacterTree.check 26 0xccd333 0x1556555 sources lags tree8 = true := by decide +kernel
private theorem one : MajoritySigns.Excluded 26 0xccd333 0x1556555 :=
  ExactCharacterTree.excludes 26 (by decide) _ _ _ _ _ checked
theorem both : MajoritySigns.Excluded 26 0xccd333 0x1556555 ∧
    MajoritySigns.Excluded 26 0x1556555 0xccd333 :=
  ⟨one,MajoritySigns.swap _ _ _ one⟩
#print axioms both
end Masks_e8627999d114a96fbf041a9c
