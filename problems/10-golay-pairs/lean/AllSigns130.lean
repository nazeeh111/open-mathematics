import SignArchive
import SignParity130
import QuadraticSigns130

namespace Golay130

def parsedArchive : Option (List (Nat × Nat)) :=
  SignArchive.parse (include_str "../certificates/130-selectors.tsv")

private def linearMasks := SignParity.cases130.map fun r => (r.1,r.2.1)
private def checkedMasks := linearMasks ++ QuadraticSigns130.masks

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem completeArchive :
    (parsedArchive.map fun rows => rows.length == 92 &&
      rows.all fun m => decide (m ∈ checkedMasks)) = some true := by decide

theorem no_pair_with_archived_masks (rows : List (Nat × Nat))
    (hr : parsedArchive = some rows) (s t : Nat) (hm : (s,t) ∈ rows)
    (x y : Golay.Row) (hx : Golay.binary 130 x) (hy : Golay.binary 130 y)
    (hs : ∀ i, i<130 → s.testBit i = decide (x i=y i))
    (ht : ∀ i, i<130 → t.testBit i = decide (x i=y (129-i))) :
    ¬Golay.complementary 130 x y := by
  have mem := SignArchive.mem_checked _ _ _ _ _ completeArchive hr hm
  rcases List.mem_append.mp mem with hl | hq
  · obtain ⟨⟨s',t',ks⟩,hc,he⟩ := List.mem_map.mp hl
    cases he
    exact SignParity.no_binary_pair130 s' t' ks hc x y hx hy hs ht
  · exact QuadraticSigns130.no_binary_pair s t hq x y hx hy hs ht

#print axioms no_pair_with_archived_masks
end Golay130
