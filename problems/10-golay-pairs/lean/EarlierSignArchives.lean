import SignArchive
import EarlierSigns106
import EarlierSigns122

namespace EarlierSignArchives

def archive106 : Option (List (Nat × Nat)) :=
  SignArchive.parse (include_str "../certificates/106-selectors.tsv")

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem complete106 :
    (archive106.map fun rows => rows.length == 102 &&
      rows.all fun m => decide (m ∈ EarlierSigns106.masks)) = some true := by decide

theorem no_pair_with_archived106 (rows : List (Nat × Nat))
    (hr : archive106 = some rows) (s t : Nat) (hm : (s,t) ∈ rows)
    (x y : Golay.Row) (hx : Golay.binary 106 x) (hy : Golay.binary 106 y)
    (hs : ∀ i, i<106 → s.testBit i = decide (x i=y i))
    (ht : ∀ i, i<106 → t.testBit i = decide (x i=y (105-i))) :
    ¬Golay.complementary 106 x y :=
  EarlierSigns106.all_rejected _ _
    (SignArchive.mem_checked _ _ _ _ _ complete106 hr hm) x y hx hy hs ht

#print axioms no_pair_with_archived106

def archive122 : Option (List (Nat × Nat)) :=
  SignArchive.parse (include_str "../certificates/122-selectors.tsv")

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem complete122 :
    (archive122.map fun rows => rows.length == 134 &&
      rows.all fun m => decide (m ∈ EarlierSigns122.masks)) = some true := by decide

theorem no_pair_with_archived122 (rows : List (Nat × Nat))
    (hr : archive122 = some rows) (s t : Nat) (hm : (s,t) ∈ rows)
    (x y : Golay.Row) (hx : Golay.binary 122 x) (hy : Golay.binary 122 y)
    (hs : ∀ i, i<122 → s.testBit i = decide (x i=y i))
    (ht : ∀ i, i<122 → t.testBit i = decide (x i=y (121-i))) :
    ¬Golay.complementary 122 x y :=
  EarlierSigns122.all_rejected _ _
    (SignArchive.mem_checked _ _ _ _ _ complete122 hr hm) x y hx hy hs ht

#print axioms no_pair_with_archived122

end EarlierSignArchives
