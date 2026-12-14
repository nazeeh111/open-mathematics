import BitParsing
import BitRanks
import PastFixtures
import InputReduction

/-! The source and target languages on plain binary strings. We prove
unique decoding directly from the bits, independently of either
reduction. The negative output for a syntax error is one of the
original six-column fixtures. -/
namespace ThreeRows.Bounded.Bits
open Source

theorem unambiguous {f g : Packed} (h : encode f = encode g) :
    f.width = g.width ∧ f.src = g.src := by
  have d : f.width = g.width := by
    rw [← prefix_count f,← prefix_count g,h]
  have l : f.src.length = g.src.length := by
    rw [← count f,← count g,h,d]
  refine ⟨d,List.ext_getElem l ?_⟩
  intro j hj hj'
  apply Vector.ext
  intro a ha
  have x := sign f j a hj ha
  rw [h,d,sign g j a hj' ha] at x
  have y : (raw f.src j a).1 = (raw g.src j a).1 := by
    apply (equal_bits (f.fits j a) (d.symm ▸ g.fits j a : (raw g.src j a).1 < 2^f.width)).mp
    intro i hi
    have e := part f j a i hj ha hi
    rw [h,d,part g j a i hj' ha (d ▸ hi)] at e
    exact e.symm
  have z : (raw f.src j a).2 = (raw g.src j a).2 := by
    have inj (u v : Bool) : u.toNat = v.toNat → v = u := by
      cases u <;> cases v <;> decide
    exact inj _ _ x
  have t : raw f.src j a = raw g.src j a := Prod.ext y z
  simpa only [raw,dif_pos (And.intro hj ha),dif_pos (And.intro hj' ha),
    literal,List.get_eq_getElem,Vector.get] using t

def sat (s : Word) : Prop :=
  ∃ f : Packed, encode f = s ∧ satisfiable f.src

theorem sat_encode (f : Packed) : sat (encode f) ↔ satisfiable f.src := by
  constructor
  · rintro ⟨g,h,t⟩
    rwa [← (unambiguous h).2]
  · exact fun t => ⟨f,rfl,t⟩

theorem sat_pack (s : Input) : sat (encode (pack s)) ↔ satisfiable s :=
  sat_encode (pack s)

def foldable (w : Word) := accepts (labels w)

def mapWord (v : Array Nat) : Word := v.map fun i => i == 1

theorem as_labels {v : Array Nat} (b : ∀ i ∈ v, i = 0 ∨ i = 1) :
    labels (mapWord v) = v := by
  apply Array.ext
  · simp [labels,mapWord]
  · intro i hi hj
    simp only [labels,mapWord,Array.getElem_map]
    rcases b _ (Array.getElem_mem hj) with h|h <;> simp [h]

def bad := Physical.serialize Physical.fixture0

theorem bad_rejected : ¬ accepts bad := by
  unfold bad accepts
  rw [Physical.width_read (by decide : 0 < 6) Physical.fixture0]
  dsimp only
  rw [Physical.round_trip]
  exact fun h => Physical.no_fixture0 h.2.2.2

/-- Word shape is guaranteed even for a rejected source string. -/
def grid (v : Array Nat) : Prop :=
  ∃ n : Nat, 0 < n ∧ ∃ m : MapFolding.Assignment n, v = Physical.serialize m

theorem grid_binary {v : Array Nat} (h : grid v) : ∀ i ∈ v, i = 0 ∨ i = 1 := by
  obtain ⟨_,_,m,rfl⟩ := h
  exact Physical.binary m

theorem well_formed (s : Input) : grid (Source.compile s) :=
  ⟨_,positive_width (rename s),reduce (rename s),rfl⟩

theorem reverse (w : Word) :
    foldable w ↔ sat (encode (pack (ToSAT.fromWord (labels w)))) :=
  (ToSAT.reverse_reduction _).trans (sat_pack _).symm

end ThreeRows.Bounded.Bits
