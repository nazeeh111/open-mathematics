import SmallCases

/-!
# Four consecutive binary pairs around a middle layer

The four positions in the second half are read in reverse order, so
the middle exchanges identify their bits with the corresponding four
in the first half. The enumeration uses two ten-element lists for each
half and no enumeration of preference profiles.
-/
namespace IrvingLeather.XorSplit
open StableMarriage
set_option maxHeartbeats 0
set_option maxRecDepth 32000

abbrev Person := Fin 8
abbrev Mask := Bool × Bool × Bool × Bool
abbrev Box := Fin 4 × Fin 4 × Fin 4 × Fin 4
abbrev Arm := Box × Box
abbrev Record := Mask × Arm × Arm

def boxes : List Box :=
  [(0,0,0,0),(0,0,1,1),(1,1,0,0),(1,1,1,1),(2,1,1,2),
   (1,2,2,1),(2,2,2,2),(3,3,2,2),(2,2,3,3),(3,3,3,3)]

def masks : List Mask :=
  [false,true].flatMap fun i =>
  [false,true].flatMap fun j =>
  [false,true].flatMap fun k =>
  [false,true].map fun l => (i,j,k,l)

theorem covers (m : Mask) : m ∈ masks := by
  obtain ⟨i,j,k,l⟩ := m
  cases i <;> cases j <;> cases k <;> cases l <;> decide

def fits (f : Bool → Fin 4 → Bool) (m : Mask) (z : Box) : Bool :=
  f m.1 z.1 && f m.2.1 z.2.1 && f m.2.2.1 z.2.2.1 && f m.2.2.2 z.2.2.2

def arms (m : Mask) : List Arm :=
  (boxes.filter (fits (fun bit i => !bit || i == 3) m)).product
    (boxes.filter (fits (fun bit i => bit || i == 0) m))

def records : List Record :=
  masks.flatMap fun m => ((arms m).product (arms m)).map fun a => (m,a)

theorem total : records.length = 268 := by decide +kernel

def lo (i : Person) : Fin 4 := ⟨min i.val 3,by omega⟩
def hi (i : Person) : Fin 4 := ⟨i.val - 4,by omega⟩
def flag (i : Person) := decide (4 ≤ i.val)
def bits (a b c d : Person) : Mask := (flag a,flag b,flag c,flag d)
def pair (a b c d : Person) : Arm := ((lo a,lo b,lo c,lo d),(hi a,hi b,hi c,hi d))

def shape (a b c d : Person) : Prop :=
  (1 ≤ a.val ↔ 1 ≤ b.val) ∧ (1 ≤ c.val ↔ 1 ≤ d.val) ∧
  (2 ≤ a.val ↔ 2 ≤ d.val) ∧ (2 ≤ b.val ↔ 2 ≤ c.val) ∧
  (3 ≤ a.val ↔ 3 ≤ b.val) ∧ (3 ≤ c.val ↔ 3 ≤ d.val) ∧
  (5 ≤ a.val ↔ 5 ≤ b.val) ∧ (5 ≤ c.val ↔ 5 ≤ d.val) ∧
  (6 ≤ a.val ↔ 6 ≤ d.val) ∧ (6 ≤ b.val ↔ 6 ≤ c.val) ∧
  (7 ≤ a.val ↔ 7 ≤ b.val) ∧ (7 ≤ c.val ↔ 7 ≤ d.val)

instance (a b c d : Person) : Decidable (shape a b c d) := by
  unfold shape
  infer_instance

theorem local_test : ∀ a b c d : Person,
    shape a b c d → pair a b c d ∈ arms (bits a b c d) := by decide +kernel

def pack (v : Person → Person) : Record :=
  (bits (v 0) (v 1) (v 2) (v 3),
   pair (v 0) (v 1) (v 2) (v 3), pair (v 7) (v 6) (v 5) (v 4))

def coherent (v : Person → Person) : Prop :=
  shape (v 0) (v 1) (v 2) (v 3) ∧ shape (v 7) (v 6) (v 5) (v 4) ∧
  bits (v 0) (v 1) (v 2) (v 3) = bits (v 7) (v 6) (v 5) (v 4)

theorem recorded {v : Person → Person} (hv : coherent v) : pack v ∈ records := by
  unfold pack records
  apply List.mem_flatMap.mpr
  refine ⟨_,covers (bits (v 0) (v 1) (v 2) (v 3)),List.mem_map.mpr ⟨(pair (v 0) (v 1) (v 2) (v 3),pair (v 7) (v 6) (v 5) (v 4)),?_,rfl⟩⟩
  apply List.mem_product.mpr
  refine ⟨local_test _ _ _ _ hv.1,?_⟩
  rw [hv.2.2]
  exact local_test _ _ _ _ hv.2.1

def join (f : Bool) (a b : Fin 4) : ℕ := a.val + b.val + (if f then 1 else 0)
theorem join_ok : ∀ i : Person, join (flag i) (lo i) (hi i) = i.val := by decide

def read (m : Mask) (p : Arm) : ℕ × ℕ × ℕ × ℕ :=
  (join m.1 p.1.1 p.2.1, join m.2.1 p.1.2.1 p.2.2.1,
   join m.2.2.1 p.1.2.2.1 p.2.2.2.1, join m.2.2.2 p.1.2.2.2 p.2.2.2.2)

def unpack (r : Record) :=
  (read r.1 r.2.1, read r.1 r.2.2)

theorem unpack_pack {v : Person → Person} (hv : coherent v) :
    unpack (pack v) =
    (((v 0).val,(v 1).val,(v 2).val,(v 3).val),
     ((v 7).val,(v 6).val,(v 5).val,(v 4).val)) := by
  unfold unpack pack
  apply Prod.ext
  · simp [bits,pair,read,join_ok]
  · change read (bits (v 0) (v 1) (v 2) (v 3)) (pair (v 7) (v 6) (v 5) (v 4)) = _
    rw [hv.2.2]
    simp [bits,pair,read,join_ok]

theorem inject {v w : Person → Person} (hv : coherent v) (hw : coherent w)
    (eq : pack v = pack w) : v = w := by
  have h := (unpack_pack hv).symm.trans ((congrArg unpack eq).trans (unpack_pack hw))
  simp only [Prod.mk.injEq] at h
  obtain ⟨⟨h0,h1,h2,h3⟩,h7,h6,h5,h4⟩ := h
  funext i
  apply Fin.ext
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5
  · exact h6
  · exact h7

#print axioms total
#print axioms local_test
#print axioms recorded
#print axioms inject
end IrvingLeather.XorSplit
