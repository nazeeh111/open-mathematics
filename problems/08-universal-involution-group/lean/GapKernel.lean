import Std

/-!
Finite linear certificate for the coordinates printed by
`residual_module_action.g` (the `Matrices` and `Top` lines).
The theorem is about these numeric actions. GAP supplies their identification
with the group-theoretic kernel and its automorphism actions.
-/

namespace GapKernel

def swapMatrix : List (BitVec 20) := [2, 1, 264, 1028, 2576, 526384, 12352, 8384, 1024, 2048, 256, 512, 8192, 4096, 32768, 16384, 65536, 262144, 131072, 524288]

def cycleMatrix : List (BitVec 20) := [16650, 526384, 262146, 16, 12480, 8256, 32769, 163844, 2048, 8192, 16384, 65536, 1024, 32768, 524288, 262144, 131072, 256, 512, 4096]

def partialMatrix : List (BitVec 20) := [1, 2050, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 8192, 16384, 32768, 65536, 131072, 262144, 524288]

def swapQuotient : List (BitVec 8) := [2, 1, 8, 4, 16, 48, 64, 192]

def cycleQuotient : List (BitVec 8) := [10, 48, 2, 16, 192, 64, 1, 4]

/-- For each nonzero quotient vector, action-word codes whose outputs XOR to 95. -/
def quotientWords : Array (List Nat) := #[
  [], [3, 5, 6, 7, 15], [3, 5, 6, 10, 13], [1, 7, 13, 14, 15], [1, 2, 3, 5, 6, 11, 15], [1, 2, 7, 11], [1, 2, 7, 11], [1, 3, 11],
  [1, 2, 3, 5, 7, 10, 14], [1, 2, 7, 11], [1, 2, 3, 6, 7], [2, 5, 7], [1, 3, 6, 7, 14], [1, 5, 11], [2, 3, 7], [1, 7],
  [1, 3, 6, 7, 14], [1, 2, 5, 6, 7, 13], [1, 2, 3, 6, 15], [3, 6], [2, 3, 5, 10, 11], [1, 2, 5, 10], [1, 2, 7, 11], [5, 10],
  [1, 3, 5, 6, 7], [1, 2, 7, 11], [1, 2, 3, 6], [3, 6], [1, 3, 6], [2, 6, 7], [2, 3, 7, 11], [1, 7, 13, 14, 15],
  [1, 2, 3, 7, 11, 15], [3, 5, 6, 10], [3, 5, 6, 10], [5, 10], [1, 2, 3, 5, 6, 10], [3, 5, 6, 10, 13], [1, 2, 3, 6, 7, 14], [1, 3],
  [1, 2, 5, 7], [1, 2, 3, 6, 15], [3, 5, 6, 7, 10, 14], [1, 2, 3, 5, 6, 10], [2, 5, 7], [3, 5, 6, 10], [2, 3], [2, 3, 5, 10, 11],
  [1, 2, 5, 7, 11, 14, 15], [3, 5, 6, 10], [2, 3, 5, 7], [3, 6], [1, 2, 3, 6], [3, 6, 7, 13], [1, 2, 5, 6, 7, 13], [1, 2, 3, 5, 6, 10],
  [1, 2, 3, 5, 6, 10], [1, 3, 6, 7, 13], [3, 5, 6, 7, 15], [2, 5], [1, 3, 11], [1, 5], [3, 5, 6, 10], [1, 3, 5, 6, 7],
  [1, 7, 13, 14, 15], [1, 3, 6, 7, 13], [1, 2, 3, 6, 7, 14], [1, 3, 6], [1, 2, 3, 7, 11, 15], [1, 7], [1, 2, 7, 11], [1, 2, 3, 11],
  [1, 2, 5, 7, 11, 14, 15], [1, 2, 7, 11], [2, 3, 5, 6], [1, 2, 5, 7], [1, 3], [6, 10, 11], [6, 7, 10], [1, 3, 6, 7, 14],
  [1, 7], [3, 6, 7, 13], [3, 5, 6, 7, 10, 14], [1, 3, 6, 7, 14], [1, 2, 5, 6, 7, 13], [1, 2, 3, 6, 7], [1, 2, 3, 6], [3, 6],
  [2, 3, 6, 10, 11, 13], [1, 2, 3, 5, 6, 7], [1, 2, 7, 11], [5, 10], [1, 7, 13, 14, 15], [1, 2, 3, 6, 7, 10, 11], [1, 2, 5, 6, 7, 10, 11], [1],
  [1, 2, 3, 11], [3, 5, 6, 10], [1, 2, 5, 10], [2, 3, 6, 10, 11, 13], [1, 2, 3], [1, 2, 5, 6, 7, 10, 11], [2, 3, 7, 11], [1, 2, 3, 5, 6, 10],
  [1, 2, 3, 5, 6, 10], [6, 7, 10], [2, 3, 7], [5, 10], [1, 2, 3, 5, 7, 10, 14], [2, 3, 5, 7], [3, 5, 6, 10], [5, 10],
  [1, 2, 5, 7], [1, 2, 3, 6], [3, 5, 6, 10], [1, 2, 5, 6, 7, 13], [1, 2, 3, 5, 6, 10], [1, 5, 11], [6, 10, 11], [3, 6],
  [1, 2, 5], [2, 6, 7], [1, 2, 3, 6, 7, 10, 11], [1, 2, 3, 5, 6, 10], [1, 2, 3, 5, 6, 11, 15], [3, 5, 6, 10], [3, 5, 6, 10], [3, 6],
  [1, 2, 5, 6, 7, 13], [1, 2, 3, 5, 6, 10], [1, 2, 3, 6], [2, 3, 7], [1, 2, 3, 5], [1, 2, 3, 5, 7, 10, 14], [1, 2, 5, 7, 11, 14, 15], [1, 2, 3, 5],
  [1, 2, 3, 5], [1, 3, 5, 6, 7], [2, 3, 6, 10, 11, 13], [1, 2, 3, 5], [1, 2, 5, 6, 7, 10, 11], [1, 2, 3], [1, 2, 3, 5, 6, 10], [1, 3, 6, 7, 13],
  [2, 6, 7], [1, 3], [1, 2, 3, 5, 6, 10], [3, 5, 6, 10, 13], [1, 2, 3, 5], [5, 10], [3, 6], [1, 2, 3, 5],
  [1, 5], [1, 2, 5, 7], [2, 5, 7], [1, 2, 3, 5], [3, 5, 6, 7, 10, 14], [1, 2, 3, 5, 6, 10], [3, 6], [6, 10, 11],
  [1, 2, 3, 6, 7], [5, 10], [1, 2, 5, 7], [2, 3, 5, 6], [6, 10, 11], [1, 2], [1, 2], [1, 2, 5, 6, 7, 13],
  [2, 3, 7, 11], [1, 2], [1, 2], [1, 2, 3, 6, 7, 14], [1, 2, 3, 6], [1, 2, 3, 7, 11, 15], [1, 3, 5, 6, 7], [1, 2, 7, 11],
  [1, 2, 3, 5, 6, 7], [2, 3, 6, 10, 11, 13], [1, 2, 3, 5, 6, 11, 15], [1, 2, 7, 11], [3, 5, 6, 10, 13], [1, 2], [1, 2], [1, 2, 5, 6, 7, 10, 11],
  [3, 6, 7, 13], [1, 2], [1, 2], [1, 5, 11], [1, 2, 7, 11], [2, 5, 7], [3, 6], [1, 2, 7, 11],
  [1, 2, 3, 6, 15], [1, 2, 5, 7], [1, 2, 3, 5, 6, 10], [1, 5, 11], [1, 2, 3, 5], [1, 2, 5, 6, 7, 13], [2, 3, 5, 10, 11], [1, 2, 3, 5],
  [1, 2, 3, 5], [1, 2, 3, 7, 11, 15], [1, 2, 3, 5, 6, 11, 15], [1, 2, 3, 5], [1, 2, 3, 6, 7, 10, 11], [1, 2, 3, 5, 6, 10], [1, 2, 5], [1, 2, 3, 6, 7, 14],
  [2, 3, 7, 11], [1, 2, 3, 5, 6, 10], [2, 5], [3, 5, 6, 7, 15], [2, 3], [1, 3, 11], [1, 2, 3, 11], [1, 2, 3, 5],
  [1, 2, 3, 5], [5, 10], [3, 6], [1, 2, 3, 5], [3, 6, 7, 13], [5, 10], [1, 2, 3, 5, 6, 10], [6, 7, 10],
  [1, 2, 3, 6], [1, 2, 3, 5, 7, 10, 14], [1, 2, 5, 6, 7, 13], [1, 2, 7, 11], [3, 5, 6, 7, 10, 14], [1, 2], [1, 2], [2, 3, 7],
  [3, 5, 6, 7, 15], [1, 2], [1, 2], [1, 2, 3, 6, 7, 10, 11], [1, 2, 7, 11], [5, 10], [1, 3, 11], [1, 2, 7, 11],
  [1, 2, 7, 11], [1, 2, 3, 11], [3, 6], [1, 7], [2, 6, 7], [1, 2], [1, 2], [1, 3, 6, 7, 13],
  [6, 7, 10], [1, 2], [1, 2], [1, 2, 3, 6, 15], [1, 2, 5, 10], [2, 3, 5, 10, 11], [1, 2, 5, 7, 11, 14, 15], [1, 2, 3, 6, 7]
]

def topWords : List Nat := [15, 2, 21, 1, 10, 5, 22, 11, 3, 7, 14, 45]

/-- GAP prints images of the basis in increasing bit order. -/
def applyRows (v : BitVec n) (rows : List (BitVec n)) (i : Nat := 0) : BitVec n :=
  match rows with
  | [] => 0
  | row :: rest => (if v.getLsbD i then row else 0) ^^^ applyRows v rest (i+1)

def perm (letter : Bool) (v : BitVec 20) : BitVec 20 :=
  applyRows v (if letter then cycleMatrix else swapMatrix)

def permQ (letter : Bool) (v : BitVec 8) : BitVec 8 :=
  applyRows v (if letter then cycleQuotient else swapQuotient)

def partialAction (v : BitVec 20) : BitVec 20 := applyRows v partialMatrix

def project (v : BitVec 20) : BitVec 8 := v.truncate 8

private theorem getLsbD_select (b : Bool) (row : BitVec n) (i : Nat) :
    (if b then row else 0).getLsbD i = (b && row.getLsbD i) := by cases b <;> simp

theorem project_perm (letter : Bool) (v : BitVec 20) :
    project (perm letter v) = permQ letter (project v) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals cases letter <;> simp only [project, perm, permQ, swapMatrix, cycleMatrix,
    swapQuotient, cycleQuotient, Bool.false_eq_true, ↓reduceIte] <;>
    simp only [applyRows, BitVec.truncate, BitVec.getLsbD_setWidth, BitVec.getLsbD_xor,
      getLsbD_select] <;> simp

theorem partial_difference (v : BitVec 20) (hv : project v = 95) :
    partialAction v = v ^^^ 2048 := by
  have h1 : v[1] = true := by
    have h := congrArg (fun x : BitVec 8 => x.getLsbD 1) hv
    simpa [project, BitVec.truncate] using h
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨
      i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨
      i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 := by omega
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp only [partialAction, partialMatrix, applyRows, BitVec.getLsbD_xor,
    getLsbD_select] <;> simp [h1]

/-- A leading 1 terminates the word; appending 0 or 1 applies the associated action. -/
def runWord (action : Bool → BitVec n → BitVec n) (v : BitVec n) :
    Nat → Nat → BitVec n
  | 0, _ => v
  | fuel+1, code =>
      if code ≤ 1 then v
      else action (code % 2 == 1) (runWord action v fuel (code / 2))

theorem runWord_closed {P : BitVec n → Prop} (action : Bool → BitVec n → BitVec n)
    (ha : ∀ letter x, P x → P (action letter x)) (v : BitVec n) (hv : P v)
    (fuel code : Nat) : P (runWord action v fuel code) := by
  induction fuel generalizing code with
  | zero => exact hv
  | succ fuel ih =>
    unfold runWord
    split
    · exact hv
    · exact ha _ _ (ih _)

def evaluate (action : Bool → BitVec n → BitVec n) (v : BitVec n) (codes : List Nat) :
    BitVec n :=
  (codes.map (runWord action v 6)).foldr (· ^^^ ·) 0

theorem evaluate_closed {P : BitVec n → Prop} (action : Bool → BitVec n → BitVec n)
    (hz : P 0) (ha : ∀ letter x, P x → P (action letter x))
    (hx : ∀ x y, P x → P y → P (x ^^^ y)) (v : BitVec n) (hv : P v)
    (codes : List Nat) : P (evaluate action v codes) := by
  induction codes with
  | nil => exact hz
  | cons code codes ih => exact hx _ _ (runWord_closed action ha v hv _ _) ih

def checkQuotient (i : Nat) : Bool :=
  i == 0 || evaluate permQ (BitVec.ofNat 8 i) (quotientWords[i]?.getD []) == 95

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem quotientCertificate : (List.range 256).all checkQuotient = true := by decide +kernel

theorem quotient_forces_95 {P : BitVec 8 → Prop}
    (hz : P 0) (ha : ∀ letter x, P x → P (permQ letter x))
    (hx : ∀ x y, P x → P y → P (x ^^^ y)) {v : BitVec 8}
    (hv : P v) (hn : v ≠ 0) : P 95 := by
  have hlt : v.toNat < 256 := v.isLt
  have hh := List.all_eq_true.mp quotientCertificate v.toNat (List.mem_range.mpr hlt)
  have hn' : v.toNat ≠ 0 := fun e => hn (BitVec.toNat_eq.mpr e)
  have hcast : BitVec.ofNat 8 v.toNat = v := by simp
  unfold checkQuotient at hh
  simp [hn', hcast] at hh
  exact Eq.mp (congrArg P hh) (evaluate_closed permQ hz ha hx v hv _)

def topBasis : List (BitVec 20) :=
  [256, 512, 1024, 2048, 4096, 8192, 16384, 32768, 65536, 131072, 262144, 524288]

theorem topCertificate : topBasis.all (fun row =>
    (topWords.map (runWord perm 2048 6)).contains row) = true := by decide

theorem applyRows_closed {P : BitVec n → Prop} (hz : P 0)
    (hx : ∀ x y, P x → P y → P (x ^^^ y))
    (v : BitVec n) (rows : List (BitVec n)) (i : Nat)
    (hr : ∀ row, row ∈ rows → P row) : P (applyRows v rows i) := by
  induction rows generalizing i with
  | nil => exact hz
  | cons row rows ih =>
    unfold applyRows
    apply hx
    · split
      · exact hr row (List.mem_cons_self)
      · exact hz
    · exact ih (i+1) (fun r mem => hr r (List.mem_cons_of_mem _ mem))

theorem top_reassemble (v : BitVec 20) (hv : project v = 0) :
    applyRows (v >>> 8) topBasis = v := by
  have low (i : Nat) (hi : i < 8) : v[i] = false := by
    have h := congrArg (fun x : BitVec 8 => x.getLsbD i) hv
    simpa [project, BitVec.truncate, hi] using h
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨
      i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨
      i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 := by omega
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp only [topBasis, applyRows, BitVec.getLsbD_xor, BitVec.getLsbD_ushiftRight,
    getLsbD_select] <;> simp [low]

theorem top_forced {P : BitVec 20 → Prop}
    (hz : P 0) (hp : ∀ letter x, P x → P (perm letter x))
    (hx : ∀ x y, P x → P y → P (x ^^^ y))
    (h2048 : P 2048) {v : BitVec 20} (hv : project v = 0) : P v := by
  rw [← top_reassemble v hv]
  refine applyRows_closed hz hx _ _ _ ?_
  intro row hrow
  have hc := List.all_eq_true.mp topCertificate row hrow
  have hm : row ∈ topWords.map (runWord perm 2048 6) := by simpa using hc
  obtain ⟨code, _, rfl⟩ := List.mem_map.mp hm
  exact runWord_closed perm hp _ h2048 _ _

theorem project_xor (x y : BitVec 20) : project (x ^^^ y) = project x ^^^ project y := by
  exact BitVec.setWidth_xor

/-- Any XOR- and marking-action-closed predicate containing a vector with
nonzero low coordinates contains the entire twelve-dimensional top. -/
theorem nonzero_projection_forces_top {P : BitVec 20 → Prop}
    (hz : P 0) (hp : ∀ letter x, P x → P (perm letter x))
    (hc : ∀ x, P x → P (partialAction x))
    (hx : ∀ x y, P x → P y → P (x ^^^ y))
    {u : BitVec 20} (hu : P u) (hu' : project u ≠ 0)
    {v : BitVec 20} (hv : project v = 0) : P v := by
  let Q (q : BitVec 8) := ∃ w, P w ∧ project w = q
  have q0 : Q 0 := ⟨0, hz, rfl⟩
  have qa : ∀ letter x, Q x → Q (permQ letter x) := by
    intro l x ⟨w, hw, he⟩
    exact ⟨perm l w, hp l w hw, (project_perm l w).trans (congrArg (permQ l) he)⟩
  have qx : ∀ x y, Q x → Q y → Q (x ^^^ y) := by
    intro x y ⟨a, ha, he⟩ ⟨b, hb, hf⟩
    exact ⟨a ^^^ b, hx a b ha hb, (project_xor a b).trans (by rw [he, hf])⟩
  have q95 := quotient_forces_95 q0 qa qx (v := project u) ⟨u, hu, rfl⟩ hu'
  obtain ⟨w, hw, hw95⟩ := q95
  have hm := hx w (partialAction w) hw (hc w hw)
  rw [partial_difference w hw95, ← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor] at hm
  exact top_forced hz hp hx hm hv

end GapKernel
