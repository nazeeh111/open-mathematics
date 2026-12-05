import Std

namespace OctahedralCavity

abbrev Face := List Nat
abbrev Cell := List Nat
abbrev Mesh := List Cell

def choose {α : Type} : Nat → List α → List (List α)
  | 0, _ => [[]]
  | _+1, [] => []
  | n+1, a::l => ((choose n l).map (a :: ·)) ++ choose (n+1) l

def vertices := List.range 6
def axes : List Face := [[0,1],[2,3],[4,5]]
def faces := choose 3 vertices
def cells := choose 4 vertices
def contains (c f : Cell) := f.all c.contains
def shell := faces.filter fun f => !axes.any (contains f ·)
def present (m : Mesh) := axes.filter fun e => m.any (contains · e)

def vertexMask (f : Face) := f.foldl (fun n v => n ||| (1 <<< v)) 0
def faceBit (f : Face) := 1 <<< vertexMask f
def parity (fs : List Face) := fs.foldl (fun n f => n ^^^ faceBit f) 0
def cellBoundary (t : Cell) := parity (choose 3 t)
def total : Mesh → Nat
  | [] => 0
  | c::s => cellBoundary c ^^^ total s

def available : Mesh → Nat
  | [] => 0
  | c::s => cellBoundary c ||| available s

private theorem bit_available {s l : Mesh} (h : s.Sublist l) (i : Nat) :
    (total s).testBit i = true → (available l).testBit i = true := by
  induction h with
  | slnil => simp [total]
  | cons c h ih =>
    intro ht
    simp [available,ih ht]
  | cons₂ c h ih =>
    simp only [total,available,Nat.testBit_xor,Nat.testBit_or]
    cases (cellBoundary c).testBit i <;> simp <;> exact ih

private theorem mask_available {s l : Mesh} (h : s.Sublist l) :
    total s &&& available l = total s := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_and]
  cases ht : (total s).testBit i <;> simp_all [bit_available h i]

/-- Select every canonical subset having the required mod-two boundary,
pruning a branch only if the unexamined tetrahedra cannot supply a bit. -/
def select : Mesh → Nat → List Mesh
  | [], b => if b == 0 then [[]] else []
  | c::cs, b => if b &&& available (c::cs) != b then [] else
     (select cs (b ^^^ cellBoundary c)).map (c :: ·) ++ select cs b

theorem select_complete {s l : Mesh} (h : s.Sublist l) : s ∈ select l (total s) := by
  induction h with
  | slnil => decide
  | cons c h ih =>
    unfold select
    rw [mask_available (h.cons c)]
    simp only [bne_self_eq_false,Bool.false_eq_true,↓reduceIte]
    exact List.mem_append_right _ ih
  | cons₂ c h ih =>
    unfold select
    rw [mask_available (h.cons₂ c)]
    simp only [bne_self_eq_false,Bool.false_eq_true,↓reduceIte]
    apply List.mem_append_left
    apply List.mem_map.mpr
    refine ⟨_,?_,rfl⟩
    simpa only [total,← Nat.xor_assoc,Nat.xor_comm (cellBoundary c) _,Nat.xor_assoc,
      Nat.xor_self,Nat.xor_zero] using ih

/-- Boundary triangles have exactly one owner; all other triangles have
either zero or two owners. -/
def incidence (m : Mesh) := faces.all fun f =>
  let n := (m.filter (contains · f)).length
  if shell.contains f then n == 1 else n == 0 || n == 2
def parityCandidates := select cells (parity shell)
def candidates := parityCandidates.filter incidence
def h1 := candidates.filter (fun m => (present m).length == 1)
def h2 := candidates.filter (fun m => (present m).length == 2)

private def fan (e : Face) : Mesh := cells.filter fun t =>
  contains t e && (axes.filter (contains t ·)).length == 1

/-- Attempt a combinatorial 3-to-2 flip. Its two new cells must be absent,
as must the seam triangle from every unaffected cell. -/
def reverseAt (m : Mesh) (e : Face) : Option Mesh := do
  let star := m.filter (contains · e)
  let rest := m.filter (fun t => !contains t e)
  let link := vertices.filter (fun v => !e.contains v && star.any (·.contains v))
  let required := (choose 2 link).map (fun f => vertices.filter (fun v => e.contains v || f.contains v))
  let newCells := e.map (fun v => vertices.filter (fun w => w == v || link.contains w))
  if link.length == 3 && star.length == 3 && decide (star.Perm required) &&
     rest.all (fun t => !contains t link) then
    some (rest ++ newCells)
  else none

def reversesToFan (m : Mesh) (e : Face) : Bool :=
  match reverseAt m e with
  | none => false
  | some next => (h1.any (fun f => decide (next.Perm f))) &&
      present next == (present m).erase e

set_option maxHeartbeats 0
set_option maxRecDepth 12000

theorem exhaustive {m : Mesh} (sorted : m.Sublist cells) (par : total m = parity shell)
    (inc : incidence m = true) : m ∈ candidates := by
  have h := select_complete sorted
  rw [par] at h
  exact List.mem_filter.mpr ⟨h,inc⟩

private theorem bit_data :
    (∀ c ∈ cells, ∀ f ∈ faces, (cellBoundary c).testBit (vertexMask f) = contains c f) ∧
    (∀ f ∈ faces, (parity shell).testBit (vertexMask f) = shell.contains f) ∧
    (available cells ||| parity shell) < 2^64 ∧
    (∀ i : Fin 64, (available cells ||| parity shell).testBit i = true →
       ∃ f ∈ faces, vertexMask f = i.val) := by decide +kernel

private theorem bit_count (s : Mesh) (sub : ∀ c ∈ s, c ∈ cells) {f} (hf : f ∈ faces) :
    (total s).testBit (vertexMask f) =
      decide ((s.filter (contains · f)).length % 2 = 1) := by
  induction s with
  | nil => simp [total]
  | cons c s ih =>
    have h := bit_data.1 c (sub c (by simp)) f hf
    have rest := ih (fun x hx => sub x (by simp [hx]))
    simp only [total, Nat.testBit_xor, h, rest, List.filter_cons]
    cases e : contains c f
    · simp
    · simp
      let n := (s.filter (contains · f)).length
      change decide (n%2=1) = !decide ((n+1)%2=1)
      by_cases h : n%2=1
      · simp [h, show (n+1)%2 ≠ 1 by omega]
      · simp [h, show (n+1)%2 = 1 by omega]

/-- Face incidence implies the packed mod-two boundary test for *every*
canonical subset; this removes any separate parity assumption. -/
theorem incidence_parity {m : Mesh} (sorted : m.Sublist cells) (inc : incidence m = true) :
    total m = parity shell := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases active : (available cells ||| parity shell).testBit i = true
  · have lo : i < 64 := by
      apply Classical.byContradiction
      intro notsmall
      have high : 2^64 ≤ (2:Nat)^i := Nat.pow_le_pow_right (by decide) (by omega)
      have zero := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le bit_data.2.2.1 high)
      simp [zero] at active
    obtain ⟨f,hf,eq⟩ := bit_data.2.2.2 ⟨i,lo⟩ active
    change vertexMask f = i at eq
    subst i
    rw [bit_count m (fun c hc => sorted.subset hc) hf, bit_data.2.1 f hf]
    have h := List.all_eq_true.mp inc f hf
    let n := (m.filter (contains · f)).length
    change (if shell.contains f then n == 1 else n == 0 || n == 2) = true at h
    change decide (n%2=1) = shell.contains f
    cases b : shell.contains f <;> rw [b] at h <;> simp at h ⊢ <;> omega
  · have h0 := Bool.eq_false_iff.mpr active
    simp only [Nat.testBit_or,Bool.or_eq_false_iff] at h0
    have h := bit_available sorted i
    rw [h0.1] at h
    rw [h0.2]
    cases e : (total m).testBit i <;> simp_all

theorem incidence_exhaustive {m : Mesh} (sorted : m.Sublist cells) (inc : incidence m = true) :
    m ∈ candidates := exhaustive sorted (incidence_parity sorted inc) inc

theorem census : cells.length = 15 ∧ shell.length = 8 ∧ parityCandidates.length = 32 ∧
    candidates.Nodup ∧ candidates.length = 9 ∧ h1.length = 3 ∧ h2.length = 6 ∧
    (∀ m ∈ candidates, m ∈ h1 ∨ m ∈ h2) := by decide +kernel

theorem fans : ∀ m ∈ h1, m.length = 4 ∧ ∀ e ∈ present m, m = fan e := by decide +kernel

theorem both_reverses : ∀ m ∈ h2, m.length = 5 ∧
    ∀ e ∈ present m, reversesToFan m e = true := by decide +kernel

#print axioms census
#print axioms incidence_exhaustive
#print axioms fans
#print axioms both_reverses
end OctahedralCavity
