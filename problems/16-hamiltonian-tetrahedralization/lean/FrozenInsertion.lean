import Std

namespace FrozenInsertion

abbrev Cell := List Nat
local instance : BEq Cell := instBEqOfDecidableEq
abbrev Point := Int × Int × Int

/-- Labels 5,6,7,8,9 are respectively q,x,h,t,w. -/
def point : Nat → Point
  | 0 => (0,0,5) | 1 => (40,0,10) | 2 => (35,21,7) | 3 => (10,25,5)
  | 4 => (-14,42,14) | 5 => (39,13,13) | 6 => (0,0,0) | 7 => (36,18,8)
  | 8 => (12,21,12) | _ => (34,11,12)

def fixed : List Cell := [[1,2,5,7],[2,3,4,5],[0,1,5,8],[0,4,5,8],[1,5,8,9]]
abbrev Weights := List (Nat × Nat)

/-- Positive weights on disjoint label sets. The left side belongs to a frozen
cell. Any tetrahedron containing the right side would intersect it improperly. -/
def cuts : List (Weights × Weights) := [
  ([(0,74),(5,210),(8,340)],[(1,389),(4,235)]),
  ([(3,13748),(5,7525)],[(0,3878),(2,13765),(4,3630)]),
  ([(3,1092),(5,420)],[(2,910),(4,325),(6,277)]),
  ([(1,192),(2,1515),(5,225)],[(0,2),(7,1930)]),
  ([(1,117),(2,940),(5,140)],[(3,2),(7,1195)]),
  ([(1,119),(2,967),(5,147)],[(4,1),(7,1232)]),
  ([(1,91),(2,715),(5,105)],[(6,1),(7,910)]),
  ([(0,2646),(4,5086),(5,6405)],[(2,389),(8,13748)]),
  ([(0,2759),(4,5195),(5,6200)],[(3,389),(8,13765)]),
  ([(0,2184),(4,3315),(5,3990)],[(6,389),(8,9100)]),
  ([(0,2084),(4,3969),(5,5094)],[(7,389),(8,10758)]),
  ([(1,76),(5,110),(8,55)],[(0,6),(9,235)]),
  ([(0,502),(1,58),(5,3355)],[(2,55),(9,3860)]),
  ([(0,105),(1,1),(5,660)],[(3,11),(9,755)]),
  ([(0,14),(5,250),(8,201)],[(4,76),(9,389)]),
  ([(0,78),(1,13),(5,440)],[(6,11),(9,520)]),
  ([(0,394),(1,51),(5,2640)],[(7,55),(9,3030)])]

def mass (s : Weights) := (s.map Prod.snd).sum
def moment (s : Weights) (f : Point → Int) :=
  (s.map (fun (i,n) => (n : Int) * f (point i))).sum
def contained (s : Weights) (c : Cell) := s.all (fun (i,_) => c.contains i)
theorem cut_certificates : ∀ cut ∈ cuts,
    let (l,r) := cut
    (∀ z ∈ l++r, 0 < z.2) ∧ 0 < mass l ∧ mass l = mass r ∧
    moment l Prod.fst = moment r Prod.fst ∧
    moment l (fun p => p.2.1) = moment r (fun p => p.2.1) ∧
    moment l (fun p => p.2.2) = moment r (fun p => p.2.2) ∧
    (∀ a ∈ l, ∀ b ∈ r, a.1 ≠ b.1) ∧ fixed.any (contained l) = true := by
  decide +kernel

def combos : Nat → List Nat → List Cell
  | 0, _ => [[]]
  | _+1, [] => []
  | n+1, a::l => ((combos n l).map (a :: ·)) ++ combos (n+1) l

theorem combos_complete {s l : List Nat} (h : s.Sublist l) : s ∈ combos s.length l := by
  induction h with
  | slnil => decide
  | @cons s l c h ih =>
    cases s with
    | nil => simp [combos]
    | cons x xs => exact List.mem_append_right _ ih
  | cons₂ c h ih => exact List.mem_append_left _ (List.mem_map.mpr ⟨_,ih,rfl⟩)

def eligible (c : Cell) := !(fixed.contains c) && !(cuts.any (fun (_,r) => contained r c))
def pool := (combos 4 (List.range 10)).filter eligible
def sub (a b : Point) : Point := (a.1-b.1,a.2.1-b.2.1,a.2.2-b.2.2)
def det (a b c : Point) : Int :=
  a.1*(b.2.1*c.2.2-b.2.2*c.2.1) - a.2.1*(b.1*c.2.2-b.2.2*c.1)
    + a.2.2*(b.1*c.2.1-b.2.1*c.1)
def volume : Cell → Nat
  | [i,j,k,l] => (det (sub (point j) (point i)) (sub (point k) (point i))
                      (sub (point l) (point i))).natAbs
  | _ => 0
def facebit : Cell → Nat
  | [i,j,k] => 2^(i+10*j+100*k)
  | _ => 0
def boundary (c : Cell) := (combos 3 c).foldl (fun b f => b ^^^ facebit f) 0
abbrev Sig := Nat × Nat
def total : List Cell → Sig
  | [] => (0,0)
  | c::l => let (v,b) := total l; (volume c + v,boundary c ^^^ b)
def ring : List Cell := [[0,1,5,6],[1,2,5,6],[2,3,5,6],[3,4,5,6],[0,4,5,6]]
def available : List Cell → Nat
  | [] => 0
  | c::cs => boundary c ||| available cs

private theorem bit_available {s l : List Cell} (h : s.Sublist l) (i : Nat) :
    (total s).2.testBit i = true → (available l).testBit i = true := by
  induction h with
  | slnil => simp [total]
  | cons c h ih =>
    intro ht
    simp [available, ih ht]
  | cons₂ c h ih =>
    simp only [total, available, Nat.testBit_xor, Nat.testBit_or]
    cases h₁ : (boundary c).testBit i <;> simp <;> exact ih

private theorem mask_available {s l : List Cell} (h : s.Sublist l) :
    (total s).2 &&& available l = (total s).2 := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_and]
  cases ht : (total s).2.testBit i <;> simp_all [bit_available h i]

def select : List Cell → Sig → List (List Cell)
  | [], target => if target == (0,0) then [[]] else []
  | c::cs, (v,b) =>
    if b &&& available (c::cs) != b then [] else
    (if volume c ≤ v then
      (select cs (v-volume c,b ^^^ boundary c)).map (c :: ·) else []) ++ select cs (v,b)

theorem include_valid {s l : List Cell} (h : s.Sublist l) : s ∈ select l (total s) := by
  induction h with
  | slnil => decide
  | cons c h ih =>
    unfold select
    rw [mask_available (h.cons c)]
    simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    exact List.mem_append_right _ ih
  | cons₂ c h ih =>
    unfold select
    rw [mask_available (h.cons₂ c)]
    simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    unfold total
    simp only [select, Nat.le_add_right, ↓reduceIte, Nat.add_sub_cancel_left,
      Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
    apply List.mem_append_left
    apply List.mem_map.mpr
    refine ⟨_, ?_, rfl⟩
    simpa only [← Nat.xor_assoc, Nat.xor_comm (boundary c) _, Nat.xor_assoc,
      Nat.xor_self, Nat.xor_zero] using ih

def indices : List (List Nat) := [
  [0,2,3,7,9,10,13], [1,2,6,7,9,10], [3,4,9,10,13,14],
  [5,6,7,8,9,10,15], [5,9,10,11,13,14,16], [5,9,10,11,15,17],
  [5,12,13,14,16,18], [5,12,15,17,18]]
def completions := indices.map (fun is => is.map (pool.getD · []))

theorem pool_stats : pool.length = 19 ∧ (total ring).1 = 32630 := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem exhaustion : select pool (total ring) = completions := by decide +kernel

def adjacent (a b : Cell) := (a.filter b.contains).length == 3
def walk : List Cell → Prop
  | a::b::xs => adjacent a b = true ∧ walk (b::xs)
  | _ => True
def search : Nat → (Cell → Bool) → List Cell → Bool
  | 0, _, _ => true
  | k+1, accept, cells =>
    cells.any (fun c => accept c && search k (adjacent c) (cells.erase c))

private theorem found {w l : List Cell} (h : w.Perm l) (hw : walk w) (accept : Cell → Bool)
    (start : ∀ a t, w = a::t → accept a = true) : search w.length accept l = true := by
  induction w generalizing l accept with
  | nil => rfl
  | cons a t ih =>
    obtain ⟨ha,ht⟩ := List.cons_perm_iff_perm_erase.mp h
    simp only [List.length_cons,search,List.any_eq_true,Bool.and_eq_true]
    refine ⟨a,ha,start _ _ rfl,ih ht ?_ _ ?_⟩
    · cases t with
      | nil => trivial
      | cons b tail => exact hw.2
    · rintro b tail rfl
      exact hw.1

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem graph_checks : completions.length = 8 ∧ completions.Nodup ∧
    ∀ s ∈ completions, let l := fixed ++ s
                       search l.length (fun _ => true) l = false := by decide +kernel

theorem frozen_impossible {s w : List Cell} (sublist : s.Sublist pool) (sig : total s = total ring)
    (ordering : w.Perm (fixed ++ s)) : ¬ walk w := by
  intro hw
  have h := include_valid sublist
  rw [sig,exhaustion] at h
  have failed := graph_checks.2.2 _ h
  have pass := found ordering hw (fun _ => true) (by simp)
  rw [ordering.length_eq,failed] at pass
  contradiction

def oneLoss : List Cell := [[1,2,5,7],[0,1,2,5],[0,1,2,6],[0,2,3,6],[0,3,4,6],
  [0,2,3,4],[0,2,4,5],[0,4,5,8],[0,1,5,8],[1,5,8,9]]

instance (w : List Cell) : Decidable (walk w) := match w with
  | [] | [_] => isTrue True.intro
  | _a::b::t => @instDecidableAnd _ _ inferInstance (instDecidableWalk (b::t))

theorem positive_trace : walk oneLoss ∧ oneLoss.Nodup ∧
    (fixed.filter (fun c => !oneLoss.contains c)) = [[2,3,4,5]] ∧
    total oneLoss = total (fixed ++ ring) ∧
    [2,5,7].all (oneLoss.headD []).contains ∧ [5,8,9].all (oneLoss.getLastD []).contains := by
  decide +kernel

#print axioms frozen_impossible
#print axioms positive_trace
end FrozenInsertion
