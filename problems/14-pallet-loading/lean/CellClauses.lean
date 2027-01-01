import CellProbe

/-!
A finite compiler for a predicate of any fixed number of comparison
keys. It generates all missing zero-, one- and two-variable exclusions.
For every binary predicate on the keys this is exact. It is intended
for local tests on up to four comparisons.
-/
namespace PalletLoading.Cells
variable {ι : Type*}

def options (keys : List ι) : List (Option ι) := none :: keys.map some

def candidates (keys : List ι) : List (Ban ι) :=
  (options keys).flatMap fun i => (options keys).flatMap fun j =>
    [⟨i,j,false,false⟩,⟨i,j,false,true⟩,⟨i,j,true,false⟩,⟨i,j,true,true⟩]

def update [DecidableEq ι] (i : ι) (b : Bool) (z : Assignment ι) : Assignment ι :=
  fun j => if i = j then b else z j

def enumerate [DecidableEq ι] : List ι → List (Assignment ι)
  | [] => [fun _ => false]
  | i::s => (enumerate s).flatMap fun z => [update i false z, update i true z]

def Ban.allows (b : Ban ι) (z : Assignment ι) : Bool :=
  (lookup z b.left != b.first) || (lookup z b.right != b.second)

def compile [DecidableEq ι] (keys : List ι) (f : Assignment ι → Bool) : List (Ban ι) :=
  let admitted := (enumerate keys).filter f
  (candidates keys).filter fun b => admitted.all b.allows

def check (clauses : List (Ban ι)) (z : Assignment ι) : Bool :=
  clauses.all fun b => b.allows z

theorem Ban.allows_iff (b : Ban ι) (z : Assignment ι) :
    b.allows z = true ↔ b.holds z := by
  simp [allows,holds]

theorem enumerate_size [DecidableEq ι] (keys : List ι) :
    (enumerate keys).length = 2^keys.length := by
  induction keys with
  | nil => rfl
  | cons i s ih =>
    have aux (L : List (Assignment ι)) :
        (L.flatMap fun z => [update i false z, update i true z]).length = L.length * 2 := by
      induction L with
      | nil => rfl
      | cons z u step =>
        simp only [List.flatMap_cons,List.length_append,step,List.length_cons,List.length_nil]
        omega
    rw [enumerate,aux,ih,List.length_cons,pow_succ]

theorem candidate_size (keys : List ι) :
    (candidates keys).length = (keys.length+1) * ((keys.length+1) * 4) := by
  have fixed {n : ℕ} (f : Option ι → List (Ban ι))
      (h : ∀ x, (f x).length = n) (s : List (Option ι)) : (s.flatMap f).length = s.length * n := by
    induction s with
    | nil => simp
    | cons x u ih =>
      rw [List.flatMap_cons,List.length_append,h,ih,List.length_cons,Nat.succ_mul,Nat.add_comm]
  have whole : (options keys).length = keys.length + 1 := by simp [options]
  rw [←whole]
  unfold candidates
  apply fixed
  intro i
  apply fixed
  intro j
  rfl

theorem mem_candidate {keys : List ι} {b : Ban ι} :
    b ∈ candidates keys ↔ b.left ∈ options keys ∧ b.right ∈ options keys := by
  rcases b with ⟨i,j,r,s⟩
  cases r <;> cases s <;> simp [candidates]

def OnKeys (keys : List ι) (v w : Assignment ι) := ∀ i ∈ keys, v i = w i

theorem OnKeys.mem {keys : List ι} {v w : Assignment ι}
    (h : OnKeys keys v w) {i : Option ι} (hi : i ∈ options keys) :
    lookup v i = lookup w i := by
  cases i with
  | none => rfl
  | some i => exact h i (by simpa [options] using hi)

theorem enumerate_full [DecidableEq ι] (keys : List ι) (v : Assignment ι) :
    ∃ w ∈ enumerate keys, OnKeys keys w v := by
  induction keys with
  | nil => exact ⟨_,List.mem_cons_self,by simp [OnKeys]⟩
  | cons i s ih =>
    obtain ⟨w,hw,h⟩ := ih
    refine ⟨update i (v i) w,List.mem_flatMap.mpr ⟨w,hw,?_⟩,?_⟩
    · cases v i <;> simp
    · intro j hj
      by_cases e : i=j
      · simp [update,e]
      · have ne : j ≠ i := Ne.symm e
        simpa [update,e] using h j (by simpa [ne] using hj)

/-- The word predicate depends only on the selected keys. -/
def Uses (keys : List ι) (f : Assignment ι → Bool) : Prop :=
  ∀ v w, OnKeys keys v w → f v = f w

theorem compile_iff [DecidableEq ι] {keys : List ι} {f : Assignment ι → Bool}
    (localData : Uses keys f) (binary : Binary (fun z => f z = true)) (z : Assignment ι) :
    check (compile keys f) z = true ↔ f z = true := by
  rw [check,List.all_eq_true]
  constructor
  · intro pass
    apply binary z
    intro i j
    let move (k : Option ι) := if k ∈ options keys then k else none
    have member (k) : move k ∈ options keys := by
      unfold move
      split
      · assumption
      · simp [options]
    let b : Ban ι := ⟨move i,move j,lookup z (move i),lookup z (move j)⟩
    have test : b ∈ candidates keys := mem_candidate.mpr ⟨member _,member _⟩
    have good : ∃ w ∈ enumerate keys, f w = true ∧ ¬ b.holds w := by
      by_contra hn
      have listed : b ∈ compile keys f := by
        refine List.mem_filter.mpr ⟨test,List.all_eq_true.mpr ?_⟩
        intro w hw
        obtain ⟨hw,h⟩ := List.mem_filter.mp hw
        exact (b.allows_iff w).mpr (by
          by_contra bad
          exact hn ⟨w,hw,h,bad⟩)
      exact ((b.allows_iff z).mp (pass b listed)).elim (fun e => e rfl) (fun e => e rfl)
    obtain ⟨w,_,hw,e⟩ := good
    let v : Assignment ι := fun k => if k ∈ keys then w k else z k
    have agree : OnKeys keys v w := fun k hk => if_pos hk
    have read (k : Option ι) (h : lookup w (move k) = lookup z (move k)) :
        lookup v k = lookup z k := by
      cases k with
      | none => rfl
      | some k =>
        by_cases hk : k ∈ keys
        · simpa [v,move,lookup,options,hk] using h
        · simp [lookup,v,hk]
    exact ⟨v,(localData _ _ agree).trans hw,read i (by
      by_contra h
      exact e (.inl h)),read j (by
      by_contra h
      exact e (.inr h))⟩
  · intro hz b hb
    obtain ⟨w,hw,agree⟩ := enumerate_full keys z
    obtain ⟨test,mem⟩ := List.mem_filter.mp hb
    have fw := (localData w z agree).trans hz
    obtain ⟨i,j⟩ := mem_candidate.mp test
    have good := List.all_eq_true.mp mem w (List.mem_filter.mpr ⟨hw,fw⟩)
    simpa only [Ban.allows,agree.mem i,agree.mem j] using good

end PalletLoading.Cells
