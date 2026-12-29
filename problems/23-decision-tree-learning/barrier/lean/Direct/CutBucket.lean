import Direct.CutBatch

/-!
# Deterministic estimates by joint transcripts

Rows are indexed by a finite type, so equal sampled words retain their multiplicity.
A transcript stops at either a resolved leaf or an unresolved cell. On an unresolved
cell both event masses lie between zero and its true mass plus one discrepancy.
This charges only the true tail, including when the two observation laws disagree
off the read coordinates.
-/

open Finset
open scoped Classical
noncomputable section
namespace Direct.Cut.Bucket
open Direct.Budget

set_option maxHeartbeats 850000

variable {I J : Type}

def Near (x y e : ℕ) := x ≤ y + e ∧ y ≤ x + e

theorem Near.weaken {x y e e' : ℕ} (h : Near x y e) (m : e ≤ e') : Near x y e' :=
  ⟨h.1.trans (Nat.add_le_add_left m y), h.2.trans (Nat.add_le_add_left m x)⟩

theorem Near.plus {x y e x' y' e' : ℕ} (h : Near x y e) (g : Near x' y' e') :
    Near (x+x') (y+y') (e+e') := by
  unfold Near at *
  omega

def records [Fintype J] (E : Set J) := univ.filter (· ∈ E)

@[simp] theorem mem_records [Fintype J] {E : Set J} {j : J} :
    j ∈ records E ↔ j ∈ E := by simp [records]

def count [Fintype J] (E : Set J) : ℕ := (records E).card

theorem count_le [Fintype J] {E F : Set J} (p : E ⊆ F) : count E ≤ count F := by
  apply card_le_card
  intro i hi
  exact mem_records.mpr (p (mem_records.mp hi))

@[simp] theorem count_empty [Fintype J] : count (∅ : Set J) = 0 := by
  simp [count,records]

/-- An empty cell or a subcube with all pins in S. -/
def Cell (S : Finset I) (C : Set (Word I)) : Prop :=
  C = ∅ ∨ ∃ P ⊆ S, ∃ z, C = box P z

variable [DecidableEq I] {S : Finset I} {C A E : Set (Word I)} {F : Set J}
  {X : J → Word I} {i : I} {s k e m n : ℕ}

theorem Cell.side (h : Cell S C) (hi : i ∈ S) (b : Bool) : Cell S (face C i b) := by
  rcases h with rfl|⟨P,small,z,rfl⟩
  · left
    ext x
    simp [face]
  by_cases j : i ∈ P
  · by_cases v : z i = b
    · right
      refine ⟨P,small,z,?_⟩
      ext x
      exact ⟨fun h => h.1, fun h => ⟨h,(member.mp h i j).trans v⟩⟩
    · left
      apply Set.eq_empty_of_forall_not_mem
      intro x hx
      exact v ((member.mp hx.1 i j).symm.trans hx.2)
  · right
    refine ⟨insert i P,insert_subset hi small,Function.update z i b,?_⟩
    rw [box,box,add_pin j]
    ext x
    simp [face,box,fixOn,and_comm]

/-- A joint transcript certifies a uniform event E and sampled event F.
It may abandon a cell only when the whole cell lies in A. -/
inductive Transcript (X : J → Word I) (S : Finset I) (A E : Set (Word I)) (F : Set J) :
    Set (Word I) → ℕ → Prop
  | known {C m} (pos : 0 < m) (p : Prop)
      (exactLaw : ∀ x ∈ C, x ∈ E ↔ p)
      (rowLaw : ∀ j, X j ∈ C → (j ∈ F ↔ p)) : Transcript X S A E F C m
  | unknown {C m} (pos : 0 < m) (covered : C ⊆ A) : Transcript X S A E F C m
  | branch {C i m n} (hi : i ∈ S)
      (lo : Transcript X S A E F (face C i false) m)
      (up : Transcript X S A E F (face C i true) n) :
      Transcript X S A E F C (m+n)

section
variable [Fintype I] [Fintype J]

/-- The input hypothesis required of a single row. -/
def FlatCounts (X : J → Word I) (S : Finset I) (s k e : ℕ) : Prop :=
  ∀ P ⊆ S, ∀ z, Near (s * count (X ⁻¹' box P z)) (k * mass (box P z)) e

theorem FlatCounts.onCell (rows : FlatCounts X S s k e) (h : Cell S C) :
    Near (s * count (X ⁻¹' C)) (k * mass C) e := by
  rcases h with rfl|⟨P,u,z,rfl⟩
  · simp [Near,mass,points]
  exact rows P u z

theorem cells_mass (C E : Set (Word I)) (i : I) :
    mass (face C i false ∩ E) + mass (face C i true ∩ E) = mass (C ∩ E) := by
  have h (b : Bool) : face C i b ∩ E = face (C ∩ E) i b := by
    ext x
    simp [face,and_assoc,and_left_comm,and_comm]
  rw [h,h]
  exact partition _ i false

omit [Fintype I] [DecidableEq I] in
theorem cells_count (X : J → Word I) (C : Set (Word I)) (F : Set J) (i : I) :
    count ((X ⁻¹' face C i false) ∩ F) + count ((X ⁻¹' face C i true) ∩ F) =
    count ((X ⁻¹' C) ∩ F) := by
  let R (b : Bool) := records ((X ⁻¹' face C i b) ∩ F)
  have dis : Disjoint (R false) (R true) := by
    apply disjoint_left.mpr
    intro j f t
    have bad : false = true := (mem_records.mp f).1.2.symm.trans (mem_records.mp t).1.2
    contradiction
  have h : R false ∪ R true = records ((X ⁻¹' C) ∩ F) := by
    ext j
    cases v : X j i <;> simp [R,face,v]
  exact (card_union_of_disjoint dis).symm.trans (congrArg Finset.card h)

/-- There is one discrepancy charge per cell, and one true-law charge for
each word left unresolved. -/
theorem Transcript.bound (t : Transcript X S A E F C m)
    (rows : FlatCounts X S s k e) (h : Cell S C) :
    Near (s * count ((X ⁻¹' C) ∩ F)) (k * mass (C ∩ E)) (m*e + k * mass (C ∩ A)) := by
  induction t with
  | @known C m pos p truth seen =>
    by_cases v : p
    · have a : C ∩ E = C :=
        Set.inter_eq_self_of_subset_left (fun x u => (truth x u).mpr v)
      have b : (X ⁻¹' C) ∩ F = X ⁻¹' C :=
        Set.inter_eq_self_of_subset_left (fun j u => (seen j u).mpr v)
      rw [a,b]
      exact (rows.onCell h).weaken ((Nat.le_mul_of_pos_left e pos).trans (Nat.le_add_right ..))
    · have a : C ∩ E = ∅ :=
        Set.eq_empty_of_forall_not_mem fun x u => v ((truth x u.1).mp u.2)
      have b : (X ⁻¹' C) ∩ F = ∅ :=
        Set.eq_empty_of_forall_not_mem fun j u => v ((seen j u.1).mp u.2)
      simp [a,b,Near,mass,points]
  | @unknown C m pos sub =>
    rw [Set.inter_eq_self_of_subset_left sub]
    have a := (Nat.mul_le_mul_left s (count_le
      (Set.inter_subset_left (s := X ⁻¹' C) (t := F)))).trans (rows.onCell h).1
    have b := Nat.mul_le_mul_left k (mass_le (Set.inter_subset_left (s := C) (t := E)))
    have c := Nat.le_mul_of_pos_left e pos
    unfold Near
    omega
  | @branch C i m n hi _ _ low high =>
    have a := (low (h.side hi false)).plus (high (h.side hi true))
    rw [← Nat.mul_add, cells_count, ← Nat.mul_add, cells_mass,
      add_add_add_comm, ← Nat.add_mul, ← Nat.mul_add, cells_mass] at a
    exact a

end

/-- Use a tree as the first part of a transcript. The continuation may depend
on the cell and on the resolved answer. The observed word only needs to agree
on tests that occur before the depth limit. -/
theorem inspect (t : Budget.Tree I) (d : ℕ) (Y : J → Word I) (pos : 0 < n)
    (used : keys (prune d t) ⊆ S)
    (agree : ∀ j, ∀ i ∈ keys (prune d t), Y j i = X j i)
    (abandon : C ∩ deep d t ⊆ A)
    (next : ∀ D ⊆ C, ∀ b, (∀ x ∈ D, t.read x = b) →
      (∀ j, X j ∈ D → t.read (Y j) = b) → Transcript X S A E F D n) :
    Transcript X S A E F C ((prune d t).volume * n) := by
  induction d generalizing t C with
  | zero =>
    rw [prune,Budget.Tree.volume,one_mul]
    exact .unknown pos (fun x h => abandon ⟨h,Set.mem_univ x⟩)
  | succ d ih =>
    cases t with
    | leaf b =>
      rw [prune,Budget.Tree.volume,one_mul]
      exact next C Set.Subset.rfl b (fun _ _ => rfl) (fun _ _ => rfl)
    | ask i l r =>
      rw [prune,keys] at used agree
      rw [prune,Budget.Tree.volume,Nat.add_mul]
      have ei := fun j => agree j i (mem_insert_self ..)
      refine .branch (used (mem_insert_self ..)) ?_ ?_
      · apply ih l (fun _ m => used (mem_insert_of_mem (mem_union_left _ m)))
          (fun j _ m => agree j _ (mem_insert_of_mem (mem_union_left _ m)))
        · intro x h
          exact abandon ⟨h.1.1,by simpa [deep,h.1.2] using h.2⟩
        · intro D sub b real obs
          apply next D (fun x h => (sub h).1) b
          · intro x h
            simpa [Budget.Tree.read,(sub h).2] using real x h
          · intro j h
            simpa [Budget.Tree.read,ei j,(sub h).2] using obs j h
      · apply ih r (fun _ m => used (mem_insert_of_mem (mem_union_right _ m)))
          (fun j _ m => agree j _ (mem_insert_of_mem (mem_union_right _ m)))
        · intro x h
          exact abandon ⟨h.1.1,by simpa [deep,h.1.2] using h.2⟩
        · intro D sub b real obs
          apply next D (fun x h => (sub h).1) b
          · intro x h
            simpa [Budget.Tree.read,(sub h).2] using real x h
          · intro j h
            simpa [Budget.Tree.read,ei j,(sub h).2] using obs j h

end Direct.Cut.Bucket
end

/-! A single deterministic bucket row supplies both statistics on every
conditioning cell for which its map is injective on the required names. -/

open Finset
open scoped Classical
noncomputable section
namespace Direct.Cut.Bucket
open Direct.Budget

set_option maxHeartbeats 850000

variable {I J : Type} [DecidableEq I]

def flip (i : I) (x : Word I) := Function.update x i (!(x i))

@[simp] theorem flip_twice (i : I) (x : Word I) : flip i (flip i x) = x := by
  simp [flip, Function.update_idem, Function.update_eq_self]

/-- Swap the branches at every test of the flipped coordinate. -/
def turn (i : I) : Budget.Tree I → Budget.Tree I
  | .leaf b => .leaf b
  | .ask j l r =>
    if j = i then .ask j (turn i r) (turn i l) else .ask j (turn i l) (turn i r)

theorem turn_read (i : I) (t : Budget.Tree I) (x : Word I) :
    (turn i t).read x = t.read (flip i x) := by
  induction t with
  | leaf => rfl
  | ask j l r lo hi =>
    by_cases p : j = i
    · subst j
      cases h : x i <;> simp [turn,Budget.Tree.read,lo,hi,flip,h]
    · simp [turn,Budget.Tree.read,p,lo,hi,flip,Function.update_of_ne]

theorem turn_volume (i : I) (d : ℕ) (t : Budget.Tree I) :
    (prune d (turn i t)).volume = (prune d t).volume := by
  induction d generalizing t with
  | zero => rfl
  | succ d ih =>
    cases t with
    | leaf => rfl
    | ask j l r =>
      by_cases p : j = i <;> simp [turn,p,prune,Budget.Tree.volume,ih,Nat.add_comm]

theorem turn_keys (i : I) (d : ℕ) (t : Budget.Tree I) :
    keys (prune d (turn i t)) = keys (prune d t) := by
  induction d generalizing t with
  | zero => rfl
  | succ d ih =>
    cases t with
    | leaf => rfl
    | ask j l r =>
      by_cases p : j = i <;> simp [turn,p,prune,keys,ih,union_comm]

theorem turn_deep (i : I) (d : ℕ) (t : Budget.Tree I) (x : Word I) :
    x ∈ deep d (turn i t) ↔ flip i x ∈ deep d t := by
  induction d generalizing t with
  | zero => rfl
  | succ d ih =>
    cases t with
    | leaf => rfl
    | ask j l r =>
      by_cases p : j = i
      · subst j
        cases h : x i <;> simp [turn,deep,ih,flip,h]
      · simp [turn,p,deep,ih,flip,Function.update_of_ne]

variable [Fintype I] [Fintype J]

omit [Fintype J] in
theorem turn_mass (i : I) (d : ℕ) (t : Budget.Tree I) :
    mass (deep d (turn i t)) = mass (deep d t) := by
  unfold mass
  refine card_bij' (fun x _ => flip i x) (fun x _ => flip i x) ?_ ?_
    (fun x _ => flip_twice i x) (fun x _ => flip_twice i x)
  · exact fun x h => in_points.mpr ((turn_deep i d t x).mp (in_points.mp h))
  · intro x h
    apply in_points.mpr
    rw [turn_deep,flip_twice]
    exact in_points.mp h

variable {S : Finset I} {C : Set (Word I)} {X : J → Word I}
  {s k e : ℕ}

/-- Joint label error on a face. The label b is the proposed leaf answer. -/
theorem label_row (t : Budget.Tree I) (d : ℕ) (b : Bool)
    (used : keys (prune d t) ⊆ S) (rows : FlatCounts X S s k e) (h : Cell S C) :
    Near (s * count {j | X j ∈ C ∧ t.read (X j) ≠ b})
      (k * err t.read (fun _ => b) C) ((prune d t).volume*e + k * mass (deep d t)) := by
  have tr : Transcript X S (deep d t) {x | t.read x ≠ b} {j | t.read (X j) ≠ b}
      C ((prune d t).volume * 1) := by
    apply inspect t d X (by decide) used (fun _ _ _ => rfl) Set.inter_subset_right
    intro D _ a exactLaw rowLaw
    apply Transcript.known (by decide) (a ≠ b)
    · intro x hx
      exact not_congr (congrArg (· = b) (exactLaw x hx) |> Iff.of_eq)
    · intro j hj
      exact not_congr (congrArg (· = b) (rowLaw j hj) |> Iff.of_eq)
  rw [Nat.mul_one] at tr
  exact (tr.bound rows h).weaken
    (Nat.add_le_add_left (Nat.mul_le_mul_left k (mass_le Set.inter_subset_right)) _)

/-- Disagreement on a face. Y contains the actually queried second words.
Only the tests before depth d must match the ideal flip of X. -/
theorem edge_row (t : Budget.Tree I) (d : ℕ) (i : I) (Y : J → Word I)
    (used : keys (prune d t) ⊆ S) (rows : FlatCounts X S s k e) (h : Cell S C)
    (matchFlip : ∀ j, ∀ a ∈ keys (prune d t), Y j a = flip i (X j) a) :
    Near (s * count {j | X j ∈ C ∧ t.read (X j) ≠ t.read (Y j)})
      (k * mass (C ∩ switched t.read i)) ((prune d t).volume^2*e + 2*(k*mass (deep d t))) := by
  let A := deep d t ∪ deep d (turn i t)
  let Z := fun j => flip i (Y j)
  have pos : 0 < (prune d (turn i t)).volume :=
    lt_of_le_of_lt (Nat.zero_le _) (keys_volume _)
  have zmatch : ∀ j, ∀ a ∈ keys (prune d (turn i t)), Z j a = X j a := by
    rw [turn_keys]
    intro j a ha
    have u := matchFlip j a ha
    by_cases v : a = i
    · subst a
      simp [Z,flip,u]
    · simpa [Z,flip,Function.update_of_ne,v] using u
  have tr : Transcript X S A (switched t.read i) {j | t.read (X j) ≠ t.read (Y j)}
      C ((prune d t).volume * (prune d (turn i t)).volume) := by
    apply inspect t d X pos used (fun _ _ _ => rfl) (fun _ u => Or.inl u.2)
    intro D _ b real1 obs1
    rw [← Nat.mul_one (prune d (turn i t)).volume]
    apply inspect (turn i t) d Z (by decide) (by rw [turn_keys]; exact used)
      zmatch (fun _ u => Or.inr u.2)
    intro H sub c real2 obs2
    apply Transcript.known (by decide) (b ≠ c)
    · intro x hx
      change (t.read x ≠ t.read (flip i x)) ↔ _
      rw [real1 x (sub hx),← turn_read,real2 x hx]
    · intro j hj
      have u := obs2 j hj
      rw [turn_read,show Z j = flip i (Y j) from rfl,flip_twice] at u
      change (t.read (X j) ≠ t.read (Y j)) ↔ _
      rw [obs1 j (sub hj),u]
  rw [turn_volume,← pow_two] at tr
  have a : mass (C ∩ A) ≤ mass (deep d t) + mass (deep d (turn i t)) :=
    cover_mass Set.inter_subset_right
  rw [turn_mass] at a
  refine (tr.bound rows h).weaken (Nat.add_le_add_left ?_ _)
  rw [two_mul,← Nat.mul_add]
  exact Nat.mul_le_mul_left k a

end Direct.Cut.Bucket
end

/-! The lower median, independently per statistic, with repeated map and
sample indices retained. A subcube discrepancy bound on the bucket words
transfers to all pins on which the row is injective. -/

open Finset
open scoped Classical
noncomputable section
namespace Direct.Cut.Bucket
open Direct.Budget

set_option maxHeartbeats 850000

variable {I J B L : Type} [Fintype L]

def Majority (p : L → Prop) := Fintype.card L < 2 * count {l | p l}

def Threshold (a : L → ℕ) (v : ℕ) := Fintype.card L ≤ 2 * count {l | a l ≤ v}

theorem threshold_exists (a : L → ℕ) : ∃ v, Threshold a v := by
  refine ⟨∑ j, a j, ?_⟩
  have u : {l | a l ≤ ∑ j, a j} = Set.univ := by
    apply Set.eq_univ_of_forall
    exact fun l => single_le_sum (f := a) (fun _ _ => Nat.zero_le _) (mem_univ l)
  rw [Threshold,u]
  simp [count,records,two_mul]

/-- For an even number of rows choose the smaller middle value. -/
def median (a : L → ℕ) := Nat.find (threshold_exists a)

theorem median_near {p : L → Prop} {a : L → ℕ} {v e : ℕ}
    (many : Majority p) (hits : ∀ l, p l → Near (a l) v e) : Near (median a) v e := by
  have spec : Threshold a (median a) := Nat.find_spec (threshold_exists a)
  unfold Majority at many
  constructor
  · apply Nat.find_min' (threshold_exists a)
    exact many.le.trans (Nat.mul_le_mul_left 2
      (count_le fun l h => (hits l h).1))
  · by_contra! bad
    let U := records {l | p l}
    let V := records {l | a l ≤ median a}
    have dis : Disjoint U V := by
      apply disjoint_left.mpr
      intro l hu hv
      have r := (hits l (mem_records.mp hu)).2
      have s := (mem_records (j := l) (E := {i | a i ≤ median a})).mp hv
      change a l ≤ median a at s
      omega
    have u : U.card + V.card ≤ Fintype.card L := by
      rw [← card_union_of_disjoint dis]
      exact card_le_univ _
    change Fintype.card L < 2 * U.card at many
    change Fintype.card L ≤ 2 * V.card at spec
    omega

variable [Fintype J] [DecidableEq B]

/-- Row counts on every subcube fit the bias budget e. This is the
denominator-cleared version of the usual subcube discrepancy inequality. -/
def CubeBias (base : J → Word B) (s e : ℕ) :=
  ∀ P : Finset B, ∀ z, Near (2^P.card * (s * count (base ⁻¹' box P z)))
    (s * Fintype.card J) (2^P.card * e)

def lift (h : I → B) (y : Word B) : Word I := fun i => y (h i)

def Separates (H : L → I → B) (u : ℕ) :=
  ∀ S : Finset I, S.card ≤ u → Majority fun l => Set.InjOn (H l) (S : Set I)

variable [Fintype I] [DecidableEq I] {S : Finset I}
  {base : J → Word B} {H : L → I → B} {h : I → B} {s k e u : ℕ}

omit [Fintype I] [DecidableEq I] [Fintype J] in
theorem box_pullback (inj : Set.InjOn h (S : Set I)) {P : Finset I} (p : P ⊆ S)
    (z : Word I) (base : J → Word B) :
    ∃ w, (fun j => lift h (base j)) ⁻¹' box P z = base ⁻¹' box (P.image h) w := by
  let w : Word B := fun b =>
    if hb : ∃ i ∈ P, h i = b then z hb.choose else false
  have good (i : I) (hi : i ∈ P) : w (h i) = z i := by
    have x : ∃ j ∈ P, h j = h i := ⟨i,hi,rfl⟩
    dsimp only [w]
    rw [dif_pos x,inj (p x.choose_spec.1) (p hi) x.choose_spec.2]
  refine ⟨w,?_⟩
  ext j
  rw [Set.mem_preimage,Set.mem_preimage,member,member]
  constructor
  · intro hz b hb
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hb
    exact (hz i hi).trans (good i hi).symm
  · intro hw i hi
    exact (hw (h i) (mem_image_of_mem h hi)).trans (good i hi)

theorem lifted_counts (bias : CubeBias base s e) (unit : s * Fintype.card J = k * space I)
    (inj : Set.InjOn h (S : Set I)) :
    FlatCounts (fun j => lift h (base j)) S s k e := by
  intro P p z
  obtain ⟨w,back⟩ := box_pullback inj p z base
  have card : (P.image h).card = P.card :=
    card_image_iff.mpr (fun _ a _ b => inj (p a) (p b))
  have bound := bias (P.image h) w
  rw [card,← back,unit,← cube_size P z,Nat.mul_left_comm k (2^P.card)] at bound
  have pos : 0 < (2:ℕ)^P.card := by positivity
  unfold Near at *
  rw [← Nat.mul_add,← Nat.mul_add] at bound
  exact ⟨Nat.le_of_mul_le_mul_left bound.1 pos,Nat.le_of_mul_le_mul_left bound.2 pos⟩

/-- Each term is the scaled number of errors of a constant predictor.
The median is computed anew for each requested face and proposed label. -/
def labels (H : L → I → B) (base : J → Word B) (s : ℕ) (f : Word I → Bool) :
    Scores I := fun C b =>
  median (fun l => s * count {j | lift (H l) (base j) ∈ C ∧ f (lift (H l) (base j)) ≠ b})

/-- Count a disagreement only when the original word lies in C.
This also covers the joint statistic needed for a conditional influence. -/
def edges (H : L → I → B) (base : J → Word B) (s : ℕ) (f : Word I → Bool) :
    Measure I := fun C i =>
  median (fun l => s * count {j | lift (H l) (base j) ∈ C ∧
    f (lift (H l) (base j)) ≠ f (lift (H l) (flip (H l i) (base j)))})

theorem median_label (maps : Separates H u) (bias : CubeBias base s e)
    (unit : s * Fintype.card J = k * space I) (t : Budget.Tree I) (d : ℕ)
    (P : Finset I) (z : Word I) (b : Bool)
    (small : (keys (prune d t)).card + P.card ≤ u) :
    Near (labels H base s t.read (box P z) b) (k * err t.read (fun _ => b) (box P z))
      ((prune d t).volume*e + k*mass (deep d t)) := by
  let S := keys (prune d t) ∪ P
  apply median_near (maps S ((card_union_le _ _).trans small))
  intro l inj
  exact label_row t d b subset_union_left (lifted_counts bias unit inj)
    (Or.inr ⟨P,subset_union_right,z,rfl⟩)

theorem median_edge (maps : Separates H u) (bias : CubeBias base s e)
    (unit : s * Fintype.card J = k * space I) (t : Budget.Tree I) (d : ℕ)
    (P : Finset I) (z : Word I) (i : I)
    (small : (keys (prune d t)).card + P.card + 1 ≤ u) :
    Near (edges H base s t.read (box P z) i) (k * mass (box P z ∩ switched t.read i))
      ((prune d t).volume^2*e + 2*(k*mass (deep d t))) := by
  let S := insert i (keys (prune d t) ∪ P)
  have used : keys (prune d t) ⊆ S := fun _ m => mem_insert_of_mem (mem_union_left _ m)
  have pins : P ⊆ S := fun _ m => mem_insert_of_mem (mem_union_right _ m)
  have size : S.card ≤ u := (card_insert_le ..).trans
    ((Nat.add_le_add_right (card_union_le ..) 1).trans small)
  apply median_near (maps S size)
  intro l inj
  apply edge_row t d i (fun j => lift (H l) (flip (H l i) (base j))) used
    (lifted_counts bias unit inj) (Or.inr ⟨P,pins,z,rfl⟩)
  intro j a ha
  by_cases m : a = i
  · subst a
    simp [lift,flip]
  · have p : H l a ≠ H l i := fun q => m (inj (used ha) (mem_insert_self ..) q)
    simp [lift,flip,p,m,Function.update_of_ne]

end Direct.Cut.Bucket
end

/-! The deterministic estimates imply the existing rank-search conclusion,
with no accuracy hypothesis on a supplied table. -/

open Finset
open scoped Classical
noncomputable section
namespace Direct.Cut.Bucket
open Direct.Budget

set_option maxHeartbeats 850000

theorem tail_quarter {r l d T : ℕ} (hd : d = 3*(r+l)) (ht : T = 32*d) (pd : 0 < d) :
    32 * 2^d * 2^l * (profile T r)^2 * 4 < 2^T := by
  have h : 128 * 2^d * 2^l * 64^r < 2^(16*d) := by
    rw [show (128:ℕ) = 2^7 from by decide,show (64:ℕ) = 2^6 from by decide,
        ← pow_mul,← pow_add,← pow_add,← pow_add]
    exact Nat.pow_lt_pow_right (by decide) (by omega)
  have w := Nat.pow_le_pow_left (support_bound T r) 2
  have u : 64^T * (profile T r)^2 ≤ 64^r * 81^T := by
    rw [mul_pow,mul_pow,← pow_mul,← pow_mul,← pow_mul,
      Nat.mul_comm T 2,Nat.mul_comm r 2,pow_mul,pow_mul,pow_mul] at w
    exact w
  apply Nat.lt_of_mul_lt_mul_left (a := 64^T)
  calc
    _ = 128 * 2^d * 2^l * (64^T * (profile T r)^2) := by ring
    _ ≤ 128 * 2^d * 2^l * (64^r * 81^T) := Nat.mul_le_mul_left _ u
    _ = (128 * 2^d * 2^l * 64^r) * 81^T := by ring
    _ < 2^(16*d) * 81^T := Nat.mul_lt_mul_of_pos_right h (by positivity)
    _ = (2*81^2)^(16*d) := by rw [mul_pow,← pow_mul,show 2*(16*d) = T by omega]
    _ ≤ (128^2)^(16*d) := Nat.pow_le_pow_left (by decide) _
    _ = (64:ℕ)^T * 2^T := by rw [← pow_mul,show 2*(16*d) = T by omega,← mul_pow,show (64:ℕ)*2 = 128 by decide]

variable {I J B L : Type} [Fintype I] [DecidableEq I]
  {s k e q r d l T : ℕ}

theorem small_unknown (hd : d = 3*(r+l)) (ht : T = 32*d) (pd : 0 < d) (pq : 0 < q)
    (den : 32 * 2^d * 2^l * profile T r * q = k * space I)
    (t : Budget.Tree I) (fr : t.fresh) (cap : t.rank ≤ r) :
    4 * (k * mass (deep T t)) < q := by
  apply Nat.lt_of_mul_lt_mul_left (a := 2^T)
  calc
    _ = 4*k*(2^T * mass (deep T t)) := by ring
    _ ≤ 4*k*(profile T r * space I) := Nat.mul_le_mul_left _ (total_deep T r t fr cap)
    _ = 4*profile T r*(k*space I) := by ring
    _ = (32 * 2^d * 2^l * (profile T r)^2 * 4)*q := by rw [← den]; ring
    _ < _ := Nat.mul_lt_mul_of_pos_right (tail_quarter hd ht pd) pq

theorem accurate_boxes {f : Word I → Bool} {W : Scores I} {a : ℕ}
    (tab : ∀ P : Finset I, P.card ≤ d → ∀ z b,
      Near (W (box P z) b) (k * err f (fun _ => b) (box P z)) a)
    (S : Finset I) : accurate W f k a d S Set.univ := by
  suffices run : ∀ j (P S : Finset I) (z : Word I), P.card + j ≤ d →
      Disjoint P S → accurate W f k a j S (box P z) by
    simpa [box] using run d ∅ S (fun _ => false) (by simp) (by simp)
  intro j
  induction j with
  | zero => exact fun _ _ _ _ _ => trivial
  | succ j ih =>
    intro P S z left free
    rw [accurate]
    refine ⟨tab P (by omega) z,?_⟩
    intro i hi b
    have fresh : i ∉ P := fun h => disjoint_left.mp free h hi
    have update : face (box P z) i b = box (insert i P) (Function.update z i b) := by
      rw [box,box,add_pin fresh]
      ext x
      simp [face,fixOn,and_comm]
    rw [update]
    apply ih
    · rw [card_insert_of_not_mem fresh]
      omega
    · apply disjoint_left.mpr
      intro a ha hb
      rcases mem_insert.mp ha with same|mem
      · exact (mem_erase.mp hb).1 same
      · exact disjoint_left.mp free mem (mem_erase.mp hb).2

variable [Fintype J] [DecidableEq B] [Fintype L]
  {base : J → Word B} {H : L → I → B}

/-- Both accuracy conditions hold for this same batch of observations.
The set of good rows can differ between statistics. -/
theorem bucket_tables (hd : d = 3*(r+l)) (ht : T = 32*d) (pd : 0 < d) (pq : 0 < q)
    (den : 32 * 2^d * 2^l * profile T r * q = k * space I)
    (maps : Separates H (profile T r + d)) (bias : CubeBias base s e)
    (unit : s * Fintype.card J = k * space I)
    (fine : 2 * ((profile T r)^2 * e) ≤ q)
    (t : Budget.Tree I) (fr : t.fresh) (cap : t.rank ≤ r) :
    estimates (edges H base s t.read Set.univ) t.read k q ∧
    ∀ S, accurate (labels H base s t.read) t.read k (8*profile T r*q) d S Set.univ := by
  have tail := small_unknown hd ht pd pq den t fr cap
  have m := profile_pos T r
  have volume := pruned_size T r t cap
  have names := few_names T r t cap
  have pair := Nat.mul_le_mul_right e (Nat.pow_le_pow_left volume 2)
  have single : (prune T t).volume * e ≤ (profile T r)^2 * e := by
    rw [pow_two]
    exact Nat.mul_le_mul_right _ (volume.trans (Nat.le_mul_of_pos_right _ m))
  constructor
  · intro i
    have hit := median_edge maps bias unit t T ∅ (fun _ => false) i (by simp; omega)
    have near := hit.weaken (show (prune T t).volume^2 * e + 2*(k*mass (deep T t)) ≤ q by omega)
    simpa only [box,no_pins,Set.univ_inter,Near] using near
  · intro S
    apply accurate_boxes
    intro P size z b
    have hit := median_label maps bias unit t T P z b (by omega)
    have more : q ≤ 8*profile T r*q := Nat.le_mul_of_pos_left _ (by positivity)
    exact hit.weaken (by omega)

/-- A deterministic conditional guarantee from base-word subcube bias
and per-set injectivity, without a rank search oracle or score oracle. -/
theorem rank_from_buckets (hd : d = 3*(r+l)) (ht : T = 32*d) (pd : 0 < d)
    (pk : 0 < k) (pq : 0 < q)
    (den : 32 * 2^d * 2^l * profile T r * q = k * space I)
    (maps : Separates H (profile T r + d)) (bias : CubeBias base s e)
    (unit : s * Fintype.card J = k * space I)
    (fine : 2 * ((profile T r)^2 * e) ≤ q)
    (t : Budget.Tree I) (fr : t.fresh) (cap : t.rank ≤ r) :
    let keep := head (edges H base s t.read Set.univ) q
    keep.card < profile T r ∧
    ∃ u : Budget.Tree I,
      search (decideLeaf (labels H base s t.read) (8*profile T r*q)) d keep Set.univ r = some u ∧
      u.fresh ∧ u.only (· ∈ keep) ∧ u.rank ≤ r ∧ u.depth (fun _ => 1) ≤ d ∧
      2^l * err t.read u.read Set.univ ≤ 2 * space I := by
  obtain ⟨x,y⟩ := bucket_tables hd ht pd pq den maps bias unit fine t fr cap
  exact rank_error hd ht pd pk pq den t fr cap x (y _)

end Direct.Cut.Bucket
end

/-! A nonempty parity test bounds the discrepancy on every bucket subcube. -/

open Finset
open scoped Classical
noncomputable section
namespace Direct.Cut.Bucket

set_option maxHeartbeats 850000

variable {B J : Type}

def sign (b : Bool) : ℤ := if b then -1 else 1

def character (S : Finset B) (y : Word B) : ℤ := ∏ i ∈ S, sign (y i)

theorem abs_character (S : Finset B) (y : Word B) : |character S y| = 1 := by
  rw [character,Finset.abs_prod]
  apply Finset.prod_eq_one
  intro i _
  cases v : y i <;> simp [sign]

theorem character_expansion (P : Finset B) (z x : Word B) :
    ∑ U ∈ P.powerset, character U z * character U x =
      if x ∈ box P z then (2:ℤ)^P.card else 0 := by
  unfold character
  simp_rw [← Finset.prod_mul_distrib]
  rw [← Finset.prod_one_add]
  by_cases good : x ∈ box P z
  · rw [if_pos good]
    calc
      _ = ∏ _i ∈ P, (2:ℤ) := by
        apply prod_congr rfl
        intro i hi
        rw [member.mp good i hi]
        cases z i <;> decide
      _ = _ := prod_const _
  · rw [if_neg good]
    rw [member] at good
    push_neg at good
    obtain ⟨i,hi,ne⟩ := good
    apply Finset.prod_eq_zero hi
    cases a : z i <;> cases b : x i <;> simp [a,b] at ne <;> decide

variable [Fintype J]

/-- For each nonempty parity, the absolute signed sum, times s, is at
most e. In probability units the bias is at most e / (s |J|). -/
def ParityBias (base : J → Word B) (s e : ℕ) :=
  ∀ U : Finset B, U.Nonempty → |(s:ℤ) * ∑ j, character U (base j)| ≤ (e:ℤ)

theorem sum_character (base : J → Word B) (s : ℕ) (P : Finset B) (z : Word B) :
    ∑ U ∈ P.powerset, character U z * ((s:ℤ) * ∑ j, character U (base j)) =
      (2:ℤ)^P.card * ((s:ℤ) * (count (base ⁻¹' box P z) : ℤ)) := by
  calc
    _ = (s:ℤ) * ∑ U ∈ P.powerset, ∑ j, character U z * character U (base j) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro U _
      rw [← mul_sum]
      ring
    _ = (s:ℤ) * ∑ j, if base j ∈ box P z then (2:ℤ)^P.card else 0 := by
      rw [sum_comm]
      simp_rw [character_expansion]
    _ = _ := by
      rw [← Finset.sum_filter,sum_const,nsmul_eq_mul]
      have equality : univ.filter (fun j => base j ∈ box P z) =
          records (base ⁻¹' box P z) := by ext j; simp
      rw [equality,count]
      ring

theorem parity_to_cube [DecidableEq B] {base : J → Word B} {s e : ℕ}
    (bias : ParityBias base s e) : CubeBias base s e := by
  intro P z
  let term (U : Finset B) := character U z * ((s:ℤ) * ∑ j, character U (base j))
  let rest := P.powerset.erase ∅
  have contribution : ∑ U ∈ rest, term U =
      (2:ℤ)^P.card * ((s:ℤ) * (count (base ⁻¹' box P z) : ℤ)) -
      (s:ℤ) * (Fintype.card J:ℤ) := by
    have full : ∑ U ∈ P.powerset, term U =
        (2:ℤ)^P.card * ((s:ℤ) * (count (base ⁻¹' box P z) : ℤ)) :=
      sum_character base s P z
    rw [← Finset.add_sum_erase _ _ (show ∅ ∈ P.powerset by simp)] at full
    have zero : term ∅ = (s:ℤ) * (Fintype.card J:ℤ) := by simp [term,character]
    rw [zero] at full
    exact eq_sub_of_add_eq (by rw [add_comm]; exact full)
  have bound : |∑ U ∈ rest, term U| ≤ (2:ℤ)^P.card * (e:ℤ) := by
    calc
      _ ≤ ∑ U ∈ rest, |term U| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _U ∈ rest, (e:ℤ) := by
        apply sum_le_sum
        intro U hU
        dsimp only [term]
        rw [abs_mul,abs_character,one_mul]
        exact bias U (nonempty_iff_ne_empty.mpr (mem_erase.mp hU).1)
      _ ≤ _ := by
        rw [sum_const,nsmul_eq_mul]
        have c : rest.card ≤ 2^P.card :=
          (card_le_card (erase_subset _ _)).trans_eq (card_powerset P)
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast c) (by positivity)
  rw [contribution] at bound
  have natbound : |((2^P.card * (s * count (base ⁻¹' box P z)) : ℕ) : ℤ) -
      ((s * Fintype.card J : ℕ) : ℤ)| ≤ ((2^P.card * e : ℕ) : ℤ) := by
    push_cast
    exact bound
  rw [abs_le] at natbound
  unfold Near
  omega

end Direct.Cut.Bucket
end

/-! Pairwise collision bounds imply a per-statistic majority. Clear all
denominators to connect the batch hypotheses to uniform rank search. -/

open Finset
open scoped Classical
noncomputable section
namespace Direct.Cut.Bucket
open Direct.Budget

set_option maxHeartbeats 850000

variable {I B J L : Type} [Fintype L]

/-- The collision fraction of any distinct pair is at most 1 / (4u²).
The same bound is allowed at equality, as there is slack in the union bound. -/
def CollisionBound (H : L → I → B) (u : ℕ) :=
  ∀ i j, i ≠ j → 4*u^2 * count {l | H l i = H l j} ≤ Fintype.card L

theorem collisions_separate [Nonempty L] {H : L → I → B} {u : ℕ} (pu : 0 < u)
    (collisions : CollisionBound H u) : Separates H u := by
  intro S small
  let bad := fun p : I × I => records {l | p.1 ≠ p.2 ∧ H l p.1 = H l p.2}
  let pairs := S ×ˢ S
  let Bads := pairs.biUnion bad
  let Goods := records {l | Set.InjOn (H l) (S : Set I)}
  have union : (univ : Finset L) ⊆ Goods ∪ Bads := by
    intro l _
    by_cases v : l ∈ Bads
    · exact mem_union_right _ v
    · apply mem_union_left
      apply mem_records.mpr
      intro i hi j hj eq
      by_contra ne
      exact v (mem_biUnion.mpr ⟨(i,j),mem_product.mpr ⟨hi,hj⟩,mem_records.mpr ⟨ne,eq⟩⟩)
  have step : 4*u^2 * Bads.card ≤ u^2 * Fintype.card L := by
    calc
      _ ≤ 4*u^2 * ∑ p ∈ pairs, (bad p).card := Nat.mul_le_mul_left _ card_biUnion_le
      _ = ∑ p ∈ pairs, 4*u^2 * (bad p).card := mul_sum _ _ _
      _ ≤ ∑ _p ∈ pairs, Fintype.card L := by
        apply sum_le_sum
        rintro ⟨i,j⟩ _
        by_cases q : i = j
        · subst j
          simp [bad,records]
        · have eq : bad (i,j) = records {l | H l i = H l j} := by ext l; simp [bad,q]
          rw [eq]
          exact collisions i j q
      _ ≤ _ := by
        rw [sum_const,smul_eq_mul,show pairs.card = S.card * S.card from card_product S S,pow_two]
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul small small)
  have few : 4 * Bads.card ≤ Fintype.card L := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < u^2 by positivity)
    rw [← Nat.mul_assoc,Nat.mul_comm (u^2) 4]
    exact step
  have cover := (card_le_card union).trans (card_union_le _ _)
  rw [card_univ] at cover
  have pos : 0 < Fintype.card L := Fintype.card_pos
  change Fintype.card L < 2*Goods.card
  omega

variable [Fintype J] [DecidableEq B] [Fintype I] [DecidableEq I]

omit [DecidableEq B] in
theorem ParityBias.scale {base : J → Word B} {s e : ℕ} (bias : ParityBias base s e)
    (n : ℕ) : ParityBias base (s*n) (e*n) := by
  intro U h
  have x := mul_le_mul_of_nonneg_right (bias U h) (show (0:ℤ) ≤ n by positivity)
  push_cast
  rw [mul_right_comm,abs_mul,abs_of_nonneg (show (0:ℤ) ≤ n by positivity)]
  exact x

def resolution (d l M : ℕ) := 32 * 2^d * 2^l * M * (2*M^2)

/-- A deterministic finite batch. A row is a hash function. A base index
specifies a possibly repeated bucket word. Observations are precisely the
labels on its lift and its single-bucket flips. The hypotheses involve
only pair collisions, nonempty parities, and the target rank promise. -/
theorem deterministic [Nonempty J] [Nonempty L] {base : J → Word B} {H : L → I → B}
    {r d l T : ℕ} (hd : d = 3*(r+l)) (ht : T = 32*d) (pd : 0 < d)
    (collisions : CollisionBound H (profile T r + d))
    (bias : ParityBias base (resolution d l (profile T r)) (Fintype.card J))
    (t : Budget.Tree I) (fr : t.fresh) (cap : t.rank ≤ r) :
    let M := profile T r
    let s := resolution d l M * space I
    let q := 2*M^2 * Fintype.card J * space I
    let keep := head (edges H base s t.read Set.univ) q
    keep.card < M ∧
    ∃ u : Budget.Tree I,
      search (decideLeaf (labels H base s t.read) (8*M*q)) d keep Set.univ r = some u ∧
      u.fresh ∧ u.only (· ∈ keep) ∧ u.rank ≤ r ∧ u.depth (fun _ => 1) ≤ d ∧
      2^l * err t.read u.read Set.univ ≤ 2 * space I := by
  have pm : 0 < profile T r := profile_pos T r
  have pj : 0 < Fintype.card J := Fintype.card_pos
  have pn : 0 < space I := Fintype.card_pos
  have maps := collisions_separate (by positivity) collisions
  have row := parity_to_cube (bias.scale (space I))
  exact rank_from_buckets (k := resolution d l (profile T r) * Fintype.card J)
    hd ht pd (by unfold resolution; positivity) (by positivity)
    (by unfold resolution; ring) maps row (by ring) (by exact le_of_eq (by ring)) t fr cap

end Direct.Cut.Bucket

end
