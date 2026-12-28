import Direct.ProbePorts
import Direct.ProbeAux

/-! Deterministic recovery from local data. The first table is
partitioned into equal blocks. There is a separate received word
at each right vertex. Its entries need not be correct. The named
equalities are checked on the very same message as the masks. -/

open Finset Direct.Mix
open scoped Classical
noncomputable section
namespace Direct.Probe.Network
open Auxiliary

variable {R X V J K B Y A C I W M : Type} {h p l e u f g q : ℕ}
    [Fintype V] [Fintype J] [Fintype K] [Fintype R]
    [DecidableEq V] [DecidableEq B] [DecidableEq W]
    [Nonempty B] [Nonempty A] [Nonempty J] [Nonempty K] [Nonempty V] [Nonempty R]
    [Fintype X] [Nonempty X] [Fintype I] [Nonempty I] [Fintype C] [NeZero h]

variable (place : V × R ≃ X) (tab : C → X → A)
    (port : J → V ≃ V) (inner : J → (R → A) → B)
    (record : V → C → J → B) (outer : K → (J → B) → Y)

def word (x : V) (c : C) (t : R) := tab c (place (x,t))

def honest (x : V) (c : C) : Prop :=
  ∀ j, record (port j x) c j = inner j (word place tab x c)

omit [Nonempty V] [Nonempty X] [Nonempty A] [Fintype C] [DecidableEq V] in
theorem blocks (v : Fin (q+1) → C) (apart : Sieve.separated (far tab) v)
    (i j : Fin (q+1)) (ne : i ≠ j) :
    Fintype.card V ≤ 32*(opposed (fun x k => word place tab x (v k)) (i,j)).card := by
  let T := opposed (fun x k => word place tab x (v k)) (i,j)
  let L := diff univ (tab (v i)) (tab (v j))
  have incl : L ⊆ (T ×ˢ univ).image place := by
    intro a ha
    obtain ⟨⟨x,t⟩,rfl⟩ := place.surjective a
    refine mem_image.mpr ⟨(x,t),mem_product.mpr ⟨?_,mem_univ _⟩,rfl⟩
    refine mem_filter.mpr ⟨mem_univ x,?_⟩
    intro eq
    exact (mem_filter.mp ha).2 (congrFun eq t)
  have cap := (card_le_card incl).trans card_image_le
  rw [card_product,card_univ] at cap
  have compare : Fintype.card (V × R) ≤ 32*L.card := (Fintype.card_congr place).le.trans (apart i j ne)
  rw [Fintype.card_prod] at compare
  apply Nat.le_of_mul_le_mul_right _ (Fintype.card_pos (α := R))
  rw [mul_assoc 32]
  exact compare.trans (Nat.mul_le_mul_left 32 cap)

variable (code : M → X → A) (slots : V → M → J → B)
    (idx : M → C) (obey : W → M → Prop) (cert : X → Finset W)
    (stored : V → J → Finset W)

def checkRows (x : V) :=
  ((univ : Finset R).biUnion fun r => cert (place (x,r))) ∪
    ((univ : Finset J).biUnion fun j => stored (port j x) j)

def readRows (y : V) := (univ : Finset J).biUnion (stored y)

def localRows : V ⊕ (V × K) → Finset W :=
  Sum.elim (checkRows place port cert stored) (fun z => readRows stored z.1)

omit [Nonempty V] [Nonempty J] [Nonempty R] [Nonempty K]
    [DecidableEq V] [Fintype X] [Nonempty X] [Fintype V] [Fintype K] in
theorem local_size (h₁ : ∀ x, (cert x).card ≤ l) (h₂ : ∀ y j, (stored y j).card ≤ l)
    (z : V ⊕ (V × K)) : (localRows place port cert stored z).card ≤
      Fintype.card R*l + Fintype.card J*l := by
  cases z
  ·
    rename_i x
    apply (card_union_le _ _).trans
    apply Nat.add_le_add
    · simpa only [card_univ] using card_biUnion_le_card_mul univ (fun r => cert (place (x,r))) l (fun r _ => h₁ _)
    simpa only [card_univ] using card_biUnion_le_card_mul univ (fun j => stored (port j x) j) l (fun j _ => h₂ _ _)
  rename_i pair
  apply le_trans _ (Nat.le_add_left _ _)
  simpa only [card_univ] using card_biUnion_le_card_mul univ (stored pair.1) l (fun j _ => h₂ _ _)

omit [Fintype X] [Nonempty X] [Fintype C] [Nonempty V] [Fintype V] [Nonempty J]
    [Nonempty R] [DecidableEq V] [Nonempty A] [Nonempty B] [DecidableEq B] in
theorem check_transfer
    (first : ∀ m x, passes obey (cert x) m → code m x = tab (idx m) x)
    (aux : ∀ m y j, passes obey (stored y j) m → slots y m j = record y (idx m) j)
    (m : M) (x : V) (pass : passes obey (checkRows place port cert stored x) m)
    (valid : honest place code port inner slots x m) :
    honest place tab port inner record x (idx m) := by
  intro j
  have inside' : passes obey (stored (port j x) j) m := by
    intro i hi
    exact pass _ (mem_union_right _ (mem_biUnion.mpr ⟨j,mem_univ _,hi⟩))
  rw [← aux m _ j inside',valid j]
  apply congrArg (inner j)
  funext r
  apply first
  intro i hi
  exact pass _ (mem_union_left _ (mem_biUnion.mpr ⟨r,mem_univ _,hi⟩))

omit [Fintype C] [Nonempty V] [Fintype V] [Nonempty J] [Nonempty K]
    [Fintype K] [DecidableEq V] [Nonempty B] [DecidableEq B] in
theorem read_transfer
    (aux : ∀ m y j, passes obey (stored y j) m → slots y m j = record y (idx m) j)
    (m : M) (z : V × K) (pass : passes obey (readRows stored z.1) m) :
    symbols record outer z (idx m) = symbols slots outer z m := by
  apply congrArg (outer z.2)
  funext j
  symm
  apply aux
  intro i hi
  exact pass _ (mem_biUnion.mpr ⟨j,mem_univ _,hi⟩)

omit [Nonempty B] in
/-- The first table predicts symbols when the designated tests pass.
Each separate auxiliary entry comes with its own tests. A consistent
message at the final joint test then forces a clique in one common
list, even if the auxiliary table as a whole has errors. -/
theorem recover (F : Fin h → Pencil X I p)
    (column : Fin h → A → Fin h) (mask : Finset ((V × K) × Y))
    (large : 4 ≤ p) (distance : ∀ i, distanceOnLines (F i) code)
    (few : Fintype.card C < 2^e) (hu : 0 < u)
    (size : ∀ x, (cert x).card ≤ l) (len : ∀ y j, (stored y j).card ≤ l)
    (first : ∀ m x, passes obey (cert x) m → code m x = tab (idx m) x)
    (aux : ∀ m y j, passes obey (stored y j) m → slots y m j = record y (idx m) j)
    (cost : u*mask.card + 2*(Fintype.card (V × K)*(q+1)) ≤
      u*(Fintype.card (V × K)*(q+1)))
    (small : Loss inner (q+1) (1024*u) 1)
    (big : Loss outer (q+1) (1024*u) 1)
    (mix : Mixing port (q+1) (1024*u) 1)
    (room : g*(Fintype.card R*l + Fintype.card J*l) +
      q*((l+2*(e+e)*(p*l))+(l+2*(e+e)*(p*l))) ≤ f)
    (count : (1024*u)*e+u*e ≤ g) :
    ∃ L : Finset (Assignment h), L.card ≤ q ∧
      ∀ G, Extends G (columns F code column) obey
        (both (honest place code port inner slots) (symbols slots outer) mask) f g q →
        ∃ w ∈ L, Clique G w := by
  have gap : ∀ v : Fin (q+1) → C, Sieve.separated (far tab) v →
      (∀ i, (1024*u)*(wrong (honest place tab port inner record) (v i)).card ≤ Fintype.card V) →
      Fintype.card (V × K)*(q+1)+u*mask.card ≤
        u*(Sieve.used (symbols record outer) v).card := by
    intro v apart reliable
    exact Mix.budget record outer (honest place tab port inner record)
      (word place tab) port inner v mask cost reliable (fun _ j _ ok => ok j)
      small big (blocks place tab v apart) mix
  exact candidate_list (honest place tab port inner record) (symbols record outer)
    mask F code tab column idx obey cert (honest place code port inner slots)
    (symbols slots outer) (localRows place port cert stored) large distance few hu
    (by omega) size first (local_size place port cert stored size len)
    (check_transfer place tab port inner record code slots idx obey cert stored first aux)
    (read_transfer record outer slots idx obey stored aux) gap room count

end Direct.Probe.Network
