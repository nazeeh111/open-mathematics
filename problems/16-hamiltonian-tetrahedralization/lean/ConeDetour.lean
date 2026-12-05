import Mathlib.Data.Finset.SymmDiff
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Tauto

/-! Finite edge-set distance along a route whose steps toggle one edge.
The equality below also counts edges present at both ends and absent at
the marked intermediate state. -/
namespace ConeDetour
open scoped symmDiff

variable {α : Type*} [DecidableEq α]

def dist (A B : Finset α) := (A ∆ B).card

private theorem sum_cards (S T : Finset α) :
    S.card + T.card = (S ∆ T).card + 2 * (S ∩ T).card := by
  have split : S ∆ T = (S ∪ T) \ (S ∩ T) := by
    ext x
    simp only [Finset.mem_symmDiff,Finset.mem_sdiff,Finset.mem_union,Finset.mem_inter]
    tauto
  rw [split]
  have h : S ∩ T ⊆ S ∪ T := Finset.Subset.trans Finset.inter_subset_left Finset.subset_union_left
  have h₁ := Finset.card_sdiff_add_card_eq_card h
  have h₂ := Finset.card_union_add_card_inter S T
  omega

theorem intermediate_identity (A X B : Finset α) :
    dist A X + dist X B = dist A B +
      2 * ((X \ (A ∪ B)).card + ((A ∩ B) \ X).card) := by
  have h := sum_cards (A ∆ X) (X ∆ B)
  have cancel : (A ∆ X) ∆ (X ∆ B) = A ∆ B := by simp [symmDiff_assoc]
  have inter : (A ∆ X) ∩ (X ∆ B) = (X \ (A ∪ B)) ∪ ((A ∩ B) \ X) := by
    ext x
    simp only [Finset.mem_inter,Finset.mem_symmDiff,Finset.mem_union,Finset.mem_sdiff]
    tauto
  have disj : Disjoint (X \ (A ∪ B)) ((A ∩ B) \ X) := by
    rw [Finset.disjoint_left]
    intro x h₁ h₂
    exact (Finset.mem_sdiff.mp h₂).2 (Finset.mem_sdiff.mp h₁).1
  rw [cancel,inter,Finset.card_union_of_disjoint disj] at h
  exact h

/-- A route of n singleton toggles, in chronological order. -/
inductive Route : Finset α → Finset α → Nat → Prop
  | stay (A) : Route A A 0
  | step {A C B n} (one : dist A C = 1) (tail : Route C B n) : Route A B (n+1)

theorem direct_bound {A B : Finset α} {n : Nat} (p : Route A B n) : dist A B ≤ n := by
  induction p with
  | stay A => simp [dist]
  | @step A C B n one _ ih =>
    have h := intermediate_identity A C B
    omega

/-- Splitting an actual route at a visit to X supplies the two input routes. -/
theorem detour {A X B : Finset α} {m n : Nat} (p : Route A X m) (q : Route X B n) :
    dist A B + 2 * ((X \ (A ∪ B)).card + ((A ∩ B) \ X).card) ≤ m+n := by
  rw [← intermediate_identity]
  exact Nat.add_le_add (direct_bound p) (direct_bound q)

theorem new_edges_detour {A X B : Finset α} {m n : Nat} (p : Route A X m) (q : Route X B n) :
    dist A B + 2 * (X \ (A ∪ B)).card ≤ m+n := by
  have h := detour p q
  omega

/-- A shortest possible route cannot introduce an edge absent at both ends
or remove an edge present at both ends. -/
theorem tight_route {A X B : Finset α} {m n : Nat} (p : Route A X m) (q : Route X B n)
    (tight : m+n = dist A B) : A ∩ B ⊆ X ∧ X ⊆ A ∪ B := by
  have h := detour p q
  have hx : (X \ (A ∪ B)).card = 0 := by omega
  have hy : ((A ∩ B) \ X).card = 0 := by omega
  exact ⟨Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp hy),
    Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp hx)⟩

/-- Undirected edges from a cone apex to its nonneighbors, represented as
unordered sets of vertex labels. -/
def cone (p : α) (S : Finset α) := S.image (fun x => ({p,x} : Finset α))

private theorem pair_mem {p x y : α} (h : x ∈ ({p,y} : Finset α)) : x=p ∨ x=y := by
  simpa using h

private theorem pair_right_inj (p : α) : Function.Injective (fun x => ({p,x} : Finset α)) := by
  intro x y h
  change ({p,x} : Finset α) = {p,y} at h
  have hx : x ∈ ({p,y} : Finset α) := by rw [← h]; simp
  have hy : y ∈ ({p,x} : Finset α) := by rw [h]; simp
  rcases pair_mem hx with h₁|h₁
  · rcases pair_mem hy with h₂|h₂
    · exact h₁.trans h₂.symm
    · exact h₂.symm
  · exact h₁

theorem cone_inter {p q : α} (hpq : p ≠ q) (S T : Finset α) :
    cone p S ∩ cone q T = if q ∈ S ∧ p ∈ T then {({p,q} : Finset α)} else ∅ := by
  ext e
  constructor
  · intro h
    obtain ⟨x,hx,hex⟩ := Finset.mem_image.mp (Finset.mem_inter.mp h).1
    obtain ⟨y,hy,hey⟩ := Finset.mem_image.mp (Finset.mem_inter.mp h).2
    have eq : ({p,x} : Finset α) = {q,y} := hex.trans hey.symm
    have qmem : q ∈ ({p,x} : Finset α) := by rw [eq]; simp
    have pmem : p ∈ ({q,y} : Finset α) := by rw [← eq]; simp
    obtain rfl := (pair_mem qmem).resolve_left hpq.symm
    obtain rfl := (pair_mem pmem).resolve_left hpq
    simp [hx,hy,hex]
  · split_ifs with h
    · simp only [Finset.mem_singleton] at *
      rintro rfl
      refine Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨q,h.1,rfl⟩,?_⟩
      exact Finset.mem_image.mpr ⟨p,h.2,Finset.pair_comm _ _⟩
    · simp

theorem cone_distance {p q : α} (hpq : p ≠ q) (S T : Finset α) :
    dist (cone p S) (cone q T) +
      (if q ∈ S ∧ p ∈ T then 2 else 0) = S.card + T.card := by
  have h := sum_cards (cone p S) (cone q T)
  rw [cone_inter hpq] at h
  unfold dist
  unfold cone at h ⊢
  rw [Finset.card_image_of_injective _ (pair_right_inj p),
    Finset.card_image_of_injective _ (pair_right_inj q)] at h
  split_ifs at h ⊢ <;> simp_all

/-- A cyclic list of binary runs with no alternating four-position
subsequence contributes at most two changes to the sampled boundary. -/
def adjacentDistinct : List Bool → Prop
  | a :: b :: rest => a ≠ b ∧ adjacentDistinct (b :: rest)
  | _ => True

theorem binary_rim_bound (word : List Bool) (hadj : adjacentDistinct word)
    (hclose : 1 < word.length → word.head? ≠ word.getLast?)
    (havoid : ∀ a : Bool, ¬ [a,!a,a,!a].Sublist word) : word.length ≤ 2 := by
  rcases word with _ | ⟨a, word⟩
  · simp
  rcases word with _ | ⟨b, word⟩
  · simp
  rcases word with _ | ⟨c, word⟩
  · simp
  rcases word with _ | ⟨d, tail⟩
  · obtain ⟨hab,hbc,_⟩ := hadj
    have hac := hclose (by simp)
    cases a <;> cases b <;> cases c <;> simp_all
  · obtain ⟨hab,hbc,hcd,_⟩ := hadj
    have start : [a,b,c,d].Sublist (a::b::c::d::tail) :=
      List.sublist_append_left [a,b,c,d] tail
    exfalso
    apply havoid a
    have alt : ∀ a b c d : Bool, a ≠ b → b ≠ c → c ≠ d →
        [a,!a,a,!a] = [a,b,c,d] := by decide
    rw [alt a b c d hab hbc hcd]
    exact start

/-- The geometric proof supplies the cut, color-change and endpoint counts. -/
theorem region_bound (n bad excluded mixed changes intact paths foreign : Nat)
    (regions : 2*n ≤ 4 + bad + excluded + mixed + intact)
    (hits : bad ≤ 2*foreign) (special : excluded ≤ 2)
    (corners : 2*mixed ≤ changes) (binary : changes ≤ 2*n)
    (ends : intact ≤ 2*paths) : n ≤ 6 + 2*paths + 2*foreign := by omega

#print axioms binary_rim_bound
#print axioms region_bound
#print axioms cone_distance
#print axioms intermediate_identity
#print axioms detour
#print axioms new_edges_detour
#print axioms tight_route
end ConeDetour
