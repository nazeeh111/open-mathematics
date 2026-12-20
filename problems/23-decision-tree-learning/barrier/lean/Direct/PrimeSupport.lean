import Direct.PrimeOrigin
import Direct.Enumerate

/-! Support bookkeeping. A fixed subpattern projects injectively
to primes of the restricted function. The type of inputs does not
change, but the number of supporting variables decreases. -/

open Finset UniformBarrier Direct.Oracle
open scoped Classical
noncomputable section
namespace Direct.Primes

set_option maxHeartbeats 1200000

variable {I J : Type} [DecidableEq I]
  {S D B T U : Finset I} {x y o : Input I} {f : Fn I} {i : I}
  {A : Finset J} {P : J → Finset I} {v : J → Input I}

def Uses (D : Finset I) (f : Fn I) := ∀ x y, Agrees D x y → f x = f y

omit [DecidableEq I] in
theorem Uses.mono (h : Uses D f) (sub : D ⊆ S) : Uses S f :=
  fun x y e => h x y (fun j hj => e j (sub hj))

theorem Uses.flip (h : Uses D f) (i : I) : Uses D (diff f i) := by
  intro x y e
  have eq : Agrees D (turn i x) (turn i y) := fun j hj => by simp [turn,e j hj]
  simp only [diff,h _ _ e,h _ _ eq]

theorem Uses.derive (h : Uses D f) (S : Finset I) : Uses D (delta S f) := by
  induction S using Finset.induction_on with
  | empty => simpa using h
  | @insert j S hj ih =>
    rw [dstep _ hj]
    exact ih.flip j

theorem Uses.fix (h : Uses D f) (S : Finset I) (x : Input I) :
    Uses (D \ S) (pin S x f) := by
  intro y z e
  apply h
  intro j hj
  by_cases mem : j ∈ S
  · simp [fixBits,mem]
  simp [fixBits,mem,e _ (mem_sdiff.mpr ⟨hj,mem⟩)]

theorem Uses.coefficient (h : Uses D f) (B : Finset I) (o : Input I) (U : Finset I) :
    Uses (D \ B) (coeff f B o U) := (h.derive _).fix _ _

theorem Highest.sub (top : Highest f B) (h : Uses D f) : B ⊆ D := by
  intro i hi
  by_contra out
  let z : Input I := fun _ => false
  have e : Agrees D z (turn i z) := by
    intro j hj
    have ne : j ≠ i := by rintro rfl; contradiction
    simp [turn,ne]
  have eq := (h.derive (B.erase i)) _ _ e
  have yes := top.all z
  rw [derased _ hi,diff,eq] at yes
  simp at yes

theorem Highest.hits (top : Highest f B) (m : Mono f S x) : (B ∩ S).Nonempty := by
  by_contra empty
  have d : Disjoint B S := disjoint_left.mpr fun _ a b => empty ⟨_,mem_inter.mpr ⟨a,b⟩⟩
  exact Bool.noConfusion ((top.all x).symm.trans (vanish_away m d top.ne (fun _ _ => rfl)))

theorem size_left (sub : T ⊆ D) : (D \ T).card + T.card = D.card := by
  have dis : Disjoint (D \ T) T :=
    disjoint_left.mpr fun _ a => (mem_sdiff.mp a).2
  have eq : D \ T ∪ T = D := by
    ext i
    have a : i ∈ T → i ∈ D := fun h => sub h
    simp only [mem_union,mem_sdiff]
    tauto
  rw [← card_union_of_disjoint dis,eq]

theorem Highest.coeff_low (top : Highest f B) (sub : U ⊆ B) (o : Input I) :
    Low U.card (coeff f B o U) := by
  have e := derivative_low (B \ U) top.low (card_le_card sdiff_subset)
  have g := card_le_card sub
  have add := size_left sub
  rw [show B.card - (B \ U).card = U.card by omega] at e
  exact pin_low e _ _

theorem Prime.support (h : Prime f S x) (data : Uses D f) : S ⊆ D := by
  have m : Mono f (S ∩ D) x := by
    intro y agree
    let z := fixBits S x y
    have e : Agrees D y z := by
      intro j hj
      by_cases mem : j ∈ S
      · simpa [z,fixBits,mem] using agree j (mem_inter.mpr ⟨mem,hj⟩)
      simp [z,fixBits,mem]
    exact (data y z e).trans (h.1 z (fun i hi => if_pos hi))
  exact (h.2 _ inter_subset_left m).trans inter_subset_right

theorem shrink_card (sub : T ⊆ D) (ne : T.Nonempty) :
    (D \ T).card < D.card := by
  have t := card_pos.mpr ne
  have z := card_le_card sub
  have add := size_left sub
  omega

theorem down_many (m : Prime f S x) (sub : T ⊆ S) (same : Agrees T x y) :
    Prime (pin T y f) (S \ T) x := by
  have eq : fixBits T y x = x := by
    funext j
    by_cases t : j ∈ T
    · simp [fixBits,t,same j t]
    simp [fixBits,t]
  refine ⟨?_,?_⟩
  · intro z agree
    unfold pin
    rw [eq]
    apply m.1
    intro j hj
    by_cases t : j ∈ T
    · exact (if_pos t).trans (same _ t).symm
    exact (if_neg t).trans (agree _ (mem_sdiff.mpr ⟨hj,t⟩))
  intro U small mono
  have big : Mono f (T ∪ U) x := by
    intro z e
    have g : fixBits T y z = z := by
      funext j
      by_cases t : j ∈ T
      · simpa only [fixBits,if_pos t] using
          ((e j (mem_union_left _ t)).trans (same j t)).symm
      simp [fixBits,t]
    have r := mono z (fun j hj => e j (mem_union_right _ hj))
    unfold pin at r
    rwa [eq,g] at r
  have q := m.2 _ (union_subset sub (small.trans sdiff_subset)) big
  exact fun i hi => (mem_union.mp (q (mem_sdiff.mp hi).1)).resolve_left (mem_sdiff.mp hi).2

def Includes (A : Finset J) (P : J → Finset I) (v : J → Input I)
    (T : Finset I) (y : Input I) :=
  ∀ j ∈ A, T ⊆ P j ∧ Agrees T (v j) y

omit [DecidableEq I] in
theorem Distinct.restrict (h : Distinct A P v) {A' : Finset J} (sub : A' ⊆ A) :
    Distinct A' P v := fun j hj k hk => h j (sub hj) k (sub hk)

theorem Distinct.without (h : Distinct A P v) (all : Includes A P v T y) :
    Distinct A (fun j => P j \ T) v := by
  intro j hj k hk e agree
  dsimp only at e
  have a := all j hj
  have b := all k hk
  have eq : P j = P k := by
    ext i
    by_cases t : i ∈ T
    · exact iff_of_true (a.1 t) (b.1 t)
    have same : i ∈ P j \ T ↔ i ∈ P k \ T := by rw [e]
    simpa only [mem_sdiff,t,not_false_eq_true,and_true] using same
  apply h j hj k hk eq
  intro i hi
  by_cases t : i ∈ T
  · exact (a.2 _ t).trans (b.2 _ t).symm
  exact agree _ (mem_sdiff.mpr ⟨hi,t⟩)

end Direct.Primes
