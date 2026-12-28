import Direct.CutFaces

/-! A live majority section supplies two large subcubes in every face encountered. -/

open Finset
open scoped Classical
noncomputable section
namespace Direct.Cut
open Direct.Budget
set_option maxHeartbeats 700000

variable {I : Type} [DecidableEq I] [Fintype I]
  {P Q G S M : Finset I} {y z : Word I} {f : Word I → Bool}
  {r u d k a : ℕ}

/-- A guard section where either quota of votes determines the answer. -/
def voting (f : Word I → Bool) (G M : Finset I) (r : ℕ) :=
  ∀ x : Word I, (∀ i ∈ G, x i = true) →
    ∀ b : Bool, r ≤ (M.filter (fun i => x i = b)).card → f x = b

omit [Fintype I] in
theorem spare {U : Finset I} (wide : M.card + 1 = 2*r)
    (cost : (U ∩ M).card < r) : r ≤ (M \ U).card := by
  have a := card_sdiff_add_card_inter M U
  rw [inter_comm] at a
  omega

omit [Fintype I] in
theorem vote_cube {U : Finset I} (m : voting f G M r)
    (wide : M.card+1 = 2*r) (dis : Disjoint M G)
    (cost : (U ∩ M).card < r)
    (h : ∀ i ∈ U, i ∈ G → z i = true) (b : Bool) :
    ∃ w, box (U ∪ G ∪ M) w ⊆ {x ∈ box U z | f x = b} := by
  let w : Word I := fun i => if i ∈ U then z i else if i ∈ G then true else b
  refine ⟨w,?_⟩
  intro x hx
  have facts := member.mp hx
  have normal : x ∈ box U z :=
    member.mpr (fun j p => by
      simpa [w,p] using facts j (mem_union_left _ (mem_union_left _ p)))
  refine ⟨normal,m x (fun j p => ?_) b ?_⟩
  · by_cases q : j ∈ U
    · exact (member.mp normal j q).trans (h j q p)
    · simpa [w,p,q] using facts j (mem_union_left _ (mem_union_right _ p))
  · apply (spare wide cost).trans
    apply card_le_card
    intro j p
    obtain ⟨v,n⟩ := mem_sdiff.mp p
    have l : j ∉ G := fun g => disjoint_left.mp dis v g
    exact mem_filter.mpr ⟨v, by simpa [w,l,n] using facts j (mem_union_right _ v)⟩

omit [Fintype I] in
theorem vote_count (dis : Disjoint M G) :
    ((P ∪ Q) ∩ M).card ≤ (P ∩ M).card + (Q \ G).card := by
  apply le_trans _ (card_union_le (P ∩ M) (Q \ G))
  apply card_le_card
  intro j p
  obtain ⟨e,n⟩ := mem_inter.mp p
  rcases mem_union.mp e with t|t
  · exact mem_union_left _ (mem_inter.mpr ⟨t,n⟩)
  · exact mem_union_right _ (mem_sdiff.mpr ⟨t,disjoint_left.mp dis n⟩)

omit [Fintype I] in
theorem pins_count (P Q G M : Finset I) :
    (P ∪ Q ∪ G ∪ M).card ≤ P.card + (Q \ G).card + G.card + M.card := by
  have e : P ∪ Q ∪ G = P ∪ (Q \ G) ∪ G := by
    ext j
    by_cases l : j ∈ G <;> simp [l]
  rw [e]
  exact (card_union_le ..).trans (Nat.add_le_add_right
    ((card_union_le ..).trans (Nat.add_le_add_right (card_union_le ..) _)) _)

theorem large_vote (m : voting f G M r) (wide : M.card+1 = 2*r)
    (dis : Disjoint M G) (fresh : Disjoint P G) (tiny : G.card ≤ 2)
    (few : P.card + u ≤ r) (low : (P ∩ M).card + u < r)
    (apart : ∀ i ∈ Q, i ∉ P) (p : (Q \ G).card ≤ u)
    (agree : ∀ i ∈ Q, i ∈ G → z i = true) (b : Bool) :
    space I ≤ 2^(3*r+1) * err f (fun _ => b) (fixOn (box P y) Q z) := by
  have v := vote_count (P := P) (Q := Q) dis
  have same : ∀ i ∈ P ∪ Q, i ∈ G → mixer Q y z i = true := by
    intro j e g
    have jn := (mem_union.mp e).resolve_left (fun a => disjoint_left.mp fresh a g)
    simpa [mixer,jn] using agree j jn g
  obtain ⟨x,sub⟩ := vote_cube m wide dis (by omega) same (!b)
  rw [together apart]
  apply cube_error (P := P ∪ Q ∪ G ∪ M) (y := x)
  · intro j q
    obtain ⟨a,e⟩ := sub q
    exact ⟨a,by rw [e]; cases b <;> decide⟩
  · have := pins_count P Q G M
    omega

end Direct.Cut
