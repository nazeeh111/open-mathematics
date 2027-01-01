import Direct.RepeatCut

/-!
# The first common question

A node is identified by the list of answers from the root to the node.
First stops count distinct occurrences reached by some word, so two
identical subtrees hanging off different children count separately.
-/

open Finset UniformBarrier
open scoped Classical
noncomputable section
namespace Direct.Repetition.Cut

variable {I : Type} {P N C : Finset I} {F : Face I} {x : Input I} {t : DT I}
  {A B : Input I → Prop} {p : List Bool}

def fork (l h : Finset (List Bool)) :=
  l.image (List.cons false) ∪ h.image (List.cons true)

theorem fork_card (l h : Finset (List Bool)) : (fork l h).card = l.card + h.card := by
  have sep : Disjoint (l.image (List.cons false)) (h.image (List.cons true)) := by
    apply disjoint_left.mpr
    intro p a b
    obtain ⟨u,_,rfl⟩ := mem_image.mp a
    obtain ⟨v,_,e⟩ := mem_image.mp b
    cases e
  rw [fork,card_union_of_disjoint sep,card_image_of_injective,card_image_of_injective]
  · intro a b e
    exact (List.cons.inj e).2
  · intro a b e
    exact (List.cons.inj e).2

/-- On input x, the first question from C has address p. -/
def Reaches (C : Finset I) : DT I → Input I → List Bool → Prop
  | .leaf _, _, _ => False
  | .ask i _ _, _, [] => i ∈ C
  | .ask i l _, x, false :: p => i ∉ C ∧ x i = false ∧ Reaches C l x p
  | .ask i _ h, x, true :: p => i ∉ C ∧ x i = true ∧ Reaches C h x p

variable [DecidableEq I]

theorem reaches_test (m : ∃ j ∈ C, j ∈ t.tested x) : ∃ p, Reaches C t x p := by
  induction t with
  | leaf => simp [UniformBarrier.Tree.tested] at m
  | ask i l h il ih =>
    by_cases hit : i ∈ C
    · exact ⟨[],hit⟩
    obtain ⟨j,k,q⟩ := m
    rw [UniformBarrier.Tree.tested] at q
    have u := (mem_insert.mp q).resolve_left (by rintro rfl; contradiction)
    cases e : x i
    · obtain ⟨p,r⟩ := il ⟨j,k,by simpa [e] using u⟩
      exact ⟨false :: p,hit,e,r⟩
    · obtain ⟨p,r⟩ := ih ⟨j,k,by simpa [e] using u⟩
      exact ⟨true :: p,hit,e,r⟩

def stops (C : Finset I) : DT I → (Input I → Prop) → Finset (List Bool)
  | .leaf _, _ => ∅
  | .ask i l h, A =>
    if i ∈ C then (if ∃ x, A x then {[]} else ∅) else
      fork (stops C l (fun x => A x ∧ x i = false))
        (stops C h (fun x => A x ∧ x i = true))

theorem mem_stops : p ∈ stops C t A ↔ ∃ x, A x ∧ Reaches C t x p := by
  induction t generalizing p A with
  | leaf => simp [stops,Reaches]
  | ask i l h il ih =>
    by_cases hit : i ∈ C
    · rw [stops,if_pos hit]
      cases p with
      | nil =>
        by_cases hA : ∃ x, A x <;> simp [hA,Reaches,hit]
      | cons b p =>
        cases b <;> split <;> simp [Reaches,hit]
    rw [stops,if_neg hit]
    cases p with
    | nil => simp [fork,Reaches,hit]
    | cons b p =>
      cases b <;> simp [fork,Reaches,hit,il,ih,and_assoc]

theorem stops_mono (sub : ∀ x, A x → B x) : stops C t A ⊆ stops C t B := by
  intro p a
  obtain ⟨x,w,r⟩ := mem_stops.mp a
  exact mem_stops.mpr ⟨x,sub x w,r⟩

/-- For a pivotal pair, this counts exactly the possible stopping nodes
on its subcube in the whole hidden tree. -/
def ways (t : DT I) (P N : Finset I) := (stops (P ∩ N) t (Scope P N)).card

def localWays (t : DT I) (F : Face I) (P N : Finset I) :=
  (stops (P ∩ N) t (fun x => Scope P N x ∧ Fits F x)).card

theorem localWays_le (t : DT I) (F : Face I) (P N : Finset I) :
    localWays t F P N ≤ ways t P N :=
  card_le_card (stops_mono fun _ a => a.1)

theorem localWays_pos (ok : Separates t F P N) (a : Live F P N) :
    0 < localWays t F P N := by
  obtain ⟨x,fit,s⟩ := scope_witness a
  obtain ⟨p,r⟩ := reaches_test (must_ask ok a fit s)
  exact card_pos.mpr ⟨p,mem_stops.mpr ⟨x,⟨s,fit⟩,r⟩⟩

/-- Number of occurrences of j in the entire tree, on all branches. -/
def occurs (j : I) : DT I → ℕ
  | .leaf _ => 0
  | .ask i l h => (if i = j then 1 else 0) + (occurs j l + occurs j h)

theorem stops_le (t : DT I) (C : Finset I) (A : Input I → Prop) :
    (stops C t A).card ≤ ∑ j ∈ C, occurs j t := by
  induction t generalizing A with
  | leaf => simp [stops]
  | ask i l h il ih =>
    simp only [occurs,sum_add_distrib,sum_ite_eq,stops]
    by_cases hit : i ∈ C
    · rw [if_pos hit,if_pos hit]
      split
      · exact Nat.le_add_right _ _
      · exact Nat.zero_le _
    rw [if_neg hit,if_neg hit,zero_add,fork_card]
    exact Nat.add_le_add (il _) (ih _)

theorem read_bound {r : ℕ} (cap : ∀ j, occurs j t ≤ r) (P N : Finset I) :
    ways t P N ≤ r * (P ∩ N).card := by
  refine (stops_le t (P ∩ N) (Scope P N)).trans ?_
  calc
    _ ≤ ∑ _j ∈ P ∩ N, r := sum_le_sum fun j _ => cap j
    _ = _ := by rw [sum_const,nsmul_eq_mul,Nat.cast_id,mul_comm]

end Direct.Repetition.Cut
