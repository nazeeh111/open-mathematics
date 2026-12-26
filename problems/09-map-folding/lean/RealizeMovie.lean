import BendFront
import OpenCorners
import CloseCorners

/-! Physical realization of a scheduled sweep. -/
namespace Morgan.Stack
open Sweep

def weight (i : Nat) : Event → Int
  | .turn op x y => if op = true ∧ (i = x ∨ i = y) then 1 else 0
  | .change _ _ y => if i = y then 1 else 0

def Once (X : List Event) := ∀ i, bill X (weight i) ≤ 1
def Signed (X : List Event) := ∀ d i j, Event.change d i j ∈ X → UnitStep d

variable {X Y I : List Event} {i : Nat} {y : Nat → Nat}

theorem weight_cases (i : Nat) (e : Event) :
    (weight i e = 1 ∧ gave e i) ∨ (weight i e = 0 ∧ ¬gave e i) := by
  cases e <;> simp only [weight,gave] <;> split <;> simp_all

theorem weight_nn (X : List Event) (i : Nat) : 0 ≤ bill X (weight i) := by
  apply bill_nonneg
  intro e _
  have := weight_cases i e
  omega

theorem born_pos : born X i ↔ 0 < bill X (weight i) := by
  constructor
  · rintro ⟨e,m,t⟩
    refine bill_positive m (fun a _ => ?_) ?_
    · have := weight_cases i a; omega
    rcases weight_cases i e with h|h
    · omega
    exact False.elim (h.2 t)
  intro h
  apply Classical.byContradiction
  intro no
  have z : bill X (weight i) = 0 := by
    apply bill_zero
    intro e m
    exact ((weight_cases i e).resolve_left (fun q => no ⟨_,m,q.2⟩)).1
  omega

theorem exclusive (s : Once (X++Y)) (i : Nat) (v : born Y i) : ¬born X i := by
  intro t
  have h := s i
  rw [bill_append] at h
  have := born_pos.mp v
  have := born_pos.mp t
  omega

theorem one_step {m : Move} {L R : List Gap} (ok : playable m L R y)
    (n : Once (X++m.events)) (v : Signed m.events)
    (st : Sound X (L++(m.ports true++R))) :
    Sound (X++m.events) (L++(m.ports false++R)) := by
  obtain ⟨good,part,rise,down⟩ := ok
  cases m with
  | nest op i j a b s =>
    have hi : i ≠ 0 ∧ j ≠ 0 := good (.turn op i j) List.mem_cons_self
    cases op
    · exact close part hi.1 hi.2 st
    have u : born [.turn true i j] i := born_single.mpr ⟨rfl,.inl rfl⟩
    have t : born [.turn true i j] j := born_single.mpr ⟨rfl,.inr rfl⟩
    exact opening (exclusive n i u) (exclusive n j t) st
  | bend d a s i j l =>
    have e : R = [] := part.low rfl
    subst R
    rw [List.append_nil] at st rise ⊢
    exact bend (v d i j List.mem_cons_self) (exclusive n) good rise down part st

theorem run {C : List Gap} {M : List Move} (path : Movie y C M)
    (st : Sound X C) (unique : Once (X++events M)) (mv : Signed (events M)) :
    ∃ w P, Done (X++events M) w P := by
  induction path generalizing X with
  | last C =>
    obtain ⟨w,P,d,_⟩ := st
    exact ⟨w,P,by simpa [events] using d⟩
  | @step L R m M active _ ih =>
    have eq : events (m::M) = m.events ++ events M := by simp [events]
    rw [eq,← List.append_assoc] at unique ⊢
    rw [eq] at mv
    have once : Once (X++m.events) := by
      intro i
      have le := unique i
      rw [bill_append] at le
      have := weight_nn (events M) i
      omega
    have step := one_step active once (fun _ _ _ h => mv _ _ _ (List.mem_append.mpr (.inl h))) st
    exact ih step unique (fun _ _ _ h => mv _ _ _ (List.mem_append.mpr (.inr h)))

theorem realize {o : Disk.Outline} (cv : Cover o I) (u : Once I) (v : Signed I)
    (h : Accept o 0 o.size 0) : ∃ w P, Done I w P := by
  obtain ⟨y,M,path,eq⟩ := movie cv h
  have s := same_support eq
  have once : Once ([] ++ events M) := by
    intro i
    rw [List.nil_append,eq]
    exact u i
  obtain ⟨w,P,k⟩ := run path Sound.start once (fun d i j m => v d i j ((s _).mp m))
  rw [List.nil_append] at k
  have used : born (events M) = born I := by
    funext i
    apply propext
    rw [born_pos,born_pos,eq]
  refine ⟨w,P,?_,fun m => k.placed ((s _).mpr m),?_⟩
  · rw [← used]
    exact k.clean
  intro e i m t
  rw [← used]
  exact k.haveWalls ((s _).mpr m) t

#print axioms realize
end Morgan.Stack
