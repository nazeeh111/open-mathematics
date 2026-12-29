import PowerTrim

/-!
A factor of weight nine or ten commutes with every factor of weight
at least two, and is itself an involution. Thus in a square of a word
with zero weight-one columns the factors omitted from short collection
cancel. This assertion is used only for the commutator, never for a
general group element.
-/

namespace UniversalInvolutionGroup.PC.Power.Batch

def unmarked (s : Factors) : Prop :=
  ∀ u ∈ s, u.1.val < 4 → u.2 = 0

theorem unmarked_normal {f : Index → Nat} (hz : ∀ i : Index, i.val < 4 → f i = 0) :
    unmarked (normal f letters) := by
  rintro u hu
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hu
  exact hz i

theorem unmarked_transfer {s t : Factors} (ht : unmarked t) (he : trim s = trim t) :
    unmarked s := by
  intro u hu h
  have p : u ∈ trim s := List.mem_filter.mpr
    ⟨hu,decide_eq_true (Nat.lt_trans h (by decide : 4 < 224))⟩
  rw [he] at p
  exact ht u (List.mem_filter.mp p).1 h

variable {A : Type} (C : Coordinates table A) (k : Nat)
local infixr:70 " * " => C.G.mul

theorem gen_square (u : Factor) : square C.G.mul (gen C k u) = C.G.one := by
  cases e : u.2.testBit k
  · simpa [gen,square,condGen,e] using C.G.oneMul C.G.one
  · simpa [gen,square,condGen,e] using C.sq u.1

theorem late_commutes {u : Factor} (hi : 9 ≤ table.weight u.1)
    {s : Factors} (hs : unmarked s) :
    C.G.Commutes (gen C k u) (value C k s) := by
  induction s with
  | nil => exact (C.G.mulOne _).trans (C.G.oneMul _).symm
  | cons v s ih =>
    apply C.G.commutes_mul _ (ih (fun z hz => hs z (List.mem_cons_of_mem _ hz)))
    by_cases low : v.1.val < 4
    · have h : gen C k v = C.G.one := by
        simp [gen,hs v List.mem_cons_self low,condGen]
      rw [h]
      exact (C.G.mulOne _).trans (C.G.oneMul _).symm
    · have h := table_bounds v.1
      apply gen_commutes
      omega

theorem remove_late {s : Factors} (hs : unmarked s) {l : Factors} (hl : unmarked l) :
    square C.G.mul (value C k (l ++ s)) =
      square C.G.mul (value C k (l ++ trim s)) := by
  induction s generalizing l with
  | nil => rfl
  | cons u s ih =>
    have ht : unmarked s := fun z hz => hs z (List.mem_cons_of_mem _ hz)
    rw [trim_cons]
    split
    · have lp : unmarked (l ++ [u]) := by
        intro v hv
        rcases List.mem_append.mp hv with h|h
        · exact hl v h
        · rw [List.mem_singleton.mp h]
          exact hs u List.mem_cons_self
      simpa only [List.append_assoc,List.singleton_append] using ih ht lp
    next hu =>
      have le : 9 ≤ table.weight u.1 := Nat.le_of_not_gt (fun h => hu ((keep_ok _).mpr h))
      have e : value C k (l ++ (u::s)) = gen C k u * value C k (l ++ s) := by
        rw [value_append,value,value_append,← C.G.assoc,
          ← late_commutes C k le hl,C.G.assoc]
      have ok : unmarked (l ++ s) := by
        intro v hv
        exact (List.mem_append.mp hv).elim (hl v) (ht v)
      rw [e,C.G.square_mul_of_commutes (late_commutes C k le ok),gen_square,C.G.oneMul]
      exact ih ht hl

theorem value_sq_of_trim {s t : Factors} (ht : unmarked t) (he : trim s = trim t) :
    value C k (s ++ s) = value C k (t ++ t) := by
  have empty : unmarked [] := by simp [unmarked]
  have a := remove_late C k (unmarked_transfer ht he) empty
  have b := remove_late C k ht empty
  rw [he] at a
  rw [value_append,value_append]
  exact a.trans b.symm

theorem short_sound {s : Factors} {f : Index → Nat}
    (hz : ∀ i : Index, i.val < 4 → f i = 0)
    (checked : (shortOrder s == trim (normal f letters)) = true) :
    value C k (ordered s ++ ordered s) = value C k (sqList f) :=
  value_sq_of_trim C k (unmarked_normal hz)
    ((trim_ordered C s).trans (beq_iff_eq.mp checked))

#print axioms short_sound
end UniversalInvolutionGroup.PC.Power.Batch
