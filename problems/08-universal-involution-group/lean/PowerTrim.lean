import PowerTest

/-!
For the square of a commutator it suffices to recover the commutator
through weight eight. Here the short collection is compared, factor
by factor, with full collection. No quotient of the group is assumed
to satisfy the law about involutions.
-/
namespace UniversalInvolutionGroup.PC.Power.Batch

set_option maxRecDepth 8192

def keep (i : Index) := decide (i.val < 224)
def trim (s : Factors) := s.filter (fun u => keep u.1)
def Parts.trimmed (p : Parts) : Parts := ⟨trim p.live, trim p.parked⟩
def Step.trimmed (p : Step) : Step := ⟨p.bits,p.rest.trimmed⟩

theorem keep_ok (i : Index) : keep i = true ↔ table.weight i < 9 := by
  have e : 224 ≤ i.val ↔ 9 ≤ table.weight i :=
    table_cut i (show 9 ≤ 20 by decide)
  rw [keep,decide_eq_true_eq]
  omega

theorem trim_cons (u : Factor) (s : Factors) : trim (u::s) =
    if keep u.1 then u :: trim s else trim s := by
  simp only [trim,List.filter_cons]

theorem trim_append (s t : Factors) : trim (s ++ t) = trim s ++ trim t :=
  List.filter_append s t

theorem Parts.trim_add (i : Index) (u : Factor) (p : Parts) :
    (p.add i u).trimmed = if keep u.1 then p.trimmed.add i u else p.trimmed := by
  unfold Parts.add
  split <;> cases h : keep u.1 <;> simp only [Parts.trimmed,trim_cons,h] <;> rfl

theorem Parts.trim_prepend (i : Index) (s : Factors) (p : Parts) :
    (p.prepend i s).trimmed = p.trimmed.prepend i (trim s) := by
  induction s with
  | nil => rfl
  | cons u s ih =>
    change (Parts.add i u (p.prepend i s)).trimmed = _
    rw [trim_add,ih,trim_cons]
    split <;> rfl

theorem large_correction {i j : Index} (lt : i.val < j.val)
    (hi : 9 ≤ table.weight i + table.weight j) (q : Nat) :
    trim (correctionWord i j q) = [] := by
  apply List.filter_eq_nil_iff.mpr
  intro u hu
  rw [correction_eq] at hu
  split at hu
  · contradiction
  · obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hu
    have hw := (table_graded j i lt v hv).2
    intro e
    have le := (keep_ok v).mp e
    omega

def reducedCorrection (i j : Index) (q : Nat) :=
  if i.val < j.val ∧ 9 ≤ table.weight i + table.weight j then []
  else trim (correctionWord i j q)

theorem correction_trimmed (i j : Index) (q : Nat) :
    trim (correctionWord i j q) = reducedCorrection i j q := by
  unfold reducedCorrection
  split
  next h => exact large_correction h.1 h.2 q
  next => rfl

def gatherShort (i : Index) : Factors → Step
  | [] => ⟨0,⟨[],[]⟩⟩
  | u :: l =>
    let r := gatherShort i l
    if u.1 = i then ⟨u.2 ^^^ r.bits, r.rest⟩ else
    let t := reducedCorrection i u.1 (u.2 &&& r.bits)
    ⟨r.bits, Parts.add i u (Parts.prepend i t r.rest)⟩

theorem trimmed_step {i : Index} (hi : i.val < 60) (s : Factors) :
    gatherShort i (trim s) = (gatherAt i s).trimmed := by
  induction s with
  | nil => rfl
  | cons u s ih =>
    by_cases hu : keep u.1 = true
    · rw [trim_cons,if_pos hu,gatherShort,ih,gatherAt]
      by_cases e : u.1 = i
      · simp only [e,ite_true,Step.trimmed]
      simp only [if_neg e,Step.trimmed,Parts.trim_add,hu,ite_true,Parts.trim_prepend,
        correction_trimmed]
    · have bound : 224 ≤ u.1.val := by
        rw [keep,decide_eq_true_eq] at hu
        omega
      have lt : i.val < u.1.val := by omega
      have ne : u.1 ≠ i := fun e => Nat.lt_irrefl _ (e ▸ lt)
      have big : 9 ≤ table.weight u.1 := (table_cut _ (by decide : 9 ≤ 20)).mp bound
      have drop := large_correction lt (show 9 ≤ table.weight i + table.weight u.1 by omega)
      rw [trim_cons,if_neg hu,ih,gatherAt]
      simp only [if_neg ne,Step.trimmed,Parts.trim_add,if_neg hu,Parts.trim_prepend,drop]
      rfl

def sweepShort : List Index → Factors → Factors → Factors × Factors
  | [], xs, tail => ([], xs ++ tail)
  | i :: s, xs, tail =>
    let r := gatherShort i xs
    let z := sweepShort s r.rest.live (r.rest.parked ++ tail)
    ((i,r.bits) :: z.1, z.2)

theorem trimmed_sweep (ps : List Index) (hp : ∀ i ∈ ps, i.val < 60) (xs tail : Factors) :
    sweepShort ps (trim xs) (trim tail) =
      ((sweep ps xs tail).1,trim (sweep ps xs tail).2) := by
  induction ps generalizing xs tail with
  | nil => simp only [sweepShort,sweep,trim_append]
  | cons i ps ih =>
    have h := ih (fun j hj => hp j (List.mem_cons_of_mem _ hj))
      (gatherAt i xs).rest.live ((gatherAt i xs).rest.parked ++ tail)
    rw [trim_append] at h
    simp only [sweepShort,sweep,trimmed_step (hp i List.mem_cons_self),
      Step.trimmed,Parts.trimmed,h]

theorem sum_trim (s : Factors) {i : Index} (hi : keep i = true) :
    sumAt (trim s) i = sumAt s i := by
  induction s with
  | nil => rfl
  | cons u s ih =>
    rw [trim_cons,sum_single]
    split
    · rw [sum_single,ih]
    next hu =>
      have ne : i ≠ u.1 := fun e => hu (e ▸ hi)
      rw [if_neg ne,ih]

theorem trim_normal (f : Index → Nat) (l : List Index) :
    trim (normal f l) = normal f (l.filter keep) := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    change trim ((i,f i) :: normal f l) = _
    rw [trim_cons,List.filter_cons,ih]
    cases e : keep i <;> simp [e,normal]

def shortOrder (s : Factors) :=
  let z := sweepShort pivots (trim s) []
  z.1 ++ normal (sumAt z.2) (lastIndices.filter keep)

private theorem trim_pivots (s : Factors) (h : s.map Prod.fst = pivots) :
    trim s = s := by
  apply List.filter_eq_self.mpr
  intro u hu
  have hm := List.mem_map_of_mem (f := Prod.fst) hu
  rw [h] at hm
  have le := (mem_pivots _).mp hm
  exact decide_eq_true (Nat.lt_trans le (by decide : 60 < 224))

private theorem trim_high_sum (s : Factors) (l : List Index) :
    normal (sumAt s) (l.filter keep) = normal (sumAt (trim s)) (l.filter keep) := by
  apply List.map_congr_left
  intro i hi
  exact Prod.ext rfl (sum_trim s (List.mem_filter.mp hi).2).symm

private theorem trim_complete (p q : Factors × Factors) (h : p.1.map Prod.fst = pivots)
    (e : q = (p.1,trim p.2)) :
    trim (p.1 ++ normal (sumAt p.2) lastIndices) =
      q.1 ++ normal (sumAt q.2) (lastIndices.filter keep) := by
  rw [e,trim_append,trim_pivots p.1 h,trim_normal,trim_high_sum]

variable {A : Type} (C : Coordinates table A)

include C in
theorem trim_ordered (s : Factors) : trim (ordered s) = shortOrder s :=
  trim_complete (collectBatch s) (sweepShort pivots (trim s) [])
    (collection C 0 s).1 (trimmed_sweep pivots (fun i h => (mem_pivots i).mp h) s [])

#print axioms trim_ordered

end UniversalInvolutionGroup.PC.Power.Batch
