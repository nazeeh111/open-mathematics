import PowerTrim
import PowerExpected
import PowerCover

/-!
Leave the unqueried part of a square as an exact expression. Whenever
the first eight layers are tested, the normal word in the other two
layers is still the genuine output of collection.
-/

namespace UniversalInvolutionGroup.PC.Power.Batch

private theorem sum_absent (s : Factors) (i : Index) (miss : i ∉ s.map Prod.fst) :
    sumAt s i = 0 := by
  induction s with
  | nil => exact Store.empty_get 9 i.val
  | cons u s ih =>
    simp only [List.map_cons,List.mem_cons,not_or] at miss
    rw [sum_single,if_neg miss.1,ih miss.2]

private theorem sum_present (s : Factors) (u : Factor) (uniq : (s.map Prod.fst).Nodup)
    (mem : u ∈ s) : sumAt s u.1 = u.2 := by
  induction s with
  | nil => simp at mem
  | cons v s ih =>
    rw [List.map_cons,List.nodup_cons] at uniq
    rw [sum_single]
    rcases List.mem_cons.mp mem with rfl|hm
    · rw [if_pos rfl,sum_absent _ _ uniq.1,Nat.xor_zero]
    · have ne : u.1 ≠ v.1 := fun e => uniq.1 (e ▸ List.mem_map_of_mem hm)
      rw [if_neg ne,ih uniq.2 hm]

private theorem normal_word (s : Factors) (he : s.map Prod.fst = letters) :
    s = normal (sumAt s) letters := by
  have hn : (s.map Prod.fst).Nodup := he.symm ▸ nd_letters
  rw [normal,← he,List.map_map]
  refine (show s.map id = s by rw [List.map_id]).symm.trans ?_
  exact List.map_congr_left (fun u hu => Prod.ext rfl (sum_present s u hn hu).symm)

def complete (s : Factors) (f : Index → Nat) (i : Index) :=
  if keep i then f i else sumAt (ordered s) i

variable {A : Type} (C : Coordinates table A)

include C in
theorem short_complete (s : Factors) (f : Index → Nat)
    (hc : (shortOrder s == trim (normal f letters)) = true) :
    ordered s = normal (complete s f) letters := by
  have hd := normal_word (ordered s) (ordered_sound C 0 s).1
  have ht := (trim_ordered C s).trans (beq_iff_eq.mp hc)
  rw [hd,trim_normal,trim_normal] at ht
  refine hd.trans ?_
  apply List.map_congr_left
  intro i hi
  by_cases h : keep i = true
  · have hmem : (i,sumAt (ordered s) i) ∈ normal (sumAt (ordered s)) (letters.filter keep) :=
      List.mem_map_of_mem (List.mem_filter.mpr ⟨hi,h⟩)
    rw [ht] at hmem
    obtain ⟨j,_,hj⟩ := List.mem_map.mp hmem
    have e : j = i := congrArg Prod.fst hj
    subst j
    simpa only [complete,h,if_true] using hj.symm
  · rw [complete,if_neg h]

theorem short_square (a f : Index → Nat)
    (hc : (shortOrder (sqList a) == trim (normal f letters)) = true)
    (k : Nat) (i : Index) :
    sqBit C i (input (Grid.bit a k)) = Grid.bit (complete (sqList a) f) k i := by
  refine sq_checked C k ?_ i
  unfold checkBatch
  apply beq_iff_eq.mpr
  rw [short_complete C _ _ hc,normal,List.map_map]
  rfl

#print axioms short_square

end UniversalInvolutionGroup.PC.Power.Batch
