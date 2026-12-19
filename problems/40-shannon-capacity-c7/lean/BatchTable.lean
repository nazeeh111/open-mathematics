import Batch

/-!
A finite test for the hypotheses of Batch.certified. The input contains
only one row sum per signature and never needs to list all alternatives.
Any refinement with those sums inherits the estimate, with the actual
number of alternatives in the loss factor.
-/
namespace C7.Batch
open C7.Pool
set_option maxHeartbeats 4500000

def collect (ps : List Bucket) :=
  (ps.map fun p => [Tag.mk p.x p.a (p.a+p.b),Tag.mk p.y p.b (p.a+p.b)]).flatten

def funded (s : List Row) (ps : List Bucket) :=
  s.all fun r => r.tags.all fun t => (collect ps).contains t

def reconcile (s : List Row) (ps : List Bucket) :=
  (collect ps).all fun t =>
    issued (fun x => x == t) s == received (fun x => x == t) ps

private theorem neither (t : Tag) (l : List Tag) (h : t ∉ l) :
    l.countP (fun x => x == t) = 0 := by
  rw [← List.count_eq_countP]
  exact List.count_eq_zero.mpr h

private theorem no_offer {s : List Row} {ps : List Bucket}
    (fund : funded s ps = true) {t : Tag} (h : t ∉ collect ps) :
    issued (fun x => x == t) s = 0 := by
  induction s with
  | nil => rfl
  | cons r s ih =>
    have e := List.all_eq_true.mp fund
    have absent : t ∉ r.tags := by
      intro h1
      have u := List.all_eq_true.mp (e r (List.mem_cons_self ..)) t h1
      exact h (List.contains_iff_mem.mp u)
    have later : funded s ps = true :=
      List.all_eq_true.mpr (fun x hx => e _ (List.mem_cons_of_mem r hx))
    change r.freq * r.tags.countP (fun x => x == t) + issued (fun x => x == t) s = 0
    rw [neither _ _ absent,ih later,Nat.mul_zero]

private theorem no_place {ps : List Bucket} {t : Tag} (h : t ∉ collect ps) :
    received (fun x => x == t) ps = 0 := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    change t ∉ Tag.mk p.x p.a (p.a+p.b) :: Tag.mk p.y p.b (p.a+p.b) :: collect ps at h
    simp only [List.mem_cons,not_or] at h
    change p.a * [Tag.mk p.x p.a (p.a+p.b)].countP (fun x => x == t) +
      p.b * [Tag.mk p.y p.b (p.a+p.b)].countP (fun x => x == t) +
      received (fun x => x == t) ps = 0
    rw [neither _ _ (by simpa using h.1),neither _ _ (by simpa using h.2.1),ih h.2.2]
    simp

private theorem as_issued (s : List Row) (f : Tag → Bool) :
    (supply s).countP f = issued f s := by
  induction s with
  | nil => rfl
  | cons r s ih =>
    change (copies r.freq r.tags ++ supply s).countP f =
      r.freq * r.tags.countP f + issued f s
    rw [List.countP_append,copies_count,ih]

private theorem as_received (ps : List Bucket) (f : Tag → Bool) :
    (inventory ps).countP f = received f ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    change (p.members ++ inventory ps).countP f =
      p.a * [Tag.mk p.x p.a (p.a+p.b)].countP f +
      p.b * [Tag.mk p.y p.b (p.a+p.b)].countP f + received f ps
    rw [List.countP_append,ih,Bucket.members,List.countP_append,copies_count,copies_count]

theorem accounted {s : List Row} {ps : List Bucket}
    (fund : funded s ps = true) (tested : reconcile s ps = true) :
    ∀ f, issued f s = received f ps := by
  have perm : (supply s).Perm (inventory ps) := by
    apply List.perm_iff_count.mpr
    intro t
    rw [List.count_eq_countP,List.count_eq_countP,as_issued,as_received]
    by_cases h : t ∈ collect ps
    · exact eq_of_beq (List.all_eq_true.mp tested t h)
    · rw [no_offer fund h,no_place h]
  intro f
  rw [← as_issued,← as_received]
  exact perm.countP_eq f

def compress (r : Row) := Row.mk r.tags r.coeff [r.terms.sum]

theorem compressed (s : List Row) (f : Tag → Bool) :
    (amounts (s.map compress)).sum = (amounts s).sum ∧
      issued f (s.map compress) = issued f s := by
  induction s with
  | nil => exact ⟨rfl,rfl⟩
  | cons r s ih =>
    have e : (compress r).freq = r.freq := by simp [compress,Row.freq]
    change (compress r).freq + (amounts (s.map compress)).sum = r.freq + (amounts s).sum ∧
      (compress r).freq * r.tags.countP f + issued f (s.map compress) =
        r.freq * r.tags.countP f + issued f s
    rw [e, ih.1,ih.2]
    exact ⟨rfl,rfl⟩

def goodRow (Z D R : Nat) (s : Row) :=
  decide (0 < s.coeff ∧
    R * s.coeff * (s.tags.map fee).prod * (10^35 + (10^23 + 1)) ≤
      Z * (s.tags.map (credit D)).prod * 10^35)

/-- The stronger reported floor inequalities imply this single test. -/
theorem interior_of_table {s summary : List Row} {ps : List Bucket}
    {Z D R k : Nat} (table : s.map compress = summary)
    (size : (amounts summary).sum = Z) (fund : funded summary ps = true)
    (balance : reconcile summary ps = true)
    (tested : summary.all (goodRow Z D R) = true)
    (mul : 0 < k) :
    let t := s.map (repeatRow k)
    let p := ps.map (repeatBucket k)
    ((10^12 + 1)*R)^(k*Z) * fees p ≤
      (k*Z+1)^(t.length + classes t) * (10^12)^(k*Z) * D^(places p) *
        multi (amounts t) * ways t := by
  subst summary
  have pass : ∀ r ∈ s, goodRow Z D R r = true := by
    intro r hr
    exact List.all_eq_true.mp tested (compress r) (List.mem_map.mpr ⟨r,hr,rfl⟩)
  apply certified _ _ _ _ mul
  · exact (compressed s (fun _ => false)).1.symm.trans size
  · intro f
    exact (compressed s f).2.symm.trans (accounted fund balance f)
  · intro r hr
    exact (of_decide_eq_true (pass r hr)).1
  · intro r hr
    exact ⟨10^23+1,Nat.lt_succ_self _,(of_decide_eq_true (pass r hr)).2⟩

#print axioms C7.Batch.accounted
#print axioms C7.Batch.interior_of_table
end C7.Batch
