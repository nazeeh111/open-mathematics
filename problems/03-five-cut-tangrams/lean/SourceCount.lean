import Source

namespace Tangrams.Source

private theorem nodup_length_le {α : Type} [DecidableEq α] {u v : List α}
    (hn : u.Nodup) (hs : u ⊆ v) : u.length ≤ v.length := by
  induction u generalizing v with
  | nil => simp
  | cons a u ih =>
    obtain ⟨ha, hu⟩ := List.nodup_cons.mp hn
    have hav : a ∈ v := hs (by simp)
    have hus : u ⊆ v.erase a := by
      intro b hb
      have hba : b ≠ a := by
        intro h
        subst b
        exact ha hb
      exact (List.mem_erase_of_ne hba).mpr (hs (by simp [hb]))
    have hl := ih hu hus
    rw [List.length_erase_of_mem hav] at hl
    have hp : 0 < v.length := List.length_pos_of_mem hav
    simp only [List.length_cons]
    omega

private theorem sum_const (w : List α) (value : Nat) :
    (w.map (fun _ => value)).sum = w.length * value := by
  induction w with
  | nil => simp
  | cons x xs ih => simp [ih, Nat.add_mul, Nat.add_comm]

private theorem filter_split (p : α → Bool) (w : List α) :
    (w.filter p).length + (w.filter (fun x => !p x)).length = w.length := by
  induction w with
  | nil => simp
  | cons x xs ih =>
    cases h : p x <;> simp [h] <;> omega

theorem finRange_covers {q : Nat} (a : Fin q) : a ∈ List.finRange q := by
  refine List.mem_iff_getElem.mpr ⟨a.val, by simp, ?_⟩
  apply Fin.ext
  simp [List.getElem_finRange]

private theorem finRange_nodup (q : Nat) : (List.finRange q).Nodup := by
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj hij h
  have hval := congrArg Fin.val h
  simp [List.getElem_finRange] at hval
  omega

private def nextWords {q : Nat} (xs : List (List (Fin q))) : List (List (Fin q)) :=
  xs.flatMap (fun w => (List.finRange q).map (fun a => w ++ [a]))

private noncomputable def sep {q : Nat} (w : List (Fin q)) : Bool :=
  @decide _ (Classical.propDecidable (Separated w))

private noncomputable def goodWords (q : Nat) : Nat → List (List (Fin q))
  | 0 => [[]]
  | n + 1 => (nextWords (goodWords q n)).filter sep

private theorem nextWords_length {q : Nat} (ws : List (List (Fin q))) :
    (nextWords ws).length = ws.length * q := by
  simp [nextWords, List.length_flatMap, sum_const]

private theorem nextWords_mem {q : Nat} {ws : List (List (Fin q))} {w : List (Fin q)} :
    w ∈ nextWords ws ↔ ∃ u ∈ ws, ∃ a, w = u ++ [a] := by
  constructor
  · intro hw
    obtain ⟨u, hu, hmap⟩ := List.mem_flatMap.mp hw
    obtain ⟨a, _, ha⟩ := List.mem_map.mp hmap
    exact ⟨u, hu, a, ha.symm⟩
  · rintro ⟨u, hu, a, rfl⟩
    exact List.mem_flatMap.mpr ⟨u, hu, List.mem_map.mpr ⟨a, finRange_covers a, rfl⟩⟩

private theorem goodWords_mem {q n : Nat} {w : List (Fin q)} :
    w ∈ goodWords q n ↔ w.length = n ∧ Separated w := by
  induction n generalizing w with
  | zero =>
    have hs : Separated ([] : List (Fin q)) := by
      intro i d t hd ht hr
      have h := hr.1
      simp at h
      omega
    simpa [goodWords] using (show w = [] ↔ w = [] ∧ Separated w by
      constructor
      · rintro rfl; exact ⟨rfl, hs⟩
      · exact And.left)
  | succ n ih =>
    simp only [goodWords, List.mem_filter, nextWords_mem, sep, decide_eq_true_eq]
    constructor
    · rintro ⟨⟨u, hu, a, rfl⟩, hs⟩
      exact ⟨by simp [(ih.mp hu).1], hs⟩
    · rintro ⟨hlen, hsep⟩
      have hidx : n < w.length := by omega
      have hw : w.take n ++ [w[n]] = w := by
        calc
          _ = w.take (n + 1) := by
            simpa only [List.concat_eq_append] using List.take_concat_get hidx
          _ = w := by rw [← hlen, List.take_length]
      refine ⟨⟨w.take n, ih.mpr ⟨by simp [hlen], ?_⟩, w[n], hw.symm⟩, hsep⟩
      exact separated_prefix (hw ▸ hsep)

private theorem nextWords_nodup {q n : Nat} {ws : List (List (Fin q))}
    (hn : ws.Nodup) (hl : ∀ w ∈ ws, w.length = n) : (nextWords ws).Nodup := by
  apply List.pairwise_flatMap.mpr
  constructor
  · intro u _
    apply (finRange_nodup q).map
    intro a b hne h
    have hp := (List.append_inj h rfl).2
    exact hne (by simpa using hp)
  · apply List.pairwise_iff_getElem.mpr
    intro i j hi hj hij x hx y hy he
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hx
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp hy
    have hli := hl _ (List.getElem_mem hi)
    have hlj := hl _ (List.getElem_mem hj)
    exact List.pairwise_iff_getElem.mp hn i j hi hj hij (List.append_inj_left he (hli.trans hlj.symm))

private theorem goodWords_nodup (q n : Nat) : (goodWords q n).Nodup := by
  induction n with
  | zero => simp [goodWords]
  | succ n ih =>
    exact (nextWords_nodup ih (fun _ hw => (goodWords_mem.mp hw).1)).filter _

private def copySuffix {α : Type} (u : List α) (d t : Nat) : List α :=
  u ++ (u.drop (u.length - d)).take t

/-- The distance and length select a copy wholly inside the retained prefix. -/
private theorem copySuffix_recovers {α : Type} {w : List α} {i d t : Nat}
    (hr : Repeat w i d t) (hlen : i + d + t = w.length) (hdt : t ≤ d) :
    copySuffix (w.take (i + d)) d t = w := by
  have ht : (w.take (i + d)).length = i + d := by
    simp [Nat.min_eq_left (by omega : i + d ≤ w.length)]
  have hsub : (w.take (i + d)).length - d = i := by omega
  have hs : ((w.take (i + d)).drop i |>.take t).length = t := by
    simp only [List.length_take, List.length_drop, ht]
    omega
  unfold copySuffix
  rw [hsub]
  apply List.ext_getElem?
  intro j
  by_cases hp : j < i + d
  · rw [List.getElem?_append_left (by omega)]
    simp [List.getElem?_take, hp]
  rw [List.getElem?_append_right (by omega), ht]
  by_cases hfull : j < w.length
  · have hj : j - (i + d) < t := by omega
    have hk : i + (j - (i + d)) < i + d := by omega
    simp only [List.getElem?_take, if_pos hj, List.getElem?_drop, if_pos hk]
    have he := hr.2 (j - (i + d)) hj
    have hj' : i + d + (j - (i + d)) = j := by omega
    simpa only [hj'] using he
  · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]

private noncomputable def singleFaults (q n : Nat) : List (List (Fin q)) :=
  (goodWords q n).flatMap (fun u =>
    (List.range 9).map (fun d => copySuffix u (d + 1) 1))

private noncomputable def multipleFaults (q m t : Nat) : List (List (Fin q)) :=
  (goodWords q m).flatMap (fun u =>
    (List.range 10).map (fun d => copySuffix u (10 * (t - 1) + d) t))

private noncomputable def allMultipleFaults (q N : Nat) : Nat → List (List (Fin q))
  | 0 => []
  | m + 1 => allMultipleFaults q N m ++ multipleFaults q m (N - m)

private noncomputable def count (q n : Nat) : Nat := (goodWords q n).length

private theorem single_count (q n : Nat) : (singleFaults q n).length = 9 * count q n := by
  simp [singleFaults, count, List.length_flatMap, sum_const, Nat.mul_comm]

private theorem multiple_count (q n t : Nat) :
    (multipleFaults q n t).length = 10 * count q n := by
  simp [multipleFaults, count, List.length_flatMap, sum_const, Nat.mul_comm]

private theorem allMultiple_count (q N n : Nat) :
    (allMultipleFaults q N n).length = 10 * countBelow (count q) n := by
  induction n with
  | zero => simp [allMultipleFaults, countBelow]
  | succ n ih =>
    simp only [allMultipleFaults, countBelow, List.length_append, ih, multiple_count]
    omega

private theorem allMultiple_mem {q N n m t : Nat} {w : List (Fin q)}
    (hm : m < n) (ht : t = N - m) (hw : w ∈ multipleFaults q m t) :
    w ∈ allMultipleFaults q N n := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [allMultipleFaults, List.mem_append]
    by_cases h : m = n
    · subst m; exact Or.inr (ht ▸ hw)
    · exact Or.inl (ih (by omega))

/-- The candidate list may contain duplicates and unused candidates. It still
covers every bad extension, which suffices for the count. -/
private theorem bad_covered {q n : Nat} {w : List (Fin q)}
    (hw : w ∈ (nextWords (goodWords q n)).filter (fun w => !sep w)) :
    w ∈ singleFaults q n ++ allMultipleFaults q (n + 1) n := by
  obtain ⟨hw, hbad⟩ := List.mem_filter.mp hw
  have hbad' : ¬ Separated w := by
    simpa [sep] using hbad
  obtain ⟨u, hu, a, rfl⟩ := nextWords_mem.mp hw
  obtain ⟨huLen, huSep⟩ := goodWords_mem.mp hu
  obtain ⟨i, d, t, hd, ht, hlt, hr, hlen, hge⟩ := failed_extension huSep hbad'
  have hsize : (u ++ [a]).length = n + 1 := by simp [huLen]
  have hdt : t ≤ d := by omega
  have hrec := copySuffix_recovers hr hlen hdt
  simp only [List.mem_append]
  by_cases hsingle : t = 1
  · subst t
    left
    apply List.mem_flatMap.mpr
    refine ⟨u, hu, List.mem_map.mpr ⟨d - 1, List.mem_range.mpr (by omega), ?_⟩⟩
    have hs : d - 1 + 1 = d := by omega
    have hi : i + d = u.length := by omega
    simpa [hi, List.take_append_of_le_length, hs] using hrec
  · right
    have hm : i + d < n := by omega
    have hmatch : t = n + 1 - (i + d) := by omega
    apply allMultiple_mem hm hmatch
    apply List.mem_flatMap.mpr
    have hGood : ((u ++ [a]).take (i + d)) ∈ goodWords q (i + d) := by
      rw [List.take_append_of_le_length (by omega)]
      apply goodWords_mem.mpr
      refine ⟨by simp [List.length_take, Nat.min_eq_left (by omega : i + d ≤ u.length)], ?_⟩
      have hu' := huSep
      rw [← List.take_append_drop (i + d) u] at hu'
      exact separated_prefix hu'
    refine ⟨_, hGood, List.mem_map.mpr ⟨d - 10 * (t - 1), List.mem_range.mpr (by omega), ?_⟩⟩
    have hd' : 10 * (t - 1) + (d - 10 * (t - 1)) = d := by omega
    simpa only [hd'] using hrec

/-- Subtract the upper bound for bad extensions from all one-letter extensions. -/
private theorem counting_step {q : Nat} (hq : 17 ≤ q) (n : Nat) :
    8 * count q n ≤ count q (n + 1) + 10 * countBelow (count q) n := by
  have hn := nextWords_nodup (goodWords_nodup q n) (fun _ hw => (goodWords_mem.mp hw).1)
  have hbad := nodup_length_le (hn.filter (fun w => !sep w)) (fun _ => bad_covered)
  have hsplit := filter_split sep (nextWords (goodWords q n))
  rw [nextWords_length] at hsplit
  rw [List.length_append, single_count, allMultiple_count] at hbad
  change count q (n + 1) + _ = count q n * q at hsplit
  have hletters := Nat.mul_le_mul_right (count q n) hq
  rw [Nat.mul_comm q] at hletters
  omega

theorem exists_separated_source_of_le {q : Nat} (hq : 17 ≤ q) :
    ∃ word : Nat → Fin q, ∀ n, Separated ((List.range n).map word) := by
  apply infinite_from_arbitrarily_long (alphabet := List.finRange q) finRange_covers
  · intro u v
    exact separated_prefix
  · intro n
    have hcount : ∀ j, 0 < count q j := by
      intro j
      induction j with
      | zero => simp [count, goodWords]
      | succ j ih =>
        have hg := growth (count q) (counting_step hq) j
        omega
    have hpos := hcount n
    obtain ⟨w, hw⟩ := List.exists_mem_of_length_pos hpos
    obtain ⟨hl, hs⟩ := goodWords_mem.mp hw
    exact ⟨w, by omega, hs⟩

theorem exists_separated_source :
    ∃ word : Nat → Fin 17, ∀ n, Separated ((List.range n).map word) :=
  exists_separated_source_of_le (by decide)

#print axioms exists_separated_source_of_le

end Tangrams.Source
