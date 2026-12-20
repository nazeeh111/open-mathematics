import Direct.FirstExact

/-! Finite majorization via a cap chosen at the first unretained count. -/

open Finset
open scoped Classical
noncomputable section
namespace Direct.First
set_option maxHeartbeats 1100000

variable {n d k : ℕ}
abbrev Full (n d : ℕ) := Order (id : Point n → Point n) d

/-- Total mass, in units of one input. -/
def covered (o : Full n d) (J : Finset ℕ) :=
  ∑ i ∈ J, (region o i).card

def large (o : Full n d) (a : ℕ) :=
  (names o).filter (fun i => a < (region o i).card)

theorem all_count (o : Full n d) : covered o (names o) = 2^n := by
  have g := sum_card_fiberwise_eq_card_filter (univ : Finset (Point n)) (names o) o.rule
  have e : univ.filter (fun u => o.rule u ∈ names o) = (univ : Finset (Point n)) := by
    ext u
    simp [names,show ∃ y, o.rule y = o.rule u from ⟨u,rfl⟩]
  unfold covered region
  rw [g,e,card_univ]
  simp [Point]

theorem size_le (o : Full n d) (i : ℕ) : (region o i).card ≤ 2^n := by
  have h := card_le_univ (region o i)
  simpa [Point] using h

theorem cover_bound (o : Full n d) (J : Finset ℕ)
    (sub : J ⊆ names o) (a : ℕ) :
    covered o J + capped o (names o) a ≤ 2^n + J.card * a := by
  let W := names o \ J
  have p : covered o W + covered o J = 2^n :=
    (sum_sdiff sub).trans (all_count o)
  have q : capped o W a + capped o J a = capped o (names o) a := sum_sdiff sub
  have l : capped o W a ≤ covered o W := sum_le_sum fun i _ => min_le_left _ _
  have r : capped o J a ≤ J.card * a := by
    rw [←smul_eq_mul,←sum_const]
    exact sum_le_sum fun i _ => min_le_right _ _
  omega

/-- Pick at most k names with equality in the threshold inequality. -/
theorem threshold (o : Full n d) (k : ℕ) :
    ∃ a ≤ 2^n, ∃ J ⊆ names o, J.card ≤ k ∧
      covered o J + capped o (names o) a = 2^n + k*a := by
  have ex : ∃ a, (large o a).card ≤ k := by
    use 2^n
    have h : large o (2^n) = ∅ := by
      ext i
      simp [large, not_lt_of_ge (size_le o i)]
    simp [h]
  let a := Nat.find ex
  have few : (large o a).card ≤ k := Nat.find_spec ex
  have bound : a ≤ 2^n := by
    apply Nat.find_min'
    have h : large o (2^n) = ∅ := by
      ext i
      simp [large,not_lt_of_ge (size_le o i)]
    simp [h]
  refine ⟨a,bound,?_⟩
  by_cases zero : a = 0
  · have u : large o a = names o := by
      ext i
      simp [large,zero]
    exact ⟨names o, Subset.rfl, u ▸ few, by simp [zero,all_count,capped]⟩
  have smaller : large o a ⊆ large o (a-1) := by
    intro i hi
    exact mem_filter.mpr ⟨(mem_filter.mp hi).1,
      lt_of_le_of_lt (Nat.sub_le _ _) (mem_filter.mp hi).2⟩
  have many : k ≤ (large o (a-1)).card := by
    have big := Nat.find_min ex (show a-1 < Nat.find ex by change a-1 < a; omega)
    omega
  obtain ⟨J,lo,hi,num⟩ := exists_subsuperset_card_eq smaller few many
  have sub : J ⊆ names o := hi.trans (filter_subset _ _)
  refine ⟨J,sub,num.le,?_⟩
  let W := names o \ J
  have p : covered o W + covered o J = 2^n := (sum_sdiff sub).trans (all_count o)
  have q : capped o W a + capped o J a = capped o (names o) a := sum_sdiff sub
  have r : capped o J a = k*a := by
    rw [←num,←smul_eq_mul,←sum_const,capped]
    apply sum_congr rfl
    intro i hi'
    have g := (mem_filter.mp (hi hi')).2
    exact min_eq_right (by omega)
  have l : capped o W a = covered o W := by
    apply sum_congr rfl
    intro i hi'
    obtain ⟨belongs,missing⟩ := mem_sdiff.mp hi'
    exact min_eq_left (le_of_not_gt (fun z => missing (lo (mem_filter.mpr ⟨belongs,z⟩))))
  omega

/-- Finite majorization without sorting. Every choice of at most k
scanner cells has a counterpart covering at least as much mass. -/
theorem majorization (o : Full n d) (J : Finset ℕ)
    (s : J ⊆ names (Scan.list n d)) (num : J.card ≤ k) :
    ∃ T ⊆ names o, T.card ≤ k ∧ covered (Scan.list n d) J ≤ covered o T := by
  obtain ⟨a,ha,T,sub,few,eq⟩ := threshold o k
  refine ⟨T,sub,few,?_⟩
  have c := cover_bound _ _ s a
  have l := least o a ha
  have r := Nat.mul_le_mul_right a num
  omega

end Direct.First
