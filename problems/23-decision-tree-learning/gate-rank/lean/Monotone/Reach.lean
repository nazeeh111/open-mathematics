import Monotone.Closure

namespace CubeTree.Sections
open Finset
open scoped Classical
noncomputable section

variable {I J : Type} {s : Tables I J} {U : Set I} {c d : Cube I}

lemma inside_both (inc : Increasing s) (hb : Block s U)
    (hc : Active (s c)) (hd : Active (s d)) (ne : s c ≠ s d)
    (kill : ∀ i, c i ≠ d i → ¬Active (s (change c d i))) (b : Bool) :
    ∃ i, i ∈ U ∧ c i ≠ d i ∧ d i = b := by
  have ex := exchange hb hc hd
  have some : ∃ i, i ∈ U ∧ c i ≠ d i := by
    apply Classical.byContradiction
    intro none
    apply ne
    have he : mix U c d = c := by
      funext i
      by_cases hi : i ∈ U
      · have h : c i = d i := Classical.byContradiction fun hn => none ⟨i, hi, hn⟩
        simp [mix, hi, h]
      · simp [mix, hi]
    rwa [he] at ex
  obtain ⟨i,hi,diff⟩ := some
  have eq := color inc hc (kill i diff)
  apply Classical.byContradiction
  intro none
  have avoid : ∀ k, k ∈ U → c k ≠ d k → d k ≠ b :=
    fun k hk hd' e => none ⟨k,hk,hd',e⟩
  obtain ⟨j,hj⟩ := hd b
  have no := avoid i hi diff
  have at_i : mix U c d i = change c d i i := by simp [mix, hi, change]
  cases b
  · have up : ∀ k, change c d i k ≤ mix U c d k := by
      intro k
      by_cases e : k = i
      · subst k; exact le_of_eq at_i.symm
      by_cases hk : k ∈ U
      · by_cases same : c k = d k
        · simp [mix, change, e, hk, same]
        · have h : d k = true := by simpa using avoid k hk same
          simp [mix, change, e, hk, h]
      · simp [mix, change, e, hk]
    have bad := inc _ _ up j
    have v : d i = true := by simpa using no
    rw [ex, hj, eq, v] at bad
    exact (by decide : ¬true ≤ false) bad
  · have dn : ∀ k, mix U c d k ≤ change c d i k := by
      intro k
      by_cases e : k = i
      · subst k; exact le_of_eq at_i
      by_cases hk : k ∈ U
      · by_cases same : c k = d k
        · simp [mix, change, e, hk, same]
        · have h : d k = false := by simpa using avoid k hk same
          simp [mix, change, e, hk, h]
      · simp [mix, change, e, hk]
    have bad := inc _ _ dn j
    have v : d i = false := by simpa using no
    rw [ex, hj, eq, v] at bad
    exact (by decide : ¬true ≤ false) bad

lemma closed {i j : I} (inc : Increasing s) (hb : Block s U)
    (hc : Active (s c)) (kill : ∀ k, c k ≠ d k → ¬Active (s (change c d k)))
    (hi : i ∈ U) (edge : Arc s c d i j) : j ∈ U := by
  apply Classical.byContradiction
  intro hj
  have h := outer_wins hb hc hj hi (color inc hc (kill j edge.2.1))
  have hne : i ≠ j := fun e => edge.2.2.1 (congrArg d e)
  have commute : change (change c d j) d i = change (change c d i) d j := by
    funext k
    by_cases e : k = i
    · subst k; simp [change,hne]
    by_cases e' : k = j
    · subst k; simp [change,Ne.symm hne]
    · simp [change,e,e']
  obtain ⟨x,_⟩ := hc true
  rw [commute] at h
  exact edge.2.2.1 ((edge.2.2.2 x).symm.trans (h x))

variable [Fintype I]

def reach (R : I → I → Prop) (i : I) : Finset I :=
  univ.filter (Relation.ReflTransGen R i)

lemma reach_min {R : I → I → Prop} {i j : I} (edge : R i j)
    (small : (reach R i).card ≤ (reach R j).card) : Relation.ReflTransGen R j i := by
  have sub : reach R j ⊆ reach R i := by
    intro x hx
    exact mem_filter.mpr ⟨mem_univ x, (mem_filter.mp hx).2.head edge⟩
  have h := Finset.eq_of_subset_of_card_le sub small
  have hi : i ∈ reach R i := mem_filter.mpr ⟨mem_univ _, .refl⟩
  rw [←h] at hi
  exact (mem_filter.mp hi).2

/-- Certificate for the computed sink: minimizing the number reachable in
the directed graph forces membership simultaneously for every block. -/
theorem sink (inc : Increasing s) (hc : Active (s c)) (hd : Active (s d))
    (ne : s c ≠ s d) (kill : ∀ k, c k ≠ d k → ¬Active (s (change c d k)))
    {i : I} (diff : c i ≠ d i)
    (small : ∀ j, c j ≠ d j →
      (reach (Arc s c d) i).card ≤ (reach (Arc s c d) j).card) : forced s i := by
  intro U hb
  apply Classical.byContradiction
  intro hi
  obtain ⟨j,hj,hj',v⟩ := inside_both inc hb hc hd ne kill (!d i)
  have neq : d i ≠ d j := by rw [v]; cases d i <;> decide
  have edge : Arc s c d i j :=
    ⟨diff, hj', neq, outer_wins hb hc hi hj (color inc hc (kill i diff))⟩
  have absorb : ∀ k, Relation.ReflTransGen (Arc s c d) j k → k ∈ U := by
    intro k path
    induction path with
    | refl => exact hj
    | tail _ arrow ih => exact closed inc hb hc kill ih arrow
  exact hi (absorb i (reach_min edge (small j hj')))

def gap (x y : Cube I) := univ.filter fun i => x i ≠ y i

lemma shorter {i : I} (diff : c i ≠ d i) :
    (gap (change c d i) d).card < (gap c d).card := by
  apply Finset.card_lt_card
  constructor
  · intro k hk
    have h := (mem_filter.mp hk).2
    by_cases e : k = i
    · subst k; simp [change] at h
    · exact mem_filter.mpr ⟨mem_univ _, by simpa [change,e] using h⟩
  · intro h
    have hn := h (show i ∈ gap c d from mem_filter.mpr ⟨mem_univ _,diff⟩)
    simp [gap,change] at hn

theorem closure (inc : Increasing s) (hc : Active (s c)) (hd : Active (s d))
    (ne : s c ≠ s d) : ∃ i, forced s i := by
  suffices aux : ∀ n (x : Cube I), (gap x d).card ≤ n → Active (s x) → s x ≠ s d →
      ∃ i, forced s i from aux _ c le_rfl hc ne
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro x size ax neq
    by_cases h : ∃ i, x i ≠ d i ∧ Active (s (change x d i))
    · obtain ⟨i,di,ai⟩ := h
      by_cases equal : s x = s (change x d i)
      · exact ih _ (lt_of_lt_of_le (shorter di) size) _ le_rfl ai (equal ▸ neq)
      · exact ⟨i, single ax ai equal⟩
    have kill : ∀ k, x k ≠ d k → ¬Active (s (change x d k)) :=
      fun k diff a => h ⟨k,diff,a⟩
    have nonempty : (gap x d).Nonempty := by
      apply Classical.byContradiction
      intro empty
      apply neq
      have same : x = d := by
        funext i
        exact Classical.byContradiction fun no =>
          empty ⟨i, mem_filter.mpr ⟨mem_univ _,no⟩⟩
      rw [same]
    obtain ⟨i,hi,hm⟩ := Finset.exists_min_image (gap x d)
      (fun k => (reach (Arc s x d) k).card) nonempty
    exact ⟨i, sink inc ax hd neq kill (mem_filter.mp hi).2
      (fun j dj => hm j (mem_filter.mpr ⟨mem_univ _, dj⟩))⟩

end
end CubeTree.Sections
