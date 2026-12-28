import Direct.ProbeMass

/-! Pivots for a family of parities. The priority is chosen once,
independently of the right-hand side. Changing free bits of small
priority can affect pivots only at those or smaller priorities. -/

open Finset UniformBarrier
open scoped Classical
noncomputable section

namespace Direct.Ordered

variable {I J : Type}

def move (x y z : Input I) : Input I := fun i => Bool.xor (z i) (Bool.xor (x i) (y i))

def parity (x : Input I) (m : List I) := m.foldr (fun i b => Bool.xor (x i) b) false

def questions (m : J → List I) (x : Input I) : Input J := fun j => parity x (m j)

def outside (D : Finset I) (x y : Input I) := ∀ i ∉ D, x i = y i

variable (m : J → List I) (priority : I → ℕ)

/-- The value of every pivot is uniquely determined by the questions
and the other coordinates. -/
def Independent (D : Finset I) :=
  ∀ x y, questions m x = questions m y → outside D x y → x = y

/-- Every free coordinate has an exchange supported on itself and
pivots of no greater priority. -/
def Exchange (D : Finset I) (i : I) :=
  ∃ a b, questions m a = questions m b ∧ a i ≠ b i ∧
    ∀ j, a j ≠ b j → j ≠ i → j ∈ D ∧ priority j ≤ priority i

theorem greedy (U : Finset I) :
    ∃ D ⊆ U, Independent m D ∧ ∀ i ∈ U, i ∉ D → Exchange m priority D i := by
  induction U using Finset.strongInductionOn
  rename_i U ih
  obtain empty | nonempty := U.eq_empty_or_nonempty
  · subst U; exact ⟨∅,Subset.rfl,fun x y _ eq => funext fun i => eq i (by simp),by simp⟩
  obtain ⟨i,hi,best⟩ := exists_max_image U priority nonempty
  obtain ⟨D,sub,ok,can⟩ := ih _ (erase_ssubset hi)
  have fits := sub.trans (erase_subset i U)
  by_cases add : Independent m (insert i D)
  · refine ⟨insert i D,insert_subset hi fits,add,?_⟩
    intro j hj outsideD
    obtain ⟨diff,free⟩ := not_or.mp (fun h => outsideD (mem_insert.mpr h))
    obtain ⟨x,y,eq,ne,loc⟩ := can j (mem_erase.mpr ⟨diff,hj⟩) free
    exact ⟨x,y,eq,ne,fun k hk dn => ⟨mem_insert_of_mem (loc k hk dn).1,(loc k hk dn).2⟩⟩
  refine ⟨D,fits,ok,?_⟩
  intro j hj free
  by_cases same : j = i
  · subst j
    unfold Independent at add
    push_neg at add
    obtain ⟨x,y,eq,out,ne⟩ := add
    refine ⟨x,y,eq,?_,?_⟩
    · intro bad; apply ne; refine ok x y eq ?_
      intro k hk
      by_cases b : k = i
      · exact b ▸ bad
      exact out k (by simp [b,hk])
    intro k disagree other
    have mem : k ∈ D := by by_contra ex; exact disagree (out k (by simp [other,ex]))
    exact ⟨mem,best k (fits mem)⟩
  exact can j (mem_erase.mpr ⟨same,hj⟩) free

theorem move_parity (x y z : Input I) (A : List I) :
    parity (move x y z) A = Bool.xor (parity z A) (Bool.xor (parity x A) (parity y A)) := by
  induction A
  · rfl
  rename_i i A ih
  simp only [parity,List.foldr] at ih ⊢
  rw [ih]
  exact (show ∀ i j k a b c : Bool, ((i ^^ (j ^^ k)) ^^ (a ^^ (b ^^ c))) =
      ((i ^^ a) ^^ ((j ^^ b) ^^ (k ^^ c))) by decide) _ _ _ _ _ _

theorem stable {x y : Input I} (same : questions m x = questions m y)
    (z : Input I) : questions m (move x y z) = questions m z := by
  funext j
  have eq : parity x (m j) = parity y (m j) := congrFun same j
  unfold questions
  rw [move_parity,eq]; cases parity y (m j) <;> simp

variable {D : Finset I}

theorem flip (ability : ∀ i, i ∉ D → Exchange m priority D i)
    (i : I) (free : i ∉ D) (x : Input I) :
    ∃ z, questions m z = questions m x ∧ z i ≠ x i ∧
      ∀ j, j ≠ i → (j ∉ D ∨ priority i < priority j) → z j = x j := by
  obtain ⟨a,b,same,ne,loc⟩ := ability _ free
  refine ⟨move a b x,stable m same x,?_,?_⟩
  · exact (show ∀ u v w : Bool, v ≠ w → (u ^^ (v ^^ w)) ≠ u by decide) _ _ _ ne
  intro j diff p
  have eq : a j = b j := by
    by_contra wrong
    obtain ⟨mem,le⟩ := loc j wrong diff
    exact p.elim (fun outside => outside mem) (fun lt => (Nat.not_lt.mpr le) lt)
  unfold move; rw [eq]; cases b j <;> simp

theorem prescribe (ability : ∀ i, i ∉ D → Exchange m priority D i)
    (x y : Input I) (b : ℕ) (F : Finset I)
    (fits : ∀ i ∈ F, i ∉ D ∧ priority i ≤ b) :
    ∃ z, questions m z = questions m x ∧ (∀ i ∈ F, z i = y i) ∧
      ∀ j, j ∉ F → (j ∉ D ∨ b < priority j) → z j = x j := by
  induction F using Finset.induction_on
  · exact ⟨x,rfl,by simp,fun _ _ _ => rfl⟩
  rename_i i F outsideF ih
  obtain ⟨free,low⟩ := fits i (mem_insert_self i F)
  obtain ⟨z,same,met,left⟩ := ih (fun a ha => fits a (mem_insert_of_mem ha))
  by_cases eq : z i = y i
  · refine ⟨z,same,?_,?_⟩
    · intro j hj; rcases mem_insert.mp hj with rfl | hj; exact eq; exact met j hj
    exact fun j hj => left j (fun h => hj (mem_insert_of_mem h))
  obtain ⟨u,ok,ne,keep⟩ := flip m priority ability i free z
  refine ⟨u,ok.trans same,?_,?_⟩
  · intro j hj
    rcases mem_insert.mp hj with rfl | hj
    · exact (show ∀ a b c : Bool, a ≠ b → b ≠ c → a = c by decide) _ _ _ ne eq
    have nz : j ≠ i := fun e => outsideF (e ▸ hj)
    exact (keep j nz (Or.inl (fits _ (mem_insert_of_mem hj)).1)).trans (met j hj)
  intro j hj unchanged
  obtain ⟨other,notin⟩ := not_or.mp (fun p => hj (mem_insert.mpr p))
  exact (keep j other (unchanged.imp_right (lt_of_le_of_lt low))).trans (left j notin unchanged)

theorem cost [Fintype J] (basis : Independent m D) : D.card ≤ Fintype.card J := by
  let fill := fun p : D → Bool => overwrite D (fun _ => false) p
  have inj : Function.Injective (fun p => questions m (fill p)) := by
    intro x y eq
    have same := basis (fill x) (fill y) eq (fun i hi => by simp [fill,overwrite,hi])
    funext i
    simpa [fill,overwrite] using congrFun same i.val
  apply (Nat.pow_le_pow_iff_right (by decide : (1 : ℕ) < 2)).mp
  simpa [Input,Fintype.card_fun] using Fintype.card_le_of_injective _ inj

variable [Fintype I]

theorem solve (ability : ∀ i, i ∉ D → Exchange m priority D i)
    (x y : Input I) (b : ℕ) (agree : ∀ i ∉ D, b < priority i → x i = y i) :
    ∃ z, questions m z = questions m x ∧ outside D z y ∧
      ∀ j, b < priority j → z j = x j := by
  let F := univ.filter fun i => i ∉ D ∧ priority i ≤ b
  obtain ⟨z,eq,set,unchanged⟩ := prescribe m priority ability x y b F
    (fun _ hi => (mem_filter.mp hi).2)
  refine ⟨z,eq,?_,?_⟩
  · intro i free
    by_cases small : priority i ≤ b
    · exact set i (mem_filter.mpr ⟨mem_univ _,free,small⟩)
    have outsideF : i ∉ F := by simp [F,small]
    exact (unchanged i outsideF (Or.inl free)).trans (agree i free (lt_of_not_ge small))
  intro j later
  exact unchanged j (fun h => not_le.mpr later (mem_filter.mp h).2.2) (Or.inr later)

/-- Each parity transcript has a representation with pivots chosen
once. Two completions agreeing on the late free bits agree on every
late bit, simultaneously for all cuts. -/
theorem pivots [Fintype J] :
    ∃ D : Finset I, D.card ≤ Fintype.card J ∧ Independent m D ∧
      (∀ x y, ∃ z, questions m z = questions m x ∧ outside D z y) ∧
      (∀ (x y : Input I), questions m x = questions m y →
        ∀ b : ℕ, (∀ i ∉ D, b < priority i → x i = y i) →
          ∀ i, b < priority i → x i = y i) := by
  obtain ⟨P,_,ok,localEdits⟩ := greedy m priority univ
  have ability := fun i => localEdits i (mem_univ _)
  refine ⟨P,cost m ok,ok,?_,?_⟩
  · intro x y
    let b := univ.sup priority
    have cap : ∀ i, priority i ≤ b := fun i => le_sup (f := priority) (mem_univ i)
    obtain ⟨z,q,fill,_⟩ := solve m priority ability x y b (fun i _ h => (not_le.mpr h (cap i)).elim)
    exact ⟨z,q,fill⟩
  intro x y eq b agree i hi
  obtain ⟨z,q,fill,high⟩ := solve m priority ability x y b agree
  have same : z = y := ok z y (q.trans eq) fill
  exact (high i hi).symm.trans (congrFun same i)

end Direct.Ordered
