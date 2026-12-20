import ConeBridge

/-!
A list of cells is represented by an initial interval of Nat.
No decidability or finiteness assumption is needed on the vertex type.
In the application cells are their vertex predicates and the relation is
intersection in exactly three vertices.
-/
namespace TurnSplice

variable {A V : Type}

structure Path (S : A → Prop) (E : A → A → Prop) (n : Nat) (f : Nat → A) : Prop where
  positive : 0 < n
  valid : ∀ i, i < n → S (f i)
  onto : ∀ a, S a → ∃ i, i < n ∧ f i = a
  unique : ∀ i j, i < n → j < n → f i = f j → i = j
  step : ∀ i, i+1 < n → E (f i) (f (i+1))

def insert (f g : Nat → A) (k m i : Nat) : A :=
  if i < k then f i else if i < k+m then g (i-k) else f (i+1-m)

def replaced (S T : A → Prop) (a x : A) : Prop := (S x ∧ x ≠ a) ∨ T x

set_option maxHeartbeats 2000000 in
/-- Retain every old entry except slot k, traversing exactly the new set
there. No condition is required at a missing predecessor or successor. -/
theorem splice {S T : A → Prop} {E : A → A → Prop}
    {n m k : Nat} {f g : Nat → A}
    (p : Path S E n f) (q : Path T E m g)
    (slot : k < n) (apart : ∀ a, S a → T a → False)
    (joinL : 0 < k → E (f (k-1)) (g 0))
    (joinR : k+1 < n → E (g (m-1)) (f (k+1))) :
    Path (replaced S T (f k)) E (n+m-1) (insert f g k m) := by
  have mp := q.positive
  have ne : ∀ i j, i < n → j < m → f i ≠ g j := by
    intro i j hi hj h
    have h' := p.valid i hi
    rw [h] at h'
    exact apart _ h' (q.valid j hj)
  have old : ∀ i, i < n → i ≠ k → replaced S T (f k) (f i) := by
    intro i hi hk
    exact .inl ⟨p.valid i hi, fun h => hk (p.unique _ _ hi slot h)⟩
  constructor
  · omega
  · intro i hi
    unfold insert
    split
    · apply old <;> omega
    split
    · exact .inr (q.valid _ (by omega))
    · apply old <;> omega
  · intro a ha
    rcases ha with ⟨hs,hk⟩|ht
    · obtain ⟨i,hi,h⟩ := p.onto a hs
      have nk : i ≠ k := fun e => hk (h.symm.trans (congrArg f e))
      by_cases less : i < k
      · exact ⟨i,by omega,by simp [insert,less,h]⟩
      · refine ⟨i+m-1,by omega,?_⟩
        rw [insert,if_neg (by omega),if_neg (by omega),
          show i+m-1+1-m = i by omega,h]
    · obtain ⟨i,hi,h⟩ := q.onto a ht
      refine ⟨k+i,by omega,?_⟩
      rw [insert,if_neg (by omega),if_pos (by omega),
        show k+i-k = i by omega,h]
  · intro i j hi hj h
    unfold insert at h
    split at h
    · split at h
      · exact p.unique _ _ (by omega) (by omega) h
      · split at h
        · exact (ne _ _ (by omega) (by omega) h).elim
        · have := p.unique _ _ (by omega) (by omega) h
          omega
    · split at h
      · split at h
        · exact (ne _ _ (by omega) (by omega) h.symm).elim
        · split at h
          · have := q.unique _ _ (by omega) (by omega) h
            omega
          · exact (ne _ _ (by omega) (by omega) h.symm).elim
      · split at h
        · have := p.unique _ _ (by omega) (by omega) h
          omega
        · split at h
          · exact (ne _ _ (by omega) (by omega) h).elim
          · have := p.unique _ _ (by omega) (by omega) h
            omega
  · intro i hi
    unfold insert
    by_cases left : i+1 < k
    · rw [if_pos (by omega),if_pos left]
      exact p.step _ (by omega)
    by_cases enter : i < k
    · rw [if_pos enter,if_neg left,if_pos (by omega),
        show i+1-k = 0 by omega,show i = k-1 by omega]
      exact joinL (by omega)
    rw [if_neg enter,if_neg left]
    by_cases inner : i+1 < k+m
    · rw [if_pos (by omega),if_pos inner,show i+1-k = i-k+1 by omega]
      exact q.step _ (by omega)
    by_cases leave : i < k+m
    · rw [if_pos leave,if_neg inner,show i-k = m-1 by omega,
        show i+1+1-m = k+1 by omega]
      exact joinR (by omega)
    · rw [if_neg leave,if_neg inner,show i+1+1-m = i+1-m+1 by omega]
      exact p.step _ (by omega)

abbrev Cell (V : Type) := V → Prop

def common (card : Cell V → Prop) (a b : Cell V) : Prop :=
  card (fun x => a x ∧ b x)

def cone (p : V) (t : Cell V) : Cell V := fun x => x = p ∨ t x

def cones (p : V) (B : Cell V → Prop) (a : Cell V) : Prop :=
  ∃ b, B b ∧ cone p b = a

open ConeBridge (ExactlyTwo ExactlyThree adjoin_fresh)

/-- Lifting a path of triangular bases to tetrahedra. -/
theorem lift {B : Cell V → Prop} {m : Nat} {g : Nat → Cell V}
    {p : V} (q : Path B (common ExactlyTwo) m g)
    (fresh : ∀ t, B t → ¬ t p) :
    Path (cones p B) (common ExactlyThree) m (fun i => cone p (g i)) := by
  constructor
  · exact q.positive
  · intro i hi
    exact ⟨g i,q.valid i hi,rfl⟩
  · rintro a ⟨t,ht,rfl⟩
    obtain ⟨i,hi,h⟩ := q.onto t ht
    exact ⟨i,hi,congrArg (cone p) h⟩
  · intro i j hi hj h
    apply q.unique i j hi hj
    funext x
    by_cases eq : x = p
    · subst x
      exact propext (iff_of_false (fresh _ (q.valid i hi)) (fresh _ (q.valid j hj)))
    · have hx := congrFun h x
      simpa [cone,eq] using hx
  · intro i hi
    have d : (fun x => cone p (g i) x ∧ cone p (g (i+1)) x) =
        (fun x => x = p ∨ g i x ∧ g (i+1) x) := by
      funext x
      by_cases e : x = p <;> simp [cone,e]
    have b : ¬ (g i p ∧ g (i+1) p) :=
      fun h => fresh _ (q.valid i (by omega)) h.1
    unfold common
    rw [d]
    exact (adjoin_fresh (P := fun x => g i x ∧ g (i+1) x) b).mpr (q.step i hi)

/-- Hamiltonian splice stated with whole face contacts and triangular bases. -/
theorem cone_splice {H B : Cell V → Prop} {n m k : Nat}
    {f g : Nat → Cell V} (p : V)
    (host : Path H (common ExactlyThree) n f)
    (base : Path B (common ExactlyTwo) m g)
    (outside : ∀ t, B t → ¬ t p)
    (distinct : ∀ t, B t → ¬ H (cone p t))
    (slot : k < n)
    (contactL : 0 < k → common ExactlyThree (f (k-1)) (cone p (g 0)))
    (contactR : k+1 < n → common ExactlyThree (cone p (g (m-1))) (f (k+1))) :
    Path (replaced H (cones p B) (f k)) (common ExactlyThree)
      (n+m-1) (insert f (fun i => cone p (g i)) k m) := by
  apply splice host (lift base outside) slot _ contactL contactR
  rintro _ ha ⟨t,ht,rfl⟩
  exact distinct t ht ha

#print axioms splice
#print axioms lift
#print axioms cone_splice
end TurnSplice
