import Channel

namespace IntervalAvoidance.Channel
open StateAvoidance

variable {S : Type} {δ : S → Fin 2 → S} {t : Layout} {q : S} {G O : Nat → S}
    (H : Channel δ t q G O)

structure OnGate (t : Layout) (q : S) (G O : Nat → S) (R : S → Prop) : Prop where
  chain : R q
  guard : R (G 0)
  anchors : ∀ i < t.m, R (O i)
  unique : ∀ i < t.D, R (G i) → i = 0

private theorem mod_ne {m z i j : Nat} (p : 0 < m) (hi : i < m) (hj : j < m)
    (ne : i ≠ j) : (z+i)%m ≠ (z+j)%m := by
  have r (h : Nat) (l : h < m) :
      (z+h)%m = if z%m+h < m then z%m+h else z%m+h-m := by
    have := Nat.mod_lt z p
    rw [← Nat.mod_add_mod]
    split
    · next lt => exact Nat.mod_eq_of_lt lt
    · next le =>
      rw [Nat.mod_eq_sub_mod (by omega : z%m+h ≥ m)]
      exact Nat.mod_eq_of_lt (by omega)
  rw [r _ hi,r _ hj]
  split <;> split <;> omega

variable {R : S → Prop} (A : OnGate t q G O R)
include H A in
theorem delete (T : List S) (h : T.length < t.p)
    (no : q ∉ T) (ng : G 0 ∉ T) :
    Full δ t q G O (fun x => R x ∧ x ∉ T) [] T.length := by
  classical
  refine ⟨⟨q,⟨A.chain,no⟩,rfl⟩,⟨G 0,⟨A.guard,ng⟩,rfl⟩,fun z => ?_⟩
  let f := fun i => O ((z+i)%t.m)
  let I := List.range (T.length+1)
  have clean : (I.map f).Nodup := by
    apply List.pairwise_map.mpr
    refine List.Pairwise.imp_of_mem ?_ (show I.Nodup from List.nodup_range)
    intro i j hi hj ne eq
    have ai := List.mem_range.mp hi
    have aj := List.mem_range.mp hj
    have := t.mass
    exact mod_ne (z:=z) t.size.1 (by omega) (by omega) ne
      (H.separate _ _ (Nat.mod_lt _ t.size.1) (Nat.mod_lt _ t.size.1) eq)
  apply Classical.byContradiction
  intro nohit
  have sub : I.map f ⊆ T := by
    intro y hy
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hy
    have ai := List.mem_range.mp hi
    exact Classical.byContradiction fun miss => nohit
      ⟨i,by omega,_,⟨A.anchors _ (Nat.mod_lt _ t.size.1),miss⟩,rfl⟩
  have n := nodupLengthLe _ _ clean sub
  rw [List.length_map] at n
  unfold I at n
  rw [List.length_range] at n
  omega

/- A return block whose new test misses both protected points has to
    pay in block length, number of new inputs, or both. -/
include H A in
theorem dichotomy (T U : List S) (v : Word)
    (back : ∀ x, R x → R (run δ x v))
    (pull : ∀ x, R x → (x ∈ U ↔ run δ x v ∈ T))
    (meet : q ∈ T ∨ G 0 ∈ T) :
    q ∈ U ∨ G 0 ∈ U ∨ t.p*t.fee ≤ U.length*t.fee + v.length := by
  by_cases a : q ∈ U
  · exact Or.inl a
  by_cases b : G 0 ∈ U
  · exact Or.inr (Or.inl b)
  right
  right
  apply Nat.le_of_not_gt
  intro short
  have lt : U.length < t.p := by
    apply Nat.lt_of_not_ge
    intro no
    have := Nat.mul_le_mul_right t.fee no
    omega
  obtain ⟨⟨x,⟨xr,xo⟩,xq⟩,i,hi,y,⟨yr,yo⟩,yg⟩ := H.core (H.delete A U lt a b) v short
  rcases meet with m|m
  · exact xo ((pull _ xr).mpr (by rwa [xq]))
  have e := A.unique _ hi (yg ▸ back _ yr)
  exact yo ((pull _ yr).mpr (by rwa [yg,e]))

/-- Read from the suffix towards the start. The final list is empty.
    Repetitions would only increase a purported upper bound on the count. -/
inductive Descent (δ : S → Fin 2 → S) (R : S → Prop) :
    List S → List Word → Prop
| stop : Descent δ R [] []
| add {T U : List S} {v : Word} {vs : List Word}
    (back : ∀ x, R x → R (run δ x v))
    (pull : ∀ x, R x → (x ∈ U ↔ run δ x v ∈ T))
    (smaller : U.length < T.length)
    (rest : Descent δ R U vs) : Descent δ R T (v::vs)

include H A in
theorem obstruction {T : List S} {vs : List Word} (d : Descent δ R T vs)
    (meet : q ∈ T ∨ G 0 ∈ T) :
    ∃ v ∈ vs, t.p*t.fee ≤ (T.length-1)*t.fee + v.length := by
  induction d with
  | stop => simp at meet
  | @add T U v vs back pull smaller rest ih =>
    have le := Nat.mul_le_mul_right t.fee (show U.length ≤ T.length-1 by omega)
    have keep (ok : q ∈ U ∨ G 0 ∈ U) :
        ∃ u ∈ v::vs, t.p*t.fee ≤ (T.length-1)*t.fee + List.length u := by
      obtain ⟨u,mem,c⟩ := ih ok
      have := Nat.mul_le_mul_right t.fee (show U.length-1 ≤ U.length by omega)
      exact ⟨u,List.mem_cons.mpr (Or.inr mem),by omega⟩
    rcases H.dichotomy A T U v back pull meet with a|a|a
    · exact keep (Or.inl a)
    · exact keep (Or.inr a)
    exact ⟨v,by simp,by omega⟩

end IntervalAvoidance.Channel

#print axioms IntervalAvoidance.Channel.delete
#print axioms IntervalAvoidance.Channel.dichotomy
#print axioms IntervalAvoidance.Channel.obstruction
