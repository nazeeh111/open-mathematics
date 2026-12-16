import StampCoordinates

/-! The block-indexed solution gives a permutation in the path model. -/

namespace ThreeRows.Encoding
open Stamps Transmission Ports

variable {t l : Nat} {f : Formula t l} {a : Rows t} {b : Rows l}
    {R center : Nat} {r : Rank}

theorem flat_inj (s : Solution f R center a b) (map : Coordinates r R center a b)
    {i j : Nat} (hi : i < total t l) (hj : j < total t l) (d : i ≠ j) : r i ≠ r j := by
  intro eq
  rcases partition hi with e|⟨u,x,hx,e⟩|⟨u,x,hx,e⟩ <;>
    rcases partition hj with g|⟨v,y,hy,g⟩|⟨v,y,hy,g⟩ <;> subst i <;> subst j
  · exact d rfl
  · rw [map.dummy,map.variableRank v y hy] at eq
    exact (s.av v y hy).2 eq.symm
  · rw [map.dummy,map.clauseRank v y hy] at eq
    exact (s.bv v y hy).2 eq.symm
  · rw [map.dummy,map.variableRank u x hx] at eq
    exact (s.av u x hx).2 eq
  · rw [map.variableRank u x hx,map.variableRank v y hy] at eq
    obtain ⟨rfl,rfl⟩ := s.ai u v x y hx hy eq
    exact d rfl
  · rw [map.variableRank u x hx,map.clauseRank v y hy] at eq
    exact s.apart u v x y hx hy eq
  · rw [map.dummy,map.clauseRank u x hx] at eq
    exact (s.bv u x hx).2 eq
  · rw [map.clauseRank u x hx,map.variableRank v y hy] at eq
    exact s.apart v u y x hy hx eq.symm
  · rw [map.clauseRank u x hx,map.clauseRank v y hy] at eq
    have p := (s.bv u x hx).1
    have q := (s.bv v y hy).1
    obtain ⟨rfl,rfl⟩ := s.bi u v x y hx hy (by omega)
    exact d rfl

theorem flat_test (s : Solution f R center a b) (map : Coordinates r R center a b)
    {x y k} (hx : tile f k x = .x) (hy : tile f k y = .y) : r x < r y := by
  obtain ⟨tag,u,v⟩ := tile_inv f hx hy
  cases tag with
  | var i =>
    obtain ⟨j,hj,hj',rfl⟩ := v
    change x = V i 0 at u
    rw [u,map.variableRank i 0 (by decide),map.variableRank i j hj']
    exact (s.vlocal i).2.2 j hj' hj
  | clause j =>
    obtain ⟨i,hi,hi',rfl⟩ := u
    change y = C t j 0 at v
    rw [v,map.clauseRank j 0 (by decide),map.clauseRank j i hi']
    have h := (s.clocal j).2.2 i hi' hi
    have p := (s.bv j i hi').1
    omega
  | divider =>
    obtain ⟨j,rfl⟩ := u
    obtain ⟨i,rfl⟩ := v
    rw [map.clauseRank _ _ (by decide),map.variableRank _ _ (by decide)]
    have h := s.comparisons.1 i j
    have p := (s.bv j 11 (by decide)).1
    omega
  | occurrence i p =>
    obtain ⟨j,u',rfl,rfl,rfl⟩ := v
    change x = V _ (mark _) at u
    rw [u,map.variableRank _ _ (mark_bound _),map.clauseRank _ _ (sig_bound _)]
    have h := s.comparisons.2 j u'
    omega

private theorem even_swap {a b c d : Nat} {p q : Nat} (x y : Bool) :
    EvenPair ((direct a b p x).a,(direct a b p x).b)
        ((direct c d q y).a,(direct c d q y).b) ↔ EvenPair (a,b) (c,d) := by
  cases x <;> cases y <;> simp only [direct, Bool.false_eq_true, if_false, if_true,
    EvenPair,mix,parity,Bool.xor_false]
  all_goals cases decide (a < c) <;> cases decide (a < d) <;>
    cases decide (b < c) <;> cases decide (b < d) <;> decide

theorem strand_src (f : Formula t l) (r : Rank) (i : Nat) :
    strand t r i = ⟨r ((program f).src i), r ((program f).dst i),i%2⟩ := by
  simp only [strand, program, Program.src, Program.dst, direct]
  split <;> rfl

theorem strand_condition (f : Formula t l) (r : Rank)
    (inj : ∀ i j, i < total t l → j < total t l → i ≠ j → r i ≠ r j)
    {i j : Nat} (hi : i+1 < total t l) (hj : j+1 < total t l)
    (ne : i ≠ j) (side : i%2 = j%2)
    (a : (strand t r i).a < (strand t r i).b)
    (b : (strand t r j).a < (strand t r j).b) :
    Compatible (strand t r i) (strand t r j) ↔ EvenPair (r i,r (i+1)) (r j,r (j+1)) := by
  have d : ∀ x ∈ [(program f).src i,(program f).dst i],
      ∀ y ∈ [(program f).src j,(program f).dst j], r x ≠ r y := by
    intro x hx y hy
    simp only [Program.src, Program.dst, List.mem_cons, List.not_mem_nil, or_false] at hx hy
    split at hx <;> split at hy <;> apply inj <;> omega
  have same : (strand t r i).page = (strand t r j).page := by
    rw [strand_src f, strand_src f r j]
    exact side
  have cross :
      (strand t r i).a ≠ (strand t r j).a ∧ (strand t r i).a ≠ (strand t r j).b ∧
      (strand t r i).b ≠ (strand t r j).a ∧ (strand t r i).b ≠ (strand t r j).b := by
    rw [strand_src f, strand_src f r j]
    exact ⟨d _ (by simp) _ (by simp),d _ (by simp) _ (by simp),
      d _ (by simp) _ (by simp),d _ (by simp) _ (by simp)⟩
  have equiv := even_iff a b cross.1 cross.2.1 cross.2.2.1 cross.2.2.2
  have sw : EvenPair ((strand t r i).a,(strand t r i).b)
      ((strand t r j).a,(strand t r j).b) ↔
      EvenPair (r i,r (i+1)) (r j,r (j+1)) := even_swap _ _
  rw [← sw,equiv]
  unfold Compatible
  simp only [same, true_implies]
  omega

theorem from_solution (s : Solution f R center a b) :
    FeasibleReading (program f) (flatten R center a b) := by
  let r := flatten R center a b
  have map := flattened R center a b
  have inj : ∀ i j, i < total t l → j < total t l → i ≠ j → r i ≠ r j :=
    fun _ _ hi hj d => flat_inj s map hi hj d
  have dir : ∀ i, i+1 < total t l → (strand t r i).a < (strand t r i).b :=
    fun _ hi => s.arrows _ (covers map hi)
  refine ⟨inj,?_,?_,?_⟩
  · intro i hi
    have d := dir i hi
    rw [strand_src f] at d
    exact d
  · intro i j hi hj ne hp
    exact (strand_condition f r inj hi hj ne hp (dir i hi) (dir j hj)).mp
      (s.pages _ _ (covers map hi) (covers map hj))
  · intro k i j _ _ _ hx hy
    exact flat_test s map hx hy

theorem forward (f : Formula t l) (sat : Satisfiable f) :
    ∃ r, FeasibleReading (program f) r := by
  obtain ⟨R,u,a,b,s⟩ := complete f sat
  exact ⟨_,from_solution s⟩

end ThreeRows.Encoding
