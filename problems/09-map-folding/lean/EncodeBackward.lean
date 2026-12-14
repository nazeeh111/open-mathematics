import EncodeForward

/-! Restriction of the flat stamp permutation to the variable and clause
blocks and the literal tests. -/

namespace ThreeRows.Encoding
open Stamps Transmission

variable {t l : Nat} {f : Formula t l} {a : Rows t} {b : Rows l}
    {R center : Nat} {r : Rank}

structure Extracted (r : Rank) (R center : Nat) (a : Rows t) (b : Rows l) : Prop
    extends Coordinates r R center a b where
  upper : ∀ j y, y < 14 → b j y ≤ R

theorem extract (t l : Nat) (r : Rank) :
    ∃ R center, ∃ a : Rows t, ∃ b : Rows l, Extracted r R center a b := by
  have bound (n : Nat) : ∃ R, ∀ x < n, r x ≤ R := by
    induction n with
    | zero => exact ⟨0,by simp⟩
    | succ n ih =>
      obtain ⟨R,h⟩ := ih
      refine ⟨R+r n,?_⟩
      intro x hx
      by_cases eq : x = n
      · subst x; omega
      · have := h x (by omega); omega
  obtain ⟨R,bnd⟩ := bound (total t l)
  refine ⟨R,r (z t),fun i x => r (V i x),fun j y => R-r (C t j y),
    ⟨fun _ _ _ => rfl,?_,rfl⟩,?_⟩
  · intro j y hy
    have := bnd _ (cbound t j hy).2
    change r (C t j y) = R - (R - r (C t j y))
    omega
  · intro j y hy
    exact Nat.sub_le _ _

/-- Change direction data only. This lets the reverse implication be used
block by block when some variable blocks have different arrows. -/
def redirected (f : Formula t l) (d : Nat → Bool) : Program :=
  { program f with forward := d }

variable {d : Nat → Bool}

theorem directed (h : FeasibleReading (redirected f d) r) {i : Nat} (hi : i+1 < total t l)
    (e : d i = east t i) :
    (strand t r i).a < (strand t r i).b := by
  rw [strand_src f]
  have y := h.directions i hi
  simp only [Program.src,Program.dst,redirected,program,e] at y ⊢
  exact y

theorem clean (h : FeasibleReading (redirected f d) r) {i j : Nat}
    (hi : i+1 < total t l) (hj : j+1 < total t l)
    (di : d i = east t i) (dj : d j = east t j) :
    Compatible (strand t r i) (strand t r j) := by
  by_cases e : i = j
  · subst j
    exact fun _ => .inr (.inr (.inl ⟨Nat.le_refl _,Nat.le_refl _⟩))
  by_cases side : i%2 = j%2
  · exact (strand_condition f r h.distinct hi hj e side
      (directed h hi di) (directed h hj dj)).mpr
      (h.pages _ _ hi hj e side)
  intro page
  rw [strand_src f,strand_src f r j] at page
  exact False.elim (side page)

theorem tagged (h : FeasibleReading (redirected f d) r) {m n : Nat} (k : Tag t l)
    (hm : m < total t l) (hn : n < total t l) (hx : Left k m) (hy : Right f k n) :
    r m < r n :=
  h.tests (number k) m n (num_bound k) hm hn (left_tile f k hx) (right_tile f k hy)

theorem var_total (l : Nat) (i : Fin t) {x : Nat} (h : x < 10) : V i x < total t l := by
  have := vbound i h
  unfold z total at *
  omega

theorem variable_local_on (h : FeasibleReading (redirected f d) r)
    (map : Extracted r R center a b) (i : Fin t)
    (same : ∀ x < 9, d (V i x) = east t (V i x)) : Local 2 (a i) := by
  have use (x) (hx : x < 9) : V i x + 1 < total t l := by unfold V total; omega
  refine ⟨?_,⟨?_,?_⟩,?_⟩
  · intro x hx y hy eq
    by_cases e : x = y
    · exact e
    apply False.elim
    have bad := h.distinct (V i x) (V i y) (var_total l i hx) (var_total l i hy)
      (by unfold V; omega)
    rw [map.variableRank _ _ hx,map.variableRank _ _ hy] at bad
    exact bad eq
  · intro e he
    rw [complete_edges (.inl rfl)] at he
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp he
    have hx' : x < 9 := List.mem_range.mp hx
    have d := directed h (use x hx') (same x hx')
    rw [variable_step map.toCoordinates i hx'] at d
    exact d
  · intro e he g hg p
    rw [complete_edges (.inl rfl)] at he hg
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp he
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hg
    have hx' : x < 9 := List.mem_range.mp hx
    have hy' : y < 9 := List.mem_range.mp hy
    have sep := clean h (use x hx') (use y hy') (same x hx') (same y hy')
    rw [variable_step map.toCoordinates i hx',variable_step map.toCoordinates i hy'] at sep
    have bad := sep p
    simp only [image] at bad
    unfold Separated
    omega
  · intro x hx pos
    have d := tagged h (.var i) (var_total l i (x := 0) (by decide))
      (var_total l i hx) rfl ⟨x,pos,hx,rfl⟩
    rw [map.variableRank _ _ (by decide),map.variableRank _ _ hx] at d
    exact d

theorem clause_local_on (h : FeasibleReading (redirected f d) r)
    (map : Extracted r R center a b) (i : Fin l)
    (same : ∀ x < 13, d (C t i x) = east t (C t i x)) : Local 3 (b i) := by
  have use (x) (hx : x < 13) : C t i x + 1 < total t l := by unfold C total z; omega
  refine ⟨?_,⟨?_,?_⟩,?_⟩
  · intro x hx y hy eq
    by_cases e : x = y
    · exact e
    apply False.elim
    have bad := h.distinct _ _ (cbound t i hx).2 (cbound t i hy).2 (by unfold C; omega)
    rw [map.clauseRank _ _ hx,map.clauseRank _ _ hy,eq] at bad
    exact bad rfl
  · intro e he
    rw [complete_edges (.inr rfl)] at he
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp he
    have hx' : x < 13 := List.mem_range.mp hx
    have d := directed h (use x hx') (same x hx')
    rw [clause_step map.toCoordinates i hx'] at d
    simp only [mirror,image] at d
    omega
  · intro e he g hg p
    have bd := edge_bounds 3 (by decide) (by decide)
    have s₁ := map.upper i e.a (bd e he).1
    have s₂ := map.upper i e.b (bd e he).2.1
    have s₃ := map.upper i g.a (bd g hg).1
    have s₄ := map.upper i g.b (bd g hg).2.1
    rw [complete_edges (.inr rfl)] at he hg
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp he
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hg
    have hx' : x < 13 := List.mem_range.mp hx
    have hy' : y < 13 := List.mem_range.mp hy
    have sep := clean h (use x hx') (use y hy') (same x hx') (same y hy')
    rw [clause_step map.toCoordinates i hx',clause_step map.toCoordinates i hy'] at sep
    have bad := sep (congrArg (fun z => 1-z) p)
    simp only [image,mirror] at bad
    unfold Separated
    omega
  · intro x hx pos
    have d := tagged h (.clause i) (cbound t i hx).2
      (cbound t i (x := 0) (by decide)).2 ⟨x,pos,hx,rfl⟩ rfl
    rw [map.clauseRank _ _ hx,map.clauseRank _ _ (by decide)] at d
    omega

theorem comparisons_on (h : FeasibleReading (redirected f d) r)
    (map : Extracted r R center a b) : Tests f R a b := by
  constructor
  · intro i j
    have d := tagged h .divider (cbound t j (x := 11) (by decide)).2
      (var_total l i (x := 7) (by decide)) ⟨j,rfl⟩ ⟨i,rfl⟩
    rw [map.variableRank _ _ (by decide),map.clauseRank _ _ (by decide)] at d
    omega
  · intro j u
    have d := tagged h (.occurrence (f.name j u) (f.positive j u))
      (var_total l (f.name j u) (mark_bound _)) (cbound t j (sig_bound u)).2
      rfl ⟨j,u,rfl,rfl,rfl⟩
    rw [map.variableRank _ _ (mark_bound _),map.clauseRank _ _ (sig_bound u)] at d
    omega


theorem variable_local (h : FeasibleReading (program f) r)
    (map : Extracted r R center a b) (i : Fin t) : Local 2 (a i) :=
  variable_local_on (f := f) (d := east t) h map i (fun _ _ => rfl)

theorem clause_local (h : FeasibleReading (program f) r)
    (map : Extracted r R center a b) (i : Fin l) : Local 3 (b i) :=
  clause_local_on (f := f) (d := east t) h map i (fun _ _ => rfl)

theorem comparisons (h : FeasibleReading (program f) r)
    (map : Extracted r R center a b) : Tests f R a b :=
  comparisons_on (f := f) (d := east t) h map

theorem backward (h : FeasibleReading (program f) r) : Satisfiable f := by
  obtain ⟨_,_,_,_,map⟩ := extract t l r
  exact decode_tests f (variable_local h map) (clause_local h map) (comparisons h map)

theorem program_equivalence (f : Formula t l) :
    Satisfiable f ↔ ∃ r, FeasibleReading (program f) r := by
  constructor
  · exact forward f
  · rintro ⟨_,h⟩
    exact backward h

end ThreeRows.Encoding
