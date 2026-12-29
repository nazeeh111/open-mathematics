import Direct.ProbeSieve

/-! Local agreement of tentative tables in one ball.
The selected lines need only distinguish pairs of different values at
one data position. A tentative table can be inconsistent everywhere
outside the lines used in its witness. -/

open Finset
open scoped Classical BigOperators
noncomputable section
namespace Direct.Probe

variable {C I V W M X : Type} {e l : ℕ}

/- From a family of local validity tests, pick few of them so that
surviving candidates in a ball all agree at one data point. -/

theorem force_value [Fintype C] [Nonempty V]
    (B : Finset I) (active : B.Nonempty) (ball : C → Prop)
    (value : C → V) (valid : C → I → Prop)
    (small : Fintype.card C < 2^e)
    (apart : ∀ a b, ball a → ball b → value a ≠ value b →
       B.card ≤ 2 * (B.filter fun i => ¬(valid a i ∧ valid b i)).card) :
    ∃ (S : Finset I) (v : V), S ⊆ B ∧ S.card ≤ 2*(e+e) ∧
      ∀ a, ball a → (∀ i ∈ S, valid a i) → value a = v := by
  let A := univ.filter (fun x : C × C => ball x.1 ∧ ball x.2 ∧ value x.1 ≠ value x.2)
  let hit := fun x : C × C => fun i => ¬(valid x.1 i ∧ valid x.2 i)
  have size : A.card < 2^(e+e) := by
    apply lt_of_le_of_lt (card_le_univ _)
    rw [Fintype.card_prod,pow_add]
    exact Nat.mul_self_lt_mul_self small
  have many : ∀ x ∈ A, B.card ≤ 2 * (B.filter (hit x)).card := by
    intro x hx
    obtain ⟨_,ha,hb,ne⟩ := mem_filter.mp hx
    exact apart _ _ ha hb ne
  obtain ⟨S,sub,price,all⟩ := Sieve.hit_all hit A B active (by decide : 0 < 2)
    (fun x hx => by convert many x hx using 3; ext; simp) size
  by_cases ok : ∃ c, ball c ∧ ∀ i ∈ S, valid c i
  · obtain ⟨c,hc,gc⟩ := ok
    refine ⟨S,value c,sub,price,?_⟩
    intro a ha va
    refine Classical.byContradiction (fun ne => ?_)
    obtain ⟨i,hi,no⟩ := all (a,c) (mem_filter.mpr ⟨mem_univ _,ha,hc,ne⟩)
    exact no ⟨va i hi,gc i hi⟩
  exact ⟨S,Classical.arbitrary V,sub,price,fun a ha va => (ok ⟨a,ha,va⟩).elim⟩

variable [Fintype X] [Fintype I] [Nonempty I] {p : ℕ}

/-- These are the incidences of the lines through a point.
The direction assigned to the center itself is immaterial. -/
structure Pencil (X I : Type) [Fintype X] [Fintype I] (p : ℕ) where
  center : X
  line : I → Finset X
  dir : X → I
  at_center : ∀ i, center ∈ line i
  other : ∀ i, ∀ x ∈ line i, x ≠ center → dir x = i
  size : ∀ i, (line i).card = p
  count : Fintype.card X = Fintype.card I * (p-1) + 1

def diff (s : Finset X) (y z : X → V) : Finset X :=
  s.filter fun x => y x ≠ z x

variable (F : Pencil X I p)

/-- The extra center is counted separately. Every other disagreement
is paid for only once, even when many lines are chosen. -/
theorem many_lines (large : 4 ≤ p) (Y Z : X → V)
    (close : 16 * (diff univ Y Z).card ≤ Fintype.card X)
    (bad : I → Prop) (far : ∀ i, bad i → p ≤ 2*(diff (F.line i) Y Z).card) :
    (univ : Finset I).card ≤ 2 * (univ.filter fun i => ¬bad i).card := by
  let D := diff univ Y Z
  let loss := fun i => (D.filter fun x => F.dir x = i).card
  let A := univ.filter bad
  have full : ∑ i, loss i = D.card := by simpa only [loss,sum_const,nsmul_eq_mul,Nat.cast_id,mul_one] using sum_fiberwise D F.dir (fun _ => (1 : ℕ))
  have fixed : ∀ i ∈ A, p-2 ≤ 2*loss i := by
    intro i hi
    have sub : diff (F.line i) Y Z ⊆ insert F.center (D.filter fun x => F.dir x = i) := by
      intro x hx
      obtain ⟨on,ne⟩ := mem_filter.mp hx
      by_cases h : x = F.center
      · exact mem_insert.mpr (Or.inl h)
      exact mem_insert_of_mem (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,ne⟩,F.other i x on h⟩)
    have estimate : (diff (F.line i) Y Z).card ≤ loss i + 1 := (card_le_card sub).trans (card_insert_le _ _)
    have price := far i (mem_filter.mp hi).2
    omega
  have both := sum_le_sum fixed
  rw [sum_const,nsmul_eq_mul,Nat.cast_id,← Finset.mul_sum] at both
  have tot := (sum_le_sum_of_subset (f := loss) (subset_univ A)).trans_eq full
  have room := both.trans (Nat.mul_le_mul_left 2 tot)
  change 16*D.card ≤ _ at close
  rw [F.count] at close
  have eq : Fintype.card I * (p-1) = Fintype.card I * (p-2) + Fintype.card I := by rw [show p-1=p-2+1 by omega,mul_add,mul_one]
  rw [eq] at close
  have a1 : 0 < Fintype.card I := Fintype.card_pos
  have low : Fintype.card I ≤ Fintype.card I * (p-2) := Nat.le_mul_of_pos_right _ (by omega)
  have small : 2*A.card ≤ Fintype.card I := Nat.le_of_mul_le_mul_right (by rw [mul_assoc]; omega) (show 0 < p-2 by omega)
  have part := filter_card_add_filter_neg_card_eq_card (s := (univ : Finset I)) bad
  change A.card + _ = _ at part
  rw [card_univ] at part ⊢
  omega

variable (tab : C → X → V) (code : M → X → V)

/-- Validity is local to a single line. -/
def possible (c : C) (i : I) :=
  ∃ m : M, ∀ x ∈ F.line i, code m x = tab c x

def distanceOnLines :=
  ∀ m n, code m F.center ≠ code n F.center →
    ∀ i, p ≤ 2*(diff (F.line i) (code m) (code n)).card

omit [Nonempty I] in
theorem value_mismatch (distance : distanceOnLines F code)
    {c d : C} (ne : tab c F.center ≠ tab d F.center) (i : I)
    (both : possible F tab code c i ∧ possible F tab code d i) :
    p ≤ 2*(diff (F.line i) (tab c) (tab d)).card := by
  obtain ⟨⟨m,hm⟩,⟨n,hn⟩⟩ := both
  have sep : code m F.center ≠ code n F.center := by rwa [hm _ (F.at_center _),hn _ (F.at_center _)]
  apply (distance m n sep i).trans
  apply Nat.mul_le_mul_left
  apply card_le_card
  intro x hx
  obtain ⟨on,dif⟩ := mem_filter.mp hx
  apply mem_filter.mpr
  exact ⟨on,fun eq => dif ((hm _ on).trans (eq.trans (hn _ on).symm))⟩

omit [Fintype I] [Nonempty I] in
theorem nearby {Y Z R : X → V}
    (left : 32*(diff univ Y R).card < Fintype.card X)
    (right : 32*(diff univ Z R).card < Fintype.card X) :
    16*(diff univ Y Z).card ≤ Fintype.card X := by
  have sub : diff univ Y Z ⊆ diff univ Y R ∪ diff univ Z R := by
    intro x hx
    by_cases same : Y x = R x
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, fun eq => (mem_filter.mp hx).2 (same.trans eq.symm)⟩)
    exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,same⟩)
  have small := (card_le_card sub).trans (card_union_le _ _)
  omega

variable [Fintype C] [Nonempty V] [DecidableEq W]

/-- Include a witness at the point itself, including when the
set of selected directions is empty. Only a separate column
per ball and per point is being determined. -/
theorem round (large : 4 ≤ p) (distance : distanceOnLines F code)
    (small : Fintype.card C < 2^e) (center : C) (idx : M → C)
    (obey : W → M → Prop) (cert : X → Finset W)
    (size : ∀ x, (cert x).card ≤ l)
    (witness : ∀ m x, (∀ j ∈ cert x, obey j m) → code m x = tab (idx m) x) :
    ∃ (L : Finset W) (v : V), L.card ≤ l+2*(e+e)*(p*l) ∧
      ∀ m, 32*(diff univ (tab (idx m)) (tab center)).card < Fintype.card X →
        (∀ j ∈ L, obey j m) → code m F.center = v := by
  let ball := fun c => 32*(diff univ (tab c) (tab center)).card < Fintype.card X
  let value := fun c => tab c F.center
  let valid := possible F tab code
  have apart : ∀ c d, ball c → ball d → value c ≠ value d →
      (univ : Finset I).card ≤ 2 * (univ.filter fun i => ¬(valid c i ∧ valid d i)).card := by
    intro c d left right ne
    convert many_lines F large (tab c) (tab d) (nearby left right) _
      (value_mismatch F tab code distance ne) using 3
    ext
    simp [valid]
  obtain ⟨S,v,_,limit,agree⟩ := force_value univ univ_nonempty ball value valid small apart
  let pay := fun i => (F.line i).biUnion cert
  have local_cost : ∀ i ∈ S, (pay i).card ≤ p*l := by
    intro i _
    exact (card_biUnion_le_card_mul _ _ _ (fun x _ => size x)).trans_eq (by rw [F.size])
  let L := cert F.center ∪ S.biUnion pay
  refine ⟨L,v,?_,?_⟩
  · exact (card_union_le _ _).trans (Nat.add_le_add (size _)
      ((card_biUnion_le_card_mul S pay _ local_cost).trans (Nat.mul_le_mul_right _ limit)))
  intro m close sat
  have mid := witness m F.center (fun j hj => sat j (mem_union_left _ hj))
  apply mid.trans
  apply agree (idx m) close
  intro i hi
  refine ⟨m,fun x hx => witness m x ?_⟩
  intro j hj
  exact sat j (mem_union_right _ (mem_biUnion.mpr ⟨i,hi,mem_biUnion.mpr ⟨x,hx,hj⟩⟩))

end Direct.Probe
