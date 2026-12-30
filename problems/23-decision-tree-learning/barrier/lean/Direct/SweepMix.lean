import Direct.SweepCap

/-! The hypothesis may choose a different alternative at each nonconstant address. -/

open Finset Direct.Address
open scoped Classical
noncomputable section
namespace Direct.Sweep

variable {I : Type} {f : Finset I → Prop} {P Q U V R S C A B : Finset I}

variable {w b L : ℕ} {T H : Finset I}

/-- Local alternatives. The first counts distinct data names across
interval paths. The second counts controls that can be switched on. -/
def EitherAt (f : Finset I → Prop) (C : Finset I) (w b L : ℕ) : Prop :=
  ∀ R ⊆ C, Live f C R →
    (∃ S : Finset I, S.card ≤ w ∧
      ∀ B ⊆ C, Related f C R B → ∀ i, Essential f C B i → i ∈ S) ∨
    (∀ T ⊆ C \ R, (∀ X ⊆ T, X.card ≤ b → Live f C (R ∪ X)) → T.card ≤ L)

theorem passes (h : EitherAt f C w b L) (a : A ⊆ C) (m : H ⊆ A) :
    EitherAt (patch f A H) (C \ A) w b L := by
  intro R sub live
  have up : R ⊆ C := sub.trans sdiff_subset
  rcases h _ (union_subset (m.trans a) up) (lift_live sub live) with ⟨X,sz,t⟩ | room
  · left
    refine ⟨X,sz,?_⟩
    intro S u path i data
    have free : i ∉ A := by
      obtain ⟨_,Y,_,_,l,r⟩ := data
      intro z
      have e : (S ∪ insert i Y) \ A = (S ∪ Y) \ A := by
        ext j
        by_cases eq : j = i
        · simp [eq,z]
        · simp [eq]
      rw [patch,e] at r
      exact l r
    exact t _ (union_subset (m.trans a) (u.trans sdiff_subset)) (lift_related sub u path)
      _ (lift_edge u free data)
  right
  intro T t good
  apply room T
  · intro i v
    obtain ⟨p,q⟩ := mem_sdiff.mp (t v)
    obtain ⟨x,y⟩ := mem_sdiff.mp p
    exact mem_sdiff.mpr ⟨x, fun z => q ((mem_union.mp z).resolve_left fun u => y (m u))⟩
  · intro X s small
    rw [union_assoc]
    exact lift_live (union_subset sub (s.trans (t.trans sdiff_subset))) (good X s small)

theorem locate [Fintype I] (inc : Monotone f) (cap : EitherAt f C w b L)
    (p : Prime f P) (t : P.Nonempty) (q : I → Finset I)
    (witness : ∀ i ∈ T, Prime f (q i) ∧ i ∈ q i) :
    (T.filter fun i => miss f C P (q i) i).card ≤ w ∨
    (C \ (P ∪ moves f P b)).card ≤ L := by
  let D := T.filter fun i => miss f C P (q i) i
  by_cases n : D.Nonempty
  · have each (j : I) (a : j ∈ D) : Live f C (P ∩ C) ∧
        Related f C (P ∩ C) (q j ∩ C) ∧ Essential f C (q j ∩ C) j := by
      obtain ⟨c,z⟩ := mem_filter.mp a
      exact missed inc p t (witness j c).1 (witness j c).2 z
    obtain ⟨j,a⟩ := n
    rcases cap _ inter_subset_right (each j a).1 with ⟨S,num,hit⟩|room
    · have sub : D ⊆ S := fun i m =>
        hit _ inter_subset_right (each i m).2.1 _ (each i m).2.2
      exact .inl ((card_le_card sub).trans num)
    have mix : ¬ P ⊆ C := fun pure =>
      (mem_filter.mp a).2 ⟨P,mem_insert_of_mem (mem_insert_self _ _),dense_if_pure t pure⟩
    right
    apply room
    · intro i hi
      obtain ⟨u,d⟩ := mem_sdiff.mp hi
      exact mem_sdiff.mpr ⟨u, fun z => d (mem_union_left _ (mem_inter.mp z).1)⟩
    · intro X x h
      exact outside_live inc p mix x h
  left
  change D.card ≤ w
  simp [not_nonempty_iff_eq_empty.mp n]

def ready (f : Finset I → Prop) (C P Q : Finset I) (i : I) :=
  ∃ B ∈ menu f P Q i, ∃ D : Finset I, D ⊆ B ∧ D ⊆ C ∧
    0 < D.card ∧ D.card = (B.card + 1) / 2

theorem use_block (B : Finset I) (h : Dense C B) :
    ∃ D : Finset I, D ⊆ B ∧ D ⊆ C ∧ 0 < D.card ∧ D.card = (B.card + 1) / 2 := by
  have x := card_pos.mpr h.1
  have y := h.2
  have z : (B.card + 1) / 2 ≤ (B ∩ C).card := by omega
  obtain ⟨D,q,n⟩ := exists_subset_card_eq z
  exact ⟨D,q.trans inter_subset_left,q.trans inter_subset_right,by omega,n⟩

theorem enough [Fintype I] (inc : Monotone f) (cap : EitherAt f C w b L)
    (p : Prime f P) (t : P.Nonempty) (q : I → Finset I)
    (num : T.card = 2*w+1) (witness : ∀ i ∈ T, Prime f (q i) ∧ i ∈ q i) :
    (C \ (P ∪ moves f P b)).card ≤ L ∨
    w < (T.filter fun i => ready f C P (q i) i).card := by
  rcases locate inc cap p t q witness with few|small
  · right
    have sub : (T.filter fun i => ¬miss f C P (q i) i) ⊆
        (T.filter fun i => ready f C P (q i) i) := by
      intro i hi
      obtain ⟨u,e⟩ := mem_filter.mp hi
      unfold miss at e
      obtain ⟨B,z,d⟩ := not_not.mp e
      exact mem_filter.mpr ⟨u,B,z,use_block B d⟩
    have tally := filter_card_add_filter_neg_card_eq_card (s := T)
      (fun i => miss f C P (q i) i)
    have count := card_le_card sub
    omega
  exact .inl small

end Direct.Sweep
