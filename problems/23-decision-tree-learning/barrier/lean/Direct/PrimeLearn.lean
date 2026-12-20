import Direct.Enumerate
import Direct.Universal

/-!
A single nonadaptive query table for hidden unambiguous formulas. On
realizable answers the decoder supplies all shortest and inclusion-minimal
certificates through the promised width, from both labels.
-/

open Finset UniformBarrier Direct.Oracle
open scoped Classical
noncomputable section
namespace Direct.Primes
variable {I : Type} [DecidableEq I] {f : Fn I}
  {S : Finset I} {x : Input I}

omit [DecidableEq I] in
theorem minimize (m : Mono f S x) : ∃ R ⊆ S, Prime f R x := by
  let A := S.powerset.filter (fun T => Mono f T x)
  have live : A.Nonempty := ⟨S,mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),m⟩⟩
  obtain ⟨R,hr,small⟩ := exists_min_image A Finset.card live
  obtain ⟨sub,cert⟩ := mem_filter.mp hr
  have inside := mem_powerset.mp sub
  refine ⟨R,inside,cert,?_⟩
  intro Q ss ok
  have bound := small Q (mem_filter.mpr ⟨mem_powerset.mpr (ss.trans inside),ok⟩)
  rw [eq_of_subset_of_card_le ss bound]

variable [Fintype I] {w a : ℕ}

def forLabel (P : Finset (Pattern I)) (f : Fn I) (b : Bool) :=
  P.filter fun p => f p.2 = b

theorem recognizes (low : Low a f) (b : Bool)
    (covered : ∀ y, f y = b → ∃ T : Finset I, T.card ≤ w ∧ Mono f T y) :
    f x = b ↔ ∃ p ∈ forLabel (catalogue a w f) f b, Agrees p.1 x p.2 := by
  constructor
  · intro h
    obtain ⟨T,small,m⟩ := covered x h
    obtain ⟨R,sub,prime⟩ := minimize m
    have narrow := (card_le_card sub).trans small
    have use := (exact_patterns low).mpr ⟨narrow,prime⟩
    have eq := agree_trim R x
    refine ⟨record R x,mem_filter.mpr ⟨use,(prime.1 _ eq).trans h⟩,?_⟩
    exact fun i hi => (eq i hi).symm
  rintro ⟨p,hp,agree⟩
  obtain ⟨mem,val⟩ := mem_filter.mp hp
  exact ((mem_filter.mp mem).2.2.2.1 _ agree).trans val

omit [Fintype I] [DecidableEq I] in
theorem narrow_positive (narrow : Narrow w f) (y : Input I) (yes : f y = true) :
    ∃ T : Finset I, T.card ≤ w ∧ Mono f T y := by
  obtain ⟨J,fi,P,v,h⟩ := narrow
  obtain ⟨j,on⟩ := (h.2.2 _).mp yes
  refine ⟨P j,h.1 j,?_⟩
  intro z eq
  exact ((h.2.2 _).mpr ⟨j,fun i a => (eq i a).trans (on i a)⟩).trans yes.symm

def menu (w : ℕ) (f : Fn I) := forLabel (catalogue w w f) f true

theorem menu_size (w : ℕ) (f : Fn I) : (menu w f).card ≤ (2*w)^w := by
  refine (card_le_card (filter_subset _ _)).trans ((card_le_card (filter_subset _ _)).trans ?_)
  by_cases zero : w = 0
  · subst w
    simp [search]
  exact search_size f (Nat.pos_of_ne_zero zero) _

theorem learned (I : Type) [DecidableEq I] [Fintype I] (w : ℕ) :
    ∃ (z : Questions I w) (out : Record I w → Finset (Pattern I)),
      (∀ r, (out r).card ≤ (2*w)^w ∧ ∀ p ∈ out r, p.1.card ≤ w) ∧
      ∀ f : Fn I, Narrow w f →
        (∀ x, f x = true ↔ ∃ p ∈ out (label z f), Agrees p.1 x p.2) ∧
        (∀ S x, record S x ∈ out (label z f) ↔ S.card ≤ w ∧ f x = true ∧ Prime f S x) := by
  obtain ⟨z,inj⟩ := separates I w
  let out := fun r : Record I w =>
    if h : ∃ g : Class I w, label z g.val = r then menu w h.choose.val else ∅
  refine ⟨z,out,?_,?_⟩
  · intro r
    dsimp only [out]
    split
    · refine ⟨menu_size _ _,fun p hp => ?_⟩
      exact (mem_filter.mp (mem_filter.mp hp).1).2.1
    simp
  intro f n
  have h : ∃ g : Class I w, label z g.val = label z f := ⟨⟨f,n⟩,rfl⟩
  have eq : h.choose = (⟨f,n⟩ : Class I w) := inj h.choose_spec
  have low : Low w f := low_member ⟨f,n⟩
  have val : out (label z f) = menu w f := by
    dsimp only [out]
    rw [dif_pos h,eq]
  rw [val]
  refine ⟨fun _ => recognizes low true (narrow_positive n),?_⟩
  intro S x
  change record S x ∈ forLabel _ _ _ ↔ _
  rw [forLabel,mem_filter,exact_patterns low]
  constructor
  · rintro ⟨⟨size,p⟩,yes⟩
    exact ⟨size,(p.1 _ (agree_trim S x)).symm.trans yes,p⟩
  rintro ⟨size,yes,p⟩
  exact ⟨⟨size,p⟩,(p.1 _ (agree_trim S x)).trans yes⟩

end Direct.Primes
