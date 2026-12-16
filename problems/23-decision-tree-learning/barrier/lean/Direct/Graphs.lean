import Direct.Counting
import Mathlib.Tactic.GCongr

/-!
A graph over the free coordinates has exactly one completion of every
free assignment. Collision mass is paid for once on the whole cube,
even if the determined coordinates depend arbitrarily on the free ones.
-/

open Finset UniformBarrier
open scoped BigOperators Classical
noncomputable section
namespace Direct.Graphs

variable {I Q : Type} [DecidableEq I]

def Graph (C : Finset (Input I)) (S : Finset I) : Prop :=
  ∀ x : Input I, ∃! y, y ∈ C ∧ ∀ i ∉ S, y i = x i

/-- Pin free coordinates and recompute all determined ones. -/
theorem refill {C : Finset (Input I)} {S T : Finset I}
    (gr : Graph C S) (free : ∀ i ∈ T, i ∉ S) (p : Input I) :
    C.card ≤ (C.filter fun z => Agrees T z p).card * 2^T.card := by
  let force (x : Input I) (i : I) := if i ∈ T then p i else x i
  choose y hy using fun x : Input I => (gr (force x)).exists
  let E := C.filter fun z => Agrees T z p
  have mem : ∀ x, y x ∈ E := by
    intro x
    refine mem_filter.mpr ⟨(hy x).1, fun i hi => ?_⟩
    rw [(hy x).2 i (free _ hi), show force x i = p i by simp [force,hi]]
  let f : C → E × (T → Bool) :=
    fun x => (⟨_,mem x.val⟩,fun i => x.val i.val)
  have inj : Function.Injective f := by
    intro x z h
    have outs : ∀ i ∉ S, x.val i = z.val i := by
      intro i hi
      by_cases inside : i ∈ T
      · exact congrFun (congrArg Prod.snd h) ⟨i,inside⟩
      have eq : y x.val i = y z.val i := congrArg (fun t => t.1.val i) h
      rw [(hy _).2 i hi,(hy _).2 i hi] at eq
      simpa only [force,if_neg inside] using eq
    exact Subtype.ext ((gr z.val).unique ⟨x.property,outs⟩ ⟨z.property,fun _ _ => rfl⟩)
  simpa only [E,Fintype.card_coe,Fintype.card_prod,Fintype.card_fun,Fintype.card_bool] using
    Fintype.card_le_of_injective f inj

variable [Fintype I]

theorem graph_mass {C : Finset (Input I)} {S : Finset I} (gr : Graph C S) :
    C.card * 2^S.card ≤ Fintype.card (Input I) := by
  let f : C × (S → Bool) → Input I := fun t => overwrite S t.1.val t.2
  have inj : Function.Injective f := by
    rintro ⟨⟨x,hx⟩,a⟩ ⟨⟨y,hy⟩,b⟩ eq
    refine Prod.ext (Subtype.ext ?_) ?_
    · have old : ∀ i ∉ S, x i = y i := by
        intro i hi
        simpa [f,overwrite,hi] using congrFun eq i
      exact (gr y).unique ⟨hx,old⟩ ⟨hy,fun _ _ => rfl⟩
    funext i
    simpa [f,overwrite] using congrFun eq i.val
  simpa [Fintype.card_fun] using Fintype.card_le_of_injective f inj

variable [Fintype Q]

def part (q : Input I → Q) (i : Q) : Finset (Input I) := univ.filter fun x => q x = i

theorem aggregate (q : Input I → Q) (B : Input I → Prop) [DecidablePred B] :
    ∑ i, ((part q i).filter B).card = (univ.filter B).card := by
  simp only [part,filter_filter,card_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  by_cases hb : B x <;> simp [hb]

/-- The local event need not force an error on the collision set.
No upper bound on its conditional collision probability is used. -/
theorem aggregate_error (q : Input I → Q) (fixed : Q → Finset I)
    (gr : ∀ i, Graph (part q i) (fixed i)) (loss bad : Input I → Prop)
    (miss : Q → Prop) {U : ℕ}
    (force : ∀ i, miss i → ∃ T : Finset I, T.card ≤ U ∧
      (∀ j ∈ T, j ∉ fixed i) ∧ ∃ p, ∀ x ∈ part q i, Agrees T x p → loss x ∨ bad x) :
    (univ.filter fun x => miss (q x)).card ≤
      ((univ.filter loss).card + (univ.filter bad).card) * 2^U := by
  let B := fun x => loss x ∨ bad x
  have per : ∀ i, ((part q i).filter fun x => miss (q x)).card ≤
      ((part q i).filter B).card * 2^U := by
    intro i
    by_cases h : miss i
    · obtain ⟨T,small,free,p,imp⟩ := force i h
      have mem : (part q i).filter (fun z => Agrees T z p) ⊆ (part q i).filter B := by
        intro x hx
        obtain ⟨hx,eq⟩ := mem_filter.mp hx
        exact mem_filter.mpr ⟨hx,imp _ hx eq⟩
      exact (card_filter_le _ _).trans ((refill (gr i) free p).trans
        (Nat.mul_le_mul (card_le_card mem) (Nat.pow_le_pow_right (by decide) small)))
    have empty : (part q i).filter (fun x => miss (q x)) = ∅ := by
      by_contra ne
      obtain ⟨x,hx⟩ := nonempty_iff_ne_empty.mpr ne
      obtain ⟨mem,yes⟩ := mem_filter.mp hx
      have e : q x = i := (mem_filter.mp mem).2
      subst i
      exact h yes
    rw [empty,card_empty]
    exact Nat.zero_le _
  have sum := sum_le_sum (s := univ) (fun i _ => per i)
  rw [aggregate q (fun x => miss (q x)),← Finset.sum_mul,aggregate q B] at sum
  refine sum.trans (Nat.mul_le_mul_right _ ?_)
  have split : univ.filter B = univ.filter loss ∪ univ.filter bad := by
    ext x; simp [B]
  rw [split]
  exact card_union_le _ _

theorem deep_mass (q : Input I → Q) (fixed : Q → Finset I)
    (gr : ∀ i, Graph (part q i) (fixed i)) (D : ℕ) :
    (univ.filter fun x => D < (fixed (q x)).card).card * 2^(D+1) ≤
      Fintype.card Q * Fintype.card (Input I) := by
  let deep := fun x => D < (fixed (q x)).card
  have per : ∀ i, ((part q i).filter deep).card * 2^(D+1) ≤ Fintype.card (Input I) := by
    intro i
    by_cases h : D < (fixed i).card
    · exact (Nat.mul_le_mul (card_filter_le _ _) (Nat.pow_le_pow_right (by decide) h)).trans
        (graph_mass (gr i))
    have empty : (part q i).filter deep = ∅ := by
      by_contra ne
      obtain ⟨x,hx⟩ := nonempty_iff_ne_empty.mpr ne
      obtain ⟨mem,yes⟩ := mem_filter.mp hx
      have e : q x = i := (mem_filter.mp mem).2
      subst i
      exact h yes
    simp [empty]
  have sum := sum_le_sum (s := univ) (fun i _ => per i)
  rw [← Finset.sum_mul,aggregate q deep,sum_const,nsmul_eq_mul,Nat.cast_id,card_univ] at sum
  exact sum

end Direct.Graphs
