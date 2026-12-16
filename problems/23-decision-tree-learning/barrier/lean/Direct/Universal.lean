import Direct.FormulaCode

/-!
Finite nonadaptive identification by an information argument.
Choose the query set *before* the target. It separates every pair
of width-w unambiguous DNFs, without a promise on the number of
variables a label depends on. The decoder is a finite selection,
so this lemma makes no claim about time complexity.
-/

open UniformBarrier Finset
open scoped Classical
noncomputable section

namespace Direct.Oracle

variable {I : Type} [Fintype I] [DecidableEq I] {w : ℕ}

def many (n w : ℕ) := 2 * bits n w + 1
def count (n w : ℕ) := 2^w * many n w
abbrev Questions (I : Type) (w : ℕ) [Fintype I] :=
  Fin (count (Fintype.card I) w) → Input I
abbrev Record (I : Type) (w : ℕ) [Fintype I] :=
  Fin (count (Fintype.card I) w) → Bool

def label (z : Questions I w) (g : Fn I) : Record I w := fun i => g (z i)

def miss (g : Fn I) (w : ℕ) := univ.filter fun z : Questions I w =>
  ∀ j, g (z j) = false

theorem silent {g : Fn I} (small : Low w g) (has : ∃ x, g x = true) :
    2^many (Fintype.card I) w * (miss g w).card ≤ Fintype.card (Questions I w) := by
  let A := univ.filter fun x => g x = false
  let r := many (Fintype.card I) w
  let m := 2^w
  have upper : (miss g w).card ≤ A.card^(m*r) := by
    let C := miss g w
    have all (z : C) (i : Fin (m*r)) : z.val i ∈ A :=
      mem_filter.mpr ⟨mem_univ _,(mem_filter.mp z.property).2 i⟩
    let toA : C → Fin (m*r) → A := fun z i => ⟨_,all z i⟩
    have inj : Function.Injective toA := by
      intro a b e
      exact Subtype.ext (funext (fun i => congrArg Subtype.val (congrFun e i)))
    simpa only [Fintype.card_fun,Fintype.card_coe,Fintype.card_fin] using
      Fintype.card_le_of_injective toA inj
  have N : A.card + (ones g).card = Fintype.card (Input I) := by
    simpa [A,ones,add_comm] using
      filter_card_add_filter_neg_card_eq_card (s := univ) (fun x => g x = true)
  have den : A.card ≤ m*(ones g).card :=
    (Nat.le_add_right _ _).trans (N.le.trans (weight small has))
  have base : 2*A.card^m ≤ (Fintype.card (Input I))^m := by
    rw [← N]
    by_cases h : A.card = 0
    · have hm : m ≠ 0 := Nat.ne_of_gt (Nat.pow_pos (by decide))
      simp [h,hm]
    apply Nat.le_of_mul_le_mul_left _ (Nat.pos_of_ne_zero h)
    linarith only [Count.nat_bernoulli A.card (ones g).card m, Nat.mul_le_mul_right (A.card^m) den]
  have full := Nat.pow_le_pow_left base r
  rw [mul_pow,← pow_mul,← pow_mul] at full
  rw [Fintype.card_fun,Fintype.card_fin]
  exact (Nat.mul_le_mul_left _ upper).trans full

theorem low_member (f : Class I w) : Low w f.val := by
  obtain ⟨A,inst,P,y,h⟩ := f.property
  exact (formula_bounds h).1

def clash (p : Class I w × Class I w) : Finset (Questions I w) :=
  univ.filter fun z => p.1 ≠ p.2 ∧ label z p.1.val = label z p.2.val

theorem clash_bound (p : Class I w × Class I w) :
    2^many (Fintype.card I) w * (clash p).card ≤ Fintype.card (Questions I w) := by
  by_cases e : p.1 = p.2
  · simp [clash,e]
  let g := fun x => p.1.val x ^^ p.2.val x
  have non : ∃ x, g x = true := by
    by_contra! none
    apply e
    ext x
    have h := none x
    simpa [g] using h
  have sub : clash p ⊆ miss g w := by
    intro z hz
    have same := (mem_filter.mp hz).2.2
    refine mem_filter.mpr ⟨mem_univ _,fun i => ?_⟩
    have eq : p.1.val (z i) = p.2.val (z i) := congrFun same i
    simp [g,eq]
  exact (Nat.mul_le_mul_left _ (card_le_card sub)).trans
    (silent (low_xor (low_member p.1) (low_member p.2)) non)

private theorem square_cap {N k : ℕ} (h : N ≤ 2^k) :
    2*(N*N)*1 ≤ 2^(2*k+1) := by
  rw [mul_one,pow_succ',two_mul k,pow_add]
  exact Nat.mul_le_mul_left 2 (Nat.mul_le_mul h h)

set_option maxHeartbeats 1600000 in
theorem separates (I : Type) [Fintype I] [DecidableEq I] (w : ℕ) :
    ∃ z : Questions I w, Function.Injective (fun f : Class I w => label z f.val) := by
  let J := Class I w × Class I w
  let bad := (univ : Finset J).biUnion clash
  have cap : 2 * Fintype.card J * 1 ≤ 2^many (Fintype.card I) w := by
    unfold J
    rw [Fintype.card_prod]
    exact square_cap (class_bound I w)
  have h : 2*bad.card ≤ Fintype.card (Questions I w) := by
    apply Count.union_bound bad clash (fun x hx =>
      (mem_biUnion.mp hx).imp (fun _ v => v.2))
      (Nat.pow_pos (by decide : 0 < 2)) cap
    intro j
    rw [one_mul]
    exact clash_bound j
  obtain ⟨z,hz⟩ : ∃ z : Questions I w, z ∉ bad := by
    apply Classical.byContradiction
    intro nope
    have in_all : ∀ x, x ∈ bad := fun x => Classical.byContradiction (fun nx => nope ⟨x,nx⟩)
    have e : bad = univ := eq_univ_of_forall in_all
    rw [e,card_univ] at h
    have pos : 0 < Fintype.card (Questions I w) := Fintype.card_pos
    omega
  refine ⟨z,?_⟩
  intro f g eq
  apply Classical.byContradiction
  intro ne
  exact hz (mem_biUnion.mpr ⟨(f,g),mem_univ _,mem_filter.mpr ⟨mem_univ _,ne,eq⟩⟩)

theorem nonadaptive (I : Type) [Fintype I] [DecidableEq I] (w : ℕ) :
    ∃ (z : Questions I w) (decode : Record I w → UniformBarrier.Tree I),
      (∀ r, 2*height (decode r) ≤ w*(w+1)) ∧
      ∀ f : Fn I, Narrow w f → ∀ x, (decode (label z f)).run x = f x := by
  obtain ⟨z,inj⟩ := separates I w
  choose T depth0 works using fun f : Class I w => compiles f.property
  let D := fun r : Record I w =>
    if h : ∃ f : Class I w, label z f.val = r then T h.choose
    else UniformBarrier.Tree.leaf (I := I) false
  refine ⟨z,D,?_,?_⟩
  · intro r
    dsimp only [D]
    split
    next h =>
      rw [← closed_form]
      exact Nat.mul_le_mul_left _ (depth0 h.choose)
    simp [height]
  · intro f hf x
    have h : ∃ g : Class I w, label z g.val = label z f := ⟨⟨f,hf⟩,rfl⟩
    have eq : h.choose = (⟨f,hf⟩ : Class I w) := inj h.choose_spec
    dsimp only [D]
    rw [dif_pos h,eq]
    exact works _ _

end Direct.Oracle
