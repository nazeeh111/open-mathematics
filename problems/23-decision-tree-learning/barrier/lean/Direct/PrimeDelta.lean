import Direct.PrimeCount

/-! Derivatives on a set of Boolean coordinates. Repetitions give
zero. A maximum set with nonzero derivative has derivative one
at every point. -/

open Finset UniformBarrier Direct.Oracle
open scoped Classical
noncomputable section
namespace Direct.Primes

variable {I : Type} [DecidableEq I] {S V B : Finset I} {i : I}
  {x y : Input I} {f : Fn I} {a : ℕ}

theorem commute (f : Fn I) (i j : I) : diff (diff f i) j = diff (diff f j) i := by
  have swap : ∀ x, turn i (turn j x) = turn j (turn i x) := by
    intro x
    funext k
    by_cases h : k = i <;> by_cases g : k = j <;> simp [turn,h,g] <;> simp_all
  funext x
  simp only [diff,swap]
  exact (show ∀ a b c d : Bool, (a ^^ b ^^ (c ^^ d)) = (a ^^ c ^^ (b ^^ d)) by decide) _ _ _ _

theorem same_seq (u v : List I) (p : u.Perm v) (f : Fn I) :
    u.foldl diff f = v.foldl diff f := by
  induction p generalizing f with
  | nil => rfl
  | cons _ _ ih => exact ih _
  | swap i j tail => simp only [List.foldl_cons,commute f i j]
  | trans _ _ ih jh => exact (ih f).trans (jh f)

def delta (S : Finset I) (f : Fn I) : Fn I := S.toList.foldl diff f

@[simp] theorem dnil (f : Fn I) : delta ∅ f = f := by simp [delta]

theorem dfirst (f : Fn I) (hi : i ∉ S) : delta (insert i S) f = delta S (diff f i) := by
  refine same_seq (insert i S).toList (i :: S.toList) ?_ f
  apply (List.perm_ext_iff_of_nodup (nodup_toList _) (by simp [hi,nodup_toList])).mpr
  intro j
  simp

theorem commuteD (S : Finset I) (f : Fn I) (i : I) :
    delta S (diff f i) = diff (delta S f) i := by
  induction S using Finset.induction_on generalizing f with
  | empty => simp
  | @insert j S hj ih =>
    rw [dfirst _ hj,dfirst f hj,commute f i j,ih]

theorem dstep (f : Fn I) (hi : i ∉ S) : delta (insert i S) f = diff (delta S f) i :=
  (dfirst f hi).trans (commuteD _ _ _)

theorem derased (f : Fn I) (hi : i ∈ S) : delta S f = diff (delta (S.erase i) f) i := by
  exact (congrArg (fun A => delta A f) (insert_erase hi).symm).trans (dstep f (show i ∉ S.erase i by simp))

theorem stable (hi : i ∈ S) (f : Fn I) (x : Input I) :
    delta S f (turn i x) = delta S f x := by
  rw [derased f hi]
  simp only [diff,undo,Bool.xor_comm]

theorem duplicate (hi : i ∈ S) (f : Fn I) (x : Input I) :
    delta S (diff f i) x = false := by
  rw [commuteD,diff,stable hi]
  simp

def present (f : Fn I) (S : Finset I) := ∃ x, delta S f x = true

theorem constant_zero (h : Flat f) (v : S.Nonempty) : ¬present f S := by
  obtain ⟨i,hi⟩ := v
  rintro ⟨x,yes⟩
  have zero : diff f i = fun _ => false := by
    funext y
    simp [diff,h y (turn i y)]
  rw [← insert_erase hi,dfirst _ (show i ∉ S.erase i by simp),zero] at yes
  have vanish : ∀ T : Finset I, delta T (fun _ => false) = fun _ => false := by
    intro T
    induction T using Finset.induction_on with
    | empty => simp
    | @insert j T hj ih =>
      rw [dstep _ hj,ih]
      rfl
  rw [vanish] at yes
  contradiction

theorem within (low : Low a f) (live : present f S) : S.card ≤ a := by
  induction S using Finset.induction_on generalizing f a with
  | empty => exact Nat.zero_le _
  | @insert i S hi ih =>
    cases a with
    | zero => exact (constant_zero low (insert_nonempty _ _) live).elim
    | succ a =>
      unfold present at live
      rw [dfirst f hi] at live
      rw [card_insert_of_not_mem hi]
      exact Nat.succ_le_succ (ih (low i) live)

theorem derivative_low (S : Finset I) (low : Low a f) (cap : S.card ≤ a) :
    Low (a-S.card) (delta S f) := by
  induction S using Finset.induction_on generalizing f a with
  | empty => simpa using low
  | @insert i S hi ih =>
    rw [card_insert_of_not_mem hi] at cap
    cases a with
    | zero => omega
    | succ a =>
      rw [dfirst f hi,card_insert_of_not_mem hi,Nat.succ_sub_succ_eq_sub]
      exact ih (low i) (by omega)

theorem vanish_away (mono : Mono f S x) (dis : Disjoint B S)
    (ne : B.Nonempty) (agr : Agrees S y x) : delta B f y = false := by
  induction B using Finset.induction_on generalizing y with
  | empty => simp at ne
  | @insert i B hi ih =>
    have outside : i ∉ S := fun h => disjoint_left.mp dis (mem_insert_self _ _) h
    have other : Agrees S (turn i y) x := by
      intro j hj
      have neq : j ≠ i := by rintro rfl; contradiction
      simpa only [turn,if_neg neq] using agr j hj
    rw [dstep _ hi,diff]
    by_cases h : B.Nonempty
    · have dis' := Disjoint.mono_left (subset_insert i B) dis
      rw [ih dis' h agr,ih dis' h other]
      rfl
    have e : B = ∅ := not_nonempty_iff_eq_empty.mp h
    rw [e,dnil,mono _ agr,mono _ other]
    simp

variable [Fintype I]

theorem low_of_limit (f : Fn I) (cap : ∀ S, present f S → S.card ≤ a) : Low a f := by
  induction a generalizing f with
  | zero =>
    apply edges
    intro i x
    by_contra! bad
    have yes : present f {i} := by
      refine ⟨x,?_⟩
      change delta (insert i ∅) f x = true
      rw [dfirst _ (show i ∉ (∅ : Finset I) by simp),dnil]
      simpa using bad
    have := cap _ yes
    simp at this
  | succ a ih =>
    intro i
    refine ih _ (fun S live => ?_)
    obtain ⟨x,seen⟩ := live
    have hi : i ∉ S := fun h => by rw [duplicate h] at seen; contradiction
    have yes : present f (insert i S) := ⟨x,by rw [dfirst _ hi]; exact seen⟩
    have := cap _ yes
    rw [card_insert_of_not_mem hi] at this
    omega

structure Highest (f : Fn I) (B : Finset I) : Prop where
  ne : B.Nonempty
  low : Low B.card f
  all : ∀ x, delta B f x = true

theorem highest (low : Low a f) (nonconstant : ¬Flat f) :
    ∃ B : Finset I, B.card ≤ a ∧ Highest f B := by
  have someSet : ∃ T : Finset I, T.Nonempty ∧ present f T := by
    by_contra! none
    exact nonconstant (low_of_limit (a := 0) f (fun S e => by
      by_contra! bad
      exact none S (card_pos.mp bad) e))
  obtain ⟨T,ne,live⟩ := someSet
  let A := univ.filter (present f)
  have inA : T ∈ A := mem_filter.mpr ⟨mem_univ _,live⟩
  obtain ⟨B,hB,maximal⟩ := exists_max_image A card ⟨T,inA⟩
  have hit := (mem_filter.mp hB).2
  have actual := low_of_limit (a := B.card) f
    (fun S good => maximal S (mem_filter.mpr ⟨mem_univ _,good⟩))
  refine ⟨B,within low hit,card_pos.mp ((card_pos.mpr ne).trans_le (maximal T inA)),actual,?_⟩
  obtain ⟨x,e⟩ := hit
  have flat := derivative_low B actual le_rfl
  rw [Nat.sub_self] at flat
  exact fun y => (flat y x).trans e

end Direct.Primes
