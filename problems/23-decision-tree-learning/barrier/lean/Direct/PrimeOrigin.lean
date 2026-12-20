import Direct.PrimeDelta

/-! Coefficients after choosing an origin for the coordinates in the
maximum monomial. Only the coordinates outside that monomial vary. -/

open Finset UniformBarrier Direct.Oracle
open scoped Classical
noncomputable section
namespace Direct.Primes

set_option maxHeartbeats 1000000

variable {I : Type} [DecidableEq I] {f : Fn I} {B U T K P : Finset I}
    {i j : I} {x y o : Input I}

def coeff (f : Fn I) (B : Finset I) (o : Input I) (U : Finset I) : Fn I :=
  pin B o (delta (B \ U) f)

def Normalized (f : Fn I) (B : Finset I) (o : Input I) :=
  ∀ i ∈ B, coeff f B o {i} o = false

theorem origin (top : Highest f B) : ∃ o, Normalized f B o := by
  have part : ∀ S ⊆ B, ∃ o, ∀ i ∈ S, delta (B.erase i) f o = false := by
    intro S
    induction S using Finset.induction_on with
    | empty => exact fun _ => ⟨fun _ => false,by simp⟩
    | @insert i S hi ih =>
      intro sub
      have mem := sub (mem_insert_self i S)
      obtain ⟨o,e⟩ := ih ((subset_insert _ _).trans sub)
      by_cases bit : delta (B.erase i) f o = false
      · exact ⟨o,by simpa only [forall_mem_insert] using And.intro bit e⟩
      refine ⟨turn i o,?_⟩
      intro j hj
      rcases mem_insert.mp hj with rfl | h
      · have v := top.all o
        rw [derased _ mem,diff] at v
        revert v
        cases e₁ : delta (B.erase j) f o <;> cases delta (B.erase j) f (turn j o) <;>
          simp_all
      have ne : i ≠ j := by rintro rfl; contradiction
      rw [stable (mem_erase.mpr ⟨ne,mem⟩)]
      exact e j h
  obtain ⟨o,ok⟩ := part B (Subset.refl _)
  refine ⟨o,fun i hi => ?_⟩
  have e : fixBits B o o = o := by funext j; simp [fixBits]
  have m : B \ {i} = B.erase i := by ext; simp; tauto
  rw [coeff,pin,e,m]
  exact ok _ hi

theorem coeff_step (hi : i ∈ U) (sub : U ⊆ B) :
    coeff f B (turn i o) U y = (coeff f B o U y ^^ coeff f B o (U.erase i) y) := by
  have fs : B \ U.erase i = insert i (B \ U) := by
    ext j
    by_cases e : j = i <;> simp [e,hi,sub hi]
  have e : fixBits B (turn i o) y = turn i (fixBits B o y) := by
    funext j
    by_cases h : j = i <;> simp [fixBits,h,turn,sub hi]
  have ne : i ∉ B \ U := by simp [hi]
  unfold coeff pin
  rw [fs,dstep _ ne,e,diff]
  exact (show ∀ u v : Bool, v = (u ^^ (u ^^ v)) by decide) _ _

/-- A face expansion in which all proper terms vanish. -/
theorem isolated (f : Fn I) (dis : Disjoint K T) (flip : ∀ i ∈ T, x i ≠ y i)
    (low : ∀ V ⊂ T, delta (K ∪ V) f y = false) :
    delta K f (fixBits T x y) = delta (K ∪ T) f y := by
  induction T using Finset.induction_on generalizing K with
  | empty =>
    have e : fixBits ∅ x y = y := by funext; simp [fixBits]
    rw [e,union_empty]
  | @insert i S hi ih =>
    have notK : i ∉ K := fun h => disjoint_left.mp dis h (mem_insert_self _ _)
    have rest : Disjoint K S := Disjoint.mono_right (subset_insert i S) dis
    have flips : ∀ j ∈ S, x j ≠ y j := fun j hj => flip _ (mem_insert_of_mem hj)
    have step : S ⊂ insert i S :=
      ⟨subset_insert _ _,fun s => hi (s (mem_insert_self _ _))⟩
    have base : delta K f (fixBits S x y) = false := by
      rw [ih rest flips (fun V h => low V ⟨h.1.trans step.1,fun e => step.2 (e.trans h.1)⟩)]
      exact low S step
    have up : Disjoint (insert i K) S := by
      apply disjoint_left.mpr
      intro j h hj
      rcases mem_insert.mp h with rfl | m
      · contradiction
      exact disjoint_left.mp rest m hj
    have vanish : ∀ V ⊂ S, delta (insert i K ∪ V) f y = false := by
      intro V hV
      have sub : insert i V ⊂ insert i S := by
        refine ⟨insert_subset_insert i hV.1,?_⟩
        intro e
        apply hV.2
        intro j hj
        have neq : j ≠ i := by rintro rfl; contradiction
        exact (mem_insert.mp (e (mem_insert_of_mem hj))).resolve_left neq
      have eq : insert i K ∪ V = K ∪ insert i V := by ext; simp
      rw [eq]
      exact low _ sub
    have other := ih up flips vanish
    have swap : insert i K ∪ S = K ∪ insert i S := by ext; simp
    have op : x i = !(y i) := by
      have h := flip _ (mem_insert_self _ _)
      revert h
      cases x i <;> cases y i <;> decide
    have eq : fixBits (insert i S) x y = turn i (fixBits S x y) := by
      funext j
      by_cases h : j = i <;> simp [fixBits,turn,h,op,hi]
    rw [dstep _ notK,diff,base,swap,Bool.false_xor] at other
    rw [eq]
    exact other

/-- When an active face is killed by a certificate, some additional
nonempty group of active coordinates has a nonzero coefficient. -/
theorem force_group (mono : Mono f P x) (inside : T ⊆ B) (dis : Disjoint U T)
    (matchB : ∀ i ∈ P, i ∈ B → i ∈ T ∨ (i ∈ U ∧ o i = x i))
    (changed : ∀ i ∈ T, x i ≠ o i)
    (free : (B \ (U ∪ T)).Nonempty) (agree : Agrees (P \ B) y x)
    (live : coeff f B o U y = true) :
    ∃ V ⊆ T, V.Nonempty ∧ coeff f B o (U ∪ V) y = true := by
  let K := B \ (U ∪ T)
  let b := fixBits B o y
  have no : Disjoint K P := by
    apply disjoint_left.mpr
    intro i hi hp
    obtain ⟨hb,out⟩ := mem_sdiff.mp hi
    rcases matchB _ hp hb with ht | h
    · exact out (mem_union_right _ ht)
    exact out (mem_union_left _ h.1)
  have good : Agrees P (fixBits T x b) x := by
    intro i hi
    by_cases it : i ∈ T
    · simp [fixBits,it]
    by_cases ib : i ∈ B
    · have same := ((matchB _ hi ib).resolve_left it).2
      simp [fixBits,it,ib,b,same]
    simpa only [fixBits,b,if_neg it,if_neg ib] using agree i (mem_sdiff.mpr ⟨hi,ib⟩)
  have dead := vanish_away mono no free good
  have merge : K ∪ T = B \ U := by
    ext i
    have d : i ∈ U → i ∉ T := fun hi => disjoint_left.mp dis hi
    have c : i ∈ T → i ∈ B := fun p => inside p
    simp only [K,mem_union,mem_sdiff]
    tauto
  have a : Disjoint K T :=
    disjoint_left.mpr fun _ h t => (mem_sdiff.mp h).2 (mem_union_right _ t)
  have flip : ∀ i ∈ T, x i ≠ b i := by
    intro i h
    simpa only [b,fixBits,if_pos (inside h)] using changed i h
  by_contra bad
  have low : ∀ V ⊂ T, delta (K ∪ V) f b = false := by
    intro V hv
    have eq : K ∪ V = B \ (U ∪ (T \ V)) := by
      ext i
      have d : i ∈ U → i ∉ T := fun hi => disjoint_left.mp dis hi
      have c : i ∈ V → i ∈ T := fun p => hv.1 p
      have h : i ∈ V → i ∈ B := fun p => inside (c p)
      simp only [K,mem_union,mem_sdiff]
      tauto
    rw [eq]
    have ne : (T \ V).Nonempty := sdiff_nonempty.mpr hv.2
    have right : coeff f B o (U ∪ (T \ V)) y = false := by
      by_contra! notFalse
      exact bad ⟨_,sdiff_subset,ne,by simpa using notFalse⟩
    exact right
  rw [isolated f a flip low,merge] at dead
  exact Bool.noConfusion (live.symm.trans dead)

end Direct.Primes
