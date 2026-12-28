import Direct.ProbeAdversary
import Direct.ProbeCap

/-! Read singles, then resolve disagreements using pair queries.
The same plan can be used at every Boolean input. An index whose
addition leaves all the relevant answers unchanged must survive. -/

open Finset UniformBarrier
open scoped Classical
noncomputable section
namespace Direct.Erasure

variable {I Q U : Type} [DecidableEq I] {k q : ℕ}

def Guard (pair : I → I → Q) (F : Q → Bool)
    (v : I → Bool) (J : Finset I) (i : I) :=
  ∀ j ∈ J, F (pair i j) = v j ∧ F (pair j i) = v j

theorem eliminate (pair : I → I → Q) (v : I → Bool)
    (J : Finset I) (ne : J.Nonempty) :
    ∃ p : Plan Q, p.cost < J.card ∧
      ∀ F : Q → Bool, ∀ i ∈ J, Guard pair F v J i → p.run F = v i := by
  induction J using Finset.strongInductionOn
  rename_i J ih
  by_cases unequal : ∃ i ∈ J, ∃ j ∈ J, v i ≠ v j
  ·
    obtain ⟨i,hi,j,hj,diff⟩ := unequal
    have distinct : i ≠ j := fun h => diff (congrArg v h)
    obtain ⟨L,lc,lg⟩ := ih (J.erase i) (erase_ssubset hi) ⟨j,mem_erase.mpr ⟨distinct.symm,hj⟩⟩
    obtain ⟨R,rc,rg⟩ := ih (J.erase j) (erase_ssubset hj) ⟨i,mem_erase.mpr ⟨distinct,hi⟩⟩
    let next := fun b : Bool => if b = v i then L else R
    refine ⟨.ask (pair i j) next,?_,?_⟩
    ·
      have li := card_erase_add_one hi
      have rj := card_erase_add_one hj
      rw [Plan.cost]
      cases bit : v i <;> simp [next,bit] <;> omega
    intro F u hu safe
    rw [Plan.run]
    unfold next
    split
    ·
      rename_i left
      apply lg
      ·
        refine mem_erase.mpr ⟨?_,hu⟩
        intro eq
        subst u
        exact diff (left.symm.trans (safe j hj).1)
      exact fun k hk => safe k (mem_of_mem_erase hk)
    rename_i right
    apply rg
    ·
      refine mem_erase.mpr ⟨?_,hu⟩
      intro eq
      subst u
      exact right (safe i hi).2
    exact fun k hk => safe k (mem_of_mem_erase hk)
  obtain ⟨i,hi⟩ := ne
  refine ⟨.stop (v i),card_pos.mpr ⟨i,hi⟩,?_⟩
  intro F j hj _
  exact of_not_not fun diff => unequal ⟨i,hi,j,hj,diff⟩

theorem collect (single : I → Q) (J : Finset I)
    (next : (I → Bool) → Plan Q) (cost : ∀ v, (next v).cost ≤ k) :
    ∃ p : Plan Q, p.cost ≤ J.card + k ∧
      ∀ F : Q → Bool, ∃ v : I → Bool, (∀ i ∈ J, v i = F (single i)) ∧
        p.run F = (next v).run F := by
  induction J using Finset.induction_on generalizing next
  ·
    let v := fun _ : I => false
    exact ⟨next v,by simpa using cost v,fun _ => ⟨v,by simp,rfl⟩⟩
  rename_i i J fresh ih
  let set := fun (b : Bool) (v : I → Bool) (j : I) => if j = i then b else v j
  choose p limit ok using fun b =>
    ih (fun v => next (set b v)) (fun _ => cost _)
  refine ⟨.ask (single i) p,?_,?_⟩
  ·
    rw [Plan.cost,card_insert_of_not_mem fresh]
    have a := limit false
    have b := limit true
    omega
  intro F
  obtain ⟨v,seen,eq⟩ := ok (F (single i)) F
  refine ⟨set (F (single i)) v,?_,eq⟩
  intro j hj
  rcases mem_insert.mp hj with rfl | past
  · simp [set]
  have diff : j ≠ i := fun same => fresh (same ▸ past)
  simpa only [set,if_neg diff] using seen j past

theorem plan (single : I → Q) (pair : I → I → Q) (J : Finset I) (ne : J.Nonempty) :
    ∃ p : Plan Q, p.cost < 2*J.card ∧
      ∀ F : Q → Bool, ∀ i ∈ J, Guard pair F (F ∘ single) J i → p.run F = F (single i) := by
  choose next cost keep using fun v => eliminate pair v J ne
  obtain ⟨p,limit,run⟩ := collect (k := J.card - 1) single J next (fun v => Nat.le_pred_of_lt (cost v))
  have pos := card_pos.mpr ne
  refine ⟨p,by omega,?_⟩
  intro F i hi safe
  obtain ⟨v,seen,eq⟩ := run F
  rw [eq,← seen _ hi]
  apply keep v F i hi
  intro j hj
  rw [seen j hj]
  exact safe j hj

def single (i : I) : Question I := ⟨{i},singleton_nonempty i⟩

def pair (i j : I) : Question I := ⟨{i,j},insert_nonempty _ _⟩

theorem ignorant (f : Map I) (joint : Junta f q) {J : Finset I} (big : q < J.card) :
    ∃ i ∈ J, observe f (single i) = f ∅ ∧ Guard pair (observe f) (observe f ∘ single) J i := by
  obtain ⟨A,small,agree⟩ := joint
  have no : ¬ J ⊆ A := fun sub => (not_lt_of_le ((card_le_card sub).trans small)) big
  obtain ⟨i,hi,free⟩ := not_subset.mp no
  have outside : ∀ u ∈ A, u ≠ i := fun u hu eq => free (eq ▸ hu)
  refine ⟨i,hi,?_,?_⟩
  ·
    apply agree
    intro u hu
    simp [single,outside u hu]
  intro j _
  constructor
  ·
    apply agree
    intro u hu
    simp [pair,single,outside u hu]
  apply agree
  intro u hu
  simp [pair,single,outside u hu]

theorem optimum [Fintype I] (room : q < Fintype.card I) :
    ∃ p : Plan (Question I), p.cost = 2*q+1 ∧
      ∀ f : Map I, Junta f q → p.run (observe f) = f ∅ := by
  haveI : Nonempty I := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨J,_,size⟩ := exists_subset_card_eq (s := (univ : Finset I)) (n := q+1) (by simpa using room)
  have pos : J.Nonempty := card_pos.mp (by omega)
  obtain ⟨p,cap,ok⟩ := plan single pair J pos
  have good : ∀ f : Map I, Junta f q → p.run (observe f) = f ∅ := by
    intro f good
    obtain ⟨i,mem,hit,safe⟩ := ignorant f good (J := J) (by omega)
    exact (ok _ i mem safe).trans hit
  have must := lower p good
  exact ⟨p,by omega,good⟩

open Direct.Probe

omit [DecidableEq I] in
theorem substitute {d s : ℕ} (p : Plan Q) (g : Q → Input I → Bool)
    (ok : ∀ j, Bounded (g j) d s) :
    Bounded (fun x => p.run (fun j => g j x)) (p.cost*d) (s^p.cost) := by
  induction p
  ·
    rename_i b
    exact ⟨.leaf b,by simp [Plan.cost,height],by simp [Plan.cost,Tree.leaves],rfl⟩
  rename_i j next ih
  let k := max (next false).cost (next true).cost
  have ps : 0 < s := by
    obtain ⟨t,ht,size,ft⟩ := ok j
    apply lt_of_lt_of_le _ size
    clear size ht ft
    induction t <;> simp only [Tree.leaves] <;> omega
  let later := fun (b : Bool) (x : Input I) => (next b).run (fun i => g i x)
  have more : ∀ b, Bounded (later b) (k*d) (s^k) := by
    intro b
    obtain ⟨t,depth,size,spec⟩ := ih b
    have top : (next b).cost ≤ k := by cases b <;> simp [k]
    exact ⟨t,depth.trans (Nat.mul_le_mul_right d top),size.trans (Nat.pow_le_pow_right ps top),spec⟩
  rw [Plan.cost,add_mul,one_mul,pow_add,pow_one]
  exact connect (ok j) more

/-- The list of queries must distinguish any two possible values. -/
def Determines (q : ℕ) (L : Finset (Question I)) :=
  ∀ f g : Map I, Junta f q → Junta g q →
    (∀ X ∈ L, observe f X = observe g X) → f ∅ = g ∅

def onlyAt (i : I) (Y : Finset I) := decide (∀ k ∈ Y, k = i)
def extra (i j : I) (Y : Finset I) := onlyAt i (Y.erase j) && decide (i ∈ Y.erase j)

theorem short [Fintype I] (length : Fintype.card I = q+1)
    (f : Map I) (i : I)
    (skip : ∀ Y : Finset I, f Y = f (Y.erase i)) : Junta f q := by
  refine ⟨univ.erase i,?_,?_⟩
  · rw [card_erase_of_mem (mem_univ _),card_univ,length]; omega
  intro X Y eq
  rw [skip X,skip Y]
  apply congrArg f
  ext k
  by_cases hi : k = i <;> simp [hi]; exact eq k (by simp [hi])

theorem private_label [Fintype I] (length : Fintype.card I = q+1)
    (i : I) : Junta (onlyAt i) q := by
  apply short length _ i
  intro Y
  unfold onlyAt
  apply decide_eq_decide.mpr
  constructor
  · exact fun h k hk => h _ (mem_of_mem_erase hk)
  intro h k hk
  by_cases eq : k = i
  · exact eq
  exact h k (mem_erase.mpr ⟨eq,hk⟩)

theorem fixed_singles [Fintype I] (length : Fintype.card I = q+1)
    (L : Finset (Question I)) (ok : Determines q L) (i : I) : single i ∈ L := by
  by_contra no
  have empty : Junta (fun _ : Finset I => false) q := ⟨∅,by simp,fun _ _ _ => rfl⟩
  have matchBits : ∀ X ∈ L, observe (onlyAt i) X = observe (fun _ => false) X := by
    intro X hx
    unfold observe onlyAt
    rw [decide_eq_false_iff_not]
    intro inside
    apply no
    have same : X = single i := by
      apply Subtype.ext
      obtain ⟨k,hk⟩ := X.property
      apply eq_singleton_iff_unique_mem.mpr
      exact ⟨(inside k hk) ▸ hk,inside⟩
    exact same ▸ hx
  have conflict := ok _ _ (private_label length i) empty matchBits
  simp [onlyAt] at conflict

theorem fixed_pairs [Fintype I] (length : Fintype.card I = q+1)
    (L : Finset (Question I)) (ok : Determines q L) (i j : I) (distinct : i ≠ j) :
    pair i j ∈ L := by
  by_contra no
  have small := short length (extra i j) j (fun Y => by simp [extra])
  have matchBits : ∀ X ∈ L, observe (onlyAt i) X = observe (extra i j) X := by
    intro X hx
    unfold observe extra
    by_cases h : onlyAt i X.val = true
    ·
      have inside : ∀ k ∈ X.val, k = i := by simpa [onlyAt] using h
      obtain ⟨k,hk⟩ := X.property
      have eq := eq_singleton_iff_unique_mem.mpr (show i ∈ X.val ∧ ∀ t ∈ X.val, t = i from ⟨(inside k hk) ▸ hk,inside⟩)
      simp [eq,onlyAt,distinct,Ne.symm distinct]
    rw [Bool.eq_false_of_not_eq_true h]
    symm
    apply Bool.eq_false_of_not_eq_true
    intro eq
    obtain ⟨left,right⟩ := Bool.and_eq_true _ _ |>.mp eq
    have unique : ∀ k ∈ X.val.erase j, k = i := by simpa [onlyAt] using left
    have hi : i ∈ X.val := mem_of_mem_erase (of_decide_eq_true right)
    by_cases hit : j ∈ X.val
    ·
      apply no
      have same : X = pair i j := by
        apply Subtype.ext
        ext u
        simp only [pair,mem_insert,mem_singleton]
        constructor
        · exact fun hu => or_iff_not_imp_right.mpr fun ne => unique _ (mem_erase.mpr ⟨ne,hu⟩)
        rintro (rfl | rfl) <;> assumption
      exact same ▸ hx
    exact h (by rwa [erase_eq_of_not_mem hit] at left)
  have conflict := ok _ _ (private_label length i) small matchBits
  simp [onlyAt,extra] at conflict

end Direct.Erasure
