import Barrier.Cube

/-! Count failed extractions on typical inputs. After the random
coins are fixed the predictor is a tree, even if it has merged
states. The number of *distinct* observed bits controls the cut. -/

open Finset UniformBarrier
open scoped Classical
noncomputable section

namespace Direct.Probe

variable {I : Type} [Fintype I] [DecidableEq I] {K W : ℕ}
    (f typ : Input I → Bool) (accepted : Finset I → Input I → Bool)

/-- A set of edits may depend on the pins and their values, but it
is common to all the typical inputs agreeing with those pins. -/
def Editable (K W : ℕ) : Prop :=
  ∀ (S : Finset I) (x : Input I), S.card ≤ K → accepted S x = false →
    ∃ D : Finset I, D.card ≤ W ∧
      ∀ z, typ z = true → Agrees S z x → ∃ y,
        Agrees S y z ∧ (∀ i ∉ D, y i = z i) ∧ f y ≠ f z

omit [Fintype I] [DecidableEq I] in
theorem edit_cost (D : Finset I) (U E : Finset (Input I))
    (move : ∀ x ∈ U, ∃ y ∈ E, ∀ i ∉ D, y i = x i) :
    U.card ≤ E.card * 2^D.card := by
  choose pick inE unchanged using (fun x : U => move x.val x.property)
  let z := fun x : U => ((⟨pick x,inE x⟩ : E), (fun i : D => x.val i.val))
  have inj : Function.Injective z := by
    intro a b eq
    apply Subtype.ext
    funext i
    obtain ⟨h,k⟩ := Prod.mk.inj eq
    by_cases e : i ∈ D
    · exact congrFun k ⟨i,e⟩
    exact (unchanged a i e).symm.trans ((congrArg (fun u : E => u.val i) h).trans (unchanged b i e))
  simpa only [Fintype.card_coe,Fintype.card_prod,Fintype.card_fun,Fintype.card_bool] using Fintype.card_le_of_injective _ inj

def miss (K : ℕ) (t : UniformBarrier.Tree I) (S : Finset I) (x : Input I) : Prop :=
  typ x = true ∧ (S ∪ t.tested x).card ≤ K ∧ accepted (S ∪ t.tested x) x = false

omit [Fintype I] in
theorem at_leaf (change : Editable f typ accepted K W)
    (v : Bool) (C : Finset (Input I)) (S : Finset I) (hc : Cell C S) :
    (C.filter (miss typ accepted K (.leaf v) S)).card ≤
      (C.filter fun x => (v != f x) = true).card * 2^W := by
  let U := C.filter (miss typ accepted K (.leaf v) S)
  change U.card ≤ _
  obtain h | ⟨x,hx⟩ := U.eq_empty_or_nonempty
  · simp [h]
  obtain ⟨xc,h⟩ := mem_filter.mp hx
  simp only [miss,UniformBarrier.Tree.tested,union_empty] at h
  obtain ⟨D,cap,edit⟩ := change S x h.2.1 h.2.2
  refine (edit_cost D _ _ ?_).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) cap))
  intro z hz
  obtain ⟨zc,safe,_⟩ := mem_filter.mp hz
  by_cases wrong : (v != f z) = true
  · exact ⟨z,mem_filter.mpr ⟨zc,wrong⟩,fun _ _ => rfl⟩
  obtain ⟨y,pins,same,flip⟩ := edit z safe ((hc x xc z).mp zc)
  refine ⟨y,mem_filter.mpr ⟨(hc z zc y).mpr pins,?_⟩,same⟩
  exact (show ∀ a b c : Bool, ¬(a != b) = true → c ≠ b → (a != c) = true by decide) _ _ _ wrong flip

omit [Fintype I] [DecidableEq I] in
theorem by_bit (C : Finset (Input I)) (i : I)
    (p l r : Input I → Prop) [DecidablePred p] [DecidablePred l] [DecidablePred r]
    (left : ∀ x, x i = false → (p x ↔ l x))
    (right : ∀ x, x i = true → (p x ↔ r x)) :
    (C.filter p).card = ((C.filter fun x => x i = false).filter l).card +
      ((C.filter fun x => x i = true).filter r).card := by
  have h := filter_card_add_filter_neg_card_eq_card (s := C.filter p) (fun x => x i = false)
  refine h.symm.trans (congrArg₂ Nat.add (congrArg Finset.card ?_) (congrArg Finset.card ?_))
  all_goals ext x; cases hx : x i <;> simp [hx,left x,right x,and_comm]

omit [Fintype I] in
theorem on_cell (change : Editable f typ accepted K W)
    (t : UniformBarrier.Tree I) (C : Finset (Input I)) (S : Finset I) (hc : Cell C S) :
    (C.filter (miss typ accepted K t S)).card ≤
      (C.filter fun x => (t.run x != f x) = true).card * 2^W := by
  induction t generalizing C S
  · rename_i v; exact at_leaf f typ accepted change v C S hc
  rename_i i l r ihl ihr
  have divide := by_bit C i (miss typ accepted K (.ask i l r) S)
    (miss typ accepted K l (insert i S)) (miss typ accepted K r (insert i S))
    (fun x hx => by simp [miss,UniformBarrier.Tree.tested,hx])
    (fun x hx => by simp [miss,UniformBarrier.Tree.tested,hx])
  have loss := by_bit C i (fun x => ((UniformBarrier.Tree.ask i l r).run x != f x) = true)
    (fun x => (l.run x != f x) = true) (fun x => (r.run x != f x) = true)
    (fun x hx => by simp [UniformBarrier.Tree.run,hx])
    (fun x hx => by simp [UniformBarrier.Tree.run,hx])
  rw [divide]
  have step := Nat.add_le_add (ihl _ _ (hc.branch i false)) (ihr _ _ (hc.branch i true))
  rw [← add_mul] at step
  simpa only [loss] using step

theorem missed_mass (change : Editable f typ accepted K W)
    (t : UniformBarrier.Tree I) :
    (univ.filter fun x => typ x = true ∧ (t.tested x).card ≤ K ∧
      accepted (t.tested x) x = false).card ≤
        (univ.filter fun x => (t.run x != f x) = true).card * 2^W := by
  have all : Cell (univ : Finset (Input I)) ∅ := by simp [Cell,Agrees]
  have h := on_cell f typ accepted change t univ ∅ all
  refine le_trans (le_of_eq (congrArg Finset.card ?_)) h
  ext x; simp [miss]

def long (K : ℕ) (t : UniformBarrier.Tree I) (S : Finset I) (x : Input I) : Prop :=
  K < (S ∪ t.tested x).card

theorem long_cell (K : ℕ) (t : UniformBarrier.Tree I) (C : Finset (Input I))
    (S : Finset I) (hc : Cell C S) :
    (C.filter (long K t S)).card * 2^(K+1) ≤ t.leaves * Fintype.card (Input I) := by
  induction t generalizing C S
  · rename_i v
    obtain h | ⟨x,hx⟩ := C.eq_empty_or_nonempty
    · simp [h]
    by_cases many : K < S.card
    · have bound := pinned_bound C S x (fun y hy => (hc x hx y).mp hy)
      rw [UniformBarrier.Tree.leaves,one_mul]
      exact (Nat.mul_le_mul (card_filter_le C _) (Nat.pow_le_pow_right (by decide) many)).trans bound
    have empty : C.filter (long K (.leaf v) S) = ∅ := by ext; simp [long,UniformBarrier.Tree.tested,many]
    simp [empty]
  rename_i i l r ihl ihr
  have divide := by_bit C i (long K (.ask i l r) S)
    (long K l (insert i S)) (long K r (insert i S))
    (fun x hx => by simp [long,UniformBarrier.Tree.tested,hx])
    (fun x hx => by simp [long,UniformBarrier.Tree.tested,hx])
  rw [divide, UniformBarrier.Tree.leaves,add_mul,add_mul]
  exact Nat.add_le_add (ihl _ _ (hc.branch i false)) (ihr _ _ (hc.branch i true))

theorem long_mass (K : ℕ) (t : UniformBarrier.Tree I) :
    (univ.filter fun x => K < (t.tested x).card).card * 2^(K+1) ≤
    t.leaves * Fintype.card (Input I) := by
  have all : Cell (univ : Finset (Input I)) ∅ := by simp [Cell,Agrees]
  refine le_trans (Nat.mul_le_mul_right _ (le_of_eq (congrArg Finset.card ?_))) (long_cell K t univ ∅ all)
  ext x; simp [long]

def hits (K : ℕ) (t : UniformBarrier.Tree I) : Finset (Input I) :=
  univ.filter fun x => (t.tested x).card ≤ K ∧ accepted (t.tested x) x = true

/-- A single full transcript gives a quantitative success estimate.
The estimate is linear in the number of errors, so it also applies
after averaging over a private tape. -/
theorem transcript (change : Editable f typ accepted K W) (t : UniformBarrier.Tree I) :
    (univ.filter fun x => (t.tested x).card ≤ K).card ≤
       (hits accepted K t).card + (univ.filter fun x => typ x = false).card +
       (univ.filter fun x => (t.run x != f x) = true).card * 2^W := by
  let U := univ.filter fun x => (t.tested x).card ≤ K
  let A := univ.filter fun x => typ x = false
  let B := univ.filter fun x => typ x = true ∧ (t.tested x).card ≤ K ∧
    accepted (t.tested x) x = false
  have incl : U ⊆ hits accepted K t ∪ A ∪ B := by
    intro x hx
    obtain ⟨_,short⟩ := mem_filter.mp hx
    cases ht : typ x <;> cases hc : accepted (t.tested x) x <;> simp [hits,A,B,ht,hc,short]
  refine (card_le_card incl).trans ((card_union_le _ _).trans ?_)
  exact Nat.add_le_add (card_union_le _ _) (missed_mass f typ accepted change t)

theorem many_hits (change : Editable f typ accepted K W) (t : UniformBarrier.Tree I)
    (typical : 16 * (univ.filter fun x => typ x = false).card ≤ Fintype.card (Input I))
    (error : 16 * (univ.filter fun x => (t.run x != f x) = true).card * 2^W ≤
      Fintype.card (Input I))
    (tiny : 16 * t.leaves ≤ 2^(K+1)) :
    13 * Fintype.card (Input I) ≤ 16 * (hits accepted K t).card := by
  have tail : 16 * (univ.filter fun x => K < (t.tested x).card).card ≤ Fintype.card (Input I) := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (by decide : 0 < 2) (n := K+1))
    rw [Nat.mul_assoc]
    have b := Nat.mul_le_mul_left 16 (long_mass K t)
    rw [← Nat.mul_assoc 16 t.leaves] at b
    exact b.trans ((Nat.mul_le_mul_right _ tiny).trans (le_of_eq (Nat.mul_comm _ _)))
  have total := filter_card_add_filter_neg_card_eq_card (s := (univ : Finset (Input I))) (fun x => (t.tested x).card ≤ K)
  simp only [not_le,card_univ] at total
  rw [Nat.mul_assoc] at error
  have pred := transcript f typ accepted change t
  omega

end Direct.Probe
