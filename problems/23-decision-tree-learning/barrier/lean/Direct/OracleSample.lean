import Direct.BinaryDifference
import Direct.Counting

/-!
One sample of independent uniform strings can be reused for every
restriction and derivative, even when the learner chose them adaptively.
The family of nonsilent tests below is used only in the analysis.
-/

open Finset UniformBarrier
open scoped BigOperators Classical
noncomputable section

namespace Direct.Oracle
variable {I : Type} [Fintype I] [DecidableEq I]

/-- A finite family for the analysis of the oracle tests. -/
def family (f : Fn I) : ℕ → Finset (Fn I)
  | 0 => {f}
  | d+1 => insert f (univ.biUnion fun i => family (diff f i) d)

theorem family_self (f : Fn I) (d : ℕ) : f ∈ family f d := by
  cases d <;> simp [family]

theorem family_step (f : Fn I) (d : ℕ) (i : I) :
    family (diff f i) d ⊆ family f (d+1) := by
  intro g hg
  rw [family]
  exact mem_insert_of_mem (mem_biUnion.mpr ⟨i,mem_univ _,hg⟩)

omit [Fintype I] in
theorem widen {f : Fn I} {d : ℕ} (lo : Low d f) : Low (d+1) f := by
  induction d generalizing f with
  | zero =>
    intro i
    have e : diff f i = fun _ => false := by
      funext x
      exact (show ∀ a b : Bool, a = b → (a ^^ b) = false by decide) _ _ (lo x (turn i x))
    rw [e]
    exact constant 0 false
  | succ d ih => exact fun i => ih (lo i)

theorem family_low {d : ℕ} {f g : Fn I} (small : Low d f) (inFamily : g ∈ family f d) :
    Low d g := by
  induction d generalizing f with
  | zero =>
    simp only [family,mem_singleton] at inFamily
    exact inFamily.symm ▸ small
  | succ d ih =>
    rw [family] at inFamily
    rcases mem_insert.mp inFamily with e|hg
    · exact e.symm ▸ small
    obtain ⟨i,_,hg⟩ := mem_biUnion.mp hg
    exact widen (ih (small i) hg)

theorem family_size (f : Fn I) (d : ℕ) :
    (family f d).card ≤ (Fintype.card I+1)^d := by
  induction d generalizing f with
  | zero => simp [family]
  | succ d ih =>
    rw [family]
    refine (card_insert_le _ _).trans ?_
    have h := card_biUnion_le (s := univ) (t := fun i => family (diff f i) d)
    have b := h.trans (sum_le_sum (fun i _ => ih (diff f i)))
    simp only [sum_const,nsmul_eq_mul,Nat.cast_id,card_univ] at b
    rw [pow_succ',add_mul,one_mul]
    exact Nat.add_le_add b (Nat.pow_pos (by omega))

abbrev Restriction (I : Type) := Finset I × Input I

def allChecks (f : Fn I) (d : ℕ) : Finset (Fn I) :=
  univ.biUnion fun p : Restriction I => family (pin p.1 p.2 f) d

theorem check_low {d : ℕ} {f g : Fn I} (small : Low d f) (hg : g ∈ allChecks f d) :
    Low d g := by
  obtain ⟨p,_,hp⟩ := mem_biUnion.mp hg
  exact family_low (pin_low small p.1 p.2) hp

def rounds (n d : ℕ) := 2*n+n*d+2
def trials (n d : ℕ) := 2^d * rounds n d

theorem check_size (f : Fn I) (d : ℕ) :
    4 * (allChecks f d).card ≤ 2^rounds (Fintype.card I) d := by
  let n := Fintype.card I
  have powAll : ∀ k : ℕ, k + 1 ≤ 2^k := by
    intro k
    induction k with
    | zero => decide
    | succ k ih => rw [pow_succ]; omega
  have pow := powAll n
  have top := card_biUnion_le (s := univ)
    (t := fun p : Restriction I => family (pin p.1 p.2 f) d)
  have le := top.trans (sum_le_sum fun p _ =>
    (family_size (pin p.1 p.2 f) d).trans (Nat.pow_le_pow_left pow d))
  have s : Fintype.card (Restriction I) = 2^n*2^n := by
    simp [Restriction,Input,n,Fintype.card_fun]
  simp only [sum_const,nsmul_eq_mul,Nat.cast_id,card_univ,s] at le
  refine (Nat.mul_le_mul_left 4 le).trans ?_
  change 4 * (2^n*2^n * (2^n)^d) ≤ 2^(2*n+n*d+2)
  rw [show 2*n = n+n by omega,pow_add _ _ 2, pow_add _ (n+n), pow_add,pow_mul]
  rw [mul_comm 4]
  exact le_rfl

abbrev Tape (I : Type) (d : ℕ) [Fintype I] := Fin (trials (Fintype.card I) d) → Input I

def noticed {D : ℕ} (z : Tape I D) (f : Fn I) : Prop := ∃ j, f (z j) = true
def Honest {D : ℕ} (z : Tape I D) (F : Finset (Fn I)) : Prop :=
  ∀ g ∈ F, (∃ x, g x = true) → noticed z g

theorem sample_bound {d : ℕ} {g : Fn I} (small : Low d g) (has : ∃ x, g x = true) :
    2^rounds (Fintype.card I) d *
      (univ.filter fun z : Tape I d => ¬ noticed z g).card ≤ Fintype.card (Tape I d) := by
  let A := univ.filter fun x => g x = false
  let r := rounds (Fintype.card I) d
  let m := 2^d
  have count : (univ.filter fun z : Tape I d => ¬ noticed z g).card ≤ A.card^(m*r) := by
    let B := univ.filter fun z : Tape I d => ¬ noticed z g
    have all (z : B) (i : Fin (m*r)) : z.val i ∈ A := by
      have no := (mem_filter.mp z.property).2
      refine mem_filter.mpr ⟨mem_univ _,?_⟩
      by_contra! ne
      exact no ⟨i,by simpa using ne⟩
    let toA : B → Fin (m*r) → A := fun z i => ⟨_,all z i⟩
    have inj : Function.Injective toA := by
      intro a b e
      exact Subtype.ext (funext (fun i => congrArg Subtype.val (congrFun e i)))
    simpa only [Fintype.card_fun,Fintype.card_coe,Fintype.card_fin] using
      Fintype.card_le_of_injective toA inj
  have N : A.card + (ones g).card = Fintype.card (Input I) := by
    simpa [A,ones,add_comm] using
      filter_card_add_filter_neg_card_eq_card (s := univ) (fun x => g x = true)
  have den : A.card ≤ m*(ones g).card := by
    exact (Nat.le_add_right _ _).trans (N.le.trans (weight small has))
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
  exact (Nat.mul_le_mul_left _ count).trans full

theorem reliable {d : ℕ} {f : Fn I} (small : Low d f) :
    4 * (univ.filter fun z : Tape I d => ¬ Honest z (allChecks f d)).card ≤
    Fintype.card (Tape I d) := by
  let C := allChecks f d
  let M := Fintype.card (Tape I d)
  let er := fun g => univ.filter fun z : Tape I d =>
    (∃ x, g x = true) ∧ ¬ noticed z g
  have per : ∀ g ∈ C, 2^rounds (Fintype.card I) d * (er g).card ≤ M := by
    intro g hg
    by_cases has : ∃ x, g x = true
    · simpa [er,has,M] using sample_bound (check_low small hg) has
    simp [er,has]
  have top : (univ.filter fun z : Tape I d => ¬ Honest z (allChecks f d)) ⊆ C.biUnion er := by
    intro z hz
    have h := (mem_filter.mp hz).2
    unfold Honest at h
    push_neg at h
    obtain ⟨g,hg,no⟩ := h
    exact mem_biUnion.mpr ⟨g,hg,mem_filter.mpr ⟨mem_univ _,no⟩⟩
  have sum := sum_le_sum (s := C) (fun i hi => per i hi)
  rw [← mul_sum,sum_const,nsmul_eq_mul,Nat.cast_id] at sum
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (by decide : 0 < 2) :
    0 < 2^rounds (Fintype.card I) d)
  rw [mul_left_comm]
  exact (Nat.mul_le_mul_left 4 ((Nat.mul_le_mul_left _ ((card_le_card top).trans
    card_biUnion_le)).trans sum)).trans (by
      rw [← mul_assoc]
      exact Nat.mul_le_mul_right _ (check_size f d))

end Direct.Oracle
