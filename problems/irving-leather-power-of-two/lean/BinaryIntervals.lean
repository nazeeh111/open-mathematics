import SmallCases
import Mathlib.Data.Set.Card
import Mathlib.Tactic.NormNum

/-!
# Three overlapping intervals in the binary construction

The leaves are binary words. Each value is the index (starting at zero)
of the round in which a man is assigned his partner. At each interior
threshold the two words differing in the changing bit must lie on the
same side of the threshold. We count the resulting families by their
first two bits. No problem-specific axiom or numerical search is used.
-/
namespace IrvingLeather.Binary
open Set
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000

def Word : ℕ → Type
  | 0 => Unit
  | k+1 => Bool × Word k

def d (k : ℕ) := 2^k

lemma ds (k : ℕ) : d (k+1) = d k + d k := by simp [d,pow_succ,Nat.mul_two]
@[simp] lemma dz : d 0 = 1 := rfl
lemma dp (k : ℕ) : 0 < d k := Nat.two_pow_pos _

instance words : ∀ k, Fintype (Word k)
  | 0 => inferInstanceAs (Fintype Unit)
  | k+1 => letI := words k; inferInstanceAs (Fintype (Bool × Word k))

lemma card (k : ℕ) : Fintype.card (Word k) = d k := by
  induction k with
  | zero => exact Fintype.card_unit
  | succ k ih =>
    change Fintype.card (Bool × Word k) = _
    rw [Fintype.card_prod,Fintype.card_bool,ih,ds,Nat.two_mul]

abbrev Vec (k : ℕ) := Word k → ℕ

variable {k : ℕ}
def part (v : Vec (k+1)) (b : Bool) : Vec k := fun x => v (b,x)
def together (t : ℕ) (v : Vec (k+1)) : Prop :=
  ∀ i j x, (t ≤ part v i x ↔ t ≤ part v j x)

def sync : ∀ k, ℕ → Vec k → Prop
  | 0, _, _ => True
  | k+1, a, v => (∀ b, sync k a (part v b)) ∧
    together (a+d k) v ∧ (∀ b, sync k (a+d k) (part v b))

def family (k a : ℕ) : Set (Vec k) :=
  {v | sync k a v ∧ ∀ x, a ≤ v x ∧ v x < a+d k}

lemma fam {a : ℕ} {v : Vec k} :
    v ∈ family k a ↔ sync k a v ∧ ∀ x, a ≤ v x ∧ v x < a+d k := Iff.rfl

lemma all_below {a : ℕ} {v : Vec k} (h : ∀ x, v x ≤ a) : sync k a v := by
  induction k generalizing a with
  | zero => trivial
  | succ k ih =>
    have := dp k
    rw [sync]
    refine ⟨fun b => ih (fun x => h (b,x)), ?_, fun b => ih (fun x => ?_)⟩
    · intro i j x
      unfold part
      have := h (i,x)
      have := h (j,x)
      omega
    · unfold part
      have := h (b,x)
      omega

lemma all_above {a : ℕ} {v : Vec k} (h : ∀ x, a+d k ≤ v x+1) : sync k a v := by
  induction k generalizing a with
  | zero => trivial
  | succ k ih =>
    have := dp k
    rw [sync]
    simp only [ds] at h
    refine ⟨fun b => ih (fun x => ?_), ?_, fun b => ih (fun x => ?_)⟩
    · unfold part
      have := h (b,x)
      omega
    · intro i j x
      unfold part
      have := h (i,x)
      have := h (j,x)
      omega
    · unfold part
      have := h (b,x)
      omega

/-- A zero at the start of an interval prevents any crossing of
the middle. A last value forces every crossing of the middle. -/
theorem ends (k : ℕ) (a : ℕ) (v : Vec (k+1)) (ok : sync (k+1) a v)
    (x y : Word (k+1)) :
    (v x ≤ a → v y < a+d k) ∧ (a+d (k+1) ≤ v x+1 → a+d k ≤ v y) := by
  induction k generalizing a with
  | zero =>
    rw [sync] at ok
    obtain ⟨i,x⟩ := x
    obtain ⟨j,y⟩ := y
    have e : x = y := @Subsingleton.elim Unit inferInstance x y
    subst y
    have h := ok.2.1 i j x
    unfold part at h
    rw [ds,dz]
    rw [dz] at h
    omega
  | succ k ih =>
    rw [sync] at ok
    obtain ⟨i,x⟩ := x
    obtain ⟨j,y⟩ := y
    have h := ok.2.1 i j y
    unfold part at h
    constructor
    · intro l
      have H := (ih a (part v i) (ok.1 i) x y).1 l
      unfold part at H
      rw [ds] at h ⊢
      omega
    · intro u
      rw [ds (k+1)] at u
      have H := (ih (a+d (k+1)) (part v i) (ok.2.2 i) x y).2
      unfold part at H
      omega

def bounded (v : Vec (k+2)) (a b : ℕ) : Prop :=
  ∀ x, a ≤ v x ∧ v x < b

/-- A mixed selection of the central exchanges confines all
ranks to the middle two quarters. -/
lemma narrow (v : Vec (k+2)) (a : ℕ) (s : sync (k+2) a v)
    (l : ∃ x, v x < a+d (k+1)) (u : ∃ x, a+d (k+1) ≤ v x) :
    bounded v (a+d k) (a+d (k+1)+d k) := by
  rw [sync] at s
  obtain ⟨⟨i,x⟩,h⟩ := l
  obtain ⟨⟨j,y⟩,g⟩ := u
  rintro ⟨b,z⟩
  have lo := s.2.1 i b x
  have hi := s.2.1 j b y
  have H := (ends k a (part v b) (s.1 b) y z).2
  have G := (ends k (a+d (k+1)) (part v b) (s.2.2 b) x z).1
  unfold part at lo hi H G
  omega

/-- Independent assignments on two subtrees. -/
def halves (S : Set (Vec k)) : Set (Vec (k+1)) := { v | ∀ b, part v b ∈ S }

lemma halves_card (S : Set (Vec k)) : (halves S).ncard = S.ncard^2 := by
  let glue (q : Vec k × Vec k) : Vec (k+1) :=
    fun x => if x.1 then q.2 x.2 else q.1 x.2
  have inj : Function.Injective glue := by
    intro x y eq
    exact Prod.ext (funext fun i => congrFun eq (false,i))
      (funext fun i => congrFun eq (true,i))
  have E : halves S = glue '' (S ×ˢ S) := by
    ext v
    constructor
    · intro h
      refine ⟨(part v false,part v true), ⟨h false,h true⟩, ?_⟩
      funext x
      obtain ⟨b,i⟩ := x
      cases b <;> rfl
    · rintro ⟨⟨u,w⟩,⟨hu,hw⟩,rfl⟩ b
      cases b
      · exact hu
      · exact hw
  rw [E, ncard_image_of_injective _ inj, ncard_prod, pow_two]

lemma lower_half (k a : ℕ) (v : Vec (k+1)) :
    v ∈ family (k+1) a ∧ (∀ x, v x < a+d k) ↔ v ∈ halves (family k a) := by
  rw [fam,sync]
  constructor
  · rintro ⟨⟨⟨s,_,_⟩,h⟩,l⟩ b
    exact ⟨s b,fun x => ⟨(h (b,x)).1,l (b,x)⟩⟩
  · intro h
    have l (x : Word (k+1)) : a ≤ v x ∧ v x < a+d k := by
      obtain ⟨b,x⟩ := x
      exact (h b).2 x
    refine ⟨⟨⟨fun b => (h b).1,?_, fun b => all_below (fun x => (l (b,x)).2.le)⟩,
      ?_⟩,fun x => (l x).2⟩
    · intro i j x
      exact iff_of_false (not_le.mpr (l (i,x)).2) (not_le.mpr (l (j,x)).2)
    · intro x
      rw [ds]
      have := l x
      omega

lemma upper_half (k a : ℕ) (v : Vec (k+1)) :
    v ∈ family (k+1) a ∧ (∀ x, a+d k ≤ v x) ↔
    v ∈ halves (family k (a+d k)) := by
  rw [fam,sync,ds]
  constructor
  · rintro ⟨⟨⟨_,_,s⟩,h⟩,l⟩ b
    refine ⟨s b,fun x => ⟨l (b,x),?_⟩⟩
    unfold part
    have := (h (b,x)).2
    omega
  · intro h
    have l (x : Word (k+1)) : a+d k ≤ v x ∧ v x < a+d k+d k := by
      obtain ⟨b,x⟩ := x
      exact (h b).2 x
    refine ⟨⟨⟨fun b => all_above (fun x => le_trans (l (b,x)).1 (Nat.le_succ _)),
      ?_,fun b => (h b).1⟩,?_⟩,fun x => (l x).1⟩
    · intro i j x
      exact iff_of_true (l (i,x)).1 (l (j,x)).1
    · intro x
      have := l x
      omega

/-- Exchange the first two coordinates of every man's name. -/
def exchange (v : Vec (k+2)) : Vec (k+2) :=
  fun x => v (x.2.1,x.1,x.2.2)

lemma invol (k : ℕ) : Function.Involutive (exchange (k:=k)) := fun _ => rfl

def middle (k a : ℕ) : Set (Vec (k+2)) :=
  {v | v ∈ family (k+2) a ∧ bounded v (a+d k) (a+d (k+1)+d k)}

lemma middle_eq (k a : ℕ) (v : Vec (k+2)) :
    v ∈ middle k a ↔ exchange v ∈ halves (family (k+1) (a+d k)) := by
  have eq : a+d k+d k = a+d (k+1) := by rw [ds,add_assoc]
  have eq' : a+d k + d (k+1) = a+d (k+1)+d k := by omega
  constructor
  · rintro ⟨⟨s,_⟩,h⟩ b
    rw [fam,sync,eq,eq']
    rw [sync] at s
    have left (i : Bool) := s.1 i
    have right (i : Bool) := s.2.2 i
    refine ⟨⟨?_,?_,?_⟩,?_⟩
    · intro i
      specialize left i
      rw [sync] at left
      exact left.2.2 b
    · intro i j x
      exact s.2.1 i j (b,x)
    · intro i
      specialize right i
      rw [sync] at right
      exact right.1 b
    · rintro ⟨i,x⟩
      exact h (i,b,x)
  · intro H
    have m (b : Bool) := (fam.mp (H b))
    have h : bounded v (a+d k) (a+d (k+1)+d k) := by
      rintro ⟨i,b,x⟩
      rw [← eq']
      exact (m b).2 (i,x)
    have mc (b : Bool) := (m b).1
    simp only [sync,eq] at mc
    refine ⟨⟨?_,?_⟩, h⟩
    · rw [sync]
      refine ⟨?_,?_,?_⟩
      · intro i
        rw [sync]
        refine ⟨?_,?_,fun b => (mc b).1 i⟩
        · intro b
          apply all_above
          intro x
          exact (h (i,b,x)).1.trans (Nat.le_succ _)
        · intro b c x
          exact iff_of_true (h (i,b,x)).1 (h (i,c,x)).1
      · rintro i j ⟨b,x⟩
        exact (mc b).2.1 i j x
      · intro i
        rw [sync]
        refine ⟨fun b => (mc b).2.2 i,?_,?_⟩
        · intro b c x
          exact iff_of_false (not_le.mpr (h (i,b,x)).2) (not_le.mpr (h (i,c,x)).2)
        · exact fun b => all_below (fun x => (h (i,b,x)).2.le)
    · intro x
      rw [ds (k+1)]
      have hx := h x
      have := ds k
      omega

lemma middle_card (k a : ℕ) :
    (middle k a).ncard = (family (k+1) (a+d k)).ncard ^ 2 := by
  have E : middle k a = exchange '' (halves (family (k+1) (a+d k))) := by
    ext v
    rw [middle_eq]
    exact ⟨fun h => ⟨exchange v, h, rfl⟩,by rintro ⟨u,hu,rfl⟩; exact hu⟩
  rw [E,ncard_image_of_injective _ (invol k).injective,halves_card]

def left (k a : ℕ) := halves (family k a)
def right (k a : ℕ) := halves (family k (a+d k))

lemma lr_disj (k a : ℕ) : Disjoint (left k a) (right k a) := by
  apply disjoint_left.mpr
  intro v hl hr
  obtain ⟨x⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card (Word (k+1)) by
    rw [card]; exact dp _)
  exact not_le.mpr (((lower_half _ _ _).mpr hl).2 x) (((upper_half _ _ _).mpr hr).2 x)

lemma finite_family (k a : ℕ) : (family k a).Finite := by
  let f : (Word k → Fin (a+d k)) → Vec k := fun u x => (u x).val
  exact (finite_range f).subset (fun v h => ⟨fun x => ⟨v x,(h.2 x).2⟩,rfl⟩)

lemma finite_left (k a : ℕ) : (left k a).Finite :=
  (finite_family (k+1) a).subset (fun v h => ((lower_half k a v).mpr h).1)

lemma finite_right (k a : ℕ) : (right k a).Finite :=
  (finite_family (k+1) a).subset (fun v h => ((upper_half k a v).mpr h).1)

lemma finite_middle (k a : ℕ) : (middle k a).Finite :=
  (finite_family (k+2) a).subset (fun _ h => h.1)

lemma windows (k a : ℕ) :
    family (k+2) a = (left (k+1) a ∪ right (k+1) a) ∪ middle k a := by
  ext v
  rw [mem_union,mem_union,left,right,← lower_half (k+1) a,← upper_half (k+1) a]
  constructor
  · intro h
    by_cases l : ∀ x, v x < a+d (k+1)
    · exact Or.inl (Or.inl ⟨h,l⟩)
    by_cases u : ∀ x, a+d (k+1) ≤ v x
    · exact Or.inl (Or.inr ⟨h,u⟩)
    push_neg at l u
    exact Or.inr ⟨h,narrow v a h.1 u l⟩
  · rintro ((h|h)|h) <;> exact h.1

lemma overlap_left (k a : ℕ) :
    left (k+1) a ∩ middle k a = halves (halves (family k (a+d k))) := by
  ext v
  constructor
  · rintro ⟨l,_,h⟩ b
    exact (upper_half _ _ _).mp ⟨l b,fun x => (h (b,x)).1⟩
  · intro h
    have H (b : Bool) := (upper_half k a (part v b)).mpr (h b)
    have l : v ∈ left (k+1) a := fun b => (H b).1
    obtain ⟨s,hv⟩ := (lower_half _ _ _).mpr l
    refine ⟨l,s,?_⟩
    rintro ⟨b,x⟩
    exact ⟨(H b).2 x, (hv (b,x)).trans_le (Nat.le_add_right _ _)⟩

lemma overlap_right (k a : ℕ) :
    right (k+1) a ∩ middle k a = halves (halves (family k (a+d (k+1)))) := by
  ext v
  constructor
  · rintro ⟨l,_,h⟩ b
    exact (lower_half _ _ _).mp ⟨l b,fun x => (h (b,x)).2⟩
  · intro h
    have H (b : Bool) := (lower_half k (a+d (k+1)) (part v b)).mpr (h b)
    have l : v ∈ right (k+1) a := fun b => (H b).1
    obtain ⟨s,hv⟩ := (upper_half _ _ _).mpr l
    refine ⟨l,s,?_⟩
    rintro ⟨b,x⟩
    refine ⟨?_,(H b).2 x⟩
    have := hv (b,x)
    have := ds k
    omega

lemma zero_count (a : ℕ) : (family 0 a).ncard = 1 := by
  apply ncard_eq_one.mpr
  refine ⟨fun _ => a,?_⟩
  ext v
  rw [fam,sync,dz,mem_singleton_iff]
  constructor
  · rintro ⟨_,h⟩
    funext x
    specialize h x
    dsimp
    omega
  · rintro rfl
    exact ⟨trivial,fun _ => ⟨le_rfl,Nat.lt_succ_self _⟩⟩

lemma one_count (a : ℕ) : (family 1 a).ncard = 2 := by
  have eq : family 1 a = left 0 a ∪ right 0 a := by
    ext v
    rw [mem_union]
    constructor
    · intro h
      have g := h.1
      rw [sync] at g
      by_cases l : a+d 0 ≤ v (false,())
      · right
        refine (upper_half _ _ _).mp ⟨h,?_⟩
        rintro ⟨b,⟨⟩⟩
        exact (g.2.1 false b ()).mp l
      · left
        refine (lower_half _ _ _).mp ⟨h,?_⟩
        rintro ⟨b,⟨⟩⟩
        exact lt_of_not_ge (fun r => l ((g.2.1 false b ()).mpr r))
    · rintro (hl|hr)
      · exact ((lower_half _ _ _).mpr hl).1
      · exact ((upper_half _ _ _).mpr hr).1
  rw [eq,ncard_union_eq (lr_disj _ _) (finite_left _ _) (finite_right _ _)]
  unfold left right
  rw [halves_card,halves_card,zero_count,zero_count]
  decide

theorem family_count (k a : ℕ) : (family k a).ncard = irvingLeatherCount k := by
  induction k using Nat.twoStepInduction generalizing a with
  | zero => exact zero_count a
  | one => exact one_count a
  | more k ik ik1 =>
    have l := finite_left (k+1) a
    have r := finite_right (k+1) a
    have m := finite_middle k a
    have h := ncard_union_add_ncard_inter _ _ (l.union r) m
    rw [← windows,ncard_union_eq (lr_disj _ _) l r,middle_card,
      union_inter_distrib_right,ncard_union_eq
        ((lr_disj _ _).mono inter_subset_left inter_subset_left)
        (l.inter_of_left _) (r.inter_of_left _),
      overlap_left,overlap_right] at h
    unfold left right at h
    simp only [halves_card,ik,ik1,← pow_mul] at h
    rw [irvingLeatherCount]
    norm_num at h
    omega

#print axioms family_count

end
end IrvingLeather.Binary
