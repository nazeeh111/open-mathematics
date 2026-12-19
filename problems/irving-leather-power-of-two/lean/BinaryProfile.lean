import BinaryIntervals
import CommonRounds
import Mathlib.Data.Fin.Rev

/-!
# A complete strict profile for every power of two

The permutations map women to men. Across the middle threshold the
first bit changes. The lower bits run through the same schedule on
either side, starting the second run at the last lower-bit permutation.
-/
namespace IrvingLeather.Binary
open StableMarriage IrvingLeather.CommonRounds
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000

variable {k : ℕ}

def flip : Equiv.Perm Bool := ⟨Bool.not,Bool.not,Bool.not_not,Bool.not_not⟩

def round : ∀ k, ℕ → Equiv.Perm (Word k)
  | 0, _ => Equiv.refl _
  | k+1, t =>
    if t < d k then Equiv.prodCongr (Equiv.refl Bool) (round k t)
    else Equiv.prodCongr flip ((round k (d k-1)).trans (round k (t-d k)))

lemma early {t : ℕ} (h : t < d k) (b : Bool) (x : Word k) :
    round (k+1) t (b,x) = (b,round k t x) := by rw [round,if_pos h]; rfl

lemma late {t : ℕ} (h : d k ≤ t) (b : Bool) (x : Word k) :
    round (k+1) t (b,x) = (!b,round k (t-d k) (round k (d k-1) x)) := by
  rw [round,if_neg (not_lt.mpr h)]
  rfl

@[simp] lemma start (k : ℕ) (x : Word k) : round k 0 x = x := by
  induction k with
  | zero => rfl
  | succ k ih =>
    obtain ⟨b,i⟩ := x
    rw [early (dp k),ih]

lemma distinct (k : ℕ) (x : Word k) {s t : ℕ}
    (hs : s < d k) (ht : t < d k) (e : round k s x = round k t x) : s = t := by
  induction k generalizing s t with
  | zero => rw [dz] at hs ht; omega
  | succ k ih =>
    obtain ⟨b,i⟩ := x
    rw [ds] at hs ht
    by_cases l : s < d k
    · rw [early l] at e
      by_cases u : t < d k
      · rw [early u] at e
        exact ih i l u (Prod.mk.inj e).2
      · rw [late (le_of_not_gt u)] at e
        have H := (Prod.mk.inj e).1
        cases b <;> contradiction
    · rw [late (le_of_not_gt l)] at e
      by_cases u : t < d k
      · rw [early u] at e
        have H := (Prod.mk.inj e).1
        cases b <;> contradiction
      · rw [late (le_of_not_gt u)] at e
        have H := ih (round k (d k-1) i) (s:=s-d k) (t:=t-d k)
          (by omega) (by omega) (Prod.mk.inj e).2
        omega

def invariant (k a : ℕ) (v : Vec k) : Prop :=
  ∀ t, t+1 < d k → ∀ x,
    (a+(t+1) ≤ v (round k t x) ↔ a+(t+1) ≤ v (round k (t+1) x))

theorem sync_iff (k a : ℕ) (v : Vec k) : sync k a v ↔ invariant k a v := by
  induction k generalizing a with
  | zero =>
    rw [sync]
    exact iff_of_true trivial (fun _ ht => by rw [dz] at ht; omega)
  | succ k ih =>
    have hd := dp k
    rw [sync]
    constructor
    · rintro ⟨l,c,r⟩ t h ⟨b,x⟩
      rw [ds] at h
      rcases lt_trichotomy (t+1) (d k) with u|u|u
      · rw [early (by omega : t < d k),early u]
        exact (ih _ _).mp (l b) t u x
      · rw [early (by omega : t < d k),u,late (le_refl _),Nat.sub_self,start,
          show d k - 1 = t by omega]
        exact c b (!b) _
      · rw [late (by omega : d k ≤ t),late (by omega : d k ≤ t+1),
          show t+1-d k = t-d k+1 by omega,
          show a+(t+1) = a+d k+(t-d k+1) by omega]
        exact (ih _ _).mp (r (!b)) (t-d k) (by omega) _
    · intro h
      refine ⟨?_,?_,?_⟩
      · intro b
        apply (ih _ _).mpr
        intro t ht x
        have e := h t (by rw [ds]; omega) (b,x)
        rw [early (by omega : t < d k),early ht] at e
        exact e
      · intro b c x
        by_cases eq : c = b
        · subst c; rfl
        have ne : c = !b := by cases c <;> cases b <;> simp_all
        rw [ne]
        obtain ⟨w,rfl⟩ := (round k (d k-1)).surjective x
        have e := h (d k-1) (by rw [ds]; omega) (b,w)
        rw [early (by omega : d k-1 < d k),Nat.sub_add_cancel hd,
          late (le_refl _),Nat.sub_self,start] at e
        exact e
      · intro b
        apply (ih _ _).mpr
        intro t ht x
        obtain ⟨w,rfl⟩ := (round k (d k-1)).surjective x
        have e := h (d k+t) (by rw [ds]; omega) (!b,w)
        rw [late (by omega : d k ≤ d k+t),late (by omega : d k ≤ d k+t+1),
          Bool.not_not,show d k+t-d k=t by omega,show d k+t+1-d k=t+1 by omega,
          show a+(d k+t+1)=a+d k+(t+1) by omega] at e
        exact e

/-- The labels used to place the words on both shores of the model. -/
def name (k : ℕ) : Word k ≃ Fin (d k) := Fintype.equivFinOfCardEq (card k)

def path (w : Fin (d k)) : Equiv.Perm (Fin (d k)) :=
  Equiv.ofBijective (fun t : Fin (d k) => name k (round k t.val ((name k).symm w)))
    (Finite.injective_iff_bijective.mp (fun s t h => Fin.ext
      (distinct k _ s.isLt t.isLt ((name k).injective h))))

lemma path_inj (t w z : Fin (d k)) (h : path w t = path z t) : w = z :=
  (name k).symm.injective ((round k t.val).injective ((name k).injective h))

def firstRanks (i : Fin (d k)) : Equiv.Perm (Fin (d k)) :=
  Equiv.ofBijective (fun w => (path w).symm i)
    (Finite.injective_iff_bijective.mp (by
      intro w z h
      have e : (path w).symm i = (path z).symm i := h
      apply path_inj ((path z).symm i)
      rw [Equiv.apply_symm_apply,← e,Equiv.apply_symm_apply]))

def profile (k : ℕ) : Profile (d k) where
  manRank := firstRanks
  womanRank := fun w => (path w).symm.trans Fin.revPerm

theorem profile_complementary (k : ℕ) : complementary (profile k) := by
  intro i w
  change ((path w).symm i).val + (d k - (((path w).symm i).val + 1)) + 1 = d k
  omega

lemma holds (t w : Fin (d k)) :
    (roundPerm (profile k) (profile_complementary k) t).symm w = path w t := by
  rw [Equiv.symm_apply_eq]
  change w = (firstRanks (path w t)).symm t
  rw [Equiv.eq_symm_apply]
  exact (path w).symm_apply_apply t

def ranks (v : Fin (d k) → Fin (d k)) : Vec k := fun x => (v (name k x)).val

theorem exact_cuts (v : Fin (d k) → Fin (d k)) :
    closed (profile k) (profile_complementary k) v ↔ ranks v ∈ family k 0 := by
  rw [fam,sync_iff]
  constructor
  · intro h
    refine ⟨?_,fun x => ⟨Nat.zero_le _,by rw [Nat.zero_add]; exact (v _).isLt⟩⟩
    intro t ht x
    have a := h ⟨t,by omega⟩ ⟨t+1,ht⟩ rfl (name k x)
    rw [holds,holds] at a
    simp only [Nat.zero_add]
    change (t+1 ≤ (v (name k (round k t ((name k).symm (name k x))))).val ↔
      t+1 ≤ (v (name k (round k (t+1) ((name k).symm (name k x))))).val) at a
    rw [Equiv.symm_apply_apply] at a
    exact a
  · rintro ⟨h,_⟩ a b e w
    rw [holds,holds]
    have l := h a.val (by omega) ((name k).symm w)
    rw [e,Nat.zero_add] at l
    exact l

def rankEquiv (k : ℕ) :
    {v // closed (profile k) (profile_complementary k) v} ≃ ↥(family k 0) where
  toFun v := ⟨ranks v.val,(exact_cuts _).mp v.property⟩
  invFun u :=
    let v : Fin (d k) → Fin (d k) := fun i =>
      ⟨u.val ((name k).symm i),by simpa only [Nat.zero_add] using (u.property.2 ((name k).symm i)).2⟩
    have eq : ranks v = u.val := by
      funext x
      simp [ranks,v]
    ⟨v,(exact_cuts v).mpr (eq.symm ▸ u.property)⟩
  left_inv v := by
    apply Subtype.ext
    funext i
    apply Fin.ext
    simp [ranks]
  right_inv u := by
    apply Subtype.ext
    funext i
    simp [ranks]

theorem binary_exact (k : ℕ) :
    numStableMatchings (profile k) = irvingLeatherCount k := by
  rw [common_count _ (profile_complementary k)]
  rw [← Nat.card_eq_fintype_card,Nat.card_congr (rankEquiv k),
    Set.Nat.card_coe_set_eq,family_count]

theorem lower_all_powers (k : ℕ) :
    irvingLeatherCount k ≤ maxStableMatchings (2^k) := by
  rw [← binary_exact k]
  exact SmallCases.profile_lower _

theorem sixteen_witness : numStableMatchings (profile 4) = 195472 := by
  rw [binary_exact]
  rfl

#print axioms sync_iff
#print axioms profile_complementary
#print axioms binary_exact
#print axioms lower_all_powers
#print axioms sixteen_witness
end
end IrvingLeather.Binary
