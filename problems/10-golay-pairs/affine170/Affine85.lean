import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring

/-! Exhausting the relevant affine group by three multipliers.
This statement concerns all reflection-invariant Boolean functions. -/
namespace Affine85
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
set_option Elab.async false
abbrev R := ZMod 85

def Fixed (f : R → Bool) (u : R) : Prop := ∀ i, f (u*i)=f i
def Extra (f : R → Bool) : Prop := Fixed f 16 ∨ Fixed f 13 ∨ Fixed f 38
def Case (u : R) : Prop :=
  u=16 ∨ u= -16 ∨ u=13 ∨ u= -13 ∨ u=38 ∨ u= -38

instance (u : R) : Decidable (Case u) := by unfold Case; infer_instance

private theorem powers : ∀ u : R, u=1 ∨ u= -1 ∨
    Case u ∨ Case (u^2) ∨ Case (u^4) ∨ Case (u^8) ∨
    (u^16*16=u^16 ∨ u^16*16= -(u^16)) := by
  decide +kernel

private theorem offsets : ∀ b : R, b=0 ∨
    b^15*50*(2*b)=15 ∨ b^15*51*(2*b)=17 := by
  decide +kernel

variable {f : R → Bool} {u b : R}

lemma Fixed.pow (hf : Fixed f u) (m : ℕ) : Fixed f (u^m) := by
  induction m with
  | zero => intro i; rw [pow_zero,one_mul]
  | succ j ih => intro i; rw [pow_succ,mul_assoc,ih _,hf _]

lemma mult (sym : ∀ i, f (-i)=f i) (h : Fixed f u) :
    u=1 ∨ u= -1 ∨ Extra f := by
  have neg {x : R} (g : Fixed f (-x)) : Fixed f x := by
    intro i
    have :=g i
    rwa [neg_mul,sym] at this
  have reduce {x : R} (v : Fixed f x) (c : Case x) : Extra f := by
    rcases c with rfl|rfl|rfl|rfl|rfl|rfl
    · exact .inl v
    · exact .inl (neg v)
    · exact .inr (.inl v)
    · exact .inr (.inl (neg v))
    · exact .inr (.inr v)
    · exact .inr (.inr (neg v))
  rcases powers u with a|a|a|a|a|a|a
  · exact .inl a
  · exact .inr (.inl a)
  all_goals right; right
  · exact reduce h a
  · exact reduce (h.pow 2) a
  · exact reduce (h.pow 4) a
  · exact reduce (h.pow 8) a
  · left
    intro i
    have e:=h.pow 16
    rw [← e (16*i),←mul_assoc]
    rcases a with a|a
    · rw [a,e]
    · rw [a,neg_mul,sym,e]

lemma times (d : R) (h : ∀ i, f (i+d)=f i) (i k : R) :
    f (i+k*d)=f i := by
  have all (n : ℕ) : f (i+(n:R)*d)=f i := by
    induction n with
    | zero => simp
    | succ n ih => rw [Nat.cast_succ,add_mul,one_mul,←add_assoc,h,ih]
  simpa only [ZMod.natCast_zmod_val] using all k.val

theorem reduction (sym : ∀ i, f (-i)=f i)
    (onto : Function.Surjective (fun i => u*i+b))
    (aff : ∀ i, f (u*i+b)=f i) :
    (b=0 ∧ (u=1 ∨ u= -1)) ∨ Extra f := by
  have period (i : R) : f (i+2*b)=f i := by
    have per (i : R) : f (i-2*b)=f i := by
      obtain ⟨k,hk⟩:=onto i
      change u*k+b=i at hk
      rw [←hk,show u*k+b-2*b= -(u*(-k)+b) by ring,sym,aff,sym,aff]
    exact (by simpa only [add_sub_cancel_right] using (per (i+2*b)).symm)
  rcases offsets b with z|h|h
  · subst b
    simp only [add_zero] at aff
    rcases mult sym (u:=u) aff with a|a|a
    · exact .inl ⟨rfl,.inl a⟩
    · exact .inl ⟨rfl,.inr a⟩
    · exact .inr a
  · right;left
    intro i
    have hh:=times _ period i (i*(b^15*50))
    rw [mul_assoc i,h,show i+i*15=16*i by ring] at hh
    exact hh
  · right;left
    intro i
    have hh:=times _ period i ((-i)*(b^15*51))
    rw [mul_assoc (-i),h,show i+ -i*17= -(16*i) by ring,sym] at hh
    exact hh

def difference (g : R → Bool) (x : R) := g x ^^ g (-x)

/-- Apply to the centered indicator of negative antipodal products. -/
theorem mismatch (g : R → Bool)
    (onto : Function.Surjective (fun i => u*i+b))
    (aff : ∀ i, difference g (u*i+b)=difference g i) :
    (b=0 ∧ (u=1 ∨ u= -1)) ∨ Extra (difference g) := by
  apply reduction _ onto aff
  intro i
  simp only [difference,neg_neg]
  cases g i <;> cases g (-i) <;> rfl

#print axioms mismatch
end Affine85
