import Perturb

/-! Count the positions of a short solution in a moving window of
length n. Multiplicity is one per nonzero entry in each coordinate. -/
namespace GolayShort
open GolayDivision Finset
open scoped Pointwise
set_option maxHeartbeats 3500000
set_option Elab.async false
noncomputable section


variable {f : Frame} {a b p q : R}

def before (a : R) (j : ℤ) : ℤ :=
  ∑ i ∈ a.support, if i<j then (1:ℤ) else 0

def tally (a b : R) (j : ℤ) : ℤ := before a j+before b j

def window (n : ℕ) (a b : R) (j : ℤ) : ℤ :=
  tally a b (j+n)-tally a b j

def site (n : ℕ) (j i : ℤ) : ℤ :=
  if 0≤i-j ∧ i-j<n then 1 else 0

lemma window_count (n : ℕ) (a b : R) (j : ℤ) :
    window n a b j = (∑ i ∈ a.support,site n j i)+(∑ i ∈ b.support,site n j i) := by
  have one (u : R) : before u (j+n)-before u j=∑ i ∈ u.support,site n j i := by
    rw [before,before,←sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    unfold site
    split <;> split <;> split <;> omega
  rw [window,tally,tally,←one,←one]
  ring

def test (w x r : ℤ) : Prop :=
  (2:ℤ) ∣ w-x ∧ (0<r → w=x) ∧ (r<0 → w= -x)

lemma test_add {w x u v r : ℤ} (h : test w x r) (k : test u v r) :
    test (w+u) (x+v) r := by
  unfold test at *
  omega

lemma test_sum (s : Finset ℤ) (w x : ℤ → ℤ) (r : ℤ)
    (h : ∀ i∈s,test (w i) (x i) r) :
    test (∑ i ∈ s,w i) (∑ i ∈ s,x i) r := by
  induction s using Finset.induction_on with
  | empty => simp [test]
  | @insert i s hi ih =>
    rw [sum_insert hi,sum_insert hi]
    exact test_add (h i (mem_insert_self ..)) (ih fun j hj => h j (mem_insert_of_mem hj))

lemma test_at {u : R} {n : ℕ} {i j k r c : ℤ} {x : Golay.Row}
    (ht : ternary u) (hi : i∈u.support) (hx : Golay.binary n x)
    (h : (0≤i-j ∧ i-j<n) ↔ (0≤k ∧ k<n))
    (sg : c=u i*word n x k ∨ c= -(u i*word n x k))
    (bnd : r-c= -1 ∨ r-c=0 ∨ r-c=1) :
    test (site n j i) c r := by
  unfold site test
  simp only [h]
  simp only [word_at,mem_sites] at sg
  split
  · next t =>
      rw [if_pos t] at sg
      rcases occupied_sign ht hi with e|e <;>
        rcases hx k.toNat (by omega) with y|y <;> rw [e,y] at sg <;> omega
  · next t =>
      rw [if_neg t,mul_zero] at sg
      omega

theorem project.window_first (t : project f a b p q)
    (m : mass a b=2*f.d) (j : ℤ) :
    test (window f.n a b j) (f.d*p j) (p j) := by
  obtain ⟨ta,tb⟩:=minimal_ternary t.good m
  have e:=congrArg (fun v : R => v j) t.first
  change (rev f.X*a) j+(rev f.Y*b) j=((f.d:R)*p) j at e
  rw [mul_comm (rev f.X),mul_comm (rev f.Y),mulCoeff,mulCoeff,
    Finsupp.sum,Finsupp.sum,scalar] at e
  rw [window_count,←e]
  apply test_add
  · apply test_sum;intro i hi
    have z:=(t.change_first m i hi).1 j
    change p j-(rev f.X*atom i (a i)) j= -1 ∨ p j-(rev f.X*atom i (a i)) j=0 ∨
      p j-(rev f.X*atom i (a i)) j=1 at z
    rw [AddMonoidAlgebra.mul_single_apply,mul_comm] at z
    rw [rev_apply] at z ⊢
    exact test_at ta hi f.bx (k:= -(j-i)) (by omega) (Or.inl rfl) z
  · apply test_sum;intro i hi
    have z:=(t.change_second m i hi).1 j
    change p j-(rev f.Y*atom i (b i)) j= -1 ∨ p j-(rev f.Y*atom i (b i)) j=0 ∨
      p j-(rev f.Y*atom i (b i)) j=1 at z
    rw [AddMonoidAlgebra.mul_single_apply,mul_comm] at z
    rw [rev_apply] at z ⊢
    exact test_at tb hi f.byn (k:= -(j-i)) (by omega) (Or.inl rfl) z

theorem project.window_second (t : project f a b p q)
    (m : mass a b=2*f.d) (j : ℤ) :
    test (window f.n a b (j+1-f.n)) (f.d*q j) (q j) := by
  obtain ⟨ta,tb⟩:=minimal_ternary t.good m
  have e:=congrArg (fun v : R => v j) t.second
  change (f.X*b) j-(f.Y*a) j=((f.d:R)*q) j at e
  rw [mul_comm f.X,mul_comm f.Y,mulCoeff,mulCoeff,Finsupp.sum,Finsupp.sum,scalar,
    sub_eq_neg_add, ←sum_neg_distrib] at e
  rw [window_count,←e]
  apply test_add
  · apply test_sum;intro i hi
    have z:=(t.change_first m i hi).2 j
    change q j+(f.Y*atom i (a i)) j= -1 ∨ q j+(f.Y*atom i (a i)) j=0 ∨
      q j+(f.Y*atom i (a i)) j=1 at z
    rw [AddMonoidAlgebra.mul_single_apply,mul_comm] at z
    exact test_at ta hi f.byn (k:=j-i) (by omega) (Or.inr rfl) (by rw [sub_neg_eq_add]; exact z)
  · apply test_sum;intro i hi
    have z:=(t.change_second m i hi).2 j
    change q j-(f.X*atom i (b i)) j= -1 ∨ q j-(f.X*atom i (b i)) j=0 ∨
      q j-(f.X*atom i (b i)) j=1 at z
    rw [AddMonoidAlgebra.mul_single_apply,mul_comm] at z
    exact test_at tb hi f.bx (k:=j-i) (by omega) (Or.inl rfl) z

#print axioms project.window_second
end
end GolayShort
