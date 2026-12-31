import ParitySum

/-! The terms of a paired visit cancel on any fixed page.
Only the end gates on that page can survive. -/
namespace Ribbon

noncomputable section
open Classical
variable {i j n p : Nat} {f g : Nat → Bool}

def between (i j : Nat) (f : Nat → Bool) := parity f (i+1) ^^ parity f (j+1)

theorem between.add (i j : Nat) (f g : Nat → Bool) :
    between i j (fun v => f v ^^ g v) = (between i j f ^^ between i j g) := by
  unfold between;rw [parity.add,parity.add,quad]

theorem between.step (i j : Nat) (f : Nat → Bool) :
    between i (j+1) f = (between i j f ^^ f (j+1)) := by
  unfold between
  rw [show parity f (j+1+1) = (parity f (j+1) ^^ f (j+1)) from rfl,Bool.xor_assoc]

theorem between.congr (l : i≤j) (h : ∀ k, i<k → k≤j → f k=g k) :
    between i j f=between i j g := by
  induction j with
  | zero => have e : i=0 := by omega
            subst i;simp [between]
  | succ j ih =>
    by_cases a : i=j+1
    · subst i;simp [between]
    rw [between.step,between.step,ih (by omega) (fun k b t => h k b (by omega)),
      h _ (by omega) (by omega)]

def onPage (p i : Nat) (a : Bool) := if i%2=p then a else false

theorem onPage.add (p i : Nat) (a b : Bool) :
    onPage p i (a ^^ b) = (onPage p i a ^^ onPage p i b) := by
  unfold onPage;split <;> rfl

theorem between.reduce (l : i<j) (u : p<2)
    (h : ∀ k, i<k → k<j → k%2=p → f k=f (k+1)) :
    between i j f = (onPage p i (f (i+1)) ^^ onPage p j (f j)) := by
  induction j with
  | zero => omega
  | succ j ih =>
    rw [between.step]
    by_cases a : i=j
    · subst j
      have e : (i+1)%2=p ↔ i%2≠p := by omega
      simp only [between,Bool.xor_self,Bool.false_xor,onPage,e]
      by_cases w : i%2=p <;> simp [w]
    rw [ih (by omega) (fun k b t => h k b (by omega)),Bool.xor_assoc]
    by_cases c : j%2=p
    · have b : (j+1)%2≠p := by omega
      rw [h j (by omega) (by omega) c]
      simp [onPage,c,b]
    have b : (j+1)%2=p := by omega
    simp [onPage,c,b]

theorem onPage.flag (p i : Nat) (P : Prop) :
    onPage p i (Ribbon.flag P) = Ribbon.flag (i%2=p ∧ P) := by
  by_cases a : i%2=p <;> simp [onPage,a,Ribbon.flag]

theorem onPage.compare (p i : Nat) (a b : Bool) (h : i%2=p → a=b) :
    onPage p i a=onPage p i b := by
  unfold onPage;split
  · exact h (by assumption)
  rfl

theorem between.same {s t : Nat} (l : s≤t) (S : Nat → Bool)
    (h : ∀ k, s≤k → k<t → S k=S (k+1)) : S s=S t := by
  induction t with
  | zero => rw [show s=0 by omega]
  | succ t ih =>
    by_cases b : s=t+1
    · rw [b]
    exact (ih (by omega) (fun k c d => h k c (by omega))).trans (h t (by omega) (by omega))

end

end Ribbon
