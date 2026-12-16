import SwitchDecode

/-!
An arbitrary list of clauses, any subset selected by Boolean inputs.
For each clause add a selector and an auxiliary variable. Its labels
apart from the two selector cuts do not depend on the input mask.
-/
namespace ThreeRows.Selection
open Stamps Switch

variable {t l : Nat}

def Enabled (f : Formula t l) (s : Fin l → Bool) :=
  ∃ v : Fin t → Bool, ∀ j, s j = true → ∃ i, v (f.name j i) = f.positive j i

def count (t l : Nat) := l + t + l
def gate (t) (j : Fin l) : Fin (count t l) := ⟨j.val,by unfold count; omega⟩
def base (l) (x : Fin t) : Fin (count t l) := ⟨l+x.val,by unfold count; omega⟩
def aux (t) (j : Fin l) : Fin (count t l) := ⟨l+t+j.val,by unfold count; omega⟩

def combine (a : Fin l → Bool) (v : Fin t → Bool) (b : Fin l → Bool)
    (x : Fin (count t l)) : Bool :=
  if h : x.val < l then a ⟨x.val,h⟩
  else if h : x.val < l+t then v ⟨x.val-l,by omega⟩
  else b ⟨x.val-(l+t),by have := x.isLt; unfold count at *; omega⟩

@[simp] theorem at_gate (a b : Fin l → Bool) (v : Fin t → Bool) (j : Fin l) :
    combine a v b (gate t j) = a j := by
  simp [combine,gate]

@[simp] theorem at_base (a b : Fin l → Bool) (v : Fin t → Bool) (i : Fin t) :
    combine a v b (base l i) = v i := by
  have h : ¬ l+i.val < l := by omega
  simp [combine,base,h,Nat.add_sub_cancel_left]

@[simp] theorem at_aux (a b : Fin l → Bool) (v : Fin t → Bool) (j : Fin l) :
    combine a v b (aux t j) = b j := by
  have h : ¬ l+t+j.val < l := by omega
  have g : ¬ l+t+j.val < l+t := by omega
  simp [combine,aux,h,g,Nat.add_sub_cancel_left]

def mask (t : Nat) (s : Fin l → Bool) :=
  combine s (fun _ : Fin t => false) (fun _ => false)

theorem activated (v : Fin (count t l) → Bool) (s : Fin l → Bool) :
    (∀ x, mask t s x = true → v x = true) ↔
      (∀ j, s j = true → v (gate t j) = true) := by
  constructor
  · exact fun h j on => h _ (by simpa [mask] using on)
  · intro h x hx
    simp only [mask,combine] at hx
    split at hx
    · rename_i u
      exact h ⟨x.val,u⟩ hx
    · split at hx <;> contradiction

def idx (j : Fin l) (left : Bool) : Fin (2*l) :=
  ⟨2*j.val + (if left then 0 else 1),by split <;> omega⟩

def halves (k : Fin (2*l)) : Fin l := ⟨k.val/2,by omega⟩

theorem both (P : Fin (2*l) → Prop) :
    (∀ k, P k) ↔ (∀ j : Fin l, P (idx j true) ∧ P (idx j false)) := by
  constructor
  · exact fun h _ => ⟨h _,h _⟩
  intro h k
  have r := h (halves k)
  have d : k = idx (halves k) true ∨ k = idx (halves k) false := by
    simp only [idx,halves,Fin.ext_iff,if_true,Bool.false_eq_true,if_false]
    omega
  exact d.elim (fun e => e.symm ▸ r.1) (fun e => e.symm ▸ r.2)

theorem three (P : Fin 3 → Prop) : (∃ i, P i) ↔ P 0 ∨ P 1 ∨ P 2 := by
  constructor
  · rintro ⟨i,h⟩
    have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases this with rfl|rfl|rfl <;> simp [h]
  · rintro (h|h|h)
    · exact ⟨0,h⟩
    · exact ⟨1,h⟩
    · exact ⟨2,h⟩

def term (f : Formula t l) (j : Fin l) (i : Fin 3) :=
  (base l (f.name j i),f.positive j i)

def pair (f : Formula t l) (k : Fin (2*l)) (i : Fin 3) :=
  let j := halves k
  if k.val%2 = 0 then
    if i.val = 0 then (gate t j,false)
    else if i.val = 1 then term f j 0 else (aux t j,true)
  else
    if i.val = 0 then (aux t j,false)
    else if i.val = 1 then term f j 1 else term f j 2

def fixed (f : Formula t l) : Formula (count t l) (2*l) :=
  ⟨fun k i => (pair f k i).1,fun k i => (pair f k i).2⟩

theorem semantics (f : Formula t l) (v : Fin (count t l) → Bool) :
    Models (fixed f) v ↔ ∀ j : Fin l,
      (v (gate t j) = false ∨ v (base l (f.name j 0)) = f.positive j 0 ∨ v (aux t j) = true) ∧
      (v (aux t j) = false ∨ v (base l (f.name j 1)) = f.positive j 1 ∨
        v (base l (f.name j 2)) = f.positive j 2) := by
  unfold Models
  rw [both]
  apply forall_congr'
  intro j
  have left : halves (idx j true) = j := Fin.ext (by simp [halves,idx] <;> omega)
  have right : halves (idx j false) = j := Fin.ext (by simp [halves,idx] <;> omega)
  have a : (idx j true).val%2 = 0 := by simp [idx] <;> omega
  have b : (idx j false).val%2 ≠ 0 := by simp [idx] <;> omega
  simp only [three,fixed,pair,left,right,a,b,if_true,if_false] <;> rfl

theorem selection (f : Formula t l) (s : Fin l → Bool) :
    Enabled f s ↔ possible (fixed f) (mask t s) := by
  constructor
  · rintro ⟨v,sat⟩
    let h := fun j => s j && !(v (f.name j 0) == f.positive j 0)
    refine ⟨combine s v h,(semantics f _).mpr ?_,(activated _ _).mpr ?_⟩
    · intro j
      simp only [at_base,at_aux,at_gate]
      cases e : s j
      · simp [h,e]
      · have some := (three _).mp (sat j e)
        by_cases q : v (f.name j 0) = f.positive j 0
        · simp [h,e,q]
        · simpa [h,e,q] using some.resolve_left q
    · intro j h
      simpa using h
  · rintro ⟨v,sat,on⟩
    refine ⟨fun i => v (base l i),?_⟩
    intro j enabled
    have a := (activated _ _).mp on j enabled
    obtain ⟨x,y⟩ := (semantics f _).mp sat j
    apply (three _).mpr
    rw [a] at x
    rcases x with bad|ok|use
    · contradiction
    · exact .inl ok
    · exact .inr (y.resolve_left (by rw [use]; decide))

end ThreeRows.Selection
