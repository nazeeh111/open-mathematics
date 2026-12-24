import Monotone.Joint
import Monotone.Weighted

/-! Error on all inputs, scaled to a count. The comparison labels need
not be monotone. At a node both replacements are permitted in a child. -/
namespace CubeTree.Reset
open Finset Tree

abbrev Rule (I : Type) := (I → Bool) → Bool

variable {I : Type} [DecidableEq I] [Fintype I]

def dist (f g : Rule I) : ℕ := ∑ x, if f x = g x then 0 else 1

theorem triangle (f g h : Rule I) : dist f h ≤ dist f g + dist g h := by
  unfold dist
  rw [← sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  cases a : f x <;> cases b : g x <;> cases c : h x <;> decide

def sectionAt (f : Rule I) (i : I) (b : Bool) : Rule I :=
  fun x => f (Function.update x i b)

theorem halves (f g : Rule I) (i : I) :
    dist (sectionAt f i false) (sectionAt g i false) +
    dist (sectionAt f i true) (sectionAt g i true) = 2 * dist f g := by
  let c : (I → Bool) → ℕ := fun x => if f x = g x then 0 else 1
  have id (x : I → Bool) (b : Bool) (h : x i = b) :
      Function.update x i b = x := by
    subst b
    exact Function.update_eq_self _ _
  have flip (x : I → Bool) (b : Bool) (h : x i = b) :
      Function.update x i (!b) = toggle i x := by
    funext j
    by_cases e : i = j
    · subst j
      simp [toggle,h]
    · simp [Function.update_of_ne (Ne.symm e),toggle,e]
  unfold dist
  rw [two_mul]
  conv_rhs =>
    rhs
    rw [← Equiv.sum_comp (turn i) c]
  rw [← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  change c (Function.update x i false) + c (Function.update x i true) =
    c x + c (toggle i x)
  cases hx : x i
  · rw [id x false hx, show Function.update x i true = _ from flip x false hx]
  · rw [id x true hx, show Function.update x i false = _ from flip x true hx, Nat.add_comm]

omit [Fintype I] in
theorem eval_forced (t : Tree I) (i : I) (b : Bool) :
    (fun x => (t.pin i b).eval x) = sectionAt (fun x => t.eval x) i b := by
  funext x
  induction t with
  | leaf => rfl
  | ask j l r hl hr =>
    by_cases e : i = j
    · subst j
      cases b <;> simp [Tree.pin,Tree.eval,hl,hr,sectionAt]
    · simp [Tree.pin,Tree.eval,e,hl,hr,sectionAt,Function.update_of_ne (Ne.symm e)]

omit [Fintype I] in
theorem pin_smaller (t : Tree I) (i : I) (b : Bool) :
    (t.pin i b).leaves ≤ t.leaves := by
  induction t with
  | leaf => exact le_rfl
  | ask j l r hl hr =>
    rw [Tree.pin,Tree.leaves]
    split
    · split <;> omega
    · rw [Tree.leaves]
      exact Nat.add_le_add hl hr

omit [Fintype I] in
theorem ignored (t : Tree I) (i : I) (b : Bool) : (t.pin i b).omitBit i := by
  induction t with
  | leaf => trivial
  | ask j l r hl hr =>
    rw [Tree.pin]
    split
    · split <;> assumption
    · rename_i h
      exact ⟨h,hl,hr⟩

theorem can_force (f : Rule I) (i : I) (b : Bool) (t : Tree I) :
    ∃ c : Bool, dist (sectionAt f i b) (fun x => (t.pin i c).eval x) ≤
      dist (sectionAt f i b) (fun x => t.eval x) := by
  have keep (c : Bool) : sectionAt (sectionAt f i b) i c = sectionAt f i b := by
    funext x
    simp [sectionAt]
  have h := halves (sectionAt f i b) (fun x => t.eval x) i
  rw [keep,keep, ← eval_forced, ← eval_forced] at h
  by_cases le : dist (sectionAt f i b) (fun x => (t.pin i false).eval x) ≤
      dist (sectionAt f i b) (fun x => t.eval x)
  · exact ⟨false, le⟩
  · exact ⟨true, by omega⟩

omit [Fintype I] in
theorem still_ignored (t : Tree I) (i j : I) (b : Bool) (h : t.omitBit j) :
    (t.pin i b).omitBit j := by
  induction t with
  | leaf => trivial
  | ask k l r hl hr =>
    obtain ⟨ne,a,c⟩ := h
    rw [Tree.pin]
    split
    · split
      · exact hr c
      · exact hl a
    · exact ⟨ne,hl a,hr c⟩

omit [Fintype I] in
theorem still_fresh (t : Tree I) (i : I) (b : Bool) (h : t.fresh) :
    (t.pin i b).fresh := by
  induction t with
  | leaf => trivial
  | ask k l r hl hr =>
    obtain ⟨a,c,fl,fr⟩ := h
    rw [Tree.pin]
    split
    · split
      · exact hr fr
      · exact hl fl
    · exact ⟨still_ignored _ _ _ _ a,still_ignored _ _ _ _ c,hl fl,hr fr⟩

omit [Fintype I] in
theorem unchanged_off (t : Tree I) (i : I) (b : Bool) (h : t.omitBit i) :
    sectionAt (fun x => t.eval x) i b = fun x => t.eval x := by
  funext x
  induction t with
  | leaf => rfl
  | ask j l r hl hr =>
    obtain ⟨ne,al,ar⟩ := h
    specialize hl al
    specialize hr ar
    simp only [sectionAt] at hl hr
    simp [sectionAt,Tree.eval,Function.update_of_ne (Ne.symm ne),hl,hr]

theorem split_loss (f : Rule I) (i : I) (l r : Tree I)
    (a : l.omitBit i) (b : r.omitBit i) :
    2 * dist f (fun x => (Tree.ask i l r).eval x) =
      dist (sectionAt f i false) (fun x => l.eval x) +
      dist (sectionAt f i true) (fun x => r.eval x) := by
  rw [← halves _ _ i, ← unchanged_off l i false a, ← unchanged_off r i true b]
  have lo : sectionAt (fun x => (Tree.ask i l r).eval x) i false =
      sectionAt (fun x => l.eval x) i false := by funext x; simp [sectionAt,Tree.eval]
  have hi : sectionAt (fun x => (Tree.ask i l r).eval x) i true =
      sectionAt (fun x => r.eval x) i true := by funext x; simp [sectionAt,Tree.eval]
  rw [lo,hi]

inductive Plan (I : Type) : ℕ → Type
| stop {d} : Bool → Plan I d
| step {d} : I → Rule I → Rule I → Plan I d → Plan I d → Plan I (d+1)

def leaves : {d : ℕ} → Plan I d → ℕ
| _, .stop _ => 1
| _, .step _ _ _ a b => leaves a + leaves b

def charge : {d : ℕ} → Plan I d → Rule I → ℕ
| d, .stop v, f => 2^d * dist f (fun _ => v)
| d+1, .step i g h a b, f =>
    2^d * (dist (sectionAt f i false) g + dist (sectionAt f i true) h) +
    charge a g + charge b h

/-- The local discrepancy charges suffice even if a child calls the
parent's bit again. This statement uses the true uniform table. -/
theorem realize {d : ℕ} (p : Plan I d) (f : Rule I) :
    ∃ t : Tree I, t.fresh ∧ t.leaves ≤ leaves p ∧
      2^d * dist f (fun x => t.eval x) ≤ charge p f := by
  induction p generalizing f with
  | stop v => exact ⟨.leaf v, trivial, le_rfl, by simp [charge, Tree.eval]⟩
  | @step d i g h a b la lb =>
    obtain ⟨u,fu,su,eu⟩ := la g
    obtain ⟨v,fv,sv,ev⟩ := lb h
    obtain ⟨c,hc⟩ := can_force f i false u
    obtain ⟨k,hk⟩ := can_force f i true v
    have left := ignored u i c
    have right := ignored v i k
    refine ⟨.ask i (u.pin i c) (v.pin i k),
      ⟨left,right,still_fresh u i c fu,still_fresh v i k fv⟩,
      Nat.add_le_add ((pin_smaller u i c).trans su) ((pin_smaller v i k).trans sv),?_⟩
    rw [pow_succ,mul_assoc,split_loss f i _ _ left right,charge]
    have x := Nat.mul_le_mul_left (2^d) (hc.trans (triangle _ g _))
    have y := Nat.mul_le_mul_left (2^d) (hk.trans (triangle _ h _))
    rw [mul_add] at x y
    rw [mul_add, mul_add]
    omega

theorem symmetric (f g : Rule I) : dist f g = dist g f := by
  unfold dist
  refine sum_congr rfl fun x _ => ?_
  cases a : f x <;> cases b : g x <;> decide

/-- The population score for the comparison leaves before replacements. -/
def risk : {d : ℕ} → Plan I d → Rule I → ℕ
| d, .stop v, f => 2^d * dist f (fun _ => v)
| _+1, .step i _ _ a b, f => risk a (sectionAt f i false) + risk b (sectionAt f i true)

/-- Sum of the internal representative errors, in units of 2^(-d)
times a single input atom. -/
def penalty : {d : ℕ} → Plan I d → Rule I → Rule I → ℕ
| _, .stop _, _, _ => 0
| d+1, .step i h k a b, f, g =>
    2^(d+1) * dist f g +
      penalty a (sectionAt f i false) h + penalty b (sectionAt f i true) k

/-- At a terminal the table entry is its own output label. -/
def named : {d : ℕ} → Plan I d → Rule I → Prop
| _, .stop v, g => g = fun _ => v
| _+1, .step _ h k a b, _ => named a h ∧ named b k

theorem dist_self (f : Rule I) : dist f f = 0 := by simp [dist]

theorem charge_bound {d : ℕ} (p : Plan I d) (f g : Rule I) (ok : named p g) :
    2^d * dist f g + charge p g ≤ risk p f + 2 * penalty p f g := by
  induction p generalizing f g with
  | stop v =>
    rw [named] at ok
    subst g
    simp [charge,risk,dist_self,penalty]
  | @step d i h k a b ha hb =>
    rw [named] at ok
    specialize ha (sectionAt f i false) h ok.1
    specialize hb (sectionAt f i true) k ok.2
    have e0 := triangle (sectionAt g i false) (sectionAt f i false) h
    have e1 := triangle (sectionAt g i true) (sectionAt f i true) k
    have both := Nat.add_le_add e0 e1
    rw [Nat.add_add_add_comm,halves,symmetric g f] at both
    have weight := Nat.mul_le_mul_left (2^d) both
    rw [mul_add (2^d) (2 * dist f g),← mul_assoc (2^d) 2,←pow_succ,
        mul_add (2^d) (dist (sectionAt f i false) h)] at weight
    rw [charge,risk,penalty]
    omega

theorem comparator {d : ℕ} (p : Plan I d) (f : Rule I) (ok : named p f) :
    ∃ t : Tree I, t.fresh ∧ t.leaves ≤ leaves p ∧
      2^d * dist f (fun x => t.eval x) ≤ risk p f + 2 * penalty p f f := by
  obtain ⟨t,h,l,e⟩ := realize p f
  exact ⟨t,h,l,e.trans ((Nat.le_add_left _ _).trans (charge_bound p f f ok))⟩

end CubeTree.Reset
