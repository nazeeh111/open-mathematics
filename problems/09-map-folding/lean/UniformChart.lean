import AdaptiveTable
import MorganChart

/-! One-tape execution of uniform finite AND/OR tables.
Port 0 is the distinguished question. Every row has the same number of
candidate slots, with unused slots disabled. -/
namespace Morgan.Uniform
open ThreeRows.Bounded ThreeRows.Bounded.Bits ThreeRows.Bounded.Tableau
open TapeMachine.Adaptive

structure System where
  size : Word → Nat
  choices : Word → Nat
  enable : Word → Nat → Nat → Bool
  uses : Word → Nat → Nat → Nat → Bool
  pos : ∀ w, 0 < size w

variable (s : System)

def rules (w : Word) : Chart (s.size w) := fun i =>
  (List.range (s.choices w)).map fun a =>
    ⟨s.enable w i.val a, (List.finRange (s.size w)).filter (fun j => s.uses w i.val a j.val)⟩

def language (w : Word) := Derives (rules s w) ⟨0,s.pos w⟩

def ctx (v : Word × Word) := initial (tape v.1 v.2)
def pos (x : (Word × Word) × Nat) := x.2 % s.size x.1.1
def base (x : (Word × Word) × Nat) := x.2 - pos s x - s.size x.1.1

/-- An instance of this structure must give fixed bounded programs for
generating the chart, uniformly for all input lengths and scratch words. -/
structure Generator : Prop where
  count : Calc ctx (fun x => s.size x.1)
  slots : Calc ctx (fun x => s.choices x.1)
  enabled : Test (under (under ctx)) (fun y =>
    s.enable y.1.1.1 (pos s y.1) y.2 = true)
  child : Test (under (under (under ctx))) (fun z =>
    s.uses z.1.1.1.1 (pos s z.1.1) z.1.2 z.2 = true)

def next (w v : Word) (k : Nat) :=
  let i := k % s.size w
  let b := k - i - s.size w
  ¬ k < s.size w ∧ (digit v (b+i) = 1 ∨
    ∃ a, a < s.choices w ∧ s.enable w i a = true ∧
      ¬ ∃ j, j < s.size w ∧ s.uses w i a j = true ∧ ¬ digit v (b+j) = 1)

theorem next_test (h : Generator s) :
    Test (under ctx) (fun x => next s x.1.1 x.1.2 x.2) := by
  have k := Calc.index ctx
  have n := h.count.up
  have i : Calc (under ctx) (pos s) := k.mod n
  have b : Calc (under ctx) (base s) := (k.sub i).sub n
  have old := (Calc.read 2 (b.add i) (Calc.k _ 0) (Calc.k _ 0)).eq (Calc.k _ 1)
  have read := (Calc.read 2 (b.up.up.add (Calc.index _)) (Calc.k _ 0) (Calc.k _ 0)).eq (Calc.k _ 1)
  have missing := n.up.any (f := fun y j =>
      s.uses y.1.1.1 (pos s y.1) y.2 j = true ∧ ¬ digit y.1.1.2 (base s y.1 + j) = 1)
    (h.child.and read.not)
  have found := h.slots.up.any (f := fun x a => s.enable x.1.1 (pos s x) a = true ∧
      ¬ ∃ j, j < s.size x.1.1 ∧ s.uses x.1.1 (pos s x) a j = true ∧
        ¬ digit x.1.2 (base s x+j) = 1) (h.enabled.and missing.not)
  exact (k.lt n).not.and (old.or found)

theorem program (h : Generator s) : ∃ p : Printer, (∀ w, width p w = (s.size w+1)*s.size w) ∧
    ∀ w v k, cellBit p w v k = true ↔ next s w v k := by
  obtain ⟨l,hl⟩ := (h.count.add (Calc.k _ 1)).mul h.count
  obtain ⟨d,hd⟩ := next_test s h
  refine ⟨⟨l,d⟩,fun w => hl (w,#[]),fun w v k => ?_⟩
  change (d.val (under ctx ((w,v),k)) == 1) = true ↔ _
  rw [hd,beq_iff_eq,flag_one]

theorem persistent (p : Printer) (w : Word) (a b : Nat) (h : a < b) :
    digit (draft p w b) a = (out p w a).toNat := by
  induction b with
  | zero => omega
  | succ b ih =>
    rw [← push_out]
    by_cases e : a = b
    · subst a
      unfold digit
      rw [Array.getElem?_push,draft_size]
      simp [draft_size]
    · have ha : a < b := by omega
      rw [← ih ha]
      simp [digit,Array.getElem?_push,draft_size,ha,e]

theorem coordinate (n r i : Nat) (hi : i < n) :
    (r*n+i)%n = i := by
  rw [Nat.add_comm,Nat.mul_comm r,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hi]

theorem mark_iff (w : Word) (r : Nat) (i : Fin (s.size w)) :
    (run (rules s w) (r+1)).get i = true ↔
      (run (rules s w) r).get i = true ∨
      ∃ a, a < s.choices w ∧ s.enable w i.val a = true ∧
        ¬ ∃ j : Fin (s.size w), s.uses w i.val a j.val = true ∧
          ¬ (run (rules s w) r).get j = true := by
  rw [run,update]
  apply or_congr Iff.rfl
  constructor
  · rintro ⟨q,m,on,all⟩
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp m
    refine ⟨a,List.mem_range.mp ha,on,?_⟩
    rintro ⟨j,use,no⟩
    exact no (all j (List.mem_filter.mpr ⟨List.mem_ofFn.mpr ⟨j,rfl⟩,use⟩))
  · rintro ⟨a,ha,on,good⟩
    refine ⟨_,List.mem_map.mpr ⟨a,List.mem_range.mpr ha,rfl⟩,on,?_⟩
    intro j hj
    exact Classical.byContradiction (fun bad =>
      good ⟨j,(List.mem_filter.mp hj).2,bad⟩)

theorem rows (p : Printer) (step_ok : ∀ w v k, cellBit p w v k = true ↔ next s w v k)
    (w : Word) (r : Nat) (i : Fin (s.size w)) :
    out p w (r*s.size w+i.val) = true ↔ (run (rules s w) r).get i = true := by
  induction r generalizing i with
  | zero =>
    rw [out,step_ok]
    simp [next,i.isLt,run,Vector.get]
  | succ r ih =>
    rw [out,step_ok,mark_iff]
    let k := (r+1)*s.size w+i.val
    have nk : ¬ k < s.size w := by unfold k; rw [Nat.succ_mul]; omega
    have sub : k-i.val-s.size w = r*s.size w := by unfold k; rw [Nat.succ_mul]; omega
    have read (j : Fin (s.size w)) :
        digit (draft p w k) (r*s.size w+j.val) = 1 ↔
        (run (rules s w) r).get j = true := by
      rw [persistent p w _ _ (by unfold k; rw [Nat.succ_mul]; omega),← ih]
      cases out p w (r*s.size w+j.val) <;> decide
    unfold k at nk sub
    simp only [next,coordinate _ _ _ i.isLt,sub,nk,not_false_eq_true,true_and]
    apply or_congr (read i)
    apply exists_congr
    intro a
    apply and_congr Iff.rfl
    apply and_congr Iff.rfl
    apply not_congr
    constructor
    · rintro ⟨j,hj,used,h⟩
      exact ⟨⟨j,hj⟩,used,fun m => h ((read ⟨j,hj⟩).mpr m)⟩
    · rintro ⟨j,used,h⟩
      exact ⟨j.val,j.isLt,used,fun m => h ((read j).mp m)⟩

theorem one_tape (h : Generator s) : Deterministic (language s) := by
  obtain ⟨p,len,step_ok⟩ := program s h
  have query := Calc.read 2 (h.count.mul h.count).up
    (Calc.k _ 0) (Calc.k _ 0)
  obtain ⟨c,hc⟩ := query
  have eq : language s = result p c := by
    funext w
    apply propext
    unfold language result
    rw [← exact_chart,← rows s p step_ok]
    let v := draft p w (width p w)
    change out p w (s.size w*s.size w+0) = true ↔
      c.val (under ctx ((w,v),width p w)) = 1
    rw [hc,Nat.add_zero]
    change _ ↔ digit (draft p w (width p w)) (s.size w*s.size w) = 1
    rw [persistent p w _ _ (by rw [len,Nat.succ_mul]; have := s.pos w; omega)]
    cases out p w (s.size w*s.size w) <;> decide
  rw [eq]
  exact deterministic p c

#print axioms one_tape
end Morgan.Uniform
