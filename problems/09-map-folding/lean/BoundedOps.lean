import BoundedCode

/-! Compositional rules for one fixed expression on a whole family
of inputs. The context can include additional loop indices. -/
namespace ThreeRows.Bounded
open Columns

def bump (b i : Nat) := if i < b then i else i+1
def Code.raiseAt : Code → Nat → Code
  | .lit n, _ => .lit n
  | .reg i, b => .reg (bump b i)
  | .read f x y z, b => .read f (x.raiseAt b) (y.raiseAt b) (z.raiseAt b)
  | .op f x y, b => .op f (x.raiseAt b) (y.raiseAt b)
  | .branch t x y, b => .branch (t.raiseAt b) (x.raiseAt b) (y.raiseAt b)
  | .sum n f, b => .sum (n.raiseAt b) (f.raiseAt (b+1))

def Renamed (s t : State) (b : Nat) :=
  t.tape = s.tape ∧ ∀ i, t.reg (bump b i) = s.reg i

theorem Renamed.push {s t b} (h : Renamed s t b) (k : Nat) :
    Renamed (s.push k) (t.push k) (b+1) := by
  refine ⟨h.1,?_⟩
  intro i
  cases i with
  | zero => simp [State.push,bump]
  | succ i =>
    have him : bump (b+1) (i+1) = bump b i + 1 := by
      simp only [bump,Nat.succ_lt_succ_iff]; split <;> rfl
    rw [him]
    exact h.2 i

theorem Code.weaken (c : Code) {s t b} (h : Renamed s t b) :
    (c.raiseAt b).val t = c.val s := by
  induction c generalizing s t b with
  | lit _ => rfl
  | reg i => exact h.2 i
  | read f x y z a d m => simp only [raiseAt,val,a h,d h,m h,h.1]
  | op f x y a d => simp only [raiseAt,val,a h,d h]
  | branch u x y a d m => simp only [raiseAt,val,a h,d h,m h]
  | sum n f a d =>
    simp only [raiseAt,val,a h]
    have e : (fun i => (f.raiseAt (b+1)).val (t.push i)) =
        (fun i => f.val (s.push i)) := funext (fun i => d (h.push i))
    rw [e]

variable {X Y : Type} {ρ : X → State} {u v w : X → Nat}

def under (ρ : X → State) (x : X × Nat) := (ρ x.1).push x.2
def Calc (ρ : X → State) (u : X → Nat) :=
  ∃ c : Code, ∀ x, c.val (ρ x) = u x

theorem Calc.congr (h : Calc ρ u) (d : ∀ x, u x = v x) : Calc ρ v :=
  (funext d : u = v) ▸ h

theorem Calc.pull (h : Calc ρ u) (f : Y → X) : Calc (fun y => ρ (f y)) (fun y => u (f y)) := by
  obtain ⟨c,hc⟩ := h
  exact ⟨c,fun y => hc (f y)⟩

theorem Calc.up (h : Calc ρ u) : Calc (under ρ) (fun p => u p.1) := by
  obtain ⟨c,hc⟩ := h
  refine ⟨c.raiseAt 0,fun p => ?_⟩
  have d : Renamed (ρ p.1) (under ρ p) 0 := ⟨rfl,fun i => by simp [under,State.push,bump]⟩
  rw [c.weaken d,hc]

theorem Calc.index (ρ : X → State) : Calc (under ρ) Prod.snd :=
  ⟨.reg 0,fun _ => rfl⟩

theorem Calc.k (ρ : X → State) (k : Nat) : Calc ρ (fun _ => k) :=
  ⟨.lit k,fun _ => rfl⟩

theorem Calc.read (f : Nat) (a : Calc ρ u) (d : Calc ρ v) (e : Calc ρ w) :
    Calc ρ (fun x => (ρ x).tape f (u x) (v x) (w x)) := by
  obtain ⟨c,hc⟩ := a
  obtain ⟨g,hg⟩ := d
  obtain ⟨k,hk⟩ := e
  exact ⟨.read f c g k,fun x => by simp only [Code.val,hc,hg,hk]⟩

theorem Calc.op (f : Op) (a : Calc ρ u) (d : Calc ρ v) :
    Calc ρ (fun x => f.act (u x) (v x)) := by
  obtain ⟨c,hc⟩ := a
  obtain ⟨g,hg⟩ := d
  exact ⟨.op f c g,fun x => by simp only [Code.val,hc,hg]⟩

theorem Calc.add (a : Calc ρ u) (d : Calc ρ v) : Calc ρ (fun x => u x + v x) := Calc.op .add a d
theorem Calc.sub (a : Calc ρ u) (d : Calc ρ v) : Calc ρ (fun x => u x - v x) := Calc.op .sub a d
theorem Calc.mul (a : Calc ρ u) (d : Calc ρ v) : Calc ρ (fun x => u x * v x) := Calc.op .mul a d
theorem Calc.div (a : Calc ρ u) (d : Calc ρ v) : Calc ρ (fun x => u x / v x) := Calc.op .div a d
theorem Calc.mod (a : Calc ρ u) (d : Calc ρ v) : Calc ρ (fun x => u x % v x) := Calc.op .mod a d

theorem Calc.sum {f : X → Nat → Nat} (a : Calc ρ u)
    (d : Calc (under ρ) (fun p => f p.1 p.2)) :
    Calc ρ (fun x => sums (f x) (u x)) := by
  obtain ⟨c,hc⟩ := a
  obtain ⟨g,hg⟩ := d
  refine ⟨.sum c g,fun x => ?_⟩
  have t : (fun i => g.val ((ρ x).push i)) = f x := funext fun i => hg (x,i)
  rw [Code.val,t,hc]

noncomputable def flag (p : Prop) : Nat := by
  classical
  exact if p then 1 else 0

@[simp] theorem flag_zero {p : Prop} : flag p = 0 ↔ ¬p := by
  unfold flag; split <;> simp_all

@[simp] theorem flag_one {p : Prop} : flag p = 1 ↔ p := by
  unfold flag; split <;> simp_all

def Test (ρ : X → State) (p : X → Prop) := Calc ρ (fun x => flag (p x))

variable {p q : X → Prop}

theorem Test.congr (h : Test ρ p) (d : ∀ x, p x ↔ q x) : Test ρ q :=
  (funext (fun x => propext (d x)) : p = q) ▸ h

theorem Test.up (h : Test ρ p) : Test (under ρ) (fun x => p x.1) := Calc.up h
theorem Calc.eq (h : Calc ρ u) (a : Calc ρ v) : Test ρ (fun x => u x = v x) := by
  apply (Calc.op .eq h a).congr
  intro x
  by_cases e : u x = v x <;> simp [Op.act,flag,e]
theorem Calc.lt (h : Calc ρ u) (a : Calc ρ v) : Test ρ (fun x => u x < v x) := by
  apply (Calc.op .lt h a).congr
  intro x
  by_cases e : u x < v x <;> simp [Op.act,flag,e]

theorem Test.select (h : Test ρ p) (a : Calc ρ u) (d : Calc ρ v)
    (l : ∀ x, p x → w x = u x) (r : ∀ x, ¬ p x → w x = v x) : Calc ρ w := by
  obtain ⟨c,hc⟩ := h
  obtain ⟨g,hg⟩ := a
  obtain ⟨k,hk⟩ := d
  refine ⟨.branch c g k,fun x => ?_⟩
  rw [Code.val,hc x,hg x,hk x]
  change (if flag (p x) = 0 then v x else u x) = w x
  by_cases e : p x
  · rw [flag_one.mpr e,if_neg (by decide)]
    exact (l x e).symm
  · rw [flag_zero.mpr e,if_pos rfl]
    exact (r x e).symm

theorem Test.ite (h : Test ρ p) [DecidablePred p] (a : Calc ρ u) (d : Calc ρ v) :
    Calc ρ (fun x => if p x then u x else v x) :=
  h.select a d (fun _ h => if_pos h) (fun _ h => if_neg h)

theorem Test.cases (h : Test ρ p) {a b : X → Prop} (ha : Test ρ a) (hb : Test ρ b)
    (l : ∀ x, p x → (q x ↔ a x)) (r : ∀ x, ¬ p x → (q x ↔ b x)) : Test ρ q :=
  h.select ha hb (fun x u => congrArg flag (propext (l x u)))
    (fun x u => congrArg flag (propext (r x u)))

theorem Test.const (ρ : X → State) (p : Prop) : Test ρ (fun _ => p) :=
  Calc.k ρ (flag p)

theorem Test.not (h : Test ρ p) : Test ρ (fun x => ¬ p x) :=
  h.cases (Test.const _ False) (Test.const _ True) (fun x a => by simp [a]) (fun x a => by simp [a])

theorem Test.and (h : Test ρ p) (d : Test ρ q) : Test ρ (fun x => p x ∧ q x) :=
  h.cases d (Test.const _ False) (fun x a => by simp [a]) (fun x a => by simp [a])

theorem Test.or (h : Test ρ p) (d : Test ρ q) : Test ρ (fun x => p x ∨ q x) :=
  h.cases (Test.const _ True) d (fun x a => by simp [a]) (fun x a => by simp [a])

theorem Test.iff (h : Test ρ p) (d : Test ρ q) : Test ρ (fun x => p x ↔ q x) :=
  h.cases d d.not (fun x a => by simp [a]) (fun x a => by simp [a])

theorem Test.toNat {b : X → Bool} (h : Test ρ (fun x => b x = true)) :
    Calc ρ (fun x => (b x).toNat) := by
  apply h.select (Calc.k ρ 1) (Calc.k ρ 0)
  · intro x a; simp [a]
  · intro x a; cases e : b x <;> simp_all

theorem sum_positive (f : Nat → Prop) (n : Nat) :
    0 < sums (fun i => flag (f i)) n ↔ ∃ i, i < n ∧ f i := by
  induction n with
  | zero => simp [sums]
  | succ n ih =>
    have plus (i j : Nat) : 0 < i+j ↔ 0 < i ∨ 0 < j := by omega
    rw [sums,plus,ih]
    have fp : 0 < flag (f n) ↔ f n := by simp [Nat.pos_iff_ne_zero]
    rw [fp]
    constructor
    · rintro (⟨i,hi,d⟩|d)
      · exact ⟨i,by omega,d⟩
      · exact ⟨n,by omega,d⟩
    · rintro ⟨i,hi,d⟩
      by_cases e : i = n
      · exact .inr (e ▸ d)
      · exact .inl ⟨i,by omega,d⟩

theorem Calc.any {f : X → Nat → Prop} (a : Calc ρ u)
    (d : Test (under ρ) (fun p => f p.1 p.2)) :
    Test ρ (fun x => ∃ i, i < u x ∧ f x i) := by
  have total := a.sum (f := fun x i => flag (f x i)) d
  exact ((Calc.k ρ 0).lt total).congr (fun x => sum_positive _ _)

end ThreeRows.Bounded
