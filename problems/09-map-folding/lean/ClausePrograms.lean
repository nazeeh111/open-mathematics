import BitRead

/-! Uniform ways of listing triples, including a bounded conjunction
of lists of unequal length. A property is represented with the same
truth assignment on the two sides, also for an empty list. -/
namespace ThreeRows.Bounded.Tableau
open Columns

abbrev Valuation := Nat → Bool
abbrev Literal := Nat × Bool

def TrueAt (v : Valuation) (a : Literal) := v a.1 = a.2

structure Table where
  size : Nat
  entry : Nat → Nat → Literal

def Table.holds (t : Table) (v : Valuation) :=
  ∀ j, j < t.size → ∃ k, k < 3 ∧ TrueAt v (t.entry j k)

def chain (n : Nat) (f : Nat → Table) : Table where
  size := sums (fun i => (f i).size) n
  entry j k :=
    let p := locate (fun i => (f i).size) n j
    (f p.1).entry p.2 k

theorem chain_iff (n : Nat) (f : Nat → Table) (v : Valuation) :
    (chain n f).holds v ↔ ∀ i, i < n → (f i).holds v := by
  let w := fun i => (f i).size
  constructor
  · intro h i hi j hj
    have hit := h (sums w i + j) (Columns.in_range (w := w) hi hj)
    simp only [chain,w,locate_sums (fun i => (f i).size) hi hj] at hit
    exact hit
  · intro h j hj
    have u := found (n := n) (w := w) hj
    exact h _ u.1 _ u.2.1

def join (a b : Table) : Table where
  size := a.size + b.size
  entry j k := if j < a.size then a.entry j k else b.entry (j-a.size) k

theorem join_iff (a b : Table) (v : Valuation) :
    (join a b).holds v ↔ a.holds v ∧ b.holds v := by
  simp only [join,Table.holds]
  constructor
  · intro h
    constructor
    · intro j hj
      simpa only [if_pos hj] using h j (by omega)
    · intro j hj
      simpa only [if_neg (show ¬ a.size+j < a.size by omega),Nat.add_sub_cancel_left] using
        h (a.size+j) (by omega)
  · rintro ⟨u,y⟩ j hj
    by_cases left : j < a.size
    · simpa [left] using u j left
    · simpa [left] using y (j-a.size) (by omega)

variable {X : Type} {ρ : X → State} {f g : X → Nat}
variable {P Q : X → Valuation → Prop}

def DrawLit (ρ : X → State) (a : X → Literal) :=
  Calc ρ (fun x => (a x).1) ∧ Calc ρ (fun x => (a x).2.toNat)

/-- Change the register context while obtaining the same input tape. -/
structure View {Y : Type} (ρ : X → State) (σ : Y → State) (g : Y → X) : Prop where
  tape : ∀ y, (ρ (g y)).tape = (σ y).tape
  reg : ∀ i, Calc σ (fun y => (ρ (g y)).reg i)

variable {Y : Type} {σ : Y → State} {u : Y → X}

theorem View.extend (h : View ρ σ u) {v : Y → Nat} (c : Calc σ v) :
    View (under ρ) σ (fun y => (u y,v y)) := by
  refine ⟨h.tape,?_⟩
  intro i
  cases i with
  | zero => exact c
  | succ i => exact h.reg i

theorem View.up (h : View ρ σ u) :
    View (under ρ) (under σ) (fun y => (u y.1,y.2)) :=
  View.extend (ρ := ρ) (σ := under σ) (u := fun y : Y × Nat => u y.1)
    ⟨fun y => h.tape y.1,fun i => (h.reg i).up⟩ (Calc.index σ)

theorem View.code (h : View ρ σ u) (e : Code) :
    Calc σ (fun y => e.val (ρ (u y))) := by
  induction e generalizing X Y with
  | lit n => exact Calc.k _ n
  | reg i => exact h.reg i
  | read f a b c i j k =>
    exact (Calc.read f (i h) (j h) (k h)).congr
      (fun y => by simp only [Code.val,h.tape])
  | op f a b i j => exact Calc.op f (i h) (j h)
  | branch t a b i j k =>
    exact ((i h).eq (Calc.k _ 0)).ite (k h) (j h)
  | sum a b i j =>
    exact (i h).sum (f := fun y k => b.val ((ρ (u y)).push k)) (j h.up)

theorem View.calc (h : View ρ σ u) (d : Calc ρ f) :
    Calc σ (fun y => f (u y)) := by
  obtain ⟨e,he⟩ := d
  exact (h.code e).congr (fun y => he (u y))

theorem View.lit (h : View ρ σ u) {a : X → Literal} (e : DrawLit ρ a) :
    DrawLit σ (fun y => a (u y)) := ⟨h.calc e.1,h.calc e.2⟩

structure Printable (ρ : X → State) (t : X → Table) : Prop where
  size : Calc ρ (fun x => (t x).size)
  entry : ∀ {Y : Type} {σ : Y → State} {u : Y → X}, View ρ σ u →
    ∀ {i j : Y → Nat}, Calc σ i → Calc σ j →
      DrawLit σ (fun x => (t (u x)).entry (i x) (j x))

def Represents (ρ : X → State) (P : X → Valuation → Prop) :=
  ∃ t : X → Table, Printable ρ t ∧ ∀ x v, (t x).holds v ↔ P x v

variable {a b c : X → Literal} {p : X → Prop}

theorem DrawLit.select (h : Test ρ p) [DecidablePred p]
    (u : DrawLit ρ a) (z : DrawLit ρ b) :
    DrawLit ρ (fun x => if p x then a x else b x) := by
  constructor
  · exact (h.ite u.1 z.1).congr (fun x => by dsimp only; split <;> rfl)
  · exact (h.ite u.2 z.2).congr (fun x => by dsimp only; split <;> rfl)

theorem DrawLit.sign (u : Calc ρ f) (v : Bool) :
    DrawLit ρ (fun x => (f x,v)) := ⟨u,Calc.k ρ v.toNat⟩

theorem Represents.congr (h : Represents ρ P) (e : ∀ x v, P x v ↔ Q x v) :
    Represents ρ Q := by
  obtain ⟨t,ht,ok⟩ := h
  exact ⟨t,ht,fun x v => (ok x v).trans (e x v)⟩

theorem Represents.and (u : Represents ρ P) (z : Represents ρ Q) :
    Represents ρ (fun x v => P x v ∧ Q x v) := by
  obtain ⟨a,d,h⟩ := u
  obtain ⟨b,e,g⟩ := z
  refine ⟨fun x => join (a x) (b x),⟨d.size.add e.size,?_⟩,?_⟩
  · intro Y σ w view i j hi hj
    have s := view.calc d.size
    exact DrawLit.select (hi.lt s) (d.entry view hi hj) (e.entry view (hi.sub s) hj)
  · intro x v
    rw [join_iff,h,g]

theorem Represents.empty : Represents ρ (fun _ _ => True) := by
  refine ⟨fun _ => ⟨0,fun _ _ => (0,true)⟩,
    ⟨Calc.k _ _,fun {_ _ _} _ {_ _} _ _ => DrawLit.sign (Calc.k _ 0) true⟩,?_⟩
  simp [Table.holds]

theorem Represents.cond (h : Test ρ p) (u : Represents ρ P) :
    Represents ρ (fun x v => p x → P x v) := by
  classical
  obtain ⟨a,d,g⟩ := u
  refine ⟨fun x => ⟨if p x then (a x).size else 0,(a x).entry⟩,
    ⟨h.ite d.size (Calc.k _ 0),fun {_ _ _} v {_ _} i j => d.entry v i j⟩,?_⟩
  intro x v
  dsimp only
  rw [← g x v]
  by_cases b : p x <;> simp [b,Table.holds]

theorem three (u : DrawLit ρ a) (y : DrawLit ρ b) (z : DrawLit ρ c) :
    Represents ρ (fun x v => TrueAt v (a x) ∨ TrueAt v (b x) ∨ TrueAt v (c x)) := by
  refine ⟨fun x => ⟨1,fun _ k => if k = 0 then a x else if k = 1 then b x else c x⟩,
    ⟨Calc.k _ _,?_⟩,?_⟩
  · intro Y σ w view i j _ hj
    exact DrawLit.select (hj.eq (Calc.k _ 0)) (view.lit u)
      (DrawLit.select (hj.eq (Calc.k _ 1)) (view.lit y) (view.lit z))
  · intro x v
    constructor
    · intro h
      obtain ⟨k,hk,ok⟩ := h 0 (by exact Nat.zero_lt_one)
      have : k = 0 ∨ k = 1 ∨ k = 2 := by omega
      rcases this with rfl|rfl|rfl
      · exact .inl ok
      · exact .inr (.inl ok)
      · exact .inr (.inr ok)
    · rintro (h|h|h) j _
      · exact ⟨0,by decide,h⟩
      · exact ⟨1,by decide,h⟩
      · exact ⟨2,by decide,h⟩

theorem Represents.forall_lt {H : X → Nat → Valuation → Prop}
    (h : Calc ρ f) (u : Represents (under ρ) (fun x => H x.1 x.2)) :
    Represents ρ (fun x v => ∀ i, i < f x → H x i v) := by
  obtain ⟨a,d,g⟩ := u
  let w := fun x i => (a (x,i)).size
  refine ⟨fun x => chain (f x) (fun i => a (x,i)),
    ⟨h.sum (f := w) d.size,?_⟩,?_⟩
  · intro Y σ z view i j hi hj
    obtain ⟨b,c⟩ := (view.calc h).locate (f := fun y => w (z y)) hi
      (view.up.calc d.size)
    exact d.entry (view.extend b) c hj
  · intro x v
    rw [chain_iff]
    exact forall_congr' (fun i => imp_congr_right fun _ => g (x,i) v)

theorem Represents.list {α : Type} (l : List α) {H : α → X → Valuation → Prop}
    (h : ∀ i, Represents ρ (H i)) :
    Represents ρ (fun x v => ∀ i ∈ l, H i x v) := by
  induction l with
  | nil => simpa using (Represents.empty (ρ := ρ))
  | cons i l ih =>
    exact ((h i).and ih).congr (fun x v => by simp)

theorem Represents.fin {n : Nat} {H : Fin n → X → Valuation → Prop}
    (h : ∀ i, Represents ρ (H i)) :
    Represents ρ (fun x v => ∀ i, H i x v) := by
  have a := Represents.list (List.finRange n) h
  apply a.congr
  intro x v
  exact ⟨fun t i => t i (List.mem_ofFn.mpr ⟨i,rfl⟩),fun t i _ => t i⟩

end ThreeRows.Bounded.Tableau
