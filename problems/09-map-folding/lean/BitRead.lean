import BoundedSearch

/-! Replace the input queries of a fixed bounded program by bounded
expressions on bit arrays. Field zero returns the input bit length.
Fields one and two return a single input or certificate bit. Reads
outside either array give zero. No other fields are used. -/
namespace ThreeRows.Bounded.Bits

abbrev Word := Array Bool
def digit (w : Word) (i : Nat) : Nat := (w[i]?.getD false).toNat

theorem in_range {w : Word} {i : Nat} (h : i < w.size) :
    digit w i = w[i].toNat := by simp [digit,h]

theorem binary (w : Word) (i : Nat) : digit w i ≤ 1 := by
  unfold digit
  cases w[i]?.getD false <;> decide

def tape (w z : Word) : Tape
  | 0,_,_,_ => w.size
  | 1,i,_,_ => digit w i
  | 2,i,_,_ => digit z i
  | _+3,_,_,_ => 0

theorem small (w z : Word) : Small (initial (tape w z)) (w.size+1) := by
  constructor
  · intro f x y k
    change tape w z f x y k ≤ _
    match f with
    | 0 => exact Nat.le_succ _
    | 1 => exact Nat.le_trans (binary _ _) (by omega)
    | 2 => exact Nat.le_trans (binary _ _) (by omega)
    | _+3 => exact Nat.zero_le _
  · exact fun _ => Nat.zero_le _

variable {X : Type} {u v w : X → Nat} {ρ : X → State}

theorem minimum (a : Calc ρ u) (b : Calc ρ v) :
    Calc ρ (fun x => min (u x) (v x)) := by
  refine (a.lt b).select a b ?_ ?_ <;> intros <;> omega

theorem choose (p : X → Prop) [DecidablePred p] (t : Test ρ p) :
    Calc ρ (fun x => if p x then 1 else 0) :=
  t.ite (Calc.k _ 1) (Calc.k _ 0)

/-- For any register values, express one query by a program on the
replacement tape. The program is uniform in the input. -/
def state (a : X → Tape) (x : X × (Nat → Nat)) : State :=
  ⟨a x.1,x.2⟩

def Access (a b : X → Tape) :=
  ∀ k : Nat, ∀ {f g h : X × (Nat → Nat) → Nat},
    Calc (state a) f → Calc (state a) g → Calc (state a) h →
    Calc (state a) (fun x => b x.1 k (f x) (g x) (h x))

variable {a b : X → Tape}

theorem Access.code (h : Access a b) (e : Code) :
    ∃ d : Code, ∀ x r, d.val ⟨a x,r⟩ = e.val ⟨b x,r⟩ := by
  induction e with
  | lit n => exact ⟨.lit n,fun _ _ => rfl⟩
  | reg n => exact ⟨.reg n,fun _ _ => rfl⟩
  | read k p q r i j l =>
    have lift (u : Code) (v : ∃ d : Code, ∀ x s, d.val ⟨a x,s⟩ = u.val ⟨b x,s⟩) :
        Calc (state a) (fun x => u.val (state b x)) := by
      obtain ⟨d,hd⟩ := v
      exact ⟨d,fun x => hd x.1 x.2⟩
    obtain ⟨d,hd⟩ := h k (lift p i) (lift q j) (lift r l)
    exact ⟨d,fun x s => hd (x,s)⟩
  | op f p q i j =>
    obtain ⟨c,hc⟩ := i
    obtain ⟨d,hd⟩ := j
    exact ⟨.op f c d,fun x r => by simp only [Code.val,hc,hd]⟩
  | branch p q r i j l =>
    obtain ⟨c,hc⟩ := i
    obtain ⟨d,hd⟩ := j
    obtain ⟨e,he⟩ := l
    exact ⟨.branch c d e,fun x s => by simp only [Code.val,hc,hd,he]⟩
  | sum p q i j =>
    obtain ⟨c,hc⟩ := i
    obtain ⟨d,hd⟩ := j
    refine ⟨.sum c d,fun x s => ?_⟩
    rw [Code.val,Code.val,hc]
    exact sums_eq _ _ _ (fun i _ => hd x ((State.push ⟨a x,s⟩ i).reg))

theorem Access.printer (h : Access a b) (p : Printer) :
    ∃ q : Printer, ∀ x, q.run (a x) = p.run (b x) := by
  obtain ⟨c,hc⟩ := h.code p.size
  obtain ⟨d,hd⟩ := h.code p.digit
  refine ⟨⟨c,d⟩,fun x => ?_⟩
  apply Array.ext
  · simp only [Printer.run,Array.size_ofFn,initial,hc]
  · intro i hi hj
    simp only [Printer.run,Array.getElem_ofFn]
    exact hd x (((initial (a x)).push i).reg)

end ThreeRows.Bounded.Bits
