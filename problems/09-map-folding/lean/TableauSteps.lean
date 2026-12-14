import RunAssignment

/-! Every clause for one step is printable uniformly in the time,
the head position and the size of the active tape window. -/
namespace ThreeRows.Bounded.Tableau

variable {X : Type} {ρ : X → State} {a b c t i w : X → Nat}

theorem unit_clause (h : Calc ρ a) (z : Bool) :
    Represents ρ (fun x v => v (a x) = z) := by
  have u := DrawLit.sign h z
  exact (three u u u).congr (fun x v => by simp [TrueAt])

theorem implication (ha : Calc ρ a) (hb : Calc ρ b) (z : Bool) (hc : Calc ρ c) :
    Represents ρ (fun x v => v (a x) = true → v (b x) = z → v (c x) = true) := by
  apply (three (DrawLit.sign ha false) (DrawLit.sign hb (!z)) (DrawLit.sign hc true)).congr
  intro x v
  cases va : v (a x) <;> cases vb : v (b x) <;> cases z <;> simp [TrueAt,va,vb]

theorem both {H : Bool → X → Valuation → Prop} (h : ∀ b, Represents ρ (H b)) :
    Represents ρ (fun x v => ∀ b, H b x v) := by
  apply ((h false).and (h true)).congr
  intro x v
  simp

theorem pair_calc (ha : Calc ρ a) (hb : Calc ρ b) :
    Calc ρ (fun x => packPair (a x) (b x)) :=
  ((ha.add hb).mul (ha.add hb)).add ha

theorem bit_id (ht : Calc ρ t) :
    Calc ρ (fun x => (Key.bit (t x)).id) := (Calc.k _ 4).mul ht

theorem head_id (ht : Calc ρ t) (hi : Calc ρ i) (q : Nat) :
    Calc ρ (fun x => (Key.head (t x) (i x) q).id) :=
  ((Calc.k _ 4).mul (pair_calc (pair_calc ht hi) (Calc.k _ q))).add (Calc.k _ 1)

theorem cell_id (ht : Calc ρ t) (hi : Calc ρ i) (ha : Calc ρ a) :
    Calc ρ (fun x => (Key.cell (t x) (i x) (a x)).id) :=
  ((Calc.k _ 4).mul (pair_calc (pair_calc ht hi) ha)).add (Calc.k _ 2)

theorem active_id (ht : Calc ρ t) (hi : Calc ρ i) (q s : Nat) :
    Calc ρ (fun x => (Key.active (t x) (i x) q s).id) :=
  ((Calc.k _ 4).mul (pair_calc (pair_calc ht hi) (Calc.k _ (packPair q s)))).add (Calc.k _ 3)

theorem move_calc (d : Direction) (hi : Calc ρ i) : Calc ρ (fun x => move d (i x)) := by
  cases d with
  | left => exact hi.sub (Calc.k _ 1)
  | stay => exact hi
  | right => exact hi.add (Calc.k _ 1)

theorem step_clauses (m : Machine) (q : Fin m.states) (s : Fin m.alphabet)
    (hw : Calc ρ w) (ht : Calc ρ t) (hi : Calc ρ i) :
    Represents ρ (fun x v => Transitions m v (w x) (t x) (i x) q s) := by
  have d := active_id ht hi q.val s.val
  have hd := head_id ht hi q.val
  have nt := ht.add (Calc.k _ 1)
  unfold Transitions
  refine Represents.and (implication hd (cell_id ht hi (Calc.k _ s.val)) true d)
    (Represents.and ?_ ?_)
  · apply both
    intro b
    let z := m.step q s b
    exact (implication d (bit_id ht) b (head_id nt (move_calc z.way hi) z.target.val)).and
      (implication d (bit_id ht) b (cell_id nt hi (Calc.k _ z.write.val)))
  · apply Represents.forall_lt hw
    have j := Calc.index ρ
    exact Represents.cond (j.eq hi.up).not
      (implication hd.up (cell_id ht.up j (Calc.k _ s.val)) true
        (cell_id nt.up j (Calc.k _ s.val)))

end ThreeRows.Bounded.Tableau
