import RAMProgram

/-!
# Finite words run the same program

The theorem is uniform in the five blocks. The prefix and chart writes
narrow their results to the declared payload types. The proof for the
particular parser will show that those writes already fit.
-/
namespace Morgan.Chart.RAM.Program
open ThreeRows.Bounded.Bits

variable (p : Program) (w : Word)

private theorem above (x : Nat) : x < 2^(x.log2+1) := by
  by_cases h : x=0
  · subst x;exact Nat.two_pow_pos _
  exact (Nat.log2_lt h).mp (Nat.lt_succ_self _)

def Covers (n K : Nat) (e : Bound) := e.atSize (n+1) < K

theorem covered : Covers w.size (2^(p.bits w)) p.peak := by
  unfold Covers bits Bound.atSize
  rw [Nat.pow_add,Nat.pow_mul]
  apply Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right (above _) (Nat.pow_pos (by omega)))
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_of_lt (above _)) _)

theorem split {n K : Nat} {a b : Bound} (h : Covers n K (a.join b)) :
    Covers n K a ∧ Covers n K b :=
  ⟨Nat.lt_of_le_of_lt (Bound.left (by omega) _ _) h,
   Nat.lt_of_le_of_lt (Bound.right (by omega) _ _) h⟩

theorem blocks :
    let ok := Covers w.size (2^(p.bits w))
    ok p.check.peak ∧ ok p.sign.peak ∧ ok p.update.peak ∧ ok p.cell.peak ∧ ok p.cut.peak := by
  have a := (split (p.covered w)).2
  obtain ⟨c,t⟩ := split a
  obtain ⟨s,t⟩ := split t
  obtain ⟨u,t⟩ := split t
  exact ⟨c,s,u,split t⟩

theorem execute {c : Bool} {α : Type} (e : Expr c α)
    (l : Covers w.size (2^(p.bits w)) e.peak) (s : Frame) (h : Window s)
    (v : s.w=w) : e.eval (Expr.clip (p.bits w)) s = e.run s :=
  (e.precise s h (by rw [v];exact l)).1

theorem sums_exact (d : Nat) (le : d≤span w) :
    p.sums (Expr.clip (p.bits w)) w d = p.sums id w d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    have a := cursor_room (p.sums id w d) (show d≤span w by omega)
    rw [sums,sums,ih (by omega)]
    rw [p.execute w p.sign (p.blocks w).2.1 _ a rfl,
      p.execute w p.update (p.blocks w).2.2.1 _ a rfl]
    rfl

theorem append_eq (q : Flat.Memory) (f g : Nat → Flat.Cell) (n : Nat)
    (h : ∀ i, i<n → f i=g i) : append q f n = append q g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [append,append,ih (fun i hi => h i (by omega)),h n (by omega)]

theorem table_exact (v : Array (Flat.Code (span w))) (j : Nat) (le : j≤m w) :
    p.table (Expr.clip (p.bits w)) w v j = p.table id w v j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [table,table,ih (by omega)]
    apply append_eq
    intro i hi
    have t := (dim w).1
    have a := frame_room w v (p.table id w v j)
      (show i≤span w by omega) (show j≤span w by omega)
    rw [p.execute w p.cell (p.blocks w).2.2.2.1 _ a rfl]
    rfl

theorem scan_eq {n : Nat} {f g : Nat → Bool} (h : ∀ i, i<n → f i=g i) :
    scan n f=scan n g := by
  apply Bool.eq_iff_iff.mpr
  rw [scan_true,scan_true]
  exact exists_congr fun i => and_congr_right fun hi => by rw [h i hi]

theorem finite_eq : p.finite w = p.run id w := by
  have a := frame_room w #[] #[] (Nat.zero_le _) (Nat.zero_le _)
  rw [finite,run,run,p.execute w p.check (p.blocks w).1 _ a rfl]
  unfold Expr.run
  split
  · rw [p.sums_exact w _ (Nat.le_refl _)]
    dsimp only
    rw [p.table_exact w _ _ (Nat.le_refl _)]
    apply scan_eq
    intro i hi
    have t := (dim w).1
    apply p.execute w p.cut (p.blocks w).2.2.2.2
    · exact frame_room w _ _ (by omega) (by omega)
    rfl
  rfl

theorem indices :
    capacity w < 2^(p.bits w) ∧ 2*span w+1 < 2^(p.bits w) ∧
    w.size+2 < 2^(p.bits w) ∧ 64 < 2^(p.bits w) := by
  have l := (split (p.covered w)).1
  change 64*(w.size+1)^2 < 2^(p.bits w) at l
  have a := capacity_bound w
  have h := span_le w
  have k : w.size+1 ≤ (w.size+1)^2 := by
    rw [Nat.pow_two];exact Nat.le_mul_of_pos_left _ (by omega)
  omega

#print axioms finite_eq
end Morgan.Chart.RAM.Program
