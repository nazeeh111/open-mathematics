import ChainProgram
import ChainDerivation

/-!
# Soundness of the executable verifier

Each successful table lookup reuses a finite derivation with the recorded
dimensions, depth and capacity. A bad index never creates a zero-cost child.
The last theorem gives a real packing on the original, unrounded pallet.
-/
namespace PalletLoading.ChainRuns
open ChainOrder

variable {a b W H f d R T n : ℕ} {table : List Entry} {rs : List Run}
variable {e : Entry} {r : Run} {u : Sides} {v : Node} {program : List Node}

def Good (a b : ℕ) (table : List Entry) : Prop :=
  ∀ e ∈ table, Certified a b e.w e.h e.count e.depth

theorem Good.flip (t : Good a b table) : Good b a table :=
  fun x hx => (t x hx).flip

theorem child_sound {x y : ℕ} (t : Good a b table)
    (ok : childOK W H x y table r = true) :
    Certified a b x y (childValue table Entry.count r) (childValue table Entry.depth r) := by
  cases hi : r.child with
  | none =>
    simp only [childValue, hi]
    exact .empty
  | some i =>
    cases hj : table[i]? with
    | none => simp [childOK, hi, hj] at ok
    | some e =>
      simp only [childOK, hi, hj, decide_eq_true_eq] at ok
      obtain ⟨rfl,rfl,_⟩ := ok
      simp only [childValue, hi, hj, Option.map_some, Option.getD_some]
      exact t e (List.mem_of_getElem? hj)

private theorem run_sound (t : Good a b table) (ok : runOK a b W H f d table r = true) :
    0 < r.copies ∧ Sign a b f d r.move ∧
    childValue table Entry.count r * (a*b) ≤ fee a b f d r.move ∧
    Certified a b (width a b f r.move) (height a b d r.move)
      (childValue table Entry.count r) (childValue table Entry.depth r) := by
  simp only [runOK, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨pos, _, _, _, sign, bound⟩, ch⟩ := ok
  exact ⟨pos, sign, bound, child_sound t ch⟩

/-- Nonnegative local losses let us undo natural subtraction exactly. -/
theorem total_loss (full c : Run → ℕ) (unit : ℕ) (fit : ∀ r ∈ rs, c r * unit ≤ full r) :
    total rs (fun r => full r - c r * unit) + total rs c * unit = total rs full := by
  induction rs with
  | nil => simp [total]
  | cons r rs ih =>
    have x := Nat.sub_add_cancel (fit r (by simp))
    have one := congrArg (fun v => r.copies * v) x
    simp only [Nat.mul_add, ← Nat.mul_assoc] at one
    have rest := ih (fun s hs => fit s (by simp [hs]))
    simp only [total, List.map_cons, List.sum_cons, Nat.add_mul] at rest ⊢
    omega

theorem inspect_sound (t : Good a b table)
    (h : inspect a b W H f d R T table rs = some e) :
    Certified a b e.w e.h e.count e.depth := by
  simp only [inspect] at h
  split at h
  · rename_i ok
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at ok
    obtain ⟨⟨⟨⟨ha,hb,_,_,hw,hh⟩,runs⟩,budgets⟩,small,res⟩ := ok
    subst W H
    injection h with eq
    subst e
    have checked := fun r hr => run_sound t (runs r hr)
    refine certify_runs ha hb (fun r hr => (checked r hr).1)
      (fun r hr => (checked r hr).2.1) budgets
      (childValue table Entry.count) (childValue table Entry.depth)
      (fun r hr => (checked r hr).2.2.2) ?_
    have all := total_loss (fun r => fee a b f d r.move) (childValue table Entry.count)
      (a*b) (fun r hr => (checked r hr).2.2.1)
    have quotient := Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero res)
    dsimp only [loss] at quotient small ⊢
    rw [quotient, ← all, ← Nat.add_assoc, Nat.sub_add_cancel small]
  · contradiction

theorem evaluate_sound (t : Good u.a u.b table) (h : evaluate u table v = some e) :
    Certified u.a u.b e.w e.h e.count e.depth :=
  inspect_sound t h

theorem replay_sound (t : Good u.a u.b table) (h : replay W H u table program = some e) :
    Certified u.a u.b e.w e.h e.count e.depth := by
  induction program generalizing table with
  | nil => exact t e (List.mem_of_getLast? h)
  | cons v vs ih =>
    rw [replay] at h
    split at h
    · cases hcur : evaluate (if v.swap then u.flip else u) table v with
      | none => simp [hcur] at h
      | some current =>
        have ready : Certified u.a u.b current.w current.h current.count current.depth := by
          cases hv : v.swap with
          | false =>
            simp only [hv, Bool.false_eq_true, ↓reduceIte] at hcur
            exact evaluate_sound t hcur
          | true =>
            simp only [hv, ↓reduceIte] at hcur
            exact (evaluate_sound (u := u.flip) t.flip hcur).flip
        refine ih (table := table ++ [current]) ?_ ?_
        · intro y hy
          rcases List.mem_append.mp hy with old|new
          · exact t y old
          · rwa [List.mem_singleton.mp new]
        · simpa only [hcur] using h
    · contradiction

/-- Every successful read gives a genuine derivation in the input tile order. -/
theorem read_sound (h : read W H a b program = some e) :
    Certified a b e.w e.h e.count e.depth := by
  unfold read at h
  have result := replay_sound (fun x hx => by contradiction) h
  change Certified (min a b) (max a b) e.w e.h e.count e.depth at result
  rcases le_total a b with ab|ba
  · rwa [min_eq_left ab, max_eq_right ab] at result
  · rw [min_eq_right ba, max_eq_left ba] at result
    exact result.flip

theorem accept_sound {limit : Option ℕ} (h : accept W H a b n program limit = true) :
    ∃ c k, n ≤ c ∧ Certified a b W H c k ∧ (∀ j, limit = some j → k ≤ j) := by
  cases he : read W H a b program with
  | none => simp [accept, he] at h
  | some e =>
    simp only [accept, he, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨rfl, rfl, enough⟩, depth⟩ := h
    refine ⟨e.count, e.depth, enough, read_sound he, ?_⟩
    intro j hj
    subst limit
    exact of_decide_eq_true depth

/-- A bounded-depth acceptance certifies the existence of a normalized
chain tree within the limit, together with its full capacity. -/
theorem verify_depth {A B u₀ v₀ j : ℕ}
    (ok : verify A B u₀ v₀ n program (some j) = true) :
    let g := u₀.gcd v₀
    ∃ c k, n ≤ c ∧ k ≤ j ∧ Certified (u₀/g) (v₀/g) (A/g) (B/g) c k := by
  simp only [verify, Bool.and_eq_true] at ok
  obtain ⟨c,k,enough,t,depth⟩ := accept_sound ok.2
  exact ⟨c,k,enough,depth j rfl,t⟩

/-- End-to-end soundness for the five input integers, with or without a depth
limit. Positivity of all inputs is checked by the verifier. -/
theorem verify_sound {A B u₀ v₀ : ℕ} {limit : Option ℕ}
    (ok : verify A B u₀ v₀ n program limit = true) : RealPacks A B u₀ v₀ n := by
  simp only [verify, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨_, _, hu, hv, _⟩, accepted⟩ := ok
  obtain ⟨c,k,enough,t,_⟩ := accept_sound accepted
  have hg := Nat.gcd_pos_of_pos_left v₀ hu
  have ha := Nat.div_pos (Nat.le_of_dvd hu (Nat.gcd_dvd_left u₀ v₀)) hg
  have hb := Nat.div_pos (Nat.le_of_dvd hv (Nat.gcd_dvd_right u₀ v₀)) hg
  exact (normalize_gcd hu).mpr (t.pack ha hb enough)

#print axioms total_loss
#print axioms inspect_sound
#print axioms evaluate_sound
#print axioms replay_sound
#print axioms read_sound
#print axioms accept_sound
#print axioms verify_depth
#print axioms verify_sound

end PalletLoading.ChainRuns
