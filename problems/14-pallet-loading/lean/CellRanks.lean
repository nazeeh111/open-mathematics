import CellLine

/-!
The starting-residue test for a partition shorter than one period.
The hypotheses on i and j specify the two least nonnegative ranks
computed from the end positions and a modular inverse.
-/
namespace PalletLoading.Cells

def number (t : Bool) : List Piece → ℕ
  | [] => 0
  | e::s => if e.kind = t then number t s + 1 else number t s

def Occurs (a b x : ℕ) (t : Bool) (s : List Piece) : Prop :=
  ∃ e ∈ s, e.kind = t ∧ e.matches a b x

variable {a b x p q i j m w : ℕ} {t : Bool} {s : List Piece}

theorem width_flip (a b : ℕ) {t r : Bool} (ne : r ≠ t) :
    width a b r = other a b t := by
  cases r <;> cases t <;> simp_all [width,other]

theorem Line.span (h : Line a b p q s) (t : Bool) :
    ∃ k, q = p + width a b t * number t s + other a b t * k := by
  induction h with
  | nil => exact ⟨0,by simp [number]⟩
  | cons e tail ih =>
    obtain ⟨k,hk⟩ := ih
    by_cases he : e.kind = t
    · rw [he] at hk
      exact ⟨k,by rw [number,if_pos he,Nat.mul_succ]; omega⟩
    · rw [width_flip a b he] at hk
      exact ⟨k+1,by rw [number,if_neg he,Nat.mul_succ]; omega⟩

theorem Line.starts (h : Line a b p q s) (t : Bool) (x : ℕ) :
    Occurs a b x t s ↔
      ∃ k < number t s, (p + width a b t*k) % other a b t = x % other a b t := by
  induction h with
  | nil => simp [Occurs,number]
  | cons e tail ih =>
    rename_i q' rest
    have split : Occurs a b x t (e::rest) ↔
        (e.kind = t ∧ e.matches a b x) ∨ Occurs a b x t rest := by
      constructor
      · rintro ⟨f,hf,he,hm⟩
        rcases List.mem_cons.mp hf with rfl|g
        · exact .inl ⟨he,hm⟩
        · exact .inr ⟨_,g,he,hm⟩
      · rintro (⟨k,d⟩|⟨f,g,k,d⟩)
        · exact ⟨e,List.mem_cons_self,k,d⟩
        · exact ⟨f,List.mem_cons_of_mem _ g,k,d⟩
    rw [split,ih,number]
    by_cases he : e.kind = t
    · simp only [Piece.matches,he,if_true,true_and]
      constructor
      · rintro (front|⟨k,hk,eq⟩)
        · exact ⟨0,by omega,by simpa using front⟩
        · refine ⟨k+1,by omega,?_⟩
          rw [Nat.mul_succ, Nat.add_comm (width a b t * k), ← Nat.add_assoc]
          exact eq
      · rintro ⟨k,hk,eq⟩
        cases k with
        | zero => exact .inl (by simpa using eq)
        | succ k =>
          rw [Nat.mul_succ,Nat.add_comm (width a b t * k),←Nat.add_assoc] at eq
          exact .inr ⟨k,by omega,eq⟩
    · simp only [he,false_and,false_or,if_false,width_flip a b he]
      have add (k : ℕ) :
          (e.start + other a b t + width a b t * k) % other a b t =
          (e.start + width a b t*k) % other a b t := by
        rw [Nat.add_right_comm,Nat.add_mod_right]
      simp only [add]

theorem rank_wrap {n : ℕ} (_hi : i < m) (hj : j < m) (hn : n < m)
    (congruent : i+j+1 ≡ n [MOD m]) : i < n ↔ i+j+1 < m := by
  constructor
  · intro h
    by_contra notSmall
    have le : n ≤ i+j+1 := by omega
    have divides := (Nat.modEq_iff_dvd' le).mp congruent.symm
    have pos : 0 < i+j+1-n := by omega
    have := Nat.le_of_dvd pos divides
    omega
  · intro h
    have := congruent.eq_of_lt_of_lt h hn
    omega

/-- The left and right ranks add to the actual count minus one
precisely when a matching interval exists. -/
theorem Line.rank_test (h : Line a b p q s) (bound : q < a*b) (cop : a.Coprime b)
    (hi : i < other a b t) (hj : j < other a b t)
    (left : (p + width a b t*i) % other a b t = x % other a b t)
    (right : (x + width a b t*(j+1)) % other a b t = q % other a b t) :
    Occurs a b x t s ↔ i+j+1 < other a b t := by
  let m := other a b t
  let w := width a b t
  have cp : m.Coprime w := by
    cases t
    · exact cop
    · exact cop.symm
  have small : q < w*m := by
    cases t
    · simpa [m,w,width,other,Nat.mul_comm] using bound
    · exact bound
  obtain ⟨k,hk⟩ := h.span t
  change q = p + w * number t s + m * k at hk
  have hn : number t s < m :=
    Nat.lt_of_mul_lt_mul_left (show w*number t s < w*m by omega)
  have l : p + w*i ≡ x [MOD m] := left
  have r : x + w*(j+1) ≡ q [MOD m] := right
  have qmod : q ≡ p + w*number t s [MOD m] := by
    rw [hk]
    exact ((Nat.modEq_iff_dvd' (show p + w*number t s ≤ p + w*number t s + m*k by omega)).mpr
      ⟨k,by omega⟩).symm
  have both : p + w*(i+j+1) ≡ p + w*number t s [MOD m] := by
    rw [Nat.add_assoc i j 1,Nat.mul_add,←Nat.add_assoc]
    exact ((l.add_right _).trans r).trans qmod
  have first : p ≡ p [MOD m] := Nat.ModEq.refl _
  have wrap := Nat.ModEq.cancel_left_of_coprime cp (first.add_left_cancel both)
  rw [h.starts, ← rank_wrap hi hj hn wrap]
  constructor
  · rintro ⟨v,hv,ev⟩
    have lv : p + w*v ≡ x [MOD m] := ev
    have same := Nat.ModEq.cancel_left_of_coprime cp (first.add_left_cancel (l.trans lv.symm))
    exact (same.eq_of_lt_of_lt hi (hv.trans hn)).symm ▸ hv
  · intro lt
    exact ⟨i,lt,left⟩

end PalletLoading.Cells
