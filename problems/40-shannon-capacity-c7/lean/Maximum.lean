import Capacity

/-!
For each length the independence number is the attained maximum number
of mutually separated messages. This connects the existential lower cut
in Capacity.lean to the supremum over the independence numbers themselves.
-/
namespace C7

private def radix : (d : Nat) → (Fin d → Fin 7) → Nat
  | 0, _ => 0
  | d+1, w => (w 0).val + 7 * radix d (fun i => w i.succ)

private theorem radix_lt (d : Nat) (w : Fin d → Fin 7) :
    radix d w < 7^d := by
  induction d with
  | zero => simp [radix]
  | succ d ih =>
    rw [radix, Nat.pow_succ]
    have t := ih (fun i => w i.succ)
    have h := (w 0).isLt
    omega

private theorem radix_inj (d : Nat) (u v : Fin d → Fin 7)
    (h : radix d u = radix d v) : u = v := by
  induction d with
  | zero =>
    funext i
    exact Fin.elim0 i
  | succ d ih =>
    rw [radix, radix] at h
    have hu := (u 0).isLt
    have hv := (v 0).isLt
    have h0 : u 0 = v 0 := Fin.ext (by omega)
    have ht : (fun i : Fin d => u i.succ) = (fun i => v i.succ) :=
      ih _ _ (by omega)
    funext i
    exact Fin.cases h0 (fun j => congrFun ht j) i

private def remove (a x : Nat) : Nat := if x < a then x else x-1

private theorem pigeon (m n : Nat) (f : Fin m → Fin n)
    (inj : ∀ i j, f i = f j → i = j) : m ≤ n := by
  induction n generalizing m with
  | zero =>
    cases m with
    | zero => exact Nat.le_refl _
    | succ m => exact Fin.elim0 (f 0)
  | succ n ih =>
    cases m with
    | zero => exact Nat.zero_le _
    | succ m =>
      have avoid (i : Fin m) : (f i.succ).val ≠ (f 0).val := by
        intro e
        have h := congrArg Fin.val (inj _ _ (Fin.ext e))
        exact Nat.succ_ne_zero i.val h
      let g : Fin m → Fin n := fun i =>
        ⟨remove (f 0).val (f i.succ).val, by
          have ha := (f 0).isLt
          have hx := (f i.succ).isLt
          have he := avoid i
          unfold remove
          split <;> omega⟩
      apply Nat.succ_le_succ
      apply ih m g
      intro i j e
      have hi := avoid i
      have hj := avoid j
      have k := congrArg Fin.val e
      change remove (f 0).val (f i.succ).val = remove (f 0).val (f j.succ).val at k
      have h : f i.succ = f j.succ := by
        apply Fin.ext
        unfold remove at k
        split at k <;> split at k <;> omega
      have h' := congrArg Fin.val (inj _ _ h)
      exact Fin.ext (Nat.succ.inj h')

theorem code_size {m d : Nat} (h : Code m d) : m ≤ 7^d := by
  obtain ⟨f,hf⟩ := h
  apply pigeon m _ (fun i => ⟨radix d (f i),radix_lt d (f i)⟩)
  intro i j h
  have he := radix_inj d (f i) (f j) (congrArg Fin.val h)
  by_cases e : i = j
  · exact e
  · obtain ⟨k,hk⟩ := hf i j e
    rw [he] at hk
    dsimp only at hk
    omega

private theorem max_below (d n : Nat) :
    ∃ m, Code m d ∧ ∀ k ≤ n, Code k d → k ≤ m := by
  induction n with
  | zero =>
    refine ⟨0, ⟨fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩,?_⟩
    intro k h _
    exact h
  | succ n ih =>
    obtain ⟨m,hm,h⟩ := ih
    by_cases hc : Code (n+1) d
    · exact ⟨n+1,hc,fun _ e _ => e⟩
    · refine ⟨m,hm,?_⟩
      intro k hk hcode
      have ne : k ≠ n+1 := by
        intro eq
        exact hc (eq ▸ hcode)
      exact h k (by omega) hcode

/-- Independence number of the strong power, using the message definition. -/
noncomputable def alpha (d : Nat) : Nat := Classical.choose (max_below d (7^d))

theorem attained (d : Nat) : Code (alpha d) d :=
  (Classical.choose_spec (max_below d (7^d))).1

theorem le_alpha {m d : Nat} (h : Code m d) : m ≤ alpha d :=
  (Classical.choose_spec (max_below d (7^d))).2 m (code_size h) h

/-- Strict comparison of a nonnegative rational with the supremum of roots. -/
theorem lower_iff (a b : Nat) : BelowCapacity a b ↔
    0 < b ∧ ∃ d : Nat, 0 < d ∧ a^d < alpha d * b^d := by
  constructor
  · rintro ⟨hb,d,m,hd,hc,h⟩
    exact ⟨hb,d,hd,Nat.lt_of_lt_of_le h (Nat.mul_le_mul_right _ (le_alpha hc))⟩
  · rintro ⟨hb,d,hd,h⟩
    exact ⟨hb,d,alpha d,hd,attained d,h⟩

end C7
