import Direct.SectionSpliceSupport
import Direct.RepeatCutBatch

/-!
# Exact observations from universal words

Every input reaches a path that certifies its label. A substitution that
copies or fixes individual bits preserves the certificate bound, even if
several coordinates copy the same bit. Combining tests adds their bounds.
-/

open Finset UniformBarrier Direct.Repetition.Cut
namespace Direct.Section.Splice

variable {I H J : Type} {d e : ℕ} {f g : Event I}

/-- Every label has a certificate using at most `d` positions. -/
def Certified (f : Event I) (d : ℕ) : Prop :=
  ∀ x, ∃ S : Finset I, S.card ≤ d ∧ ∀ y, Agrees S y x → f y = f x

/-- Every pattern on at most `d` positions occurs in the sample. -/
def Universal (W : J → Input I) (d : ℕ) : Prop :=
  ∀ S : Finset I, S.card ≤ d → ∀ x, ∃ j, Agrees S (W j) x

theorem Certified.weaken (h : Certified f d) (le : d ≤ e) : Certified f e := by
  intro x
  obtain ⟨S, size, cert⟩ := h x
  exact ⟨S, size.trans le, cert⟩

theorem Universal.hit {W : J → Input I} (h : Universal W d) (c : Certified f d) :
    (∃ j, f (W j) = true) ↔ ∃ x, f x = true := by
  refine ⟨fun ⟨j, yes⟩ => ⟨W j, yes⟩, ?_⟩
  rintro ⟨x, hx⟩
  obtain ⟨S, size, cert⟩ := c x
  obtain ⟨j, hj⟩ := h S size x
  exact ⟨j, (cert _ hj).trans hx⟩

/-- A fixed input coordinate controls each output coordinate. The map may
also set a constant, as then either value of that input is sufficient. -/
def Copies (r : Input H → Input I) : Prop :=
  ∃ p : I → H, ∀ i x y, x (p i) = y (p i) → r x i = r y i

theorem Certified.copy [DecidableEq H] {r : Input H → Input I} (h : Certified f d)
    (copy : Copies r) : Certified (fun x => f (r x)) d := by
  obtain ⟨p, rule⟩ := copy
  intro x
  obtain ⟨S, size, cert⟩ := h (r x)
  refine ⟨S.image p, card_image_le.trans size, fun y agree => cert _ ?_⟩
  exact fun i hi => rule i _ _ (agree _ (mem_image_of_mem p hi))

variable [DecidableEq I]

theorem Certified.combine (h : Certified f d) (k : Certified g e) (op : Bool → Bool → Bool) :
    Certified (fun x => op (f x) (g x)) (d + e) := by
  intro x
  obtain ⟨S, hs, cs⟩ := h x
  obtain ⟨T, ht, ct⟩ := k x
  refine ⟨S ∪ T, (card_union_le _ _).trans (Nat.add_le_add hs ht), ?_⟩
  intro y eq
  exact congrArg₂ op (cs y (fun i hi => eq i (mem_union_left _ hi)))
    (ct y (fun i hi => eq i (mem_union_right _ hi)))

theorem cert_run (t : DT I) : Certified t.run (depth t) := by
  induction t with
  | leaf b => exact fun _ => ⟨∅, le_rfl, fun _ _ => rfl⟩
  | ask i l r left right =>
    intro x
    let t := if x i then r else l
    have c : Certified t.run (max (depth l) (depth r)) := by
      unfold t
      split
      · exact right.weaken (le_max_right _ _)
      · exact left.weaken (le_max_left _ _)
    obtain ⟨S, size, step⟩ := c x
    refine ⟨insert i S, (card_insert_le _ _).trans (Nat.add_le_add_right size 1), ?_⟩
    intro y eq
    have here := eq i (mem_insert_self i S)
    have rest := step y (fun j hj => eq j (mem_insert_of_mem hj))
    cases hx : x i <;> simpa [t, Tree.run, here, hx] using rest

theorem Certified.pin (h : Certified f d) (i : I) (b : Bool) :
    Certified (fun x => f (Splice.pin i b x)) d := by
  apply h.copy
  exact ⟨id, fun j x y eq => by simp [Splice.pin, show x j = y j from eq]⟩

theorem Certified.splice (h : Certified f d) (U : Finset I) (w : Input I) :
    Certified (fun x => f (Splice.splice U w x)) d := by
  apply h.copy
  exact ⟨id, fun j x y eq => by simp [Splice.splice, show x j = y j from eq]⟩

theorem Certified.edge (h : Certified f d) (i : I) :
    Certified (Splice.edge f i) (d + d) :=
  (h.pin i false).combine (h.pin i true) Bool.xor

theorem Copies.splice {r s : Input H → Input I} (hr : Copies r) (hs : Copies s)
    (C : Finset I) : Copies (fun x => Splice.splice C (r x) (s x)) := by
  obtain ⟨p, hp⟩ := hr
  obtain ⟨q, hq⟩ := hs
  refine ⟨fun i => if i ∈ C then p i else q i, ?_⟩
  intro i x y eq
  by_cases hi : i ∈ C
  · simp only [Splice.splice, if_pos hi] at eq ⊢
    exact hp i x y eq
  · simp only [Splice.splice, if_neg hi] at eq ⊢
    exact hq i x y eq

end Direct.Section.Splice
