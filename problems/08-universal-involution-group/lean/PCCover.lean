import PCSpec
import FiniteCollection

/-!
From triangular interchange rules to an order upper bound. The list of
ordered products need not be free of repetitions for this direction.
-/

namespace UniversalInvolutionGroup.PC

theorem in_suffix {n : Nat} {i : Fin n} {s : Nat} :
    i ∈ (List.finRange n).drop s ↔ s ≤ i.val := by
  rw [List.mem_iff_getElem]
  constructor
  · rintro ⟨j,hj,e⟩
    rw [List.getElem_drop, List.getElem_finRange] at e
    have e' : s+j = i.val := congrArg Fin.val e
    omega
  · intro h
    refine ⟨i.val-s, by rw [List.length_drop, List.length_finRange]; omega, ?_⟩
    rw [List.getElem_drop, List.getElem_finRange]
    exact Fin.ext (Nat.add_sub_of_le h)

theorem suffix_cons {n : Nat} (i : Fin n) :
    (List.finRange n).drop i.val = i :: (List.finRange n).drop (i.val+1) := by
  rw [List.drop_eq_getElem_cons (show i.val < (List.finRange n).length by
    rw [List.length_finRange]; exact i.isLt), List.getElem_finRange]
  rfl

theorem all_indices {n : Nat} (i : Fin n) : i ∈ List.finRange n := by
  simpa only [List.drop_zero] using (in_suffix (i:=i) (s:=0)).mpr (Nat.zero_le _)

variable (G : GroupLaws A)
local infixr:70 " * " => G.mul

theorem forms_length (l : List A) : (G.forms l).length = 2^l.length := by
  induction l with
  | nil => rfl
  | cons s l ih =>
    rw [GroupLaws.forms, List.length_append, List.length_map, ih, List.length_cons,
      Nat.pow_succ, Nat.mul_two]

theorem ordered_products {s : A} {S : List A} (hs : square G.mul s = G.one)
    (normal : ∀ t ∈ S, G.Positive S (G.comm t s))
    {x : A} (hx : G.Positive (s::S) x) :
    G.Positive S x ∨ ∃ y, G.Positive S y ∧ x = s*y := by
  have stable {u : A} (h : G.Positive S u) : G.Positive S (G.conj u s) :=
    G.positive_conj (S := [s])
      (fun t ht w hw => by rw [List.mem_singleton.mp hw]; exact normal _ ht) h
      List.mem_cons_self
  induction hx with
  | one => exact Or.inl .one
  | @snoc y z _ hz ih =>
    rcases List.mem_cons.mp hz with he | h
    · subst z
      rcases ih with hh | ⟨u,hu,rfl⟩
      · refine Or.inr ⟨_,stable hh, ?_⟩
        unfold GroupLaws.conj
        rw [← G.assoc s, G.mulInv, G.oneMul]
      · have e : (s*u)*s = G.conj u s := by
          unfold GroupLaws.conj
          rw [G.inverse_unique (x := s) (y := s) hs, G.assoc]
        exact Or.inl (e.symm ▸ stable hu)
    · rcases ih with hh | ⟨u,hu,rfl⟩
      · exact Or.inl (.snoc hh h)
      · exact Or.inr ⟨_, .snoc hu h, G.assoc _ _ _⟩

theorem positive_eval {n : Nat} (g : Fin n → A) (s : Nat) (l : List (Fin n))
    (h : ∀ i ∈ l, s ≤ i.val) :
    G.Positive (((List.finRange n).drop s).map g) (eval G g l) := by
  induction l with
  | nil => exact .one
  | cons i l ih =>
    refine G.positive_mul (G.positive_mem ?_) (ih (fun j hj => h _ (List.mem_cons_of_mem _ hj)))
    exact List.mem_map.mpr ⟨i, in_suffix.mpr (h _ List.mem_cons_self), rfl⟩

theorem cover_suffix {n : Nat} (g : Fin n → A) (sq : ∀ i, square G.mul (g i) = G.one)
    (tri : ∀ i j : Fin n, j < i → ∃ l : List (Fin n), (∀ k ∈ l, i.val < k.val) ∧ G.comm (g i) (g j) = eval G g l)
    (s : Nat) {x : A} (hx : G.Positive (((List.finRange n).drop s).map g) x) :
    x ∈ G.forms (((List.finRange n).drop s).map g) := by
  have aux (m s : Nat) (le : n ≤ s+m) {x : A}
      (hx : G.Positive (((List.finRange n).drop s).map g) x) :
      x ∈ G.forms (((List.finRange n).drop s).map g) := by
    induction m generalizing s x with
    | zero =>
      have hn : (List.finRange n).drop s = [] :=
        List.drop_eq_nil_of_le (by rw [List.length_finRange]; omega)
      rw [hn, List.map_nil] at hx ⊢
      induction hx with
      | one => exact G.forms_one _
      | snoc _ h _ => simp at h
    | succ m ih =>
      by_cases active : s < n
      · let i : Fin n := ⟨s,active⟩
        have split : (List.finRange n).drop s = i :: (List.finRange n).drop (s+1) :=
          suffix_cons i
        rw [split, List.map_cons] at hx ⊢
        have normal (t : A) (ht : t ∈ ((List.finRange n).drop (s+1)).map g) :
            G.Positive (((List.finRange n).drop (s+1)).map g) (G.comm t (g i)) := by
          obtain ⟨j, hj, rfl⟩ := List.mem_map.mp ht
          have he : s+1 ≤ j.val := in_suffix.mp hj
          obtain ⟨l,hl,eq⟩ := tri j i he
          rw [eq]
          exact positive_eval G g _ l (fun k h => Nat.le_trans he (Nat.le_of_lt (hl k h)))
        rcases ordered_products G (sq i) normal hx with h | ⟨v,hv,rfl⟩
        · exact List.mem_append_left _ (ih (s+1) (by omega) h)
        · exact List.mem_append_right _ (List.mem_map.mpr ⟨v,ih (s+1) (by omega) hv,rfl⟩)
      · exact ih s (by omega) hx
  exact aux n s (by omega) hx

def Strict {n : Nat} (D : Data n) : Prop :=
  ∀ i j : Fin n, j < i → ∀ k ∈ word n (D.tail i j), i.val < k.val

theorem upper_bound {n : Nat} (D : Data n) (strict : Strict D)
    (g : Fin n → A) (sq : ∀ i, square G.mul (g i) = G.one)
    (rows : ∀ i j, j < i → G.comm (g i) (g j) = repr G g (D.tail i j))
    (generates : ∀ x, G.Positive ((List.finRange n).map g) x) :
    ∃ l : List A, l.length = 2^n ∧ ∀ x, x ∈ l := by
  refine ⟨G.forms ((List.finRange n).map g), ?_, ?_⟩
  · rw [forms_length, List.length_map, List.length_finRange]
  · intro x
    have h := cover_suffix G g sq
      (fun i j h => ⟨_, strict i j h, rows i j h⟩) 0 (x:=x)
    simpa only [List.drop_zero] using h (by rw [List.drop_zero]; exact generates _)

end UniversalInvolutionGroup.PC
