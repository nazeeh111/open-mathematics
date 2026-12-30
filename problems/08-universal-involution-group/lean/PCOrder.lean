import PCCover

/-!
The cardinality comparison uses an actual list without duplicate entries.
Given a spanning triangular presentation upstairs and an admissible
coordinate model downstairs, the two bounds force equality.
-/

namespace UniversalInvolutionGroup.PC

theorem finRange_nodup (n : Nat) : (List.finRange n).Nodup := by
  have aux (m s : Nat) (le : n ≤ s+m) : ((List.finRange n).drop s).Nodup := by
    induction m generalizing s with
    | zero =>
      rw [List.drop_eq_nil_of_le (by rw [List.length_finRange]; omega)]
      exact List.nodup_nil
    | succ m ih =>
      by_cases active : s < n
      · let i : Fin n := ⟨s,active⟩
        have split : (List.finRange n).drop s = i :: (List.finRange n).drop (s+1) :=
          suffix_cons i
        rw [split, List.nodup_cons, in_suffix]
        exact ⟨show ¬ s+1 ≤ s by omega, ih (s+1) (by omega)⟩
      · exact ih s (by omega)
  simpa using aux n 0 (by omega)

theorem perm_of_cover [DecidableEq A] {xs ys : List A} (nodup : xs.Nodup)
    (cover : ∀ x ∈ xs, x ∈ ys) (size : xs.length = ys.length) : xs.Perm ys := by
  induction xs generalizing ys with
  | nil =>
    rw [List.length_nil] at size
    rw [List.eq_nil_of_length_eq_zero size.symm]
  | cons x xs ih =>
    obtain ⟨hx,hn⟩ := List.nodup_cons.mp nodup
    have h : x ∈ ys := cover x List.mem_cons_self
    have c (y : A) (hy : y ∈ xs) : y ∈ ys.erase x := by
      have ne : y ≠ x := fun e => hx (e ▸ hy)
      exact (List.mem_erase_of_ne ne).mpr (cover _ (List.mem_cons_of_mem _ hy))
    have len : xs.length = (ys.erase x).length := by
      rw [List.length_erase_of_mem h, ← size, List.length_cons, Nat.add_sub_cancel]
    exact (List.Perm.cons x (ih hn c len)).trans (List.perm_cons_erase h).symm

theorem nodup_of_map {f : A → B} {l : List A} (h : (l.map f).Nodup) : l.Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a l ih =>
    rw [List.map_cons, List.nodup_cons] at h
    exact List.nodup_cons.mpr ⟨fun ha => h.1 (List.mem_map.mpr ⟨a,ha,rfl⟩), ih h.2⟩

def HasOrder (n : Nat) : Prop := ∃ l : List G4, l.length = n ∧ l.Nodup ∧ ∀ x, x ∈ l

theorem equality_of_bounds {n : Nat} (upper : ∃ l : List G4, l.length = n ∧ ∀ x, x ∈ l)
    (f : G4 → Fin n) (onto : ∀ i, ∃ x, f x = i) : HasOrder n := by
  obtain ⟨l,hl,cover⟩ := upper
  have sub (i : Fin n) (_ : i ∈ List.finRange n) : i ∈ l.map f := by
    obtain ⟨x,hx⟩ := onto i
    exact List.mem_map.mpr ⟨x,cover x,hx⟩
  have size : (List.finRange n).length = (l.map f).length := by
    rw [List.length_finRange, List.length_map, hl]
  have perm := perm_of_cover (finRange_nodup n) sub size
  exact ⟨l,hl,nodup_of_map (perm.nodup (finRange_nodup n)),cover⟩

def Defines (D : Data n) (s : Fin 4 → Fin n) : Prop :=
  ∀ k, (∃ i, s i = k) ∨
    ∃ i j : Fin n, j < i ∧ i < k ∧ word n (D.tail i j) = [k]

def statement (x y : Term 4) : Term 4 :=
  .mul (.inv x) (.mul (.inv y) (.mul x y))

variable {D : Data n} {A : Type} (C : Coordinates D A)

def model (laws : Admissible D) (s : Fin 4 → Fin n) : Model 4 A where
  one := C.G.one
  mul := C.G.mul
  inv := C.G.inv
  gen i := C.g (s i)
  assoc := C.G.assoc
  oneMul := C.G.oneMul
  mulOne := C.G.mulOne
  invMul := C.G.invMul
  mulInv := C.G.mulInv
  genSq i := C.sq (s i)
  pair := laws C

theorem generated (laws : Admissible D) {s : Fin 4 → Fin n} (basis : Defines D s) :
    ∀ x, ∃ u, UniversalInvolutionGroup.eval (model C laws s) u = x := by
  let M := model C laws s
  have mark (m : Nat) (k : Fin n) (le : k.val < m) :
      ∃ u, UniversalInvolutionGroup.eval M u = C.g k := by
    induction m generalizing k with
    | zero => omega
    | succ m ih =>
      rcases basis k with ⟨i, rfl⟩ | ⟨i,j,hji,hik,eq⟩
      · exact ⟨.gen i, rfl⟩
      · have h₁ : i.val < k.val := hik
        have h₂ : j.val < i.val := hji
        obtain ⟨p,hp⟩ := ih i (by omega)
        obtain ⟨q,hq⟩ := ih j (by omega)
        refine ⟨statement p q, ?_⟩
        change C.G.comm (UniversalInvolutionGroup.eval M p) (UniversalInvolutionGroup.eval M q) = _
        rw [hp,hq,C.row i j hji,repr,eq]
        exact C.G.mulOne _
  have spells (l : List (Fin n)) :
      ∃ u, UniversalInvolutionGroup.eval M u = eval C.G C.g l := by
    induction l with
    | nil => exact ⟨.one,rfl⟩
    | cons i l ih =>
      obtain ⟨u,hu⟩ := mark n i i.isLt
      obtain ⟨v,hv⟩ := ih
      refine ⟨.mul u v, ?_⟩
      change C.G.mul (UniversalInvolutionGroup.eval M u) (UniversalInvolutionGroup.eval M v) =
        C.G.mul (C.g i) (eval C.G C.g l)
      rw [hu,hv]
  intro x
  obtain ⟨u,h⟩ := spells (word n (C.encode x).val)
  exact ⟨u, h.trans (C.decode_encode x)⟩

include C in
theorem exact_order (laws : Admissible D) {s : Fin 4 → Fin n} (basis : Defines D s)
    (upper : ∃ l : List G4, l.length = 2^n ∧ ∀ x, x ∈ l) : HasOrder (2^n) := by
  let M := model C laws s
  apply equality_of_bounds upper (fun x => C.encode (lift M x))
  intro i
  obtain ⟨x,hx⟩ := lift_surjective M (generated C laws basis) (repr C.G C.g i.val)
  exact ⟨x,(congrArg C.encode hx).trans (C.encode_decode i)⟩

end UniversalInvolutionGroup.PC
