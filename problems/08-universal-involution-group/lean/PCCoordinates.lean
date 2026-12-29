import PCExtension

/-!
Construction of genuine coordinates from the local consistency tests.
Adjoin generators in descending order, keeping the universal property
as well as existence and uniqueness of the ordered normal form.
-/

namespace UniversalInvolutionGroup.PC

variable {n : Nat} {D : Data n} {i : Fin n} {A : Type} {G : GroupLaws A} {g : Fin n → A}

theorem Valid.restrict (h : Valid D i.val G g) : Valid D (i.val+1) G g :=
  ⟨fun j hj => h.sq j (by omega), fun k j hj => h.row k j (by omega)⟩

theorem valid_conjugate (v : Valid D i.val G g) {j : Fin n} (h : i < j) :
    G.conj (g j) (g i) = twist D G g i j := by
  rw [twist, ← v.row j i (Nat.le_refl _) h, GroupLaws.comm, ← G.assoc, G.mulInv, G.oneMul]
  rfl

theorem valid_of_conjugate
    (v : Valid D (i.val+1) G g) (hz : square G.mul (g i) = G.one)
    (tw : ∀ j, i < j → G.conj (g j) (g i) = twist D G g i j) :
    Valid D i.val G g := by
  constructor
  · intro j hj
    rcases Nat.eq_or_lt_of_le hj with he|lt
    · exact (Fin.ext he : i = j) ▸ hz
    · exact v.sq j lt
  · intro j k hk lt
    rcases Nat.eq_or_lt_of_le hk with he|hh
    · have hki : i = k := Fin.ext he
      subst k
      change G.mul (G.inv (g j)) (G.conj (g j) (g i)) = _
      rw [tw j lt, twist, ← G.assoc, G.invMul, G.oneMul]
    · exact v.row _ _ hh lt

def enlarge (T : Flip G) (g : Fin n → A) (i j : Fin n) : Bool × A :=
  if i = j then Flip.head G else T.includeTail.toFun (g j)

variable {T : Flip G}

@[simp] theorem enlarge_self : enlarge T g i i = Flip.head G := if_pos rfl

theorem enlarge_next {j : Fin n} (h : i < j) :
    enlarge T g i j = T.includeTail.toFun (g j) := if_neg (by omega)

theorem valid_enlarge (strict : Strict D) (v : Valid D (i.val+1) G g)
    (step : ∀ j, i < j → T.f.toFun (g j) = twist D G g i j) :
    Valid D i.val T.extension (enlarge T g i) := by
  have below (j : Fin n) (h : i < j) :
      T.includeTail.toFun (g j) = enlarge T g i j := (enlarge_next h).symm
  apply valid_of_conjugate
  · constructor
    · intro j h
      rw [← below j h]
      unfold square
      rw [← T.includeTail.mul, show G.mul (g j) (g j) = G.one from v.sq j h, T.includeTail.one]
    · intro k j h h'
      have ij : i < j := h
      rw [← below j ij, ← below k (Fin.lt_trans ij h'), ← T.includeTail.comm, v.row k j h h']
      exact T.includeTail.on_eval (fun u hu => below u (Fin.lt_trans (Fin.lt_trans ij h')
        (strict k j h' u hu)))
  · rw [enlarge_self]
    exact T.head_sq
  · intro j h
    rw [enlarge_self, ← below j h, T.conj_head, step j h]
    exact Hom.on_twist strict h _ (fun _ he => below _ he)

theorem normal_enlarge (T : Flip G) (g : Fin n → A) (i : Fin n) (c : Fin n → Bool) :
    normal T.extension (enlarge T g i) i.val c = (c i,normal G g (i.val+1) c) := by
  have aux : eval T.extension (enlarge T g i) (indices n (i.val+1) c) =
      T.includeTail.toFun (normal G g (i.val+1) c) :=
    (T.includeTail.on_eval (fun _ h => (enlarge_next (active h)).symm)).symm
  unfold normal indices at *
  rw [suffix_cons i, List.filter_cons]
  cases e : c i
  · simp only [Bool.false_eq_true, ↓reduceIte, aux]; rfl
  · simp only [↓reduceIte]
    change T.extension.mul (enlarge T g i i) (eval T.extension (enlarge T g i)
      ((List.finRange n).drop (i.val+1) |>.filter c)) = _
    rw [enlarge_self,aux,T.head_normal]

theorem enlarge_universal (strict : Strict D) (S : Segment D (i.val+1) A)
    (T : Flip S.G) (step : ∀ j, i < j → T.f.toFun (S.g j) = twist D S.G S.g i j)
    {B : Type} (K : GroupLaws B) (k : Fin n → B) (v : Valid D i.val K k) :
    ∃ f : Hom T.extension K, ∀ j : Fin n, i.val ≤ j.val →
      f.toFun (enlarge T S.g i j) = k j := by
  obtain ⟨h, hh⟩ := S.universal K k v.restrict
  have hz := v.sq i (Nat.le_refl _)
  have link (x : A) : h.toFun (T.f.toFun x) = K.conj (h.toFun x) (k i) := by
    apply S.determine (h.compose T.f) ((Hom.conjugate K (k i)).compose h)
    intro j hj
    change h.toFun (T.f.toFun (S.g j)) = K.conj (h.toFun (S.g j)) (k i)
    rw [hh j hj, step j hj, valid_conjugate v hj, Hom.on_twist strict hj h hh]
  refine ⟨T.extend h (k i) hz link, ?_⟩
  intro j hj
  rcases Nat.eq_or_lt_of_le hj with he|lt
  · have h : i = j := Fin.ext he
    subst j
    rw [enlarge_self, T.extend_head]
  · rw [enlarge_next (show i < j from lt), T.extend_tail, hh j lt]

def prepend (strict : Strict D) (S : Segment D (i.val+1) A)
    (T : Flip S.G) (step : ∀ j, i < j → T.f.toFun (S.g j) = twist D S.G S.g i j) :
    Segment D i.val (Bool × A) where
  G := T.extension
  g := enlarge T S.g i
  valid := valid_enlarge strict S.valid step
  spans := by
    rintro ⟨b,x⟩
    obtain ⟨c,rfl⟩ := S.spans x
    let d := fun j => if i = j then b else c j
    refine ⟨d, ?_⟩
    have h : normal S.G S.g (i.val+1) d = normal S.G S.g (i.val+1) c :=
      restrict_code _ (fun j hj => if_neg (by omega))
    rw [normal_enlarge,h]
    simp only [d, ↓reduceIte]
  unique := by
    intro c d h j hj
    rw [normal_enlarge,normal_enlarge] at h
    rcases Nat.eq_or_lt_of_le hj with he|lt
    · rw [← (Fin.ext he : i = j)]
      exact congrArg Prod.fst h
    · exact S.unique c d (congrArg Prod.snd h) j lt
  universal := enlarge_universal strict S T step

theorem segments (strict : Strict D) (stable : ∀ i, Stable D i) :
    ∀ s, s ≤ n → ∃ A : Type, Nonempty (Segment D s A) := by
  have make (m s : Nat) (h : n = s+m) : ∃ A : Type, Nonempty (Segment D s A) := by
    induction m generalizing s with
    | zero =>
      simp only [Nat.add_zero] at h
      subst s
      exact ⟨_,⟨terminal D⟩⟩
    | succ m ih =>
      let i : Fin n := ⟨s,by omega⟩
      obtain ⟨A,⟨S⟩⟩ := ih (i.val+1) (by dsimp [i]; omega)
      obtain ⟨f, hf, hf'⟩ := S.action strict (stable i)
      exact ⟨_,⟨prepend strict S (⟨f,hf'⟩ : Flip S.G) hf⟩⟩
  intro s hs
  exact make (n-s) s (by omega)

def bits (c : Fin n → Bool) : Fin (2^n) :=
  ⟨((List.finRange n).foldr (fun i z => if c i then 2^i.val ||| z else z) 0) % 2^n,
    Nat.mod_lt _ (Nat.two_pow_pos _)⟩

theorem bit_bits (c : Fin n → Bool) (i : Fin n) :
    (bits c).val.testBit i.val = c i := by
  have aux (l : List (Fin n)) :
      (l.foldr (fun j z => if c j then 2^j.val ||| z else z) 0).testBit i.val = true ↔
        i ∈ l ∧ c i = true := by
    induction l with
    | nil => simp
    | cons j l ih =>
      rw [List.foldr_cons]
      by_cases he : j = i
      · subst j
        cases ec : c i <;> simp [ec, Nat.testBit_or, Nat.testBit_two_pow,ih]
      · have ne : j.val ≠ i.val := fun e => he (Fin.ext e)
        cases ec : c j <;> simp [ec, Nat.testBit_or, Nat.testBit_two_pow,ne,Ne.symm he,ih]
  apply Bool.eq_iff_iff.mpr
  simp only [bits,Nat.testBit_mod_two_pow,decide_eq_true i.isLt,Bool.true_and,
    aux,all_indices,true_and]

theorem bits_test (x : Fin (2^n)) : bits (fun i : Fin n => x.val.testBit i.val) = x := by
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases h : j < n
  · exact bit_bits _ (⟨j,h⟩ : Fin n)
  · have z := Nat.pow_le_pow_right (by decide : 0 < 2) (show n ≤ j by omega)
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (Fin.isLt _) z),
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le x.isLt z)]

noncomputable def Segment.toCoordinates (S : Segment D 0 A) : Coordinates D A where
  G := S.G
  g := S.g
  sq i := S.valid.sq i (Nat.zero_le _)
  row i j := S.valid.row i j (Nat.zero_le _)
  encode x := bits (Classical.choose (S.spans x))
  decode_encode x := by
    have e : ∀ c : Fin n → Bool, word n (bits c).val = indices n 0 c := by
      intro c
      simp only [word,indices,List.drop_zero]
      exact List.filter_congr (fun i _ => bit_bits _ i)
    rw [repr,e]
    exact Classical.choose_spec (S.spans x)
  encode_decode x := by
    rw [← bits_test x]
    let c := fun j : Fin n => x.val.testBit j.val
    have e : word n (bits c).val = indices n 0 c := by
      simp only [word,indices,List.drop_zero]
      exact List.filter_congr (fun i _ => bit_bits _ i)
    have h : repr S.G S.g (bits c).val = normal S.G S.g 0 c := by
      rw [repr,e]; rfl
    apply congrArg bits
    apply funext
    intro j
    exact S.unique _ _ ((Classical.choose_spec (S.spans _)).trans h) j (Nat.zero_le _)

theorem coordinates_exist (strict : Strict D) (stable : ∀ i, Stable D i) :
    ∃ A : Type, Nonempty (Coordinates D A) := by
  obtain ⟨A,⟨S⟩⟩ := segments strict stable 0 (Nat.zero_le _)
  exact ⟨A,⟨S.toCoordinates⟩⟩

end UniversalInvolutionGroup.PC
