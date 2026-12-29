import MarkedBlocks
import CentralGeneration
import FiniteCollection

namespace UniversalInvolutionGroup.ColourDescent

abbrev Three := Universal 3
abbrev F := (canonical 3).groupLaws

/-- Three-coordinate parity on the universal group and a finite upper
    central bound. SmallComplement supplies both by direct identities. -/
structure ThreeBasis where
  p : Three → Nat
  p_one : p one = 0
  p_gen : ∀ i : Comark, p (gen i) = 2 ^ i.val
  p_mul : ∀ x y, p (mul x y) = p x ^^^ p y
  p_inv : ∀ x, p (inv x) = p x
  bound : ∀ x, F.UpperTerm 4 x

namespace ThreeBasis

variable (B : ThreeBasis)

def letters : List Three := ([0,1,2] : List Comark).map gen

theorem letters_sq (x : Three) (h : x ∈ letters) : square F.mul x = F.one := by
  obtain ⟨j, _, rfl⟩ := List.mem_map.mp h
  exact (canonical 3).genSq j

theorem positive_letters (x : Three) : F.Positive letters x := by
  refine induction_on_marks (F.Positive letters) .one ?_ x
  intro u i h
  exact .snoc h (List.mem_map.mpr ⟨i, (by decide : ∀ k : Comark, k ∈ [0,1,2]) i, rfl⟩)

theorem p_comm (x y : Three) : B.p (F.comm x y) = 0 := by
  change B.p (mul (inv x) (mul (inv y) (mul x y))) = 0
  rw [B.p_mul, B.p_mul, B.p_mul, B.p_inv, B.p_inv, Nat.xor_comm (B.p x) (B.p y),
    ← Nat.xor_assoc (B.p y), Nat.xor_self, Nat.zero_xor, Nat.xor_self]

theorem zero_form {x : Three} (hx : x ∈ F.forms letters) (px : B.p x = 0) :
    x = one := by
  have equality : F.forms letters = [
      one, gen 2, gen 1, mul (gen 1) (gen 2),
      gen 0, mul (gen 0) (gen 2), mul (gen 0) (gen 1),
      mul (gen 0) (mul (gen 1) (gen 2))] := by
    simp only [GroupLaws.forms, letters, List.map_cons, List.map_nil, List.cons_append,
      List.nil_append, F.mulOne]
    rfl
  rw [equality] at hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rfl
  all_goals
    simp only [B.p_mul, B.p_gen] at px
    exfalso; revert px
    decide

/-- Given the three basis parities, the only missing elements can be
    products of commutators. The list is used to collect modulo that
    subgroup without assuming a normal form is unique. -/
theorem kernel_le {T : Three → Prop} (ht : F.Closed T)
    (comm : ∀ x y, T (F.comm x y)) (x : Three) (px : B.p x = 0) : T x := by
  classical
  obtain ⟨l, hl⟩ := (canonical 3).finite_positive 4 letters letters_sq (fun t _ => B.bound t)
  let D := l.filter (fun t => decide (T t ∧ B.p t = 0))
  have allpair (u v : Three) : F.Positive D (F.comm u v) :=
    F.positive_mem (List.mem_filter.mpr
      ⟨hl _ (positive_letters _), decide_eq_true ⟨comm u v, B.p_comm u v⟩⟩)
  have sound {t : Three} (h : F.Positive D t) : T t ∧ B.p t = 0 := by
    induction h with
    | one => exact ⟨ht.one, B.p_one⟩
    | @snoc u v _ hv ih =>
      have mem : T v ∧ B.p v = 0 := of_decide_eq_true (List.mem_filter.mp hv).2
      exact ⟨ht.mul ih.1 mem.1, by
        change B.p (mul u v) = 0
        rw [B.p_mul, ih.2, mem.2, Nat.xor_zero]⟩
  obtain ⟨r,t,hr,ht',rfl⟩ := F.collect (T := D) letters_sq
    (fun a _ b _ => allpair a b) (fun a _ b _ => allpair a b) (positive_letters x)
  have ct := sound ht'
  change B.p (mul r t) = 0 at px
  rw [B.p_mul, ct.2, Nat.xor_zero] at px
  rw [show r = F.one from B.zero_form hr px, F.oneMul]
  exact ct.1

theorem generate {S : Three → Prop} (hs : F.Closed S)
    (basis : ∀ i : Comark, ∃ t, S t ∧ B.p t = 2 ^ i.val) : ∀ x, S x := by
  refine F.generate_from_abelianization hs ?_ 4 B.bound
  intro T ht inc comm
  have marks (j : Comark) : T (gen j) := by
    obtain ⟨t, h, hp⟩ := basis j
    have hk : B.p (mul (inv t) (gen j)) = 0 := by
      rw [B.p_mul, B.p_inv, hp, B.p_gen, Nat.xor_self]
    have he : T (F.mul t (F.mul (F.inv t) (gen j))) :=
      ht.mul (inc _ h) (B.kernel_le ht comm _ hk)
    rwa [← F.assoc, F.mulInv, F.oneMul] at he
  exact induction_on_marks T ht.one (fun _ j h => ht.mul h (marks j))

private def remaining (p q : Nat) : Comark :=
  if p ≠ 1 ∧ q ≠ 1 then 0 else if p ≠ 2 ∧ q ≠ 2 then 1 else 2

def BasisParity (t : Three) : Prop := B.p t = 1 ∨ B.p t = 2 ∨ B.p t = 4

theorem complete {p q : Three} (hp : B.BasisParity p) (hq : B.BasisParity q)
    (hne : B.p p ≠ B.p q) :
    ∃ r : Comark, ∀ (S : Three → Prop), F.Closed S → S p → S q → S (gen r) → ∀ x, S x := by
  let r := remaining (B.p p) (B.p q)
  have cover : ∀ j : Comark, 2 ^ j.val = B.p p ∨ 2 ^ j.val = B.p q ∨ 2 ^ j.val = 2 ^ r.val := by
    unfold r
    rcases hp with h | h | h <;> rcases hq with g | g | g <;>
      rw [h, g] at hne ⊢ <;> first | exact (hne rfl).elim | decide
  refine ⟨r, ?_⟩
  intro S hs hs₁ hs₂ hs₃
  apply B.generate hs
  intro i
  rcases cover i with e | e | e
  · exact ⟨_, hs₁, e.symm⟩
  · exact ⟨_, hs₂, e.symm⟩
  · exact ⟨_, hs₃, (B.p_gen r).trans e.symm⟩

private def compress (p : Nat) := (p % 4) ^^^ (if p < 4 then 0 else 3)

private theorem shift_code :
    ∀ u : Fin 8, ∀ j : Comark, u.val ^^^ (2 ^ j.val) < 8 ∧
    compress (u.val ^^^ (2 ^ j.val)) = compress u.val ^^^ (j.val + 1) := by decide

theorem compress_colour (i : Mark) (x : Three) :
    B.p x < 8 ∧ colour i (embed i x) = compress (B.p x) := by
  refine induction_on_marks (fun t => B.p t < 8 ∧ colour i (embed i t) = compress (B.p t))
    ?_ ?_ x
  · change B.p one < 8 ∧ 0 = compress (B.p one)
    rw [B.p_one]
    decide
  · intro t j ht
    rw [B.p_mul, B.p_gen, embed_mul, colour_mul, ht.2, embed_mark, colour_mark, rest_shift]
    exact ⟨(shift_code ⟨_,ht.1⟩ j).1, (shift_code ⟨_,ht.1⟩ j).2.symm⟩

theorem parity_range (i : Mark) (x : Three) (hx : colour i (embed i x) ≠ 0) :
    1 ≤ B.p x ∧ B.p x ≤ 6 := by
  obtain ⟨hl, he⟩ := B.compress_colour i x
  rw [he] at hx
  have e0 : B.p x ≠ 0 := fun h => hx (by rw [h]; decide)
  have e7 : B.p x ≠ 7 := fun h => hx (by rw [h]; decide)
  omega

end ThreeBasis
end UniversalInvolutionGroup.ColourDescent
