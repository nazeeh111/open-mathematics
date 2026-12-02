import Lean

namespace SquareFactor

variable {V C : Type} {adj : V → V → Prop}

/-- Test consecutive edges of a walk in either orientation. -/
def Proper (adj : V → V → Prop) (color : V → V → C) : Prop :=
  ∀ ⦃u v w⦄, adj u v → adj v w → u ≠ w → color u v ≠ color v w

/-- Test four-edge paths and four-cycles. The endpoint may coincide with the start. -/
def NoAlternation (adj : V → V → Prop) (color : V → V → C) : Prop :=
  ∀ ⦃a b c d e⦄, adj a b → adj b c → adj c d → adj d e →
    a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → b ≠ e →
    c ≠ d → c ≠ e → d ≠ e →
    color a b = color c d → color b c ≠ color d e

def Crossing (adj : V → V → Prop) (bit : V → Bool) (u v : V) : Prop :=
  adj u v ∧ bit u ≠ bit v

def InsideMatching (adj : V → V → Prop) (bit : V → Bool) : Prop :=
  ∀ ⦃u v w⦄, adj u v → adj v w → u ≠ w → bit u = bit v → bit v ≠ bit w

def glued (bit : V → Bool) (crossColor : V → V → C) (u v : V) : Sum Bool C :=
  if bit u = bit v then .inl (bit u) else .inr (crossColor u v)

theorem glued_symmetric (bit : V → Bool) (crossColor : V → V → C)
    (hsymm : ∀ ⦃u v⦄, Crossing adj bit u v → crossColor u v = crossColor v u)
    ⦃u v : V⦄ (huv : adj u v) :
    glued bit crossColor u v = glued bit crossColor v u := by
  by_cases h : bit u = bit v
  · simp [glued, h]
  · have h' : bit v ≠ bit u := Ne.symm h
    simp [glued, h, h', hsymm ⟨huv, h⟩]

theorem glued_proper (bit : V → Bool) (crossColor : V → V → C)
    (hm : InsideMatching adj bit) (hp : Proper (Crossing adj bit) crossColor) :
    Proper adj (glued bit crossColor) := by
  intro a b c hab hbc hac
  by_cases h₁ : bit a = bit b
  · have h₂ := hm hab hbc hac h₁
    simp [glued, h₁, h₂]
  · by_cases h₂ : bit b = bit c
    · rw [glued, glued, if_neg h₁, if_pos h₂]
      simp
    · simpa [glued, h₁, h₂] using hp ⟨hab, h₁⟩ ⟨hbc, h₂⟩ hac

/-- An inside color cannot occur twice with exactly one intervening edge. -/
theorem crossing_of_repeat (bit : V → Bool) (crossColor : V → V → C)
    (hm : InsideMatching adj bit) ⦃a b c d : V⦄
    (hab : adj a b) (hbc : adj b c) (hac : a ≠ c)
    (h : glued bit crossColor a b = glued bit crossColor c d) :
    bit a ≠ bit b ∧ bit c ≠ bit d := by
  by_cases h₁ : bit a = bit b
  · by_cases h₃ : bit c = bit d
    · have hsame : bit a = bit c := by simpa [glued, h₁, h₃] using h
      exact False.elim (hm hab hbc hac h₁ (h₁.symm.trans hsame))
    · simp [glued, h₁, h₃] at h
  · by_cases h₃ : bit c = bit d
    · simp [glued, h₁, h₃] at h
    · exact ⟨h₁, h₃⟩

theorem glued_noAlternation (bit : V → Bool) (crossColor : V → V → C)
    (hm : InsideMatching adj bit)
    (hs : NoAlternation (Crossing adj bit) crossColor) :
    NoAlternation adj (glued bit crossColor) := by
  intro a b c d e hab hbc hcd hde hab' hac had hbc' hbd hbe hcd' hce hde' h₁ h₂
  obtain ⟨habBit, hcdBit⟩ := crossing_of_repeat bit crossColor hm hab hbc hac h₁
  obtain ⟨hbcBit, hdeBit⟩ := crossing_of_repeat bit crossColor hm hbc hcd hbd h₂
  have h₁' : crossColor a b = crossColor c d := by
    simpa [glued, habBit, hcdBit] using h₁
  have h₂' : crossColor b c = crossColor d e := by
    simpa [glued, hbcBit, hdeBit] using h₂
  exact hs ⟨hab, habBit⟩ ⟨hbc, hbcBit⟩ ⟨hcd, hcdBit⟩ ⟨hde, hdeBit⟩
    hab' hac had hbc' hbd hbe hcd' hce hde' h₁' h₂'

theorem glued_star (bit : V → Bool) (crossColor : V → V → C)
    (hm : InsideMatching adj bit) (hp : Proper (Crossing adj bit) crossColor)
    (hs : NoAlternation (Crossing adj bit) crossColor) :
    Proper adj (glued bit crossColor) ∧ NoAlternation adj (glued bit crossColor) :=
  ⟨glued_proper bit crossColor hm hp, glued_noAlternation bit crossColor hm hs⟩

def fiveColor : Sum Bool (Fin 3) → Fin 5
  | .inl false => 0
  | .inl true => 1
  | .inr k => ⟨k.val + 2, by omega⟩

theorem fiveColor_injective ⦃x y⦄ (h : fiveColor x = fiveColor y) : x = y := by
  have hv := congrArg Fin.val h
  cases x with
  | inl x =>
    cases x <;> cases y with
    | inl y => cases y <;> simp_all [fiveColor]
    | inr y => simp [fiveColor] at hv
  | inr x =>
    cases y with
    | inl y => cases y <;> simp [fiveColor] at hv <;> omega
    | inr y =>
      simp [fiveColor] at hv
      exact congrArg Sum.inr (Fin.ext hv)

theorem glued_five (bit : V → Bool) (crossColor : V → V → Fin 3)
    (hm : InsideMatching adj bit) (hp : Proper (Crossing adj bit) crossColor)
    (hs : NoAlternation (Crossing adj bit) crossColor) :
    let color := fun u v => fiveColor (glued bit crossColor u v)
    Proper adj color ∧ NoAlternation adj color := by
  obtain ⟨proper, noAlternation⟩ := glued_star bit crossColor hm hp hs
  constructor
  · intro a b c hab hbc hac h
    exact proper hab hbc hac (fiveColor_injective h)
  · intro a b c d e hab hbc hcd hde hab' hac had hbc' hbd hbe hcd' hce hde' h₁ h₂
    exact noAlternation hab hbc hcd hde hab' hac had hbc' hbd hbe hcd' hce hde'
      (fiveColor_injective h₁) (fiveColor_injective h₂)

/-- Opposite corners with opposite bits give one inside pair and one crossing pair. -/
theorem square_opposite
    (a b c d : Bool) (hac : a ≠ c) (hbd : b ≠ d) :
    (a = b ∧ b ≠ c ∧ c = d ∧ d ≠ a) ∨
    (a ≠ b ∧ b = c ∧ c ≠ d ∧ d = a) := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp_all


/-- A linear word is proper and has no alternating window of four colors. -/
def ValidWord : List (Fin 3) → Prop
  | a :: b :: c :: d :: rest =>
      a ≠ b ∧ (a ≠ c ∨ b ≠ d) ∧ ValidWord (b :: c :: d :: rest)
  | [a, b, c] => a ≠ b ∧ b ≠ c
  | [a, b] => a ≠ b
  | _ => True

inductive CycleBlock where
  | four
  | six

def CycleBlock.colors : CycleBlock → List (Fin 3)
  | .four => [0, 1, 0, 2]
  | .six => [0, 1, 2, 0, 1, 2]

def cycleWord (blocks : List CycleBlock) : List (Fin 3) :=
  blocks.flatMap CycleBlock.colors

private theorem valid_prepend_block
    (b : CycleBlock) (x : Fin 3) (hx : x = 0 ∨ x = 2)
    (tail : List (Fin 3)) (h : ValidWord (0 :: 1 :: x :: tail)) :
    ValidWord (b.colors ++ 0 :: 1 :: x :: tail) := by
  rcases hx with rfl | rfl <;> cases b <;>
    simpa [CycleBlock.colors, ValidWord] using h

theorem valid_cycleWord_with_prefix (blocks : List CycleBlock) :
    ∀ (x : Fin 3), (x = 0 ∨ x = 2) → ValidWord (cycleWord blocks ++ [0, 1, x]) := by
  induction blocks with
  | nil =>
    intro x hx
    rcases hx with rfl | rfl <;> simp [cycleWord, ValidWord]
  | cons b bs ih =>
    intro x hx
    cases bs with
    | nil =>
      simpa [cycleWord] using
        valid_prepend_block b x hx [] (by rcases hx with rfl | rfl <;> simp [cycleWord, ValidWord])
    | cons next rest =>
      have h := ih x hx
      cases next with
      | four =>
        have h' : ValidWord (0 :: 1 :: 0 :: 2 :: (cycleWord rest ++ [0, 1, x])) := by
          simpa [cycleWord, CycleBlock.colors, List.append_assoc] using h
        simpa [cycleWord, CycleBlock.colors, List.append_assoc] using
          valid_prepend_block b 0 (Or.inl rfl) (2 :: (cycleWord rest ++ [0, 1, x])) h'
      | six =>
        have h' : ValidWord (0 :: 1 :: 2 :: 0 :: 1 :: 2 ::
            (cycleWord rest ++ [0, 1, x])) := by
          simpa [cycleWord, CycleBlock.colors, List.append_assoc] using h
        simpa [cycleWord, CycleBlock.colors, List.append_assoc] using
          valid_prepend_block b 2 (Or.inr rfl) (0 :: 1 :: 2 :: (cycleWord rest ++ [0, 1, x])) h'

/-- Repeat the first three colors to test all four-edge windows across the closing edge. -/
theorem valid_cyclic_blocks (b : CycleBlock) (bs : List CycleBlock) :
    ValidWord (cycleWord (b :: bs) ++ (cycleWord (b :: bs)).take 3) := by
  cases b with
  | four =>
    simpa [cycleWord, CycleBlock.colors] using
      valid_cycleWord_with_prefix (.four :: bs) 0 (Or.inl rfl)
  | six =>
    simpa [cycleWord, CycleBlock.colors] using
      valid_cycleWord_with_prefix (.six :: bs) 2 (Or.inr rfl)


theorem even_cyclic_word (k : Nat) :
    ∃ word : List (Fin 3), word.length = 2 * k + 4 ∧ ValidWord (word ++ word.take 3) := by
  have lengths : ∀ n : Nat, ∃ b bs, (cycleWord (b :: bs)).length = 2 * n + 4 := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      rcases n with _ | _ | n
      · exact ⟨.four, [], rfl⟩
      · exact ⟨.six, [], rfl⟩
      · obtain ⟨b, bs, h⟩ := ih n (by omega)
        refine ⟨.four, b :: bs, ?_⟩
        change (CycleBlock.colors .four ++ cycleWord (b :: bs)).length = _
        simp only [CycleBlock.colors, List.length_append, List.length_cons, List.length_nil, h]
        omega
  obtain ⟨b, bs, h⟩ := lengths k
  exact ⟨cycleWord (b :: bs), h, valid_cyclic_blocks b bs⟩


namespace EdgeIds

variable {E : Type}

def Incident (ends : E → V × V) (e : E) (u v : V) : Prop :=
  ends e = (u, v) ∨ ends e = (v, u)

def Proper (inc : E → V → V → Prop) (color : E → C) : Prop :=
  ∀ ⦃e f u v w⦄, inc e u v → inc f v w → e ≠ f → color e ≠ color f

def NoAlternation (inc : E → V → V → Prop) (color : E → C) : Prop :=
  ∀ ⦃i j k l a b c d e⦄, inc i a b → inc j b c → inc k c d → inc l d e →
    a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → b ≠ e →
    c ≠ d → c ≠ e → d ≠ e →
    color i = color k → color j ≠ color l

def Crossing (ends : E → V × V) (bit : V → Bool) (e : E) (u v : V) : Prop :=
  Incident ends e u v ∧ bit u ≠ bit v

def InsideMatching (ends : E → V × V) (bit : V → Bool) : Prop :=
  ∀ ⦃e f u v w⦄, Incident ends e u v → Incident ends f v w →
    e ≠ f → bit u = bit v → bit v ≠ bit w

def glued (ends : E → V × V) (bit : V → Bool) (crossColor : E → C) (e : E) : Sum Bool C :=
  if bit (ends e).1 = bit (ends e).2 then .inl (bit (ends e).1) else .inr (crossColor e)

private theorem glued_at (ends : E → V × V) (bit : V → Bool) (crossColor : E → C)
    ⦃e u v⦄ (h : Incident ends e u v) :
    glued ends bit crossColor e =
      if bit u = bit v then .inl (bit u) else .inr (crossColor e) := by
  rcases h with h | h
  · simp [glued, h]
  · by_cases huv : bit u = bit v
    · simp [glued, h, huv]
    · simp [glued, h, huv, Ne.symm huv]

private theorem edge_ne_of_outer_ne {ends : E → V × V} ⦃e f u v w⦄
    (h₁ : Incident ends e u v) (h₂ : Incident ends f v w) (h : u ≠ w) : e ≠ f := by
  intro hef
  subst f
  rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂ <;>
    have hp := h₁.symm.trans h₂ <;> simp_all

private theorem crossing_of_repeat (ends : E → V × V) (bit : V → Bool) (crossColor : E → C)
    (hm : InsideMatching ends bit) ⦃i j k a b c d⦄
    (hi : Incident ends i a b) (hj : Incident ends j b c) (hk : Incident ends k c d)
    (hac : a ≠ c) (h : glued ends bit crossColor i = glued ends bit crossColor k) :
    bit a ≠ bit b ∧ bit c ≠ bit d := by
  rw [glued_at ends bit crossColor hi, glued_at ends bit crossColor hk] at h
  by_cases h₁ : bit a = bit b
  · by_cases h₃ : bit c = bit d
    · rw [if_pos h₁, if_pos h₃] at h
      have hsame : bit a = bit c := Sum.inl.inj h
      exact False.elim (hm hi hj (edge_ne_of_outer_ne hi hj hac) h₁ (h₁.symm.trans hsame))
    · rw [if_pos h₁, if_neg h₃] at h
      cases h
  · by_cases h₃ : bit c = bit d
    · rw [if_neg h₁, if_pos h₃] at h
      cases h
    · exact ⟨h₁, h₃⟩

theorem glued_star (ends : E → V × V) (bit : V → Bool) (crossColor : E → C)
    (hm : InsideMatching ends bit) (hp : Proper (Crossing ends bit) crossColor)
    (hs : NoAlternation (Crossing ends bit) crossColor) :
    Proper (Incident ends) (glued ends bit crossColor) ∧
      NoAlternation (Incident ends) (glued ends bit crossColor) := by
  constructor
  · intro i j a b c hi hj hij
    rw [glued_at ends bit crossColor hi, glued_at ends bit crossColor hj]
    by_cases h₁ : bit a = bit b
    · rw [if_pos h₁, if_neg (hm hi hj hij h₁)]
      simp
    · by_cases h₂ : bit b = bit c
      · rw [if_neg h₁, if_pos h₂]
        simp
      · rw [if_neg h₁, if_neg h₂]
        simpa using hp ⟨hi, h₁⟩ ⟨hj, h₂⟩ hij
  · intro i j k l a b c d e hi hj hk hl hab hac had hbc hbd hbe hcd hce hde h₁ h₂
    obtain ⟨h₁i, h₁k⟩ := crossing_of_repeat ends bit crossColor hm hi hj hk hac h₁
    obtain ⟨h₂j, h₂l⟩ := crossing_of_repeat ends bit crossColor hm hj hk hl hbd h₂
    rw [glued_at ends bit crossColor hi, glued_at ends bit crossColor hk,
      if_neg h₁i, if_neg h₁k] at h₁
    rw [glued_at ends bit crossColor hj, glued_at ends bit crossColor hl,
      if_neg h₂j, if_neg h₂l] at h₂
    exact hs ⟨hi, h₁i⟩ ⟨hj, h₂j⟩ ⟨hk, h₁k⟩ ⟨hl, h₂l⟩
      hab hac had hbc hbd hbe hcd hce hde (Sum.inr.inj h₁) (Sum.inr.inj h₂)

theorem glued_five (ends : E → V × V) (bit : V → Bool) (crossColor : E → Fin 3)
    (hm : InsideMatching ends bit) (hp : Proper (Crossing ends bit) crossColor)
    (hs : NoAlternation (Crossing ends bit) crossColor) :
    let color := fun e => fiveColor (glued ends bit crossColor e)
    Proper (Incident ends) color ∧ NoAlternation (Incident ends) color := by
  obtain ⟨proper, noAlternation⟩ := glued_star ends bit crossColor hm hp hs
  constructor
  · intro i j a b c hi hj hij h
    exact proper hi hj hij (fiveColor_injective h)
  · intro i j k l a b c d e hi hj hk hl hab hac had hbc hbd hbe hcd hce hde h₁ h₂
    exact noAlternation hi hj hk hl hab hac had hbc hbd hbe hcd hce hde
      (fiveColor_injective h₁) (fiveColor_injective h₂)

end EdgeIds

end SquareFactor
