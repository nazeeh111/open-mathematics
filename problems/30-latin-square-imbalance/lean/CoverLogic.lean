import CoverData

/-! Soundness of the exact-cover search at order 16. Every branch selects
the symbol occupying an as yet uncovered row and rank. No assumption
about the hints used to choose these cells enters the proof. -/

namespace Balance.Cover
open Cyclic Finset
abbrev R := Fin 16

def FromTable (P : Layout 16) : Prop :=
  ∀ s, ∃ t u : ℕ, t < 34 ∧ u < 16 ∧
  ∀ i : R, (P.pos i s).val = rank (group t) (coord t u i.val)

private lemma masked {t u : ℕ} (ok : testMasks = true) (ht : t < 34) (hu : u < 16)
    (i : R) :
    block 16 (mask t u) i.val = 2 ^ rank (group t) (coord t u i.val) ∧
    through t i.val (rank (group t) (coord t u i.val)) = u := by
  simp only [testMasks, all_iff, Bool.and_eq_true, Nat.beq_eq] at ok
  exact ok _ ht _ hu _ i.isLt

private lemma slot {m : ℕ} {i y z : R} (h : block 16 m i.val = 2^y.val) :
    m.testBit (cell i.val z.val) = decide (y = z) := by
  have w := congrArg (fun t : ℕ => t.testBit z.val) h
  change (((m >>> (16 * i.val)) % 2^16).testBit z.val) = _ at w
  simp only [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, z.isLt, decide_true,
    Bool.true_and, Nat.testBit_two_pow] at w
  change m.testBit (16*i.val + z.val) = _
  simpa only [Fin.val_inj] using w

private lemma open_bit (m i y : ℕ) (h : vacant m i y = true) :
    m.testBit (cell i y) = false := by
  unfold vacant at h
  rw [Nat.beq_eq] at h
  change ((m >>> (1*cell i y)) % 2) = 0 at h
  have h' : (m >>> cell i y) % 2 = 0 := by simpa only [Nat.one_mul] using h
  have h'' := Nat.testBit_zero (m >>> cell i y)
  rw [Nat.testBit_shiftRight, Nat.add_zero, h'] at h''
  exact h''

def Free (P : Layout 16) (S : Finset R) (m : ℕ) : Prop :=
  ∀ i s : R, m.testBit (cell i.val (P.pos i s).val) = false ↔ s ∈ S

def Piece (P : Layout 16) (s : R) (z : ℕ) : Prop :=
  ∀ i : R, block 16 z i.val = 2^(P.pos i s).val

private lemma disjoint {S : Finset R} {m t u : ℕ} {P : Layout 16} {s : R}
    (live : Free P S m) (hs : s ∈ S) (part : Piece P s (mask t u)) :
    m &&& mask t u = 0 := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.testBit_and, Nat.zero_testBit]
  by_cases h : k < 256
  · let i : R := ⟨k/16,by omega⟩
    let y : R := ⟨k%16,by omega⟩
    have e : k = cell i.val y.val := by
      change k = 16*(k/16)+k%16
      omega
    rw [e, slot (part i)]
    by_cases h' : P.pos i s = y
    · rw [← h', (live i s).mpr hs, Bool.false_and]
    · simp [h']
  · change (_ && ((_ >>> (256*u)) % 2^256).testBit k) = false
    rw [Nat.testBit_mod_two_pow, decide_eq_false h, Bool.false_and, Bool.and_false]

private lemma remove {S : Finset R} {m z : ℕ} {P : Layout 16} {s : R}
    (live : Free P S m) (part : Piece P s z) : Free P (S.erase s) (m ||| z) := by
  intro i j
  rw [Nat.testBit_or, slot (part i)]
  by_cases e : s = j
  · subst j
    simp
  · have h : P.pos i s ≠ P.pos i j := (P.pos i).injective.ne e
    simp [h, live i j, Ne.symm e]

def gapAt (P : Layout 16) (s : R) : ℤ := |((P.pos 0 s).val : ℤ) - (P.pos 15 s).val|

private lemma extend {P : Layout 16} {s : R} {z : ℕ} (part : Piece P s z)
    (l : List ℕ) :
    (score 0 15 (z :: l) : ℤ) = gapAt P s + score 0 15 l := by
  change ((gap _ _ + score 0 15 l : ℕ) : ℤ) = _
  rw [Nat.cast_add, gap_eq, show block 16 z 0 = _ from part 0,
    show block 16 z 15 = _ from part 15, decode_pow, decode_pow]
  rfl

theorem sound_step (P : Layout 16) (form : FromTable P) (ok : testMasks = true)
    (win : P.window) {d m : ℕ} {l : List ℕ} (S : Finset R)
    (hd : S.card = d) (live : Free P S m)
    (sum : P.D 0 15 = (score 0 15 l : ℤ) + ∑ s ∈ S, gapAt P s)
    (yes : check d m l = true) : False := by
  induction d generalizing m l S with
  | zero =>
    rw [card_eq_zero.mp hd, sum_empty, add_zero] at sum
    have h := win 0 15 (by decide)
    rw [sum, show low 16 = 90 by decide] at h
    have no : (Nat.beq (score 0 15 l) 90 || Nat.beq (score 0 15 l) 92) ≠ true := by
      intro hit
      simp only [check,finalTest,outside,hit] at yes
      contradiction
    apply no
    rw [Bool.or_eq_true, Nat.beq_eq, Nat.beq_eq]
    omega
  | succ d ih =>
    rw [check] at yes
    simp only [Bool.and_eq_true, all_iff, Nat.ble_eq] at yes
    let i : R := ⟨hint m / 16, Nat.lt_of_succ_le yes.1.1⟩
    let y : R := ⟨hint m % 16, Nat.mod_lt _ (by decide)⟩
    let s := (P.pos i).symm y
    have hslot : P.pos i s = y := (P.pos i).apply_symm_apply y
    have hs : s ∈ S := by
      apply (live i s).mp
      rw [hslot]
      exact open_bit _ _ _ yes.1.2
    obtain ⟨t,u,ht,hu,hcol⟩ := form s
    have part : Piece P s (mask t u) := fun j => by
      rw [hcol]
      exact (masked ok ht hu j).1
    have sel : through t i.val y.val = u := by
      rw [← hslot,hcol]
      exact (masked ok ht hu i).2
    have branch := yes.2 t ht
    change (!(Nat.beq (m &&& mask t (through t i.val y.val)) 0) ||
        check d (m ||| mask t (through t i.val y.val))
          (mask t (through t i.val y.val) :: l)) = true at branch
    rw [sel,disjoint live hs part] at branch
    apply ih (S.erase s) _ (remove live part) _ (show
        check d (m ||| mask t u) (mask t u :: l) = true from branch)
    · rw [card_erase_of_mem hs, hd]
      rfl
    · rw [sum, extend part, ← add_sum_erase _ _ hs]
      ring

theorem sound (P : Layout 16) (form : FromTable P)
    (valid : testMasks = true) (result : check 16 0 [] = true) : ¬ P.window := by
  intro win
  apply sound_step P form valid win univ (by simp) _ _ result
  · intro i s
    simp
  · simp [Layout.D, score, gapAt]

end Balance.Cover
