import Std

/-! Common-support propagation for the 35 five-site projectors containing site 0.
Bit 0 denotes the distinguished site. The four starting projections are the
star on sites 0,1,2,3. Only six-site unions containing site 0 are used. -/
namespace AME86.MarginalCompatibility

abbrev Mask := Fin 256

def five (m : Mask) : Prop :=
  m.val.testBit 0 = true ∧ ((List.range 8).countP (fun i => m.val.testBit i)) = 5

def remaining (m : Mask) : Nat :=
  (List.range 4).countP (fun i => !(m.val.testBit i))

def within (m s : Mask) : Prop := (m.val &&& s.val) = m.val

def anchoredSix (s : Mask) : Prop :=
  s.val.testBit 0 = true ∧ ((List.range 8).countP (fun i => s.val.testBit i)) = 6

private def asMask (n : Nat) : Mask := ⟨n % 256, Nat.mod_lt _ (by decide)⟩
private def missing (m : Mask) : Nat :=
  ((List.range 4).find? (fun i => !(m.val.testBit i))).getD 0
private def extras (m : Mask) : List Nat :=
  [4,5,6,7].filter (fun i => m.val.testBit i)

private def unionMask (m : Mask) : Mask := asMask (m.val ||| (1 <<< missing m))
private def previous (m : Mask) (i : Nat) : Mask :=
  asMask ((unionMask m).val ^^^ (1 <<< ((extras m)[i]?.getD 0)))

/-- Each missing member of the starting core can be introduced by exchanging
either of two sites outside it. The finite check also verifies the anchor. -/
private theorem exchange :
    ∀ m : Mask, five m → remaining m ≠ 0 →
      anchoredSix (unionMask m) ∧
      five (previous m 0) ∧ five (previous m 1) ∧
      within (previous m 0) (unionMask m) ∧
      within (previous m 1) (unionMask m) ∧ within m (unionMask m) ∧
      previous m 0 ≠ previous m 1 ∧ previous m 0 ≠ m ∧
      remaining (previous m 0) < remaining m ∧
      remaining (previous m 1) < remaining m := by
  set_option maxRecDepth 10000 in
  set_option maxHeartbeats 0 in
  unfold five anchoredSix within
  decide +kernel

/-- The product equality is needed only for ordered pairs with the same
right factor. No linearity or projection property is needed for this step. -/
theorem propagate {State : Type} (P : Mask → State → State) (w : State)
    (star : ∀ m : Mask, five m → remaining m = 0 → P m w = w)
    (compatible : ∀ s a b c : Mask, anchoredSix s →
      five a → five b → five c → within a s → within b s → within c s →
      a ≠ b → a ≠ c → ∀ v, P c (P a v) = P b (P a v)) :
    ∀ m : Mask, five m → P m w = w := by
  have aux : ∀ n, ∀ m : Mask, remaining m = n → five m → P m w = w := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro m hm hf
      by_cases hz : remaining m = 0
      · exact star m hf hz
      obtain ⟨hs, ha, hb, has, hbs, hms, hab, ham, hla, hlb⟩ := exchange m hf hz
      have wa := ih _ (hm ▸ hla) (previous m 0) rfl ha
      have wb := ih _ (hm ▸ hlb) (previous m 1) rfl hb
      have eq := compatible _ _ _ _ hs ha hb hf has hbs hms hab ham w
      simpa only [wa, wb] using eq
  exact fun m hf => aux _ m rfl hf

end AME86.MarginalCompatibility

#print axioms AME86.MarginalCompatibility.propagate
