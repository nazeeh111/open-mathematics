import PowerTensor

/-!
When the first two layers are zero, the next eight coordinates have
only thirteen possible assignments. The exclusions are proved directly
by checking earlier square relations on the fixed prefix. All surviving
branches use the same evaluation test.
-/

namespace UniversalInvolutionGroup.PC.Power.Ideal

open Grid

def predicted (b : Fix) (i : Index) := b.value.testBit i.val

/-- A monomial is constant if all of its coordinates are set in the
prefix, or at least one of its factors has already been set to zero. -/
def settled (b : Fix) (m : Mon) : Bool :=
  m.all (fun i => i.val < b.depth) ||
    m.any (fun i => i.val < b.depth && !predicted b i)

def barrier (b : Fix) (s : Row) : Bool :=
  s.all (settled b) && row (predicted b) s

theorem same_fixed {b : Fix} {x : Vector} (h : specialize b x = x)
    {i : Index} (hi : i.val < b.depth) : predicted b i = x i := by
  simpa only [specialize, predicted, if_pos hi] using congrFun h i

private theorem mono_all (x : Vector) (m : Mon) :
    mono x m = true ↔ ∀ i ∈ m, x i = true := by
  induction m with
  | nil => simp [mono]
  | cons i s ih => simp [mono,ih]

theorem settled_eq {b : Fix} {x : Vector} (h : specialize b x = x)
    {m : Mon} (ok : settled b m = true) :
    mono (predicted b) m = mono x m := by
  apply Bool.eq_iff_iff.mpr
  rw [mono_all,mono_all]
  simp only [settled,Bool.or_eq_true, List.all_eq_true,decide_eq_true_eq,
    List.any_eq_true,Bool.and_eq_true,Bool.not_eq_true'] at ok
  rcases ok with all | ⟨i,hi,hb,hz⟩
  · constructor
    · exact fun t i hi => (same_fixed h (all i hi)).symm.trans (t i hi)
    · exact fun t i hi => (same_fixed h (all i hi)).trans (t i hi)
  · have z : x i = false := (same_fixed h hb).symm.trans hz
    exact iff_of_false (fun t => Bool.false_ne_true (hz.symm.trans (t i hi)))
      (fun t => Bool.false_ne_true (z.symm.trans (t i hi)))

theorem barrier_sound {b : Fix} {x : Vector} (h : specialize b x = x)
    {s : Row} (ok : barrier b s = true) : row x s = true := by
  simp only [barrier, Bool.and_eq_true] at ok
  obtain ⟨all,pos⟩ := ok
  have he : row (predicted b) s = row x s := by
    clear pos
    induction s with
    | nil => rfl
    | cons m l ih =>
      simp only [List.all_cons,Bool.and_eq_true] at all
      rw [row, row, settled_eq h all.1, ih all.2]
  exact he.symm.trans pos

def late (j : Nat) : Fix := ⟨18,j * 2^10⟩

theorem extend_zero {x : Vector} (h : specialize (caseAt 10 10) x = x) :
    ∃ j < 256, specialize (late j) x = x := by
  refine ⟨(input x >>> 10) % 2^8, Nat.mod_lt _ (Nat.two_pow_pos 8), ?_⟩
  funext i
  by_cases hi : i.val < 18
  · have eq : late ((input x >>> 10) % 2^8) =
        ⟨18, 2^10 * ((input x >>> 10) % 2^8) + 0⟩ := by
      simp [late, Nat.mul_comm]
    rw [eq]
    simp only [specialize, if_pos hi]
    rw [Nat.testBit_two_pow_mul_add _ (by decide : 0 < 2^10)]
    by_cases le : i.val < 10
    · have hz := same_fixed h (i := i) (by simpa [caseAt] using le)
      simpa [le,predicted,caseAt] using hz
    · have lt : i.val - 10 < 8 := by omega
      have hb : (input x).testBit i.val = x i := input_bit x i
      simp only [if_neg le, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight,
        decide_eq_true lt, Bool.true_and, Nat.add_sub_of_le (by omega : 10 ≤ i.val),hb]
  · simp [specialize, late, hi]

def covers (a : Cols) (width : Nat) (r : Basis) (block : Nat → Nat) (s : Row)
    (proofs : Nat → List Nat) : Bool :=
  valid s && (List.range 10).all
      (fun j => LeafOK a width r s (caseAt 10 j) (proofs j)) &&
    (List.range 256).all (fun j => barrier (late j) (r (block j)) ||
      LeafOK a width r s (late j) (proofs (10+j)))

theorem covers_sound {A : Type} (C : Coordinates table A)
    {a : Cols} {width : Nat} {r : Basis} {block : Nat → Nat}
    (spans : ∀ x, Compatible marksBefore x → charge table.weight x letters ≤ 9 →
      ∃ k < width, bit a k = x)
    (hr : ValidBase r) (hz : ∀ i, Vanishes C (r i)) {s : Row}
    {proofs : Nat → List Nat} (ok : covers a width r block s proofs = true) :
    Vanishes C s := by
  simp only [covers, Bool.and_eq_true,List.all_eq_true,List.mem_range] at ok
  obtain ⟨⟨hs,lo⟩,hi⟩ := ok
  intro x hx root
  obtain ⟨j,hj,e⟩ := first_case x 10
  by_cases h : j < 10
  · exact leaf_sound spans hr hz hs _ _ (lo j h) hx root e
  · have hj' : j = 10 := by omega
    subst j
    obtain ⟨m,hm,f⟩ := extend_zero e
    have p := hi m hm
    rw [Bool.or_eq_true] at p
    rcases p with bad | pass
    · have clash := barrier_sound f bad
      rw [hz _ x hx root] at clash
      contradiction
    · exact leaf_sound spans hr hz hs _ _ pass hx root f

#print axioms covers_sound

end UniversalInvolutionGroup.PC.Power.Ideal
