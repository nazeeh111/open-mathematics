import Direct.TollFrame
import Direct.CrownMultiply

/-! A mandatory position gives one singleton negative term and reduces the positive width. -/

open Finset Direct.Band UniformBarrier Direct.Crown
open scoped Classical
noncomputable section
namespace Direct.Toll
set_option maxHeartbeats 265000

variable {I J : Type} [DecidableEq I] [Fintype I] [DecidableEq J] [Fintype J]
    {q : Fb J} {f : Fb I} {S : J → Finset I} {g : J → Fb I}
    {k : ℕ} {i : J}

def highPart (q : Fb J) (g : J → Fb I) (i : J) : Fb I :=
  fun x => atBit q i true (fun j => g j x)
def meetSides (h : Fb I) (b : Bool) : Fb I := if b then h else Crown.flat false

omit [DecidableEq I] [Fintype I] [Fintype J] in
theorem Frame.lower (d : Frame S g q f k) (e : atBit q i false = Crown.flat false) :
    Frame S g (atBit q i true) (highPart q g i) (k - 1) :=
  ⟨d.blocks,d.risen,d.on,fun _ => rfl,inc_at d.up i true,d.slot_one i,d.small.spend e true⟩

omit [Fintype J] in
theorem Frame.side (d : Frame S g q f k) (i : J) :
    sees (highPart q g i) (univ \ S i) := by
  intro x y agree
  unfold highPart atBit
  apply congrArg q
  funext j
  by_cases same : j = i
  · simp [Crown.pin,same]
  have eq : g j x = g j y :=
    d.blocks.localize j _ _ fun a ha =>
      agree a (mem_sdiff.mpr ⟨mem_univ _,d.blocks.separate _ _ same a ha⟩)
  simp [Crown.pin,same,eq]

omit [DecidableEq I] [Fintype I] [Fintype J] in
theorem Frame.on_value (d : Frame S g q f k) (x : Input I) (i : J) :
    f x = atBit q i (g i x) (fun j => g j x) := by
  rw [d.law,atBit]
  exact congrArg q (pin_self (fun j => g j x) i).symm

omit [Fintype J] in
theorem Frame.forced (d : Frame S g q f k) (e : atBit q i false = Crown.flat false) :
    Split (S i) (g i) (meetSides (highPart q g i)) f := by
  refine ⟨d.blocks.localize i,?_,?_,?_⟩
  · intro b
    cases b
    · exact fun _ _ _ => rfl
    exact d.side _
  · intro x
    have eq := d.on_value x i
    cases v : g i x
    · rw [v,e] at eq
      exact eq
    rw [v] at eq
    exact eq
  intro b x h
  cases b
  · contradiction
  exact ⟨rfl,fun _ _ => rfl⟩

theorem false_cost (p : J → ℕ) : budget (Crown.flat false) p = 1 := by
  have eq : zeros (Crown.flat false : Fb J) = {∅} := by
    apply Subset.antisymm
    · intro A h
      apply mem_singleton.mpr
      ext j
      simp
      intro hj
      have u := (mem_zeros.mp h).2 j hj
      contradiction
    intro A h
    have := mem_singleton.mp h
    subst A
    exact mem_zeros.mpr ⟨rfl,by simp⟩
  simp [budget,eq,amount]

theorem forced_cost (p : J → ℕ) (e : atBit q i false = Crown.flat false) :
    budget q p ≤ p i + budget (atBit q i true) p := by
  have a := pass_bound q p i
  rw [e,false_cost] at a
  rw [parts q p i]
  have low := Nat.mul_le_mul_left (p i) a
  rw [Nat.mul_one] at low
  exact Nat.add_le_add low (omit_bound q p i)

end Direct.Toll
