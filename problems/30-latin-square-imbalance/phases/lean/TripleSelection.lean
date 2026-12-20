import Prolong
import Mathlib.Data.ZMod.Basic

/-! The local routing argument for the three folded blocks.
The inputs specify the level permutations, preimages and signs.
They may have any origin. -/
namespace Balance.Phases
namespace Triple
abbrev Z := ZMod 3
variable {G S : Type*}

theorem double_cancel : ∀ i j : Z, i+i = j+j → i=j := by decide
theorem around : ∀ i j : Z, i=j ∨ i=j+1 ∨ i=j+(-1) := by decide

def pick (f : Z → Equiv.Perm G) (r : S → G → G) (e : S → G → Z)
    (a : S) (c : Z × G) : Z × G :=
  (c.1 + e a c.2, (f c.1).symm (r a c.2))

def rank (e : S → G → Z) (w : S → Equiv.Perm G) (a : S) (c : Z × G) :
    Z × G := (c.1 + c.1 + e a c.2, w a c.2)

theorem rank_injective (e : S → G → Z) (w : S → Equiv.Perm G) (a : S) :
    Function.Injective (rank e w a) := by
  rintro ⟨i,x⟩ ⟨j,y⟩ h
  have hy : x = y := (w a).injective (congrArg Prod.snd h)
  subst y
  have hx : i+i+e a x = j+j+e a x := congrArg Prod.fst h
  rw [double_cancel i j (add_right_cancel hx)]

/-- For each original second index, either all its three contributing
blocks have a positive singleton, or a double and a singleton point to
three different first indices. -/
def Routes (f : Z → Equiv.Perm G) (r : S → G → G) (e : S → G → Z) : Prop :=
  ∀ (a : S) (x : G),
    (∀ j : Z, ∃ y, r a y = (f j) x ∧ e a y = 1) ∨
    ∃ b c : Z,
      (∃ y, r a y = (f b) x ∧ e a y = 1) ∧
      (∃ y, r a y = (f b) x ∧ e a y = -1) ∧
      (∃ y, r a y = (f c) x ∧ e a y = b-c)

variable {f : Z → Equiv.Perm G} {r : S → G → G} {e : S → G → Z}

theorem surj (hr : Routes f r e) (a : S) : Function.Surjective (pick f r e a) := by
  rintro ⟨i,x⟩
  have got (j : Z) (y : G) (hy : r a y = f j x) (he : j + e a y = i) :
      ∃ c, pick f r e a c = (i,x) := by
    exact ⟨(j,y), Prod.ext he (by simp [pick, hy])⟩
  rcases hr a x with h|⟨b,c,⟨y₁,h₁,e₁⟩,⟨y₂,h₂,e₂⟩,⟨y₃,h₃,e₃⟩⟩
  · obtain ⟨y,h',e'⟩ := h (i-1)
    exact got _ y h' (by rw [e', sub_add_cancel])
  · rcases around i b with eq|eq|eq
    · exact got _ y₃ h₃ (by rw [e₃,eq]; ring)
    · exact got _ y₁ h₁ (by rw [e₁,eq])
    · exact got _ y₂ h₂ (by rw [e₂,eq])

theorem make_system [Fintype G] (B : Z × G → Z × G → Z × G)
    (hr : Routes f r e) (w : S → Equiv.Perm G)
    (hd : ∀ y, Function.Injective (fun a => w a y))
    (hb : ∀ a c, B (pick f r e a c) c = rank e w a c) :
    Nonempty (System B S) := by
  let F : S → Equiv.Perm (Z × G) := fun a =>
    Equiv.ofBijective _ (Finite.surjective_iff_bijective.mp (surj hr a))
  have pair (a : S) (i : Z × G) :
      B i ((F a).symm i) = rank e w a ((F a).symm i) := by
    have u := hb a ((F a).symm i)
    change B (F a ((F a).symm i)) _ = _ at u
    rwa [Equiv.apply_symm_apply] at u
  refine ⟨⟨fun a => (F a).symm, ?_, ?_⟩⟩
  · intro i a b he
    change (F a).symm i = (F b).symm i at he
    have key : rank e w a ((F a).symm i) = rank e w b ((F a).symm i) := by
      rw [← pair, he, pair]
    exact hd ((F a).symm i).2 (congrArg Prod.snd key)
  · intro a
    apply Finite.injective_iff_bijective.mp
    intro i j h
    change B i ((F a).symm i) = B j ((F a).symm j) at h
    rw [pair, pair] at h
    exact (F a).symm.injective (rank_injective e w a h)

end Triple
end Balance.Phases
