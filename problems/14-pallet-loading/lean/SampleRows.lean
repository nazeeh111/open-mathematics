import SampleSystems
import SampleHelly

/-! Integer row scores for the sampled systems. A code gives the type
of inequality, denominator and numerator. We keep the simple domain
conditions fixed, and count only inequalities indexed by a ratio. -/

namespace PalletLoading.Support.Sampling.Certificates
open Finset Helly

variable {W H u v k l c e n m z p N j r : ℕ}

abbrev Slot := ℕ × ℕ × ℕ

def slots (N : ℕ) := range 3 ×ˢ range N ×ˢ range N

private abbrev eligible (W u v m z : ℕ) := 0<m ∧ m≤W/v ∧ z≤W/u+1

private def upper (H u v p m z : ℕ) (l c : ℤ) : ℤ :=
  c*m+l*z-(p:ℤ)*wall H u v m z

private def along (W u v m z : ℕ) (k c e : ℤ) : ℤ :=
  k*z+((W/u:ℕ):ℤ)*(e-c)*m-(c*m+(e-c)*wall W u v m z)

/-- Codes 0 and 1 constrain the two entries from the opposite wall.
Code 2 tests their interpolation. Inapplicable rows have score zero. -/
def score (W H u v : ℕ) (s : Slot) (k l c e : ℤ) : ℤ :=
  let m := s.2.1
  let z := s.2.2
  if s.1=0 then
    if eligible H u v m z then upper H u v (W/u) m z l c else 0
  else if s.1=1 then
    if eligible H u v m z then upper H u v (W/u+1) m z l e else 0
  else
    if eligible W u v m z ∧ wall W u v m z≤(W/u+1)*m then along W u v m z k c e else 0

private theorem upper_iff :
    upper H u v p m z l c≤0 ↔ c*m+l*z≤p*wall H u v m z := by
  unfold upper
  rw [sub_nonpos]
  constructor <;> intro h <;> exact_mod_cast h

private theorem along_iff (le : c≤e) :
    along W u v m z k c e≤0 ↔ Row W u v k c e m z := by
  unfold along Row
  rw [sub_nonpos,← Nat.cast_sub le]
  constructor <;> intro h <;> exact_mod_cast h

private theorem member (large : W+1<N) (i : ℕ) (hi : i<3)
    (a : m≤W/v) (b : z≤W/u+1) : (i,m,z) ∈ slots N := by
  have := Nat.div_le_self W u
  have := Nat.div_le_self W v
  simp only [slots,mem_product,mem_range]
  omega

theorem rows_iff (x : W+1<N) (y : H+1<N) :
    FiniteFirst W H u v k l c e ↔
      c+H/u≤e ∧ ∀ s ∈ slots N, score W H u v s k l c e ≤ 0 := by
  constructor
  · rintro ⟨step,a,b,h⟩
    refine ⟨step,?_⟩
    rintro ⟨i,m,z⟩ _
    have le : c≤e := (Nat.le_add_right c _).trans step
    dsimp only [score]
    split
    · split
      · next g => exact upper_iff.mpr (a m z g.1 g.2.1 g.2.2)
      · exact le_rfl
    · split
      · split
        · next g => exact upper_iff.mpr (b m z g.1 g.2.1 g.2.2)
        · exact le_rfl
      · split
        · next g => exact (along_iff le).mpr (h m z g.1.1 g.1.2.1 g.1.2.2 g.2)
        · exact le_rfl
  · rintro ⟨step,ok⟩
    refine ⟨step,?_,?_,?_⟩
    · intro m z hm a b
      have h := ok _ (member y 0 (by decide) a b)
      have g : eligible H u v m z := ⟨hm,a,b⟩
      simpa only [score,if_pos g,if_true,upper_iff] using h
    · intro m z hm a b
      have h := ok _ (member y 1 (by decide) a b)
      have g : eligible H u v m z := ⟨hm,a,b⟩
      simpa only [score,if_pos g,if_true,if_neg (by decide : ¬1=0),upper_iff] using h
    · intro m z hm a b bound
      have h := ok _ (member x 2 (by decide) a b)
      have g : eligible W u v m z := ⟨hm,a,b⟩
      have le : c≤e := (Nat.le_add_right c _).trans step
      simpa only [score,if_pos (And.intro g bound),if_neg (by decide : ¬2=0),
        if_neg (by decide : ¬2=1),along_iff le] using h

private theorem affine (W H u v : ℕ) (s : Slot)
    {k₁ k₂ k₃ l₁ l₂ l₃ c₁ c₂ c₃ e₁ e₂ e₃ : ℤ}
    (a : 2*k₃=k₁+k₂) (b : 2*l₃=l₁+l₂)
    (f : 2*c₃=c₁+c₂) (g : 2*e₃=e₁+e₂) :
    2*score W H u v s k₃ l₃ c₃ e₃ =
      score W H u v s k₁ l₁ c₁ e₁ + score W H u v s k₂ l₂ c₂ e₂ := by
  rw [show k₁=2*k₃-k₂ by omega,show l₁=2*l₃-l₂ by omega,
    show c₁=2*c₃-c₂ by omega,show e₁=2*e₃-e₂ by omega]
  dsimp only [score,upper,along]
  split_ifs <;> ring

def guard (W H u j r k l c e : ℕ) (side : Bool) : Prop :=
  if side then k≤H/u*j ∧ c+H/u≤e
  else H/u*j<k ∧ l≤W/u*r ∧ c+W/u≤e

def signed (W H u v : ℕ) (side : Bool) (s : Slot) (k l c e : ℕ) : ℤ :=
  if side then score W H u v s k l c e else score H W u v s l k c e

theorem side_iff (x : W+1<N) (y : H+1<N) (side : Bool) :
    Side W H u v j r k l c e side ↔
      guard W H u j r k l c e side ∧
      ∀ s ∈ slots N, signed W H u v side s k l c e≤0 := by
  cases side
  · simp only [Side,guard,signed,Bool.false_eq_true,if_false,rows_iff y x,and_assoc]
  · simp only [Side,guard,signed,if_true,rows_iff x y,and_assoc]

variable {k₁ k₂ k₃ l₁ l₂ l₃ c₁ c₂ c₃ e₁ e₂ e₃ : ℕ}

theorem guard_closed {side : Bool}
    (a : k₃+k₃=k₁+k₂) (b : l₃+l₃=l₁+l₂)
    (f : c₃+c₃=c₁+c₂) (g : e₃+e₃=e₁+e₂)
    (x : guard W H u j r k₁ l₁ c₁ e₁ side)
    (y : guard W H u j r k₂ l₂ c₂ e₂ side) : guard W H u j r k₃ l₃ c₃ e₃ side := by
  cases side <;> simp only [guard,Bool.false_eq_true,if_false,if_true] at x y ⊢ <;> omega

theorem signed_affine (W H u v : ℕ) (side : Bool) (s : Slot)
    (a : k₃+k₃=k₁+k₂) (b : l₃+l₃=l₁+l₂)
    (f : c₃+c₃=c₁+c₂) (g : e₃+e₃=e₁+e₂) :
    2*signed W H u v side s k₃ l₃ c₃ e₃ =
      signed W H u v side s k₁ l₁ c₁ e₁ + signed W H u v side s k₂ l₂ c₂ e₂ := by
  have twice {a b c : ℕ} (h : c+c=a+b) : 2*(c:ℤ)=a+b := by
    rw [two_mul]
    exact_mod_cast h
  cases side
  · exact affine _ _ _ _ s (twice b) (twice a) (twice f) (twice g)
  · exact affine _ _ _ _ s (twice a) (twice b) (twice f) (twice g)

#print axioms rows_iff
#print axioms side_iff
#print axioms guard_closed
#print axioms signed_affine
end PalletLoading.Support.Sampling.Certificates
