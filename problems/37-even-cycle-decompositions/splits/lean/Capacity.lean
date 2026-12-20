import Std

namespace Quartic.Capacity

/-- q is floor of half the projected rank (the rank is 2q+1).
    x counts sites of a maximum independent set in this block.
    z is the dimension of relations contributed to D. -/
structure Block where
  size : Nat
  q : Nat
  x : Nat
  z : Nat
  room : 2*q+1 ≤ size
  relation : 2*x ≤ 2*q+1+z

def tot (b : List Block) (f : Block → Nat) := (b.map f).sum

theorem lower (b : Block) : b.x ≤ b.q+b.z := by have := b.relation; omega

theorem totalLower (bs : List Block) : tot bs Block.x ≤ tot bs Block.q + tot bs Block.z := by
  induction bs with
  | nil => simp [tot]
  | cons b bs ih =>
    have := lower b
    simp only [tot,List.map_cons,List.sum_cons] at ih ⊢
    omega

theorem tight (bs : List Block) (d : Nat)
    (matchEq : tot bs Block.x = tot bs Block.q + d)
    (inject : tot bs Block.z ≤ d) :
    tot bs Block.z = d ∧ ∀ b ∈ bs, b.x = b.q+b.z ∧ b.z ≤ 1 := by
  have := totalLower bs
  refine ⟨by omega, ?_⟩
  clear this
  induction bs generalizing d with
  | nil => simp
  | cons b bs ih =>
    have h := lower b
    have k := totalLower bs
    have t := b.relation
    simp only [tot,List.map_cons,List.sum_cons] at matchEq inject k
    rw [List.forall_mem_cons]
    exact ⟨by omega, ih (tot bs Block.z) (by unfold tot; omega) (Nat.le_refl _)⟩

/-- A block can supply at most one direction outside Lambda and
    can supply it only from a relation in a nonfull block. -/
def outside (b : Block) := min b.z (min 1 (b.size-(2*b.q+1)))

theorem missing (b : Block) : 2*b.q+1+outside b ≤ b.size := by
  have := b.room
  unfold outside
  omega

theorem outsideSum (bs : List Block) :
    2*tot bs Block.q + bs.length + tot bs outside ≤ tot bs Block.size := by
  induction bs with
  | nil => simp [tot]
  | cons b bs ih =>
    have := missing b
    simp only [tot,List.map_cons,List.sum_cons,List.length_cons] at ih ⊢
    omega

theorem oneShort (bs : List Block) (d eta : Nat)
    (dim : tot bs Block.size + eta = 2*tot bs Block.q + bs.length + d)
    (supply : d ≤ eta + tot bs outside)
    (each : ∀ b ∈ bs, b.x = b.q+b.z ∧ b.z ≤ 1) :
    ∀ b ∈ bs, b.size = 2*b.q+1 ∨
      (b.size = 2*b.q+2 ∧ b.x = b.q+1 ∧ 2*b.x = b.size) := by
  have e : tot bs Block.size = 2*tot bs Block.q+bs.length+tot bs outside := by
    have := outsideSum bs
    omega
  clear dim supply
  induction bs with
  | nil => simp
  | cons b bs ih =>
    have h := missing b
    have q := outsideSum bs
    rw [List.forall_mem_cons] at each ⊢
    have j := each.1
    simp only [tot,List.map_cons,List.sum_cons,List.length_cons] at e q
    constructor
    · unfold outside at h e q
      omega
    · exact ih each.2 (by unfold tot; omega)

theorem leftover (n groups q d eta pairs : Nat)
    (dim : n+eta = 2*q+groups+d) (chosen : pairs=q+d) :
    n+eta+d = 2*pairs+groups := by omega

end Quartic.Capacity
