import QuaternaryLiftEnergy
import Mathlib.Algebra.Field.ZMod

namespace QuaternaryFilterEquation
open scoped BigOperators
open QuaternaryShiftGram QuaternaryBlockSigns QuaternaryLiftEnergy

/-- The coefficient at t in A W* - u B W, with the original binary rows
zero-extended beyond positions 0,...,n-1. The occupied exponents of W
are the elements of support. Reversal is centered at the supplied degree d. -/
def coefficient (n : ℕ) (d : ℤ) (support : Finset ℤ) (a b : Golay.Row)
    (p : ℕ) (u : ZMod p) (w : support → ZMod p) (t : ℤ) : ZMod p :=
  ∑ j : support, red p u (pad n (extend a) (t-(d-j)), -pad n (extend b) (t-j))*w j

/-- Every covered index is the sum of its zero-padded copies translated
by the touched blocks, with exactly one potentially nonzero summand. -/
theorem tilde_expansion (n : ℕ) [NeZero n] (B : Finset ℤ) (e : B → Bool)
    (x : ℤ → ℤ) (z : ℤ) (covered : z/(n:ℤ)∈B) :
    tilde n B e x z = ∑ t : B, sign (e t)*pad n x (z-t.val*n) := by
  let q : B:=⟨z/n,covered⟩
  have hn : 0<(n:ℤ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  rw [Finset.sum_eq_single q]
  · have eq : z-q.val*n = z%n := by
      have h:=Int.emod_add_ediv z n
      rw [Int.mul_comm (n:ℤ)] at h
      dsimp [q]; omega
    rw [eq,pad,if_pos ⟨Int.emod_nonneg _ (Ne.symm (ne_of_lt hn)),Int.emod_lt_of_pos _ hn⟩]
    simp [tilde,covered,q]
  · intro t _ h
    have off : ¬(0≤z-t.val*n ∧ z-t.val*n<n) := by
      intro range
      have eq : z/(n:ℤ)=t.val := (Int.ediv_eq_iff_of_pos hn).mpr (by omega)
      exact h (Subtype.ext eq.symm)
    rw [pad,if_neg off,mul_zero]
  · simp

private theorem in_blocks (n : ℕ) [NeZero n] (s : Finset ℤ) (k : ZMod n)
    (r : ℤ) (hr : r∈s) : ((k.val:ℤ)-r)/n∈blocksFor n s :=
  Finset.mem_biUnion.mpr ⟨k,Finset.mem_univ _,Finset.mem_image.mpr ⟨r,hr,rfl⟩⟩

theorem unnormalized_dependency (n : ℕ) [NeZero n] (s support : Finset ℤ)
    (a b : Golay.Row) (d : ℤ) (cover : ∀ j∈support, d-j∈s ∧ j∈s)
    (p : ℕ) (u : ZMod p) (w : support → ZMod p)
    (equation : ∀ t, coefficient n d support a b p u w t=0) (r : Sample n s) :
    ∑ j : support, red p u (column n s a b r.1 r.2 d j)*w j=0 := by
  let B:=blocksFor n s
  let k : ℤ:=r.2.val
  let tap (t : B) (j : support) : Gaussian :=
    (pad n (extend a) (k-t.val*n-(d-j)), -pad n (extend b) (k-t.val*n-j))
  have each (j : support) : red p u (column n s a b r.1 r.2 d j)=
      ∑ t : B, (sign (r.1 t):ZMod p)*red p u (tap t j) := by
    unfold column red
    simp only
    rw [tilde_expansion _ _ _ _ _ (in_blocks n s r.2 _ (cover j j.2).1),
        tilde_expansion _ _ _ _ _ (in_blocks n s r.2 _ (cover j j.2).2)]
    push_cast
    rw [mul_neg,Finset.mul_sum,←Finset.sum_neg_distrib,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro t _
    have h₁ : (r.2.val:ℤ)-(d-j)-t.val*n=k-t.val*n-(d-j) := by dsimp [k]; omega
    have h₂ : (r.2.val:ℤ)-j-t.val*n=k-t.val*n-j := by dsimp [k]; omega
    rw [h₁,h₂]
    dsimp [tap]; push_cast; ring
  have terms (j : support) : red p u (column n s a b r.1 r.2 d j)*w j =
      ∑ t : B, (sign (r.1 t):ZMod p)*(red p u (tap t j)*w j) := by
    rw [each,Finset.sum_mul]
    exact Finset.sum_congr rfl fun t _ => mul_assoc _ _ _
  simp_rw [terms]
  rw [Finset.sum_comm]
  simp_rw [←Finset.mul_sum]
  apply Finset.sum_eq_zero
  intro t _
  change (sign (r.1 t):ZMod p)*coefficient n d support a b p u w (k-t.val*n)=0
  rw [equation,mul_zero]

private theorem signed_unit (n : ℕ) [NeZero n] (B : Finset ℤ) (e : B → Bool)
    (x : Golay.Row) (hx : Golay.binary n x) (z : ℤ) :
    tilde n B e (extend x) z=1 ∨ tilde n B e (extend x) z= -1 := by
  have hn : 0<(n:ℤ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have lo:=Int.emod_nonneg z (Ne.symm (ne_of_lt hn))
  have hi:=Int.emod_lt_of_pos z hn
  have h:=hx (z%(n:ℤ)).toNat (by omega)
  unfold tilde extend
  split
  · rename_i q
    rcases h with h|h <;> rw [h] <;> cases e ⟨z/n,q⟩ <;> decide
  · rcases h with h|h <;> rw [h] <;> decide

theorem phase_red (p : ℕ) (u : ZMod p) (root : u*u= -1) (z : Gaussian)
    (re : z.1=1 ∨ z.1= -1) (im : z.2=1 ∨ z.2= -1) :
    red p u z = (1+u)*red p u (phase z) := by
  unfold red phase
  rcases re with re|re <;> rcases im with im|im <;> simp only [re,im] <;>
    norm_num <;> ring_nf <;> rw [sq,root] <;> ring

theorem normalized_dependency (n : ℕ) [NeZero n] (s support : Finset ℤ) (a b : Golay.Row)
    (d : ℤ) (ha : Golay.binary n a) (hb : Golay.binary n b)
    (cover : ∀ j∈support, d-j∈s ∧ j∈s)
    (p : ℕ) [Fact p.Prime] (hp : 2<p) (u : ZMod p) (root : u*u= -1)
    (w : support → ZMod p) (equation : ∀ t, coefficient n d support a b p u w t=0)
    (r : Sample n s) : ∑ j, red p u (golayColumn n s support a b d r j)*w j=0 := by
  have nz : 1+u≠0 := by
    intro bad
    have q : u= -1 := by linear_combination bad
    rw [q,neg_mul_neg,one_mul] at root
    have two : ((2:ℤ):ZMod p)=0 := by push_cast; linear_combination root
    have dvd:=(ZMod.intCast_zmod_eq_zero_iff_dvd 2 p).mp two
    have le:=Int.le_of_dvd (by decide : (0:ℤ)<2) dvd
    omega
  have each (j : support) :
      red p u (column n s a b r.1 r.2 d j) =
        (1+u)*red p u (golayColumn n s support a b d r j) := by
    apply phase_red p u root
    · exact signed_unit n _ _ a ha _
    · have hb':=signed_unit n (blocksFor n s) r.1 b hb ((r.2.val:ℤ)-j)
      change (-tilde n _ r.1 (extend b) (r.2.val-j))=1 ∨ (-tilde n _ r.1 (extend b) (r.2.val-j))= -1
      rcases hb' with q|q <;> rw [q] <;> decide
  have raw:=unnormalized_dependency n s support a b d cover p u w equation r
  simp_rw [each,mul_assoc,←Finset.mul_sum] at raw
  exact (mul_eq_zero.mp raw).resolve_left nz

#print axioms unnormalized_dependency
#print axioms normalized_dependency
end QuaternaryFilterEquation
