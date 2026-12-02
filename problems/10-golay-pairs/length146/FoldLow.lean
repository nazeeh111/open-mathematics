import Std

namespace FoldLow

abbrev Coeff := Nat → Bool

/-- Ordinary coefficient shift by d, with zero extension to negative indices. -/
def shift (d : Nat) (q : Coeff) (i : Nat) : Bool := if d≤i then q (i-d) else false

/-- (1+z^p)^3 q over the binary field, expanded in the ordinary polynomial ring. -/
def cubic (p : Nat) (q : Coeff) (i : Nat) : Bool :=
  (q i ^^ shift p q i) ^^ (shift (2*p) q i ^^ shift (3*p) q i)

/-- Given cubic divisibility and the degree and reciprocity of the original
defect, its first m ordinary coefficients decide equality identically. -/
theorem ordinary_zero (m : Nat) (q f : Coeff)
    (hprod : ∀ i, f i=cubic (2*m+1) q i)
    (hdeg : ∀ i, 2*m≤i → q i=false)
    (hrev : ∀ i, i≤4*(2*m+1)-2 → f i=f (4*(2*m+1)-2-i))
    (hlow : ∀ i, i<m → f i=false) :
    ∀ i, f i=false := by
  let p := 2*m+1
  have hp : p=2*m+1 := rfl
  have first (i : Nat) (hi : i<p) : f i=q i := by
    rw [hprod]
    have h1 : ¬2*m+1≤i := by omega
    have h2 : ¬2*(2*m+1)≤i := by omega
    have h3 : ¬3*(2*m+1)≤i := by omega
    simp [cubic,shift,h1,h2,h3]
  have last (j : Nat) (hj : j<2*m) : f (3*p+j)=q j := by
    rw [hprod]
    have h1 : 2*m+1≤3*p+j := by omega
    have h2 : 2*(2*m+1)≤3*p+j := by omega
    have h3 : 3*(2*m+1)≤3*p+j := by omega
    have hz1 := hdeg (3*p+j) (by omega)
    have hz2 := hdeg (3*p+j-(2*m+1)) (by omega)
    have hz3 := hdeg (3*p+j-2*(2*m+1)) (by omega)
    have id : 3*p+j-3*(2*m+1)=j := by omega
    simp [cubic,shift,h1,h2,h3,hz1,hz2,hz3,id]
  have hq (j : Nat) : q j=false := by
    by_cases hj : 2*m≤j
    · exact hdeg j hj
    by_cases hj' : j<m
    · rw [← first j (by omega)]; exact hlow j hj'
    let k := 2*m-1-j
    have hk : k<m := by dsimp [k]; omega
    have eq : 4*(2*m+1)-2-k=3*p+j := by dsimp [k]; omega
    have rev := hrev k (by omega)
    rw [eq,last j (by omega)] at rev
    exact rev.symm.trans (hlow k hk)
  intro j
  rw [hprod]
  simp [cubic,shift,hq]

#print axioms ordinary_zero
end FoldLow
