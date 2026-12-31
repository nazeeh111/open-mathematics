import Std

/-! A path of n steps on two alternating pages. The orientation of a
rank interval is retained. All indices of columns include their endpoints. -/
namespace Ribbon

variable {a b z : Nat}

def mid (a b z : Nat) := (a < z ∧ z < b) ∨ (b < z ∧ z < a)
def free (a b c d : Nat) := mid a b c ↔ mid a b d

theorem mid.rev : mid a b z ↔ mid b a z := Or.comm
theorem mid.bounds {a b z : Nat} : mid a b z ↔ min a b < z ∧ z < max a b := by
  unfold mid;omega

theorem free.rev₁ {a b c d : Nat} (e : free a b c d) : free b a c d := by
  unfold free
  rw [mid.rev (a:=b),mid.rev (a:=b)]
  exact e

theorem free.rev₂ {a b c d : Nat} (e : free a b c d) : free a b d c := Iff.symm e

theorem free.swap {a b c d : Nat} (e : free a b c d)
    (ac : a≠c) (ad : a≠d) (bc : b≠c) (bd : b≠d) : free c d a b := by
  unfold free mid at e ⊢;omega

abbrev Order := Nat → Bool → Nat
def low (w : Order) (i : Nat) := min (w i false) (w i true)
def high (w : Order) (i : Nat) := max (w i false) (w i true)
def below (w : Order) (i j : Nat) := high w i < low w j
def sep (w : Order) (i j : Nat) := below w i j ∨ below w j i
def encl (w : Order) (i j : Nat) := low w i < low w j ∧ high w j < high w i
def under (w : Order) (i z : Nat) := mid (w i false) (w i true) z

/-- Directed view of an undirected step. -/
structure Edge (n p i j : Nat) : Prop where
  left : i ≤ n
  right : j ≤ n
  step : (j=i+1 ∧ p=i%2) ∨ (i=j+1 ∧ p=j%2)

def edge (i j : Nat) := min i j

structure Legal (n : Nat) (w : Order) : Prop where
  inj : ∀ {i j s t}, i≤n → j≤n → w i s = w j t → i=j ∧ s=t
  seam : ∀ {i j}, i≤n → j≤n → i≠j → free (w i false) (w i true) (w j false) (w j true)
  links : ∀ {i j s t}, i<n → j<n → i%2=j%2 → (i≠j ∨ s≠t) →
    free (w i s) (w (i+1) s) (w j t) (w (j+1) t)

/-- Same local comparisons, including the original seam. -/
structure Same (n : Nat) (w w' : Order) : Prop where
  seam : ∀ {i}, i≤n → (w' i false < w' i true ↔ w i false < w i true)
  links : ∀ {i}, i<n → ∀ s, (w' i s < w' (i+1) s ↔ w i s < w (i+1) s)

variable {n i j k l x y u v p c d : Nat} {w w' w'' : Order} {s t : Bool}

theorem Same.refl (n : Nat) (w : Order) : Same n w w := ⟨fun _ => .rfl,fun _ _ => .rfl⟩
theorem Same.trans (h : Same n w w') (g : Same n w' w'') : Same n w w'' :=
  ⟨fun a => (g.seam a).trans (h.seam a),fun a s => (g.links a s).trans (h.links a s)⟩

theorem Edge.rev (h : Edge n p i j) : Edge n p j i := ⟨h.right,h.left,h.step.symm⟩
theorem Edge.diff (h : Edge n p i j) : i ≠ j := by have := h.step;omega
theorem Edge.page (h : Edge n p i j) : p=edge i j%2 := by have := h.step;unfold edge;omega
theorem Edge.le (h : Edge n p i j) : edge i j < n := by
  have := h.left;have := h.right;have := h.diff;unfold edge;omega
theorem Edge.one (h : Edge n p i j) (g : Edge n p i k) : j=k := by
  have := h.step;have := g.step;omega
theorem forward (l : i<n) : Edge n (i%2) i (i+1) := ⟨by omega,l,.inl ⟨rfl,rfl⟩⟩
theorem Edge.either (e : Edge n p i j) :
    (i=edge i j ∧ j=edge i j+1) ∨ (j=edge i j ∧ i=edge i j+1) := by
  have := e.step;unfold edge;omega

theorem Legal.ne (h : Legal n w) (i0 : i≤n) (j0 : j≤n) (ij : i≠j ∨ s≠t) :
    w i s ≠ w j t := by
  intro f
  have := h.inj i0 j0 f
  exact ij.elim (· this.1) (· this.2)

theorem Legal.order (h : Legal n w) (i0 : i≤n) : low w i < high w i := by
  have := h.ne (s:=false) (t:=true) i0 i0 (.inr (by decide))
  unfold low high;omega

theorem Legal.other (h : Legal n w) (i0 : i≤n) (j0 : j≤n) (ij : i≠j) :
    w i false ≠ w j false ∧ w i false ≠ w j true ∧
    w i true ≠ w j false ∧ w i true ≠ w j true :=
  ⟨h.ne i0 j0 (.inl ij),h.ne i0 j0 (.inl ij),
    h.ne i0 j0 (.inl ij),h.ne i0 j0 (.inl ij)⟩

theorem Legal.lam (h : Legal n w) (i0 : i≤n) (j0 : j≤n) (ij : i≠j) :
    sep w i j ∨ encl w i j ∨ encl w j i := by
  have := h.other i0 j0 ij
  have b := h.seam i0 j0 ij
  unfold free mid at b
  unfold sep below encl low high
  omega

theorem Legal.inside (h : Legal n w) (i0 : i≤n) (j0 : j≤n) (s : Bool) :
    under w i (w j s) ↔ encl w i j := by
  by_cases d : i=j
  · subst j;cases s <;> unfold under mid encl <;> omega
  have := h.lam i0 j0 d
  unfold sep below encl at this
  unfold under encl
  rw [mid.bounds]
  unfold low high at *
  cases s <;> omega

theorem wall_bounds (w : Order) (i : Nat) (s : Bool) :
    low w i ≤ w i s ∧ w i s ≤ high w i := by
  cases s <;> unfold low high <;> omega

theorem encl.lt (h : encl w i j) : low w i < low w j := h.1
theorem encl.ne (h : encl w i j) : i≠j := fun e => (Nat.ne_of_lt h.1) (congrArg (low w) e)
theorem encl.trans (h : encl w i j) (g : encl w j k) : encl w i k :=
  ⟨Nat.lt_trans h.1 g.1,Nat.lt_trans g.2 h.2⟩
theorem encl.irrefl (i : Nat) : ¬encl w i i := fun h => h.ne rfl
theorem encl.asymm (h : encl w i j) : ¬encl w j i :=
  fun g => (h.trans g).ne rfl
theorem sep.rev (h : sep w i j) : sep w j i := h.symm
theorem sep.ne (h : sep w i j) : i≠j := by
  intro hj;subst j
  unfold sep below high low at h
  omega
theorem sep.out (h : sep w i j) : ¬ encl w i j := by
  have := wall_bounds w j true
  unfold sep below at h;unfold encl;omega

theorem sep.ins (h : sep w i j) (k0 : encl w i k) : sep w k j := by
  unfold sep below at h ⊢;unfold encl at k0;omega
theorem sep.exc (h : sep w i j) (k0 : encl w i k) : ¬encl w j k := (h.ins k0).rev.out

theorem Legal.chain (h : Legal n w) (i0 : i≤n) (j0 : j≤n)
    (a : encl w i k) (b : encl w j k) : i=j ∨ encl w i j ∨ encl w j i := by
  by_cases e : i=j
  · exact .inl e
  exact .inr ((h.lam i0 j0 e).resolve_left (fun q => q.exc a b))

theorem Legal.parallel (h : Legal n w) (e : Edge n p i j) (d : Edge n p k l)
    (ne : edge i j ≠ edge k l ∨ s≠t) :
    free (w i s) (w j s) (w k t) (w l t) := by
  have u := h.links e.le d.le (e.page.symm.trans d.page) ne
  rcases e.either with ⟨e1,e2⟩|⟨e1,e2⟩ <;>
    rcases d.either with ⟨d1,d2⟩|⟨d1,d2⟩
  · rw [← e1,← d1] at u
    rw [← e1] at e2;rw [← d1] at d2;rw [e2,d2];exact u
  · rw [← e1,← d1] at u
    rw [← e1] at e2;rw [← d1] at d2;rw [e2,d2];exact u.rev₂
  · rw [← e1,← d1] at u
    rw [← e1] at e2;rw [← d1] at d2;rw [e2,d2];exact u.rev₁
  rw [← e1,← d1] at u
  rw [← e1] at e2;rw [← d1] at d2;rw [e2,d2];exact u.rev₁.rev₂

end Ribbon
