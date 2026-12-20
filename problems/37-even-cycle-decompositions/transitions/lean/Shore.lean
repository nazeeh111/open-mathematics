import Mixed

namespace Transitions.Descent

theorem counts (k l i j : Nat) (size : i + j = k + l)
    (a : 2*i ≤ 2*k + 2) (b : 2*j ≤ 2*l + 1) :
    (i = k+1 ∧ j + 1 = l) ∨ (i = k ∧ j = l) := by omega

theorem nonzeroPlane (k l i j : Nat) (size : i + j = k + l)
    (a : 2*i ≤ 2*k + 2) (b : 2*j ≤ 2*l + 1)
    (common : i ≠ k+1) : i = k ∧ j = l := by
  rcases counts k l i j size a b with p|p
  · exact False.elim (common p.1)
  · exact p

/-- A point in the joint kernel that already lies entirely on one
    shore forces the projection of the generator to be zero. -/
theorem pureKernel {A B : Type} (K : A → B → Prop)
    (za : A) (zb : B) (x u : A) (y : B)
    (line : ∀ a b, K a b → (a = za ∧ b = zb) ∨ (a = x ∧ b = y))
    (hx : K u zb) (nz : u ≠ za) : y = zb := by
  rcases line _ _ hx with e|e
  · exact False.elim (nz e.1)
  · exact e.2.symm

variable {E F D : Type}

theorem projection {a : E → E → E} {b : F → F → F} {zero : E} {nil : F}
    {K : E → Prop} {T : F → Prop} (f : E → F)
    (sum : ∀ x y, f (a x y) = b (f x) (f y)) (origin : f zero = nil)
    (images : ∀ x, K x → f x = nil ∨ T (f x)) :
    ∀ x, Span a zero K x → Span b nil T (f x) := by
  intro x hx
  induction hx with
  | empty => rw [origin]; exact .empty
  | term p =>
    rcases images _ p with z|g
    · rw [z]; exact .empty
    · exact .term g
  | sum _ _ u v => rw [sum]; exact .sum u v

theorem inherits {a : E → E → E} {b : F → F → F} {zero : E} {nil : F}
    {K : E → Prop} {T : F → Prop} (f : E → F)
    (sum : ∀ x y, f (a x y) = b (f x) (f y)) (origin : f zero = nil)
    (images : ∀ x, K x → f x = nil ∨ T (f x))
    (onto : ∀ y, ∃ x, f x = y) (generates : ∀ x, Span a zero K x) :
    ∀ y, Span b nil T y := by
  intro y
  obtain ⟨x,rfl⟩ := onto y
  exact projection f sum origin images x (generates x)

theorem agree {a : E → E → E} {nil : E} {T : E → Prop}
    {H G : E → Bool} (h : Lin a nil H) (g : Lin a nil G)
    (same : ∀ x, T x → H x = G x) :
    ∀ x, Span a nil T x → H x = G x := by
  intro x hx
  induction hx with
  | empty => rw [h.empty,g.empty]
  | term p => exact same _ p
  | sum _ _ u v => rw [h.sum,g.sum,u,v]

/-- Parity on the newly determined plane. Use E for the projected
    local-value space on the even shore. -/
theorem transfer (a : E → E → E) (nil : E) (T : E → Prop) (t : E → D)
    (onto : ∀ d, ∃ y, t y = d) (span : ∀ y, Span a nil T y)
    (old : E → Bool) (lifted site : D → Bool)
    (lin1 : Lin a nil (fun y => old y ^^ lifted (t y)))
    (lin2 : Lin a nil (fun y => old y ^^ site (t y)))
    (one : ∀ y, T y → (old y ^^ lifted (t y)) = true)
    (unit : ∀ y, T y → (old y ^^ site (t y)) = true) :
    ∀ d, lifted d = site d := by
  intro d
  obtain ⟨y,rfl⟩ := onto d
  have e : (old y ^^ lifted (t y)) = (old y ^^ site (t y)) :=
    agree lin1 lin2 (fun x hx => (one x hx).trans (unit x hx).symm) y (span y)
  exact (show ∀ i j k : Bool, (i ^^ j) = (i ^^ k) → j = k by decide) _ _ _ e

theorem closureKernel (Q : E → Bool) (site : D → Bool) (sectionMap : D → E)
    (plane : ∀ d, Q (sectionMap d) = site d) (d : D) :
    (Q (sectionMap d) ^^ site d) = false := by rw [plane,Bool.xor_self]

theorem doubleCross (a b : Nat) (x : a % 2 = 1) (y : b % 2 = 1) :
    (a+b+3) % 2 = 1 := by omega

theorem doubleCap (a : Nat) (x : a % 2 = 1) : (a+2) % 2 = 1 := by omega

theorem capChoice (a b : Nat) (x : a % 2 = 0) (y : b % 2 = 0)
    (used : a+b ≤ 2) : a = 0 ∨ b = 0 := by omega

theorem lowerSize (n b : Nat) (minimal : n ≤ 2*(b+1)-1) :
    (n-1)/2 ≤ b := by omega

theorem portCost (d a k c l : Nat)
    (restored : 6 + 2*c ≤ 2*d + 2*a + 4)
    (visited : a ≤ l) (cost : 2*d+l ≤ k+c) : d+1 ≤ k := by omega

theorem tightPort (a k c l : Nat) (boundary : 6 ≤ 4 + 2*a)
    (restored : 6 + 2*c ≤ 4 + 2*a + 4)
    (visited : a ≤ l) (cost : 4+l ≤ k+c) (loss : k < 4) :
    k = 3 ∧ 2 ≤ c ∧ a = c-1 ∧ l = a ∧ 8 + 2*a = 6 + 2*c := by omega

theorem payment (d p : Nat) (deficit : 1 ≤ d)
    (upper : 2*d+2 ≤ p) (bound : p ≤ 3) : False := by omega

theorem deficit (n t : Nat) (cost : n ≤ 3*t+1) :
    t-2 ≤ 7*t - 2*n := by omega

end Transitions.Descent
