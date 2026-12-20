import Std
/- Compression of three conditions. One bit is shared by the left lists.
   The right side of the first condition depends on the other two bits. -/
namespace Boundary.Square

def triple (L : Bool → Prop) (R : Bool → Bool → Prop)
    (a b c d u v w : Bool) : Prop :=
  (L u ∨ R v w) ∧ (u = a ∨ v = c) ∧ (u = b ∨ w = d)

/-- A witness satisfying the two singletons while missing the large group
    determines the whole truth function, including when the left bit is fixed. -/
theorem eliminate (L : Bool → Prop) (R : Bool → Bool → Prop)
    (a b c d : Bool)
    (transfer : ∀ t, ¬ L t → t ≠ a ∧ t ≠ b)
    (witness : ∃ t x y, ¬ (L t ∨ R x y) ∧ (t = a ∨ x = c) ∧ (t = b ∨ y = d)) :
    ∀ u v w, triple L R a b c d u v w ↔ u = a := by
  obtain ⟨t, x, y, h, hx, hy⟩ := witness
  have l : ¬ L t := fun hl => h (.inl hl)
  obtain ⟨ha, hb⟩ := transfer t l
  have eq : b = a := by cases a <;> cases b <;> cases t <;> simp_all
  have xc := hx.resolve_left ha
  have yd := hy.resolve_left hb
  subst x
  subst y
  subst b
  intro u v w
  constructor
  · rintro ⟨main, fv, gw⟩
    by_cases hu : u = a
    · exact hu
    have ut : u = t := by cases u <;> cases a <;> cases t <;> simp_all
    have vc := fv.resolve_left hu
    have wd := gw.resolve_left hu
    rw [ut, vc, wd] at main
    exact (h main).elim
  · intro hu
    have hl : L u := by
      apply Classical.byContradiction
      intro h0
      exact (transfer _ h0).1 hu
    exact ⟨.inl hl, .inl hu, .inl hu⟩

def missed {α : Type} (P : α → Prop) (others : List (α → Prop)) : Prop :=
  ¬ ∃ x, P x ∧ ∀ Q ∈ others, Q x

def minimal {α : Type} (P : α → Prop) (others : List (α → Prop)) : Prop :=
  missed P others ∧ (∃ x, ∀ Q ∈ others, Q x) ∧
    (∀ Q ∈ others, ∃ x, P x ∧ ∀ F ∈ others, F ≠ Q → F x)

theorem replaceTriple {α : Type} {B F G E : α → Prop}
    {others : List (α → Prop)}
    (unsat : ¬ ∃ x, (B x ∧ F x ∧ G x) ∧ ∀ Q ∈ others, Q x)
    (dropB : ∃ x, F x ∧ G x ∧ ∀ Q ∈ others, Q x)
    (dropQ : ∀ Q ∈ others, ∃ x, (B x ∧ F x ∧ G x) ∧
      ∀ A ∈ others, A ≠ Q → A x)
    (he : ∀ x, (B x ∧ F x ∧ G x) ↔ E x) :
    minimal E others := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨x, h, rest⟩
    exact unsat ⟨x, (he x).mpr h, rest⟩
  · obtain ⟨x, _, _, rest⟩ := dropB
    exact ⟨x, rest⟩
  · intro Q mem
    obtain ⟨x, h, rest⟩ := dropQ Q mem
    exact ⟨x, (he x).mp h, rest⟩

/-- A nonzero retained linear combination makes one of the two old bits
    recoverable from the other one and retained data. -/
theorem retained (a b c x y z : Bool)
    (relation : a ^^ b ^^ c = false)
    (other : x ^^ y ^^ z = false)
    (same : c = z) (one : a = x) : b = y := by
  subst z
  subst x
  cases a <;> cases b <;> cases c <;> cases y <;> simp_all

theorem rankContradiction (n r r' : Nat) (excess : n = r + 1)
    (loss : r ≤ r' + 1) (critical : r' + 2 < n) : False := by omega

/-- Two pairs through four visits, with a common visit contributing zero. -/
theorem cancel (f g f' g' : Bool) (same : f = f')
    (parity : f ^^ g ^^ f' ^^ g' = false) : g = g' := by
  subst f'
  cases f <;> cases g <;> cases g' <;> simp_all


/-- Port costs for a disjoint family of charged components. -/
structure Zone where
  cost : Nat
  ports : Nat
  pos : 1 ≤ cost
  cap : cost ≤ 2
  needs : cost + 2 ≤ ports

def cost (zs : List Zone) := (zs.map Zone.cost).sum
def ports (zs : List Zone) := (zs.map Zone.ports).sum

theorem totals (zs : List Zone) :
    cost zs ≤ 2 * zs.length ∧ cost zs + 2 * zs.length ≤ ports zs := by
  induction zs with
  | nil => simp [cost, ports]
  | cons a zs ih =>
    have := a.cap
    have := a.needs
    simp only [cost,ports,List.length_cons,List.map_cons,List.sum_cons] at *
    omega

theorem saturation (zs : List Zone) (d : Nat)
    (critical : 1 ≤ d) (budget : 2*d+2 ≤ cost zs) (ends : ports zs ≤ 8) :
    d = 1 ∧ ∃ a b : Zone, zs = [a,b] ∧ a.cost = 2 ∧ b.cost = 2 ∧
      a.ports = 4 ∧ b.ports = 4 := by
  have := totals zs
  have len : zs.length = 2 := by omega
  refine ⟨by omega, ?_⟩
  cases zs with
  | nil => simp at len
  | cons a xs =>
    cases xs with
    | nil => simp at len
    | cons b ys =>
      have nil : ys = [] := by simpa using len
      subst ys
      have := a.cap
      have := b.cap
      have := a.needs
      have := b.needs
      simp only [cost,ports,List.map_cons,List.sum_cons,List.map_nil,List.sum_nil] at budget ends
      exact ⟨a,b,rfl,by omega,by omega,by omega,by omega⟩

/-- Equality forces two separate internal visits on two edges. -/
theorem visits (b g a l t : Nat)
    (cut : 8 ≤ b+g+2*a) (ports4 : 4 ≤ g) (direct : g ≤ 4+t)
    (charge : b+l+t = 2) (edges : a ≤ l) :
    b=0 ∧ t=0 ∧ g=4 ∧ l=2 ∧ a=2 := by omega

theorem evenSize (s q r : Nat) (cycles : s = r+1) (odd : r = 2*q+1) :
    s=2*(q+1) := by omega

theorem cannotCoincide (n a b k : Nat) (odd : n=2*k+1)
    (all : n=4+2*a+2*b+2) : False := by omega

end Boundary.Square
