import Std

/- In a kernel test the vector has a common value on two terminals,
and the opposite value on the other one. The test's total is the
evaluation of the weighting on the kernel vector. -/
namespace Routing.Bypass

inductive Port | a | b | c deriving DecidableEq
open Port

def next : Port → Port
  | a => b
  | b => c
  | c => a

structure Test where
  special : Port
  common : Bool
  value : Bool

def Test.read (p : Test) (i : Port) : Bool :=
  if i = p.special then !p.common else p.common

def Solves (p : Test) (t : Bool) (i : Port) : Prop :=
  ∃ x y : Bool, (x ^^ y) = t ∧
    ((x && p.read (next i)) ^^ (y && p.read (next (next i)))) = p.value

def change (p : Test) (t : Bool) (i : Port) : Bool :=
  p.value ^^ (t && p.read i)

theorem diff (p : Test) (i : Port) (h : i ≠ p.special) :
    p.read (next i) ≠ p.read (next (next i)) := by
  cases p with
  | mk d c w =>
    cases d <;> cases i <;> cases c <;> simp_all [Test.read,next]

theorem choose {p : Test} {i : Port} (t : Bool) (h : i ≠ p.special) : Solves p t i := by
  have table : ∀ d e u v : Bool, d ≠ e →
      ∃ x y : Bool, (x ^^ y) = u ∧ ((x && d) ^^ (y && e)) = v := by decide
  exact table _ _ t _ (diff p i h)

theorem openSpecial (p : Test) (ok : p.value = p.common) :
    Solves p true p.special ∧ change p true p.special = true := by
  constructor
  · refine ⟨true,false,rfl,?_⟩
    rw [ok]
    cases p with
    | mk d c w => cases d <;> simp [Test.read,next]
  · simp [change,Test.read,ok]

theorem other (p : Test) (ok : p.value ≠ p.common)
    (i : Port) (h : i ≠ p.special) : change p true i = true := by
  simp only [change,Test.read,ite_eq_right h]
  exact (show ∀ a b : Bool, a ≠ b → (a ^^ (true && b)) = true by decide) _ _ ok

def Full (B : Port → Bool → Prop) (i : Port) := ∀ b, B i b

def Supplies (B : Port → Bool → Prop) (t : Bool) (p : Test) :=
  ∀ i, Solves p t i → ∃ b, B i b ∧ B i (b ^^ change p t i)

theorem full {B : Port → Bool → Prop} {t : Bool} {p : Test}
    (sup : Supplies B t p) (i : Port) (ok : Solves p t i)
    (c : change p t i = true) : Full B i := by
  obtain ⟨b,x,y⟩ := sup i ok
  rw [c] at y
  intro e
  cases b <;> cases e <;> first | exact x | exact y

theorem nonempty {B : Port → Bool → Prop} {t : Bool} {p q : Test}
    (d : p.special ≠ q.special)
    (s : Supplies B t p) (u : Supplies B t q) (i : Port) : ∃ b, B i b := by
  by_cases e : i = p.special
  · obtain ⟨b,x,_⟩ := u i (choose _ (e ▸ d))
    exact ⟨b,x⟩
  · obtain ⟨b,x,_⟩ := s i (choose _ e)
    exact ⟨b,x⟩

theorem odd {B : Port → Bool → Prop} {p q : Test}
    (d : p.special ≠ q.special)
    (s : Supplies B true p) (u : Supplies B true q) :
    ∃ r : Port, ∀ i, i ≠ r → Full B i := by
  by_cases e : p.value = p.common
  · by_cases f : q.value = q.common
    · have a1 := full s _ (openSpecial p e).1 (openSpecial p e).2
      have a2 := full u _ (openSpecial q f).1 (openSpecial q f).2
      have left : ∀ i j : Port, i ≠ j → ∃ r, ∀ x, x ≠ r → x=i ∨ x=j := by
        intro i j h
        refine ⟨(if i≠a ∧ j≠a then a else if i≠b ∧ j≠b then b else c),?_⟩
        intro x
        cases i <;> cases j <;> cases x <;> simp_all
      obtain ⟨r,hr⟩ := left _ _ d
      refine ⟨r,fun i h => ?_⟩
      rcases hr i h with g|g
      · rwa [g]
      · rwa [g]
    · exact ⟨q.special,fun i h => full u i (choose _ h) (other q f i h)⟩
  · exact ⟨p.special,fun i h => full s i (choose _ h) (other p e i h)⟩

theorem even {B : Port → Bool → Prop} {p q : Test}
    (d : p.special ≠ q.special)
    (s : Supplies B false p) (u : Supplies B false q) :
    p.value = false ∨ q.value = false ∨ ∀ i, Full B i := by
  by_cases a1 : p.value = false
  · exact .inl a1
  by_cases a2 : q.value = false
  · exact .inr (.inl a2)
  refine .inr (.inr (fun i => ?_))
  by_cases e : i = p.special
  · exact full u i (choose _ (by rw [e]; exact d)) (by simp [change,a2])
  · exact full s i (choose _ e) (by simp [change,a1])

theorem avoidBit (t x b w z : Bool) :
    ((x ^^ w) ^^ (t && (b ^^ z))) =
      ((x ^^ (t && b)) ^^ (w ^^ (t && z))) := by
  revert t x b w z; decide

end Routing.Bypass
