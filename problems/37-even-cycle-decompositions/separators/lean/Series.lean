import Init.Core
import Init.Tactics
import Init.Data.Bool

/-!
Four-port profiles and the series rule. Absorb the joining weights
into ports and normalize each total by changing a surviving port.
The rules only give inclusions, so extra routings are harmless.
-/

namespace FourPorts

inductive Pairing where
  | cap
  | straight
  | crossed
  deriving DecidableEq

open Pairing

structure Profile where
  offer : Pairing → Bool → Prop
  apart : Pairing → Prop

variable (p : Profile)
def Full (i : Pairing) : Prop := ∀ b, p.offer i b
def Through : Prop := p.apart straight ∨ p.apart crossed
def Good (i : Pairing) : Prop := Full p i ∨ ∃ j, j ≠ i ∧ p.apart j
def Flexible : Prop := (∃ j, p.apart j) ∨ ∃ i, Full p i
def Coherent (total : Bool) : Prop :=
  ∃ x y, p.offer straight x ∧ p.offer crossed y ∧ p.offer cap (x ^^ y ^^ total)

def shift (u : Pairing → Bool) : Profile :=
  ⟨fun i b => p.offer i (b ^^ u i), p.apart⟩

/-- Add bits at port zero and its mates at cap, straight and crossed. -/
theorem shiftS (t a b c d : Bool) (h : Coherent p t) :
    Coherent (shift p (fun | cap => a ^^ b | straight => a ^^ c | crossed => a ^^ d))
      (t ^^ a ^^ b ^^ c ^^ d) := by
  obtain ⟨x,y,u,v,w⟩ := h
  refine ⟨x ^^ (a ^^ c),y ^^ (a ^^ d),?_,?_,?_⟩
  · simpa [shift] using u
  · simpa [shift] using v
  · have eq : ∀ x y t a b c d : Bool,
        (x ^^ (a ^^ c) ^^ (y ^^ (a ^^ d)) ^^ (t ^^ a ^^ b ^^ c ^^ d) ^^ (a ^^ b)) =
        (x ^^ y ^^ t) := by decide
    simp only [shift,eq]
    exact w

theorem shiftGood (u : Pairing → Bool) (i : Pairing) (h : Good p i) :
    Good (shift p u) i :=
  h.elim (fun q => .inl (fun b => q (b ^^ u i))) (fun q => .inr q)

theorem shiftF (u : Pairing → Bool) (h : Flexible p) :
    Flexible (shift p u) :=
  h.elim (fun q => .inl q) (fun ⟨i,r⟩ => .inr ⟨i,fun b => r (b ^^ u i)⟩)

structure Join (q z : Profile) : Prop where
  ss : ∀ x y, p.offer straight x → q.offer straight y → z.offer straight (x ^^ y)
  cc : ∀ x y, p.offer crossed x → q.offer crossed y → z.offer straight (x ^^ y)
  sc : ∀ x y, p.offer straight x → q.offer crossed y → z.offer crossed (x ^^ y)
  cs : ∀ x y, p.offer crossed x → q.offer straight y → z.offer crossed (x ^^ y)
  agree : ∀ c, p.offer cap c → q.offer cap c → z.offer cap c ∧ z.apart cap
  left : Through p → ∀ c, q.offer cap c → z.offer cap c
  right : Through q → ∀ c, p.offer cap c → z.offer cap c
  both : Through p → Through q → Through z

variable {p} {q z : Profile}
private theorem alt (g : Good p cap) : Full p cap ∨ Through p := by
  rcases g with a|⟨i,h,y⟩
  · exact .inl a
  right
  cases i with
  | cap => exact False.elim (h rfl)
  | straight => exact .inl y
  | crossed => exact .inr y

private theorem goodCap (h : Join p q z) (a : Good p cap) (b : Good q cap) :
    Good z cap := by
  rcases alt a with x|x <;> rcases alt b with y|y
  · exact .inl (fun u => (h.agree u (x u) (y u)).1)
  · exact .inl (fun u => h.right y _ (x u))
  · exact .inl (fun u => h.left x _ (y u))
  · right
    rcases h.both x y with s|s
    · exact ⟨straight, by decide, s⟩
    · exact ⟨crossed, by decide, s⟩

private theorem existsCap (h : Join p q z) {a b : Bool}
    (x : p.offer cap a) (y : q.offer cap b)
    (g : Good p cap ∨ Good q cap) : ∃ c, z.offer cap c := by
  rcases g with u|u
  · rcases alt u with f|f
    · exact ⟨b,(h.agree b (f b) y).1⟩
    · exact ⟨b,h.left f b y⟩
  · rcases alt u with f|f
    · exact ⟨a,(h.agree a x (f a)).1⟩
    · exact ⟨a,h.right f a x⟩

private theorem two {x y : Bool} {f : Bool → Prop} (hx : f x) (hy : f y) (d : x ≠ y) :
    ∀ b, f b := by
  intro b
  have c : ∀ x y b : Bool, x ≠ y → b = x ∨ b = y := by decide
  exact (c x y b d).elim (fun e => e.symm ▸ hx) (fun e => e.symm ▸ hy)

/-- A good cap at just one input suffices. Any deficiency must be
at the output cap and inherited from one of the two input caps. -/
theorem series (h : Join p q z) (a : Coherent p false) (b : Coherent q false)
    (g : Good p cap ∨ Good q cap) :
    Coherent z false ∧ Flexible z ∧ Good z straight ∧ Good z crossed ∧
      (Good p cap → Good q cap → Good z cap) := by
  obtain ⟨i,j,xi,yj,c⟩ := a
  obtain ⟨k,l,uk,vl,d⟩ := b
  rw [Bool.xor_false] at c d
  have ss := h.ss i k xi uk
  have sc := h.sc i l xi vl
  by_cases e : (i ^^ j) = (k ^^ l)
  · rw [e] at c
    obtain ⟨u,v⟩ := h.agree _ c d
    have eq : ∀ i k l : Bool, (i ^^ k ^^ (i ^^ l) ^^ false) = (k ^^ l) := by decide
    exact ⟨⟨_,_,ss,sc,by rw [eq]; exact u⟩,.inl ⟨_,v⟩,
      .inr ⟨cap,by decide,v⟩,.inr ⟨cap,by decide,v⟩,goodCap h⟩
  · have dif : ∀ i j k l : Bool, (i ^^ j) ≠ (k ^^ l) →
        (i ^^ k) ≠ (j ^^ l) ∧ (i ^^ l) ≠ (j ^^ k) := by decide
    have r := dif i j k l e
    have u : Full z straight := two ss (h.cc j l yj vl) r.1
    have v : Full z crossed := two sc (h.cs j k yj uk) r.2
    obtain ⟨s,t⟩ := existsCap h c d g
    exact ⟨⟨false,s,u false,v s,by simpa using t⟩,.inr ⟨straight,u⟩,
      .inl u,.inl v,goodCap h⟩

end FourPorts
