import Direct.OrderedPowers

/-!
# Testing the return equation v u v = v

The carrier C is a two-sided ideal of the ambient finite monoid.
This allows us to adjoin an identity for empty contexts while using
only genuine letters v as tests.
-/

namespace Direct.Ordered
variable {M : Type} [Monoid M]

def Inside (C : M → Prop) : Prop :=
  ∀ {u}, C u → ∀ a b, C (a*u*b)

def Same (C : M → Prop) (u z : M) : Prop :=
  ∀ v, C v → (v*u*v = v ↔ v*z*v = v)

def Below (g u : M) : Prop := ∃ a b, g = a*u*b

def regularAt (g u : M) : Prop := g*g=g ∧ Below g u

variable {C : M → Prop} {u v z p q t g : M}

theorem descend {x y w : M} (h : Below x y) (k : Below y w) : Below x w := by
  obtain ⟨a,b,rfl⟩ := h
  obtain ⟨l,r,rfl⟩ := k
  exact ⟨a*l,r*b,by simp only [mul_assoc]⟩

theorem stable_profile (inside : Inside C) (hu : C u) :
    regularAt g u ↔ ∃ v, C v ∧ v*u*v=v ∧ regularAt g v := by
  constructor
  · rintro ⟨idem,a,b,eq⟩
    have mem : C g := eq.symm ▸ inside hu a b
    refine ⟨b*g*a,inside mem b a,?_,idem,a*u,u*b,?_⟩
    · calc
        _ = b * (g * (a*u*b) * g) * a := by simp only [mul_assoc]
        _ = b*g*a := by rw [← eq,idem,idem]
    · calc
        _ = g*g*g := by rw [idem,idem]
        _ = a*u*(b*g*a)*(u*b) := by
          conv_lhs => lhs; lhs; rw [eq]
          conv_lhs => rhs; rw [eq]
          simp only [mul_assoc]
  · rintro ⟨x,_,e,h,d⟩
    exact ⟨h,descend d ⟨x,x,e.symm⟩⟩

theorem can_delete (a b : M) (e : v*u*v=v) : a*v*u*v*b = a*v*b := by
  simp only [mul_assoc] at *
  rw [← mul_assoc u v b,← mul_assoc v (u*v) b,e]

theorem stabilizer [Fintype M] (inside : Inside C) (hu : C u)
    (left : p*u*t=p) (right : t*u*q=q) :
    ∃ v, C v ∧ v*u*v=v ∧ p*u*v=p ∧ v*u*q=q := by
  obtain ⟨k,idemp⟩ := idempotent_power (u*t)
  let s := t*(u*t)^k
  have us : u*s=(u*t)^(k+1) := by rw [pow_succ']; simp only [s,mul_assoc]
  have ee : u*s*(u*s)=u*s := by rw [us,idemp]
  have pl : p*(u*s)=p := by
    rw [us]
    exact repeat_right (by simpa only [mul_assoc] using left) _
  have qr : s*u*q=q := by
    unfold s
    rw [cross, mul_assoc ((t*u)^k) t u, mul_assoc ((t*u)^k) (t*u) q, right,
      repeat_left right]
  refine ⟨s*u*s,inside hu s s,?_,?_,?_⟩
  · calc
      _ = s * ((u*s)*(u*s)*(u*s)) := by simp only [mul_assoc]
      _ = s*u*s := by rw [ee,ee,← mul_assoc s u s]
  · calc
      _ = p*(u*s)*(u*s) := by simp only [mul_assoc]
      _ = p := by rw [pl,pl]
  · calc
      _ = s*u*(s*u*q) := by simp only [mul_assoc]
      _ = q := by rw [qr,qr]

theorem swap [Fintype M] (inside : Inside C) (hu : C u)
    (same : Same C u z) (left : p*u*t=p) (right : t*u*q=q) :
    p*z*q = p*u*q := by
  obtain ⟨a,mem,fix,pl,qr⟩ := stabilizer inside hu left right
  have also := (same a mem).mp fix
  calc
    _ = (p*u*a)*z*(a*u*q) := by rw [pl,qr]
    _ = (p*u)*(a*z*a)*(u*q) := by simp only [mul_assoc]
    _ = p*u*q := by rw [also,pl,mul_assoc]

end Direct.Ordered
