import Direct.OrderedLoop

/-!
# Why long rectangular intervals only need their middle signature

The elementary ideal argument works in a finite monoid. It uses no
cancellation. Repeating a segment on the left and on the right provides
idempotents, assumed here to have the same profile as the full word.
-/

namespace Direct.Ordered

variable {M : Type} [Monoid M] {x y a b g p u q z : M}

theorem iterate_eq (h : a*y*b=y) (n : ℕ) : a^n*y*b^n=y := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ' a,pow_succ b]
    calc
      _ = a * (a^n*y*b^n) * b := by simp only [mul_assoc]
      _ = y := by rw [ih,h]

variable [Fintype M]

theorem free_right (e : x=y*b) (h : Below y x) : ∃ c, y=x*c := by
  obtain ⟨l,r,eq⟩ := h
  have fixed : l*y*(b*r)=y := by
    rw [← mul_assoc, mul_assoc l,← e,← eq]
  obtain ⟨k,idem⟩ := idempotent_power (b*r)
  have rep := iterate_eq fixed (k+1)
  have keep : y*(b*r)^(k+1)=y := by
    calc
      _ = (l^(k+1)*y*(b*r)^(k+1))*(b*r)^(k+1) := by rw [rep]
      _ = y := by rw [mul_assoc,idem,rep]
  exact ⟨r*(b*r)^k,by rw [e, mul_assoc,← mul_assoc b,← pow_succ',keep]⟩

theorem free_left (e : x=a*y) (h : Below y x) : ∃ c, y=c*x := by
  obtain ⟨l,r,eq⟩ := h
  have fixed : l*a*y*r=y := by rw [mul_assoc l,← e,← eq]
  obtain ⟨k,idem⟩ := idempotent_power (l*a)
  have rep := iterate_eq fixed (k+1)
  have keep : (l*a)^(k+1)*y=y := by
    have original := rep
    calc
      _ = (l*a)^(k+1)*((l*a)^(k+1)*y*r^(k+1)) := by rw [original]
      _ = y := by rw [← mul_assoc,← mul_assoc,idem,original]
  exact ⟨(l*a)^k*l,by rw [e,← mul_assoc, mul_assoc ((l*a)^k),← pow_succ,keep]⟩

theorem regular (idem : g*g=g) (h : Below x g) (k : Below g x) :
    ∃ v, x*v*x=x := by
  obtain ⟨a,b,eq⟩ := h
  have low : Below (a*g) g := ⟨a,1,(mul_one _).symm⟩
  have top : Below x (a*g) := ⟨1,b,by rw [one_mul,eq]⟩
  obtain ⟨r,er⟩ := free_right eq (descend low k)
  obtain ⟨l,el⟩ := free_left (show a*g=a*g from rfl) (descend k top)
  refine ⟨r*l,?_⟩
  calc
    _ = x*r*l*x := by rw [mul_assoc x r l]
    _ = a*g*l*(a*g*b) := by rw [← er,← eq]
    _ = a*(g*(l*(a*g)))*b := by simp only [mul_assoc]
    _ = x := by rw [← el,idem,eq]

theorem middle {C : M → Prop} (inside : Inside C) (hu : C u)
    (same : Same C u z) (low : Below p (p*u*q)) (high : Below q (p*u*q))
    (reg : ∃ v, p*u*q*v*(p*u*q)=p*u*q) : p*z*q=p*u*q := by
  have assoc : p*u*q=p*(u*q) := mul_assoc _ _ _
  obtain ⟨b,bp⟩ := free_right assoc low
  obtain ⟨a,aq⟩ := free_left (show p*u*q=p*u*q from rfl) high
  obtain ⟨v,ev⟩ := reg
  apply swap (t := q*v*p) inside hu same
  · calc
      _ = p*u*q*v*p := by simp only [mul_assoc]
      _ = p*u*q*v*(p*u*q*b) := by rw [← bp]
      _ = p := by rw [← mul_assoc,ev,← bp]
  · calc
      _ = q*v*(p*u*q) := by simp only [mul_assoc]
      _ = (a*(p*u*q))*v*(p*u*q) := by rw [← aq]
      _ = q := by rw [mul_assoc a,mul_assoc a,ev,← aq]

/-- An interval between two repeated pieces has a left and a right
stabilizer from the common idempotent profile. These witnesses yield
the divisibility and regularity conditions required by middle. -/
theorem between {C : M → Prop} (inside : Inside C) (hu : C u)
    (same : Same C u z) {l r a b e f : M}
    (pre : p=l*a) (post : q=b*r) (preloop : l*e=l) (postloop : f*r=r)
    (left : regularAt e (p*u*q)) (right : regularAt f (p*u*q)) :
    p*z*q=p*u*q := by
  have le : Below p e := ⟨l,a,by rw [preloop,pre]⟩
  have ri : Below q f := ⟨b,r,by rw [mul_assoc,postloop,post]⟩
  have leftTop := descend le left.2
  have rightTop := descend ri right.2
  have under : Below (p*u*q) p := ⟨1,u*q,by rw [one_mul,mul_assoc]⟩
  exact middle inside hu same leftTop rightTop
    (regular left.1 (descend under le) left.2)

end Direct.Ordered
