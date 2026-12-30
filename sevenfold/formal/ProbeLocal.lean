import Reflections

/-! A probe time, one bin for the sum of paired times and a shared
    turn function. In the nonempty case the inner mismatch is positive.
    In the empty case all child intervals are points. -/
namespace Nets.Probe
variable {w : Word} {p u h : Int} {x y z : Span} {pt : Bool}

structure Window (w : Word) (p u h : Int) (pt : Bool) (x : Span) : Prop where
  past : p ≤ x.a
  ordered : x.a ≤ x.b
  lower : u ≤ x.mid
  upper : x.mid ≤ u+h
  before : ∀ t, p-h ≤ t → t < x.a → defect w x t = 0
  nonzero : defect w x x.a ≠ 0
  sign : if pt then x.a=x.b else 0 < defect w x x.a

theorem Window.rigid (a : Window w p u h pt x) (b : Window w p u h pt y)
    (eq : x.mid=y.mid) : x=y := by
  have lo := a.lower
  have hi := a.upper
  have e := a.past
  have f := b.past
  rcases Int.lt_trichotomy x.a y.a with l|l|l
  · apply False.elim
    apply a.nonzero
    have z := b.before x.a (by omega) l
    unfold defect at *
    rwa [eq]
  · have t : x.b=y.b := by unfold Span.mid at eq; omega
    cases x; cases y; simp_all
  · apply False.elim
    apply b.nonzero
    have z := a.before y.a (by omega) l
    unfold defect at *
    rwa [←eq]

private theorem leCases {a b : Int} (e : a ≤ b) : a=b ∨ a<b := by omega

theorem Window.nonneg (a : Window w p u h false x) {t : Int}
    (lo : p-h ≤ t) (hi : t ≤ x.a) : 0 ≤ defect w x t := by
  rcases leCases hi with rfl|l
  · have r : 0 < defect w x x.a := a.sign
    omega
  · rw [a.before t lo l]; omega

/-- At the first possible translated start only three terms survive. -/
theorem earliest (a : Window w p u h pt x) (b : Window w p u h pt y)
    (c : Window w p u h pt z) (e : x.mid < y.mid) (f : y.mid < z.mid)
    (r : Int) (low : p+u≤r)
    (rx : r≤x.a+y.mid) (ry : r≤y.a+x.mid) (rz : r≤z.a+x.mid) :
    defect w x (r-y.mid) + defect w z (r-x.mid) = defect w y (r-x.mid) := by
  have t := c.upper
  have eq := reflection_identity w x y z r
  rw [a.before (r-z.mid) (by omega) (by omega),
      b.before (r-z.mid) (by omega) (by omega),
      c.before (r-y.mid) (by omega) (by omega)] at eq
  omega

theorem tie (a : Window w p u h pt x) (b : Window w p u h pt y)
    (c : Window w p u h pt z) (e : x.mid<y.mid) (f : y.mid<z.mid) :
    x.b=y.b ∨ y.a=z.a := by
  apply Classical.byContradiction
  intro bad
  have neq : x.a+y.mid≠y.a+x.mid := by unfold Span.mid; omega
  have low := a.lower
  have hi := c.upper
  have t := a.past
  have v := b.past
  have r := c.past
  by_cases first : y.a+x.mid < x.a+y.mid ∧ y.a+x.mid < z.a+x.mid
  · let j := y.a+x.mid
    have k := earliest a b c e f j (by unfold j; omega)
      (by unfold j; omega) (by unfold j; omega) (by unfold j; omega)
    have u0 : j=y.a+x.mid := rfl
    rw [a.before (j-y.mid) (by omega) (by omega), c.before (j-x.mid) (by omega) (by omega),
        show j-x.mid=y.a by omega] at k
    exact b.nonzero (by omega)
  cases pt with
  | true =>
    have l : x.a=x.b := a.sign
    have m : y.a=y.b := b.sign
    have n : z.a=z.b := c.sign
    unfold Span.mid at *
    omega
  | false =>
    by_cases l : x.a+y.mid≤z.a+x.mid
    · let j := x.a+y.mid
      have u0 : j=x.a+y.mid := rfl
      have k := earliest a b c e f j (by omega) (by omega) (by omega) (by omega)
      have pos : 0 < defect w x x.a := a.sign
      have other := c.nonneg (t:=j-x.mid) (by omega) (by omega)
      rw [b.before (j-x.mid) (by omega) (by omega),show j-y.mid=x.a by omega] at k
      omega
    · let j := z.a+x.mid
      have u0 : j=z.a+x.mid := rfl
      have k := earliest a b c e f j (by omega) (by omega) (by omega) (by omega)
      have pos : 0 < defect w z z.a := c.sign
      have other := a.nonneg (t:=j-y.mid) (by omega) (by omega)
      rw [b.before (j-x.mid) (by omega) (by omega),show j-x.mid=z.a by omega] at k
      omega

variable {P : Span → Prop}

theorem first (all : ∀ x, P x → Window w p u h pt x) (has : ∃ x, P x) :
    ∃ x, P x ∧ ∀ y, P y → x.mid ≤ y.mid := by
  obtain ⟨x,hx,l⟩ := min_exists P (fun x => (x.mid-u).toNat) has
  refine ⟨x,hx,?_⟩
  intro y hy
  have := l y hy
  have b := (all y hy).lower
  omega

/-- Each family is covered by one group sharing a right end and
    one group sharing a left end. A group may be empty. -/
theorem two_ends (all : ∀ x, P x → Window w p u h pt x) :
    ∃ a b : Int, ∀ x, P x → x.b=b ∨ x.a=a := by
  by_cases non : ∃ x, P x
  · obtain ⟨x,hx,least⟩ := first all non
    let F := fun y : Span => P y ∧ y.b≠x.b
    by_cases more : ∃ y, F y
    · obtain ⟨y,⟨hy,ne⟩,later⟩ :=
        first (P:=F) (fun z h => all z h.1) more
      refine ⟨y.a,x.b,?_⟩
      intro z hz
      by_cases beq : z.b=x.b
      · exact Or.inl beq
      have l := least y hy
      have xy : x.mid < y.mid := by
        rcases leCases l with q|q
        · exact (ne (congrArg Span.b ((all x hx).rigid (all y hy) q).symm)).elim
        · exact q
      rcases leCases (later z ⟨hz,beq⟩) with same|lt
      · exact Or.inr (congrArg Span.a ((all y hy).rigid (all z hz) same).symm)
      · exact Or.inr ((tie (all x hx) (all y hy) (all z hz) xy lt).resolve_left
          (Ne.symm ne)).symm
    · exact ⟨0,x.b,fun z hz => Or.inl (Classical.byContradiction (fun ne => more ⟨z,hz,ne⟩))⟩
  · exact ⟨0,0,fun z hz => (non ⟨z,hz⟩).elim⟩

theorem exterior (a : Window w p u h pt x) (b : Window w p u h pt y)
    (c : Window w p u h pt z) (e : y.a=z.a ∨ y.b=z.b)
    (t : Int) (l : 0<t) (r : t≤(z.b-z.a)-(y.b-y.a)) :
    w (x.a-t)+w (x.b+t)=0 := by
  have v := a.past
  have low := b.lower
  have low' := c.lower
  have hi := b.upper
  have hi' := c.upper
  unfold Span.mid at low low' hi hi'
  have k := a.before (x.a-t) (by omega) (by omega)
  unfold defect Span.mid at k
  rwa [show x.a+x.b-(x.a-t)=x.b+t by omega] at k

#print axioms two_ends
#print axioms exterior
end Nets.Probe
