import Std

/- Functional form of the selection argument. All linear maps into the
   field are represented by Bool functions. The predicate `Span` uses
   closure under sums. The proof does not use a coordinate encoding. -/
namespace Boundary.Nested
variable {E : Type}

inductive Span (add : E → E → E) (zero : E) (A : E → Prop) : E → Prop where
  | nil : Span add zero A zero
  | gen {x} : A x → Span add zero A x
  | sum {x y} : Span add zero A x → Span add zero A y → Span add zero A (add x y)

structure Linear (add : E → E → E) (zero : E) (h : E → Bool) : Prop where
  nil : h zero = false
  sum : ∀ x y, h (add x y) = (h x ^^ h y)

variable {add : E → E → E} {zero : E}

theorem linearSpan {A : E → Prop} {f g : E → Bool}
    (hf : Linear add zero f) (hg : Linear add zero g)
    (eq : ∀ w, A w → f w = g w) :
    ∀ x, Span add zero A x → f x = g x := by
  intro x hx
  induction hx with
  | nil => rw [hf.nil,hg.nil]
  | gen hn => exact eq _ hn
  | sum _ _ ih ij => rw [hf.sum,hg.sum,ih,ij]

structure Data (E : Type) where
  add : E → E → E
  zero : E
  bracket : E → E → Bool
  h : E → Bool
  evalL : E → Bool
  evalM : E → Bool
  W : E → Prop
  U : E → Prop
  R : E → Prop
  X : E → Prop
  Y : E → Prop
  left : E → Prop
  right : E → Prop
  linH : Linear add zero h
  linL : Linear add zero evalL
  linM : Linear add zero evalM
  linB : ∀ x, Linear add zero (bracket x)
  disjoint : ∀ x y, X x → Y y → bracket x y = false
  orth : ∀ x y, U x → W y → bracket x y = false
  kill : ∀ x, U x → evalL x = false
  vanish : ∀ y, W y → R y → evalM y = false
  inX : ∀ z, left z → X z
  inY : ∀ w, right w → Y w
  spanD : ∀ y, W y → (∀ z, left z → bracket z y = false) → R y
  spanQ : ∀ r, R r → ∃ w, Span add zero right w ∧ W (add r w)
  genX : ∀ x, X x → (∀ r, R r → bracket x r = false) → Span add zero left x
  genY : ∀ y, Y y → R y → Span add zero right y
  fitsX : ∀ z, left z → h z = evalL z
  fitsY : ∀ w, right w → h w = evalM w

variable (d : Data E)

theorem earnRight (y : E) (hw : d.W y) (hy : d.Y y) : d.h y = false := by
  have hr := d.spanD y hw (fun z hz => d.disjoint z y (d.inX z hz) hy)
  exact (linearSpan d.linH d.linM d.fitsY y (d.genY y hy hr)).trans (d.vanish y hw hr)

theorem annihilate (x : E) (hu : d.U x) (hx : d.X x) :
    ∀ r, d.R r → d.bracket x r = false := by
  intro r hr
  obtain ⟨w, sp, hw⟩ := d.spanQ r hr
  have hz : Linear d.add d.zero (fun _ => false) := ⟨rfl, fun _ _ => rfl⟩
  have killed : d.bracket x w = false :=
    linearSpan (d.linB x) hz (fun t ht => d.disjoint x t hx (d.inY t ht)) w sp
  have e := d.orth x _ hu hw
  rw [(d.linB x).sum,killed,Bool.xor_false] at e
  exact e

theorem earnLeft (x : E) (hu : d.U x) (hx : d.X x) : d.h x = false := by
  have hsp := d.genX x hx (annihilate d x hu hx)
  exact (linearSpan d.linH d.linL d.fitsX x hsp).trans (d.kill x hu)

theorem partition :
    (∀ x, d.U x → d.X x → d.h x = false) ∧
    (∀ y, d.W y → d.Y y → d.h y = false) := ⟨earnLeft d,earnRight d⟩

/-- Passage to a partition on all vertices.
    C vertices carry label true. The two maps record whether the local
    coordinates are nonzero before and after restriction. -/
theorem lift {V T : Type} (C X : V → Bool)
    (A : T → V → Bool) (B : E → V → Bool) (L : T → Prop) (p : T → E) (q : T → Bool)
    (restrict : ∀ x, L x → ∀ v, B (p x) v = (!C v && A x v))
    (projects : ∀ x, L x → d.U (p x))
    (closed : ∀ x, L x → (∀ v, C v = true → A x v = false) → d.W (p x))
    (factor : ∀ x, L x → q x = d.h (p x))
    (inLeft : ∀ y, (∀ v, X v = false → B y v = false) → d.X y)
    (inRight : ∀ y, (∀ v, X v = true → B y v = false) → d.Y y) :
    ∀ side : Bool, ∀ x, L x → (∀ v, (C v || X v) = side → A x v = false) → q x = false := by
  intro side x hx vanish
  rw [factor x hx]
  cases side with
  | false =>
    refine earnLeft d (p x) (projects x hx) (inLeft _ ?_)
    intro v hv
    rw [restrict x hx v]
    cases h : C v with
    | true => simp
    | false => simp [vanish v (by simp [h,hv])]
  | true =>
    have h := closed x hx (fun v hv => vanish v (by simp [hv]))
    refine earnRight d (p x) h (inRight _ ?_)
    intro v hv
    rw [restrict x hx v,vanish v (by simp [hv])]
    simp

end Boundary.Nested
