import Std

namespace Boundary.Witness

abbrev Plane := Bool × Bool
def cross (x y : Plane) := (x.1 && y.2) ^^ (x.2 && y.1)
def occupied (x : Plane) := x.1 || x.2
def join (x y : Plane) : Plane := (x.1 ^^ y.1, x.2 ^^ y.2)
def localPair (a b c : Bool) : Plane := (a ^^ b, a ^^ c)
def fourth (a b c : Bool) := a ^^ b ^^ c

theorem product : ∀ a b c x y z : Bool,
    cross (localPair a b c) (localPair x y z) =
      ((a && x) ^^ (b && y) ^^ (c && z) ^^ (fourth a b c && fourth x y z)) := by decide

theorem polar : ∀ x y : Plane,
    occupied (join x y) = (occupied x ^^ occupied y ^^ cross x y) := by
  rintro ⟨a,b⟩ ⟨c,d⟩
  revert a b c d
  decide

theorem equalAtSite : ∀ x y : Plane,
    x ≠ (false,false) → y ≠ (false,false) → cross x y = false → x = y := by
  rintro ⟨a,b⟩ ⟨c,d⟩
  revert a b c d
  decide

variable {V : Type}
abbrev Word (V : Type) := V → Plane
def plus (x y : Word V) : Word V := fun i => join (x i) (y i)
def zero : Word V := fun _ => (false,false)
def total (z : V → Word V) : List V → Word V
  | [] => zero
  | a::s => plus (z a) (total z s)

theorem absent (z : V → Word V) (vs : List V) (j : V)
    (off : ∀ v ∈ vs, z v j = (false,false)) :
    total z vs j = (false,false) := by
  induction vs with
  | nil => rfl
  | cons a vs ih =>
    rw [List.forall_mem_cons] at off
    simp [total,plus,join,off.1,ih off.2]

theorem unique (z : V → Word V) (vs : List V) (j : V)
    (hs : vs.Nodup) (mem : j ∈ vs)
    (off : ∀ v ∈ vs, v ≠ j → z v j = (false,false)) :
    total z vs j = z j j := by
  induction vs with
  | nil => simp at mem
  | cons a vs ih =>
    rw [List.nodup_cons] at hs
    rw [List.forall_mem_cons] at off
    by_cases e : a = j
    · subst a
      have allzero : ∀ v ∈ vs, z v j = (false,false) := by
        intro v hv
        exact off.2 v hv (by intro h; subst v; exact hs.1 hv)
      simp [total,plus,join,absent z vs j allzero]
    · have hin := (List.mem_cons.mp mem).resolve_left (Ne.symm e)
      simp [total,plus,join,off.1 e,ih hs.2 hin off.2]

theorem linearTotal (z : V → Word V) (vs : List V) (a : Word V → Bool)
    (lin : ∀ x y, a (plus x y) = (a x ^^ a y)) (az : a zero = false)
    (allone : ∀ v ∈ vs, a (z v) = true) :
    a (total z vs) = decide (vs.length % 2 = 1) := by
  induction vs with
  | nil => simpa [total] using az
  | cons v vs ih =>
    rw [List.forall_mem_cons] at allone
    rw [total,lin,allone.1,ih allone.2,List.length_cons]
    by_cases h : vs.length % 2 = 1
    · have h' : (vs.length+1) % 2 ≠ 1 := by omega
      simp [h,h']
    · have h' : (vs.length+1) % 2 = 1 := by omega
      simp [h,h']

/-- Expansion of a generator w.  D is the orthogonal space, I the independent
    set of sites and vs the support of w.  Independence gives uniqueness
    on the complement.  The local hypotheses describe each dual generator. -/
theorem expand (D : Word V → Prop) (I : V → Prop) (vs : List V)
    (w : Word V) (z : V → Word V)
    (hs : vs.Nodup) (support : ∀ v, v ∈ vs ↔ w v ≠ (false,false))
    (d0 : D zero) (da : ∀ x y, D x → D y → D (plus x y))
    (dw : D w) (dz : ∀ v ∈ vs, D (z v))
    (inj : ∀ x y, D x → D y → (∀ j, ¬ I j → x j = y j) → x = y)
    (nonzero : ∀ v ∈ vs, z v v ≠ (false,false))
    (orth : ∀ v ∈ vs, cross (z v v) (w v) = false)
    (off : ∀ v ∈ vs, ∀ j, ¬ I j → v ≠ j → z v j = (false,false)) :
    total z vs = w := by
  have closed : ∀ l : List V, (∀ v ∈ l, D (z v)) → D (total z l) := by
    intro l
    induction l with
    | nil => exact fun _ => d0
    | cons a l ih =>
      intro mem
      rw [List.forall_mem_cons] at mem
      exact da _ _ mem.1 (ih mem.2)
  apply inj _ _ (closed vs dz) dw
  intro j hj
  by_cases h : j ∈ vs
  · rw [unique z vs j hs h (fun v hv => off v hv j hj)]
    exact equalAtSite _ _ (nonzero j h) ((support j).mp h) (orth j h)
  · have none : w j = (false,false) := Classical.byContradiction (fun n => h ((support j).mpr n))
    rw [none]
    apply absent
    intro v hv
    exact off v hv j hj (by intro e; subst v; contradiction)

theorem agreement (w : Word V) (z : V → Word V) (vs : List V)
    (a : Word V → Bool) (eq : total z vs = w)
    (lin : ∀ x y, a (plus x y) = (a x ^^ a y)) (az : a zero = false)
    (allone : ∀ v ∈ vs, a (z v) = true) :
    a w = decide (vs.length % 2 = 1) := by
  rw [← eq]
  exact linearTotal z vs a lin az allone


def addWords : List (Word V) → Word V
  | [] => zero
  | a::s => plus a (addWords s)

/-- Equality on generators extends to their span. The support parity
    needs linearity only on the smaller, isotropic space. -/
theorem spanAgreement (R W : Word V → Prop) (a q : Word V → Bool)
    (gen : ∀ w, W w → R w ∧ a w = q w)
    (span : ∀ x, R x → ∃ l : List (Word V), addWords l = x ∧ ∀ w ∈ l, W w)
    (empty : R zero) (base : a zero = q zero)
    (closed : ∀ x y, R x → R y → R (plus x y))
    (lin : ∀ x y, R x → R y → a (plus x y) = (a x ^^ a y))
    (iso : ∀ x y, R x → R y → q (plus x y) = (q x ^^ q y)) :
    ∀ x, R x → a x = q x := by
  have all : ∀ l : List (Word V), (∀ w ∈ l, W w) →
      R (addWords l) ∧ a (addWords l) = q (addWords l) := by
    intro l
    induction l with
    | nil => exact fun _ => ⟨empty,base⟩
    | cons w xs ih =>
      intro mem
      rw [List.forall_mem_cons] at mem
      obtain ⟨hw,ew⟩ := gen w mem.1
      obtain ⟨ht,et⟩ := ih mem.2
      rw [addWords, lin _ _ hw ht, iso _ _ hw ht, ew, et]
      exact ⟨closed _ _ hw ht, rfl⟩
  intro x hx
  obtain ⟨xs,rfl,hxs⟩ := span x hx
  exact (all xs hxs).2

end Boundary.Witness
