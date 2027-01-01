import CapBalance

/-!
The integer on a cap can be eliminated. Symbols 0 and 1 are the two
rays, 2 is C, and 3 is R. Reversal does not exchange the two corners.
The six productions below are independent of any one-tape encoding.
-/
namespace Morgan.DiskWords

inductive Plain : Word → Prop where
  | leaf : Plain [2]
  | skip {x b} : Plain x → b<2 → Plain (x++[b])
  | pass {x b} : Plain x → b<2 → flow true x=0 → Plain (b::(x++[b]))
  | split {x y} : Plain x → Plain y → flow true y=0 → Plain (x++3::y)
  | lower {x y} : Plain x → Plain y → flow true y=0 → Plain ((x++y.reverse)++[3])
  | raise {x y} : Plain x → Plain y → flow true x + flow true y=0 → Plain (3::(x.reverse++y))

variable {s : Int} {x y : Word}

theorem Cap.erase (h : Cap x s) : Plain x := by
  induction h with
  | leaf => exact .leaf
  | skip _ t u => exact .skip u t
  | pass a t u => exact .pass u t (by simpa using a.charge)
  | split _ y u v => exact .split u v (by simpa using y.charge)
  | lower _ y u v => exact .lower u v (by simpa using y.charge)
  | raise a b u v => exact .raise u v ((a.opposite_charge b).mp rfl)

theorem Plain.fill (h : Plain x) : ∃ s, Cap x s := by
  induction h with
  | leaf => exact ⟨0,.leaf⟩
  | skip _ t u =>
    obtain ⟨s,u⟩ := u
    exact ⟨_,.skip u t⟩
  | pass _ t a u =>
    obtain ⟨s,u⟩ := u
    exact ⟨0,.pass (u.zero.mpr a) t⟩
  | split _ _ a u v =>
    obtain ⟨s,u⟩ := u
    obtain ⟨t,v⟩ := v
    exact ⟨s,.split u (v.zero.mpr a)⟩
  | lower _ _ a u v =>
    obtain ⟨s,u⟩ := u
    obtain ⟨t,v⟩ := v
    exact ⟨s,.lower u (v.zero.mpr a)⟩
  | raise _ _ a u v =>
    obtain ⟨s,u⟩ := u
    obtain ⟨t,v⟩ := v
    have e := (u.opposite_charge v).mpr a
    subst t
    exact ⟨0,.raise u v⟩

theorem plain_cap : Cap x s ↔ Plain x ∧ flow true x= -s := by
  refine ⟨fun h => ⟨h.erase,h.charge⟩,?_⟩
  rintro ⟨p,a⟩
  obtain ⟨t,c⟩ := p.fill
  have := c.charge
  rwa [show s=t by omega]

/-- The first piece can be chosen by a single interval split.
'lower' is true for the floor language F with a balanced cap. -/
inductive Piece : Bool → Word → Prop where
  | mark {p b} : b<2 → Piece p [b]
  | aboveRight {x} : Plain x → Piece false (x++[3])
  | aboveLeft {x} : Plain x → Piece false (3::x.reverse)
  | floorRight {x} : Plain x → flow true x=0 → Piece true (x.reverse++[3])
  | floorLeft {x} : Plain x → flow true x=0 → Piece true (3::x)

inductive Parts (p : Bool) : Word → Prop where
  | nil : Parts p []
  | cons {x y} : Piece p x → Parts p y → Parts p (x++y)

variable {p : Bool}

theorem Parts.snoc (a : Parts p x) (b : Piece p y) : Parts p (x++y) := by
  induction a with
  | nil =>
    rw [List.nil_append]
    simpa using (Parts.cons b .nil)
  | cons u _ h =>
    rw [List.append_assoc]
    exact .cons u h

theorem upper_parts : Upper x ↔ Parts false x := by
  constructor
  · intro a
    induction a with
    | nil => exact .nil
    | mark _ m u => exact u.snoc (.mark m)
    | after _ t u =>
      rw [List.append_assoc]
      exact u.snoc (.aboveRight t.erase)
    | before _ t u => exact u.snoc (.aboveLeft t.erase)
  intro h
  induction h with
  | nil => exact .nil
  | cons u _ h =>
    apply Upper.join _ h
    cases u with
    | mark b => exact .mark .nil b
    | aboveRight x =>
      obtain ⟨_,c⟩ := x.fill
      exact .after .nil c
    | aboveLeft x =>
      obtain ⟨_,c⟩ := x.fill
      exact .before .nil c

theorem floor_parts : Floor x ↔ Parts true x := by
  constructor
  · intro a
    induction a with
    | nil => exact .nil
    | mark _ m u => exact u.snoc (.mark m)
    | after _ t u =>
      rw [List.append_assoc]
      exact u.snoc (.floorRight t.erase (by simpa using t.charge))
    | before _ t u => exact u.snoc (.floorLeft t.erase (by simpa using t.charge))
  intro h
  induction h with
  | nil => exact .nil
  | cons u _ h =>
    apply Floor.join _ h
    cases u with
    | mark b => exact .mark .nil b
    | floorRight x a =>
      obtain ⟨_,c⟩ := x.fill
      exact .after .nil (c.zero.mpr a)
    | floorLeft x a =>
      obtain ⟨_,c⟩ := x.fill
      exact .before .nil (c.zero.mpr a)

def TwoCorners (w : Word) :=
  ∃ x y, Parts false x ∧ Parts true y ∧ w=2::2::(x++3::y)

theorem opened_two : Opened x ↔ TwoCorners x := by
  simp only [Opened,TwoCorners,upper_parts,floor_parts]

theorem flow_neg (p : Bool) (w : Word) : flow (!p) w= -flow p w := by
  induction w generalizing p with
  | nil => rfl
  | cons c w ih =>
    have d : step (!p) c= (!step p c) := by unfold step;split <;> rfl
    have e : unit (!p) c= -unit p c := by
      cases p <;> by_cases l : c<2 <;> simp [unit,l]
    rw [flow,flow,d,e,ih];omega

/-- Endpoint prefix sums test the balance of any substring. -/
theorem prefix_zero (x y : Word) : flow true (x++y)=flow true x ↔ flow true y=0 := by
  rw [flow_app]
  cases r : run true x
  · have h := flow_neg true y
    change flow false y= -flow true y at h
    omega
  omega

#print axioms plain_cap
#print axioms opened_two
#print axioms prefix_zero
end Morgan.DiskWords
