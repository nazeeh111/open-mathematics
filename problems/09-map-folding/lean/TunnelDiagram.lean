import MorganTunnels

/-! A lossless reduction to ordered tunnel endpoints. Endpoint false
means the lower end and true the upper end. Each cut pairs the two
ends by identity for nesting or by reversal for disjoint tunnels. -/
namespace ThreeRows.Rectangles.Tunnels

abbrev Ends := Nat → Bool → Nat

def high (m : Sheet) (r i : Nat) := if r = 0 then !(m.south 0 i) else m.south 0 i

def lowerRow (m : Sheet) (i : Nat) (b : Bool) : Nat :=
  if b = m.south 0 i then 1 else 0

def partner (m : Sheet) (i : Nat) (b : Bool) :=
  if m.south 0 i = m.south 0 (i+1) then b else !b

def left (m : Sheet) (i : Nat) (b : Bool) :=
  m.east (lowerRow m i b) i

def rank (m : Sheet) (t : Ends) : Layers := fun p => t p.col (high m p.row p.col)

def ends (m : Sheet) (w : Layers) : Ends := fun i b => w ⟨lowerRow m i b,i⟩

theorem inverse (m : Sheet) (i : Nat) (b : Bool) :
    high m (lowerRow m i b) i = b := by
  unfold high lowerRow
  cases m.south 0 i <;> cases b <;> rfl

theorem forward (m : Sheet) (r i : Nat) (h : r < 2) :
    lowerRow m i (high m r i) = r := by
  unfold lowerRow high
  rcases (show r = 0 ∨ r = 1 by omega) with rfl|rfl <;> cases m.south 0 i <;> rfl

theorem next_end (m : Sheet) (r i : Nat) :
    partner m i (high m r i) = high m r (i+1) := by
  unfold partner high
  cases m.south 0 i <;> cases m.south 0 (i+1) <;> by_cases h : r = 0 <;> simp [h]

theorem small (m : Sheet) (i : Nat) (b : Bool) : lowerRow m i b < 2 := by
  unfold lowerRow; split <;> decide

def slots (m : Sheet) (t : Ends) (i : Nat) (b : Bool) :=
  let x := t i b
  let y := t (i+1) (partner m i b)
  (lo x y (left m i b), hi x y (left m i b))

def span (m : Sheet) (t : Ends) (a b : Point) (d : Bool) :=
  (rank m t (early a b d), rank m t (late a b d))

theorem seam (m : Sheet) (t : Ends) (i : Nat) :
    span m t ⟨0,i⟩ ⟨1,i⟩ (m.south 0 i) = (t i false,t i true) := by
  cases e : m.south 0 i <;> simp [span,rank,early,late,high,e]

theorem longitudinal (m : Sheet) (t : Ends) (r i : Nat) (h : r < 2) :
    span m t ⟨r,i⟩ ⟨r,i+1⟩ (m.east r i) = slots m t i (high m r i) := by
  rw [slots,left,forward _ _ _ h,next_end]
  cases m.east r i <;> rfl

def avoids (a b : Nat × Nat) := ¬ (a.1 < b.1 ∧ b.1 < a.2 ∧ a.2 < b.2)

structure Diagram (m : Sheet) (t : Ends) : Prop where
  different : ∀ i j, i < m.width → j < m.width → ∀ b c, t i b = t j c → i = j ∧ b = c
  ordered : ∀ i, i < m.width → t i false < t i true
  laminar : ∀ i j, i < m.width → j < m.width →
    avoids (t i false,t i true) (t j false,t j true)
  direction : ∀ i, i+1 < m.width → ∀ b, (slots m t i b).1 < (slots m t i b).2
  clear : ∀ i j, i+1 < m.width → j+1 < m.width → i%2 = j%2 →
    ∀ b c, avoids (slots m t i b) (slots m t j c)

theorem to_stack {m : Sheet} {t : Ends} (two : m.height = 2) (d : Diagram m t) :
    Valid m (rank m t) := by
  constructor
  · rintro ⟨r,i⟩ ⟨s,j⟩ ⟨hr,hi⟩ ⟨hs,hj⟩ h
    change r < m.height at hr
    change s < m.height at hs
    obtain ⟨e,a⟩ := d.different i j hi hj (high m r i) (high m s j) h
    subst j
    have u := congrArg (lowerRow m i) a
    rw [forward _ _ _ (by omega),forward _ _ _ (by omega)] at u
    rw [u]
  · intro x y p e
    cases e with
    | @down r i hr hi =>
      have a := show r = 0 by omega
      subst r
      have z := d.ordered i hi
      change (t i false,t i true).1 < (t i false,t i true).2 at z
      rw [← seam m] at z
      exact z
    | @across r i hr hi =>
      have z := d.direction i hi (high m r i)
      rw [← longitudinal _ _ _ _ (by omega)] at z
      exact z
  · intro x y u v p e f
    generalize eq : p = q at f
    cases e with
    | @down r i hr hi =>
      have a := show r = 0 by omega
      subst r
      cases f with
      | @across => omega
      | @down s j hs hj =>
        have a := show s = 0 by omega
        subst s
        have z := d.laminar i j hi hj
        rw [← seam m,← seam m] at z
        exact z
    | @across r i hr hi =>
      cases f with
      | @down => omega
      | @across s j hs hj =>
        have z := d.clear i j hi hj eq (high m r i) (high m s j)
        rw [← longitudinal _ _ _ _ (by omega),← longitudinal _ _ _ _ (by omega)] at z
        exact z

theorem to_diagram {m : Sheet} {w : Layers} (two : m.height = 2) (h : Valid m w) :
    Diagram m (ends m w) := by
  let t := ends m w
  have agree (x : Point) (hx : Inside m x) : rank m t x = w x := by
    have hr := hx.1
    unfold rank t ends
    rw [forward m _ _ (by omega)]
  have r {a b p} (e : Edge m a b p) : rank m t a < rank m t b := by
    rw [agree _ (inside_edge e).1,agree _ (inside_edge e).2]
    exact h.rises _ _ _ e
  have y {a b c d p q} (e : Edge m a b p) (f : Edge m c d q) (eq : p = q) :
      avoids (rank m t a,rank m t b) (rank m t c,rank m t d) := by
    subst q
    rw [agree _ (inside_edge e).1,agree _ (inside_edge e).2,
        agree _ (inside_edge f).1,agree _ (inside_edge f).2]
    exact h.pages _ _ _ _ _ e f
  have slot_eq (i : Nat) (b : Bool) : slots m t i b =
      span m t ⟨lowerRow m i b,i⟩ ⟨lowerRow m i b,i+1⟩ (m.east (lowerRow m i b) i) := by
    rw [longitudinal _ _ _ _ (small _ _ _),inverse]
  have ok (i : Nat) (b : Bool) : lowerRow m i b < m.height := by rw [two]; exact small m i b
  constructor
  · intro i j hi hj b c e
    have v := h.unique ⟨lowerRow m i b,i⟩ ⟨lowerRow m j c,j⟩
      ⟨ok _ _,hi⟩ ⟨ok _ _,hj⟩ e
    obtain ⟨u,s⟩ := Point.mk.inj v
    subst j
    have f := congrArg (fun a => high m a i) u
    simp only [inverse] at f
    exact ⟨rfl,f⟩
  · intro i hi
    change (t i false,t i true).1 < (t i false,t i true).2
    rw [← seam m]
    exact r (Edge.down (r := 0) (by omega) hi)
  · intro i j hi hj
    rw [← seam m,← seam m]
    exact y (Edge.down (r := 0) (by omega) hi) (Edge.down (r := 0) (by omega) hj) rfl
  · intro i hi b
    change (slots m t i b).1 < (slots m t i b).2
    rw [slot_eq]
    exact r (Edge.across (ok i b) hi)
  · intro i j hi hj eq b c
    change avoids (slots m t i b) (slots m t j c)
    rw [slot_eq,slot_eq]
    exact y (Edge.across (ok i b) hi) (Edge.across (ok j c) hj) eq

theorem equivalence {m : Sheet} (two : m.height = 2) :
    Foldable m ↔ ∃ t, Diagram m t :=
  ⟨fun ⟨_,h⟩ => ⟨_,to_diagram two h⟩,fun ⟨_,d⟩ => ⟨_,to_stack two d⟩⟩

#print axioms equivalence
end ThreeRows.Rectangles.Tunnels
