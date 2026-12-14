import StampBanks

/-! Both pages within and between arbitrarily many strip blocks. -/

namespace ThreeRows.Stamps

variable {k n D : Nat} {r : Rows n}

def image (r : Rank) (e : Arrow) : Arrow := ⟨r e.a, r e.b, e.page⟩

def join (k : Nat) (r : Rows n) (i j : Fin n) : Arrow :=
  ⟨r i (count k - 1), r j 0, 1⟩

inductive Link (k : Nat) (r : Rows n) : Arrow → Prop
  | inner (i : Fin n) (e : Arrow) (he : e ∈ arrows k) : Link k r (image (r i) e)
  | bridge (i j : Fin n) (adj : j.val = i.val+1) : Link k r (join k r i j)

/-- Closed intervals do not alternate, allowing a pair to be compared to itself. -/
def Compatible (e f : Arrow) :=
  e.page = f.page →
    e.b ≤ f.a ∨ f.b ≤ e.a ∨ (e.a ≤ f.a ∧ f.b ≤ e.b) ∨ (f.a ≤ e.a ∧ e.b ≤ f.b)

theorem Compatible.symm {e f} (h : Compatible e f) : Compatible f e := by
  intro hp
  have := h hp.symm
  omega

theorem Bank.range {e} (h : Bank k D r) (he : Link k r e) :
    0 < e.a ∧ e.a < e.b ∧ e.b ≤ D + 20*n ∧ e.page < 2 ∧
    ((e.b ≤ 20*n) ∨ (D < e.a) ∨ (e.page = 0 ∧ e.a ≤ 20*n ∧ D < e.b)) := by
  have room := h.room
  have good := h.size
  cases he with
  | inner i e he =>
    have bd := edge_bounds k (by omega) good.1 e he
    have fit := (h.localOK i).2.1.1 e he
    have a := h.bounds i e.a bd.1
    have b := h.bounds i e.b bd.2.1
    simp only [image]
    by_cases odd : e.page = 1
    · have same := h.one i e he odd
      unfold Low High at same
      omega
    · omega
  | bridge i j adj =>
    have last := h.last i
    have first := h.first j
    unfold Low at last
    simp only [join]
    omega

private theorem inner_pair (h : Bank k D r) (i j : Fin n) (e f : Arrow)
    (he : e ∈ arrows k) (hf : f ∈ arrows k) :
    Compatible (image (r i) e) (image (r j) f) := by
  intro hp
  simp only [image] at hp ⊢
  by_cases d : i = j
  · subst j
    have u := (h.localOK i).2.1.2 e he f hf hp
    have v := (h.localOK i).2.1.2 f hf e he hp.symm
    have x := (h.localOK i).2.1.1 e he
    have y := (h.localOK i).2.1.1 f hf
    unfold Separated at u v
    omega
  · have diff : i.val ≠ j.val := fun eq => d (Fin.ext eq)
    have good := h.size
    have bd := edge_bounds k (by omega) good.1
    have ai := h.ranges i e.a (bd e he).1
    have bi := h.ranges i e.b (bd e he).2.1
    have aj := h.ranges j f.a (bd f hf).1
    have bj := h.ranges j f.b (bd f hf).2.1
    have x := (h.localOK i).2.1.1 e he
    have y := (h.localOK j).2.1.1 f hf
    have room := h.room
    unfold Low High at ai bi aj bj
    omega

private theorem bridge_inner (h : Bank k D r) (i j u : Fin n) (adj : j.val = i.val+1)
    (e : Arrow) (he : e ∈ arrows k) :
    Compatible (join k r i j) (image (r u) e) := by
  intro hp
  have last := h.last i
  have first := h.first j
  have same := h.one u e he (Eq.symm hp)
  have room := h.room
  unfold Low High at *
  simp only [join, image]
  by_cases equal : i = u
  · subst u; omega
  · have diff : i.val ≠ u.val := fun eq => equal (Fin.ext eq)
    omega

theorem Bank.compatible {e f} (h : Bank k D r) (he : Link k r e) (hf : Link k r f) :
    Compatible e f := by
  cases he with
  | inner i e he =>
    cases hf with
    | inner j f hf => exact inner_pair h i j e f he hf
    | bridge j l adj => exact (bridge_inner h j l i adj e he).symm
  | bridge i j adj =>
    cases hf with
    | inner l f hf => exact bridge_inner h i j l adj f hf
    | bridge u v adj' =>
      have last := h.last i
      have last' := h.last u
      have first := h.first j
      have first' := h.first v
      unfold Low at last last'
      intro _
      simp only [join]
      by_cases diff : i = u
      · subst u; omega
      · have : i.val ≠ u.val := fun eq => diff (Fin.ext eq)
        omega

/-- Even if the first vertex of the entire strip is far inside the join
to the central dummy stamp, the exposed final stamp cannot be covered. -/
theorem Bank.last_exposed {e} (h : Bank k D r) (he : Link k r e)
    (i : Fin n) (endpt : i.val+1 = n) (odd : e.page = 1) :
    e.b ≤ r i (count k-1) ∨ r i (count k-1) ≤ e.a := by
  have room := h.room
  have last := h.last i
  unfold Low at last
  cases he with
  | inner u e he =>
    have same := h.one u e he odd
    unfold Low High at same
    simp only [image]
    by_cases eq : u = i
    · subst u; omega
    · have : u.val ≠ i.val := fun h => eq (Fin.ext h)
      omega
  | bridge u v adj =>
    have := h.first v
    simp only [join]
    omega

end ThreeRows.Stamps
