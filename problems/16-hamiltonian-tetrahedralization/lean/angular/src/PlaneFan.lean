import PlaneSide

/-!
# Local determinant proof of the angle rule

A spoke xy has the two tip rays xa and xb. The only metric input is the
ordinary straight-star test. Each sector has positive area and contains no
third neighbor ray, even along its edges. All other inequalities are proved.
-/

noncomputable section
open scoped Classical
namespace PlaneCharge

structure Spoke where
  tip : Point
  left : Point
  right : Point

/-- The closed sector from xu to xv in positive orientation, of width less
than a half turn. -/
def Sector (x u v z : Point) : Prop := 0 ≤ area x u z ∧ 0 ≤ area x z v

structure Star (x : Point) (N : Finset Point) (s : Spoke) : Prop where
  side : Side x s.tip s.left s.right
  tip : s.tip ∈ N
  left : s.left ∈ N
  right : s.right ∈ N
  openLeft : ∀ z ∈ N, z ≠ s.tip → z ≠ s.left → ¬Sector x s.tip s.left z
  openRight : ∀ z ∈ N, z ≠ s.tip → z ≠ s.right → ¬Sector x s.right s.tip z

def Charged (x : Point) (s : Spoke) : Prop := 0 ≤ area x s.left s.right

variable {x z : Point} {N : Finset Point} {s t u : Spoke}

theorem Star.left_of (h : Star x N s) (hz : z ∈ N) (ne : z ≠ s.tip)
    (diff : z ≠ s.left) (test : 0 ≤ area x s.tip z) : 0 < area x s.left z := by
  by_contra! bad
  exact h.openLeft z hz ne diff ⟨test,by rw [flip x s.left z]; exact neg_nonneg.mpr bad⟩

theorem Star.right_of (h : Star x N s) (hz : z ∈ N) (ne : z ≠ s.tip)
    (diff : z ≠ s.right) (test : area x s.tip z ≤ 0) : area x s.right z < 0 := by
  by_contra! bad
  exact h.openRight z hz ne diff ⟨bad,by rw [flip x s.tip z]; exact neg_nonneg.mpr test⟩

/-- A charge places every other ray strictly between the two outside
rays of the complementary sector, except for those two rays themselves. -/
theorem Star.strict (h : Star x N s) (c : Charged x s) (hz : z ∈ N) (n : z ≠ s.tip)
    (l : z ≠ s.left) (r : z ≠ s.right) :
    0 < area x s.left z ∧ area x s.right z < 0 := by
  have eq := bracket x s.tip s.left s.right z
  rw [flip x s.right s.tip] at eq
  rcases le_total 0 (area x s.tip z) with up | down
  · have first := h.left_of hz n l up
    refine ⟨first,?_⟩
    by_contra! bad
    linarith only [eq,mul_nonneg h.side.left.le bad,
      mul_neg_of_neg_of_pos (neg_neg_of_pos h.side.right) first,mul_nonneg up c]
  · have second := h.right_of hz n r down
    refine ⟨?_,second⟩
    by_contra! bad
    linarith only [eq,mul_neg_of_pos_of_neg h.side.left second,
      mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr h.side.right.le) bad,
      mul_nonpos_of_nonpos_of_nonneg down c]

theorem Star.weak (h : Star x N s) (c : Charged x s) (hz : z ∈ N) (n : z ≠ s.tip) :
    0 ≤ area x s.left z ∧ area x s.right z ≤ 0 := by
  by_cases l : z = s.left
  · rw [l,area_self,flip x s.left s.right]
    exact ⟨le_rfl,neg_nonpos.mpr c⟩
  by_cases r : z = s.right
  · rw [r,area_self]
    exact ⟨c,le_rfl⟩
  have both := h.strict c hz n l r
  exact ⟨both.1.le,both.2.le⟩

theorem extra_ray (deg : 5 ≤ N.card) (a b c d : Point) :
    ∃ q ∈ N, q ≠ a ∧ q ≠ b ∧ q ≠ c ∧ q ≠ d := by
  by_contra! no
  have sub : N ⊆ {a,b,c,d} := by
    intro q hq
    by_cases e : q = a
    · simp [e]
    by_cases f : q = b
    · simp [f]
    by_cases g : q = c
    · simp [g]
    simp [no q hq e f g]
  have small := (Finset.card_le_card sub).trans Finset.card_le_four
  omega

private theorem same_sign_impossible {a b : Point} (u : 0 < area x a b)
    (v : 0 ≤ area x b a) : False := by
  rw [flip x a b] at v
  linarith only [u,v]

theorem Star.adjacent_or_aligned (h : Star x N s) (g : Star x N t)
    (deg : 5 ≤ N.card ∨ x ∉ openSegment ℝ s.left s.right) (c : Charged x s) (d : Charged x t) (ne : s.tip ≠ t.tip) :
    (s.left = t.tip ∧ t.right = s.tip) ∨
    (s.right = t.tip ∧ t.left = s.tip) := by
  by_cases l : s.left = t.tip
  · left
    refine ⟨l,?_⟩
    by_contra n
    have w := (h.weak c g.right n).1
    rw [l] at w
    exact same_sign_impossible g.side.right w
  by_cases r : s.right = t.tip
  · right
    refine ⟨r,?_⟩
    by_contra n
    have w := (h.weak c g.left n).2
    rw [r] at w
    exact (not_lt_of_ge w) g.side.left
  have l' : t.left ≠ s.tip := by
    intro e
    have w := (g.weak d h.right r).1
    rw [e] at w
    exact same_sign_impossible h.side.right w
  have r' : t.right ≠ s.tip := by
    intro e
    have w := (g.weak d h.left l).2
    rw [e] at w
    exact (not_lt_of_ge w) h.side.left
  obtain ⟨up,down⟩ := h.strict c g.tip ne.symm (Ne.symm l) (Ne.symm r)
  have left_eq : t.left = s.right := by
    apply Classical.byContradiction
    intro mis
    have diff : t.left ≠ s.left := by
      intro e
      rw [← e] at up
      exact same_sign_impossible up g.side.left.le
    exact same_sign_impossible (h.strict c g.left l' diff mis).1 (g.weak d h.left l).1
  have right_eq : t.right = s.left := by
    apply Classical.byContradiction
    intro mis
    have diff : t.right ≠ s.right := by
      intro e
      rw [← e] at down
      exact (not_lt_of_ge g.side.right.le) down
    have u := (h.strict c g.right r' mis diff).2
    have v := (g.weak d h.right r).2
    rw [flip x s.right t.right] at v
    linarith only [u,v]
  have large : 5 ≤ N.card := by
    rcases deg with large | off
    · exact large
    · apply False.elim
      apply off
      apply h.side.aligned
      unfold Charged at d c
      rw [left_eq,right_eq,flip x s.left s.right] at d
      linarith only [d,c]
  obtain ⟨q,hq,qs,ql,qr,qt⟩ := extra_ray large s.tip s.left s.right t.tip
  have u := (h.strict c hq qs ql qr).1
  have v := (g.weak d hq qt).2
  rw [right_eq] at v
  exact ((not_lt_of_ge v) u).elim

theorem Star.adjacent (h : Star x N s) (g : Star x N t)
    (deg : 5 ≤ N.card) (c : Charged x s) (d : Charged x t) (ne : s.tip ≠ t.tip) :
    (s.left = t.tip ∧ t.right = s.tip) ∨
    (s.right = t.tip ∧ t.left = s.tip) :=
  h.adjacent_or_aligned g (.inl deg) c d ne

theorem Star.capacity (h : Star x N s) (g : Star x N t) (f : Star x N u)
    (deg : 5 ≤ N.card) (c : Charged x s) (d : Charged x t) (e : Charged x u)
    (st : s.tip ≠ t.tip) (su : s.tip ≠ u.tip) (tu : t.tip ≠ u.tip) : False := by
  obtain ⟨q,hq,qt,ql,qr,qu⟩ := extra_ray deg t.tip t.left t.right u.tip
  obtain ⟨up,down⟩ := g.strict d hq qt ql qr
  obtain ⟨lo,hi⟩ := f.weak e hq qu
  rcases h.adjacent g deg c d st with ⟨l,l'⟩ | ⟨r,r'⟩ <;>
    rcases h.adjacent f deg c e su with ⟨a,a'⟩ | ⟨b,b'⟩
  · exact tu (l.symm.trans a)
  · rw [l',← b'] at down
    exact (not_lt_of_ge lo) down
  · rw [r',← a'] at up
    exact (not_lt_of_ge hi) up
  · exact tu (r.symm.trans b)

/-- Two charged spokes and a third neighbor contradict strict exposure
of the center, using just the three incident points. -/
theorem Star.light (h : Star x N s) (g : Star x N t) (deg : 5 ≤ N.card)
    (c : Charged x s) (d : Charged x t) (st : s.tip ≠ t.tip)
    (hz : z ∈ N) (ns : z ≠ s.tip) (nt : z ≠ t.tip)
    (L : Point) (hs : score L s.tip < score L x) (ht : score L t.tip < score L x)
    (hw : score L z < score L x) : False := by
  rcases h.adjacent g deg c d st with ⟨l,l'⟩ | ⟨r,r'⟩
  · have one := h.side.left
    have two := (h.weak c hz ns).1
    have three := (g.weak d hz nt).2
    rw [l] at one two
    rw [l',flip x z s.tip] at three
    exact no_peak L one two (neg_nonpos.mp three) hs ht hw
  · have one := g.side.left
    have two := (g.weak d hz nt).1
    have three := (h.weak c hz ns).2
    rw [r'] at one two
    rw [r,flip x z t.tip] at three
    exact no_peak L one two (neg_nonpos.mp three) ht hs hw

/-- Three distinct actual spokes cannot all lie on one line.
This uses the empty-sector conditions even for collinear opposite rays. -/
theorem Star.noncollinear (h : Star x N s) (g : Star x N t) (f : Star x N u)
    (st : s.tip ≠ t.tip) (su : s.tip ≠ u.tip) (tu : t.tip ≠ u.tip)
    (one : area x s.tip t.tip = 0) (two : area x s.tip u.tip = 0)
    (three : area x t.tip u.tip = 0) : False := by
  have ht := h.left_of g.tip st.symm (fun e => h.side.left.ne' (by rw [← e,one])) one.ge
  have hu := h.left_of f.tip su.symm (fun e => h.side.left.ne' (by rw [← e,two])) two.ge
  have gu := g.left_of f.tip tu.symm (fun e => g.side.left.ne' (by rw [← e,three])) three.ge
  have eq := bracket x s.left t.tip t.left u.tip
  rw [three,mul_zero] at eq
  linarith only [eq,mul_pos ht gu,mul_pos hu g.side.left]

#print axioms Star.strict
#print axioms Star.adjacent_or_aligned
#print axioms Star.noncollinear
#print axioms Star.adjacent
#print axioms Star.capacity
#print axioms Star.light
end PlaneCharge
