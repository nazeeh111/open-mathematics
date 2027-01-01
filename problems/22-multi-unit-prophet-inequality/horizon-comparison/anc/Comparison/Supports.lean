import Comparison.Triangle

/-! A support line moves with the parent coordinate. A child patch
is compared against the entire family at once. In particular a
stationary point does not have to stay in one child interval. -/
namespace Prophet58.Encounter.Wait
open Set
noncomputable section
set_option maxHeartbeats 4800000
set_option maxRecDepth 6200

def lerp (a b t : ℝ) := (1-t)*a+t*b

structure Controls where
  left : ℝ
  mid : ℝ
  right : ℝ

def Controls.atPoint (q : Controls) (t : ℝ) :=
  (1-t)^2*q.left+2*t*(1-t)*q.mid+t^2*q.right

structure Ray where
  lo : ℝ
  hi : ℝ
  intercept : Controls

def Ray.atPoint (r : Ray) (t x : ℝ) :=
  r.intercept.atPoint t + lerp r.lo r.hi t*x

structure Piece where
  lo : ℝ
  hi : ℝ
  data : Controls

def Piece.above (c : Piece) (W : ℝ → ℝ) :=
  ∀ h ∈ Icc (0:ℝ) 1, W (lerp c.lo c.hi h) ≤ c.data.atPoint h

def Ray.test (r : Ray) (c : Piece) :=
  Square
    (r.intercept.left+r.lo*c.lo-c.data.left)
    (r.intercept.mid+(r.lo+r.hi)/2*c.lo-c.data.left)
    (r.intercept.right+r.hi*c.lo-c.data.left)
    (r.intercept.left+r.lo*((c.lo+c.hi)/2)-c.data.mid)
    (r.intercept.left+r.lo*c.hi-c.data.right)
    ((r.hi-r.lo)*(c.hi-c.lo)/2)

variable {r : Ray} {c : Piece} {W : ℝ → ℝ} {x t h : ℝ}

theorem Ray.upper (a : r.test c) (v : t ∈ Icc (0:ℝ) 1)
    (w : h ∈ Icc (0:ℝ) 1) :
    c.data.atPoint h ≤ r.atPoint t (lerp c.lo c.hi h) := by
  have u := Square.nonneg a v.1 v.2 w.1 w.2
  unfold patch at u
  unfold Ray.atPoint Controls.atPoint lerp
  linarith only [u]

def represent (cs : List Piece) (W : ℝ → ℝ) :=
  ∀ x ∈ Icc (0:ℝ) 1, ∃ c ∈ cs, ∃ h ∈ Icc (0:ℝ) 1,
    x=lerp c.lo c.hi h ∧ W x ≤ c.data.atPoint h

def Ray.support (r : Ray) (W : ℝ → ℝ) :=
  ∀ t ∈ Icc (0:ℝ) 1, ∀ x ∈ Icc (0:ℝ) 1, W x ≤ r.atPoint t x

theorem Ray.from_cells {cs : List Piece} (a : represent cs W)
    (test : ∀ c ∈ cs, r.test c) : r.support W := by
  intro t ht x hx
  obtain ⟨c,hc,p,hp,e,v⟩ := a x hx
  exact v.trans ((Ray.upper (test c hc) ht hp).trans_eq (by rw [e]))

theorem segment {l u x : ℝ} (a : l ≤ x) (b : x ≤ u) :
    ∃ t ∈ Icc (0:ℝ) 1, x=lerp l u t := by
  rcases (a.trans b).eq_or_lt with h|h
  · exact ⟨0,⟨le_rfl,zero_le_one⟩,by unfold lerp;linarith only [a,b,h]⟩
  have p := sub_pos.mpr h
  refine ⟨(x-l)/(u-l),⟨div_nonneg (sub_nonneg.mpr a) p.le,
    (div_le_one p).mpr (by linarith only [b])⟩,?_⟩
  unfold lerp
  field_simp
  ring

inductive spans (W : ℝ → ℝ) : ℝ → ℝ → List Piece → Prop where
  | gap {l u : ℝ} (h : u < l) : spans W l u []
  | last {c : Piece} (a : c.above W) : spans W c.lo c.hi [c]
  | next {c : Piece} {z : ℝ} {cs : List Piece}
      (a : c.above W) (tail : spans W c.hi z cs) : spans W c.lo z (c::cs)

theorem spans.locate {cs : List Piece} {l u : ℝ}
    (s : spans W l u cs) (a : l ≤ x) (b : x ≤ u) :
    ∃ c ∈ cs, ∃ h ∈ Icc (0:ℝ) 1,
      x=lerp c.lo c.hi h ∧ W x ≤ c.data.atPoint h := by
  induction s with
  | gap h => exact False.elim ((not_lt.mpr (a.trans b)) h)
  | @last c g =>
    obtain ⟨i,vi,e⟩ := segment a b
    exact ⟨c,by simp,i,vi,e,by rw [e];exact g i vi⟩
  | @next c z cs g _ ih =>
    rcases le_total x c.hi with h|h
    · obtain ⟨i,vi,e⟩ := segment a h
      exact ⟨c,by simp,i,vi,e,by rw [e];exact g i vi⟩
    obtain ⟨d,hd,u⟩ := ih h b
    exact ⟨d,List.mem_cons_of_mem _ hd,u⟩

theorem spans.cover {cs : List Piece} (s : spans W 0 1 cs) :
    represent cs W :=
  fun _ h => s.locate h.1 h.2

#print axioms Ray.from_cells
#print axioms spans.cover
end
end Prophet58.Encounter.Wait
