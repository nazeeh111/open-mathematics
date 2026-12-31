import Comparison.Curve

/-! One affine lower bound for every backward difference of a quadratic.
Only one previous interval is needed, even when the mesh is nonuniform.
The numerator and line are in units of the current interval width. -/
namespace Prophet58.Support.Delay
noncomputable section
open Set Curve

set_option maxHeartbeats 4400000
set_option maxRecDepth 4500

variable {r t u h a b c P X Y L R : ℝ}

structure Floor (r P X Y L R : ℝ) : Prop where
  positive : 0 < r
  small : r ≤ 1
  past : L ≤ P
  start : L ≤ X
  finish : R ≤ Y
  last : R ≤ avg (1-r/2) X Y
  early : avg r L R ≤ avg (r/2) X Y
  joint : 2*avg (r/2) L R ≤ P+X

theorem rising {v w : ℝ} (h : a ≤ b) (p : v ≤ w) :
    avg v a b ≤ avg w a b := by
  unfold avg
  linarith only [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr p)]

theorem interpolate {p q x y u v : ℝ} (s : p ≤ q) (lo : p ≤ t) (hi : t ≤ q)
    (a : avg p x y ≤ avg p u v) (b : avg q x y ≤ avg q u v) :
    avg t x y ≤ avg t u v := by
  rcases s.eq_or_lt with e|e
  · rw [le_antisymm hi (e ▸ lo)]
    exact b
  apply le_of_mul_le_mul_left _ (sub_pos.mpr e)
  have i := mul_le_mul_of_nonneg_left a (sub_nonneg.mpr hi)
  have j := mul_le_mul_of_nonneg_left b (sub_nonneg.mpr lo)
  unfold avg at *
  linarith only [i,j]

theorem Floor.inner (m : Floor r P X Y L R) (ht : t ∈ Icc (0:ℝ) 1)
    (hh : h ∈ Icc (0:ℝ) r) (e : h ≤ t) :
    avg t L R ≤ avg (t-h/2) X Y := by
  rcases le_total Y X with y|y
  · refine (avg_le ht.1 ht.2 m.start m.finish).trans ?_
    unfold avg
    linarith only [mul_nonneg hh.1 (sub_nonneg.mpr y)]
  rcases le_total t r with s|s
  · have f := interpolate m.positive.le ht.1 s
      (show avg 0 L R ≤ avg 0 X (avg (1/2) X Y) by simpa [avg] using m.start)
      (show avg r L R ≤ avg r X (avg (1/2) X Y) by
        rw [show avg r X (avg (1/2) X Y)=avg (r/2) X Y by unfold avg; ring]
        exact m.early)
    rw [show avg t X (avg (1/2) X Y)=avg (t/2) X Y by unfold avg; ring] at f
    exact f.trans (rising y (by linarith only [e]))
  have eq : ∀ q, avg q (avg (-r/2) X Y) (avg (1-r/2) X Y) = avg (q-r/2) X Y := by
    intro q
    unfold avg
    ring
  have f := interpolate m.small s ht.2
    (show avg r L R ≤ avg r (avg (-r/2) X Y) (avg (1-r/2) X Y) by
      rw [eq,show r-r/2=r/2 by ring]
      exact m.early)
    (show avg 1 L R ≤ avg 1 (avg (-r/2) X Y) (avg (1-r/2) X Y) by
      rw [eq]
      simpa [avg] using m.last)
  rw [eq] at f
  exact f.trans (rising y (by linarith only [hh.2]))

theorem Floor.outer (m : Floor r P X Y L R) (hu : u ∈ Icc (0:ℝ) 1)
    (hh : h ∈ Icc (0:ℝ) r) :
    avg (h*u) L R ≤ avg u P (avg (h*u/2) X Y) := by
  have a := avg_le hu.1 hu.2 m.past m.start
  have lo := sub_nonneg.mpr hu.2
  have g := mul_le_mul_of_nonneg_left m.past (sq_nonneg (1-u))
  have f := mul_le_mul_of_nonneg_left m.joint (mul_nonneg lo hu.1)
  have v := mul_le_mul_of_nonneg_left m.early (sq_nonneg u)
  have z : avg (r*u) L R ≤ avg u P (avg (r*u/2) X Y) := by
    unfold avg at *
    linarith only [g,f,v]
  apply le_of_mul_le_mul_left _ m.positive
  have e := mul_le_mul_of_nonneg_left a (sub_nonneg.mpr hh.2)
  have d := mul_le_mul_of_nonneg_left z hh.1
  unfold avg at *
  linarith only [e,d]

theorem difference (a b c t h : ℝ) :
    quad t a b c - quad (t-h) a b c =
      h*avg (t-h/2) (2*(b-a)) (2*(c-b)) := by
  unfold quad avg
  ring

theorem Floor.bound (m : Floor r P (2*(b-a)) (2*(c-b)) L R)
    (ht : t ∈ Icc (0:ℝ) 1) (hh : h ∈ Ioc (0:ℝ) r)
    {z : ℝ} (front : h ≤ t → z = quad (t-h) a b c)
    (back : t ≤ h → (h-t)*P ≤ a-z) :
    h*avg t L R ≤ quad t a b c - z := by
  rcases le_total h t with v|v
  · rw [front v,difference]
    exact mul_le_mul_of_nonneg_left (m.inner ht ⟨hh.1.le,hh.2⟩ v) hh.1.le
  let u := t/h
  have hu : u ∈ Icc (0:ℝ) 1 :=
    ⟨div_nonneg ht.1 hh.1.le,(div_le_one hh.1).mpr v⟩
  have e := m.outer hu ⟨hh.1.le,hh.2⟩
  have q : h*u=t := by unfold u; exact mul_div_cancel₀ _ hh.1.ne'
  rw [q] at e
  have k := mul_le_mul_of_nonneg_left e hh.1.le
  rw [show h*avg u P (avg (t/2) (2*(b-a)) (2*(c-b))) =
      (h-t)*P + (quad t a b c - a) by
        rw [show avg u P (avg (t/2) (2*(b-a)) (2*(c-b))) =
          P + u*(avg (t/2) (2*(b-a)) (2*(c-b))-P) by unfold avg;ring,
          mul_add,← mul_assoc,q]
        unfold quad avg
        ring] at k
  linarith only [k,back v]

end
end Prophet58.Support.Delay
