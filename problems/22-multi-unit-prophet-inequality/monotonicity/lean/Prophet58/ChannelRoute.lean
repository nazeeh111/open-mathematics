import Prophet58.ChannelValues

/-! Adjacent intervals may use different derivatives and different
values of the correction. A relation on faces records exactly the
one-sided facts needed across such a junction. -/
namespace Prophet58.Channel
noncomputable section
open Set
set_option maxHeartbeats 1100000

structure Face where
  time : ℝ
  v : Profile
  d : Profile
  lift : ℝ

structure Follows (a b : Face) : Prop where
  time : a.time ≤ b.time
  lift : a.lift ≤ b.lift
  slope : ∀ i, b.d i-b.lift ≤ a.d i-a.lift
  rise : ∀ i, (b.time-a.time)*b.d i + a.v i -
    (b.time-a.time)*(b.lift-a.lift) ≤ b.v i

variable {a b c d : Face} {P : Face → Prop}

theorem Follows.trans (h : Follows a b) (g : Follows b c) : Follows a c := by
  refine ⟨h.time.trans g.time,h.lift.trans g.lift,
    fun i => (g.slope i).trans (h.slope i),?_⟩
  intro i
  linarith only [h.rise i,g.rise i,
    mul_le_mul_of_nonneg_left (g.slope i) (sub_nonneg.mpr h.time),
    mul_nonneg (sub_nonneg.mpr g.time) (sub_nonneg.mpr h.lift)]

theorem Follows.height (h : Follows a b) (x : ℝ) :
    (b.time-a.time)*heightAt b.d x + heightAt a.v x -
      (b.time-a.time)*(b.lift-a.lift) ≤ heightAt b.v x := by
  simp only [sub_eq_add_neg]
  have l := h.rise
  simp only [sub_eq_add_neg] at l
  exact height_le l x

theorem Follows.same (h : Follows a b) (g : a.time=b.time) (x : ℝ) :
    heightAt a.v x ≤ heightAt b.v x := by
  simpa only [g,sub_self,zero_mul,zero_add,sub_zero] using h.height x

def Route (P : Face → Prop) (a b : Face) :=
  a.time ≤ b.time ∧ ∃ F : ℝ → Face,
    (∀ t ∈ Icc a.time b.time, (F t).time = t ∧ P (F t) ∧
      Follows a (F t) ∧ Follows (F t) b) ∧
    ∀ t ∈ Icc a.time b.time, ∀ s ∈ Icc a.time b.time, t ≤ s → Follows (F t) (F s)

theorem Route.stitch (h : Route P a b) (g : Route P c d)
    (e : b.time = c.time) (j : Follows b c) : Route P a d := by
  obtain ⟨ha,F,p,f⟩ := h
  obtain ⟨hb,G,q,r⟩ := g
  have u := (p _ ⟨ha,le_rfl⟩).2.2
  have v := (q _ ⟨le_rfl,hb⟩).2.2
  have ac := (u.1.trans u.2).trans j
  have bd := j.trans (v.1.trans v.2)
  have left : ∀ t ∈ Icc a.time d.time, t ≤ b.time → t ∈ Icc a.time b.time :=
    fun _ ht l => ⟨ht.1,l⟩
  have right : ∀ t ∈ Icc a.time d.time, ¬t ≤ b.time → t ∈ Icc c.time d.time :=
    fun _ ht l => ⟨e.ge.trans (le_of_not_ge l),ht.2⟩
  refine ⟨ha.trans bd.time,fun t => if t ≤ b.time then F t else G t,?_,?_⟩
  · intro t ht
    by_cases l : t ≤ b.time
    · simp only [if_pos l]
      obtain ⟨i,w,x,y⟩ := p t (left t ht l)
      exact ⟨i,w,x,y.trans bd⟩
    simp only [if_neg l]
    obtain ⟨i,w,x,y⟩ := q t (right t ht l)
    exact ⟨i,w,ac.trans x,y⟩
  intro t ht s hs ts
  by_cases k : s ≤ b.time
  · simp only [if_pos k,if_pos (ts.trans k)]
    exact f _ (left _ ht (ts.trans k)) _ (left _ hs k) ts
  simp only [if_neg k]
  by_cases l : t ≤ b.time
  · simp only [if_pos l]
    exact ((p _ (left _ ht l)).2.2.2.trans j).trans (q _ (right _ hs k)).2.2.1
  simp only [if_neg l]
  exact r _ (right _ ht l) _ (right _ hs k) ts

theorem simple_route (f : ℝ → Face) (u v : ℝ) (h : u < v)
    (tm : ∀ t, (f t).time = (1-t)*u+t*v)
    (ok : ∀ t ∈ Icc (0:ℝ) 1, P (f t))
    (mo : ∀ t ∈ Icc (0:ℝ) 1, ∀ s ∈ Icc (0:ℝ) 1, t ≤ s → Follows (f t) (f s)) :
    Route P (f 0) (f 1) := by
  have a : (f 0).time=u := by simp [tm]
  have b : (f 1).time=v := by simp [tm]
  have p := sub_pos.mpr h
  let y := fun t : ℝ => (t-u)/(v-u)
  have w : ∀ t ∈ Icc (f 0).time (f 1).time, y t ∈ Icc (0:ℝ) 1 := by
    rw [a,b]
    exact fun _ ht => ⟨div_nonneg (sub_nonneg.mpr ht.1) p.le,
      (div_le_one p).mpr (sub_le_sub_right ht.2 _)⟩
  refine ⟨by rw [a,b]; exact h.le,fun t => f (y t),?_,?_⟩
  · intro t ht
    have s := w t ht
    refine ⟨?_,ok _ s,mo 0 ⟨le_rfl,zero_le_one⟩ _ s s.1,
      mo _ s 1 ⟨zero_le_one,le_rfl⟩ s.2⟩
    rw [tm]
    unfold y
    field_simp
    ring
  intro t ht s hs ts
  exact mo _ (w _ ht) _ (w _ hs) (div_le_div_of_nonneg_right (sub_le_sub_right ts _) p.le)

end
end Prophet58.Channel
