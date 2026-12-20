import Prophet58.ChannelRoute
import Prophet58.ChannelMotion
import Prophet58.ChannelCurb

/-! A single interval and its endpoint conditions. -/
namespace Prophet58.Channel
noncomputable section
open Set
set_option maxHeartbeats 1400000

def Active (m : Meta) (k : ℕ) (a : Face) : Prop :=
  0 ≤ a.lift ∧ Bent a.v ∧
  (∀ x, 0 ≤ heightAt a.v x ∧ (x-m.zone.J-1/2)*U ≤ heightAt a.v x) ∧
  ∀ x w g, 0 ≤ w → g ∈ Icc (0:ℝ) 1 → (0 < x → Slow m.cap a.time g) →
    w*remainder a.v x (mesh k*((m.zone.R:ℝ)*g)) ≤
       (mesh k)^2 * (heightAt a.d x + power m w)

def slabFace (m : Meta) (u : Stage) (v : Step) (t : ℝ) : Face :=
  ⟨chord (time u) (time v.dest) t,
    m.zone.atTime (Step.slab u v) t, m.zone.speedTime (Step.slab u v) t,
    chord (m.zone.raiseBy v.rise) (m.zone.raiseBy v.endRise) t⟩

variable {m : Meta} {u : Stage} {v w : Step} {s t : ℝ} {k : ℕ}

theorem Legal.active (h : Good m) (p : Legal m u v)
    (lo : m.zone.low ≤ k) (hi : k ≤ m.zone.high) (ht : t ∈ Icc (0:ℝ) 1) :
    Active m k (slabFace m u v t) := by
  refine ⟨?_,p.rows.bent ht,p.rows.lower ht,
    fun _ _ _ r a b => p.control h lo hi ht r a b⟩
  change 0 ≤ chord (m.zone.raiseBy v.rise) (m.zone.raiseBy v.endRise) t
  have x := sub_nonneg.mpr ht.2
  have y := ht.1
  unfold chord Band.raiseBy Band.scaleX
  positivity

theorem Legal.elapsed (p : Legal m u v) : time u < time v.dest :=
  div_lt_div_of_pos_right (Nat.cast_lt.mpr p.next) T_pos

theorem Legal.factor (p : Legal m u v) :
    (time v.dest-time u)*(2*(T:ℝ)/(Step.slab u v).width)=2 := by
  unfold time
  rw [← sub_div]
  have f : (0:ℝ) < v.dest.tick-(u.tick:ℝ) :=
    sub_pos.mpr (Nat.cast_lt.mpr p.next)
  simp only [Step.slab,Nat.cast_sub p.next.le]
  have g := T_pos
  field_simp
  ring

theorem face_d (m : Meta) (u : Stage) (v : Step) (t : ℝ) (i : ℤ) :
    (slabFace m u v t).d i =
      chord (m.zone.velocity (v.dest.tick-u.tick) u.knots v.mid i)
        (m.zone.velocity (v.dest.tick-u.tick) v.mid v.dest.knots i) t := by
  simp only [slabFace,Band.speedTime,dash,Step.slab,Band.velocity,chord]
  ring

theorem Legal.corrected (p : Legal m u v) (i : ℤ) :
    m.zone.driftAt (v.dest.tick-u.tick) v.endRise v.mid v.dest.knots i ≤
      m.zone.driftAt (v.dest.tick-u.tick) v.rise u.knots v.mid i :=
  Band.compare_grads p.rows.2.1 p.rows.2.2.1 p.rows.1 p.rows.2.1
    (Nat.sub_pos_of_lt p.next) p.variation i

theorem Legal.ordered (p : Legal m u v) (ht : t ≤ s) :
    Follows (slabFace m u v t) (slabFace m u v s) := by
  have h := m.zone.raise_mono p.rises
  refine ⟨chord_mono p.elapsed.le ht,chord_mono h ht,?_,?_⟩
  · intro i
    rw [face_d,face_d]
    simp only [slabFace,chord_sub]
    exact chord_anti (p.corrected i) ht
  intro i
  rw [face_d]
  exact quad_rise p.elapsed.le p.factor ht h (p.corrected i)

theorem Legal.path (h : Good m) (p : Legal m u v)
    (lo : m.zone.low ≤ k) (hi : k ≤ m.zone.high) :
    Route (Active m k) (slabFace m u v 0) (slabFace m u v 1) :=
  simple_route _ _ _ p.elapsed (fun _ => rfl)
    (fun _ ht => p.active h lo hi ht) (fun _ _ _ _ ts => p.ordered ts)

theorem face_first (m : Meta) (u : Stage) (v : Step) :
    (slabFace m u v 0).time = time u ∧
    (slabFace m u v 0).v = m.zone.profile u.knots ∧
    (slabFace m u v 0).lift = m.zone.raiseBy v.rise := by
  simp only [slabFace,chord_zero,eq_self,true_and,and_true]
  funext i
  simp [Band.atTime,bezier,quad,Step.slab]

theorem face_last (m : Meta) (u : Stage) (v : Step) :
    (slabFace m u v 1).time = time v.dest ∧
    (slabFace m u v 1).v = m.zone.profile v.dest.knots ∧
    (slabFace m u v 1).lift = m.zone.raiseBy v.endRise := by
  simp only [slabFace,chord_one,eq_self,true_and,and_true]
  funext i
  simp [Band.atTime,bezier,quad,Step.slab]

theorem meeting (p : Legal m u v) (q : Legal m v.dest w)
    (h : Step.linked m.zone u v w = true) :
    (slabFace m u v 1).time = (slabFace m v.dest w 0).time ∧
      Follows (slabFace m u v 1) (slabFace m v.dest w 0) := by
  rw [Step.linked,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨a,b,c⟩ := face_last m u v
  obtain ⟨d,e,f⟩ := face_first m v.dest w
  refine ⟨a.trans d.symm,(a.trans d.symm).le,?_,?_,?_⟩
  · rw [c,f]
    exact m.zone.raise_mono h.1
  · intro i
    rw [face_d,face_d,chord_zero,chord_one,c,f]
    exact Band.cross_grads q.rows.1 q.rows.2.1 p.rows.2.1 p.rows.2.2.1
      (Nat.sub_pos_of_lt q.next) (Nat.sub_pos_of_lt p.next) h.2 i
  intro i
  rw [a,d,b,e,sub_self,zero_mul,zero_mul,zero_add,sub_zero]

end
end Prophet58.Channel
