import Prophet58.ChannelFaces

/-! The whole trajectory and its terminal bound. The selector across a
junction uses the face of the interval ending at that junction. -/
namespace Prophet58.Channel
noncomputable section
open Set
set_option maxHeartbeats 1200000

def center (m : Meta) : ℝ := (m.zone.J:ℝ)+1/2

def Ends (m : Meta) (a : Face) := a.time=1 ∧
  heightAt a.v (center m) ≤ m.zone.raiseBy m.height ∧
  a.lift ≤ m.zone.raiseBy m.slope

structure Walk (m : Meta) (k : ℕ) (F : ℝ → Face) : Prop where
  law : ∀ t ∈ Icc (0:ℝ) 1, (F t).time = t ∧ Active m k (F t)
  ordered : ∀ t ∈ Icc (0:ℝ) 1, ∀ s ∈ Icc (0:ℝ) 1, t ≤ s → Follows (F t) (F s)
  endValue : Ends m (F 1)

variable {m : Meta} {u : Stage} {v : Step} {k : ℕ}

theorem center_value (h : 1 ≤ m.zone.J) (x : ℕ) :
    heightAt (m.zone.profile x) (center m) =
      (Band.valAt x (m.zone.J+m.zone.offset-1) +
         6*Band.valAt x (m.zone.J+m.zone.offset) +
           Band.valAt x (m.zone.J+m.zone.offset+1))/8 := by
  let b := m.zone
  have ht : (1/2:ℝ) ∈ Icc (0:ℝ) 1 := ⟨by norm_num,by norm_num⟩
  have y := (on_cell (b.profile x) (b.J:ℤ) ht).1
  rw [Int.cast_natCast] at y
  change heightAt (b.profile x) (b.J+1/2:ℝ) =
      (Band.valAt x (b.J+b.offset-1) + 6*Band.valAt x (b.J+b.offset) +
        Band.valAt x (b.J+b.offset+1))/8
  change 1 ≤ b.J at h
  rw [y,piece,show (b.J:ℤ)-1=↑(b.J-1:ℕ) by omega,
      show (b.J:ℤ)+1=↑(b.J+1:ℕ) by omega,
      b.inner x (show b.J-1 ≤ 2*b.J by omega),
      b.inner x (show b.J ≤ 2*b.J by omega),
      b.inner x (show b.J+1 ≤ 2*b.J by omega),
      show b.J-1+b.offset=b.J+b.offset-1 by omega,
      show b.J+1+b.offset=b.J+b.offset+1 by omega]
  unfold quad
  ring

theorem ends (h : Good m) (u : Stage)
    (d : Step.done m.task v m.height m.slope = true) :
    Ends m (slabFace m u v 1) := by
  simp only [Step.done,Meta.task,decide_eq_true_eq] at d
  obtain ⟨a,b,c⟩ := face_last m u v
  unfold Ends
  rw [a,b,c,center_value h.rad]
  refine ⟨?_,?_,m.zone.raise_mono d.2.1⟩
  · rw [time,d.1,div_self T_pos.ne']
  have e := (Nat.cast_le (α:=ℝ)).mpr d.2.2
  push_cast at e
  unfold Band.raiseBy Band.scaleX Band.valAt
  rw [← mul_div_assoc,le_div_iff₀ S_pos]
  linarith only [e]

theorem full_route (h : Good m) (lo : m.zone.low ≤ k) (hi : k ≤ m.zone.high)
    (l : List Step) (a : u.allowed m.task = true)
    (b : m.zone.shape u.knots = true)
    (r : Table.bridge m.task u (v::l) = true)
    (d : Table.finish m.task m.height m.slope (v::l) = true)
    (g : Step.chain m.task u (v::l) = true) :
    Legal m u v ∧ ∃ y, Ends m y ∧ Route (Active m k) (slabFace m u v 0) y := by
  induction l generalizing u v with
  | nil =>
    rw [Table.bridge,Bool.and_eq_true,decide_eq_true_eq] at r
    rw [Step.chain] at g
    rw [Table.finish] at d
    have p := legal a b g r.1
    exact ⟨p,_,ends h u d,p.path h lo hi⟩
  | cons w l ih =>
    rw [Table.bridge,Bool.and_eq_true,decide_eq_true_eq] at r
    rw [Step.chain,Bool.and_eq_true,Bool.and_eq_true] at g
    rw [Table.finish] at d
    have p := legal a b g.1.1 r.1
    obtain ⟨q,z,y,e⟩ := ih (u:=v.dest) (v:=w) p.stop p.rows.2.2.1 r.2 d g.2
    have j := meeting p q g.1.2
    exact ⟨p,z,y,(p.path h lo hi).stitch e j.1 j.2⟩

theorem walk_of_route {a b : Face} (h : a.time = 0) (e : Ends m b)
    (p : Route (Active m k) a b) : ∃ F, Walk m k F := by
  obtain ⟨_,F,r,g⟩ := p
  rw [h,e.1] at r g
  have q := r 1 ⟨zero_le_one,le_rfl⟩
  exact ⟨F,fun t ht => ⟨(r _ ht).1,(r _ ht).2.1⟩,g,q.1,
    (q.2.2.2.same (q.1.trans e.1.symm) _).trans e.2.1,q.2.2.2.lift.trans e.2.2⟩

theorem Table.walk {b : Table} (ok : b.valid = true)
    (lo : b.meta.zone.low ≤ k) (hi : k ≤ b.meta.zone.high) :
    ∃ F, Walk b.meta k F := by
  simp only [Table.valid,Step.initial,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨p,⟨⟨z,e⟩,f⟩⟩,r⟩,d⟩,s⟩ := ok
  cases q : b.steps with
  | nil => rw [q,Step.chain] at s; contradiction
  | cons v l =>
    rw [q] at r d s
    obtain ⟨_,y,a,t⟩ := full_route (good p) lo hi l e f r d s
    apply walk_of_route _ a t
    rw [(face_first _ _ _).1,time,z,Nat.cast_zero,zero_div]

end
end Prophet58.Channel
