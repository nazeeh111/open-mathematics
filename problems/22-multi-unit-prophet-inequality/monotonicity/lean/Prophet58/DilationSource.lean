import Prophet58.ChannelWalk
import Prophet58.ChannelLogic

/-! Only the spline data and their proof obligations. The earlier loss,
rate, moment allowance and square-root bounds have no role in this test. -/
namespace Prophet58.Dilation
open Channel
set_option maxHeartbeats 1000000

def clearPrices (b : Table) : Table :=
  {b with meta := {b.meta with loss := 0, rate := 0, bill := 0, sq := 0, ex := 0, inv := 0}}

theorem old_test_fails (b : Table) : (clearPrices b).valid = false := by
  have e : (clearPrices b).meta.ok = false := by
    simp [clearPrices,Meta.ok]
  simp [Table.valid,e]

def geometry (m : Meta) :=
  let b := m.zone
  decide (5 ≤ b.low ∧ b.low ≤ b.high ∧ b.high ≤ 4449 ∧ b.high ≤ m.cap^2 ∧
    1 ≤ b.R ∧ 1 ≤ b.J ∧ 2*b.J+1 ≤ 4*b.R ∧ m.j+1 ≤ size) &&
    slopeTest m.j m.mu m.rates

def frame (b : Table) :=
  let d := b.meta.task
  geometry b.meta && Step.initial d b.first && Table.bridge d b.first b.steps &&
    Table.finish d b.meta.height b.meta.slope b.steps

structure Spline (b : Table) : Prop where
  good : Good b.meta
  initial : Step.initial b.meta.task b.first = true
  bridge : Table.bridge b.meta.task b.first b.steps = true
  finish : Table.finish b.meta.task b.meta.height b.meta.slope b.steps = true
  chain : Step.chain b.meta.task b.first b.steps = true

variable {b : Table}

theorem geometry_good {m : Meta} (a : geometry m = true) : Good m := by
  simp only [geometry,Bool.and_eq_true,decide_eq_true_eq] at a
  obtain ⟨⟨l,h,u,c,r,j,v,d⟩,s⟩ := a
  exact ⟨l,h,u,c,r,j,v,d,s⟩

theorem spline (h : frame b = true)
    (u : Step.chain b.meta.task b.first b.steps = true) : Spline b := by
  simp only [frame,Bool.and_eq_true] at h
  obtain ⟨⟨⟨p,q⟩,a⟩,c⟩ := h
  exact ⟨geometry_good p,q,a,c,u⟩

theorem Spline.walk {k : ℕ} (ok : Spline b)
    (lo : b.meta.zone.low ≤ k) (hi : k ≤ b.meta.zone.high) :
    ∃ F, Walk b.meta k F := by
  obtain ⟨p,h,r,d,s⟩ := ok
  simp only [Step.initial,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨z,e⟩,f⟩ := h
  cases q : b.steps with
  | nil => rw [q,Step.chain] at s; contradiction
  | cons v l =>
    rw [q] at r d s
    obtain ⟨_,y,a,t⟩ := full_route p lo hi l e f r d s
    apply walk_of_route _ a t
    rw [(face_first _ _ _).1,time,z,Nat.cast_zero,zero_div]

end Prophet58.Dilation
