import Comparison.Time
import Comparison.Path

/-! A sequence of segments with common endpoints. A successful check
gives a potential at each actual integer number of remaining passes. -/
namespace Prophet58.Support.Route
open Set Channel Curve Products Segment

def layout (a : Angle) : Region := ⟨a.band,a.B,a.L,1⟩

def run (k m H Y : ℕ) (a : Angle) : ℕ → ℕ → List Segment → Bool
  | n,u,[] =>
    decide (n=m+2) && a.band.shape u &&
    decide (Path.initialValue (layout a) u * S ≤ 8*a.band.R*U*Y)
  | n,u,p::ps => p.valid k m H n u a && run k m H Y a (n+p.r+1) p.last ps

noncomputable section
set_option maxHeartbeats 1900000
set_option maxRecDepth 5000

structure Road (k m H Y n u : ℕ) (a : Angle) (F : ℕ → Level) : Prop where
  start : F n = Products.level a.band u
  safe : ∀ i, Segment.safe (F i)
  step : ∀ i, n ≤ i → i < m+2 → transition k m H a i (F i) (F (i+1))
  last : (F (m+2)).height a.center ≤ a.band.scaleX * (Y/(S:ℝ))
  endTime : n ≤ m+2

variable {k m H n Y u v : ℕ} {a : Angle} {ps : List Segment}
    {p : Segment} {F : ℕ → Level}

theorem base (g : Grid a H) (h : run k m H Y a n u [] = true) :
    ∃ F, Road k m H Y n u a F := by
  simp only [run,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨e,y⟩,t⟩ := h
  subst n
  refine ⟨fun _ => Products.level a.band u,rfl,
    fun _ => ⟨Track.direction y,fun x => Band.pos_height y x⟩,
    fun i l r => by omega,?_,le_rfl⟩
  have j := (Nat.cast_le (α:=ℝ)).mpr t
  simp only [Nat.cast_mul,Nat.cast_ofNat] at j
  change heightAt ((layout a).band.profile u) (layout a).center ≤ _
  rw [Path.center_value (r:=layout a) g.radius,← mul_div_assoc,le_div_iff₀ S_pos]
  change _ ≤ (a.band.R:ℝ)*U*Y
  linarith only [j]

def prepend (z : Span) (b : Band) (n : ℕ) (F : ℕ → Level) (i : ℕ) :=
  if i < n+z.r+1 then z.value b (i-n) else F i

theorem prepend_at (q : Road k m H Y (n+p.r+1) p.last a F)
    {i : ℕ} (h : i ≤ n+p.r+1) :
    prepend (p.span k m u) a.band n F i = (p.span k m u).value a.band (i-n) := by
  unfold prepend
  change (if i<n+p.r+1 then _ else _) = _
  split
  · rfl
  next g =>
    have b : i=n+p.r+1 := by omega
    rw [b,q.start,show n+p.r+1-n=p.r+1 by omega]
    exact (Span.final_value (p.span k m u) a.band).symm

theorem join (g : Grid a H) (h : p.valid k m H n u a = true)
    (q : Road k m H Y (n+p.r+1) p.last a F) :
    Road k m H Y n u a (prepend (p.span k m u) a.band n F) := by
  have bound := q.endTime
  refine ⟨?_,?_,?_,?_,by omega⟩
  · rw [prepend_at q (by omega),Nat.sub_self,Span.initial]
    rfl
  · intro i
    unfold prepend
    change Segment.safe (if i<n+p.r+1 then _ else _)
    split
    · exact Segment.shape h (by omega)
    exact q.safe _
  · intro i lo hi
    by_cases l : i < n+p.r+1
    · rw [prepend_at q l.le,prepend_at q (by omega),show i+1-n=i-n+1 by omega]
      have e := Segment.step g h (show i-n ≤ p.r by omega)
      simp only [Nat.add_sub_of_le lo] at e
      exact e
    have p0 : ¬ i+1 < n+(p.span k m u).r+1 := by simp only [span]; omega
    have p1 : ¬ i < n+(p.span k m u).r+1 := l
    rw [prepend,if_neg p1,prepend,if_neg p0]
    exact q.step i (by omega) hi
  rw [prepend,if_neg (show ¬ m+2<n+(p.span k m u).r+1 from not_lt.mpr bound)]
  exact q.last

theorem rows (g : Grid a H) (h : run k m H Y a n u ps = true) :
    ∃ F, Road k m H Y n u a F := by
  induction ps generalizing n u with
  | nil => exact base g h
  | cons p ps ih =>
    simp only [run,Bool.and_eq_true] at h
    obtain ⟨F,q⟩ := ih h.2
    exact ⟨_,join g h.1 q⟩

def shifted (a : Angle) (X : Level) (x : ℝ) := X.height (a.center+x/U)

theorem translate {x z K M μ : ℝ} {j : ℕ} {X Y : Level}
    (t : Test K M μ j X.height Y.height (a.center+x/U) z) :
    Test K M μ j (shifted a X) (shifted a Y) x (z*U) := by
  obtain ⟨A,D,l,v⟩ := t
  have up := U_pos
  refine ⟨A,D/U,fun y => ?_,fun w g => ?_⟩
  · unfold shifted
    convert l (a.center+y/U) using 1
    ring
  unfold shifted
  rw [show (x-z*U)/U=x/U-z by rw [sub_div,mul_div_cancel_right₀ _ up.ne'],← add_sub_assoc,
    show z*U*(D/U)=z*D by field_simp; ring]
  exact v w g

theorem bound (g : Grid a H) (shape : a.band.shape u = true)
    (h : run k m H Y a 0 u ps = true) :
    ∃ W, Bound k m a.low.deg (H/(S:ℝ)*U) (a.low.amount a.band) W ∧
      W (m+2) 0 ≤ a.band.scaleX * (Y/(S:ℝ)) := by
  obtain ⟨F,q⟩ := rows g h
  have up := U_pos
  refine ⟨fun i => shifted a (F i),⟨mul_pos g.scale up,
    mul_nonneg (Band.scale_pos g.space).le (weight_nn _),
    fun i x => (q.safe i).2 _,?_,?_,?_⟩,?_⟩
  · intro x
    have e := Band.linear_height shape (a.center+x/U)
    rw [show a.center+x/U-a.band.J-1/2=x/U by unfold Angle.center;ring,
      div_mul_cancel₀ _ up.ne'] at e
    rw [q.start]
    exact e
  · intro i x
    have t := (q.safe i).1 (a.center+x/U)
    refine ⟨(F i).slope (a.center+x/U)/U,fun y => ?_⟩
    unfold shifted
    convert t (a.center+y/U) using 1
    ring
  · intro b hb w wl wh
    obtain ⟨d,l,t⟩ := q.step b (Nat.zero_le b) hb w wl wh
    let x := Support.pos (H/(S:ℝ)*U) b (feedback m w)
    have e : a.center+x/U=a.center+H/(S:ℝ)*(feedback m w-b) := by
      unfold x Support.pos
      rw [mul_right_comm (H/(S:ℝ)),mul_div_cancel_right₀ _ up.ne']
    rw [← e] at t
    refine ⟨d*U,?_,translate t⟩
    rw [mul_right_comm (H/(S:ℝ))]
    exact mul_le_mul_of_nonneg_right l up.le
  simpa only [shifted,zero_div,add_zero] using q.last

end
end Prophet58.Support.Route
