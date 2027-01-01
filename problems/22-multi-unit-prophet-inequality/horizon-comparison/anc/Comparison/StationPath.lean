import Comparison.Parcel
import Comparison.Reserve

/-! Three time coefficients give one complete interval, including
its additional cost. The number of passes can vary while the three
finite tests are held fixed. -/
namespace Prophet58.Encounter.Wait.Integer
open Set
set_option maxHeartbeats 7300000
set_option maxRecDepth 6700

structure Interval where
  width : ℤ
  fee : ℤ
  middle : List Block
  finish : List Block
  first : Parcel
  second : Parcel
  third : Parcel

def Interval.ok (a : Interval) (g : Grid) (t B : ℤ) (X : List Block) :=
  decide (0 < a.width ∧ 0 ≤ a.fee) &&
  a.first.good g a.width a.fee t B X X a.middle &&
  a.second.good g (2*a.width) a.fee (t+a.width) B a.middle X a.finish &&
  a.third.good g a.width a.fee (t+2*a.width) B a.finish a.middle a.finish

def Interval.premium (a : Interval) := 2*a.width*a.fee

noncomputable def money (g : Grid) (B a : ℤ) :=
  (B:ℝ)/g.E + (a:ℝ)/(g.T*g.E:ℝ)

variable {g : Grid} {k m : ℕ} {t h f B C : ℤ} {x : ℝ} {X Y Z : List Block} {a : Interval}

theorem gradient_mid (h : ℤ) :
    gradient g (2*h) f X Z = half (gradient g h f X Y) (gradient g h f Y Z) := by
  funext y
  simp only [gradient,half,blend,mix,Int.cast_mul,Int.cast_ofNat]
  ring

theorem duration (p : Units g) (l : 0 < (h:ℝ)) (t : ℤ) :
    ((((t+2*h:ℤ):ℝ)/g.T) - (t:ℝ)/g.T)*gradient g h f X Y x =
      2*(func g Y x-func g X x+((h:ℝ)*f)/(g.T*g.E:ℝ)) := by
  have tp := p.tp
  have ep := p.ep
  unfold gradient
  push_cast
  field_simp
  ring

theorem Interval.finish_frame (q : Budget g k m) (e : a.ok g t B X = true) :
    Frame m (tariff g k m) ((B:ℝ)/g.E) (((t+2*a.width:ℤ):ℝ)/g.T)
      (func g a.finish) (gradient g a.width a.fee a.middle a.finish) := by
  simp only [Interval.ok,Bool.and_eq_true] at e
  exact Parcel.frame q e.2

theorem Interval.back (q : Budget g k m) (e : a.ok g t B X = true)
    (cp : 0 ≤ C)
    (tail : reachable m (tariff g k m) (money g B C)
      (((t+2*a.width:ℤ):ℝ)/g.T) (func g a.finish)) :
    reachable m (tariff g k m) (money g B (C+a.premium)) ((t:ℝ)/g.T) (func g X) := by
  have last := a.finish_frame q e
  simp only [Interval.ok,Bool.and_eq_true,decide_eq_true_eq] at e
  obtain ⟨⟨⟨⟨l,u⟩,x⟩,y⟩,_⟩ := e
  have w := (Int.cast_pos (R:=ℝ)).mpr l
  have mid := Parcel.frame q y
  have first := Parcel.frame q x
  have tp := q.size.tp
  have ep := q.size.ep
  have tl : (t:ℝ)/g.T ≤ ((t+2*a.width:ℤ):ℝ)/g.T :=
    div_le_div_of_nonneg_right (by push_cast;linarith only [w]) tp.le
  have ap : 0 ≤ ((a.width:ℝ)*a.fee)/(g.T*g.E:ℝ) := by
    have j : 0 ≤ (a.fee:ℝ) := by exact_mod_cast u
    positivity
  have use : (B:ℝ)/g.E ≤ money g B C := by
    unfold money
    exact le_add_of_nonneg_right (div_nonneg (by exact_mod_cast cp) (mul_pos tp ep).le)
  rw [gradient_mid (Y:=a.middle) a.width,
    show ((t+a.width:ℤ):ℝ)/g.T =
     ((t:ℝ)/g.T+((t+2*a.width:ℤ):ℝ)/g.T)/2 by push_cast;ring] at mid
  rw [show money g B (C+a.premium) = money g B C +
      2*(((a.width:ℝ)*a.fee)/(g.T*g.E:ℝ)) by
        unfold money Interval.premium;push_cast;ring]
  exact reserve first mid last tl ap (fun _ _ => (duration q.size w t).le)
    (fun _ _ => (duration q.size w t).le) use tail

def walk (g : Grid) (B : ℤ) : ℤ → List Block → List Interval → ℤ → Bool
  | _, _, [], _ => false
  | t, X, a::ls, bill =>
    a.ok g t B X &&
    match ls with
    | [] => decide (t+2*a.width=g.T ∧ bill=a.premium)
    | b::bs => decide (a.premium ≤ bill) &&
      walk g B (t+2*a.width) a.finish (b::bs) (bill-a.premium)

theorem walk_sound (q : Budget g k m)
    (free : ∀ x ∈ Ioo (0:ℝ) 1, 0 ≤ tariff g k m x)
    {ls : List Interval} (e : walk g B t X ls C = true) :
    reachable m (tariff g k m) (money g B C) ((t:ℝ)/g.T) (func g X) := by
  induction ls generalizing t X C with
  | nil => simp [walk] at e
  | cons a ls ih =>
    rw [walk.eq_def] at e
    simp only [Bool.and_eq_true] at e
    obtain ⟨u,w⟩ := e
    cases ls with
    | nil =>
      simp only [decide_eq_true_eq] at w
      have v := a.finish_frame q u
      rw [w.1,div_self q.size.tp.ne'] at v
      rw [w.2,← zero_add a.premium]
      apply a.back q u le_rfl
      simp only [money,Int.cast_zero,zero_div,add_zero,w.1,div_self q.size.tp.ne']
      exact v.finish_one free
    | cons b bs =>
      simp only [Bool.and_eq_true,decide_eq_true_eq] at w
      have z := a.back q u (sub_nonneg.mpr w.1) (ih w.2)
      rwa [sub_add_cancel] at z

#print axioms walk_sound
end Prophet58.Encounter.Wait.Integer
