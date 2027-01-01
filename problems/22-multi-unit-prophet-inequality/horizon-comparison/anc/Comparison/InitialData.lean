import Comparison.StationPath

/-! The short linear beginning is part of the integer certificate.
It includes the first pass for all the budgets of a half-line. -/
namespace Prophet58.Encounter.Wait.Integer
open Set
set_option maxHeartbeats 6200000
set_option maxRecDepth 6200

structure StartData where
  time : ℤ
  slope : ℤ
  root : ℤ
  debit : ℤ

def flat (s : ℤ) (c : Block) := decide
  (c.v.l=2*s*c.a ∧ c.v.m=s*(c.a+c.b) ∧ c.v.r=2*s*c.b)

def StartData.ok (a : StartData) (g : Grid) (b : ℤ) (X : List Block) :=
  chain g.Y 0 0 X && X.all (flat a.slope) &&
  charge g.j g.Z g.S g.E g.K g.μ g.E a.debit a.root &&
  decide (0 < a.time ∧ a.time ≤ g.T ∧ g.T ≤ g.P*a.time ∧ 0 ≤ a.slope ∧
    a.slope*g.T ≤ g.P*g.S*a.time ∧ a.debit*a.time ≤ 2*g.Y*a.slope*g.T ∧
    2*g.Y*a.slope ≤ b)

noncomputable def coeff (g : Grid) (a : StartData) :=
  ((a.slope:ℝ)*g.T)/(g.S*a.time:ℝ)

variable {g : Grid} {k m : ℕ} {a : StartData} {B C : ℤ} {X : List Block}

theorem flat.value {s : ℤ} {c : Block} (h : flat s c = true)
    (Y S t : ℝ) :
    (c.piece Y S).data.atPoint t = (s/S)*lerp (c.a/Y) (c.b/Y) t := by
  rw [flat,decide_eq_true_eq] at h
  simp only [Block.piece,Three.real,Controls.atPoint,lerp,h.1,h.2.1,h.2.2]
  push_cast
  ring

theorem StartData.value (q : Units g) (h : a.ok g B X = true)
    (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) :
    func g X x = ((a.slope:ℝ)/g.S)*x := by
  simp only [StartData.ok,Bool.and_eq_true,List.all_eq_true] at h
  obtain ⟨⟨⟨c,u⟩,_⟩,_⟩ := h
  obtain ⟨b,hb,t,ht,e⟩ := chain.locate c q.yp (x:=x)
    (by simpa only [Int.cast_zero,zero_div] using hx.1) hx.2
  have j := chain.image c q.yp g.S b hb t ht
  rw [e]
  exact j.trans (flat.value (u b hb) _ _ _)

theorem StartData.rate (q : Units g) (h : a.ok g B X = true) :
    coeff g a*(a.time/g.T)=(a.slope:ℝ)/g.S := by
  simp only [StartData.ok,Bool.and_eq_true,decide_eq_true_eq] at h
  have p := (Int.cast_pos (R:=ℝ)).mpr h.2.1
  have tp := q.tp
  have sp := q.sp
  unfold coeff
  field_simp
  ring

theorem StartData.line (q : Budget g k m) (h : a.ok g B X = true)
    (cp : 0 ≤ C) :
    Line k m g.j 1 (g.μ/g.S) (coeff g a) (money g B C) (a.time/g.T) := by
  have r := a.rate q.size h
  simp only [StartData.ok,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨_,paid⟩,p,t,m₀,i,j,l,b⟩ := h
  have tp := q.size.tp
  have sp := q.size.sp
  have ep := q.size.ep
  have yp := q.size.yp
  have mp := q.size.mp
  have pp := (Int.cast_pos (R:=ℝ)).mpr p
  have ip := (Int.cast_nonneg (R:=ℝ)).mpr i
  have f := price_sound q.size.zp sp ep mp paid
  have d : (a.debit:ℝ)/g.E ≤ coeff g a := by
    rw [coeff,div_le_div_iff₀ ep (mul_pos sp pp)]
    have v := (Int.cast_le (R:=ℝ)).mpr l
    push_cast at v
    unfold Grid.E
    push_cast
    linarith only [mul_le_mul_of_nonneg_right v sp.le]
  refine ⟨zero_lt_one,?_,?_,by unfold coeff;positivity,?_,?_,div_nonneg mp sp.le,?_⟩
  · rw [div_le_div_iff₀ (by positivity) tp,one_mul]
    have v := (Int.cast_le (R:=ℝ)).mpr m₀
    rw [Int.cast_mul,mul_comm] at v
    exact v.trans (mul_le_mul_of_nonneg_left q.least pp.le)
  · exact (div_le_one tp).mpr (by exact_mod_cast t)
  · rw [mul_one]
    apply le_trans _ q.least
    rw [coeff,div_le_iff₀ (mul_pos sp pp)]
    have v := (Int.cast_le (R:=ℝ)).mpr j
    push_cast at v
    linarith only [v]
  · rw [r,one_mul]
    apply le_trans _ (le_add_of_nonneg_right
      (div_nonneg (by exact_mod_cast cp : (0:ℝ) ≤ C) (mul_pos tp ep).le))
    rw [div_le_div_iff₀ sp ep]
    have v := (Int.cast_le (R:=ℝ)).mpr b
    push_cast at v
    unfold Grid.E
    push_cast
    linarith only [mul_le_mul_of_nonneg_right v sp.le]
  intro u hu
  have w := f u hu
  rw [div_self ep.ne',q.fixed] at w
  exact w.trans (add_le_add d le_rfl)

#print axioms StartData.line
end Prophet58.Encounter.Wait.Integer
