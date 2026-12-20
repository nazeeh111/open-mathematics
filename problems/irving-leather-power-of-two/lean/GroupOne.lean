import GroupMarked

/-! Lower bounds when the defect is confined to one row. -/

namespace IrvingLeather.Groups
set_option maxHeartbeats 2000000

def t (a : Cell) := 1 - a.x
def price (a c : Cell) := R/2*w a c
def debt (a : Cell) := t a - R * (t a)^2
def extra (a : Cell) := R/2*(t a)^2

lemma R_pos : 0 ≤ R := by norm_num [R]
lemma R_two : 2 ≤ R := by norm_num [R]
lemma price_symm (a c : Cell) : price a c = price c a := by
  unfold price
  rw [w_symm]

lemma extra_nonneg (a : Cell) : 0 ≤ extra a :=
  mul_nonneg (by linarith only [R_pos]) (sq_nonneg _)

lemma at_end (a c : Cell) (h : a.bad = true) :
    R*(20/268) ≤ price a c + extra a := by
  have ht : 20/268 ≤ t a := by unfold t; linarith only [a.loss h]
  have sq : (20/268:ℚ)^2 ≤ (t a)^2 := by
    linarith only [mul_nonneg (sub_nonneg.mpr ht)
      (show 0 ≤ 20/268+t a by linarith only [ht])]
  have hbound : 20/268 ≤ w a c/2+(t a)^2/2 := by
    have u := bw a c h
    unfold b at u
    linarith only [u,sq]
  unfold price extra
  linarith only [mul_le_mul_of_nonneg_left hbound R_pos]

lemma debt_bound (a : Cell) : debt a ≤ 1/(4*R) := by
  unfold debt R
  linarith only [sq_nonneg (t a - 71824/(2*195472))]

lemma at_middle (a h c : Cell) (ha : a.bad = true) :
    R*(20/268) ≤ price a h + price a c - debt a := by
  have u := mul_le_mul_of_nonneg_left (bw a h ha) R_pos
  have v := mul_le_mul_of_nonneg_left (bw a c ha) R_pos
  have d := debt_bound a
  unfold price
  unfold R b at u v
  unfold R at d ⊢
  linarith only [u,v,d]

lemma pays (a c : Cell) : debt a ≤ price a c := by
  have h := w_min a c
  rcases le_total b (z a.x/2) with e|e
  · rw [min_eq_left e] at h
    have d := debt_bound a
    unfold price
    unfold b at h
    unfold R at d ⊢
    linarith only [d,h]
  · rw [min_eq_right e] at h
    unfold z at h
    unfold price debt t R
    linarith only [h,sq_nonneg (1-a.x),a.hi]

def single (h a c k : Cell) :=
  extra h + price h a + price a c + price c k + extra k - debt a - debt c

theorem one_row (h a c k : Cell) (bad : marked h a c k) :
    R*(20/268) ≤ single h a c k := by
  unfold single
  have ah := pays a h
  have ca := pays c a
  have ck := pays c k
  rw [price_symm] at ah ca
  rcases bad with u|u|u|u
  · linarith only [at_end h a u,pays a c,ck,extra_nonneg k]
  · have p := at_middle a h c u
    rw [price_symm a h] at p
    linarith only [p,ck,extra_nonneg h,extra_nonneg k]
  · have p := at_middle c a k u
    rw [price_symm c a] at p
    linarith only [p,ah,extra_nonneg h,extra_nonneg k]
  · have p := at_end k c u
    rw [price_symm] at p
    linarith only [p,ah,ca,extra_nonneg h]

lemma marked_sixteen (a y c v : Cell) (ha : a.bad = true) :
    20/268 ≤ (w a y + w c v + (a.x-c.x)^2 + (y.x-v.x)^2)/2 := by
  have pa := bw a y ha
  unfold b at pa
  rcases lt_or_eq_of_le c.hi with e|e
  · have h1 : 1/20 ≤ b := by norm_num [b]
    have h2 : 1/20 ≤ min b (z c.x/2) := le_min h1 (by linarith only [changed c e])
    linarith only [pa,h2,w_min c v,sq_nonneg (a.x-c.x),sq_nonneg (y.x-v.x)]
  · rw [e]
    have u := a.loss ha
    linarith only [pa,w0 c v,sq_nonneg (y.x-v.x),u,sq_nonneg (a.x-248/268)]

#print axioms one_row
#print axioms marked_sixteen
end IrvingLeather.Groups
