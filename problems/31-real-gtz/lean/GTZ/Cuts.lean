import GTZ.Ranges
import GTZ.Routing

/-!
The simultaneous alternative in the score test is retained. Discarding
it for a small minor could lead to a false exclusion. Slack bounds below
apply only when that alternative is impossible throughout the box.
-/
noncomputable section
namespace GTZ.Grid
variable {q : Box} {p : Vector20}

def ends (q : Box) (f : Span → ℤ) : Vector20 := fun i => f (q.get i)

set_option maxHeartbeats 5000000
set_option maxRecDepth 10000

theorem table_ok : ∀ i : Ix,
    ns i = [step i 0 0,step i 0 1,step i 0 2,step i 1 0,step i 1 1,step i 1 2,
            step i 2 0,step i 2 1,step i 2 2] := by decide +kernel

theorem table_entry : ∀ i j : Ix, j ∈ ns i → ∃ a b, step i a b = j := by decide +kernel

theorem sum_eq (q : Box) (f : Span → ℤ) (i : Ix) :
    (sumEnds q i f : ℝ) = nearSum (ends q f) i := by
  rw [sumEnds,table_ok]
  simp only [List.foldl_cons,List.foldl_nil, zero_add, Int.cast_add, nearSum, Fin.sum_univ_three,
    ends, add_assoc]

theorem monotone_sum {p z : Vector20} (h : ∀ j, p j ≤ z j) (i : Ix) :
    nearSum p i ≤ nearSum z i :=
  Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => h _

theorem summand {p z : Vector20} (h : ∀ j, p j ≤ z j) {i j : Ix} (hj : j ∈ ns i) :
    z j - p j ≤ nearSum z i - nearSum p i :=
  (table_entry i j hj).elim fun a ha => ha.elim fun b hb =>
    have h1 := summand_cut (fun y => p (step i a y)) (fun y => z (step i a y)) (fun _ => h _) b
    have h2 := summand_cut (fun x => ∑ y, p (step i x y)) (fun x => ∑ y, z (step i x y))
      (fun _ => Finset.sum_le_sum fun _ _ => h _) a
    hb ▸ h1.trans h2

theorem select_box {v w : Box} {c : Prop} [Decidable c] (yes : Has v p) (no : Has w p) :
    Has (if c then v else w) p :=
  if e : c then by rw [if_pos e]; exact yes else by rw [if_neg e]; exact no

theorem adjust_sound (hq : Has q p) (i : Ix) (d : ℤ)
    (a : nearSum (ends q Span.hi) i - nearSum p i ≤ (up d 25:ℝ))
    (b : nearSum p (flip i) - nearSum (ends q Span.lo) (flip i) ≤ (up d 5:ℝ)) :
    Has (adjust q i d) p :=
  have lower : ∀ j, ends q Span.lo j ≤ p j := fun j => (hq j).1
  have upper : ∀ j, p j ≤ ends q Span.hi j := fun j => (hq j).2
  let f : Ix → Span := fun j => ⟨(q.get j).hi - up d 25,(q.get j).hi⟩
  let w := if up d 25 < N*N then sweep q (ns i) f else q
  have hw : Has w p :=
    select_box (hq.sweep (ns i) f (fun j hj =>
      ⟨by
        change (((q.get j).hi - up d 25 : ℤ):ℝ) ≤ p j
        rw [Int.cast_sub]
        exact sub_le_comm.mp ((summand upper hj).trans a)
      ,upper j⟩)) hq
  select_box (hw.sweep (ns (flip i))
    (fun j => ⟨(q.get j).lo,(q.get j).lo + up d 5⟩)
    (fun j hj => ⟨lower j,by
      change p j ≤ (((q.get j).lo + up d 5 : ℤ):ℝ)
      rw [Int.cast_add]
      exact sub_le_iff_le_add'.mp ((summand lower hj).trans b)⟩)) hw

def Returns (p : Vector20) (r : Option Box) : Prop :=
  ∃ w, r = some w ∧ Has w p

def uBound (q : Box) (i : Ix) : ℤ :=
  25*sumEnds q i Span.hi - 5*sumEnds q (flip i) Span.lo + (q.get (flip i)).hi

def vBound (q : Box) (i : Ix) : ℤ :=
  min (5*sumEnds q i Span.hi) (2*sumEnds q (flip i) Span.hi)

theorem cast_u (q : Box) (i : Ix) :
    (uBound q i:ℝ) = 25*nearSum (ends q Span.hi) i -
      5*nearSum (ends q Span.lo) (flip i) + ends q Span.hi (flip i) := by
  simp only [uBound,Int.cast_add,Int.cast_sub,Int.cast_mul,Int.cast_ofNat,sum_eq,ends]

theorem cast_v (q : Box) (i : Ix) :
    (vBound q i:ℝ) = min (5*nearSum (ends q Span.hi) i)
      (2*nearSum (ends q Span.hi) (flip i)) := by
  simp only [vBound,Int.cast_min,Int.cast_mul,Int.cast_ofNat,sum_eq]

def shortened (q : Box) (i : Ix) : Span :=
  ⟨(q.get i).lo, max (up (max 0 (uBound q i)) 125) (up (vBound q i) 50)⟩

theorem short_sound (hq : Has q p) (hf : Filters p) (i : Ix) :
    (shortened q i).Holds (p i) :=
  have lower : ∀ j, ends q Span.lo j ≤ p j := fun j => (hq j).1
  have upper : ∀ j, p j ≤ ends q Span.hi j := fun j => (hq j).2
  have hu : p i ≤ max ((uBound q i:ℝ)/125) ((vBound q i:ℝ)/50) := by
    rw [cast_u, cast_v]
    exact upper_cut (hf i) (monotone_sum upper i) (monotone_sum lower (flip i))
      (monotone_sum upper (flip i)) (upper (flip i))
  have ha : (uBound q i:ℝ)/125 ≤ (up (max 0 (uBound q i)) 125:ℝ) :=
    (div_le_div_of_nonneg_right (Int.cast_le.mpr (le_max_right 0 (uBound q i)))
      (by norm_num : (0:ℝ) ≤ 125)).trans (by
        simpa only [Int.cast_ofNat] using le_up (max 0 (uBound q i)) 125 (by decide))
  have hb : (vBound q i:ℝ)/50 ≤ (up (vBound q i) 50:ℝ) := by
    simpa only [Int.cast_ofNat] using le_up (vBound q i) 50 (by decide)
  ⟨lower i,by simpa only [shortened,Int.cast_max] using hu.trans (max_le_max ha hb)⟩


def gap (q : Box) (i : Ix) : ℤ := uBound q i - 125*(q.get i).lo

theorem slack_sound (hq : Has q p) (hf : Filters p) (i : Ix)
    (h : vBound q i < 50*(q.get i).lo) :
    0 ≤ gap q i ∧ Has (adjust q i (gap q i)) p :=
  have lower : ∀ j, ends q Span.lo j ≤ p j := fun j => (hq j).1
  have upper : ∀ j, p j ≤ ends q Span.hi j := fun j => (hq j).2
  have exclude : min (5 * nearSum (ends q Span.hi) i) (2 * nearSum (ends q Span.hi) (flip i)) <
      50 * ends q Span.lo i := by
    rw [← cast_v]
    simpa only [Int.cast_mul,Int.cast_ofNat,ends] using (Int.cast_lt (R := ℝ) |>.mpr h)
  have hg : (gap q i:ℝ) = 25*nearSum (ends q Span.hi) i - 5*nearSum (ends q Span.lo) (flip i) +
      ends q Span.hi (flip i) - 125*ends q Span.lo i := by
    simp only [gap,Int.cast_sub,Int.cast_mul,Int.cast_ofNat,cast_u,ends]
  have hsl := slack_cut (hf i) (lower i) (monotone_sum upper i)
    (monotone_sum lower (flip i)) (monotone_sum upper (flip i)) (upper (flip i)) exclude
  have hc : 0 ≤ (gap q i:ℝ) := hsl.1.trans hg.ge
  have ha : nearSum (ends q Span.hi) i - nearSum p i ≤ (gap q i:ℝ)/25 := by
    rw [hg]
    exact hsl.2.1
  have hb : nearSum p (flip i) - nearSum (ends q Span.lo) (flip i) ≤ (gap q i:ℝ)/5 := by
    rw [hg]
    exact hsl.2.2
  ⟨Int.cast_nonneg.mp hc, adjust_sound hq i (gap q i)
    (ha.trans (by simpa only [Int.cast_ofNat] using le_up (gap q i) 25 (by decide)))
    (hb.trans (by simpa only [Int.cast_ofNat] using le_up (gap q i) 5 (by decide)))⟩

theorem cut_sound (hq : Has q p) (hf : Filters p) (i : Ix) : Returns p (cut q i) :=
  have hx := short_sound hq hf i
  have form : cut q i =
      if vBound q i < 50*(q.get i).lo then
        if gap q i < 0 then none else some (clip (adjust q i (gap q i)) i (shortened q i))
      else some (clip q i (shortened q i)) := rfl
  if h : vBound q i < 50*(q.get i).lo then
    have d := slack_sound hq hf i h
    ⟨_, (form.trans (if_pos h)).trans (if_neg (not_lt_of_ge d.1)),d.2.clip i hx⟩
  else
    ⟨_, form.trans (if_neg h),hq.clip i hx⟩

theorem cuts_sound (hf : Filters p) (hq : Has q p) (js : List Ix) :
    Returns p (cuts q js) := by
  induction js generalizing q with
  | nil => exact ⟨q,rfl,hq⟩
  | cons i js ih =>
    obtain ⟨w, hw, hx⟩ := cut_sound hq hf i
    rw [cuts,hw]
    exact ih hx

end GTZ.Grid
