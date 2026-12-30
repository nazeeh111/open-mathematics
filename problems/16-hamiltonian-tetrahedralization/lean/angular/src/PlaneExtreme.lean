import PlaneSide
import Mathlib.Data.Finset.Prod

/-!
# Exposed points of an arbitrary finite planar set

No convex hull theorem is required. A linear functional separating a
finite set breaks ties on a supporting line. A small tilt exposes the
chosen point. Two opposite directions and their common chord then give
three exposed points on every noncollinear set.
-/

noncomputable section
open scoped Classical

namespace PlaneCharge

def Peak (S : Finset Point) (x : Point) :=
  ∃ L : Point, ∀ y ∈ S, y ≠ x → score L y < score L x

def Nonflat (S : Finset Point) :=
  ∃ x ∈ S, ∃ y ∈ S, ∃ z ∈ S, area x y z ≠ 0

variable {S : Finset Point} {x y z p q : Point}

theorem peaks_different (ne : S.Nonempty) :
    ∃ G : Point, ∀ u ∈ S, ∀ v ∈ S, score G u = score G v → u = v := by
  let slope (w : Point × Point) := (w.1.1 - w.2.1) / (w.2.2 - w.1.2)
  have pair : (S.product S).Nonempty := by
    obtain ⟨u,hu⟩ := ne
    exact ⟨(u,u), Finset.mem_product.mpr ⟨hu,hu⟩⟩
  obtain ⟨w,_,bound⟩ := (S.product S).exists_max_image slope pair
  let t := slope w + 1
  refine ⟨(1,t),?_⟩
  intro u hu v hv eq
  change 1*u.1 + t*u.2 = 1*v.1 + t*v.2 at eq
  by_cases h : v.2 = u.2
  · rw [h] at eq
    exact Prod.ext (by linarith only [eq]) h.symm
  have le := bound (u,v) (Finset.mem_product.mpr ⟨hu,hv⟩)
  have hit : slope (u,v) = t := by
    change (u.1-v.1)/(v.2-u.2) = t
    apply (div_eq_iff (sub_ne_zero.mpr h)).mpr
    linear_combination eq
  rw [hit] at le
  exact (not_le_of_gt (lt_add_one (slope w)) le).elim

theorem supporting_peak (ne : S.Nonempty) (F : Point) :
    ∃ p ∈ S, Peak S p ∧ ∀ x ∈ S, score F x ≤ score F p := by
  obtain ⟨G,inj⟩ := peaks_different ne
  obtain ⟨a,ha,maxF⟩ := S.exists_max_image (score F) ne
  let T := S.filter (fun y => score F y = score F a)
  have neT : T.Nonempty := ⟨a,Finset.mem_filter.mpr ⟨ha,rfl⟩⟩
  obtain ⟨p,hp,maxG⟩ := T.exists_max_image (score G) neT
  obtain ⟨mem,same⟩ := Finset.mem_filter.mp hp
  let f := fun y => (score G y-score G p)/(score F p-score F y)
  obtain ⟨w,_,bound⟩ := S.exists_max_image f ne
  let R := f w + 1
  let L : Point := (R*F.1+G.1,R*F.2+G.2)
  have mix (y : Point) : score L y = R*score F y + score G y := by
    unfold L score
    ring
  refine ⟨p,mem,⟨L,?_⟩,fun y hy => (maxF y hy).trans_eq same.symm⟩
  intro y hy yp
  rw [mix,mix]
  rcases (maxF y hy).eq_or_lt with top | below
  · have le := maxG y (Finset.mem_filter.mpr ⟨hy,top⟩)
    have lt : score G y < score G p := lt_of_le_of_ne le (fun e => yp (inj _ hy _ mem e))
    rw [top,same]
    linarith only [lt]
  · have den : 0 < score F p-score F y := sub_pos.mpr (below.trans_eq same.symm)
    have lt : f y < R := lt_of_le_of_lt (bound _ hy) (lt_add_one (f w))
    have raw := (div_lt_iff₀ den).mp lt
    linarith only [raw]

theorem line_flat (pq : p ≠ q)
    (a : area p q x = 0) (b : area p q y = 0) (c : area p q z = 0) :
    area x y z = 0 := by
  by_cases first : q.1 = p.1
  · have second : q.2 ≠ p.2 := fun eq => pq (Prod.ext first.symm eq.symm)
    apply (mul_eq_zero.mp (show (q.2-p.2)*area x y z = 0 from ?_)).resolve_left
      (sub_ne_zero.mpr second)
    unfold area at a b c ⊢
    linear_combination (y.2-x.2)*c - (z.2-x.2)*b + (z.2-y.2)*a
  · apply (mul_eq_zero.mp (show (q.1-p.1)*area x y z = 0 from ?_)).resolve_left
      (sub_ne_zero.mpr first)
    unfold area at a b c ⊢
    linear_combination (y.1-x.1)*c - (z.1-x.1)*b + (z.1-y.1)*a

theorem Nonflat.three (h : Nonflat S) :
    ∃ p ∈ S, ∃ q ∈ S, ∃ r ∈ S, p ≠ q ∧ p ≠ r ∧ q ≠ r ∧ Peak S p ∧ Peak S q ∧ Peak S r := by
  obtain ⟨x,hx,y,hy,z,hz,nonzero⟩ := h
  have ne : S.Nonempty := ⟨x,hx⟩
  obtain ⟨G,inj⟩ := peaks_different ne
  obtain ⟨p,hp,top,maxG⟩ := supporting_peak ne G
  obtain ⟨q,hq,bot,minG⟩ := supporting_peak ne (-G)
  have pq : p ≠ q := by
    intro e
    subst q
    have all (u : Point) (hu : u ∈ S) : score G u = score G p := by
      have neg (a : Point) : score (-G) a = -score G a := by
        change (-G.1)*a.1 + (-G.2)*a.2 = -(G.1*a.1+G.2*a.2)
        ring
      have low := minG _ hu
      rw [neg,neg] at low
      exact le_antisymm (maxG _ hu) (neg_le_neg_iff.mp low)
    have xy := inj _ hx _ hy ((all _ hx).trans (all _ hy).symm)
    rw [xy,area_center] at nonzero
    exact nonzero rfl
  have off : ∃ t ∈ S, area p q t ≠ 0 := by
    by_contra! all
    exact nonzero (line_flat pq (all x hx) (all y hy) (all z hz))
  obtain ⟨t,ht,offLine⟩ := off
  let H : Point := (p.2-q.2,q.1-p.1)
  have chord (v) : score H v-score H p = area p q v := by
    unfold score H area
    ring
  have sep : ∃ L : Point, score L p = score L q ∧ score L p < score L t := by
    have same := chord q
    rw [area_self] at same
    rcases lt_or_gt_of_ne offLine with neg | pos
    · refine ⟨-H,?_⟩
      have opposite (v) : score (-H) v = -score H v := by
        change (-H.1)*v.1+(-H.2)*v.2 = -(H.1*v.1+H.2*v.2)
        ring
      rw [opposite,opposite,opposite]
      constructor <;> linarith only [neg,chord t,same]
    · exact ⟨H,by constructor <;> linarith only [pos,chord t,same]⟩
  obtain ⟨L,equal,bigger⟩ := sep
  obtain ⟨r,hr,win,best⟩ := supporting_peak ne L
  have pr := lt_of_lt_of_le bigger (best t ht)
  have qr : score L q < score L r := equal ▸ pr
  exact ⟨p,hp,q,hq,r,hr,pq,fun eq => pr.ne (congrArg (score L) eq),
    fun eq => qr.ne (congrArg (score L) eq),top,bot,win⟩

#print axioms supporting_peak
#print axioms Nonflat.three
end PlaneCharge
