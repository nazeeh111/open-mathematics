import Prophet58.BulkTest
import Mathlib.Tactic.Ring

/-! Linear work for a sorted certificate. The proof gives the original
list predicates, without relying on the generator's ordering. -/
namespace Prophet58.Bulk

def scan : ℕ → ℕ → ℕ → ℕ → List Weight → Bool
  | i, r, v, _, [] =>
    decide (i = width ∧ 5*r < 2*scale*width^2 ∧ v ≤ scale*width)
  | i, r, v, b, w::ws =>
    let c := b+w.mass
    let u := r+2*v+c
    decide (w.index=i ∧ 5*scale^2*width^2+40*u*c ≤ 16*scale*width^2*c) &&
      scan (i+1) u (v+c) c ws

def slope (i : ℕ) : List Weight → ℕ
  | [] => 0
  | w::l => w.mass*(i-w.index)+slope i l

def total : List Weight → ℕ
  | [] => 0
  | w::l => w.mass+total l

variable {i j r v b : ℕ} {l : List Weight}

theorem slope_width (l : List Weight) : slope width l = speed l := by
  induction l with
  | nil => rfl
  | cons w l ih => rw [slope,speed,ih]

theorem right_support (h : scan i r v b l = true) : ∀ w ∈ l, i ≤ w.index := by
  induction l generalizing i r v b with
  | nil => simp
  | cons w ws ih =>
    simp only [scan,Bool.and_eq_true,decide_eq_true_eq] at h
    intro z hz
    rcases List.mem_cons.mp hz with rfl|e
    · exact h.1.1.ge
    exact (Nat.le_succ i).trans (ih h.2 z e)

theorem in_prefix (h : ∀ w ∈ l, w.index < i) (e : i ≤ j) :
    raw (j+1) l = raw j l+2*slope j l+total l ∧
    slope (j+1) l = slope j l+total l ∧ active j l = total l := by
  induction l with
  | nil => simp [slope,raw,active,total]
  | cons w ws ih =>
    have a := (h w List.mem_cons_self).le.trans e
    obtain ⟨u,s,t⟩ := ih (fun _ hz => h _ (List.mem_cons_of_mem _ hz))
    rw [raw,raw,slope,slope,active,total,u,s,t,if_pos a,
      show j+1-w.index = j-w.index+1 by omega]
    exact ⟨by ring,by ring,rfl⟩

theorem add_weight (w : Weight) (h : ∀ z ∈ l, z.index < i) (e : w.index = i) :
    raw (i+1) (l++[w]) = raw i l+2*slope i l+(total l+w.mass) ∧
    slope (i+1) (l++[w]) = slope i l+(total l+w.mass) ∧
    total (l++[w]) = total l+w.mass := by
  have a (s : List Weight) :
      raw (i+1) (s++[w]) = raw (i+1) s+w.mass ∧
      slope (i+1) (s++[w]) = slope (i+1) s+w.mass ∧
      total (s++[w]) = total s+w.mass := by
    induction s with
    | nil => simp [raw,slope,total,e]
    | cons z s ih =>
      simp only [List.cons_append,raw,slope,total,ih.1,ih.2.1,ih.2.2,add_assoc,and_self]
  obtain ⟨u,s,t⟩ := a l
  obtain ⟨r,v,_⟩ := in_prefix h (le_refl i)
  rw [u,s,t,r,v]
  simp [add_assoc]

theorem current (w : Weight) {ws : List Weight} (h : ∀ z ∈ l, z.index < i)
    (e : w.index = i) (u : ∀ z ∈ ws, i+1 ≤ z.index) :
    raw (i+1) (l++w::ws) = raw i l+2*slope i l+(total l+w.mass) ∧
    active i (l++w::ws) = total l+w.mass := by
  have z : raw (i+1) ws = 0 ∧ active i ws = 0 := by
    induction ws with
    | nil => exact ⟨rfl,rfl⟩
    | cons y ys ih =>
      have a := u y List.mem_cons_self
      obtain ⟨r,b⟩ := ih (fun _ hy => u _ (List.mem_cons_of_mem _ hy))
      simp [raw,active,if_neg (show ¬y.index ≤ i by omega),Nat.sub_eq_zero_of_le a,r,b]
  have a (s : List Weight) :
      raw (i+1) (s++w::ws) = raw (i+1) s+w.mass ∧
      active i (s++w::ws) = active i s+w.mass := by
    induction s with
    | nil => simp [raw,active,e,z.1,z.2]
    | cons t s ih =>
      simp only [List.cons_append,raw,active,ih.1,ih.2,add_assoc,and_self]
  obtain ⟨r,_,t⟩ := in_prefix h (le_refl i)
  rw [(a l).1,(a l).2,r,t]
  simp [add_assoc]

theorem checked_suffix (ws : List Weight) (h : ∀ z ∈ l, z.index < i)
    (t : scan i (raw i l) (slope i l) (total l) ws = true) :
    (5*raw width (l++ws) < 2*scale*width^2 ∧ speed (l++ws) ≤ scale*width) ∧
    (∀ j, i ≤ j → j < width → curvature (l++ws) j = true) := by
  induction ws generalizing l i with
  | nil =>
    rw [scan,decide_eq_true_eq] at t
    obtain ⟨rfl,e,u⟩ := t
    rw [slope_width] at u
    rw [List.append_nil]
    exact ⟨⟨e,u⟩,fun _ a b => (not_lt.mpr a b).elim⟩
  | cons w ws ih =>
    simp only [scan,Bool.and_eq_true,decide_eq_true_eq] at t
    obtain ⟨e,ht⟩ := t.1
    have a : ∀ z ∈ l++[w], z.index < i+1 := by
      intro z hz
      rcases List.mem_append.mp hz with u|u
      · exact (h z u).trans (Nat.lt_succ_self i)
      rw [List.mem_singleton.mp u,e]
      omega
    obtain ⟨r,v,b⟩ := add_weight w h e
    have k : scan (i+1) (raw (i+1) (l++[w])) (slope (i+1) (l++[w]))
        (total (l++[w])) ws = true := by rw [r,v,b];exact t.2
    obtain ⟨u,z⟩ := ih a k
    rw [List.append_assoc,List.singleton_append] at u z
    refine ⟨u,?_⟩
    intro j hj hu
    rcases hj.eq_or_lt with rfl|g
    · obtain ⟨r',v'⟩ := current w h e (right_support t.2)
      rw [curvature,decide_eq_true_eq,r',v']
      exact ht
    exact z j g hu

theorem scanned (l : List Weight) (h : scan 0 0 0 0 l = true) : check l = true := by
  have u := checked_suffix (i := 0) (l := []) l (by simp) h
  rw [List.nil_append] at u
  rw [check,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true]
  exact ⟨u.1,fun i hi => u.2 i (Nat.zero_le _) (List.mem_range.mp hi)⟩

end Prophet58.Bulk
