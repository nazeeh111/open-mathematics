import TraceWords

/-! The lower word at any cyclic cut. A free return implies the
original numerical test including when one crosses the end of the map. -/
namespace Morgan.Trace

open Morgan.Bank Morgan.Bank.Road

variable {r : Road} {i j k n x y p : Nat} {v w u l t : List Nat}


def Free (r : Road) (v w : List Nat) :=
  Closed (v.map (bottom r (v++w))) ∨ Closed (w.map (bottom r (v++w)))

theorem Free.symm (h : Free r v w) : Free r w v := by
  have b (k) (e : k∈w++v) : k∈v++w := List.mem_append.mpr (List.mem_append.mp e).symm
  exact (Or.symm h).imp (fun t => t.step_keep b) (fun t => t.step_keep b)

theorem distinct (d : r.Tour x v) : v.Nodup := by
  apply d.order.imp
  intro i j f
  unfold afterCut at f
  omega

theorem unit_sum (r : Road) (l : List Nat) (h : v.Nodup)
    (m : k∈l) : coord (v.map (bottom r l)) k =
      (v.map (fun i => r.increment i k)).sum - if k∈v then 1 else 0 := by
  induction v with
  | nil => simp
  | cons i v ih =>
    obtain ⟨t,e⟩ := List.nodup_cons.mp h
    rw [List.map_cons,coord_cons,ih e,List.map_cons,List.sum_cons]
    by_cases f : i=k
    · subst i
      simp [bottom,keep,m,t]
      omega
    simp [bottom,keep,m,f,Ne.symm f]
    omega

theorem bottom_move (p : r.Follows (retained l) x v y) (m : k∈l)
    (a : v.Nodup) : coord (v.map (bottom r l)) k =
      r.wind y k - r.wind x k - if k∈v then 1 else 0 := by
  rw [unit_sum _ _ a m,p.telescope m]

open Classical in
theorem Free.level (f : Free r v (y::w)) (d : r.Tour x (v++y::w))
    (m : k∈v++y::w) :
    r.wind y k - r.wind x k =
      (if k∈v then 1 else 0) -
      (if Closed (v.map (bottom r (v++y::w))) then 0 else (1:Int)) := by
  classical
  obtain ⟨z,a,b⟩ := d.path.split
  have n := List.pairwise_append.mp (distinct d)
  by_cases h : Closed (v.map (bottom r (v++y::w)))
  · rw [if_pos h]
    have z1 := bottom_move (a.right b.1) m n.1
    rw [h.balanced] at z1
    omega
  · rw [if_neg h]
    have t := (show r.Follows (retained (v++y::w)) y (y::w) x from b.left b.1.symm)
    have z1 := bottom_move t m n.2.1
    rw [(f.resolve_left h).balanced] at z1
    have e : ¬(k∈v ∧ k∈y::w) := fun ⟨p,q⟩ => n.2.2 _ p _ q rfl
    rw [List.mem_append] at m
    by_cases a : k∈v
    · have b : k∉y::w := fun t => e ⟨a,t⟩
      rw [if_pos a]
      rw [if_neg b] at z1
      omega
    rw [if_neg a]
    rw [if_pos (m.resolve_left a)] at z1
    omega

theorem position (d : r.Tour x (v++y::w)) (m : k∈v++y::w) :
    (if k∈v then (1:Int) else 0) - (if k<y then 1 else 0) =
      (if y<x then 1 else 0) - (if k<x then 1 else 0) := by
  obtain ⟨_,g,u⟩ := List.pairwise_append.mp d.order
  split
  · next e =>
    have h := u _ e y (by simp)
    unfold afterCut at h
    split <;> split <;> split <;> omega
  next e =>
    rcases List.mem_cons.mp ((List.mem_append.mp m).resolve_left e) with rfl|t
    · simp
    have h := (List.pairwise_cons.mp g).1 _ t
    unfold afterCut at h
    split <;> split <;> split <;> omega

theorem Free.flat (f : Free r v (y::w)) (d : r.Tour x (v++y::w)) :
    r.FlatLower (v++y::w) y := by
  classical
  intro i m j e
  have u := d.start i m j e
  have a := f.level d m
  have b := f.level d e
  have l := position d m
  have t := position d e
  unfold lowerAt at u ⊢
  omega

#print axioms Free.flat

end Morgan.Trace
