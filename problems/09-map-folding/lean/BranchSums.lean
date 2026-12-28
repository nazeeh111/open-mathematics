import TransitForest

namespace Morgan.Bank.Road
open Sweep

variable {r : Road} {i j k m n : Nat}

theorem total_same {f g : Nat → Int} (h : ∀ i, i<n → f i=g i) : total f n=total g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [total_step,total_step,ih (fun i l => h i (by omega)),h _ (by omega)]

theorem total_nil {f : Nat → Int} (h : ∀ i, i<n → f i=0) : total f n=0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [total_step,ih (fun i l => h i (by omega)),h _ (by omega),Int.add_zero]

theorem total_one {f : Nat → Int} (b : k<n) (h : ∀ i, i<n → i≠k → f i=0) :
    total f n=f k := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [total_step]
    by_cases l : k=n
    · rw [total_nil (fun i u => h i (by omega) (by omega)),Int.zero_add,l]
    rw [ih (by omega) (fun i u => h i (by omega)),h _ (by omega) (Ne.symm l),Int.add_zero]

theorem total_plus (f g : Nat → Int) (n : Nat) :
    total (fun i => f i+g i) n=total f n + total g n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [total_step,ih]; omega

theorem total_scale (f : Nat → Int) (c : Int) (n : Nat) :
    total (fun i => c*f i) n=c*total f n := by
  induction n with
  | zero => simp [total]
  | succ n ih => rw [total_step,ih,total_step,Int.mul_add]

theorem total_switch (f : Nat → Nat → Int) (m n : Nat) :
    total (fun i => total (f i) n) m =
      total (fun j => total (fun i => f i j) m) n := by
  induction m with
  | zero => exact (total_nil (fun _ _ => rfl)).symm
  | succ m ih =>
    rw [total_step,ih]
    simp only [total_step]
    exact (total_plus (fun j => total (fun i => f i j) m) (f m) n).symm

def subtree (r : Road) (k j : Nat) := if k=j then r.weight k else r.signal k j

theorem subtree_on (w : r.touch k j) : r.subtree k j=r.weight j := by
  rcases w with rfl|d
  · simp [subtree]
  simp [subtree,d.diff,signal_on d]

theorem subtree_off (w : ¬r.touch k j) : r.subtree k j=0 := by
  simp [subtree,show k≠j from fun h => w (.inl h),signal_off
    (show ¬r.transit k j from fun h => w (.inr h))]

theorem Active.subtree_total (a : r.Active) (l : k<r.len) (t : r.straight k) :
    total (r.subtree k) r.len=(if r.dir k then 0 else r.weight k) := by
  let f : Nat → Int := fun i => if k=i then r.weight k else 0
  have q : total f r.len=r.weight k := by
    rw [total_one l (fun i _ e => if_neg (Ne.symm e))]
    exact if_pos rfl
  rw [total_same (g:=fun j => f j + r.signal k j) (by
    intro j _
    by_cases h : k=j
    · subst j
      simp [f,subtree,signal_off (no_self _ _)]
    simp [f,h,subtree]),total_plus,q,(a _ l t).2]
  split <;> omega

theorem Good.collect (g : r.Good) (l : i<r.len) (s : r.straight i)
    (f c : Nat → Int) (h : ∀ k, k<r.len → ¬r.Direct i k → c k=0)
    (u : ∀ j, j<r.len → ¬r.transit i j → f j=0)
    (w : ∀ k j, k<r.len → j<r.len → r.Direct i k → r.touch k j →
      f j=c k * r.weight j) (a : r.Active) :
    total f r.len=total (fun k => c k * (if r.dir k then 0 else r.weight k)) r.len := by
  let v : Nat → Nat → Int := fun k j => c k * r.subtree k j
  have z : total f r.len=total (fun j => total (fun k => v k j) r.len) r.len := by
    apply total_same
    intro j m
    by_cases d : r.transit i j
    · obtain ⟨k,b,e,t⟩ := g.first_branch m d
      rw [total_one b (by
        intro y p n
        by_cases q : r.Direct i y
        · have r1 : ¬r.touch y j :=
            fun f1 => n (g.branch_unique l s m p b q e f1 t)
          simp [v,subtree_off r1]
        simp [v,h y p q]),w k j b m e t]
      simp [v,subtree_on t]
    rw [u j m d]
    symm
    apply total_nil
    intro k b
    by_cases q : r.Direct i k
    · have r1 : ¬r.touch k j := by
        rintro (rfl|t)
        · exact d q.1
        exact d (q.1.trans t)
      simp [v,subtree_off r1]
    simp [v,h k b q]
  rw [z,← total_switch v]
  apply total_same
  intro k b
  change total (fun j => c k * r.subtree k j) r.len=_
  rw [total_scale]
  by_cases q : r.Direct i k
  · rw [a.subtree_total b (g.child l b s q.1.2)]
  simp [h k b q]

end Morgan.Bank.Road
