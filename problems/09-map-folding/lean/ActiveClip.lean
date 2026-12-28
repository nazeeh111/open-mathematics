import ClippedAngles

/-! The end corrections are constant on both cut marks, so a
one-step replacement that preserves the turn preserves activity. -/
namespace Morgan.Bank.Road
open Sweep

variable {r : Road} {i j k : Nat}

theorem index_reverse (l : i < j) (h : j<r.len) (p : k≤(r.clipped i (j+1)).len) :
    takeIndex i (j+1) ((r.clipped i (j+1)).len-k) =
    r.len - takeIndex (r.bar j) (r.bar i+1) k := by
  simp only [takeIndex,bar,clipped] at p ⊢
  split <;> split <;> omega

theorem Clip.active_grade (e : r.Clip i (j+1)) (w : (r.clipped i (j+1)).grade = r.grade)
    (x : r.straight i) (y : r.straight j) (g : r.Good) (a : r.Active) :
    (r.clipped i (j+1)).Active := by
  have t := e.dist
  have h := e.last
  have m : j<r.len := h
  have l : i<j := by omega
  have d : i<r.len := by omega
  obtain ⟨u,v⟩ := g.start_test.mp a
  rw [(e.good g).start_test,w]
  refine ⟨u.clip l m x y,?_⟩
  have f : r.bar j < r.bar i := by unfold bar; omega
  have z := v.clip f (bar_bound d) (straight_back m y) (straight_back d x)
  apply z.relabel
  · simp only [len_rev,clipped,bar]; omega
  · intro k b
    exact congrArg r.wall (index_reverse l m b)
  intro k b
  exact congrArg r.dir (index_reverse l m b)

theorem Clip.active (e : r.Clip i (j+1)) (w : r.replaces i (j+1))
    (x : r.straight i) (y : r.straight j) (g : r.Good) (a : r.Active) :
    (r.clipped i (j+1)).Active :=
  e.active_grade (e.grade_eq w) x y g a

def ActiveBefore (n : Nat) := ∀ r : Road, r.len<n → r.Good → r.Active → r.Paper

theorem ActiveBefore.shorter {n : Nat} (s : ActiveBefore n) : Shorter n :=
  fun r l g v _ h => s r l g (g.active v h)

theorem Clip.used (e : r.Clip i (j+1)) (w : r.replaces i (j+1))
    (x : r.straight i) (y : r.straight j) (g : r.Good) (a : r.Active)
    (s : ActiveBefore r.len) : r.Paper := by
  obtain ⟨u,l,h⟩ := s _ e.smaller.2 (e.good g) (e.active w x y g a)
  exact ⟨u,l,h.trans (e.matches w)⟩

theorem no_contribution (d : ∀ k, k < i → ¬r.transit j k) :
    total (r.signal j) i=0 := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [total_step,ih (fun k l => d k (by omega)),signal_off (d i (by omega)),Int.add_zero]

theorem Only.rise (d : r.Only i j) (g : r.Good) (a : r.Active) :
    (i<j → r.level i+1=r.level j) ∧ (j<i → r.level j+1=r.level i) := by
  obtain ⟨b,t,_⟩ := d.direction g a
  have l := d.left
  have m := d.right
  have z := (a.no_descendants m (g.child l m d.pulse d.goes.2) (fun _ => d.bare)).2
  have q := (a i l d.pulse).1
  rw [base,b,if_pos rfl] at q
  constructor
  · intro f
    have v : total (r.signal i) i=0 := no_contribution (by
      intro k h w; have := d.only k (by omega) w; omega)
    rw [v,Int.mul_zero] at q
    omega
  intro f
  have all : ∀ u, i≤u → u≤r.len → total (r.signal i) u = total (r.signal i) i := by
    intro u
    induction u with
    | zero => intros; omega
    | succ u ih =>
      intro x y
      by_cases h : u+1=i
      · rw [h]
      have n : ¬r.transit i u := fun w => by have := d.only u y w; omega
      rw [total_step,signal_off n,Int.add_zero,ih (by omega) (by omega)]
  have r1 := (weight_balance r i).mpr (a i l d.pulse).2
  rw [all _ (by omega) (Nat.le_refl _),base,b,if_pos rfl] at r1
  omega

theorem height_bridge (l : i+1 < j) (x : r.straight i) :
    r.level j = r.level i + turn (r.letters (i+1) (j-(i+1))) := by
  have e := r.level_step i
  rw [mark_zero ((is_pulse r i).mpr x),Int.add_zero] at e
  have q := r.rest_level (i+1) (j-(i+1))
  rw [Nat.add_sub_of_le (Nat.le_of_lt l),rest_letters,Nat.add_zero,e] at q
  exact q

theorem Twin.used (d : r.Twin i j) (l : i<j) (g : r.Good) (a : r.Active)
    (s : ActiveBefore r.len) : r.Paper := by
  have w := d.nesting g a l
  have m : r.level i+1=r.level j :=
    d.elim (fun b => (b.rise g a).1 l) (fun b => (b.rise g a).2 l)
  have e := height_bridge w.loop.dist w.pulse
  have y := (is_pulse r j).mp (w.equal ▸ (is_pulse r i).mpr w.pulse)
  exact w.clip.used (w.contract g (by omega) s.shorter) w.pulse y g a s

#print axioms Twin.used
end Morgan.Bank.Road
