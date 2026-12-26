import StackFront

namespace Morgan.Stack
open Sweep

def whole (d : Int) (l : Pairing) := l.map (fun x => Event.change d x.1 x.2)

variable {U : Live} {w : Ranks} {P : Pages} {a i j k b : Nat} {p : Nat × Nat}
  {l : Pairing} {s d : Int} {y : Nat → Nat}

theorem given (l : Pairing) (d : Int) (j : Nat) :
    born (whole d l) j ↔ ∃ x, (x,j) ∈ l := by
  constructor
  · rintro ⟨e,m,t⟩
    obtain ⟨⟨a,b⟩,mem,rfl⟩ := List.mem_map.mp m
    change j = b at t
    subst b
    exact ⟨a,mem⟩
  · rintro ⟨x,hx⟩
    exact ⟨_,List.mem_map.mpr ⟨(x,j),hx,rfl⟩,rfl⟩

theorem upper_mem (i : Nat) (t : List Nat) {k} (h : k ∈ i::t) :
    ∃ z ∈ rayPorts i 0 t, z.up = k := by
  induction t generalizing i with
  | nil =>
    have e := List.mem_singleton.mp h
    exact ⟨gap i 0 0,List.mem_cons_self,e.symm⟩
  | cons b l ih =>
    rcases List.mem_cons.mp h with rfl|m
    · exact ⟨_,List.mem_cons_self,rfl⟩
    obtain ⟨z,v,w⟩ := ih b m
    exact ⟨_,List.mem_cons_of_mem _ v,w⟩

theorem ordered_list (l : List Nat) (pos : ∀ x ∈ l, x ≠ 0)
    (r : Rising y (rayPorts a s l)) :
    l.Pairwise (fun x z => y x < y z) := by
  induction l generalizing a s with
  | nil => exact List.Pairwise.nil
  | cons x l ih =>
    have lp (z) (hz : z ∈ l) := pos z (List.mem_cons_of_mem _ hz)
    have next : Rising y (rayPorts x 0 l) := fun _ m => r _ (List.mem_cons_of_mem _ m)
    refine List.pairwise_cons.mpr ⟨?_,ih lp next⟩
    intro u m
    cases l with
    | nil => contradiction
    | cons b l =>
      obtain ⟨z,mem,e⟩ := upper_mem b l m
      have nx := pos _ List.mem_cons_self
      have nb := lp b List.mem_cons_self
      have lim : y x < y b := next (gap x b 0) List.mem_cons_self nx nb
      have ps := ray_path b 0 (l := l) (fun _ n => lp _ (List.mem_cons_of_mem _ n))
      have down : Rising y (rayPorts b 0 l) := fun _ k => next _ (List.mem_cons_of_mem _ k)
      rcases ps.higher down mem with eq|⟨_,lt⟩
      · rw [← e,← eq]; exact lim
      rw [← e]
      exact Nat.lt_trans lim (lt nb)

def Strong (y : Nat → Nat) (l : Pairing) :=
  (l.map Prod.fst).Pairwise (fun i j => y i < y j) ∧
  (l.map Prod.snd).Pairwise (fun i j => y i < y j)

theorem Strong.iff (r : Strong y l) {u v} (hu : u ∈ l) (hv : v ∈ l) :
    u.1 = v.1 ↔ u.2 = v.2 := by
  induction l with
  | nil => contradiction
  | cons a l ih =>
    obtain ⟨left,right⟩ := r
    rw [List.map_cons,List.pairwise_cons] at left right
    have t (b) (hb : b ∈ l) : a.1 ≠ b.1 ∧ a.2 ≠ b.2 := by
      have x := left.1 _ (List.mem_map.mpr ⟨b,hb,rfl⟩)
      have z := right.1 _ (List.mem_map.mpr ⟨b,hb,rfl⟩)
      constructor <;> intro h
      · rw [h] at x; omega
      rw [h] at z; omega
    rcases List.mem_cons.mp hu with rfl|m <;> rcases List.mem_cons.mp hv with rfl|n
    · simp
    · have := t _ n; omega
    · have := t _ m; omega
    exact ih ⟨left.2,right.2⟩ m n

theorem origins (h : Strong y l) :
    ∃ prev : Nat → Nat, ∀ x z, (x,z) ∈ l → prev z = x := by
  classical
  have aux (z) : ∃ i, ∀ x, (x,z) ∈ l → i = x := by
    by_cases exist : ∃ x, (x,z) ∈ l
    · obtain ⟨x,m⟩ := exist
      exact ⟨x,fun t n => (h.iff m n).mpr rfl⟩
    exact ⟨0,fun t n => False.elim (exist ⟨t,n⟩)⟩
  exact ⟨fun z => Classical.choose (aux z),fun x z m => Classical.choose_spec (aux z) x m⟩

structure Aligned (U : Live) (w : Ranks) (P : Pages) (i j : Nat) : Prop where
  live : U j
  low : (w i).lo ≤ (w j).lo
  high : (w j).hi ≤ (w i).hi
  same : (w j).page = (w i).page
  view : (w j).clear P
  link : Room P (w i).page (w j).lo (w i).lo

theorem aligned (t : List Nat) (ni : i ≠ 0) (pos : ∀ k ∈ t, k ≠ 0)
    (r : View U w P (rayPorts i 0 t)) (m : j ∈ i::t) : Aligned U w P i j := by
  induction t generalizing i with
  | nil =>
    have eq := List.mem_singleton.mp m
    subst j
    have v : Valid U w P (gap i 0 0) := r _ List.mem_cons_self
    obtain ⟨u,c⟩ := v.above ni
    exact ⟨u,Nat.le_refl _,Nat.le_refl _,rfl,c,Room.left c⟩
  | cons b t ih =>
    obtain ⟨v,s⟩ := view_cons.mp r
    rcases List.mem_cons.mp m with rfl|h
    · obtain ⟨u,c⟩ := v.above ni
      exact ⟨u,Nat.le_refl _,Nat.le_refl _,rfl,c,Room.left c⟩
    have nb := pos b List.mem_cons_self
    have q := ih nb (fun _ k => pos _ (List.mem_cons_of_mem _ k)) s h
    have dr : Door P (w i) (w b) 0 := v.link ni nb
    obtain ⟨lo,hi⟩ := dr.wrap
    obtain ⟨e,k⟩ := dr.clear
    refine ⟨q.live,Nat.le_trans (Nat.le_of_lt lo) q.low,Nat.le_trans q.high
      (Nat.le_of_lt hi),q.same.trans e,q.view,?_⟩
    rw [← e]
    exact Room.trans q.link k

end Morgan.Stack
