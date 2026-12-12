import Std
namespace Seven
set_option maxHeartbeats 900000

abbrev P := 16807
def digit (x i : Nat) : Nat := x / 7^i % 7
def Adj (a b : Nat) : Prop := a = b ∨ a+1 = b ∨ b+1 = a ∨
  (a = 0 ∧ b = 6) ∨ (a = 6 ∧ b = 0)
def Near (x y : Nat) : Prop := ∀ i < 5, Adj (digit x i) (digit y i)

theorem near_sym {x y} (h : Near x y) : Near y x := by
  intro i hi
  have h₁ := h i hi
  unfold Adj at *
  omega

abbrev Word := List Nat
abbrev Book := List Word

def Close : Word → Word → Prop
  | [], [] => True
  | x::xs, y::ys => Near x y ∧ Close xs ys
  | _, _ => False

def Far (u v : Word) := ¬ Close u v
def Cross (s t : Book) := ∀ u ∈ s, ∀ v ∈ t, Far u v
def Valid (n : Nat) (s : Book) :=
  (∀ u ∈ s, u.length = n) ∧ s.Pairwise Far

theorem close_sym {u v} (h : Close u v) : Close v u := by
  induction u generalizing v with
  | nil => cases v <;> simp_all [Close]
  | cons a u ih =>
    cases v with
    | nil => exact False.elim h
    | cons b v => exact And.intro (near_sym h.1) (ih h.2)

theorem cross_sym {s t} (h : Cross s t) : Cross t s :=
  fun x hx y hy e => h y hy x hx (close_sym e)

theorem close_append {a b u v : Word} (h : a.length = b.length) :
    Close (a ++ u) (b ++ v) ↔ Close a b ∧ Close u v := by
  induction a generalizing b with
  | nil => cases b <;> simp_all [Close]
  | cons a l ih =>
    cases b with
    | nil => simp at h
    | cons b r =>
      have e : l.length = r.length := by simpa using h
      simp only [List.cons_append,Close,ih e,and_assoc]

def times (s t : Book) : Book := s.flatMap fun x => t.map (x ++ ·)

theorem mem_times {s t : Book} {w} :
    w ∈ times s t ↔ ∃ a ∈ s, ∃ b ∈ t, a ++ b = w := by
  simp [times]

theorem times_valid {s t : Book} {m n : Nat} (hs : Valid m s) (ht : Valid n t) :
    Valid (m+n) (times s t) := by
  constructor
  · intro w hw
    obtain ⟨a,ha,b,hb,rfl⟩ := mem_times.mp hw
    rw [List.length_append,hs.1 a ha,ht.1 b hb]
  · apply List.pairwise_flatMap.mpr
    constructor
    · intro a _
      apply List.pairwise_map.mpr
      exact ht.2.imp (fun h e => h ((close_append rfl).mp e).2)
    · apply List.pairwise_iff_getElem.mpr
      intro i j hi hj ij u hu v hv e
      obtain ⟨x,_,rfl⟩ := List.mem_map.mp hu
      obtain ⟨y,_,rfl⟩ := List.mem_map.mp hv
      have eq := (hs.1 s[i] (List.getElem_mem hi)).trans (hs.1 s[j] (List.getElem_mem hj)).symm
      exact List.pairwise_iff_getElem.mp hs.2 i j hi hj ij ((close_append eq).mp e).1

theorem times_cross {s t u v : Book} {m : Nat}
    (hs : Valid m s) (hu : Valid m u) (h : Cross s u ∨ Cross t v) :
    Cross (times s t) (times u v) := by
  intro p hp q hq near
  obtain ⟨a,ha,b,hb,rfl⟩ := mem_times.mp hp
  obtain ⟨c,hc,d,hd,rfl⟩ := mem_times.mp hq
  have e := (close_append ((hs.1 a ha).trans (hu.1 c hc).symm)).mp near
  exact h.elim (fun k => k a ha c hc e.1) (fun k => k b hb d hd e.2)

theorem times_len (s t : Book) : (times s t).length = s.length * t.length := by
  induction s with
  | nil => simp [times]
  | cons a s ih =>
    unfold times at *
    rw [List.flatMap_cons,List.length_append,List.length_map,ih,List.length_cons,Nat.succ_mul,Nat.add_comm]

def many (n : Nat) (f : Nat → Book) := (List.range n).flatMap f

theorem many_ok {f : Nat → Book} {d n : Nat}
    (valid : ∀ i<n, Valid d (f i))
    (apart : ∀ i<n, ∀ j<n, i<j → Cross (f i) (f j)) : Valid d (many n f) := by
  constructor
  · intro u hu
    obtain ⟨i,hi,hl⟩ := List.mem_flatMap.mp hu
    exact (valid i (List.mem_range.mp hi)).1 u hl
  · apply List.pairwise_flatMap.mpr
    refine ⟨fun i hi => (valid i (List.mem_range.mp hi)).2, ?_⟩
    apply List.pairwise_iff_getElem.mpr
    intro i j hi hj ij
    simp only [List.length_range] at hi hj
    simpa only [List.getElem_range,Cross] using apart i hi j hj ij

def dist (a b : Fin 7) : Nat := min ((a.val+7-b.val)%7) ((b.val+7-a.val)%7)
def letters (d : Nat) (w : Word) (i : Fin (5*d)) : Fin 7 :=
  ⟨digit (w[i.val/5]?.getD 0) (i.val%5), Nat.mod_lt _ (by decide)⟩

theorem close_of_letters {d : Nat} {x y : Word} (hx : x.length = d) (hy : y.length = d)
    (h : ∀ i, dist (letters d x i) (letters d y i) ≤ 1) : Close x y := by
  induction d generalizing x y with
  | zero =>
    have hx' := List.eq_nil_of_length_eq_zero hx
    have hy' := List.eq_nil_of_length_eq_zero hy
    simp [hx',hy',Close]
  | succ d ih =>
    cases x with
    | nil => simp at hx
    | cons a x =>
      cases y with
      | nil => simp at hy
      | cons b y =>
        simp only [List.length_cons,Nat.succ.injEq] at hx hy
        constructor
        · intro i hi
          have h₀ : ∀ r s : Fin 7, dist r s ≤ 1 → Adj r.val s.val := by
            unfold Adj dist
            intro r s
            omega
          have e := h₀ _ _ (h ⟨i, by omega⟩)
          simpa only [letters,Nat.div_eq_of_lt hi,Nat.mod_eq_of_lt hi,
            List.getElem?_cons_zero,Option.getD_some] using e
        · apply ih hx hy
          intro j
          have e := h ⟨j.val+5, by omega⟩
          have dv : (j.val+5)/5 = j.val/5+1 := by omega
          simpa only [letters,dv,Nat.add_mod_right,List.getElem?_cons_succ] using e

theorem encoder {d m : Nat} {s : Book} (hs : Valid d s) (hm : s.length = m) :
    ∃ f : Fin m → Fin (5*d) → Fin 7, ∀ i j, i ≠ j →
      ∃ k, 1 < dist (f i k) (f j k) := by
  subst m
  refine ⟨fun i => letters d (s.get i), ?_⟩
  intro i j hij
  apply Classical.byContradiction
  intro hn
  have h := close_of_letters (hs.1 (s.get i) (List.get_mem ..))
    (hs.1 (s.get j) (List.get_mem ..)) (fun k => Nat.le_of_not_lt (fun e => hn ⟨k,e⟩))
  have ne : i.val ≠ j.val := fun e => hij (Fin.ext e)
  have p := List.pairwise_iff_getElem.mp hs.2
  exact (Nat.lt_or_gt_of_ne ne).elim
    (fun t => p i j i.isLt j.isLt t h) (fun t => p j i j.isLt i.isLt t (close_sym h))

end Seven
