import Direct.FairBudget
import Direct.FairRead

/-!
Before any edge bit is supplied, a list of its positions determines a
query plan. The plan computes the earlier value function and pays only
for active reads. In particular the bound does not merely count probes
by inspecting a precomputed execution.
-/

open UniformBarrier Direct.Read
noncomputable section
namespace Direct.Omission
set_option maxHeartbeats 2000000

abbrev Part (I : Type) := ℕ × List I
abbrev Layout (I : Type) := List (Part I)

variable {I : Type}

def fill (p : Layout I) (y : Input I) : Blocks :=
  p.map (fun a => (a.1,a.2.map y))

def limit (l q : ℕ) (s c : Bool) := (l+q+1+tick s c)/2

theorem query_one (l : List I) (q : ℕ) (s c : Bool) :
    Can I (fun y => (scan q s c (l.map y)).value) (limit l.length q s c) := by
  induction l generalizing q s c with
  | nil => exact Can.const _ _
  | cons i t ih =>
    by_cases h : s = c
    · subst s
      have e (y : Input I) : (scan q c c ((i::t).map y)).value =
          (scan q c (!c) (t.map y)).value := by simp [scan]
      simp only [e]
      apply (ih q c (!c)).pad
      unfold limit
      rw [List.length_cons]
      have a := tick_le c (!c)
      omega
    let n := limit (i::t).length q s c
    let f (b : Bool) (y : Input I) := (scan q s c (b :: t.map y)).value
    have eq : s = !c := by cases s <;> cases c <;> simp_all
    have e : tick s c = 1 := by simp [tick,h]
    have one : 1 ≤ n := by unfold n limit; rw [List.length_cons]; omega
    have p (b : Bool) : Can I (f b) (n-1) := by
      cases b
      · simp only [f,scan,h,Bool.false_eq_true,↓reduceIte,plus]
        apply (ih q s (!c)).pad
        have r : tick s (!c) = 0 := by simp [tick,eq]
        unfold n limit
        rw [List.length_cons]
        omega
      cases q with
      | zero =>
        simp only [f,scan,h,↓reduceIte]
        exact Can.const _ _
      | succ q =>
        simp only [f,scan,h,↓reduceIte,plus]
        apply (ih q c (!c)).pad
        have r := tick_le c (!c)
        unfold n limit
        rw [List.length_cons]
        omega
    exact (Can.bind (v := f) (Can.read i) p).pad (by change 1+(n-1) ≤ n; omega)

def charge (i : ℕ) : Layout I → ℕ
  | [] => 0
  | a::l => (if a.1 = i then 0 else (a.2.length+i+2)/2) + charge i l

theorem query_all (l : Layout I) (i : ℕ) (s : Bool) :
    Can I (fun y => (go i s (fill l y)).bit) (charge i l) := by
  induction l generalizing s with
  | nil => exact Can.const _ _
  | cons a t ih =>
    by_cases h : a.1 = i
    · simp only [charge,h,↓reduceIte,zero_add,fill,List.map_cons,go]
      exact ih s
    let f (b : Option Bool) (y : Input I) := match b with
      | none => false
      | some r => (go i r (fill t y)).bit
    have p (b) : Can I (f b) (charge i t) := by
      cases b
      · exact Can.const _ _
      exact ih _
    have r := Can.bind (v := f) (query_one a.2 i s true) p
    rw [charge,if_neg h]
    have e (y : Input I) : (go i s (fill (a::t) y)).bit =
        f (scan i s true (a.2.map y)).value y := by
      cases eq : (scan i s true (a.2.map y)).value <;> simp [fill,go,h,eq,f,add]
    simp only [e]
    apply r.pad
    unfold limit
    have c := tick_le s true
    omega

def size : Layout I → ℕ
  | [] => 0
  | a::t => a.2.length + size t

theorem total (l : Layout I) (i : ℕ) :
    2*charge i l ≤ size l + l.length*(i+2) := by
  induction l with
  | nil => simp [size,charge]
  | cons a t ih =>
    rw [charge,size,List.length_cons,add_mul,one_mul]
    split <;> omega

theorem omitted_charge (l : Layout I) (a : Part I) (ha : a ∈ l) :
    2*charge a.1 l + (a.2.length+(a.1+2)) ≤ size l + l.length*(a.1+2) := by
  induction l with
  | nil => simp at ha
  | cons b t ih =>
    rw [charge,size,List.length_cons,add_mul,one_mul]
    rcases List.mem_cons.mp ha with eq | mem
    · subst b
      have h := total t a.1
      rw [if_pos rfl]
      omega
    have p := ih mem
    split <;> omega

theorem budget (l : Layout I) (large : 2*l.length^3 ≤ size l) (a : Part I)
    (ha : a ∈ l) (addr : a.1 < l.length) (len : size l ≤ l.length*(a.2.length+1)) :
    4*l.length*charge a.1 l + size l ≤ 2*l.length*size l :=
  price_ineq large addr len (omitted_charge l a ha)

end Direct.Omission
