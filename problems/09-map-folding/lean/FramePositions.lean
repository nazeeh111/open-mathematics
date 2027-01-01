import MapFrame

/-!
# Reading and distinguishing framed words

Index 2*n is the end of the header. In triple j the data bit is
at 2*n+2+3*j. No assumption on the number of labels is needed for
injectivity, including when the encoded pair is not a map.
-/
namespace MapFormats
variable {n m i j : Nat} {a b : List Bool}

private theorem header_succ (n : Nat) :
    header (n+1) = true :: true :: header n := by
  simp [header,delimit,List.replicate_succ]

private theorem payload_cons (x : Bool) (a : List Bool) :
    payload (x::a) = true :: x :: false :: payload a := rfl

@[simp] theorem header_length (n : Nat) : (header n).length=2*n+1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [header_succ,List.length_cons,List.length_cons,ih];omega

@[simp] theorem payload_length (a : List Bool) : (payload a).length=3*a.length := by
  induction a with
  | nil => rfl
  | cons x a ih =>
    rw [payload_cons,List.length_cons,List.length_cons,List.length_cons,ih,List.length_cons]
    omega

@[simp] theorem wire_size (n : Nat) (a : List Bool) :
    (wire n a).size=2*n+1+3*a.length := by simp [wire,frame]

theorem frame_injective (z : wire n a=wire m b) : n=m ∧ a=b := by
  have eq : header n ++ payload a = header m ++ payload b := by
    simpa [wire,frame] using z
  clear z
  have same : n=m ∧ payload a=payload b := by
    induction n generalizing m with
    | zero =>
      cases m with
      | zero => exact ⟨rfl,List.append_cancel_left eq⟩
      | succ m =>
        rw [header_succ] at eq
        change false :: payload a = true :: _ at eq
        simp at eq
    | succ n ih =>
      rw [header_succ] at eq
      cases m with
      | zero =>
        change true :: _ = false :: payload b at eq
        simp at eq
      | succ m =>
        rw [header_succ] at eq
        obtain ⟨p,q⟩ := ih (m:=m) (by simpa using eq)
        exact ⟨congrArg Nat.succ p,q⟩
  refine ⟨same.1,?_⟩
  have p := same.2
  clear eq same
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => rfl
    | cons y b => rw [payload_cons] at p; contradiction
  | cons x a ih =>
    rw [payload_cons] at p
    cases b with
    | nil => contradiction
    | cons y b =>
      rw [payload_cons] at p
      simp only [List.cons.injEq,true_and] at p
      rw [p.1,ih p.2]

theorem header_at (p : i<2*n+1) :
    (header n)[i]?=some (decide (i<2*n)) := by
  induction n generalizing i with
  | zero =>
    have : i=0 := by omega
    subst i
    rfl
  | succ n ih =>
    rw [header_succ]
    match i with
    | 0 => simp
    | 1 => simp;omega
    | i+2 =>
      rw [List.getElem?_cons_succ,List.getElem?_cons_succ,ih (by omega)]
      simp only [show (i+2<2*(n+1)) ↔ (i<2*n) by omega]

def triple (a : List Bool) (i : Nat) :=
  if i%3=1 then a[i/3]?.getD false else decide (i%3=0)

theorem payload_at (p : i<3*a.length) :
    (payload a)[i]?=some (triple a i) := by
  induction a generalizing i with
  | nil => simp at p
  | cons x a ih =>
    rw [List.length_cons] at p
    rw [payload_cons]
    match i with
    | 0 | 1 | 2 => rfl
    | i+3 =>
      rw [List.getElem?_cons_succ,List.getElem?_cons_succ,List.getElem?_cons_succ,ih (by omega)]
      unfold triple
      rw [show (i+3)%3=i%3 by omega,show (i+3)/3=i/3+1 by omega,List.getElem?_cons_succ]

theorem wire_at (p : i<(wire n a).size) :
    (wire n a)[i]?=some (if i<2*n+1 then decide (i<2*n) else triple a (i-(2*n+1))) := by
  rw [wire_size] at p
  rw [wire,List.getElem?_toArray,frame]
  split
  next h => rw [List.getElem?_append_left (by simpa using h),header_at h]
  next h =>
    rw [List.getElem?_append_right (by rw [header_length];omega),header_length,payload_at (by omega)]

theorem data_at (n : Nat) (p : j<a.length) :
    (wire n a)[2*n+2+3*j]?=a[j]? := by
  rw [wire_at (by rw [wire_size];omega),if_neg (by omega),triple]
  rw [show (2*n+2+3*j-(2*n+1))%3=1 by omega,if_pos rfl]
  rw [show (2*n+2+3*j-(2*n+1))/3=j by omega,List.getElem?_eq_getElem p]
  rfl

end MapFormats
