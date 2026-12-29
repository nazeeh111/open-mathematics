import GroupVisits

/-! A word of step numbers cancels when its cut increments can be deleted in inverse pairs and zero singletons. A mask chooses which coordinates to read. -/
namespace Morgan.Bank.Road
open Arches Comb Sweep DiskWords

variable {r : Road} {i j k n z : Nat} {a b : Bool}


variable {S T : Nat → Prop} {l v w : List Nat}

def increment (r : Road) (i k : Nat) := r.wind (i+1) k - r.wind i k

def Quiet (r : Road) (S : Nat → Prop) (i : Nat) :=
  ∀ k, S k → r.increment i k = 0

def Inverse (r : Road) (S : Nat → Prop) (i j : Nat) :=
  ∀ k, S k → r.increment i k = -r.increment j k

inductive Retrace (r : Road) (S : Nat → Prop) : List Nat → Prop
  | nil : Retrace r S []
  | still {i} : r.Quiet S i → Retrace r S [i]
  | enclose {i j v} : r.Inverse S i j → Retrace r S v → Retrace r S (i :: v ++ [j])
  | join {v w} : Retrace r S v → Retrace r S w → Retrace r S (v++w)

theorem Inverse.symm (e : r.Inverse S i j) : r.Inverse S j i := by
  intro k h
  rw [e k h,Int.neg_neg]

theorem Retrace.restrict (h : r.Retrace S l) (d : ∀ k, T k → S k) :
    r.Retrace T l := by
  induction h with
  | nil => exact .nil
  | still u => exact .still (fun k t => u k (d k t))
  | enclose e _ ih => exact .enclose (fun k t => e k (d k t)) ih
  | join _ _ a b => exact .join a b

private theorem add_totals (a b : List Int) : (a++b).sum = a.sum + b.sum := by
  induction a with
  | nil => simp
  | cons x xs ih => simp [ih,Int.add_assoc]

theorem Retrace.total (h : r.Retrace S l) (s : S k) :
    (l.map (fun i => r.increment i k)).sum = 0 := by
  induction h with
  | nil => rfl
  | still u => simp [u k s]
  | enclose e _ ih => simp [add_totals,e k s,ih]; omega
  | join _ _ a b => simp [add_totals,a,b]

/-- The first letter is silent or has a partner with a closed word between them. -/
theorem Retrace.first (h : r.Retrace S (i :: v)) :
    (r.Quiet S i ∧ r.Retrace S v) ∨
    ∃ j x y, v = x ++ j :: y ∧ r.Inverse S i j ∧ r.Retrace S x ∧ r.Retrace S y := by
  generalize t : i :: v = l at h
  induction h generalizing v with
  | nil => contradiction
  | still f =>
    cases t
    exact .inl ⟨f,.nil⟩
  | @enclose p q x e w _ =>
    cases t
    exact .inr ⟨q,x,[],rfl,e,w,.nil⟩
  | @join x y a b ih jh =>
    cases x with
    | nil => exact jh t
    | cons z x =>
      cases t
      rcases ih rfl with ⟨f,g⟩|⟨j,u,w,e,f,g,h⟩
      · exact .inl ⟨f,.join g b⟩
      exact .inr ⟨j,u,w++y,by simp [e],f,g,.join h b⟩

theorem Retrace.rotate_one (h : r.Retrace S (i :: v)) : r.Retrace S (v++[i]) := by
  rcases h.first with ⟨u,t⟩|⟨j,x,y,rfl,e,a,b⟩
  · exact .join t (.still u)
  simpa using a.join (b.enclose e.symm)

theorem Retrace.rotate (h : r.Retrace S (v++w)) : r.Retrace S (w++v) := by
  induction v generalizing w with
  | nil => simpa using h
  | cons i v ih =>
    have e : r.Retrace S (i :: (v++w)) := h
    have a := e.rotate_one
    rw [List.append_assoc] at a
    simpa using ih a

def IrreducibleReturn (r : Road) (S : Nat → Prop) (l : List Nat) :=
  r.Retrace S l ∧ ∀ x y, l = x ++ y → r.Retrace S x → r.Retrace S y → x = [] ∨ y = []

theorem IrreducibleReturn.pair (t : r.IrreducibleReturn S (i :: v ++ [j])) :
    r.Inverse S i j ∧ r.Retrace S v := by
  rcases (show r.Retrace S (i :: (v++[j])) from t.1).first with
    ⟨u,s⟩|⟨q,x,y,e,b,g,w⟩
  · have f := t.2 [i] (v++[j]) rfl (.still u) s
    simp at f
  have a : i :: v ++ [j] = (i :: x ++ [q]) ++ y := by simp [e]
  rcases t.2 _ y a (.enclose b g) w with z|rfl
  · simp at z
  have u := List.append_inj' e rfl
  simp at u
  obtain ⟨rfl,rfl⟩ := u
  exact ⟨b,g⟩

#print axioms Retrace.rotate
#print axioms IrreducibleReturn.pair
end Morgan.Bank.Road
