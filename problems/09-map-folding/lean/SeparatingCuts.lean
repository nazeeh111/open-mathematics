import FiniteCost

/-! A finite bipartite multigraph with a distinguished blank on each
side. If a cut isolates each edge, with both blanks on the zero side,
some nonblank endpoint has degree one. This argument needs no graph library. -/
namespace Ribbon

noncomputable section
open Classical
namespace Cut
variable {V : Type} {n : Nat} {H : Nat → Prop} {v : Bool → Nat → V} {o : V}
variable {i j k : Nat} {b : Bool}

def delta (v : Bool → Nat → V) (f : Bool → V → Bool) (i : Nat) :=
  f false (v false i) ^^ f true (v true i)

def Potential (H : Nat → Prop) (v : Bool → Nat → V) (o : V) (z : Nat → Bool) :=
  ∃ f : Bool → V → Bool, (∀ b, f b o=false) ∧ ∀ i, H i → delta v f i=z i

def unique (H : Nat → Prop) (v : Bool → Nat → V) (o : V) (i : Nat) (b : Bool) :=
  v b i≠o ∧ ∀ j, H j → v b j=v b i → i=j

def isolator (H : Nat → Prop) (v : Bool → Nat → V) (o : V)
    (f : Bool → V → Bool) :=
  (∀ b, f b o=false) ∧ ∃ i, H i ∧ ∀ j, H j → delta v f j=flag (i=j)

def mass (n : Nat) (v : Bool → Nat → V) (f : Bool → V → Bool) :=
  cost (fun i => f false (v false i)=true) n +
  cost (fun i => f true (v true i)=true) n

variable {f g : Bool → V → Bool}

theorem lower (s : ∀ b x, g b x=true → f b x=true)
    (l : i<n) (a : f b (v b i)=true) (c : g b (v b i)=false) :
    mass n v g < mass n v f := by
  have h (r : Bool) : cost (fun i => g r (v r i)=true) n≤cost (fun i => f r (v r i)=true) n :=
    cost.le (fun _ _ => s r _)
  have d : cost (fun i => g b (v b i)=true) n<cost (fun i => f b (v b i)=true) n :=
    cost.lt (fun _ _ => s b _) l (Bool.eq_false_iff.mp c) a
  have := h true
  have := h false
  unfold mass
  cases b <;> omega

private theorem shrink (d : Bool) {a b c e : Bool}
    (p : (a ^^ b)=false) (r : (c ^^ e)=false) :
    ((a && (c ^^ d)) ^^ (b && (e ^^ d))) = false := by
  rw [(eqbit _ _).mp p,(eqbit _ _).mp r,Bool.xor_self]

theorem singleton (l : ∀ i, H i → i<n) (u : ∃ i, H i)
    (iso : ∀ i, H i → Potential H v o (fun j => flag (i=j))) :
    ∃ i, H i ∧ ∃ b, unique H v o i b := by
  obtain ⟨x,a⟩ := u
  obtain ⟨h,w,z⟩ := iso x a
  obtain ⟨f,⟨r,i,hi,t⟩,m⟩ := minBy (P:=isolator H v o) (mass n v)
    ⟨h,w,x,a,z⟩
  have d : delta v f i=true := (t _ hi).trans (yes.mpr rfl)
  have b0 : ∃ b, f b (v b i)=true := by
    by_cases c : f false (v false i)=true
    · exact ⟨false,c⟩
    unfold delta at d
    rw [Bool.eq_false_iff.mpr c,Bool.false_xor] at d
    exact ⟨true,d⟩
  obtain ⟨b,c⟩ := b0
  refine ⟨i,hi,b,(fun e => ?_),?_⟩
  · rw [e,r] at c;contradiction
  intro j hj e
  apply Classical.byContradiction
  intro ne
  obtain ⟨g,gg,gd⟩ := iso j hj
  let y := fun b' z => f b' z && (g b' z ^^ g b (v b i))
  have dec : mass n v y < mass n v f := by
    apply lower (b:=b) (i:=i) _ (l i hi) c
    · simp [y]
    intro a u p
    unfold y at p
    rw [Bool.and_eq_true] at p
    exact p.1
  apply Nat.not_lt_of_le (m y ?_) dec
  refine ⟨fun b' => by simp [y,r],j,hj,?_⟩
  intro k hk
  by_cases a : i=k
  · subst k
    rw [no.mpr (Ne.symm ne)]
    have ge := (eqbit _ _).mp ((gd i hi).trans (no.mpr (Ne.symm ne)))
    unfold delta y
    cases b <;> simp [ge]
  by_cases h0 : j=k
  · subst k
    have eq := (eqbit _ _).mp ((t j hj).trans (no.mpr ne))
    have k : f b (v b j)=true := by rw [e];exact c
    have xx : f false (v false j)=true := by cases b;exact k;exact eq.trans k
    have yy := eq.symm.trans xx
    unfold delta y
    rw [xx,yy,Bool.true_and,Bool.true_and,quad,Bool.xor_self,Bool.xor_false]
    exact gd j hj
  rw [no.mpr h0]
  exact shrink _ ((t _ hk).trans (no.mpr a)) ((gd _ hk).trans (no.mpr h0))

theorem Potential.zero (H : Nat → Prop) (v : Bool → Nat → V) (o : V) :
    Potential H v o (fun _ => false) :=
  ⟨fun _ _ => false,fun _ => rfl,fun _ _ => rfl⟩

theorem Potential.congr {z y : Nat → Bool} (a : Potential H v o z)
    (d : ∀ i, H i → z i=y i) : Potential H v o y := by
  obtain ⟨f,e,t⟩ := a
  exact ⟨f,e,fun i h => (t i h).trans (d i h)⟩

theorem Potential.add {z y : Nat → Bool} (a : Potential H v o z)
    (b : Potential H v o y) : Potential H v o (fun i => z i ^^ y i) := by
  obtain ⟨f,e,t⟩ := a
  obtain ⟨g,u,r⟩ := b
  refine ⟨fun b x => f b x ^^ g b x,fun b => by simp [e,u],?_⟩
  intro i h
  change _ = (z i ^^ y i)
  rw [← t _ h,← r _ h]
  exact quad _ _ _ _

theorem Potential.sum (z : Nat → Nat → Bool)
    (e : ∀ i, i<n → Potential H v o (z i)) :
    Potential H v o (fun k => parity (fun i => z i k) n) := by
  induction n with
  | zero => exact Potential.zero ..
  | succ n ih =>
    exact (ih (fun i a => e i (by omega))).add (e n (by omega))

end Cut
end

end Ribbon
