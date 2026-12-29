import SampleBreak

/-!
Two neighboring integer heights determine an entire pair of tables.
The opposite table is the minimum of two lines. Their meeting point is
an integer, so the minimum interpolates exactly on every unit interval.
-/

namespace PalletLoading.Support.Sampling

variable {W H u v P Q k l p q i j h r c e : ℕ} {z w : ℝ}

def extend (P Q c e p : ℕ) :=
  if p=P then c else e+(p-(P+1))*Q

def dual (P c e q : ℕ) :=
  min (P*q-c) ((P+1)*q-e)

private theorem crosses (a : c≤P*Q) (b : e≤(P+1)*Q)
    (hp : P≤p) (hq : Q≤q) :
    extend P Q c e p + dual P c e q ≤ p*q := by
  have left : c≤P*q := a.trans (Nat.mul_le_mul_left _ hq)
  have right : e≤(P+1)*q := b.trans (Nat.mul_le_mul_left _ hq)
  have f : c+dual P c e q ≤ P*q := by unfold dual; omega
  have g : e+dual P c e q ≤ (P+1)*q := by unfold dual; omega
  unfold extend
  split
  · subst p
    exact f
  · have d : P+1≤p := by omega
    have cost := Nat.mul_le_mul_left (p-(P+1)) hq
    have balance : (P+1)*q+(p-(P+1))*q=p*q := by
      rw [← add_mul,Nat.add_sub_of_le d]
    omega

/-- Each integer interval lies wholly on one of the two lines,
including the interval ending at their meeting point. -/
private theorem same_line (a : c≤P*q) (b : e≤(P+1)*q) :
    (dual P c e q+c=P*q ∧ dual P c e (q+1)+c=P*(q+1)) ∨
    (dual P c e q+e=(P+1)*q ∧ dual P c e (q+1)+e=(P+1)*(q+1)) := by
  unfold dual
  simp only [Nat.succ_mul,Nat.mul_succ] at b ⊢
  omega

private theorem interpolate_line {D : ℕ → ℕ}
    (bound : Upper H u v l p c) (hw : 0≤w)
    {t : ℝ} (ht : 0≤t) (lt : t<1) (wall : Supports H u v w ((q:ℝ)+t))
    (x : D q+c=p*q) (y : D (q+1)+c=p*(q+1)) :
    l*w ≤ (1-t)*D q+t*D (q+1) := by
  have a : (D q:ℝ)+c=(p:ℝ)*q := by exact_mod_cast x
  have b : (D (q+1):ℝ)+c=(p:ℝ)*(q+1:ℝ) := by exact_mod_cast y
  have f := bound w q t hw ht lt wall
  linarith only [f,a,congrArg (fun x : ℝ => t*x) a,congrArg (fun x : ℝ => t*x) b]

private theorem dual_demand (hu : 0<u) (f : First W H u v k l c e) :
    RealDemand H u v l (dual (W/u) c e) := by
  intro w q t hw ht lt wall
  have low := Supports.floor wall lt
  have a := (f.left.zero hu).trans (Nat.mul_le_mul_left _ low)
  have b := (f.right.zero hu).trans (Nat.mul_le_mul_left _ low)
  rcases same_line a b with ⟨x,y⟩|⟨x,y⟩
  · exact interpolate_line f.left hw ht lt wall x y
  · exact interpolate_line f.right hw ht lt wall x y

private theorem after (Q c e : ℕ) (hp : P+1≤p) :
    (extend P Q c e p:ℝ) = e+((p:ℝ)-((P:ℝ)+1))*Q := by
  rw [extend,if_neg (show p≠P by omega),Nat.cast_add,Nat.cast_mul,Nat.cast_sub hp]
  push_cast
  rfl

/-- The selected supporting line furnishes enough extra columns
past the first interval. -/
private theorem extended_demand (f : First W H u v k l c e)
    (X : Crossing W u v i j z) (slope : k≤H/u*j) :
    RealDemand W u v k (extend (W/u) (H/u) c e) := by
  intro x p t hx ht lt wall
  have lo := Supports.floor wall lt
  rcases eq_or_lt_of_le lo with rfl|big
  · simpa [extend] using f.along x t hx ht lt.le wall
  · rw [after _ _ _ big,after _ _ _ (by omega),Nat.cast_add,Nat.cast_one]
    have goal : k*x ≤ e+((p:ℝ)+t-(((W/u:ℕ):ℝ)+1))*((H/u:ℕ):ℝ) := by
      have endX := f.endpoint X
      rcases le_total x z with a|a
      · have r : ((W/u:ℕ):ℝ)+1 ≤ p := by
          exact_mod_cast (show W/u+1≤p from big)
        have pos : 0≤(p:ℝ)+t-(((W/u:ℕ):ℝ)+1) := by linarith
        exact (mul_le_mul_of_nonneg_left a (Nat.cast_nonneg k)).trans
          (endX.trans (le_add_of_nonneg_right (mul_nonneg pos (Nat.cast_nonneg _))))
      · have b : (k:ℝ) ≤ ((H/u:ℕ):ℝ)*j := by exact_mod_cast slope
        have c₁ := mul_le_mul_of_nonneg_right b (sub_nonneg.mpr a)
        have c₂ := mul_le_mul_of_nonneg_right (wall i j X.fits)
          (Nat.cast_nonneg (H/u) : (0:ℝ)≤(H/u:ℕ))
        have c₃ := congrArg (fun y : ℝ => y*((H/u:ℕ):ℝ)) X.active
        linarith only [endX,c₁,c₂,c₃]
    linarith only [goal]

/-- The upper and lower constraints on two integer heights are sufficient
whenever the selected slope can cover the remaining demand. -/
theorem First.table (hu : 0<u) (f : First W H u v k l c e)
    (X : Crossing W u v i j z) (slope : k≤H/u*j) :
    RealTable W H u v k l := by
  refine ⟨_,_,?_,extended_demand f X slope,dual_demand hu f⟩
  exact fun _ _ => crosses (f.left.zero hu) (f.right.zero hu)

/-- Once an axis has sufficient slope, two adjacent integer heights on
that axis decide the entire problem for the selected unit. -/
theorem two_entries (hu : 0<u) (X : Crossing W u v i j z) (slope : k≤H/u*j) :
    RealTable W H u v k l ↔ ∃ c e, c+H/u≤e ∧ First W H u v k l c e := by
  constructor
  · intro h
    obtain ⟨c,e,f⟩ := h.first
    exact ⟨_,_,le_max_right _ _,f.raise⟩
  · rintro ⟨c,e,_,f⟩
    exact f.table hu X slope

/-- Without first choosing an axis, the two first intervals suffice.
The upper bounds always quantify over the entire opposite wall. -/
theorem first_iff (hu : 0<u) (hv : 0<v) (fw : v≤W) (fh : v≤H) :
    RealTable W H u v k l ↔
      (∃ c e, First W H u v k l c e) ∧ (∃ c e, First H W u v l k c e) := by
  constructor
  · exact fun h => ⟨h.first,h.turn.first⟩
  · rintro ⟨⟨c,e,f⟩,⟨d,b,g⟩⟩
    obtain ⟨_,_,_,X⟩ := exists_crossing hu hv fw
    obtain ⟨_,_,_,Y⟩ := exists_crossing hu hv fh
    rcases f.choice X Y with left|right
    · exact f.table hu X left
    · exact (g.table hu Y right).turn

/-- Greatest admissible integer at a fixed sample size p. -/
noncomputable def height (H u v l p : ℕ) : ℕ := by
  classical
  exact Nat.findGreatest (Upper H u v l p) (p*(H/u))

theorem Upper.maximal (hu : 0<u) (f : Upper H u v l p c) :
    Upper H u v l p (height H u v l p) ∧ c≤height H u v l p := by
  classical
  exact ⟨Nat.findGreatest_spec (f.zero hu) f,Nat.le_findGreatest (f.zero hu) f⟩

def Test (W H u v k l : ℕ) : Prop :=
  First W H u v k l (height H u v l (W/u)) (height H u v l (W/u+1))

theorem First.test (hu : 0<u) (f : First W H u v k l c e) :
    Test W H u v k l := by
  obtain ⟨a,b⟩ := f.left.maximal hu
  obtain ⟨d,g⟩ := f.right.maximal hu
  refine ⟨a,d,?_⟩
  intro z t hz ht le s
  apply (f.along z t hz ht le s).trans
  exact add_le_add (mul_le_mul_of_nonneg_left (by exact_mod_cast b) (sub_nonneg.mpr le))
    (mul_le_mul_of_nonneg_left (by exact_mod_cast g) ht)

/-- Compression to the two canonical heights, with no remaining choice
of either table. -/
theorem compress (hu : 0<u) (hv : 0<v) (fw : v≤W) (fh : v≤H) :
    RealTable W H u v k l ↔ Test W H u v k l ∧ Test H W u v l k := by
  rw [first_iff hu hv fw fh]
  exact ⟨fun ⟨⟨_,_,f⟩,⟨_,_,g⟩⟩ => ⟨f.test hu,g.test hu⟩,
    fun ⟨a,b⟩ => ⟨⟨_,_,a⟩,⟨_,_,b⟩⟩⟩

#print axioms First.table
#print axioms two_entries
#print axioms first_iff
#print axioms Upper.maximal
#print axioms First.test
#print axioms compress
end PalletLoading.Support.Sampling
