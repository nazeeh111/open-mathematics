import PeakPath

/-! A position on the residue circle has an integer level congruent
to its translated coordinate modulo 19. Count a crossing of a fixed
clean ordinary cell by lowering the level by two. This lets us track
a path on the original circle, without a quotient graph. -/
namespace PalletLoading.Central.Circle
open Finset Columns

variable {d b p q r k v m : ℕ} {T U D : ℕ → ℕ} {S S' : Finset ℕ}

def phase (r p : ℕ) : ℤ := if r<p then (p:ℤ)-2 else p

theorem advance (h : b=19*d+2) (hp : p<b) (hr : r<b) :
    ∃ w : ℤ, phase r p + 1 - 2*(if p=r then (1:ℤ) else 0) =
      phase r ((p+1)%b)+19*w := by
  unfold phase
  by_cases e : p+1=b
  · rw [e,Nat.mod_self]
    refine ⟨d,?_⟩
    split_ifs <;> omega
  · rw [Nat.mod_eq_of_lt (show p+1<b by omega)]
    refine ⟨0,?_⟩
    split_ifs <;> omega

theorem drift (h : b=19*d+2) (hp : p<b) (hr : r<b) (k : ℕ) :
    ∃ w : ℤ, phase r p + k - 2*(sweep b p k r:ℤ) =
      phase r ((p+k)%b)+19*w := by
  induction k with
  | zero => exact ⟨0,by simp [sweep,Nat.mod_eq_of_lt hp]⟩
  | succ k ih =>
    obtain ⟨w,eq⟩ := ih
    obtain ⟨u,up⟩ := advance h (Nat.mod_lt (p+k) (by omega : 0<b)) hr
    rw [Nat.mod_add_mod,Nat.add_assoc p k 1] at up
    refine ⟨w+u,?_⟩
    unfold sweep at eq ⊢
    rw [sum_range_succ]
    simp only [Nat.cast_add,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]
    omega

def charge (b p : ℕ) := if b-19≤p ∧ p<b-11 then 1 else 0

theorem charged {w z : ℤ} (h : b=19*d+2) (hb : 59≤b) (hr : r<b-30)
    (hp : p<b) (s : b-30≤p) (form : z=phase r p + 19*w)
    (lo : 0≤z) (hi : z<8) : charge b p=1 := by
  rw [phase,if_pos (show r<p by omega)] at form
  unfold charge
  split <;> omega

/-- Each dirty join is charged to a distinct unit, since we never
revisit a vertex. We may count unused units with visited endpoints. -/
def internal (b : ℕ) (S : Finset ℕ) (p : ℕ) := p∈S ∧ (p+1)%b∈S

instance (b : ℕ) (S : Finset ℕ) (p : ℕ) : Decidable (internal b S p) := by
  unfold internal
  infer_instance

def toll (b : ℕ) (D : ℕ → ℕ) (S : Finset ℕ) :=
  ∑ p ∈ (range b).filter (internal b S), D p

theorem toll_le (S : Finset ℕ) : toll b D S≤∑ i∈range b,D i :=
  sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => Nat.zero_le _)

theorem toll_le_of_sub (b : ℕ) (D : ℕ→ℕ) (sub : S⊆S') :
    toll b D S≤toll b D S' := by
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => Nat.zero_le _)
  intro i hi
  obtain ⟨hi,h⟩ := mem_filter.mp hi
  exact mem_filter.mpr ⟨hi,sub h.1,sub h.2⟩

theorem toll_lt_of_join (hp : p<b) (dirty : 0<D p) (sub : S⊆S')
    (prior : ¬ internal b S p) (after : internal b S' p) :
    toll b D S<toll b D S' := by
  have pnew : p∉(range b).filter (internal b S) := by simp [prior]
  have more : insert p ((range b).filter (internal b S)) ⊆
      (range b).filter (internal b S') := by
    intro i hi
    rcases mem_insert.mp hi with rfl|old
    · exact mem_filter.mpr ⟨mem_range.mpr hp,after⟩
    obtain ⟨hi,h⟩ := mem_filter.mp old
    exact mem_filter.mpr ⟨hi,sub h.1,sub h.2⟩
  have gain := sum_le_sum_of_subset_of_nonneg (f:=D) more (fun _ _ _ => Nat.zero_le _)
  rw [sum_insert pnew] at gain
  unfold toll
  omega

def posts (b : ℕ) (U : ℕ → ℕ) (S : Finset ℕ) :=
  ∑ p ∈ S, U p * charge b p

def winds (b r : ℕ) (T : ℕ → ℕ) (S : Finset ℕ) :=
  ∑ p ∈ S, T p * sweep b p 19 r

def Bound (b r : ℕ) (T U D : ℕ → ℕ) (p : ℕ) (S : Finset ℕ) :=
  ∃ z w : ℤ, z=phase r p + 19*w ∧
    -(toll b D (insert p S):ℤ) - 2*(winds b r T S:ℤ) ≤ z ∧
    max 0 (min 8 z) ≤ (toll b D (insert p S):ℤ) + (posts b U S:ℤ)

variable {z w : ℤ}

theorem through_tile (h : b=19*d+2) (hr : r<b)
    (hp : p<b) (tp : 0<T p) (fresh : p∉S) (ok : Bound b r T U D p S) :
    Bound b r T U D ((p+19)%b) (insert p S) := by
  obtain ⟨z,w,eq,lo,hi⟩ := ok
  obtain ⟨a,hstep⟩ := drift h hp hr 19
  have pay := toll_le_of_sub b D (subset_insert ((p+19)%b) (insert p S))
  refine ⟨z-2*(sweep b p 19 r:ℤ),w+a-1,by omega,?_⟩
  unfold winds posts at *
  rw [sum_insert fresh,sum_insert fresh]
  have leap : sweep b p 19 r ≤ T p * sweep b p 19 r := by
    simpa using Nat.mul_le_mul_right (sweep b p 19 r) (show 1≤T p by omega)
  omega

theorem through_unit (h : b=19*d+2) (hr : r<b-30) (s : Balance b v T U D)
    (hp : p<b) (up : 0<U p) (fresh : p∉S) (ok : Bound b r T U D p S) :
    Bound b r T U D ((p+1)%b) (insert p S) := by
  obtain ⟨z,w,eq,lo,hi⟩ := ok
  obtain ⟨a,hstep⟩ := advance h hp (show r<b by omega)
  have pay := toll_le_of_sub b D (subset_insert ((p+1)%b) (insert p S))
  have sp := (s.units p hp up).1
  rw [if_neg (show p≠r by omega)] at hstep
  have cost : 0≤z → z<8 → 0<U p*charge b p := by
    intro low high
    rw [charged h s.large hr hp sp eq low high,mul_one]
    exact up
  refine ⟨z+1,w+a,by omega,?_⟩
  unfold winds posts at *
  rw [sum_insert fresh,sum_insert fresh]
  omega

theorem dirty_step {i j : ℕ}
    (fresh : i∉S) (ok : Bound b r T U D i S)
    (pay : toll b D (insert i S)<toll b D (insert j (insert i S)))
    (step : ∃ a δ : ℤ, -1≤δ ∧ δ≤1 ∧ phase r i+δ=phase r j+19*a) :
    Bound b r T U D j (insert i S) := by
  obtain ⟨z,w,eq,lo,hi⟩ := ok
  obtain ⟨a,δ,low,high,hstep⟩ := step
  refine ⟨z+δ,w+a,by omega,?_⟩
  unfold winds posts at *
  rw [sum_insert fresh,sum_insert fresh]
  omega

theorem Path.bound (h : b=19*d+2) (hr : r<b-30) (clean : D r=0)
    (s : Balance b v T U D) (path : Path b T U D p S) : Bound b r T U D p S := by
  induction path with
  | start => exact ⟨0,0,by simp [phase],by omega,by omega⟩
  | @step p q S prev edge fresh ih =>
    have f := prev.fresh
    cases edge with
    | tile hp tp => exact through_tile h (by omega) hp tp f ih
    | unit hp up => exact through_unit h hr s hp up f ih
    | @forward p hp dir =>
      refine dirty_step f ih (toll_lt_of_join hp dir (subset_insert _ _)
        (fun bad => fresh bad.2) ⟨mem_insert_of_mem (mem_insert_self _ _),mem_insert_self _ _⟩) ?_
      obtain ⟨a,hstep⟩ := advance h hp (show r<b by omega)
      rw [if_neg (show p≠r by rintro rfl; omega)] at hstep
      exact ⟨a,1,by omega,by omega,by omega⟩
    | backward hp dir =>
      refine dirty_step f ih (toll_lt_of_join hp dir (subset_insert _ _)
        (fun bad => fresh bad.1) ⟨mem_insert_self _ _,mem_insert_of_mem (mem_insert_self _ _)⟩) ?_
      obtain ⟨a,hstep⟩ := advance h hp (show r<b by omega)
      rw [if_neg (show q≠r by rintro rfl; omega)] at hstep
      exact ⟨-a,-1,by omega,by omega,by omega⟩

theorem Path.inside (hb : 0<b) (path : Path b T U D p S) :
    p<b ∧ S⊆range b := by
  induction path with
  | start => exact ⟨hb,empty_subset _⟩
  | @step p q S prev edge fresh ih =>
    refine ⟨?_,insert_subset (mem_range.mpr ih.1) ih.2⟩
    cases edge with
    | tile _ _ | unit _ _ | forward _ _ => exact Nat.mod_lt _ hb
    | backward hi _ => exact hi

/-- A single selected family must spend at least eight credits
on the central positions and dirty joins together. -/
theorem Balance.needed (h : b=19*d+2) (s : Balance b v T U D)
    (hr : r<b-30) (clean : D r=0) (defects : (∑ i∈range b,D i)=m)
    (small : v+m≤5) :
    2≤v ∧ 8≤m+posts b U (range b) := by
  obtain ⟨S,path⟩ := s.path
  have hb : 0<b := by have := s.large; omega
  obtain ⟨z,w,eq,lo,hi⟩ := path.bound h hr clean s
  rw [phase,if_pos hr] at eq
  have sub := (path.inside hb).2
  have winding : winds b r T S ≤ load b T r :=
    sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => Nat.zero_le _)
  have lim : posts b U S ≤ posts b U (range b) :=
    sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => Nat.zero_le _)
  have dirty : toll b D (insert (b-30) S) ≤ m := (toll_le _).trans defects.le
  have cross := s.clean r (by omega) clean
  have size := s.large
  have need : 8≤m+posts b U (range b) := by omega
  refine ⟨?_,need⟩
  by_contra! low
  have zero : posts b U (range b)=0 := by
    refine sum_eq_zero (fun i hi => ?_)
    have e : U i=0 := by
      by_contra! bad
      obtain ⟨g,t⟩ := s.units i (mem_range.mp hi) (by omega)
      have v := s.clean i (mem_range.mp hi) t
      rw [special,if_neg (by omega)] at v
      omega
    rw [e,zero_mul]
  omega

#print axioms drift
#print axioms charged
#print axioms Path.bound
#print axioms Balance.needed
end PalletLoading.Central.Circle
