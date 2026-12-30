import KernelReduction
import KernelCanonical

/-! An executable kernel for the original five integer inputs. Failed
area or modular tests are mapped to a constant negative instance.
Arithmetic yes and no cases need no word. For every remaining request,
the reduced dimensions and count are bounded by a quartic in K. -/

namespace PalletLoading.Waste
open Lines

variable {A B u v n K : ℕ} {P : Board}

/-- Divide the two walls by the tile gcd with rounding down. -/
def normal (A B u v n : ℕ) : Board :=
  let g := u.gcd v
  ⟨A/g,B/g,min (u/g) (v/g),max (u/g) (v/g),n⟩

def slack (P : Board) := P.W*P.H-P.n*(P.a*P.b)

/-- The maximum with one includes zero waste and an area deficit
without exceptional values in the bit bounds. -/
def parameter (A B u v n : ℕ) := max 1 (slack (normal A B u v n))

theorem normal_iff (hu : 0<u) :
    RealPacks A B u v n ↔ (normal A B u v n).Fits := by
  rw [normalize_gcd hu]
  unfold normal Board.Fits
  dsimp only
  rcases le_total (u/u.gcd v) (v/u.gcd v) with order|order
  · rw [min_eq_left order,max_eq_right order]
  · rw [min_eq_right order,max_eq_left order]
    exact ⟨flip_tiles,flip_tiles⟩

theorem ready (hu : 0<u) (hv : 0<v) (hn : 0<n)
    (fit : (normal A B u v n).Fits) :
    (normal A B u v n).Ok (slack (normal A B u v n)) := by
  let g := u.gcd v
  let Q := normal A B u v n
  have up : 0<u/g := Nat.div_pos (Nat.le_of_dvd hu (Nat.gcd_dvd_left u v))
    (Nat.gcd_pos_of_pos_left v hu)
  have vp : 0<v/g := Nat.div_pos (Nat.le_of_dvd hv (Nat.gcd_dvd_right u v))
    (Nat.gcd_pos_of_pos_left v hu)
  have c : (u/g).Coprime (v/g) :=
    Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_left v hu)
  have cop : Q.a.Coprime Q.b := by
    change Nat.Coprime (min (u/g) (v/g)) (max (u/g) (v/g))
    rcases le_total (u/g) (v/g) with l|l
    · rw [min_eq_left l,max_eq_right l]
      exact c
    · rw [min_eq_right l,max_eq_left l]
      exact c.symm
  have ha : 0<Q.a := lt_min up vp
  have ab : Q.a≤Q.b := (min_le_left (u/g) (v/g)).trans (le_max_left _ _)
  have hb := ha.trans_le ab
  have size : Q.n*(Q.a*Q.b)≤Q.W*Q.H :=
    (Nat.le_add_right _ _).trans (Regions.upper (show RealPacks Q.W Q.H Q.a Q.b Q.n from fit) hb)
  have qn : 0<Q.n := hn
  have pos := (Nat.mul_pos qn (Nat.mul_pos ha hb)).trans_le size
  have wp : 0<Q.W := by by_contra! bad; rw [show Q.W=0 by omega,zero_mul] at pos; omega
  have hp : 0<Q.H := by by_contra! bad; rw [show Q.H=0 by omega,mul_zero] at pos; omega
  exact ⟨wp,hp,ha,ab,cop,hn,(Nat.add_sub_of_le size).symm⟩

/-- The full normalized calculation. The area guard is part of Ok.
The call to choose is made only in the positive-waste case. -/
def calculate (P : Board) : Outcome :=
  let K := slack P
  if P.Ok K then
    if K=0 then if perfect P.W P.H P.a P.b then .yes else .no
    else if bar P.W P.H P.a≤K ∧ bar P.W P.H P.b≤K then
      (Plan.choose P K).outcome P K
    else .no
  else .no

theorem calculate_spec (feasible : P.Fits → P.Ok (slack P)) :
    Outcome.Valid (max 1 (slack P)) (calculate P) ∧ (P.Fits ↔ (calculate P).Fits) := by
  unfold calculate
  dsimp only
  split
  · rename_i ok
    have goodState := ok
    obtain ⟨wp,hp,ha,ab,cop,_,area⟩ := ok
    have hb := ha.trans_le ab
    split
    · rename_i zero
      rw [zero] at area
      have zeroCase := perfect_iff ha hb cop wp hp area
      split
      · rename_i good
        exact ⟨trivial,iff_of_true (zeroCase.mpr good) trivial⟩
      · rename_i bad
        exact ⟨trivial,iff_of_false (fun h => bad (zeroCase.mp h)) (fun h => h)⟩
    rename_i pos
    have hk : 0<slack P := Nat.pos_of_ne_zero pos
    rw [max_eq_right hk]
    split
    · rename_i tests
      exact Plan.outcome_spec hk goodState (Plan.choose_valid hk goodState tests.1 tests.2)
    · rename_i fail
      exact ⟨trivial,iff_of_false (fun h => fail ⟨bar_lower h area (Or.inl rfl) ha,
        bar_lower h area (Or.inr rfl) hb⟩) (fun h => h)⟩
  · rename_i bad
    exact ⟨trivial,iff_of_false (fun h => bad (feasible h)) (fun h => h)⟩

def kernel (A B u v n : ℕ) := calculate (normal A B u v n)

theorem correct (hu : 0<u) (hv : 0<v) (hn : 0<n) :
    let K := parameter A B u v n
    let r := kernel A B u v n
    Outcome.Valid K r ∧ (RealPacks A B u v n ↔ r.Fits) := by
  obtain ⟨ok,e⟩ := calculate_spec (P:=normal A B u v n) (ready hu hv hn)
  exact ⟨ok,(normal_iff hu).trans e⟩

/-- The output of the calculation is an equivalent five-integer
question. All output bounds depend on the normalized waste alone. -/
theorem kernel_spec (hu : 0<u) (hv : 0<v) (hn : 0<n) :
    let K := parameter A B u v n
    let Q := (kernel A B u v n).board
    0<Q.W ∧ 0<Q.H ∧ 0<Q.a ∧ Q.a≤Q.b ∧ 0<Q.n ∧
    Q.W≤900*(6*K)^4 ∧ Q.H≤900*(6*K)^4 ∧ Q.n≤900*(6*K)^4 ∧ Q.b≤6*K ∧
    (RealPacks A B u v n ↔ RealPacks Q.W Q.H Q.a Q.b Q.n) := by
  have hk : 0<parameter A B u v n := (show 0<1 by decide).trans_le (le_max_left _ _)
  obtain ⟨ok,e⟩ := correct (A:=A) (B:=B) hu hv hn
  obtain ⟨x,y,c,d,t,f,g,k,s⟩ := Outcome.bounds hk ok
  exact ⟨x,y,c,d,t,f,g,k,s,e.trans (Outcome.original _)⟩

def verify (A B u v n : ℕ) (code : List Bool) : Bool :=
  match parse code with
  | none => false
  | some w => Outcome.read (parameter A B u v n) w (kernel A B u v n)

theorem verify_sound (hu : 0<u) (hv : 0<v) (hn : 0<n)
    {code : List Bool} (h : verify A B u v n code=true) : RealPacks A B u v n := by
  unfold verify at h
  split at h
  · contradiction
  · exact (correct hu hv hn).2.mpr (Outcome.sound h)

theorem verify_iff (hu : 0<u) (hv : 0<v) (hn : 0<n) :
    let K := parameter A B u v n
    RealPacks A B u v n ↔ ∃ code : List Bool,
      code.length≤2*(900*(6*K)^4+K) ∧ verify A B u v n code=true := by
  constructor
  · intro h
    obtain ⟨ok,e⟩ := correct (A:=A) (B:=B) hu hv hn
    obtain ⟨word,len,yes⟩ := Outcome.complete ok (e.mp h)
    exact ⟨wordBits word,by rw [(bits _).2]; exact Nat.mul_le_mul_left 2 len,
      by rw [verify,(bits _).1]; exact yes⟩
  · exact fun ⟨_,_,yes⟩ => verify_sound hu hv hn yes

#print axioms normal_iff
#print axioms ready
#print axioms calculate_spec
#print axioms correct
#print axioms kernel_spec
#print axioms verify_sound
#print axioms verify_iff
end PalletLoading.Waste
