import SixResidues
import SixOrbit
import Nine

namespace Legendre.Six

def a (x : ZMod 9 → ℤ) : Tri := (x 0,x 3,x 6)
def b (x : ZMod 9 → ℤ) : Tri := (x 1,x 4,x 7)
def c (x : ZMod 9 → ℤ) : Tri := (x 2,x 5,x 8)
def totals (x : ZMod 9 → ℤ) : Tri := (mass (a x), mass (b x), mass (c x))
def tuple3 (x : ZMod 3 → ℤ) : Tri := (x 0,x 1,x 2)

theorem totals_eq (x : ZMod 333 → ℤ) :
    totals (project Nine.π x) = tuple3 (project modThree (project p111 x)) := by
  rw [← Nine.link, tuple3, Nine.column0, Nine.column1, Nine.column2]
  rfl

theorem three_mass (x : ZMod 3 → ℤ) : mass (tuple3 x) = ∑ i, x i := (sum3 x).symm
theorem three_energy (x : ZMod 3 → ℤ) : energy (tuple3 x) = corr x 0 := by
  simp [energy, tuple3, energy3, sq]

theorem cert111 {x : ZMod 111 → ℤ} (hx : (∑ i, x i) = 1 ∧ ∀ i, Sign3 (x i))
    (f : Fixed x 64) (e : corr (project modThree x) 0 ≤ 446) :
    certificate (tuple3 (project modThree x)) := by
  have step : ∀ i, good (project modThree x i) := N111.residue f hx.2
  exact scan3_apply (step 0) (step 1) (step 2)
    ((three_mass _).trans ((project_sum ..).trans hx.1)) ((three_energy _).trans_le e)

theorem split3 {x y : ZMod 333 → ℤ} (h : IsPair x y)
    (fx : Fixed (project p111 x) 64) (fy : Fixed (project p111 y) 64) :
    let p := totals (project Nine.π x)
    let q := totals (project Nine.π y)
    (p ∈ low ∧ q ∈ high) ∨ (p ∈ high ∧ q ∈ low) := by
  dsimp only
  rw [totals_eq, totals_eq]
  have proj := necessary111 h
  have ee := relEnergy proj
  have nn : ∀ t : ZMod 3 → ℤ, 0 ≤ corr t 0 := by
    intro t
    rw [energy3]
    nlinarith [mul_self_nonneg (t 0),mul_self_nonneg (t 1),mul_self_nonneg (t 2)]
  refine classify (cert111 (proj.1 _ (by simp)) fx ?_) (cert111 (proj.1 _ (by simp)) fy ?_) ?_
  · linarith [nn (project modThree (project p111 y))]
  · linarith [nn (project modThree (project p111 x))]
  · rw [three_energy,three_energy,ee]

theorem lag0 (x : ZMod 9 → ℤ) :
    corr x 0 = energy (a x) + energy (b x) + energy (c x) := by
  rw [corr,Nine.sum9]
  simp only [add_zero, energy, sq,a,b,c]
  ring

theorem lag1 (x : ZMod 9 → ℤ) :
    corr x 1 = one (a x) (b x) (c x) := by
  rw [corr,Nine.sum9]
  simp only [show (0 : ZMod 9) + 1 = 1 by decide,
             show (1 : ZMod 9) + 1 = 2 by decide,
             show (2 : ZMod 9) + 1 = 3 by decide,
             show (3 : ZMod 9) + 1 = 4 by decide,
             show (4 : ZMod 9) + 1 = 5 by decide,
             show (5 : ZMod 9) + 1 = 6 by decide,
             show (6 : ZMod 9) + 1 = 7 by decide,
             show (7 : ZMod 9) + 1 = 8 by decide,
             show (8 : ZMod 9) + 1 = 0 by decide,
             one,dot,rot,a,b,c]
  ring

theorem lag2 (x : ZMod 9 → ℤ) :
    corr x 2 = two (a x) (b x) (c x) := by
  rw [corr,Nine.sum9]
  simp only [show (0 : ZMod 9) + 2 = 2 by decide,
             show (1 : ZMod 9) + 2 = 3 by decide,
             show (2 : ZMod 9) + 2 = 4 by decide,
             show (3 : ZMod 9) + 2 = 5 by decide,
             show (4 : ZMod 9) + 2 = 6 by decide,
             show (5 : ZMod 9) + 2 = 7 by decide,
             show (6 : ZMod 9) + 2 = 8 by decide,
             show (7 : ZMod 9) + 2 = 0 by decide,
             show (8 : ZMod 9) + 2 = 1 by decide,
             two,dot,rot,a,b,c]
  ring

def colOK (x : ZMod 9 → ℤ) : Prop := allowed (a x) ∧ allowed (b x) ∧ allowed (c x)

theorem col_ok {x : ZMod 333 → ℤ} (f : Fixed x 64) (sign : ∀ i, x i = 1 ∨ x i = -1) :
    colOK (project Nine.π x) := by
  have e : ∀ i, signRes (project Nine.π x i) := N333.residue f sign
  exact ⟨⟨e 0,e 3,e 6⟩,⟨e 1,e 4,e 7⟩,⟨e 2,e 5,e 8⟩⟩

def ready (x : ZMod 9 → ℤ) : Prop :=
  a x ∈ cols (mass (a x)) ∧ b x ∈ cols (mass (b x)) ∧ c x ∈ cols (mass (c x))

theorem lower {x : ZMod 9 → ℤ} (h : colOK x)
    (t : totals x ∈ low ∨ totals x ∈ high) : 249 ≤ corr x 0 := by
  have e : lb (mass (a x)) + lb (mass (b x)) + lb (mass (c x)) = 249 := lb_row t
  rw [lag0]
  linarith [min_col h.1,min_col h.2.1,min_col h.2.2]

theorem prepare {x : ZMod 9 → ℤ} (h : colOK x)
    (t : totals x ∈ low ∨ totals x ∈ high) (n : corr x 0 ≤ 345) : ready x := by
  have row : lb (mass (a x)) + lb (mass (b x)) + lb (mass (c x)) = 249 := lb_row t
  have each : ∀ i, lb i ≤ 123 := by intro i; unfold lb; split <;> decide
  have v : mass (a x) ∈ sums ∧ mass (b x) ∈ sums ∧ mass (c x) ∈ sums := by
    rcases t with t|t
    · have p := shapes low (.inl rfl) _ t
      exact ⟨p.1,p.2.1,p.2.2.1⟩
    · have p := shapes high (.inr rfl) _ t
      exact ⟨p.1,p.2.1,p.2.2.1⟩
  rw [lag0] at n
  refine ⟨get_col h.1 v.1 ?_,get_col h.2.1 v.2.1 ?_,get_col h.2.2 v.2.2 ?_⟩
  · linarith [each (mass (a x)),min_col h.2.1,min_col h.2.2]
  · linarith [each (mass (b x)),min_col h.1,min_col h.2.2]
  · linarith [each (mass (c x)),min_col h.1,min_col h.2.1]

theorem use_test {x : ZMod 9 → ℤ} (r : ready x) (pred : ℤ → ℤ → Bool)
    (h : test (totals x) pred = true) : pred (corr x 1) (corr x 2) = true := by
  rw [lag1,lag2]
  exact List.all_eq_true.mp
    (List.all_eq_true.mp (List.all_eq_true.mp h _ r.1) _ r.2.1) _ r.2.2

theorem contradiction {x y : ZMod 9 → ℤ}
    (hx : colOK x) (hy : colOK y) (l : totals x ∈ low) (k : totals y ∈ high)
    (e : corr x 0 + corr y 0 = 594) (u : corr x 1 + corr y 1 = -74)
    (v : corr x 2 + corr y 2 = -74) : False := by
  have rx := prepare hx (.inl l) (by linarith [lower hy (.inr k)])
  have ry := prepare hy (.inr k) (by linarith [lower hx (.inl l)])
  have pos : accepts (corr x 1) (corr x 2) := of_decide_eq_true
    (use_test rx (fun i j => decide (accepts i j)) (List.all_eq_true.mp checkLow _ l))
  have neg : ¬ accepts (-74-corr y 1) (-74-corr y 2) := of_decide_eq_true
    (use_test ry (fun i j => decide (¬ accepts (-74-i) (-74-j)))
      (List.all_eq_true.mp checkHigh _ k))
  rw [show corr x 1 = -74-corr y 1 by omega, show corr x 2 = -74-corr y 2 by omega] at pos
  exact neg pos

set_option maxRecDepth 6000 in
set_option maxHeartbeats 3000000 in
theorem candidates : ∀ u : ZMod 333, cut111 u = 64 →
    u=64 ∨ cut9 u=4 ∨ cut9 u=7 := by decide

/-- All three lifts of the order-six subgroup at length 111. -/
theorem noCommonSix {x y : ZMod 333 → ℤ} {u : ZMod 333}
    (h : IsPair x y) (hu : IsUnit u) (f : Common x y u) (p : cut111 u = 64) : False := by
  have fx := projFixed cut111 hu f.1
  have fy := projFixed cut111 hu f.2
  rw [p] at fx fy
  have types := split3 h fx fy
  let X := project Nine.π x
  let Y := project Nine.π y
  rcases candidates u p with eq | eq
  · subst u
    have hx := col_ok f.1 (fun i => (h.1 i).1)
    have hy := col_ok f.2 (fun i => (h.1 i).2)
    have e : corr X 0 + corr Y 0 = 594 := Nine.pair h 0
    have r : corr X 1 + corr Y 1 = -74 := Nine.pair h 1
    have s : corr X 2 + corr Y 2 = -74 := Nine.pair h 2
    rcases types with ⟨l,k⟩|⟨l,k⟩
    · exact contradiction hx hy l k e r s
    · exact contradiction hy hx k l ((add_comm ..).trans e)
        ((add_comm ..).trans r) ((add_comm ..).trans s)
  · have both := Nine.repeated (cut9 u) eq (projFixed cut9 hu f.1)
    change project Nine.ρ X 1 % 3 = 0 ∧ project Nine.ρ X 2 % 3 = 0 at both
    rw [Nine.column1,Nine.column2] at both
    have either : (totals X).2.1%3 ≠ 0 ∨ (totals X).2.2%3 ≠ 0 := by
      rcases types with ⟨l,_⟩|⟨l,_⟩
      · exact (shapes low (.inl rfl) _ l).2.2.2
      · exact (shapes high (.inr rfl) _ l).2.2.2
    exact either.elim (fun z => z both.1) (fun z => z both.2)

end Legendre.Six
