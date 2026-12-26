import Prophet58.Regions

/-! Exact parameter bounds for the normalized cost. The last two
fields round D/M up and D/k down on a common lattice. -/
namespace Prophet58.Margin
open Ledger

structure Area where
  left : Band
  right : Band
  d : ℕ
  e : ℕ

def T : ℕ := 100000000
def Area.total (r : Area) := max r.left.total r.right.total

def same (x y : Band) : Bool :=
  decide (x.id = y.id) && decide (x.large = y.large) && decide (x.l = y.l) &&
    decide (x.h = y.h) && decide (x.a = y.a) && decide (x.b = y.b)

def Area.price (r : Area) : Bool :=
  decide (100000*T*T*r.total+(1500*r.e*r.e+10000*r.d*r.e+10300*r.d*r.d)*H ≤
    (15015*T*T+11750*T*r.e)*H)

def Area.fit (r : Area) : Bool :=
  let x := r.left
  if x.large then
    decide (0 < x.h) && decide (x.b ≤ 1000) &&
    (decide (x.b*T ≤ 1000*x.l*r.d) || decide (x.b*T*T ≤ 3001000*r.d*r.d)) &&
    decide (1000*x.h*r.e+x.b*T ≤ 1000*T)
  else
    decide (0 < x.a) && decide (0 < x.h) &&
    decide (x.h*T*T ≤ r.d*r.d*x.a*(x.h+x.a)) &&
    decide (r.e*r.e*x.h*(x.h+x.a) ≤ x.a*T*T)

def Area.test (r : Area) : Bool :=
  same r.left r.right && checkBand r.left && checkBand r.right &&
  decide (47*S ≤ 20000*r.left.gap) && decide (47*S ≤ 20000*r.right.gap) &&
  decide (r.d ≤ T) && r.price && r.fit

def controls (xs : List Area) : List Band := xs.map Area.left

def full (xs : List Area) : Bool :=
  xs.all Area.test &&
  (List.range 716).all (fun i => (controls xs).any (smallBand (i+5))) &&
  (List.range 66).all (fun i => through (i+24) (controls xs))

theorem tests {xs : List Area} (h : full xs = true) :
    (∀ r ∈ xs, r.test = true) ∧
    (∀ k, 5 ≤ k → k ≤ 720 → ∃ x ∈ controls xs, smallBand k x = true) ∧
    (∀ j, 24 ≤ j → j < 90 → 1000*min 3001 ((j+1)^2) ≤ 3001*reach j 0 (controls xs)) := by
  simp only [full,Bool.and_eq_true,List.all_eq_true,List.any_eq_true,
    List.mem_range,through,decide_eq_true_eq] at h
  refine ⟨h.1.1,?_,?_⟩
  · intro k l u
    have p := h.1.2 (k-5) (by omega)
    rw [Nat.sub_add_cancel l] at p
    exact p
  · intro j l u
    have p := h.2 (j-24) (by omega)
    rw [Nat.sub_add_cancel l] at p
    exact p

end Prophet58.Margin
