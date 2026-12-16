import StampReduction
import Endpoints

/-!
The strip in flat indices. One slot is reserved for each sign of each
variable. A sign with no occurrences has an empty right side, so its
test is vacuous. This version removes the need to rank distinct signed
names and has the same quadratic size bound.
-/

namespace ThreeRows.Encoding
open Stamps Transmission

variable {t l : Nat}

def z (t : Nat) := 10*t
def total (t l : Nat) := 10*t + 1 + 14*l
def amount (t l : Nat) := 3*t + l + 1
def V (i : Fin t) (x : Nat) := 10*i.val + x
def C (t : Nat) (j : Fin l) (x : Nat) := z t + 1 + 14*j.val + x

inductive Tag (t l : Nat)
  | var (i : Fin t)
  | clause (j : Fin l)
  | divider
  | occurrence (i : Fin t) (b : Bool)

def number : Tag t l → Nat
  | .var i => i.val
  | .clause j => t+j.val
  | .divider => t+l
  | .occurrence i b => t+l+1+2*i.val+b.toNat

theorem num_occ (i : Fin t) (b : Bool) :
    t+l < number (Tag.occurrence (l := l) i b) ∧
    number (Tag.occurrence (l := l) i b) < amount t l := by
  cases b <;> simp [number,amount] <;> omega

theorem num_bound (a : Tag t l) : number a < amount t l := by
  cases a with
  | occurrence i b => exact (num_occ i b).2
  | _ => simp [amount,number]; omega

theorem num_inj (a b : Tag t l) (eq : number a = number b) : a = b := by
  cases a with
  | var i =>
    cases b with
    | occurrence j y => cases y <;> simp [number] at eq <;> omega
    | _ => simp_all [number, Fin.ext_iff] <;> omega
  | clause i =>
    cases b with
    | occurrence j y => cases y <;> simp [number] at eq <;> omega
    | _ => simp_all [number, Fin.ext_iff] <;> omega
  | divider =>
    cases b with
    | occurrence j y => cases y <;> simp [number] at eq <;> omega
    | _ => simp_all [number] <;> omega
  | occurrence i x =>
    cases b with
    | occurrence j y => cases x <;> cases y <;> simp [number, Fin.ext_iff] at eq ⊢ <;> omega
    | _ => cases x <;> simp [number] at eq <;> omega

def Left : Tag t l → Nat → Prop
  | .var i, v => v = V i 0
  | .clause j, v => ∃ x, 0 < x ∧ x < 14 ∧ v = C t j x
  | .divider, v => ∃ j : Fin l, v = C t j 11
  | .occurrence i b, v => v = V i (mark b)

def Right (f : Formula t l) : Tag t l → Nat → Prop
  | .var i, v => ∃ x, 0 < x ∧ x < 10 ∧ v = V i x
  | .clause j, v => v = C t j 0
  | .divider, v => ∃ i : Fin t, v = V i 7
  | .occurrence i b, v =>
      ∃ j : Fin l, ∃ a : Fin 3, f.name j a = i ∧ f.positive j a = b ∧ v = C t j (signal a.val)

theorem vbound (i : Fin t) {x : Nat} (hx : x < 10) : V i x < z t := by unfold V z; omega
theorem cbound (t : Nat) (j : Fin l) {x : Nat} (hx : x < 14) :
    z t < C t j x ∧ C t j x < total t l := by unfold C z total; omega
theorem mark_bound (b : Bool) : mark b < 10 := by cases b <;> decide
theorem sig_bound (j : Fin 3) : signal j.val < 14 := by unfold signal; omega

theorem disjoint (f : Formula t l) (k : Tag t l) (m : Nat)
    (x : Left k m) (y : Right f k m) : False := by
  cases k with
  | var i =>
    obtain ⟨u,hu,_,eq⟩ := y
    simp only [Left,V] at x; unfold V at eq; omega
  | clause j =>
    obtain ⟨u,hu,_,eq⟩ := x
    simp only [Right,C] at y; unfold C at eq; omega
  | divider =>
    obtain ⟨j,hj⟩ := x
    obtain ⟨i,hi⟩ := y
    have := vbound i (x := 7) (by decide)
    have := (cbound t j (x := 11) (by decide)).1
    omega
  | occurrence i b =>
    obtain ⟨j,a,_,_,eq⟩ := y
    have vx := vbound i (mark_bound b)
    have cy := (cbound t j (sig_bound a)).1
    change m = V i (mark b) at x
    omega

private instance decFinExists {n} (P : Fin n → Prop) [DecidablePred P] :
    Decidable (∃ i, P i) :=
  decidable_of_iff ((List.finRange n).any (fun i => decide (P i)) = true) (by
    have mem (i : Fin n) : i ∈ List.finRange n := List.mem_ofFn.mpr ⟨i,rfl⟩
    simp [mem])

/-- All quantified tests in the compiler have explicit finite search spaces. -/
private instance decTagExists (P : Tag t l → Prop) [DecidablePred P] :
    Decidable (∃ a, P a) :=
  decidable_of_iff ((∃ i, P (.var i)) ∨ (∃ j, P (.clause j)) ∨ P .divider ∨
      ∃ i, P (.occurrence i false) ∨ P (.occurrence i true)) (by
    constructor
    · rintro (⟨i,h⟩|⟨j,h⟩|h|⟨i,h|h⟩)
      · exact ⟨_,h⟩
      · exact ⟨_,h⟩
      · exact ⟨_,h⟩
      · exact ⟨_,h⟩
      · exact ⟨_,h⟩
    · rintro ⟨a,ha⟩
      cases a with
      | var i => exact .inl ⟨i,ha⟩
      | clause j => exact .inr (.inl ⟨j,ha⟩)
      | divider => exact .inr (.inr (.inl ha))
      | occurrence i b =>
        refine .inr (.inr (.inr ⟨i,?_⟩))
        cases b
        · exact .inl ha
        · exact .inr ha)

private instance decLeft (a : Tag t l) (v : Nat) : Decidable (Left a v) := by
  cases a with
  | clause j =>
    exact decidable_of_iff ((List.range 14).any (fun x => decide (0 < x ∧ v = C t j x)) = true)
      (by simp [Left,and_left_comm])
  | _ => simp only [Left]; infer_instance

private instance decRight (f : Formula t l) (a : Tag t l) (v : Nat) :
    Decidable (Right f a v) := by
  cases a with
  | var i =>
    exact decidable_of_iff ((List.range 10).any (fun x => decide (0 < x ∧ v = V i x)) = true)
      (by simp [Right,and_left_comm])
  | _ => simp only [Right]; infer_instance

def tile (f : Formula t l) (k v : Nat) : Letter := by
  exact if ∃ a : Tag t l, number a = k ∧ Left a v then .x
        else if ∃ a : Tag t l, number a = k ∧ Right f a v then .y else .z

theorem left_tile (f : Formula t l) (a : Tag t l) {x} (hx : Left a x) :
    tile f (number a) x = .x := by
  have h : ∃ k : Tag t l, number k = number a ∧ Left k x := ⟨a,rfl,hx⟩
  simp [tile,h]

theorem right_tile (f : Formula t l) (a : Tag t l) {y} (hy : Right f a y) :
    tile f (number a) y = .y := by
  have no : ¬ ∃ k : Tag t l, number k = number a ∧ Left k y := by
    rintro ⟨k,eq,hk⟩
    have := num_inj k a eq
    subst k
    exact disjoint f _ _ hk hy
  have yes : ∃ k : Tag t l, number k = number a ∧ Right f k y := ⟨a,rfl,hy⟩
  simp [tile,no,yes]

theorem tile_inv (f : Formula t l) {k x y} (hx : tile f k x = .x) (hy : tile f k y = .y) :
    ∃ a, Left a x ∧ Right f a y := by
  unfold tile at hx hy
  split at hx
  · rename_i hu
    obtain ⟨a,ha,ax⟩ := hu
    split at hy
    · contradiction
    · split at hy
      · rename_i hv
        obtain ⟨b,hb,by'⟩ := hv
        have := num_inj b a (hb.trans ha.symm)
        subst b
        exact ⟨a,ax,by'⟩
      · contradiction
  · split at hx <;> contradiction

def sign (k i : Nat) : Bool :=
  let w := if k == 2 then [1,0,0,1,1,0,1,1,0] else [1,0,0,1,1,0,0,1,1,0,1,1,0]
  w[i]! == 1

def step (k i : Nat) := direct i (i+1) (i%2) (sign k i)

theorem complete_edges {k : Nat} (h : k = 2 ∨ k = 3) :
    arrows k = (List.range (count k - 1)).map (step k) := by
  rcases h with rfl|rfl <;> decide +kernel

def east (t i : Nat) : Bool :=
  if i < z t then
    if i%10 = 9 then decide (i+1 < z t) else sign 2 (i%10)
  else if i = z t then true
  else
    let j := (i-z t-1)%14
    if j = 13 then false else !(sign 3 j)

def program (f : Formula t l) : Program :=
  ⟨total t l, amount t l, east t, tile f⟩

theorem partition {i} (bound : i < total t l) :
    i = z t ∨ (∃ u : Fin t, ∃ x, x < 10 ∧ i = V u x) ∨
      (∃ u : Fin l, ∃ x, x < 14 ∧ i = C t u x) := by
  unfold total at bound
  unfold V C z
  by_cases a : i = 10*t
  · exact .inl a
  by_cases b : i < 10*t
  · exact .inr (.inl ⟨⟨i/10,by omega⟩,i%10,by omega,by simp only; omega⟩)
  exact .inr (.inr ⟨⟨(i-10*t-1)/14,by omega⟩,(i-10*t-1)%14,by omega,
    by simp only; omega⟩)

end ThreeRows.Encoding
