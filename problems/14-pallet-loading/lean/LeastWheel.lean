import LeastTransfer
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.BigOperators.Fin

/-! Four corner grids. Write k = h - 1. Every request in the family
has the same two fitting profiles as the board with sides h and h+1.
The minimum waste is one even when the given waste is very large. -/
namespace PalletLoading.Least.Wheel
open AxisChange Grids

def price (k : ℕ) (u : Dir) := (k+1)*u.x+k*u.y

def square (k : ℕ) (u : Dir) : Instance := ⟨price k u,price k u,u⟩

def basic (k : ℕ) : Dir := ⟨k+1,k+2⟩

def pieces (k : ℕ) := 4*(k+1)*k

structure Model (k : ℕ) (u : Dir) : Prop where
  positive : Positive u
  gap : u.x < u.y
  room : k*u.y < (k+1)*u.x

variable {k m i j : ℕ} {u : Dir}

theorem base (k : ℕ) : Model k (basic k) := by
  refine ⟨⟨by simp [basic],by simp [basic]⟩,by simp [basic],?_⟩
  simp only [basic]
  nlinarith

theorem profile (z : Model k u) (i j : ℕ) :
    value u i j ≤ price k u ↔ i+j ≤ 2*k ∨ (i+j = 2*k+1 ∧ j ≤ k) := by
  have gap := z.gap
  have room := z.room
  unfold value price
  rcases lt_trichotomy (i+j) (2*k+1) with few|same|many
  · have h : i+j ≤ 2*k := by omega
    have a := Nat.mul_le_mul_left i gap.le
    have b := Nat.mul_le_mul_right u.y h
    exact iff_of_true (by nlinarith only [a,b,room]) (Or.inl h)
  · have si := congrArg (fun t => t*u.x) same
    dsimp only at si
    constructor
    · intro fits
      refine Or.inr ⟨same,?_⟩
      by_contra! bad
      have strict := Nat.mul_lt_mul_of_pos_left bad (Nat.sub_pos_of_lt gap)
      rw [Nat.sub_mul,Nat.sub_mul] at strict
      have a := Nat.mul_le_mul_right j gap.le
      have b := Nat.mul_le_mul_right k gap.le
      have h : u.y*k+u.x*j < u.y*j+u.x*k := by omega
      nlinarith only [si,fits,h]
    · intro bound
      have le : j ≤ k := by omega
      have h := Nat.mul_le_mul_left (u.y-u.x) le
      rw [Nat.sub_mul,Nat.sub_mul] at h
      have a := Nat.mul_le_mul_right j gap.le
      have b := Nat.mul_le_mul_right k gap.le
      have cmp : u.y*j+u.x*k ≤ u.y*k+u.x*j := by omega
      nlinarith only [si,cmp]
  · have h : 2*(k+1) ≤ i+j := by omega
    have a := Nat.mul_le_mul_left j gap.le
    have b := Nat.mul_le_mul_right u.x h
    exact iff_of_false (by nlinarith only [a,b,room]) (by omega)

theorem matching (z : Model k u) :
    Identical (square k u) (square k (basic k)) := by
  have e : Same u (basic k) (price k u) (price k (basic k)) :=
    fun i j => (profile z i j).trans (profile (base k) i j).symm
  exact ⟨e,e⟩

theorem lower (z : Model k u) {d : Dir} (ok : Permitted (square k u) d) :
    k+1 ≤ d.x ∧ k+2 ≤ d.y := by
  obtain ⟨_,A,_,e⟩ := ok
  have cmp (i j : ℕ) : value d i j ≤ A ↔ i+j ≤ 2*k ∨ (i+j = 2*k+1 ∧ j ≤ k) :=
    (e.1 i j).symm.trans (profile z i j)
  have fit := (cmp (k+1) k).mpr (by omega)
  have high := lt_of_not_ge (mt (cmp k (k+1)).mp (by omega))
  have far := lt_of_not_ge (mt (cmp (2*(k+1)) 0).mp (by omega))
  simp only [value] at fit high far
  have gap : d.x < d.y := by nlinarith only [fit,high]
  have room : k*d.y < (k+1)*d.x := by nlinarith only [fit,far]
  have bound := Nat.mul_le_mul_left k gap
  rw [Nat.mul_succ] at bound
  rw [Nat.succ_mul] at room
  omega

theorem center (z : Model k u) :
    least (square k u) = square k (basic k) := by
  let I := square k u
  have frame := parent_spec (show I.Ok from z.positive)
  have upper := frame.least ((matching z).permitted (base k).positive)
  have bound := lower z frame.center
  have eq : canonical I = basic k := by
    have x : (canonical I).x = k+1 := le_antisymm upper.1 bound.1
    have y : (canonical I).y = k+2 := le_antisymm upper.2 bound.2
    exact congrArg₂ Dir.mk x y
  have same := matching z
  have id : wall u (basic k) (price k u) = price k (basic k) := by
    refine le_antisymm ((Support.wall_iff z.positive.1 z.positive.2).mp same.1.fit) ?_
    exact support (i:=k+1) (j:=k) z.positive (basic k) le_rfl
  change tight I (canonical I) = _
  rw [eq]
  simp only [I,tight,square,id]

def four (k : ℕ) (u : Dir) (i : Fin 4) : Grid :=
  let X := (k+1)*u.x
  let Y := k*u.y
  match i.val with
  | 0 => ⟨0,0,k+1,k,true⟩
  | 1 => ⟨X,0,k,k+1,false⟩
  | 2 => ⟨Y,X,k+1,k,true⟩
  | _ => ⟨0,Y,k,k+1,false⟩

theorem arrangement (z : Model k u) : Layout (square k u) (four k u) (pieces k) := by
  have room := z.room
  refine ⟨?_,?_,?_⟩
  · intro i
    fin_cases i <;>
      simp [Within,block,square,four,price,Grid.width,Grid.height,size] <;> omega
  · intro i j ne
    fin_cases i <;> fin_cases j <;>
      simp [Apart,block,square,four,price,Grid.width,Grid.height,size] at ne ⊢ <;> omega
  · simp [Fin.sum_univ_succ,four,pieces]
    exact le_of_eq (by ring)

def sides (k m : ℕ) : Dir := ⟨m*(k+1)-1,m*(k+2)-1⟩

theorem gap_identity (k : ℕ) (p : 2 ≤ m) :
    (k+1)*(sides k m).x = k*(sides k m).y+(m-1) := by
  have a : (sides k m).x + 1 = m*(k+1) := Nat.sub_add_cancel
    (by nlinarith)
  have b : (sides k m).y + 1 = m*(k+2) := Nat.sub_add_cancel
    (by nlinarith)
  have q := congrArg (fun t => (k+1)*t) a
  have r := congrArg (fun t => k*t) b
  dsimp only at q r
  have e : (k+1)*(sides k m).x + 1 = k*(sides k m).y + m := by nlinarith only [q,r]
  omega

theorem model (k : ℕ) (p : 2 ≤ m) : Model k (sides k m) := by
  have gap := gap_identity k p
  have a : 0 < (sides k m).x := Nat.sub_pos_of_lt (by nlinarith)
  have b : (sides k m).x < (sides k m).y := by
    have h : m*(k+1)<m*(k+2) := by nlinarith
    have g : 0<m*(k+1) := by nlinarith
    simp only [sides]
    omega
  exact ⟨⟨a,a.trans b⟩,b,by omega⟩

theorem area (k : ℕ) (u : Dir) :
    waste (square k u) (pieces k) = (((k+1)*u.x:ℕ):ℤ) ^ 2 +
      ((k*u.y:ℕ):ℤ) ^ 2 - 2*((((k+1)*u.x:ℕ):ℤ))*((k*u.y:ℕ):ℤ) := by
  simp only [waste,square,price,pieces]
  push_cast
  ring

theorem primitive_sides (k : ℕ) (p : 2 ≤ m) :
    (sides k m).x.Coprime (sides k m).y := by
  have a : (sides k m).x + 1 = m*(k+1) := Nat.sub_add_cancel (by nlinarith)
  have b : (sides k m).y + 1 = m*(k+2) := Nat.sub_add_cancel (by nlinarith)
  have q := congrArg (fun t => (k+2)*t) a
  have r := congrArg (fun t => (k+1)*t) b
  dsimp only at q r
  have det : Neighbors (basic k) (sides k m) := by
    simp only [Neighbors,basic]
    nlinarith only [q,r]
  exact det.primitive

theorem family (k : ℕ) (p : 2 ≤ m) :
    let I := square k (sides k m)
    I.Packs (pieces k) ∧ waste I (pieces k) = ((m-1:ℕ):ℤ)^2 ∧
      least I = square k (basic k) ∧ waste (least I) (pieces k) = 1 := by
  have z := model k p
  refine ⟨layout_sound z.positive (arrangement z),?_,center z,?_⟩
  · rw [area,gap_identity k p,Nat.cast_add]
    ring
  · rw [center z,area]
    simp only [basic]
    push_cast
    ring

theorem fixed_bits (pos : 0 < k) (p : 2 ≤ m) :
    let u := sides k m
    let D := price k u
    let n := pieces k
    u.x.Coprime u.y ∧
    RealPacks D D u.x u.y n ∧
    (∃ code : Marked.Serial.Data, code.length ≤ 28230 ∧
      marked D D u.x u.y n code = true) := by
  let u := sides k m
  let D := price k u
  let n := pieces k
  have z : Model k u := model k p
  have cop : u.x.Coprime u.y := primitive_sides k p
  have eq : normalized D D u.x u.y = square k u := by
    unfold normalized
    dsimp only
    rw [cop.gcd_eq_one,Nat.div_one,Nat.div_one,Nat.div_one,min_eq_left z.gap.le,
      max_eq_right z.gap.le]
    rfl
  obtain ⟨fit,_,_,one⟩ := family k p
  have hn : 0 < pieces k := by
    unfold pieces
    exact Nat.mul_pos (Nat.mul_pos (by decide) (by omega)) pos
  have pack : RealPacks D D u.x u.y n := fit
  obtain ⟨code,bound,ok⟩ := (marked_iff z.positive.1 z.positive.2 hn).mp pack
  have K : restricted (PalletLoading.Least.center D D u.x u.y) n = 1 := by
    unfold restricted PalletLoading.Least.center
    rw [eq,one]
    decide
  change code.length ≤ 28230 * (restricted (PalletLoading.Least.center D D u.x u.y) n)^3 at bound
  rw [K,one_pow,mul_one] at bound
  exact ⟨cop,pack,code,bound,ok⟩

#print axioms fixed_bits
#print axioms profile
#print axioms center
#print axioms arrangement
#print axioms family
end PalletLoading.Least.Wheel
