import Rows
import Masks

namespace Seven
open Tint
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 20000

structure Palette where
  n : Nat
  ad : Nat
  nh : Nat
  adh : Nat

def Palette.ok (p : Palette) := p.nh = halo p.n ∧ p.adh = halo p.ad

def Palette.base (p : Palette) (x : Nat) : Tint :=
  if x < P then
    if p.n.testBit x then e else if p.ad.testBit x then o else star
  else star

def Palette.side (p : Palette) (x : Nat) : Tint :=
  if x < P then
    if p.nh.testBit x then (if p.adh.testBit x then star else e) else o
  else star

theorem Palette.compatible {p : Palette} (hp : p.ok) (x y : Nat)
    (h : Near x y) : Match (p.side x) (p.base y) := by
  unfold side base
  by_cases hx : x<P
  · by_cases hy : y<P
    · rw [ite_eq_left hx,ite_eq_left hy]
      by_cases ny : p.n.testBit y
      · have hit := contact hy hx ny (near_sym h)
        rw [hp.1,ite_eq_left hit,ite_eq_left ny]
        split <;> simp [Match]
      · rw [ite_eq_right ny]
        by_cases ay : p.ad.testBit y
        · have hit := contact hy hx ay (near_sym h)
          rw [ite_eq_left ay,hp.2,ite_eq_left hit]
          split <;> simp [Match]
        · rw [ite_eq_right ay]
          exact Or.inr (Or.inl rfl)
    · rw [ite_eq_right hy]
      exact Or.inr (Or.inl rfl)
  · rw [ite_eq_right hx]
    exact Or.inl rfl

/-- Points are stored as strictly increasing 15-bit entries. A containing
    bitset suffices for the two types of geometric exclusion. -/
structure Factor where
  points : Nat
  body : Nat
  zone : Nat
  prof : Profile

def Factor.atPos (f : Factor) (i : Nat) :=
  (f.points >>> (15*i)) &&& 32767
def Factor.words (f : Factor) : Book :=
  (List.range f.prof.size).map (fun i => [f.atPos i])
def Factor.test (f : Factor) (i : Nat) : Bool :=
  let x := f.atPos i
  decide (x < P) && f.body.testBit x && (Nat.beq i 0 || decide (f.atPos (i-1) < x))

def Factor.ok (p : Palette) (f : Factor) : Bool :=
  Nat.beq f.zone (halo f.body) &&
  Nat.beq (f.body &&& punctured f.body 5) 0 &&
  (List.range' 0 f.prof.size).all f.test &&
  decide (sums (fun i => atom (p.side (f.atPos i))) 0 f.prof.size = f.prof)

theorem Factor.contains {f : Factor} {p} (h : f.ok p = true)
    {u} (hu : u ∈ f.words) :
    ∃ x, u=[x] ∧ x<P ∧ f.body.testBit x = true := by
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hu
  simp only [ok,Bool.and_eq_true] at h
  have good := from_zero (holds_of_all h.1.2) i (List.mem_range.mp hi)
  simp only [test,Bool.and_eq_true,decide_eq_true_eq] at good
  exact ⟨_,rfl,good.1⟩

theorem Factor.score_ok {f : Factor} {p} (h : f.ok p = true) :
    score p.side f.words = f.prof := by
  simp only [ok,Bool.and_eq_true,decide_eq_true_eq] at h
  have eq : f.words = many f.prof.size (fun i => [[f.atPos i]]) := by
    unfold Factor.words many
    generalize List.range f.prof.size = is
    induction is with
    | nil => rfl
    | cons a t ih => simp only [List.map_cons, List.flatMap_cons, List.singleton_append, ih]
  rw [eq]
  apply Eq.trans _ h.2
  apply score_many
  intro i _
  simp [score,shade_single,plus,zero]

theorem Factor.valid {f : Factor} {p} (h : f.ok p = true) :
    Valid 1 f.words := by
  simp only [ok,Bool.and_eq_true,Nat.beq_eq] at h
  have good := from_zero (holds_of_all h.1.2)
  simp only [test,Bool.and_eq_true,decide_eq_true_eq,Bool.or_eq_true,Nat.beq_eq] at good
  have inc : ∀ i j, i<j → j<f.prof.size → f.atPos i < f.atPos j := by
    intro i j ij hj
    induction j with
    | zero => omega
    | succ j ih =>
      have step := (good _ hj).2.resolve_left (by omega)
      rw [Nat.succ_sub_one] at step
      by_cases eq : i=j
      · rwa [eq]
      · exact Nat.lt_trans (ih (by omega) (by omega)) step
  constructor
  · intro u hu
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hu
    rfl
  · apply List.pairwise_map.mpr
    apply List.pairwise_iff_getElem.mpr
    intro i j hi hj ij near
    rw [List.length_range] at hi hj
    simp only [List.getElem_range,Close] at near
    exact disjoint h.1.1.2 (good _ hj).1.2
      (reached (good _ hi).1.1 (good _ hj).1.1 (good _ hi).1.2 near.1
        (Nat.ne_of_gt (inc _ _ ij hj)))

def Factor.sep (a b : Factor) : Bool := Nat.beq (a.zone &&& b.body) 0

theorem Factor.cross {p} {a b : Factor} (ha : a.ok p = true) (hb : b.ok p = true)
    (h : a.sep b = true) : Cross a.words b.words := by
  intro x hx y hy ne
  obtain ⟨u,rfl,hu,mu⟩ := contains ha hx
  obtain ⟨v,rfl,hv,mv⟩ := contains hb hy
  simp only [ok,Bool.and_eq_true,Nat.beq_eq] at ha
  simp only [sep,Nat.beq_eq,ha.1.1.1] at h
  exact disjoint h (contact hu hv mu ne.1) mv

def factors (n : Nat) (fs : Nat → Factor) : Catalog :=
  ⟨n,fun i => (fs i).prof,fun i j => (fs i).sep (fs j)⟩

theorem factors_ok {n p fs} (h : ∀ i<n, Factor.ok p (fs i) = true) :
    (factors n fs).sound p.side 1 (fun i => (fs i).words) :=
  fun i hi => ⟨Factor.valid (h i hi),Factor.score_ok (h i hi),
    fun j hj => Factor.cross (h i hi) (h j hj)⟩

theorem Factor.has {f : Factor} {c : Paint} {a}
    (h : (List.range' 0 f.prof.size).all
      (fun i => decide (c (f.atPos i) = a)) = true) :
    Has c a f.words := by
  right
  intro x hx
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
  rw [shade_single]
  exact of_decide_eq_true (from_zero (holds_of_all h) i (List.mem_range.mp hi))

end Seven
