import CellAxis
import CellProduct

/-!
The interior compatibility equation uses four comparisons, but can
be enforced by binary clauses. This proof treats arbitrary side
functions, provided that we impose both count identities, all
addressed dummy tests and the perpendicular pins.
-/
namespace PalletLoading.Cells

variable {ι : Type*} {x y : Axis ι} {c : ℕ} {w z : Assignment ι}

/-- The X-axis reads the bottom and top choices. The Y-axis reads the
left and right choices. t=false is the first orientation. -/
def Probe (x y : Axis ι) (c : ℕ) (z : Assignment ι) : Prop :=
  joint (x.slot false z) (y.slot false z) + joint (x.slot true z) (y.slot true z) + c =
    y.value z false + x.value z false

structure Pass (x y : Axis ι) (c : ℕ) (z : Assignment ι) : Prop where
  first : x.Valid y z
  second : y.Valid x z
  product : Probe x y c z

theorem Pass.flip (p : Pass x y c z) : Pass y x c z where
  first := p.second
  second := p.first
  product := by
    simpa only [Probe,joint,Nat.mul_comm,Nat.add_comm] using p.product

theorem Pass.move (p : Pass x y c w) (hx : x.Same w z) (hy : y.Same w z) :
    Pass x y c z where
  first := p.first.exchange hx
  second := p.second.exchange hy
  product := by
    simpa only [Probe,hx.slot_eq,hy.slot_eq,hx.value_eq,hy.value_eq] using p.product

theorem pass_both (h : Hull (Pass x y c) z) (busy : x.BothVary y) :
    Pass x y c z := by
  by_cases pair : y.BothVary x
  · obtain ⟨s,hs⟩ := busy.wall pair
    obtain ⟨t,ht⟩ := pair.wall busy
    obtain ⟨w,hw,e,f⟩ := h.match_pair (x.side (!s)) (y.side (!t))
    exact hw.move (Axis.same_of_one_fixed hs e) (Axis.same_of_one_fixed ht f)
  · unfold Axis.BothVary at pair
    obtain ⟨t,ht⟩ := not_forall.mp pair
    have ht := not_not.mp ht
    obtain ⟨w,hw,e⟩ := x.pair_match h
    have byz := Axis.binary_valid y x z (h.weaken fun _ p => p.second)
    have f := busy.fixed ht false w z hw.second byz
    have g := busy.fixed ht true w z hw.second byz
    refine ⟨hw.first.exchange e,byz,?_⟩
    simpa only [Probe,f,g,e.slot_eq,e.value_eq,busy.constant w z] using hw.product

/-- To apply the four inequalities, absorb the fixed factors into
u, v and c₀. -/
def offset (a : Axis ι) (t : Bool) (z : Assignment ι) : ℕ :=
  (a.slot t z).toNat + a.charge

def addCorner (x y : Axis ι) (t : Bool) (c : ℕ) (z : Assignment ι) : ℕ :=
  joint (x.slot t z) (y.slot t z) + c

theorem shift_count (p : x.Valid y z) (t : Bool) :
    (x.slot (!t) z).toNat + offset x t z = x.value z false + x.value z true := by
  have e := p.count
  unfold offset
  cases t <;> simp only [Bool.not_true,Bool.not_false] <;> omega

theorem probe_four (p : x.Valid y z) (q : y.Valid x z) (t : Bool) (c : ℕ) :
    Probe x y c z ↔
    addCorner x y t c z ≤ y.value z false + x.value z false ∧
    y.value z false + offset x t z ≤ addCorner x y t c z + x.value z true ∧
    x.value z false + offset y t z ≤ addCorner x y t c z + y.value z true ∧
    x.value z true + y.value z true + addCorner x y t c z ≤ offset x t z + offset y t z + 1 := by
  rw [← four_tests (c:=addCorner x y t c z) (shift_count p t) (shift_count q t)]
  unfold Probe addCorner
  cases t <;> simp only [Bool.not_true,Bool.not_false] <;> omega

theorem pass_matched (h : Hull (Pass x y c) z) {t : Bool}
    (hx : x.Fixed y t) (hy : y.Fixed x t) : Pass x y c z := by
  have p := Axis.binary_valid x y z (h.weaken fun _ a => a.first)
  have q := Axis.binary_valid y x z (h.weaken fun _ a => a.second)
  have readPair (s r : Bool) :
      ∃ w, Probe x y c w ∧ x.Valid y w ∧ y.Valid x w ∧
        x.value w s = x.value z s ∧ y.value w r = y.value z r ∧
        addCorner x y t c w = addCorner x y t c z ∧
        offset x t w = offset x t z ∧ offset y t w = offset y t z := by
    obtain ⟨w,hw,e,f⟩ := h.match_pair (x.side s) (y.side r)
    have i := hx w z hw.first p
    have j := hy w z hw.second q
    refine ⟨w,hw.product,hw.first,hw.second,?_,?_,?_,?_,?_⟩
    · simp only [Axis.value,Axis.flag,Axis.pick,e]
    · simp only [Axis.value,Axis.flag,Axis.pick,f]
    · simp only [addCorner,i,j]
    · simp only [offset,i]
    · simp only [offset,j]
  refine ⟨p,q,(probe_four p q t c).mpr ⟨?_,?_,?_,?_⟩⟩
  · obtain ⟨_,hw,i,j,e,f,g,_⟩ := readPair false false
    simpa only [e,f,g] using ((probe_four i j t c).mp hw).1
  · obtain ⟨_,hw,i,j,e,f,g,k,_⟩ := readPair true false
    simpa only [e,f,g,k] using ((probe_four i j t c).mp hw).2.1
  · obtain ⟨_,hw,i,j,e,f,g,_,k⟩ := readPair false true
    simpa only [e,f,g,k] using ((probe_four i j t c).mp hw).2.2.1
  · obtain ⟨_,hw,i,j,e,f,g,k,m⟩ := readPair true true
    simpa only [e,f,g,k,m] using ((probe_four i j t c).mp hw).2.2.2

theorem pass_crossed (h : Hull (Pass x y c) z)
    (hx : x.Fixed y true) (hy : y.Fixed x false) : Pass x y c z := by
  have p := Axis.binary_valid x y z (h.weaken fun _ a => a.first)
  have q := Axis.binary_valid y x z (h.weaken fun _ a => a.second)
  obtain ⟨w,hw,e,f⟩ := h.match_pair (x.side (y.slot false z)) (y.side (x.slot true z))
  have i := hx w z hw.first p
  have j := hy w z hw.second q
  refine ⟨p,q,?_⟩
  apply crossed (p:=x.value z) (q:=y.value z) (p':=x.value w) (q':=y.value w)
    (x:=x.slot false z) (x':=x.slot false w) (y:=y.slot true z) (y':=y.slot true w)
    (xf:=x.slot true z) (yf:=y.slot false z) (u:=offset x true z) (v:=offset y false z)
    (c:=c)
  · exact shift_count p true
  · exact shift_count q false
  · simpa only [offset,i] using shift_count hw.first true
  · simpa only [offset,j] using shift_count hw.second false
  · simp only [Axis.value,Axis.flag,Axis.pick,e]
  · simp only [Axis.value,Axis.flag,Axis.pick,f]
  · simpa only [Probe,i,j] using hw.product

theorem binary_probe (x y : Axis ι) (c : ℕ) : Binary (Pass x y c) := by
  intro z h
  have g : Hull (Pass y x c) z := h.weaken fun _ a => a.flip
  by_cases first : x.BothVary y
  · exact pass_both h first
  by_cases second : y.BothVary x
  · exact (pass_both g second).flip
  unfold Axis.BothVary at first second
  obtain ⟨i,hi⟩ := not_forall.mp first
  obtain ⟨j,hj⟩ := not_forall.mp second
  have hi := not_not.mp hi
  have hj := not_not.mp hj
  cases i <;> cases j
  · exact pass_matched h hi hj
  · exact (pass_crossed g hj hi).flip
  · exact pass_crossed h hi hj
  · exact pass_matched h hi hj

end PalletLoading.Cells
