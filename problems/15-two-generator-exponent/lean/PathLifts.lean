import PolarForm
import Mathlib.Algebra.Group.Subgroup.Pointwise
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.Group.Conj

namespace AffineVoltage
open AffineRank PlaneReduction

/-- The right-regular base shifts with arbitrary group-valued voltages. -/
@[ext] structure Bundle (K : Type) where
  base : Q
  fiber : Q → K

namespace Bundle
variable {K : Type} [Group K]

instance : Group (Bundle K) where
  one := ⟨1,fun _ => 1⟩
  mul x y := ⟨x.base*y.base,fun g => x.fiber g * y.fiber (g*x.base)⟩
  inv x := ⟨x.base⁻¹,fun g => (x.fiber (g*x.base⁻¹))⁻¹⟩
  mul_assoc x y z := by
    apply Bundle.ext
    · exact mul_assoc _ _ _
    · funext g
      change (x.fiber g * y.fiber (g*x.base)) * z.fiber (g*(x.base*y.base)) =
        x.fiber g * (y.fiber (g*x.base) * z.fiber (g*x.base*y.base))
      rw [mul_assoc,mul_assoc g]
  one_mul x := by
    apply Bundle.ext
    · exact one_mul _
    · funext g
      change 1 * x.fiber (g*1) = _
      simp
  mul_one x := by
    apply Bundle.ext
    · exact mul_one _
    · funext g
      exact mul_one _
  inv_mul_cancel x := by
    apply Bundle.ext
    · exact inv_mul_cancel _
    · funext g
      exact inv_mul_cancel _

instance [Finite K] : Finite (Bundle K) :=
  Finite.of_injective (fun x : Bundle K => (x.base,x.fiber))
    (fun _ _ h => Bundle.ext (congrArg Prod.fst h) (congrArg Prod.snd h))

@[simp] theorem base_mul (x y : Bundle K) : (x*y).base = x.base*y.base := rfl
@[simp] theorem base_one : (1 : Bundle K).base = 1 := rfl
@[simp] theorem fiber_mul (x y : Bundle K) (g : Q) :
    (x*y).fiber g = x.fiber g * y.fiber (g*x.base) := rfl
@[simp] theorem fiber_one (g : Q) : (1 : Bundle K).fiber g = 1 := rfl
def proj : Bundle K →* Q where
  toFun := base
  map_one' := rfl
  map_mul' _ _ := rfl
@[simp] theorem base_pow (x : Bundle K) (n : ℕ) : (x^n).base = x.base^n := map_pow proj x n

theorem fiber_pow (x : Bundle K) (h : x.base = 1) (n : ℕ) (g : Q) :
    (x^n).fiber g = x.fiber g ^ n := by
  induction n with
  | zero => simp
  | succ n ih => simp [pow_succ,ih,h]

/-- Left translation by q takes g to g times the endpoint of x. -/
theorem fourth (x : Bundle K) (q g : Q) (eq : g*x.base = q*g) :
    (x^4).fiber g = (x.fiber g*x.fiber (q*g)) *
      (x.fiber (q^2*g)*x.fiber (q^2*(q*g))) := by
  have e2 : g*(x.base*x.base) = q^2*g := by
    rw [← mul_assoc,eq,mul_assoc,eq,pow_two,mul_assoc]
  rw [show (4 : ℕ)=2*2 by decide,pow_mul,pow_two,pow_two,
    fiber_mul,base_mul,fiber_mul,fiber_mul,eq,e2,mul_assoc (q^2),eq]
end Bundle

noncomputable section
variable {b : Coeff}

abbrev T (b : Coeff) := Label (form b)
abbrev W (b : Coeff) := Bundle (T b)

instance : Finite (T b) :=
  Finite.of_injective (fun x : T b => (x.bits,x.scalar))
    (fun _ _ h => Label.ext (congrArg Prod.fst h) (congrArg Prod.snd h))

def letter (j : Fin 3) : Q :=
  if j.val = 0 then ⟨(65,65),by change det 65 = 1; decide⟩ else
  if j.val = 1 then ⟨(0,45),by change det 45 = 1; decide⟩ else ⟨(0,47),by change det 47 = 1; decide⟩

def label (c : Scalar) (b : Coeff) (g : Q) (j : Fin 3) : T b :=
  ⟨unit (g,j), (c g j).val⟩

def generator (c : Scalar) (b : Coeff) (j : Fin 3) : W b :=
  ⟨letter j,fun g => label c b g j⟩

def generated (c : Scalar) (b : Coeff) : Subgroup (W b) :=
  Subgroup.closure (Set.range (generator c b))

def admissible (q : Q) : Prop := q^4 = 1 ∧ ¬good q

def linearCost (c : Scalar) (q g : Q) (j : Fin 3) : ZMod 4 :=
  (c g j + c (q*g) j) + (c (q^2*g) j + c (q^2*(q*g)) j)

def cost (c : Scalar) (b : Coeff) (q g : Q) (j : Fin 3) : ZMod 4 :=
  linearCost c q g j +
    pairCost (diag b (q^2) (g,j) + diag b (q^2) (q*g,j))

structure Valid (c : Scalar) (b : Coeff) (p : Q → Q → ZMod 4) : Prop where
  gradient : ∀ q : Q, admissible q → ∀ g j,
    cost c b q g j = p q (g*letter j) - p q g
  orbit : ∀ q : Q, admissible q → ∀ g, p q (q*g) = p q g

def weight (x : W b) (q g : Q) : ZMod 4 :=
  (low (x.fiber g).scalar + low (x.fiber (q*g)).scalar) +
  (low (x.fiber (q^2*g)).scalar + low (x.fiber (q^2*(q*g))).scalar)

def parity (x : W b) (q g : Q) : Bits J :=
  ((x.fiber g).bits + (x.fiber (q*g)).bits) +
  ((x.fiber (q^2*g)).bits + (x.fiber (q^2*(q*g))).bits)

private theorem low_mul (x y : T b) :
    low (x*y).scalar = low x.scalar + low y.scalar := by
  simpa using (path_coordinates [x,y]).2

private theorem bits_mul (x y : T b) : (x*y).bits = x.bits+y.bits := rfl

private theorem pair_add : ∀ x y, pairCost (x+y) = pairCost x + pairCost y := by decide
private theorem low_lift : ∀ z : ZMod 4, low (z.val : ZMod 8) = z := by decide

private theorem group_four {V : Type} [AddCommMonoid V] (a b c d x y z t : V) :
    ((a+x)+(b+y))+((c+z)+(d+t)) = ((a+b)+(c+d))+((x+y)+(z+t)) := by ac_rfl

private theorem group_pairs {V : Type} [AddCommMonoid V] (a b c d x y z t : V) :
    ((a+x)+(b+y))+((c+z)+(d+t)) = (x+z)+((y+t)+((a+b)+(c+d))) := by ac_rfl

theorem weight_mul (x : W b) (q g : Q) (c : Scalar) (j : Fin 3) :
    weight (x*generator c b j) q g = weight x q g + linearCost c q (g*x.base) j := by
  simp only [weight,linearCost,Bundle.fiber_mul,low_mul,generator,label,low_lift,
    mul_assoc]
  exact group_four _ _ _ _ _ _ _ _

theorem parity_mul (x : W b) (q g : Q) (c : Scalar) (j : Fin 3) :
    parity (x*generator c b j) q g = paired (q^2) (g*x.base,j) +
      (paired (q^2) (q*(g*x.base),j) + parity x q g) := by
  simp only [parity,paired,move,Bundle.fiber_mul,bits_mul,generator,label,mul_assoc]
  exact group_pairs _ _ _ _ _ _ _ _

/-- The list consists of the first two translates of each traversed edge.
Pairing it with the translate by q² gives the entire fourth-power parity. -/
def Travels (p : Q → Q → ZMod 4) (x : W b) : Prop :=
  ∀ q, admissible q → ∀ g, ∃ xs : List J,
    parity x q g = (xs.map (paired (q^2))).sum ∧
    weight x q g + pairCost (xs.map (diag b (q^2))).sum = p q (g*x.base) - p q g

theorem travels_one (p : Q → Q → ZMod 4) : Travels p (1 : W b) := by
  intro q _ g
  refine ⟨[],?_,?_⟩
  · change (((0 : Bits J)+0)+(0+0)) = 0
    simp
  · simp only [List.map_nil,List.sum_nil,Bundle.base_one,mul_one,sub_self]
    change ((low 0 + low 0) + (low 0 + low 0)) + pairCost 0 = 0
    decide

theorem travels_step {p : Q → Q → ZMod 4} {c : Scalar} (v : Valid c b p)
    (x : W b) (hx : Travels p x) (j : Fin 3) : Travels p (x*generator c b j) := by
  intro q hq g
  obtain ⟨xs,hxs,hs⟩ := hx q hq g
  refine ⟨(g*x.base,j) :: (q*(g*x.base),j) :: xs,?_,?_⟩
  · rw [parity_mul,hxs,List.map_cons,List.map_cons,List.sum_cons,List.sum_cons]
  · have gr := v.gradient q hq (g*x.base) j
    unfold cost at gr
    rw [weight_mul,List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,
      ← add_assoc (diag _ _ _),pair_add,Bundle.base_mul]
    change _ = p q (g*(x.base*letter j)) - p q g
    rw [← mul_assoc g]
    calc
      _ = (weight x q g + pairCost (xs.map (diag b (q^2))).sum) +
          (linearCost c q (g*x.base) j +
            pairCost (diag b (q^2) (g*x.base,j) + diag b (q^2) (q*(g*x.base),j))) := by ac_rfl
      _ = _ := by rw [hs,gr]; abel

theorem travels {p : Q → Q → ZMod 4} {c : Scalar} (v : Valid c b p)
    (x : W b) (hx : x ∈ generated c b) : Travels p x := by
  apply Subgroup.closure_induction_right (s := Set.range (generator c b))
    (p := fun z _ => Travels p z) (travels_one p) _ _ hx
  · rintro y _ z ⟨j,rfl⟩ hy
    exact travels_step v y hy j
  · rintro y _ z ⟨j,rfl⟩ hy
    have allp (n : ℕ) : Travels p (y * generator c b j ^ n) := by
      induction n with
      | zero => simpa using hy
      | succ n ih =>
        rw [pow_succ,← mul_assoc]
        exact travels_step v _ ih j
    let z := generator c b j
    have he : z ^ (orderOf z - 1) = z⁻¹ := by
      apply eq_inv_of_mul_eq_one_left
      rw [←pow_succ,Nat.sub_add_cancel (orderOf_pos z),pow_orderOf_eq_one]
    have ok : Travels p (y * z^(orderOf z-1)) := allp _
    rw [he] at ok
    exact ok

theorem fourth_square (x : W b) (q g : Q) (eq : g*x.base = q*g) :
    ((x^4).fiber g)^2 = (⟨0,twice (weight x q g +
      pairCost (form b (parity x q g) (parity x q g)))⟩ : T b) := by
  have sq (z : T b) : z^2 = ⟨0,twice (low z.scalar + pairCost (form b z.bits z.bits))⟩ := by
    simpa using path_square [z]
  rw [Bundle.fourth x q g eq,sq]
  simp only [weight,parity,low_mul,bits_mul]

theorem good_conj (q g : Q) (hq : good q) : good (g*q*g⁻¹) := by
  obtain ⟨hs,ht⟩ := hq
  have lin : sl (g*q*g⁻¹) = oneMat := by
    rw [sl_mul,sl_mul,hs, mm_one]
    rw [← sl_mul,mul_inv_cancel,sl_one]
  refine ⟨lin,?_⟩
  have cancel : tr g ^^^ mm (sl g) (tr g⁻¹) = 0 := by
    rw [←tr_mul,mul_inv_cancel,tr_one]
  rw [tr_mul,tr_mul,sl_mul,hs,mm_one,
    BitVec.xor_comm (tr g),BitVec.xor_assoc,cancel]
  have ht' : det (mm (sl g) (tr q)) ≠ 0 := by
    rw [determinant_mul,det_sl,u_fm]
    exact ht
  simpa using ht'

theorem bad_eighth {c : Scalar} {p : Q → Q → ZMod 4} (v : Valid c b p)
    (x : W b) (hx : x ∈ generated c b) (bad : admissible x.base) : x^8 = 1 := by
  apply Bundle.ext
  · rw [Bundle.base_pow,show (8 : ℕ) = 4*2 by decide,pow_mul,bad.1,one_pow,Bundle.base_one]
  · funext g
    let q := g*x.base*g⁻¹
    have eq : g*x.base = q*g := by simp [q,mul_assoc]
    have hq : admissible q := by
      constructor
      · unfold q
        rw [conj_pow,bad.1]
        simp
      · intro goodq
        apply bad.2
        simpa [q,mul_assoc] using good_conj _ g⁻¹ goodq
    obtain ⟨xs,hxs,hs⟩ := travels v x hx q hq g
    rw [eq,v.orbit q hq,sub_self] at hs
    have base4 : (x^4).base = 1 := by rw [Bundle.base_pow,bad.1]
    rw [show (8 : ℕ)=4*2 by decide,pow_mul,Bundle.fiber_pow _ base4,
      fourth_square _ _ _ eq,hxs,paired_sum b _ (sl_pow_four q hq.1),hs]
    rfl
end
end AffineVoltage
