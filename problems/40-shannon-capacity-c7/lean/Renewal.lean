import Capacity
import Growth
import Histogram

/-! A finite lower-cut certificate specified only by a coefficient list.
The test for the starting range is one inequality at its right endpoint. -/
namespace C7
open Seven Seven.Template
set_option maxHeartbeats 1800000

/-- A realization includes the sizes at all lengths, their recurrence,
and the finite witnesses for every strict growth test on this profile. -/
structure Realizes (k d : Nat) (v : Histogram) (f : Nat → Nat) : Prop where
  initial : ∀ n, n < d → f n = 367^n
  step : ∀ n, f (d+n) = pay k v (fun i => f (n+i))
  code : ∀ n, Code (f n) (5*n)
  growth : ∀ a b L E : Nat, 0 < b → 367*b^5 ≤ a^5 → 0 < L →
    (L+d)*(a^5)^d ≤ E*(367*b^5)^d →
    (L+d)*(a^5)^d ≤ L*pay k v (fun i => (a^5)^i * (b^5)^(d-i)) →
    a^(5*E) < f E*b^(5*E)

theorem realize {k d : Nat} {v : Histogram} {X : Book} {s : Template.Rows}
    (hx : Valid 1 X) (sz : X.length = 367)
    (ok : good d s) (hist : describes k s v)
    (size : pay k v (fun i => if i<d then 0 else 1) = 0) :
    ∃ f, Realizes k d v f := by
  have short := short_of_pay hist size
  let f := Template.population s d 367 short
  have base : ∀ n, n < d → f n = 367^n := fun _ h => population_base h
  have step : ∀ n, f (d+n) = total s n f := fun n => population_step n
  refine ⟨f,base,?_,?_,?_⟩
  · intro n
    exact (step n).trans (hist (fun i => f (n+i)))
  · intro n
    obtain ⟨Y,hy,sy⟩ := construct hx sz ok short base step n
    exact fromDistance (encoder hy sy)
  · intro a b L E hb ho hl hi hg
    rw [← Template.eval ok hist] at hg
    rw [Nat.pow_mul,Nat.pow_mul]
    exact Template.strict ok short base step (Nat.mul_pos (by decide) (Nat.pow_pos hb)) ho hl hi hg

theorem compare_rates {a b d e m K : Nat} (hd : d≠0) (he : e≠0)
    (lower : a^d < m*b^d) (upper : K*b^e < a^e) :
    K^d < m^e := by
  have p := Nat.pow_lt_pow_left upper hd
  have q := Nat.pow_lt_pow_left lower he
  rw [Nat.mul_pow,← Nat.pow_mul,← Nat.pow_mul,Nat.mul_comm e d] at p
  rw [Nat.mul_pow,← Nat.pow_mul,← Nat.pow_mul] at q
  exact Nat.lt_of_mul_lt_mul_right (Nat.lt_trans p q)

/-- Every positive rational strictly below the crossing is achieved strictly
by a finite rate. The upper estimate for that crossing is a statement about
the polynomial, with no upper-bound implication for the capacity. -/
theorem cut_of_profile {k d a b : Nat} {v : Histogram} {f : Nat → Nat}
    (h : Realizes k d v f) (long : 1<d) (hb : 0<b)
    (cross : (a^5)^d < pay k v (fun i => (a^5)^i*(b^5)^(d-i))) :
    BelowCapacity a b := by
  by_cases small : a^5 < 367*b^5
  · have e := h.code 1
    rw [h.initial 1 long,Nat.pow_one,Nat.mul_one] at e
    exact ⟨hb,5,367,by decide,e,small⟩
  have ho : 367*b^5 ≤ a^5 := Nat.le_of_not_lt small
  have a5 : 0<a^5 := Nat.lt_of_lt_of_le (Nat.mul_pos (by decide) (Nat.pow_pos hb)) ho
  let R := (a^5)^d
  let L := (d+1)*R
  let E := (L+d)*R
  have rpos : 0<R := Nat.pow_pos a5
  have lp : 0<L := Nat.mul_pos (by omega) rpos
  have ep : 0<E := Nat.mul_pos (by omega) rpos
  have hi : (L+d)*R ≤ E*(367*b^5)^d :=
    Nat.le_mul_of_pos_right _ (Nat.pow_pos (Nat.mul_pos (by decide) (Nat.pow_pos hb)))
  have hg : (L+d)*R ≤ L*pay k v (fun i => (a^5)^i*(b^5)^(d-i)) := by
    apply Nat.le_trans _ (Nat.mul_le_mul_left L (Nat.succ_le_of_lt cross))
    rw [Nat.mul_succ,Nat.add_mul]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right R (by omega : d≤d+1)) _
  exact ⟨hb,5*E,f E,Nat.mul_pos (by decide) ep,h.code E,h.growth _ _ _ _ hb ho lp hi hg⟩

end C7
