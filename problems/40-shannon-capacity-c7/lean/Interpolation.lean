import Holder

/-!
Finite algebraic part of the entropy criterion, with denominators
and positive rational exponents cleared. Here k and l encode the
interpolation weight k/(k+l). All arrays can be restricted to the
support of a distribution. No entropy or asymptotic hypothesis is used.
-/
namespace C7.Energy
set_option maxHeartbeats 3000000
variable {ι : Type}

theorem sum_le {r : List ι} {f g : ι → Nat} (hf : ∀ i ∈ r, f i ≤ g i) :
    sum r f ≤ sum r g := by
  induction r with
  | nil => exact Nat.le_refl _
  | cons i r ih =>
    rw [sum_cons, sum_cons i r g]
    exact Nat.add_le_add (hf _ (by simp)) (ih (fun j hj => hf j (by simp [hj])))

theorem sum_comm (r t : List ι) (f : ι → ι → Nat) :
    sum r (fun i => sum t (f i)) = sum t (fun j => sum r (fun i => f i j)) := by
  induction r with
  | nil =>
    change 0 = sum t (fun _ => 0)
    induction t with
    | nil => rfl
    | cons j t ih =>
      rw [sum_cons, Nat.zero_add]
      exact ih
  | cons i r ih =>
    rw [sum_cons, ih]
    simp only [sum_cons, sum_add]

def pairs (r : List ι) (A : ι → ι → Nat) :=
  sum r (fun i => sum r (A i))

def quad (r : List ι) (A : ι → ι → Nat) (v : ι → Nat) :=
  pairs r (fun i j => A i j * (v i * v j))

theorem pair_add (r : List ι) (A B : ι → ι → Nat) :
    pairs r (fun i j => A i j + B i j) = pairs r A + pairs r B := by
  simp only [pairs, sum_add]

theorem pair_mul (r : List ι) (a : Nat) (A : ι → ι → Nat) :
    pairs r (fun i j => a * A i j) = a * pairs r A := by
  simp only [pairs, sum_mul]

theorem pair_le {r : List ι} {A B : ι → ι → Nat}
    (h : ∀ i ∈ r, ∀ j ∈ r, A i j ≤ B i j) :
    pairs r A ≤ pairs r B :=
  sum_le fun i hi => sum_le (h i hi)

theorem pair_holder (r : List ι) (A B C : ι → ι → Nat) {k l : Nat}
    (hk : 0 < k) (hl : 0 < l)
    (h : ∀ i ∈ r, ∀ j ∈ r, C i j ^ (k+l) ≤ A i j ^ k * B i j ^ l) :
    pairs r C ^ (k+l) ≤ pairs r A ^ k * pairs r B ^ l :=
  holder r (fun i => sum r (A i)) (fun i => sum r (B i))
    (fun i => sum r (C i)) hk hl (fun i hi => holder r _ _ _ hk hl (h i hi))

theorem bilinear {x y p q a b : Nat} (hx : x^2 ≤ a*p) (hy : y^2 ≤ b*q) :
    2*(x*y) ≤ a*q + b*p := by
  apply (Nat.pow_le_pow_iff_left (show 2 ≠ 0 by decide)).mp
  rw [Nat.mul_pow 2, Nat.mul_pow x]
  have eq : (a*p)*(b*q) = (a*q)*(b*p) := by ac_rfl
  have step := young 1 1 (a*q) (b*p)
  simp only [Nat.pow_one, Nat.one_mul] at step
  have both := Nat.mul_le_mul hx hy
  rw [eq] at both
  exact Nat.le_trans (Nat.mul_le_mul_left _ both) step

/-- A certificate for the two input quadratic estimates. For the first
matrix use a positive mass p and the majorant h of w²/p. For a row-sum
estimate take p identically one and h equal to the squared vector. -/
def Budget (r : List ι) (A : ι → ι → Nat) (w z : ι → Nat) (M : Nat) : Prop :=
  (∀ i j, A i j = A j i) ∧
  ∃ p h : ι → Nat, (∀ i ∈ r, w i ^ 2 ≤ h i * p i) ∧
    (∀ i ∈ r, h i * sum r (fun j => A i j * p j) ≤ M * z i)

theorem schur {r : List ι} {A : ι → ι → Nat} {w z : ι → Nat} {M : Nat}
    (h : Budget r A w z M) : quad r A w ≤ M * sum r z := by
  obtain ⟨symm,p,f,hw,hp⟩ := h
  let U := fun i j => A i j * (w i * w j)
  let V := fun i j => f i * (A i j * p j)
  have hv : pairs r V ≤ M * sum r z := by
    unfold pairs V
    simp only [sum_mul r (f _)]
    rw [← sum_mul]
    exact sum_le hp
  have step : 2 * pairs r U ≤ pairs r V + pairs r (fun i j => V j i) := by
    rw [← pair_mul, ← pair_add]
    apply pair_le
    intro i hi j hj
    change 2 * (A i j * (w i * w j)) ≤ f i * (A i j * p j) + f j * (A j i * p i)
    rw [symm j i]
    calc
      _ = A i j * (2*(w i * w j)) := by ac_rfl
      _ ≤ A i j * (f i * p j + f j * p i) :=
            Nat.mul_le_mul_left _ (bilinear (hw i hi) (hw j hj))
      _ = _ := by rw [Nat.mul_add]; congr 1 <;> ac_rfl
  have swap : pairs r V = pairs r (fun i j => V j i) := sum_comm r r V
  rw [← swap] at step
  change pairs r U ≤ _
  omega

theorem interpolate {r : List ι} {A B C : ι → ι → Nat} {w v z : ι → Nat}
    {k l M N b : Nat} (hk : 0 < k) (hl : 0 < l)
    (hA : Budget r A w z M) (hB : Budget r B v z N)
    (hC : b * (sum r z)^2 ≤ quad r C z)
    (mat : ∀ i ∈ r, ∀ j ∈ r, C i j ^ (k+l) ≤ A i j ^ k * B i j ^ l)
    (vec : ∀ i ∈ r, z i ^ (k+l) ≤ w i ^ k * v i ^ l) :
    (b * sum r z)^(k+l) ≤ M^k * N^l := by
  have hn : 0 < k+l := by omega
  by_cases zero : sum r z = 0
  · rw [zero, Nat.mul_zero, Nat.zero_pow hn]
    omega
  have hq : quad r C z ^ (k+l) ≤ quad r A w ^ k * quad r B v ^ l := by
    unfold quad
    apply pair_holder r _ _ _ hk hl
    intro i hi j hj
    have rel := Nat.mul_le_mul (mat i hi j hj) (Nat.mul_le_mul (vec i hi) (vec j hj))
    simp only [Nat.mul_pow]
    apply Nat.le_trans rel
    exact Nat.le_of_eq (by ac_rfl)
  apply Nat.le_of_mul_le_mul_right (c := (sum r z)^(k+l)) _ (Nat.pow_pos (Nat.pos_of_ne_zero zero))
  calc
    _ = (b * (sum r z)^2)^(k+l) := by rw [← Nat.mul_pow, Nat.pow_two, Nat.mul_assoc]
    _ ≤ quad r C z ^ (k+l) := Nat.pow_le_pow_left hC _
    _ ≤ quad r A w ^ k * quad r B v ^ l := hq
    _ ≤ (M*sum r z)^k*(N*sum r z)^l :=
      Nat.mul_le_mul (Nat.pow_le_pow_left (schur hA) k) (Nat.pow_le_pow_left (schur hB) l)
    _ = _ := by
      rw [Nat.mul_pow, Nat.mul_pow, Nat.pow_add (sum r z)]
      ac_rfl

#print axioms C7.Energy.schur
#print axioms C7.Energy.interpolate
end C7.Energy
