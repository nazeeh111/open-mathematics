import Interpolation

/-!
A direct proof of the finite Rényi comparison at rational weights.
Everything is cleared of roots and denominators. The matrix lower
bound at the test vector z is an explicit hypothesis.
-/
namespace C7.Energy

variable {ι : Type}
set_option maxHeartbeats 4000000

private theorem box (a b c d : Nat) :
    4 * ((a*b)*(c*d)) ≤ (a*d+c*b)^2 := by
  have h := young 1 1 (a*d) (c*b)
  simp only [Nat.pow_one,Nat.one_mul] at h
  rw [show (a*b)*(c*d) = (a*d)*(c*b) by ac_rfl]
  exact h

private theorem pow_swap (a k l : Nat) : (a^k)^l = (a^l)^k := by
  rw [← Nat.pow_mul, Nat.mul_comm k, Nat.pow_mul]

private theorem cross {x y a b c d e f g h k l : Nat}
    (hx : (x^2)^(k+l) ≤ (a*b)^k * (e*f)^l)
    (hy : (y^2)^(k+l) ≤ (c*d)^k * (g*h)^l) :
    (2*(x*y))^(k+l) ≤ (a*d+c*b)^k * (e*h+g*f)^l := by
  apply (Nat.pow_le_pow_iff_left (show 2 ≠ 0 by decide)).mp
  rw [pow_swap _ (k+l), Nat.mul_pow _ _ 2, Nat.mul_pow x, Nat.mul_pow _ _ (k+l),
      Nat.mul_pow (x^2), Nat.mul_pow ((a*d+c*b)^k) _ 2,
      pow_swap _ k 2, pow_swap _ l 2]
  change 4^(k+l) * _ ≤ _
  calc
    _ ≤ 4^(k+l)*(((a*b)^k*(e*f)^l)*((c*d)^k*(g*h)^l)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul hx hy)
    _ = (4*((a*b)*(c*d)))^k * (4*((e*f)*(g*h)))^l := by
      rw [Nat.pow_add 4, Nat.mul_pow 4, Nat.mul_pow 4,
          Nat.mul_pow (a*b), Nat.mul_pow (e*f)]
      ac_rfl
    _ ≤ _ := Nat.mul_le_mul (Nat.pow_le_pow_left (box a b c d) k)
      (Nat.pow_le_pow_left (box e f g h) l)

def bil (r : List ι) (A : ι → ι → Nat) (p h : ι → Nat) : Nat :=
  pairs r (fun i j => A i j * (p i * h j))

private def swapSum (A : ι → ι → Nat) (p h : ι → Nat) :=
  fun i j => A i j * (p i * h j + p j * h i)

private theorem twice (r : List ι) (A : ι → ι → Nat) (p h : ι → Nat)
    (sym : ∀ i j, A i j = A j i) :
    pairs r (swapSum A p h) = 2 * bil r A p h := by
  let U := fun i j => A i j * (p i * h j)
  have rev : pairs r U = pairs r (fun i j => U j i) := sum_comm r r U
  have eq : swapSum A p h = (fun i j => U i j + U j i) := by
    funext i j
    unfold swapSum U
    rw [sym j i, Nat.mul_add]
  rw [eq, pair_add, ← rev, Nat.two_mul]
  rfl

theorem symmetric_holder {r : List ι} {A T C : ι → ι → Nat} {p h v w z : ι → Nat}
    {k l : Nat} (hk : 0 < k) (hl : 0 < l)
    (ha : ∀ i j, A i j = A j i) (ht : ∀ i j, T i j = T j i)
    (mat : ∀ i ∈ r, ∀ j ∈ r, C i j ^ (k+l) ≤ A i j ^ k * T i j ^ l)
    (vec : ∀ i ∈ r, (z i ^ 2)^(k+l) ≤ (p i * h i)^k * (v i * w i)^l) :
    quad r C z ^ (k+l) ≤ bil r A p h ^ k * bil r T v w ^ l := by
  let U := fun i j => C i j * (z i * z j)
  have d : (2*quad r C z)^(k+l) ≤ (2*bil r A p h)^k * (2*bil r T v w)^l := by
    rw [← twice r A p h ha, ← twice r T v w ht]
    change (2*pairs r U)^(k+l) ≤ _
    rw [← pair_mul]
    apply pair_holder r _ _ _ hk hl
    intro i hi j hj
    unfold U swapSum
    rw [show 2*(C i j*(z i*z j)) = C i j*(2*(z i*z j)) by ac_rfl,
        Nat.mul_pow, Nat.mul_pow (A i j), Nat.mul_pow (T i j)]
    apply Nat.le_trans (Nat.mul_le_mul (mat i hi j hj) (cross (vec i hi) (vec j hj)))
    exact Nat.le_of_eq (by ac_rfl)
  apply Nat.le_of_mul_le_mul_left (c := 2^(k+l)) _ (Nat.pow_pos (by decide))
  rw [← Nat.mul_pow]
  apply Nat.le_trans d
  rw [Nat.mul_pow, Nat.mul_pow, Nat.pow_add 2]
  exact Nat.le_of_eq (by ac_rfl)

theorem bil_budget {r : List ι} {T : ι → ι → Nat} {v w : ι → Nat} {N : Nat}
    (rows : ∀ i ∈ r, sum r (fun j => T i j * w j) ≤ N) :
    bil r T v w ≤ N * sum r v := by
  rw [← sum_mul]
  unfold bil pairs
  apply sum_le
  intro i hi
  have h := Nat.mul_le_mul_left (v i) (rows i hi)
  rw [← sum_mul, Nat.mul_comm (v i) N] at h
  apply Nat.le_trans _ h
  apply sum_le
  intro j _
  exact Nat.le_of_eq (by ac_rfl)

theorem renyi {r : List ι} {A T C : ι → ι → Nat} {p z : ι → Nat}
    {k l b R : Nat} (hk : 0 < k) (hl : 0 < l)
    (ha : ∀ i j, A i j = A j i) (ht : ∀ i j, T i j = T j i)
    (mat : ∀ i ∈ r, ∀ j ∈ r, C i j ^ (k+l) ≤ A i j ^ k * T i j ^ l)
    (base : b * (sum r z)^2 ≤ quad r C z)
    (rows : ∀ i ∈ r, sum r (T i) ≤ R)
    (test : ∀ i ∈ r, z i ^ (2*k+l) ≤ p i ^ (2*k)) :
    b^(k+l) * (sum r z)^(2*k+l) ≤ quad r A p ^ k * R^l := by
  by_cases zero : sum r z = 0
  · rw [zero, Nat.zero_pow (by omega : 0 < 2*k+l), Nat.mul_zero]
    omega
  let u : ι → Nat := fun _ => 1
  have bound : bil r T z u ≤ R*sum r z := by
    apply bil_budget
    intro i hi
    simpa [u] using rows i hi
  have vec : ∀ i ∈ r, (z i ^ 2)^(k+l) ≤ (p i*p i)^k * (z i*u i)^l := by
    intro i hi
    rw [← Nat.pow_mul, show 2*(k+l) = 2*k+l+l by omega, Nat.pow_add (z i) (2*k+l),
        ← Nat.pow_two, ← Nat.pow_mul, show z i * u i = z i from Nat.mul_one _]
    exact Nat.mul_le_mul_right _ (test i hi)
  have step := symmetric_holder hk hl ha ht mat vec
  apply Nat.le_of_mul_le_mul_right (c := (sum r z)^l) _ (Nat.pow_pos (Nat.pos_of_ne_zero zero))
  calc
    _ = (b * (sum r z)^2)^(k+l) := by
      rw [Nat.mul_pow, ← Nat.pow_mul, show 2*(k+l) = 2*k+l+l by omega,
          Nat.pow_add (sum r z) (2*k+l), Nat.mul_assoc]
    _ ≤ quad r C z ^ (k+l) := Nat.pow_le_pow_left base _
    _ ≤ _ := step
    _ ≤ bil r A p p ^ k * (R * sum r z)^l :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left bound _)
    _ = _ := by rw [Nat.mul_pow R, Nat.mul_assoc]; rfl


theorem stationary {r : List ι} {A T C : ι → ι → Nat} {p z : ι → Nat}
    {k l b E R : Nat} (hk : 0 < k) (hl : 0 < l)
    (ha : ∀ i j, A i j = A j i) (ht : ∀ i j, T i j = T j i)
    (mat : ∀ i ∈ r, ∀ j ∈ r, C i j ^ (k+l) ≤ A i j ^ k * T i j ^ l)
    (base : b * (sum r z)^2 ≤ quad r C z)
    (rows : ∀ i ∈ r, sum r (T i) ≤ R)
    (potential : ∀ i ∈ r, sum r (fun j => A i j * p j) ≤ E)
    (test : ∀ i ∈ r, z i ^ (k+l) ≤ p i ^ k) :
    (b * sum r z)^(k+l) ≤ E^k * R^l := by
  by_cases zero : sum r z = 0
  · rw [zero, Nat.mul_zero, Nat.zero_pow (by omega : 0 < k+l)]
    omega
  let u : ι → Nat := fun _ => 1
  have bound : bil r T z u ≤ R*sum r z := by
    apply bil_budget
    intro i hi
    simpa [u] using rows i hi
  have vec : ∀ i ∈ r, (z i ^ 2)^(k+l) ≤ (z i*p i)^k * (z i*u i)^l := by
    intro i hi
    rw [pow_swap _ 2 (k+l), Nat.pow_two, Nat.mul_pow (z i) (p i),
        show z i * u i = z i from Nat.mul_one _]
    apply Nat.le_trans (Nat.mul_le_mul_left _ (test i hi))
    rw [Nat.pow_add]
    exact Nat.le_of_eq (by ac_rfl)
  have step := symmetric_holder hk hl ha ht mat vec
  apply Nat.le_of_mul_le_mul_right (c := (sum r z)^(k+l)) _ (Nat.pow_pos (Nat.pos_of_ne_zero zero))
  calc
    _ = (b * (sum r z)^2)^(k+l) := by rw [← Nat.mul_pow, Nat.pow_two, Nat.mul_assoc]
    _ ≤ quad r C z ^ (k+l) := Nat.pow_le_pow_left base _
    _ ≤ _ := step
    _ ≤ (E * sum r z)^k * (R * sum r z)^l :=
      Nat.mul_le_mul (Nat.pow_le_pow_left (bil_budget potential) _)
        (Nat.pow_le_pow_left bound _)
    _ = _ := by
      rw [Nat.mul_pow, Nat.mul_pow, Nat.pow_add (sum r z)]
      ac_rfl

#print axioms C7.Energy.stationary
#print axioms C7.Energy.renyi
end C7.Energy
