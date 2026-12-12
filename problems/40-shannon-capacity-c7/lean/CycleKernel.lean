import Positive

/-! The seven-cycle calculation. The parameters a and b are integers.
The matrix has diagonal 2a, value 7b-a at adjacent vertices and zero
elsewhere. The row sum is 14b. We decompose the matrix minus 2b times
the all-ones matrix into positive multiples of Gram matrices. -/
namespace C7.Lovasz
set_option maxHeartbeats 3000000

abbrev V := Fin 7

private def delta (i j : V) : Int := if i = j then 1 else 0
private def edge (i j : V) : Int :=
  let r := (i.val + 7 - j.val) % 7
  if r = 1 ∨ r = 6 then 1 else 0

def entry (a b : Int) (i j : V) : Int :=
  2*a * delta i j + (7*b-a) * edge i j

def cubic (a b : Int) : Int := a^3 + 7*b*a^2 - 49*b^2*a + 49*b^3

theorem diagonal (a b : Int) (i : V) : entry a b i i = 2*a := by
  have e : ∀ j, edge j j = 0 := by decide +kernel
  simp [entry, delta, e]

def apart (i j : V) : Prop :=
  let r := (i.val + 7 - j.val) % 7
  r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5

instance (i j : V) : Decidable (apart i j) := by unfold apart; infer_instance

theorem vanishes (a b : Int) (i j : V) (h : apart i j) : entry a b i j = 0 := by
  have z : ∀ x y, apart x y → delta x y = 0 ∧ edge x y = 0 := by decide +kernel
  rw [entry, (z i j h).1, (z i j h).2]
  simp

private def dot (u v : V → Int) : Int := total 7 (fun i => u i * v i)
private def mix (k t : Int) (u v : V → Int) (x : V) := k*u x + t*v x

private theorem combine (k t : Int) (f g h l : V → Int) :
    dot (mix k t f g) (mix k t h l) =
      k^2 * dot f h + k*t * (dot f l + dot g h) + t^2 * dot g l := by
  have dist (x : V) : mix k t f g x * mix k t h l x =
      k^2 * (f x*h x) + k*t * (f x*l x + g x*h x) + t^2 * (g x*l x) := by
    unfold mix
    grind
  simp only [dot, dist, total_add, total_left]

private theorem gram {n : Nat} (p : V → Fin n → Int) :
    Positive (fun i j => total n (fun x => p i x * p j x)) := by
  induction n with
  | zero =>
    simp only [total]
    exact Positive.constant _ (by decide)
  | succ n ih =>
    simp only [total]
    exact Positive.add (Positive.rank fun i => p i 0) (ih fun i x => p i x.succ)

private def z (i x : V) := 7 * delta i x - 1
private def y (i x : V) := 7 * edge i x - 2
private def diff (p : V → V → Int) (i x : V) :=
  p i x - p i ⟨(x.val+1)%7, by omega⟩
private def u := diff delta
private def v := diff edge
private def two (i j : V) := dot (edge i) (edge j)

-- These identities concern only two seven-by-seven matrices.
private theorem products : ∀ i j : V,
    dot (z i) (z j) = 49 * delta i j - 7 ∧
    dot (z i) (y j) + dot (y i) (z j) = 98 * edge i j - 28 ∧
    dot (y i) (y j) = 49 * two i j - 28 ∧
    dot (u i) (u j) = 2 * delta i j - edge i j ∧
    dot (u i) (v j) + dot (v i) (u j) = 4 * edge i j - 2 * two i j ∧
    dot (v i) (v j) = 3 * two i j - 2 * edge i j - delta i j - 1 := by
  decide +kernel

private def normal (a b : Int) := 49 * 14 * (a^2 - 7*b^2)
private def p (a b : Int) (i : V) := mix (2*a) (7*b-a) (z i) (y i)
private def q (a b : Int) (i : V) := mix (2*a) (7*b-a) (u i) (v i)

private theorem identity (a b : Int) (i j : V) :
    normal a b * (entry a b i j - 2*b) =
       (7*cubic a b) * dot (z i) (z j) +
       (7*(a-3*b)) * dot (p a b i) (p a b j) +
       (49*(7*b-a)) * dot (q a b i) (q a b j) := by
  obtain ⟨h1,h2,h3,h4,h5,h6⟩ := products i j
  unfold p q
  rw [combine, combine, h1, h2, h3, h4, h5, h6]
  unfold normal cubic entry
  grind

theorem centered {a b : Int} (hb : 0 < b) (lo : 3*b < a) (hi : a ≤ 7*b)
    (h : 0 ≤ cubic a b) : Positive (fun i j => entry a b i j - 2*b) := by
  have ha : 0 < normal a b := by
    have f := Int.mul_pos (show 0 < a-3*b by omega) (show 0 < a+3*b by omega)
    have t := Int.mul_pos hb hb
    have e : a^2-7*b^2 = (a-3*b)*(a+3*b)+2*(b*b) := by grind
    unfold normal
    rw [e]
    omega
  apply Positive.clear (normal a b) ha
  have eq :
      (fun i j => normal a b * (entry a b i j - 2*b)) =
      (fun i j => (7*cubic a b) * dot (z i) (z j) +
                  (7*(a-3*b)) * dot (p a b i) (p a b j) +
                  (49*(7*b-a)) * dot (q a b i) (q a b j)) := by
    funext i j
    exact identity a b i j
  rw [eq]
  exact Positive.add
    (Positive.add
      (Positive.scale _ (by omega) (gram z))
      (Positive.scale _ (by omega) (gram (p a b))))
    (Positive.scale _ (by omega) (gram (q a b)))

end C7.Lovasz
