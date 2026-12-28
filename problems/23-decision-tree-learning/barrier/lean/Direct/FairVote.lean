import Direct.ProbePlant

/-!
Amplification using a majority of three independent draws at each
step. This proves that some constant power suffices below half,
without using concentration or real-valued probability measures.
-/
open UniformBarrier Finset
open scoped Classical
noncomputable section
namespace Direct.Triples
set_option maxHeartbeats 2200000

def vote (a b c : Bool) := (a && b) || (a && c) || (b && c)

def loss (x y : Bool) : ℕ := if x = y then 0 else 1

theorem ballot (a b c y : Bool) :
    loss (vote a b c) y + 2*loss a y*loss b y*loss c y =
      loss a y*loss b y + loss a y*loss c y + loss b y*loss c y := by
  cases a <;> cases b <;> cases c <;> cases y <;> decide

variable {W I : Type} [Fintype W]

def total (u : W → Bool) (b : Bool) := ∑ i, loss (u i) b
def round (u : W → Bool) (w : W × W × W) := vote (u w.1) (u w.2.1) (u w.2.2)

theorem count (u : W → Bool) (b : Bool) :
    total (round u) b + 2*(total u b)^3 =
      3*Fintype.card W*(total u b)^2 := by
  have h := congrArg (fun z : W → W → W → ℕ => ∑ i, ∑ j, ∑ k, z i j k)
    (show (fun i j k => loss (vote (u i) (u j) (u k)) b +
        2*loss (u i) b*loss (u j) b*loss (u k) b) =
      (fun i j k => loss (u i) b*loss (u j) b +
        loss (u i) b*loss (u k) b + loss (u j) b*loss (u k) b) from
      funext fun i => funext fun j => funext fun k => ballot _ _ _ _)
  simp only [sum_add_distrib,← mul_sum,sum_const,card_univ,nsmul_eq_mul,
    Nat.cast_id,← sum_mul] at h
  unfold total round
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type]
  linarith only [h]

theorem step {M L e t : ℕ} (p : 0 < M) (away : 4*M*e + L ≤ 2*M*L)
    (h : t + 2*e^3 = 3*L*e^2) :
    4*M*t + e*L^2 ≤ 4*M*e*L^2 := by
  have c := Nat.mul_le_mul_left (2*e*(L-e)) away
  have e2 : 2*e ≤ L := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos (show 0<2 by decide) p)
    linarith only [away]
  obtain ⟨w,eq⟩ := Nat.exists_eq_add_of_le e2
  subst L
  rw [show 2*e+w-e = e+w by omega] at c
  have m := congrArg (fun x => 4*M*x) h
  linarith only [c,m,Nat.zero_le (w*e*(2*e+w)),Nat.zero_le (e*(2*e+w)^2)]

theorem contract {M L e t i : ℕ} (p : 0 < M)
    (away : 4*M*e + L ≤ 2*M*L) (avg : (4*M+i)*e ≤ 4*M*L)
    (h : t + 2*e^3 = 3*L*e^2) :
    4*M*t + L^3 ≤ 2*M*L^3 ∧
    (4*M+(i+1))*t ≤ 4*M*L^3 := by
  have x := step p away h
  have a := Nat.mul_le_mul_right (L^2) away
  have m : 0 < 4*M := Nat.mul_pos (by decide) p
  have b : t ≤ e*L^2 := by
    apply Nat.le_of_mul_le_mul_left _ m
    linarith only [x,Nat.zero_le (e*L^2)]
  have d := Nat.mul_le_mul_left (4*M+i) x
  have u := Nat.mul_le_mul_right (L^2) avg
  constructor
  · linarith only [a,x,Nat.zero_le (e*L^2)]
  apply Nat.le_of_mul_le_mul_left _ m
  have v := Nat.mul_le_mul_left (4*M) u
  have z := Nat.mul_le_mul_left (4*M) b
  linarith only [d,v,z,Nat.zero_le (i*e*L^2)]

end Direct.Triples
