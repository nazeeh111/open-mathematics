import Cuts

/- The quadratic rate need only be imposed above the threshold m.
   Use an integer L with L*c ≥ 1. There is no rounding assumption. -/
namespace Cascaded.Path
open StateAvoidance

variable {S : Type} [DecidableEq S] {δ : S → Fin 2 → S} {q : S}
    {h B : Nat} (P : Path δ q B h)

def Rate (L n m : Nat) : Prop := ∀ i < h, m ≤ P.size i →
    P.size i * P.size i ≤ L*n * (P.size i-P.size (i+1))

variable {L n m : Nat}

theorem first_small (D : P.Strict) (rate : P.Rate L n m)
    (size : n ≤ 25*m) (start : P.size 0 ≤ n)
    (pos : 0<m) (lp : 0<L) :
    ∃ b, b ≤ h ∧ b ≤ 625*L ∧ P.size b < m := by
  by_cases yes : ∃ b, b ≤ h ∧ b ≤ 625*L ∧ P.size b < m
  · exact yes
  apply False.elim
  have big (i : Nat) (hi : i ≤ h) (bi : i ≤ 625*L) : m ≤ P.size i := by
    apply Nat.le_of_not_gt
    intro small
    exact yes ⟨i,hi,bi,small⟩
  have last : P.size h=0 := by
    have H (A : List S) (good : ∀ y ∈ A, run δ y (P.post h) ≠ q) :
        hits δ A (P.post h) q = 0 := by
      unfold hits
      induction A with
      | nil => rfl
      | cons y A ih =>
        have a := good y (by simp)
        have b := ih (fun z hz => good z (List.mem_cons_of_mem _ hz))
        rw [count,show hit (run δ y (P.post h)) q=0 by simp [hit,a],b]
    exact H _ P.end_empty
  have far : 625*L<h := by
    apply Nat.lt_of_not_ge
    intro bad
    have := big h (Nat.le_refl _) bad
    omega
  have budget (i : Nat) (hi : i ≤ 625*L) :
      i*m + 25*L*P.size i ≤ 25*L*P.size 0 := by
    induction i with
    | zero => simp
    | succ i ih =>
      have low := big i (by omega) (by omega)
      have dec := D i (by omega)
      have cost := Nat.le_trans (Nat.mul_le_mul low low) (rate i (by omega) low)
      have up := Nat.mul_le_mul_right (P.size i-P.size (i+1)) (Nat.mul_le_mul_left L size)
      have lift : L*(25*m)*(P.size i-P.size (i+1)) =
          m*(25*L*(P.size i-P.size (i+1))) := by
        rw [← Nat.mul_assoc L,Nat.mul_comm L 25,Nat.mul_comm (25*L) m,Nat.mul_assoc]
      rw [lift] at up
      have pay := Nat.le_of_mul_le_mul_left (Nat.le_trans cost up) pos
      rw [Nat.mul_sub] at pay
      have := ih (by omega)
      have := Nat.mul_le_mul_left (25*L) (show P.size (i+1) ≤ P.size i by omega)
      rw [Nat.succ_mul]
      omega
  have endp := budget (625*L) (Nat.le_refl _)
  have alt : 625*L*m = 25*L*(25*m) := by
    rw [← Nat.mul_assoc (25*L),Nat.mul_comm (25*L) 25,← Nat.mul_assoc]
  rw [alt] at endp
  have := Nat.mul_le_mul_left (25*L) (Nat.le_trans start size)
  have key := Nat.mul_pos (show 0<25*L by omega)
    (show 0<P.size (625*L) from Nat.lt_of_lt_of_le pos
      (big _ (by omega) (Nat.le_refl _)))
  omega

omit [DecidableEq S] in
theorem growth (i : Nat) (hi : i ≤ h) : (P.post i).length ≤ (i+1)*B := by
  induction i with
  | zero => simpa using P.first
  | succ i ih =>
    have := P.lengths i (by omega)
    have := ih (by omega)
    rw [Nat.succ_mul (i+1)]
    omega

def shift (b : Nat) (bh : b ≤ h) : Path δ q ((b+1)*B) (h-b) where
  post i := P.post (b+i)
  pre i := P.pre (b+i)
  image i := P.image (b+i)
  v i := P.v (b+i)
  first := P.growth b bh
  short i hi := Nat.le_trans (P.short (b+i) (by omega)) (by rw [Nat.succ_mul];omega)
  before i hi := Nat.le_trans (P.before (b+i) (by omega)) (by rw [Nat.succ_mul];omega)
  exactImage i hi := P.exactImage (b+i) (by omega)
  simple i hi := P.simple (b+i) (by omega)
  back i hi := P.back (b+i) (by omega)
  next i hi := P.next (b+i) (by omega)
  end_empty := by rw [Nat.add_sub_of_le bh]; exact P.end_empty

theorem shifted (D : P.Strict) (b : Nat) (bh : b ≤ h) : (P.shift b bh).Strict :=
  fun i hi => D (b+i) (by omega)

/-- Supply records are required for the shorter trajectory that begins
    once the counts fall below m. Its initial suffix includes all
    discarded blocks. The bound on its length is verified in shift. -/
theorem no_path (rate : P.Rate L n m)
    (size : n ≤ 25*m) (start : P.size 0 ≤ n)
    (pos : 0<m) (lp : 0<L) (bp : 0<B)
    {K p d r : Nat} (pp : 0 < p) (rp : p ≤ 2*r) (large : 2*(K*K)<d)
    (small : ∀ b ≤ h, b ≤ 625*L → P.size b < m → P.size b ≤ K*p)
    (records : ∀ b, ∀ bh : b ≤ h, b ≤ 625*L → P.size b < m →
                Nonempty ((P.shift b bh).Records p d r)) : ¬P.Strict := by
  intro D
  obtain ⟨b,bh,bl,low⟩ := P.first_small D rate size start pos lp
  obtain ⟨T⟩ := records b bh bl low
  exact (P.shift b bh).obstruction T (Nat.mul_pos (Nat.succ_pos _) bp) pp rp
      (small b bh bl low) large (P.shifted D b bh)

end Cascaded.Path

#print axioms Cascaded.Path.first_small
#print axioms Cascaded.Path.no_path
