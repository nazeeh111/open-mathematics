import Counting

/- An interval of cuts with many suppliers of one of a common list of
   distinct outputs. All maps here act on the original binary alphabet. -/
namespace Cascaded
open StateAvoidance

variable {S : Type} [DecidableEq S] {δ : S → Fin 2 → S} {q : S}

/-- Every image is given by an actual prefix. No idempotence is assumed. -/
structure Path (δ : S → Fin 2 → S) (q : S) (B h : Nat) where
  post : Nat → Word
  pre : Nat → Word
  image : Nat → List S
  v : Nat → Word
  first : (post 0).length ≤ B
  short : ∀ i < h, (v i).length ≤ B
  before : ∀ i ≤ h, (pre i).length ≤ B
  exactImage : ∀ i ≤ h, ∀ y, y ∈ image i ↔ ∃ x, run δ x (pre i) = y
  simple : ∀ i ≤ h, (image i).Nodup
  back : ∀ i < h, ∀ y ∈ image (i+1), run δ y (v i) ∈ image i
  next : ∀ i < h, post (i+1) = v i ++ post i
  end_empty : ∀ y ∈ image h, run δ y (post h) ≠ q

variable {B h : Nat} (P : Path δ q B h)

namespace Path

def size (i : Nat) : Nat := hits δ (P.image i) (P.post i) q

def word := P.pre h ++ P.post h

omit [DecidableEq S] in
theorem avoids : Avoids δ q P.word := by
  intro x
  unfold word
  rw [show run δ x (P.pre h ++ P.post h) =
      run δ (run δ x (P.pre h)) (P.post h) from List.foldl_append]
  exact P.end_empty _ ((P.exactImage h (Nat.le_refl _) _).mpr ⟨x,rfl⟩)

omit [DecidableEq S] in
theorem update (i : Nat) (hi : i<h) (y : S) (hy : y ∈ P.image (i+1)) :
    run δ y (P.post (i+1)) = q ↔
    run δ y (P.v i) ∈ P.image i ∧ run δ (run δ y (P.v i)) (P.post i) = q := by
  simp only [P.next i hi,run,List.foldl_append]
  exact ⟨fun e => ⟨P.back i hi y hy,e⟩, And.right⟩

omit [DecidableEq S] in
theorem lengths (i : Nat) (hi : i<h) :
    (P.post i).length ≤ (P.post (i+1)).length ∧
    (P.post (i+1)).length ≤ (P.post i).length+B := by
  rw [P.next i hi,List.length_append]
  have := P.short i hi
  omega

def Strict : Prop := ∀ i < h, P.size (i+1) < P.size i

theorem desc (D : P.Strict) (i : Nat) (hi : i≤h) : P.size i+i ≤ P.size 0 := by
  induction i with
  | zero => exact Nat.le_refl _
  | succ i ih =>
    have := D i (by omega)
    have := ih (by omega)
    omega

theorem upper (D : P.Strict) : total h P.size ≤ P.size 0 * P.size 0 := by
  have a : total h P.size ≤ total h (fun _ => P.size 0) := by
    apply total_le
    intro i hi
    have := P.desc D i (by omega)
    omega
  rw [total_const] at a
  have := P.desc D h (Nat.le_refl _)
  exact Nat.le_trans a (Nat.mul_le_mul_right _ (by omega))

/-- The recorded intervals feed p distinct points at one common suffix.
    gate j measures the distance from the end, including gate j.
    supplier uses actual preimages in the image of each chosen prefix. -/
structure Records (p d r : Nat) where
  terminal : Word
  toCut : Nat → Word
  target : Nat → S
  gate : Nat → Nat
  unique : ∀ j < p, ∀ k < p, target j = target k → j = k
  final : ∀ j < p, run δ (target j) terminal = q
  time : ∀ j < p, terminal.length ≤ gate j
  early : ∀ j < p, gate j+(d+2)*B ≤ P.word.length
  split : ∀ i < h, terminal.length ≤ (P.post i).length → P.post i = toCut i ++ terminal
  supplier : ∀ j < p, ∀ i < h, gate j ≤ (P.post i).length →
    (P.post i).length ≤ gate j+(d+1)*B →
    r ≤ hits δ (P.image i) (toCut i) (target j)

variable {p d r : Nat} (T : P.Records p d r)

def incidence (i j : Nat) : Nat :=
  if T.terminal.length ≤ (P.post i).length then
    hits δ (P.image i) (T.toCut i) (T.target j) else 0

theorem disjoint (i : Nat) (hi : i<h) :
    total p (P.incidence T i) ≤ P.size i := by
  change total p (fun j => P.incidence T i j) ≤ P.size i
  by_cases ok : T.terminal.length ≤ (P.post i).length
  · simp only [incidence,if_pos ok,size]
    have := hits_at_cut δ (P.image i) (T.toCut i) T.terminal q T.unique T.final
    rw [← T.split i hi ok] at this
    exact this
  · simp [incidence,ok,total_const]

theorem lifetime (bp : 0 < B) (j : Nat) (hj : j<p) :
    d*r ≤ total h (fun i => P.incidence T i j) := by
  have w := T.early j hj
  simp only [word,List.length_append] at w
  rw [Nat.succ_mul (d+1)] at w
  have := P.before h (Nat.le_refl _)
  have t : T.gate j+(d+1)*B ≤ (P.post h).length := by omega
  obtain ⟨x,endpt,cover⟩ := spacing P.first P.lengths t bp
  apply total_window endpt
  intro i l u
  obtain ⟨a,b⟩ := cover i l u
  have ok := Nat.le_trans (T.time j hj) a
  rw [incidence,if_pos ok]
  exact T.supplier j hj i (by omega) a b

include T in
theorem volume (bp : 0 < B) : p*(d*r) ≤ total h P.size := by
  have le : total p (fun _ => d*r) ≤
      total p (fun j => total h (fun i => P.incidence T i j)) := by
    exact total_le (P.lifetime T bp)
  rw [total_const,← total_swap h p (P.incidence T)] at le
  exact Nat.le_trans le (total_le (P.disjoint T))

include T in
theorem obstruction (bp : 0 < B) (pp : 0 < p) (rp : p ≤ 2*r)
    {K : Nat} (start : P.size 0 ≤ K*p) (large : 2*(K*K)<d) : ¬P.Strict := by
  intro D
  have hi := Nat.le_trans (P.volume T bp) (P.upper D)
  have a := Nat.le_trans hi (Nat.mul_le_mul start start)
  have b := Nat.mul_le_mul_left (p*d) rp
  have c := Nat.mul_lt_mul_of_pos_right large (Nat.mul_pos pp pp)
  rw [Nat.mul_mul_mul_comm K p K p] at a
  have rhs : p*d*(2*r)=2*(p*(d*r)) := by
    rw [← Nat.mul_assoc (p*d),Nat.mul_comm (p*d) 2,Nat.mul_assoc,Nat.mul_assoc p]
  have lhs : p*d*p = d*(p*p) := by rw [Nat.mul_comm p d,Nat.mul_assoc]
  rw [lhs,rhs] at b
  rw [Nat.mul_assoc 2] at c
  omega

end Path
end Cascaded

#print axioms Cascaded.Path.avoids
#print axioms Cascaded.Path.update
#print axioms Cascaded.Path.volume
#print axioms Cascaded.Path.obstruction
