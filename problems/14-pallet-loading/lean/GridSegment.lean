import GridSweep
import GridFloors

/-! Several rows between two successive returns, or from the last
return to the top. All counts are in adjusted positions. -/

namespace PalletLoading.Staggered
open Finset

variable {a b d s t n N v c x i j W : ℕ}
variable {A Y : ℕ → ℕ}

def Ready (a b d t n N x v c : ℕ) : Prop :=
  ∀ E : ℕ → ℕ, Ordered n (t*b+N*a) E →
    (∀ j, j<n → ∃ w≤t, E j=w*b+x*a) →
      Front (t*b+N*a) a b (sky n v (d*a) E) c

theorem initial : Ready a b d t n N 0 0 0 := by
  intro E o align
  have p : Front (t*b+N*a) a b (sky n 0 (d*a) (fun _ => 0)) 0 := by
    apply empty.change
    intro i _
    rw [(ordered_const (le_refl 0)).outside i (Nat.zero_le _)]
  refine horizontal p (dvd_mul_left _ _) (ordered_const (Nat.zero_le _)) o ?_
  intro j hj
  obtain ⟨k,_,e⟩ := align _ hj
  simp only [e,zero_mul,add_zero,Nat.sub_zero]
  exact ⟨Nat.zero_le _,dvd_mul_left _ _⟩

structure Block (a b d s t n N x : ℕ) (A Y : ℕ → ℕ) : Prop where
  spec : Segment s t n A
  pos : 0<n
  side : b=d*a+1
  small : ∀ j, j<n → x+(A j-1)*d ≤ Y j
  large : ∀ j, j<n → Y j ≤ x+A j*d
  room : ∀ j, j<n → Y j ≤ N
  mono : ∀ j, j+1<n → Y (j+1) ≤ Y j

def loc (s d x : ℕ) (A Y : ℕ → ℕ) (i j : ℕ) :=
  if i=s then Y j else x + run s A i j*d

theorem Block.bound (h : Block a b d s t n N x A Y) (hi : i≤s) (hj : j<n) :
    loc s d x A Y i j ≤ Y j := by
  unfold loc
  split_ifs with eq
  · exact le_refl _
  have l := h.spec.before_last hj (show i<s by omega)
  have u : run s A i j ≤ A j-1 := by omega
  exact le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right d u) x) (h.small _ hj)

theorem Block.row (h : Block a b d s t n N x A Y) (hi : i<s) :
    Row a b d t n N (rise s A i) (loc s d x A Y i) (loc s d x A Y (i+1)) := by
  have r := h.spec
  refine ⟨h.side,rise_zero _ _ _,r.last _,?_,?_,?_,?_⟩
  · intro j hj
    exact ⟨r.steps hj _ _,r.right_bound hj _⟩
  · intro j hj
    exact ⟨(h.bound hi.le hj).trans (h.room j hj),(h.bound hi hj).trans (h.room j hj)⟩
  · intro j hj
    have z := balance s A i j
    have ord := r.steps hj i i
    have form : run s A (i+1) j =
        run s A i j + (rise s A i (j+1)-rise s A i j) := by omega
    have high : loc s d x A Y (i+1) j ≤ x+run s A (i+1) j*d := by
      unfold loc
      split_ifs with e
      · rw [e,r.full]
        exact h.large j hj
      exact le_refl _
    rw [form,Nat.add_mul] at high
    simp only [show loc s d x A Y i j=x+run s A i j*d by simp [loc,hi.ne]]
    omega
  · intro j hj
    by_cases e : i+1=s
    · exact le_trans (h.bound hi.le hj) (by simpa [loc,e] using h.mono j hj)
    simp only [loc,if_neg e,if_neg hi.ne]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (r.shift hj i)) _

theorem Block.fill (h : Block a b d s t n N x A Y) (start : Ready a b d t n N x v c) :
    ∃ e L, Front (t*b+N*a) a b (sky n (v+s*b) (d*a) L) e ∧
      Ordered n (t*b+N*a) L ∧ (∀ j, j<n → ∃ z≤t, L j=z*b+Y j*a) ∧
      e+total n Y*a=c+s*(t*b)+n*x*a := by
  let X := loc s d x A Y
  let B := rise s A
  have one : ∀ i, i<s → ∃ e, Front (t*b+N*a) a b
        (sky n (v+i*b) (d*a) (right a b t (B i) (X i))) e ∧
        e+total n (X i)*a=c+i*(t*b)+n*x*a := by
    intro m hm
    induction m with
    | zero =>
      have row := h.row hm
      have o := (row.layer h.pos).ordered.1
      have z (j : ℕ) : X 0 j=x := by
        simp [X,loc,show 0≠s by omega,run,field]
      have r : total n (X 0) = n*x := by
        unfold total
        simp only [z,sum_const,card_range,smul_eq_mul]
      simp only [zero_mul,add_zero,r]
      refine ⟨c,start _ o ?_,rfl⟩
      intro j _
      exact ⟨_,Nat.sub_le t (B 0 j),by rw [right,z]⟩
    | succ i ih =>
      obtain ⟨e,p,l⟩ := ih (by omega)
      have row := h.row (show i<s by omega)
      have step := row.layer h.pos
      have next := ((h.row hm).layer h.pos).ordered.1
      have q := horizontal (vertical p h.side step) (dvd_mul_left _ _)
        step.ordered.2 next (row.join (fun j hj => h.spec.steps hj (i+1) i))
      rw [Nat.succ_mul i b,Nat.succ_mul i (t*b),←Nat.add_assoc v]
      refine ⟨_,q,?_⟩
      have ll := row.loss
      dsimp only [X,B] at *
      omega
  have sn := h.spec.pos
  obtain ⟨e,p,l⟩ := one (s-1) (by omega)
  have row := h.row (show s-1<s by omega)
  have step := row.layer h.pos
  have out := vertical p h.side step
  have ll := row.loss
  have eq : loc s d x A Y (s-1+1)=Y := by
    funext j
    simp [loc,Nat.sub_add_cancel sn]
  have ht : v+(s-1)*b+b=v+s*b := by rw [Nat.sub_mul,one_mul]; have := Nat.le_mul_of_pos_left b sn;omega
  rw [ht,eq] at out
  have ord := step.ordered.2
  rw [eq] at ord ll
  refine ⟨_,_,out,ord,?_,?_⟩
  · intro j _
    exact ⟨_,Nat.sub_le t (rise s A (s-1) (j+1)),rfl⟩
  · dsimp only [X,B] at *
    have ht2 := congrArg (· * (t*b)) (Nat.sub_add_cancel (show 1≤s by omega))
    dsimp only at ht2
    rw [Nat.succ_mul] at ht2
    omega

#print axioms Block.row
#print axioms Block.fill
end PalletLoading.Staggered
