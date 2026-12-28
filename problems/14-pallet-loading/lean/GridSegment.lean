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

theorem fill_steps {U : ℕ} (side : U=d*a+1) (mul : b ∣ U)
    (pos : 0<n) (sn : 0<s) (B X : ℕ → ℕ → ℕ)
    (rows : ∀ i, i<s → SpanRow a b t n N (B i) (X i) (X (i+1)))
    (link : ∀ i, i+1<s → ∀ j, j<n → B (i+1) j ≤ B i (j+1))
    (zero : ∀ j, j<n → X 0 j=x) (last : X s=Y) (start : Ready a b d t n N x v c) :
    ∃ e L, Front (t*b+N*a) a b (sky n (v+s*U) (d*a) L) e ∧
      Ordered n (t*b+N*a) L ∧ (∀ j, j<n → ∃ z≤t, L j=z*b+Y j*a) ∧
      e+total n Y*a=c+s*(t*b)+n*x*a := by
  have one : ∀ i, i<s → ∃ e, Front (t*b+N*a) a b
        (sky n (v+i*U) (d*a) (right a b t (B i) (X i))) e ∧
        e+total n (X i)*a=c+i*(t*b)+n*x*a := by
    intro m hm
    induction m with
    | zero =>
      have row := rows _ hm
      have o := (row.layer pos).ordered.1
      have r : total n (X 0) = n*x := by
        unfold total
        have u : (∑ j ∈ range n, X 0 j) = ∑ _ ∈ range n, x :=
          sum_congr rfl (fun j hj => zero j (mem_range.mp hj))
        rw [u,sum_const,card_range,smul_eq_mul]
      simp only [zero_mul,add_zero,r]
      refine ⟨c,start _ o ?_,rfl⟩
      intro j hj
      exact ⟨_,Nat.sub_le t (B 0 j),by rw [right,zero j hj]⟩
    | succ i ih =>
      obtain ⟨e,p,l⟩ := ih (by omega)
      have row := rows _ (show i<s by omega)
      have step := row.layer pos
      have next := ((rows _ hm).layer pos).ordered.1
      have q := horizontal (verticalBlock p mul side step) (dvd_mul_left _ _)
        step.ordered.2 next (row.join (link i hm))
      rw [Nat.succ_mul i U,Nat.succ_mul i (t*b),←Nat.add_assoc v]
      refine ⟨_,q,?_⟩
      have ll := row.loss
      omega
  obtain ⟨e,p,l⟩ := one (s-1) (by omega)
  have row := rows _ (show s-1<s by omega)
  have step := row.layer pos
  have out := verticalBlock p mul side step
  have ll := row.loss
  have eq : X (s-1+1)=Y := by rw [Nat.sub_add_cancel sn,last]
  have ht : v+(s-1)*U+U=v+s*U := by rw [Nat.sub_mul,one_mul]; have := Nat.le_mul_of_pos_left U sn;omega
  rw [ht,eq] at out
  have ord := step.ordered.2
  rw [eq] at ord ll
  refine ⟨_,_,out,ord,?_,?_⟩
  · intro j _
    exact ⟨_,Nat.sub_le t (B (s-1) (j+1)),rfl⟩
  · have ht2 := congrArg (· * (t*b)) (Nat.sub_add_cancel (show 1≤s by omega))
    dsimp only at ht2
    rw [Nat.succ_mul] at ht2
    omega

theorem fill_span {U : ℕ} (side : U=d*a+1) (mul : b ∣ U)
    (pos : 0<n) (spec : Segment s t n A) (X : ℕ → ℕ → ℕ)
    (rows : ∀ i, i<s → SpanRow a b t n N (rise s A i) (X i) (X (i+1)))
    (zero : ∀ j, j<n → X 0 j=x) (last : X s=Y) (start : Ready a b d t n N x v c) :
    ∃ e L, Front (t*b+N*a) a b (sky n (v+s*U) (d*a) L) e ∧
      Ordered n (t*b+N*a) L ∧ (∀ j, j<n → ∃ z≤t, L j=z*b+Y j*a) ∧
      e+total n Y*a=c+s*(t*b)+n*x*a :=
  fill_steps side mul pos spec.pos (rise s A) X rows
    (fun i _ _ hj => spec.steps hj (i+1) i) zero last start

theorem Block.fill (h : Block a b d s t n N x A Y) (start : Ready a b d t n N x v c) :
    ∃ e L, Front (t*b+N*a) a b (sky n (v+s*b) (d*a) L) e ∧
      Ordered n (t*b+N*a) L ∧ (∀ j, j<n → ∃ z≤t, L j=z*b+Y j*a) ∧
      e+total n Y*a=c+s*(t*b)+n*x*a := by
  refine fill_span h.side (dvd_refl b) h.pos h.spec (loc s d x A Y)
    (fun _ hi => (h.row hi).span) ?_ ?_ start
  · intro j _
    have := h.spec.pos
    simp [loc,show 0≠s by omega,run,field]
  · funext j
    simp [loc]

#print axioms Block.row
#print axioms Block.fill
end PalletLoading.Staggered
