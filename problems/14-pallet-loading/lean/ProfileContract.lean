import ProfileTimeline

/-! If R vertical intervals meet a common level z, remove those R
intervals and shorten the timeline by b. A surviving interval lies
wholly before z or starts after z. In the latter case move it down b.

When t≤z≤t+b, each removed interval covers exactly one of t and t+b.
Adding the two old capacity inequalities pays for the merged level.
-/

namespace PalletLoading.Support.Sampling.Profile
open Finset

variable {ι : Type} [DecidableEq ι] {a b d P R H t z : ℕ}
  {S C D Z : Finset ι} {y : ι → ℕ}

private def shift (y : ι → ℕ) (b z : ℕ) (i : ι) := if y i≤z then y i else y i-b

private def Outside (S : Finset ι) (y : ι → ℕ) (d b z : ℕ) : Prop :=
  ∀ i ∈ S, y i+d≤z ∨ z<y i ∧ b≤y i

omit [DecidableEq ι] in
private theorem room (hd : 0<d) (inS : ∀ i ∈ S, y i+d≤H)
    (inD : ∀ i ∈ D, y i+b≤H)
    (free : ∀ t, live D y b z ⊆ live D y b t → live S y d t=∅) :
    Outside S y d b z ∧ ∀ i ∈ S, shift y b z i+d≤H-b := by
  have safe (i) (hi : i ∈ S) (t : ℕ) (ht : y i≤t) (before : t<y i+d)
      (busy : live D y b z ⊆ live D y b t) : False := by
    have here : i ∈ live S y d t := mem_filter.mpr ⟨hi,ht,before⟩
    rw [free t busy] at here
    simp at here
  have sides (i) (hi : i ∈ S) :
      (y i+d≤z ∧ y i+d≤H-b) ∨ (z<y i ∧ b≤y i) := by
    rcases le_or_gt (y i) z with left|right
    · have stop : y i+d≤z := le_of_not_gt fun h => safe i hi z left h (fun _ h => h)
      refine Or.inl ⟨stop,le_of_not_gt ?_⟩
      intro bad
      apply safe i hi (max (y i) (H-b)) (le_max_left _ _) (by omega)
      intro j hj
      obtain ⟨mem,lo,up⟩ := mem_filter.mp hj
      have := inD j mem
      exact mem_filter.mpr ⟨mem,by omega,by omega⟩
    · refine Or.inr ⟨right,le_of_not_gt ?_⟩
      intro bad
      apply safe i hi (y i) le_rfl (by omega)
      intro j hj
      obtain ⟨mem,lo,up⟩ := mem_filter.mp hj
      exact mem_filter.mpr ⟨mem,by omega,by omega⟩
  constructor
  · intro i hi
    exact (sides i hi).imp And.left id
  · intro i hi
    have := inS i hi
    have g := sides i hi
    unfold shift
    split <;> omega

omit [DecidableEq ι] in
private theorem early (s : Outside S y d b z) (h : t+b≤z) :
    live S (shift y b z) d t=live S y d t := by
  ext i
  by_cases hi : i ∈ S
  · have := s i hi
    simp only [live,mem_filter,shift,hi,true_and]
    split <;> constructor <;> intro g <;> omega
  · simp [live,hi]

omit [DecidableEq ι] in
private theorem late (s : Outside S y d b z) (h : z≤t) :
    live S (shift y b z) d t=live S y d (t+b) := by
  ext i
  by_cases hi : i ∈ S
  · have := s i hi
    simp only [live,mem_filter,shift,hi,true_and]
    split <;> constructor <;> intro g <;> omega
  · simp [live,hi]

private theorem middle (s : Outside S y d b z) (lo : t≤z) (up : z≤t+b) :
    (live S (shift y b z) d t).card=(live S y d t).card+(live S y d (t+b)).card := by
  have dis : Disjoint (live S y d t) (live S y d (t+b)) := by
    rw [disjoint_left]
    intro i a h
    have := s i (mem_filter.mp a).1
    simp only [live,mem_filter] at a h
    omega
  rw [← card_union_of_disjoint dis]
  congr 1
  ext i
  by_cases hi : i ∈ S
  · have := s i hi
    simp only [mem_union,live,mem_filter,shift,hi,true_and]
    split <;> constructor <;> intro g <;> omega
  · simp [live,hi]

private theorem removed (eq : Z=live D y b z) (lo : t≤z) (up : z≤t+b) :
    (live Z y b t).card+(live Z y b (t+b)).card=Z.card := by
  have dis : Disjoint (live Z y b t) (live Z y b (t+b)) := by
    rw [disjoint_left]
    intro i a h
    simp only [live,mem_filter] at a h
    omega
  rw [← card_union_of_disjoint dis]
  congr 1
  ext i
  by_cases hi : i ∈ Z
  · have g : i ∈ live D y b z := eq ▸ hi
    simp only [live,mem_filter] at g
    simp only [mem_union,live,mem_filter,hi,true_and,iff_true]
    omega
  · simp [live,hi]

private theorem old_sum (sub : Z⊆D) (y : ι → ℕ) (b t : ℕ) :
    (live (D \ Z) y b t).card+(live Z y b t).card=(live D y b t).card := by
  have dis : Disjoint (live (D \ Z) y b t) (live Z y b t) := by
    rw [disjoint_left]
    exact fun _ a h => (mem_sdiff.mp (mem_filter.mp a).1).2 (mem_filter.mp h).1
  rw [← card_union_of_disjoint dis,live,live,← filter_union,sdiff_union_of_subset sub]
  rfl

/-- Removing a complete vertical layer preserves the same capacity. -/
theorem Timeline.contract (f : Timeline a b P R H C D y) (ha : 0<a) (hb : 0<b)
    (hp : 0<P) (hr : 0<R) (full : (live D y b z).card=R) :
    b≤H ∧ ∃ (T : Finset ι) (x : ι → ℕ),
      R+T.card=D.card ∧ Timeline a b P R (H-b) C T x := by
  let Z := live D y b z
  let T := D \ Z
  have sub : Z⊆D := live_sub _ _ _ _
  have inT (i) (hi : i ∈ T) := f.ver i (mem_sdiff.mp hi).1
  have pos : Z.Nonempty := card_pos.mp (full.symm ▸ hr)
  obtain ⟨i,mem⟩ := pos
  have level := f.ver i (sub mem)
  have tight (t) (h : Z⊆live D y b t) : live D y b t=Z :=
    (eq_of_subset_of_card_le h ((f.vertical_cap hp t).trans full.symm.le)).symm
  obtain ⟨c,hc⟩ := room (z:=z) ha f.hor f.ver (fun t h =>
    f.saturated hr ((congrArg Finset.card (tight t h)).trans full))
  have none (t) (h : Z⊆live D y b t) : live T y b t=∅ := by
    apply card_eq_zero.mp
    have e := old_sum sub y b t
    have g := tight t h
    have k : live Z y b t=Z := by
      apply Subset.antisymm (live_sub _ _ _ _)
      exact fun i hi => mem_filter.mpr ⟨hi,(mem_filter.mp (h hi)).2⟩
    rw [g,k] at e
    change (live T y b t).card+Z.card=Z.card at e
    omega
  obtain ⟨d,hd⟩ := room (z:=z) hb inT f.ver none
  refine ⟨by omega,T,shift y b z,?_,f.dis.mono_right (fun _ h => (mem_sdiff.mp h).1),hc,hd,?_⟩
  · rw [add_comm,← full]
    exact card_sdiff_add_card_eq_card sub
  intro t
  have small (u : ℕ) : (live C y a u).card*R+(live T y b u).card*P≤P*R := by
    have le : (live T y b u).card≤(live D y b u).card :=
      (Nat.le_add_right _ _).trans_eq (old_sum sub y b u)
    exact (Nat.add_le_add_left (Nat.mul_le_mul_right P le) _).trans (f.bound u)
  rcases le_total z t with h|lo
  · rw [late c h,late d h]
    exact small _
  rcases le_total (t+b) z with h|up
  · rw [early c h,early d h]
    exact small _
  rw [middle c lo up,middle d lo up]
  have x := f.bound t
  have y' := f.bound (t+b)
  have gone := (removed (Z:=Z) (D:=D) (y:=y) (z:=z) rfl lo up).trans full
  rw [← old_sum sub y b t] at x
  rw [← old_sum sub y b (t+b)] at y'
  unfold T
  linarith only [x,y',congrArg (fun m => m*P) gone]

/-- Repeat until fewer than R vertical intervals meet any one level. -/
theorem Timeline.peel (f : Timeline a b P R H C D y) (ha : 0<a) (hb : 0<b)
    (hp : 0<P) (hr : 0<R) :
    ∃ (q : ℕ) (T : Finset ι) (x : ι → ℕ), q*b≤H ∧ q*R+T.card=D.card ∧
      Timeline a b P R (H-q*b) C T x ∧ ∀ t, (live T x b t).card<R := by
  induction H using Nat.strong_induction_on generalizing D y with
  | h H ih =>
    by_cases exists_full : ∃ z, (live D y b z).card=R
    · obtain ⟨z,hz⟩ := exists_full
      obtain ⟨fits,T,x,size,t⟩ := f.contract ha hb hp hr hz
      obtain ⟨q,U,v,within,count,layout,thin⟩ := ih (H-b) (by omega) t
      refine ⟨q+1,U,v,?_,?_,?_,thin⟩
      · rw [add_mul,one_mul]
        omega
      · rw [add_mul,one_mul]
        omega
      · rw [add_mul,one_mul,show H-(q*b+b)=H-b-q*b by omega]
        exact layout
    · refine ⟨0,D,y,by simp,by simp,by simpa using f,?_⟩
      exact fun t => lt_of_le_of_ne (f.vertical_cap hp t) (fun e => exists_full ⟨t,e⟩)

#print axioms Timeline.contract
#print axioms Timeline.peel
end PalletLoading.Support.Sampling.Profile
