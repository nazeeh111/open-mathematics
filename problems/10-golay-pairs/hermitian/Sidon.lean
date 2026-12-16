import OddEnergy

/-! With a prescribed first part of the congruence row there is no
solution of small weight away from the two coordinate directions. -/
namespace GolayNeighbour
open GolayDivision GolayShort Finset
set_option maxHeartbeats 5000000
set_option Elab.async false
noncomputable section

def uniqueDiff (S : Finset ℤ) : Prop :=
  ∀ s∈S, ∀ t∈S, ∀ i∈S, ∀ j∈S, t<s → j<i → s-t=i-j → s=i

def mark (x : R) (d : ℕ) := x.support.filter fun i => ¬(d:ℤ) ∣ x i

lemma bad_mark {d : ℕ} {x : R} {i : ℤ} (h : ¬(d:ℤ) ∣ x i) :
    i∈mark x d := by
  refine mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr ?_,h⟩
  intro z; rw [z] at h; exact h (dvd_zero _)

lemma mark_exists {d : ℕ} {x : R} (h : ¬(d:R) ∣ x) : (mark x d).Nonempty := by
  rw [dvd_iff] at h
  obtain ⟨i,b⟩:=not_forall.mp h
  exact ⟨i,bad_mark b⟩

structure Prefix (X Y : R) (S : Finset ℤ) (b : ℤ) : Prop where
  zero : 0∈S
  range : ∀ i∈S, 0≤i ∧ i≤b
  distinct : uniqueDiff S
  x : ∀ i, i≤b → X i = if i=0 then 1 else 0
  y : ∀ i, i≤b → Y i = if i∈S then 1 else 0

variable {d : ℕ} {X Y u v : R} {S : Finset ℤ} {b a : ℤ}

lemma at_start (p : Prefix X Y S b)
    (f : (d:R) ∣ X*v-Y*u) (h : ∀ i<a,(d:ℤ) ∣ v i)
    (k : ∀ i<a,(d:ℤ) ∣ u i) {s : ℤ} (m : s∈S)
    (miss : ∀ t∈S,t<s → u (a+s-t)=0) :
    (d:ℤ) ∣ v (a+s)-u a := by
  have ux : (d:ℤ) ∣ (X*v) (a+s)-v (a+s) := by
    have z : 0∈X.support := Finsupp.mem_support_iff.mpr
      (by rw [p.x 0 (p.range _ p.zero).2,if_pos rfl];decide)
    rw [mulCoeff,Finsupp.sum,←add_sum_erase _ _ z,
      p.x 0 (p.range _ p.zero).2,if_pos rfl,one_mul,sub_zero,add_sub_cancel_left]
    apply dvd_sum
    intro j hj
    obtain ⟨ne,mem⟩:=mem_erase.mp hj
    have high : b<j := by
      by_contra! e
      exact Finsupp.mem_support_iff.mp mem ((p.x j e).trans (if_neg ne))
    exact dvd_mul_of_dvd_right (h _ (by have:=(p.range s m).2;omega)) _
  have uy : (d:ℤ) ∣ (Y*u) (a+s)-u a := by
    have z : s∈Y.support := Finsupp.mem_support_iff.mpr
      (by rw [p.y s (p.range s m).2,if_pos m];decide)
    rw [mulCoeff,Finsupp.sum,←add_sum_erase _ _ z,
      p.y s (p.range s m).2,if_pos m,one_mul,add_sub_cancel_right,add_sub_cancel_left]
    apply dvd_sum
    intro j hj
    obtain ⟨ne,mem⟩:=mem_erase.mp hj
    apply dvd_mul_of_dvd_right
    rcases lt_or_gt_of_ne ne with e|e
    · have mem' : j∈S := by
        by_contra hn
        exact Finsupp.mem_support_iff.mp mem
          ((p.y j (by have:=(p.range s m).2;omega)).trans (if_neg hn))
      rw [miss j mem' e];exact dvd_zero _
    · exact k _ (by omega)
  have w:=(dvd_iff d _).mp f (a+s)
  rw [Finsupp.sub_apply] at w
  rw [show v (a+s)-u a=((X*v) (a+s)-(Y*u) (a+s)) -
    ((X*v) (a+s)-v (a+s))+((Y*u) (a+s)-u a) by ring]
  exact dvd_add (dvd_sub w ux) uy

theorem prefix_count (p : Prefix X Y S b)
    (f : (d:R) ∣ X*v-Y*u) (non : ¬((d:R) ∣ u ∧ (d:R) ∣ v)) :
    S.card < u.support.card+v.support.card := by
  let W := mark u d ∪ mark v d
  have hw : W.Nonempty := by
    by_cases nu : (d:R) ∣ u
    · obtain ⟨i,hi⟩:=mark_exists (show ¬(d:R)∣v from fun h => non ⟨nu,h⟩)
      exact ⟨i,mem_union_right _ hi⟩
    · obtain ⟨i,hi⟩:=mark_exists nu
      exact ⟨i,mem_union_left _ hi⟩
  let j:=W.min' hw
  have left (i : ℤ) (low : i<j) : i∉W :=
    fun hi => (not_le.mpr low) (min'_le _ _ hi)
  have h (i : ℤ) (l : i<j) : (d:ℤ)∣v i := by
    by_contra c;exact left i l (mem_union_right _ (bad_mark c))
  have k (i : ℤ) (l : i<j) : (d:ℤ)∣u i := by
    by_contra c;exact left i l (mem_union_left _ (bad_mark c))
  have head : ¬(d:ℤ)∣u j := by
    intro bad
    have t:=at_start p f h k p.zero (by
      intro i hi e
      have:=(p.range i hi).1
      omega)
    rw [add_zero] at t
    have q : (d:ℤ)∣v j := by simpa using dvd_add t bad
    rcases mem_union.mp (min'_mem W hw) with a|a
    · exact (mem_filter.mp a).2 bad
    · exact (mem_filter.mp a).2 q
  let Z:=S.filter (fun s => v (j+s)=0)
  have witness (s : ℤ) (hs : s∈Z) :
      ∃ t∈S, t<s ∧ u (j+s-t)≠0 := by
    obtain ⟨m,zero⟩:=mem_filter.mp hs
    by_contra! e
    have q:=at_start p f h k m e
    rw [zero,zero_sub,dvd_neg] at q
    exact head q
  choose! t mt low nt using witness
  have cnt : Z.card ≤ (u.support.erase j).card := by
    apply Finset.card_le_card_of_injOn (fun s => j+s-t s)
    · intro s hs
      exact mem_erase.mpr ⟨by have:=low s hs;omega,Finsupp.mem_support_iff.mpr (nt s hs)⟩
    · intro r hr s hs eq
      exact p.distinct r (mem_filter.mp hr).1 (t r) (mt r hr) s (mem_filter.mp hs).1
        (t s) (mt s hs) (low r hr) (low s hs) (by dsimp at eq;omega)
  have more : (S.filter (fun s => ¬v (j+s)=0)).card ≤ v.support.card := by
    apply Finset.card_le_card_of_injOn (fun s => j+s)
    · intro s hs;exact Finsupp.mem_support_iff.mpr (mem_filter.mp hs).2
    · intro r _ s _ e;exact add_left_cancel e
  let V:=S.filter (fun s => ¬v (j+s)=0)
  have incl : S ⊆ Z ∪ V := by
    intro z hz
    rw [mem_union]
    by_cases ne : v (j+z)=0
    · exact Or.inl (mem_filter.mpr ⟨hz,ne⟩)
    · exact Or.inr (mem_filter.mpr ⟨hz,ne⟩)
  have eq : S.card ≤ Z.card+(S.filter (fun s => ¬v (j+s)=0)).card :=
    le_trans (card_le_card incl) (card_union_le Z V)
  have ju : j∈u.support := (mem_filter.mp (bad_mark head)).1
  have pos:=Finset.card_pos.mpr (show u.support.Nonempty from ⟨j,ju⟩)
  rw [card_erase_of_mem ju] at cnt
  omega

theorem gap_mass (p : Prefix X Y S b)
    (w : d^2≤S.card) (f : (d:R) ∣ X*v-Y*u)
    (non : ¬((d:R) ∣ u ∧ (d:R) ∣ v)) :
    (d:ℤ)^2 < mass u v := by
  have t:=prefix_count p f non
  have e:=card_energy u
  have r:=card_energy v
  have x : (d:ℤ)^2≤(S.card:ℤ) := by exact_mod_cast w
  unfold mass
  omega

#print axioms prefix_count
#print axioms gap_mass
end
end GolayNeighbour
