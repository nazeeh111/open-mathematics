import Packets

/-!
# A partition of consecutive integer ranks

When n = 12 k + 1 + 2 l, symmetric triples at magnitudes
k+i, 3k+i and 4k+2i leave only pairs and the central triple.
The encoding below uses disjoint packets of cardinalities two and three.
-/

namespace Balance.Groups
open Finset
variable {n P T : ℕ}

abbrev Element (P T : ℕ) := (Fin P × Fin 2) ⊕ (Fin T × Fin 3)

def tag : Element P T → Fin P ⊕ Fin T
  | .inl (i,_) => .inl i
  | .inr (i,_) => .inr i

private def mag (k i : ℤ) : ℤ :=
  if i < k-1 then i+2 else if i < 2*k-1 then i+k+2 else
    if i < 3*k-1 then 2*i+3 else i+3*k+2

private def pair (k i j : ℤ) := if j = 0 then mag k i else -mag k i

private def row (k i j : ℤ) : ℤ :=
  if j = 0 then k+i else if j = 1 then 3*k+i else -4*k-2*i

private def triple (k i j : ℤ) : ℤ :=
  if i = 0 then j-1 else if i ≤ k then row k i j else -row k (i-k) j

private def val (k : ℕ) : Element P T → ℤ
  | .inl (i,j) => pair k i.val j.val
  | .inr (i,j) => triple k i.val j.val

private lemma mag_inj (k i j : ℤ) (hk : 0 ≤ k) (h : mag k i = mag k j) : i = j := by
  unfold mag at h
  split_ifs at h <;> omega

private lemma bound_mag (k i l : ℤ) (hk : 1 ≤ k) (hi : 0 ≤ i)
    (hu : i+1 < 3*k+l) (_hl : 0 ≤ l) :
    2 ≤ mag k i ∧ mag k i ≤ 6*k+l := by
  unfold mag; split_ifs <;> omega

private lemma row_inj (k i j u v : ℤ) (hi : 1 ≤ i) (hi' : i ≤ k)
    (hj : 1 ≤ j) (hj' : j ≤ k) (hu : 0 ≤ u) (hu' : u < 3) (hv : 0 ≤ v) (hv' : v < 3)
    (h : row k i u = row k j v) : i = j ∧ u = v := by
  unfold row at h; split_ifs at h <;> omega

private lemma row_neg (k i j u v : ℤ) (hi : 1 ≤ i) (hi' : i ≤ k)
    (hj : 1 ≤ j) (hj' : j ≤ k) : row k i u ≠ -row k j v := by
  unfold row; split_ifs <;> omega

private lemma row_bounds (k i u : ℤ) (hi : 1 ≤ i) (hi' : i ≤ k) :
    (row k i u < -1 ∨ 1 < row k i u) ∧ -6*k ≤ row k i u ∧ row k i u ≤ 6*k := by
  unfold row; split_ifs <;> omega

private lemma apart (k i j u : ℤ) (hi : 0 ≤ i) (hj : 1 ≤ j) (hj' : j ≤ k) :
    mag k i ≠ row k j u ∧ mag k i ≠ -row k j u := by
  unfold mag row; split_ifs <;> omega

private lemma triple_inj (k i j u v : ℤ) (_hk : 1 ≤ k)
    (hi : 0 ≤ i) (hi' : i ≤ 2*k) (hj : 0 ≤ j) (hj' : j ≤ 2*k)
    (hu : 0 ≤ u) (hu' : u < 3) (hv : 0 ≤ v) (hv' : v < 3)
    (h : triple k i u = triple k j v) : i = j ∧ u = v := by
  have rb (a b : ℤ) (h₁ : 1 ≤ a) (h₂ : a ≤ k) := (row_bounds k a b h₁ h₂).1
  unfold triple at h
  split_ifs at h
  · omega
  · have := rb j v (by omega) (by omega); omega
  · have := rb (j-k) v (by omega) (by omega); omega
  · have := rb i u (by omega) (by omega); omega
  · exact row_inj _ _ _ _ _ (by omega) (by omega) (by omega) (by omega) hu hu' hv hv' h
  · exact False.elim (row_neg k i (j-k) u v (by omega) (by omega) (by omega) (by omega) h)
  · have := rb (i-k) u (by omega) (by omega); omega
  · exact False.elim (row_neg k j (i-k) v u (by omega) (by omega) (by omega) (by omega) h.symm)
  · obtain ⟨eq,uv⟩ := row_inj k (i-k) (j-k) u v (by omega) (by omega)
      (by omega) (by omega) hu hu' hv hv' (neg_inj.mp h)
    omega

private lemma pair_ne_triple (k i j u v : ℤ) (_hk : 1 ≤ k)
    (hi : 0 ≤ i) (hj : 0 ≤ j) (hj' : j ≤ 2*k) (hv : 0 ≤ v) (hv' : v < 3) :
    pair k i u ≠ triple k j v := by
  have hm : 2 ≤ mag k i := by unfold mag; split_ifs <;> omega
  unfold triple
  split
  · unfold pair; split <;> omega
  split
  · have := apart k i j v hi (by omega) (by omega)
    unfold pair; split <;> omega
  · have := apart k i (j-k) v hi (by omega) (by omega)
    unfold pair; split <;> omega

private lemma val_bounds (k l : ℕ) (hk : 1 ≤ k) (hp : P+1 = 3*k+l)
    (ht : T = 2*k+1) (w : Element P T) :
    -(6*(k:ℤ)+l) ≤ val k w ∧ val k w ≤ 6*(k:ℤ)+l := by
  rcases w with ⟨i,u⟩|⟨i,u⟩
  · have := bound_mag k i.val l (by omega) (by omega) (by omega) (by omega)
    simp only [val,pair]; split <;> omega
  · simp only [val,triple]
    split
    · omega
    split
    · have := row_bounds k i.val u.val (by omega) (by omega)
      omega
    · have := row_bounds k ((i.val:ℤ)-k) u.val (by omega) (by omega)
      omega

private lemma val_inj (k : ℕ) (hk : 1 ≤ k) (ht : T = 2*k+1) :
    Function.Injective (val (P:=P) (T:=T) k) := by
  intro a b he
  rcases a with ⟨i,u⟩|⟨i,u⟩ <;> rcases b with ⟨j,v⟩|⟨j,v⟩ <;> simp only [val] at he
  · have pos (i : Fin P) : 2 ≤ mag k i.val := by unfold mag; split_ifs <;> omega
    have mi := pos i
    have mj := pos j
    have hmi : mag k i.val = mag k j.val := by unfold pair at he; split_ifs at he <;> omega
    have hij := mag_inj _ _ _ (by omega) hmi
    have huv : u = v := by unfold pair at he; split_ifs at he <;> omega
    have eqi : i = j := by omega
    rw [eqi,huv]
  · exact False.elim (pair_ne_triple k i.val j.val u.val v.val (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) he)
  · exact False.elim (pair_ne_triple k j.val i.val v.val u.val (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) he.symm)
  · obtain ⟨e1,e2⟩ := triple_inj k i.val j.val u.val v.val (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) he
    have eqi : i = j := by omega
    have equ : u = v := by omega
    rw [eqi,equ]

private lemma encode (k l : ℕ) (hk : 1 ≤ k) (hp : P+1 = 3*k+l) (ht : T = 2*k+1)
    (hn : n = 12*k+1+2*l) :
    ∃ e : Element P T ≃ Fin n, ∀ w, ((e w).val : ℤ) - (n/2:ℕ) = val k w := by
  let f (w : Element P T) : Fin n :=
    ⟨(val k w + (n/2:ℕ)).toNat, by have := val_bounds k l hk hp ht w; omega⟩
  have hf (w : Element P T) : ((f w).val:ℤ) - (n/2:ℕ) = val k w := by
    have := val_bounds k l hk hp ht w
    simp only [f]
    omega
  have hi : Function.Injective f := by
    intro x y h
    apply val_inj k hk ht
    rw [← hf,← hf,h]
  have hc : Fintype.card (Element P T) = Fintype.card (Fin n) := by
    simp only [Element,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin]
    omega
  exact ⟨Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hi,hc⟩),hf⟩



private lemma left_sum {A : Type} [AddCommMonoid A] (f : Element P T → A)
    (i : Fin P) :
    (∑ x, if tag x = Sum.inl i then f x else 0) =
      ∑ j, f (.inl (i,j)) := by
  rw [Fintype.sum_sum_type,Fintype.sum_prod_type,Fintype.sum_prod_type]
  simp [tag, sum_ite_irrel]

private lemma right_sum {A : Type} [AddCommMonoid A] (f : Element P T → A)
    (i : Fin T) :
    (∑ x, if tag x = Sum.inr i then f x else 0) =
      ∑ j, f (.inr (i,j)) := by
  rw [Fintype.sum_sum_type,Fintype.sum_prod_type,Fintype.sum_prod_type]
  simp [tag, sum_ite_irrel]

theorem packet_partition (k l : ℕ) (hk : 1 ≤ k) (hp : P+1 = 3*k+l)
    (ht : T = 2*k+1) (hn : n = 12*k+1+2*l) :
    ∃ g : Fin n → Fin P ⊕ Fin T, (∀ a, size g (.inl a) = 2) ∧
      (∀ a, size g (.inr a) = 3) ∧
      ∀ a, ∑ u ∈ univ.filter (fun i => g i = a), ((u.val:ℤ) - (n/2:ℕ)) = 0 := by
  obtain ⟨e,he⟩ := encode k l hk hp ht hn
  let g (u : Fin n) := tag (e.symm u)
  have ge (w) : g (e w) = tag w := by simp [g]
  have sz (a) : size g a = ∑ x : Element P T, if tag x = a then (1:ℕ) else 0 := by
    rw [← for_perm g (Equiv.refl _) a]
    change (∑ x, if g x = a then (1:ℕ) else 0) = _
    rw [← Equiv.sum_comp e (fun x => if g x = a then (1:ℕ) else 0)]
    simp only [ge]
  refine ⟨g,?_,?_,?_⟩
  · intro a
    rw [sz,left_sum (fun _ : Element P T => (1:ℕ))]
    simp
  · intro a
    rw [sz,right_sum (fun _ : Element P T => (1:ℕ))]
    simp
  · intro a
    rw [sum_filter,← Equiv.sum_comp e
      (fun u => if g u = a then (u.val:ℤ) - (n/2:ℕ) else 0)]
    simp only [ge,he]
    cases a with
    | inl i =>
      rw [left_sum (val k)]
      norm_num [Fin.sum_univ_succ,val,pair]
    | inr i =>
      rw [right_sum (val k)]
      simp only [Fin.sum_univ_succ, val]
      norm_num [triple,row]
      split_ifs <;> ring

end Balance.Groups
