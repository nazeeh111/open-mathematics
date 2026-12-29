import Barrier.Cube

/-! A small number of additional slots excludes every separated
tuple, even if the tentative tables that survive are not codewords.
The masks and candidate pool may depend on all the slot maps. -/

open Finset
open scoped Classical BigOperators
noncomputable section

namespace Direct.Sieve

variable {X I : Type} {u : ℕ}

def rest (hit : X → I → Prop) (A : Finset X) (S : Finset I) :=
  A.filter fun x => ∀ i ∈ S, ¬ hit x i

variable (hit : X → I → Prop) (A : Finset X) (B : Finset I)

/-- Choose a column meeting at least a 1/u fraction of the rows. -/
theorem step (active : B.Nonempty)
    (many : ∀ x ∈ A, B.card ≤ u * (B.filter (hit x)).card) :
    ∃ i ∈ B, A.card ≤ u * (A.filter fun x => hit x i).card := by
  obtain ⟨i,hi,top⟩ := exists_max_image B (fun j => (A.filter fun x => hit x j).card) active
  refine ⟨i,hi,?_⟩
  have lower := sum_le_sum many
  have upper := sum_le_sum (s := B) (fun j hj => Nat.mul_le_mul_left u (top j hj))
  rw [sum_const,nsmul_eq_mul, Nat.cast_id] at lower
  rw [sum_const,nsmul_eq_mul, Nat.cast_id] at upper
  have both : (∑ x ∈ A, u * (B.filter (hit x)).card) =
      ∑ i ∈ B, u * (A.filter fun x => hit x i).card := by
    simp only [card_filter,Finset.mul_sum]
    rw [sum_comm]
  apply Nat.le_of_mul_le_mul_left _ (card_pos.mpr active)
  rw [mul_comm _ A.card]
  exact lower.trans (both.le.trans upper)

theorem shrink (active : B.Nonempty) (hu : 0 < u)
    (many : ∀ x ∈ A, B.card ≤ u * (B.filter (hit x)).card) (t : ℕ) :
    ∃ S ⊆ B, S.card ≤ t ∧ (rest hit A S).card*u^t ≤ A.card*(u-1)^t := by
  induction t generalizing A
  · exact ⟨∅,empty_subset _,by simp,by simp [rest]⟩
  rename_i t ih
  obtain ⟨i,hi,kill⟩ := step hit A B active many
  let C := A.filter fun x => ¬ hit x i
  have less : C.card*u ≤ A.card*(u-1) := by
    have part : (A.filter fun x => hit x i).card + C.card = A.card := filter_card_add_filter_neg_card_eq_card (s := A) (fun x => hit x i)
    have dec : u - 1 + 1 = u := by omega
    linarith only [kill,congrArg (fun k => k*u) part,congrArg (fun k => A.card*k) dec]
  obtain ⟨S,sub,cost,ok⟩ := ih C (fun x hx => many x (mem_filter.mp hx).1)
  refine ⟨insert i S,insert_subset hi sub,(card_insert_le i S).trans (Nat.succ_le_succ cost),?_⟩
  have eq : rest hit A (insert i S) = rest hit C S := by
    ext x
    simp [C,rest,and_assoc]
  rw [eq,pow_succ,pow_succ]
  linarith only [Nat.mul_le_mul_right u ok,Nat.mul_le_mul_right ((u-1)^t) less]

theorem half_step (u : ℕ) (hu : 0 < u) : 2*(u-1)^u ≤ u^u := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hu)
  simp only [Nat.succ_sub_one]
  by_cases hr : r = 0
  · simp [hr]
  have bern : ∀ k : ℕ, (r+k)*r^k ≤ r*(r+1)^k := by
    intro k
    induction k
    · simp
    rename_i k ih
    rw [pow_succ,pow_succ]
    linarith only [Nat.mul_le_mul_right (r+1) ih,Nat.zero_le (k*r^k)]
  apply Nat.le_of_mul_le_mul_left _ (Nat.pos_of_ne_zero hr)
  rw [← mul_assoc]
  exact (Nat.mul_le_mul_right _ (show r*2 ≤ r+r.succ by omega)).trans (bern _)

/-- An integral version of the geometric decrease. A universe
of fewer than 2^l candidates can be exhausted using u*l slots. -/
theorem hit_all (active : B.Nonempty) (hu : 0 < u)
    (many : ∀ x ∈ A, B.card ≤ u * (B.filter (hit x)).card)
    {l : ℕ} (room : A.card < 2^l) :
    ∃ S ⊆ B, S.card ≤ u*l ∧ ∀ x ∈ A, ∃ i ∈ S, hit x i := by
  obtain ⟨S,sub,short,bound⟩ := shrink hit A B active hu many (u*l)
  refine ⟨S,sub,short,?_⟩
  intro x hx
  by_contra! none
  have member : x ∈ rest hit A S := mem_filter.mpr ⟨hx,none⟩
  have low := Nat.le_mul_of_pos_left (u^(u*l)) (card_pos.mpr ⟨x,member⟩)
  have upper := Nat.pow_le_pow_left (half_step u hu) l
  rw [mul_pow,← pow_mul,← pow_mul] at upper
  have high := Nat.mul_le_mul_right (2^l) (low.trans bound)
  have back := Nat.mul_le_mul_left A.card upper
  rw [mul_assoc, mul_comm ((u-1)^(u*l))] at high
  rw [mul_comm (u^(u*l))] at high
  exact (not_le.mpr room) (Nat.le_of_mul_le_mul_right (high.trans back) (Nat.pow_pos hu))

variable {C Y : Type} {q e : ℕ} [Fintype I]
  (symbol : I → C → Y) (mask : Finset (I × Y))

def used {b : ℕ} (v : Fin b → C) : Finset (I × Y) :=
  univ.image (fun w : I × Fin b => (w.1,symbol w.1 (v w.2)))

def failsAt (x : C) (i : I) : Prop := (i,symbol i x) ∉ mask

def alive (S : Finset I) (x : C) : Prop :=
  ∀ i ∈ S, (i,symbol i x) ∈ mask

def separated {b : ℕ} (far : C → C → Prop) (v : Fin b → C) : Prop :=
  ∀ i j, i ≠ j → far (v i) (v j)


/-- At least one individual candidate misses a 1/u fraction of the
slots. The count of distinct missing symbols is essential here. -/
theorem heavy (v : Fin (q+1) → C)
    (gap : Fintype.card I*(q+1)+u*mask.card ≤ u*(used symbol v).card) :
    ∃ j, (univ : Finset I).card ≤ u * (univ.filter (failsAt symbol mask (v j))).card := by
  let bad := fun j => univ.filter (failsAt symbol mask (v j))
  let billed := fun j => (bad j).image (fun i => (i,symbol i (v j)))
  obtain ⟨a,_,best⟩ := exists_max_image univ (fun j => (bad j).card) univ_nonempty
  refine ⟨a,?_⟩
  have sub : used symbol v ⊆ mask ∪ univ.biUnion billed := by
    intro z hz
    obtain ⟨⟨i,j⟩,_,rfl⟩ := mem_image.mp hz
    apply mem_union.mpr
    by_cases marked : (i,symbol i (v j)) ∈ mask
    · exact Or.inl marked
    exact Or.inr (mem_biUnion.mpr ⟨j,mem_univ _,mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,marked⟩,rfl⟩⟩)
  have pay := card_biUnion_le_card_mul univ billed (bad a).card
    (fun j hj => card_image_le.trans (best j hj))
  have cap := (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add_left pay _))
  rw [card_univ,Fintype.card_fin] at cap
  rw [card_univ]
  apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos q)
  change _ ≤ u * (bad a).card * _
  linarith only [gap,Nat.mul_le_mul_left u cap]

/-- The same u*e slots exclude all separated (q+1)-tuples, with
no q factor in the budget for witnessing those slots. -/
theorem reduce [Fintype C] [Nonempty I] (far : C → C → Prop)
    (hu : 0 < u) (pool : Fintype.card C < 2^e)
    (enough : ∀ v : Fin (q+1) → C, separated far v →
      Fintype.card I*(q+1)+u*mask.card ≤ u*(used symbol v).card) :
    ∃ S : Finset I, S.card ≤ u*e ∧
      ∀ v : Fin (q+1) → C, separated far v → ¬ ∀ j, alive symbol mask S (v j) := by
  let A := univ.filter fun c => (univ : Finset I).card ≤ u * (univ.filter (failsAt symbol mask c)).card
  obtain ⟨S,_,limit,cover⟩ := hit_all (failsAt symbol mask) A univ univ_nonempty hu
    (fun _ hv => (mem_filter.mp hv).2) (lt_of_le_of_lt (card_le_univ A) pool)
  refine ⟨S,limit,?_⟩
  intro v sep all
  obtain ⟨j,large⟩ := heavy symbol mask v (enough v sep)
  obtain ⟨i,hi,bad⟩ := cover (v j) (mem_filter.mpr ⟨mem_univ _,large⟩)
  exact bad (all j i hi)

theorem small_net [Fintype C] (keep : C → Prop)
    (far : C → C → Prop) (sym : ∀ c d, far c d → far d c) (irr : ∀ c, ¬far c c)
    (no : ∀ v : Fin (q+1) → C, separated far v → ¬ ∀ j, keep (v j)) :
    ∃ D : Finset C, D.card ≤ q ∧ (∀ d ∈ D, keep d) ∧ ∀ c, keep c → ∃ d ∈ D, ¬far c d := by
  let good := fun A : Finset C => (∀ d ∈ A, keep d) ∧ ∀ c ∈ A, ∀ d ∈ A, c ≠ d → far c d
  let F := univ.filter good
  have empty : ∅ ∈ F := mem_filter.mpr ⟨mem_univ _,by simp [good]⟩
  obtain ⟨D,hD,best⟩ := exists_max_image F card ⟨_,empty⟩
  obtain ⟨stays,distant⟩ := (mem_filter.mp hD).2
  refine ⟨D,?_,stays,?_⟩
  · by_contra! large
    obtain ⟨j⟩ := Function.Embedding.nonempty_of_card_le (show Fintype.card (Fin (q+1)) ≤ Fintype.card D by simpa using large)
    let v := fun i => (j i).val
    refine no v ?_ (fun i => stays _ (j i).property)
    intro s t ne
    exact distant _ (j s).property _ (j t).property (fun he => ne (j.injective (Subtype.ext he)))
  intro c hc
  by_contra! apart
  have miss : c ∉ D := fun h => irr c (apart c h)
  have added : insert c D ∈ F := by
    refine mem_filter.mpr ⟨mem_univ _,?_,?_⟩
    · intro d hd; rcases mem_insert.mp hd with rfl | hd; exact hc; exact stays d hd
    intro r hr s hs ne
    rcases mem_insert.mp hr with rfl | hrD
    · exact apart _ ((mem_insert.mp hs).resolve_left (Ne.symm ne))
    rcases mem_insert.mp hs with rfl | hs
    · exact sym _ _ (apart _ hrD)
    exact distant r hrD s hs ne
  have over := best _ added
  rw [card_insert_of_not_mem miss] at over
  omega

theorem clusters [Fintype C] [Nonempty I]
    (far : C → C → Prop) (sym : ∀ x y, far x y → far y x)
    (irr : ∀ x, ¬ far x x) (hu : 0 < u) (pool : Fintype.card C < 2^e)
    (enough : ∀ v : Fin (q+1) → C, separated far v →
      Fintype.card I*(q+1)+u*mask.card ≤ u*(used symbol v).card) :
    ∃ (S : Finset I) (D : Finset C), S.card ≤ u*e ∧ D.card ≤ q ∧
      (∀ y ∈ D, alive symbol mask S y) ∧
      ∀ x, alive symbol mask S x → ∃ y ∈ D, ¬far x y := by
  obtain ⟨S,limit,ok⟩ := reduce symbol mask far hu pool enough
  obtain ⟨D,hd⟩ := small_net _ far sym irr ok
  exact ⟨S,D,limit,hd⟩

end Direct.Sieve
