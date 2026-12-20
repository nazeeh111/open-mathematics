import Balance

/-!
# Distinct indices for the final integer correction

The two differences are encoded with four distinct index slots per
coordinate. This theorem uses the actual number J of available pairs.
-/

namespace Balance.Correction
open Finset

lemma available (s : Finset ℕ) (J d : ℕ) (hd : 0 < d)
    (hs : 2*s.card + d < J) :
    ∃ a b : ℕ, a < J ∧ b < J ∧ a ∉ s ∧ b ∉ s ∧ a ≠ b ∧ a = b+d := by
  let bad := s ∪ s.image (fun x => x-d)
  have hb : bad.card ≤ 2*s.card := by
    have := (card_union_le s (s.image (fun x => x-d))).trans
      (Nat.add_le_add_left card_image_le s.card)
    unfold bad
    omega
  have he : ∃ i ∈ range (J-d), i ∉ bad := by
    by_contra! h
    have hsub : range (J-d) ⊆ bad := fun i hi => h i hi
    have := card_le_card hsub
    rw [card_range] at this
    omega
  obtain ⟨i,hi,hout⟩ := he
  rw [mem_range] at hi
  refine ⟨i+d,i,by omega,by omega,?_,?_,by omega,rfl⟩
  · exact fun h => hout (mem_union.mpr (Or.inr (mem_image.mpr ⟨i+d,h,by omega⟩)))
  · exact fun h => hout (mem_union.mpr (Or.inl h))

lemma signed_available (s : Finset ℕ) (J : ℕ) (d : ℤ) (hd : d ≠ 0)
    (hs : 2*s.card + d.natAbs < J) :
    ∃ a b : ℕ, a < J ∧ b < J ∧ a ∉ s ∧ b ∉ s ∧ a ≠ b ∧ (a : ℤ)-b = d := by
  obtain ⟨a,b,ha,hb,ua,ub,ne,e⟩ := available s J d.natAbs (by omega) hs
  by_cases h : d < 0
  · exact ⟨b,a,hb,ha,ub,ua,ne.symm,by omega⟩
  · exact ⟨a,b,ha,hb,ua,ub,ne,by omega⟩

variable {ι : Type}

def Slots (f : ι → Bool → ℕ) (s : Finset ι) : Finset ℕ :=
  s.image (fun i => f i true) ∪ s.image (fun i => f i false)

lemma slots_le (f : ι → Bool → ℕ) (s : Finset ι) : (Slots f s).card ≤ 2*s.card := by
  have h := (card_union_le (s.image fun i => f i true) (s.image fun i => f i false)).trans
    (Nat.add_le_add card_image_le card_image_le)
  unfold Slots
  omega

lemma in_slots (f : ι → Bool → ℕ) (s : Finset ι) (i : ι) (hi : i ∈ s) (b : Bool) :
    f i b ∈ Slots f s := by
  cases b
  · exact mem_union.mpr (Or.inr (mem_image_of_mem _ hi))
  · exact mem_union.mpr (Or.inl (mem_image_of_mem _ hi))

theorem differences [DecidableEq ι] (d : ι → ℤ) (s : Finset ι) (J : ℕ) (hj : 8*s.card ≤ J)
    (hd : ∀ i ∈ s, d i ≠ 0 ∧ 2*(d i).natAbs ≤ J) :
    ∃ f : ι → Bool → ℕ, (∀ i ∈ s, ∀ b, f i b < J) ∧
      (∀ i ∈ s, (f i true : ℤ)-f i false = d i) ∧
      ∀ i ∈ s, ∀ j ∈ s, ∀ x y, f i x = f j y → i = j ∧ x = y := by
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ _ => 0,by simp⟩
  | @insert a s ha ih =>
    have hlt : s.card < (insert a s).card :=
      card_lt_card ⟨subset_insert _ _,fun h => ha (h (mem_insert_self _ _))⟩
    obtain ⟨f,hf,he,hi⟩ :=
      ih (by omega) (fun i h => hd i (mem_insert_of_mem h))
    obtain ⟨ne,hda⟩ := hd a (mem_insert_self _ _)
    obtain ⟨u,v,hu,hv,fu,fv,uv,ed⟩ := signed_available (Slots f s) J (d a) ne
      (by have := slots_le f s; omega)
    let g (i : ι) (b : Bool) := if i = a then (if b then u else v) else f i b
    have ga (b) : g a b ∉ Slots f s := by cases b <;> simp [g,fu,fv]
    have gs (i) (h : i ∈ s) (b) : g i b = f i b := by
      have h' : i ≠ a := fun h' => ha (h' ▸ h)
      simp [g,h']
    refine ⟨g,?_,?_,?_⟩
    · intro i h b
      rcases mem_insert.mp h with rfl|hin
      · cases b <;> simp [g,hu,hv]
      · rw [gs i hin]; exact hf i hin b
    · intro i h
      rcases mem_insert.mp h with rfl|hin
      · simpa [g] using ed
      · rw [gs i hin,gs i hin]; exact he i hin
    · intro i h j h' x y eq
      rcases mem_insert.mp h with ria|hin
      · subst i
        rcases mem_insert.mp h' with rja|hjn
        · subst j
          cases x <;> cases y <;> simp_all only [g, if_true, Bool.false_eq_true, if_false,
            uv, ne_comm.mp uv, and_self, not_false_eq_true]
        · rw [gs j hjn] at eq
          exact False.elim (ga x (eq.symm ▸ in_slots f s j hjn y))
      · rw [gs i hin] at eq
        rcases mem_insert.mp h' with rja|hjn
        · subst j
          exact False.elim (ga y (eq ▸ in_slots f s i hin x))
        · rw [gs j hjn] at eq
          exact hi i hin j hjn x y eq

theorem correction (h J : ℕ) (hJ : 30*h ≤ J) (z : Fin h → ℤ)
    (hz : ∀ i, 3*(z i).natAbs ≤ J) :
    ∃ f : (Fin h × Bool) → Bool → ℕ, (∀ i b, f i b < J) ∧
      (∀ i j x y, f i x = f j y → i = j ∧ x = y) ∧
      ∀ i, (f (i,true) true : ℤ) - f (i,true) false +
        ((f (i,false) true : ℤ) - f (i,false) false) = z i := by
  let first (i) : ℤ := if z i = 1 then -1 else 1
  let d (x : Fin h × Bool) := if x.2 then first x.1 else z x.1 - first x.1
  have hb : 8*(univ : Finset (Fin h × Bool)).card ≤ J := by
    simp only [card_univ,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin]
    omega
  have hd : ∀ i ∈ univ, d i ≠ 0 ∧ 2*(d i).natAbs ≤ J := by
    rintro ⟨i,b⟩ _
    have := hz i
    have : 0 < h := Nat.zero_lt_of_lt i.isLt
    cases b <;> simp only [d,first, Bool.false_eq_true, if_true,if_false] <;>
      split_ifs <;> omega
  obtain ⟨f,hf,he,hi⟩ := differences d univ J hb hd
  refine ⟨f,fun i => hf i (mem_univ i),fun i j => hi i (mem_univ i) j (mem_univ j),?_⟩
  intro i
  rw [he _ (mem_univ _), he _ (mem_univ _)]
  simp [d]

end Balance.Correction
