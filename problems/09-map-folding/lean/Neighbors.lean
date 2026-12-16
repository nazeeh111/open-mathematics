import HingeCoords

/-! Every horizontal and vertical unit edge occurs in the hinge list. -/
namespace ThreeRows.Columns
open Lift Transmission

variable {f : Program} {i s p a b r t k c : Nat} {x y : Cell}

def coupled (f : Program) (x y : Cell) (p : Nat) := Hinge f x y p ∨ Hinge f y x p

theorem paired (hs : s ≤ finish f) (hi : i < f.p)
    (h : covers (internal f s i) a b p) : coupled f ⟨s,i,a⟩ ⟨s,i,b⟩ p := by
  rcases h with h|h
  · exact .inl (.piece hs hi h)
  · exact .inr (.piece hs hi h)

theorem south (hr : r < 2) (hk : k < columns f) :
    coupled f (localCell f r k) (localCell f (r+1) k) (2+r) := by
  obtain ⟨i,s,c,hi,hs,hc,rfl⟩ := any_column hk
  rw [local_full hi hs hc,local_full hi hs hc]
  exact paired hs hi ((geometry f s i).2.1 r hr c hc)

def aligned (f : Program) (i r t : Nat) :=
  let (s,c) := locate (widths f i) (finish f+1) t
  site f i s r c

theorem within_pass (ht : t < length f i) :
    ∃ s c, s ≤ finish f ∧ c < widthAt f s i ∧ t = start f i s + c := by
  have h := found (w := widths f i) (n := finish f+1) (k := t) ht
  exact ⟨_,_,Nat.le_of_lt_succ h.1,h.2.1,h.2.2.symm⟩

theorem aligned_site (hs : s ≤ finish f) (hc : c < widthAt f s i) (r : Nat) :
    aligned f i r (start f i s + c) = site f i s r c := by
  have h := locate_sums (widths f i) (Nat.lt_succ_of_le hs) (c := c) hc
  change locate (widths f i) (finish f+1) (start f i s + c) = _ at h
  simp only [aligned,h]

theorem raw_aligned (hi : i < f.p) (ht : t < length f i)
    (eq : k = before f i + rev i (length f i) t) (r : Nat) :
    localCell f r k = aligned f i r t := by
  obtain ⟨s,c,hs,hc,rfl⟩ := within_pass ht
  rw [eq,aligned_site hs hc]
  exact local_full hi hs hc r

theorem in_pass_edge (hi : i < f.p) (hr : r < 3) (ht : t+1 < length f i) :
    coupled f (aligned f i r t) (aligned f i r (t+1)) (t%2) := by
  obtain ⟨s,c,hs,hc,rfl⟩ := within_pass (Nat.lt_of_succ_lt ht)
  have al := alignment f i hs
  rw [aligned_site hs hc]
  by_cases h : c+1 < widthAt f s i
  · have cp : c < widthAt f s i - 1 := by omega
    have eq : (start f i s + c)%2 = (parity (style f s)+c)%2 := by omega
    rw [eq,Nat.add_assoc,aligned_site hs h]
    exact paired hs hi ((geometry f s i).2.2 r hr c cp)
  · have cut : start f i s + c + 1 = start f i (s+1) + 0 := by rw [plus]; omega
    have ss : s < finish f := by
      apply Classical.byContradiction
      intro bad
      have : s = finish f := by omega
      rw [this] at cut ht
      unfold length at ht
      omega
    have last := (width_facts f s i).2.2.2
    have eq : (start f i s + c)%2 = lastPage (style f s) := by omega
    rw [eq,cut,aligned_site (Nat.succ_le_of_lt ss) (width_pos f (s+1) i),
        show c = widthAt f s i - 1 by omega]
    exact .inl (.cut ss hi hr)

theorem between (hi : i+1 < f.p) (hr : r < 3) (eq : k+1 = before f (i+1)) :
    coupled f (localCell f r k) (localCell f r (k+1)) (k%2) := by
  let d := i%2 == 1
  have a := (local_global (end_valid (f := f) (i := i) (by omega) hr d)).2.2
  have b := (local_global (end_valid hi hr d)).2.2
  have ends := ends_meet f i r
  have ea : col f (endCell f d i r) = k := Nat.succ.inj (ends.1.trans eq.symm)
  have eb : col f (endCell f d (i+1) r) = k+1 := ends.2.trans eq.symm
  rw [end_row,ea] at a
  rw [end_row,eb] at b
  have even := even_before f (i+1)
  rw [a,b,show k%2 = 1 by omega]
  have h := Hinge.turn hi hr
  rcases turn_order f i r with u|u <;> rw [u.1,u.2] at h
  · exact .inl h
  · exact .inr h

theorem east (hr : r < 3) (hk : k+1 < columns f) :
    coupled f (localCell f r k) (localCell f r (k+1)) (k%2) := by
  have h := found (w := length f) (n := f.p) (k := k) (Nat.lt_of_succ_lt hk)
  generalize locate (length f) f.p k = u at h
  obtain ⟨i,t⟩ := u
  change i < f.p ∧ t < length f i ∧ before f i + t = k at h
  by_cases ht : t+1 < length f i
  · have even := even_before f i
    by_cases he : i%2 = 0
    · have eq : k = before f i + rev i (length f i) t := by rw [rev,if_pos he,h.2.2]
      have eq' : k+1 = before f i + rev i (length f i) (t+1) := by
        rw [rev,if_pos he]; omega
      rw [show k%2 = t%2 by omega,raw_aligned h.1 h.2.1 eq,raw_aligned h.1 ht eq']
      exact in_pass_edge h.1 hr ht
    · let v := length f i - 2 - t
      have hv : v+1 < length f i := by unfold v; omega
      have eq : k = before f i + rev i (length f i) (v+1) := by
        unfold v; rw [rev,if_neg he]; omega
      have eq' : k+1 = before f i + rev i (length f i) v := by
        unfold v; rw [rev,if_neg he]; omega
      have e := even_length f i
      rw [show k%2 = v%2 by unfold v; omega,raw_aligned h.1 hv eq,
        raw_aligned h.1 (Nat.lt_of_succ_lt hv) eq']
      exact Or.symm (in_pass_edge h.1 hr hv)
  · have eq : k+1 = before f (i+1) := by rw [more]; omega
    have hi : i+1 < f.p := by
      apply Classical.byContradiction
      intro bad
      rw [show i+1 = f.p by omega] at eq
      unfold columns at hk
      omega
    exact between hi hr eq

end ThreeRows.Columns
