import CapCell

namespace Morgan.Chart
open DiskWords

variable {L : Nat} {t : Tape} {s : Slice} {A Z : Test}

theorem initial_same (s : Slice) (t : Tape) (p : 1<s.len) :
    s.init.letter t 0=s.letter t 0 := by
  cases l : s.back <;> simp [Slice.init,Slice.letter,Slice.take,l] <;> congr 1 <;> omega

theorem cap_complete (u : Balanced t L Z) (v : Available t L s.len A)
    (h : s.Fits L) (m : Plain (s.read t)) : cap t Z A s=true := by
  obtain ⟨_,c⟩ := m.fill
  have p := c.bounds.1
  rw [Slice.size] at p
  have f : s.init.Fits L := h.take (by omega)
  have g : s.tail.Fits L := h.drop (by omega)
  have b := Slice.size s t
  simp only [cap,if_neg (Nat.ne_of_gt p),Bool.or_eq_true,Bool.and_eq_true,
    beq_iff_eq,decide_eq_true_eq,scan_true,branch,or_assoc]
  clear c
  generalize e : s.read t = w at m b
  cases m with
  | leaf =>
    simp only [List.length_singleton] at b
    left
    refine ⟨b.symm,?_⟩
    rw [show s.len-1=0 by omega]
    exact (Slice.first e).1
  | @skip x d a l =>
    obtain ⟨j,k⟩ := Slice.last e
    right;left
    change s.init.read t=x at j
    exact ⟨k.symm ▸ l,(v _ f (by simp;omega)).mpr (by rw [j];exact a)⟩
  | @pass x d a l z =>
    simp only [List.length_cons,List.length_append,List.length_nil] at b
    have e' : s.read t=(d::x)++[d] := e
    obtain ⟨r,j⟩ := Slice.last e'
    change s.init.read t=d::x at r
    obtain ⟨y,q⟩ := Slice.first r
    change s.init.tail.read t=x at q
    rw [initial_same _ _ (by omega)] at y
    have w : s.init.tail.Fits L := f.drop (by simp;omega)
    right;right;left
    rw [j,y]
    exact ⟨⟨⟨⟨by omega,l⟩,rfl⟩,(v _ w (by simp;omega)).mpr (by rwa [q])⟩,
      (u _ w).mpr (by rwa [q])⟩
  | @split x y a d z =>
    simp only [List.length_cons,List.length_append] at b
    obtain ⟨j,k,r⟩ := Slice.middle e
    have w := h.drop (show x.length+1≤s.len by omega)
    right;right;right
    refine ⟨x.length,by omega,Or.inl ?_⟩
    exact ⟨⟨⟨k,(v _ (h.take (by omega)) (by simp;omega)).mpr (by rwa [j])⟩,
      (v _ w (by simp;omega)).mpr (by rwa [r])⟩,(u _ w).mpr (by rwa [r])⟩
  | @lower x y a d z =>
    simp only [List.length_cons,List.length_nil,List.length_reverse,List.length_append] at b
    obtain ⟨j,k⟩ := Slice.last e
    change s.init.read t=x++y.reverse at j
    obtain ⟨r,q⟩ := Slice.decode j
    have i : x.length≤s.init.len := by simp;omega
    have w := (f.drop i).flip
    right;right;right
    refine ⟨x.length,by omega,Or.inr (Or.inl ?_)⟩
    exact ⟨⟨⟨k,(v _ (f.take i) (by simp;omega)).mpr (by rwa [r])⟩,
      (v _ w (by simp;omega)).mpr (by simpa [q])⟩,(u _ w).mpr (by simpa [q])⟩
  | @raise x y a d z =>
    simp only [List.length_cons,List.length_reverse,List.length_append] at b
    obtain ⟨j,k⟩ := Slice.first e
    change s.tail.read t=x.reverse++y at k
    obtain ⟨r,q⟩ := Slice.decode k
    rw [List.length_reverse] at r q
    have i : x.length≤s.tail.len := by simp;omega
    right;right;right
    refine ⟨x.length,by omega,Or.inr (Or.inr ?_)⟩
    exact ⟨⟨⟨j,(v _ (g.take i).flip (by simp;omega)).mpr (by simpa [r])⟩,
      (v _ (g.drop i) (by simp;omega)).mpr (by rwa [q])⟩,
      (u _ h).mpr (by rw [e,rise_test a];exact z)⟩

theorem cap_iff (u : Balanced t L Z) (v : Available t L s.len A)
    (h : s.Fits L) : cap t Z A s=true ↔ Plain (s.read t) :=
  ⟨cap_sound u v h,cap_complete u v h⟩

#print axioms cap_iff
end Morgan.Chart
