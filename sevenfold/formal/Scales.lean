import Tours

/-! A fixed left or right end permits only two groups of comparable sizes. -/
namespace Nets
open Plan

def endAt (p : Placement) (left : Bool) : Int :=
  if left then p.s else p.s+p.p.width

variable {w : Word} {u v0 d : Int} {L : Bool} {r s t : Placement} {m : Nat}

theorem shiftBound
    (hr : Guard w u v0 d r.seg) (hs : Guard w u v0 d s.seg) (ht : Guard w u v0 d t.seg)
    (same : endAt r L = endAt s L) (same' : endAt s L = endAt t L)
    (lt : r.p.width < s.p.width) (v : Fits w t.s t.p) :
    t.p.width ≤ t.p.size * (2*s.p.width) := by
  apply Plan.sumBound
  intro q x l b p hit
  obtain ⟨link,_⟩ := hit.parts v
  obtain ⟨_,_,_,_,ch,cancel⟩ := link
  obtain ⟨x1,x2,_,_,_⟩ := hit.sizes
  obtain ⟨r1,r2,r3,r5,r6,_,r4⟩ := hr
  obtain ⟨s1,s2,s3,s5,s6,_,s4⟩ := hs
  obtain ⟨t1,t2,t3,t5,t6,_,_⟩ := ht
  simp only [Placement.seg] at r1 r2 r3 r5 r6 r4 s1 s2 s3 s5 s6 s4 t1 t2 t3 t5 t6
  apply Nat.le_of_not_gt
  intro big
  let δ : Int := (s.p.width : Int) - r.p.width
  have delta : δ = (s.p.width : Int) - r.p.width := rfl
  have equal : ∀ i : Int, t.s+l ≤ i → i ≤ t.s+t.p.width-l+δ → w i = w (i-δ) := by
    intro i lo hi
    cases L <;> simp only [endAt, Bool.false_eq_true, if_false, if_true] at same same'
    · let j : Int := r.s-i
      have y : j = r.s-i := rfl
      have a := r4 j (by omega) (by omega)
      have b := s4 j (by omega) (by omega)
      rw [show r.s-j=i by omega] at a
      rw [show s.s-j=i-δ by omega,
          show s.s+s.p.width+j=r.s+r.p.width+j by omega] at b
      omega
    · let j : Int := i-(s.s+s.p.width)
      have y : j = i-(s.s+s.p.width) := rfl
      have a := r4 j (by omega) (by omega)
      have b := s4 j (by omega) (by omega)
      rw [show r.s+r.p.width+j=i-δ by omega, same] at a
      rw [show s.s+s.p.width+j=i by omega] at b
      omega
  have a := equal (x+l) (by omega) (by omega)
  have c := equal (x+l+b.width+δ) (by omega) (by omega)
  rw [show x+l+b.width+δ-δ=x+l+b.width by omega] at c
  -- Compare the child ends to the points delta steps into the parent band.
  have eq := cancel ((l : Int)-δ) (by omega) (by omega)
  rw [show x+((l : Int)-δ)=x+l-δ by omega,
      show x+l+b.width+l-(↑l-δ)=x+l+b.width+δ by omega] at eq
  exact ch (by omega)

structure Scale (m R : Nat) (a : Int) (P : Placement → Prop) : Prop where
  floor : ∀ x, P x → R ≤ x.p.width
  left : ∀ x, P x → a ≤ x.s
  right : ∀ x, P x → x.s+x.p.width ≤ a+↑((2*m)*R)

/-- We allow R = 0. Then the width and the starting location are determined. -/
theorem boundedStar {P : Placement → Prop}
    (b : Int) (same : ∀ x, P x → endAt x L = b)
    (lo : ∀ x, P x → s.p.width ≤ x.p.width)
    (hi : ∀ x, P x → x.p.width ≤ (2*m)*s.p.width) :
    ∃ a, Scale m s.p.width a P := by
  cases L <;> simp only [endAt, Bool.false_eq_true, if_false, if_true] at same
  · refine ⟨b-↑(2*m*s.p.width),lo,?_,?_⟩
    · intro x hx
      have := hi x hx; have := same x hx
      omega
    · intro x hx
      have := same x hx
      omega
  · refine ⟨b,lo,?_,?_⟩
    · intro x hx; have := same x hx; omega
    · intro x hx; have := same x hx; have := hi x hx; omega

theorem twoScales {P : Placement → Prop} (g : ∀ x, P x → Guard w u v0 d x.seg)
    (v : ∀ x, P x → Fits w x.s x.p)
    (n : ∀ x, P x → x.p.size ≤ m) (pos : 0 < m)
    (b : Int) (same : ∀ x, P x → endAt x L = b)
    {B : Nat}
    (hb : ∀ Q, (∀ x, Q x → P x) → ∀ R a, Scale m R a Q → Few B Q) :
    Few (B+B) P := by
  classical
  by_cases ex : ∃ t, P t
  · obtain ⟨r,hr,fr⟩ := min_exists _ (fun x : Placement => x.p.width) ex
    let U := fun x => P x ∧ x.p.width = r.p.width
    let V := fun x => P x ∧ r.p.width < x.p.width
    have su : Few B U := by
      have sub : ∀ x, U x → P x := fun _ h => h.1
      have big := Nat.mul_le_mul_right r.p.width (by omega : 1 ≤ 2*m)
      obtain ⟨a,h⟩ := boundedStar (s:=r) (m:=m) (L:=L) (P:=U)
        b
        (fun x hx => same x hx.1) (fun x hx => Nat.le_of_eq hx.2.symm)
        (fun x hx => by rw [hx.2]; simpa using big)
      exact hb U sub _ a h
    have sv : Few B V := by
      by_cases e : ∃ x, V x
      · obtain ⟨s,hs,f⟩ := min_exists _ (fun x : Placement => x.p.width) e
        have top : ∀ x, V x → x.p.width ≤ 2*m*s.p.width := by
          intro x hx
          have u := shiftBound (L:=L) (g r hr) (g s hs.1) (g x hx.1)
            ((same r hr).trans (same s hs.1).symm)
            ((same s hs.1).trans (same x hx.1).symm) hs.2 (v x hx.1)
          have j := Nat.mul_le_mul_right (2*s.p.width) (n x hx.1)
          rw [Nat.mul_comm 2 m,Nat.mul_assoc]
          exact Nat.le_trans u j
        obtain ⟨a,h⟩ := boundedStar (s:=s) (P:=V) (m:=m) (L:=L)
          b
          (fun x hx => same x hx.1) f top
        exact hb V (fun _ h => h.1) _ a h
      · exact Few.empty fun x h => e ⟨x,h⟩
    apply (su.union sv).mono (Nat.le_refl _)
    intro x hx
    rcases Nat.eq_or_lt_of_le (fr x hx) with e|e
    · exact Or.inl ⟨hx,e.symm⟩
    · exact Or.inr ⟨hx,e⟩
  · exact Few.empty fun x h => ex ⟨x,h⟩
end Nets
