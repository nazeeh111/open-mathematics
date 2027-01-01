import Std

/-!
Offset tests for thin charts. Coordinates are integers, and a point
of the input list denotes a cell. The hypothesis Full is exactly one
padded address per torus residue. No connectivity is assumed.
-/
namespace Nets.Offsets

abbrev Pt := Int × Int

def rem (m x : Pt) : Pt := (x.1 % m.1, x.2 % m.2)
def rev (p x : Pt) : Pt := (2*p.1-x.1, 2*p.2-x.2)
def twice (a : Pt) : Pt := (2*a.1, 2*a.2)

def corners (a p : Pt) : List Pt :=
  [p, (p.1+a.1,p.2), (p.1,p.2+a.2), (p.1+a.1,p.2+a.2)]

def padded (L : List Pt) (a p : Pt) :=
  (L ++ L.map (rev p)) ++ corners a p

def hits (m : Pt) (L : List Pt) (x : Pt) : Nat :=
  (L.map (rem m)).count (rem m x)

/-- Each signed address occurs with the required multiplicity, with
corners counted separately. The vector a gives the two half-periods. -/
def Full (L : List Pt) (a p : Pt) : Prop :=
  ∀ x, hits (twice a) (padded L a p) x = 1

def Div (m a : Pt) : Prop := m.1 ∣ a.1 ∧ m.2 ∣ a.2

private theorem eqrem {x y d : Int} :
    x % d = y % d ↔ d ∣ x-y :=
  Int.emod_eq_emod_iff_emod_sub_eq_zero.trans
    ⟨Int.dvd_of_emod_eq_zero,Int.emod_eq_zero_of_dvd⟩

private theorem eqpt {m x y : Pt} :
    rem m x = rem m y ↔ m.1 ∣ x.1-y.1 ∧ m.2 ∣ x.2-y.2 := by
  simp only [rem,Prod.mk.injEq,eqrem]

private theorem turn (m p z x : Pt) :
    rem m (rev p z) = rem m x ↔ rem m z = rem m (rev p x) := by
  rw [eqpt,eqpt]
  simp only [rev]
  rw [show 2*p.1-z.1-x.1 = -(z.1-(2*p.1-x.1)) by omega,
      show 2*p.2-z.2-x.2 = -(z.2-(2*p.2-x.2)) by omega]
  simp only [Int.dvd_neg]

private theorem reversed (m p x : Pt) (L : List Pt) :
    hits m (L.map (rev p)) x = hits m L (rev p x) := by
  unfold hits
  induction L with
  | nil => rfl
  | cons z L ih =>
    simp only [List.map_cons,List.count_cons,beq_iff_eq,turn,ih]

private theorem smaller {m n : Pt} (d : Div m n) (L : List Pt) :
    (L.map (rem n)).map (rem m) = L.map (rem m) := by
  rw [List.map_map]
  have f : rem m ∘ rem n = rem m := by
    funext z
    simp only [Function.comp_apply,rem,
       Int.emod_emod_of_dvd _ d.1,Int.emod_emod_of_dvd _ d.2]
  rw [f]

private theorem normalize {n : Pt} (L : List Pt) (z : Pt) :
    (L.map (rem n)).count z =
      if rem n z = z then hits n L z else 0 := by
  by_cases h : rem n z = z
  · simp only [h,if_true,hits]
  · rw [if_neg h]
    apply List.count_eq_zero_of_not_mem
    intro he
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp he
    apply h
    simp only [rem,Int.emod_emod]

private theorem naturalCount (l : List Pt) (z : Pt) :
    @List.count Pt instBEqOfDecidableEq z l = l.count z := by
  simp only [List.count_eq_countP]
  apply List.countP_congr
  intros
  simp only [beq_iff_eq]

private theorem uniform {m n : Pt} {L : List Pt}
    (d : Div m n) (f : ∀ x, hits n L x = 1) (x y : Pt) :
    hits m L x = hits m L y := by
  let p : Pt := ((x.1+y.1), (x.2+y.2))
  let swap (v : Pt) : Pt := (p.1-v.1,p.2-v.2)
  have flip (v w s : Pt) :
      rem s (swap v) = rem s w ↔ rem s v = rem s (swap w) := by
    rw [eqpt,eqpt]
    simp only [swap]
    rw [show p.1-v.1-w.1 = -(v.1-(p.1-w.1)) by omega,
        show p.2-v.2-w.2 = -(v.2-(p.2-w.2)) by omega]
    simp only [Int.dvd_neg]
  have h (l : List Pt) (z s : Pt) :
      hits s (l.map swap) z = hits s l (swap z) := by
    unfold hits
    induction l with
    | nil => rfl
    | cons v l ih =>
      simp only [List.map_cons,List.count_cons,beq_iff_eq,flip,ih]
  have hp : ((L.map swap).map (rem n)).Perm (L.map (rem n)) := by
    apply List.perm_iff_count.mpr
    intro z
    rw [naturalCount,naturalCount,normalize,normalize,h,f,f]
  have he := (hp.map (rem m)).count_eq (rem m x)
  rw [naturalCount,naturalCount,smaller d,smaller d] at he
  have g : swap x = y := by
    simp only [swap,p]
    apply Prod.ext <;> simp <;> omega
  change hits m (L.map swap) x = hits m L x at he
  rw [h,g] at he
  exact he.symm

private theorem balance {m a p : Pt} {L : List Pt} (f : Full L a p)
    (dm : Div m (twice a)) (x y : Pt) :
    hits m L x + hits m L (rev p x) + hits m (corners a p) x =
    hits m L y + hits m L (rev p y) + hits m (corners a p) y := by
  have h := uniform dm f x y
  rw [← reversed m p x L,← reversed m p y L]
  simpa only [padded,hits,List.map_append,List.count_append] using h

private theorem doubled {m a : Pt} (d : Div m a) : Div m (twice a) :=
  ⟨Int.dvd_trans d.1 (Int.dvd_mul_left _ _), Int.dvd_trans d.2 (Int.dvd_mul_left _ _)⟩

private theorem flip_center (p : Pt) : rev p p = p := by
  apply Prod.ext <;> simp only [rev] <;> omega

private theorem mark_count {m a : Pt} (p x : Pt) (d : Div m a) :
    hits m (corners a p) x = if rem m x = rem m p then 4 else 0 := by
  have s : rem m (p.1+a.1,p.2) = rem m p :=
    eqpt.mpr ⟨by simpa [Int.add_comm p.1] using d.1,by simp⟩
  have t : rem m (p.1,p.2+a.2) = rem m p :=
    eqpt.mpr ⟨by simp,by simpa [Int.add_comm p.2] using d.2⟩
  have v : rem m (p.1+a.1,p.2+a.2) = rem m p :=
    eqpt.mpr ⟨by simpa [Int.add_comm p.1] using d.1,by simpa [Int.add_comm p.2] using d.2⟩
  by_cases h : rem m x = rem m p
  · simp [hits,corners,s,t,v,h]
  · simp [hits,corners,s,t,v,h,Ne.symm h]

private theorem score {m a p : Pt} {L : List Pt} (f : Full L a p)
    (d : Div m a) (x : Pt) :
    hits m L x + hits m L (rev p x) + (if rem m x = rem m p then 4 else 0)
      = hits m L p + hits m L p + 4 := by
  have h := balance f (doubled d) x p
  rw [mark_count _ _ d,mark_count _ _ d,if_pos rfl,flip_center] at h
  exact h


private theorem shiftBound {m a b p r : Pt} {L : List Pt} (f : Full L a p)
    (g : Full L b r) (da : Div m a) (db : Div m b) (q : Pt)
    (h : rem m q ≠ rem m p) :
    hits m L (rev r (rev p q)) + 2 * hits m L p ≤ hits m L q + 2 * hits m L r := by
  have u := score f da q
  have v := score g db (rev p q)
  rw [if_neg h] at u
  omega

private theorem diffCenter {m a b p r : Pt} {L : List Pt} (f : Full L a p)
    (g : Full L b r) (da : Div m a) (db : Div m b)
    (h : rem m r ≠ rem m p) (q : Pt) :
    rem m (rev r (rev p q)) ≠ rem m q := by
  intro e
  have h₁ : rem m (rev r p) = rem m p := by
    rw [eqpt] at e ⊢
    simp only [rev] at *
    rw [show 2*r.1-p.1-p.1=2*r.1-(2*p.1-q.1)-q.1 by omega,
        show 2*r.2-p.2-p.2=2*r.2-(2*p.2-q.2)-q.2 by omega]
    exact e
  have h₂ : rem m (rev p r) = rem m r := by
    rw [eqpt] at h₁ ⊢
    simp only [rev] at *
    rw [show 2*p.1-r.1-r.1 = -(2*r.1-p.1-p.1) by omega,
        show 2*p.2-r.2-r.2 = -(2*r.2-p.2-p.2) by omega]
    exact ⟨Int.dvd_neg.mpr h₁.1,Int.dvd_neg.mpr h₁.2⟩
  have u := score f da r
  have v := score g db p
  rw [if_neg h] at u
  rw [if_neg (Ne.symm h)] at v
  unfold hits at u v
  rw [h₁] at v
  rw [h₂] at u
  omega

/-- On every common quotient of the half-periods, at most two
different offsets can occur, independently of the number of boxes. -/
theorem twoOffsets {m a b c p q r : Pt} {L : List Pt}
    (f : Full L a p) (g : Full L b q) (t : Full L c r)
    (da : Div m a) (db : Div m b) (dc : Div m c) :
    rem m p = rem m q ∨ rem m q = rem m r ∨ rem m r = rem m p := by
  by_cases h : rem m p = rem m q
  · exact Or.inl h
  by_cases j : rem m q = rem m r
  · exact Or.inr (Or.inl j)
  by_cases k : rem m r = rem m p
  · exact Or.inr (Or.inr k)
  have u := shiftBound f t da dc q (Ne.symm h)
  have v := shiftBound t f dc da q j
  have w := score g db (rev r (rev p q))
  have opposite : rev q (rev r (rev p q)) = rev p (rev r q) := by
    apply Prod.ext <;> simp only [rev] <;> omega
  rw [if_neg (diffCenter f t da dc k q),opposite] at w
  omega

private theorem rev_same {m p q : Pt} (h : Div m (2*p.1-2*q.1,2*p.2-2*q.2))
    (L : List Pt) (x : Pt) : hits m L (rev p x) = hits m L (rev q x) := by
  have k : rem m (rev p x) = rem m (rev q x) := by
    rw [eqpt]
    simp only [rev]
    rw [show 2*p.1-x.1-(2*q.1-x.1)=2*p.1-2*q.1 by omega,
        show 2*p.2-x.2-(2*q.2-x.2)=2*p.2-2*q.2 by omega]
    exact h
  unfold hits
  rw [k]

/-- When both reflected maps agree on a quotient and the four
markers of the first map coincide there, so must the other four. -/
private theorem lift {m a b p q : Pt} {L : List Pt}
    (f : Full L a p) (g : Full L b q) (da : Div m a)
    (db : Div m (twice b)) (h : Div m (2*p.1-2*q.1,2*p.2-2*q.2)) :
    Div m b ∧ rem m p = rem m q := by
  have atP (x : Pt) (ne : rem m x ≠ rem m p) :
      4 ≤ hits m (corners b q) p := by
    have u := balance f (doubled da) p x
    have v := balance g db p x
    rw [rev_same h,rev_same h,mark_count _ _ da,mark_count _ _ da,
        if_pos rfl,if_neg ne] at u
    omega
  have every (x : Pt) (mem : x ∈ corners b q) : rem m x = rem m p := by
    by_cases d : rem m x = rem m p
    · exact d
    have n := atP x d
    have t := List.count_eq_length.mp (show
        ((corners b q).map (rem m)).count (rem m p) =
        ((corners b q).map (rem m)).length from
      Nat.le_antisymm List.count_le_length n)
    exact (t _ (List.mem_map.mpr ⟨x,mem,rfl⟩)).symm
  have hp := every q (by simp [corners])
  have s := eqpt.mp ((every (q.1+b.1,q.2) (by simp [corners])).trans hp.symm)
  have t := eqpt.mp ((every (q.1,q.2+b.2) (by simp [corners])).trans hp.symm)
  exact ⟨⟨by simpa [Int.add_comm q.1] using s.1,by simpa [Int.add_comm q.2] using t.2⟩,
    hp.symm⟩

def powers (i j : Nat) : Pt := (2^i,2^j)

private theorem down (i : Nat) : (2 : Int)^(i-1) ∣ 2^i := by
  cases i with
  | zero => simp
  | succ i =>
    rw [Nat.succ_sub_one,Int.pow_succ]
    exact Int.dvd_mul_right _ _

private theorem up {u : Int} {i : Nat} (d : (2 : Int)^(i-1) ∣ u) :
    (2 : Int)^i ∣ 2*u := by
  cases i with
  | zero => simp
  | succ i =>
    rw [Nat.succ_sub_one] at d
    obtain ⟨k,rfl⟩ := d
    rw [Int.pow_succ]
    exact ⟨k, by rw [← Int.mul_assoc, Int.mul_comm 2]⟩

/-- Every power of two dividing a half-period of one chart also
divides the corresponding half-period of any other chart. Both
offsets agree modulo these same powers. Apply in either order. -/
theorem dyadic {a b p q : Pt} {L : List Pt} (f : Full L a p) (g : Full L b q)
    (i j : Nat) (da : Div (powers i j) a) :
    Div (powers i j) b ∧ rem (powers i j) p = rem (powers i j) q := by
  suffices aux : ∀ k i j : Nat, i ≤ k → j ≤ k → Div (powers i j) a →
      Div (powers i j) b ∧ rem (powers i j) p = rem (powers i j) q from
    aux (i+j) i j (by omega) (by omega) da
  intro k
  induction k with
  | zero =>
    intro i j hi hj _
    have h : i=0 := by omega
    have l : j=0 := by omega
    subst i; subst j
    simp [Div,powers,rem]
  | succ k ih =>
    intro i j hi hj d
    obtain ⟨v,w⟩ := ih (i-1) (j-1) (by omega) (by omega)
      ⟨Int.dvd_trans (down i) d.1,Int.dvd_trans (down j) d.2⟩
    have t := eqpt.mp w
    apply lift f g d
    · exact ⟨up v.1, up v.2⟩
    · simp only [Div,← Int.mul_sub]
      exact ⟨up t.1, up t.2⟩

#print axioms twoOffsets
#print axioms dyadic

end Nets.Offsets
