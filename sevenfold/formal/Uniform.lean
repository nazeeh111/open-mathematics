import Rooms

/-! We first count placements of exactly m edges. Both the child and
the remainder have precise sizes, which gives a convolution recurrence.
The last step adds all sizes from zero to the requested cap. -/
namespace Nets
open Plan

def before (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | m+1 => before f m + f m

/-- The ith piece of a cover may have its own bound. -/
theorem Few.slices {α : Type} {P : α → Prop} {n : Nat}
    (f : Nat → Nat) (R : Nat → α → Prop)
    (all : ∀ t, P t → ∃ j, j<n ∧ R j t)
    (cost : ∀ j, j<n → Few (f j) (fun t => P t ∧ R j t)) :
    Few (before f n) P := by
  induction n generalizing P with
  | zero =>
    apply Few.empty
    intro t h
    obtain ⟨_,l,_⟩ := all t h
    omega
  | succ m ih =>
    let U := fun t => P t ∧ ∃ j, j<m ∧ R j t
    have a : Few (before f m) U := by
      apply ih (fun _ h => h.2)
      intro j hj
      exact (cost j (by omega)).mono (Nat.le_refl _) fun _ h => ⟨h.1.1,h.2⟩
    rw [before]
    apply (a.union (cost m (by omega))).mono (Nat.le_refl _)
    intro t ht
    obtain ⟨j,b,c⟩ := all t ht
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ b) with rfl|h
    · exact Or.inr ⟨ht,c⟩
    · exact Or.inl ⟨ht,j,h,c⟩

def part (f : Nat → Nat) (m j : Nat) :=
  (slots (m+1)*(slots (m+1)*f j))*f (m-j)

def batch (f : Nat → Nat) (m : Nat) := before (part f m) (m+1)

def nextCost (f : Nat → Nat) (m : Nat) := 6*(batch f m+batch f m)

def Recurrence (f : Nat → Nat) (n : Nat) :=
  f 0=6 ∧ ∀ m, m<n → f (m+1)=nextCost f m

variable {m R n : Nat} {a : Int} {env : Room} {w : Word}
variable {P : Placement → Prop} {f : Nat → Nat}

theorem sameEmpty {t t' : Placement} (h : Fits w t.s t.p) (k : Fits w t'.s t'.p)
    (empty : t.p.width=0) (empty' : t'.p.width=0) (eq : t.s=t'.s) : t=t' := by
  have u := h.empty_size empty
  have v := k.empty_size empty'
  cases t; cases t'; simp_all

theorem allowedZero : Estimate 0 6 := by
  intro env w
  have empty : ∀ t, Allowed 0 env w t → t.p.width = 0 := by
    rintro ⟨s,p⟩ ⟨hz,_,_⟩
    cases p with
    | stop => rfl
    | visit k b t => simp [Plan.size] at hz
  cases env with
  | sliding u n =>
    have h : Few 1 (Allowed 0 (.sliding u n) w) := by
      apply Few.unique
      intro t t' h h'
      have g := empty t h
      have g' := empty t' h'
      obtain ⟨_,ht,lo,hi,len⟩ := h
      obtain ⟨_,ht',lo',hi',len'⟩ := h'
      exact sameEmpty ht ht' g g' (by omega)
    exact h.mono (by decide) (fun _ p => p)
  | locked u v d =>
    apply byEnds (u:=u) (v0:=v) (d:=d) (w:=w) (b:=1) Placement.seg (fun _ h => h.2.2)
    · intro t
      apply Few.unique
      rintro x y ⟨hx,ex⟩ ⟨hy,ey⟩
      exact sameEmpty hx.2.1 hy.2.1 (empty x hx) (empty y hy) (ex.trans ey.symm)
    · intro t
      apply Few.unique
      rintro x y ⟨hx,ex⟩ ⟨hy,ey⟩
      have l := empty x hx
      have r := empty y hy
      simp only [Placement.seg] at ex ey
      exact sameEmpty hx.2.1 hy.2.1 l r (by omega)

theorem fewScale (ih : ∀ j, j≤m → Estimate j (f j))
    (hp : ∀ t, P t → Allowed (m+1) env w t)
    (sc : Scale (m+1) R a P) : Few (batch f m) P := by
  have pw : ∀ t, P t → 0<t.p.width := fun t h =>
    (hp t h).2.1.positive (by have := (hp t h).1; omega)
  by_cases z : R=0
  · subst R
    apply Few.empty
    intro t ht
    have h := pw t ht
    have a := sc.left t ht
    have b := sc.right t ht
    simp only [Nat.mul_zero,Int.ofNat_zero,Int.add_zero] at b
    omega
  apply Few.slices (part f m)
    (fun j t => ∃ e, Selected (m+1) t e ∧ e.inside.size=j)
  · intro t h
    obtain ⟨e,s⟩ := select_one (m:=m+1) (by omega)
      (Nat.le_of_eq (hp t h).1) (pw t h)
    obtain ⟨_,_,p⟩ := s.pick
    have x := p.sizes.size
    have y := (hp t h).1
    exact ⟨e.inside.size,by omega,e,s,rfl⟩
  · intro j hj
    apply Few.byCover (fewLimbs (ih j (by omega)) hp sc (by omega))
      (fun t e => Selected (m+1) t e ∧ e.inside.size=j)
    · rintro t ⟨h,e,s,sz⟩
      exact ⟨e,⟨t,h,s,sz⟩,s,sz⟩
    · intro e _
      apply (forLimb (ih (m-j) (by omega)) hp e).mono (Nat.le_refl _)
      exact fun _ h => ⟨h.1.1,h.2⟩

theorem estimateSucc (ih : ∀ j, j≤m → Estimate j (f j)) :
    Estimate (m+1) (nextCost f m) := by
  intro env w
  unfold nextCost
  cases env with
  | sliding u n =>
    have sc : Scale (m+1) n u (Allowed (m+1) (.sliding u n) w) := by
      constructor
      · exact fun _ h => Nat.le_of_eq h.2.2.2.2.symm
      · exact fun _ h => h.2.2.1
      · intro t ht
        obtain ⟨_,_,lo,hi,wd⟩ := ht
        have := Nat.mul_le_mul_right n (by omega : 2 ≤ 2*(m+1))
        omega
    exact (fewScale ih (fun _ h => h) sc).mono (by omega) (fun _ p => p)
  | locked u v d =>
    let Z := Allowed (m+1) (.locked u v d) w
    have gr : ∀ x, Z x → Guard w u v d x.seg := fun _ h => h.2.2
    have star : ∀ (L : Bool) (b : Int),
        Few (batch f m + batch f m) (fun i => Z i ∧ endAt i L=b) := by
      intro L b
      apply twoScales (w:=w) (m:=m+1) (u:=u) (v0:=v) (d:=d) (L:=L)
        (fun x h => gr x h.1) (fun _ h => h.1.2.1)
        (fun _ h => Nat.le_of_eq h.1.1) (by omega) b (fun _ h => h.2)
      exact fun Q q _ _ h => fewScale ih (fun x hx => (q x hx).1) h
    exact byEnds Placement.seg gr (star true) (star false)

theorem uniform (h : Recurrence f n) (le : m≤n) : Estimate m (f m) := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    cases m with
    | zero => rw [h.1]; exact allowedZero
    | succ m =>
      rw [h.2 m (by omega)]
      exact estimateSucc fun j hj => ih j (by omega) (by omega)

/-- All sizes from zero through n are included. The word may be arbitrary. -/
theorem perimeter_bound (h : Recurrence f n) (P : Nat) (w : Word) :
    Few (before f (n+1)) (fun t : Placement =>
      t.p.size ≤ n ∧ Fits w t.s t.p ∧ 0 ≤ t.s ∧ t.s ≤ (P:Int) ∧ t.p.width=P) := by
  apply Few.slices f (fun j t => t.p.size=j)
  · exact fun t q => ⟨_,Nat.lt_succ_of_le q.1,rfl⟩
  · intro j hj
    apply (uniform h (Nat.le_of_lt_succ hj) (.sliding 0 P) w).mono (Nat.le_refl _)
    rintro t ⟨⟨_,b,c,d,e⟩,a⟩
    exact ⟨a,b,c,by simpa using d,e⟩

#print axioms perimeter_bound
end Nets
