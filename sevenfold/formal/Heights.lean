import Std

/-!
The height restriction for a signed staircase. The input describes a
list of integer row labels g with two possible successive increments.
In one family of charts each admissible height gives a permutation on
each row class, a constant sign on every noncentral class, and a sign
determined by the centered residue on the central class. Complementing
the off-origin signs handles the other family.
-/
namespace Stair

def inside (H i : Int) := -H < i+i ∧ i+i < H

structure Profile (H b : Int) (g : Int → Int) (σ : Int → Bool) : Prop where
  zero : g 0 = 0
  odd : ∀ i, inside H i → g (-i) = -g i
  sign : ∀ i, inside H i → i ≠ 0 → σ (-i) ≠ σ i
  step : ∀ i, inside H i → inside H (i+1) →
    g (i+1) = g i + b ∨ g (i+1) = g i + b + 1

/-- A proper height h. The number of indices in a class is 2n+1. -/
structure Level (H : Int) (g : Int → Int) (σ : Int → Bool) (h n : Int) : Prop where
  hp : 0 < h
  odd : ∃ r : Int, h=r+r+1
  np : 1 ≤ n
  size : H=h*(n+n+1)
  inj : ∀ x y, inside H x → inside H y → h ∣ x-y →
    n+n+1 ∣ g x-g y → x=y
  onto : ∀ r z, ∃ x, inside H x ∧ h ∣ x-r ∧ n+n+1 ∣ g x-z
  constant : ∀ x y, inside H x → inside H y → h ∣ x-y → ¬ h ∣ x → σ x=σ y
  central : ∀ x z, inside H x → h ∣ x → x≠0 →
    -n ≤ z → z ≤ n → n+n+1 ∣ g x-z → (σ x=true ↔ 0<z)

variable {H b : Int} {g : Int → Int} {σ : Int → Bool} {h n k m j l : Int}

private theorem selfD (i : Int) : i ∣ i := ⟨1,(Int.mul_one i).symm⟩

private theorem small {x d : Int} (h : d ∣ x) (u : -d < x) (v : x < d) :
    x = 0 := by
  by_cases a : 0<x
  · have := Int.le_of_dvd a h
    omega
  by_cases a : x<0
  · have := Int.le_of_dvd (show 0 < -x by omega) (Int.dvd_neg.mpr h)
    omega
  omega

private theorem diff {x y z d : Int} (u : d ∣ x-z) (v : d ∣ y-z) : d ∣ x-y := by
  rw [show x-y=(x-z)-(y-z) by omega]
  exact Int.dvd_sub u v

theorem Level.bound (a : Level H g σ h n) : h+h+h ≤ H := by
  have z := Int.mul_le_mul_of_nonneg_left (show 3≤n+n+1 by have := a.np; omega)
    (Int.le_of_lt a.hp)
  rw [← a.size] at z
  omega

theorem Level.factor (a : Level H g σ h n) : h ∣ H :=
  ⟨_,a.size⟩

theorem Level.comparable (a : Level H g σ h n) (c : Level H g σ k m)
    (p : Profile H b g σ) (d : h<k) : h ∣ k := by
  by_cases e : h ∣ k
  · exact e
  exfalso
  have e' : ¬ k ∣ h := fun t => (Int.not_le.mpr d) (Int.le_of_dvd a.hp t)
  have ha := a.bound
  have hc := c.bound
  have hp := a.hp
  have h₁ : inside H h := by unfold inside; omega
  have k₁ : inside H k := by unfold inside; omega
  have u : inside H (h-k) := by unfold inside; omega
  have v : inside H (-k) := by unfold inside; omega
  have su := c.constant h (h-k) h₁ u (by rw [show h-(h-k)=k by omega]; exact selfD _) e'
  have sv := a.constant (-k) (h-k) v u
    (by rw [show -k-(h-k) = -h by omega]; exact Int.dvd_neg.mpr (selfD _))
    (fun w => e (Int.dvd_neg.mp w))
  obtain ⟨r,hr,hk,kh⟩ : ∃ r, inside H r ∧ h ∣ k-r ∧ k ∣ h-r := by
    by_cases t : h+k+(h+k)<H
    · exact ⟨h+k, by unfold inside; omega,
        by rw [show k-(h+k) = -h by omega]; exact Int.dvd_neg.mpr (selfD _),
        by rw [show h-(h+k) = -k by omega]; exact Int.dvd_neg.mpr (selfD _)⟩
    · obtain ⟨w,hw⟩ := c.odd
      obtain ⟨r,er⟩ := a.odd
      have z : H=(h*n+r)+(h*n+r)+1 := by
        have z := a.size
        rw [Int.mul_add,Int.mul_one,Int.mul_add] at z
        omega
      exact ⟨h+k-H, by unfold inside; omega,
        by rw [show k-(h+k-H)=H-h by omega]; exact Int.dvd_sub a.factor (selfD _),
        by rw [show h-(h+k-H)=H-k by omega]; exact Int.dvd_sub c.factor (selfD _)⟩
  exact p.sign k k₁ (by omega)
    (sv.trans (su.symm.trans ((c.constant h r h₁ hr kh e').trans
      (a.constant k r k₁ hr hk e).symm)))

/-- Each class is a complete interval of 2n+1 lifts of its centered label. -/
theorem Level.room (a : Level H g σ h n) {r t : Int}
    (hr : inside h r) : inside H (h*t+r) ↔ -n≤t ∧ t≤n := by
  have hp := a.hp
  have z := a.size
  rw [Int.mul_add,Int.mul_one,Int.mul_add] at z
  have up (v : n<t) : h*n+h≤h*t := by
    rw [show h*n+h = h*(n+1) by rw [Int.mul_add,Int.mul_one]]
    exact Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
  have dn (v : t< -n) : h*t≤ -(h*n)-h := by
    have e := Int.mul_le_mul_of_nonneg_left (show t≤ -n-1 by omega) (Int.le_of_lt hp)
    rw [Int.mul_sub,Int.mul_one,Int.mul_neg] at e
    exact e
  constructor
  · unfold inside at *
    by_cases w : n<t
    · have := up w; omega
    by_cases w : t< -n
    · have := dn w; omega
    omega
  · rintro ⟨l,u⟩
    have lo := Int.mul_le_mul_of_nonneg_left l (Int.le_of_lt hp)
    have hi := Int.mul_le_mul_of_nonneg_left u (Int.le_of_lt hp)
    rw [Int.mul_neg] at lo
    unfold inside at *
    omega

theorem Level.shift (a : Level H g σ h n) {r d x : Int}
    (hr : inside h r) (hd : inside h (r+d)) (hx : inside H x)
    (t : h ∣ x-r) : inside H (x+d) := by
  obtain ⟨k,hk⟩ := t
  have f := (a.room (t:=k) hr).mp (by rw [← hk]; simpa using hx)
  rw [show x+d=h*k+(r+d) by omega]
  exact (a.room hd).mpr f

private theorem flip {x y d : Int} (a : d ∣ x-y) : d ∣ y-x := by
  rw [show y-x= -(x-y) by omega]
  exact Int.dvd_neg.mpr a

/-- A large step must be followed by another large step in the cyclic
    order of residues. Otherwise the next class has a collision. -/
theorem Level.propagate (a : Level H g σ h n) (p : Profile H b g σ)
    {r x y : Int} (e : inside h r) (f : inside h (r+1))
    (hx : inside H x) (hy : inside H y)
    (u : h ∣ x-r) (v : h ∣ y-r)
    (hi : g (x+1)=g x+b+1) : g (y+1)=g y+b+1 := by
  let d := n+n+1
  have next {s t : Int} (is' : inside H s) (it : inside H t)
      (s₁ : h ∣ s-r) (t₁ : h ∣ t-r)
      (z : d ∣ g t - (g s+1)) (l : g (s+1)=g s+b+1) :
      g (t+1)=g t+b+1 := by
    have us := a.shift e f is' s₁
    have ut := a.shift e f it t₁
    rcases p.step _ it ut with eq|eq
    · have k : s+1=t+1 := by
        apply a.inj _ _ us ut
        · rw [show s+1-(t+1)=s-t by omega]; exact diff s₁ t₁
        · rw [show g (s+1)-g (t+1)=(g s+1)-g t by omega]
          exact flip z
      have k' : s=t := by omega
      rw [k'] at l
      omega
    · exact eq
  have go (i : Nat) : ∀ t, inside H t → h ∣ t-r → d ∣ g t-(g x+i) →
      g (t+1)=g t+b+1 := by
    induction i with
    | zero =>
      intro t it t₁ z
      have eq := a.inj _ _ it hx (diff t₁ u) (by simpa [d] using z)
      rw [eq]
      exact hi
    | succ i ih =>
      intro t it t₁ z
      obtain ⟨s,is',s₁,m⟩ := a.onto r (g x+i)
      apply next is' it s₁ t₁ _ (ih s is' s₁ m)
      rw [show g t-(g s+1)=g t-(g x+↑(i+1))-(g s-(g x+↑i)) by omega]
      exact Int.dvd_sub z m
  have pd : 0 < d := by unfold d; have := a.np; omega
  let i := (g y-g x)%d
  have pos : 0≤i := Int.emod_nonneg _ (by omega)
  apply go i.toNat y hy v
  rw [show g y-(g x+↑i.toNat)=g y-g x-i by omega]
  exact Int.dvd_sub_of_emod_eq rfl

theorem Level.sameStep (a : Level H g σ h n) (p : Profile H b g σ)
    {r x : Int} (e : inside h r) (f : inside h (r+1)) (hx : inside H x)
    (u : h ∣ x-r) : g (x+1)-g x = g (r+1)-g r := by
  have hr : inside H r := by
    have := a.bound; have := a.hp; unfold inside at *; omega
  have q : h ∣ r-r := by rw [Int.sub_self];exact Int.dvd_zero _
  have j := a.propagate p e f hx hr u q
  have k := a.propagate p e f hr hx q u
  have := p.step _ hx (a.shift e f hx u)
  have da := p.step _ hr (a.shift e f hr q)
  omega

/-- The centered h-blocks are translates of the middle block. -/
theorem Level.block (a : Level H g σ h n) (p : Profile H b g σ)
    {x : Int} (hx : inside H x) (d : h ∣ x)
    {r : Int} (r₀ : 0≤r) (e : inside h r) : g (x+r)=g x+g r := by
  have hp := a.hp
  have u : inside h 0 := by unfold inside; omega
  have aux (i : Nat) (j : inside h i) : g (x+i)=g x+g i := by
    induction i with
    | zero => simp [p.zero]
    | succ i ih =>
      rw [Int.natCast_succ] at j ⊢
      have t : inside h i := by unfold inside at *; omega
      have v := a.shift (d:=↑i) u (by simpa using t) hx (by simpa using d)
      have w := a.sameStep p t j v (by simpa using d)
      have := ih t
      rw [← Int.add_assoc x]
      omega
  have i : (r.toNat : Int)=r := by omega
  simpa [i] using aux r.toNat (by rwa [i])

/-- In an entire h-step between centers only the crossing between
    successive blocks can use a different increment. -/
theorem Level.bridge (a : Level H g σ h n) (p : Profile H b g σ)
    {x : Int} (hx : inside H x) (d : h ∣ x) (h' : inside H (x+h))
    {r : Int} (s : h=r+r+1) :
    g (x+h)-g x = 2*g r+b ∨ g (x+h)-g x = 2*g r+b+1 := by
  have := a.hp
  have t : inside h r := by unfold inside; omega
  have u : inside H (-(x+h)) := by unfold inside at *; omega
  have v : h ∣ -(x+h) := Int.dvd_neg.mpr (Int.dvd_add d (selfD h))
  have f := a.block p hx d (by omega : 0≤r) t
  have l := a.block p u v (by omega : 0≤r) t
  have z : inside h 0 := by unfold inside;omega
  have y := a.shift (d:=r) z (by simpa using t) hx (by simpa using d)
  have i : inside H (x+r+1) := by unfold inside at *;omega
  rw [p.odd _ h',show -(x+h)+r= -(x+r+1) by omega,p.odd _ i] at l
  have w := p.step _ y i
  omega

def rep (m x : Int) := (x+m)%(m+m+1)-m

theorem rep.props {x m : Int} (a : 1≤m) :
    -m ≤ rep m x ∧ rep m x ≤ m ∧ m+m+1 ∣ x-rep m x := by
  have u := Int.emod_nonneg (x+m) (show m+m+1≠0 by omega)
  have v := Int.emod_lt_of_pos (x+m) (show 0<m+m+1 by omega)
  unfold rep
  refine ⟨by omega, by omega, ?_⟩
  rw [show x-((x+m)%(m+m+1)-m)=x+m-(x+m)%(m+m+1) by omega]
  exact Int.dvd_sub_of_emod_eq rfl

theorem rep.neg {m : Int} (a : 1≤m) (x : Int) : rep m (-x)= -rep m x := by
  obtain ⟨l,u,d⟩ := props (x:=x) a
  obtain ⟨l',u',d'⟩ := props (x:= -x) a
  have e := Int.dvd_add d d'
  have := small e (by omega) (by omega)
  omega

theorem rep.zero {m : Int} (a : 1≤m) : rep m 0=0 := by
  have u := neg a 0
  rw [Int.neg_zero] at u
  omega

theorem Level.distinct (a : Level H g σ k m)
    {x y : Int} (hx : inside H x) (hy : inside H y)
    (u : k ∣ x) (v : k ∣ y) (ne : x≠y) : rep m (g x) ≠ rep m (g y) := by
  intro eq
  have z := (rep.props (x:=g x) a.np).2.2
  rw [eq] at z
  exact ne (a.inj _ _ hx hy (Int.dvd_sub u v)
    (diff z (rep.props a.np).2.2))

theorem Level.short (a : Level H g σ k m) (c : Level H g σ h n)
    (p : Profile H b g σ) (kh : k<h) : inside h k := by
  have d := a.comparable c p kh
  have := a.hp
  obtain ⟨v,hv⟩ := d
  have z : 2≤v := by
    by_cases e : v≤1
    · have t := Int.mul_le_mul_of_nonneg_left e (Int.le_of_lt a.hp)
      rw [Int.mul_one] at t
      omega
    · omega
  obtain ⟨r,er⟩ := c.odd
  have := Int.mul_le_mul_of_nonneg_left z (Int.le_of_lt a.hp)
  unfold inside
  omega

/-- The class k (mod h) has a constant sign. Moving to that
    class by k adds the same amount without modular wraparound. -/
theorem Level.noWrap (a : Level H g σ k m) (c : Level H g σ h n)
    (p : Profile H b g σ) (kh : k<h)
    {x : Int} (hx : inside H x) (d : h ∣ x) :
    rep m (g (x+k))=rep m (g x)+rep m (g k) ∧
    (0<rep m (g (x+k)) ↔ 0<rep m (g k)) := by
  have kp := a.hp
  have h₀ : inside h 0 := by unfold inside; omega
  have e := a.short c p kh
  have ki : inside H k := by have := a.bound; unfold inside; omega
  have y := c.shift (d:=k) h₀ (by simpa using e) hx (by simpa using d)
  have ex := Int.dvd_trans (a.comparable c p kh) d
  have f : ¬ h ∣ k := fun v => (Int.not_le.mpr kh) (Int.le_of_dvd kp v)
  have f' : x+k≠0 := by
    intro u
    apply f
    rw [show k= -x by omega]
    exact Int.dvd_neg.mpr d
  have eq := c.constant k (x+k) ki y
    (by rw [show k-(x+k)= -x by omega]; exact Int.dvd_neg.mpr d) f
  obtain ⟨xl,xu,xd⟩ := rep.props (x:=g x) a.np
  obtain ⟨kl,ku,kd⟩ := rep.props (x:=g k) a.np
  obtain ⟨yl,yu,yd⟩ := rep.props (x:=g (x+k)) a.np
  have j := a.central k _ ki (selfD _) (by omega) kl ku kd
  have l := a.central _ _ y (Int.dvd_add ex (selfD k)) f' yl yu yd
  have iff : 0 < rep m (g (x+k)) ↔ 0 < rep m (g k) := by
    rw [← l,← j,eq]
  have w := c.block p hx d (Int.le_of_lt kp) e
  have z := Int.dvd_sub (Int.dvd_add xd kd) yd
  have := small z (by omega) (by omega)
  exact ⟨by omega,iff⟩

theorem Level.strip (a : Level H g σ k m) (c : Level H g σ h n)
    (p : Profile H b g σ) (kh : k<h)
    {x : Int} (hx : inside H x) (d : h ∣ x) :
    -m < 2 * rep m (g x) ∧ 2 * rep m (g x) < m := by
  have i₀ : inside H 0 := by
    have := a.hp; have := a.bound; unfold inside; omega
  have hh : inside H (-x) := by unfold inside at *; omega
  have e : h ∣ -x := Int.dvd_neg.mpr d
  obtain ⟨f,j⟩ := a.noWrap c p kh hx d
  obtain ⟨f',j'⟩ := a.noWrap c p kh hh e
  rw [p.odd x hx,rep.neg a.np] at f'
  have h₀ : inside h 0 := by have := c.hp; unfold inside; omega
  have t := a.short c p kh
  have kx := c.shift (d:=k) h₀ (by simpa using t) hx (by simpa using d)
  have ky := c.shift (d:=k) h₀ (by simpa using t) hh (by simpa using e)
  have z : ¬ h ∣ k := fun v => (Int.not_le.mpr kh) (Int.le_of_dvd a.hp v)
  have nz {u : Int} (iu : inside H u) (q : h ∣ u) (r : inside H (u+k)) :
      rep m (g (u+k))≠0 := by
    have du := Int.dvd_trans (a.comparable c p kh) q
    have l : u+k≠0 := by
      intro g
      apply z
      rw [show k= -u by omega]
      exact Int.dvd_neg.mpr q
    have f := a.distinct r i₀ (Int.dvd_add du (selfD _)) (Int.dvd_zero _) l
    rwa [p.zero,rep.zero a.np] at f
  have z₁ := nz hx d kx
  have z₂ := nz hh e ky
  have l := rep.props (x:=g (x+k)) a.np
  have l' := rep.props (x:=g (-x+k)) a.np
  omega

/-- A difference between successive block centers agrees to within one
    with the first such difference, now over the integers. -/
theorem Level.increment (a : Level H g σ k m) (c : Level H g σ h n)
    (p : Profile H b g σ) (kh : k<h)
    {x : Int} (hx : inside H x) (d : h ∣ x) (u : inside H (x+h)) :
    let Δ := rep m (g (x+h)) - rep m (g x)
    Δ ≠ 0 ∧ rep m (g h)-1 ≤ Δ ∧ Δ ≤ rep m (g h)+1 := by
  have hp := c.hp
  have le := c.bound
  have h₀ : inside H 0 := by unfold inside; omega
  have hi : inside H h := by unfold inside; omega
  have h₁ := Int.dvd_add d (selfD h)
  have s := a.comparable c p kh
  have neq := a.distinct u hx (Int.dvd_trans s h₁) (Int.dvd_trans s d) (by omega)
  obtain ⟨r,hr⟩ := c.odd
  have u₁ := c.bridge p hx d u hr
  have u₂ := c.bridge p h₀ (Int.dvd_zero h) (by simpa using hi) hr
  rw [Int.zero_add,p.zero] at u₂
  have z := Int.dvd_sub (Int.dvd_sub
      (rep.props (x:=g (x+h)) a.np).2.2
      (rep.props (x:=g x) a.np).2.2) (rep.props (x:=g h) a.np).2.2
  have x₁ := a.strip c p kh hx d
  have x₂ := a.strip c p kh u h₁
  have x₃ := a.strip c p kh hi (selfD _)
  have := small z (by omega) (by omega)
  dsimp
  omega

/-- On the positive multiples of h the sign determined at height k
    cannot change. -/
theorem Level.monotoneSign (a : Level H g σ k m) (c : Level H g σ h n)
    (p : Profile H b g σ) (kh : k<h)
    {y : Int} (iy : inside H y) (d : h ∣ y) (pos : 0<y) : σ h=σ y := by
  have hp := c.hp
  have hh : inside H h := by have := c.bound; unfold inside; omega
  have i₀ : inside H 0 := by have := c.bound; unfold inside; omega
  have s := a.comparable c p kh
  have nz := a.distinct hh i₀ s (Int.dvd_zero _) (by omega)
  rw [p.zero,rep.zero a.np] at nz
  have aux (i : Nat) (hi : inside H (h*i)) :
      (0<rep m (g h) → 0≤rep m (g (h*i))) ∧
      (rep m (g h)<0 → rep m (g (h*i))≤0) := by
    induction i with
    | zero => simp [p.zero,rep.zero a.np]
    | succ i ih =>
      rw [Int.natCast_succ,Int.mul_add,Int.mul_one] at hi ⊢
      have nn := Int.mul_nonneg (Int.le_of_lt hp) (Int.ofNat_zero_le i)
      have t : inside H (h*i) := by unfold inside at *;omega
      have u := ih t
      have e := a.increment c p kh t (Int.dvd_mul_right h i) hi
      dsimp at e
      omega
  obtain ⟨z,ez⟩ := d
  have z0 : 0<z := by
    by_cases t : z≤0
    · have u := Int.mul_le_mul_of_nonneg_left t (Int.le_of_lt hp)
      rw [Int.mul_zero] at u
      omega
    omega
  have z1 : h*↑z.toNat=y := by rw [show (z.toNat : Int)=z by omega,← ez]
  have t := aux z.toNat (by rwa [z1])
  rw [z1] at t
  have ky := Int.dvd_trans s (show h ∣ y from ⟨z,ez⟩)
  have uz := a.distinct iy i₀ ky (Int.dvd_zero _) (by omega)
  rw [p.zero,rep.zero a.np] at uz
  obtain ⟨hl,hu,hd⟩ := rep.props (x:=g h) a.np
  obtain ⟨yl,yu,yd⟩ := rep.props (x:=g y) a.np
  have f := a.central h _ hh s (by omega) hl hu hd
  have r := a.central y _ iy ky (by omega) yl yu yd
  apply Bool.eq_iff_iff.mpr
  rw [f,r]
  omega

/-- There are at most two proper heights for either family. -/
theorem no_three_proper (p : Profile H b g σ)
    (a : Level H g σ k m) (c : Level H g σ h n) (e : Level H g σ j l)
    (kh : k<h) (hj : h<j) : False := by
  have h₁ := c.hp
  have j₁ := e.bound
  have u : inside H h := by unfold inside; omega
  have v : inside H (j-h) := by unfold inside;omega
  have t : inside H (-(j-h)) := by unfold inside;omega
  have d := c.comparable e p hj
  have eq := a.monotoneSign c p kh v (Int.dvd_sub d (selfD _)) (by omega)
  have eq' := e.constant h (-(j-h)) u t
    (by rw [show h- -(j-h)=j by omega];exact selfD _)
    (fun q => (Int.not_le.mpr hj) (Int.le_of_dvd h₁ q))
  exact p.sign (j-h) v (by omega) (eq'.symm.trans eq)

#print axioms Level.comparable
#print axioms Level.block
#print axioms no_three_proper

/- The sharp example d=e=3 in family L. Its two proper heights
   are 1 and 3. The third height, 9, has only singleton classes. -/
namespace Example
def row (i : Int) := (i+1)/3-3*i
def sign (i : Int) := decide (0 < rep 4 (row i))

set_option maxHeartbeats 2500000


def idx (i : Fin 9) : Int := (i.val : Int) - 4

theorem atIndex {x : Int} (h : inside 9 x) : ∃ i, x=idx i := by
  unfold inside at h
  exact ⟨⟨(x+4).toNat,by omega⟩,by simp [idx];omega⟩

theorem profile : Profile 9 (-3) row sign := by
  constructor
  · decide
  · intro i h
    obtain ⟨t,rfl⟩ := atIndex h
    exact (by decide +kernel : ∀ t, row (-idx t) = -row (idx t)) t
  · intro i h
    obtain ⟨t,rfl⟩ := atIndex h
    exact (by decide +kernel : ∀ t, idx t ≠ 0 → sign (-idx t) ≠ sign (idx t)) t
  · intro i h _
    obtain ⟨t,rfl⟩ := atIndex h
    exact (by decide +kernel : ∀ t, row (idx t+1) = row (idx t) + (-3) ∨
      row (idx t+1) = row (idx t) + (-3) + 1) t

def Test (h n : Int) :=
  (∀ i j, h ∣ idx i-idx j →
      n+n+1 ∣ row (idx i)-row (idx j) → idx i=idx j) ∧
  (∀ i j, ¬ ∀ r, ¬ (h ∣ idx r-idx i ∧ n+n+1 ∣ row (idx r)-idx j)) ∧
  (∀ i j, h ∣ idx i-idx j → ¬ h ∣ idx i → sign (idx i)=sign (idx j)) ∧
  (∀ i j, h ∣ idx i → idx i≠0 → -n ≤ idx j → idx j ≤ n →
    n+n+1 ∣ row (idx i)-idx j → (sign (idx i)=true ↔ 0<idx j))

set_option synthInstance.maxSize 5000
instance (h n : Int) : Decidable (Test h n) := by
  unfold Test
  repeat apply instDecidableAnd
  all_goals infer_instance

theorem realize {h n : Int} (hp : 0<h) (hu : h≤3) (np : 1≤n) (nu : n≤4)
    (odd : ∃ r, h=r+r+1) (sz : 9=h*(n+n+1)) (test : Test h n) :
    Level 9 row sign h n := by
  obtain ⟨f,g,p,q⟩ := test
  refine ⟨hp,odd,np,sz,?_,?_,?_,?_⟩
  · intro x y hx hy
    obtain ⟨i,rfl⟩ := atIndex hx
    obtain ⟨j,rfl⟩ := atIndex hy
    exact f i j
  · intro r z
    have lo := Int.emod_nonneg r (Int.ne_of_gt hp)
    have hi := Int.emod_lt_of_pos r hp
    have dr : h ∣ r - r%h := Int.dvd_sub_of_emod_eq rfl
    obtain ⟨l,u,dz⟩ := rep.props (x:=z) np
    obtain ⟨i,a⟩ := atIndex (show inside 9 (r%h) by unfold inside;omega)
    obtain ⟨j,b⟩ := atIndex (show inside 9 (rep n z) by unfold inside;omega)
    rw [a] at dr
    rw [b] at dz
    have ex : ∃ r, h ∣ idx r-idx i ∧ n+n+1 ∣ row (idx r)-idx j := by
      apply Classical.byContradiction
      intro hyp
      exact g i j (fun r hr => hyp ⟨r,hr⟩)
    obtain ⟨k,u,v⟩ := ex
    exact ⟨idx k,by unfold inside idx;omega,diff u dr,diff v dz⟩
  · intro x y hx hy
    obtain ⟨i,rfl⟩ := atIndex hx
    obtain ⟨j,rfl⟩ := atIndex hy
    exact p i j
  · intro x z hx d b l u
    obtain ⟨i,rfl⟩ := atIndex hx
    obtain ⟨j,rfl⟩ := atIndex (show inside 9 z by unfold inside;omega)
    exact q i j d b l u

theorem first : Level 9 row sign 1 4 :=
  realize (by decide) (by decide) (by decide) (by decide) ⟨0,rfl⟩ rfl (by decide +kernel)

theorem third : Level 9 row sign 3 1 :=
  realize (by decide) (by decide) (by decide) (by decide) ⟨1,rfl⟩ rfl (by decide +kernel)

#print axioms profile
#print axioms first
#print axioms third
end Example

end Stair
