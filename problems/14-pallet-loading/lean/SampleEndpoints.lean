import SampleBreak

/-!
A finite set of fractions for the first-interval tests.

The intercepts of all fitting sums are between 0 and P. Include also
the horizontal line at P+1. The slopes are between 0 and R. Every
intersection on the nonnegative ray therefore has a representation
with numerator at most P+1 and denominator at most R.
-/

namespace PalletLoading.Support.Sampling
open Finset AxisChange

variable {P R W u v m z i j : ℕ} {x y : ℝ}

/-- y preserves comparison with every nonnegative fraction of the
stated numerator and denominator bounds. -/
private def Keeps (P R : ℕ) (x y : ℝ) : Prop :=
  ∀ a b : ℕ, a≤P → 0<b → b≤R →
    (x≤(a:ℝ)/b → y≤(a:ℝ)/b) ∧ ((a:ℝ)/b≤x → (a:ℝ)/b≤y)

/-- Move in the selected direction to the nearest listed fraction.
Equality at the starting point is allowed. -/
private theorem move (hr : 0<R) (hx : 0≤x) (dir : Bool)
    (bound : dir=true → x≤P) :
    ∃ m z : ℕ, 0<m ∧ m≤R ∧ z≤P ∧ Keeps P R x ((z:ℝ)/m) ∧
      if dir then x≤(z:ℝ)/m else (z:ℝ)/m≤x := by
  classical
  let L := (range (P+1) ×ˢ range (R+1)).filter (fun t : ℕ×ℕ => 0<t.2)
  let f (a : ℕ×ℕ) : ℝ := (a.1:ℝ)/a.2
  have mem (a b : ℕ) : (a,b) ∈ L ↔ a≤P ∧ 0<b ∧ b≤R := by
    simp only [L,mem_filter,mem_product,mem_range]
    omega
  cases dir
  · let D := L.filter (fun a => f a≤x)
    have non : D.Nonempty := ⟨(0,1),mem_filter.mpr
      ⟨(mem 0 1).mpr ⟨Nat.zero_le _,by decide,hr⟩,by simpa [f] using hx⟩⟩
    obtain ⟨⟨z,m⟩,p,h⟩ := exists_max_image D f non
    obtain ⟨l,w⟩ := mem_filter.mp p
    obtain ⟨zp,mp,mr⟩ := (mem z m).mp l
    refine ⟨m,z,mp,mr,zp,?_,w⟩
    intro a b ap bp br
    exact ⟨fun e => le_trans w e,fun e => h (a,b)
      (mem_filter.mpr ⟨(mem a b).mpr ⟨ap,bp,br⟩,e⟩)⟩
  · let D := L.filter (fun a => x≤f a)
    have non : D.Nonempty := ⟨(P,1),mem_filter.mpr
      ⟨(mem P 1).mpr ⟨le_rfl,by decide,hr⟩,by simpa [f] using bound rfl⟩⟩
    obtain ⟨⟨z,m⟩,p,h⟩ := exists_min_image D f non
    obtain ⟨l,w⟩ := mem_filter.mp p
    obtain ⟨zp,mp,mr⟩ := (mem z m).mp l
    refine ⟨m,z,mp,mr,zp,?_,w⟩
    intro a b ap bp br
    exact ⟨fun e => h (a,b) (mem_filter.mpr ⟨(mem a b).mpr ⟨ap,bp,br⟩,e⟩),
      fun e => le_trans e w⟩

private theorem Keeps.lines (s : Keeps P R x y) (hx : 0≤x) (hy : 0≤y)
    {a b c d : ℕ} (ap : a≤P) (br : b≤R) (cp : c≤P) (dr : d≤R)
    (h : (a:ℝ)+b*x≤(c:ℝ)+d*x) : (a:ℝ)+b*y≤(c:ℝ)+d*y := by
  rcases lt_trichotomy b d with lt|eq|gt
  · rcases le_total a c with le|le
    · exact add_le_add (by exact_mod_cast le)
        (mul_le_mul_of_nonneg_right (by exact_mod_cast lt.le) hy)
    have pos : 0<d-b := by omega
    have dp : (0:ℝ)<((d-b:ℕ):ℝ) := by exact_mod_cast pos
    have up : (((a-c:ℕ):ℝ)/((d-b:ℕ):ℝ))≤x := by
      rw [div_le_iff₀ dp,Nat.cast_sub le,Nat.cast_sub lt.le]
      linarith
    have f := (div_le_iff₀ dp).mp ((s (a-c) (d-b) (by omega) pos (by omega)).2 up)
    rw [Nat.cast_sub le,Nat.cast_sub lt.le] at f
    linarith
  · subst d
    linarith
  · have le : a≤c := by
      have g := mul_le_mul_of_nonneg_right (by exact_mod_cast gt.le : (d:ℝ)≤b) hx
      exact_mod_cast (show (a:ℝ)≤c by linarith)
    have pos : 0<b-d := by omega
    have dp : (0:ℝ)<((b-d:ℕ):ℝ) := by exact_mod_cast pos
    have down : x≤(((c-a:ℕ):ℝ)/((b-d:ℕ):ℝ)) := by
      rw [le_div_iff₀ dp,Nat.cast_sub le,Nat.cast_sub gt.le]
      linarith
    have f := (le_div_iff₀ dp).mp ((s (c-a) (b-d) (by omega) pos (by omega)).1 down)
    rw [Nat.cast_sub le,Nat.cast_sub gt.le] at f
    linarith

private theorem active (hu : 0<u) (hv : 0<v) (W : ℕ) (x : ℝ) :
    ∃ i j : ℕ, i*u+j*v≤W ∧ Supports W u v x ((i:ℝ)+j*x) := by
  let S := (range (W/u+1) ×ˢ range (W/v+1)).filter
    (fun t : ℕ×ℕ => t.1*u+t.2*v≤W)
  have ne : S.Nonempty := ⟨(0,0),by simp [S]⟩
  obtain ⟨⟨i,j⟩,h,b⟩ := exists_max_image S (fun t => (t.1:ℝ)+t.2*x) ne
  refine ⟨i,j,(mem_filter.mp h).2,?_⟩
  intro a d fit
  have left : a≤W/u := (Nat.le_div_iff_mul_le hu).mpr (by omega)
  have right : d≤W/v := (Nat.le_div_iff_mul_le hv).mpr (by omega)
  exact b (a,d) (mem_filter.mpr ⟨mem_product.mpr
    ⟨mem_range.mpr (Nat.lt_succ_of_le left),mem_range.mpr (Nat.lt_succ_of_le right)⟩,fit⟩)

/-- An active sum gives the exact numerator of the rational supporting wall. -/
theorem wall_numerator (hu : 0<u) (hv : 0<v) (hm : 0<m)
    (pair : i*u+j*v≤W) (s : Supports W u v ((z:ℝ)/m) ((i:ℝ)+j*((z:ℝ)/m))) :
    wall W u v m z=i*m+j*z := by
  have mp : (0:ℝ)<m := by exact_mod_cast hm
  apply le_antisymm
  · apply (wall_le_iff hu hv).mpr
    intro a b fit
    have e := mul_le_mul_of_nonneg_right (s a b fit) mp.le
    rw [add_mul,add_mul,mul_assoc (b:ℝ),mul_assoc (j:ℝ),div_mul_cancel₀ _ mp.ne'] at e
    exact_mod_cast e
  · exact ((wall_le_iff hu hv).mp le_rfl) i j pair

/-- A failed affine comparison on a supporting wall is witnessed
by one of the bounded fractions. The extra ceiling constraint is
optional. The alternative slope condition controls the unbounded ray. -/
theorem endpoint_failure (hu : 0<u) (hv : 0<v) (fit : v≤W)
    {A B C X : ℝ} (hx : 0≤x) (s : Supports W u v x X) (hc : 0≤C)
    (ray : X≤((W/u:ℕ):ℝ)+1 ∨ B≤C*(W/v:ℕ))
    (bad : C*X < A+B*x) :
    ∃ m z : ℕ, 0<m ∧ m≤W/v ∧ z≤W/u+1 ∧
      (X≤((W/u:ℕ):ℝ)+1 → wall W u v m z≤(W/u+1)*m) ∧
      C*wall W u v m z < A*m+B*z := by
  obtain ⟨a,b,pair,top⟩ := active hu hv W x
  have ap : a≤W/u := (Nat.le_div_iff_mul_le hu).mpr (by omega)
  have br : b≤W/v := (Nat.le_div_iff_mul_le hv).mpr (by omega)
  have hr : 0<W/v := (Nat.le_div_iff_mul_le hv).mpr (by simpa using fit)
  have stop (g : C*b<B) : x≤((W/u+1:ℕ):ℝ) := by
    rw [Nat.cast_add,Nat.cast_one]
    rcases ray with hi|lo
    · have one := s 0 1 (by simpa using fit)
      norm_num at one
      exact one.trans hi
    · have f : b<W/v := by
        by_contra bad
        have same : b=W/v := by omega
        rw [same] at g
        exact (not_lt.mpr lo) g
      have e := top 0 (W/v) (by simpa using Nat.div_mul_le_self W v)
      have diff : (b:ℝ)+1 ≤ ((W/v:ℕ):ℝ) := by
        exact_mod_cast (show b+1≤W/v from f)
      have lim : (a:ℝ)≤((W/u:ℕ):ℝ) := by exact_mod_cast ap
      linarith only [mul_le_mul_of_nonneg_right diff hx,e,lim,zero_le_one (α:=ℝ)]
  let dir := decide (C*b<B)
  obtain ⟨m,z,hm,mr,zp,keep,toward⟩ :=
    move (P:=W/u+1) hr hx dir (fun e => stop (of_decide_eq_true e))
  have mp : (0:ℝ)<m := by exact_mod_cast hm
  let y := (z:ℝ)/m
  have hy : 0≤y := div_nonneg (Nat.cast_nonneg _) mp.le
  have support : Supports W u v y ((a:ℝ)+b*y) := by
    intro i j e
    have r : i≤W/u := (Nat.le_div_iff_mul_le hu).mpr (by omega)
    have d : j≤W/v := (Nat.le_div_iff_mul_le hv).mpr (by omega)
    exact keep.lines hx hy (by omega) d (by omega) br (top i j e)
  have we := wall_numerator hu hv hm pair support
  refine ⟨m,z,hm,mr,zp,?_,?_⟩
  · intro hi
    have lo : (a:ℝ)+b*x ≤ ((W/u+1:ℕ):ℝ)+((0:ℕ):ℝ)*x := by
      rw [Nat.cast_zero,zero_mul,add_zero,Nat.cast_add,Nat.cast_one]
      exact (s a b pair).trans hi
    have e := keep.lines hx hy (by omega : a≤W/u+1) br le_rfl (Nat.zero_le _) lo
    change (a:ℝ)+b*((z:ℝ)/m)≤((W/u+1:ℕ):ℝ)+(0:ℕ)*((z:ℝ)/m) at e
    have g := mul_le_mul_of_nonneg_right e mp.le
    rw [Nat.cast_zero,zero_mul,add_zero,add_mul,mul_assoc (b:ℝ),div_mul_cancel₀ _ mp.ne'] at g
    rw [we]
    exact_mod_cast g
  · have old := mul_le_mul_of_nonneg_left (s a b pair) hc
    have next : C*((a:ℝ)+b*y)<A+B*y := by
      by_cases e : C*b<B
      · have d : x≤y := by simpa [dir,e,y] using toward
        linarith only [old,bad,mul_le_mul_of_nonneg_right e.le (sub_nonneg.mpr d)]
      · have d : y≤x := by simpa [dir,e,y] using toward
        linarith only [old,bad,mul_le_mul_of_nonneg_right (not_lt.mp e) (sub_nonneg.mpr d)]
    have g := mul_lt_mul_of_pos_right next mp
    unfold y at g
    rw [mul_assoc C,add_mul,add_mul,mul_assoc (b:ℝ),mul_assoc B,div_mul_cancel₀ _ mp.ne'] at g
    rw [we]
    push_cast
    exact g

#print axioms wall_numerator
#print axioms endpoint_failure
end PalletLoading.Support.Sampling
