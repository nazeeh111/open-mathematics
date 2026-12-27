import GridRows

/-! A sequence of rows on the same pallet, with the last strip filled
by a rectangular grid. The first row has index zero. -/

namespace PalletLoading.Staggered
open Finset

variable {W a b d t n N v s c h : ℕ} {L : ℕ → ℕ} {B X : ℕ → ℕ → ℕ}

theorem ordered_const (p : v ≤ W) : Ordered n W (fun _ => v) := by
  induction n generalizing W with
  | zero => exact True.intro
  | succ n ih =>
    rw [Ordered]
    exact ⟨p,ih (le_refl v)⟩

theorem sky_const (i : ℕ) (e : i < W) :
    sky n v d (fun _ => W) i = v+n*d := by
  induction n generalizing v with
  | zero => simp [sky]
  | succ n ih =>
    rw [sky,if_pos e]
    change sky n (v+d) d (fun _ => W) i = _
    rw [ih,Nat.succ_mul]
    omega

theorem Ordered.bound (o : Ordered n W L) (j : ℕ) (hj : j<n) : L j ≤ W := by
  induction n generalizing L W j with
  | zero => omega
  | succ m ih =>
    rw [Ordered] at o
    cases j with
    | zero => exact o.1
    | succ j => exact (ih o.2 j (by omega)).trans o.1

theorem Front.top (p : Front W a b (sky n v d L) c)
    (o : Ordered n W L) (al : a ∣ d) (width : b ∣ W)
    (edge : ∀ j, j<n → b ∣ L j) (height : a ∣ h) :
    Front W a b (fun _ => v+n*d+h) c := by
  have full := horizontal p al o (ordered_const (le_refl W))
    (fun j hj => ⟨o.bound j hj,Nat.dvd_sub width (edge _ hj)⟩)
  have flat : Front W a b (fun _ => v+n*d) c :=
    full.change (fun i hi => sky_const i hi)
  refine flat.grid (x:=0) (z:=W) (y:=v+n*d) (h:=h) ?_ (Or.inr ⟨by simpa using width, height⟩)
  exact ⟨by omega,le_refl _,by intros;exact ⟨rfl,rfl⟩,by intros;omega⟩

structure Sweep (a b d t n N s : ℕ) (B X : ℕ → ℕ → ℕ) : Prop where
  sn : 0<s
  nn : 0<n
  rows : ∀ i, i<s → Row a b d t n N (B i) (X i) (X (i+1))
  step : ∀ i, i+1<s → ∀ j, j<n → B (i+1) j ≤ B i (j+1)
  zero : ∀ j, j<n → X 0 j = 0
  last : ∀ j, j<n → b ∣ X s j

theorem Sweep.pass (r : Sweep a b d t n N s B X)
    (i : ℕ) (first : 0 < i) (last : i ≤ s) :
    ∃ e, Front (t*b+N*a) a b (sky n (i*b) (d*a) (left a b t (B (i-1)) (X i))) e ∧
      e+total n (X i)*a=i*(t*b) := by
  have one : ∀ i, i<s → ∃ e, Front (t*b+N*a) a b
        (sky n (i*b) (d*a) (right a b t (B i) (X i))) e ∧
        e+total n (X i)*a=i*(t*b) := by
    intro m hm
    induction m with
    | zero =>
      have row := r.rows 0 hm
      have o := (row.layer r.nn).ordered.1
      have z : total n (X 0) = 0 :=
        sum_eq_zero (fun j hj => r.zero j (mem_range.mp hj))
      have init : Front (t*b+N*a) a b (sky n (0*b) (d*a) (fun _ => 0)) 0 := by
        apply empty.change
        intro i _
        rw [(ordered_const (le_refl 0)).outside i (Nat.zero_le _)]
        simp
      refine ⟨0,horizontal init (dvd_mul_left _ _) (ordered_const (Nat.zero_le _)) o ?_,by simp [z]⟩
      intro j hj
      refine ⟨Nat.zero_le _,?_⟩
      simp only [right,r.zero j hj,zero_mul,add_zero,Nat.sub_zero]
      exact dvd_mul_left _ _
    | succ i ih =>
      obtain ⟨e,p,l⟩ := ih (by omega)
      have row := r.rows i (by omega)
      have step := row.layer r.nn
      have next := ((r.rows (i+1) hm).layer r.nn).ordered.1
      have ready := horizontal (vertical p row.side step) (dvd_mul_left _ _)
        step.ordered.2 next (row.join (r.step i hm))
      rw [Nat.succ_mul i b,Nat.succ_mul i (t*b)]
      refine ⟨_,ready,?_⟩
      have ll := row.loss
      omega
  cases i with
  | zero => omega
  | succ i =>
    obtain ⟨e,p,l⟩ := one i (by omega)
    have row := r.rows i (by omega)
    rw [Nat.succ_mul i b,Nat.succ_mul i (t*b),Nat.add_sub_cancel]
    refine ⟨_,vertical p row.side (row.layer r.nn),?_⟩
    have ll := row.loss
    omega

theorem Sweep.exact_count (r : Sweep a b d t n N s B X)
    (ap : 0<a) (bp : 0<b) (w : b ∣ N) (ht : a ∣ h)
    (tight : s*(t*b) < total n (X s)*a+a*b) (count : ℕ) :
    RealPacks (t*b+N*a) (s*b+n*(d*a)+h) a b count ↔
      count ≤ (t*b+N*a)*(s*b+n*(d*a)+h)/(a*b) := by
  obtain ⟨e,p,m⟩ := r.pass s r.sn (le_refl _)
  have ord := ((r.rows (s-1) (by have := r.sn; omega)).layer r.nn).ordered.2
  rw [Nat.sub_add_cancel (show 1≤s from r.sn)] at ord
  have wd : b ∣ t*b+N*a := dvd_add (dvd_mul_left _ _) (dvd_mul_of_dvd_left w _)
  have endP := p.top ord (dvd_mul_left _ _) wd (fun j hj =>
    dvd_add (dvd_mul_left _ _) (dvd_mul_of_dvd_left (r.last j hj) _)) ht
  exact endP.tight ap bp (by omega)

#print axioms Sweep.pass
#print axioms Sweep.exact_count
end PalletLoading.Staggered
