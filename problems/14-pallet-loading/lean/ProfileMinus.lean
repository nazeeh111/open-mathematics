import ProfileExact

/-! One fewer vertical slot than a multiple of P.
After removing complete horizontal layers, every level has room for an
extra vertical interval in a schedule of capacity mP. Fill one column
with such intervals before selecting every m-th one. -/

namespace PalletLoading.Support.Sampling.Profile
open AxisChange Finset Progression

variable {ι : Type} [LinearOrder ι] {W H a b P R m k l n t : ℕ}
  {C D : Finset ι} {y : ι → ℕ}

omit [LinearOrder ι] in
theorem Timeline.turn (f : Timeline a b P R H C D y) : Timeline b a R P H D C y := by
  refine ⟨f.dis.symm,f.ver,f.hor,?_⟩
  intro t
  rw [add_comm,mul_comm R P]
  exact f.bound t

structure OneLess (W a b P R m : ℕ) : Prop where
  ha : 0<a
  hb : 0<b
  hp : 0<P
  hr : 0<R
  hm : 0<m
  x : P*b≤W
  y : R*a≤W
  fits : FitsInto W b a (P*R) R P
  rem : R+1=m*P

/-- The largest vertical count must be paid for once. This statement
uses an equivalent inequality for every individual strip. -/
def Reduced (H a b P m k l : ℕ) : Prop :=
  ∃ u v : Fin P → ℕ, (∀ i, u i*b+v i*a≤H) ∧ (∑ i, v i)=k ∧
    ∀ i, l+u i ≤ m*∑ j, u j

private theorem extra {h v : ℕ} (f : h*R+v*P≤P*R) (e : R+1=m*P) (low : h<P) :
    h*(m*P)+(v+1)*P ≤ P*(m*P) := by
  rw [← e]
  by_contra bad
  have g : P*(R+1)+P≤h*(R+1)+(v+1)*P := by
    have u : R+1 < h*m+(v+1) := by
      apply lt_of_not_ge
      intro no
      have high := Nat.mul_le_mul_right P no
      rw [add_mul, mul_assoc,← e,mul_comm (R+1) P] at high
      omega
    have more := Nat.mul_le_mul_right P u
    rw [Nat.succ_mul,add_mul (h*m),mul_assoc h m,← e,mul_comm (R+1) P] at more
    exact more
  linarith only [g,f,low]

private def enlargeTime (y : ι → ℕ) (b : ℕ) : ι ⊕ ℕ → ℕ :=
  Sum.elim y (fun j => j*b)

private def embed (S : Finset ι) : Finset (ι ⊕ ℕ) := S.image Sum.inl
private def dummy (ι : Type) [DecidableEq ι] (n : ℕ) : Finset (ι ⊕ ℕ) :=
  (range n).image Sum.inr

private theorem real_count (S : Finset ι) (y : ι → ℕ) (b a t : ℕ) :
    (live (embed S) (enlargeTime y b) a t).card=(live S y a t).card := by
  have e : live (embed S) (enlargeTime y b) a t=embed (live S y a t) := by
    ext i
    cases i <;> simp [live,embed,enlargeTime]
  rw [e,embed,card_image_of_injective _ Sum.inl_injective]

private theorem dummy_one (y : ι → ℕ) (b n t : ℕ) :
    (live (dummy ι n) (enlargeTime y b) b t).card≤1 := by
  apply card_le_one.mpr
  intro x hx z hz
  obtain ⟨mx,fx⟩ := mem_filter.mp hx
  obtain ⟨mz,fz⟩ := mem_filter.mp hz
  obtain ⟨i,_,rfl⟩ := mem_image.mp mx
  obtain ⟨j,_,rfl⟩ := mem_image.mp mz
  simp only [enlargeTime,Sum.elim_inr] at fx fz
  rcases lt_trichotomy i j with lt|rfl|gt
  · have m := Nat.mul_le_mul_right b lt
    rw [Nat.succ_mul] at m
    omega
  · rfl
  · have m := Nat.mul_le_mul_right b gt
    rw [Nat.succ_mul] at m
    omega

private theorem rebuild (f : Timeline a b P R H C D y)
    (e : R+1=m*P) (thin : ∀ t, (live C y a t).card<P) :
    Timeline a b P (m*P) H (embed C) (embed D ∪ dummy ι (H/b)) (enlargeTime y b) := by
  constructor
  · rw [disjoint_left]
    intro x hx hz
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    rcases mem_union.mp hz with h|h
    · have di : i ∈ D := by simpa [embed] using h
      exact disjoint_left.mp f.dis hi di
    · simp [dummy] at h
  · intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    exact f.hor i hi
  · intro x hx
    rcases mem_union.mp hx with r|r
    · obtain ⟨i,hi,rfl⟩ := mem_image.mp r
      exact f.ver i hi
    · obtain ⟨j,hj,rfl⟩ := mem_image.mp r
      have hi := Nat.mul_le_mul_right b (mem_range.mp hj)
      rw [Nat.succ_mul] at hi
      exact hi.trans (Nat.div_mul_le_self H b)
  · intro t
    have le : (live (embed D ∪ dummy ι (H/b)) (enlargeTime y b) b t).card ≤
        (live D y b t).card+1 := by
      unfold live
      rw [filter_union]
      exact (card_union_le _ _).trans (Nat.add_le_add (real_count D y b b t).le
        (dummy_one y b _ t))
    rw [real_count]
    exact (Nat.add_le_add_left (Nat.mul_le_mul_right P le) _).trans
      (extra (f.bound t) e (thin t))

private theorem helper {κ : Type} {C D : Finset κ} {x : κ → ℕ}
    (key : κ → ℕ) (inj : Function.Injective key) (f : Timeline a b P (m*P) H C D x)
    (ha : 0<a) (hb : 0<b) (hm : 0<m) (hp : 0<P) :
    ∃ u v : Fin P → ℕ, (∀ p, u p*b+v p*a≤H) ∧ (∑ p, v p)=C.card ∧
      D.card≤m*∑ p, u p ∧ m*(∑ p, u p)<D.card+m := by
  letI := LinearOrder.lift' key inj
  exact f.profiles ha hb hm hp (Or.inl rfl)

private theorem extract (key : ι → ℕ) (inj : Function.Injective key) (f : Timeline a b P R H C D y) (ha : 0<a) (hb : 0<b)
    (hp : 0<P) (hm : 0<m) (e : R+1=m*P) (thin : ∀ t, (live C y a t).card<P) :
    Reduced H a b P m C.card D.card := by
  have g := rebuild f e thin
  let id (i : ι ⊕ ℕ) := Sum.elim (fun j => 2*key j) (fun j => 2*j+1) i
  have inject : Function.Injective id := by
    rintro (i|i) (j|j) eq <;> simp only [id,Sum.elim_inl,Sum.elim_inr] at eq
    · exact congrArg Sum.inl (inj (by omega))
    · omega
    · omega
    · exact congrArg Sum.inr (by omega)
  obtain ⟨u,v,fit,total,low,_⟩ := helper id inject g ha hb hm hp
  have card (S : Finset ι) : (embed S).card=S.card := by
    rw [embed,card_image_of_injective _ Sum.inl_injective]
  have dis : Disjoint (embed D) (dummy ι (H/b)) := by
    rw [disjoint_left]
    intro x hx hz
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    simp [dummy] at hz
  have dd : (dummy ι (H/b)).card=H/b := by
    rw [dummy,card_image_of_injective _ Sum.inr_injective,card_range]
  rw [card] at total
  rw [card_union_of_disjoint dis,card,dd] at low
  refine ⟨u,v,fit,total,?_⟩
  intro i
  have bound : u i≤H/b := (Nat.le_div_iff_mul_le hb).mpr
    ((Nat.le_add_right _ _).trans (fit i))
  exact (Nat.add_le_add_left bound _).trans low

theorem OneLess.necessary (d : OneLess W a b P R m) (pack : RealSplit W H a b k l) :
    Reduced H a b P m k l := by
  obtain ⟨C,D,y,h,g,f⟩ := projection pack d.fits
  obtain ⟨q,T,x,room,sum,rest,thin⟩ := f.turn.peel d.hb d.ha d.hr d.hp
  obtain ⟨u,v,fit,total,low⟩ := extract Fin.val Fin.val_injective rest.turn d.ha d.hb d.hp d.hm d.rem thin
  rw [g] at low
  refine ⟨u,fun i => v i+q,?_,?_,low⟩
  · intro i
    rw [add_mul]
    have := fit i
    omega
  · rw [sum_add_distrib,total,sum_const,smul_eq_mul,card_univ,Fintype.card_fin,mul_comm P q]
    omega

#print axioms Timeline.turn
#print axioms OneLess.necessary
end PalletLoading.Support.Sampling.Profile
