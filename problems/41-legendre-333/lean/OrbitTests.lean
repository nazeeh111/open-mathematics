import Remaining

/-! Exact smaller sets of lags for each possible nontrivial common action. -/
namespace Legendre.Remaining
open Finset

-- Consecutive powers of two, starting at 1.
def half : List (ZMod 37) := [1,2,4,8,16,32,27,17,34,31,25,13,26,15,30,23,9]
def third : List (ZMod 37) := [1,2,4,8,16,32,27,17,34,31,25]
def graph : List (ZMod 37) := [1,2,4,8,16,32,27,17,34,31,25,13]

def points (l : List (ZMod 37)) : Finset C :=
  Finset.filter (fun (i : C) => (cut9 i = 1 ∨ cut9 i = 4) ∧ (l.contains (cut37 i) = true)) univ

set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

theorem sizes : (points half).card = 34 ∧ (points third).card = 22 ∧
    (points graph).card = 24 := by decide

theorem fixed_error {a b : C → ℤ} {u : C} (hu : IsUnit u)
    (ha : Multiplier a u) (hb : Multiplier b u) : Fixed (error a b) u := by
  intro s
  have nz : u*s = 0 ↔ s=0 :=
    ⟨fun f => (Units.mulLeft hu.unit).injective (by
      change (hu.unit : C)*s = (hu.unit : C)*0
      rw [hu.unit_spec, f, mul_zero]), fun h => by rw [h,mul_zero]⟩
  simp only [error, affine_lags hu ha s, affine_lags hu hb s, nz]

def exhaustive (l : List (ZMod 37)) (v : (ZMod 37)) : Prop :=
  ∀ d : (ZMod 37), d ≠ 0 → d ∈ l ∨ v*d ∈ l ∨ v*(v*d) ∈ l

theorem half_exhaustive : exhaustive (18 :: half) (cut37 73) := by
  unfold exhaustive
  decide

theorem third_exhaustive : exhaustive (13 :: third) (cut37 10) := by
  unfold exhaustive
  decide

theorem graph_exhaustive : exhaustive graph 10 := by
  unfold exhaustive
  decide

theorem transport {l : List (ZMod 37)} {u : C} (f : C → ℤ) (fix : Fixed f u)
    (rep : exhaustive l (cut37 u)) (s : C) (hs : cut37 s ≠ 0) :
    ∃ i : C, cut37 i ∈ l ∧ f s = f i ∧ (i=s ∨ i=u*s ∨ i=u*(u*s)) := by
  rcases rep (cut37 s) hs with h|h|h
  · exact ⟨s,h,rfl,.inl rfl⟩
  · exact ⟨u*s,by rw [map_mul]; exact h,(fix s).symm,.inr (.inl rfl)⟩
  · exact ⟨u*(u*s),by rw [map_mul,map_mul]; exact h,
      ((fix (u*s)).trans (fix s)).symm,.inr (.inr rfl)⟩

theorem pure {l : List (ZMod 37)} {u : C} {d : (ZMod 37)} (h : cut9 u = 1)
    (rep : exhaustive (d :: l) (cut37 u)) (f : C → ℤ) (fix : Fixed f u)
    (rows : ∀ i, project Nine.π f i = 0) (axis : ∀ i, axes i → f i = 0)
    (small : ∀ i ∈ points l, f i = 0) : ∀ s ∈ tests, f s = 0 := by
  intro s hs
  have row := (mem_filter.mp hs).2.1
  let S := univ.filter fun i => cut9 i = cut9 s
  let T := S.filter fun i => f i ≠ 0
  have pick (t : C) (ht : t ∈ T) :
      ∃ i : C, cut9 i = cut9 s ∧ cut37 i = d ∧ f t = f i := by
    obtain ⟨k,nz⟩ := mem_filter.mp ht
    have rt := (mem_filter.mp k).2
    have jt : cut37 t ≠ 0 := fun z => nz (axis _ (.inr z))
    obtain ⟨i,li,eq,step⟩ := transport f fix rep t jt
    have ir : cut9 i = cut9 s := by
      rcases step with rfl|rfl|rfl
      · exact rt
      · rw [map_mul,h,one_mul]; exact rt
      · rw [map_mul,map_mul,h,one_mul,one_mul]; exact rt
    rcases List.mem_cons.mp li with l0|l1
    · exact ⟨i,ir,l0,eq⟩
    · exfalso
      apply nz
      rw [eq]
      exact small i (mem_filter.mpr ⟨mem_univ _, by rw [ir]; exact ⟨row,by simpa using l1⟩⟩)
  refine Classical.byContradiction fun ne => ?_
  have sm : s ∈ T := mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,rfl⟩,ne⟩
  obtain ⟨j,rj,dj,ej⟩ := pick _ sm
  have constant (i : C) (hi : i ∈ T) : f i = f s := by
    obtain ⟨k,rk,dk,ek⟩ := pick _ hi
    have a : k=j := sub_eq_zero.mp (crt_zero (k-j) (by rw [map_sub,rk,rj,sub_self])
      (by rw [map_sub,dk,dj,sub_self]))
    rw [ek,ej,a]
  have z : ∑ i ∈ S, f i = 0 := by
    have a := rows (cut9 s)
    unfold project at a
    rw [← sum_filter] at a
    exact a
  have kill : ∑ i ∈ T, f i = 0 := by
    refine Eq.trans (sum_subset (filter_subset _ _) ?_) z
    intro i hi ht
    refine Classical.byContradiction fun neg => ?_
    exact ht (mem_filter.mpr ⟨hi,neg⟩)
  have con : ∑ i ∈ T, f i = ∑ _i ∈ T, f s := sum_congr rfl constant
  rw [con, sum_const, nsmul_eq_mul] at kill
  have pos : 0 < T.card := card_pos.mpr ⟨s,sm⟩
  exact (mul_ne_zero (by exact_mod_cast pos.ne' : (T.card:ℤ) ≠ 0) ne) kill

theorem coupled {u : C} (hu : u = 121 ∨ u = 211)
    (f : C → ℤ) (fix : Fixed f u) (cols : ∀ i, project p111 f i = 0)
    (small : ∀ i ∈ points graph, f i = 0) : ∀ i ∈ tests, f i = 0 := by
  have rep : exhaustive graph (cut37 u) := by
    rcases hu with rfl|rfl
    · rw [show cut37 121 = 10 by decide]
      exact graph_exhaustive
    · unfold exhaustive
      decide
  have good (i : C) (r : cut9 i = 1 ∨ cut9 i = 4) (j : cut37 i ∈ graph) :
      f i = 0 := small _ (mem_filter.mpr ⟨mem_univ _,r,by simpa using j⟩)
  have alt (i : C) (r : cut9 i = 1 ∨ cut9 i = 4 ∨ cut9 i = 7)
      (j : cut37 i ∈ graph) : f i = 0 := by
    rcases r with h|h|h
    · exact good i (.inl h) j
    · exact good i (.inr h) j
    have p := cols (p111 i)
    rw [column_three] at p
    have a : cut9 (i+111) = 1 := by rw [map_add,h]; decide
    have b : cut9 (i+222) = 4 := by rw [map_add,h]; decide
    have c : cut37 (i+111) ∈ graph := by
      rw [map_add,show cut37 111 = 0 by decide,add_zero]
      exact j
    have d : cut37 (i+222) ∈ graph := by
      rw [map_add,show cut37 222 = 0 by decide,add_zero]
      exact j
    simpa only [good _ (.inl a) c,good _ (.inr b) d,add_zero] using p
  intro s hs
  obtain ⟨r,nz,_⟩ := (mem_filter.mp hs).2
  obtain ⟨i,j,eq,step⟩ := transport f fix rep s nz
  rw [eq]
  apply alt _ _ j
  have k : cut9 u = 4 := by rcases hu with rfl|rfl <;> decide
  rcases step with rfl|rfl|rfl <;> rcases r with a|a <;>
    simp only [map_mul,k,a] <;> decide

def action (u : C) (l : List (ZMod 37)) : Prop :=
  (u = 73 ∧ l = half) ∨ (u = 10 ∧ l = third) ∨ ((u = 121 ∨ u = 211) ∧ l = graph)

/-- A simultaneous affine action leaves 34, 22 or 24 unit lags to
test, in addition to both projections and all nonunit lags. -/
theorem reduced {a b : C → ℤ} {u : C} {l : List (ZMod 37)}
    (sign : ∀ i, (a i = 1 ∨ a i = -1) ∧ (b i = 1 ∨ b i = -1))
    (sa : ∑ i, a i = 1) (sb : ∑ i, b i = 1)
    (ac : action u l) (hu : IsUnit u) (ha : Multiplier a u) (hb : Multiplier b u) :
    IsPair a b ↔
      (∀ s, corr (project Nine.π a) s + corr (project Nine.π b) s =
        (if s = 0 then 668 else 0) - 74) ∧
      (∀ s, corr (project p111 a) s + corr (project p111 b) s =
        (if s = 0 then 668 else 0) - 6) ∧
      (∀ s, axes s → error a b s = 0) ∧ (∀ s ∈ points l, error a b s = 0) := by
  constructor
  · intro h
    have ok (s : C) : error a b s = 0 := by rw [error,pair_corr h s]; ring
    exact ⟨Nine.pair h,exact111 h,fun s _ => ok s,fun s _ => ok s⟩
  rintro ⟨h,k,ax,v⟩
  have r := projected Nine.π 37 (fibers _ Nine.onto 37 (by simp [ZMod.card]))
    (a := a) (b := b) (by norm_num; exact h)
  have c := projected p111 3 (fibers _ onto111 3 (by simp [ZMod.card]))
    (a := a) (b := b) (by norm_num; exact k)
  refine (criterion sign sa sb).mpr ⟨h,k,ax,?_⟩
  have fix := fixed_error hu ha hb
  rcases ac with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨p,rfl⟩
  · exact pure (by decide : cut9 73 = 1) half_exhaustive _ fix r ax v
  · exact pure (by decide : cut9 10 = 1) third_exhaustive _ fix r ax v
  · exact coupled p _ fix c v

end Legendre.Remaining
