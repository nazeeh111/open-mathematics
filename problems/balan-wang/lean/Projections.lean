import ProjectionBase

/-! Orthogonal complements and a projection formula by row deletion. -/
noncomputable section
namespace CriticalFrames.Geometry
open Finset
variable {n m : ℕ} {a : ArrayR n m} {t : ℝ} {S : Sites n} {i j : Fin n}

def IsProjection (a : ArrayR n m) (S : Sites n) (x p : Vec m) : Prop :=
  Null a S p ∧ ∀ z, Null a S z → ip p z = ip x z

theorem projected_step {x p v : Vec m} (hx : IsProjection a S x p)
    (hv : IsProjection a S (a i) v) :
    IsProjection a (insert i S) x (p - (ip x v / sq v) • v) := by
  have e : ip (a i) v = sq v := (hv.2 v hv.1).symm
  have ep : ip (a i) p = ip x v := by
    rw [← hv.2 p hx.1,ip_comm v p,hx.2 v hv.1]
  constructor
  · intro k hk
    rw [ip_sub,ip_smul]
    rcases mem_insert.mp hk with rfl | hk
    · rw [e,ep]
      by_cases hn : v = 0
      · simp [hn]
      · rw [div_mul_cancel₀ _ (sq_pos hn).ne',sub_self]
    · rw [hx.1 k hk,hv.1 k hk,mul_zero,sub_self]
  · intro z hz
    have h : Null a S z := fun j hj => hz j (mem_insert_of_mem hj)
    rw [sub_ip,smul_ip,hx.2 z h,hv.2 z h,hz i (mem_insert_self _ _),mul_zero,sub_zero]

theorem exists_projection (a : ArrayR n m) (S : Sites n) (x : Vec m) :
    ∃ p, IsProjection a S x p := by
  induction S using Finset.induction_on generalizing x with
  | empty => exact ⟨x,fun _ hi => False.elim (not_mem_empty _ hi),fun _ _ => rfl⟩
  | @insert i S hi ih =>
    obtain ⟨p,hp⟩ := ih x
    obtain ⟨v,hv⟩ := ih (a i)
    exact ⟨_,projected_step hp hv⟩

def pr (a : ArrayR n m) (S : Sites n) (x : Vec m) : Vec m :=
  (exists_projection a S x).choose

theorem projected (a : ArrayR n m) (S : Sites n) (x : Vec m) :
    IsProjection a S x (pr a S x) := (exists_projection a S x).choose_spec

theorem pr_null (a : ArrayR n m) (S : Sites n) (x : Vec m) :
    Null a S (pr a S x) := (projected a S x).1

theorem pr_ip (x : Vec m) {z : Vec m} (hz : Null a S z) :
    ip (pr a S x) z = ip x z := (projected a S x).2 z hz

theorem pr_unique {x p : Vec m} (h : IsProjection a S x p) : pr a S x = p := by
  have hz : Null a S (pr a S x - p) := by
    intro j hj
    rw [ip_sub,pr_null a S x j hj,h.1 j hj,sub_self]
  apply sub_eq_zero.mp
  apply sq_eq_zero
  rw [sq,sub_ip,pr_ip _ hz,h.2 _ hz,sub_self]

theorem pr_fix {x : Vec m} (h : Null a S x) : pr a S x = x :=
  pr_unique ⟨h,fun _ _ => rfl⟩

theorem pr_self (a : ArrayR n m) (S : Sites n) (x : Vec m) :
    ip x (pr a S x) = sq (pr a S x) := (pr_ip x (pr_null a S x)).symm

theorem pr_swap (a : ArrayR n m) (S : Sites n) (x y : Vec m) :
    ip x (pr a S y) = ip (pr a S x) y := by
  rw [← pr_ip x (pr_null a S y),ip_comm (pr a S x),pr_ip y (pr_null a S x),ip_comm y]

theorem pr_row (a : ArrayR n m) (hi : i ∈ S) : pr a S (a i) = 0 := by
  apply sq_eq_zero
  rw [← pr_self,pr_null a S (a i) i hi]

theorem pr_insert (a : ArrayR n m) (S : Sites n) (i : Fin n) (x : Vec m) :
    pr a (insert i S) x = pr a S x -
      (ip x (pr a S (a i)) / sq (pr a S (a i))) • pr a S (a i) :=
  pr_unique (projected_step (projected a S x) (projected a S (a i)))

theorem pr_add (a : ArrayR n m) (S : Sites n) (x y : Vec m) :
    pr a S (x+y) = pr a S x + pr a S y := by
  apply ip_ext
  intro z
  rw [← pr_swap,add_ip,add_ip,pr_swap,pr_swap _ _ y]

theorem pr_sum {α : Type*} (a : ArrayR n m) (S : Sites n) (s : Finset α)
    (v : α → Vec m) (c : α → ℝ) :
    pr a S (∑ i ∈ s, c i • v i) = ∑ i ∈ s, c i • pr a S (v i) := by
  apply ip_ext
  intro z
  rw [← pr_swap,sum_ip,sum_ip]
  apply sum_congr rfl
  intro i _
  rw [smul_ip,smul_ip,pr_swap]

theorem Stable.proj_pos (h : Stable a t) (hs : S.card < m) (hi : i ∉ S) :
    0 < sq (pr a S (a i)) := by
  obtain ⟨x,hx,hn⟩ := h.test hs hi
  apply sq_pos
  intro hc
  exact hn (by rw [← pr_ip _ hx,hc,zero_ip])

theorem Stable.proj_full (h : Stable a t) (hs : S.card = m) (x : Vec m) :
    pr a S x = 0 := h.trivial hs (pr_null _ _ _)

end CriticalFrames.Geometry
end
