import EmptyLines
import Mathlib.Tactic.LinearCombination

namespace PalletLoading.Lines
open Finset

/-- Whenever a length is filled, both counts must be the indicated ones. -/
def Unique (a b L i j : ℕ) : Prop :=
  L = a*i + b*j ∧ ∀ u v : ℕ, L = a*u+b*v → u=i ∧ v=j

variable {n W H a b A B C D K m r s : ℕ}
variable {Z : Fin n → Box}

def active (Z : Fin n → Box) (x : ℕ) : Finset (Fin n) :=
  univ.filter (fun i => x ∈ (Z i).xs)

def count (Z : Fin n → Box) (x m : ℕ) :=
  ∑ i : Fin n, if x ∈ (Z i).xs ∧ (Z i).w=m then (1:ℕ) else 0

def total (Z : Fin n → Box) (m : ℕ) :=
  ∑ i : Fin n, if (Z i).w=m then (1:ℕ) else 0

theorem Good.full (g : Good Z W H a b) {x : ℕ} (hx : x ∈ axis 0 W)
    (free : ∀ y ∈ axis 0 H, (x,y) ∉ missing Z W H) :
    ∑ i ∈ active Z x, (Z i).h = H := by
  have hu : (active Z x).biUnion (fun i => (Z i).ys) = axis 0 H := by
    ext y
    constructor
    · intro hy
      obtain ⟨i,_,h⟩ := mem_biUnion.mp hy
      exact g.yL i h
    · intro hy
      have hc : (x,y) ∈ cover Z := by
        by_contra h
        exact free y hy (mem_sdiff.mpr ⟨mem_product.mpr ⟨hx,hy⟩,h⟩)
      obtain ⟨i,_,h⟩ := mem_biUnion.mp hc
      exact mem_biUnion.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,(mem_product.mp h).1⟩,
        (mem_product.mp h).2⟩
  have dis : (↑(active Z x) : Set (Fin n)).PairwiseDisjoint (fun i => (Z i).ys) := by
    intro i hi j hj ne
    change Disjoint (Z i).ys (Z j).ys
    rw [disjoint_left]
    intro y yi yj
    exact disjoint_left.mp (g.sep i j ne)
      (mem_product.mpr ⟨(mem_filter.mp hi).2, yi⟩ : (x,y) ∈ (Z i).cells)
      (mem_product.mpr ⟨(mem_filter.mp hj).2,yj⟩)
  have cards := congrArg Finset.card hu
  rw [card_biUnion dis,axis_card] at cards
  simpa only [Box.ys,axis_card] using cards

theorem Good.by_width (g : Good Z W H a b) (ne : a ≠ b) (x : ℕ) :
    ∑ i ∈ active Z x, (Z i).h = a*count Z x b + b*count Z x a := by
  unfold active count
  rw [sum_filter, mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl ?_
  intro i _
  rcases g.dir i with ⟨h,k⟩ | ⟨h,k⟩ <;>
    by_cases hx : x ∈ (Z i).xs <;> simp [hx,h,k,ne,Ne.symm ne]

theorem Good.count_total (g : Good Z W H a b) (hr : r<m) :
    (∑ x ∈ res m r (axis 0 W), count Z x m) = total Z m := by
  unfold count total
  rw [sum_comm]
  refine sum_congr rfl ?_
  intro i _
  by_cases hi : (Z i).w=m
  · simp only [hi, and_true, if_true]
    rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
    have h : (res m r (axis 0 W)).filter (fun x => x ∈ (Z i).xs) =
        res m r (Z i).xs := by
      ext x
      simp only [res,mem_filter]
      exact ⟨fun p => ⟨p.2,p.1.2⟩, fun p => ⟨⟨g.xL i p.1,p.2⟩,p.1⟩⟩
    rw [h,Box.xs,hi,one_hit _ _ _ hr]
  · simp [hi]

theorem Good.tile_total (g : Good Z W H a b) (ne : a ≠ b) :
    total Z b + total Z a = n := by
  unfold total
  rw [← sum_add_distrib]
  calc
    _ = ∑ _i : Fin n, (1 : ℕ) := sum_congr rfl fun i _ => by
      rcases g.dir i with ⟨h,_⟩ | ⟨h,_⟩ <;> simp [h,ne,Ne.symm ne]
    _ = n := by simp

theorem Good.count_full (g : Good Z W H a b) (ne : a ≠ b)
    (uniq : Unique a b H A B) (hx : Misses Prod.fst (missing Z W H) m r)
    (hm : m=a ∨ m=b) (hr : r < m) :
    total Z m = (res m r (axis 0 W)).card * (if m=b then A else B) := by
  rw [← g.count_total hr]
  have he (x : ℕ) (h : x ∈ res m r (axis 0 W)) :
      count Z x m = (if m=b then A else B) := by
    have heq := (g.full (mem_filter.mp h).1 (fun y _ hy =>
      hx (x,y) hy (mem_filter.mp h).2)).symm.trans (g.by_width ne x)
    obtain ⟨u,v⟩ := uniq.2 _ _ heq
    rcases hm with rfl|rfl
    · simpa only [if_neg ne] using v
    · simpa using u
  rw [sum_congr rfl he, sum_const, smul_eq_mul]

theorem Good.balance (g : Good Z W H a b) (ne : a ≠ b)
    (uniq : Unique a b H A B) (area : W*H=n*(a*b)+K)
    (hr : r < a) (hs : s < b)
    (hx : Misses Prod.fst (missing Z W H) a r)
    (hy : Misses Prod.fst (missing Z W H) b s) :
    ((W : ℤ) - a*(res a r (axis 0 W)).card) * (b*B) +
    ((W : ℤ) - b*(res b s (axis 0 W)).card) * (a*A) = K := by
  have h := g.tile_total ne
  rw [g.count_full ne uniq hx (.inl rfl) hr, g.count_full ne uniq hy (.inr rfl) hs,
    if_neg ne,if_pos rfl] at h
  have eq : (W : ℤ) * H = n * ((a:ℤ)*b) + K := by exact_mod_cast area
  have eH : (H : ℤ) = a*(A:ℤ) + b*(B:ℤ) := by exact_mod_cast uniq.1
  have en : ((res b s (axis 0 W)).card : ℤ) * A +
            ((res a r (axis 0 W)).card : ℤ) * B = n := by exact_mod_cast h
  rw [← en, eH] at eq
  linear_combination eq

def Box.flip (q : Box) : Box := ⟨q.y,q.x,q.h,q.w⟩

theorem Good.flip (g : Good Z W H a b) : Good (fun i => (Z i).flip) H W a b := by
  refine ⟨?_,g.yL,g.xL,?_⟩
  · intro i
    have := g.dir i
    dsimp [Box.flip]
    omega
  · intro i j ne
    rw [disjoint_left]
    rintro ⟨x,y⟩ h k
    exact disjoint_left.mp (g.sep i j ne)
      (mem_product.mpr ⟨(mem_product.mp h).2,(mem_product.mp h).1⟩ : (y,x) ∈ (Z i).cells)
      (mem_product.mpr ⟨(mem_product.mp k).2,(mem_product.mp k).1⟩)

theorem misses_flip (hy : Misses Prod.snd (missing Z W H) m r) :
    Misses Prod.fst (missing (fun i => (Z i).flip) H W) m r := by
  rintro ⟨x,y⟩ h
  apply hy (y,x)
  obtain ⟨hb,hc⟩ := mem_sdiff.mp h
  refine mem_sdiff.mpr ⟨mem_product.mpr ⟨(mem_product.mp hb).2,(mem_product.mp hb).1⟩,?_⟩
  intro h'
  obtain ⟨i,hi,he⟩ := mem_biUnion.mp h'
  exact hc (mem_biUnion.mpr ⟨i,hi,mem_product.mpr
    ⟨(mem_product.mp he).2,(mem_product.mp he).1⟩⟩)

structure Equations (W H a b A B C D K : ℕ) (r s u v : ℤ) : Prop where
  prodA : r*s=K
  prodB : u*v=K
  x : r*(b*B)+u*(a*A)=K
  y : s*(b*D)+v*(a*C)=K
  rmod : (a : ℤ) ∣ (W : ℤ)-r
  smod : (a : ℤ) ∣ (H : ℤ)-s
  umod : (b : ℤ) ∣ (W : ℤ)-u
  vmod : (b : ℤ) ∣ (H : ℤ)-v

theorem equations (ne : a ≠ b) (uh : Unique a b H A B) (uw : Unique a b W C D)
    (area : W*H=n*(a*b)+K) (ka : K<a) (kb : K<b) (p : RealPacks W H a b n) :
    ∃ r s u v : ℤ, Equations W H a b A B C D K r s u v := by
  obtain ⟨Z,g⟩ := integer_boxes p
  have eq := g.waste area
  obtain ⟨i,hi,xi⟩ := avoid (missing Z W H) Prod.fst (by omega : (missing Z W H).card<a)
  obtain ⟨j,hj,yj⟩ := avoid (missing Z W H) Prod.snd (by omega : (missing Z W H).card<a)
  obtain ⟨k,hk,xk⟩ := avoid (missing Z W H) Prod.fst (by omega : (missing Z W H).card<b)
  obtain ⟨l,hl,yl⟩ := avoid (missing Z W H) Prod.snd (by omega : (missing Z W H).card<b)
  have ha := g.product (.inl rfl) hi hj xi yj
  have hb := g.product (.inr rfl) hk hl xk yl
  rw [eq] at ha hb
  refine ⟨_,_,_,_,ha,hb,g.balance ne uh area hi hk xi xk,
    g.flip.balance ne uw ((Nat.mul_comm H W).trans area) hj hl
      (misses_flip yj) (misses_flip yl),?_,?_,?_,?_⟩ <;>
    rw [sub_sub_cancel] <;> exact dvd_mul_right _ _

end PalletLoading.Lines
