import GridCertificate

/-! Replace integer unit intervals by runs of positive length, periodically
modulo the long tile side. The formula for uncovered area does not enumerate
the enlarged board. -/
namespace PalletLoading.Grids
open Finset Lines

variable {W H a b d x y w n : ℕ} {Z : Fin n → Box}

def span (u : ℕ → ℕ) (b x w : ℕ) := ∑ z ∈ axis x w, u (z%b)
def point (u : ℕ → ℕ) (b x : ℕ) := span u b 0 x

theorem point_add (u : ℕ → ℕ) (b x w : ℕ) :
    point u b (x+w) = point u b x + span u b x w := by
  have h : axis 0 (x+w) = axis 0 x ∪ axis x w := by
    ext
    simp only [axis_mem,mem_union]
    omega
  have e : Disjoint (axis 0 x) (axis x w) := by
    rw [disjoint_left]
    intro i a b
    simp only [axis_mem] at *
    omega
  simp only [point,span,h,sum_union e]

theorem point_mono (u : ℕ → ℕ) (b : ℕ) : Monotone (point u b) := by
  intro i j le
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le le
  rw [point_add]
  omega

theorem span_period (u : ℕ → ℕ) (hb : 0<b) (x : ℕ) :
    span u b x b = ∑ i ∈ range b, u i := by
  unfold span
  calc
    _ = ∑ z ∈ axis x b, ∑ i ∈ range b, if z%b=i then u i else 0 := by
      refine sum_congr rfl fun z _ => ?_
      rw [sum_ite_eq,if_pos (mem_range.mpr (Nat.mod_lt z hb))]
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun i hi => ?_
      rw [← sum_filter, sum_const]
      change (res b i (axis x b)).card • u i = u i
      rw [one_hit _ _ _ (mem_range.mp hi),one_smul]

theorem point_decompose (u : ℕ → ℕ) (hb : 0<b) (L : ℕ) :
    point u b L = L/b*(∑ i ∈ range b, u i) + ∑ i ∈ range (L%b), u i := by
  induction L using Nat.strong_induction_on with
  | h L ih =>
    by_cases le : L<b
    · have h : axis 0 L = range L := by ext; simp [axis_mem]
      rw [Nat.div_eq_of_lt le, Nat.mod_eq_of_lt le, zero_mul, zero_add, point,span,h]
      exact sum_congr rfl fun i hi => by rw [Nat.mod_eq_of_lt ((mem_range.mp hi).trans le)]
    have lt : L-b < L := by omega
    have e : L-b+b=L := Nat.sub_add_cancel (by omega)
    have eq := point_add u b (L-b) b
    rw [e,span_period _ hb, ih (L-b) lt] at eq
    have u₁ : (L-b)%b = L%b := by
      conv_rhs => rw [← e,Nat.add_mod_right]
    have u₂ : L/b=(L-b)/b+1 := by
      conv_lhs => rw [← e,Nat.add_div_right _ hb]
    rw [eq,u₁,u₂,add_mul,one_mul]
    omega

theorem span_short {u : ℕ → ℕ} (hu : ∀ i<b, ∃ k : ℕ, u i = 1+a*k)
    (hb : 0<b) (x : ℕ) : a ∣ span u b x a := by
  have all (z : ℕ) : ∃ k : ℕ, u (z%b) = 1+a*k := hu _ (Nat.mod_lt z hb)
  choose f hf using all
  unfold span
  simp only [hf,sum_add_distrib,sum_const,smul_eq_mul,mul_one,axis_card,← mul_sum]
  exact Nat.dvd_add (dvd_refl a) (dvd_mul_right _ _)

def expand (u v : ℕ → ℕ) (b : ℕ) (p : Box) : Box :=
  ⟨point u b p.x,point v b p.y,span u b p.x p.w,span v b p.y p.h⟩

theorem expand_size (u v : ℕ → ℕ) (b : ℕ) (p : Box) :
    (expand u v b p).w*(expand u v b p).h =
      ∑ z ∈ p.cells, u (z.1%b)*v (z.2%b) := by
  simp only [Box.cells,Box.xs,Box.ys,expand,span,sum_product,← mul_sum,← sum_mul]

private theorem end_le (h : axis x w ⊆ axis 0 W) (hw : 0<w) : x+w≤W := by
  have hx := axis_mem.mp (h (axis_mem.mpr (show x≤x+w-1 ∧ x+w-1<x+w from by omega)))
  omega

private theorem separate (p q : Box) (d : Disjoint p.cells q.cells)
    (pw : 0<p.w) (ph : 0<p.h) (qw : 0<q.w) (qh : 0<q.h) : Apart p q := by
  by_contra e
  unfold Apart at e
  have hit : (max p.x q.x,max p.y q.y) ∈ p.cells := by
    simp only [Box.cells,Box.xs,Box.ys,mem_product,axis_mem]
    omega
  apply disjoint_left.mp d hit
  simp only [Box.cells,Box.xs,Box.ys,mem_product,axis_mem]
  omega

theorem stretch_geometry (ha : 0<a) (hb : 0<b) (g : Good Z W H a b)
    {u v : ℕ → ℕ}
    (hu : ∀ i<b, ∃ k : ℕ, u i = 1+a*k)
    (hv : ∀ i<b, ∃ k : ℕ, v i = 1+a*k)
    (ud : (∑ i ∈ range b, u i) = d) (vd : (∑ j ∈ range b, v j) = d) :
    Cert (point u b W) (point v b H) a d n
      (point u b W * point v b H -
        ∑ z ∈ missing Z W H, u (z.1%b)*v (z.2%b)) := by
  have hw (i) : 0<(Z i).w := by have := g.dir i; omega
  have hh (i) : 0<(Z i).h := by have := g.dir i; omega
  refine ⟨Fin n,inferInstance,fun i => expand u v b (Z i),by simp,?_,?_,?_,?_⟩
  · intro i
    simp only [Aligned,expand]
    rcases g.dir i with ⟨e,f⟩|⟨e,f⟩
    · rw [e,f,span_period v hb,vd]
      exact Or.inl ⟨span_short hu hb _,dvd_refl _⟩
    · rw [e,f,span_period u hb,ud]
      exact Or.inr ⟨dvd_refl _,span_short hv hb _⟩
  · intro i
    simp only [Within,expand,← point_add]
    exact ⟨point_mono u b (end_le (g.xL i) (hw i)),point_mono v b (end_le (g.yL i) (hh i))⟩
  · intro i j ne
    simp only [Apart,expand,← point_add]
    rcases separate _ _ (g.sep i j ne) (hw i) (hh i) (hw j) (hh j) with e|e|e|e
    · exact Or.inl (point_mono u b e)
    · exact Or.inr (Or.inl (point_mono u b e))
    · exact Or.inr (Or.inr (Or.inl (point_mono v b e)))
    · exact Or.inr (Or.inr (Or.inr (point_mono v b e)))
  · have h := sum_sdiff g.sub (f:=fun z => u (z.1%b)*v (z.2%b))
    rw [← expand_size u v b (board W H)] at h
    change (∑ z ∈ missing Z W H, u (z.1%b)*v (z.2%b)) +
      (∑ z ∈ cover Z, u (z.1%b)*v (z.2%b)) = point u b W * point v b H at h
    unfold cover at h
    rw [sum_biUnion (by intro i _ j _ h; exact g.sep i j h)] at h
    simp only [expand_size]
    omega

#print axioms stretch_geometry
end PalletLoading.Grids
