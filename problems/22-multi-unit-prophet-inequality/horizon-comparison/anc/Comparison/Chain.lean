import Comparison.Ticket

/-! Ordered, adjacent quadratic intervals with integer endpoints.
A single evaluation function represents all the stored polynomials,
including the two values at each shared endpoint. -/
namespace Prophet58.Encounter.Wait.Integer
open Set
set_option maxHeartbeats 5000000
set_option maxRecDepth 6800

def chain (Y : ℤ) : ℤ → ℤ → List Block → Bool
  | _, _, [] => false
  | l, v, b::bs => decide (b.a=l ∧ b.a < b.b ∧ b.v.l=v) &&
    if b.b=Y then bs.isEmpty else (decide (b.b < Y) && chain Y b.b b.v.r bs)

noncomputable def read (Y S x : ℝ) : List Block → ℝ
  | [] => 0
  | c::cs => if x ≤ (c.b:ℝ)/Y then
      (c.piece Y S).data.atPoint ((x*Y-c.a)/(c.b-c.a:ℝ))
    else read Y S x cs

noncomputable def view (Y S : ℝ) (cs : List Block) (x : ℝ) := read Y S x cs

def Image (Y S : ℝ) (cs : List Block) (W : ℝ → ℝ) :=
  ∀ c ∈ cs, ∀ h ∈ Icc (0:ℝ) 1,
    W (lerp (c.piece Y S).lo (c.piece Y S).hi h) = (c.piece Y S).data.atPoint h

variable {l v Y : ℤ} {c b : Block} {cs : List Block} {S x y t : ℝ}

theorem lerp_bounds (e : x ≤ y) (h : t ∈ Icc (0:ℝ) 1) :
    lerp x y t ∈ Icc x y := by
  unfold lerp
  constructor
  · linarith only [mul_nonneg h.1 (sub_nonneg.mpr e)]
  linarith only [mul_nonneg (sub_nonneg.mpr h.2) (sub_nonneg.mpr e)]

theorem chain.start (a : chain Y l v cs = true) (yp : 0 < (Y:ℝ)) (S : ℝ) :
    view Y S cs (l/Y) = (v:ℝ)/(2*Y*S) := by
  cases cs with
  | nil => simp [chain] at a
  | cons b bs =>
    rw [chain,Bool.and_eq_true,decide_eq_true_eq] at a
    obtain ⟨⟨rfl,h,rfl⟩,_⟩ := a
    have s := div_le_div_of_nonneg_right
      (show (b.a:ℝ) ≤ b.b by exact_mod_cast h.le) yp.le
    simp only [view,read,if_pos s,div_mul_cancel₀ _ yp.ne',sub_self,zero_div]
    simp [Controls.atPoint,Block.piece,Three.real]

theorem chain.range (a : chain Y l v cs = true) (e : c ∈ cs) : l ≤ c.a ∧ c.a < c.b := by
  induction cs generalizing l v with
  | nil => simp at e
  | cons b bs ih =>
    rw [chain,Bool.and_eq_true,decide_eq_true_eq] at a
    obtain ⟨⟨f,h,g⟩,r⟩ := a
    rcases List.mem_cons.mp e with q|q
    · subst c;exact ⟨f.ge,h⟩
    split at r
    · simp only [List.isEmpty_iff] at r
      simp [r] at q
    rw [Bool.and_eq_true] at r
    have z := ih r.2 q
    exact ⟨f.ge.trans (h.le.trans z.1),z.2⟩

theorem chain.image (a : chain Y l v cs = true) (yp : 0 < (Y:ℝ)) (S : ℝ) :
    Image Y S cs (view Y S cs) := by
  induction cs generalizing l v with
  | nil => simp [chain] at a
  | cons b bs ih =>
    intro c hc j hj
    rw [chain,Bool.and_eq_true,decide_eq_true_eq] at a
    obtain ⟨⟨f,h,g⟩,r⟩ := a
    rcases List.mem_cons.mp hc with q|q
    · subst c
      have e : (b.a:ℝ) < b.b := by exact_mod_cast h
      have t := lerp_bounds (div_le_div_of_nonneg_right e.le yp.le) hj
      have coord : (lerp ((b.a:ℝ)/Y) ((b.b:ℝ)/Y) j*Y-b.a)/(b.b-b.a:ℝ)=j := by
        rw [div_eq_iff (sub_pos.mpr e).ne']
        unfold lerp
        field_simp
        ring
      simp only [view,read,Block.piece,if_pos t.2,coord]
    split at r
    · simp only [List.isEmpty_iff] at r
      simp [r] at q
    rw [Bool.and_eq_true] at r
    have ok := r.2
    have z := chain.range ok q
    have lo := div_le_div_of_nonneg_right (show (b.b:ℝ) ≤ c.a by exact_mod_cast z.1) yp.le
    have hi := div_le_div_of_nonneg_right (show (c.a:ℝ) ≤ c.b by exact_mod_cast z.2.le) yp.le
    let u := lerp (c.piece Y S).lo (c.piece Y S).hi j
    have low : (b.b:ℝ)/Y ≤ u := lo.trans (lerp_bounds hi hj).1
    have eq : view Y S bs u=(c.piece Y S).data.atPoint j := ih ok c q j hj
    change view Y S (b::bs) u=_
    rw [← eq]
    rcases low.eq_or_lt with w|w
    · rw [← w,chain.start ok yp S]
      have e : (b.a:ℝ) < b.b := by exact_mod_cast h
      simp only [view,read,if_pos (le_refl _),div_mul_cancel₀ _ yp.ne',
        div_self (sub_pos.mpr e).ne']
      simp [Controls.atPoint,Block.piece,Three.real]
    simp only [view,read,if_neg (not_le.mpr w)]

theorem chain.locate (a : chain Y l v cs = true) (yp : 0 < (Y:ℝ))
    (lo : (l:ℝ)/Y ≤ x) (hi : x ≤ 1) :
    ∃ c ∈ cs, ∃ h ∈ Icc (0:ℝ) 1, x=lerp (c.a/Y) (c.b/Y) h := by
  induction cs generalizing l v with
  | nil => simp [chain] at a
  | cons b bs ih =>
    rw [chain,Bool.and_eq_true,decide_eq_true_eq] at a
    obtain ⟨⟨f,_,_⟩,r⟩ := a
    subst l
    rcases le_total x ((b.b:ℝ)/Y) with s|s
    · exact ⟨b,by simp,segment lo s⟩
    split at r
    next h =>
      rw [h,div_self yp.ne'] at s
      exact ⟨b,by simp,segment lo (by rwa [h,div_self yp.ne'])⟩
    rw [Bool.and_eq_true] at r
    obtain ⟨d,hd,u⟩ := ih r.2 s
    exact ⟨d,List.mem_cons_of_mem _ hd,u⟩

theorem Image.rep {W : ℝ → ℝ} (s : Image Y S cs W)
    (a : chain Y 0 v cs = true) (yp : 0 < (Y:ℝ)) :
    represent (cs.map fun b => b.piece Y S) W := by
  intro u hu
  obtain ⟨c,hc,t,ht,e⟩ := chain.locate a yp (x:=u) (by simpa only [Int.cast_zero,zero_div] using hu.1) hu.2
  exact ⟨c.piece Y S,List.mem_map.mpr ⟨c,hc,rfl⟩,t,ht,e,by rw [e];exact (s c hc t ht).le⟩

#print axioms chain.image
#print axioms Image.rep
end Prophet58.Encounter.Wait.Integer
