import Comparison.Stripe

/-! On the pass side the list is an upper bound on P times the
current profile minus the claimed increase. The claimed increase
is a secant plus the amount set aside for the whole time interval. -/
namespace Prophet58.Encounter.Wait.Integer
open Set
set_option maxHeartbeats 6000000
set_option maxRecDepth 7000

def edge (g : Grid) (q fee x v l r : ℤ) :=
  decide (q*g.P*x+g.T*l ≤ v+q*fee+g.T*r)

def related (g : Grid) (q fee : ℤ) (x v l r : Block) : Bool :=
  decide (x.a=v.a ∧ x.b=v.b ∧ l.a=v.a ∧ l.b=v.b ∧ r.a=v.a ∧ r.b=v.b) &&
  edge g q fee x.v.l v.v.l l.v.l r.v.l &&
  edge g q fee x.v.m v.v.m l.v.m r.v.m &&
  edge g q fee x.v.r v.v.r l.v.r r.v.r

def sync (g : Grid) (q fee : ℤ) : List Block → List Block → List Block → List Block → Bool
  | [], [], [], [] => true
  | x::xs, v::vs, l::ls, r::rs => related g q fee x v l r && sync g q fee xs vs ls rs
  | _, _, _, _ => false

noncomputable def func (g : Grid) (U : List Block) := view g.Y g.S U

noncomputable def gradient (g : Grid) (q fee : ℤ) (L R : List Block) (y : ℝ) :=
  ((g.T:ℝ)/q)*(func g R y-func g L y) + fee/g.E

variable {g : Grid} {q fee : ℤ} {X V L R : List Block} {a b c d : Block}
  {p : ℝ}

theorem sync.collect (u : sync g q fee X V L R = true) (hb : b ∈ V) :
    ∃ a ∈ X, ∃ c ∈ L, ∃ d ∈ R, related g q fee a b c d = true := by
  induction V generalizing X L R with
  | nil => simp at hb
  | cons h t ih =>
    cases X with
    | nil => simp [sync] at u
    | cons x xs =>
      cases L with
      | nil => simp [sync] at u
      | cons l ls =>
        cases R with
        | nil => simp [sync] at u
        | cons r rs =>
          rw [sync,Bool.and_eq_true] at u
          rcases List.mem_cons.mp hb with e|e
          · subst b
            exact ⟨x,by simp,l,by simp,r,by simp,u.1⟩
          obtain ⟨a,ha,c,hc,d,hd,j⟩ := ih u.2 e
          exact ⟨a,List.mem_cons_of_mem _ ha,c,List.mem_cons_of_mem _ hc,
            d,List.mem_cons_of_mem _ hd,j⟩

theorem edge.sound {x v l r : ℤ} (u : Units g) (qp : 0 < (q:ℝ))
    (h : edge g q fee x v l r = true) :
    (g.P:ℝ)*(x/g.E)-((g.T:ℝ)/q*(r/g.E-l/g.E)+fee/g.E) ≤
      v/((q:ℝ)*g.E) := by
  rw [edge,decide_eq_true_eq] at h
  have k := (Int.cast_le (R:=ℝ)).mpr h
  push_cast at k
  have e : (0:ℝ) < g.E := by
    unfold Grid.E
    push_cast
    exact mul_pos (mul_pos (by norm_num) u.yp) u.sp
  apply le_of_mul_le_mul_left _ (mul_pos qp e)
  rw [mul_div_cancel₀ _ (mul_pos qp e).ne']
  have w (x : ℤ) : (q:ℝ)*g.E*(x/g.E) = q*x := by
    rw [mul_assoc,mul_div_cancel₀ _ e.ne']
  rw [mul_sub,mul_left_comm _ (g.P:ℝ),w,mul_add,w,← mul_assoc ((q:ℝ)*g.E) (g.T/q),
    show (q:ℝ)*g.E*(g.T/q)=(g.T:ℝ)*g.E by field_simp;ring,
    mul_assoc (g.T:ℝ),mul_sub,mul_div_cancel₀ _ e.ne',mul_div_cancel₀ _ e.ne']
  linarith only [k]

theorem combine_edges (f h u v : Controls) {P τ F : ℝ}
    (a : P*f.left-(τ*(v.left-u.left)+F) ≤ h.left)
    (b : P*f.mid-(τ*(v.mid-u.mid)+F) ≤ h.mid)
    (c : P*f.right-(τ*(v.right-u.right)+F) ≤ h.right)
    (hp : p ∈ Icc (0:ℝ) 1) :
    P*f.atPoint p-(τ*(v.atPoint p-u.atPoint p)+F) ≤ h.atPoint p := by
  unfold Controls.atPoint
  linarith only [mul_le_mul_of_nonneg_left a (sq_nonneg (1-p)),
    mul_le_mul_of_nonneg_left b (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hp.1)
      (sub_nonneg.mpr hp.2)),mul_le_mul_of_nonneg_left c (sq_nonneg p)]

theorem related.upper (u : Units g) (qp : 0 < (q:ℝ))
    (e : related g q fee a b c d = true)
    (ia : Image g.Y g.S X (func g X)) (ic : Image g.Y g.S L (func g L))
    (id : Image g.Y g.S R (func g R)) (ha : a ∈ X) (hc : c ∈ L) (hd : d ∈ R) :
    (b.piece g.Y (q*g.S:ℝ)).above (fun z => g.P*func g X z-gradient g q fee L R z) := by
  simp only [related,Bool.and_eq_true,decide_eq_true_eq] at e
  obtain ⟨⟨⟨⟨e₁,e₂,e₃,e₄,e₅,e₆⟩,e₇⟩,e₈⟩,e₉⟩ := e
  intro t ht
  have w := combine_edges (a.v.real g.E) (b.v.real ((q:ℝ)*g.E))
    (c.v.real g.E) (d.v.real g.E) (edge.sound u qp e₇) (edge.sound u qp e₈)
    (edge.sound u qp e₉) ht
  have f : (g.E:ℝ) = 2*g.Y*g.S := by unfold Grid.E;push_cast;rfl
  have fv : 2*(g.Y:ℝ)*(q*g.S) = q*(2*(g.Y:ℝ)*g.S) := by ring
  have ax := ia a ha _ ht
  have cx := ic c hc _ ht
  have dx := id d hd _ ht
  simp only [Block.piece,e₁,e₂,e₃,e₄,e₅,e₆] at ax cx dx
  simp only [Block.piece,gradient,ax,cx,dx,f,fv]
  rw [f] at w
  exact w

theorem walls {start : ℤ} (u : Units g) (qp : 0 < q)
    (x : chain g.Y 0 0 X = true) (l : chain g.Y 0 0 L = true)
    (r : chain g.Y 0 0 R = true) (v : chain g.Y 0 start V = true)
    (s : sync g q fee X V L R = true) :
    Walls g q X V (func g X) (gradient g q fee L R) := by
  have ax := chain.image x u.yp g.S
  refine ⟨qp,ax.rep x u.yp,?_⟩
  intro y hy
  obtain ⟨b,hb,t,ht,e⟩ := chain.locate v u.yp (x:=y)
    (by simpa only [Int.cast_zero,zero_div] using hy.1) hy.2
  obtain ⟨a,ha,c,hc,d,hd,w⟩ := sync.collect s hb
  have z := related.upper u (Int.cast_pos.mpr qp) w (X:=X) (L:=L) (R:=R) ax
    (chain.image l u.yp g.S) (chain.image r u.yp g.S) ha hc hd
  exact ⟨b.piece g.Y (q*g.S:ℝ),List.mem_map.mpr ⟨b,hb,rfl⟩,t,ht,e,
    by rw [e];exact z t ht⟩

#print axioms walls
end Prophet58.Encounter.Wait.Integer
