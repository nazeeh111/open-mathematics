import StairLinear

/-! One run describes grids with arithmetic progressions of horizontal
positions and column counts. Consecutive grids move up by b. Their
origins and column counts are checked at the two endpoints. -/

namespace PalletLoading.Support.Sampling.Profile.Runs
open AxisChange Fifteen

structure Run where
  turned : Bool
  times : ℕ
  rows : ℕ
  x : Form
  y : ℤ
  cols : Form

namespace Run

def width (r : Run) (a b : ℕ) := (size a b r.turned:ℤ)
def high (r : Run) (a b : ℕ) := (r.rows:ℤ)*size b a r.turned

def right (r : Run) (a b : ℕ) : Form :=
  ⟨r.x.c+r.cols.c*r.width a b,r.x.slope+r.cols.slope*r.width a b⟩

def bottom (r : Run) (b : ℕ) : Form := ⟨r.y,b⟩
def top (r : Run) (a b : ℕ) : Form := ⟨r.y+r.high a b,b⟩

def last (r : Run) := (r.times:ℤ)-1

def bounds (r : Run) (W H a b : ℕ) (i : ℤ) : Bool :=
  decide (0≤r.x.eval i ∧ 0≤(r.bottom b).eval i ∧ 1≤r.cols.eval i ∧
    (r.right a b).eval i≤W ∧ (r.top a b).eval i≤H)

def check (r : Run) (W H a b : ℕ) : Bool :=
  decide (0<r.times ∧ 0<r.rows ∧ (r.times=1 ∨ r.high a b≤b)) &&
  r.bounds W H a b 0 && r.bounds W H a b r.last

def grid (r : Run) (b : ℕ) (i : ℤ) : Block :=
  ⟨(r.x.eval i).toNat,((r.bottom b).eval i).toNat,r.turned,(r.cols.eval i).toNat,r.rows⟩

theorem right_val (r : Run) (a b : ℕ) (i : ℤ) :
    (r.right a b).eval i=r.x.eval i+r.cols.eval i*r.width a b := by
  simp only [right,Form.eval]
  ring

theorem top_val (r : Run) (a b : ℕ) (i : ℤ) :
    (r.top a b).eval i=(r.bottom b).eval i+r.high a b := by
  simp only [top,bottom,Form.eval]
  ring

variable {r : Run} {W H a b : ℕ} {i j : ℤ}

theorem form (h : r.check W H a b=true) :
    0<r.times ∧ 0<r.rows ∧ (r.times=1 ∨ r.high a b≤b) := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at h
  exact h.1.1

private theorem lo {f : Form} {t z : ℤ} (u : 0≤i) (v : i≤z)
    (x : t≤f.eval 0) (y : t≤f.eval z) : t≤f.eval i := by
  have eq (j : ℤ) : (Form.mk t 0).eval j=t := by simp [Form.eval]
  rw [← eq i]
  exact Form.between u v (by rwa [eq]) (by rwa [eq])

private theorem hi {f : Form} {t z : ℤ} (u : 0≤i) (v : i≤z)
    (x : f.eval 0≤t) (y : f.eval z≤t) : f.eval i≤t := by
  have eq (j : ℤ) : (Form.mk t 0).eval j=t := by simp [Form.eval]
  rw [← eq i]
  exact Form.between u v (by rwa [eq]) (by rwa [eq])

theorem bounds_at (h : r.check W H a b=true) (l : 0≤i) (u : i≤r.last) :
    0≤r.x.eval i ∧ 0≤(r.bottom b).eval i ∧ 1≤r.cols.eval i ∧
      (r.right a b).eval i≤W ∧ (r.top a b).eval i≤H := by
  simp only [check,bounds,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨_,u₁,u₂,u₃,u₄,u₅⟩,v₁,v₂,v₃,v₄,v₅⟩ := h
  exact ⟨lo l u u₁ v₁,lo l u u₂ v₂,lo l u u₃ v₃,hi l u u₄ v₄,hi l u u₅ v₅⟩

theorem to_integer (h : r.check W H a b=true) (l : 0≤i) (u : i≤r.last) :
    ((r.grid b i).x:ℤ)=r.x.eval i ∧
    ((r.grid b i).y:ℤ)=(r.bottom b).eval i ∧
    ((r.grid b i).cols:ℤ)=r.cols.eval i ∧
    ((r.grid b i).right a b:ℤ)=(r.right a b).eval i ∧
    ((r.grid b i).top a b:ℤ)=(r.top a b).eval i := by
  obtain ⟨x,y,c,_,_⟩ := bounds_at h l u
  have pos : 0≤r.cols.eval i := by omega
  simp only [Block.right,Block.top,grid,Nat.cast_add,Nat.cast_mul,
    Int.toNat_of_nonneg x,Int.toNat_of_nonneg y,Int.toNat_of_nonneg pos,
    right_val,top_val,width,high, and_self]

theorem inside (h : r.check W H a b=true) (l : 0≤i) (u : i≤r.last) :
    (r.grid b i).right a b≤W ∧ (r.grid b i).top a b≤H := by
  obtain ⟨_,_,_,x,y⟩ := to_integer h l u
  obtain ⟨_,_,_,X,Y⟩ := bounds_at h l u
  omega

end Run

#print axioms Run.bounds_at
#print axioms Run.to_integer
#print axioms Run.inside
end PalletLoading.Support.Sampling.Profile.Runs
