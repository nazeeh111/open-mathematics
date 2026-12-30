import StairRecords

/-! Detect strict overlaps between two runs without expanding either.
When both runs repeat, the difference of the two indices is one of
two consecutive integers. A single grid against a run is one query. -/

namespace PalletLoading.Support.Sampling.Profile.Runs
open Fifteen

variable {a b W H : ℕ} {i j : ℤ} {r s : Run}

def Overlap (a b : ℕ) (r s : Run) (i j : ℤ) :=
  s.x.eval j<(r.right a b).eval i ∧ r.x.eval i<(s.right a b).eval j ∧
  (s.bottom b).eval j<(r.top a b).eval i ∧ (r.bottom b).eval i<(s.top a b).eval j

def ValidIndex (r : Run) (i : ℤ) := 0≤i ∧ i≤r.last

def Clash (a b : ℕ) (r s : Run) :=
  ∃ i j, ValidIndex r i ∧ ValidIndex s j ∧ Overlap a b r s i j

def zero : Form := ⟨0,0⟩
def offset (t : ℤ) : Form := ⟨t,1⟩

def query (a b : ℕ) (r s : Run) (j : Form) : Bool :=
  possible 0 r.last [
    ⟨1+j.c,j.slope⟩,(Form.mk (s.times:ℤ) 0).sub j,
    (r.right a b).sub (s.x.comp j),((s.right a b).comp j).sub r.x,
    (r.top a b).sub ((s.bottom b).comp j),((s.top a b).comp j).sub (r.bottom b)]

def collide (a b : ℕ) (r s : Run) : Bool :=
  if s.times=1 then query a b r s zero
  else if r.times=1 then query a b s r zero
  else
    let t := (r.y-s.y)/b
    query a b r s (offset t) || query a b r s (offset (t+1))

private theorem query_iff (f : Form) :
    query a b r s f=true ↔
      ∃ i, ValidIndex r i ∧ ValidIndex s (f.eval i) ∧ Overlap a b r s i (f.eval i) := by
  rw [query,possible_iff]
  refine exists_congr fun x => ?_
  have t : (Form.mk (s.times:ℤ) 0).eval x=(s.times:ℤ) := by simp [Form.eval]
  have w : (Form.mk (1+f.c) f.slope).eval x=1+f.eval x := by simp [Form.eval,add_assoc]
  simp only [List.forall_mem_cons,Form.sub_eval,Form.comp_eval,t,w,sub_pos,ValidIndex,Overlap]
  unfold Run.last
  constructor
  · rintro ⟨low,high,u,v,a,b,c,d,_⟩
    exact ⟨⟨low,high⟩,⟨by omega,by omega⟩,a,b,c,d⟩
  · rintro ⟨⟨low,high⟩,⟨u,v⟩,a,b,c,d⟩
    exact ⟨low,high,by omega,by omega,a,b,c,d,by simp⟩

private theorem single (one : s.times=1) :
    query a b r s zero=true ↔ Clash a b r s := by
  rw [query_iff]
  constructor
  · exact fun ⟨x,u,v,h⟩ => ⟨x,_,u,v,h⟩
  · rintro ⟨x,y,u,v,h⟩
    have e : zero.eval x=y := by
      unfold ValidIndex Run.last at v
      simp [zero,Form.eval]
      omega
    exact ⟨x,u,by rwa [e],by rwa [e]⟩

private theorem swap : Clash a b s r ↔ Clash a b r s := by
  unfold Clash Overlap
  constructor <;> rintro ⟨x,y,u,v,l,h,e,f⟩ <;> exact ⟨y,x,v,u,h,l,f,e⟩

private theorem difference (hb : 0<b) (x : r.high a b≤b) (y : s.high a b≤b)
    (z : Overlap a b r s i j) :
    j=(offset ((r.y-s.y)/b)).eval i ∨ j=(offset ((r.y-s.y)/b+1)).eval i := by
  have pos : (0:ℤ)<b := by exact_mod_cast hb
  let t := (r.y-s.y)/b
  have low : t*(b:ℤ)≤r.y-s.y := (Int.le_ediv_iff_mul_le pos).mp le_rfl
  have high : r.y-s.y<(t+1)*b := (Int.ediv_lt_iff_lt_mul pos).mp (show t<t+1 by omega)
  obtain ⟨_,_,L,R⟩ := z
  rw [Run.top_val] at L R
  simp only [Run.bottom,Form.eval] at L R
  have lower : t+i≤j := by
    apply le_of_not_gt
    intro bad
    have e := mul_le_mul_of_nonneg_right (show j+1≤t+i by omega) pos.le
    linarith only [e,R,y,low]
  have upper : j≤t+1+i := by
    apply le_of_not_gt
    intro bad
    have e := mul_le_mul_of_nonneg_right (show t+1+i+1≤j by omega) pos.le
    linarith only [e,L,x,high]
  change j=(offset t).eval i ∨ j=(offset (t+1)).eval i
  simp only [offset,Form.eval,mul_one]
  omega

theorem collide_iff (hb : 0<b) (hr : r.check W H a b=true) (hs : s.check W H a b=true) :
    collide a b r s=true ↔ Clash a b r s := by
  unfold collide
  split
  · rename_i one
    exact single one
  · rename_i many
    split
    · rename_i one
      exact (single one).trans swap
    · rename_i other
      dsimp only
      rw [Bool.or_eq_true,query_iff,query_iff]
      constructor
      · rintro (⟨i,u,v,h⟩|⟨i,u,v,h⟩) <;> exact ⟨i,_,u,v,h⟩
      · rintro ⟨i,j,u,v,h⟩
        rcases difference hb ((Run.form hr).2.2.resolve_left other) ((Run.form hs).2.2.resolve_left many) h
          with eq|eq
        · subst j
          exact Or.inl ⟨i,u,v,h⟩
        · subst j
          exact Or.inr ⟨i,u,v,h⟩

theorem separate (hr : r.check W H a b=true) (hs : s.check W H a b=true)
    (x : ValidIndex r i) (y : ValidIndex s j) (h : ¬Overlap a b r s i j) :
    Apart a b (r.grid b i) (s.grid b j) := by
  obtain ⟨x₁,y₁,_,r₁,t₁⟩ := Run.to_integer hr x.1 x.2
  obtain ⟨x₂,y₂,_,r₂,t₂⟩ := Run.to_integer hs y.1 y.2
  unfold Apart
  unfold Overlap at h
  omega

theorem self (hr : r.check W H a b=true)
    (x : ValidIndex r i) (y : ValidIndex r j) (ne : i≠j) : ¬Overlap a b r r i j := by
  have h := (Run.form hr).2.2
  rcases h with one|small
  · unfold ValidIndex Run.last at x y
    omega
  · rintro ⟨_,_,f,g⟩
    rw [Run.top_val] at f g
    simp only [Run.bottom,Form.eval] at f g
    rcases lt_or_gt_of_ne ne with lt|gt
    · have e := mul_le_mul_of_nonneg_right (show i+1≤j by omega) (Int.ofNat_nonneg b)
      linarith only [e,f,small]
    · have e := mul_le_mul_of_nonneg_right (show j+1≤i by omega) (Int.ofNat_nonneg b)
      linarith only [e,g,small]

#print axioms collide_iff
#print axioms separate
#print axioms self
end PalletLoading.Support.Sampling.Profile.Runs
