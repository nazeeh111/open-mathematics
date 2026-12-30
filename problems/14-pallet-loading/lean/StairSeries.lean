import StairNumbers

/-! Four records can realize a wider range of parameters than q=e.
If q=e+(d+1)n, the horizontal width of each moving grid increases
by (d−1)n columns and the vertical increment increases by dn. -/

namespace PalletLoading.Support.Sampling.Profile.Runs.Series
open Stairs AxisChange

structure Plan (d g s t c : ℕ) : Prop extends Scale d g where
  v : 0<s
  h : 0<t
  f : 0<c
  stepWidth : s*short d g≤t*long d g
  fits : d*s*short d g+(t+c)*long d g≤width d g

variable {d g q e s t c n : ℕ}

def grids (d g s t c : ℕ) (i : Fin 4) : Run :=
  let a := short d g
  let b := long d g
  match i.val with
  | 0 => ⟨false,d+1,1,⟨0,(s*a:ℕ)⟩,0,⟨t,0⟩⟩
  | 1 => ⟨true,d,1,⟨0,0⟩,a,⟨s,s⟩⟩
  | 2 => ⟨true,d,1,⟨(t*b:ℕ),(s*a:ℕ)⟩,0,⟨(d*s:ℕ),-(s:ℤ)⟩⟩
  | _ => ⟨false,1,d+2,⟨(d*s*a+t*b:ℕ),0⟩,0,⟨c,0⟩⟩

theorem plan (p : Parameters d g q e) (eq : q=e+(d+1)*n) :
    Plan d g (e+d*n) (e+(d-1)*n) (fixedCols d g q e) := by
  have pos := p.pos
  have small := p.room
  have fit : n≤g := by rw [add_mul,one_mul] at eq; omega
  have le : n≤e*g := fit.trans (Nat.le_mul_of_pos_left _ pos)
  refine ⟨p.toScale,by omega,by omega,p.nonempty,?_,?_⟩
  · linarith only [congrArg (fun x => n*x) p.toScale.ratio,
      congrArg (fun x => e*x) p.toScale.shift,le]
  · have sum : e+(d-1)*n+fixedCols d g q e=(d-1)*(g-(e+d*n)) := by
      have count : g-(e+d*n)=g-q+n := by rw [add_mul,one_mul] at eq; omega
      rw [count,mul_add,fixedCols]
      have := p.space
      omega
    have room : e+d*n≤g := by rw [add_mul,one_mul] at eq; omega
    rw [sum,width]
    have r := congrArg (fun z => (g-(e+d*n))*z) p.toScale.ratio
    have u := congrArg (fun z => d*z*short d g) (Nat.sub_add_cancel room)
    linarith only [r,u,Nat.zero_le (g-(e+d*n))]

theorem Plan.good (p : Plan d g s t c) (i : Fin 4) :
    (grids d g s t c i).check (width d g) (board d g) (short d g) (long d g)=true := by
  let a := short d g
  let b := long d g
  have hd : 0<d := p.toScale.hd
  have ab : (a:ℤ)≤b := by
    have x := p.toScale.shift
    unfold a b
    omega
  have height : ((d:ℤ)+2)*a≤(d:ℤ)*b+a := by
    have fit := p.toScale.right_back 0 (d+2) (by unfold Stairs.height; rw [zero_mul,zero_add,mul_comm])
    rw [zero_mul,zero_add,board] at fit
    exact_mod_cast fit
  have w : (d:ℤ)*s*a+((t:ℤ)+c)*b≤(width d g:ℤ) := by exact_mod_cast p.fits
  have ha : (0:ℤ)<short d g := by exact_mod_cast Scale.ha _ _
  have hb : (0:ℤ)<long d g := by exact_mod_cast Scale.hb _ _
  have v : (1:ℤ)≤s := by exact_mod_cast p.v
  have h : (1:ℤ)≤t := by exact_mod_cast p.h
  have f : (1:ℤ)≤c := by exact_mod_cast p.f
  have ds : (1:ℤ)≤(d:ℤ)*s := by exact_mod_cast (show 1≤d*s from Nat.mul_pos hd p.v)
  have hi : (1:ℤ)≤d := by exact_mod_cast hd
  have sa : (0:ℤ)≤(s:ℤ)*a := by positivity
  have dsA : (0:ℤ)≤(d:ℤ)*s*a := by positivity
  have dsB : (0:ℤ)≤((d:ℤ)-1)*b := mul_nonneg (by omega) (by positivity)
  have tB : (0:ℤ)≤(t:ℤ)*b := by positivity
  have cB : (0:ℤ)≤(c:ℤ)*b := by positivity
  have step := mul_le_mul_of_nonneg_right (show (1:ℤ)≤d by omega)
    (show (0:ℤ)≤(s:ℤ)*a by positivity)
  unfold a b at *
  fin_cases i <;>
    simp [Run.check,Run.bounds,Run.right,Run.width,Run.high,Run.top,Run.bottom,Run.last,
      Form.eval,grids,AxisChange.size,board,hd] <;>
    repeat' apply And.intro
  all_goals first | omega | linarith

theorem number (d g s t c : ℕ) :
    (∑ i, (grids d g s t c i).times)=3*d+2 := by
  simp [Fin.sum_univ_succ,grids]
  omega

theorem Plan.bounded (p : Plan d g s t c) (i : Fin 4) :
    Run.Bounded (width d g) (board d g) (grids d g s t c i) := by
  apply Run.size_bound (Scale.ha _ _) (Scale.hb _ _) (p.good i)
  have ne : d≠1 := by have := p.large; omega
  have pos := p.toScale.hd.ne'
  fin_cases i <;> simp [Run.Canonical,grids,ne,pos]

#print axioms plan
#print axioms Plan.good
#print axioms Plan.bounded
end PalletLoading.Support.Sampling.Profile.Runs.Series
