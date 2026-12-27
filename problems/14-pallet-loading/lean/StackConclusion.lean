import StackSmall
import StackedGrids
import BarBound

/-! The two tests on the original input. The construction gives every
count up to the area bound if both tests pass, and every count one below
the bound unconditionally, on the stated range of wall residues. -/
namespace PalletLoading.Staggered.Stacks
open Grids Blocks

variable {a b h d x t n K m E J W H c : ℕ}

theorem no_period (r : Request a b h d x t K 0 E) (J : ℕ) :
    Front ((K*a+t)*b) a b (fun _ => ((J+1)*a+h*x)*b) (E*b) := by
  have hp := r.hp
  have cap := (Nat.le_mul_of_pos_right h r.pos).trans r.room.le
  have ok : Table a b h d x t 1 K 0 (fun _ => 0) (fun _ j => (t:ℤ)*j) (fun _ _ => 0) := by
    refine ⟨r.side,r.ap,r.ap.trans r.ab,by omega,r.pos,by decide,by simpa only [mul_one] using cap,
      fun _ _ => Nat.zero_le _,fun _ _ => le_rfl,by simp [total],
      fun _ _ => by simp,fun _ _ => by simp,?_,?_,by simp,by simp,?_,by simp [clip]⟩
    · intro _ _ j hj
      simp [show j=0 by omega]
    · intro _ _ j hj
      simp [show j=0 by omega]
    · intro _ _ j hj
      simp [show j=0 by omega]
      exact mul_nonneg (by omega) (by omega)
  exact ok.fill r.eqn J

theorem Request.complete (r : Request a b h d x t K m E) (J : ℕ) :
    Front ((K*a+t)*b) a b (fun _ => ((J+1)*a+h*x)*b) (E*b) := by
  rcases Nat.eq_zero_or_pos m with zero|pos
  · subst m
    exact no_period r J
  rcases le_or_gt m E with small|big
  · exact Meet.one r pos small J
  exact many r big J

theorem fill_lower (p : Front W a b (fun _ => H) c)
    (ap : 0<a) (bp : 0<b) (small : c<2*(a*b)) (enough : n+1≤W*H/(a*b)) :
    RealPacks W H a b n := by
  have size := Nat.mul_pos ap bp
  obtain ⟨L,sep,lower,ar⟩ := p
  simp [area] at ar
  have ok : Valid W H L := by
    refine ⟨?_,sep⟩
    intro z hz
    obtain ⟨right,pos,last⟩ := lower _ hz
    exact ⟨right,last _ (le_refl _) (by omega)⟩
  obtain ⟨_,proof⟩ := assemble L ok
  apply Samples.restrict (proof.sound ap bp)
  by_contra! bad
  have s := Nat.mul_le_mul_right (a*b) (show (L.map Part.count).sum+1≤n from bad)
  have v := (Nat.le_div_iff_mul_le size).mp enough
  rw [Nat.succ_mul] at s v
  omega

structure Instance (a b h d x t K m E : ℕ) : Prop where
  ap : 0<a
  ab : a<b
  hp : 2≤h
  side : h*b=d*a+1
  pos : 0<x
  room : h*x<a
  tp : 0<t
  small : t<a
  periods : 0<K
  eqn : x*t=m*a+E
  rem : E<a

namespace Instance
variable (p : Instance a b h d x t K m E)
include p

theorem exact_count (budget : m≤E*K) (bars : x*(t*b%a)≤E*b) (J n : ℕ) :
    RealPacks ((K*a+t)*b) (((J+1)*a+h*x)*b) a b n ↔
    n ≤ ((K*a+t)*b)*(((J+1)*a+h*x)*b)/(a*b) := by
  have bp := p.ap.trans p.ab
  have ep : 0<E := by
    by_contra! bad
    have ok := Nat.mul_pos p.pos p.tp
    rw [p.eqn] at ok
    rw [show E=0 by omega,zero_mul] at budget
    rw [show m=0 by omega,zero_mul] at ok
    omega
  have r : Request a b h d x t K m E :=
    ⟨p.ap,p.ab,p.hp,p.side,p.pos,p.room,p.small,p.periods,ep,p.eqn,budget,bars⟩
  exact (r.complete J).tight p.ap bp (Nat.mul_lt_mul_of_pos_right p.rem bp)

theorem one_down (J n : ℕ)
    (need : n+1≤((K*a+t)*b)*(((J+1)*a+h*x)*b)/(a*b)) :
    RealPacks ((K*a+t)*b) (((J+1)*a+h*x)*b) a b n := by
  have ap := p.ap
  have bp := ap.trans p.ab
  have xa := (Nat.le_mul_of_pos_left x (show 0<h from lt_of_lt_of_le (by decide) p.hp)).trans_lt p.room
  cases m with
  | zero =>
    have eq := p.eqn
    rw [zero_mul,zero_add] at eq
    have bars : x*(t*b%a)≤E*b := by
      rw [←eq,Nat.mul_assoc]
      exact Nat.mul_le_mul_left _ (Nat.mod_le _ _)
    exact (p.exact_count (Nat.zero_le _) bars J n).2 (by omega)
  | succ k =>
    have eq := p.eqn
    rw [Nat.succ_mul] at eq
    have low : k<x := by
      apply lt_of_mul_lt_mul_right _ ap.le
      have z := Nat.mul_lt_mul_of_pos_left p.small p.pos
      omega
    have cap : k≤(E+a)*K := (show k≤E+a by omega).trans (Nat.le_mul_of_pos_right _ p.periods)
    have bars : x*(t*b%a)≤(E+a)*b :=
      Nat.mul_le_mul (by omega) ((Nat.mod_lt _ ap).le.trans p.ab.le)
    have r : Request a b h d x t K k (E+a) :=
      ⟨ap,p.ab,p.hp,p.side,p.pos,p.room,p.small,p.periods,by omega,by omega,cap,bars⟩
    have loss : (E+a)*b<2*(a*b) := by
      rw [← Nat.mul_assoc]
      exact Nat.mul_lt_mul_of_pos_right (by have := p.rem;omega) bp
    exact fill_lower (r.complete J) ap bp loss need

theorem original_tests {A B U V g : ℕ} (gp : 0<g) (gu : g ∣ U) (gv : g ∣ V)
    (width : A/g=(K*a+t)*b) (height : B/g=((J+1)*a+h*x)*b)
    (short : U/g=a) (long : V/g=b) (n : ℕ) :
    (n+1≤A/g*(B/g)/(a*b) → RealPacks A B U V n) ∧
    (m≤E*K → x*(t*b%a)≤E*b → (RealPacks A B U V n ↔ n≤A/g*(B/g)/(a*b))) := by
  rw [normalize_factor gp gu gv,width,height,short,long]
  exact ⟨p.one_down J n,fun u v => p.exact_count u v J n⟩

end Instance
#print axioms Instance.original_tests
end PalletLoading.Staggered.Stacks

/-! The short-side coloring test on the same parameters. Examples
below include requests for the area bound and for one fewer tile. -/
namespace PalletLoading.Staggered.Stacks

variable {a b h d x t K m E J : ℕ}

theorem loss_mod (bp : 0<b) (ea : E<a)
    (side : h*b=d*a+1) (ar : x*t=m*a+E) (K J : ℕ) :
    let W := (K*a+t)*b
    let H := (J*a+h*x)*b
    W*H = W*H/(a*b)*(a*b) + E*b := by
  let c := J*b+x*d
  have be : (J*a+h*x)*b=x+c*a := by
    calc
      _ = J*b*a+x*(h*b) := by ring
      _ = _ := by rw [side];unfold c;ring
  let l := (K*a+t)*c+K*x+m
  have eq : (K*a+t)*b*((J*a+h*x)*b) = E*b+l*(a*b) := by
    rw [be]
    calc
      _ = ((K*a+t)*c+K*x)*(a*b)+(x*t)*b := by ring
      _ = _ := by rw [ar];unfold l;ring
  have rem : (K*a+t)*b*((J*a+h*x)*b)%(a*b)=E*b := by
    rw [eq,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt (Nat.mul_lt_mul_of_pos_right ea bp)]
  dsimp only
  rw [←rem]
  rw [Nat.mul_comm (_ / _)];exact (Nat.div_add_mod _ _).symm

theorem Instance.necessary (p : Instance a b h d x t K m E)
    (small : h*x+t≤a) (J : ℕ)
    (fit : RealPacks ((K*a+t)*b) (((J+1)*a+h*x)*b) a b
      (((K*a+t)*b)*(((J+1)*a+h*x)*b)/(a*b))) :
    x*(t*b%a)≤E*b := by
  have ap := p.ap
  have hp := p.hp
  have xa := (Nat.le_mul_of_pos_left x (show 0<h by omega)).trans_lt p.room
  have test := Lines.bar_lower fit (loss_mod (ap.trans p.ab) p.rem p.side p.eqn _ _)
    (Or.inl rfl) ap
  have hs : ((J+1)*a+h*x)*b=x+((J+1)*b+x*d)*a := by
    calc
      _ = (J+1)*b*a+x*(h*b) := by ring
      _ = _ := by rw [p.side];ring
  have ws : (K*a+t)*b=t*b+(K*b)*a := by ring
  rw [Lines.bar,hs,ws,Nat.add_mul_mod_self_right,Nat.add_mul_mod_self_right,
      Nat.mod_eq_of_lt xa] at test
  obtain ⟨w,wh,_,eq⟩ := balance_residue ap (show 0<h by omega) p.small p.side
  have order : x+t*b%a≤a := by
    apply le_of_mul_le_mul_left _ (show 0<h by omega)
    rw [Nat.mul_add,eq]
    have z := Nat.mul_le_mul_right a (show w+1≤h from wh)
    rw [Nat.succ_mul] at z
    omega
  have cmp : t*b%a*x≤(a-t*b%a)*(a-x) := by
    rw [Nat.mul_comm (t*b%a)]
    exact Nat.mul_le_mul (by omega) (by omega)
  rw [min_eq_left cmp,Nat.mul_comm (t*b%a)] at test
  exact test

theorem with_returns (side : h*b=d*a+1) (ab : a<b) (hp : 2≤h)
    (ep : 0<E) (em : E≤m) (ta : t+h*E<a) (xa : h*(x+E)<a)
    (ar : x*t=m*a+E) (large : x*a≤b) (order : J+1≤K)
    (budget : m≤E*((K-1)*(J+1)+1)) (n : ℕ) :
    RealPacks ((K*a+t)*b) (((J+1)*a+h*x)*b) a b n ↔
    n≤((K*a+t)*b)*(((J+1)*a+h*x)*b)/(a*b) := by
  by_cases hi : 2≤K
  · exact folded side ab.le hp ep em ta xa ar large hi order budget n
  have kp : K=1 := by omega
  have low : E≤h*E := Nat.le_mul_of_pos_left _ (by omega)
  have ap : 0<a := by omega
  have mt : 0<x*t := by omega
  have xp : 0<x := by
    by_contra! bad
    rw [show x=0 by omega,zero_mul] at mt
    omega
  have tp : 0<t := by
    by_contra! bad
    rw [show t=0 by omega,mul_zero] at mt
    omega
  rw [Nat.mul_add] at xa
  have ins : Instance a b h d x t K m E :=
    ⟨ap,ab,hp,side,xp,by omega,tp,by omega,by omega,ar,by omega⟩
  have bars : x*(t*b%a)≤E*b :=
    ((Nat.mul_le_mul_left x (Nat.mod_lt _ ap).le).trans large).trans (Nat.le_mul_of_pos_left b ep)
  simp [kp] at budget
  exact ins.exact_count (by simpa [kp] using budget) bars J n

#print axioms Instance.necessary
#print axioms with_returns
end PalletLoading.Staggered.Stacks
