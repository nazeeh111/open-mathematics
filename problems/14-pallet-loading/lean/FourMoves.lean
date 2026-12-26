import Blocks

/-! The exact four-move family on the original packing predicate.
Here a=4g+3, s=3g+2, t=4g-1 and b=da+1. We use parameters
p=g-2 and z=d-3 so the chart distances have nonnegative coefficients.
The 24 boxes include three staircases of lengths q, t and t-q. -/
namespace PalletLoading.FourMoves
open Lines Grids Samples Blocks

private def slots : List Window :=
  [⟨0,0,1,6⟩,
   ⟨1,0,5,1⟩,
   ⟨5,0,12,2⟩,
   ⟨12,0,15,3⟩,
   ⟨1,1,4,5⟩,
   ⟨4,2,8,5⟩,
   ⟨8,2,12,3⟩,
   ⟨8,3,14,4⟩,
   ⟨14,3,15,10⟩,
   ⟨1,5,9,6⟩,
   ⟨9,4,11,8⟩,
   ⟨11,4,14,9⟩,
   ⟨0,6,2,13⟩,
   ⟨2,6,9,7⟩,
   ⟨2,7,3,13⟩,
   ⟨3,7,9,8⟩,
   ⟨3,8,6,12⟩,
   ⟨6,8,10,11⟩,
   ⟨10,9,14,10⟩,
   ⟨10,10,13,11⟩,
   ⟨13,10,15,13⟩,
   ⟨3,12,7,13⟩,
   ⟨7,11,13,13⟩,
   ⟨0,13,15,14⟩]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
private theorem check_slots : Ordered 15 14 slots := by
  unfold Ordered
  decide

private def across (p z : ℕ) : List ℕ :=
  [34 + 12*p + 11*z + 4*p*z,
   87 + 32*p + 33*z + 12*p*z,
   34 + 12*p + 11*z + 4*p*z,
   83 + 130*p + 36*p^2 + 22*z + 41*p*z + 12*p^2*z,
   5 + p + 11*z + 4*p*z,
   116 + 43*p + 33*z + 12*p*z,
   5 + p,
   17 + 40*p + 12*p^2 + 11*z + 15*p*z + 4*p^2*z,
   5 + p,
   17 + 7*p,
   5 + p,
   73 + 93*p + 24*p^2 + 33*z + 34*p*z + 8*p^2*z,
   121 + 44*p + 33*z + 12*p*z,
   10 + 37*p + 12*p^2 + 11*p*z + 4*p^2*z,
   34 + 12*p + 11*z + 4*p*z]

private def up (p z : ℕ) : List ℕ :=
  [340 + 256*p + 48*p^2 + 110*z + 84*p*z + 16*p^2*z,
   1,
   101 + 104*p + 24*p^2 + 33*z + 34*p*z + 8*p^2*z,
   238 + 152*p + 24*p^2 + 77*z + 50*p*z + 8*p^2*z,
   1,
   34 + 12*p + 11*z + 4*p*z,
   271 + 232*p + 48*p^2 + 88*z + 76*p*z + 16*p^2*z,
   34 + 12*p + 11*z + 4*p*z,
   1,
   136 + 116*p + 24*p^2 + 44*z + 38*p*z + 8*p^2*z,
   203 + 140*p + 24*p^2 + 66*z + 46*p*z + 8*p^2*z,
   1,
   340 + 256*p + 48*p^2 + 110*z + 84*p*z + 16*p^2*z,
   33 + 12*p + 11*z + 4*p*z]

def short (p : ℕ) := 4*(p+2)+3
def long (p z : ℕ) := (z+3)*short p+1
def sRes (p : ℕ) := 3*(p+2)+2
def tRes (p : ℕ) := 4*p+7
def width (p z : ℕ) := (short p+sRes p)*long p z
def height (p z : ℕ) := (4*short p+tRes p)*long p z
def top (p z : ℕ) := (short p+sRes p)*(4*short p+tRes p)*long p z/short p

def layout (p j : ℕ) : List (Part (short p) (long p j)) :=
  let a := short p
  let g := p+2
  let s := sRes p
  let d := j+3
  let b := long p j
  let M := 3*g
  let t := tRes p
  let q := 2*p+2
  let tq := 2*g+1
  let tq2 := tq+2
  let n := d*M+1
  let start := n+j
  let z := d*(g+2)+j+1
  let tail := d*(g+2)+3
  let K := 4*j+11
  let v := d*(p+1)+1
  let r := 4*g+2
  let Y := r*b
  let rt := 6*g+4
  let thr := 12*g+5
  let dbl := (8*g+5)*d+2
  let cap := r*d+1
  [flat a b 0 0 (1) (dbl),
   upright a b (b) 0 (start) (r),
   flat a b (b+start*a) 0 (M+1) (cap),
   upright a b (s*b+start*a) 0 (tail) (a+q),
   flat a b (b) (Y) (M) (cap),
   upright a b ((M+1)*b) (Y+1) (z) (r),
   rise (a:=a) (d:=d) (b:=b) rfl ((M+1)*b+z*a) (Y+1) (q),
   upright a b ((M+1)*b+z*a) (Y+(q+1)*b) (n+2) (tq2),
   flat a b (a*b+(M+1)*b) (Y+(q+1)*b) (1) (dbl),
   upright a b (b) (2*Y+1) (n+z) (1),
   upright a b (b+(n+z)*a) (2*Y) (2) (r),
   flat a b (b+a*b) (2*Y) (M) (cap),
   upright a b 0 (2*Y+b+1) (K) (thr),
   rise (a:=a) (d:=d) (b:=b) rfl (K*a) (2*Y+b+1) (t),
   flat a b (K*a) (2*Y+(t+2)*b) (1) (dbl),
   upright a b (K*a+b) (2*Y+(t+2)*b) (t*d) (1),
   flat a b (K*a+b) (3*Y) (M) (cap),
   upright a b (K*a+(M+1)*b) (3*Y) (v) (r),
   upright a b ((K+v)*a+(M+1)*b) (3*Y+1) (n) (q+2),
   rise (a:=a) (d:=d) (b:=b) rfl ((K+v)*a+(M+1)*b) (3*Y+(q+2)*b+1) (tq),
   upright a b ((K+v+tq*d)*a+s*b) (3*Y+(q+2)*b+1) (v) (rt),
   upright a b (K*a+b) (4*Y+1) (n) (r),
   flat a b ((K+n)*a+b) (4*Y) (M+1) (cap),
   flat a b 0 (5*Y+1) (a+s) (d)]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 16000000 in
private theorem fit (p z : ℕ) : Valid (width p z) (height p z) (layout p z) := by
  have wx : width p z=Blocks.axis (across p z) 15 := by
    simp only [width,short,long,sRes,across,Blocks.axis]
    ring
  have hy : height p z=Blocks.axis (up p z) 14 := by
    simp only [height,short,long,tRes,up,Blocks.axis]
    ring
  rw [wx,hy]
  apply by_index _ slots (increasing _) (increasing _) check_slots
  simp only [layout,short,long,sRes,tRes,slots,across,up,Blocks.axis,flat,upright,rise,
    List.map_cons,List.map_nil,List.cons.injEq,frame,locate,Window.mk.injEq,
    and_true,true_and]
  repeat' first | apply And.intro | ring1

set_option maxHeartbeats 1500000 in
private theorem tally (p z : ℕ) :
    (short p+sRes p)*(4*short p+tRes p)*long p z =
      (layout p z |>.map Part.count).sum*short p+1 := by
  simp only [layout,short,long,sRes,tRes,flat,upright,rise,
    List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
  ring

theorem exact_count (p z n : ℕ) :
    RealPacks (width p z) (height p z) (short p) (long p z) n ↔ n≤top p z := by
  let m := (layout p z |>.map Part.count).sum
  have aa : 1<short p := by unfold short; omega
  have ap : 0<short p := by omega
  have bp : 0<long p z := by unfold long; omega
  have rem : top p z=m := by
    unfold top
    rw [tally]
    change (m*short p+1)/short p=m
    rw [Nat.add_comm,Nat.mul_comm m,Nat.add_mul_div_left _ _ ap,
        Nat.div_eq_of_lt aa,zero_add]
  rw [rem]
  apply criterion _ (fit p z) ap bp
  calc
    _ = ((short p+sRes p)*(4*short p+tRes p)*long p z)*long p z := by
        unfold width height
        ring
    _ = (m*short p+1)*long p z := by simpa only [m] using congrArg (· * long p z) (tally p z)
    _ < (m*short p+short p)*long p z :=
        Nat.mul_lt_mul_of_pos_right ((show m*short p+1<m*short p+short p by omega)) bp
    _ = (m+1)*(short p*long p z) := by ring

theorem original {p z A B U V g n : ℕ} (hg : 0<g) (hu : g ∣ U) (hv : g ∣ V)
    (wa : A/g=width p z) (hb : B/g=height p z) (u : U/g=short p) (v : V/g=long p z) :
    RealPacks A B U V n ↔ n≤top p z := by
  rw [normalize_factor hg hu hv,wa,hb,u,v]
  exact exact_count p z n

theorem example5661 (n : ℕ) : RealPacks 1196 3266 15 46 n ↔ n≤5661 := by
  exact exact_count 1 0 n

#print axioms fit
#print axioms exact_count
#print axioms original
#print axioms example5661
end PalletLoading.FourMoves
