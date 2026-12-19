import FrameRegions

/-! A twelve-grid layout with three units of waste beyond one tile.
All arithmetic in the coordinates is integral. -/
namespace PalletLoading.Phases
open Lines Regions Grids
variable {a b R : ℕ}

def boxes (R a b : ℕ) : List (Box × ℕ) :=
  [(⟨0,0,R+b,R+b+1⟩,0),
   (⟨R+b+1,R,R-b,R+b+1⟩,0),
   (⟨2*R+4,2*R+b,R,a⟩,0),
   (⟨2*R+4,2*R+b+a,R+b,R+b+1-a⟩,0),
   (⟨3*R+3,R,2*b,a⟩,0),
   (⟨3*R+b+3,R+a,b,R+b+1-a⟩,0),
   (⟨0,R+b+1,R+b+1,R⟩,0),
   (⟨R+b,0,2*R+b+3,R⟩,0),
   (⟨0,2*R+b+1,2*R+4,R+b⟩,0),
   (⟨2*R+1,R,R+2,R+b⟩,0),
   (⟨3*R+4,R+a,b-1,R+b⟩,0),
   (⟨3*R+b+4,2*R+b+1,b-1,R+b⟩,0)]

private theorem fit12 (h : 5≤a) (ab : a<b) (br : b≤R) :
    ∀ z ∈ boxes R a b, Within (3*R+2*b+3) (3*R+2*b+1) z.1 := by
  simp only [boxes,List.forall_mem_cons,List.not_mem_nil,Within]
  repeat' first | apply And.intro | exact List.Pairwise.nil | exact fun _ hf => False.elim hf | omega

set_option maxHeartbeats 1200000 in
private theorem apart12 (h : 5≤a) (ab : a<b) (br : b≤R) :
    (boxes R a b).Pairwise (fun z y => Apart z.1 y.1) := by
  simp only [boxes,List.pairwise_cons,List.forall_mem_cons,List.not_mem_nil,
    Apart]
  repeat' first | apply And.intro | exact List.Pairwise.nil | exact fun _ hf => False.elim hf | omega

private theorem build12 (h : 5≤a) (ab : a<b)
    (bR : b∣R) (ar : a∣R+2) (c : a∣b-1) :
    ∀ z ∈ boxes R a b, Build z.1.w z.1.h a b z.2 := by
  have bp : b∣R+b := dvd_add bR (dvd_refl _)
  have au : a∣R+b+1 := by
    rw [show R+b+1=R+2+(b-1) by omega]
    exact dvd_add ar c
  have aa : a∣R+b+1-a := Nat.dvd_sub au (dvd_refl a)
  have c1 : a∣2*R+b+3 := by
    rw [show 2*R+b+3=(R+b+1)+(R+2) by omega]
    exact dvd_add au ar
  have c2 : a∣2*R+4 := by
    rw [show 2*R+4=(R+2)+(R+2) by omega]
    exact dvd_add ar ar
  simp only [boxes,List.forall_mem_cons,List.not_mem_nil]
  exact ⟨Build.grid bp au,Build.grid (Nat.dvd_sub bR (dvd_refl b)) au,
    Build.grid bR (dvd_refl _),Build.grid bp aa,Build.grid (dvd_mul_left b 2) (dvd_refl _),
    Build.grid (dvd_refl _) aa,(Build.grid bR au).turn,(Build.grid bR c1).turn,
    (Build.grid bp c2).turn,(Build.grid bp ar).turn,(Build.grid bp c).turn,
    (Build.grid bp c).turn,fun _ hf => False.elim hf⟩

private theorem area12 (h : 5≤a) (ab : a<b) (br : b≤R) (e : R+2*b=a*b) :
    (3*R+2*b+3)*(3*R+2*b+1)+((boxes R a b).map Prod.snd).sum ≤
    ((boxes R a b).map (fun z => z.1.w*z.1.h)).sum+(a*b+3) := by
  simp only [boxes,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
  have e1 : R-b+b=R := by omega
  have e2 : R+b+1-a+a=R+b+1 := by omega
  have e3 : b-1+1=b := by omega
  linarith only [e,congrArg (fun t => t*(R+b+1)) e1,
    congrArg (fun t => (R+2*b)*t) e2,congrArg (fun t => t*(R+b)) e3]

theorem twelve (ha : 5≤a) (ab : a<b) (c : a∣b-1) :
    Build ((3*a-4)*b+3) ((3*a-4)*b+1) a b (a*b+3) := by
  let R := (a-2)*b
  have bR : b∣R := dvd_mul_left b _
  have br : b≤R := Nat.le_mul_of_pos_left _ (by omega)
  have e : R+2*b=a*b := by
    dsimp [R]
    rw [← add_mul,Nat.sub_add_cancel (by omega)]
  have ar : a∣R+2 := by
    rw [show R+2=a*b-2*(b-1) by omega]
    exact Nat.dvd_sub (dvd_mul_right ..) (dvd_mul_of_dvd_right c 2)
  have size : (3*a-4)*b=3*R+2*b := by
    rw [show 3*a-4=3*(a-2)+2 by omega,add_mul,mul_assoc]
  rw [size]
  exact assemble _ (fit12 ha ab br) (apart12 ha ab br) (build12 ha ab bR ar c)
    (area12 ha ab br e)

#print axioms twelve
end PalletLoading.Phases
