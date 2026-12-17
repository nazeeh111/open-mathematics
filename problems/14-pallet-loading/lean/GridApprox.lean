import GridCertificate

/-! Constant-grid approximation used in the finite-basis argument.
All waste bounds refer to a board whose walls have filling sums. -/
namespace PalletLoading.Grids
open Finset Lines

variable {W H a b k E : ℕ}

/-- A filling sum is a nonnegative combination of the two tile sides. -/
def Fill (a b W : ℕ) := ∃ i j : ℕ, W=i*a+j*b

theorem Fill.plus (f : Fill a b W) (t : ℕ) : Fill a b (W+t*(a*b)) := by
  obtain ⟨i,j,h⟩ := f
  refine ⟨i+t*b,j,?_⟩
  rw [h]
  ring

theorem Fill.strip (f : Fill a b H) (t : ℕ) :
    Cert (t*(a*b)) H a b 2 (t*(a*b)*H) := by
  obtain ⟨i,j,h⟩ := f
  rw [h,mul_add]
  have l : Cert (t*(a*b)) (i*a) a b 1 (t*(a*b)*(i*a)) :=
    one ⟨0,0,_,_⟩ (Or.inr ⟨dvd_mul_of_dvd_right (dvd_mul_left _ _) _,dvd_mul_left _ _⟩)
      (by simp [Within])
  have r : Cert (t*(a*b)) (j*b) a b 1 (t*(a*b)*(j*b)) :=
    one ⟨0,0,_,_⟩ (Or.inl ⟨dvd_mul_of_dvd_right (dvd_mul_right _ _) _,dvd_mul_left _ _⟩)
      (by simp [Within])
  exact l.above r

theorem Cert.extend (f : Fill a b W) (g : Fill a b H)
    (p : Cert W H a b k (W*H-E)) (l m : ℕ) :
    Cert (W+l*(a*b)) (H+m*(a*b)) a b (k+4)
      ((W+l*(a*b))*(H+m*(a*b))-E) := by
  have cl := p.next (g.strip l)
  have cm := ((f.plus l).strip m).turn
  apply (cl.above cm).weaken (by omega)
  rw [mul_add,add_mul W, Nat.mul_comm (m*(a*b))]
  omega

theorem reduce (ha : 0<a) (hb : 0<b) (w : b≤W) (f : Fill a b W) :
    ∃ U t : ℕ, b≤U ∧ U≤2*(a*b) ∧ Fill a b U ∧ W=U+t*(a*b) := by
  obtain ⟨i,j,h⟩ := f
  let u := i%b*a+j%a*b
  let t := i/b+j/a
  have eq : W=u+t*(a*b) := by
    have hi := congrArg (fun x => x*a) (Nat.mod_add_div i b)
    have hj := congrArg (fun x => x*b) (Nat.mod_add_div j a)
    dsimp only at hi hj
    dsimp [u,t]
    rw [h]
    nlinarith only [hi,hj]
  have h₁ := Nat.mul_le_mul_right a (Nat.mod_lt i hb).le
  have h₂ := Nat.mul_le_mul_right b (Nat.mod_lt j ha).le
  rw [mul_comm b a] at h₁
  have small : u≤2*(a*b) := by dsimp only [u]; omega
  have fill : Fill a b u := ⟨_,_,rfl⟩
  by_cases h₃ : b≤u
  · exact ⟨u,t,h₃,small,fill,eq⟩
  have hp : b ≤ a*b := Nat.le_mul_of_pos_left _ ha
  have ht : 0<t := by
    by_contra! e
    rw [Nat.eq_zero_of_le_zero e,zero_mul] at eq
    omega
  refine ⟨u+1*(a*b),t-1,by simp only [one_mul]; omega,by simp only [one_mul]; omega,
    fill.plus 1,?_⟩
  rw [add_assoc,← add_mul,show 1+(t-1)=t by omega,eq]

private theorem four (p q r s : Box)
    (d : Aligned a b p ∧ Aligned a b q ∧ Aligned a b r ∧ Aligned a b s)
    (f : Within W H p ∧ Within W H q ∧ Within W H r ∧ Within W H s)
    (sep : Apart p q ∧ Apart p r ∧ Apart p s ∧ Apart q r ∧ Apart q s ∧ Apart r s) :
    Cert W H a b 4 (p.w*p.h+(q.w*q.h+(r.w*r.h+s.w*s.h))) := by
  let z : Unit ⊕ Unit ⊕ Unit ⊕ Unit → Box :=
    Sum.elim (fun _ => p) (Sum.elim (fun _ => q) (Sum.elim (fun _ => r) (fun _ => s)))
  refine ⟨_,inferInstance,z,by simp,?_,?_,?_,?_⟩
  · rintro (⟨⟩|⟨⟩|⟨⟩|⟨⟩)
    · exact d.1
    · exact d.2.1
    · exact d.2.2.1
    · exact d.2.2.2
  · rintro (⟨⟩|⟨⟩|⟨⟩|⟨⟩)
    · exact f.1
    · exact f.2.1
    · exact f.2.2.1
    · exact f.2.2.2
  · have rev {x y : Box} (h : Apart x y) : Apart y x := by
      unfold Apart at h ⊢
      omega
    rcases sep with ⟨pq,pr,ps,qr,qs,rs⟩
    rintro (⟨⟩|⟨⟩|⟨⟩|⟨⟩) (⟨⟩|⟨⟩|⟨⟩|⟨⟩) ne
    all_goals
      first
      | exact (ne rfl).elim
      | exact pq
      | exact pr
      | exact ps
      | exact qr
      | exact qs
      | exact rs
      | exact rev pq
      | exact rev pr
      | exact rev ps
      | exact rev qr
      | exact rev qs
      | exact rev rs
  · simp [z,Fintype.sum_sum_type]

private theorem cut (t p : ℕ) (ha : 0<a) (hp : t≤2*p) (x : ℕ) :
    t*x ≤ t*(x/a*a)+2*p*a := by
  have e : x≤x/a*a+a := by
    have he := Nat.div_add_mod x a
    have := Nat.mod_lt x ha
    rw [Nat.mul_comm (x/a)]
    omega
  refine (Nat.mul_le_mul_left t e).trans ?_
  rw [mul_add]
  exact Nat.add_le_add_left (Nat.mul_le_mul_right a hp) _

private theorem smallHigh (ha : 0<a) (hw : W≤2*(a*b)) (hh : H≤2*(a*b)) :
    Cert W H a b 4 (W*H-(W%b*(H%b)+8*a^2*b)) := by
  have e : H=H/b*b+H%b := ((by rw [Nat.mul_comm (H/b),Nat.div_add_mod] : H/b*b+H%b=H)).symm
  have x := Nat.div_mul_le_self W a
  have y := Nat.div_mul_le_self (H%b) a
  have z := Nat.div_mul_le_self W b
  have p : Cert W (H/b*b) a b 1 ((W/a*a)*(H/b*b)) :=
    one ⟨0,0,_,_⟩ (Or.inl ⟨dvd_mul_left _ _,dvd_mul_left _ _⟩) (by simp [Within,x])
  have q : Cert W (H%b) a b 1 ((W/b*b)*(H%b/a*a)) :=
    one ⟨0,0,_,_⟩ (Or.inr ⟨dvd_mul_left _ _,dvd_mul_left _ _⟩) (by simp [Within,y,z])
  have g := p.above q
  rw [← e] at g
  apply g.weaken (by decide)
  apply Nat.sub_le_iff_le_add.mpr
  have e₁ := cut (H/b*b) (a*b) ha ((Nat.div_mul_le_self H b).trans hh) W
  have e₂ := cut (W/b*b) (a*b) ha (z.trans hw) (H%b)
  have split : W*H = (H/b*b)*W+(W/b*b)*(H%b)+W%b*(H%b) := by
    calc
      _ = W*(H/b*b+H%b) := congrArg (W*·) e
      _ = (H/b*b)*W+((W/b*b+W%b)*(H%b)) := by rw [(by rw [Nat.mul_comm (W/b),Nat.div_add_mod] : W/b*b+W%b=W)]; ring
      _ = _ := by ring
  nlinarith only [split,e₁,e₂,Nat.zero_le (a^2*b)]

private theorem smallLow (ha : 0<a) (hb : 0<b)
    (bw : b≤W) (bh : b≤H) (hw : W≤2*(a*b)) (hh : H≤2*(a*b)) :
    Cert W H a b 4 (W*H-((b-W%b)*(b-H%b)+8*a^2*b)) := by
  let r := W%b
  let t := H%b
  have wr : W=W/b*b+r := ((by rw [Nat.mul_comm (W/b),Nat.div_add_mod] : W/b*b+W%b=W)).symm
  have ht : H=H/b*b+t := ((by rw [Nat.mul_comm (H/b),Nat.div_add_mod] : H/b*b+H%b=H)).symm
  have rb : r < b := Nat.mod_lt _ hb
  have tb : t < b := Nat.mod_lt _ hb
  have x₁ := Nat.div_mul_le_self t a
  have x₂ := Nat.div_mul_le_self (W-b) a
  have x₃ := Nat.div_mul_le_self (H-b) a
  have x₄ := Nat.div_mul_le_self r a
  have pack : Cert W H a b 4
      (b*(t/a*a)+((W-b)/a*a*b+(W/b*b*((H-b)/a*a)+r/a*a*(H/b*b)))) :=
    four ⟨0,0,b,t/a*a⟩ ⟨b,0,(W-b)/a*a,b⟩
      ⟨r,b,W/b*b,(H-b)/a*a⟩ ⟨0,t,r/a*a,H/b*b⟩
      ⟨Or.inr ⟨dvd_refl _,dvd_mul_left _ _⟩, Or.inl ⟨dvd_mul_left _ _,dvd_refl _⟩,
       Or.inr ⟨dvd_mul_left _ _,dvd_mul_left _ _⟩, Or.inl ⟨dvd_mul_left _ _,dvd_mul_left _ _⟩⟩
      (by simp only [Within]; omega) (by simp only [Apart]; omega)
  apply pack.weaken le_rfl
  apply Nat.sub_le_iff_le_add.mpr
  have split : W*H = b*t+(W-b)*b+(W/b*b)*(H-b)+r*(H/b*b)+(b-r)*(b-t) := by
    have u : (W-b)*b+b*b=W*b := by rw [← Nat.add_mul,Nat.sub_add_cancel bw]
    have z : (W/b*b)*(H-b)+(W/b*b)*b=(W/b*b)*H := by
      rw [← Nat.mul_add,Nat.sub_add_cancel bh]
    have y : (b-r)*(b-t)+r*(b-t)=b*(b-t) := by rw [← Nat.add_mul,Nat.sub_add_cancel rb.le]
    have v : b*(b-t)+b*t=b*b := by rw [← Nat.mul_add,Nat.sub_add_cancel tb.le]
    have k : r*(b-t)+r*t=r*b := by rw [← Nat.mul_add,Nat.sub_add_cancel tb.le]
    have ww := congrArg (·*b) wr
    have wh := congrArg (·*H) wr
    have th := congrArg (r*·) ht
    dsimp only at ww wh th
    nlinarith only [u,z,y,v,k,ww,wh,th]
  have e₁ := cut b (a*b) ha (bw.trans hw) t
  have e₂ := cut b (a*b) ha (bw.trans hw) (W-b)
  have e₃ := cut (W/b*b) (a*b) ha ((Nat.div_mul_le_self W b).trans hw) (H-b)
  have e₄ := cut (H/b*b) (a*b) ha ((Nat.div_mul_le_self H b).trans hh) r
  change W*H ≤ _ + ((b-r)*(b-t)+8*a^2*b)
  nlinarith only [split,e₁,e₂,e₃,e₄]

theorem approximate (ha : 0<a) (hb : 0<b) (bw : b≤W) (bh : b≤H)
    (fw : Fill a b W) (fh : Fill a b H) :
    Cert W H a b 8 (W*H-(bar W H b+8*a^2*b)) := by
  obtain ⟨U,l,bu,up,fu,wu⟩ := reduce ha hb bw fw
  obtain ⟨V,m,bv,vp,fv,hv⟩ := reduce ha hb bh fh
  have small : Cert U V a b 4 (U*V-(bar U V b+8*a^2*b)) := by
    unfold bar
    rcases le_total (U%b*(V%b)) ((b-U%b)*(b-V%b)) with h|h
    · rw [min_eq_left h]
      exact smallHigh ha up vp
    · rw [min_eq_right h]
      exact smallLow ha hb bu bv up vp
  have eq : bar W H b = bar U V b := by
    unfold bar
    rw [wu,hv,← mul_assoc l a,← mul_assoc m a,Nat.add_mul_mod_self_right,
      Nat.add_mul_mod_self_right]
  rw [eq,wu,hv]
  exact Cert.extend fu fv small l m

#print axioms approximate
end PalletLoading.Grids
