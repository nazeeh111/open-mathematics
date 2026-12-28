import ColumnFront
import Mathlib.Tactic.Linarith

/-! A row of horizontal tiles moves through a sequence of disjoint
vertical bands. The unfilled interval at a change may have any height. -/
namespace PalletLoading.Staggered.Backward
variable {W H a b c x X y z h U w T F : ℕ}
variable {f g : ℕ → ℕ}

theorem gap (p : Front W a b f c) (r : Raise W f g x z y h) :
    Front W a b g (c+(z-x)*h) := by
  obtain ⟨L,s,m,eq⟩ := p
  refine ⟨L,s,?_,?_⟩
  · intro j hj
    obtain ⟨u,v,t⟩ := m _ hj
    exact ⟨u,v,fun i l e => le_trans (t _ l e) (r.mono i (by omega))⟩
  · rw [← Nat.add_assoc,eq,r.mass]

def wall (T x F y j : ℕ) :=
  if j<x then T else if j<x+F then y else 0

def middle (T x q r u v j : ℕ) :=
  if j<x then T else if j<q then u else if j<r then v else 0

theorem up (p : Front W a b (wall T x F y) c)
    (room : x+F≤W) (fw : b ∣ F) (hh : a ∣ h) :
    Front W a b (wall T x F (y+h)) c := by
  refine p.grid (x:=x) (z:=x+F) (y:=y) (h:=h) ?_ (Or.inr ⟨by simpa using fw,hh⟩)
  refine ⟨by omega,room,?_,?_⟩
  · intro i _ l r
    simp [wall,not_lt.mpr l,r]
  · intro i _ out
    unfold wall
    split_ifs <;> omega

theorem step (p : Front W a b (wall T x F y) c) (le : x+F≤X)
    (room : X+F≤W) (top : y+U+w≤T) (dx : a ∣ X-x) (fw : b ∣ F)
    (hh : a ∣ U+w) (base : b ∣ y+U) (endpt : b ∣ T-(y+U+w)) :
    Front W a b (wall T X F (y+U)) (c+(X-(x+F))*w) := by
  have high := up p (by omega) fw hh
  rw [←Nat.add_assoc y U w] at high
  let A := middle T x (x+F) (X+F) (y+U+w) (y+U)
  let B := middle T x X (X+F) (y+U+w) (y+U)
  have one : Raise W (wall T x F (y+U+w)) A (x+F) (X+F) 0 (y+U) := by
    refine ⟨by omega,room,?_,?_⟩
    · intro i _ l r
      simp [wall,A,middle,not_lt.mpr l,r,show ¬i<x by omega]
    · intro i _ out
      unfold A wall middle
      split_ifs <;> omega
  have mid : Raise W A B (x+F) X (y+U) w := by
    refine ⟨le,by omega,?_,?_⟩
    · intro i _ l r
      simp [A,B,middle,not_lt.mpr l,r,show i<X+F by omega,show ¬i<x by omega]
    · intro i _ out
      unfold A B middle
      split_ifs <;> omega
  have finish : Raise W B (wall T X F (y+U)) x X (y+U+w) (T-(y+U+w)) := by
    refine ⟨by omega,by omega,?_,?_⟩
    · intro i _ l r
      simp [B,middle,wall,not_lt.mpr l,r,Nat.add_sub_of_le top]
    · intro i _ out
      unfold B middle wall
      split_ifs <;> omega
  have lower := high.grid one (Or.inl ⟨by rwa [Nat.add_sub_add_right],base⟩)
  exact (gap lower mid).grid finish (Or.inl ⟨dx,endpt⟩)

theorem close (p : Front W a b (wall T x F y) c)
    (room : x+F≤W) (yt : y≤T) (th : T≤H) (dx : a ∣ W-(x+F)) (fw : b ∣ F)
    (whole : b ∣ x+F) (toTop : a ∣ T-y) (last : a ∣ H-T) (vertical : b ∣ H) :
    Front W a b (fun _ => H) c := by
  have high := up p room fw toTop
  rw [Nat.add_sub_of_le yt] at high
  let flat := fun i => if i<x+F then H else 0
  have rise : Raise W (wall T x F T) flat 0 (x+F) T (H-T) := by
    refine ⟨by omega,room,?_,?_⟩
    · intro i _ _ r
      simp [flat,wall,r,Nat.add_sub_of_le th]
    · intro i _ out
      unfold flat wall
      split_ifs <;> omega
  have rest : Raise W flat (fun _ => H) (x+F) W 0 H := by
    refine ⟨room,le_rfl,?_,?_⟩
    · intro i _ l _
      simp [flat,not_lt.mpr l]
    · intro i h out
      simp [flat,show i<x+F by omega]
  have first := high.grid rise (Or.inr ⟨by simpa using whole,last⟩)
  exact first.grid rest (Or.inl ⟨dx,vertical⟩)

#print axioms step
#print axioms close
end PalletLoading.Staggered.Backward

/-! Arbitrarily many steps with an integer budget for each of the two walls.
The final strip and both extra period strips are included explicitly. -/
namespace PalletLoading.Staggered.Backward
variable {a b m W H U w F N T l i s K J r e : ℕ}

def atStep (a N l i : ℕ) := i*N/l*a

theorem advance (size : F≤m*a) (lp : 0<l) (enough : l*m≤N) (i : ℕ) :
    atStep a N l i+F≤atStep a N l (i+1) := by
  have le : i*N/l + m ≤ (i+1)*N/l := by
    apply (Nat.le_div_iff_mul_le lp).mpr
    rw [Nat.add_mul,Nat.mul_comm m l,Nat.succ_mul]
    exact Nat.add_le_add (Nat.div_mul_le_self _ _) enough
  unfold atStep
  have z := Nat.mul_le_mul_right a le
  rw [Nat.add_mul] at z
  omega

theorem fit (size : F≤m*a) (lp : 0<l) (enough : l*m≤N)
    (room : N*a+F≤W) (height : T=l*U+(U+w))
    (fw : b ∣ F) (ub : b ∣ U) (dh : a ∣ U+w) (hi : i≤l) :
    ∃ c, Front W a b (wall T (atStep a N l i) F (i*U)) c ∧
      c+i*F*w=atStep a N l i*w := by
  induction i with
  | zero =>
    have z : atStep a N l 0=0 := by simp [atStep]
    refine ⟨0,empty.change ?_,by simp [z]⟩
    intro j _
    simp [z,wall]
  | succ i ih =>
    obtain ⟨c,p,u⟩ := ih (by omega)
    have v := advance size lp enough i
    have dx : a ∣ atStep a N l (i+1)-atStep a N l i :=
      Nat.dvd_sub (dvd_mul_left _ _) (dvd_mul_left _ _)
    have bound : atStep a N l (i+1)≤N*a := by
      apply Nat.mul_le_mul_right a
      apply (Nat.div_le_div_right (Nat.mul_le_mul_right N hi)).trans
      rw [Nat.mul_div_cancel_left N lp]
    have endpt : b ∣ T-(i*U+U+w) := by
      rw [height,← Nat.add_assoc (l*U) U w,Nat.add_sub_add_right]
      exact Nat.dvd_sub
        (dvd_add (dvd_mul_of_dvd_right ub _) ub) (dvd_add (dvd_mul_of_dvd_right ub _) ub)
    have top : i*U+U+w≤T := by
      have := Nat.mul_le_mul_right U (show i≤l by omega)
      omega
    have g := step p v (by omega : atStep a N l (i+1)+F≤W) top dx fw dh
      (dvd_add (dvd_mul_of_dvd_right ub _) ub) endpt
    rw [Nat.succ_mul i U]
    refine ⟨_,g,?_⟩
    have add := congrArg (fun z => z*w) (Nat.sub_add_cancel v)
    dsimp only at add
    rw [Nat.add_mul (atStep a N l (i+1)-(atStep a N l i+F)),Nat.add_mul (atStep a N l i) F] at add
    rw [Nat.succ_mul i F,Nat.add_mul (i*F) F]
    omega

theorem whole (size : F≤m*a) (lp : 0<l) (enough : l*m≤N)
    (room : N*a+F≤W) (th : l*U+(U+w)≤H)
    (fw : b ∣ F) (ub : b ∣ U) (dh : a ∣ U+w) (nb : b ∣ N)
    (right : a ∣ W-(N*a+F)) (upper : a ∣ H-(l*U+(U+w))) (bh : b ∣ H) :
    ∃ c, Front W a b (fun _ => H) c ∧ c+l*F*w=N*a*w := by
  obtain ⟨c,f,ar⟩ := fit size lp enough room rfl fw ub dh (le_refl _)
  rw [atStep,Nat.mul_div_cancel_left N lp] at f ar
  have aligned : b ∣ N*a+F := dvd_add (dvd_mul_of_dvd_left nb a) fw
  exact ⟨c,close f room (Nat.le_add_right _ _) th right fw aligned
    (by rw [Nat.add_sub_cancel_left];exact dh) upper bh,ar⟩

theorem full (ap : 0<a) (bp : 0<b) (lp : 0<l)
    (size : s*b≤m*a) (enough : l*m≤r*b) (wide : r≤J)
    (height : l*U+(U+w)≤H) (ub : b ∣ U) (dh : a ∣ U+w)
    (upper : a ∣ H-(l*U+(U+w))) (bh : b ∣ H)
    (loss : r*a*w=l*s*w+e) (ea : e<a) (n : ℕ) :
    RealPacks ((J*a+s)*b) H a b n ↔ n≤((J*a+s)*b)*H/(a*b) := by
  have room : r*b*a+s*b≤(J*a+s)*b := by
    rw [Nat.mul_right_comm r,Nat.add_mul]
    exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ wide)) _
  have right : a ∣ (J*a+s)*b-(r*b*a+s*b) := by
    rw [Nat.add_mul,Nat.add_sub_add_right]
    exact Nat.dvd_sub (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) (dvd_mul_left _ _)
  obtain ⟨c,f,ar⟩ := whole size lp enough room height (dvd_mul_left _ _) ub dh
    (dvd_mul_left _ _) right upper bh
  have eq : c=e*b := by
    have same := congrArg (fun z => z*b) loss
    dsimp only at same
    rw [Nat.add_mul] at same
    rw [show r*b*a*w=r*a*w*b by ring,show l*(s*b)*w=l*s*w*b by ring,
      same,add_comm (l*s*w*b)] at ar
    exact Nat.add_right_cancel ar
  rw [eq] at f
  exact f.tight ap bp (Nat.mul_lt_mul_of_pos_right ea bp)

#print axioms fit
#print axioms whole
#print axioms full
end PalletLoading.Staggered.Backward

/-! Arithmetic verification of the complementary product. A valid
certificate can use any common divisor giving the displayed parameters.
The canonical choice need not be optimal over the offsets. -/
namespace PalletLoading.Staggered.Backward
variable {a b s l r w t K J e q : ℕ}

theorem stride (ap : 0<a) (wp : 0<w)
    (eq : r*a*w=l*s*w+e) (cost : l*w*(a-s*b%a)≤e*b) :
    ∃ m, s*b≤m*a ∧ l*m≤r*b := by
  let m := s*b/a+1
  have defn : m*a=s*b+(a-s*b%a) := by
    have ar := Nat.div_add_mod (s*b) a
    have := Nat.mod_lt (s*b) ap
    unfold m
    rw [Nat.succ_mul,Nat.mul_comm (s*b/a)]
    omega
  refine ⟨m,by rw [defn];omega,?_⟩
  apply le_of_mul_le_mul_right _ (Nat.mul_pos ap wp)
  calc
    l*m*(a*w) = l*w*(m*a) := by ring
    _ = l*s*w*b+l*w*(a-s*b%a) := by rw [defn];ring
    _ ≤ l*s*w*b+e*b := Nat.add_le_add_left cost _
    _ = r*b*(a*w) := by rw [←Nat.add_mul,←eq];ring

theorem criterion (ap : 0<a) (ab : a<b) (wp : 0<w) (wa : w<a)
    (lp : 0<l) (qp : 0<q) (qa : q<a)
    (modq : q*b%a=w) (modt : a ∣ l*w+t*b)
    (eq : r*a*w=l*s*w+e) (ea : e<a)
    (cost : l*w*(a-s*b%a)≤e*b)
    (width : r≤J) (height : a+l*(a-q)≤K*a+t) (n : ℕ) :
    RealPacks ((J*a+s)*b) ((K*a+t)*b) a b n ↔
      n≤((J*a+s)*b)*((K*a+t)*b)/(a*b) := by
  obtain ⟨m,size,enough⟩ := stride ap wp eq cost
  have bp := ap.trans ab
  let U := (a-q)*b
  have tot : U+q*b=a*b := by
    unfold U
    rw [← Nat.add_mul,Nat.sub_add_cancel qa.le]
  have large : w≤q*b := (wa.trans ab).le.trans (Nat.le_mul_of_pos_left _ qp)
  have frac : q*b=a*(q*b/a)+w := by rw [←modq];exact (Nat.div_add_mod _ _).symm
  have da : a ∣ U+w := by
    have dv := Nat.dvd_sub (dvd_mul_right a b) (dvd_mul_right a (q*b/a))
    rwa [show a*b-a*(q*b/a)=U+w by omega] at dv
  have right : l*U+(U+w)≤(K*a+t)*b := by
    have le := Nat.mul_le_mul_right b height
    rw [Nat.add_mul,Nat.mul_assoc] at le
    unfold U at *
    omega
  have div : a ∣ (K*a+t)*b-(l*U+(U+w)) := by
    have one : a ∣ (K*a+t)*b+l*(q*b) := by
      rw [show (K*a+t)*b+l*(q*b)=(K*b+l*(q*b/a))*a+(l*w+t*b) by
        conv_lhs => rw [frac]
        ring]
      exact dvd_add (dvd_mul_left _ _) modt
    have two : a ∣ l*(a*b)+(U+w) :=
      dvd_add (dvd_mul_of_dvd_right (dvd_mul_right _ _) _) da
    have sub := Nat.dvd_sub one two
    rw [show (K*a+t)*b+l*(q*b)-(l*(a*b)+(U+w))=(K*a+t)*b-(l*U+(U+w)) by
      have e1 := congrArg (fun z => l*z) tot
      dsimp only at e1
      rw [Nat.mul_add] at e1
      omega] at sub
    exact sub
  exact full ap bp lp size enough width right (dvd_mul_left _ _) da div (dvd_mul_left _ _) eq ea n

theorem example2598 (n : ℕ) : RealPacks 992 1760 21 32 n ↔ n≤2598 :=
  criterion (s:=10) (t:=13) (J:=1) (K:=2) (a:=21) (b:=32) (l:=2)
    (e:=2) (w:=2) (q:=4) (r:=1)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) rfl (by decide) rfl (by decide) (by decide) (by decide) (by decide) n

#print axioms criterion
#print axioms example2598
end PalletLoading.Staggered.Backward
