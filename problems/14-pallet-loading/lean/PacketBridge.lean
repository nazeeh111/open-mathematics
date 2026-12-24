import PacketProfile

/-! The monotone sequence extracted from a packing on the original strip. -/
namespace PalletLoading.PacketBridge
open Finset Lines PacketProfile PacketProjection
variable {n : ℕ} {Z : Fin n → Box}

structure Data (Z : Fin n → Box) where
  W : ℕ
  H : ℕ
  b : ℕ
  d : ℕ
  q : ℕ
  l : ℕ
  g : Good Z W H 11 b
  big : 15 ≤ b
  len : b = 11*d+4
  tall : H = 6*b+7
  wide : W+2 = q*b
  mark : l < b-2
  small : blanks Z W H b l W ≤ 3
  mass : blanks Z W H b l W + ∑ i ∈ range b, extra Z b W l i = 3

namespace Data
variable (s : Data Z) {i x : ℕ}

def p : Params where
  a := 11
  b := s.b
  lam := 4
  k := 1
  mu := blanks Z s.W s.H s.b s.l s.W
  pos := by decide
  long := by have := s.big; omega
  levels := by decide
  small := zero_le _ _ _ _ _ _
  first := by have := s.small; omega
  last := by have := s.small; omega
  room := by have h := s.small; have := s.big; omega

def time (i x : ℕ) : ℤ := blanks Z s.W s.H s.b i x+
  if s.l ≤ i then (s.b:ℤ)+7 else 0
noncomputable def state (i x : ℕ) := s.p.project (deficit Z s.b i x) (s.time i x)
noncomputable def level (x : ℕ) := if x=0 then 0 else s.state ((x-1)%s.b) x
def cost (i x : ℕ) := s.p.charge (s.time i x)

theorem after (x : ℕ) : s.level (x+1)=s.state (x%s.b) (x+1) := by
  simp [level]

theorem zero (i : ℕ) : s.state i 0=0 ∧ s.cost i 0 = if s.l ≤ i then 2 else 0 := by
  obtain ⟨za,h⟩ := at_zero Z s.W s.H s.b i
  obtain ⟨⟨a,b⟩,c,d⟩ := s.p.endpoints (u:=0) le_rfl s.p.small 0
  simp only [zero_mul,zero_add,add_zero,one_mul,
    show s.p.b = (s.b:ℤ) by rfl,show s.p.F=7 by rfl,show s.p.k=1 by rfl] at a b c d
  unfold state cost Params.project time
  rw [za,h]
  split <;> simp [a,b,c,d]

theorem before (x : ℕ) :
    s.state (x%s.b) x = s.level (x+1-s.b) := by
  have hb := s.big
  have tr := recent x s.b (by omega)
  have eq : s.state (x%s.b) x = s.state (x%s.b) (x+1-s.b) := by
    unfold state time deficit blanks
    rw [tr]
  rw [eq]
  by_cases lo : x<s.b
  · rw [show x+1-s.b=0 by omega]
    exact (s.zero _).1
  · have mr : (x-s.b)%s.b = x%s.b := (Nat.mod_eq_sub_mod (by omega)).symm
    rw [show x+1-s.b=x-s.b+1 by omega,after,mr]

theorem nonnegative (hi : i<s.b) : 0 ≤ extra Z s.b s.W s.l i :=
  positive s.g s.big s.tall s.wide s.mark (by have := s.small; omega) hi

theorem terminal (hi : i<s.b) :
    s.state i s.W=3*s.p.mu ∧ s.cost i s.W-s.cost i 0=extra Z s.b s.W s.l i := by
  let v := extra Z s.b s.W s.l i
  have hh : deficit Z s.b i s.W = 3*s.p.mu+
      (if i<s.b-2 then 0 else (2:ℤ))+v := by
    unfold v extra
    rw [simple s.g s.big s.len s.tall le_rfl s.small]
    change _ = 3*blanks Z s.W s.H s.b s.l s.W+_+_
    omega
  have eq : blanks Z s.W s.H s.b i s.W =
      s.p.mu+(if i<s.b-2 then 0 else (s.b:ℤ)-7) + (s.b:ℤ)*v :=
    residue s.g s.big s.tall s.wide s.mark hi
  have base := (s.zero i).2
  have ends (w : ℤ) := s.p.endpoints s.p.small le_rfl w
  unfold state Params.project
  rw [hh,base]
  unfold cost time
  rw [eq]
  have t := s.mark
  by_cases r : i<s.b-2
  · simp only [if_pos r]
    rcases ends v with ⟨⟨ay,ac⟩,by',bc⟩
    by_cases u : s.l ≤ i
    · simp only [if_pos u]
      have fe : s.p.mu+0+(s.b:ℤ)*v + ((s.b:ℤ)+7) =
          (v+1)*s.p.b+(s.p.F+s.p.mu) := by
        rw [show s.p.F=7 by rfl,show s.p.b=(s.b:ℤ) by rfl]
        ring
      rw [fe,by',bc,show s.p.k=1 by rfl]
      unfold v
      omega
    · simp only [if_neg u]
      have fe : s.p.mu+0+(s.b:ℤ)*v + 0 = v*s.p.b+s.p.mu := by
        rw [show s.p.b=(s.b:ℤ) by rfl]; ring
      rw [fe,ay,ac,show s.p.k=1 by rfl]
      unfold v
      omega
  · have u : s.l ≤ i := by omega
    simp only [if_neg r,if_pos u]
    obtain ⟨⟨ay,ac⟩,_⟩ := ends (v+2)
    have fe : s.p.mu+((s.b:ℤ)-7)+(s.b:ℤ)*v + ((s.b:ℤ)+7) =
        (v+2)*s.p.b+s.p.mu := by rw [show s.p.b=(s.b:ℤ) by rfl]; ring
    rw [fe,ay,ac,show s.p.k=1 by rfl]
    unfold v
    omega

theorem edge (hx : x<s.W) (hw : s.W ≤ x+s.b) : s.level (x+1) = 3*s.p.mu := by
  rw [after]
  have eq : s.state (x%s.b) (x+1) = s.state (x%s.b) s.W := by
    unfold state time deficit blanks
    rw [finished hx hw]
  rw [eq]
  exact (s.terminal (Nat.mod_lt _ (by have := s.big; omega))).1

theorem inc_charge (x : ℕ) :
    max 0 (PacketOrder.pos s.level x s.b (count Z x 11)) ≤
      (∑ i ∈ range s.b, s.cost i (x+1)) - ∑ i ∈ range s.b, s.cost i x := by
  let i := x%s.b
  have big := s.big
  have hi : i < s.b := Nat.mod_lt _ (by omega)
  have update :
      (∑ l ∈ range s.b, s.cost l (x+1)) - (∑ l ∈ range s.b, s.cost l x) =
        s.cost i (x+1) - s.cost i x := by
    rw [← sum_sub_distrib]
    refine sum_eq_single_of_mem i (mem_range.mpr hi) fun j _ ne => ?_
    have k := (advance Z s.W s.H s.b j x).1
    rw [if_neg (Ne.symm ne),add_zero] at k
    unfold cost time
    rw [k,sub_self]
  have eq := advance Z s.W s.H s.b i x
  simp only [if_pos (show x%s.b=i from rfl)] at eq
  have step : s.time i x ≤ s.time i (x+1) := by
    unfold time
    rw [eq.1]
    omega
  have next := s.p.pay step
  rw [update]
  unfold PacketOrder.pos
  rw [after,← s.before x]
  change max 0 ((count Z x 11:ℤ)-5+(s.state i (x+1)-s.state i x)) ≤
    s.cost i (x+1) - s.cost i x
  unfold state Params.project cost
  rw [eq.2]
  omega

theorem payments :
    (∑ x ∈ range s.W, max 0 (PacketOrder.pos s.level x s.b (count Z x 11))) ≤
    3-s.p.mu := by
  have pay := sum_le_sum (s := range s.W) (fun x _ => s.inc_charge x)
  have total : ∑ i ∈ range s.b, (s.cost i s.W - s.cost i 0) = 3-s.p.mu := by
    rw [sum_congr rfl (fun i hi => (s.terminal (mem_range.mp hi)).2)]
    change _ = 3-blanks Z s.W s.H s.b s.l s.W
    apply eq_sub_iff_add_eq'.mpr
    exact s.mass
  rw [sum_sub_distrib] at total
  have e := sum_range_sub (fun x => ∑ i ∈ range s.b, s.cost i x) s.W
  exact pay.trans_eq (e.trans total)

def rank (x : ℕ) : ℤ :=
  if x=0 then 1 else (((x-1)/s.b:ℕ):ℤ)+1+(if s.l ≤ (x-1)%s.b then 1 else 0)

theorem rank_succ (x : ℕ) :
    s.rank (x+1) = (x/s.b:ℕ)+1+(if s.l ≤ x%s.b then 1 else 0 : ℤ) := by
  simp [rank]

theorem roll (b x : ℕ) (big : 15 ≤ b) :
    ((x+1)%b=0 ∧ x%b=b-1 ∧ (x+1)/b=x/b+1) ∨
    ((x+1)%b=x%b+1 ∧ (x+1)/b=x/b) := by
  have e : (x+1)%b=(x%b+1)%b := by
    rw [Nat.add_mod x 1 b,Nat.mod_eq_of_lt (by omega : 1<b)]
  have hx := Nat.mod_lt x (show 0<b by omega)
  by_cases h : x%b+1=b
  · rw [h,Nat.mod_self] at e
    have hw := Nat.dvd_of_mod_eq_zero e
    exact .inl ⟨e,by omega,by rw [Nat.succ_div,if_pos hw]⟩
  · rw [Nat.mod_eq_of_lt (by omega : x%b+1<b)] at e
    have hw : ¬b ∣ x+1 := by
      intro dv
      have := Nat.mod_eq_zero_of_dvd dv
      omega
    exact .inr ⟨e,by rw [Nat.succ_div,if_neg hw,add_zero]⟩

theorem rank_step (x : ℕ) :
    s.rank (x+1) = s.rank x+(if x%s.b = s.l then 1 else 0) := by
  have ml := s.mark
  cases x with
  | zero =>
    rw [rank_succ]
    simp only [Nat.zero_div,Nat.zero_mod,show s.rank 0=1 by simp [rank]]
    split_ifs <;> omega
  | succ i =>
    rw [rank_succ,rank_succ]
    rcases roll s.b i s.big with h|h <;> split_ifs <;> omega

def arg (x : ℕ) := 11*starts Z s.b x - s.rank x*((s.b:ℤ)+7)

theorem current_arg (hx : x<s.W) :
    s.p.arg (deficit Z s.b (x%s.b) (x+1)) (s.time (x%s.b) (x+1)) = s.arg (x+1) := by
  unfold arg Params.arg time
  rw [show s.p.b=(s.b:ℤ) by rfl,rank_succ]
  have eq := current s.g s.big s.tall hx
  split <;> linear_combination eq

theorem pair {x : ℕ} (hx : x≤s.W) : ∃ h t, s.arg x = s.p.arg h t ∧ s.level x = s.p.project h t := by
    cases x with
    | zero =>
      refine ⟨0,s.p.b+s.p.F,?_,?_⟩
      · simp [arg,rank,starts,Params.arg,show s.p.b=(s.b:ℤ) by rfl, show s.p.F=7 by rfl]
      · have eq := (s.p.marker 0 (u:=0) le_rfl s.p.small).2
        rw [zero_add] at eq
        simpa [level] using eq.symm
    | succ x =>
      exact ⟨_,_,(s.current_arg (show x<s.W by omega)).symm,s.after x⟩

theorem monotone (x : ℕ) (hx : x<s.W) : s.level x ≤ s.level (x+1) := by
  obtain ⟨h,t,A,L⟩ := s.pair (show x≤s.W by omega)
  rw [L,after]
  have sign : 0 ≤ starts Z s.b (x+1)-starts Z s.b x :=
    sub_nonneg.mpr (start_mono Z _ _)
  have diff : s.arg (x+1) - s.arg x +
      (if x%s.b=s.l then (s.b:ℤ)+7 else 0) =
      11*(starts Z s.b (x+1)-starts Z s.b x) := by
    unfold arg
    rw [rank_step]
    split <;> ring
  rw [A, ← s.current_arg hx] at diff
  have he := mul_nonneg (show (0:ℤ)≤11 by decide) sign
  by_cases e : x%s.b=s.l
  · have lower := zero_le Z s.W s.H s.b s.l (x+1)
    have higher : blanks Z s.W s.H s.b s.l (x+1) ≤ s.p.mu :=
      bound Z _ _ _ (show x+1≤s.W by omega)
    rw [if_pos e] at diff
    simp only [e,time,le_refl,if_true,Params.arg] at diff
    unfold state time
    rw [e,if_pos le_rfl]
    have delta :
        s.p.arg (deficit Z s.b s.l (x+1)) (blanks Z s.W s.H s.b s.l (x+1)) -
          s.p.arg h t = 11*(starts Z s.b (x+1)-starts Z s.b x) := by
      unfold Params.arg
      linear_combination diff
    rw [show (s.b:ℤ)+7 = s.p.b+s.p.F by rfl]
    apply s.p.reset lower higher
    · omega
    · rw [delta]
      exact dvd_mul_right 11 _
  · rw [if_neg e,add_zero] at diff
    unfold state
    apply s.p.monotone
    · omega
    · rw [diff]
      exact dvd_mul_right 11 _

theorem free (e : s.p.mu=3) (hi : i<s.b) :
    extra Z s.b s.W s.l i=0 := by
  have non (j : ℕ) (hj : j ∈ range s.b) := s.nonnegative (mem_range.mp hj)
  have le := single_le_sum non (mem_range.mpr hi)
  have pos := s.nonnegative hi
  have he : s.p.mu + (∑ j ∈ range s.b, extra Z s.b s.W s.l j) = 3 := s.mass
  exact le_antisymm (le.trans (by omega)) pos

theorem ordinary (e : s.p.mu=3) (hx : x<s.W) (hi : x%s.b<s.b-2) :
    3 ∣ s.level (x+1) := by
  have last := residue s.g s.big s.tall s.wide s.mark (show x%s.b<s.b by omega)
  rw [if_pos hi,s.free e (by omega),mul_zero,add_zero,add_zero] at last
  have lim : blanks Z s.W s.H s.b (x%s.b) (x+1) ≤ s.p.mu :=
    (bound _ _ _ _ (show x+1 ≤ s.W by omega)).trans_eq last
  have lo := zero_le Z s.W s.H s.b (x%s.b) (x+1)
  have h := simple s.g s.big s.len s.tall (show x+1≤s.W by omega) (lim.trans_eq e)
  obtain ⟨a,b⟩ := s.p.marker (deficit Z s.b (x%s.b) (x+1)) lo lim
  rw [after]
  unfold state time
  rw [show (s.b:ℤ)+7=s.p.b+s.p.F by rfl]
  split
  · rw [b,h]; exact dvd_mul_right _ _
  · rw [add_zero,a,h]; exact dvd_mul_right _ _

theorem clean (e : s.p.mu=3) (x : ℕ) (hx : x<s.W) :
    3 ∣ s.level x ∨ 3 ∣ s.level (x-1) ∨ 3 ∣ s.level (x-2) := by
  have first : s.level 0=0 := by simp [level]
  match x with
  | 0 => simp [first]
  | 1 => simp [first]
  | 2 => simp [first]
  | j+3 =>
    have hb := s.big
    have h1 := roll s.b j hb
    have h2 := roll s.b (j+1) hb
    rw [show j+1+1=j+2 by omega] at h2
    have lo : (j+2)%s.b<s.b-2 ∨ (j+1)%s.b<s.b-2 ∨ j%s.b<s.b-2 := by
      have hj := Nat.mod_lt j (show 0<s.b by omega)
      have hj1 := Nat.mod_lt (j+1) (show 0<s.b by omega)
      have hj2 := Nat.mod_lt (j+2) (show 0<s.b by omega)
      rcases h1 with ⟨t,_,_⟩|⟨t,_⟩ <;> rcases h2 with ⟨u,_,_⟩|⟨u,_⟩ <;> omega
    rcases lo with h|h|h
    · exact .inl (s.ordinary e (by omega) h)
    · exact .inr (.inl (s.ordinary e (by omega) h))
    · exact .inr (.inr (s.ordinary e (by omega) h))


theorem fixed (wide : s.b ≤ s.W) (x : ℕ) (hx : x<s.W) (late : s.W<x+s.b) :
    s.level (x+1) = s.level x := by
  cases x with
  | zero => omega
  | succ x =>
    rw [s.edge hx (by omega),s.edge (show x<s.W by omega) (by omega)]

theorem impossible {m : ℕ} (wide : s.b ≤ s.W) (wm : s.W=8+11*m)
    (nt : n=s.q*(s.d+1)+5*m+3) : False := by
  have u : s.p.mu ≤ 3 := s.small
  have start : s.level 0=0 := by simp [level]
  have final : s.level s.W=3*s.p.mu := by
    have := s.big
    have h := s.edge (x:=s.W-1) (by omega) (by omega)
    rw [Nat.sub_add_cancel (by omega)] at h
    exact h
  refine PacketOrder.impossible s.g s.len wm start (s.fixed wide) s.monotone
    s.p.mu u final ?_ s.payments s.clean
  rw [final]
  exact vertical s.g s.big s.len s.tall s.wide nt s.mark s.small

end Data

theorem exclude {W H b d q m n : ℕ} {X : Fin n → Box} (g : Good X W H 11 b)
    (big : 15 ≤ b) (len : b=11*d+4) (tall : H=6*b+7)
    (w : b ≤ W) (wide : W+2=q*b) (wm : W=8+11*m)
    (nt : n=q*(d+1)+5*m+3) (area : W*H=n*(11*b)+(5*b-14)) :
    False := by
  have loss : ((missing X W H).card:ℤ)=5*(b:ℤ)-14 := by
    rw [g.waste area]
    omega
  obtain ⟨l,hl,sm⟩ := locate X big loss
  have bud := budget g big tall wide hl sm loss
  let s : Data X := ⟨W,H,b,d,q,l,g,big,len,tall,wide,hl,bud.2,bud.1⟩
  exact s.impossible w wm nt

#print axioms exclude
end PalletLoading.PacketBridge
