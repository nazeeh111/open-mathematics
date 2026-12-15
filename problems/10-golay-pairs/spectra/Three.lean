import OuterLag

/-! Classification of integral two-square spectra of mean three.
The positive support is empty, a singleton, two equally spaced lags,
or a triangle with multiplicatively related signs. -/
namespace ShortSpectra
open GolayShort GolayDivision Finset
set_option maxHeartbeats 5000000
set_option Elab.async false
noncomputable section

variable {x : R}

def peak (x : R) (k : ℤ) : Prop :=
  0<k ∧ (x k=1 ∨ x k= -1) ∧ ∀ i : ℤ, k<i → x i=0

def triangle (x : R) (k l : ℤ) : Prop :=
  0<l ∧ l<k ∧ k<2*l ∧ (x l=1 ∨ x l= -1) ∧ x (k-l)=x k*x l ∧
  ∀ i : ℤ, 0<i → i<k → i≠l → i≠k-l → x i=0

def midpoint (x : R) (k l : ℤ) : Prop :=
  0<l ∧ k=2*l ∧ x k=1 ∧ x l≠0 ∧ -2≤x l ∧ x l≤2 ∧
  ∀ i : ℤ, 0<i → i<k → i≠l → x i=0

def spectrum (x : R) : Prop :=
  (∀ i : ℤ, 0<i → x i=0) ∨
  ∃ k : ℤ, peak x k ∧ ((∀ i : ℤ, 0<i → i<k → x i=0) ∨
    ∃ l : ℤ, midpoint x k l ∨ triangle x k l)

lemma reflect {k : ℤ} (r : represented x) (m : x 0=3) (p : peak x k)
    {i : ℤ} (hi : 0<i) (ik : i<k) : x i=x k*x (k-i) := by
  obtain ⟨hk,h,top⟩:=p
  have e:=outer r m hk (show x k≠0 by omega) (fun i h => top i (by omega)) hi ik
  rw [top (i+k) (by omega),top (2*k-i) (by omega),zero_add,add_zero] at e
  exact sub_eq_zero.mp e

lemma three_lags (r : represented x) (m : x 0=3) {k l : ℤ} (p : peak x k)
    (hl : 0<l) (lk : l<k) (kl : k<2*l) (nz : x l≠0)
    (gap : ∀ i : ℤ, l<i → i<k → x i=0) : triangle x k l := by
  have e (i : ℤ) (hi : 2*l≤i) : x i=0:=p.2.2 i (by omega)
  have lsg:=last_lag r m hl nz e
  have base : x (k-l)=x k*x l := by
    rw [reflect r m p (i:=k-l) (by omega) (by omega),show k-(k-l)=l by omega]
  have clear (i : ℤ) (hi : 0<i) (it : i<k-l) : x i=0 := by
    rw [reflect r m p hi (by omega),gap (k-i) (by omega) (by omega),mul_zero]
  have mid (i : ℤ) (lo : k-l<i) (up : i<l) : x i=0 := by
    by_contra bad
    let s:=x.support.filter (fun j=> k-l<j ∧ j<l)
    have ne : s.Nonempty:=⟨i,mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr bad,lo,up⟩⟩
    let b:=s.min' ne
    have bmem : b∈s:=min'_mem _ _
    obtain ⟨hb,bt,bl⟩:=mem_filter.mp bmem
    have nonzero := Finsupp.mem_support_iff.mp hb
    let j:=b-(k-l)
    have jpos : 0<j:=by unfold j;omega
    have jlt : j<l:=by unfold j;omega
    have bj : k-(l-j)=b:=by unfold j;omega
    have o:=outer r m hl nz e jpos jlt
    rw [p.2.2 (2*l-j) (by omega),reflect r m p (i:=l-j) (by omega) (by omega),bj] at o
    have ksg:=p.2.1
    by_cases he : j=k-l
    · rw [he,base,show k-l+l=k by omega] at o
      rcases ksg with a|a <;> rcases lsg with c|c <;> rw [a,c] at o <;> omega
    have z : x j=0 := by
      rcases lt_or_gt_of_ne he with t|t
      · exact clear j jpos t
      · by_contra h
        have h' : b≤j:=min'_le s _ (mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr h,t,jlt⟩)
        unfold j at h'
        omega
    have z' : x (j+l)=0 := by
      rcases lt_or_gt_of_ne he with t|t
      · exact gap _ (by omega) (by omega)
      · exact p.2.2 _ (by omega)
    rw [z,z'] at o
    rcases ksg with a|a <;> rcases lsg with c|c <;> rw [a,c] at o <;> omega
  refine ⟨hl,lk,kl,lsg,base,?_⟩
  intro i hi ik il it
  rcases lt_or_gt_of_ne il with a|a
  · rcases lt_or_gt_of_ne it with h|h
    · exact clear i hi h
    · exact mid i h a
  · exact gap i a ik

lemma twice_avg (p : Period) (a : ℤ) : avg p (atom (2*p.k) a)=a := by
  have u : B p ∣ atom (2*p.k) a - atom 0 a := by
    refine ⟨atom p.k (p.s*a)-atom 0 a,?_⟩
    rw [B,bin,mul_sub,add_mul,add_mul,one_mul,one_mul,
      AddMonoidAlgebra.single_mul_single,AddMonoidAlgebra.single_mul_single,
      add_zero,show p.k+p.k=2*p.k by ring,
      show p.s*(p.s*a)=a by rcases p.sign with h|h <;> rw [h] <;> ring]
    ring
  have h:=avg_zero p u
  have z : narrow p (atom 0 a) := by
    intro i hi
    have :=p.pos
    rw [atom_at,if_neg (by omega)]
  rw [map_sub,avg_short p z,atom_at,if_pos rfl] at h
  exact sub_eq_zero.mp h

lemma mid_bound (r : represented x) (m : x 0=3) {k l : ℤ} (p : peak x k)
    (hl : 0<l) (kl : k=2*l) (nz : x l≠0)
    (gap : ∀ i : ℤ, l<i → i<k → x i=0) : midpoint x k l := by
  have rel:=reflect r m p hl (by omega)
  rw [show k-l=l by omega] at rel
  have sk : x k=1 := by
    rcases p.2.1 with h|h
    · exact h
    · rw [h] at rel; omega
  have bound (s : ℤ) (hs : s=1 ∨ s= -1) : 0 ≤ 5-2*s*x l := by
    let t : Period:=⟨l,s,hl,hs⟩
    let y:=atom k 1
    let u:=x-y-rev y
    have co (i : ℤ) : u i=x i-(if k=i then 1 else 0)-(if k= -i then 1 else 0) := by
      change x i-atom k 1 i-rev (atom k 1) i=_
      rw [rev_apply,atom_at,atom_at]
    have z (i : ℤ) (hi : i ≤ -3*t.k ∨ 2*t.k≤i) : u i=0 := by
      change i ≤ -3*l ∨ 2*l≤i at hi
      rw [co]
      rcases hi with a|a
      · rw [←flip r,p.2.2 (-i) (by omega),if_neg (by omega),if_neg (by omega)];ring
      · rw [if_neg (show k≠ -i by omega)]
        by_cases h : k=i
        · subst i; rw [sk,if_pos rfl];ring
        · rw [if_neg h,p.2.2 _ (by omega)];ring
    have w:=window t z
    have c : u 0=3 := by rw [co,m,if_neg (by omega),if_neg (by omega)];ring
    have a : u t.k=x l := by change u l=x l;rw [co,if_neg (by omega),if_neg (by omega)];ring
    have b : u (-t.k)=x l := by
      change u (-l)=x l
      rw [co,flip r,if_neg (by omega),if_neg (by omega)];ring
    have d : u (-2*t.k)=0 := by
      change u (-2*l)=0
      rw [co,show -2*l= -k by omega,flip r,sk,if_neg (by omega),if_pos (by omega)];ring
    have v : avg t y=1 := by unfold y;rw [kl];exact twice_avg t 1
    rw [c,a,b,d] at w
    unfold u at w
    rw [map_sub,map_sub,avg_rev,v] at w
    change avg t x-1-1=3-s*(x l+x l)+0 at w
    linarith [nonnegative t r]
  have a:=bound 1 (Or.inl rfl)
  have b:=bound (-1) (Or.inr rfl)
  refine ⟨hl,kl,sk,nz,by omega,by omega,?_⟩
  intro i hi ik il
  rcases lt_or_gt_of_ne il with h|h
  · rw [reflect r m p hi ik,gap (k-i) (by omega) (by omega),mul_zero]
  · exact gap i h ik

theorem classify (r : represented x) (m : x 0=3) : spectrum x := by
  by_cases z : ∀ i : ℤ, 0<i → x i=0
  · exact Or.inl z
  right
  push_neg at z
  obtain ⟨i,hi,ni⟩:=z
  have ne : x.support.Nonempty:=⟨i,Finsupp.mem_support_iff.mpr ni⟩
  let k:=x.support.max' ne
  have hk : 0<k:=lt_of_lt_of_le hi (le_max' _ _ (Finsupp.mem_support_iff.mpr ni))
  have nk : x k≠0:=Finsupp.mem_support_iff.mp (max'_mem _ ne)
  have top (j : ℤ) (gt : k<j) : x j=0 := by
    by_contra h
    exact (not_le.mpr gt) (le_max' _ _ (Finsupp.mem_support_iff.mpr h))
  have p : peak x k:=⟨hk,last_lag r m hk nk (fun j hj=>top j (by omega)),top⟩
  refine ⟨k,p,?_⟩
  by_cases one : ∀ i : ℤ, 0<i → i<k → x i=0
  · exact Or.inl one
  right
  push_neg at one
  obtain ⟨a,ha,ak,na⟩:=one
  let s:=x.support.filter (fun i => i<k)
  have h : s.Nonempty:=⟨a,mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr na,ak⟩⟩
  let l:=s.max' h
  have hl : 0<l:=lt_of_lt_of_le ha (le_max' s a (mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr na,ak⟩))
  obtain ⟨b,lk⟩:=mem_filter.mp (show l∈s from max'_mem s h)
  have nl := Finsupp.mem_support_iff.mp b
  have gap (i : ℤ) (lo : l<i) (up : i<k) : x i=0 := by
    by_contra bad
    exact (not_le.mpr lo) (le_max' s i (mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr bad,up⟩))
  refine ⟨l,?_⟩
  rcases lt_trichotomy k (2*l) with t|t|t
  · exact Or.inr (three_lags r m p hl lk t nl gap)
  · exact Or.inl (mid_bound r m p hl t nl gap)
  · have w:=reflect r m p hl lk
    rw [gap (k-l) (by omega) (by omega),mul_zero] at w
    exact (nl w).elim

#print axioms classify
end
end ShortSpectra
