import Window

/-! A prefix of a short solution that contains an odd number of signs
must contain exactly half of them. -/
namespace GolayShort
open GolayDivision Finset
open scoped Pointwise
set_option maxHeartbeats 3500000
set_option Elab.async false
noncomputable section


variable {f : Frame} {a b p q : R}

lemma before_mono (u : R) {i j : ℤ} (le : i≤j) : before u i ≤ before u j := by
  unfold before
  exact sum_le_sum fun l _ => by split <;> split <;> omega

lemma tally_mono (a b : R) {i j : ℤ} (le : i≤j) : tally a b i ≤ tally a b j :=
  add_le_add (before_mono a le) (before_mono b le)

lemma tally_nonneg (a b : R) (i : ℤ) : 0 ≤ tally a b i := by
  have h (u : R) : 0 ≤ before u i :=
    sum_nonneg fun _ _ => by split <;> omega
  exact add_nonneg (h a) (h b)

lemma before_step (a : R) (i : ℤ) :
    before a (i+1)=before a i + (if i∈a.support then (1:ℤ) else 0) := by
  have h (j : ℤ) (_hj : j∈a.support) :
      (if j<i+1 then (1:ℤ) else 0)=
      (if j<i then (1:ℤ) else 0)+(if i=j then (1:ℤ) else 0) := by
    split <;> split <;> split <;> omega
  unfold before
  rw [sum_congr rfl h,sum_add_distrib,sum_ite_eq]

lemma tally_step (a b : R) (i : ℤ) : tally a b (i+1)=
    tally a b i + (if i∈a.support then (1:ℤ) else 0) +
      (if i∈b.support then (1:ℤ) else 0) := by
  rw [tally,tally,before_step,before_step]
  ring

lemma before_small (u : R) (i : ℤ) (h : ∀ l∈u.support,i≤l) : before u i=0 :=
  sum_eq_zero fun _ hj => if_neg (not_lt.mpr (h _ hj))

lemma before_large (u : R) (i : ℤ) (h : ∀ l∈u.support,l<i) :
    before u i=u.support.card := by
  unfold before
  have r (j : ℤ) (hj : j∈u.support) : (if j<i then (1:ℤ) else 0)=1 := if_pos (h _ hj)
  rw [sum_congr rfl r]
  simp

lemma mass_card (h : good f a b) (m : mass a b=2*f.d) :
    (a.support.card:ℤ)+b.support.card=2*f.d := by
  obtain ⟨u,v⟩:=minimal_ternary h m
  rw [←energy_sign u,←energy_sign v]
  exact m

lemma tally_le (h : good f a b) (m : mass a b=2*f.d) (j : ℤ) :
    tally a b j ≤ 2*f.d := by
  have bd (a : R) : before a j≤a.support.card := by
    have e : before a j≤∑ _ ∈ a.support, (1:ℤ) :=
      sum_le_sum fun i _ => by split <;> omega
    simpa using e
  rw [←mass_card h m]
  exact add_le_add (bd a) (bd b)

lemma test_lower {w r : ℤ} (t : test w (f.d*r) r)
    (ne : r≠0) : (f.d:ℤ) ≤ w := by
  rcases lt_or_gt_of_ne ne with l|g
  · rw [t.2.2 l]
    nlinarith [mul_nonneg f.positive.le (show 0 ≤ -r-1 by omega)]
  · rw [t.2.1 g]
    nlinarith [mul_nonneg f.positive.le (show 0 ≤ r-1 by omega)]

lemma odd_window (h : good f a b) (m : mass a b=2*f.d) (j : ℤ)
    (odd : window f.n a b j%2=1) : window f.n a b j=f.d := by
  obtain ⟨p,q,t⟩:=project_exists h
  obtain ⟨dv,l,r⟩:=t.window_first m j
  have upper : window f.n a b j≤2*f.d := by
    unfold window
    have := tally_nonneg a b j
    have b1:= tally_le h m (j+f.n)
    omega
  have z : (p j)%2=1 := by
    obtain ⟨u,hu⟩:=dv
    have d1 : (f.d:ℤ)%2=1 := by have:=f.odd;omega
    have pr : ((f.d:ℤ)*p j)%2=1 := by omega
    rw [Int.mul_emod,d1,one_mul,Int.emod_emod] at pr
    exact pr
  rcases lt_or_gt_of_ne (show p j≠0 by omega) with lq|gq
  · have e := r lq
    have v : -1≤p j := by
      by_contra bad
      nlinarith [mul_pos f.positive (show 0< -p j-2 by omega)]
    rwa [show p j= -1 by omega,mul_neg_one,neg_neg] at e
  · have e := l gq
    have v : p j≤1 := by
      by_contra bad
      nlinarith [mul_pos f.positive (show 0<p j-2 by omega)]
    rwa [show p j=1 by omega,mul_one] at e

lemma covered (h : good f a b) (m : mass a b=2*f.d)
    {i : ℤ} (hi : i∈a.support ∪ b.support) :
    ∃ j : ℤ, j≤i ∧ i<j+f.n ∧ (f.d:ℤ)≤window f.n a b j := by
  obtain ⟨p,q,t⟩:=project_exists h
  by_contra fail
  have zero1 {x : Golay.Row} (hx : Golay.binary f.n x) :
      (word f.n x*p) i=0 := by
    apply Finsupp.not_mem_support_iff.mp
    intro hin
    obtain ⟨u,hu,v,hv,eq⟩:=Finset.mem_add.mp (AddMonoidAlgebra.support_mul _ _ hin)
    rw [(binary_word hx).2,mem_sites] at hu
    exact fail ⟨v,by omega,by omega,test_lower (t.window_first m v)
      (Finsupp.mem_support_iff.mp hv)⟩
  have zero2 {x : Golay.Row} (hx : Golay.binary f.n x) :
      (rev (word f.n x)*q) i=0 := by
    apply Finsupp.not_mem_support_iff.mp
    intro hin
    obtain ⟨u,hu,v,hv,eq⟩:=Finset.mem_add.mp (AddMonoidAlgebra.support_mul _ _ hin)
    have ug : -u∈(word f.n x).support := by simpa using hu
    rw [(binary_word hx).2,mem_sites] at ug
    exact fail ⟨v+1-f.n,by omega,by omega,test_lower (t.window_second m v)
      (Finsupp.mem_support_iff.mp hv)⟩
  have fac : (0:ℤ)< ((2*f.n:ℕ):ℤ) := by have:=f.hn;omega
  rcases mem_union.mp hi with ha|hb
  · have v:=congrArg (fun u : R => u i) t.inverse.1
    dsimp only at v
    rw [scalar,scalar] at v
    change _=(f.d:ℤ)*((f.X*p) i-(rev f.Y*q) i) at v
    rw [zero1 f.bx,zero2 f.byn,sub_zero,mul_zero] at v
    exact (mul_ne_zero fac.ne' (Finsupp.mem_support_iff.mp ha)) v
  · have v:=congrArg (fun u : R => u i) t.inverse.2
    dsimp only at v
    rw [scalar,scalar] at v
    change _=(f.d:ℤ)*((f.Y*p) i+(rev f.X*q) i) at v
    rw [zero1 f.byn,zero2 f.bx,add_zero,mul_zero] at v
    exact (mul_ne_zero fac.ne' (Finsupp.mem_support_iff.mp hb)) v

theorem odd_tally (h : good f a b) (m : mass a b=2*f.d)
    (i : ℤ) (odd : tally a b i%2=1) : tally a b i=f.d := by
  rcases lt_trichotomy (tally a b i) (f.d:ℤ) with lo|eq|hi
  · have prior (k : ℤ) (hk : k∈a.support∪b.support) : i-f.n≤k := by
      obtain ⟨j,hj,_,w⟩:=covered h m hk
      apply le_of_not_gt
      intro bad
      have le:=tally_mono a b (show j+(f.n:ℤ)≤i by omega)
      have z:=tally_nonneg a b j
      unfold window at w
      omega
    have e : window f.n a b (i-f.n)=tally a b i := by
      rw [window,sub_add_cancel]
      have x:=before_small a _ (fun k hk => prior k (mem_union_left _ hk))
      have y:=before_small b _ (fun k hk => prior k (mem_union_right _ hk))
      unfold tally
      rw [x,y,add_zero,sub_zero]
    rw [←e] at odd ⊢
    exact odd_window h m _ odd
  · exact eq
  · have post (k : ℤ) (hk : k∈a.support∪b.support) : k<i+f.n := by
      obtain ⟨j,_,hj,w⟩:=covered h m hk
      apply lt_of_not_ge
      intro bad
      have le:=tally_mono a b (show i≤j by omega)
      have z:=tally_le h m (j+f.n)
      unfold window at w
      omega
    have e : window f.n a b i=2*f.d-tally a b i := by
      rw [window]
      have x:=before_large a _ (fun k hk => post k (mem_union_left _ hk))
      have y:=before_large b _ (fun k hk => post k (mem_union_right _ hk))
      unfold tally
      rw [x,y,mass_card h m]
    have v:=odd_window h m i (by omega)
    omega

def lone (a b : R) (j : ℤ) : Prop :=
  (j∈a.support ∧ j∉b.support) ∨ (j∈b.support ∧ j∉a.support)

lemma lone_iff (a b : R) (j : ℤ) :
    lone a b j ↔ tally a b (j+1)=tally a b j+1 := by
  rw [lone,tally_step]
  by_cases ma : j∈a.support <;> by_cases mb : j∈b.support <;> simp [ma,mb]

lemma lone_place (h : good f a b) (m : mass a b=2*f.d)
    (i : ℤ) (u : lone a b i) :
    tally a b i=(f.d:ℤ)-1 ∨ tally a b i=f.d := by
  rw [lone_iff] at u
  by_cases o : tally a b i%2=1
  · exact Or.inr (odd_tally h m _ o)
  · have:=odd_tally h m (i+1) (by omega)
    omega

lemma lone_unique {i j : ℤ} (u : lone a b i) (v : lone a b j)
    (same : tally a b i=tally a b j) : i=j := by
  rw [lone_iff] at u v
  rcases lt_trichotomy i j with lt|eq|gt
  · have :=tally_mono a b (show i+1≤j by omega)
    omega
  · exact eq
  · have :=tally_mono a b (show j+1≤i by omega)
    omega

lemma tally_event (h : good f a b) (m : mass a b=2*f.d) {i : ℤ}
    (t : tally a b i=f.d) : ∃ l r : ℤ, l<r ∧ ∀ j, lone a b j ↔ j=l ∨ j=r := by
  have p:=f.positive
  have odd:=f.odd
  let u:=a.support∪b.support
  let left:=u.filter (fun j=>j<i)
  let right:=u.filter (fun j=>i≤j)
  have ne : left.Nonempty := by
    apply Classical.byContradiction
    intro bad
    have gt (j : ℤ) (hj : j∈u) : i≤j :=
      le_of_not_gt fun lt => bad ⟨j,mem_filter.mpr ⟨hj,lt⟩⟩
    have x:=before_small a i (fun k hk=>gt k (mem_union_left _ hk))
    have y:=before_small b i (fun k hk=>gt k (mem_union_right _ hk))
    unfold tally at t
    omega
  have ne' : right.Nonempty := by
    apply Classical.byContradiction
    intro bad
    have lt (j : ℤ) (hj : j∈u) : j<i :=
      lt_of_not_ge fun ge => bad ⟨j,mem_filter.mpr ⟨hj,ge⟩⟩
    have x:=before_large a i (fun k hk=>lt k (mem_union_left _ hk))
    have y:=before_large b i (fun k hk=>lt k (mem_union_right _ hk))
    have e:=mass_card h m
    unfold tally at t
    omega
  let l:=left.max' ne
  let r:=right.min' ne'
  obtain ⟨ml,li⟩:=mem_filter.mp (show l∈left from max'_mem _ _)
  obtain ⟨mr,ir⟩:=mem_filter.mp (show r∈right from min'_mem _ _)
  have between (j : ℤ) (hj : j∈u) : j≤l ∨ r≤j := by
    by_cases hi : j<i
    · exact Or.inl (le_max' left j (mem_filter.mpr ⟨hj,hi⟩))
    · exact Or.inr (min'_le right j (mem_filter.mpr ⟨hj,by omega⟩))
  have flat (j : ℤ) (lj : l<j) (jr : j≤r) : tally a b j=f.d := by
    have part (x : R) (hx : x.support⊆u) : before x j=before x i := by
      refine sum_congr rfl fun k hk => ?_
      have d:=between k (hx hk)
      split <;> split <;> omega
    rw [←t,tally,tally,part a subset_union_left,part b subset_union_right]
  have xl:=flat (l+1) (by omega) (by omega)
  have xr:=flat r (by omega) (by omega)
  have ll:=tally_step a b l
  have rr:=tally_step a b r
  have lv : tally a b l=(f.d:ℤ)-1 := by
    have impossible : tally a b l≠(f.d:ℤ)-2 := by
      intro e; have :=odd_tally h m l (by omega);omega
    have k:=mem_union.mp ml
    rcases k with ca|cb
    · rw [if_pos ca] at ll; split at ll <;> omega
    · rw [if_pos cb] at ll; split at ll <;> omega
  have rv : tally a b (r+1)=(f.d:ℤ)+1 := by
    have impossible : tally a b (r+1)≠(f.d:ℤ)+2 := by
      intro e; have :=odd_tally h m (r+1) (by omega);omega
    have k:=mem_union.mp mr
    rcases k with ca|cb
    · rw [if_pos ca] at rr; split at rr <;> omega
    · rw [if_pos cb] at rr; split at rr <;> omega
  have sl:= (lone_iff a b l).mpr (by omega)
  have sr:= (lone_iff a b r).mpr (by omega)
  refine ⟨l,r,by omega,?_⟩
  intro j
  constructor
  · intro sj
    rcases lone_place h m j sj with y|y
    · exact Or.inl (lone_unique sj sl (by omega))
    · exact Or.inr (lone_unique sj sr (by omega))
  · rintro (rfl|rfl)
    · exact sl
    · exact sr

theorem at_most_two (h : good f a b) (m : mass a b=2*f.d)
    (ne : a.support≠b.support) :
    ∃ l r : ℤ, l<r ∧ ∀ j, lone a b j ↔ j=l ∨ j=r := by
  obtain ⟨i,hi⟩ : ∃ i, lone a b i := by
    by_contra! bad
    apply ne
    ext j
    have:=bad j
    unfold lone at this
    constructor
    · intro a; by_contra b;exact this (Or.inl ⟨a,b⟩)
    · intro b; by_contra a;exact this (Or.inr ⟨b,a⟩)
  rcases lone_place h m i hi with l|e
  · rw [lone_iff] at hi
    exact tally_event h m (i:=i+1) (by omega)
  · exact tally_event h m e

#print axioms at_most_two
end
end GolayShort
