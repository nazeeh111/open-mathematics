import SharpRecovery

/-! A sharp radius bound for Euclidean distance modulo overall sign.
All distances in the formal statements are squared. -/
namespace CriticalFrames.Geometry.Jung
noncomputable section
open Finset Recovery Extension
variable {m : ℕ} {ι : Type*}

lemma energy (S : Finset ι) (p : ι → ℝ) (x : ι → Vec m) (z : Vec m) :
    ∑ i ∈ S, p i * sq (x i-z) =
      (∑ i ∈ S, p i * sq (x i)) + (∑ i ∈ S, p i)*sq z - 2*ip (avg S p x) z := by
  simp only [dist_sq, avg, sum_ip, smul_ip, mul_sub, mul_add,
    sum_sub_distrib, sum_add_distrib, sum_mul, mul_sum]
  simp_rw [mul_left_comm (2:ℝ)]

lemma pair_identity (S : Finset ι) (p : ι → ℝ) (x : ι → Vec m) :
    (∑ i ∈ S, p i * (∑ j ∈ S, p j * sq (x j-x i))) =
    2*(∑ i ∈ S, p i)*(∑ j ∈ S, p j * sq (x j))-2*sq (avg S p x) := by
  simp_rw [energy]
  have t (i : ι) : p i * (2*ip (avg S p x) (x i)) = 2*(p i*ip (x i) (avg S p x)) := by
    rw [ip_comm]
    ring
  have u (i : ι) : p i * ((∑ j ∈ S, p j)*sq (x i)) =
      (∑ j ∈ S, p j)*(p i*sq (x i)) := by ring
  simp only [mul_sub, mul_add, t, u, sum_sub_distrib, sum_add_distrib]
  rw [← sum_mul,← mul_sum,← mul_sum,double_average]
  ring

lemma variance_upper (S : Finset ι) (p : ι → ℝ) (x : ι → Vec m) (hp : ∀ i, 0 ≤ p i)
    (h : ∀ i ∈ S, ∀ j ∈ S, sq (x i-x j) ≤ 1) :
    2*(∑ i ∈ S, p i)*(∑ j ∈ S, p j*sq (x j))-2*sq (avg S p x) ≤ (∑ i ∈ S,p i)^2 := by
  rw [← pair_identity, pow_two, sum_mul]
  apply sum_le_sum
  intro i hi
  apply mul_le_mul_of_nonneg_left _ (hp i)
  exact sum_le_sum fun j hj => mul_le_of_le_one_right (hp j) (h j hj i hi)

lemma barycenter (S : Finset ι) (p : ι → ℝ) (x : ι → Vec m) (hp : ∀ i, 0 ≤ p i) :
    sq (avg S p x) ≤ (∑ i ∈ S, p i)*(∑ j ∈ S,p j*sq (x j)) := by
  have e : 0 ≤ ∑ i ∈ S, p i * (∑ j ∈ S,p j * sq (x j-x i)) :=
    sum_nonneg fun i _ => mul_nonneg (hp i)
      (sum_nonneg fun j _ => mul_nonneg (hp j) (sq_ge _))
  rw [pair_identity] at e
  linarith only [e]

lemma heavy {u x y : Vec m} {R : ℝ} (hr : 0 ≤ R) (hu : sq u=R^2)
    (hx : sq (u-x) ≤ 1) (hy : sq (u-y) ≤ 1) (hxy : delta x y ≤ 1)
    (hs : 1+R-R^2 < sq x) (ht : 1+R-R^2 < sq y) :
    sq (x-y) ≤ 1 := by
  rcases min_le_iff.mp hxy with h|h
  · exact h
  have b := (ip_sq u (x+y)).trans (mul_le_of_le_one_right (sq_ge u) h)
  rw [hu,ip_add] at b
  rw [dist_sq,hu] at hx hy
  have c : R < ip u x + ip u y := by linarith only [hx,hy,hs,ht]
  exact False.elim ((not_le.mpr (sq_lt_sq' (by linarith only [hr,c]) c)) b)

lemma mean_bound {z u : Vec m} {M V R : ℝ} (hr : 0 ≤ R)
    (hu : sq u=R^2) (hv : 3/4 < V) (hm : M=V+sq z) (ht : M ≤ R^2)
    (hf : V + sq (u-z) ≤ 1) : R^2-R+1 < M := by
  have h : 1/2 < R := by
    nlinarith only [hr,hv,hm,ht,sq_ge z]
  by_contra! he
  have a : sq z < (R-1/2)^2 := by nlinarith only [he,hv,hm]
  have b : sq (u-z) < 1/4 := by linarith only [hf,hv]
  have e : ip z (u-z)^2 < ((R-1/2)/2)^2 := by
    apply (ip_sq _ _).trans_lt
    nlinarith only [mul_le_mul_of_nonneg_left b.le (sq_ge z),a]
  have t : ip z (u-z) < (R-1/2)/2 := by nlinarith only [e,h]
  rw [ip_sub,show ip z z=sq z from rfl,ip_comm] at t
  rw [dist_sq,hu] at b
  nlinarith only [a,b,t]

lemma mass {M R w : ℝ} (hM : R^2-R+1 < M) (hU : M ≤ R^2)
    (hw : 0 ≤ w) (hb : M ≤ (1-w)*R^2+w*(1+R-R^2)) : 3*w < 1 := by
  have hr : 1 < R := by linarith only [hM,hU]
  have h := mul_nonneg hw (sq_nonneg (R-1))
  have e : 3*w*(R-1)<1*(R-1) := by nlinarith only [h,hb,hM]
  exact lt_of_mul_lt_mul_right e (by linarith)

lemma contact {p w V h l A B : ℝ}
    (hpos : 0 ≤ w) (hw : 3*w<1) (hpw : p+w=1)
    (hv : 3/4<V) (hm : h+l=V) (hl : l ≤ w*V)
    (hc : A=B) (hd : 2*p*h-2*A ≤ p^2) (he : B ≤ w*l) : False := by
  have ppos : 0 < p := by linarith only [hw,hpw]
  have b : B ≤ w*w*V := by nlinarith only [he,mul_le_mul_of_nonneg_left hl hpos]
  have c : 4*B ≤ p*p*V := by
    have g : 4*w*w ≤ p*p := by nlinarith only [hw,hpw,hpos,ppos]
    nlinarith only [b,mul_le_mul_of_nonneg_right g (show 0 ≤ V by linarith)]
  have e : p*V ≤ h := by nlinarith only [hm,hl,congrArg (fun a : ℝ => a*V) hpw]
  have f := mul_lt_mul_of_pos_left hv (mul_pos ppos ppos)
  nlinarith only [hd,hc,c,f,mul_le_mul_of_nonneg_left e ppos.le]

theorem oriented {S : Finset ι} (hne : S.Nonempty) (x : ι → Vec m) (u : Vec m)
    (hcap : ∀ i ∈ S, sq (x i) ≤ sq u) (hor : ∀ i ∈ S, sq (u-x i) ≤ 1)
    (hpair : ∀ i ∈ S, ∀ j ∈ S, delta (x i) (x j) ≤ 1) :
    ∃ z : Vec m, ∀ i ∈ S, sq (x i-z) ≤ 3/4 := by
  classical
  obtain ⟨j,hj⟩ := hne
  have ne : (weights S).Nonempty := by
    refine ⟨fun i => if i=j then 1 else 0, ?_, ?_⟩
    · intro i
      by_cases h : i = j <;> simp [h]
    · change ∑ i ∈ S, (if i=j then (1:ℝ) else 0) = 1
      simp [hj]
  let b (i : ι) := sq (x i)
  obtain ⟨p,hp,best⟩ := (compact_weights S).exists_isMaxOn ne (cont_power S b x 1).continuousOn
  let z := avg S p x
  let y i := x i - z
  let M := ∑ i ∈ S,p i * sq (x i)
  let V := M - sq z
  let R := Real.sqrt (sq u)
  have hr : 0 ≤ R := Real.sqrt_nonneg _
  have hu : sq u = R^2 := (Real.sq_sqrt (sq_ge _)).symm
  have hp0 : ∀ i, 0 ≤ p i := fun i => (hp.1 i).1
  have hs : ∑ i ∈ S, p i = 1 := hp.2
  have hfit (i : ι) (hi : i ∈ S) : sq (y i) ≤ V := by
    have a := improve_weight hp (by norm_num : (0:ℝ)<1) b hi best
    change b i + 1*sq z - 2*1*ip (x i) z ≤ M - 1*sq z at a
    dsimp only [b] at a
    dsimp only [y,V]
    rw [dist_sq]
    linarith only [a]
  by_cases hf : V ≤ 3/4
  · exact ⟨z,fun i hi => (hfit i hi).trans hf⟩
  have hv : 3/4<V := lt_of_not_ge hf
  have bound (T : Finset ι) (f : ι → ℝ) (a : ℝ) (h : ∀ i ∈ T, f i ≤ a) :
      ∑ i ∈ T,p i*f i ≤ (∑ i ∈ T,p i)*a := by
    rw [sum_mul]
    exact sum_le_sum (fun i hi => mul_le_mul_of_nonneg_left (h i hi) (hp0 i))
  have hM : M ≤ R^2 := by
    have e := bound S (fun i => sq (x i)) (sq u) hcap
    rw [hs,one_mul,hu] at e
    exact e
  have hF : V + sq (u-z) ≤ 1 := by
    have e := bound S (fun i => sq (x i-u)) 1 (by
      intro i hi
      dsimp only
      rw [dist_sq,ip_comm,add_comm (sq (x i)),←dist_sq]
      exact hor i hi)
    rw [energy,hs,one_mul,mul_one] at e
    change M+sq u-2*ip z u ≤ 1 at e
    rw [dist_sq,ip_comm]
    unfold V
    linarith only [e]
  have hL := mean_bound hr hu hv (show M=V+sq z by unfold V; ring) hM hF
  let H := S.filter (fun i => 1+R-R^2 < sq (x i))
  let L := S.filter (fun i => ¬ 1+R-R^2 < sq (x i))
  have splitSum {α : Type} [AddCommMonoid α] (f : ι → α) :
      (∑ i ∈ H,f i)+(∑ i ∈ L,f i)=∑ i ∈ S,f i :=
    sum_filter_add_sum_filter_not _ _ _
  let w := ∑ i ∈ L,p i
  have wp : 0 ≤ w := sum_nonneg (fun i _ => hp0 i)
  have ps : (∑ i ∈ H,p i)+w=1 := (splitSum p).trans hs
  have wsmall : 3*w < 1 := by
    apply mass hL hM wp
    have e := bound H (fun i => sq (x i)) (R^2) (by
      intro i hi
      rw [←hu]
      exact hcap i (mem_filter.mp hi).1)
    have f := bound L (fun i => sq (x i)) (1+R-R^2) (by
      intro i hi
      exact le_of_not_gt (mem_filter.mp hi).2)
    have eq : (∑ i ∈ H,p i)=1-w := by linarith only [ps]
    rw [eq] at e
    exact (splitSum (fun i => p i*sq (x i))).symm.le.trans (add_le_add e f)
  have gh : 2*(∑ i ∈ H,p i)*(∑ j ∈ H,p j*sq (y j))-2*sq (avg H p y)
      ≤ (∑ i ∈ H,p i)^2 := by
    apply variance_upper H p y hp0
    intro i hi k hk
    rw [show y i-y k=x i-x k by exact sub_sub_sub_cancel_right _ _ _]
    have ii := (mem_filter.mp hi).1
    have kk := (mem_filter.mp hk).1
    exact heavy hr hu (hor i ii) (hor k kk) (hpair i ii k kk)
      (mem_filter.mp hi).2 (mem_filter.mp hk).2
  have gl := barycenter L p y hp0
  have htotal : (∑ i ∈ H,p i*sq (y i)) + (∑ i ∈ L,p i*sq (y i)) = V := by
    rw [splitSum]
    dsimp only [y,V]
    rw [energy,hs,one_mul]
    change M+sq z-2*sq z = M-sq z
    ring
  have he : avg H p y + avg L p y = 0 := by
    unfold avg
    rw [splitSum]
    dsimp only [y]
    funext k
    simp only [sum_apply,Pi.smul_apply,Pi.sub_apply,Pi.zero_apply,smul_eq_mul,
      mul_sub,sum_sub_distrib,←sum_mul,hs,one_mul]
    simp only [z,avg,sum_apply,Pi.smul_apply,smul_eq_mul,sub_self]
  have hsquare : sq (avg H p y) = sq (avg L p y) := by
    rw [eq_neg_of_add_eq_zero_left he, neg_sq_vec]
  exact (contact wp wsmall ps hv htotal
    (bound L (fun i => sq (y i)) V (fun i hi => hfit i (mem_filter.mp hi).1))
    hsquare gh gl).elim

theorem finite {S : Finset ι} (hne : S.Nonempty) (x : ι → Vec m)
    (hd : ∀ i j, delta (x i) (x j) ≤ 1) :
    ∃ z : Vec m, ∀ i ∈ S, delta (x i) z ≤ 3/4 := by
  obtain ⟨k,hk,hmax⟩ := S.exists_max_image (fun i => sq (x i)) hne
  let u := x k
  obtain ⟨z,hz⟩ := oriented hne (fun i => face u (x i)) u
    (fun i hi => (face_sq _ _).le.trans (hmax i hi))
    (fun i _ => (face_left _ _).symm.le.trans (hd k i))
    (fun i _ j _ => (face_delta u _ _).le.trans (hd i j))
  refine ⟨z,?_⟩
  intro i hi
  have h : delta (x i) z = delta (face u (x i)) z := by
    rw [delta_comm,delta_comm (face u (x i))]
    unfold face
    split
    · rfl
    · exact (Recovery.flip _ _).symm
  rw [h]
  exact (min_le_left _ _).trans (hz i hi)
/-- The Jung bound for any family of quotient diameter at most one. -/
theorem radius (x : ι → Vec m) (hd : ∀ i j, delta (x i) (x j) ≤ 1) :
    ∃ z : Vec m, ∀ i, delta (x i) z ≤ 3/4 := by
  classical
  by_cases hi : Nonempty ι
  · obtain ⟨j⟩ := hi
    let box := {z : Vec m | ∀ k, z k ∈ Set.Icc (x j k-1) (x j k+1)}
    have hb : IsCompact box := isCompact_pi_infinite
      (s := fun k => Set.Icc (x j k-1) (x j k+1)) (fun _ => isCompact_Icc)
    let sets (i : ι) := {z : Vec m | delta (x i) z ≤ 3/4}
    have closed : ∀ i, IsClosed (sets i) := by
      intro i
      apply isClosed_le _ continuous_const
      exact (cont_sq _ (continuous_const.sub continuous_id)).min
        (cont_sq _ (continuous_const.add continuous_id))
    have hit (T : Finset ι) : (box ∩ ⋂ i ∈ T, sets i).Nonempty := by
      obtain ⟨z,hz⟩ := finite (S:=insert j T) ⟨j,mem_insert_self _ _⟩ x hd
      refine ⟨face (x j) z,?_,?_⟩
      · intro k
        have hx := hz j (mem_insert_self _ _)
        rw [face_left,sq_sum] at hx
        have he : ((x j-face (x j) z) k)^2 ≤ 3/4 :=
          le_trans (single_le_sum (f:=fun i => ((x j-face (x j) z) i)^2)
            (fun _ _ => sq_nonneg _) (mem_univ k)) hx
        rw [Pi.sub_apply] at he
        constructor <;> nlinarith
      · refine Set.mem_iInter.mpr fun i => Set.mem_iInter.mpr fun hi => ?_
        change delta (x i) (face (x j) z) ≤ 3/4
        have h := hz i (mem_insert_of_mem hi)
        unfold face
        split
        · exact h
        · exact (Recovery.flip _ _).le.trans h
    obtain ⟨z,_,hz⟩ := hb.inter_iInter_nonempty sets closed hit
    have hx : ∀ i, z ∈ sets i := Set.mem_iInter.mp hz
    exact ⟨z,hx⟩
  · exact ⟨0,fun i => (hi ⟨i⟩).elim⟩

lemma spread (a b z : Vec m) (ha : sq (z-a)<3/4) (hb : sq (z-b)<3/4) :
    sq (a-b)<3 := by
  have t : sq (a-b)+sq ((z-a)+(z-b)) = 2*sq (z-a)+2*sq (z-b) := by
    simp only [sq,ip_sub,sub_ip,ip_add,add_ip]
    ring
  linarith only [ha,hb,t,sq_ge ((z-a)+(z-b))]

/-- Three antipodal classes with incompatible short orientations require
squared radius at least three quarters. -/
theorem sharp (a b c z : Vec m)
    (h1 : sq (a+b)=3) (h2 : sq (b+c)=3) (h3 : sq (a-c)=3) :
    3/4 ≤ max (delta z a) (max (delta z b) (delta z c)) := by
  by_contra! h
  have ha := lt_of_le_of_lt (le_max_left _ _) h
  have ht := lt_of_le_of_lt (le_max_right _ _) h
  have hb := lt_of_le_of_lt (le_max_left _ _) ht
  have hc := lt_of_le_of_lt (le_max_right _ _) ht
  rw [face_left] at ha hb hc
  have u := (spread _ _ _ ha hb).ne
  have v := (spread _ _ _ hb hc).ne
  have w := (spread _ _ _ ha hc).ne
  have diff (x y : Vec m) : sq (-x-y) = sq (x+y) := by
    rw [show -x-y=-(x+y) by rw [neg_add,sub_eq_add_neg],neg_sq_vec]
  have diff2 (x y : Vec m) : sq (-x- -y) = sq (x-y) := by
    rw [neg_sub_neg,dist_sq,dist_sq,ip_comm,add_comm (sq y)]
  have diff3 (x y : Vec m) : sq (-x+y) = sq (x-y) := by
    rw [show -x+y=-(x-y) by simp [sub_eq_add_neg,neg_add,add_comm],neg_sq_vec]
  unfold face at u v w
  by_cases aa : sq (z-a) ≤ sq (z+a) <;>
    by_cases bb : sq (z-b) ≤ sq (z+b) <;>
    by_cases cc : sq (z-c) ≤ sq (z+c) <;>
    simp only [aa,bb,cc,if_true,if_false,diff2,diff,diff3,sub_neg_eq_add] at u v w <;>
    first | exact u h1 | exact v h2 | exact w h3

/-- The upper bound with a general positive diameter. -/
theorem scaled_radius (x : ι → Vec m) (D : ℝ) (pos : 0 < D)
    (hd : ∀ i j, delta (x i) (x j) ≤ D^2) :
    ∃ z : Vec m, ∀ i, delta (x i) z ≤ 3*D^2/4 := by
  let y (i : ι) := D⁻¹ • x i
  have eq (u v : Vec m) (c : ℝ) :
      delta (c • u) (c • v) = c^2 * delta u v := by
    simp only [delta, ←smul_sub, ←smul_add,sq_smul]
    rcases le_total (sq (u-v)) (sq (u+v)) with h|h
    · rw [min_eq_left (mul_le_mul_of_nonneg_left h (sq_nonneg _)),min_eq_left h]
    · rw [min_eq_right (mul_le_mul_of_nonneg_left h (sq_nonneg _)),min_eq_right h]
  have hy (i j : ι) : delta (y i) (y j) ≤ 1 := by
    dsimp only [y]
    rw [eq,inv_pow,inv_mul_le_iff₀ (pow_pos pos 2),mul_one]
    exact hd i j
  obtain ⟨z,hz⟩ := radius y hy
  refine ⟨D • z,?_⟩
  intro i
  have e : D • y i = x i := by simp only [y,smul_smul,mul_inv_cancel₀ pos.ne',one_smul]
  rw [←e,eq]
  linarith only [mul_le_mul_of_nonneg_left (hz i) (sq_nonneg D)]

/-- A concrete witness. The three classes have pairwise distance one. -/
theorem planar_example :
    ∃ a b c : Vec 2, delta a b=1 ∧ delta b c=1 ∧ delta a c=1 ∧
    ∀ z, 3/4 ≤ max (delta z a) (max (delta z b) (delta z c)) := by
  let a : Vec 2 := fun i => if i=0 then 1 else 0
  let b : Vec 2 := fun i => if i=0 then 1/2 else Real.sqrt 3 / 2
  let c : Vec 2 := fun i => if i=0 then -1/2 else Real.sqrt 3 / 2
  have e := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  have ab : sq (a+b)=3 := by
    norm_num [sq_sum,Fin.sum_univ_two,a,b]
    all_goals nlinarith only [e]
  have bc : sq (b+c)=3 := by
    norm_num [sq_sum,Fin.sum_univ_two,b,c]
  have ac : sq (a-c)=3 := by
    norm_num [sq_sum,Fin.sum_univ_two,a,c]
    all_goals nlinarith only [e]
  have ab' : sq (a-b)=1 := by
    norm_num [sq_sum,Fin.sum_univ_two,a,b]
    all_goals nlinarith only [e]
  have bc' : sq (b-c)=1 := by
    norm_num [sq_sum,Fin.sum_univ_two,b,c]
  have ac' : sq (a+c)=1 := by
    norm_num [sq_sum,Fin.sum_univ_two,a,c]
    all_goals nlinarith only [e]
  refine ⟨a,b,c,?_,?_,?_,fun z => sharp a b c z ab bc ac⟩ <;>
    norm_num [delta,ab,bc,ac,ab',bc',ac']

end
end CriticalFrames.Geometry.Jung
#print axioms CriticalFrames.Geometry.Jung.energy
#print axioms CriticalFrames.Geometry.Jung.pair_identity
#print axioms CriticalFrames.Geometry.Jung.variance_upper
#print axioms CriticalFrames.Geometry.Jung.barycenter
#print axioms CriticalFrames.Geometry.Jung.heavy
#print axioms CriticalFrames.Geometry.Jung.mean_bound
#print axioms CriticalFrames.Geometry.Jung.mass
#print axioms CriticalFrames.Geometry.Jung.contact
#print axioms CriticalFrames.Geometry.Jung.oriented
#print axioms CriticalFrames.Geometry.Jung.finite
#print axioms CriticalFrames.Geometry.Jung.radius
#print axioms CriticalFrames.Geometry.Jung.spread
#print axioms CriticalFrames.Geometry.Jung.sharp
#print axioms CriticalFrames.Geometry.Jung.scaled_radius
#print axioms CriticalFrames.Geometry.Jung.planar_example
