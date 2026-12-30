import SampleSystems
import SampleSplits
import SampleGap
import SampleReject
import SampleSound
import SampleProgression

/-!
Independent interface checks for the sampled-scale reduction.

The paper tests the least wall at every real ratio. The production
RealTable allows every supporting wall. The two existential statements
are equivalent, even though their particular table witnesses may differ.
-/
namespace SampleReview
open PalletLoading PalletLoading.AxisChange PalletLoading.Support
open PalletLoading.Support.Sampling Finset

variable {W H a b u v n k l c e : ℕ} {o : Fin n → Bool}

def Least (W u v : ℕ) (z X : ℝ) : Prop :=
  Supports W u v z X ∧
  ∃ i j : ℕ, i*u+j*v≤W ∧ (i:ℝ)+j*z=X

def PaperDemand (W u v k : ℕ) (C : ℕ → ℕ) : Prop :=
  ∀ (z : ℝ) (p : ℕ) (t : ℝ), 0≤z → 0≤t → t<1 →
    Least W u v z ((p:ℝ)+t) → k*z≤(1-t)*C p+t*C (p+1)

def PaperTable (W H u v k l : ℕ) : Prop :=
  ∃ C D : ℕ → ℕ,
    (∀ p q : ℕ, W/u≤p → H/u≤q → C p+D q≤p*q) ∧
    PaperDemand W u v k C ∧ PaperDemand H u v l D

private theorem rational_least (hu : 0<u) (hv : 0<v) {m : ℕ} (hm : 0<m) (z : ℕ) :
    let L := wall W u v m z
    Least W u v ((z:ℝ)/m) (((L/m:ℕ):ℝ)+((L%m:ℕ):ℝ)/m) := by
  let L := wall W u v m z
  let p := L/m
  let r := L%m
  let S := (range (W+1) ×ˢ range (W+1)).filter (fun t : ℕ×ℕ => t.1*u+t.2*v≤W)
  obtain ⟨⟨i,j⟩,hit,eq⟩ := exists_mem_eq_sup S ⟨(0,0), by simp [S]⟩
    (fun t => t.1*m+t.2*z)
  have E : L=i*m+j*z := by
    unfold L
    rw [wall_eq hu hv]
    exact eq
  have D : p*m+r=L := by rw [mul_comm p m]; exact Nat.div_add_mod L m
  have mp : (0:ℝ)<m := by exact_mod_cast hm
  change Least W u v ((z:ℝ)/m) ((p:ℝ)+(r:ℝ)/m)
  constructor
  · intro x y fit
    have bd : x*m+y*z≤p*m+r := by
      rw [D]
      exact ((wall_le_iff hu hv).mp le_rfl) x y fit
    apply le_of_mul_le_mul_right _ mp
    rw [add_mul,add_mul,mul_assoc,div_mul_cancel₀ _ mp.ne',div_mul_cancel₀ _ mp.ne']
    exact_mod_cast bd
  · refine ⟨i,j,(mem_filter.mp hit).2,?_⟩
    apply mul_right_cancel₀ mp.ne'
    rw [add_mul,add_mul,mul_assoc,div_mul_cancel₀ _ mp.ne',div_mul_cancel₀ _ mp.ne']
    exact_mod_cast E.symm.trans D.symm

private theorem rational_demand (hu : 0<u) (hv : 0<v)
    {C : ℕ → ℕ} (h : PaperDemand W u v k C) (m z : ℕ) (hm : 0<m) :
    k*z≤interpolate C m (wall W u v m z) := by
  let L := wall W u v m z
  let p := L/m
  let r := L%m
  have mp : (0:ℝ)<m := by exact_mod_cast hm
  have hr : r<m := Nat.mod_lt _ hm
  have bound := h ((z:ℝ)/m) p ((r:ℝ)/m) (div_nonneg (Nat.cast_nonneg _) mp.le)
    (div_nonneg (Nat.cast_nonneg _) mp.le)
    ((div_lt_one mp).mpr (by exact_mod_cast hr)) (rational_least hu hv hm z)
  have g := mul_le_mul_of_nonneg_right bound mp.le
  rw [mul_assoc,div_mul_cancel₀ _ mp.ne',add_mul,mul_right_comm _ (C p:ℝ),
    mul_right_comm _ (C (p+1):ℝ),sub_mul,one_mul,div_mul_cancel₀ _ mp.ne',
    ← Nat.cast_sub hr.le] at g
  change k*z ≤ (m-r)*C p+r*C (p+1)
  exact_mod_cast g

theorem exact_wall_iff (hu : 0<u) (hv : 0<v) :
    PaperTable W H u v k l ↔ RealTable W H u v k l := by
  constructor
  · rintro ⟨C,D,b,x,y⟩
    exact (real_iff hu hv).mpr ⟨C,D,b,rational_demand hu hv x,rational_demand hu hv y⟩
  · rintro ⟨C,D,b,x,y⟩
    exact ⟨C,D,b,fun z p t hz ht lt s => x z p t hz ht lt s.1,
      fun z p t hz ht lt s => y z p t hz ht lt s.1⟩

def PaperPasses (W H a b n k : ℕ) : Prop :=
  k≤n ∧ k≤W/b*(H/a) ∧ n-k≤W/a*(H/b) ∧
    PaperTable W H a b k (n-k) ∧ PaperTable W H b a (n-k) k

theorem paper_iff (ha : 0<a) (hb : 0<b) :
    PaperPasses W H a b n k ↔ Passes W H a b n k := by
  unfold PaperPasses Passes
  rw [exact_wall_iff ha hb,exact_wall_iff hb ha]

theorem necessary (ha : 0<a) (hb : 0<b) (pack : RealPacks W H a b n) :
    ∃ k, PaperPasses W H a b n k := by
  obtain ⟨k,l,t,ck,cl,X,Y⟩ := real_tables ha hb pack
  refine ⟨k,(paper_iff ha hb).mpr ?_⟩
  unfold Passes
  rw [show n-k=l by omega]
  exact ⟨by omega,ck,cl,X,Y⟩

theorem paper_systems (ha : 0<a) (hb : 0<b) (aw : a≤W) (ah : a≤H)
    (bw : b≤W) (bh : b≤H) :
    ∃ j r J R : ℕ, j≤W/b ∧ r≤H/b ∧ J≤H/a ∧ R≤W/a ∧
      ∀ n : ℕ,
      (∀ k, PaperPasses W H a b n k ↔
        ∃ mode : Fin 3, ∃ c e d f, System W H a b n j r J R mode k c e d f) ∧
      (RealPacks W H a b n →
        ∃ mode : Fin 3, ∃ k c e d f, System W H a b n j r J R mode k c e d f) := by
  obtain ⟨j,r,J,R,f₁,f₂,f₃,f₄,tests⟩ := three_systems ha hb aw ah bw bh
  refine ⟨j,r,J,R,f₁,f₂,f₃,f₄,fun n => ⟨fun k => (paper_iff ha hb).trans (tests n k),?_⟩⟩
  intro pack
  obtain ⟨k,h⟩ := necessary ha hb pack
  obtain ⟨mode,c,e,d,f,rows⟩ := (tests n k).mp ((paper_iff ha hb).mp h)
  exact ⟨mode,k,c,e,d,f,rows⟩

theorem coordinate_bounds (hu : 0<u) (hv : 0<v) (fw : v≤W) (fh : v≤H)
    (cap : l≤W/u*(H/v)) (f : FiniteFirst W H u v k l c e) :
    c≤W/u*(H/u) ∧ e≤(W/u+1)*(H/u) := by
  have g := ((finite_first hu hv fw fh cap).mp f).2
  exact ⟨g.left.zero hu,g.right.zero hu⟩

theorem strict_gap :
    PaperPasses 37 30 3 8 46 18 ∧ ¬RealPacks 37 30 3 8 46 := by
  exact ⟨(paper_iff (by decide) (by decide)).mpr
    ⟨by decide,by decide,by decide,Gap.three,Gap.eight⟩,Gap.no_46⟩

def RealLayout (W H a b : ℕ) {n : ℕ} (o : Fin n → Bool) : Prop :=
  ∃ x y : Fin n → ℝ, Fits (fun k : ℤ => (k:ℝ)) (fun u k => u+(k:ℝ))
    W H (fun i => (size a b (o i):ℤ)) (fun i => (size b a (o i):ℤ)) x y

private theorem keep_labels (h : RealLayout W H a b o) :
    Oriented W H a b b a o := by
  let w := fun i => (size a b (o i):ℤ)
  let t := fun i => (size b a (o i):ℤ)
  obtain ⟨x,y,pack⟩ := (real_packing_iff_integer W H w t).mp h
  change (∀ i, 0 ≤ x i ∧ 0 ≤ y i ∧ x i+w i ≤ (W:ℤ) ∧ y i+t i ≤ (H:ℤ)) ∧
    (∀ i j, i ≠ j → x i+w i ≤ x j ∨ x j+w j ≤ x i ∨
      y i+t i ≤ y j ∨ y j+t j ≤ y i) at pack
  refine ⟨fun i => (x i).toNat, fun i => (y i).toNat,?_,?_⟩
  · intro i
    have a := pack.1 i
    dsimp only [w,t] at a ⊢
    omega
  · intro i j ne
    have p := pack.1 i
    have q := pack.1 j
    have d := pack.2 i j ne
    dsimp only [w,t] at p q d ⊢
    omega

theorem actual_split (ha : 0<a) (hb : 0<b) (h : RealLayout W H a b o) :
    PaperPasses W H a b n (PalletLoading.Support.count o false) := by
  have p := keep_labels h
  let q := fun i => !(o i)
  have exchange (a b : ℕ) (i) : size a b (q i)=size b a (o i) := by
    unfold q
    cases o i <;> rfl
  have turned : Oriented W H b a a b q := by
    obtain ⟨x,y,fit,sep⟩ := p
    refine ⟨x,y,?_,?_⟩
    · simp only [exchange]
      exact fit
    · simp only [exchange]
      exact sep
  have counts (r : Bool) : PalletLoading.Support.count q r =
      PalletLoading.Support.count o (!r) := by
    unfold PalletLoading.Support.count
    refine sum_congr rfl fun i _ => ?_
    unfold q
    cases r <;> cases o i <;> rfl
  have F := table_of_oriented ha hb p
  have G := table_of_oriented hb ha turned
  simp only [counts,Bool.not_false,Bool.not_true] at G
  obtain ⟨c,d⟩ := (all_modular ha hb F G).caps ha hb
  have t := PalletLoading.Support.split o
  apply (paper_iff ha hb).mpr
  unfold Passes
  rw [show n-PalletLoading.Support.count o false=PalletLoading.Support.count o true by omega]
  exact ⟨by omega,c,d,(real_iff ha hb).mpr F,(real_iff hb ha).mpr G⟩

open PalletLoading.Support.Sampling.Certificates

def Obstructions (W H a b n j r J R : ℕ) : Prop :=
  ∃ T : Fin 3 → Finset Item, (∑ i, (T i).card)≤96 ∧
    ∀ i, Branch.Obstruction ⟨W,H,a,b,n,j,r,J,R,i⟩ (T i)

theorem paper_certificate (ha : 0<a) (hb : 0<b) (aw : a≤W) (ah : a≤H)
    (bw : b≤W) (bh : b≤H) :
    ∃ j r J R : ℕ, j≤W/b ∧ r≤H/b ∧ J≤H/a ∧ R≤W/a ∧
      ∀ n, ((¬∃ k, PaperPasses W H a b n k) ↔ Obstructions W H a b n j r J R) ∧
        (Obstructions W H a b n j r J R → ¬RealPacks W H a b n) := by
  obtain ⟨j,r,J,R,x,y,X,Y,cert⟩ := certificate ha hb aw ah bw bh
  refine ⟨j,r,J,R,x,y,X,Y,fun n => ?_⟩
  have h : (∃ k, PaperPasses W H a b n k) ↔ ∃ k, Passes W H a b n k :=
    exists_congr fun _ => paper_iff ha hb
  have e := (not_congr h).trans (cert n)
  exact ⟨e,fun z pack => e.mpr z (necessary ha hb pack)⟩

open PalletLoading.Grids PalletLoading.Lines
private def dominoes : List Box := [⟨0,0,2,3⟩,⟨2,0,1,2⟩]

/-- The existential slopes cannot be replaced by externally supplied
guesses checked only against the four numerical upper bounds. -/
theorem bounded_guesses_fail :
    RealPacks 3 3 1 2 4 ∧
      ∃ j r J R : ℕ, j≤3/2 ∧ r≤3/2 ∧ J≤3/1 ∧ R≤3/1 ∧
        Obstructions 3 3 1 2 4 j r J R := by
  have cert : Cert 3 3 1 2 2 (4*(1*2)) := by
    apply Samples.list_cert dominoes
    · simp [dominoes,Aligned]
    · simp [dominoes,Within]
    · simp [dominoes,List.pairwise_cons,Apart]
  refine ⟨cert.sound (by decide) (by decide),0,0,0,0,by decide,by decide,
    by decide,by decide,fun _ => ∅,by simp,?_⟩
  intro i
  refine ⟨empty_subset _,by simp,?_⟩
  intro x h
  have a := h.2.1
  have b := h.2.2.1
  change x 0≤3/2*(3/1) at a
  change 4-x 0≤3/1*(3/2) at b
  norm_num at a b
  have bad := h.2.2.2.1
  change PalletLoading.Support.Sampling.Certificates.guard 3 3 1 0 0
    (x 0) (4-x 0) (x 1) (x 2) _ at bad
  unfold PalletLoading.Support.Sampling.Certificates.guard at bad
  split at bad <;> omega

private def pinwheel : List Box :=
  [⟨0,0,3,2⟩,⟨3,0,2,3⟩,⟨2,3,3,2⟩,⟨0,2,2,3⟩]

private theorem small_split {k l c e : ℕ} (total : k+l=8) (low : k≤3)
    (test : FiniteFirst 5 5 3 1 k l c e) : False := by
  have we : wall 5 3 1 3 1=5 := by
    apply le_antisymm
    · exact (wall_le_iff (by decide) (by decide)).mpr (fun _ _ h => h)
    · have h := ((wall_le_iff (W:=5) (a:=3) (b:=1) (c:=3) (d:=1)
        (by decide) (by decide)).mp le_rfl) 0 5 (by decide)
      simpa using h
  have a := test.2.1 3 1 (by decide) (by decide) (by decide)
  have b := test.2.2.1 3 1 (by decide) (by decide) (by decide)
  have d := test.2.2.2 3 1 (by decide) (by decide) (by decide) (by rw [we]; decide)
  unfold Row at d
  rw [we] at a b d
  norm_num at a b d
  have s := test.1
  omega

/-- Even slopes satisfying the elementary lower and upper numerical bounds
can be wrong if they do not come from the correct active fitting pairs. -/
theorem positive_guesses_fail :
    RealPacks 5 5 1 3 8 ∧
      ∃ j r J R : ℕ, j≤5/3 ∧ r≤5/3 ∧ J≤5/1 ∧ R≤5/1 ∧
        5<2*j*3 ∧ 5<2*r*3 ∧ 5<2*J ∧ 5<2*R ∧
        Obstructions 5 5 1 3 8 j r J R := by
  have cert : Cert 5 5 1 3 4 (8*(1*3)) := by
    apply Samples.list_cert pinwheel
    · simp [pinwheel,Aligned]
    · simp [pinwheel,Within]
    · simp [pinwheel,List.pairwise_cons,Apart]
  refine ⟨cert.sound (by decide) (by decide),1,1,3,3,by decide,by decide,
    by decide,by decide,by decide,by decide,by decide,by decide,?_⟩
  let B (i : Fin 3) : Branch := ⟨5,5,1,3,8,1,1,3,3,i⟩
  have pick (i : Fin 3) : ∃ T, (B i).Obstruction T := by
    apply (B i).core.mp
    rintro ⟨k,c,e,d,f,fit⟩
    have hi : k≤8 := fit.1
    have g : Side 5 5 3 1 3 3 k (8-k) d f (choices (5/1*1) (5/3*3) i).2 :=
      fit.2.2.2.2
    unfold Side at g
    split at g
    · have low := g.1
      norm_num at low
      exact small_split (by omega) low g.2
    · have low := g.2.1
      norm_num at low
      exact small_split (by omega) (by omega) g.2.2
  choose T witness using pick
  refine ⟨T,?_,witness⟩
  calc
    _ ≤ ∑ _i : Fin 3, (32:ℕ) := sum_le_sum fun i _ => (witness i).2.1
    _ = 96 := by simp

/-- In the paper's fractional section, even the entries may be real. -/
def RealEntryDemand (W u v k : ℕ) (C : ℕ → ℝ) : Prop :=
  ∀ (z : ℝ) (p : ℕ) (t : ℝ), 0≤z → 0≤t → t<1 →
    Least W u v z ((p:ℝ)+t) → k*z≤(1-t)*C p+t*C (p+1)

def RealEntryTable (W H u v k l : ℕ) : Prop :=
  ∃ C D : ℕ → ℝ,
    (∀ p q : ℕ, W/u≤p → H/u≤q → C p+D q≤(p:ℝ)*q) ∧
    RealEntryDemand W u v k C ∧ RealEntryDemand H u v l D

private theorem real_entry_row {C : ℕ → ℝ} (h : RealEntryDemand W u v k C)
    (hu : 0<u) (hv : 0<v) (m z p r : ℕ) (hm : 0<m)
    (ep : wall W u v m z/m=p) (er : wall W u v m z%m=r) :
    (k:ℝ)*z≤((m:ℝ)-r)*C p+r*C (p+1) := by
  have mp : (0:ℝ)<m := by exact_mod_cast hm
  have hr : r<m := er ▸ Nat.mod_lt (wall W u v m z) hm
  have g := rational_least (W:=W) hu hv hm z
  dsimp only at g
  rw [ep,er] at g
  have demand := h ((z:ℝ)/m) p ((r:ℝ)/m) (div_nonneg (Nat.cast_nonneg _) mp.le)
    (div_nonneg (Nat.cast_nonneg _) mp.le)
    ((div_lt_one mp).mpr (by exact_mod_cast hr)) g
  have f := mul_le_mul_of_nonneg_right demand mp.le
  rw [mul_assoc,div_mul_cancel₀ _ mp.ne',add_mul,mul_right_comm _ (C p),
    mul_right_comm _ (C (p+1)),sub_mul,one_mul,div_mul_cancel₀ _ mp.ne'] at f
  exact f

/-- A contradiction even after allowing negative real entries. -/
theorem rectangle_real_conflict : ¬RealEntryTable 214 116 11 17 104 28 := by
  rintro ⟨C,D,cross,X,Y⟩
  have a := real_entry_row X (by decide) (by decide) 1 2 24 0
    (by decide) (by decide) (by decide)
  have b := real_entry_row X (by decide) (by decide) 2 3 19 0
    (by decide) (by decide) (by decide)
  have r := real_entry_row Y (by decide) (by decide) 5 8 10 3
    (by decide) (by decide) (by decide)
  have f := cross 24 10 (by decide) (by decide)
  have g := cross 19 11 (by decide) (by decide)
  norm_num at a b r f g
  apply Rectangle.fractional_conflict (x:=C 24) (y:=C 19) (c:=D 10) (e:=D 11)
  · linarith only [a]
  · linarith only [b]
  · linarith only [f]
  · linarith only [g]
  · linarith only [r]

theorem validated_sparse_iff {j r J R : ℕ} (v : Certificates.Valid W H a b j r J R) :
    (¬∃ k, PaperPasses W H a b n k) ↔ ∃ T, Sparse W H a b n j r J R T := by
  have h : (∃ k, PaperPasses W H a b n k) ↔ ∃ k, Passes W H a b n k :=
    exists_congr fun _ => paper_iff v.ha v.hb
  exact (not_congr h).trans v.sparse_iff

/-- The validated predicate blocks the false conclusion in the 5 by 5 case.
Sparse on its own would admit a certificate even with positive guesses. -/
theorem sparse_requires_valid :
    RealPacks 5 5 1 3 8 ∧
      ∃ j r J R : ℕ, 0<j ∧ 0<r ∧ 0<J ∧ 0<R ∧
        (∃ T, Sparse 5 5 1 3 8 j r J R T) ∧ ¬Certificates.Valid 5 5 1 3 j r J R := by
  obtain ⟨pack,j,r,J,R,_,_,_,_,h₁,h₂,h₃,h₄,T,size,block⟩ := positive_guesses_fail
  have witness : Sparse 5 5 1 3 8 j r J R T := by
    refine ⟨size,?_⟩
    intro i
    obtain ⟨sub,bound,fail⟩ := block i
    exact ⟨sub,bound,fun x ok => fail x ok.1⟩
  exact ⟨pack,j,r,J,R,by omega,by omega,by omega,by omega,
    ⟨T,witness⟩,fun v => sparse_sound v witness pack⟩

#print axioms exact_wall_iff
#print axioms paper_iff
#print axioms necessary
#print axioms paper_systems
#print axioms coordinate_bounds
#print axioms strict_gap
#print axioms actual_split
#print axioms paper_certificate
#print axioms bounded_guesses_fail
#print axioms positive_guesses_fail
#print axioms rectangle_real_conflict
#print axioms validated_sparse_iff
#print axioms sparse_requires_valid
end SampleReview
