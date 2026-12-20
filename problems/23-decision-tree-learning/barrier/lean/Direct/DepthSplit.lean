import Direct.DepthResidual
import Direct.OracleTree
import Direct.RuleStep

/-! Primes under a split, allowing overlapping variables in the two children. -/

open Finset UniformBarrier Direct.Oracle
open scoped Classical
noncomputable section
namespace Direct.Primes.Depth

set_option maxHeartbeats 1800000

open Direct.Primes.Flow (demand)
variable {I J : Type} [DecidableEq I] {D T S U : Finset I} {f g : Fn I}
  {b c : Bool} {i : I} {x y : Input I} {d : ℕ} {q : ℝ}

def Realized (d : ℕ) (f : Fn I) :=
  ∃ t : UniformBarrier.Tree I, height t ≤ d ∧ t.run = f

def Avoid (f : Fn I) (b : Bool) := ∃ y, f y ≠ b

def tagged (f : Fn I) (b : Bool) (S : Finset I) (x : Input I) :=
  Prime f S x ∧ f x = b

omit [DecidableEq I] in
theorem tagged.demands (t : tagged f b S x) : demand f b S x :=
  fun y h => (t.1.1 y h).trans t.2

omit [DecidableEq I] in
theorem tagged.remove (t : tagged f b S x) (le : T ⊆ S) (m : demand f b T x) :
    S ⊆ T := t.1.2 T le m.mono

omit [DecidableEq I] in
theorem subprime (m : demand f b S x) : ∃ T ⊆ S, tagged f b T x := by
  let A := S.powerset.filter (fun T => demand f b T x)
  have h : S ∈ A := mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),m⟩
  obtain ⟨T,inA,least⟩ := exists_min_image A card ⟨S,h⟩
  obtain ⟨le,t⟩ := mem_filter.mp inA
  have hit : f x = b := m x fun _ _ => rfl
  refine ⟨T,mem_powerset.mp le,⟨t.mono,?_⟩,hit⟩
  intro U sub p
  have h : U ∈ A := mem_filter.mpr ⟨mem_powerset.mpr (sub.trans (mem_powerset.mp le)),
    fun z e => (p _ e).trans hit⟩
  rw [eq_of_subset_of_card_le sub (least _ h)]

theorem reduced (t : UniformBarrier.Tree I) (S : Finset I) (y : Input I) :
    Realized (height t) (pin S y t.run) := by
  induction t with
  | leaf v => exact ⟨.leaf v,le_rfl,rfl⟩
  | ask j l r left right =>
    obtain ⟨L,cl,el⟩ := left
    obtain ⟨R,cr,er⟩ := right
    by_cases mem : j ∈ S
    · cases bit : y j with
      | true =>
        refine ⟨R,by rw [height];omega,?_⟩
        funext z
        simp only [er,pin,UniformBarrier.Tree.run,fixBits,if_pos mem,bit,if_true]
      | false =>
        refine ⟨L,by rw [height];omega,?_⟩
        funext z
        simp only [el,pin,UniformBarrier.Tree.run,fixBits,if_pos mem,bit,Bool.false_eq_true,if_false]
    refine ⟨.ask j L R,?_,?_⟩
    · simp only [height]; omega
    funext z
    simp only [UniformBarrier.Tree.run,el,er,pin,fixBits,if_neg mem]

theorem Realized.restrict (c : Realized d f) (S : Finset I) (y : Input I) :
    Realized d (pin S y f) := by
  obtain ⟨T,h,rfl⟩ := c
  obtain ⟨R,hr,e⟩ := reduced T S y
  exact ⟨R,hr.trans h,e⟩

theorem descend {L R : UniformBarrier.Tree I}
    (h : height (.ask i L R) ≤ d+1) (c : Bool) :
    Realized d (step (UniformBarrier.Tree.ask i L R).run i c) := by
  rw [height] at h
  cases c
  · have e : Realized d L.run := ⟨L,by omega,rfl⟩
    convert e.restrict {i} (fun _ => false) using 1
    funext z
    simp [step,pin,UniformBarrier.Tree.run,fixBits]
  have e : Realized d R.run := ⟨R,by omega,rfl⟩
  convert e.restrict {i} (fun _ => true) using 1
  funext z
  simp [step,pin,UniformBarrier.Tree.run,fixBits]

theorem drop_root (t : tagged f b S x) (ok : i ∈ S → x i = c) :
    demand (step f i c) b (S.erase i) x := by
  intro z e
  apply t.demands
  intro j hj
  by_cases eq : j = i
  · subst j; simp [fixBits,ok hj]
  exact (if_neg (by simpa using eq : j ∉ ({i} : Finset I))).trans
    (e j (mem_erase.mpr ⟨eq,hj⟩))

theorem fuse (left : demand (step f i c) b S x)
    (right : demand (step f i (!c)) b T x) : demand f b (S ∪ T) x := by
  intro z e
  by_cases eq : z i = c
  · rw [← step_same (f := f) eq]
    exact left z (fun j hj => e j (mem_union_left _ hj))
  have opposite := (show ∀ x y : Bool, x ≠ y → x = (!y) by decide) _ _ eq
  rw [← step_same (f := f) opposite]
  exact right z (fun j hj => e j (mem_union_right _ hj))

theorem add_root (sub : T ⊆ S.erase i) (mem : i ∈ S) (bit : x i = c)
    (left : demand (step f i c) b T x) (t : tagged f b S x) :
    S = insert i T := by
  have le := insert_subset mem (sub.trans (erase_subset _ _))
  apply Subset.antisymm _ le
  apply t.remove le
  intro z e
  have eq := (e i (mem_insert_self _ _)).trans bit
  rw [← step_same (f := f) eq]
  exact left _ fun j hj => e j (mem_insert_of_mem hj)

theorem pin_up (matchQ : Agrees T x y) (t : demand (pin T y g) b U x) :
    demand g b (T ∪ U) x := by
  intro z e
  have same : fixBits T y z = z := by
    funext i
    by_cases u : i ∈ T
    · exact (if_pos u).trans ((matchQ i u).symm.trans (e _ (mem_union_left _ u)).symm)
    exact if_neg u
  have p := t z (fun j hj => e j (mem_union_right _ hj))
  rwa [pin,same] at p

theorem remainder (t : tagged f b S x) (skip : i ∉ S)
    (left : demand (step f i c) b T x) (sub : T ⊆ S) (matchQ : Agrees T x y) :
    tagged (pin T y (step f i (!c))) b (S \ T) x := by
  have right := drop_root t (c := !c) (fun h => (skip h).elim)
  rw [erase_eq_of_not_mem skip] at right
  have rem : demand (pin T y (step f i (!c))) b (S \ T) x :=
    right.restrict ⟨sub,matchQ⟩
  have value := rem x (fun _ _ => rfl)
  refine ⟨⟨rem.mono,?_⟩,value⟩
  intro U u mono
  have lift := pin_up matchQ (g := step f i (!c)) (b := b) (U := U)
    (fun w h => (mono w h).trans value)
  have both := fuse left lift
  rw [← union_assoc,union_idempotent] at both
  have full := t.remove (union_subset sub (u.trans sdiff_subset)) both
  intro j hj
  obtain ⟨mem,out⟩ := mem_sdiff.mp hj
  exact (mem_union.mp (full mem)).resolve_left out

end Direct.Primes.Depth
