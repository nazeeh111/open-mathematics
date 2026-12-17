import Direct.DepthSplit

/-! A fresh selector and disjoint copies of child inputs give
three disjoint types of primes. Both polarities use the same construction. -/

open Finset UniformBarrier Direct.Oracle
open scoped Classical
noncomputable section
namespace Direct.Primes.Depth.Selector

set_option maxHeartbeats 1800000

open Direct.Primes.Flow (demand)
variable {I : Type} {f : Bool → Fn I} {b c : Bool}
  {P S T : Finset I} {x y : Input I} {d : ℕ}

abbrev Place (I : Type) := Option (Bool × I)

def loc (c : Bool) (i : I) : Place I := some (c,i)
def side (w : Input (Place I)) (c : Bool) : Input I := fun i => w (loc c i)
def slot (w : Bool → Input I) (c : Bool) : Input (Place I)
  | none => c
  | some (b,i) => w b i

def mux (f : Bool → Fn I) : Fn (Place I) :=
  fun w => f (w none) (side w (w none))

theorem on_slot (w : Bool → Input I) (c : Bool) (f : Bool → Fn I) :
    mux f (slot w c) = f c (w c) := rfl

theorem avoid_branch (g : Avoid (f c) b) : Avoid (mux f) b := by
  obtain ⟨w,h⟩ := g
  exact ⟨slot (fun _ => w) c,h⟩

def rename (c : Bool) : UniformBarrier.Tree I → UniformBarrier.Tree (Place I)
  | .leaf b => .leaf b
  | .ask i l r => .ask (loc c i) (rename c l) (rename c r)

theorem depth (t : UniformBarrier.Tree I) (c : Bool) : height (rename c t) = height t := by
  induction t with
  | leaf => rfl
  | ask i L R l r => rw [rename,height,height,l,r]

theorem evaluate (t : UniformBarrier.Tree I) (c : Bool) (w : Input (Place I)) :
    (rename c t).run w = t.run (side w c) := by
  induction t with
  | leaf => rfl
  | ask i L R l r => simp only [rename,UniformBarrier.Tree.run,l,r,side]

theorem combine (h : ∀ c, Realized d (f c)) : Realized (d+1) (mux f) := by
  obtain ⟨l,cl,el⟩ := h false
  obtain ⟨r,cr,er⟩ := h true
  refine ⟨.ask none (rename false l) (rename true r),?_,?_⟩
  · rw [height,depth,depth];omega
  funext w
  rw [UniformBarrier.Tree.run,evaluate,evaluate,el,er,mux]
  cases w none <;> rfl

theorem loc_inj (c : Bool) : Function.Injective (loc (I := I) c) := by
  intro i j e
  simpa [loc] using e

variable [DecidableEq I]

theorem none_out (P : Finset I) (c : Bool) : none ∉ P.image (loc c) := by simp [loc]

theorem member {i : I} : loc b i ∈ P.image (loc c) ↔ b = c ∧ i ∈ P := by
  simp only [mem_image,loc,Option.some.injEq,Prod.mk.injEq]
  constructor
  · rintro ⟨j,hj,rfl,rfl⟩
    exact ⟨rfl,hj⟩
  rintro ⟨e,m⟩
  exact ⟨i,m,e.symm,rfl⟩

/-- The chosen child is protected by the root pin. -/
theorem with_root (t : tagged (f c) b P x) (op : Avoid (f (!c)) b) :
    tagged (mux f) b (insert none (P.image (loc c))) (slot (fun _ => x) c) := by
  let T := insert none (P.image (loc c))
  let v := slot (fun _ => x) c
  have force : demand (mux f) b T v := by
    intro z agree
    have bit : z none = c := agree _ (mem_insert_self _ _)
    rw [mux,bit]
    exact t.demands _ (fun i hi => agree _ (mem_insert_of_mem
      (mem_image.mpr ⟨i,hi,rfl⟩)))
  refine ⟨⟨force.mono,?_⟩,t.2⟩
  intro S sub mono
  have use : demand (mux f) b S v := fun z e => (mono _ e).trans t.2
  have fixed : none ∈ S := by
    by_contra no
    obtain ⟨y,h⟩ := op
    let w : Bool → Input I := Function.update (fun _ => x) (!c) y
    have ne : c ≠ (!c) := by cases c <;> decide
    have e : Agrees S (slot w (!c)) v := by
      intro j hj
      rcases mem_insert.mp (sub hj) with rfl|mem
      · contradiction
      obtain ⟨i,_,rfl⟩ := mem_image.mp mem
      change w c i = x i
      simp [w,ne]
    have out := use _ e
    rw [on_slot] at out
    exact h (by simpa [w] using out)
  let U := P.filter fun i => loc c i ∈ S
  have suff : demand (f c) b U x := by
    intro z a
    apply use (slot (fun _ => z) c)
    intro w hw
    rcases mem_insert.mp (sub hw) with rfl|mem
    · rfl
    obtain ⟨i,hm,rfl⟩ := mem_image.mp mem
    exact a i (mem_filter.mpr ⟨hm,hw⟩)
  have req := t.remove (filter_subset _ _) suff
  apply insert_subset fixed
  intro j hj
  obtain ⟨i,hm,rfl⟩ := mem_image.mp hj
  exact (mem_filter.mp (req hm)).2

def combo (P : Bool → Finset I) :=
  (P false).image (loc false) ∪ (P true).image (loc true)

theorem in_combo {i : I} {S : Bool → Finset I} :
    loc c i ∈ combo S ↔ i ∈ S c := by
  cases c <;> simp only [combo,mem_union,member] <;> simp

theorem absent (S : Bool → Finset I) : none ∉ combo S := by
  simp only [combo,mem_union,none_out,or_self,not_false_eq_true]

theorem combo_length (S : Bool → Finset I) :
    (combo S).card = (S false).card+(S true).card := by
  have dis : Disjoint ((S false).image (loc false)) ((S true).image (loc true)) := by
    apply disjoint_left.mpr
    intro j hj ht
    obtain ⟨i,_,rfl⟩ := mem_image.mp hj
    exact Bool.noConfusion (member.mp ht).1
  rw [combo,card_union_of_disjoint dis,card_image_of_injective _ (loc_inj _),
    card_image_of_injective _ (loc_inj _)]

theorem combined_prime {S : Bool → Finset I} {w : Bool → Input I}
    (t : ∀ c, tagged (f c) b (S c) (w c)) : tagged (mux f) b (combo S) (slot w false) := by
  have force : demand (mux f) b (combo S) (slot w false) := by
    intro z a
    exact (t (z none)).demands (side z (z none)) fun i hi =>
      a _ (in_combo.mpr hi)
  refine ⟨⟨force.mono,?_⟩,(t false).2⟩
  intro R sub mono
  have use : demand (mux f) b R (slot w false) := fun z e => (mono _ e).trans (t false).2
  have full : ∀ c, ∀ i ∈ S c, loc c i ∈ R := by
    intro c
    let U := (S c).filter fun i => loc c i ∈ R
    have suff : demand (f c) b U (w c) := by
      intro z a
      let v := Function.update w c z
      have out : Agrees R (slot v c) (slot w false) := by
        intro j hj
        cases j with
        | none => exact (absent _ (sub hj)).elim
        | some t =>
          obtain ⟨l,i⟩ := t
          change v l i = w l i
          by_cases same : l = c
          · subst l
            simpa only [v,Function.update_self] using
              (show z i = w c i from a i (mem_filter.mpr ⟨in_combo.mp (sub hj),hj⟩))
          simp [v,same]
      simpa only [on_slot,v,Function.update_self] using use _ out
    have must := (t c).remove (filter_subset _ _) suff
    exact fun i hi => (mem_filter.mp (must hi)).2
  intro j hj
  cases j with
  | none => exact (absent _ hj).elim
  | some t =>
    obtain ⟨c,i⟩ := t
    exact full c i (in_combo.mp hj)

end Direct.Primes.Depth.Selector
