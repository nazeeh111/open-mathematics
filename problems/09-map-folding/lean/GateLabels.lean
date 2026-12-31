import GateParity

/-! For every visit, identify equal measurements at the two ends
of the paired gates. There is a swap just when the gates are nested. -/
namespace Ribbon

noncomputable section
open Classical
namespace Zone
variable {q : Zone} {x y z p i j k l a b c d : Nat} {s t : Bool}


def twist (q : Zone) (x y : Nat) := flag (q.above x y) ^^ flag (q.above y x)

def change (t a b : Bool) := if t then b else a

theorem delta_pair (e : q.pair x y) (v : q.visit i j) :
    incident i j x=incident i j y ∧
    q.path i j x=(q.path i j y ^^ (q.twist x y && incident i j y)) ∧
    q.back i j x=(q.back i j y ^^ (q.twist x y && incident i j y)) := by
  have l := e.ne
  have r := Ne.symm l
  have a : ¬ q.above x x := fun g => g.ne rfl
  have b : ¬ q.above y y := fun g => g.ne rfl
  have u : q.pair i j := .inl v
  by_cases c : i=x
  · subst i
    have h := u.unique e
    subst j
    unfold incident path back twist
    rw [no.mpr a,no.mpr b,no.mpr l,no.mpr r,yes.mpr (Eq.refl x),yes.mpr (Eq.refl y)]
    cases flag (q.above x y) <;> cases flag (q.above y x) <;> decide
  by_cases d : i=y
  · subst i
    have h := u.unique e.rev
    subst j
    unfold incident path back twist
    rw [no.mpr a,no.mpr b,no.mpr l,no.mpr r,yes.mpr (Eq.refl x),yes.mpr (Eq.refl y)]
    cases flag (q.above x y) <;> cases flag (q.above y x) <;> decide
  have s : j≠x := fun z => d ((z ▸ u.rev : q.pair x i).unique e)
  have t : j≠y := fun z => c ((z ▸ u.rev : q.pair y i).unique e.rev)
  unfold incident
  rw [no.mpr c,no.mpr d,no.mpr s,no.mpr t,path_eq e v c d,back_eq e v c d]
  simp

private theorem swapBits {a b c d t : Bool} (h : a=b) (e : c=(d ^^ (t && b))) :
    c = change t d (d ^^ b) ∧ (c ^^ a) = change t (d ^^ b) d := by
  subst a;subst c
  cases b <;> cases d <;> cases t <;> decide

theorem matchPair (e : q.pair x y) (v : q.visit i j) :
    q.mark i j x = change (q.twist x y) (q.mark i j y) (q.mark i j (q.parent y)) ∧
    q.mark i j (q.parent x) = change (q.twist x y) (q.mark i j (q.parent y)) (q.mark i j y) ∧
    q.back i j x = change (q.twist x y) (q.back i j y) (q.down i j y) ∧
    q.down i j x = change (q.twist x y) (q.down i j y) (q.back i j y) := by
  obtain ⟨a,b,c⟩ := delta_pair e v
  rw [mark_parent e.gate v,mark_parent e.rev.gate v,mark_path,mark_path,down_back,down_back]
  exact ⟨(swapBits a b).2,(swapBits a b).1,swapBits a c⟩

abbrev Label := Nat → Nat → Bool
def label (q : Zone) (x : Nat) : Label :=
  fun i j => flag (q.visit i j) && q.mark i j x

theorem label_read (v : q.visit i j) (x : Nat) : q.label x i j = q.mark i j x := by
  unfold label;rw [yes.mpr v,Bool.true_and]

theorem label_eq {f g : Label} (q : Zone) (a : ∀ i j, ¬ q.visit i j → f i j=false)
    (b : ∀ i j, ¬ q.visit i j → g i j=false)
    (c : ∀ i j, q.visit i j → f i j=g i j) : f=g := by
  funext i j
  by_cases v : q.visit i j
  · exact c i j v
  rw [a i j v,b i j v]

abbrev blank : Label := fun _ _ => false
theorem label_off (q : Zone) (x i j : Nat) (d : ¬q.visit i j) : q.label x i j=false := by
  unfold label;rw [no.mpr d];rfl

theorem root_label (q : Zone) : q.label q.n=blank := by
  apply label_eq q (q.label_off _) (by intros;rfl)
  intro i j v
  rw [label_read v]
  unfold mark
  have a : ¬q.weak i q.n :=
    fun d => d.elim (Nat.ne_of_lt v.left.lt) (fun t => q.noRoot t.bot)
  have b : ¬q.weak j q.n :=
    fun d => d.elim (Nat.ne_of_lt v.right.lt) (fun t => q.noRoot t.bot)
  rw [no.mpr a,no.mpr b];rfl

theorem unpaired (g : q.gate x) (h : ¬∃ y, q.pair x y) (v : q.visit i j) :
    q.mark i j x=q.mark i j (q.parent x) ∧ q.back i j x=q.down i j x := by
  have u : q.pair i j := .inl v
  have a : i≠x := fun z => h ⟨j,z ▸ u⟩
  have b : j≠x := fun z => h ⟨i,z ▸ u.rev⟩
  rw [mark_parent g v,mark_path,down_back]
  simp only [incident,no.mpr a,no.mpr b,Bool.xor_false,and_self]

theorem aloneLabel (g : q.gate x) (h : ¬∃ y, q.pair x y) :
    q.label x=q.label (q.parent x) := by
  apply label_eq q (q.label_off _) (q.label_off _)
  intro i j v
  rw [label_read v,label_read v]
  exact (unpaired g h v).1

theorem straightLabel (e : q.pair x y) (d : q.twist x y=false) :
    q.label x=q.label y ∧ q.label (q.parent x)=q.label (q.parent y) := by
  constructor <;> apply label_eq q (q.label_off _) (q.label_off _) <;>
    intro i j v <;> rw [label_read v,label_read v]
  · simpa [d,change] using (matchPair e v).1
  simpa [d,change] using (matchPair e v).2.1

theorem crossedLabel (e : q.pair x y) (d : q.twist x y=true) :
    q.label x=q.label (q.parent y) ∧ q.label (q.parent x)=q.label y := by
  constructor <;> apply label_eq q (q.label_off _) (q.label_off _) <;>
    intro i j v <;> rw [label_read v,label_read v]
  · simpa [d,change] using (matchPair e v).1
  simpa [d,change] using (matchPair e v).2.1

#print axioms matchPair

end Zone
end

end Ribbon
