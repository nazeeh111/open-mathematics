import Direct.TwinSquare

/-! Two exterior words dispose of every edge leaving the conflicting positions. -/

open Finset
open scoped Classical
noncomputable section
namespace Direct.Twin
set_option maxHeartbeats 480000

variable {I : Type} {E F : I → I → Prop} {i j : I}

/-- The two sets of neighbors refer to the same partial control record. -/
def source (r : I → I → Prop) (a : I) := ∃ c, r a c
def sink (r : I → I → Prop) (a : I) := ∃ c, r c a
def conflict (r : I → I → Prop) (a : I) := source r a ∧ sink r a

/-- At bit false set only the source-only positions high. At bit true
also set all conflicting positions high. -/
def word (r : I → I → Prop) (b : Bool) (a : I) : Bool :=
  decide (source r a ∧ (¬ sink r a ∨ b = true))

theorem shrinks (sub : ∀ a c, F a c → E a c)
    (h : conflict F i) : conflict E i := by
  obtain ⟨⟨a,p⟩,⟨c,q⟩⟩ := h
  exact ⟨⟨a,sub _ _ p⟩,⟨c,sub _ _ q⟩⟩

theorem low_end (e : E i j) : word E false j = false := by
  have s : sink E j := ⟨i,e⟩
  simp [word,s]

theorem high_start (e : E i j) : word E true i = true := by
  have s : source E i := ⟨j,e⟩
  simp [word,s]

theorem low_flip (sub : ∀ a c, F a c → E a c)
    (h : conflict F i) (edge : F i j) :
    word E false i = false ∧ word E false j = false := by
  have s := (shrinks sub h).2
  exact ⟨by simp [word,s],low_end (sub i j edge)⟩

theorem high_flip (sub : ∀ a c, F a c → E a c)
    (h : conflict F j) (edge : F i j) :
    word E true i = true ∧ word E true j = true := by
  have s := (shrinks sub h).1
  exact ⟨high_start (sub i j edge),by simp [word,s]⟩

theorem after_words (edge : E i j)
    (none : ∀ b, word E b i = true → word E b j = false → False) :
    conflict E i ∧ conflict E j := by
  refine ⟨⟨⟨j,edge⟩,?_⟩,⟨?_,⟨i,edge⟩⟩⟩
  · by_contra n
    have s : source E i := ⟨j,edge⟩
    exact none false (by simp [word,s,n]) (low_end edge)
  by_contra n
  exact none true (high_start edge) (by simp [word,n])

end Direct.Twin
