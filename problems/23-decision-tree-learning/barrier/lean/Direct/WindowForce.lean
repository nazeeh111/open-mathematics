import Direct.Guarded
import Direct.FreshRow
import Direct.Thickness

/-! Force the good output on a row missed by the pivots. For a certificate
we keep every other bit at the original input. For a graph we must allow
all pivots to change and pay for the global exceptional set instead. -/

open Finset UniformBarrier Direct.Slots
open scoped Classical
noncomputable section

namespace Direct.Windows
variable {m k : ℕ} [NeZero (m+m)]
  {r : Rank m} {G : Finset (Extra m)} {f : Input (Wire m) → Prop}

theorem rise (scale : m = 512*k) (keeps : Keeps r G f)
    {x : Input (Wire m)} {i : Side m} (few : (holes (left x) (row i)).card < k)
    (clean : ¬hazard r G x) : f x := by
  have small : 1024*(holes (left x) (row i)).card < m+m := by omega
  have a : rich (left x) i := by unfold rich; omega
  have full := elect (untouched a (fun h => clean (.inl h))) small
  exact keeps x ⟨i,full⟩ (fun h => clean (.inr ⟨⟨i,a⟩,h⟩))

theorem force_inside (scale : m = 512*k) (keeps : Keeps r G f) :
    Covered f (hazard r G) (m+m) ((m+m)*k) := by
  intro S size
  obtain ⟨i,low⟩ := fresh size
  refine ⟨available S i,available_size _ _,fun _ h => (mem_sdiff.mp h).2,?_⟩
  intro x a
  by_cases bad : hazard r G x
  · exact Or.inr bad
  exact Or.inl (rise scale keeps (clean_row low a) bad)

theorem change (scale : m = 512*k) (keeps : Keeps r G f)
    {x : Input (Wire m)} (normal : ¬exceptional r G x)
    (S : Finset (Wire m)) (small : S.card < (m+m)*k) :
    ∃ y, Agrees S y x ∧ f y := by
  obtain ⟨i,h⟩ := fresh small
  obtain ⟨y,matchS,same,aux,unchanged⟩ := patch S i x
  have count := clean_row h same
  have few : 1024*(holes (left y) (row i)).card < m+m := by omega
  have clear : ¬blocked r (left x) i := by
    rintro (⟨j,_,b⟩|⟨A,big,over⟩)
    · exact normal (.inl (.inl ⟨j,b⟩))
    exact normal (.inl (.inr ⟨i,A,big,over⟩))
  refine ⟨y,matchS,keeps y ⟨i,elect (unblocked clear unchanged) few⟩ ?_⟩
  rw [aux]
  exact fun g => normal (.inr g)

def EasyZero {I : Type} (d : ℕ) (f : Input I → Prop) (x : Input I) :=
  ∃ S : Finset I, S.card < d ∧ ∀ y, Agrees S y x → ¬f y

theorem hard_zeros (short : Short r) (pos : 0 < k) (scale : m = 512*k)
    (size : G.card = m) (keeps : Keeps r G f) :
    Rare (EasyZero ((m+m)*k) f) (500*k) := by
  refine (quiet short pos scale size).weaken le_rfl ?_
  rintro x ⟨S,small,zero⟩
  by_contra normal
  obtain ⟨y,a,fy⟩ := change scale keeps normal S small
  exact zero y a fy

end Direct.Windows
