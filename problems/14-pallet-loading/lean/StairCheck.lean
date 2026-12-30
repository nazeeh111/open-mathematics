import StairCollision
import StairSum
import StairReal

/-! A reflected verifier for a list of repeated grids. Only the
certificate records and pairs of records are enumerated. The proof
expands the records and reindexes the result by a finite type. -/

namespace PalletLoading.Support.Sampling.Profile.Runs
open Finset AxisChange Fifteen Progression Stairs

def check (W H a b k l : ℕ) {m : ℕ} (R : Fin m → Run) : Bool :=
  decide (0<a ∧ 0<b ∧
    (∀ i, (R i).check W H a b=true) ∧
    (∀ i j, i≠j → collide a b (R i) (R j)=false) ∧
    (∑ i, (R i).twice false)=2*(k:ℤ) ∧
    (∑ i, (R i).twice true)=2*(l:ℤ))

variable {m W H a b k l : ℕ} {R : Fin m → Run}

private theorem pairwise (hb : 0<b) (good : ∀ z, (R z).check W H a b=true)
    (no : ∀ i j, i≠j → collide a b (R i) (R j)=false)
    (x y : Σ z, Fin (R z).times) (ne : x≠y) :
    Apart a b (expand R b x) (expand R b y) := by
  obtain ⟨i,u⟩ := x
  obtain ⟨j,v⟩ := y
  have low : ValidIndex (R i) u.val := (R i).valid u
  have high : ValidIndex (R j) v.val := (R j).valid v
  apply separate (good i) (good j) low high
  by_cases same : i=j
  · subst j
    apply self (good i) low high
    intro e
    have eq : u=v := Fin.ext (by exact_mod_cast e)
    exact ne (by rw [eq])
  · intro crossed
    have h := (collide_iff hb (good i) (good j)).mpr ⟨_,_,low,high,crossed⟩
    rw [no i j same] at h
    contradiction

theorem checked_grids (h : check W H a b k l R=true) :
    RealGrids W H a b k l (∑ i, (R i).times) := by
  rw [check,decide_eq_true_eq] at h
  obtain ⟨_,hb,good,no,x,y⟩ := h
  let I := Σ z, Fin (R z).times
  have card : Fintype.card I=∑ i, (R i).times := by simp [I,Fintype.card_sigma]
  let e := (Fintype.equivFinOfCardEq card).symm
  let G := expand R b
  have sums (t : Bool) : (∑ j, (G (e j)).count t)=(∑ i, (G i).count t) :=
    e.sum_comp (fun i => (G i).count t)
  obtain ⟨X,Y⟩ : (∑ i, (G i).count false)=k ∧ (∑ i, (G i).count true)=l := by
    have X := (total good false).trans x
    have Y := (total good true).trans y
    unfold G
    omega
  apply grids_iff.mpr
  refine ⟨G ∘ e,(sums false).trans X,(sums true).trans Y,?_,?_⟩
  · intro i
    have f := (R (e i).1).valid (e i).2
    exact Run.inside (good _) f.1 f.2
  · exact fun i j ne => pairwise hb good no _ _ (fun z => ne (e.injective z))

theorem sound (h : check W H a b k l R=true) : RealSplit W H a b k l :=
  (checked_grids h).sound

theorem count_sound (h : check W H a b k l R=true) : RealPacks W H a b (k+l) :=
  (sound h).packs

#print axioms checked_grids
#print axioms sound
#print axioms count_sound
end PalletLoading.Support.Sampling.Profile.Runs
