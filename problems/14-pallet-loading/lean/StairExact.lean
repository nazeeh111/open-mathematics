import StairBinary
import StairEight
import StairCut

/-! The exact grid theorem with the full-cut obstruction. No
guillotine dissection with real cuts realizes these splits. -/

namespace PalletLoading.Support.Sampling.Profile.Stairs
open Fifteen Progression

variable {d g q e : ℕ}

theorem sharp (hd : 3≤d) (hq : q<g) (he : 0<e) (step : e≤d-2) (fit : e≤q) :
    let a := (d-1)*g+1
    let b := d*g+1
    let W := d*g*a
    let H := d*b+a
    let l := d^2*q+d*e
    let k := (d+2)*(d-1)*g-(d^2-1)*q-d*e
    Minimum W H a b k l (3*d+2) ∧
    (∀ K, RealSplit W H a b K l → K≤k) ∧
    (∀ n, RealPacks W H a b n ↔ n≤k+l+(g-q)) ∧
    ¬Guillotine W H a b k l ∧
    (e=1 → ∀ K, Guillotine W H a b K l ↔ K<k) := by
  have p : Parameters d g q e := ⟨⟨hd,by omega⟩,he,by omega,hq⟩
  dsimp only
  rw [← p.count.1,← p.count.2]
  refine ⟨p.minimum fit,fun _ h => (p.frontier h).1,p.optimum,p.no_cut,?_⟩
  intro z K
  subst e
  exact p.cut_one

theorem four_slots :
    Minimum 30 26 5 7 9 12 11 ∧
    (∀ K, Guillotine 30 26 5 7 K 12 ↔ K≤8) ∧
    (∀ n, RealPacks 30 26 5 7 n ↔ n≤22) := by
  have p : Parameters 3 2 1 1 := ⟨⟨by decide,by decide⟩,by decide,by decide,by decide⟩
  exact ⟨first_eleven.1,fun K => (p.cut_one (K:=K)).trans (by change K<9 ↔ K≤8; omega),first_eleven.2⟩

theorem sharp_pair {k : ℕ} (room : q<g) (pos : 0<q) (eq : k+9*q+5=12*g) :
    let l := 10*q+5
    Minimum (15*g) 13 3 5 k l 8 ∧
    (∀ K, RealSplit (15*g) 13 3 5 K l ↔ K≤k) ∧
    (∀ K, Guillotine (15*g) 13 3 5 K l ↔ K<k) ∧
    (∀ n, RealPacks (15*g) 13 3 5 n ↔ n≤k+l+(g-q)) := by
  have hg : 0<g := pos.trans room
  dsimp only
  refine ⟨eight_minimum pos room eq,?_,?_,?_⟩
  · intro K
    rw [packing hg (by decide : 5<10)]
    have debt : pack_debt q 5=5 := by simp [pack_debt,pos.ne',show Fifteen.debt 5=5 by rfl]
    rw [debt]
    omega
  · intro K
    rw [guillotine hg (by decide : 5<10),show cut_debt 5=6 by rfl]
    omega
  · intro n
    rw [exact_count hg]
    omega

#print axioms sharp
#print axioms four_slots
#print axioms sharp_pair
end PalletLoading.Support.Sampling.Profile.Stairs
