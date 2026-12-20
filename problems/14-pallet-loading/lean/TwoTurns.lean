import ThreeSquares
import Normalize
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Two successive exchanges. The unused area is b+3. -/
namespace PalletLoading.TwoTurns
open Finset Lines Samples Grids

private def layout (b t : ℕ) : List Box :=
  [⟨0,0,2*b,b+1⟩, ⟨2*b+1,b,b+t,b+1⟩,
   ⟨0,b+1,b,2*(b+1)⟩, ⟨b+1,2*b+1,2*b+t,2*(b+1)⟩,
   ⟨0,3*(b+1),b+1,b⟩, ⟨b,b+1,b+1,b⟩, ⟨2*b,0,b+1+t,b⟩]

private theorem upper {W H a b n : ℕ} (h : RealPacks W H a b n) :
    n*(a*b) ≤ W*H := by
  obtain ⟨B,g⟩ := integer_boxes h
  have eq : (cover B).card = n*(a*b) := by
    unfold cover
    rw [card_biUnion (by intro i _ j _ ne; exact g.sep i j ne)]
    have e (i : Fin n) : (B i).cells.card = a*b := by
      rw [Box.size]
      rcases g.dir i with ⟨p,q⟩|⟨p,q⟩ <;> simp [p,q,Nat.mul_comm]
    simp [e]
  have m := card_le_card g.sub
  rw [eq,Box.size] at m
  exact m

private theorem aligned (a b t : ℕ) (h : a ∣ b+1) (p : a ∣ t) (q : b ∣ t) :
    ∀ z ∈ layout b t, Aligned a b z := by
  have w : b ∣ 2*b := dvd_mul_left _ _
  have v : a ∣ 2*(b+1) := dvd_mul_of_dvd_right h _
  simp only [layout,List.mem_cons,List.not_mem_nil,or_false]
  rintro _ (rfl|rfl|rfl|rfl|rfl|rfl|rfl)
  · exact .inr ⟨w,h⟩
  · exact .inr ⟨dvd_add (dvd_refl _) q,h⟩
  · exact .inr ⟨dvd_refl _,v⟩
  · exact .inr ⟨dvd_add w q,v⟩
  · exact .inl ⟨h,dvd_refl _⟩
  · exact .inl ⟨h,dvd_refl _⟩
  · exact .inl ⟨dvd_add h p,dvd_refl _⟩

set_option maxHeartbeats 1600000 in
private theorem lower {a b d : ℕ} (ha : 4 ≤ a) (hb : a < b) (hd : a*d=b+1) (j : ℕ) :
    RealPacks (3*b+1+a*b*j) (4*b+3) a b (12*d+(4*b+3)*j) := by
  let t := a*b*j
  have p : a ∣ t := dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  have q : b ∣ t := dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  have ins : ∀ z ∈ layout b t, Within (3*b+1+t) (4*b+3) z := by
    simp [layout,Within]
    omega
  have sep : (layout b t).Pairwise Apart := by
    simp [layout,List.pairwise_cons,Apart]
    omega
  have c := list_cert _ (aligned a b t ⟨d,hd.symm⟩ p q) ins sep
  have count : ((layout b t).map Weight).sum = (12*d+(4*b+3)*j)*(a*b) := by
    simp only [layout,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Weight,t]
    calc
      _ = 12*(b+1)*b+(4*b+3)*j*(a*b) := by ring
      _ = _ := by rw [← hd]; ring
  rw [count] at c
  exact c.sound (by omega) (by omega)

theorem sharp {a b d : ℕ} (ha : 4 ≤ a) (hb : a < b) (hd : a*d=b+1) (j n : ℕ) :
    RealPacks (3*b+1+a*b*j) (4*b+3) a b n ↔ n ≤ 12*d+(4*b+3)*j := by
  refine ⟨fun h => ?_, fun u => restrict (lower ha hb hd j) u⟩
  have eq : (3*b+1+a*b*j)*(4*b+3) = (12*d+(4*b+3)*j)*(a*b)+(b+3) := by
    calc
      _ = (12*(b+1)*b+(4*b+3)*j*(a*b))+(b+3) := by ring
      _ = _ := by rw [← hd]; ring
  have gap : b+3 < a*b := by
    have := Nat.mul_le_mul_right b ha
    omega
  have hx := upper h
  rw [eq] at hx
  by_contra! lt
  have := Nat.mul_le_mul_right (a*b) lt
  rw [Nat.succ_mul] at this
  omega

/-- Both wall divisions may have nonzero remainders. -/
theorem original (A B u v n a b d j g : ℕ) (hg : 0 < g) (du : g ∣ u) (dv : g ∣ v)
    (da : u/g=a) (db : v/g=b) (ha : 4 ≤ a) (hb : a < b) (hd : a*d=b+1)
    (w : A/g=3*b+1+a*b*j) (h : B/g=4*b+3) :
    RealPacks A B u v n ↔ n ≤ 12*d+(4*b+3)*j := by
  rw [normalize_factor hg du dv,da,db,w,h]
  exact sharp ha hb hd j n

#print axioms sharp
#print axioms original
end PalletLoading.TwoTurns
