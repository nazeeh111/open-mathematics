import RAMVerifier

/-! An accepted word starting with enough area must pay for each
of its first i nonempty rows. This argument does not use a witness
format beyond the verifier's own step rule. -/
namespace PalletLoading.Waste.RAM.Lower
open Word Finset Lines
variable {v : List Bool} {w : List Letter} {S : Finset Cell} {n i a b W H K : ℕ}

private theorem volume (ha : 0<a) (hb : 0<b) (s : Letter) (z : Cell) :
    (tile a b z s).w*(tile a b z s).h≤a*b := by
  cases s with
  | tall => exact le_rfl
  | wide => exact le_of_eq (mul_comm _ _)
  | hole => exact Nat.mul_pos ha hb

theorem attempts (ha : 0<a) (hb : 0<b) (count : i≤w.length)
    (room : i*(a*b)≤S.card) (accepted : (Scan.read a b w S n).1=true) :
    32*i*(i+1)*(a*b) ≤ (Scan.read a b w S n).2.steps := by
  induction i generalizing w S n with
  | zero => simp only [mul_zero,zero_mul,Nat.zero_le]
  | succ i ih =>
    cases w with
    | nil => simp at count
    | cons s w =>
      have sub := Nat.le_of_succ_le_succ count
      rw [Scan.read] at accepted ⊢
      split at accepted
      · rename_i pos
        rw [dif_pos pos]
        let p := tile a b (Quick.next S pos) s
        let t := Quick.remove S p
        have area : p.w*p.h≤a*b := volume ha hb s _
        dsimp only at accepted ⊢
        split at accepted
        · rename_i hit
          rw [if_pos hit]
          have e : t.card+p.w*p.h=S.card := hit.2
          have size : i*(a*b)≤t.card := by
            rw [Nat.succ_mul] at room
            omega
          have later := ih (w:=w) (S:=t) (n:=n-cost s) sub size accepted
          change _ ≤64*(S.card+1)+(Scan.read a b w t (n-cost s)).2.steps
          rw [show 32*(i+1)*(i+1+1)*(a*b)=
            64*((i+1)*(a*b))+32*i*(i+1)*(a*b) by ring]
          exact Nat.add_le_add (Nat.mul_le_mul_left _ (room.trans (Nat.le_succ _))) later
        · contradiction
      · contradiction

theorem in_geometry (ha : 0<a) (hb : 0<b) (area : W*H=n*(a*b)+K)
    (ok : (Scan.geometry K w ⟨W,H,a,b,n⟩).1=true) :
    32*n*(n+1)*(a*b) ≤ (Scan.geometry K w ⟨W,H,a,b,n⟩).2.steps := by
  rw [Scan.geometry] at ok ⊢
  dsimp only at ok ⊢
  split
  · rename_i h
    rw [if_pos h] at ok
    have len : n≤w.length := (Nat.le_add_right n K).trans h.2.2.2.symm.le
    have room : n*(a*b)≤(range W ×ˢ range H).card := by
      rw [card_product,card_range,card_range,area]
      exact Nat.le_add_right _ _
    exact (attempts ha hb len room ok).trans (Nat.le_add_left _ _)
  · rename_i h
    rw [if_neg h] at ok
    contradiction

theorem in_scan (ha : 0<a) (hb : 0<b) (area : W*H=n*(a*b)+K)
    (ok : (Scan.check K (.search ⟨W,H,a,b,n⟩) v).1=true) :
    32*n*(n+1)*(a*b) ≤ (Scan.check K (.search ⟨W,H,a,b,n⟩) v).2.steps := by
  unfold Scan.check at ok ⊢
  dsimp only at ok ⊢
  rw [Scan.decode_eq] at ok ⊢
  cases h : parse v with
  | none => rw [h] at ok; contradiction
  | some u =>
    rw [h] at ok
    have q : (Scan.geometry K u ⟨W,H,a,b,n⟩).1=true := ok
    exact (in_geometry ha hb area q).trans (Nat.le_add_left _ _)

#print axioms attempts
#print axioms in_geometry
#print axioms in_scan
end PalletLoading.Waste.RAM.Lower
