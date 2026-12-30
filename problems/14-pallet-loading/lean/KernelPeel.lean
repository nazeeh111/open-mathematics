import KernelSignal

/-! A long sweep contains a full chunk. Keep the sweep outside that
chunk, moving the suffix left by one full tile-area period. -/

namespace PalletLoading.Waste.Sweep
open Fronts

variable {a b L W H k : ℕ} {u v : Front}

def chunk (a b H : ℕ) := (Relay.Parallel.duration a b H+6)*(a*b)
def threshold (a b H k : ℕ) := (k+1)*chunk a b H

theorem chunk_large (a b H : ℕ) : 6*(a*b)≤chunk a b H :=
  Nat.mul_le_mul_right _ (Nat.le_add_left _ _)

private theorem collapse (ha : 0<a) (ab : a≤b) (cop : a.Coprime b)
    (p : Walk a b L (L+chunk a b H) u v 0)
    (height : u.length=H) (start : ∀ i∈u, i≤L+b)
    (last : ∀ i∈v, L+chunk a b H≤i) :
    Span a b u (back (a*b) v) 0 := by
  have hb := ha.trans_le ab
  have room := chunk_large a b H
  have big := Nat.le_mul_of_pos_left b ha
  have whole := p.grouped ha hb (fun i hi => by have := start i hi; omega) last
  obtain ⟨mid,r,s,sum,first,rest⟩ :=
    p.split (L+2*(a*b)) (by omega) (by omega)
  have rz : r=0 := by omega
  have sz : s=0 := by omega
  subst r s
  have low := first.upper ha ab (by omega) start
  have high := rest.lower (by omega) last
  obtain ⟨A,groups⟩ := first.grouped ha hb (fun i hi => by have := start i hi; omega) high
  obtain ⟨B,complete⟩ := whole
  have space : L+2*(a*b)+(Relay.Parallel.duration a b H+4)*(a*b)≤L+chunk a b H := by
    unfold chunk
    rw [add_mul,add_mul]
    omega
  exact first.span.concat (bridge ha ab cop groups complete rest
    (first.lengths.symm.trans height) low last space)

theorem Walk.shorten (ha : 0<a) (ab : a≤b) (cop : a.Coprime b)
    (p : Walk a b L W u v k) (height : u.length=H)
    (start : ∀ i∈u, i≤L+b) (last : ∀ i∈v, W≤i)
    (long : L+threshold a b H k≤W) :
    Span a b u (back (a*b) v) k := by
  induction k using Nat.strong_induction_on generalizing L u with
  | h k ih =>
    unfold threshold at long
    rw [Nat.succ_mul] at long
    obtain ⟨t,r,s,sum,pre,post⟩ := p.split (L+chunk a b H) (by omega) (by omega)
    have high := post.lower (by omega) last
    rcases Nat.eq_zero_or_pos r with eq|pos
    · subst r
      rw [sum]
      have f := collapse ha ab cop pre height start high
      have q := post.shift (show a*b≤L+chunk a b H by have := chunk_large a b H; omega)
      exact f.next q
    · have bound : L+chunk a b H+threshold a b H s≤W := by
        have t := Nat.mul_le_mul_right (chunk a b H) (show s+1≤k by omega)
        unfold threshold
        omega
      have reach := ih s (by omega) post (pre.lengths.symm.trans height)
        (pre.upper ha ab (by omega) start) bound
      rw [sum]
      exact pre.span.next reach

theorem reduce (ha : 0<a) (ab : a≤b) (cop : a.Coprime b)
    (p : Walk a b 0 W (col 0 H) (col W H) k)
    (long : threshold a b H k≤W) :
    Regions.Build (W-a*b) H a b k := by
  have f := p.shorten ha ab cop (H:=H) (by simp [col])
    (by intro i hi; have := (List.mem_replicate.mp hi).2; omega)
    (by intro i hi; exact (List.mem_replicate.mp hi).2.ge)
    (by simpa using long)
  have eq : back (a*b) (col W H)=col (W-a*b) H := by simp [back,col]
  rw [eq] at f
  exact f.sound

#print axioms Walk.shorten
#print axioms reduce
end PalletLoading.Waste.Sweep
