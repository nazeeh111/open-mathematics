import KernelMixed
import KernelRapid

/-! A vacancy-free sweep has two invariant words. For modulus b,
write a fixed inverse of a modulo b copies of the phase for each
individual row. A tile of width b preserves each phase. The other
orientation affects b equal phases and thus has no net effect. This
avoids extracting and matching the persisting tiles at every cut. -/

namespace PalletLoading.Waste.Sweep
open Fronts Relay

variable {a b p k x y n m L W H : ℕ} {u v s t : Front} {A B : Relay.Bands}

private theorem append (h : PhaseEquivalent p u v) (g : PhaseEquivalent p s t) :
    PhaseEquivalent p (u++s) (v++t) := by
  have right (r : Front) : PhaseEquivalent p (u++r) (v++r) := by
    induction h with
    | refl _ => exact .refl _
    | symm _ ih => exact .symm ih
    | trans _ _ ih jh => exact .trans ih jh
    | erase pre post i =>
      simpa only [List.append_assoc] using PhaseEquivalent.erase (period:=p) pre (post++r) i
  have left (r : Front) : PhaseEquivalent p (r++s) (r++t) := by
    induction g with
    | refl _ => exact .refl _
    | symm _ ih => exact .symm ih
    | trans _ _ ih jh => exact .trans ih jh
    | erase pre post i =>
      simpa only [List.append_assoc] using PhaseEquivalent.erase (period:=p) (r++pre) post i
  exact (right s).trans (left v)

def signal (p k : ℕ) (u : Front) : Front :=
  u.flatMap fun i => List.replicate k (i%p)

private theorem constant (p k x h : ℕ) :
    signal p k (col x h) = List.replicate (h*k) (x%p) := by
  induction h with
  | zero => simp [signal,col]
  | succ h ih =>
    simp only [signal,col,List.replicate_succ,List.flatMap_cons] at ih ⊢
    rw [ih,List.replicate_append_replicate,Nat.succ_mul,add_comm k]

private theorem vanishes (p k x : ℕ) : PhaseEquivalent p (signal p k (col x p)) [] := by
  rw [constant]
  simpa using PhaseEquivalent.removeMultiples p 0 k [] [] (x%p)

private theorem single (x : ℕ) (inv : a*k ≡ 1 [MOD b]) :
    PhaseEquivalent b (signal b k (col x a)) [x%b] := by
  rw [constant]
  simpa using PhaseEquivalent.remainderCongruence b (a*k) 1 inv [] [] (x%b)

private theorem fixed (p k x h : ℕ) :
    PhaseEquivalent p (signal p k (col x h)) (signal p k (col (x+p) h)) := by
  rw [constant,constant,Nat.add_mod_right]
  exact .refl _

private theorem surrounds (p k : ℕ) (s t : Front)
    (e : PhaseEquivalent p (signal p k u) (signal p k v)) :
    PhaseEquivalent p (signal p k (s++(u++t))) (signal p k (s++(v++t))) := by
  simpa only [signal,List.flatMap_append] using append
    (PhaseEquivalent.refl (period:=p) (signal p k s))
    (append e (PhaseEquivalent.refl (signal p k t)))

private theorem invariant (path : Walk a b L W u v n) (zero : n=0) (k m : ℕ) :
    PhaseEquivalent b (signal b k u) (signal b k v) ∧
    PhaseEquivalent a (signal a m u) (signal a m v) := by
  induction path with
  | stop => exact ⟨.refl _,.refl _⟩
  | @move L W x w h e n pre post v lo hi kind tail ih =>
    have rest := ih (by omega)
    have loss : e=0 := by omega
    subst e
    cases kind with
    | wid =>
      exact ⟨(surrounds b k pre post (fixed b k x a)).trans rest.1,
        (surrounds a m pre post ((vanishes a m x).trans (vanishes a m (x+b)).symm)).trans rest.2⟩
    | tal =>
      exact ⟨(surrounds b k pre post ((vanishes b k x).trans (vanishes b k (x+a)).symm)).trans rest.1,
        (surrounds a m pre post (fixed a m x b)).trans rest.2⟩

private theorem projections (g : Grouped a b u A) (f : a*k ≡ 1 [MOD b]) (r : b*m ≡ 1 [MOD a]) :
    PhaseEquivalent b (signal b k u) (wides A) ∧ PhaseEquivalent a (signal a m u) (talls A) := by
  induction g with
  | nil => exact ⟨.refl _,.refl _⟩
  | wid i _ ih =>
    simp only [signal,List.flatMap_append,wides,talls]
    exact ⟨append (single i f) ih.1,append (vanishes a m i) ih.2⟩
  | tal i _ ih =>
    simp only [signal,List.flatMap_append,wides,talls]
    exact ⟨append (vanishes b k i) ih.1,append (single i r) ih.2⟩

private theorem inverse (cop : a.Coprime b) : ∃ k, a*k ≡ 1 [MOD b] := by
  let z := Nat.chineseRemainder cop 0 1
  have e : z.val ≡ 0 [MOD a] := z.property.1
  have div : a∣z.val := Nat.dvd_of_mod_eq_zero (by simpa [Nat.ModEq] using e)
  obtain ⟨k,h⟩ := div
  exact ⟨k,h ▸ z.property.2⟩

theorem phase_words (cop : a.Coprime b) (left : Grouped a b u A)
    (right : Grouped a b v B) (path : Walk a b L W u v 0) :
    PhaseEquivalent b (wides A) (wides B) ∧ PhaseEquivalent a (talls A) (talls B) := by
  obtain ⟨k,f⟩ := inverse cop
  obtain ⟨m,r⟩ := inverse cop.symm
  have x := projections left f r
  have y := projections right f r
  have z := invariant path rfl k m
  exact ⟨(x.1.symm.trans z.1).trans y.1,(x.2.symm.trans z.2).trans y.2⟩

/-- Fill the strip between the first stack and the final stack moved
back by one period. The location of the original endpoints is retained
exactly. -/
theorem bridge (ha : 0<a) (ab : a≤b) (cop : a.Coprime b) (left : Grouped a b u A)
    (right : Grouped a b v B) (path : Walk a b L W u v 0) (height : u.length=H)
    (low : ∀ i∈u, i≤L+b) (high : ∀ i∈v, W≤i)
    (space : L+(Parallel.duration a b H+4)*(a*b)≤W) : Span a b u (back (a*b) v) 0 := by
  have hb := ha.trans_le ab
  have len : Relay.height a b A=H := left.length.symm.trans height
  have len' : Relay.height a b B=H := right.length.symm.trans (path.lengths.symm.trans height)
  have words := phase_words cop left right path
  have way := (Parallel.connect ha ab cop len len' words.1 words.2).1
  let p := a*b
  let x := L/p*p+2*p
  let y := x+Parallel.duration a b H*p
  have xmul : p∣x := dvd_add (dvd_mul_left _ _) (dvd_mul_left _ _)
  have ymul : p∣y := dvd_add xmul (dvd_mul_left _ _)
  have bound : L+b≤x := by
    have f := Nat.div_add_mod L p
    rw [mul_comm p] at f
    have g := Nat.mod_lt L (Nat.mul_pos ha hb)
    have j : b≤p := Nat.le_mul_of_pos_left _ ha
    change L%p<p at g
    unfold x
    omega
  have upper : y+2*p≤W := by
    have f := Nat.div_mul_le_self L p
    change L+(Parallel.duration a b H+4)*p≤W at space
    rw [add_mul] at space
    unfold y x
    omega
  have s := left.arrive ha hb xmul (fun i hi => (low i hi).trans bound)
  have t := right.depart ha hb ymul (fun i hi => upper.trans (high i hi))
  exact s.concat ((way x y xmul ymul le_rfl).concat t)

#print axioms phase_words
#print axioms bridge
end PalletLoading.Waste.Sweep
