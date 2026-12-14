import FoldProgression

/-! From a periodic stretch of one sign progression and the original
integer lag equations on the signed partition to a length bound. -/
namespace GapFold
open Finset
set_option maxHeartbeats 5000000

private theorem phase {k b p : ℕ} (hp : 0<p) (a : Word)
    (signed : ∀ i<k, a i=1 ∨ a i= -1)
    (step : ∀ i, b≤i → i+p<k-b → a (i+p)=a i) :
    ∃ s : Word, (∀ i<p, s i=1 ∨ s i= -1) ∧
      ∀ i, b≤i → i<k-b → s (i%p)=a i := by
  have ordered {i j : ℕ} (hi : b≤i) (hj : j<k-b) (le : i≤j)
      (cong : i%p=j%p) : a i=a j := by
    obtain ⟨d,hd⟩:=Nat.dvd_of_mod_eq_zero ((match_mod p le).mpr cong)
    have grow (l : ℕ) (hl : i+p*l<k-b) : a i=a (i+p*l) := by
      induction l with
      | zero => simp
      | succ l ih =>
        rw [Nat.mul_succ,←Nat.add_assoc] at hl ⊢
        rw [step (i+p*l) (by omega) hl]
        exact ih (by omega)
    have eq : i+p*d=j := by omega
    have z:=grow d (by omega)
    rwa [eq] at z
  have choose_one (j : ℕ) : ∃ v : ℤ, (v=1 ∨ v= -1) ∧
      ∀ i, b≤i → i<k-b → i%p=j → v=a i := by
    by_cases h : ∃ i, b≤i ∧ i<k-b ∧ i%p=j
    · obtain ⟨i,l,u,rfl⟩:=h
      refine ⟨a i,signed i (by omega),?_⟩
      intro v lv uv eq
      rcases le_total i v with c|c
      · exact ordered l uv c eq.symm
      · exact (ordered lv u c eq).symm
    · exact ⟨1,.inl rfl,fun i l u e => (h ⟨i,l,u,e⟩).elim⟩
  let s := fun j => (choose_one j).choose
  have hs := fun j => (choose_one j).choose_spec
  exact ⟨s,fun i _ => (hs i).1,fun i l u => (hs _).2 i l u rfl⟩

private theorem boundary {k b p : ℕ} (hp : 0<p) (hb : 2*b≤k) (a s : Word)
    (sa : ∀ i<k, a i=1 ∨ a i= -1) (ss : ∀ j<p, s j=1 ∨ s j= -1)
    (middle : ∀ i, b≤i → i<k-b → s (i%p)=a i) :
    (k:ℤ)-4*b ≤ ∑ i ∈ range k, s (i%p)*a i := by
  let f := fun i => s (i%p)*a i
  have lower (i : ℕ) (hi : i<k) : -1 ≤ f i := by
    unfold f
    rcases ss _ (Nat.mod_lt i hp) with h|h <;>
      rcases sa i hi with u|u <;> rw [h,u] <;> norm_num
  have eq (i : ℕ) (hi : b≤i) (hi' : i<k-b) : f i=1 := by
    unfold f
    rw [middle i hi hi']
    rcases sa i (by omega) with u|u <;> rw [u] <;> norm_num
  have left : -(b:ℤ) ≤ ∑ i ∈ range b, f i := by
    simpa using (sum_le_sum (s:=range b) (f:=fun _ => (-1:ℤ)) (g:=f)
      (fun i h => lower i ((mem_range.mp h).trans_le (by omega))))
  have right : -(b:ℤ) ≤ ∑ i ∈ range b, f (k-b+i) := by
    simpa using (sum_le_sum (s:=range b) (f:=fun _ => (-1:ℤ)) (g:=fun i => f (k-b+i))
      (fun i h => lower (k-b+i) (by have:=mem_range.mp h;omega)))
  have mid : (∑ i ∈ range (k-2*b), f (b+i))=(k:ℤ)-2*b := by
    rw [sum_congr (g:=fun _ => (1:ℤ)) rfl
      (fun i h => eq (b+i) (by omega) (by have:=mem_range.mp h;omega))]
    simp;omega
  change _ ≤ ∑ i ∈ range k, f i
  have h1:=sum_range_add f (k-b) b
  have h2:=sum_range_add f b (k-2*b)
  rw [show k-b+b=k by omega] at h1
  rw [show b+(k-2*b)=k-b by omega,mid] at h2
  rw [h1,h2];omega

/-- The integer form of the bound for two separated agreement runs.
The transfer proof gives the last hypothesis on a signed partition. -/
theorem gap_bound (u v : Word) (y k : ℕ) (hy : 3≤y) (hk : 0<k)
    (lags : ∀ d, 0<d → d<4*y*k+(y+1) →
       corr u (4*y*k+(y+1)) d + corr v (4*y*k+(y+1)) d=0)
    (mass : corr u (4*y*k+(y+1)) 0 + corr v (4*y*k+(y+1)) 0=4*(k:ℤ)*y+1)
    (signed : ∀ i<k, v (4*y*i+3*y)=1 ∨ v (4*y*i+3*y)= -1)
    (period : ∀ i, 10*y+20≤i → i+8*y<k-(10*y+20) →
       v (4*y*(i+8*y)+3*y)=v (4*y*i+3*y)) :
    k<32*y^2+80*y+160 := by
  by_contra h
  obtain ⟨s,ss,mid⟩ := phase (b:=10*y+20) (p:=8*y) (by omega)
    (fun i => v (4*y*i+3*y)) signed period
  have cs:=estimate u v s (r:=3*y) (p:=8*y) (w:=4*y) (k:=k)
    (z:=y+1) (by omega) (by omega) (by omega) (by omega) ss lags
  rw [mass,Nat.cast_mul,Nat.cast_ofNat] at cs
  have lo:=boundary (b:=10*y+20) (p:=8*y) (k:=k) (by omega) (by omega)
    (fun i => v (4*y*i+3*y)) s signed ss mid
  have nonneg : (0:ℤ)≤(k:ℤ)-4*(↑(10*y+20:ℕ):ℤ) := by omega
  have est := (sq_le_sq' (by linarith : -(∑ i ∈ range k, s (i%(8*y))*v (4*y*i+3*y)) ≤
       (k:ℤ)-4*(↑(10*y+20:ℕ):ℤ)) lo).trans cs
  have bound : (32:ℤ)*(y:ℤ)^2+80*(y:ℤ)+160≤k := by
    have t : 32*y^2+80*y+160≤k := by omega
    exact_mod_cast t
  push_cast at est
  nlinarith [mul_le_mul_of_nonneg_left bound (show (0:ℤ)≤k by omega),
    sq_nonneg (y:ℤ), show (3:ℤ)≤y by omega]

#print axioms gap_bound
end GapFold
