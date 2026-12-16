import UnitAverage

/-! The last nonzero lags of an integral spectrum of mean three. -/
namespace ShortSpectra
open GolayShort GolayDivision Finset
set_option maxHeartbeats 4000000
set_option Elab.async false
noncomputable section

variable {x : R}

lemma window (p : Period) (hx : ∀ i : ℤ, i≤ -3*p.k ∨ 2*p.k≤i → x i=0) :
    avg p x=x 0-p.s*(x p.k+x (-p.k))+x (-2*p.k) := by
  have hk:=p.pos
  obtain ⟨n,⟨v,hv⟩⟩:=spec p x
  have eq (i : ℤ) : x i-cut p x i=v i+p.s*v (i-p.k) := by
    change (x-cut p x) i=_
    rw [hv,B,bin_mul]
  have l : v (-3*p.k)=0 := by
    by_contra bad
    have ne : v.support.Nonempty:=⟨_,Finsupp.mem_support_iff.mpr bad⟩
    let j:=v.support.min' ne
    have bound : j≤ -3*p.k:=min'_le _ _ (Finsupp.mem_support_iff.mpr bad)
    have z : v (j-p.k)=0 := by
      by_contra nz
      have m : j ≤ j-p.k:=min'_le _ _ (Finsupp.mem_support_iff.mpr nz)
      omega
    have e:=eq j
    rw [hx _ (Or.inl bound),n _ (by omega),z,mul_zero,add_zero,sub_zero] at e
    exact Finsupp.mem_support_iff.mp (min'_mem v.support ne) e.symm
  have u : v p.k=0 := by
    by_contra bad
    have ne : v.support.Nonempty:=⟨_,Finsupp.mem_support_iff.mpr bad⟩
    let j:=v.support.max' ne
    have bound : p.k≤j:=le_max' _ _ (Finsupp.mem_support_iff.mpr bad)
    have z : v (j+p.k)=0 := by
      by_contra nz
      have m : j+p.k≤j:=le_max' _ _ (Finsupp.mem_support_iff.mpr nz)
      omega
    have e:=eq (j+p.k)
    rw [hx _ (by omega),n _ (by omega),z,add_sub_cancel_right,sub_zero,zero_add] at e
    exact Finsupp.mem_support_iff.mp (max'_mem v.support ne)
        ((mul_eq_zero.mp e.symm).resolve_left (by rcases p.sign with h|h <;> omega))
  have a:=eq (-2*p.k)
  have b:=eq (-p.k)
  have c:=eq 0
  have d:=eq p.k
  rw [n _ (by omega),show -2*p.k-p.k= -3*p.k by omega,l,mul_zero,add_zero,sub_zero] at a
  rw [n _ (by omega),show -p.k-p.k= -2*p.k by omega,sub_zero] at b
  rw [zero_sub] at c
  rw [n _ (by omega),u,sub_self,sub_zero,zero_add] at d
  change cut p x 0=_
  rcases p.sign with h|h <;> rw [h] at b c d ⊢ <;> linarith

lemma flip (r : represented x) (i : ℤ) : x (-i)=x i := by
  rw [←rev_apply,symmetric r]

lemma high_mass (p : Period) (r : represented x) (m : x 0=3)
    (e : ∀ i : ℤ, 2*p.k≤i → x i=0) :
    avg p x=3-2*p.s*x p.k := by
  have hk:=p.pos
  have low (i : ℤ) (hi : i≤ -2*p.k) : x i=0:=by rw [←flip r,e _ (by omega)]
  have w:=window p (x:=x) (fun i hi=> hi.elim (fun hi => low i (by omega)) (e i))
  rw [w,m,low (-2*p.k) le_rfl,flip r]
  ring

lemma last_lag (r : represented x) (m : x 0=3) {k : ℤ} (hk : 0<k) (nz : x k≠0)
    (e : ∀ i : ℤ, 2*k≤i → x i=0) : x k=1 ∨ x k= -1 := by
  have b (s : ℤ) (h : s=1 ∨ s= -1) : 0≤3-2*s*x k := by
    let p : Period:=⟨k,s,hk,h⟩
    rw [←show avg p x=3-2*s*x k from high_mass p r m e]
    exact nonnegative p r
  have u:=b 1 (Or.inl rfl)
  have l:=b (-1) (Or.inr rfl)
  omega

lemma outer (r : represented x) (m : x 0=3) {k : ℤ} (hk : 0<k) (nz : x k≠0)
    (e : ∀ i : ℤ, 2*k≤i → x i=0)
    {j : ℤ} (hj : 0<j) (jk : j<k) :
    x j-x k*(x (j+k)+x (k-j))+x (2*k-j)=0 := by
  have h:=last_lag r m hk nz e
  let p : Period:=⟨k,x k,hk,h⟩
  have a : avg p x=1 := by
    rw [high_mass p r m e]
    change 3-2*x k*x k=1
    rcases h with h|h <;> rw [h] <;> decide
  have u:=unit_average p r a hj jk
  rw [←avg_rev p (atom j 1*x),map_mul rev,flip_atom,symmetric r] at u
  have f (i : ℤ) : (atom (-j) 1*x) i = x (j+i) := by
    rw [AddMonoidAlgebra.single_mul_apply,neg_neg,one_mul]
  have g : ∀ i : ℤ, i ≤ -3*p.k ∨ 2*p.k ≤ i → (atom (-j) 1*x) i=0 := by
    intro i hi
    change i ≤ -3*k ∨ 2*k ≤ i at hi
    rw [f]
    rcases hi with h'|h'
    · rw [←flip r,e _ (by omega)]
    · exact e _ (by omega)
  rw [window p g,f,f,f,f,add_zero] at u
  change x j-x k*(x (j+k)+x (j+ -k))+x (j+ -2*k)=0 at u
  rw [show j+ -k= -(k-j) by omega,show j+ -2*k= -(2*k-j) by omega,flip r,flip r] at u
  exact u

#print axioms outer
end
end ShortSpectra
