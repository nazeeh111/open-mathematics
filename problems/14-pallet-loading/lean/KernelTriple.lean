import KernelQuartic

/-! A direct audit of the exact geometric content of Proposition 7.1.
The numeric lemma in KernelQuartic states feasibility. Here the list
of three nonempty grids and its exact area are part of the statement. -/
namespace BookGrids
open PalletLoading PalletLoading.Grids PalletLoading.Lines
open KernelReferee

def sketch (s a : ℕ) : List Box :=
  [⟨0,0,s,s-a⟩,⟨0,s-a,s,a+1⟩,⟨s,0,a,s⟩]

theorem triple {a : ℕ} (ha : 2≤a) :
    let P := hard a
    let L := sketch ((30*a-1)*(a*(a+1))) a
    L.length=3 ∧ L.Pairwise Apart ∧
    (∀ p∈L, 0<p.w ∧ 0<p.h ∧ Within P.W P.H p ∧ Aligned P.a P.b p) ∧
    (L.map Samples.Weight).sum=P.n*(P.a*P.b) := by
  let t := 30*a-1
  let s := t*(a*(a+1))
  have big : a<s := by
    have ht : 1≤t := by unfold t; omega
    have step := Nat.mul_le_mul_right (a*(a+1)) ht
    have pos := Nat.mul_pos (show 0<a by omega) (show 0<a by omega)
    unfold s
    rw [mul_add,mul_one] at step ⊢
    omega
  have da : a∣s := dvd_mul_of_dvd_right (dvd_mul_right _ _) _
  have db : a+1∣s := dvd_mul_of_dvd_right (dvd_mul_left _ _) _
  have short : a∣s-a := Nat.dvd_sub da (dvd_refl a)
  change (sketch s a).length=3 ∧ (sketch s a).Pairwise Apart ∧
    (∀ p∈sketch s a, 0<p.w ∧ 0<p.h ∧ Within (s+a) (s+1) p ∧ Aligned a (a+1) p) ∧
    ((sketch s a).map Samples.Weight).sum=(t*t*(a*(a+1))+t*(a+1))*(a*(a+1))
  refine ⟨rfl,?_,?_,?_⟩
  · simp [sketch,List.pairwise_cons,Apart]
    omega
  · simp [sketch,Within,Aligned,da,db,short]
    omega
  · simp [sketch,Samples.Weight]
    calc
      _ = s*((s-a)+a)+s+a*s := by ring
      _ = _ := by rw [Nat.sub_add_cancel big.le]; unfold s; ring

theorem bound {a : ℕ} (ha : 2≤a) :
    let P := hard a
    Cert P.W P.H P.a P.b 3 (P.n*(P.a*P.b)) := by
  obtain ⟨e,p,h,s⟩ := triple ha
  dsimp only
  rw [←s,←e]
  exact Samples.list_cert _ (fun z hz => (h z hz).2.2.2) (fun z hz => (h z hz).2.2.1) p

#print axioms triple
#print axioms bound
end BookGrids
