import BandMotion

/-! A fixed schedule. Each nonzero gap uses seven area periods of width. -/
namespace PalletLoading.Fronts

variable {a b c d B H e f r : ℕ} {L R : Bands}

theorem extra_mod {m k : ℕ} (dd : m ∣ k) (i : ℕ) :
    k+i ≡ i [MOD m] := by
  simp [Nat.ModEq,Nat.add_mod,Nat.mod_eq_zero_of_dvd dd]

theorem times (ha : 0<a) (hab : a<b) (cop : a.Coprime b)
    (bb : a*b ∣ B) (cc : c≤b) (endp : r<a*b) :
    let x:=B+3*(a*b)+r
    ∃ q t j k, Timing a b B x c q t false ∧ Timing a b (B+7*(a*b)) x c j k true := by
  let x := B+3*(a*b)+r
  let w := Nat.chineseRemainder cop x (x+c)
  let q := w.val
  have cap : q<a*b := Nat.chineseRemainder_lt_mul cop x (x+c) ha.ne' (by omega)
  have qa : q ≡ x [MOD a] := w.property.1
  have qb : q ≡ x+c [MOD b] := w.property.2
  let l := B+a*b+r+c
  let u := B+4*(a*b)+r+c
  have ll : x+c = 2*(a*b)+l := by dsimp [x,l];omega
  have uu : u = a*b+(x+c) := by dsimp [x,u];omega
  have d0 : a*b ∣ B+6*(a*b) := dvd_add bb (dvd_mul_left _ _)
  have ah : a ∣ a*b := dvd_mul_right _ _
  have bh : b ∣ a*b := dvd_mul_left _ _
  have ml : a*b ∣ 2*(a*b) := dvd_mul_left _ _
  have xl {m : ℕ} (mm : m ∣ a*b) : l ≡ x+c [MOD m] := by
    rw [ll]
    exact (extra_mod (dvd_trans mm ml) l).symm
  have xu {m : ℕ} (mm : m ∣ a*b) : u ≡ x+c [MOD m] := by
    rw [uu]
    exact extra_mod mm _
  have qa0 : x%a≤q := by rw [show x%a=q%a from qa.symm]; exact Nat.mod_le ..
  have qb0 : (x+c)%b≤q := by rw [show (x+c)%b=q%b from qb.symm]; exact Nat.mod_le ..
  have small : b≤a*b := by simpa only [one_mul] using Nat.mul_le_mul_right b (show 1≤a from ha)
  have xa := Nat.mod_lt x ha
  have xb := Nat.mod_lt x (show 0<b by omega)
  have ya := Nat.mod_lt (x+c) ha
  have yb := Nat.mod_lt (x+c) (show 0<b by omega)
  refine ⟨B+q,l,B+6*(a*b)+q,u,?_,?_⟩
  · refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,
      (extra_mod (dvd_trans bh bb) q).trans qb,
      (extra_mod (dvd_trans ah bb) q).trans qa,xl bh,xl ah⟩
    all_goals simp only [Lead,Bool.false_eq_true,if_false]
    all_goals simp only [l,x] at *
    all_goals omega
  · refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,
      (extra_mod (dvd_trans bh d0) q).trans qb,
      (extra_mod (dvd_trans ah d0) q).trans qa,xu bh,xu ah⟩
    all_goals simp only [Lead,if_true]
    all_goals simp only [u,x] at *
    all_goals omega

theorem rect_gap {x P c d H : ℕ} (lo : d≤P) (hi : P≤H) :
    Span a b (col x P ++ col (x+c) (H-P))
      (col x (P-d) ++ col (x+c) (H-(P-d))) (c*d) := by
  have m := (Span.same (a:=a) (b:=b) (col x (P-d))).above
    (Span.hole d (Nat.le_add_right x c))
  have n := m.above (Span.same (col (x+c) (H-P)))
  rw [join_col x (P-d) d, List.append_assoc,join_col (x+c) d (H-P)] at n
  rw [show P-d+d=P by omega,show d+(H-P)=H-(P-d) by omega,
    Nat.add_sub_cancel_left,zero_add,add_zero] at n
  exact n

theorem bridge (ha : 0<a) (hab : a<b) (cop : a.Coprime b) (bb : a*b ∣ B)
    (cc : c≤b) (endp : r<a*b)
    (li : L.fits a b) (ri : R.fits a b)
    (le : L.early + L.late + e = H) (re : R.early + R.late + f = H)
    (ed : a*b ∣ e) (fd : a*b ∣ f)
    (el : L.early+R.late ≤ H+d) (er : R.early+L.late+d ≤ H)
    (eq : L.early ≡ R.early+d [MOD a*b]) :
    let x:=B+3*(a*b)+r
    Span a b (L.anchor a b B x c e) (R.anchor a b (B+7*(a*b)) x c f) (c*d) := by
  let x := B+3*(a*b)+r
  obtain ⟨q,t,j,k,left,right⟩ := times ha hab cop bb cc endp
  let P := max L.early (R.early+d)
  have pl : L.early≤P := le_max_left _ _
  have pr : R.early+d≤P := le_max_right _ _
  have dl : a*b ∣ P-L.early := (Nat.modEq_iff_dvd' pl).mp (by
    rcases max_choice L.early (R.early+d) with h|h
    · rw [show P=L.early from h]
    · rw [show P=R.early+d from h]; exact eq)
  have dr : a*b ∣ P-(R.early+d) := (Nat.modEq_iff_dvd' pr).mp (by
    rcases max_choice L.early (R.early+d) with h|h
    · rw [show P=L.early from h]; exact eq.symm
    · rw [show P=R.early+d from h])
  have c1 : P≤H-L.late := by dsimp [P];omega
  have c2 : P-d≤H-R.late := by dsimp [P];omega
  have uu := arrange ha (by omega) cop bb li dl (Nat.dvd_sub ed dl) left
  have vv := arrange ha (by omega) cop (dvd_add bb (dvd_mul_left _ _)) ri
    dr (Nat.dvd_sub fd dr) right
  rw [show P-L.early+(e-(P-L.early))=e by omega,
      show L.early+(P-L.early)=P by omega,show L.late+(e-(P-L.early))=H-P by omega] at uu
  rw [show P-(R.early+d)+(f-(P-(R.early+d)))=f by omega,
      show R.early+(P-(R.early+d))=P-d by omega,
      show R.late+(f-(P-(R.early+d)))=H-(P-d) by omega] at vv
  simp only [Link,Bool.false_eq_true,if_true,if_false] at uu vv
  exact (uu.concat (rect_gap (d:=d) (by omega) (by omega))).finish vv

#print axioms times
#print axioms bridge
end PalletLoading.Fronts
