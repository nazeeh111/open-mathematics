import Prophet58.MeshIdentity
import Prophet58.MeshCheck

/-! Nine finite integer calculations on consecutive one-choice partitions. -/
namespace Prophet58.Mesh.Check
noncomputable section

theorem read {m l r : ℕ} {xs ys : List ℕ} (h : certify m l r xs ys = true) :
    1/(1+decode r) ≤ val 1 (m+2) ∧ val 1 (m+2) ≤ 1/(1+decode l) := by
  obtain ⟨a,A⟩ := exists_boundary (show 2 ≤ m+2 by omega)
  obtain ⟨v,w⟩ := bracket A h
  rw [A.identity,← one_div]
  have ha := A.positive
  have hl := nn l
  exact ⟨one_div_le_one_div_of_le (by positivity) (add_le_add le_rfl w),
    one_div_le_one_div_of_le (by positivity) (add_le_add le_rfl v)⟩

theorem case1 : 1 ≤ val 1 1 := (full_val 0).ge

theorem case2 : 1/(1+decode 171600) ≤ val 1 2 ∧ val 1 2 ≤ 1/(1+decode 171500) := by
  apply read (m := 0) (xs := [414126, 1000000]) (ys := [414246, 1000000])
  decide +kernel

theorem case3 : 1/(1+decode 221400) ≤ val 1 3 ∧ val 1 3 ≤ 1/(1+decode 221300) := by
  apply read (m := 1) (xs := [480084, 769909, 1000000]) (ys := [480156, 769995, 1000000])
  decide +kernel

theorem case4 : 1/(1+decode 248200) ≤ val 1 4 ∧ val 1 4 ≤ 1/(1+decode 248100) := by
  apply read (m := 2) (xs := [536262, 732774, 882786, 1000000]) (ys := [536315, 732832, 882843, 1000000])
  decide +kernel

theorem case5 : 1/(1+decode 265000) ≤ val 1 5 ∧ val 1 5 ≤ 1/(1+decode 264900) := by
  apply read (m := 3) (xs := [581038, 730976, 841957, 929652, 1000000]) (ys := [581081, 731022, 842002, 929693, 1000000])
  decide +kernel

theorem case6 : 1/(1+decode 276600) ≤ val 1 6 ∧ val 1 6 ≤ 1/(1+decode 276500) := by
  apply read (m := 4) (xs := [617241, 738949, 826906, 896523, 953250, 1000000]) (ys := [617277, 738987, 826943, 896558, 953282, 1000000])
  decide +kernel

theorem case7 : 1/(1+decode 285200) ≤ val 1 7 ∧ val 1 7 ≤ 1/(1+decode 285100) := by
  apply read (m := 5) (xs := [647110, 749760, 822549, 880057, 927290, 966753, 1000000]) (ys := [647142, 749792, 822580, 880086, 927317, 966778, 1000000])
  decide +kernel

theorem case8 : 1/(1+decode 291700) ≤ val 1 8 ∧ val 1 8 ≤ 1/(1+decode 291600) := by
  apply read (m := 6) (xs := [672143, 761007, 823057, 871928, 912227, 946191, 975146, 1000000]) (ys := [672171, 761036, 823085, 871954, 912252, 946214, 975166, 1000000])
  decide +kernel

theorem case9 : 1/(1+decode 296900) ≤ val 1 9 ∧ val 1 9 ≤ 1/(1+decode 296800) := by
  apply read (m := 7) (xs := [693493, 771900, 825950, 868368, 903410, 933104, 958622, 980735, 1000000]) (ys := [693518, 771925, 825974, 868391, 903432, 933124, 958640, 980752, 1000000])
  decide +kernel

theorem case10 : 1/(1+decode 301100) ≤ val 1 10 ∧ val 1 10 ≤ 1/(1+decode 301000) := by
  apply read (m := 8) (xs := [711922, 782112, 829975, 867401, 898337, 924642, 947372, 967209, 984632, 1000000]) (ys := [711945, 782135, 829997, 867422, 898356, 924659, 947388, 967224, 984646, 1000000])
  decide +kernel

theorem threshold {a : ℝ} (A : Boundary 10 a) : 2/7 ≤ a := by
  have e := case10.2
  rw [A.identity] at e
  have h : 1/(1+a) ≤ 1/(1+decode 301000) := by rwa [one_div]
  have hp := A.positive
  have u := (one_div_le_one_div (by positivity : 0 < 1+a)
    (show 0 < 1+decode 301000 by have := nn 301000; positivity)).mp h
  norm_num [decode,S] at u
  linarith only [u]

theorem early {n : ℕ} (h : 1 ≤ n) (u : n ≤ 9) :
    1/(100*(n:ℝ)^2) < val 1 n - val 1 (n+1) := by
  rcases (show n=1 ∨ n=2 ∨ n=3 ∨ n=4 ∨ n=5 ∨ n=6 ∨ n=7 ∨ n=8 ∨ n=9 by omega)
    with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact lt_of_lt_of_le (by norm_num [decode,S]) (sub_le_sub case1 case2.2)
  · exact lt_of_lt_of_le (by norm_num [decode,S]) (sub_le_sub case2.1 case3.2)
  · exact lt_of_lt_of_le (by norm_num [decode,S]) (sub_le_sub case3.1 case4.2)
  · exact lt_of_lt_of_le (by norm_num [decode,S]) (sub_le_sub case4.1 case5.2)
  · exact lt_of_lt_of_le (by norm_num [decode,S]) (sub_le_sub case5.1 case6.2)
  · exact lt_of_lt_of_le (by norm_num [decode,S]) (sub_le_sub case6.1 case7.2)
  · exact lt_of_lt_of_le (by norm_num [decode,S]) (sub_le_sub case7.1 case8.2)
  · exact lt_of_lt_of_le (by norm_num [decode,S]) (sub_le_sub case8.1 case9.2)
  · exact lt_of_lt_of_le (by norm_num [decode,S]) (sub_le_sub case9.1 case10.2)

end
end Prophet58.Mesh.Check
