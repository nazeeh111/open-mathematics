import FrameArm

/-! Sharp threshold for the Barnes bound with tiles 3 by b. -/
namespace PalletLoading.Regions
open Grids Lines

variable {b W H n : ℕ}

private theorem arrange {x u X U y v Y V c₁ c₂ c₃ c₄ g : ℕ}
    (w₁ : x+U=W) (w₂ : u+X=W) (h₁ : y+V=H) (h₂ : v+Y=H)
    (sign : (x≤u ∧ y≤v) ∨ (u≤x ∧ v≤y))
    (area : x*v + U*y + X*V + u*Y + g = W*H)
    (a₁ : Build x v 3 b (b*c₁)) (a₂ : Build y U 3 b (b*c₂))
    (a₃ : Build X V 3 b (b*c₃)) (a₄ : Build Y u 3 b (b*c₄))
    (cost : c₁+c₂+c₃+c₄ ≤ 2) : Build W H 3 b (g+2*b) := by
  let L : List (Box × ℕ) :=
    [(⟨0,0,x,v⟩,b*c₁), (⟨x,0,U,y⟩,b*c₂),
     (⟨u,y,X,V⟩,b*c₃), (⟨0,v,u,Y⟩,b*c₄)]
  apply assemble L
  · simp [L,Within]
    all_goals omega
  · simp [L,List.pairwise_cons,Apart]
    all_goals omega
  · simp only [L,List.mem_cons,List.not_mem_nil,or_false]
    rintro z (rfl|rfl|rfl|rfl)
    · exact a₁
    · exact a₂.turn
    · exact a₃
    · exact a₄.turn
  · have paid := Nat.mul_le_mul_left b cost
    simp only [mul_add,mul_two] at paid
    simp only [L,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
    omega

private def cutLoss (b z r t : ℕ) : ℕ :=
  if z=0 then r*t else (b-r)*(b-t)

private theorem base {q h r t z : ℕ} (hb : 3<b) (hr : b%3≠0)
    (q0 : 5≤q) (q1 : q≤7) (h0 : 5≤h) (h1 : h≤7)
    (r0 : r<b) (t0 : t<b) (ez : z≤1) :
    Build (q*b+r) (h*b+t) 3 b (cutLoss b z r t + 2*b) := by
  obtain ⟨i,j,w⟩ := cuts q0 q1 h0 h1 (l:=b%3) (by omega) (by omega) ez
    (Nat.mod_lt r (by decide)) (Nat.mod_lt t (by decide))
  let I := q-z-i
  let J := h-z-j
  obtain ⟨p,s,d₁,d₂,d₃,d₄,c⟩ := w
  change i+I+z=q at p
  change j+J+z=h at s
  refine arrange (x:=(i+z)*b) (u:=i*b+r) (X:=(I+z)*b) (U:=I*b+r)
    (y:=(j+z)*b) (v:=j*b+t) (Y:=(J+z)*b) (V:=J*b+t)
    ?_ ?_ ?_ ?_ ?_ ?_ (arm hb hr d₁) (arm hb hr d₂)
    (arm hb hr d₃) (arm hb hr d₄) c
  · rw [← p]
    ring
  · rw [← p]
    ring
  · rw [← s]
    ring
  · rw [← s]
    ring
  · rcases (show z=0 ∨ z=1 by omega) with e|e <;>
      simp only [e,add_mul,zero_mul,one_mul] <;> omega
  · rw [← p,← s]
    rcases (show z=0 ∨ z=1 by omega) with e|e
    · simp only [cutLoss,e,if_true]
      ring
    · simp only [cutLoss,e,one_ne_zero,if_false]
      have qr : b=r+(b-r) := by omega
      have qt : b=t+(b-t) := by omega
      have rel : b*b+r*t=b*r+b*t+(b-r)*(b-t) := by
        generalize b-r = R at qr ⊢
        generalize b-t = T at qt ⊢
        linarith only [congrArg (fun m => m*T) qr,congrArg (fun m => m*b) qt,
          congrArg (fun m => m*r) qt]
      linarith only [rel]

private theorem extended {q h r t z : ℕ} (hb : 3<b) (hr : b%3≠0)
    (q0 : 5≤q) (h0 : 5≤h) (r0 : r<b) (t0 : t<b) (ez : z≤1) :
    Build (q*b+r) (h*b+t) 3 b (cutLoss b z r t + 2*b) := by
  let Q := 5+(q-5)%3
  let S := 5+(h-5)%3
  have a := base (q:=Q) (h:=S) hb hr (by dsimp [Q]; omega) (by dsimp [Q]; omega)
    (by dsimp [S]; omega) (by dsimp [S]; omega) r0 t0 ez
  have w : Fill 3 b (Q*b+r) := fill_large hr
    (le_trans (Nat.mul_le_mul_right b (show 2≤Q by dsimp [Q]; omega)) (Nat.le_add_right _ _))
  have l : Fill 3 b (S*b+t) := fill_large hr
    (le_trans (Nat.mul_le_mul_right b (show 2≤S by dsimp [S]; omega)) (Nat.le_add_right _ _))
  have u := a.periods w l ((q-5)/3) ((h-5)/3)
  have eq (m d : ℕ) (e : 5≤m) :
      (5+(m-5)%3)*b+d+(m-5)/3*(3*b) = m*b+d := by
    calc
      _ = (5+(m-5)%3+(m-5)/3*3)*b+d := by ring
      _ = _ := by rw [show 5+(m-5)%3+(m-5)/3*3=m by omega]
  dsimp only [Q,S] at u
  rw [eq q r q0,eq h t h0] at u
  exact u

theorem frame (hb : 3<b) (hr : b%3≠0) (hw : 5*b≤W) (hh : 5*b≤H) :
    Build W H 3 b (bar W H b + 2*b) := by
  have hp : 0<b := by omega
  have q := (Nat.le_div_iff_mul_le hp).mpr hw
  have h := (Nat.le_div_iff_mul_le hp).mpr hh
  have make (z : ℕ) (ez : z≤1) :=
    extended hb hr q h (Nat.mod_lt W hp) (Nat.mod_lt H hp) ez
  have join (x : ℕ) : x/b*b+x%b=x := by rw [mul_comm]; exact Nat.div_add_mod x b
  simp only [join] at make
  unfold bar
  by_cases e : W%b*(H%b) ≤ (b-W%b)*(b-H%b)
  · rw [min_eq_left e]
    exact make 0 (by decide)
  · rw [min_eq_right (le_of_not_ge e)]
    exact make 1 (by decide)

/-- The exact original real-coordinate packing decision above the sharp threshold. -/
theorem large_exact (hb : 3<b) (hr : b%3≠0) (hw : 5*b≤W) (hh : 5*b≤H) :
    RealPacks W H 3 b n ↔ n*(3*b)+bar W H b ≤ W*H := by
  refine ⟨fun p => upper p (by omega),fun e => ?_⟩
  exact (frame hb hr hw hh).round (by decide) (by omega) (by omega)

#print axioms frame
#print axioms large_exact
end PalletLoading.Regions
