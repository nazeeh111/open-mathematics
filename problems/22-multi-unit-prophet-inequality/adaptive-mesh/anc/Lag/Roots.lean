import Lag.Curve

/-! Real zeros for the interpolated laws, including rejection
children strictly inside a mesh cell. -/
namespace Prophet58.Lag.Mesh
noncomputable section
open Coin Polynomial
set_option maxHeartbeats 600000

variable {m : ℕ} (G : Mesh m) {i : ℕ} {x y : ℝ} {z : ℂ}

def valAt (z : ℂ) (x : ℝ) := (G.law x).eval₂ Complex.ofRealHom z

theorem at_cell (a : G.x i ≤ y) (b : y ≤ G.x (i+1)) (z : ℂ) :
    G.valAt z y = ((1-G.fraction i y:ℝ):ℂ)*G.valAt z (G.x i) +
      G.fraction i y*(z*G.valAt z (G.z i)) := by
  unfold valAt
  rw [G.equation a b,transition,eval₂_add,eval₂_mul,eval₂_mul,eval₂_mul,
    eval₂_X,eval₂_C,eval₂_C]
  rfl

theorem nested {A B V W : ℂ} {s t : ℝ}
    (ha : A = ((1-s:ℝ):ℂ)*V + s*W)
    (hb : B = ((1-t:ℝ):ℂ)*V + t*W)
    (ls : s ≤ t) (ut : t < 1)
    (hs : Sector z (W/A)) (nz : A ≠ 0) : Sector z (B/A) := by
  have l : 0 ≤ (t-s)/(1-s) := div_nonneg (sub_nonneg.mpr ls)
    (sub_nonneg.mpr (ls.trans ut.le))
  have u : (t-s)/(1-s) ≤ 1 :=
    (div_le_one (sub_pos.mpr (ls.trans_lt ut))).mpr (by linarith only [ut])
  have f := (Sector.first z).mix hs l u
  have d : ((1:ℂ)-s) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (ls.trans_lt ut).ne')
  have id : B = ((1-(t-s)/(1-s):ℝ):ℂ)*A + (((t-s)/(1-s):ℝ):ℂ)*W := by
    rw [ha,hb]
    push_cast
    field_simp
    ring
  rw [id,add_div,mul_div_assoc,div_self nz,mul_div_assoc (((t-s)/(1-s):ℝ):ℂ)]
  exact f

theorem upto (h : Off z) (i : ℕ) (a : 0 ≤ y) (b : y ≤ G.x i) :
    G.valAt z y ≠ 0 ∧
    ∀ x, G.z (i-1) ≤ x → x ≤ y → Sector z (G.valAt z y/G.valAt z x) := by
  induction i generalizing y with
  | zero =>
    have e : y = 0 := le_antisymm (b.trans_eq G.start) a
    have nz : G.valAt z y ≠ 0 := by simp [valAt,e,initial]
    refine ⟨nz,fun x l u => ?_⟩
    have e' : x = y := le_antisymm u (e.trans_le ((G.back _).1.trans l))
    rw [e',div_self nz]
    exact Sector.first z
  | succ i ih =>
    rw [Nat.add_sub_cancel]
    have r := G.ordered (Nat.sub_le i 1)
    rcases le_total y (G.x i) with d|d
    · have t := ih a d
      exact ⟨t.1,fun x l u => t.2 x (r.trans l) u⟩
    have past (v : ℝ) (hv : G.x i ≤ v) (uv : v ≤ G.x (i+1))
        (w : ℝ) (lw : G.z i ≤ w) (uw : w ≤ G.x i) :
        Sector z (G.valAt z v/G.valAt z w) := by
      have p := (ih (G.range i).1 le_rfl).2 w (r.trans lw) uw
      have t := (ih ((G.back i).1.trans lw) uw).2 (G.z i) r lw
      have k := G.len hv uv
      have f := p.mix (t.turn h) k.1 (k.2.trans G.hu.le)
      rw [div_div_eq_mul_div] at f
      rw [G.at_cell hv uv,add_div,mul_div_assoc,mul_div_assoc (G.fraction i v:ℂ)]
      exact f
    have nz (v : ℝ) (l : G.x i ≤ v) (u : v ≤ G.x (i+1)) : G.valAt z v ≠ 0 :=
      fun eq => (past v l u (G.x i) (G.back i).2 le_rfl).ne h (by rw [eq,zero_div])
    refine ⟨nz y d b,fun x l u => ?_⟩
    rcases le_total x (G.x i) with t|t
    · exact past y d b x l t
    have f := (past x t (u.trans b) (G.z i) le_rfl (G.back i).2).turn h
    rw [div_div_eq_mul_div] at f
    exact nested (G.at_cell t (u.trans b) z) (G.at_cell d b z)
      (div_le_div_of_nonneg_right (sub_le_sub_right u _) (G.pos i).le)
      ((G.len d b).2.trans_lt G.hu) f (nz x t (u.trans b))

theorem real_roots (a : 0 ≤ x) (b : x < (m:ℝ)+2) : excludes (G.law x) := by
  obtain ⟨i,u⟩ := G.past a b
  intro z h
  exact (G.upto h i a u.le).1

end
end Prophet58.Lag.Mesh
