import OnePoint

/-! Uniform recovery up to sign at an unknown noise level. -/
namespace CriticalFrames.Geometry.Recovery
noncomputable section
open Extension Finset
variable {m n : ℕ} {a : ℝ}

def delta (u v : Vec m) : ℝ := min (sq (u-v)) (sq (u+v))

theorem delta_comm (u v : Vec m) : delta u v = delta v u := by
  rw [delta,delta,dist_sq,dist_sq,ip_comm u v,add_comm u v,add_comm (sq u)]

theorem neg_sq_vec (u : Vec m) : sq (-u) = sq u := by
  rw [←neg_one_smul ℝ u,sq_smul]
  ring

theorem flip (u v : Vec m) : delta u (-v) = delta u v := by
  rw [delta,delta,sub_neg_eq_add,←sub_eq_add_neg,min_comm]

def face (u v : Vec m) := if sq (u-v) ≤ sq (u+v) then v else -v

lemma face_left (u v : Vec m) : delta u v = sq (u-face u v) := by
  unfold face delta
  split
  · exact min_eq_left (by assumption)
  · rw [sub_neg_eq_add,min_eq_right (by linarith)]

lemma face_sq (u v : Vec m) : sq (face u v) = sq v := by
  unfold face
  split
  · rfl
  · exact neg_sq_vec _

lemma face_delta (u v w : Vec m) : delta (face u v) (face u w) = delta v w := by
  have right (t : Vec m) : delta t (face u w) = delta t w := by
    unfold face
    split
    · rfl
    · exact flip t w
  rw [right,delta_comm,delta_comm v]
  unfold face
  split
  · rfl
  · exact flip w v

lemma variance (x y z : Vec n) :
    sq (x-y) + sq (x-z) + sq (y-z) =
      3*(sq x + sq y + sq z) - sq (x+y+z) := by
  simp only [sq,ip_add,add_ip,ip_sub,sub_ip]
  rw [ip_comm y x,ip_comm z x,ip_comm z y]
  ring

lemma obstruction (u x z : Vec m) :
    sq (u-x) + sq (u-z) + sq (x+z) =
      sq u + sq x + sq z + sq (x+z-u) := by
  simp only [sq,ip_add,add_ip,ip_sub,sub_ip]
  ring

def small (a : ℝ) (f : Vec m → Vec n) (y : Vec n) (x : Vec m) :=
  3 * sq (f x - y) < a * sq x

def lower (a : ℝ) (f : Vec m → Vec n) :=
  ∀ x z, a * delta x z ≤ sq (f x - f z)

lemma consistent {f : Vec m → Vec n} (ha : 0 < a) (h : lower a f)
    {u x z : Vec m} {y : Vec n}
    (hu : small a f y u) (hx : small a f y x) (hz : small a f y z) :
    a * sq (face u x - face u z) ≤ sq ((f x-y) - (f z-y)) := by
  rw [sub_sub_sub_cancel_right]
  have e := h x z
  rw [←face_delta u x z,delta] at e
  rcases le_total (sq (face u x-face u z)) (sq (face u x+face u z)) with h1 | h1
  · rw [min_eq_left h1] at e
    exact e
  rw [min_eq_right h1] at e
  have e1 := h u x
  have e2 := h u z
  rw [face_left] at e1 e2
  have v := variance (f u-y) (f x-y) (f z-y)
  simp only [sub_sub_sub_cancel_right] at v
  have b := obstruction u (face u x) (face u z)
  rw [face_sq,face_sq] at b
  have k := congrArg (fun t => a*t) b
  dsimp only at k
  unfold small at hu hx hz
  exfalso
  linarith only [v,e1,e2,e,k,hu,hx,hz,
    sq_ge ((f u-y)+(f x-y)+(f z-y)),mul_nonneg ha.le (sq_ge (face u x+face u z-u))]

theorem choose_center {f : Vec m → Vec n} (ha : 0 < a) (h : lower a f) (y : Vec n) :
    ∃ z, ∀ x, small a f y x → a * delta x z ≤ sq (f x-y) := by
  classical
  by_cases hne : ∃ x, small a f y x
  · obtain ⟨u,hu⟩ := hne
    let I := {x // small a f y x}
    let X (i : I) := face u i.val
    let Y (i : I) := f i.val-y
    have bound (i j : I) : a * sq (X i-X j) ≤ sq (Y i-Y j) :=
      consistent ha h hu i.property j.property
    obtain ⟨z,hz⟩ := one_point ha bound
    refine ⟨z,?_⟩
    intro x hx
    have e : a*sq (face u x-z) ≤ sq (f x-y) := hz ⟨x,hx⟩
    have de : delta x z = delta (face u x) z := by
      rw [delta_comm,delta_comm (face u x)]
      unfold face
      split
      · rfl
      · exact (flip z x).symm
    rw [de]
    exact le_trans (mul_le_mul_of_nonneg_left (min_le_left _ _) ha.le) e
  · exact ⟨0,fun x hx => (hne ⟨x,hx⟩).elim⟩

/-- A single decoder for all unknown perturbations in the sharp relative range. -/
theorem sharp {f : Vec m → Vec n} (ha : 0 < a) (h : lower a f) :
    ∃ D : Vec n → Vec m, D (f 0) = 0 ∧
      ∀ y x, 3 * sq (f x-y) < a * sq x → a * delta x (D y) ≤ sq (f x-y) := by
  classical
  have hz (x : Vec m) : ¬small a f (f 0) x := by
    have b := h x 0
    rw [delta,add_zero,sub_zero,min_self] at b
    unfold small
    linarith only [b,sq_ge (f x-f 0)]
  let D (y : Vec n) := if y=f 0 then 0 else Classical.choose (choose_center ha h y)
  refine ⟨D,by simp [D],?_⟩
  intro y x hx
  by_cases hy : y=f 0
  · subst y
    exact (hz x hx).elim
  · simp only [D,if_neg hy]
    exact Classical.choose_spec (choose_center ha h y) x hx

def amplitude (A : ArrayR n m) (x : Vec m) : Vec n := fun i => |ip (A i) x|

/-- Critical-count real phase retrieval from any positive certified lower bound. -/
theorem sharp_amplitude (A : ArrayR n m) (count : n+1=2*m) (ha : 0 < a)
    (certificate : ∀ S : Sites n, S.card=m → ∀ x : Vec m,
      a * (∑ j, x j ^ 2) ≤ ∑ i ∈ S, (∑ j, A i j * x j)^2) :
    ∃ D : Vec n → Vec m, D 0 = 0 ∧ ∀ y x,
      3 * sq (amplitude A x - y) < a * sq x →
        a * min (sq (x-D y)) (sq (x+D y)) ≤ sq (amplitude A x - y) := by
  have h : lower a (amplitude A) := by
    intro x z
    have t := (amplitude_iff (fun i => row (A i)) count a ha.le).mpr certificate x z
    unfold delta
    simp only [sq_sum,amplitude,Pi.sub_apply]
    simpa only [sqSize,row,LinearMap.coe_mk,AddHom.coe_mk,Pi.sub_apply] using t
  have he : amplitude A 0 = 0 := by funext i; simp [amplitude]
  simpa only [he,delta] using sharp ha h

end
end CriticalFrames.Geometry.Recovery

#print axioms CriticalFrames.Geometry.Recovery.sharp
#print axioms CriticalFrames.Geometry.Recovery.sharp_amplitude
