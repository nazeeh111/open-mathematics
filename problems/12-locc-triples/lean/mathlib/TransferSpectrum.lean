import TransferPlane

namespace LOCC.Transfer
open LOCC.NodeWinding

def affine (A : BilinearTwo) (a b : ℝ) : BilinearTwo :=
  ⟨a*A.a+b, a*A.b, a*A.c, a*A.d+b⟩

def disc (A : BilinearTwo) : ℝ := (A.a-A.d)^2 + 4*A.b*A.c

def Nonscalar (A : BilinearTwo) : Prop :=
  A.b ≠ 0 ∨ A.c ≠ 0 ∨ A.a ≠ A.d

theorem jointly_annihilated (A B C F : BilinearTwo) (a b c d : ℝ)
    (first : ∀ x, mv F (mv C x) = turn (mv B (mv (affine A a b) x)))
    (second : ∀ x, mv (tr F) (mv B x) = turn (mv C (mv (affine A c d) x))) :
    ∀ x, mv B (mv (affine A a b) (mv (affine A c d) x)) = scale (-det F) (mv B x) := by
  intro x
  have trans : tr (tr F) = F := rfl
  have dt : det (tr F) = det F := by simp [det,tr,mul_comm]
  have calcF := transpose_turn (tr F) (mv B x)
  rw [trans,dt,second,turn_twice,mv_scale,first] at calcF
  apply Prod.ext
  · have h := congrArg Prod.snd calcF
    simp only [scale,turn] at h ⊢
    linarith only [h]
  · have h := congrArg Prod.fst calcF
    simp only [scale,turn] at h ⊢
    linarith only [h]

private theorem annihilator_discriminant (A : BilinearTwo) (a b c d g : ℝ)
    (non_scalar : Nonscalar A) (negative : a*c*g < 0)
    (vanishes : ∀ x, mv (affine A a b) (mv (affine A c d) x) = scale (-g) x) :
    0 < disc A := by
  let u := a*c*(A.a+A.d)+a*d+b*c
  have h1 := congrArg Prod.fst (vanishes (1,0))
  have h2 := congrArg Prod.snd (vanishes (1,0))
  have h3 := congrArg Prod.fst (vanishes (0,1))
  have h4 := congrArg Prod.snd (vanishes (0,1))
  simp only [mv,affine,scale] at h1 h2 h3 h4
  have h : u = 0 := by
    rcases non_scalar with h | h | h
    · apply (mul_eq_zero.mp (show A.b*u = 0 from ?_)).resolve_left h
      dsimp only [u]
      nlinarith only [h3]
    · apply (mul_eq_zero.mp (show A.c*u = 0 from ?_)).resolve_left h
      dsimp only [u]
      nlinarith only [h2]
    · apply (mul_eq_zero.mp (show (A.a-A.d)*u = 0 from ?_)).resolve_left (sub_ne_zero.mpr h)
      dsimp only [u]
      nlinarith only [h1,h4]
  have z : (2*a*c*A.a+a*d+b*c)^2 + 4*(a*c)^2*A.b*A.c =
      (a*d-b*c)^2-4*a*c*g := by
    calc
      _ = (a*d-b*c)^2-4*a*c*g +
          4*a*c*((a*A.a+b)*(c*A.a+d)+a*A.b*c*A.c+g) := by ring
      _ = _ := by
        have aux : (a*A.a+b)*(c*A.a+d)+a*A.b*c*A.c+g = 0 := by nlinarith only [h1]
        rw [aux]; ring
  have aux : 2*a*c*A.a+a*d+b*c = a*c*(A.a-A.d) := by
    dsimp only [u] at h
    linarith only [h]
  rw [aux] at z
  have hpos : 0 < (a*c)^2 * disc A := calc
    _ < (a*d-b*c)^2-4*a*c*g := by linarith only [negative,sq_nonneg (a*d-b*c)]
    _ = _ := by rw [← z]; unfold disc; ring
  exact pos_of_mul_pos_right hpos (sq_nonneg _)

/-- Real eigenvalue separation for both regular and singular skew compressions.
    The alternative on B is precisely what the skew compression supplies. -/
theorem compression_discriminant (A B C F : BilinearTwo) (a b c d : ℝ)
    (non_scalar : Nonscalar A) (negative : a*c*det F < 0)
    (compression : Function.Injective (mv B) ∨ A.b = A.c)
    (first : ∀ x, mv F (mv C x) = turn (mv B (mv (affine A a b) x)))
    (second : ∀ x, mv (tr F) (mv B x) = turn (mv C (mv (affine A c d) x))) :
    0 < disc A := by
  rcases compression with inj | symm
  · apply annihilator_discriminant A a b c d (det F) non_scalar negative
    intro x
    apply inj
    rw [jointly_annihilated A B C F a b c d first second, mv_scale]
  · unfold disc
    rw [symm]
    by_cases h : A.c = 0
    · have ne : A.a ≠ A.d := by simpa [Nonscalar,symm,h] using non_scalar
      simpa [h] using sq_pos_of_ne_zero (sub_ne_zero.mpr ne)
    · nlinarith only [sq_nonneg (A.a-A.d),sq_pos_of_ne_zero h]

def eigen (A : BilinearTwo) (r : ℝ) (x : Point) : Prop :=
  NonzeroPoint x ∧ mv A x = scale r x

private theorem eigen_of_char (A : BilinearTwo) (r : ℝ)
    (h : (A.a-r)*(A.d-r)-A.b*A.c = 0) : ∃ x, eigen A r x := by
  by_cases first : A.b ≠ 0 ∨ A.a ≠ r
  · refine ⟨(A.b,r-A.a), ?_, ?_⟩
    · rcases first with h | h
      · exact Or.inl h
      · exact Or.inr (sub_ne_zero.mpr h.symm)
    · apply Prod.ext <;> simp only [mv,scale] <;> nlinarith only [h]
  · push_neg at first
    obtain ⟨hb,ha⟩ := first
    by_cases second : A.c ≠ 0 ∨ A.d ≠ r
    · refine ⟨(r-A.d,A.c), ?_, ?_⟩
      · rcases second with h | h
        · exact Or.inr h
        · exact Or.inl (sub_ne_zero.mpr h.symm)
      · apply Prod.ext <;> simp only [mv,scale] <;> nlinarith only [h]
    · push_neg at second
      exact ⟨(1,0), Or.inl one_ne_zero, by simp [mv,scale,ha,second.1]⟩

theorem compression_eigenlines {A : BilinearTwo} (h : 0 < disc A) :
    ∃ r s x y, r < s ∧ eigen A r x ∧ eigen A s y := by
  let g := Real.sqrt (disc A)
  have sq : g^2 = disc A := Real.sq_sqrt h.le
  have pos : 0 < g := Real.sqrt_pos.mpr h
  let r := (A.a+A.d-g)/2
  let s := (A.a+A.d+g)/2
  unfold disc at sq
  have order : r < s := by dsimp only [r,s]; linarith only [pos]
  obtain ⟨x,hx⟩ := eigen_of_char A r (by dsimp only [r]; nlinarith only [sq])
  obtain ⟨y,hy⟩ := eigen_of_char A s (by dsimp only [s]; nlinarith only [sq])
  exact ⟨r,s,x,y,order,hx,hy⟩

/-- An eigenline with nonzero B-image satisfies the transfer relations
    directly. Endpoint eigenlines are handled using free complementary vectors. -/
theorem affine_eigen {A : BilinearTwo} {r : ℝ} {x : Point}
    (hx : eigen A r x) (a b : ℝ) : mv (affine A a b) x = scale (a*r+b) x := by
  have h₁ := congrArg Prod.fst hx.2
  have h₂ := congrArg Prod.snd hx.2
  simp only [mv,scale] at h₁ h₂
  apply Prod.ext
  · simp only [mv,affine,scale]
    nlinarith only [congrArg (fun u : ℝ => a*u) h₁]
  · simp only [mv,affine,scale]
    nlinarith only [congrArg (fun u : ℝ => a*u) h₂]

structure TransferLine (F : BilinearTwo) (a b c d r : ℝ) (h k : Point) : Prop where
  nonzero : NonzeroPoint k
  first : mv F k = scale (a*r+b) (turn h)
  second : mv (tr F) h = scale (c*r+d) (turn k)

theorem image_line {A B C F : BilinearTwo} {a b c d : ℝ}
    (first : ∀ x, mv F (mv C x) = turn (mv B (mv (affine A a b) x)))
    (second : ∀ x, mv (tr F) (mv B x) = turn (mv C (mv (affine A c d) x)))
    {r : ℝ} {x : Point} (hx : eigen A r x) (nz : NonzeroPoint (mv C x)) :
    TransferLine F a b c d r (mv B x) (mv C x) := by
  refine ⟨nz,?_,?_⟩
  · rw [first,affine_eigen hx,mv_scale,turn_scale]
  · rw [second,affine_eigen hx,mv_scale,turn_scale]

/-- Choose one of two eigenvectors so its entire support score has the
    desired strict sign. No regularity of the skew compression is assumed. -/
theorem select_line (A B C F Q : BilinearTwo) (a b c d t : ℝ)
    (non_scalar : Nonscalar A) (ha : 0 < a) (hc : 0 < t*c) (ht : t^2 = 1)
    (negative : t*det F < 0)
    (compression : Function.Injective (mv B) ∨ A.b = A.c)
    (first : ∀ x, mv F (mv C x) = turn (mv B (mv (affine A a b) x)))
    (second : ∀ x, mv (tr F) (mv B x) = turn (mv C (mv (affine A c d) x)))
    (division : ∀ x y, NonzeroPoint x → NonzeroPoint y →
      ¬ (evaluate F x y = 0 ∧ evaluate Q x y = 0))
    (realize : ℝ → Point → Point → Point → Prop)
    (line : ∀ r x, eigen A r x → ∃ h k, realize r x h k ∧ TransferLine F a b c d r h k) :
    ∃ r x h k, eigen A r x ∧ realize r x h k ∧ t*evaluate Q h k < 0 := by
  have sig : a*c*det F < 0 := calc
    _ = a*(t*c)*(t*det F) := by
      rw [show a*(t*c)*(t*det F) = t^2*(a*c*det F) by ring, ht, one_mul]
    _ < 0 := mul_neg_of_pos_of_neg (mul_pos ha hc) negative
  obtain ⟨r,s,x,y,rs,hx,hy⟩ := compression_eigenlines
    (compression_discriminant A B C F a b c d non_scalar sig compression first second)
  obtain ⟨h,k,r₁,l₁⟩ := line r x hx
  obtain ⟨u,v,r₂,l₂⟩ := line s y hy
  have prod₁ := transfer_product F _ _ _ _ l₁.nonzero l₁.first l₁.second
  have prod₂ := transfer_product F _ _ _ _ l₂.nonzero l₂.first l₂.second
  have ne : a*r+b ≠ a*s+b := ne_of_lt (add_lt_add_right (mul_lt_mul_of_pos_left rs ha) b)
  have slope : a*((c*r+d)-(c*s+d)) = t*(t*c)*((a*r+b)-(a*s+b)) := by
    rw [← mul_assoc t t c,← pow_two,ht,one_mul]
    ring
  have opposite := roots_opposite hc ha ht negative ne prod₁ prod₂ slope
  have scores := opposite_scores F Q division l₁.nonzero l₂.nonzero l₁.first l₂.first opposite
  by_cases side : t*evaluate Q h k < 0
  · exact ⟨r,x,h,k,hx,r₁,side⟩
  · refine ⟨s,y,u,v,hy,r₂,?_⟩
    apply lt_of_not_ge
    intro hpos
    have bad := mul_nonneg (le_of_not_gt side) hpos
    rw [mul_mul_mul_comm,← pow_two,ht,one_mul] at bad
    exact (not_lt_of_ge bad) scores

#print axioms compression_discriminant
#print axioms compression_eigenlines
#print axioms select_line

end LOCC.Transfer
