import HypercentralImage

/-!
A subgroup of a nilpotent group that generates the abelianization
is the entire group. Descend through the upper central series one
term at a time.
-/

namespace UniversalInvolutionGroup.GroupLaws

variable (G : GroupLaws A)
local infixr:70 " * " => G.mul

structure Closed (S : A → Prop) : Prop where
  one : S G.one
  mul : ∀ {x y}, S x → S y → S (x*y)
  inv : ∀ {x}, S x → S (G.inv x)

def ModUpper (S : A → Prop) (n : Nat) (x : A) : Prop :=
  ∃ h z, S h ∧ G.UpperTerm n z ∧ x = h*z

theorem modUpper_of_mem {S : A → Prop} (n : Nat) {x : A} (h : S x) : G.ModUpper S n x :=
  ⟨x, G.one, h, G.upper_one n, (G.mulOne x).symm⟩

theorem modUpper_of_upper {S : A → Prop} (hs : G.Closed S)
    {n : Nat} {x : A} (h : G.UpperTerm n x) : G.ModUpper S n x :=
  ⟨G.one, x, hs.one, h, (G.oneMul x).symm⟩

theorem modUpper_closed {S : A → Prop} (hs : G.Closed S) (n : Nat) :
    G.Closed (G.ModUpper S n) where
  one := G.modUpper_of_mem n hs.one
  mul := by
    rintro x y ⟨a, u, ha, hu, rfl⟩ ⟨b, v, hb, hv, rfl⟩
    refine ⟨_, _, hs.mul ha hb, G.upper_mul (G.upper_conjugate hu b) hv, ?_⟩
    unfold conj
    have can (t z : A) : t * G.inv t * z = z := by rw [← G.assoc, G.mulInv, G.oneMul]
    simp only [G.assoc, can]
  inv := by
    rintro x ⟨a, u, ha, hu, rfl⟩
    refine ⟨_, _, hs.inv ha, G.upper_conjugate (G.upper_inv hu) (G.inv a), ?_⟩
    unfold conj
    rw [G.inv_mul, G.inv_inv, ← G.assoc, G.invMul, G.oneMul]

theorem comm_flip (x y : A) : G.comm x y = G.inv (G.comm y x) := by
  unfold comm
  simp only [G.inv_mul, G.inv_inv, G.assoc]

theorem modUpper_step {S : A → Prop} (hs : G.Closed S) {n : Nat}
    {x z : A} (hx : G.ModUpper S n x) (hz : G.UpperTerm (n+1) z) :
    G.ModUpper S n (G.conj x z) := by
  have h : G.UpperTerm n (G.comm x z) := by
    rw [G.comm_flip]
    exact G.upper_inv (hz x)
  have e : G.conj x z = x * G.comm x z := by
    change G.conj x z = x * G.inv x * G.conj x z
    rw [← G.assoc, G.mulInv, G.oneMul]
  rw [e]
  exact (G.modUpper_closed hs n).mul hx (G.modUpper_of_upper hs h)

theorem modUpper_comm {S : A → Prop} (hs : G.Closed S) {n : Nat}
    {x y : A} (hx : G.ModUpper S (n+1) x) (hy : G.ModUpper S (n+1) y) :
    G.ModUpper S n (G.comm x y) := by
  obtain ⟨a,u,ha,hu,rfl⟩ := hx
  obtain ⟨b,v,hb,hv,rfl⟩ := hy
  have hab : S (G.comm a b) :=
    hs.mul (hs.inv ha) (hs.mul (hs.inv hb) (hs.mul ha hb))
  have hav : G.UpperTerm n (G.comm a v) := by
    rw [G.comm_flip]
    exact G.upper_inv (hv a)
  rw [G.comm_mul_left, G.comm_mul_right a]
  apply (G.modUpper_closed hs n).mul
  · apply G.modUpper_step hs _ hu
    exact (G.modUpper_closed hs n).mul (G.modUpper_of_upper hs hav)
      (G.modUpper_step hs (G.modUpper_of_mem n hab) hv)
  · exact G.modUpper_of_upper hs (hu _)

/-- The second hypothesis expresses generation modulo all commutators. -/
theorem generate_from_abelianization {S : A → Prop} (hs : G.Closed S)
    (abelian : ∀ T, G.Closed T → (∀ x, S x → T x) → (∀ x y, T (G.comm x y)) → ∀ x, T x)
    (n : Nat) (nilp : ∀ x, G.UpperTerm n x) : ∀ x, S x := by
  have descent (k : Nat) (h : ∀ x, G.ModUpper S k x) : ∀ x, S x := by
    induction k with
    | zero =>
      intro x
      obtain ⟨a,u,ha,hu,rfl⟩ := h x
      rw [show u = G.one from hu, G.mulOne]
      exact ha
    | succ k ih =>
      apply ih
      exact abelian _ (G.modUpper_closed hs k) (fun _ => G.modUpper_of_mem k)
        (fun x y => G.modUpper_comm hs (h x) (h y))
  exact descent n (fun x => G.modUpper_of_upper hs (nilp x))

end UniversalInvolutionGroup.GroupLaws
