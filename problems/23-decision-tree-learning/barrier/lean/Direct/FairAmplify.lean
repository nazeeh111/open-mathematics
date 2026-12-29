import Direct.FairVote

/-! Convert the amplification inequalities to actual small trees.
The randomness used to insert cliques can be fixed after averaging. -/
open UniformBarrier Finset Direct.Probe
open scoped Classical
noncomputable section
namespace Direct.Triples
set_option maxHeartbeats 2500000

variable {I W : Type} {s M h q d : ℕ}

def Cheap (f : Input I → Bool) (s : ℕ) :=
    ∃ t : UniformBarrier.Tree I, t.leaves ≤ s ∧ ∀ x, t.run x = f x

theorem then_test {g : Bool → Input I → Bool} {f : Input I → Bool}
    (p : Cheap f s) (b : ∀ x, Cheap (g x) d) :
    Cheap (fun x => g (f x) x) (s*d) := by
  obtain ⟨t,small,result⟩ := p
  choose u bound out using b
  let n := max (height (u false)) (height (u true))
  have cost (a : Bool) : height (u a) ≤ n ∧ (u a).leaves ≤ d := by
    refine ⟨?_,bound a⟩
    cases a
    · exact le_max_left _ _
    exact le_max_right _ _
  refine ⟨chain u t,(chain_cost u cost t).2.trans (Nat.mul_le_mul_right d small),?_⟩
  intro x
  rw [chain_run,out,result]

theorem three {f g h : Input I → Bool} (hf : Cheap f s) (hg : Cheap g s) (hh : Cheap h s) :
    Cheap (fun x => vote (f x) (g x) (h x)) (s^3) := by
  have z (a b c : Bool) : Cheap (fun _ : Input I => vote a b c) 1 :=
    ⟨.leaf _,le_rfl,fun _ => rfl⟩
  have p (a b : Bool) := then_test (g := fun c _ => vote a b c) hh (z a b)
  have r (a : Bool) := then_test (g := fun b x => vote a b (h x)) hg (p a)
  rw [show s^3 = s*(s*(s*1)) by ring]
  exact then_test (g := fun a x => vote a (g x) (h x)) hf r

def Value [Fintype W] (g : W → Input I → Bool) (f : Input I → Bool)
    (M k : ℕ) : Prop :=
  ∀ x, let e := total (fun w => g w x) (f x)
       4*M*e + Fintype.card W ≤ 2*M*Fintype.card W ∧
        (4*M+k)*e ≤ 4*M*Fintype.card W

theorem boost (i : ℕ) (hm : 0 < M) (g : W → Input I → Bool) (f : Input I → Bool)
    [Fintype W] [Nonempty W] (p : ∀ w, Cheap (g w) s) (h0 : Value g f M 0) :
    ∃ (V : Type) (_ : Fintype V) (_ : Nonempty V) (b : V → Input I → Bool),
      (∀ v, Cheap (b v) (s^(3^i))) ∧ Value b f M i := by
  induction i with
  | zero =>
    refine ⟨W,inferInstance,inferInstance,g,?_,h0⟩
    simpa using p
  | succ i ih =>
    obtain ⟨V,F,E,b,bound,val⟩ := ih
    let c (v : V × V × V) (x : Input I) := round (fun t => b t x) v
    refine ⟨V × V × V,inferInstance,inferInstance,c,?_,?_⟩
    · intro v
      rw [pow_succ, pow_mul]
      exact three (bound _) (bound _) (bound _)
    intro x
    have eq : Fintype.card (V × V × V) = (Fintype.card V)^3 := by
      rw [Fintype.card_prod,Fintype.card_prod]; ring
    rw [eq]
    exact contract hm (val x).1 (val x).2 (count (fun v => b v x) (f x))

theorem choose [Fintype W] [Nonempty W] {Z : Type} [Fintype Z]
    (f : W → Z → Bool) (b : Z → Bool)
    (all : ∀ z, d * total (fun i => f i z) (b z) ≤ Fintype.card W) :
    ∃ w : W, d * (univ.filter fun z => f w z ≠ b z).card ≤ Fintype.card Z := by
  by_contra! none
  have l := sum_lt_sum_of_nonempty univ_nonempty (fun w _ => none w)
  have r := sum_le_sum (s := univ) (fun z _ => all z)
  rw [sum_const,nsmul_eq_mul,Nat.cast_id,card_univ,← mul_sum] at l r
  simp only [total,loss,card_filter, ne_eq,ite_not] at l r
  rw [sum_comm] at l
  rw [mul_comm (Fintype.card W)] at l
  exact not_le_of_gt l r

theorem improve {f : Graph h → Input I → Bool} (large : 0 < h) (hm : 0 < M)
    (away : 4*M*q+h*h ≤ 2*M*(h*h)) (locality : Local f q)
    (yes : ∀ G w, Clique G w → Cheap (f G) s)
    (G : Graph h) (d : ℕ) {Z : Type} [Fintype Z] (draw : Z → Input I) :
    ∃ T : UniformBarrier.Tree I, T.leaves ≤ s^(3^(4*M*d)) ∧
      d*(univ.filter fun z => T.run (draw z) ≠ f G (draw z)).card ≤ Fintype.card Z := by
  let g := fun w => f (Plant.add G w)
  have p (w) : Cheap (g w) s := yes _ w (Plant.clique G w)
  have val : Value g (f G) M 0 := by
    intro x
    have key : total (fun w => g w x) (f G x) =
        (univ.filter fun w => f (Plant.add G w) x ≠ f G x).card := by
      simp only [g,total,loss,card_filter,ne_eq,ite_not]
    rw [key]
    constructor
    · have a := Nat.mul_le_mul_right (Fintype.card (Assignment h)) away
      have b := Nat.mul_le_mul_left (4*M) (Plant.changed locality G x)
      apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos large large)
      linarith only [a,b]
    rw [add_zero]
    exact Nat.mul_le_mul_left _ (card_le_univ _)
  letI : Nonempty (Assignment h) := ⟨id⟩
  obtain ⟨V,F,E,b,small,good⟩ := boost (4*M*d) hm g (f G) p val
  have short (z : Z) : d * total (fun v => b v (draw z)) (f G (draw z)) ≤ Fintype.card V := by
    have e := (good (draw z)).2
    apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos (by decide : 0 < 4) hm)
    rw [← mul_assoc]
    exact le_trans (Nat.mul_le_mul_right _ (Nat.le_add_left _ _)) e
  obtain ⟨v,check⟩ := choose (fun v z => b v (draw z)) (fun z => f G (draw z)) short
  obtain ⟨T,sz,hh⟩ := small v
  refine ⟨T,sz,?_⟩
  simpa only [hh] using check

end Direct.Triples
