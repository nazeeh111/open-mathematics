import Std

/- Choosing local columns while keeping the fundamental-cycle
evaluation map onto. Each coordinate has its own binary space. -/
namespace Quartic.Pivot

variable {I Z : Type} {P : I → Type}
abbrev Eval (P : I → Type) (Z : Type) := (i : I) → P i → Z → Bool

def Surj (M : Eval P Z) (x : ∀ i, P i) :=
  ∀ b : I → Bool, ∃ z, ∀ i, M i (x i) z = b i

inductive Spanned {A : Type} (zero : A) (add : A → A → A) (member : A → Prop) : A → Prop
| base : Spanned zero add member zero
| one (v : A) (ok : member v) : Spanned zero add member v
| plus (x y : A) (hx : Spanned zero add member x) (hy : Spanned zero add member y) :
    Spanned zero add member (add x y)

theorem detect {A : Type} {zero : A} {add : A → A → A} {member : A → Prop}
    {val : A → Bool} (z : val zero = false)
    (lin : ∀ a b, val (add a b) = (val a ^^ val b))
    {v : A} (span : Spanned zero add member v) (hit : val v = true) :
    ∃ x, member x ∧ val x = true := by
  induction span with
  | base => rw [z] at hit; contradiction
  | one x h => exact ⟨x,h,hit⟩
  | plus x y _ _ hx hy =>
    rw [lin] at hit
    cases a : val x
    · rw [a] at hit
      exact hy (by simpa using hit)
    · exact hx a

theorem replaceOne {M : Eval P Z} (add : Z → Z → Z)
    (lin : ∀ i x z w, M i x (add z w) = (M i x z ^^ M i x w))
    (member : ∀ i, P i → Prop)
    (hit : ∀ i x w, M i x w = true → ∃ y, member i y ∧ M i y w = true)
    {x : ∀ i, P i} (onto : Surj M x) (j : I) :
    ∃ y, Surj M y ∧ member j (y j) ∧ ∀ i, i ≠ j → y i = x i := by
  classical
  obtain ⟨w,hw⟩ := onto (fun i => decide (i = j))
  obtain ⟨a,good,yes⟩ := hit j (x j) w (by simpa using hw j)
  let y := fun i => if h : i = j then h.symm ▸ a else x i
  have same : ∀ i, i ≠ j → y i = x i := by intro i ne; simp [y,ne]
  have yj : y j = a := by simp [y]
  refine ⟨y, ?_,by rw [yj]; exact good,same⟩
  intro b
  obtain ⟨v,hv⟩ := onto b
  by_cases eq : M j a v = b j
  · refine ⟨v, fun i => ?_⟩
    by_cases e : i = j
    · subst i; rwa [yj]
    · rw [same i e,hv]
  · refine ⟨add v w,fun i => ?_⟩
    rw [lin]
    by_cases e : i = j
    · subst i
      rw [yj,yes]
      exact (show ∀ p q : Bool, p ≠ q → (p ^^ true) = q by decide) _ _ eq
    · rw [same i e,hv,hw]
      simp [e]

theorem chooseColumns (L : List I) (M : Eval P Z) (add : Z → Z → Z)
    (lin : ∀ i x z w, M i x (add z w) = (M i x z ^^ M i x w))
    (member : ∀ i, P i → Prop) (zero : ∀ i, P i)
    (sum : ∀ i, P i → P i → P i)
    (z : ∀ i w, M i (zero i) w = false)
    (lift : ∀ i a b w, M i (sum i a b) w = (M i a w ^^ M i b w))
    (gen : ∀ i x, Spanned (zero i) (sum i) (member i) x)
    (start : ∃ x, Surj M x) :
    ∃ x, Surj M x ∧ ∀ i ∈ L, member i (x i) := by
  have hit : ∀ i x w, M i x w = true → ∃ y, member i y ∧ M i y w = true := by
    intro i x w hx
    exact detect (val := fun p => M i p w) (z i w)
      (fun a b => lift i a b w) (gen i x) hx
  induction L with
  | nil =>
    obtain ⟨x,hx⟩ := start
    exact ⟨x,hx,by simp⟩
  | cons j L ih =>
    obtain ⟨x,hx,good⟩ := ih
    obtain ⟨y,onto,yj,other⟩ := replaceOne add lin member hit hx j
    refine ⟨y,onto,fun i hi => ?_⟩
    by_cases e : i = j
    · subst i; exact yj
    · rw [other i e]
      exact good i ((List.mem_cons.mp hi).resolve_left e)

theorem correctAll {M : Eval P Z} {x : ∀ i, P i} (h : Surj M x)
    (weight : I → Bool) : ∃ z, ∀ i, (weight i ^^ M i (x i) z) = false := by
  obtain ⟨z,hz⟩ := h weight
  exact ⟨z,fun i => by simp [hz]⟩

theorem countSites (c p odd privateCount localCount : Nat)
    (atNodes : privateCount = 2*localCount + odd)
    (spanning : c ≥ 2) (trees : 2*(c-1) ≤ p)
    (owned : p - 2*(c-1) ≤ odd) :
    (privateCount + p) - 2*(localCount + (p-(c-1))) = 2*c-2+odd-p ∧
    2*(localCount + (p-(c-1))) ≤ privateCount + p := by omega

end Quartic.Pivot
