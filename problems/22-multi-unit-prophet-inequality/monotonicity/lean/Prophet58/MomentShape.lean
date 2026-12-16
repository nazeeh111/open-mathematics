import Prophet58.MomentTest

/-! A subdivision shape tells the kernel where to apply the scalar
test. A successful shape gives the full rectangle predicate. -/
namespace Prophet58.Moment.Jet

inductive Shape where
  | leaf
  | node (sw se nw ne : Shape)

def Shape.check : Shape → ℕ → ℕ → ℕ → ℕ → Bool
  | .leaf, _, i, j, m => box i j m
  | .node .., 0, _, _, _ => false
  | .node sw se nw ne, n+1, i, j, m =>
    sw.check n (2*i) (2*j) (2*m) && se.check n (2*i+1) (2*j) (2*m) &&
    nw.check n (2*i) (2*j+1) (2*m) && ne.check n (2*i+1) (2*j+1) (2*m)

theorem join (n i j m : ℕ)
    (sw : cover n (2*i) (2*j) (2*m) = true)
    (se : cover n (2*i+1) (2*j) (2*m) = true)
    (nw : cover n (2*i) (2*j+1) (2*m) = true)
    (ne : cover n (2*i+1) (2*j+1) (2*m) = true) :
    cover (n+1) i j m = true := by
  rw [cover,sw,se,nw,ne]
  exact Bool.or_true _

theorem shape_ok (s : Shape) (n i j m : ℕ) (h : s.check n i j m = true) :
    cover n i j m = true := by
  induction s generalizing n i j m with
  | leaf =>
    rw [Shape.check] at h
    cases n with
    | zero => exact h
    | succ n => rw [cover,h];rfl
  | node sw se nw ne hs ht hu hv =>
    cases n with
    | zero => contradiction
    | succ n =>
      simp only [Shape.check,Bool.and_eq_true] at h
      exact join n i j m (hs _ _ _ _ h.1.1.1) (ht _ _ _ _ h.1.1.2)
        (hu _ _ _ _ h.1.2) (hv _ _ _ _ h.2)

end Prophet58.Moment.Jet
