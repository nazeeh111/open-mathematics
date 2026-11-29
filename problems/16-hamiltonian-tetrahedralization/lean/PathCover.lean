import Std

namespace PathCover

/-- Delete one unused image value when restricting an injection to a smaller domain. -/
private theorem fin_size {k m : Nat} (f : Fin k → Fin m)
    (inj : ∀ i j, f i = f j → i = j) : k ≤ m := by
  induction k generalizing m with
  | zero => omega
  | succ k ih =>
    cases m with
    | zero => exact Fin.elim0 (f (Fin.last k))
    | succ m =>
      let cut := (f (Fin.last k)).val
      have misses (i : Fin k) : (f i.castSucc).val ≠ cut := by
        intro h
        have e := inj _ _ (Fin.ext h)
        have := congrArg Fin.val e
        have := i.isLt
        simp at *
        omega
      let rank (i : Fin k) : Nat :=
        if (f i.castSucc).val < cut then (f i.castSucc).val else (f i.castSucc).val - 1
      have small (i : Fin k) : rank i < m := by
        have := misses i
        have := (f i.castSucc).isLt
        have hcut : cut < m+1 := (f (Fin.last k)).isLt
        unfold rank
        split <;> omega
      let restrict (i : Fin k) : Fin m := ⟨rank i, small i⟩
      have hinj (i j : Fin k) (h : restrict i = restrict j) : i = j := by
        have e : rank i = rank j := congrArg Fin.val h
        have hi := misses i
        have hj := misses j
        have orig : (f i.castSucc).val = (f j.castSucc).val := by
          unfold rank at e
          repeat' split at e
          all_goals omega
        exact Fin.ext (congrArg (@Fin.val (k+1)) (inj _ _ (Fin.ext orig)))
      exact Nat.succ_le_succ (ih restrict hinj)

/-- A nonempty vertex sequence; a singleton has two slots with the same endpoint. -/
structure Walk (V : Type) where
  first : V
  rest : List V

def endpoint {V : Type} (w : Walk V) (last : Bool) : V :=
  if last then w.rest.getLastD w.first else w.first

private def slot {p : Nat} (z : Fin p × Bool) : Fin (2*p) :=
  ⟨2*z.1.val + (if z.2 then 1 else 0), by
    have := z.1.isLt
    split <;> omega⟩

private theorem slot_inj {p : Nat} (z t : Fin p × Bool) (h : slot z = slot t) : z = t := by
  rcases z with ⟨a,s⟩
  rcases t with ⟨b,t⟩
  have e := congrArg Fin.val h
  cases s <;> cases t <;> simp [slot] at e ⊢
  all_goals first | exact Fin.ext (by omega) | omega

/-- Pairwise disjoint regions, each containing some endpoint of the given p walks,
    must fit into their 2p endpoint slots. A singleton walk needs no special case.
    The graph-specific reason that an intact region contains an endpoint is
    a separate input, supplied by the crossing/cycle contradiction in prose. -/
theorem endpoint_bound {V : Type} {k p : Nat} (walk : Fin p → Walk V)
    (region : Fin k → V → Prop)
    (disjoint : ∀ i j v, region i v → region j v → i = j)
    (required : ∀ i, ∃ z : Fin p × Bool, region i (endpoint (walk z.1) z.2)) :
    k ≤ 2*p := by
  let witness (i : Fin k) := Classical.choose (required i)
  have inside (i : Fin k) : region i (endpoint (walk (witness i).1) (witness i).2) :=
    Classical.choose_spec (required i)
  apply fin_size (fun i => slot (witness i))
  intro i j h
  have same := slot_inj _ _ h
  exact disjoint i j _ (inside i) (same ▸ inside j)

end PathCover

#print axioms PathCover.endpoint_bound
