import Branches

/-!
Branch flags in the unicyclic calculation. Reuse the realization
predicate and the basic propagation theorem of the earlier article.
The flag of a pair of layer bits is their sum. The two bits need not
be realized by the same assignment below the parent.
-/
namespace Branches

def Available (t : Branch) (a : Q) : Prop :=
  ∀ i, Fits t i (read a i)

def CanChange (t : Branch) : Prop :=
  ∃ a : Q, Available t a ∧ parity a ≠ total t

def Unequal (a b c : Bool) : Bool := !((a == b) && (b == c))

def mixed : Branch → Bool
  | .tip _ => false
  | .grow _ a b c =>
      mixed a ^^ mixed b ^^ mixed c ^^ Unequal (total a) (total b) (total c)

def baseBit : Branch → Bool
  | .tip m => low m
  | .grow w a b c => baseBit a ^^ baseBit b ^^ baseBit c ^^ w

def Gives (a b c : Q) (w : Bool) (d : Q) :=
  ∀ i : Bool, ∃ (j k l : Bool) (p : Q), (i ^^ j ^^ k ^^ l) = false ∧
    read p j = read a j ∧ read p k = read b k ∧ read p l = read c l ∧
    (read p i ^^ w) = read d i

instance decideGives (a b c : Q) (w : Bool) (d : Q) :
    Decidable (Gives a b c w d) := by unfold Gives; infer_instance

set_option maxHeartbeats 1200000
set_option maxRecDepth 8000

private theorem localTest : ∀ (a b c : Q) (w : Bool),
    (Gives a b c w (merge a b c w) ∧
      parity (merge a b c w) = (parity a ^^ parity b ^^ parity c)) ∧
    (low (merge a b c w) =
      (low a ^^ low b ^^ low c ^^ w ^^ Unequal (parity a) (parity b) (parity c)) ∨
      ∃ d : Q, parity d ≠ (parity a ^^ parity b ^^ parity c) ∧ Gives a b c w d) := by
  decide +kernel

private theorem realize {r s t : Branch} {a b c d : Q} {w : Bool}
    (ra : Available r a) (sb : Available s b) (tc : Available t c)
    (h : Gives a b c w d) : Available (.grow w r s t) d := by
  intro i
  obtain ⟨j,k,l,p,e,m,n,q,g⟩ := h i
  exact ⟨j,k,l,p,e,m.symm ▸ ra j,n.symm ▸ sb k,q.symm ▸ tc l,g⟩

private theorem propagate {r s t : Branch} (w : Bool) {a b c : Q}
    (ra : Available r a) (sb : Available s b) (tc : Available t c)
    (h : (parity a ^^ parity b ^^ parity c) ≠ (total r ^^ total s ^^ total t)) :
    CanChange (.grow w r s t) := by
  obtain ⟨d,e⟩ := (localTest a b c w).1
  exact ⟨_,realize ra sb tc d,by rw [e,total]; exact h⟩

/-- Formula for the first bit under the only obstruction to changing
the flag. The mixed count is the parity of the branched vertices
with exactly two marked incidences. -/
theorem firstBit (t : Branch) (h : ¬ CanChange t) :
    low (value t) = (baseBit t ^^ mixed t) := by
  induction t with
  | tip m => simp [value,baseBit,mixed]
  | grow w r s t ir is' it =>
    have a : Available r (value r) := (tree r).2
    have b : Available s (value s) := (tree s).2
    have c : Available t (value t) := (tree t).2
    have u : ∀ i j k l : Bool, i ≠ j →
        (i ^^ k ^^ l) ≠ (j ^^ k ^^ l) ∧ (k ^^ i ^^ l) ≠ (k ^^ j ^^ l) ∧
        (k ^^ l ^^ i) ≠ (k ^^ l ^^ j) := by decide
    have nr : ¬ CanChange r := by
      rintro ⟨x,v,f⟩
      apply h
      apply propagate w v b c
      rw [(tree s).1,(tree t).1]
      exact (u _ _ _ _ f).1
    have ns : ¬ CanChange s := by
      rintro ⟨x,v,f⟩
      apply h
      apply propagate w a v c
      rw [(tree r).1,(tree t).1]
      exact (u _ _ _ _ f).2.1
    have nt : ¬ CanChange t := by
      rintro ⟨x,v,f⟩
      apply h
      apply propagate w a b v
      rw [(tree r).1,(tree s).1]
      exact (u _ _ _ _ f).2.2
    rcases (localTest (value r) (value s) (value t) w).2 with e|⟨d,f,g⟩
    · rw [value,e,ir nr,is' ns,it nt,(tree r).1,(tree s).1,(tree t).1,baseBit,mixed]
      exact (show ∀ a b c x y z w m : Bool,
        (a ^^ x ^^ (b ^^ y) ^^ (c ^^ z) ^^ w ^^ m) =
          (a ^^ b ^^ c ^^ w ^^ (x ^^ y ^^ z ^^ m)) by decide) _ _ _ _ _ _ _ _
    · rw [(tree r).1,(tree s).1,(tree t).1] at f
      exact False.elim (h ⟨d,realize a b c g,f⟩)

end Branches
