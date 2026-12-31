import Monotone.PrivateMarks

/-! The private-mark test without enumerating marked subsets of the
slots. A row is active when it uses a required position. We allow
identical columns in a partition, since the set of distinct columns
then has exactly the same cells. -/
namespace CubeTree.MarkSearch

variable {I J : Type}

/-- R j i means that row j uses slot i. -/
def active (R : J → I → Prop) (F : Set I) (j : J) : Prop :=
  ∃ i ∈ F, R j i

def same (R : J → I → Prop) (F : Set I) (j k : J) : Prop :=
  ∀ i ∈ F, R j i ↔ R k i

/-- Each nonempty trace class is exactly a marked column. -/
def valid (R : J → I → Prop) (M : Set I) : Prop :=
  ∀ j, active R M j → ∃ i ∈ M, ∀ k, R k i ↔ same R M j k

/-- The columns of P partition the active rows within blocks of F. -/
def cells (R : J → I → Prop) (F P : Set I) : Prop :=
  (∀ j, active R P j ↔ active R F j) ∧
  (∀ i ∈ P, ∀ j k, R j i → R k i → same R F j k) ∧
  ∀ i ∈ P, ∀ a ∈ P, ∀ j, R j i → R j a → ∀ k, R k i ↔ R k a

theorem necessary (R : J → I → Prop) (F M : Set I) (sub : F ⊆ M)
    (ok : valid R M) : ∃ P, cells R F P := by
  let P : Set I := {i | i ∈ M ∧ ∃ j, active R F j ∧ ∀ k, R k i ↔ same R M j k}
  have hit {i : I} (hi : i ∈ P) {j : J} (h : R j i) :
      active R F j ∧ ∀ k, R k i ↔ same R M j k := by
    obtain ⟨_,a,⟨v,hv,use⟩,all⟩ := hi
    have aj := (all j).mp h
    refine ⟨⟨v,hv,(aj v (sub hv)).mp use⟩, ?_⟩
    intro k
    rw [all k]
    exact ⟨fun ak x hx => (aj x hx).symm.trans (ak x hx),
      fun jk x hx => (aj x hx).trans (jk x hx)⟩
  refine ⟨P,?_,?_,?_⟩
  · intro j
    constructor
    · rintro ⟨i,hi,h⟩
      exact (hit hi h).1
    intro hj
    have hm : active R M j := by
      obtain ⟨i,hi,h⟩ := hj
      exact ⟨i,sub hi,h⟩
    obtain ⟨i,hi,all⟩ := ok j hm
    exact ⟨i,⟨hi,j,hj,all⟩,(all j).mpr (fun _ _ => Iff.rfl)⟩
  · intro i hi j k hj hk x hx
    exact ((hit hi hj).2 k).mp hk x (sub hx)
  intro i hi a ha j hj hv k
  exact ((hit hi hj).2 k).trans ((hit ha hv).2 k).symm

theorem sufficient (R : J → I → Prop) (F P : Set I) (ok : cells R F P) :
    valid R (F ∪ P) := by
  intro j hj
  have use : active R P j := by
    obtain ⟨i,hi,h⟩ := hj
    rcases hi with hF|hP
    · exact (ok.1 j).mpr ⟨i,hF,h⟩
    exact ⟨i,hP,h⟩
  obtain ⟨i,hi,h⟩ := use
  refine ⟨i,Or.inr hi,?_⟩
  intro k
  constructor
  · intro hk a ha
    rcases ha with hF|hP
    · exact ok.2.1 i hi j k h hk a hF
    exact ⟨fun ha => (ok.2.2 i hi a hP j h ha k).mp hk,
           fun ha => (ok.2.2 i hi a hP k hk ha j).mp h⟩
  intro eq
  exact (eq i (Or.inr hi)).mp h

theorem existence (R : J → I → Prop) (F : Set I) :
    (∃ M, F ⊆ M ∧ valid R M) ↔ ∃ P, cells R F P := by
  constructor
  · rintro ⟨M,sub,ok⟩
    exact necessary R F M sub ok
  rintro ⟨P,ok⟩
  exact ⟨F ∪ P,fun _ h => Or.inl h,sufficient R F P ok⟩

/-- Transfer under a fixed expansion of quotient rows. A marked
quotient row expands to an active old row. Every old column on these
expansions is constant, or the column of a single new mark. -/
theorem transfer {U V : Type} (R : J → I → Prop) (M : Set I)
    (Q : U → V → Prop) (N : Set V) (e : U → J)
    (nonempty : ∀ u, active Q N u → active R M (e u))
    (traces : ∀ u v, same R M (e u) (e v) ↔ same Q N u v)
    (shape : ∀ i ∈ M, (∀ u v, R (e u) i ↔ R (e v) i) ∨
                         ∃ p ∈ N, ∀ u, R (e u) i ↔ Q u p)
    (ok : valid R M) : valid Q N := by
  intro u hu
  obtain ⟨i,hi,all⟩ := ok (e u) (nonempty u hu)
  rcases shape i hi with const|⟨p,hp,member⟩
  · obtain ⟨p,hp,h⟩ := hu
    refine ⟨p,hp,?_⟩
    intro v
    have here := (all (e u)).mpr (fun _ _ => Iff.rfl)
    have eq := (traces u v).mp ((all (e v)).mp ((const u v).mp here))
    exact ⟨fun _ => eq,fun _ => (eq p hp).mp h⟩
  exact ⟨p,hp,fun v => (member v).symm.trans ((all (e v)).trans (traces u v))⟩

end CubeTree.MarkSearch
