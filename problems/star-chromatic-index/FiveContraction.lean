import Lean

namespace FiveContraction

abbrev Vertex := Fin 5
abbrev Choice := Fin 3
abbrev Profile := Vertex → Choice
abbrev Assignment := Vertex → Vertex

/-- The least neighbor is paired with the neighbor of index choice + 1.
The two remaining neighbors are paired with each other. -/
def mate (v : Vertex) (choice : Choice) (u : Vertex) : Vertex :=
  let neighbors := (List.finRange 5).filter (· != v)
  let a := neighbors[0]!
  let b := neighbors[1]!
  let c := neighbors[2]!
  let d := neighbors[3]!
  let (p, q, r) := match choice.val with
    | 0 => (b, c, d)
    | 1 => (c, b, d)
    | _ => (d, b, c)
  if u == a then p else if u == p then a else if u == q then r else q

theorem mate_is_pairing : ∀ (v : Vertex) (choice : Choice) (u : Vertex),
    u = v ∨ (mate v choice u ≠ v ∧ mate v choice u ≠ u ∧
      mate v choice (mate v choice u) = u) := by native_decide

def color (p : Assignment) (u v : Vertex) : Fin 5 :=
  p u + p v

/-- A canonical pair of endpoints identifies each undirected edge of K₅. -/
def edge (u v : Vertex) : Vertex × Vertex :=
  if u ≤ v then (u, v) else (v, u)

def assignment (b c d e : Vertex) (v : Vertex) : Vertex :=
  match v.val with
  | 0 => 0
  | 1 => b
  | 2 => c
  | 3 => d
  | _ => e

def profile (a b c d e : Choice) (v : Vertex) : Choice :=
  match v.val with
  | 0 => a
  | 1 => b
  | 2 => c
  | 3 => d
  | _ => e

def DistinctResidues (p : Assignment) : Prop :=
  ∀ (u v : Vertex), p u = p v → u = v

instance (p : Assignment) : Decidable (DistinctResidues p) :=
  inferInstanceAs (Decidable (∀ (u v : Vertex), p u = p v → u = v))

def GoodStart (s : Profile) (p : Assignment) (a b : Vertex) : Prop :=
  let c := mate b (s b) a
  let d := mate c (s c) b
  let e := mate d (s d) c
  a = b ∨
  ([edge a b, edge b c, edge c d, edge d e].Nodup →
    color p a b ≠ color p c d ∨ color p b c ≠ color p d e)

instance (s : Profile) (p : Assignment) (a b : Vertex) : Decidable (GoodStart s p a b) := by
  unfold GoodStart
  dsimp only
  infer_instance

def good (s : Profile) (p : Assignment) : Prop :=
  DistinctResidues p ∧ ∀ (a b : Vertex), GoodStart s p a b

instance (s : Profile) (p : Assignment) : Decidable (good s p) := by
  unfold good
  infer_instance

/-- Check the 3^5 profiles with the residue at vertex 0 fixed to zero. The
witnesses are searched as a finite universal quantifier under negation. -/
private theorem checked_profiles :
    ∀ (a b c d e : Choice), ¬ ∀ (w x y z : Vertex),
      ¬ good (profile a b c d e) (assignment w x y z) := by native_decide

theorem fixed_first_residue (a b c d e : Choice) :
    ∃ (w x y z : Vertex), good (profile a b c d e) (assignment w x y z) := by
  classical
  by_cases h : ∃ (w x y z : Vertex), good (profile a b c d e) (assignment w x y z)
  · exact h
  · exact False.elim (checked_profiles a b c d e
      (fun w x y z hp => h ⟨w, x, y, z, hp⟩))

/-- Any paired trail in K₅ is determined by its first oriented edge. -/
theorem good_no_alternation {s : Profile} {p : Assignment} (hp : good s p)
    {a b c d e : Vertex} (hab : a ≠ b)
    (hc : c = mate b (s b) a) (hd : d = mate c (s c) b) (he : e = mate d (s d) c)
    (hEdges : [edge a b, edge b c, edge c d, edge d e].Nodup) :
    color p a b ≠ color p c d ∨ color p b c ≠ color p d e := by
  subst c
  subst d
  subst e
  exact (hp.2 a b).resolve_left hab hEdges

private theorem checked_surjectivity :
    ∀ (w x y z r : Vertex), DistinctResidues (assignment w x y z) →
      ¬ ∀ v, assignment w x y z v ≠ r := by native_decide

/-- Every local pairing profile admits a residue permutation with the required trail property. -/
theorem all_profiles_permutation (s : Profile) :
    ∃ (p : Assignment), good s p ∧ ∀ (r : Vertex), ∃ v, p v = r := by
  obtain ⟨w, x, y, z, hp⟩ := fixed_first_residue (s 0) (s 1) (s 2) (s 3) (s 4)
  refine ⟨assignment w x y z, ?_, ?_⟩
  · have h : profile (s 0) (s 1) (s 2) (s 3) (s 4) = s := by
      funext v
      obtain ⟨n, hn⟩ := v
      rcases n with _ | _ | _ | _ | _ | n
      all_goals first | rfl | omega
    exact h ▸ hp
  · intro r
    classical
    by_cases h : ∃ v, assignment w x y z v = r
    · exact h
    · exact False.elim (checked_surjectivity w x y z r hp.1 (fun v hv => h ⟨v, hv⟩))

theorem all_profiles (s : Profile) : ∃ (p : Assignment), good s p := by
  obtain ⟨p, hp, _⟩ := all_profiles_permutation s
  exact ⟨p, hp⟩

end FiveContraction
