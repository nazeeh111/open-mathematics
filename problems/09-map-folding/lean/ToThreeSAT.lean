import SparseNames
import JointFormula
import WordCheck

/-!
The reverse translation to the same explicit list of triples as the
forward reduction. A name is a base-(3n) pair of row-major cell IDs.
No extension variables are needed. Short clauses are padded by repetition.
-/
namespace ThreeRows.ToSAT
open MapFolding (Cell Assignment ValidStack)
open Physical

variable {n : Nat}

def name (a b : Cell n) := index a * (3*n) + index b

theorem index_bound (a : Cell n) : index a < 3*n := by
  unfold index
  have e : a.1.val = 0 ∨ a.1.val = 1 ∨ a.1.val = 2 := by omega
  rcases e with e|e|e <;> rw [e] <;> omega

theorem name_bound (a b : Cell n) : name a b < (3*n)^2 := by
  have h := Nat.mul_le_mul_right (3*n) (show index a+1 ≤ 3*n from index_bound a)
  have t := index_bound b
  rw [Nat.succ_mul] at h
  unfold name
  rw [Nat.pow_two]
  omega

def pair (hn : 0 < n) (k : Nat) : Cell n × Cell n :=
  (vertex hn (k / (3*n)),vertex hn (k % (3*n)))

theorem pair_name (hn : 0 < n) (a b : Cell n) :
    pair hn (name a b) = (a,b) := by
  rw [pair,name,Nat.mul_comm (index a),Nat.add_comm,
    Nat.add_mul_div_left _ _ (by omega),Nat.div_eq_of_lt (index_bound b),
    Nat.zero_add,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (index_bound b),
    vertex_index,vertex_index]

theorem name_pair (hn : 0 < n) (k : Nat) (hk : k < (3*n)^2) :
    name (pair hn k).1 (pair hn k).2 = k := by
  have h : k/(3*n) < 3*n := (Nat.div_lt_iff_lt_mul (by omega)).mpr
    (by rwa [←Nat.pow_two])
  simp only [pair,name,index_vertex hn h,index_vertex hn (Nat.mod_lt k (show 0 < 3*n by omega))]
  rw [Nat.mul_comm,Nat.div_add_mod]

def decode (n : Nat) (z : Nat → Bool) : Joint.Relation n :=
  fun a b => z (name a b) = true

noncomputable def encode (hn : 0 < n) (r : Joint.Relation n) (k : Nat) : Bool := by
  classical
  exact decide (r (pair hn k).1 (pair hn k).2)

theorem recover (hn : 0 < n) (r : Joint.Relation n) :
    decode n (encode hn r) = r := by
  funext a b
  simp [decode,encode,pair_name]

theorem unique (hn : 0 < n) (u v : Nat → Bool)
    (h : decode n u = decode n v) {k : Nat} (hk : k < (3*n)^2) : u k = v k := by
  have d := congrFun (congrFun h (pair hn k).1) (pair hn k).2
  simp only [decode,name_pair hn k hk] at d
  cases a : u k <;> cases b : v k <;> simp_all

def atom (a : Joint.Literal n) : Nat × Bool := (name a.x a.y, a.positive)

def triple (a b c : Nat × Bool) : Source.Clause := ⟨#[a,b,c],rfl⟩

def pad : Joint.Clause n → Source.Clause
  | [] => triple (0,true) (0,true) (0,true)
  | [a] => triple (atom a) (atom a) (atom a)
  | [a,b] => triple (atom a) (atom b) (atom b)
  | a::b::c::_ => triple (atom a) (atom b) (atom c)

def eval (z : Nat → Bool) (a : Nat × Bool) := z a.1 = a.2
def models (z : Nat → Bool) (c : Source.Clause) := ∃ i, eval z (c.get i)

private theorem at_three (z : Nat → Bool) (a b c : Nat × Bool) :
    models z (triple a b c) ↔ eval z a ∨ eval z b ∨ eval z c := by
  constructor
  · rintro ⟨i,h⟩
    have d : i = 0 ∨ i = 1 ∨ i = 2 := by
      rcases i with ⟨i,hi⟩
      rcases show i = 0 ∨ i = 1 ∨ i = 2 by omega with rfl|rfl|rfl
      · exact .inl rfl
      · exact .inr (.inl rfl)
      · exact .inr (.inr rfl)
    rcases d with rfl|rfl|rfl
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr h)
  · rintro (h|h|h)
    · exact ⟨0,h⟩
    · exact ⟨1,h⟩
    · exact ⟨2,h⟩

private theorem atom_iff (z : Nat → Bool) (a : Joint.Literal n) :
    eval z (atom a) ↔ Joint.holds (decode n z) a := by
  rcases a with ⟨x,y,p⟩
  cases p <;> simp [eval,atom,Joint.holds,decode]

private theorem nonempty (m : Assignment n) :
    ∀ c ∈ Joint.clauses m, 0 < c.length := by
  simp only [Joint.clauses,List.forall_mem_append,List.forall_mem_flatMap,List.forall_mem_map]
  simp [Joint.choice,Joint.trans,Joint.unit,Joint.apart,apply_ite List.length]
  all_goals first | omega | (constructor <;> intros <;> split <;> decide)

private theorem pad_iff (m : Assignment n) (z : Nat → Bool) (c : Joint.Clause n)
    (h : c ∈ Joint.clauses m) :
    models z (pad c) ↔ Joint.satisfied (decode n z) c := by
  have small := Joint.short m c h
  have big := nonempty m c h
  match c with
  | [] => contradiction
  | [a] => simp [pad,at_three,atom_iff,Joint.satisfied]
  | [a,b] => simp [pad,at_three,atom_iff,Joint.satisfied]
  | [a,b,c] => simp [pad,at_three,atom_iff,Joint.satisfied]
  | a::b::c::d::cs => simp at small

def formula (m : Assignment n) : Source.Input := (Joint.clauses m).map pad

theorem count (m : Assignment n) (hn : 0 < n) :
    (formula m).length = (3*n)^2 + (3*n)^3 + (5*n-3) + (5*n-3)^2 := by
  rw [formula,List.length_map,Joint.count m hn]

theorem assignment_iff (m : Assignment n) (z : Nat → Bool) :
    (∀ c ∈ formula m, models z c) ↔ ValidStack m (decode n z) := by
  rw [←Joint.correct,formula,List.forall_mem_map]
  exact forall_congr' fun c => forall_congr' fun h => pad_iff m z c h

theorem sat_iff (s : Source.Input) :
    Source.satisfiable s ↔ ∃ z, ∀ c ∈ s, models z c := by
  constructor
  · rintro ⟨z,h⟩
    refine ⟨z,fun c hc => ?_⟩
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hc
    exact h i
  · rintro ⟨z,h⟩
    exact ⟨z,fun j => h _ (List.get_mem _ j)⟩

theorem equivalent (m : Assignment n) (hn : 0 < n) :
    Source.satisfiable (formula m) ↔ ∃ o, ValidStack m o := by
  rw [sat_iff]
  constructor
  · rintro ⟨z,h⟩
    exact ⟨_,(assignment_iff m z).mp h⟩
  · rintro ⟨o,h⟩
    refine ⟨encode hn o,(assignment_iff _ _).mpr ?_⟩
    rwa [recover]

def impossibleWord : Source.Input :=
  [triple (0,true) (0,true) (0,true),triple (0,false) (0,false) (0,false)]

theorem rejected : ¬ Source.satisfiable impossibleWord := by
  simp [sat_iff,impossibleWord,at_three,eval]

def proper (w : Array Nat) (n : Nat) :=
  0 < n ∧ w.size = 5*n-3 ∧ ∀ b ∈ w, b = 0 ∨ b = 1

instance (w n) : Decidable (proper w n) := by unfold proper; infer_instance

def fromWord (w : Array Nat) : Source.Input :=
  let n := (w.size+3)/5
  if proper w n then formula (readLabels n w) else impossibleWord

theorem reverse_reduction (w : Array Nat) :
    accepts w ↔ Source.satisfiable (fromWord w) := by
  let n := (w.size+3)/5
  unfold accepts fromWord
  dsimp only
  by_cases h : proper w n
  · rw [if_pos h,equivalent _ h.1]
    exact ⟨fun h => h.2.2.2,fun g => ⟨h.1,h.2.1,h.2.2,g⟩⟩
  · rw [if_neg h]
    exact ⟨fun p => False.elim (h ⟨p.1,p.2.1,p.2.2.1⟩), fun p => False.elim (rejected p)⟩

def Limited (n : Nat) (c : Source.Clause) := ∀ i, (c.get i).1 < n

private theorem three_limits (x y z : Nat × Bool) (m : Nat)
    (hx : x.1 < m) (hy : y.1 < m) (hz : z.1 < m) :
    Limited m (triple x y z) := by
  rintro ⟨i,hi⟩
  rcases show i = 0 ∨ i = 1 ∨ i = 2 by omega with rfl|rfl|rfl
  · exact hx
  · exact hy
  · exact hz

theorem limited (m : Assignment n) :
    ∀ c ∈ formula m, Limited ((3*n)^2) c := by
  intro c hc
  obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hc
  have ne := nonempty m l hl
  match l with
  | [] => contradiction
  | [a] => exact three_limits _ _ _ _ (name_bound a.x a.y) (name_bound a.x a.y)
                         (name_bound a.x a.y)
  | [a,b] => exact three_limits _ _ _ _ (name_bound a.x a.y) (name_bound b.x b.y)
                         (name_bound b.x b.y)
  | a::b::c::_ => exact three_limits _ _ _ _ (name_bound a.x a.y) (name_bound b.x b.y)
                         (name_bound c.x c.y)

def extend {b} (z : Fin b → Bool) (i : Nat) := if h : i < b then z ⟨i,h⟩ else false

/-- With precisely the advertised name range, the layer orders and
satisfying assignments determine one another, with no extra choices. -/
theorem exact_image (m : Assignment n) (hn : 0 < n) (o : Joint.Relation n) :
    ValidStack m o ↔
      ∃ u : Fin ((3*n)^2) → Bool,
        (∀ c ∈ formula m, models (extend u) c) ∧ decode n (extend u) = o ∧
        ∀ v : Fin ((3*n)^2) → Bool, decode n (extend v) = o → v = u := by
  constructor
  · intro ok
    let u := fun i : Fin ((3*n)^2) => encode hn o i
    have h : decode n (extend u) = o := by
      funext a b
      simp [decode,extend,name_bound,u,encode,pair_name]
    refine ⟨u,(assignment_iff m _).mpr (by rwa [h]),h,?_⟩
    intro v hv
    funext i
    have same := unique hn (extend v) (extend u) (hv.trans h.symm) i.isLt
    simpa [extend] using same
  · rintro ⟨u,sat,rfl,_⟩
    exact (assignment_iff m _).mp sat

/-- The exact length and alphabet bound for the whole explicit translation. -/
theorem word_size (w : Array Nat) :
    let m := (w.size+3)/5
    if proper w m then
      (fromWord w).length = (3*m)^2+(3*m)^3+(5*m-3)+(5*m-3)^2 ∧
        ∀ c ∈ fromWord w, Limited ((3*m)^2) c
    else (fromWord w).length = 2 ∧ ∀ c ∈ fromWord w, Limited 1 c := by
  unfold fromWord
  dsimp only
  split
  next h => exact ⟨count _ h.1,limited _⟩
  next =>
    refine ⟨rfl,?_⟩
    intro c hc
    simp only [impossibleWord,List.mem_cons,List.not_mem_nil,or_false] at hc
    rcases hc with rfl|rfl <;> apply three_limits <;> decide

end ThreeRows.ToSAT
