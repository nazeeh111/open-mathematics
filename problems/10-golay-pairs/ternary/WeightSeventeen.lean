import Packing

/-! Entries 33 through 44 of pairs.tsv. F uses the two recorded supports.
R reverses the second. Each statement tests at most two sites. -/
namespace GolayTile
set_option maxHeartbeats 10000000
set_option maxRecDepth 40000
set_option Elab.async false

def certify (v : List P × List P) : Bool :=
  fail v.1 v.1 v.2 && separate v.1 v.2 && decide (v.1.toFinset.card=17)

def row33F : List P × List P :=
  ([(0,0), (1,0), (2,0), (3,0), (5,0), (7,0), (8,0), (10,0), (12,0),
    (0,1), (1,1), (2,1), (4,1), (8,1), (9,1), (10,1), (12,1)], [(4, 0)])
lemma test33F : certify row33F=true := by decide +kernel

def row33R : List P × List P :=
  ([(0,0), (1,0), (2,0), (3,0), (5,0), (7,0), (8,0), (10,0), (12,0),
    (0,1), (2,1), (3,1), (4,1), (8,1), (10,1), (11,1), (12,1)], [(4, 0)])
lemma test33R : certify row33R=true := by decide +kernel

def row34F : List P × List P :=
  ([(0,0), (1,0), (2,0), (3,0), (5,0), (7,0), (9,0), (10,0), (12,0), (13,0),
    (0,1), (3,1), (6,1), (7,1), (8,1), (9,1), (13,1)], [(4, 0)])
lemma test34F : certify row34F=true := by decide +kernel

def row34R : List P × List P :=
  ([(0,0), (1,0), (2,0), (3,0), (5,0), (7,0), (9,0), (10,0), (12,0), (13,0),
    (0,1), (4,1), (5,1), (6,1), (7,1), (10,1), (13,1)], [(4, 0)])
lemma test34R : certify row34R=true := by decide +kernel

def row35F : List P × List P :=
  ([(0,0), (1,0), (2,0), (4,0), (8,0), (10,0), (12,0), (13,0),
    (0,1), (3,1), (4,1), (5,1), (6,1), (7,1), (9,1), (10,1), (13,1)], [(3, 0), (9, 0)])
lemma test35F : certify row35F=true := by decide +kernel

def row35R : List P × List P :=
  ([(0,0), (1,0), (2,0), (4,0), (8,0), (10,0), (12,0), (13,0),
    (0,1), (3,1), (4,1), (6,1), (7,1), (8,1), (9,1), (10,1), (13,1)], [(3, 0), (9, 0)])
lemma test35R : certify row35R=true := by decide +kernel

def row36F : List P × List P :=
  ([(0,0), (1,0), (2,0), (4,0), (5,0), (6,0), (8,0), (9,0), (13,0),
    (0,1), (1,1), (3,1), (4,1), (5,1), (9,1), (11,1), (13,1)], [(3, 0)])
lemma test36F : certify row36F=true := by decide +kernel

def row36R : List P × List P :=
  ([(0,0), (1,0), (2,0), (4,0), (5,0), (6,0), (8,0), (9,0), (13,0),
    (0,1), (2,1), (4,1), (8,1), (9,1), (10,1), (12,1), (13,1)], [(3, 0)])
lemma test36R : certify row36R=true := by decide +kernel

def row37F : List P × List P :=
  ([(0,0), (1,0), (3,0), (6,0), (7,0), (10,0), (12,0), (13,0),
    (0,1), (1,1), (4,1), (5,1), (7,1), (8,1), (9,1), (12,1), (13,1)], [(6, 1)])
lemma test37F : certify row37F=true := by decide +kernel

def row37R : List P × List P :=
  ([(0,0), (1,0), (3,0), (6,0), (7,0), (10,0), (12,0), (13,0),
    (0,1), (1,1), (4,1), (5,1), (6,1), (8,1), (9,1), (12,1), (13,1)], [(7, 1)])
lemma test37R : certify row37R=true := by decide +kernel

def row38F : List P × List P :=
  ([(0,0), (1,0), (2,0), (3,0), (5,0), (11,0), (12,0), (14,0),
    (0,1), (1,1), (2,1), (3,1), (6,1), (9,1), (11,1), (12,1), (14,1)], [(4, 1), (8, 1)])
lemma test38F : certify row38F=true := by decide +kernel

def row38R : List P × List P :=
  ([(0,0), (1,0), (2,0), (3,0), (5,0), (11,0), (12,0), (14,0),
    (0,1), (2,1), (3,1), (5,1), (8,1), (11,1), (12,1), (13,1), (14,1)], [(4, 1), (10, 1)])
lemma test38R : certify row38R=true := by decide +kernel

def row39F : List P × List P :=
  ([(0,0), (2,0), (3,0), (4,0), (5,0), (7,0), (11,0), (14,0),
    (0,1), (2,1), (3,1), (5,1), (7,1), (8,1), (10,1), (11,1), (14,1)], [(8, 0)])
lemma test39F : certify row39F=true := by decide +kernel

def row39R : List P × List P :=
  ([(0,0), (2,0), (3,0), (4,0), (5,0), (7,0), (11,0), (14,0),
    (0,1), (3,1), (4,1), (6,1), (7,1), (9,1), (11,1), (12,1), (14,1)], [(8, 0)])
lemma test39R : certify row39R=true := by decide +kernel

def row40F : List P × List P :=
  ([(0,0), (2,0), (5,0), (6,0), (7,0), (9,0), (10,0), (11,0), (12,0), (14,0),
    (0,1), (3,1), (6,1), (7,1), (8,1), (9,1), (14,1)], [(8, 0)])
lemma test40F : certify row40F=true := by decide +kernel

def row40R : List P × List P :=
  ([(0,0), (2,0), (5,0), (6,0), (7,0), (9,0), (10,0), (11,0), (12,0), (14,0),
    (0,1), (5,1), (6,1), (7,1), (8,1), (11,1), (14,1)], [(8, 0)])
lemma test40R : certify row40R=true := by decide +kernel

def row41F : List P × List P :=
  ([(0,0), (3,0), (4,0), (6,0), (7,0), (11,0), (14,0), (15,0), (16,0), (20,0),
    (0,1), (3,1), (4,1), (7,1), (15,1), (16,1), (20,1)], [(10, 0), (8, 0)])
lemma test41F : certify row41F=true := by decide +kernel

def row41R : List P × List P :=
  ([(0,0), (3,0), (4,0), (6,0), (7,0), (11,0), (14,0), (15,0), (16,0), (20,0),
    (0,1), (4,1), (5,1), (13,1), (16,1), (17,1), (20,1)], [(10, 0), (8, 0)])
lemma test41R : certify row41R=true := by decide +kernel

def row42F : List P × List P :=
  ([(0,0), (2,0), (3,0), (5,0), (6,0), (10,0), (11,0), (21,0),
    (0,1), (2,1), (6,1), (8,1), (9,1), (11,1), (13,1), (18,1), (21,1)], [(10, 1), (12, 1)])
lemma test42F : certify row42F=true := by decide +kernel

def row42R : List P × List P :=
  ([(0,0), (2,0), (3,0), (5,0), (6,0), (10,0), (11,0), (21,0),
    (0,1), (3,1), (8,1), (10,1), (12,1), (13,1), (15,1), (19,1), (21,1)], [(11, 1), (5, 1)])
lemma test42R : certify row42R=true := by decide +kernel

def row43F : List P × List P :=
  ([(0,0), (1,0), (12,0), (13,0), (17,0), (18,0), (29,0), (30,0),
    (0,1), (2,1), (6,1), (10,1), (12,1), (14,1), (22,1), (24,1), (30,1)], [(18, 1)])
lemma test43F : certify row43F=true := by decide +kernel

def row43R : List P × List P :=
  ([(0,0), (1,0), (12,0), (13,0), (17,0), (18,0), (29,0), (30,0),
    (0,1), (6,1), (8,1), (16,1), (18,1), (20,1), (24,1), (28,1), (30,1)], [(12, 1)])
lemma test43R : certify row43R=true := by decide +kernel

def row44F : List P × List P :=
  ([(0,0), (3,0), (11,0), (16,0), (21,0), (29,0), (32,0),
    (0,1), (6,1), (8,1), (10,1), (12,1), (18,1), (20,1), (22,1), (24,1), (32,1)], [(16, 1)])
lemma test44F : certify row44F=true := by decide +kernel

def row44R : List P × List P :=
  ([(0,0), (3,0), (11,0), (16,0), (21,0), (29,0), (32,0),
    (0,1), (8,1), (10,1), (12,1), (14,1), (20,1), (22,1), (24,1), (26,1), (32,1)], [(16, 1)])
lemma test44R : certify row44R=true := by decide +kernel

def templates : List (List P × List P) := [
  row33F,
  row33R,
  row34F,
  row34R,
  row35F,
  row35R,
  row36F,
  row36R,
  row37F,
  row37R,
  row38F,
  row38R,
  row39F,
  row39R,
  row40F,
  row40R,
  row41F,
  row41R,
  row42F,
  row42R,
  row43F,
  row43R,
  row44F,
  row44R]

lemma tested : templates.all certify=true := by
  simp only [templates,List.all_cons,List.all_nil,
    test33F,
    test33R,
    test34F,
    test34R,
    test35F,
    test35R,
    test36F,
    test36R,
    test37F,
    test37R,
    test38F,
    test38R,
    test39F,
    test39R,
    test40F,
    test40R,
    test41F,
    test41R,
    test42F,
    test42R,
    test43F,
    test43R,
    test44F,
    test44R,
    Bool.and_true]

variable {G I : Type*} [AddCommGroup G] {S H : List P}

lemma verified (h : (S,H) ∈ templates) :
    (fail S S H=true ∧ separate S H=true) ∧ S.toFinset.card=17 := by
  have e := List.all_eq_true.mp tested (S,H) h
  simpa only [certify,Bool.and_eq_true,decide_eq_true_eq] using e

/-- The normalized list S and the specified test sites H are placed by
the same translation and possible reflection for each index. -/
theorem packing17 [Fintype I] (φ : P →+ G) (h : (S,H) ∈ templates)
    (p : Packing S φ I) (U : Finset G)
    (inside : ∀ i : I, ∀ u ∈ S ++ H, p.put i u ∈ U) :
    18*Fintype.card I ≤ U.card := by
  obtain ⟨⟨test,sep⟩,size⟩:=verified h
  have t:=pack_bound test sep p U inside
  rw [size,Nat.mul_comm] at t
  exact t

/-- Even an infinite abelian group cannot be tiled by these shapes. -/
theorem weight17 (φ : P →+ G)
    (h : S ∈ templates.map Prod.fst) : IsEmpty (Cover S φ) := by
  obtain ⟨⟨t,c⟩,ht,eq⟩ := List.mem_map.mp h
  change t=S at eq
  subst t
  exact no_cover (verified ht).1.1 φ

#print axioms weight17
#print axioms packing17
end GolayTile
