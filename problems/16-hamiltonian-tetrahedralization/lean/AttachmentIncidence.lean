import Std

/-!
Signed incidence obstructions for the two seven-point examples in
polygonal-stars.tex. A label is a bit mask on the seven vertices. In
particular cells and triangular faces have distinct labels. We use only
necessary conditions on an oriented simplicial chain and a spanning
circuit with fixed returns. No triangulation list is an input.
-/
namespace AttachmentIncidence
set_option maxHeartbeats 4000000
set_option maxRecDepth 18000

abbrev Row := Int × Int × Int × Int

def minor (a b c d e f g h i : Int) : Int :=
  a*(e*i-f*h) - b*(d*i-f*g) + c*(d*h-e*g)

def det (w x y z : Row) : Int :=
  let (a,b,c,d) := w
  let (e,f,g,h) := x
  let (i,j,k,l) := y
  let (r,s,t,u) := z
  a*minor f g h j k l s t u - b*minor e g h i k l r t u
    + c*minor e f h i j l r s u - d*minor e f g i j k r s t

def corners := List.range 7
def verts (t : Nat) := corners.filter (fun i => t.testBit i)
def join (f i : Nat) := f ||| (1 <<< i)
def faces (t : Nat) := (verts t).map (fun i => t ^^^ (1 <<< i))

structure Patch where
  rows : List Row
  ports : List Nat
  /-- Fixed triangles with an index on their interior side. -/
  walls : List (Nat × Nat)
  returns : List (Nat × Nat)

def Patch.orient (P : Patch) (f i : Nat) : Int :=
  match verts f with
  | [a,b,c] => det (P.rows[a]!) (P.rows[b]!) (P.rows[c]!) (P.rows[i]!)
  | _ => 0

def Patch.both (P : Patch) (f : Nat) : Bool :=
  (corners.any fun i => 0 < P.orient f i) &&
  (corners.any fun i => P.orient f i < 0)

/-- Fixed ports and possible exposed faces, even on nonsimplicial facets. -/
def Patch.exposed (P : Patch) (f : Nat) : Bool :=
  P.ports.contains f || !(P.both f)

def Patch.choices (P : Patch) (f : Nat) (v : Int) : List Nat :=
  (corners.filter fun i => 0 < P.orient f i * v).map (join f)

def Patch.side (P : Patch) (f t : Nat) : Int :=
  P.orient f ((verts (t ^^^ f)).headD 0)

def Patch.marked (P : Patch) (f : Nat) : Bool :=
  P.returns.any fun e => e.1 == f || e.2 == f

def touches (S : List Nat) (f : Nat) : Bool :=
  S.any fun t => (faces t).contains f

/-- A nonempty block spending both incidences of every cell on
internal links or returns. Some other mark is still outside. -/
def Patch.sealed (P : Patch) (S links : List Nat) : Bool :=
  !S.isEmpty &&
    (links.all fun f => !P.exposed f &&
      (S.eraseDups.filter fun t => (faces t).contains f).length == 2) &&
    (S.all fun t =>
      ((faces t).filter fun f => P.marked f || links.contains f).length == 2) &&
    (P.returns.all fun e => touches S e.1 == touches S e.2) &&
    (P.returns.any fun e => !touches S e.1)

def AtLeastOne (p : Nat → Prop) : List Nat → Prop
  | [] => False
  | a :: l => p a ∨ AtLeastOne p l

def AllOf (p : Nat → Prop) : List Nat → Prop
  | [] => True
  | a :: l => p a ∧ AllOf p l

/-- A relaxation of a circuit in a filling. The test on triples
of faces of a cell says that their selected count is one or two.
The only connectivity test retained forbids a sealed set of cells. -/
structure Pattern (P : Patch) where
  cell : Nat → Prop
  used : Nat → Prop
  cover : ∀ f i, (f,i) ∈ P.walls → AtLeastOne cell (P.choices f (P.orient f i))
  balance : ∀ t f, f ∈ faces t → P.exposed f = false → cell t →
    AtLeastOne cell (P.choices f (-P.side f t))
  same : ∀ s t f, f ∈ faces s → f ∈ faces t → s ≠ t →
    0 < P.side f s * P.side f t → cell s → cell t → False
  outer : ∀ f, P.exposed f = true → (used f ↔ P.marked f = true)
  lower : ∀ t g, g ∈ faces t → cell t → AtLeastOne used ((faces t).erase g)
  upper : ∀ t g, g ∈ faces t → cell t → ¬AllOf used ((faces t).erase g)
  connected : ∀ S links, P.sealed S links = true → ¬(AllOf cell S ∧ AllOf used links)

variable {P : Patch}

theorem wall (m : Pattern P) (f i : Nat) (L : List Nat)
    (hw : (f,i) ∈ P.walls) (h : P.choices f (P.orient f i) = L) :
    AtLeastOne m.cell L := h ▸ m.cover f i hw

theorem across (m : Pattern P) (t f : Nat) (L : List Nat)
    (hf : f ∈ faces t) (hi : P.exposed f = false)
    (h : P.choices f (-P.side f t) = L) :
    m.cell t → AtLeastOne m.cell L := fun a => h ▸ m.balance t f hf hi a

theorem mark (m : Pattern P) (f : Nat) (hf : P.exposed f = true)
    (h : P.marked f = true) : m.used f := (m.outer f hf).mpr h

theorem off (m : Pattern P) (f : Nat) (hf : P.exposed f = true)
    (h : P.marked f = false) : ¬ m.used f := by
  intro a
  have b := (m.outer f hf).mp a
  simp [h] at b

theorem minimum (m : Pattern P) (t g : Nat) (L : List Nat)
    (hg : g ∈ faces t) (h : (faces t).erase g = L) :
    m.cell t → AtLeastOne m.used L := fun a => h ▸ m.lower t g hg a

theorem maximum (m : Pattern P) (t g : Nat) (L : List Nat)
    (hg : g ∈ faces t) (h : (faces t).erase g = L) :
    m.cell t → ¬AllOf m.used L := fun a => h ▸ m.upper t g hg a

/-- a,b,c,z,d,p,x in this order. The contacts are pbc and pda. -/
def star : Patch where
  rows := [(2,0,1,2),(0,2,2,3),(-2,-1,3,4),(-5,-5,10,11),(-1,-2,3,4),
           (0,0,1,1),(0,0,0,1)]
  ports := [35,38,44,56,49]
  walls := [(35,6),(38,6),(44,6),(56,6),(49,6)]
  returns := [(38,49)]

/-- s,b,t,u,q,v,p in this order. In addition to the six lateral
ports the triangular attachments sbt and uqv must be covered. -/
def twoTips : Patch where
  rows := [(-2,-2,0,1),(0,-3,3,4),(2,-2,0,1),(2,2,0,1),(0,3,3,4),
           (-2,2,0,1),(0,0,1,1)]
  ports := [67,70,76,88,112,97]
  walls := [(67,2),(70,0),(76,0),(88,0),(112,0),(97,1),(7,6),(56,6)]
  returns := [(67,70),(76,97),(88,112)]

theorem star_impossible : ¬ Nonempty (Pattern star) := by
  rintro ⟨m⟩
  have h1 := off m 81 (by decide) (by decide) -- -adx
  have h2 := off m 35 (by decide) (by decide) -- -abp
  have h3 := off m 76 (by decide) (by decide) -- -czx
  have h4 := off m 70 (by decide) (by decide) -- -bcx
  have h5 := off m 14 (by decide) (by decide) -- -bcz
  have h6 := off m 67 (by decide) (by decide) -- -abx
  have h7 := off m 25 (by decide) (by decide) -- -azd
  have h8 := minimum m 78 74 [76,70,14] (by decide) (by decide) -- -bczx czx bcx bcz
  have h9 := across m 106 74 [78] (by decide) (by decide) (by decide) -- -bzpx bczx
  have h10 := off m 88 (by decide) (by decide) -- -zdx
  have h11 := minimum m 89 73 [88,81,25] (by decide) (by decide) -- -azdx zdx adx azd
  have h12 := across m 77 73 [89] (by decide) (by decide) (by decide) -- -aczx azdx
  have h13 := off m 28 (by decide) (by decide) -- -czd
  have h14 := off m 56 (by decide) (by decide) -- -zdp
  have h15 := off m 44 (by decide) (by decide) -- -czp
  have h16 := across m 90 74 [78] (by decide) (by decide) (by decide) -- -bzdx bczx
  have h17 := minimum m 60 52 [56,44,28] (by decide) (by decide) -- -czdp zdp czp czd
  have h18 := mark m 38 (by decide) (by decide) -- bcp
  have h19 := wall m 44 6 [45,60,108] (by decide) (by decide) -- aczp czdp czpx
  have h20 := across m 45 13 [29,77] (by decide) (by decide) (by decide) -- -aczp aczd aczx
  have h21 := across m 120 104 [106,108] (by decide) (by decide) (by decide) -- -zdpx bzpx czpx
  have h22 := m.same 30 29 28 (by decide) (by decide) (by decide) (by decide) -- -bczd -aczd
  have h23 := across m 58 26 [30,90] (by decide) (by decide) (by decide) -- -bzdp bczd bzdx
  have h24 := wall m 56 6 [58,60,120] (by decide) (by decide) -- bzdp czdp zdpx
  have h25 := minimum m 108 104 [100,76,44] (by decide) (by decide) -- -czpx cpx czx czp
  have h26 := across m 108 100 [102] (by decide) (by decide) (by decide) -- -czpx bcpx
  have h27 := across m 102 98 [99] (by decide) (by decide) (by decide) -- -bcpx abpx
  have h28 := minimum m 99 97 [98,67,35] (by decide) (by decide) -- -abpx bpx abx abp
  have h29 := maximum m 102 70 [100,98,38] (by decide) (by decide) -- -bcpx -cpx -bpx -bcp
  simp only [AtLeastOne, AllOf, or_false, and_true] at *
  have a : ¬m.cell 78 := fun k => (h8 k).elim h3 (fun w => w.elim h4 h5)
  have b : ¬m.cell 89 := fun k => (h11 k).elim h10 (fun w => w.elim h1 h7)
  have c : ¬m.cell 60 := fun k => (h17 k).elim h14 (fun w => w.elim h15 h13)
  have d : ¬m.cell 108 := by
    intro k
    have l := h26 k
    have i := (h25 k).resolve_right (fun w => w.elim h3 h15)
    have j := (h28 (h27 l)).resolve_right (fun w => w.elim h6 h2)
    exact h29 l ⟨i,j,h18⟩
  have e := h19.resolve_right (fun w => w.elim c d)
  have f := h24.resolve_right (fun w => w.elim c (fun k => (h21 k).elim (fun l => a (h9 l)) d))
  exact h22 ((h23 f).resolve_right fun k => a (h16 k))
    ((h20 e).resolve_right fun k => b (h12 k))

/-- Same points, now with a second exterior return over cz and zd. -/
def fourMarks := { star with returns := [(38,49), (44,56)] }

theorem fourMarks_impossible : ¬ Nonempty (Pattern fourMarks) := by
  rintro ⟨m⟩
  have h1 := off m 14 (by decide) (by decide) -- -bcz
  have h2 := mark m 38 (by decide) (by decide) -- bcp
  have h3 := off m 67 (by decide) (by decide) -- -abx
  have h4 := off m 88 (by decide) (by decide) -- -zdx
  have h5 := m.connected [60] [] (by decide) -- -czdp
  have h6 := off m 35 (by decide) (by decide) -- -abp
  have h7 := off m 70 (by decide) (by decide) -- -bcx
  have h8 := off m 81 (by decide) (by decide) -- -adx
  have h9 := off m 76 (by decide) (by decide) -- -czx
  have h10 := minimum m 78 74 [76,70,14] (by decide) (by decide) -- -bczx czx bcx bcz
  have h11 := across m 106 74 [78] (by decide) (by decide) (by decide) -- -bzpx bczx
  have h12 := across m 90 74 [78] (by decide) (by decide) (by decide) -- -bzdx bczx
  have h13 := off m 25 (by decide) (by decide) -- -azd
  have h14 := minimum m 89 73 [88,81,25] (by decide) (by decide) -- -azdx zdx adx azd
  have h15 := across m 77 73 [89] (by decide) (by decide) (by decide) -- -aczx azdx
  have h16 := across m 105 73 [89] (by decide) (by decide) (by decide) -- -azpx azdx
  have h17 := across m 108 104 [105,120] (by decide) (by decide) (by decide) -- -czpx azpx zdpx
  have h18 := across m 120 104 [106,108] (by decide) (by decide) (by decide) -- -zdpx bzpx czpx
  have h19 := wall m 56 6 [58,60,120] (by decide) (by decide) -- bzdp czdp zdpx
  have h20 := across m 58 26 [30,90] (by decide) (by decide) (by decide) -- -bzdp bczd bzdx
  have h21 := m.same 30 29 28 (by decide) (by decide) (by decide) (by decide) -- -bczd -aczd
  have h22 := wall m 44 6 [45,60,108] (by decide) (by decide) -- aczp czdp czpx
  have h23 := across m 45 13 [29,77] (by decide) (by decide) (by decide) -- -aczp aczd aczx
  have h24 := across m 120 112 [113] (by decide) (by decide) (by decide) -- -zdpx adpx
  have h25 := across m 108 100 [102] (by decide) (by decide) (by decide) -- -czpx bcpx
  have h26 := across m 113 97 [99] (by decide) (by decide) (by decide) -- -adpx abpx
  have h27 := m.connected [108,120] [104] (by decide) -- -czpx -zdpx -zpx
  have h28 := minimum m 108 44 [104,100,76] (by decide) (by decide) -- -czpx zpx cpx czx
  have h29 := minimum m 99 97 [98,67,35] (by decide) (by decide) -- -abpx bpx abx abp
  have h30 := maximum m 102 70 [100,98,38] (by decide) (by decide) -- -bcpx -cpx -bpx -bcp
  simp only [AtLeastOne, AllOf, or_false, and_true] at *
  have a : ¬m.cell 78 := fun k => (h10 k).elim h9 (fun w => w.elim h7 h1)
  have b : ¬m.cell 89 := fun k => (h14 k).elim h4 (fun w => w.elim h8 h13)
  have c : ¬m.cell 108 := by
    intro r
    have s := (h17 r).resolve_left fun k => b (h16 k)
    have q := (h28 r).resolve_left (fun l => h27 ⟨⟨r,s⟩,l⟩)
    have u := (h29 (h26 (h24 s))).resolve_right (fun w => w.elim h3 h6)
    exact h30 (h25 r) ⟨q.resolve_right h9,u,h2⟩
  have d := h22.resolve_right (fun w => w.elim h5 c)
  have e : ¬m.cell 120 := fun k => (h18 k).elim (fun l => a (h11 l)) c
  have f := h19.resolve_right (fun w => w.elim h5 e)
  exact h21 ((h20 f).resolve_right fun k => a (h12 k))
    ((h23 d).resolve_right fun k => b (h15 k))

theorem twoTips_impossible : ¬ Nonempty (Pattern twoTips) := by
  rintro ⟨m⟩
  have h1 := mark m 112 (by decide) (by decide) -- qvp
  have h2 := off m 56 (by decide) (by decide) -- -uqv
  have h3 := mark m 88 (by decide) (by decide) -- uqp
  have h4 := mark m 97 (by decide) (by decide) -- svp
  have h5 := off m 37 (by decide) (by decide) -- -stv
  have h6 := mark m 67 (by decide) (by decide) -- sbp
  have h7 := off m 44 (by decide) (by decide) -- -tuv
  have h8 := m.connected [120] [] (by decide) -- -uqvp
  have h9 := m.connected [71] [] (by decide) -- -sbtp
  have h10 := mark m 76 (by decide) (by decide) -- tup
  have h11 := across m 105 104 [120] (by decide) (by decide) (by decide) -- -suvp uqvp
  have h12 := off m 41 (by decide) (by decide) -- -suv
  have h13 := off m 7 (by decide) (by decide) -- -sbt
  have h14 := across m 23 22 [86] (by decide) (by decide) (by decide) -- -sbtq btqp
  have h15 := across m 83 19 [23,27] (by decide) (by decide) (by decide) -- -sbqp sbtq sbuq
  have h16 := across m 75 73 [89,105] (by decide) (by decide) (by decide) -- -sbup suqp suvp
  have h17 := wall m 67 2 [71,75,83,99] (by decide) (by decide) -- sbtp sbup sbqp sbvp
  have h18 := m.connected [99,78] [] (by decide) -- -sbvp -btup
  have h19 := across m 15 14 [78] (by decide) (by decide) (by decide) -- -sbtu btup
  have h20 := wall m 7 6 [15,23,39,71] (by decide) (by decide) -- sbtu sbtq sbtv sbtp
  have h21 := maximum m 99 98 [97,67,35] (by decide) (by decide) -- -sbvp -svp -sbp -sbv
  have h22 := minimum m 39 38 [37,35,7] (by decide) (by decide) -- -sbtv stv sbv sbt
  have h23 := maximum m 113 81 [112,97,49] (by decide) (by decide) -- -sqvp -qvp -svp -sqv
  have h24 := across m 89 25 [57] (by decide) (by decide) (by decide) -- -suqp suqv
  have h25 := minimum m 57 25 [56,49,41] (by decide) (by decide) -- -suqv uqv sqv suv
  have h26 := across m 27 25 [57] (by decide) (by decide) (by decide) -- -sbuq suqv
  have h27 := across m 86 84 [92] (by decide) (by decide) (by decide) -- -btqp tuqp
  have h28 := maximum m 92 84 [88,76,28] (by decide) (by decide) -- -tuqp -uqp -tup -tuq
  have h29 := minimum m 60 52 [56,44,28] (by decide) (by decide) -- -tuqv uqv tuv tuq
  have h30 := across m 92 28 [29,60] (by decide) (by decide) (by decide) -- -tuqp stuq tuqv
  have h31 := across m 29 25 [57] (by decide) (by decide) (by decide) -- -stuq suqv
  have h32 := across m 57 49 [113] (by decide) (by decide) (by decide) -- -suqv sqvp
  simp only [AtLeastOne, AllOf, or_false, and_true] at *
  have a : ¬m.cell 57 := by
    intro k
    have i := ((h25 k).resolve_left h2).resolve_right h12
    exact h23 (h32 k) ⟨h1,h4,i⟩
  have b : ¬m.cell 92 := by
    intro k
    have l := (h30 k).resolve_left (fun r => a (h31 r))
    have i := (h29 l).resolve_left h2 |>.resolve_left h7
    exact h28 k ⟨h3,h10,i⟩
  have c : ¬m.cell 23 := fun k => b (h27 (h14 k))
  have d : ¬m.cell 83 := fun k => (h15 k).elim c (fun l => a (h26 l))
  have e : ¬m.cell 75 := fun k => (h16 k).elim (fun l => a (h24 l)) (fun l => h8 (h11 l))
  have f := ((h17.resolve_left h9).resolve_left e).resolve_left d
  have g : ¬m.cell 39 := fun k => h21 f ⟨h4,h6,((h22 k).resolve_left h5).resolve_right h13⟩
  have j := h20.resolve_right (fun w => w.elim c (fun r => r.elim g h9))
  exact h18 ⟨f,h19 j⟩

#print axioms star_impossible
#print axioms fourMarks_impossible
#print axioms twoTips_impossible
end AttachmentIncidence
