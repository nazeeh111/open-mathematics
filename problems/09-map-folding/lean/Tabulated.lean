import GridSegments
import ProgramEncoding
import SparseNames
import Serialized

/-!
Tabulate repeated lookups in the executable reduction. The equality
at the end is for the whole serialized word, including every turn
and every crease internal to a block.
-/
namespace ThreeRows.Tabulated
open Transmission Columns Lift

structure Table (α : Type) where
  look : Nat → α

variable {α : Type}

@[noinline] def table (n : Nat) (f : Nat → α) : Table α :=
  let data := Array.ofFn (fun i : Fin n => f i.val)
  ⟨fun i => if h : i < data.size then data[i] else f i⟩

@[simp] theorem lookup (n : Nat) (f : Nat → α) : (table n f).look = f := by
  funext i
  simp [table]

def prepared (f : Program) : Program :=
  let t := table f.tests fun k => table f.p (f.tile k)
  { f with tile := fun k => (t.look k).look }

@[simp] theorem prepare_eq (f : Program) : prepared f = f := by
  simp [prepared]

def search (a : Table Nat) : Nat → Nat → Nat × Nat
  | 0, _ => (0,0)
  | i+1, k => if k < a.look i then search a i k else (i,k-a.look i)

@[noinline] def locator (w : Nat → Nat) (n : Nat) : Table (Nat × Nat) :=
  let a := table n (sums w)
  ⟨search a n⟩

@[simp] theorem locator_eq (w : Nat → Nat) (n : Nat) :
    (locator w n).look = locate w n := by
  have eq (k : Nat) : search (table n (sums w)) k = locate w k := by
    induction k with
    | zero => rfl
    | succ k ih => funext j; simp only [search,lookup,ih,locate]
  exact eq n

structure Plan where
  cell : Nat → Nat → Cell
  arrows : Nat → Nat → List Arrow

/-- Take the three lookup tables as evaluated arguments. Keeping this
loop separate prevents the compiler from rebuilding tables at each
column lookup. -/
@[noinline] def positions (n : Nat) (lengths : Table Nat)
    (which : Table (Nat × Nat)) (locs : Table (Table (Nat × Nat))) :
    Table (Nat × Nat × Nat) :=
  table n fun k =>
    let (i,t) := which.look k
    let (s,c) := (locs.look i).look (rev i (lengths.look i) t)
    (s,i,c)

@[noinline] def layout (f : Program) : Plan :=
  let lengths := table f.p (Columns.length f)
  let which := locator lengths.look f.p
  let locs := table f.p (fun i => locator (widths f i) (finish f+1))
  let pos := positions (columns f) lengths which locs
  let ar := table (finish f+1) fun s => table f.p (internal f s)
  { cell := fun r k =>
      let (s,i,c) := pos.look k
      site f i s r c
    arrows := fun s => (ar.look s).look }

@[simp] theorem cell_eq (f : Program) :
    (layout f).cell = localCell f := by
  funext r k
  simp only [layout,positions,lookup,locator_eq,localCell,site]

@[simp] theorem arrows_eq (f : Program) :
    (layout f).arrows = internal f := by
  simp [layout]

def dir (f : Program) (t : Plan) (x y : Cell) (p : Nat) : Bool :=
  if x.i = y.i then
    if x.s = y.s then decide ((⟨x.a,y.a,p⟩ : Arrow) ∈ t.arrows x.s x.i)
    else decide (x.s < y.s)
  else x.i == lowPass f (min x.i y.i) (row f x)

theorem dir_eq (f : Program) : dir f (layout f) = direction f := by
  funext x y p
  simp [dir,direction]

def label {n : Nat} (f : Program) (t : Plan) (e : MapFolding.Segment n) : Bool :=
  let a := natural e
  let get (x : MapFolding.Cell n) := t.cell x.1.val x.2.val
  even a.lower == dir f t (get a.lower) (get a.upper) (Physical.side a.side)

/-- Pass the width as an explicit argument once, including at runtime.
Inferring it from the program at every hinge would repeat the width sum. -/
@[noinline] def sheet (n : Nat) (f : Program) : MapFolding.Assignment n :=
  let t := layout f
  { horizontalMountain := fun e => label f t (.inl e)
    verticalMountain := fun e => label f t (.inr e) }

def build (f : Program) := sheet (columns f) f

theorem build_eq (f : Program) : build f = assignment f := by
  simp only [build,sheet,assignment,label,mountain,dir_eq,cell_eq,arrowBit,atFace]

def word (f : Program) := Physical.serialize (build (prepared f))

theorem word_eq (f : Program) :
    word f = Physical.serialize (assignment f) := by
  rw [word,prepare_eq,build_eq]

def compile (s : Source.Input) := word (Encoding.program (Source.rename s))

end ThreeRows.Tabulated
