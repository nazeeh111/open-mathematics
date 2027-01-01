import MarkedColumns

/-! Differential driver for test data. The integers in each row have
already been parsed by the caller. Lengths and offsets are for this text
protocol. The binary certificate uses the fields in the paper. -/

open PalletLoading.Marked PalletLoading.Lines
namespace PalletLoading.Marked.Replay

def vector (u : List ℕ) := u.length :: u

def coordinates (u : Origins) := u.length :: u.flatMap (fun p => [p.1,p.2])

def showHistory (xs : History) := xs.length :: xs.flatMap (fun z => [z.1,z.2])

def testWord (w : ℕ) (xs : Word) : List ℕ :=
  let (s,t) := pack w xs
  vector s ++ showHistory t ++
    match restore w s t with
    | none => [0]
    | some v => 1 :: vector v

def atom : ℕ → Piece
  | 0 => .empty
  | 1 => .other
  | n+2 => .tile n

def testCut (h w t l q : ℕ) (s r : Pieces) : List ℕ :=
  let before := vacancyRanks h w l s l s
  let after := vacancyRanks h w l s q r
  let base := baseFor w before after (word s)
  let new := advance w (t%w) (Nat.gcdA h w) base ((l:ℤ)-q)
    ((reach h w q r:ℤ)-reach h w l s) before after
  vector before ++ vector after ++ vector new ++
    [if kept h w (t%w) l s = kept h w (t%w) q r then 1 else 0]

def readOrigins (a b t : ℕ) : List Request → List Profile → List ℕ
  | [], _ => []
  | f::fs, vs =>
    if f.marked then
      match vs with
      | [] => [0]
      | v::rest =>
        let (x,y) := recoverOrigins a b t ⟨f.lo,v,true⟩
        [t] ++ coordinates x ++ coordinates y ++ readOrigins a b (t+1) fs rest
    else readOrigins a b (t+1) fs vs

def report (a b H : ℕ) (rs : List Request) (u v : List Record) : List ℕ :=
  match readRows a b rs u v with
  | none => [0]
  | some ps =>
    let q := H/(a*b)
    [1,rankFields u,rankFields v,pairs u,pairs v,events u,events v,
      integerFields q u + integerFields q v,bits rs,ps.length] ++
      readOrigins a b 0 rs ps

def layout (a b W H n : ℕ) (v : Array ℕ) : List ℕ :=
  let B : Fin n → Box := fun i =>
    let u := W+4*i.val
    ⟨v[u]!,v[u+1]!,v[u+2]!,v[u+3]!⟩
  let rows := columns B a b W H (fun t => v[t]! == 1)
  report a b H (rows.map (header a b)) (encode a b bottom (rows.map Row.primary))
    (encode b a bottom (rows.map Row.secondary))

/-- Read a vector, or a vector of pairs, from the replay protocol. -/
def getVec (v : Array ℕ) (i : ℕ) : List ℕ × ℕ :=
  let j := i+1+v[i]!
  ((v.extract (i+1) j).toList,j)

def getPairs (v : Array ℕ) (i : ℕ) : History × ℕ :=
  let n := v[i]!
  ((List.range n).map (fun j => (v[i+1+2*j]!,v[i+2+2*j]!)),i+1+2*n)

def getRecord (v : Array ℕ) (i : ℕ) (mark : Bool) (dl dr : ℤ) : Record × ℕ :=
  let (old,j) := getVec v i
  let (new,k) := getVec v j
  let (history,e) := getPairs v k
  (⟨mark,dl,dr,old,new,history⟩,e)

def frames (v : Array ℕ) (i l r : ℕ) :
    ℕ → List Request × List Record × List Record
  | 0 => ([],[],[])
  | n+1 =>
    let left := v[i]!
    let right := v[i+1]!
    let mark := v[i+2]! == 1
    let (miss,j) := getVec v (i+3)
    let (bs,k) := getVec v j
    let req : Request := ⟨left,miss,mark,bs.map (· == 1)⟩
    let (A,q) := getRecord v k mark ((l:ℤ)-left) ((right:ℤ)-r)
    let (B,x) := getRecord v q mark ((l:ℤ)-left) ((right:ℤ)-r)
    let (ns,as,cs) := frames v x left right n
    (req::ns,A::as,B::cs)

def run : List ℕ → List ℕ
  | 0::w::u => testWord w u
  | 1::h::w::t::l::q::n::u =>
    testCut h w t l q ((u.take n).map atom) ((u.drop n).map atom)
  | 2::a::b::W::H::n::u => layout a b W H n u.toArray
  | 3::a::b::H::n::u =>
    let (rs,us,vs) := frames u.toArray 0 0 0 n
    report a b H rs us vs
  | 4::w::u =>
    let (s,j) := getVec u.toArray 0
    match restore w s (getPairs u.toArray j).1 with
    | none => [0]
    | some t => 1::vector t
  | _ => [0]

end PalletLoading.Marked.Replay

def main : IO Unit := do
  let input ← IO.getStdin
  repeat
    let row ← input.getLine
    if row.isEmpty then break
    let nums ← (row.trim.splitOn " ").mapM fun s =>
      match s.toNat? with
      | some v => pure v
      | none => throw (IO.userError "invalid replay integer")
    IO.println (String.intercalate " " ((Replay.run nums).map toString))
