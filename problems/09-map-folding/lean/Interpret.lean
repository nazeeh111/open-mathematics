import InputArithmetic
import BoundaryParser

namespace Morgan.Packed
open Indexed ThreeRows.Bounded.Bits

structure Env where
  word : Word
  p : Nat
  a : Nat
  j : Nat

def val (u : Env) := E.eval u.word u.p u.a u.j

def pr (u : Env) (r : Boundary.Move) :=
  (val u r.ok,val u r.links)

def pair (r : Row) (j : Nat) := (r.guard,r.link j)

def mix (p : Nat) (a b : Nat × Nat) :=
  (br p a.1 b.1,br p a.2 b.2)

variable (u : Env)

theorem add (a b : E) : val u (a+b) = val u a + val u b := rfl
theorem sub (a b : E) : val u (a-b) = val u a - val u b := rfl
theorem mul (a b : E) : val u (a*b) = val u a * val u b := rfl
theorem tog (a b : E) : val u (E.eq a b) = same (val u a) (val u b) := rfl
theorem cmp (a b : E) : val u (E.lt a b) = less (val u a) (val u b) := rfl
theorem quo (a b : E) : val u (a/b) = val u a / val u b := rfl
theorem residue (a b : E) : val u (a%b) = val u a % val u b := rfl
theorem test (a b c : E) : val u (E.branch a b c) = br (val u a) (val u b) (val u c) := rfl
theorem bit (a : E) : val u (.bit a) = digit u.word (val u a) := rfl
theorem v0 : val u 0 = 0 := rfl
theorem v1 : val u 1 = 1 := rfl
theorem v2 : val u 2 = 2 := rfl
theorem v3 : val u 3 = 3 := rfl
theorem v4 : val u 4 = 4 := rfl
theorem v5 : val u 5 = 5 := rfl
theorem v7 : val u 7 = 7 := rfl
theorem ix : val u .port = u.p := rfl
theorem alt : val u .alt = u.a := rfl
theorem child : val u .child = u.j := rfl
theorem length : val u .len = u.word.size := rfl
theorem cols : val u Boundary.cols = columns u.word := rfl
theorem cycle : val u Boundary.period = 2*columns u.word := rfl
theorem limit : val u Boundary.width = width (columns u.word) := rfl
theorem radix : val u Boundary.radix = base (columns u.word) := rfl

theorem vSeam (c : E) : val u (Boundary.seam c) = mid u.word (val u c) := by
  simp only [Boundary.seam,bit,test,cmp,add,cols,v1,mul,v2,mid]

theorem vRight (c : E) : val u (Boundary.rightward c) = go u.word (val u c) := by
  simp only [Boundary.rightward,test,cmp,cols,tog,vSeam,sub,cycle,v0,v1,go]

theorem vNorth (c : E) : val u (Boundary.north c) = north u.word (val u c) := by
  simp only [Boundary.north,bit,mul,v2,north]

theorem vSouth (c : E) : val u (Boundary.south c) = south u.word (val u c) := by
  simp only [Boundary.south,bit,add,sub,mul,v2,v1,cols,south]

theorem vLocal (c : E) : val u (Boundary.localOK c) = vertex u.word (val u c) := by
  simp only [Boundary.localOK,tog,residue,add,vNorth,vSouth,vSeam,v2,v1,vertex]

theorem vCorner (c : E) : val u (Boundary.corner c) = symbol u.word (val u c) := by
  simp only [Boundary.corner,test,tog,add,vNorth,vSeam,vRight,cmp,sub,cols,
    cycle,v0,v1,v3,symbol]

theorem vAddress (k i j s : E) :
    val u (Boundary.addr k i j s) = addr (columns u.word) (val u k) (val u i) (val u j) (val u s) := by
  simp only [Boundary.addr,add,mul,radix,cols,addr]

theorem vK : val u Boundary.k = anchor (columns u.word) u.p := by
  simp only [Boundary.k,quo,sub,cols,radix,ix,anchor]
theorem vI : val u Boundary.i = first (columns u.word) u.p := by
  simp only [Boundary.i,quo,sub,cols,radix,ix,residue,first]
theorem vJ : val u Boundary.j = final (columns u.word) u.p := by
  simp only [Boundary.j,quo,sub,cols,radix,ix,residue,final]
theorem vS : val u Boundary.s = acc (columns u.word) u.p := by
  simp only [Boundary.s,sub,cols,radix,ix,residue,acc]

theorem vChoose (x : E) (a b : Boundary.Move) :
    pr u (Boundary.choose x a b) = mix (val u x) (pr u a) (pr u b) := rfl

theorem vNone (x : E) : pr u (Boundary.noneNeeded x) = pair (blank (val u x)) u.j := rfl
theorem vOne (x y : E) :
    pr u (Boundary.one x y) = pair (single (val u x) (val u y)) u.j := by
  simp only [Boundary.one,pr,tog,child,pair,single]
theorem vTwo (x y z : E) :
    pr u (Boundary.two x y z) = pair (both (val u x) (val u y) (val u z)) u.j := by
  simp only [Boundary.two,pr,tog,child,test,v1,pair,both]

theorem vSelect (x : Nat) (a b : Row) (j : Nat) :
    pair (select x a b) j = mix x (pair a j) (pair b j) := rfl

def headK (u : Env) := anchor (columns u.word) u.p
def atomAt (u : Env) (x : Nat) := br (less x 2) 2 (symbol u.word ((headK u+x-1)%(2*columns u.word)))
def dirAt (u : Env) (x : Nat) := br (less x 2) (1-x) (go u.word ((headK u+x-2)%(2*columns u.word)))

theorem vAtom (x : E) : val u (Boundary.atom x) = atomAt u (val u x) := by
  simp only [Boundary.atom,test,cmp,vCorner,vK,sub,add,residue,v1,v2,cycle,atomAt,headK]
theorem vDir (x : E) : val u (Boundary.dir x) = dirAt u (val u x) := by
  simp only [Boundary.dir,test,cmp,vRight,vK,sub,add,residue,v1,v2,cycle,dirAt,headK]

theorem vMove :
    let n := columns u.word
    pr u Boundary.move = pair (entry n (headK u) (first n u.p) (final n u.p) (acc n u.p)
      (u.a%7) (u.a/7%base n) (u.a/7/base n) (dirAt u) (atomAt u)) u.j := by
  simp only [Boundary.move,vChoose,Boundary.mode,tog,residue,alt,v7,v0,v1,v2,v3,v4,v5,
    Boundary.leaf,Boundary.skipBottom,Boundary.matchBoth,Boundary.freeTop,Boundary.divide,
    Boundary.joinTop,Boundary.joinBottom,Boundary.balance,Boundary.plus,Boundary.top,Boundary.bot,
    Boundary.splitAt,Boundary.debt,vNone,vOne,vTwo,vAddress,vAtom,vDir,vI,vJ,vS,vK,radix,limit,
    add,mul,sub,quo,cmp,test,entry,vSelect,leaf,skip,matched,infinity,divide,top,bot,headK]

theorem vInitial :
    pr u Boundary.initialMove = pair (initial (columns u.word) u.word.size u.a
      (symbol u.word) (go u.word)) u.j := by
  simp only [Boundary.initialMove,Boundary.shape,pr,tog,cmp,vAddress,vCorner,vRight,v0,v1,
    v2,v3,cycle,cols,limit,length,alt,child,test,mul,sub,pair,initial]

theorem converted :
    pr u Boundary.rule = pair (request u.word u.p u.a) u.j := by
  have activeEq : val u Boundary.active =
      active (columns u.word) (headK u) (first (columns u.word) u.p)
        (final (columns u.word) u.p) (dirAt u) := by
    simp only [Boundary.active,mul,cmp,tog,sub,add,v1,vK,vDir,vI,vJ,limit,cycle,headK,active]
  have part : pr u ⟨Boundary.active * Boundary.move.ok, Boundary.move.links⟩ =
      pair (table (columns u.word) (headK u) (first (columns u.word) u.p)
        (final (columns u.word) u.p) (acc (columns u.word) u.p) u.a (dirAt u) (atomAt u)) u.j := by
    have e := vMove u
    have a := congrArg Prod.fst e
    have b := congrArg Prod.snd e
    simp only [pr,pair] at a b
    simp only [pr,mul,activeEq,a,b,pair,table]
  simp only [Boundary.rule,vChoose,vInitial,part,vNone,vLocal,tog,cmp,sub,ix,cols,v0,v1,
    request,query,vSelect,dirAt,atomAt,headK]
  rfl

end Morgan.Packed
