import Std

/-!
# Boundary paths on the first two tracks of three layers

This is a separate refinement of the RadiusTwo certificate. The objects are *abstract*. An atomic path has two labelled ends and no
other contact with the interface. The rules below allow a single triangle,
a four-spoke wheel, optional wires, and disjoint gluing at identified sides.
Every retained transition is checked by contracting the glued ports. The
proof then applies to arbitrary finite derivations using these objects.

Bits are indexed by the pairs on five ports in lexicographic order, then
by the three matchings on each four-subset in lexicographic order, finally
by the empty matching. A code is a one-bit natural number, including for
the empty matching. Zero in a gate means that the piece itself is absent.
-/
namespace DeeperLayers

set_option maxRecDepth 12000
set_option maxHeartbeats 8000000

abbrev Edge := Nat × Nat

structure Labels where
  first : List Nat
  second : List Nat
  third : List Nat
  fourth : List Nat

structure Gate where
  first : Nat
  second : Nat
  third : Nat
  fourth : Nat
  output : Nat

structure Profile where
  main : Nat
  left : Nat
  right : Nat
  deriving DecidableEq

instance : BEq Profile := ⟨fun a b =>
  (a.main == b.main && a.left == b.left) && a.right == b.right⟩

def menu : List (Nat × List Edge) := [
  (1, [(0, 1)]),
  (2, [(0, 2)]),
  (4, [(0, 3)]),
  (8, [(0, 4)]),
  (16, [(1, 2)]),
  (32, [(1, 3)]),
  (64, [(1, 4)]),
  (128, [(2, 3)]),
  (256, [(2, 4)]),
  (512, [(3, 4)]),
  (1024, [(0, 1), (2, 3)]),
  (2048, [(0, 2), (1, 3)]),
  (4096, [(0, 3), (1, 2)]),
  (8192, [(0, 1), (2, 4)]),
  (16384, [(0, 2), (1, 4)]),
  (32768, [(0, 4), (1, 2)]),
  (65536, [(0, 1), (3, 4)]),
  (131072, [(0, 3), (1, 4)]),
  (262144, [(0, 4), (1, 3)]),
  (524288, [(0, 2), (3, 4)]),
  (1048576, [(0, 3), (2, 4)]),
  (2097152, [(0, 4), (2, 3)]),
  (4194304, [(1, 2), (3, 4)]),
  (8388608, [(1, 3), (2, 4)]),
  (16777216, [(1, 4), (2, 3)]),
  (33554432, [])]

def emptyX : Nat := 33555585 -- ,01,0123,23
def oneX : Nat := 1078 -- 0123,02,03,12,13
def allX : Nat := 3255 -- 01,0123,02,0213,03,12,13,23
def triangle : Nat := 19 -- 01,02,12
def leafY : Nat := 75648 -- 0123,0124,0134,23,24,34
def allY : Nat := 14512127 -- 01,0123,0124,0134,02,0213,0214,0234,03,0324,04,0413,12,1234,13,1324,14,23,24,34
def across : Nat := 126 -- 02,03,04,12,13,14

def one : List Gate := [
  ⟨1, 1, 0, 0, 1024⟩,
  ⟨2, 2, 0, 0, 2⟩,
  ⟨2, 16, 0, 0, 4⟩,
  ⟨16, 2, 0, 0, 16⟩,
  ⟨16, 16, 0, 0, 32⟩]
def oneLabels : Labels := ⟨[0, 1, 5], [2, 3, 5], [], []⟩

def series : List Gate := [
  ⟨1, 1, 0, 0, 1⟩,
  ⟨1, 4, 0, 0, 4⟩,
  ⟨1024, 1024, 0, 0, 1024⟩,
  ⟨1024, 2, 0, 0, 2⟩,
  ⟨1024, 2048, 0, 0, 2048⟩,
  ⟨2, 32, 0, 0, 2048⟩,
  ⟨2048, 1024, 0, 0, 2048⟩,
  ⟨4, 16, 0, 0, 1⟩,
  ⟨4, 128, 0, 0, 4⟩,
  ⟨16, 1, 0, 0, 16⟩,
  ⟨16, 4, 0, 0, 128⟩,
  ⟨32, 1024, 0, 0, 32⟩,
  ⟨128, 16, 0, 0, 16⟩,
  ⟨128, 128, 0, 0, 128⟩]
def seriesLabels : Labels := ⟨[0, 5, 2, 6], [5, 1, 6, 3], [], []⟩

def attach : List Gate := [
  ⟨33554432, 64, 2, 0, 16⟩,
  ⟨33554432, 512, 2, 0, 128⟩,
  ⟨1, 65536, 2, 0, 1024⟩,
  ⟨1, 8, 2, 0, 2⟩,
  ⟨1, 262144, 2, 0, 2048⟩,
  ⟨1024, 1024, 1, 0, 1024⟩,
  ⟨1024, 2, 1, 0, 2⟩,
  ⟨1024, 2048, 1, 0, 2048⟩,
  ⟨1024, 16384, 16, 0, 1⟩,
  ⟨1024, 524288, 16, 0, 4⟩,
  ⟨2, 32, 1, 0, 2048⟩,
  ⟨2, 64, 16, 0, 1⟩,
  ⟨2, 512, 16, 0, 4⟩,
  ⟨2048, 1024, 1, 0, 2048⟩,
  ⟨2048, 8192, 16, 0, 1⟩,
  ⟨2048, 1048576, 16, 0, 4⟩,
  ⟨4, 4194304, 2, 0, 1024⟩,
  ⟨4, 8388608, 2, 0, 2048⟩,
  ⟨4, 256, 2, 0, 2⟩,
  ⟨16, 1, 1, 0, 16⟩,
  ⟨16, 65536, 16, 0, 32⟩,
  ⟨16, 4, 1, 0, 128⟩,
  ⟨32, 8192, 2, 0, 16⟩,
  ⟨32, 1048576, 2, 0, 128⟩,
  ⟨128, 16, 1, 0, 16⟩,
  ⟨128, 4194304, 16, 0, 32⟩,
  ⟨128, 128, 1, 0, 128⟩]
def attachLabels : Labels := ⟨[0, 5, 6, 7], [5, 1, 7, 3, 8], [2, 6, 8], []⟩

def combine : List Gate := [
  ⟨1, 1, 65536, 2, 65536⟩,
  ⟨1, 1, 8, 2, 8⟩,
  ⟨1, 1, 262144, 2, 262144⟩,
  ⟨1, 4, 4194304, 2, 65536⟩,
  ⟨1, 4, 8388608, 2, 262144⟩,
  ⟨1, 4, 256, 2, 8⟩,
  ⟨1024, 1024, 8192, 2, 8192⟩,
  ⟨1024, 1024, 16384, 2, 16384⟩,
  ⟨1024, 1024, 524288, 2, 524288⟩,
  ⟨1024, 1024, 1048576, 2, 1048576⟩,
  ⟨1024, 2, 64, 2, 16384⟩,
  ⟨1024, 2, 512, 2, 524288⟩,
  ⟨1024, 2048, 8192, 2, 16384⟩,
  ⟨1024, 2048, 1048576, 2, 524288⟩,
  ⟨8192, 1, 1, 1, 8192⟩,
  ⟨8192, 1, 65536, 16, 1024⟩,
  ⟨8192, 1, 4, 1, 1048576⟩,
  ⟨8192, 1, 8, 16, 2⟩,
  ⟨8192, 1, 262144, 16, 2048⟩,
  ⟨8192, 4, 16, 1, 8192⟩,
  ⟨8192, 4, 4194304, 16, 1024⟩,
  ⟨8192, 4, 8388608, 16, 2048⟩,
  ⟨8192, 4, 128, 1, 1048576⟩,
  ⟨8192, 4, 256, 16, 2⟩,
  ⟨65536, 1024, 1024, 1, 65536⟩,
  ⟨65536, 1024, 2, 1, 8⟩,
  ⟨65536, 1024, 2048, 1, 262144⟩,
  ⟨65536, 1024, 16384, 16, 1⟩,
  ⟨65536, 1024, 524288, 16, 4⟩,
  ⟨65536, 2, 32, 1, 262144⟩,
  ⟨65536, 2, 64, 16, 1⟩,
  ⟨65536, 2, 512, 16, 4⟩,
  ⟨65536, 2048, 1024, 1, 262144⟩,
  ⟨65536, 2048, 8192, 16, 1⟩,
  ⟨65536, 2048, 1048576, 16, 4⟩,
  ⟨2, 33554432, 64, 2, 16384⟩,
  ⟨2, 33554432, 512, 2, 524288⟩,
  ⟨2, 32, 8192, 2, 16384⟩,
  ⟨2, 32, 1048576, 2, 524288⟩,
  ⟨2048, 1024, 8192, 2, 16384⟩,
  ⟨2048, 1024, 1048576, 2, 524288⟩,
  ⟨16384, 1, 1, 1, 16384⟩,
  ⟨16384, 1, 65536, 16, 2048⟩,
  ⟨16384, 1, 4, 1, 524288⟩,
  ⟨16384, 4, 16, 1, 16384⟩,
  ⟨16384, 4, 4194304, 16, 2048⟩,
  ⟨16384, 4, 128, 1, 524288⟩,
  ⟨524288, 16, 1, 1, 16384⟩,
  ⟨524288, 16, 65536, 16, 2048⟩,
  ⟨524288, 16, 4, 1, 524288⟩,
  ⟨524288, 128, 16, 1, 16384⟩,
  ⟨524288, 128, 4194304, 16, 2048⟩,
  ⟨524288, 128, 128, 1, 524288⟩,
  ⟨4, 16, 65536, 2, 65536⟩,
  ⟨4, 16, 8, 2, 8⟩,
  ⟨4, 16, 262144, 2, 262144⟩,
  ⟨4, 128, 4194304, 2, 65536⟩,
  ⟨4, 128, 8388608, 2, 262144⟩,
  ⟨4, 128, 256, 2, 8⟩,
  ⟨1048576, 16, 1, 1, 8192⟩,
  ⟨1048576, 16, 65536, 16, 1024⟩,
  ⟨1048576, 16, 4, 1, 1048576⟩,
  ⟨1048576, 16, 8, 16, 2⟩,
  ⟨1048576, 16, 262144, 16, 2048⟩,
  ⟨1048576, 128, 16, 1, 8192⟩,
  ⟨1048576, 128, 4194304, 16, 1024⟩,
  ⟨1048576, 128, 8388608, 16, 2048⟩,
  ⟨1048576, 128, 128, 1, 1048576⟩,
  ⟨1048576, 128, 256, 16, 2⟩,
  ⟨8, 33554432, 32, 1, 262144⟩,
  ⟨8, 33554432, 64, 16, 1⟩,
  ⟨8, 33554432, 512, 16, 4⟩,
  ⟨8, 32, 1024, 1, 262144⟩,
  ⟨8, 32, 8192, 16, 1⟩,
  ⟨8, 32, 1048576, 16, 4⟩,
  ⟨262144, 1024, 1024, 1, 262144⟩,
  ⟨262144, 1024, 8192, 16, 1⟩,
  ⟨262144, 1024, 1048576, 16, 4⟩,
  ⟨16, 1, 65536, 2, 4194304⟩,
  ⟨16, 1, 8, 2, 256⟩,
  ⟨16, 1, 262144, 2, 8388608⟩,
  ⟨16, 4, 4194304, 2, 4194304⟩,
  ⟨16, 4, 8388608, 2, 8388608⟩,
  ⟨16, 4, 256, 2, 256⟩,
  ⟨4194304, 1024, 1024, 1, 4194304⟩,
  ⟨4194304, 1024, 2, 1, 256⟩,
  ⟨4194304, 1024, 2048, 1, 8388608⟩,
  ⟨4194304, 1024, 16384, 16, 16⟩,
  ⟨4194304, 1024, 524288, 16, 128⟩,
  ⟨4194304, 2, 32, 1, 8388608⟩,
  ⟨4194304, 2, 64, 16, 16⟩,
  ⟨4194304, 2, 512, 16, 128⟩,
  ⟨4194304, 2048, 1024, 1, 8388608⟩,
  ⟨4194304, 2048, 8192, 16, 16⟩,
  ⟨4194304, 2048, 1048576, 16, 128⟩,
  ⟨32, 1024, 8192, 2, 64⟩,
  ⟨32, 1024, 1048576, 2, 512⟩,
  ⟨8388608, 1024, 1024, 1, 8388608⟩,
  ⟨8388608, 1024, 8192, 16, 16⟩,
  ⟨8388608, 1024, 1048576, 16, 128⟩,
  ⟨64, 1, 1, 1, 64⟩,
  ⟨64, 1, 65536, 16, 32⟩,
  ⟨64, 1, 4, 1, 512⟩,
  ⟨64, 4, 16, 1, 64⟩,
  ⟨64, 4, 4194304, 16, 32⟩,
  ⟨64, 4, 128, 1, 512⟩,
  ⟨128, 16, 65536, 2, 4194304⟩,
  ⟨128, 16, 8, 2, 256⟩,
  ⟨128, 16, 262144, 2, 8388608⟩,
  ⟨128, 128, 4194304, 2, 4194304⟩,
  ⟨128, 128, 8388608, 2, 8388608⟩,
  ⟨128, 128, 256, 2, 256⟩,
  ⟨256, 33554432, 32, 1, 8388608⟩,
  ⟨256, 33554432, 64, 16, 16⟩,
  ⟨256, 33554432, 512, 16, 128⟩,
  ⟨256, 32, 1024, 1, 8388608⟩,
  ⟨256, 32, 8192, 16, 16⟩,
  ⟨256, 32, 1048576, 16, 128⟩,
  ⟨512, 16, 1, 1, 64⟩,
  ⟨512, 16, 65536, 16, 32⟩,
  ⟨512, 16, 4, 1, 512⟩,
  ⟨512, 128, 16, 1, 64⟩,
  ⟨512, 128, 4194304, 16, 32⟩,
  ⟨512, 128, 128, 1, 512⟩]
def combineLabels : Labels := ⟨[0, 5, 2, 6, 9], [5, 7, 6, 8], [7, 1, 8, 3, 10], [4, 9, 10]⟩

def ear : List Gate := [
  ⟨1, 2, 0, 0, 8192⟩,
  ⟨1, 4, 0, 0, 1024⟩,
  ⟨1, 128, 0, 0, 65536⟩,
  ⟨2, 1, 0, 0, 2⟩,
  ⟨2, 1024, 0, 0, 524288⟩,
  ⟨2, 2048, 0, 0, 1048576⟩,
  ⟨2, 16, 0, 0, 8⟩,
  ⟨2, 32, 0, 0, 4⟩,
  ⟨16, 1, 0, 0, 16⟩,
  ⟨16, 1024, 0, 0, 4194304⟩,
  ⟨16, 2048, 0, 0, 8388608⟩,
  ⟨16, 16, 0, 0, 64⟩,
  ⟨16, 32, 0, 0, 32⟩]
def earLabels : Labels := ⟨[0, 1, 5], [2, 5, 4, 3], [], []⟩

def leftTurn : List Gate := [
  ⟨33554432, 32, 2, 0, 8388608⟩,
  ⟨33554432, 64, 4, 0, 16⟩,
  ⟨33554432, 64, 128, 0, 64⟩,
  ⟨33554432, 512, 4, 0, 128⟩,
  ⟨33554432, 512, 128, 0, 512⟩,
  ⟨1, 1, 2, 0, 8192⟩,
  ⟨1, 65536, 4, 0, 1024⟩,
  ⟨1, 65536, 128, 0, 65536⟩,
  ⟨1, 4, 2, 0, 1048576⟩,
  ⟨1, 8, 4, 0, 2⟩,
  ⟨1, 8, 128, 0, 8⟩,
  ⟨1, 262144, 4, 0, 2048⟩,
  ⟨1, 262144, 128, 0, 262144⟩,
  ⟨1024, 1024, 1, 0, 1024⟩,
  ⟨1024, 1024, 16, 0, 65536⟩,
  ⟨1024, 8192, 1024, 0, 8192⟩,
  ⟨1024, 2, 1, 0, 2⟩,
  ⟨1024, 2, 16, 0, 8⟩,
  ⟨1024, 2048, 1, 0, 2048⟩,
  ⟨1024, 2048, 16, 0, 262144⟩,
  ⟨1024, 16384, 1024, 0, 16384⟩,
  ⟨1024, 16384, 2048, 0, 8192⟩,
  ⟨1024, 16384, 32, 0, 1⟩,
  ⟨1024, 524288, 1024, 0, 524288⟩,
  ⟨1024, 524288, 2048, 0, 1048576⟩,
  ⟨1024, 524288, 32, 0, 4⟩,
  ⟨1024, 1048576, 1024, 0, 1048576⟩,
  ⟨2, 32, 1, 0, 2048⟩,
  ⟨2, 32, 16, 0, 262144⟩,
  ⟨2, 64, 1024, 0, 16384⟩,
  ⟨2, 64, 2048, 0, 8192⟩,
  ⟨2, 64, 32, 0, 1⟩,
  ⟨2, 512, 1024, 0, 524288⟩,
  ⟨2, 512, 2048, 0, 1048576⟩,
  ⟨2, 512, 32, 0, 4⟩,
  ⟨2048, 1024, 1, 0, 2048⟩,
  ⟨2048, 1024, 16, 0, 262144⟩,
  ⟨2048, 8192, 1024, 0, 16384⟩,
  ⟨2048, 8192, 2048, 0, 8192⟩,
  ⟨2048, 8192, 32, 0, 1⟩,
  ⟨2048, 1048576, 1024, 0, 524288⟩,
  ⟨2048, 1048576, 2048, 0, 1048576⟩,
  ⟨2048, 1048576, 32, 0, 4⟩,
  ⟨4, 16, 2, 0, 8192⟩,
  ⟨4, 4194304, 4, 0, 1024⟩,
  ⟨4, 4194304, 128, 0, 65536⟩,
  ⟨4, 8388608, 4, 0, 2048⟩,
  ⟨4, 8388608, 128, 0, 262144⟩,
  ⟨4, 128, 2, 0, 1048576⟩,
  ⟨4, 256, 4, 0, 2⟩,
  ⟨4, 256, 128, 0, 8⟩,
  ⟨16, 1, 1, 0, 16⟩,
  ⟨16, 1, 16, 0, 64⟩,
  ⟨16, 65536, 1024, 0, 4194304⟩,
  ⟨16, 65536, 2048, 0, 8388608⟩,
  ⟨16, 65536, 32, 0, 32⟩,
  ⟨16, 4, 1, 0, 128⟩,
  ⟨16, 4, 16, 0, 512⟩,
  ⟨16, 8, 1024, 0, 256⟩,
  ⟨16, 262144, 1024, 0, 8388608⟩,
  ⟨32, 1024, 2, 0, 8388608⟩,
  ⟨32, 8192, 4, 0, 16⟩,
  ⟨32, 8192, 128, 0, 64⟩,
  ⟨32, 1048576, 4, 0, 128⟩,
  ⟨32, 1048576, 128, 0, 512⟩,
  ⟨128, 16, 1, 0, 16⟩,
  ⟨128, 16, 16, 0, 64⟩,
  ⟨128, 4194304, 1024, 0, 4194304⟩,
  ⟨128, 4194304, 2048, 0, 8388608⟩,
  ⟨128, 4194304, 32, 0, 32⟩,
  ⟨128, 8388608, 1024, 0, 8388608⟩,
  ⟨128, 128, 1, 0, 128⟩,
  ⟨128, 128, 16, 0, 512⟩,
  ⟨128, 256, 1024, 0, 256⟩]
def leftTurnLabels : Labels := ⟨[0, 5, 6, 7], [5, 1, 7, 3, 8], [2, 6, 4, 8], []⟩

def rightTurn : List Gate := [
  ⟨33554432, 2, 2, 0, 524288⟩,
  ⟨33554432, 8, 4, 0, 4⟩,
  ⟨33554432, 8, 128, 0, 8⟩,
  ⟨33554432, 256, 4, 0, 128⟩,
  ⟨33554432, 256, 128, 0, 256⟩,
  ⟨1, 1, 2, 0, 65536⟩,
  ⟨1, 8192, 4, 0, 1024⟩,
  ⟨1, 8192, 128, 0, 8192⟩,
  ⟨1, 16384, 4, 0, 2048⟩,
  ⟨1, 16384, 128, 0, 16384⟩,
  ⟨1, 16, 2, 0, 4194304⟩,
  ⟨1, 64, 4, 0, 32⟩,
  ⟨1, 64, 128, 0, 64⟩,
  ⟨1024, 1024, 1, 0, 1024⟩,
  ⟨1024, 1024, 16, 0, 8192⟩,
  ⟨1024, 65536, 1024, 0, 65536⟩,
  ⟨1024, 2048, 1, 0, 2048⟩,
  ⟨1024, 2048, 16, 0, 16384⟩,
  ⟨1024, 262144, 1024, 0, 262144⟩,
  ⟨1024, 262144, 2048, 0, 65536⟩,
  ⟨1024, 262144, 32, 0, 1⟩,
  ⟨1024, 4194304, 1024, 0, 4194304⟩,
  ⟨1024, 32, 1, 0, 32⟩,
  ⟨1024, 32, 16, 0, 64⟩,
  ⟨1024, 8388608, 1024, 0, 8388608⟩,
  ⟨1024, 8388608, 2048, 0, 4194304⟩,
  ⟨1024, 8388608, 32, 0, 16⟩,
  ⟨2, 1024, 2, 0, 524288⟩,
  ⟨2, 65536, 4, 0, 4⟩,
  ⟨2, 65536, 128, 0, 8⟩,
  ⟨2, 4194304, 4, 0, 128⟩,
  ⟨2, 4194304, 128, 0, 256⟩,
  ⟨2048, 1024, 1, 0, 2048⟩,
  ⟨2048, 1024, 16, 0, 16384⟩,
  ⟨2048, 65536, 1024, 0, 262144⟩,
  ⟨2048, 65536, 2048, 0, 65536⟩,
  ⟨2048, 65536, 32, 0, 1⟩,
  ⟨2048, 4194304, 1024, 0, 8388608⟩,
  ⟨2048, 4194304, 2048, 0, 4194304⟩,
  ⟨2048, 4194304, 32, 0, 16⟩,
  ⟨4, 1, 1, 0, 4⟩,
  ⟨4, 1, 16, 0, 8⟩,
  ⟨4, 8192, 1024, 0, 1048576⟩,
  ⟨4, 8192, 2048, 0, 524288⟩,
  ⟨4, 8192, 32, 0, 2⟩,
  ⟨4, 16384, 1024, 0, 524288⟩,
  ⟨4, 16, 1, 0, 128⟩,
  ⟨4, 16, 16, 0, 256⟩,
  ⟨4, 64, 1024, 0, 512⟩,
  ⟨16, 524288, 4, 0, 2048⟩,
  ⟨16, 524288, 128, 0, 16384⟩,
  ⟨16, 4, 2, 0, 65536⟩,
  ⟨16, 1048576, 4, 0, 1024⟩,
  ⟨16, 1048576, 128, 0, 8192⟩,
  ⟨16, 128, 2, 0, 4194304⟩,
  ⟨16, 512, 4, 0, 32⟩,
  ⟨16, 512, 128, 0, 64⟩,
  ⟨32, 2, 1, 0, 2048⟩,
  ⟨32, 2, 16, 0, 16384⟩,
  ⟨32, 8, 1024, 0, 262144⟩,
  ⟨32, 8, 2048, 0, 65536⟩,
  ⟨32, 8, 32, 0, 1⟩,
  ⟨32, 256, 1024, 0, 8388608⟩,
  ⟨32, 256, 2048, 0, 4194304⟩,
  ⟨32, 256, 32, 0, 16⟩,
  ⟨128, 524288, 1024, 0, 524288⟩,
  ⟨128, 4, 1, 0, 4⟩,
  ⟨128, 4, 16, 0, 8⟩,
  ⟨128, 1048576, 1024, 0, 1048576⟩,
  ⟨128, 1048576, 2048, 0, 524288⟩,
  ⟨128, 1048576, 32, 0, 2⟩,
  ⟨128, 128, 1, 0, 128⟩,
  ⟨128, 128, 16, 0, 256⟩,
  ⟨128, 512, 1024, 0, 512⟩]
def rightTurnLabels : Labels := ⟨[5, 1, 7, 6], [0, 5, 2, 7, 8], [3, 6, 4, 8], []⟩

def finalRed : List Gate := [
  ⟨33554432, 32, 1024, 0, 32⟩,
  ⟨33554432, 64, 1, 0, 64⟩,
  ⟨33554432, 64, 4, 0, 512⟩,
  ⟨33554432, 512, 16, 0, 64⟩,
  ⟨33554432, 512, 128, 0, 512⟩,
  ⟨1, 1, 1, 0, 1⟩,
  ⟨1, 1, 4, 0, 4⟩,
  ⟨1, 65536, 1024, 0, 65536⟩,
  ⟨1, 65536, 2, 0, 8⟩,
  ⟨1, 65536, 2048, 0, 262144⟩,
  ⟨1, 4, 16, 0, 1⟩,
  ⟨1, 4, 128, 0, 4⟩,
  ⟨1, 8, 33554432, 0, 8⟩,
  ⟨1, 8, 32, 0, 262144⟩,
  ⟨1, 262144, 1024, 0, 262144⟩,
  ⟨1024, 1024, 1024, 0, 1024⟩,
  ⟨1024, 1024, 2, 0, 2⟩,
  ⟨1024, 1024, 2048, 0, 2048⟩,
  ⟨1024, 8192, 1, 0, 8192⟩,
  ⟨1024, 8192, 4, 0, 1048576⟩,
  ⟨1024, 2, 33554432, 0, 2⟩,
  ⟨1024, 2, 32, 0, 2048⟩,
  ⟨1024, 2048, 1024, 0, 2048⟩,
  ⟨1024, 16384, 1, 0, 16384⟩,
  ⟨1024, 16384, 4, 0, 524288⟩,
  ⟨1024, 524288, 16, 0, 16384⟩,
  ⟨1024, 524288, 128, 0, 524288⟩,
  ⟨1024, 1048576, 16, 0, 8192⟩,
  ⟨1024, 1048576, 128, 0, 1048576⟩,
  ⟨2, 32, 1024, 0, 2048⟩,
  ⟨2, 64, 1, 0, 16384⟩,
  ⟨2, 64, 4, 0, 524288⟩,
  ⟨2, 512, 16, 0, 16384⟩,
  ⟨2, 512, 128, 0, 524288⟩,
  ⟨2048, 1024, 1024, 0, 2048⟩,
  ⟨2048, 8192, 1, 0, 16384⟩,
  ⟨2048, 8192, 4, 0, 524288⟩,
  ⟨2048, 1048576, 16, 0, 16384⟩,
  ⟨2048, 1048576, 128, 0, 524288⟩,
  ⟨4, 16, 1, 0, 1⟩,
  ⟨4, 16, 4, 0, 4⟩,
  ⟨4, 4194304, 1024, 0, 65536⟩,
  ⟨4, 4194304, 2, 0, 8⟩,
  ⟨4, 4194304, 2048, 0, 262144⟩,
  ⟨4, 8388608, 1024, 0, 262144⟩,
  ⟨4, 128, 16, 0, 1⟩,
  ⟨4, 128, 128, 0, 4⟩,
  ⟨4, 256, 33554432, 0, 8⟩,
  ⟨4, 256, 32, 0, 262144⟩,
  ⟨16, 1, 1, 0, 16⟩,
  ⟨16, 1, 4, 0, 128⟩,
  ⟨16, 65536, 1024, 0, 4194304⟩,
  ⟨16, 65536, 2, 0, 256⟩,
  ⟨16, 65536, 2048, 0, 8388608⟩,
  ⟨16, 4, 16, 0, 16⟩,
  ⟨16, 4, 128, 0, 128⟩,
  ⟨16, 8, 33554432, 0, 256⟩,
  ⟨16, 8, 32, 0, 8388608⟩,
  ⟨16, 262144, 1024, 0, 8388608⟩,
  ⟨32, 1024, 1024, 0, 32⟩,
  ⟨32, 8192, 1, 0, 64⟩,
  ⟨32, 8192, 4, 0, 512⟩,
  ⟨32, 1048576, 16, 0, 64⟩,
  ⟨32, 1048576, 128, 0, 512⟩,
  ⟨128, 16, 1, 0, 16⟩,
  ⟨128, 16, 4, 0, 128⟩,
  ⟨128, 4194304, 1024, 0, 4194304⟩,
  ⟨128, 4194304, 2, 0, 256⟩,
  ⟨128, 4194304, 2048, 0, 8388608⟩,
  ⟨128, 8388608, 1024, 0, 8388608⟩,
  ⟨128, 128, 16, 0, 16⟩,
  ⟨128, 128, 128, 0, 128⟩,
  ⟨128, 256, 33554432, 0, 256⟩,
  ⟨128, 256, 32, 0, 8388608⟩]
def finalRedLabels : Labels := ⟨[0, 5, 2, 6], [5, 7, 6, 8, 4], [7, 1, 8, 3], []⟩

def marked : List Gate := [
  ⟨2, 2, 0, 0, 2⟩,
  ⟨2048, 1, 0, 0, 1⟩,
  ⟨4, 16, 0, 0, 2⟩,
  ⟨16, 2, 0, 0, 16⟩,
  ⟨32, 16, 0, 0, 16⟩]
def markedLabels : Labels := ⟨[0, 1, 5, 6], [5, 6, 2], [], []⟩

def known : List (Nat × Profile) := [
  (0, ⟨75648, 0, 0⟩),
  (1, ⟨14230654, 0, 0⟩),
  (2, ⟨14512107, 0, 0⟩),
  (2, ⟨14512103, 0, 0⟩),
  (2, ⟨14512059, 0, 0⟩),
  (2, ⟨14511991, 0, 0⟩),
  (2, ⟨14511935, 0, 0⟩),
  (2, ⟨14511998, 0, 0⟩),
  (2, ⟨14511870, 0, 0⟩),
  (2, ⟨14511614, 0, 0⟩),
  (2, ⟨14511867, 0, 0⟩),
  (2, ⟨14511599, 0, 0⟩),
  (2, ⟨14509879, 14512127, 14512127⟩),
  (2, ⟨14512087, 0, 14512127⟩),
  (2, ⟨14512061, 14512127, 0⟩),
  (2, ⟨14511613, 14512127, 0⟩),
  (2, ⟨14511839, 0, 14512127⟩)]

/-- Decode one table entry. An absent piece has no ports. A present
piece must have a real code, even if it selects no wires. -/
def localEdges (lab : List Nat) (code : Nat) : Option (List Edge) := do
  if lab.isEmpty then
    if code == 0 then return [] else failure
  else
    let (_, pairs) ← menu.find? (fun x => x.1 == code)
    pairs.mapM fun (i,j) => do
      let a ← lab[i]?
      let b ← lab[j]?
      if a == b then failure else return (a,b)

/-- Remove one common side. Two incident ends must concatenate.
An unmatched end or the closing of a component fails. -/
def contract (edges : List Edge) (p : Nat) : Option (List Edge) :=
  let touch := edges.filterMap fun (a,b) =>
    if a == p then some b else if b == p then some a else none
  match touch with
  | [] => some edges
  | [a,b] =>
    if a == b then none
    else some ((a,b) :: edges.filter (fun e => e.1 != p && e.2 != p))
  | _ => none

def sameEdges (target actual : List Edge) : Bool :=
  target.length == actual.length &&
  target.all fun (i,j) => actual.contains (i,j) || actual.contains (j,i)

/-- External endpoints have labels 0 through 4. The six possible
temporary labels are 5 through 10. Only a nonempty output is allowed. -/
def replay (lab : Labels) (g : Gate) : Bool :=
  let output : Option Bool := do
    let a ← localEdges lab.first g.first
    let b ← localEdges lab.second g.second
    let c ← localEdges lab.third g.third
    let d ← localEdges lab.fourth g.fourth
    let route ← [5,6,7,8,9,10].foldlM contract (a ++ b ++ c ++ d)
    let (_, goal) ← menu.find? (fun x => x.1 == g.output)
    return !goal.isEmpty && sameEdges goal route
  output == some true

def checked (labels : Labels) (gates : List Gate) : Bool :=
  gates.all (replay labels)

/-- A local matching must be available at each occupied place. -/
def enabled (a b c d : Nat) (g : Gate) : Bool :=
  (g.first &&& a) == g.first && (g.second &&& b) == g.second &&
  (g.third &&& c) == g.third && (g.fourth &&& d) == g.fourth

def step (a b c d : Nat) (s : Nat) (g : Gate) : Nat :=
  if enabled a b c d g then s ||| g.output else s

def transfer (gs : List Gate) (a b c d : Nat) : Nat :=
  gs.foldl (step a b c d) 0

theorem checkedOne : checked oneLabels one = true := by decide +kernel
theorem checkedSeries : checked seriesLabels series = true := by decide +kernel
theorem checkedAttach : checked attachLabels attach = true := by decide +kernel
theorem checkedEar : checked earLabels ear = true := by decide +kernel
theorem checkedMarked : checked markedLabels marked = true := by decide +kernel
theorem checkedCombine : checked combineLabels combine = true := by decide +kernel
theorem checkedLeft : checked leftTurnLabels leftTurn = true := by decide +kernel
theorem checkedRight : checked rightTurnLabels rightTurn = true := by decide +kernel
theorem checkedRed : checked finalRedLabels finalRed = true := by decide +kernel

def sigma (w : Nat) : Nat :=
  if w == 0 then emptyX else if w == 1 then oneX else allX

def node (i j k : Nat) (s t : Profile) : Profile :=
  let z := sigma j
  let direct := transfer combine s.main z t.main triangle
  let small := if i == 0 && j == 1 && k == 0 then
    transfer ear triangle allX 0 0 else 0
  let e := if i == 0 && j == 0 then t.left else 0
  let f := if j == 0 && k == 0 then s.right else 0
  let l := if i == 0 then transfer leftTurn z t.main allX 0 else 0
  let r := if k == 0 then transfer rightTurn z s.main allX 0 else 0
  ⟨direct ||| small ||| e ||| f, l, r⟩

def child (i j : Nat) (t : Profile) : Bool :=
  let q := transfer attach (sigma i) t.main triangle 0
  (i + j == 0) || q == sigma (i+j)

def joinX (i j : Nat) : Nat :=
  if i == 1 && j == 1 then allX else transfer series (sigma i) (sigma j) 0 0

def red (i j : Nat) (s : Profile) : Nat :=
  transfer finalRed (sigma i) s.main (sigma j) 0

/-- Each record is a lower bound on three available profiles. -/
def supported (s t : Profile) : Bool :=
  (s.main &&& t.main) == s.main && (s.left &&& t.left) == s.left &&
  (s.right &&& t.right) == s.right

def knownState (w : Nat) (p : Profile) : Bool :=
  known.any fun q => q.1 == w && supported q.2 p

def cat (i j k : Nat) := min 2 (i+j+k)
def widths : List Nat := [0,1,2]

def combineTest (q : Nat × Profile) (j : Nat) (r : Nat × Profile) : Bool :=
  (q.1 + j + r.1 == 0) ||
    knownState (cat q.1 j r.1) (node q.1 j r.1 q.2 r.2)

def closed (q : Nat × Profile) : Bool :=
  widths.all (fun j => known.all (combineTest q j))

theorem leafStep : (0,⟨leafY,0,0⟩) ∈ known := by
  unfold known
  exact List.mem_cons_self
theorem oneStep : transfer one triangle triangle 0 0 = oneX := by decide +kernel
theorem chainStep : ([1,2] : List Nat).all (fun i =>
  [1,2].all fun j => joinX i j == allX) = true := by decide +kernel
theorem markedStep : transfer marked allX triangle 0 0 = triangle := by decide +kernel
theorem attachStep :
    known.all (fun q => widths.all (fun i => child i q.1 q.2)) = true := by
  decide +kernel
theorem redStep :
    known.all (fun q => widths.all (fun i => widths.all (fun j =>
      (i + q.1 + j == 0) || (red i j q.2 &&& across) != 0))) = true := by
  decide +kernel

/-- Check one row of the finite closure at a time. Each row ranges over
all three middle widths and all seventeen choices for the right side. -/
theorem allRows : known.all closed = true := by
  simp only [known, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' first | apply And.intro | decide +kernel

/-! ## From finite transitions to arbitrary derivations

A witness for a mask gives a replayable routing for *each* of its set
bits. Its definition does not refer to any stored transition table.
Different bits may call for different local choices.
-/

def Witness (lab : Labels) (a b c d output : Nat) : Prop :=
  ∀ i, output.testBit i = true →
    ∃ g : Gate, replay lab g = true ∧ enabled a b c d g = true ∧
      g.output.testBit i = true

private theorem recorded (gs : List Gate) (a b c d i z : Nat)
    (h : (gs.foldl (step a b c d) z).testBit i = true) :
    z.testBit i = true ∨ ∃ g ∈ gs, enabled a b c d g = true ∧ g.output.testBit i = true := by
  induction gs generalizing z with
  | nil => exact Or.inl h
  | cons g tail ih =>
    rw [List.foldl_cons] at h
    rcases ih (step a b c d z g) h with h' | ⟨f,hf,he,hb⟩
    · unfold step at h'
      split at h'
      · rename_i he
        rw [Nat.testBit_or, Bool.or_eq_true] at h'
        exact h'.imp_right (fun hg => ⟨g, List.mem_cons_self, he, hg⟩)
      · exact Or.inl h'
    · exact Or.inr ⟨f,List.mem_cons.mpr (Or.inr hf),he,hb⟩

theorem transferSound {labels : Labels} {rules : List Gate}
    (ok : checked labels rules = true) (a b c d : Nat) :
    Witness labels a b c d (transfer rules a b c d) := by
  intro i hi
  rcases recorded rules a b c d i 0 hi with bad | ⟨g,hg,he,hb⟩
  · rw [Nat.zero_testBit] at bad
    contradiction
  · exact ⟨g, List.all_eq_true.mp ok g hg, he, hb⟩

/-- Widths here are actual numbers of rim edges. The finite tests use only
the three classes zero, one and at least two. -/
def cap (w : Nat) : Nat := min 2 w

inductive Kind where
  | x
  | y

/-- A finite abstract decomposition. A column is the only constructor of
width one in kind X, and a leaf the only one of width zero in kind Y. -/
inductive Patch : Kind → Nat → Type where
  | wire : Patch .x 0
  | column : Patch .x 1
  | leaf : Patch .y 0
  | chain {i j : Nat} (l : Patch .x i) (r : Patch .x j)
      (hi : 0 < i) (hj : 0 < j) : Patch .x (i+j)
  | close {i j : Nat} (l : Patch .x i) (r : Patch .y j)
      (wide : 2 ≤ i+j) : Patch .x (i+j)
  | branch {i j k : Nat} (l : Patch .y i) (m : Patch .x j) (r : Patch .y k)
      (positive : 0 < i+j+k) : Patch .y (i+j+k)

def four (p : Nat) : Profile := ⟨p,0,0⟩

/-- Only the two-column case may use the single central wheel. -/
def rowMask (i j z : Nat) : Nat :=
  if i == 1 && j == 1 then allX else z

/-- An ear combines two leaves and a column. An auxiliary mask is
passed up only through a leaf on its side. It can be spent one level
later, only when that side is a leaf and the middle is empty. -/
def assemble (i j k : Nat) (s t : Profile) (z e l r : Nat) : Profile :=
  let a := if i == 0 && j == 1 && k == 0 then e else 0
  let b := if i == 0 && j == 0 then t.left else 0
  let c := if j == 0 && k == 0 then s.right else 0
  ⟨z ||| a ||| b ||| c, if i == 0 then l else 0, if k == 0 then r else 0⟩

/-- A derivation uses only the primitive pieces and port contractions. It
does not assume any of the 17 profiles. Its claims are positive. No
assertion is made about paths omitted from a derived mask. -/
inductive Derives : {K : Kind} → {w : Nat} → Patch K w → Profile → Prop where
  | trim {w : Nat} {t : Patch .y w} {s v : Profile} (h : Derives t v)
      (lower : supported s v = true) : Derives t s
  | wire : Derives .wire (four emptyX)
  | leaf : Derives .leaf (four leafY)
  | column {z : Nat} (h : Witness oneLabels triangle triangle 0 0 z) :
      Derives .column (four z)
  | chain {i j a b z : Nat} {l : Patch .x i} {r : Patch .x j}
      {hi : 0 < i} {hj : 0 < j}
      (hl : Derives l (four a)) (hr : Derives r (four b))
      (h : Witness seriesLabels a b 0 0 z) :
      Derives (.chain l r hi hj) (four (rowMask (cap i) (cap j) z))
  | close {i j a z : Nat} {l : Patch .x i} {r : Patch .y j}
      {wide : 2 ≤ i+j} {s : Profile}
      (hl : Derives l (four a)) (hr : Derives r s)
      (h : Witness attachLabels a s.main triangle 0 z) :
      Derives (.close l r wide) (four z)
  | branch {i j k a z e u v : Nat} {l : Patch .y i} {m : Patch .x j} {r : Patch .y k}
      {positive : 0 < i+j+k} {s t : Profile}
      (hl : Derives l s) (hm : Derives m (four a)) (hr : Derives r t)
      (direct : Witness combineLabels s.main a t.main triangle z)
      (single : Witness earLabels triangle allX 0 0 e)
      (fromLeft : Witness leftTurnLabels a t.main allX 0 u)
      (fromRight : Witness rightTurnLabels a s.main allX 0 v) :
      Derives (.branch l m r positive)
        (assemble (cap i) (cap j) (cap k) s t z e u v)

def Goal (K : Kind) (w : Nat) (p : Profile) : Prop :=
  match K with
  | .x => p = four (sigma (cap w))
  | .y => (cap w,p) ∈ known

private theorem cap_mem (i : Nat) : cap i ∈ widths := by
  simp only [cap, widths, List.mem_cons, List.not_mem_nil, or_false]
  omega

private theorem pos_mem {i : Nat} (h : 0 < i) : cap i ∈ [1,2] := by
  simp only [cap, List.mem_cons, List.not_mem_nil, or_false]
  omega

private theorem toMember {i : Nat} {s : Profile} (h : knownState i s = true) :
    ∃ p, (i,p) ∈ known ∧ supported p s = true := by
  unfold knownState at h
  obtain ⟨⟨n,p⟩,hp,eq⟩ := List.any_eq_true.mp h
  rcases (Bool.and_eq_true _ _).mp eq with ⟨hn,hs⟩
  change (n == i) = true at hn
  rw [beq_iff_eq] at hn
  subst n
  exact ⟨p,hp,hs⟩

theorem retained {p q : Profile} (h : supported p q = true) (i : Nat) :
    (p.main.testBit i = true → q.main.testBit i = true) ∧
    (p.left.testBit i = true → q.left.testBit i = true) ∧
    (p.right.testBit i = true → q.right.testBit i = true) := by
  have aux : ∀ a b : Nat, (a &&& b) = a →
      a.testBit i = true → b.testBit i = true := by
    intro a b e ha
    have hb : (a &&& b).testBit i = a.testBit i := congrArg (fun n : Nat => n.testBit i) e
    simp only [Nat.testBit_and,ha,Bool.true_and] at hb
    exact hb
  simp only [supported,Bool.and_eq_true,beq_iff_eq] at h
  exact ⟨aux _ _ h.1.1,aux _ _ h.1.2,aux _ _ h.2⟩

private theorem wideSigma {n : Nat} (h : 2 ≤ n) : sigma n = allX := by
  have hn : n ≠ 0 := by omega
  have ho : n ≠ 1 := by omega
  simp [sigma,hn,ho]

private theorem chainProof {i j : Nat} {l : Patch .x i} {r : Patch .x j}
    (hi : 0 < i) (hj : 0 < j)
    (hl : Derives l (four (sigma (cap i)))) (hr : Derives r (four (sigma (cap j)))) :
    Derives (.chain l r hi hj) (four (sigma (cap (i+j)))) := by
  have h := List.all_eq_true.mp (List.all_eq_true.mp chainStep _ (pos_mem hi)) _ (pos_mem hj)
  have hwide : 2 ≤ cap (i+j) := by unfold cap; omega
  rw [wideSigma hwide, ← beq_iff_eq.mp h]
  exact Derives.chain hl hr (transferSound checkedSeries _ _ _ _)

private theorem closeProof {i j : Nat} {l : Patch .x i} {r : Patch .y j}
    {s : Profile} (wide : 2 ≤ i+j)
    (hl : Derives l (four (sigma (cap i)))) (hr : Derives r s)
    (hs : (cap j,s) ∈ known) :
    Derives (.close l r wide) (four (sigma (cap (i+j)))) := by
  have h := List.all_eq_true.mp (List.all_eq_true.mp attachStep _ hs) _ (cap_mem i)
  change ((cap i + cap j == 0) ||
    transfer attach (sigma (cap i)) s.main triangle 0 == sigma (cap i + cap j)) = true at h
  have h₁ : 2 ≤ cap i + cap j := by unfold cap; omega
  have h₂ : 2 ≤ cap (i+j) := by unfold cap; omega
  rw [Bool.or_eq_true, beq_iff_eq, beq_iff_eq] at h
  have hz := h.resolve_left (by omega)
  rw [wideSigma h₂, ← wideSigma h₁, ← hz]
  exact Derives.close hl hr (transferSound checkedAttach _ _ _ _)

private theorem branchProof {i j k : Nat} {s t : Profile}
    (hi : (cap i,s) ∈ known) (hk : (cap k,t) ∈ known) (h : 0 < i+j+k) :
    ∃ p, (cap (i+j+k),p) ∈ known ∧ supported p (node (cap i) (cap j) (cap k) s t) = true := by
  have w := List.all_eq_true.mp allRows _ hi
  have y := List.all_eq_true.mp (List.all_eq_true.mp w _ (cap_mem j)) _ hk
  change ((cap i + cap j + cap k == 0) ||
    knownState (cat (cap i) (cap j) (cap k)) (node (cap i) (cap j) (cap k) s t)) = true at y
  rw [Bool.or_eq_true,beq_iff_eq] at y
  have eq : cap (i+j+k) = cat (cap i) (cap j) (cap k) := by unfold cat cap; omega
  rw [eq]
  exact toMember (y.resolve_left (by unfold cap; omega))

/-- Simultaneous induction on the two kinds of patch. The middle child
of a Y composition is an actual X derivation, not an assumed mask. -/
theorem complete {K : Kind} {w : Nat} (p : Patch K w) :
    ∃ s, Derives p s ∧ Goal K w s := by
  induction p with
  | wire => exact ⟨_, Derives.wire, rfl⟩
  | column =>
    refine ⟨_, Derives.column (transferSound checkedOne _ _ _ _), ?_⟩
    exact congrArg four oneStep
  | leaf => exact ⟨_, Derives.leaf, leafStep⟩
  | chain l r hi hj il ir =>
    obtain ⟨s,hl,el⟩ := il
    obtain ⟨t,hr,er⟩ := ir
    unfold Goal at el er
    subst s
    subst t
    exact ⟨_,chainProof hi hj hl hr,rfl⟩
  | close l r wide il ir =>
    obtain ⟨s,hl,el⟩ := il
    obtain ⟨t,hr,er⟩ := ir
    unfold Goal at el
    subst s
    exact ⟨_,closeProof wide hl hr er,rfl⟩
  | @branch i j k l m r hp il im ir =>
    obtain ⟨s,hl,el⟩ := il
    obtain ⟨a,hm,em⟩ := im
    obtain ⟨t,hr,er⟩ := ir
    unfold Goal at em
    subst a
    obtain ⟨p,hp₁,hp₂⟩ := branchProof el er hp
    refine ⟨p,Derives.trim ?_ hp₂,hp₁⟩
    exact Derives.branch hl hm hr
      (transferSound checkedCombine _ _ _ _) (transferSound checkedEar _ _ _ _)
      (transferSound checkedLeft _ _ _ _) (transferSound checkedRight _ _ _ _)

theorem fourPorts {w : Nat} (p : Patch .x w) :
    Derives p (four (sigma (cap w))) := by
  obtain ⟨s,hs,eq⟩ := complete p
  unfold Goal at eq
  subst s
  exact hs

theorem fivePorts {w : Nat} (p : Patch .y w) :
    ∃ s, Derives p s ∧ (cap w,s) ∈ known := complete p

theorem fullFour {w : Nat} (p : Patch .x w) (h : 2 ≤ w) :
    Derives p (four allX) := by
  have result := fourPorts p
  rw [wideSigma (show 2 ≤ cap w by unfold cap; omega)] at result
  exact result

/-- In the marked case the added triangle supplies the third contact.
Every choice of two of the three contacts is supported. -/
theorem markedOpening {w : Nat} (p : Patch .x w) (h : 2 ≤ w) :
    ∃ s, Derives p (four s) ∧ Witness markedLabels s triangle 0 0 triangle := by
  refine ⟨allX, fullFour p h, ?_⟩
  have ok := transferSound checkedMarked allX triangle 0 0
  rw [markedStep] at ok
  exact ok

/-- At least one derived matching consists of a single path joining
an upper port to a lower port. The six bits of `across` are
02, 03, 04, 12, 13 and 14. -/
theorem redEnd {i j k : Nat} (l : Patch .x i) (m : Patch .y j) (r : Patch .x k)
    (h : 0 < i+j+k) :
    ∃ x s z outcome,
      Derives l (four x) ∧ Derives m s ∧ Derives r (four z) ∧
      Witness finalRedLabels x s.main z 0 outcome ∧
      (outcome &&& across) ≠ 0 := by
  obtain ⟨s,hm,hs⟩ := fivePorts m
  refine ⟨_,_,_,_,fourPorts l,hm,fourPorts r,transferSound checkedRed _ _ _ _,?_⟩
  have a := List.all_eq_true.mp redStep _ hs
  have t := List.all_eq_true.mp (List.all_eq_true.mp a _ (cap_mem i)) _ (cap_mem k)
  change ((cap i + cap j + cap k == 0) || (red (cap i) (cap k) s &&& across) != 0) = true at t
  rw [Bool.or_eq_true,beq_iff_eq,bne_iff_ne] at t
  exact t.resolve_left (by unfold cap; omega)

/-- Removing a green wheel leaves any prescribed pair of external
ports, not just some spanning path. -/
theorem greenEnd {w : Nat} (p : Patch .x w) (h : 2 ≤ w) :
    ∃ x, Derives p (four x) ∧ (x &&& 183) = 183 := by
  exact ⟨allX,fullFour p h,by decide +kernel⟩

theorem stateCount : known.length = 17 ∧ known.Nodup := by decide +kernel

end DeeperLayers

#print axioms DeeperLayers.retained
#print axioms DeeperLayers.transferSound
#print axioms DeeperLayers.allRows
#print axioms DeeperLayers.stateCount
#print axioms DeeperLayers.complete
#print axioms DeeperLayers.fourPorts
#print axioms DeeperLayers.fivePorts
#print axioms DeeperLayers.fullFour
#print axioms DeeperLayers.markedOpening
#print axioms DeeperLayers.greenEnd
#print axioms DeeperLayers.redEnd
