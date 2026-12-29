import RAMCircuit

/-! Uniform expression proofs for normalization and the arithmetic
guards. Each derivation has the same finite structure for all five
input words. The inputs may have arbitrary widths. -/
namespace PalletLoading.Waste.RAM.Fixed

variable {i j : Index} {P : Family Board i} {x y m : Family ℕ i} {K : Family ℕ j}

theorem normalize (p : Fixed P) : Fixed (fun z => (P z).normalize) := by
  have g := p.a.gcd p.b
  have u := p.a.div g
  have v := p.b.div g
  exact (board (p.W.div g) (p.H.div g) (u.lo v) (u.hi v) p.n).cast (by intro; omega)

theorem slack (p : Fixed P) : Fixed (fun z => (P z).slack) :=
  ((p.W.mul p.H).minus (p.n.mul (p.a.mul p.b))).cast (by intro; omega)

theorem ready (p : Fixed P) (k : Fixed K) : Fixed (fun z => (P z).ready (K z)) :=
  ((imm32 0).ltN p.W).both (((imm32 0).ltN p.H).both (((imm32 0).ltN p.a).both
    ((p.a.leN p.b).both (((p.a.gcd p.b).eqN (imm32 1)).both (((imm32 0).ltN p.n).both
      ((p.W.mul p.H).eqN ((p.n.mul (p.a.mul p.b)).plus k)))))))

theorem barValue (a : Fixed x) (b : Fixed y) (r : Fixed m) :
    Fixed (fun z => Reg.barValue (x z) (y z) (m z)) := by
  have l := a.modulo r
  have u := b.modulo r
  exact (l.mul u).lo ((r.minus l).mul (r.minus u))

theorem tested (p : Fixed P) (k : Fixed K) : Fixed (fun z => (P z).tested (K z)) :=
  ((barValue p.W p.H p.a).leN k).both ((barValue p.W p.H p.b).leN k)

theorem fill (a : Fixed x) (b : Fixed y) (h : Fixed m) :
    Fixed (fun z => Reg.fill (x z) (y z) (m z)) :=
  ((((h.toInt.mulZ (b.inverse a)).modZ b.toInt).unsigned).mul a).leN h

theorem perfectBoard (p : Fixed P) : Fixed (fun z => (P z).perfectBoard) :=
  ((fill p.a p.b p.W).both (fill p.a p.b p.H)).both
    (((p.a.dvdN p.W).either (p.a.dvdN p.H)).both
      ((p.b.dvdN p.W).either (p.b.dvdN p.H)))

theorem longBoard (p : Fixed P) : Fixed (fun z => (P z).longBoard) := by
  have v := p.a.mul p.b
  have l := p.W.div v
  have h := p.H.div v
  have t := (imm32 30).mul p.a
  exact ((imm32 3).leN l).both (((imm32 3).leN h).both ((t.leN l).either (t.leN h)))

theorem simple (p : Fixed P) (k : Fixed K) : Fixed (fun z => (P z).simple (K z)) :=
  (p.a.eqN p.b).either (p.longBoard.both (p.tested k))

theorem duration (p : Fixed P) : Fixed (fun z => (P z).duration) := by
  have r := (p.H.div p.a).plus p.b
  have q := p.H.div (p.a.mul p.b)
  have delay := ((imm32 4).mul r).plus (imm32 4)
  exact (imm32 2).mul (((imm32 2).mul r).plus (q.mul delay))

theorem removed (p : Fixed P) (k : Fixed K) : Fixed (fun z => (P z).removed (K z)) := by
  have keep := (k.plus (imm32 1)).mul (p.duration.plus (imm32 6))
  exact (p.W.div (p.a.mul p.b)).minus keep

theorem after (p : Fixed P) (k : Fixed K) : Fixed (fun z => (P z).after (K z)) := by
  have r := p.removed k
  have w := p.W.minus (r.mul (p.a.mul p.b))
  have t := p.n.minus (r.mul p.H)
  exact board w p.H p.a p.b t

theorem cut (p : Fixed P) (k : Fixed K) : Fixed (fun z => (P z).cut (K z)) := by
  have thin := ((p.removed k).eqN (imm32 0)).either (fill p.a p.b p.H)
  have small := thin.select (p.after k).search no
  have tall := ((imm32 3).mul (p.a.mul p.b)).leN p.H
  have middle := p.longBoard.select no (tall.select p.search small)
  exact ((p.simple k).select yes middle).cast (by intro; omega)

#print axioms normalize
#print axioms ready
#print axioms perfectBoard
#print axioms cut
end PalletLoading.Waste.RAM.Fixed
