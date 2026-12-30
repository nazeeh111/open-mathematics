import RAMExpressions

/-! The complete arithmetic function is a fixed circuit over input
wires, small literals, elementary instructions and the two bounded
arithmetic algorithms. No choice of a circuit depends on the inputs. -/

namespace PalletLoading.Waste.RAM
namespace Fixed

variable {i j k : Index} {P : Family Board i} {x y w : Family ℕ i}
  {K : Family ℕ j} {g : Family Gap k} {t : Family Target k}

theorem sides (h : Fixed K) (a : Fixed x) (b : Fixed y) (z : Fixed g) :
    Fixed (fun r => Reg.sides (K r) (x r) (y r) (g r)) := by
  have twice := (imm32 2).mul h
  have q := (b.toInt.subZ (twice.plus (imm32 1)).toInt).divZ a.toInt
  have c := (b.toInt.subZ (q.mulZ a.toInt)).unsigned
  have u := a.inverse b
  have v := (a.companion b).subZ (q.mulZ u)
  have low := target a c u v
  have high := target (z.Q.addZ z.V).unsigned
    ((((imm32 2).toInt.mulZ z.Q).addZ z.V).unsigned)
    (z.L.addZ z.U) (((imm32 2).toInt.mulZ z.L).addZ z.U)
  exact ((a.leN twice).select low high).cast (by intro; omega)

theorem mark (h : Fixed K) (a : Fixed x) (v : Fixed w) :
    Fixed (fun r => Reg.mark (K r) (x r) (w r)) := by
  have c := v.modulo a
  exact (c.leN h).select c.toInt (c.toInt.subZ a.toInt)

theorem wall (h : Fixed K) (a : Fixed x) (b : Fixed y) (v : Fixed w) (u : Fixed t) :
    Fixed (fun r => Reg.wall (K r) (x r) (y r) (w r) (t r)) := by
  have l := mark h a v
  have p := mark h b v
  have base := (l.subZ p).mulZ (a.inverse b)
  have idx := ((v.toInt.subZ p).subZ (b.toInt.mulZ base)).divZ (a.toInt.mulZ b.toInt)
  have step := ((l.subZ p).mulZ u.C).addZ (idx.mulZ u.c.toInt)
  exact (p.addZ (u.d.toInt.mulZ step)).unsigned.cast (by intro; omega)

theorem convertBoard (p : Fixed P) (h : Fixed K) :
    Fixed (fun r => (P r).convertBoard (K r)) := by
  have z := interval h p.a p.b
  have u := sides h p.a p.b z
  have l := wall h p.a p.b p.W u
  have v := wall h p.a p.b p.H u
  have n := ((l.mul v).minus h).div (u.c.mul u.d)
  have changed := board l v u.c u.d n
  exact ((p.b.leN ((imm32 2).mul h)).select p changed).cast (by intro; omega)

theorem transformed (p : Fixed P) (h : Fixed K) :
    Fixed (fun r => (P r).transformed (K r)) :=
  (p.convertBoard h).sort.cut h

theorem calculate (p : Fixed P) : Fixed (fun r => (P r).calculate) := by
  have h := p.slack
  have changed := (p.tested h).select (p.transformed h) no
  have full := p.perfectBoard.select yes no
  have positive := (h.eqN (imm32 0)).select full changed
  exact (p.ready h).select positive no

end Fixed

theorem uniform : Fixed (fun p => front p.W p.H p.a p.b p.n) := by
  have p := Fixed.input.normalize
  exact p.calculate.pair ((Fixed.imm32 1).hi p.slack)

#print axioms Fixed.wall
#print axioms Fixed.convertBoard
#print axioms uniform
end PalletLoading.Waste.RAM
