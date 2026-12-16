import GTZ.Checker
namespace GTZ.Cert
set_option maxRecDepth 65536
set_option maxHeartbeats 5000000

/-- A generated separating combination for the nonempty initial interval
37/50 ≤ p₁ ≤ 759/1024. The same numbers must fail at the full root. -/
def first : Tree := (.leaf [(.fixed (.dom 7),637943091506592733986816),
  (.fixed (.weak 10),204141789282102214656),
  (.fixed (.dom 8),637943091506641320804352),
  (.fixed (.dom 2),637943091506612598210560),
  (.fixed (.dom 4),637943091506623738281984),
  (.fixed (.dom 3),637943091506612463992832),
  (.fixed (.dom 9),637943091506618503790592),
  (.fixed (.dom 6),637943091506628838555648),
  (.secant 1,5221852755821),
  (.fixed (.dom 5),637943091506613806170112),
  (.hi 1,8079584782382968832),
  (.fixed (.score 0),25517723660265734537216),
  (.fixed (.qmax 1),248197939200),
  (.fixed (.qmax 2),30765219840),
  (.fixed (.qmax 3),30899437568),
  (.fixed (.qmax 4),19625148416),
  (.fixed (.qmax 5),29557260288),
  (.fixed (.qmax 6),14524874752),
  (.fixed (.qmax 7),50629443584),
  (.fixed (.qmax 8),2042626048),
  (.fixed (.qmax 9),24859639808),
  (.fixed (.qmax 10),2957705216),
  (.fixed (.qpos 11),122485073569276117319680),
  (.fixed (.qpos 12),122485073569276117319680),
  (.fixed (.qpos 13),122485073569276117319680),
  (.fixed (.qpos 14),122485073569276117319680),
  (.fixed (.qpos 15),122485073569276117319680),
  (.fixed (.qpos 16),122485073569276117319680),
  (.fixed (.qpos 17),122485073569276117319680),
  (.fixed (.qpos 18),122485073569276117319680),
  (.fixed (.qpos 19),122485073569276117319680),
  (.fixed (.pmin 1),361850994688),
  (.fixed (.qpos 0),35174341709602012004351)])
def slab : Domain := Cut.apply ⟨1,true,777216⟩ initial
theorem sample : Closed slab := sound first (by decide +kernel)
#print axioms sample
example : check initial first = false := by decide +kernel
example : check initial (.leaf []) = false := by decide +kernel
example : check slab (.split 2 0 first (.leaf [])) = false := by decide +kernel
example : check slab (.cases 3 (.leaf []) first) = false := by decide +kernel

-- A carry would yield a false equality between unrelated basis vectors.
example : cancels (((Pack.atom 0).mul Pack.radix).sub (Pack.atom 1)) = false := by
  decide +kernel

end GTZ.Cert
