import ClockBarrier

namespace PalletLoading.ClockBarrier

example {p h w : Nat} {u v : Nat → Nat} {z : Nat → Nat → Prop}
    (a : Table p h w u v z) (hpos : 0 < h) (wpos : 0 < w)
    (z0 : z 0 0) : z h w :=
  rectangle a 0 0 h w hpos wpos (Nat.le_refl h) (Nat.le_refl w) z0

example {p h w : Nat} {u v : Nat → Nat} {z : Nat → Nat → Prop}
    (a : Table p h w u v z) (hpos : 0 < h) (wpos : 0 < w)
    (D : Nat) (z0 : z 0 0) (z1 : D < u h + v w → ¬z h w) :
    u h + v w ≤ D :=
  delay a 0 0 h w D hpos wpos (Nat.le_refl h) (Nat.le_refl w) z0 z1

#print axioms step
#print axioms first_passages
#print axioms no_parallel
#print axioms square
#print axioms strip
#print axioms rectangle
#print axioms delay

end PalletLoading.ClockBarrier
