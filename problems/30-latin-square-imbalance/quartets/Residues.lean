import Init
namespace Quartets
theorem crossing (a b e d : Int) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (he : 0 ≤ e) (hu : a+e ≤ 2) (hv : b+e ≤ 2)
    (hd : 0 ≤ d) (hw : d ≤ 4)
    (hc : (-2*d - (4*(a-b)-2*e)) % 16 = 0) :
    d = e - 2*(a-b) + (if a-b = 2 then 8 else 0) := by
  split <;> omega

theorem nested (a b e d : Int) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (he : 0 ≤ e) (hu : a+e ≤ 2) (hv : b+e ≤ 2)
    (hd : 0 ≤ d) (hw : d ≤ 4)
    (hc : (-2*d - (8*(a-b)-2*e)) % 16 = 0) :
    d = e + (if (a-b) % 2 = 1 then 4 else 0) := by
  split <;> omega

#print axioms nested

#print axioms crossing
end Quartets
