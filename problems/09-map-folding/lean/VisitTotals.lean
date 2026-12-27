import SideReduction

/-! Across a visit between two leaf children, every external straight
step receives zero net charge. This remains true after taking a linear
combination over an arbitrary set of external steps. -/
namespace Morgan.Bank.Road
open Arches Comb Sweep DiskWords

variable {r : Road} {i j k n z : Nat} {a b : Bool}


variable {p m : Nat}

theorem InsidePass.equal (h : r.InsidePass p m i j) (t : r.Twig p)
    (c : r.Core) (a : limb p m) : r.EqualWind (i+1) j :=
  t.same_arm c a (Nat.lt_trans h.lt h.last) h.last (.inr h.into) (.inr h.out)
    (.inr rfl) (.inl rfl) h.left h.right

theorem EqualWind.external_total (w : r.EqualWind (i+1) j) (o : i<j)
    (l : k<r.len) (s : r.straight k) (q : k<i ∨ j<k) :
    total (r.signal k) j=total (r.signal k) (i+1) := by
  have b := congrArg (fun t => r.paint k * t) (w k l s)
  simp only [wind,← Int.mul_assoc,unit_paint,Int.one_mul,crossing] at b
  (repeat' split at b) <;> omega

def combination (r : Road) (f : Nat → Int) (x : Nat) :=
  total (fun k => f k * r.signal k x) r.len

theorem total_combination (r : Road) (f : Nat → Int) (x : Nat) :
    total (r.combination f) x =
      total (fun k => f k * total (r.signal k) x) r.len := by
  unfold combination
  rw [← total_switch (fun k y => f k * r.signal k y)]
  exact total_same fun k _ => total_scale _ _ _

theorem EqualWind.combine (w : r.EqualWind (i+1) j) (o : i<j) (f : Nat → Int)
    (q : ∀ k, k<r.len → f k≠0 → r.straight k ∧ (k<i ∨ j<k)) :
    total (r.combination f) j = total (r.combination f) (i+1) := by
  rw [total_combination,total_combination]
  apply total_same
  intro k l
  by_cases h : f k=0
  · rw [h,Int.zero_mul,Int.zero_mul]
  obtain ⟨s,z⟩ := q k l h
  rw [w.external_total o l s z]

theorem stretch_weighted {f g : Nat → Int} (l : i<j) (h : i%2=j%2)
    (pair : ∀ k, i<k → k<j → k%2=0 → f k+f (k+1)=g k)
    (odd : ∀ k, i<k → k≤j → k%2≠0 → g k=0)
    (weight : total g j=total g (i+1))
    (ends : i%2=0 → f (i+1)+f j=0) :
    stretch f i j=0 := by
  have s := stretch_zero (f:=fun k => f k-g k) (p:=0) l h (by
    intro k m n q
    change f k-g k+(f (k+1)-g (k+1))=0
    have y := pair k m n q
    have z := odd (k+1) (by omega) n (by omega)
    omega)
  simp only [stretch,total_difference,total_step g j,weight] at s
  unfold stretch
  split at s
  · next e =>
    have := ends e
    have := odd (i+1) (by omega) (by omega) (by omega)
    omega
  next e =>
    have := odd j l (Nat.le_refl _) (by omega)
    omega

#print axioms EqualWind.combine
#print axioms stretch_weighted

end Morgan.Bank.Road
