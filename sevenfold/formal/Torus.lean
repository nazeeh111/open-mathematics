import Strips

namespace Strips

theorem coefficients (a b : Nat) :
    ∃ i j : Int, (a:Int) * i + (b:Int) * j = (a.gcd b : Int) := by
  induction a using Nat.strongRecOn generalizing b with
  | ind a ih =>
    by_cases p : a=0
    · subst a
      exact ⟨0,1,by simp⟩
    obtain ⟨u,v,h⟩ := ih (b%a) (Nat.mod_lt b (by omega)) a
    have decomp : (b:Int) = ((b%a:Nat):Int) + a * ((b/a:Nat):Int) := by
      have := Nat.mod_add_div b a
      exact congrArg Int.ofNat this.symm
    refine ⟨v-((b/a:Nat):Int)*u,u,?_⟩
    rw [Nat.gcd_rec a b, Int.mul_sub, ← Int.mul_assoc]
    have eq := congrArg (fun z : Int => z * u) decomp
    change (b:Int)*u = (((b%a:Nat):Int) + a*((b/a:Nat):Int))*u at eq
    rw [Int.add_mul] at eq
    omega

/-- The torus has exactly one representative per residue in the two padded
signed strips. In particular no test over a finite range is a premise. -/
theorem signedCover (d e : Nat)
    (odd : (d*e)%2=1) (large : d*e>1) (g : d.gcd e = 1) (u v : Int) :
    ∃ i x y : Int,
      Represents (d*e) d e u v i x y ∧
      ∀ i' x' y' : Int, Represents (d*e) d e u v i' x' y' →
        i=i' ∧ x=x' ∧ y=y' := by
  obtain ⟨a,b,h⟩ := coefficients d e
  rw [g] at h
  have bez : ∃ a b : Int, (d:Int)*a - (e:Int)*b = 1 :=
    ⟨a,-b,by rw [Int.mul_neg]; omega⟩
  have hm : (d:Int)*e>1 := by rw [← Int.natCast_mul]; omega
  have ho : ((d:Int)*e)%2=1 := by rw [← Int.natCast_mul]; omega
  have gg : (d:Int).natAbs.gcd (e:Int).natAbs = 1 := by simpa using g
  obtain ⟨i,x,y,p⟩ := existence hm ho rfl bez u v
  exact ⟨i,x,y,p,fun _ _ _ q => unique ho rfl gg p q⟩

end Strips
