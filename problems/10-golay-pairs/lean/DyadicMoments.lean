import Std

namespace GolayMoments

private def res (k : Nat) (hk : 0<k) (x : Int) : Fin k :=
  ⟨(x % (k:Int)).toNat, by
    have h := Int.emod_lt_of_pos x (show (0:Int) < k by omega)
    omega⟩

private theorem resmod (k : Nat) (hk : 0<k) (x : Int) :
    ((res k hk x).val : Int) = x % (k:Int) := by
  simp [res,Int.toNat_of_nonneg (Int.emod_nonneg x (by omega : (k:Int) ≠ 0))]

private def sq (x : Int) := x*x
private theorem sq_rep (k : Nat) (hk : 0<k) (x : Int) :
    sq x % (k:Int) = sq ((res k hk x).val : Int) % (k:Int) := by
  rw [resmod]; exact Int.mul_emod _ _ _

private theorem addCong {x y u v k : Int} (hx : x%k=u%k) (hy : y%k=v%k) :
    (x+y)%k=(u+v)%k := by
  calc
    _ = (x%k+y%k)%k := Int.add_emod _ _ _
    _ = (u%k+v%k)%k := by rw [hx,hy]
    _ = _ := (Int.add_emod _ _ _).symm

private theorem pair64 : ∀ a b : Fin 64,
    let t := (sq (a.val:Int)+sq (b.val:Int))%64
    (t=0 → (a.val:Int)%8=0) ∧ (t=32 → (a.val:Int)%8=4) := by decide

private theorem real_roots (a b : Int) :
    ((sq a + sq b)%64=0 → a%8=0) ∧ ((sq a+sq b)%64=32 → a%8=4) := by
  have h := pair64 (res 64 (by decide) a) (res 64 (by decide) b)
  dsimp only at h
  have e : (sq a+sq b)%64 =
      (sq ((res 64 (by decide) a).val : Int) + sq ((res 64 (by decide) b).val : Int))%64 := addCong (sq_rep 64 (by decide) a) (sq_rep 64 (by decide) b)
  rw [← e] at h
  simp only [resmod] at h
  omega

private theorem four8 : ∀ a b c d : Fin 8,
    (sq (a.val:Int)+sq (b.val:Int)+sq (c.val:Int)+sq (d.val:Int))%8=0 →
    (a.val:Int)%2=0 ∧ (b.val:Int)%2=0 ∧ (c.val:Int)%2=0 ∧ (d.val:Int)%2=0 := by decide

private theorem norm8 (a b c d : Int) (h : (sq a+sq b+sq c+sq d)%8=0) :
    a%2=0 ∧ b%2=0 ∧ c%2=0 ∧ d%2=0 := by
  have e := addCong (addCong (addCong (sq_rep 8 (by decide) a)
      (sq_rep 8 (by decide) b)) (sq_rep 8 (by decide) c)) (sq_rep 8 (by decide) d)
  have h' : (sq ((res 8 (by decide) a).val:Int)+sq ((res 8 (by decide) b).val:Int)+
       sq ((res 8 (by decide) c).val:Int)+sq ((res 8 (by decide) d).val:Int))%8=0 := e.symm.trans h
  have v := four8 _ _ _ _ h'
  simp only [resmod] at v
  omega

private theorem norm32 (a b c d : Int) (h : (sq a+sq b+sq c+sq d)%32=0) :
    a%4=0 ∧ b%4=0 := by
  obtain ⟨ha,hb,hc,hd⟩ := norm8 a b c d (by omega)
  have split (x : Int) (hx : x%2=0) : sq x=4*sq (x/2) := by
    have e : x=2*(x/2) := by omega
    conv => lhs; rw [e]
    change (2*(x/2))*(2*(x/2)) = (2*2)*((x/2)*(x/2))
    ac_rfl
  rw [split a ha,split b hb,split c hc,split d hd] at h
  obtain ⟨h₁,h₂,_,_⟩ := norm8 (a/2) (b/2) (c/2) (d/2) (by omega)
  omega

/-- When the common norm at the four fourth roots is divisible by 32,
each of the signed sums on residues modulo four is even. -/
theorem four_residue_even (a b c d bp bm br bi N : Int) (hN : N%32=0)
    (hp : sq (a+b+c+d)+sq bp=N) (hm : sq (a-b+c-d)+sq bm=N)
    (hi : sq (a-c)+sq (b-d)+sq br+sq bi=N) :
    a%2=0 ∧ b%2=0 ∧ c%2=0 ∧ d%2=0 := by
  have hr₁ := real_roots (a+b+c+d) bp
  have hr₂ := real_roots (a-b+c-d) bm
  rw [hp] at hr₁
  rw [hm] at hr₂
  obtain ⟨hx,hy⟩ := norm32 (a-c) (b-d) br bi (by rw [hi]; exact hN)
  omega

#print axioms four_residue_even
end GolayMoments
