import CrossParity

/-! Recover the two binary indicators from the ordered correlation products. -/
namespace Legendre.Cross
open Finset
noncomputable section
set_option maxHeartbeats 730000
set_option maxRecDepth 5000
variable {n p : ℕ} [NeZero n]

theorem gg : (G : R n)*G = (n : R n)*G := by
  ext i : 1
  simp only [full_mul,coeff_smul,G_apply,sum_const,Finset.card_univ,ZMod.card,nsmul_eq_mul]
  simp

def transfer (p : ℕ) (a b c d : R n) : R n := c*adj a+d*adj b-(p:R n)*G

theorem action {a b c d : R n}
    (ma : a*G=(p:R n)*G) (mc : c*G=(p:R n)*G)
    (norm : c*adj c+d*adj d=(p:R n)*(1+G))
    (xx : a*adj a=c*adj c) (xy : a*adj b=c*adj d) :
    transfer p a b c d*a=(p:R n)*c := by
  calc
    _ = c*(a*adj a)+d*(a*adj b)-(p:R n)*(a*G) := by unfold transfer; ring
    _ = c*(c*adj c+d*adj d)-(p:R n)*(a*G) := by rw [xx,xy]; ring
    _ = (p:R n)*c+(p:R n)*(c*G)-(p:R n)*(a*G) := by rw [norm]; ring
    _ = (p:R n)*c := by rw [ma,mc]; ring

theorem transfer_laws (hn : n+1=2*p) {a b c d : R n}
    (ma : a*G=(p:R n)*G) (mb : b*G=(p:R n)*G) (mc : c*G=(p:R n)*G) (md : d*G=(p:R n)*G)
    (norm : c*adj c+d*adj d=(p:R n)*(1+G))
    (xx : a*adj a=c*adj c) (yy : b*adj b=d*adj d) (xy : a*adj b=c*adj d) :
    ∃ w : R n, w*adj w=(p:R n)^2 ∧ w*a=(p:R n)*c ∧ w*b=(p:R n)*d := by
  let w := transfer p a b c d
  have act : w*a=(p:R n)*c := action ma mc norm xx xy
  have act' : w*b=(p:R n)*d := by
    have yx : b*adj a=d*adj c := by
      have f := congrArg (adj (n₀:=n) (K:=ℤ)) xy
      rw [map_mul,map_mul,adj_adj,adj_adj,mul_comm,mul_comm (adj c)] at f
      exact f
    rw [add_comm] at norm
    have v := action mb md norm yy yx
    unfold w transfer
    unfold transfer at v
    rwa [add_comm] at v
  have shift : w*G=(p:R n)*G := by
    have ma' := congrArg (adj (n₀:=n) (K:=ℤ)) ma
    have mb' := congrArg (adj (n₀:=n) (K:=ℤ)) mb
    simp only [map_mul,map_natCast,adj_G] at ma' mb'
    have h : (n:R n)+1=2*(p:R n) := by
      simpa using congrArg (fun a : ℕ => (a:R n)) hn
    calc
      _ = c*(adj a*G)+d*(adj b*G)-(p:R n)*((G:R n)*G) := by unfold w transfer; ring
      _ = (p:R n)*(c*G)+(p:R n)*(d*G)-(p:R n)*((n:R n)*G) := by rw [ma',mb',gg]; ring
      _ = ((2*(p:R n)-(n:R n))*(p:R n))*G := by rw [mc,md]; ring
      _ = _ := by rw [← h]; ring
  refine ⟨w,?_,act,act'⟩
  have adjw : adj w=adj c*a+adj d*b-(p:R n)*G := by simp [w,transfer]
  calc
    _ = adj c*(w*a)+adj d*(w*b)-(p:R n)*(w*G) := by rw [adjw]; ring
    _ = (p:R n)*(c*adj c+d*adj d)-(p:R n)*((p:R n)*G) := by rw [act,act',shift]; ring
    _ = _ := by rw [norm]; ring

def Binary (u : R n) := ∀ j, u j = 0 ∨ u j = 1

theorem translate (odd : (p : ZMod 2)=1) {a b w : R n}
    (hw : w*a=(p:R n)*b) {k : C n} (hk : reduce 2 w=delta k) (ha : Binary a) (hb : Binary b) :
    ∀ i, b i=a (i-k) := by
  have pc : (p:A n (ZMod 2))=1 := by
    rw [AddMonoidAlgebra.natCast_def,odd,AddMonoidAlgebra.one_def]
  have h := congrArg (reduce (n₀:=n) 2) hw
  rw [map_mul,map_mul,map_natCast,hk,pc,one_mul] at h
  intro i
  have t := congrArg (fun z : A n (ZMod 2) => z i) h
  simp only [delta_shift,reduce_apply] at t
  rcases hb i with f|f <;> rcases ha (i-k) with g|g <;> simp [f,g] at *

theorem indicator_gram [Fact (Nat.Prime p)] (hn : n+1=2*p) (odd : (p : ZMod 2)=1)
    {a b c d : R n} (ha : Binary a) (hb : Binary b) (hc : Binary c) (hd : Binary d)
    (ma : a*G=(p:R n)*G) (mb : b*G=(p:R n)*G) (mc : c*G=(p:R n)*G) (md : d*G=(p:R n)*G)
    (norm : c*adj c+d*adj d=(p:R n)*(1+G))
    (xx : a*adj a=c*adj c) (yy : b*adj b=d*adj d) (xy : a*adj b=c*adj d) :
    ∃ j : C n, (∀ i, c i=a (i-j)) ∧ ∀ i, d i=b (i-j) := by
  obtain ⟨w,e,f,g⟩ := transfer_laws hn ma mb mc md norm xx yy xy
  obtain ⟨j,hj⟩ := monomial hn odd e
  exact ⟨j,translate odd f hj ha hc,translate odd g hj hb hd⟩
end
end Legendre.Cross
