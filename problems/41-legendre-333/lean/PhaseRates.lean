import PhaseEdges
import PhaseProduct

/-! On the two words, rates on the triple blocks can be chosen affine.
The conclusion permits a fresh rate wherever a block is zero. -/
namespace Legendre.Trip.Phase
open Finset Eis
noncomputable section
set_option maxHeartbeats 1600000

def residue (a : SignWord) (i j k : M) :=
  if i+j+k=0 then (0:R) else triple a

theorem evaluate {a : SignWord} {i j k : M} (h : Rates a i j k) :
    test (edges a) = 27 * (twist * powR (residue a i j k)) := by
  have x := rate_prod h.1 h.2.1
  have y := twist_rate (rate_prod h.2.1 h.2.2)
  have z := rate_prod h.2.2 h.1
  unfold edges residue
  by_cases g : i+j+k=0
  · have q : ∀ a b c : M, a+b+c=0 → (c-b=b-a ∧ a-c=b-a) := by decide
    obtain ⟨r,s⟩ := q i j k g
    rw [r] at y
    rw [s] at z
    rw [if_pos g,degenerate x y z]
    simp [powR]
  · have q : ∀ a b c : M, a+b+c≠0 → (b-a≠c-b ∧ c-b≠a-c ∧ a-c≠b-a) := by decide
    rw [if_neg g,three x y z (q i j k g)]
    simp only [powR,triple,map_mul]
    ring

theorem annihilate {a b : SignWord} (h : Full a b) {i j k u v w : M}
    (ha : Rates a i j k) (hb : Rates b u v w) :
    residue a i j k=0 ∧ residue b u v w=0 := by
  have r : test (edges a) + test (edges b)=0 := by
    rw [edges_neg h,test_neg,neg_add_cancel]
  rw [evaluate ha,evaluate hb,← mul_add,← mul_add] at r
  have f : powR (residue a i j k)+powR (residue b u v w)=0 := by
    apply twist_inj
    apply nat_cancel 27 (by decide)
    simpa using r
  have z := congrArg (fun v : R => (v 0).re) f
  simp only [coeff_add,add_re,pow_coeff,coeff_zero,zero_re] at z
  have na := en_nn (residue a i j k)
  have nb := en_nn (residue b u v w)
  exact ⟨en_zero (by linarith),en_zero (by linarith)⟩

theorem alternative {a b : SignWord} (h : Full a b) {i j k u v w : M}
    (ha : Rates a i j k) (hb : Rates b u v w) :
    i+j+k=0 ∨ u+v+w=0 := by
  by_contra f
  have x : i+j+k≠0 := fun h0 => f (Or.inl h0)
  have y : u+v+w≠0 := fun h0 => f (Or.inr h0)
  have q := annihilate h ha hb
  rw [residue,residue,if_neg x,if_neg y] at q
  exact product_ne h q.1 q.2

def Affine (a : SignWord) := ∃ c d : M, Rates a c (c+d) (c-d)

theorem affine_of_sum {a : SignWord} {i j k : M}
    (ha : Rates a i j k) (g : i+j+k=0) : Affine a := by
  have t : ∀ a b c : M, a+b+c=0 → a-(b-a)=c := by decide
  exact ⟨i,j-i,by rw [show i+(j-i)=j by ring,t i j k g]; exact ha⟩

theorem extend {a : SignWord} (h : signs a) (z : totalMass a ≤ 167)
    {i j k : M} (ha : Rates a i j k) (v : residue a i j k=0) :
    Affine a := by
  by_cases p : i+j+k=0
  · exact affine_of_sum ha p
  rw [residue,if_neg p] at v
  rcases missing h z v with e|e|e
  · apply affine_of_sum (i:= -(j+k)) (j:=j) (k:=k) _ (by ring)
    exact ⟨by rw [e]; exact rate_zero _,ha.2⟩
  · apply affine_of_sum (i:=i) (j:= -(i+k)) (k:=k) _ (by ring)
    exact ⟨ha.1,by rw [e]; exact rate_zero _,ha.2.2⟩
  · apply affine_of_sum (i:=i) (j:=j) (k:= -(i+j)) _ (by ring)
    exact ⟨ha.1,ha.2.1,by rw [e]; exact rate_zero _⟩

theorem affine_rates {a b : SignWord} (h : IsPair a b) {i j k u v w : M}
    (ha : Rates a i j k) (hb : Rates b u v w) :
    Affine a ∧ Affine b ∧ (i+j+k=0 ∨ u+v+w=0) := by
  have p := of_pair h
  have t := total_eq p
  obtain ⟨x,y⟩ := annihilate p ha hb
  exact ⟨extend p.1 (by linarith [total_nonneg b]) ha x,
    extend p.2.1 (by linarith [total_nonneg a]) hb y,
    alternative p ha hb⟩

end
end Legendre.Trip.Phase
