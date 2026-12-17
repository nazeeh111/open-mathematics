import BinarySpacing
import Mathlib.Data.Fintype.Card

/-! The disjoint column meets one site in each mirror pair.
It follows directly from the lag equations that two supported
rows in a common spacing cannot cover five different residues. -/
namespace GolaySpacing
open GolayDivision GolayShort GolayDual Finset
set_option maxHeartbeats 5000000
set_option Elab.async false
noncomputable section

variable {n d e : ℕ} {x y : Golay.Row} {G : Data d e} {u h s : ℤ}

lemma left_at (rhs : Endpoints n x y u G) {i : ℕ} (hi : i<n) :
    2*G.U (i:ℤ) = x i+u*y (n-1-i) := by
  have r : 2*G.U = word n x+rev (word n y)*mono n u := by
    rw [mul_comm (rev _),←rhs.newSecond]
    have f:=rhs.newFirst
    rw [show word n x= -(G.D+G.J) by rw [f,neg_neg]]
    unfold Data.J;ring
  have q:=congrArg (fun a : R => a (i:ℤ)) r
  change (((2:ℕ):R)*G.U) (i:ℤ)=word n x (i:ℤ)+(rev (word n y)*mono n u) (i:ℤ) at q
  rw [scalar,reflected,word_at_nat _ hi,
     show (n:ℤ)-1-i=((n-1-i:ℕ):ℤ) by omega,word_at_nat _ (by omega)] at q
  exact q

lemma mirror (hn : 1<n) (hx : Golay.binary n x) (hy : Golay.binary n y)
    (hc : Golay.complementary n x y) (hu : u=1 ∨ u= -1)
    (rhs : Endpoints n x y u G) {i : ℕ} (hi : i<n) :
    G.U (i:ℤ)≠0 ↔ G.U ((n-1-i:ℕ):ℤ)=0 := by
  have hk : n-1-i<n := by omega
  have e:=sign_step (hx _ hi) (hy _ hi) (hx _ hk) (hy _ hk) hu
    (Golay.mirror_agreement n hn x y hx hy hc i hi)
  have q:=left_at rhs hi
  have r:=left_at rhs hk
  rw [show n-1-(n-1-i)=i by omega] at r
  have l:=hx _ hi
  have m:=hy _ hi
  have p:=hx _ hk
  have t:=hy _ hk
  have eq:=e.1
  clear e
  rcases hu with h|h <;> rw [h] at q r eq <;> simp only [one_mul,neg_mul] at q r eq <;> omega

lemma of_class {j : ℤ} (o : oneClass h j G.a) (p : oneClass h (s+j) G.b)
    {i : ℤ} (a : G.U i ≠ 0) :
    h ∣ i-j ∨ h ∣ i-(s+j) := by
  change G.a i + G.b i≠0 at a
  by_cases k : G.a i=0
  · exact Or.inr (p i (Finsupp.mem_support_iff.mpr (by omega)))
  · exact Or.inl (o i (Finsupp.mem_support_iff.mpr k))

lemma cover_four (c : concentrated h s G.a G.b)
    (hn : 1<n) (hx : Golay.binary n x) (hy : Golay.binary n y)
    (hc : Golay.complementary n x y) (hu : u=1 ∨ u= -1)
    (rhs : Endpoints n x y u G) :
    ∃ j, ∀ i : ℕ, i<n →
     (h ∣ (i:ℤ)-j ∨ h ∣ (i:ℤ)-(s+j)) ∨
     (h ∣ ((n:ℤ)-1-i)-j ∨ h ∣ ((n:ℤ)-1-i)-(s+j)) := by
  obtain ⟨j,p,q⟩:=c
  refine ⟨j,?_⟩
  intro i hi
  by_cases h : G.U (i:ℤ)≠0
  · exact Or.inl (of_class p q h)
  · right
    rw [show (n:ℤ)-1-i=((n-1-i:ℕ):ℤ) by omega]
    exact of_class p q (fun z => h ((mirror hn hx hy hc hu rhs hi).2 z))

lemma narrow (large : 5≤h) (i k : Fin 5) (a : ℤ)
    (b : h ∣ (i.val:ℤ)-a) (c : h ∣ (k.val:ℤ)-a) : i=k := by
  have z:=dvd_sub b c
  rw [show (i.val:ℤ)-a-(k.val-a)=(i.val:ℤ)-k.val by ring] at z
  rcases lt_trichotomy (i.val:ℤ) k.val with l|l|l
  · have p:=Int.le_of_dvd (show (0:ℤ)< -(i.val-k.val) by omega) (dvd_neg.mpr z)
    omega
  · omega
  · have p:=Int.le_of_dvd (show (0:ℤ)< i.val-k.val by omega) z
    omega

theorem bound (c : concentrated h s G.a G.b)
    (hn : 5≤n) (hx : Golay.binary n x) (hy : Golay.binary n y)
    (hc : Golay.complementary n x y) (hu : u=1 ∨ u= -1)
    (rhs : Endpoints n x y u G) : h≤4 := by
  by_contra! bad
  obtain ⟨j,f⟩:=cover_four c (by omega) hx hy hc hu rhs
  let a : Fin 4 → ℤ := fun k => if k=0 then j else if k=1 then s+j
    else if k=2 then (n:ℤ)-1-j else (n:ℤ)-1-(s+j)
  have pick (i : Fin 5) : ∃ k : Fin 4, h ∣ (i.val:ℤ)-a k := by
    rcases f i (by omega) with (p|p)|(p|p)
    · exact ⟨0,p⟩
    · exact ⟨1,p⟩
    · refine ⟨2,?_⟩
      change h ∣ (i.val:ℤ)-((n:ℤ)-1-j)
      rw [show (i.val:ℤ)-(n-1-j)= -(n-1-i.val-j) by ring]
      exact dvd_neg.mpr p
    · refine ⟨3,?_⟩
      change h ∣ (i.val:ℤ)-((n:ℤ)-1-(s+j))
      rw [show (i.val:ℤ)-(n-1-(s+j))= -(n-1-i.val-(s+j)) by ring]
      exact dvd_neg.mpr p
  let b (i : Fin 5):=Classical.choose (pick i)
  have inj : Function.Injective b := by
    intro i k eq
    have d : h ∣ (i.val:ℤ)-a (b i) := Classical.choose_spec (pick i)
    rw [eq] at d
    exact narrow bad i k _ d (Classical.choose_spec (pick k))
  have z:=Fintype.card_le_of_injective b inj
  simp at z

#print axioms mirror
#print axioms bound
end
end GolaySpacing
