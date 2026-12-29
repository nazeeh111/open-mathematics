import ThreeBasis
import ParityBlockBridge

/-!
The ordinary four-mark finiteness argument from a single hypercentral
commutator. No law on new involutions in an image is used.
-/

namespace UniversalInvolutionGroup.ColourDescent

def shared (x y z : G4) := U.comm (U.comm x y) (U.comm x z)

def Seed : Prop := U.Hyper (shared (gen 0) (gen 1) (gen 2))

def Generates (x y z t : G4) : Prop :=
  ∀ S, U.Closed S → S x → S y → S z → S t → ∀ w, S w

private def tuple (x y z t : G4) : Mark → G4
  | 0 => x
  | 1 => y
  | 2 => z
  | 3 => t

theorem seed_substitution (seed : Seed) {x y z t : G4} (hx : square mul x = one)
    (hy : square mul y = one) (hz : square mul z = one) (ht : square mul t = one)
    (hg : Generates x y z t) : U.Hyper (shared x y z) := by
  have hs : ∀ i : Mark, square mul (tuple x y z t i) = one := by
    intro i
    match i with
    | 0 => exact hx
    | 1 => exact hy
    | 2 => exact hz
    | 3 => exact ht
  let m := (canonical 4).rename (tuple x y z t) hs
  let f := lift m
  have hm (a b : G4) : f (U.mul a b) = U.mul (f a) (f b) :=
    (lift_preserves m).2.2.1 a b
  have hi (a : G4) : f (U.inv a) = U.inv (f a) := (lift_preserves m).2.2.2 a
  have im : U.Closed (fun w => ∃ v, f v = w) := by
    refine ⟨⟨one,rfl⟩, ?_, ?_⟩
    · rintro _ _ ⟨u,rfl⟩ ⟨v,rfl⟩
      exact ⟨U.mul u v, hm _ _⟩
    · rintro _ ⟨u,rfl⟩
      exact ⟨U.inv u, hi _⟩
  have onto : ∀ w, ∃ v, f v = w :=
    hg _ im ⟨gen 0,rfl⟩ ⟨gen 1,rfl⟩ ⟨gen 2,rfl⟩ ⟨gen 3,rfl⟩
  obtain ⟨n, hn⟩ := seed
  have h := U.upper_surjection f onto rfl hm hi hn
  simp only [shared, GroupLaws.comm, hm, hi] at h
  exact ⟨n, h⟩

theorem embed_closed (i : Mark) {S : G4 → Prop} (hs : U.Closed S) :
    F.Closed (fun v => S (embed i v)) := by
  refine ⟨hs.one, ?_, ?_⟩
  · intro x y hx hy
    change S (embed i (mul x y))
    rw [embed_mul]
    exact hs.mul hx hy
  · intro x hx
    change S (embed i (inv x))
    rw [embed_inv]
    exact hs.inv hx

theorem generate_four (i : Mark) {S : G4 → Prop} (hs : U.Closed S)
    (hi : S (gen i)) (rest_mem : ∀ v, S (embed i v)) : ∀ x, S x := by
  have marks (j : Mark) : S (gen j) := by
    by_cases h : j = i
    · rwa [h]
    obtain ⟨k, rfl⟩ := rest_onto i j h
    exact rest_mem (gen k)
  exact induction_on_marks S hs.one (fun _ j h => hs.mul h (marks j))

theorem hyper_shared_iff (x y z : G4) : U.Hyper (shared x y z) ↔
    reduction.G.Commutes (reduction.G.comm (reduction.π x) (reduction.π y))
      (reduction.G.comm (reduction.π x) (reduction.π z)) := by
  rw [← U.kernel, ← reduction.G.comm_eq_one_iff]
  rfl

theorem symm_comm {x y : G4} (hx : square mul x = one) (hy : square mul y = one) :
    U.comm x y = U.comm y x := by
  rw [U.comm_flip]
  exact U.inverse_unique (x := U.comm y x) (y := U.comm y x)
    ((canonical 4).comm_square_mem hy hx)

theorem commute_lifted {x y : G4} (h : U.Commutes x y) :
    reduction.G.Commutes (reduction.π x) (reduction.π y) := by
  change mul x y = mul y x at h
  exact congrArg reduction.π h

theorem commute_conjugate {i : Mark} {x : Three} (hx : square mul x = one) :
    reduction.G.Commutes (reduction.mark i) (reduction.atWord i (embed i x)) :=
  commute_lifted ((canonical 4).commutes_self_conj_of_square_one
    ((canonical 4).genSq i) (embed_square i hx))

theorem commute_displacement {i : Mark} {x : Three} (hx : square mul x = one) :
    reduction.G.Commutes (reduction.mark i)
      (reduction.G.comm (reduction.mark i) (reduction.π (embed i x))) :=
  reduction.G.commutes_mul (reduction.G.commutes_inv rfl) (commute_conjugate hx)

theorem square_image {i : Mark} {x : Three} (hx : square mul x = one) :
    square reduction.G.mul (reduction.π (embed i x)) = reduction.G.one :=
  congrArg reduction.π (embed_square i hx)

abbrev projected (i : Mark) (x : Three) := reduction.π (embed i x)

abbrev delta (i : Mark) (x : Three) := reduction.G.comm (reduction.mark i) (projected i x)

namespace ThreeBasis

variable (B : ThreeBasis)

theorem shared_colours (seed : Seed) (i : Mark) {p q : Three}
    (hp : square mul p = one) (hq : square mul q = one)
    (cp : B.BasisParity p) (cq : B.BasisParity q) (ne : B.p p ≠ B.p q) :
    reduction.G.Commutes (delta i p) (delta i q) ∧
    reduction.G.Commutes (delta i p) (reduction.G.comm (projected i p) (projected i q)) := by
  obtain ⟨r, hr⟩ := B.complete cp cq ne
  have gen₄ : Generates (gen i) (embed i p) (embed i q) (embed i (gen r)) :=
    fun _ hs ha h₁ h₂ h₃ => generate_four i hs ha (hr _ (embed_closed i hs) h₁ h₂ h₃)
  have gen₄' : Generates (embed i p) (gen i) (embed i q) (embed i (gen r)) :=
    fun _ hs h₁ ha h₂ h₃ => gen₄ _ hs ha h₁ h₂ h₃
  have h₁ := embed_square i hp
  have h₂ := embed_square i hq
  have h₃ := embed_square i (show square mul (gen r) = one from (canonical 3).genSq r)
  have ha : square mul (gen i) = one := (canonical 4).genSq i
  constructor
  · exact (hyper_shared_iff _ _ _).mp (seed_substitution seed ha h₁ h₂ h₃ gen₄)
  · have eq : U.comm (gen i) (embed i p) = U.comm (embed i p) (gen i) := symm_comm ha h₁
    have e := congrArg reduction.π eq
    rw [reduction.mapComm, reduction.mapComm] at e
    change reduction.G.Commutes (reduction.G.comm (reduction.π (gen i)) (reduction.π (embed i p))) _
    rw [e]
    exact (hyper_shared_iff _ _ _).mp (seed_substitution seed h₁ ha h₂ h₃ gen₄')

theorem conjugate_parity (p q : Three) : B.p (F.conj p q) = B.p p := by
  change B.p (mul (inv q) (mul p q)) = _
  rw [B.p_mul, B.p_mul, B.p_inv, Nat.xor_comm (B.p p), ← Nat.xor_assoc,
    Nat.xor_self, Nat.zero_xor]

/-- The three types of rank-three witness required by the proof. -/
def Witness (x : Three) : Prop :=
  square mul x = one ∨
  (∃ p v : Three, square mul p = one ∧ square mul v = one ∧ B.BasisParity p ∧
    B.BasisParity v ∧ B.p p ≠ B.p v ∧ mul p v = x) ∨
  (∃ p q v : Three, square mul p = one ∧ square mul q = one ∧ square mul v = one ∧
    B.BasisParity p ∧ B.BasisParity q ∧ B.BasisParity v ∧ B.p p ≠ B.p q ∧
    B.p p ≠ B.p v ∧ mul (F.comm p q) v = x)

theorem test_witness (seed : Seed) (i : Mark) (x : Three) (hx : B.Witness x) :
    reduction.G.Commutes (reduction.mark i) (reduction.atWord i (embed i x)) := by
  rcases hx with h | ⟨p,v,hp,hv,cp,cv,ne,rfl⟩ |
    ⟨p,q,v,hp,hq,hv,cp,cq,cv,npq,npv,rfl⟩
  · exact commute_conjugate h
  · rw [embed_mul]
    exact reduction.G.parity_product_witness (reduction.mark i) (projected i p) (projected i v)
      (square_image hv) (commute_displacement hp) (commute_displacement hv)
      (B.shared_colours seed i hp hv cp cv ne).1
  · have hconj : square mul (F.conj p q) = one := F.conj_square_one (t := p) hp q
    have cconj : B.BasisParity (F.conj p q) := by
      unfold BasisParity at *
      simpa only [B.conjugate_parity] using cp
    have nconj : B.p (F.conj p q) ≠ B.p v := by rwa [B.conjugate_parity]
    have hcomm : square mul (F.comm p q) = one := (canonical 3).comm_square_mem hp hq
    have bridge := (B.shared_colours seed i hconj hv cconj cv nconj).1
    unfold delta projected at bridge
    rw [embed_conj, reduction.mapConj] at bridge
    have hu := commute_displacement (i := i) hcomm
    rw [embed_comm, reduction.mapComm] at hu
    rw [embed_mul, embed_comm]
    exact reduction.G.parity_commutator_witness (reduction.mark i) (projected i p)
      (projected i q) (projected i v) (square_image hv)
      (B.shared_colours seed i hp hq cp cq npq).2
      (B.shared_colours seed i hp hv cp cv npv).1 bridge hu (commute_displacement hv)

theorem collapse_from_seed (seed : Seed)
    (cover : ∀ x, 1 ≤ B.p x ∧ B.p x ≤ 6 → B.Witness x) :
    ∀ z, z = reduction.G.one := by
  apply reduction.collapse_of_complement
  intro i x hx
  exact B.test_witness seed i x (cover x (B.parity_range i x hx))

end ThreeBasis
end UniversalInvolutionGroup.ColourDescent
