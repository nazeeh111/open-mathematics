import BitSyntax
import BitFormula
import BitParser

/-! A single reduction and verifier on arrays of bits. Inputs of
invalid shape receive the same fixed, physically impossible map.
Both program bounds count bounded arithmetic with just length and
single-bit input queries. The machine simulation is in the paper. -/
namespace ThreeRows.Bounded.Bits
open Source

/-- The bits written by the reduction are exactly the output of
the compiler on each packed instance, even with redundant padding. -/
def Correct (p : Printer) : Prop :=
  (∀ f : Packed, p.run (source f) = Source.compile f.src) ∧
  (∀ s : Word, ¬ Shape s → p.run (tape s #[]) = bad)

theorem total_printer : ∃ p : Printer, Correct p := by
  obtain ⟨r,_,hr⟩ := print_bits
  obtain ⟨p,hp⟩ := run_choice r bad
  refine ⟨p,fun f => ?_,fun s => (hp s).2⟩
  exact ((hp (encode f)).1 (shape f)).trans (hr f).2.1

theorem Correct.exec {p : Printer} (hp : Correct p) (s : Word) :
    p.run (tape s #[]) = compileWord s := by
  by_cases h : Shape s
  · obtain ⟨f,rfl⟩ := (shape_iff s).mp h
    exact (hp.1 f).trans (compile_valid f).symm
  · exact (hp.2 s h).trans (compile_invalid h).symm

theorem Correct.reduces {p : Printer} (hp : Correct p) (s : Word) :
    let v := p.run (tape s #[])
    grid v ∧ v.size ≤ 6300*(4*s.size+1)^2 ∧ (sat s ↔ accepts v) := by
  by_cases h : Shape s
  · obtain ⟨f,rfl⟩ := (shape_iff s).mp h
    dsimp only
    have eq : p.run (tape (encode f) #[]) = Source.compile f.src := hp.1 f
    rw [eq,sat_encode]
    have b : f.src.length ≤ (encode f).size := by
      rw [size,Nat.succ_mul]
      omega
    exact ⟨well_formed _,Nat.le_trans (quadratic _).1
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)),compile_iff _⟩
  · dsimp only
    rw [hp.2 s h]
    have u : ¬ sat s := by
      rintro ⟨f,rfl,_⟩
      exact h (shape f)
    refine ⟨⟨6,by decide,Physical.fixture0,rfl⟩,?_,iff_of_false u bad_rejected⟩
    rw [bad,Physical.bit_count]
    have b : 1 ≤ (4*s.size+1)^2 := Nat.pow_le_pow_left (n := 1) (by omega) 2
    omega

/-- The existential input to the verifier is a polynomial length
binary word. Its sum-of-bits ranks are checked without assumptions
on their size, order or uniqueness. -/
theorem classification :
    ∃ (p : Printer) (c : Code) (P Q : Poly), Correct p ∧
      (∀ s : Word,
        let v := p.run (tape s #[])
        p.cost (tape s #[]) ≤ P.atN (s.size+1) ∧
        v = compileWord s ∧ grid v ∧ v.size ≤ 6300*(4*s.size+1)^2 ∧
        labels (mapWord v) = v ∧ (sat s ↔ foldable (mapWord v))) ∧
      (∀ w : Word,
        (∀ z : Word, c.cost (initial (tape w z)) ≤ Q.atN (w.size+1) ∧
          (c.val (initial (tape w z)) = 1 ↔ Witness.verify (labels w) (ranks w z) = true)) ∧
        (foldable w ↔ ∃ z : Word, z.size ≤ (2*w.size)^2 ∧
          c.val (initial (tape w z)) = 1)) ∧
      (∀ w : Word, foldable w ↔ sat (encode (pack (ToSAT.fromWord (labels w))))) := by
  obtain ⟨p,h⟩ := total_printer
  obtain ⟨c,q,k⟩ := verifier
  refine ⟨p,c,p.bound,q,h,?_,k,reverse⟩
  intro s
  obtain ⟨g,b,r⟩ := h.reduces s
  have eq := as_labels (grid_binary g)
  refine ⟨p.polynomial (small s #[]),h.exec s,g,b,eq,?_⟩
  unfold foldable
  rw [eq]
  exact r

end ThreeRows.Bounded.Bits
