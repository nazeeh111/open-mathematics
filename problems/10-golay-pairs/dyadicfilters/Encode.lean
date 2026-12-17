import DyadicGate
/-! Correspondence between the integer Laurent product and
the rational recurrence obtained from ordinary lag sums. -/
namespace DyadicGolay
open GolayDivision Piece RationalGolay
noncomputable section
set_option maxHeartbeats 4000000
set_option Elab.async false

def loc (n i : ℕ) : ℤ := 2*(i:ℤ)-n

structure Fits (P : Piece) (d n : ℕ) (v : Col) : Prop where
  left (i : ℕ) : (P.a (loc n i):ℚ)=2^d*(v i).1
  right (i : ℕ) : (P.b (loc n i):ℚ)=2^d*(v i).2
  outside (j : ℤ) : (∀ i : ℕ, j≠loc n i) → P.a j=0 ∧ P.b j=0

lemma initialFits : Fits 1 0 0 RationalGolay.one := by
  have h (i : ℤ) : (1:R) i=if i=0 then 1 else 0 := by
    change (Finsupp.single 0 (1:ℤ) : R) i=_
    simp [Finsupp.single_apply,eq_comm]
  constructor
  · intro i; cases i with
    | zero => simp [h,loc,RationalGolay.one]
    | succ i =>
      have nz : loc 0 (i+1)≠0 := by unfold loc;omega
      simp [h,nz,RationalGolay.one]
  · intro i; simp [RationalGolay.one]; split <;> simp
  · intro j bad
    have nz : j≠0 := by simpa [loc] using bad 0
    simp [h,nz]

lemma prepend {P X : Piece} {d n k : ℕ} {p : ℤ} {v : Col}
    (old : Fits P d n v) (a : X.a=(2:R)^k) (b : X.b=(p:R)) :
    Fits (delay*(X*P)) (k+d) (n+1) (gate ((p:ℚ)/2^k) v) := by
  have nz : (2:ℚ)^k≠0 := pow_ne_zero _ (by decide)
  constructor
  · intro i
    rw [gate_a X P a b,show loc (n+1) i+1=loc n i by unfold loc;omega]
    change _=2^(k+d)*((v i).1-((p:ℚ)/2^k)*(v i).2)
    push_cast
    rw [old.left,old.right,pow_add]
    field_simp
    ring
  · intro i
    rw [gate_b X P a b]
    cases i with
    | zero =>
      have z:=old.outside (loc (n+1) 0-1) (by intro i;unfold loc;omega)
      simp [gate,z.1,z.2]
    | succ i =>
      rw [show loc (n+1) (i+1)-1=loc n i by unfold loc;omega]
      change _=2^(k+d)*(((p:ℚ)/2^k)*(v i).1+(v i).2)
      push_cast
      rw [old.left,old.right,pow_add]
      field_simp
      ring
  · intro j bad
    have l:=old.outside (j+1) (by
      intro i e;apply bad i;unfold loc at *;omega)
    have r:=old.outside (j-1) (by
      intro i e;apply bad (i+1);unfold loc at *;omega)
    rw [gate_a X P a b,gate_b X P a b,l.1,l.2,r.1,r.2]
    simp

theorem encode (L : List ℚ) (all : ∀ t∈L, dyadic t) :
    ∃ (P : Piece) (d : ℕ), Word P ∧ Fits P d L.length (run L) ∧
       (P.wt:ℚ)=(2^d:ℚ)^2*cost L := by
  induction L with
  | nil => exact ⟨1,0,Word.nil,initialFits,by simp [cost]⟩
  | cons t L ih =>
    obtain ⟨P,d,w,f,g⟩:=ih (fun t u => all t (List.mem_cons_of_mem _ u))
    obtain ⟨k,p,j,rfl⟩:=all t List.mem_cons_self
    obtain ⟨X,h,a,b,e⟩:=stage k p j
    refine ⟨delay*(X*P),k+d,join delay_word (join h w),prepend f a b,?_⟩
    rw [mul_wt,mul_wt,show delay.wt=1 from rfl,one_mul,Nat.cast_mul,e,g,cost,pow_add]
    ring

#print axioms encode
end
end DyadicGolay
