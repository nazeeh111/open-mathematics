import Std

namespace FoldRadix

/-- The centered powers in the four reciprocal pairs, in the producer's
least-significant coordinate first order. -/
structure Digits where
  a : Int
  b : Int
  c : Int
  d : Int
deriving DecidableEq, Repr

def valid (v : Digits) : Prop :=
  -255 ≤ v.a ∧ v.a ≤ 255 ∧ -255 ≤ v.b ∧ v.b ≤ 255 ∧
  -255 ≤ v.c ∧ v.c ≤ 255 ∧ -255 ≤ v.d ∧ v.d ≤ 255

def encode (v : Digits) : Int := v.a+511*(v.b+511*(v.c+511*v.d))
def digit (n : Int) := (n+255)%511-255
def carry (n : Int) := (n+255)/511
def decode (n : Int) : Digits := ⟨digit n,digit (carry n),digit (carry (carry n)),
  digit (carry (carry (carry n)))⟩
def inverse (v : Digits) : Digits := ⟨-v.a,-v.b,-v.c,-v.d⟩

private theorem step (n : Int) : digit n + 511*(carry n)=n := by
  unfold digit carry
  omega

private theorem bounded (n : Int) : -255≤digit n ∧ digit n≤255 := by
  unfold digit
  omega

theorem decode_valid (n : Int) : valid (decode n) := by
  exact ⟨(bounded _).1,(bounded _).2,(bounded _).1,(bounded _).2,
    (bounded _).1,(bounded _).2,(bounded _).1,(bounded _).2⟩

theorem decode_encode (v : Digits) (h : valid v) : decode (encode v)=v := by
  rcases v with ⟨a,b,c,d⟩
  unfold valid at h
  simp only at h
  unfold encode decode carry digit
  simp only
  congr 1 <;> omega

theorem encode_bounded (v : Digits) (h : valid v) :
    -34092088320 ≤ encode v ∧ encode v ≤ 34092088320 := by
  unfold encode valid at *
  omega

theorem encode_decode (n : Int) (lo : -34092088320≤n) (hi : n≤34092088320) :
    encode (decode n)=n := by
  have a:=step n
  have b:=step (carry n)
  have c:=step (carry (carry n))
  have d:=step (carry (carry (carry n)))
  have last : carry (carry (carry (carry n)))=0 := by unfold carry; omega
  rw [last] at d
  unfold encode decode
  simp only
  omega

theorem inverse_index (v : Digits) : encode (inverse v) = -encode v := by
  unfold encode inverse
  simp only
  omega

theorem inverse_valid (v : Digits) (h : valid v) : valid (inverse v) := by
  unfold inverse valid at *
  simp only
  omega

/-- Every admissible quadruple or its componentwise inverse occurs at a
nonnegative index in the exact production range. -/
theorem orbit_coverage (v : Digits) (h : valid v) :
    ∃ n : Int, 0≤n ∧ n<34092088321 ∧ (decode n=v ∨ decode n=inverse v) := by
  have bound:=encode_bounded v h
  by_cases nonneg : 0≤encode v
  · exact ⟨encode v,nonneg,by omega,Or.inl (decode_encode _ h)⟩
  · refine ⟨-encode v,by omega,by omega,Or.inr ?_⟩
    rw [←inverse_index]
    exact decode_encode _ (inverse_valid v h)

/-- Two nonnegative representatives can never be different indices for
the same unordered pair of exponent quadruples. -/
theorem orbit_unique (x y : Int) (hx : 0≤x ∧ x<34092088321) (hy : 0≤y ∧ y<34092088321)
    (eq : decode x=decode y ∨ decode x=inverse (decode y)) : x=y := by
  have a:=encode_decode x (by omega) (by omega)
  have b:=encode_decode y (by omega) (by omega)
  rcases eq with e|e
  · rw [e,b] at a; omega
  · rw [e,inverse_index,b] at a; omega

theorem unique_fixed (v : Digits) (h : valid v) :
    inverse v=v ↔ encode v=0 := by
  constructor
  · intro eq
    have z:=inverse_index v
    rw [eq] at z
    omega
  · intro z
    have e:=decode_encode v h
    rw [z] at e
    rw [←e]
    decide

#print axioms orbit_coverage
#print axioms orbit_unique
end FoldRadix
