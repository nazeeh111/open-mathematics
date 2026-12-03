import Std

namespace PeriodicRowObstruction

/-- The commutative integral domain laws used in the obstruction. -/
structure DomainLaws (K : Type) [OfNat K 0] [OfNat K 1] [Add K] [Sub K] [Mul K] : Prop where
  zeroAdd : ∀ a : K, 0 + a = a
  zeroMul : ∀ a : K, 0 * a = 0
  mulZero : ∀ a : K, a * 0 = 0
  oneMul : ∀ a : K, 1 * a = a
  mulAssoc : ∀ a b c : K, (a * b) * c = a * (b * c)
  mulComm : ∀ a b : K, a * b = b * a
  addMul : ∀ a b c : K, (a + b) * c = a * c + b * c
  subMul : ∀ a b c : K, (a - b) * c = a * c - b * c
  eqZeroOrEqZero : ∀ a b : K, a * b = 0 → a = 0 ∨ b = 0

variable {K : Type} [OfNat K 0] [OfNat K 1] [Add K] [Sub K] [Mul K]

/-- The value and the first derivative at a point. -/
structure Jet (K : Type) where
  value : K
  slope : K

namespace Jet

def constant (a : K) : Jet K := ⟨a, 0⟩
def add (a b : Jet K) : Jet K := ⟨a.value + b.value, a.slope + b.slope⟩
def sub (a b : Jet K) : Jet K := ⟨a.value - b.value, a.slope - b.slope⟩
def mul (a b : Jet K) : Jet K :=
  ⟨a.value * b.value, a.slope * b.value + a.value * b.slope⟩
def scale (x : Jet K) (v : K) : Jet K := ⟨x.value, x.slope * v⟩

end Jet

/-- Horner evaluation, with the constant coefficient at the head. -/
def horner (x : Jet K) : List K → Jet K
  | [] => Jet.constant 0
  | a :: as => Jet.add (Jet.constant a) (Jet.mul x (horner x as))

structure EndomorphismLaws (f : K → K) : Prop where
  mapZero : f 0 = 0
  mapAdd : ∀ a b : K, f (a+b) = f a + f b
  mapMul : ∀ a b : K, f (a*b) = f a * f b

omit [OfNat K 1] [Sub K] in
theorem horner_value_map (f : K → K) (hf : EndomorphismLaws f)
    (cs : List K) (hc : ∀ c ∈ cs, f c = c) (x y : Jet K)
    (hxy : f x.value = y.value) :
    f (horner x cs).value = (horner y cs).value := by
  induction cs with
  | nil => exact hf.mapZero
  | cons c cs ih =>
    change f (c + x.value * (horner x cs).value) =
      c + y.value * (horner y cs).value
    rw [hf.mapAdd, hf.mapMul, hc c (by simp), hxy,
        ih (fun c' h => hc c' (by simp [h]))]

theorem norm_zero_has_zero_slope (L : DomainLaws K)
    (f : K → K) (hf : EndomorphismLaws f) (hzero : ∀ a, f a = 0 → a = 0)
    (cs : List K) (hc : ∀ c ∈ cs, f c = c) (x y : Jet K)
    (hxy : f x.value = y.value)
    (hz : (Jet.mul (horner x cs) (horner y cs)).value = 0) :
    (Jet.mul (horner x cs) (horner y cs)).slope = 0 := by
  have hm := horner_value_map f hf cs hc x y hxy
  have hz' : (horner x cs).value * (horner y cs).value = 0 := hz
  have h : (horner x cs).value = 0 ∧ (horner y cs).value = 0 := by
    rcases L.eqZeroOrEqZero _ _ hz' with ha | hb
    · exact ⟨ha, by rw [← hm, ha, hf.mapZero]⟩
    · exact ⟨hzero _ (hm.trans hb), hb⟩
  simp only [Jet.mul, h.1, h.2, L.mulZero, L.zeroMul, L.zeroAdd]

/-- The trace polynomials with L₀ = 2, L₁ = T, and Lₖ₊₂ = T Lₖ₊₁ − Lₖ,
evaluated with their first derivatives. -/
def trace (x : Jet K) : Nat → Jet K
  | 0 => Jet.constant (1 + 1)
  | 1 => x
  | k + 2 => Jet.sub (Jet.mul x (trace x (k+1))) (trace x k)

def traceSum (x : Jet K) : Nat → List K → Jet K
  | _, [] => Jet.constant 0
  | k, a :: as =>
    Jet.add (Jet.mul (Jet.constant a) (trace x k)) (traceSum x (k+1) as)

def residual (n : K) (ac : List K) (x : Jet K) : Jet K :=
  Jet.sub (Jet.constant n) (traceSum x 1 ac)

private theorem scale_const (L : DomainLaws K) (a v : K) :
    Jet.scale (Jet.constant a) v = Jet.constant a := by
  simp [Jet.scale, Jet.constant, L.zeroMul]

private theorem scale_add (L : DomainLaws K) (a b : Jet K) (v : K) :
    Jet.scale (Jet.add a b) v = Jet.add (Jet.scale a v) (Jet.scale b v) := by
  simp [Jet.scale, Jet.add, L.addMul]

private theorem scale_sub (L : DomainLaws K) (a b : Jet K) (v : K) :
    Jet.scale (Jet.sub a b) v = Jet.sub (Jet.scale a v) (Jet.scale b v) := by
  simp [Jet.scale, Jet.sub, L.subMul]

private theorem scale_mul (L : DomainLaws K) (a b : Jet K) (v : K) :
    Jet.scale (Jet.mul a b) v = Jet.mul (Jet.scale a v) (Jet.scale b v) := by
  have h (a b c : K) : (a*b)*c = (a*c)*b := by
    rw [L.mulAssoc, L.mulComm b c, ← L.mulAssoc]
  simp only [Jet.scale, Jet.mul, L.addMul, h a.slope, L.mulAssoc a.value]

private theorem trace_scale (L : DomainLaws K) (x : Jet K) (v : K) :
    ∀ k, trace (Jet.scale x v) k = Jet.scale (trace x k) v
  | 0 => (scale_const L _ _).symm
  | 1 => rfl
  | k + 2 => by
    simp only [trace, trace_scale L x v k, trace_scale L x v (k+1),
      scale_sub L, scale_mul L]

private theorem traceSum_scale (L : DomainLaws K) (x : Jet K) (v : K) :
    ∀ (cs : List K) k, traceSum (Jet.scale x v) k cs = Jet.scale (traceSum x k cs) v
  | [], _ => (scale_const L _ _).symm
  | a :: ac, k => by
    simp only [traceSum, traceSum_scale L x v ac, trace_scale L, scale_add L,
      scale_mul L, scale_const L]

theorem residual_chain (L : DomainLaws K) (n t v : K) (ac : List K) :
    residual n ac ⟨t, v⟩ = Jet.scale (residual n ac ⟨t, 1⟩) v := by
  have ht : Jet.scale (⟨t, 1⟩ : Jet K) v = ⟨t, v⟩ := by
    simp [Jet.scale, L.oneMul]
  rw [← ht]
  simp only [residual, scale_sub L, scale_const L, traceSum_scale L]

/-- A simple trace-residual root rules out a norm identity along any nonzero
tangent. For the quadratic-field application, f is Frobenius, the values of
x and y are reciprocal, and t = z + z⁻¹ and v = 1 − z⁻². The theorem takes
the proposed first-order norm identity to a contradiction. -/
theorem simple_root_obstruction (L : DomainLaws K)
    (f : K → K) (hf : EndomorphismLaws f) (hzero : ∀ a, f a = 0 → a = 0)
    (cs : List K) (hc : ∀ c ∈ cs, f c = c) (x y : Jet K)
    (hxy : f x.value = y.value)
    (n t v : K) (ac : List K) (hv : v ≠ 0)
    (hval : (residual n ac ⟨t, 1⟩).value = 0)
    (hderiv : (residual n ac ⟨t, 1⟩).slope ≠ 0) :
    residual n ac ⟨t, v⟩ ≠ Jet.mul (horner x cs) (horner y cs) := by
  intro hn
  have hh := (residual_chain L n t v ac).symm.trans hn
  have hnorm : (Jet.mul (horner x cs) (horner y cs)).value = 0 :=
    (congrArg Jet.value hh).symm.trans hval
  have hs := norm_zero_has_zero_slope L f hf hzero cs hc x y hxy hnorm
  have hs' : (residual n ac ⟨t, 1⟩).slope * v = 0 :=
    (congrArg Jet.slope hh).trans hs
  exact (L.eqZeroOrEqZero _ _ hs').elim hderiv hv

/-- Specialization to the reciprocal argument. The trace is z + z⁻¹
and has derivative 1 − z⁻². The conjugate of the chosen root is its inverse
in the nonsplit quadratic application. -/
theorem reciprocal_root_obstruction (L : DomainLaws K)
    (f : K → K) (hf : EndomorphismLaws f) (hzero : ∀ a, f a = 0 → a = 0)
    (cs : List K) (hc : ∀ c ∈ cs, f c = c)
    (z zInv n : K) (hconj : f z = zInv)
    (htangent : 1 - zInv * zInv ≠ 0) (ac : List K)
    (hval : (residual n ac ⟨z + zInv, 1⟩).value = 0)
    (hderiv : (residual n ac ⟨z + zInv, 1⟩).slope ≠ 0) :
    residual n ac ⟨z + zInv, 1 - zInv * zInv⟩ ≠
      Jet.mul (horner ⟨z, 1⟩ cs) (horner ⟨zInv, 0 - zInv * zInv⟩ cs) :=
  simple_root_obstruction L f hf hzero cs hc _ _ hconj n _ _ ac
    htangent hval hderiv

#print axioms simple_root_obstruction
#print axioms reciprocal_root_obstruction

end PeriodicRowObstruction
