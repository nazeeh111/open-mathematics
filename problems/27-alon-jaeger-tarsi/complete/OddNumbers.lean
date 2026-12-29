import NumberChecks

/-!
# The numerical steps in the odd-dimensional classification

The strict rank-five case needs only moments 0, 2 and 4. The last table
enumerates forbidden triples for two explicitly specified matrices. Its
entries count the outputs on the 64 inputs with no zero coordinate.
These calculations use kernel reduction on natural numbers and integers.
-/

namespace AJT.Certificates

/-- Binomial majorant for eleven labels in dimension five, with every
hyperplane missing at least five labels. The last inequality is strict. -/
def elevenRow : Row := ⟨5, 11, 1, [4, 0, 60, 0, 1032], [], 103⟩

theorem eleven :
    elevenRow.passes = true ∧
    elevenRow.numerator = 4 * 1620520 ∧
    4 * 103 * 5^6 < elevenRow.numerator := by decide +kernel

/-- Triples in the five-element field, represented by their least
nonnegative residues. -/
abbrev Triple := ℕ × ℕ × ℕ

def triples (values : List ℕ) : List Triple :=
  values.flatMap fun x => values.flatMap fun y => values.map fun z => (x,y,z)

def nonzeroInputs := triples [1,2,3,4]
def targets := triples [0,1,2,3,4]

/-- Case 2. The second coordinate is x - y in the field. -/
def secondMap (v : Triple) : Triple :=
  let (x,y,z) := v
  ((x+y)%5, (x+4*y)%5, (x+z)%5)

/-- Case 3. The three non-path edges between four vertices. -/
def thirdMap (v : Triple) : Triple :=
  let (x,y,z) := v
  ((x+y)%5, (y+z)%5, (x+y+z)%5)

def avoidTriple (x y : Triple) : Bool :=
  x.1 != y.1 && x.2.1 != y.2.1 && x.2.2 != y.2.2

def distribution (f : Triple → Triple) : List ℕ :=
  let outputs := nonzeroInputs.map f
  let counts := targets.map fun t => (outputs.filter (avoidTriple t)).length
  [24,26,30,32,33,34,35,36].map fun l => (counts.filter (· == l)).length

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem third_order :
    nonzeroInputs.length = 64 ∧ targets.length = 125 ∧
    distribution secondMap = [1,4,16,36,32,4,8,24] ∧
    distribution thirdMap = [1,0,24,48,0,16,24,12] := by decide +kernel

#print axioms eleven
#print axioms third_order

end AJT.Certificates
