import Renewal

/-! Closed numerical targets for the smaller certificate. The application
to actual templates is made in Acceptance after checking all inputs. -/
namespace C7
open Seven.Template
set_option exponentiation.threshold 1000000
set_option maxHeartbeats 4500000
set_option maxRecDepth 50000

def layer0 : Nat :=
  360486862863620878982100159612102415237731200364844259119928752963144162756756376111471651091152097126895872440878416814422855292907862326976174097395525279574944886612066517471969

def layer8 : Nat :=
  1125703695404363509295734183732841524300834620069931638839499302467906944381622136087045187909719370641196501955809364769024182518152173280618271123068030976

def layer16 : Nat :=
  81976123868667090614557553606329449737719414393067443193148300561595627860955489987310693982818390115934754918443796134012784326469579712

def layer35 : Nat :=
  5578687715755926854374453652941807282528416234111683326187041014487753848792052556992512

def coefficients : Histogram :=
  [layer0, 0, 0, 0, 0, 0, 0, 0, layer8, 0, 0, 0, 0, 0, 0, 0, layer16, 0,
   0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, layer35]

def shortSize : Nat :=
  373340642193242067977057615896305683297064092243890809634297294661284302111618097131787255828711529134904002824375832767688397655134392740340860185465639363423080791579999980898977

def shortNumerator : Nat :=
  3258840897299583177688301485614349357

def renewalNumerator : Nat :=
  3258841489579493979977208186164590585

def cut : Nat :=
  3258841489579493979977208186164

-- End of numerical pins
def layerSum (a b : Nat) := pay 1 coefficients (fun i => (a^5)^i * (b^5)^(70-i))

theorem short_interval :
    shortNumerator ^ 350 < shortSize * (10 ^ 36) ^ 350 ∧
    shortSize * (10 ^ 36) ^ 350 < (shortNumerator + 1) ^ 350 := by decide +kernel

theorem root_interval :
    (renewalNumerator ^ 5) ^ 70 < layerSum renewalNumerator (10^36) ∧
    layerSum (renewalNumerator+1) (10^36) < ((renewalNumerator+1) ^ 5) ^ 70 := by
  decide +kernel

theorem stops : pay 1 coefficients (fun i => if i < 70 then 0 else 1) = 0 := by
  decide +kernel

theorem crossing {f : Nat → Nat} (h : Realizes 1 70 coefficients f)
    {a b : Nat} (hb : 0<b) (rise : (a^5)^70 < layerSum a b) :
    BelowCapacity a b :=
  cut_of_profile h (by decide) hb rise

/-- Avoid asking the elaborator to expand a number with over 10^32 digits. -/
def Above (a b m d : Nat) : Prop := a^d < m*b^d
def Beats (m d k e : Nat) : Prop := k^d < m^e

private theorem finite_at {f : Nat → Nat} (h : Realizes 1 70 coefficients f) (n : Nat)
    (he : (10^32+70)*(cut^5)^70 ≤ n*(367*(10^30)^5)^70) :
    Above cut (10^30) (f n) (5*n) := by
  exact h.growth cut (10^30) (10^32) n
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    he (by decide +kernel)

theorem finite_test {f : Nat → Nat} (h : Realizes 1 70 coefficients f) :
    Code (f (2*10^32)) (10^33) ∧ Above cut (10^30) (f (2*10^32)) (10^33) := by
  rw [show 10^33 = 5*(2*10^32) by decide +kernel]
  exact ⟨h.code _,finite_at h _ (by decide +kernel)⟩

theorem beats_short {m d : Nat} (hd : d≠0) (h : Above cut (10^30) m d) :
    Beats m d shortSize 350 :=
  compare_rates hd (by decide) h
    (by decide +kernel : shortSize * (10^30)^350 < cut^350)

theorem finite_advance {f : Nat → Nat} (h : Realizes 1 70 coefficients f) :
    Beats (f (2*10^32)) (10^33) shortSize 350 :=
  beats_short (by decide) (finite_test h).2

end C7
