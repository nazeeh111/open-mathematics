import Endpoint
import Upper

/-! Concrete public statement. This file is separate from the generators.
The input counts and the integer in the lower endpoint are repeated here
to make an accidental change in the verified target a type error. -/
namespace C7
set_option exponentiation.threshold 1000000

def population : Nat :=
  139381175882151023103205211547604414359126429547513593099129952467363359013336706854551516908602951095964980544311020999202652459083639615036707609830728454435271184444601985859358544348264101671008737798396220533708620897932570310402631207403540242966926999910626325122855401672620583432577557033731718793630279408732272103354724910803588766413861419812828353

def comparator : Nat :=
  139378967190116943840150204138406558296148173406620196617484151066158451601388817056234838564846473113303696902482013613948865149274966643855438559966859107124220768950683389713634176299546677847549430225439713838378720182877597353448593616680707625947279855912191400596391077434993132364889712911890761438705944293682500409395551699151040047698852479570135105

def previous : Nat :=
  139378969118703911886642539703910370344489610472441817693974286573301939129705947803788670649455589733855499583323404944200286972200127462039827575180549095010931617887785700320572603708074288234793239561685607833796099768337376309678941384704479604229331325179625860273928355567013434097277722662804226031702859914310628048258402131106422879614258830650258497

def numerator : Nat := 3258840828519472217045278549235

theorem seven_cycle_code : Code population 700 :=
  fromDistance Seven.encoded

theorem strict_comparison : comparator ^ 700 < population ^ 700 :=
  Seven.better

theorem strict_chain :
    comparator ^ 700 < previous ^ 700 ∧ previous ^ 700 < population ^ 700 :=
  ⟨Nat.pow_lt_pow_left (by decide +kernel : comparator < previous) (by decide),
   Nat.pow_lt_pow_left (by decide +kernel : previous < population) (by decide)⟩

theorem exact_bracket :
    numerator ^ 700 < population * 10 ^ 21000 ∧
    population * 10 ^ 21000 < (numerator + 1) ^ 700 :=
  Seven.bracket

theorem capacity_lower : BelowCapacity numerator (10 ^ 30) :=
  fromBracket seven_cycle_code exact_bracket.1

theorem alpha_700 : population ≤ alpha 700 :=
  le_alpha seven_cycle_code

theorem capacity_cut :
    ∃ d : Nat, 0 < d ∧ numerator ^ d < alpha d * (10 ^ 30) ^ d :=
  ((lower_iff _ _).mp capacity_lower).2

#print axioms C7.seven_cycle_code
#print axioms C7.strict_comparison
#print axioms C7.strict_chain
#print axioms C7.exact_bracket
#print axioms C7.capacity_lower
#print axioms C7.lower_iff
#print axioms C7.alpha_700
#print axioms C7.capacity_cut
#print axioms C7.Lovasz.all_powers
#print axioms C7.Lovasz.upper_bracket
#print axioms C7.Lovasz.ceiling
end C7
