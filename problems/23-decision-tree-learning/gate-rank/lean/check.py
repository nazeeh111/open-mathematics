"""Run after lake build, via lake env python3 -B check.py.

The standard Lean environment is already on PATH. Replay and consumer
checks fail closed on diagnostics. No original source file is edited.
"""
from pathlib import Path
import re
import subprocess
from tempfile import NamedTemporaryFile


BASE = Path(__file__).resolve().parent
FLAGS = ['lean', '-j1', '-DwarningAsError=true']
CHANGES = {
    'orderNested': ('a ⊆ responses','b ⊆ responses'),
    'orderDistinguished': ('.card < (responses','.card > (responses'),
    'orderComplete': ('↔ a < b','↔ a > b'),
    'orderValid': ('↔ a < b','↔ a > b'),
    'calibratePoint': ('= (p+1)*w','= (p+2)*w'),
    'marksPaid': ('cost < ∑','cost > ∑'),
    'mixedFrequencies': ('i+j < g','i+j > g'),
    'predictorDepth': ('1/2-e-6*p-2*z ≤ q','1/2-e-6*p-2*z < q'),
    'outputCount': ('2^(q-6) ≤ leaves','2^(q-6) < leaves'),
    'pathWeights': ('truth i) ≤ (∑','truth i) < (∑'),
    'trialError': ('p ≤ good+e','p < good+e'),
    'allReplies': ('18*2^j ≤','18*2^j <'),
    'squarePrice': ('^2 ≤ 4','^2 < 4'),
    'priceTerm': (' ≤ 12*8^i',' < 12*8^i'),
    'finiteTrials': ('= 32^b','= 31^b'),
    'sampledCalls': ('T b ≤ 32^b','T b < 32^b'),
    'orCheck': ('f X ↔ ∃','¬ f X ↔ ∃'),
    'andCheck': ('f X ↔ S','¬ f X ↔ S'),
    'orderMargin': ('y < x','x < y'),
    'batchOffers': ('F.card * 2^j ≤','F.card * 2^j <'),
    'branchCopies': ('≤ k*2^b','< k*2^b'),
    'advanceCost': ('= 8*slots','= 9*slots'),
    'allCosts': ('= 4*8^b','= 5*8^b'),
    'allCalls': ('T b ≤ 8^b','T b < 8^b'),
    'validExtra': ('Valid (extend','¬ Valid (extend'),
    'includesFree': ('= both (extend','≠ both (extend'),
    'nextSlot': ('≤ 6 * extend','< 6 * extend'),
    'nextLayer': ('≤ 6^(j+1)','< 6^(j+1)'),
    'weightedTable': ('≤ 6*(∑','< 6*(∑'),
    'paddingWords': ('≤ (T.card','< (T.card'),
    'degreeMix': ('≤ p*(∑','< p*(∑'),
    'nextDegree': ('≤ (5/6)^(j+1)','< (5/6)^(j+1)'),
    'separationFactor': ('< (7/8)^j ∧','> (7/8)^j ∧'),
    'earlyRanks': ('a+x < r*y','a+x > r*y'),
    'unseenTail': ('25/147 ≤ p','25/147 < p'),
    'forcedDepth': ('1/64 ≤ deep','1/64 < deep'),
    'leafFrontier': ('2^(q-6) ≤','2^(q-6) <'),
    'frozenLabels': ('x i = true :=','x i = false :='),
    'triggerZero': ('↔ wins R A (insert i Z)', '↔ ¬wins R A (insert i Z)'),
    'stillPinned': ('i ∈ confirmed.biUnion','i ∉ confirmed.biUnion'),
    'physicalBudget': ('moves.card ≤','moves.card <'),
    'allPaid': ('A.card*M ≤','A.card*M <'),
    'rawFees': ('8*errors + Jc ≤','8*errors + Jc <'),
    'accumulated': ('r m ≤ r 0','r m < r 0'),
    'lastRequest': ('W+w+1 ≤','W+w+2 ≤'),
    'chargeScans': ('Z+S ≤','Z+S <'),
    'spareScale': ('K + a/2 ≤','K + a/2 <'),
    'manyMoves': ('F*q + F + 4 ≤','F*q + F + 5 ≤'),
    'loneLow': ('F + F + 4 ≤','F + F + 5 ≤'),
    'loneRise': ('F + F + 4 ≤','F + F + 5 ≤'),
    'addUnit': ('t ≤ B :=','t < B :='),
    'roundObjective': ('F x ≤ F y', 'F x < F y'),
    'cheapEndpoint': ('F x ≤ F (Function.update x i 0)', 'F x < F (Function.update x i 0)'),
    'keptSupport': ('↔ v ∈ kept','↔ v ∉ kept'),
    'lostWitness': ('q ≠ p ∧ b','q = p ∧ b'),
    'firstCharge': ('i ∈ R j → u j ≤','i ∈ R j → u j <'),
    'residualMinimum': ('(W m/B) ≤ W v','(W m/B) < W v'),
    'termDeletion': ('S ≤ 4*D^4','S ≤ 3*D^4'),
    'priceDual': ('U ≤ 4*D^5','U < 4*D^5'),
    'failedCost': ('U ≤ (D +','U < (D +'),
    'finalAttempt': ('U+X ≤','U+X <'),
    'survivingRows': ('H ≤ C*R/T','H < C*R/T'),
    'fillBlock': ('↔ x none = true','↔ x none = false'),
    'restoreBlock': ('≤ bill w','< bill w'),
    'scaleSum': ('s.sum ≤ 2*Q','s.sum ≤ Q'),
    'scaleCost': ('cost).sum ≤ 2*A','cost).sum ≤ 1*A'),
    'cappedPrice': ('/c) ≤ w','/c) < w'),
    'cheapPrice': ('K ≤ c*min','K < c*min'),
    'expensivePrice': ('/c) = T','/c) = T+1'),
    'inflatedFee': ('*a ≤ 16*s','*a < 16*s'),
    'entropySum': ('+ m + 3 =','+ m + 2 ='),
    'atWitness': ('(used.map K).sum ≤', '(used.map K).sum <'),
    'atFailure': ('[i]).map K).sum ≤', '[i]).map K).sum <'),
    'payEarly': ('fee j ≤ B*D*', 'fee j < B*D*'),
    'priceSlack': ('K ≤ 16*s*w', 'K < 16*s*w'),
    'priceTotal': ('F+M+4 ≤','F+M+5 ≤'),
    'enabledHit': ('asked, i ∈ R j', 'asked, i ∉ R j'),
    'enabledRows': ('A.card ≤ D * ((worst', 'A.card < D * ((worst'),
    'earlyPaid': ('U ≤ b^2*D*','U < b^2*D*'),
    'midLeaves': ('6^J*s^2 ≤', '6^J*s^2 <'),
    'erasedCorrect': ('.v = g x :=', '.v ≠ g x :='),
    'liftHistory': ('    PairLift.Sound t', '    ¬PairLift.Sound t'),
    'paidPairs': ('L.seen.card ≤ S.card', 'L.seen.card < S.card'),
    'hitPair': ('asked, i ∈ R j', 'asked, i ∉ R j'),
    'pairedReserve': ('A.card ≤ D * ((worst', 'A.card < D * ((worst'),
    'twoScans': ('4*a+4*c-t ≤', '4*a+4*c-t <'),
    'pendingRows': ('m ≤ (D+D*', 'm < (D+D*'),
    'twoWitnesses': ('K+z+4 ≤', 'K+z+5 ≤'),
    'smallChildren': ('A.card ≤ raw.card', 'A.card < raw.card'),
    'shortPrice': ('P.card ≤ t.rank', 'P.card < t.rank'),
    'completeThreshold': ('t ≤ ∑ i ∈ A.filter', 't < ∑ i ∈ A.filter'),
    'zeroResponse': ('true) ≤ v b :=', 'true) < v b :='),
    'disjointFees': ('∑ j, v j ≤ n','∑ j, v j < n'),
    'heavyCalls': ('.card * u ≤ L :=','.card * u < L :='),
    'unmerged': (': P = Q :=', ': P ≠ Q :='),
    'directionRates': ('A+b*B ≤ A+a*B', 'A+b*B < A+a*B'),
    'pairMass': ('a*(n-a) ≤ b*', 'a*(n-a) < b*'),
    'remainderMass': ('p k ≤ 2 * ∑', 'p k < 2 * ∑'),
    'bothScores': ('1/16 < m*z', '1/15 < m*z'),
    'privateColumns': ('∃ P, MarkSearch.cells', '∀ P, MarkSearch.cells'),
    'keepMarks': (' : MarkSearch.valid Q N :=', ' : ¬ MarkSearch.valid Q N :='),
    'necessaryLow': ('V → i ∈ u :=', 'V → i ∉ u :='),
    'allOn': ('↔ x = fun _ => true', '↔ x = fun _ => false'),
    'paidPath': ('asked x t = univ', 'asked x t ≠ univ'),
    'afterRound': ('old ≤ r - new', 'old < r - new'),
    'canonicalCount': ('k+1 ≤ D/2', 'k+1 < D/2'),
    'reactToFlip': ('PrivateMarks.top f = 0', 'PrivateMarks.top f ≠ 0'),
    'productCost': ('(-1 : ℤ)^A.card','(1 : ℤ)^A.card'),
    'fullPath': ('∃ x, p x ≠ 0', '∃ x, p x = 0'),
    'rowLoss': ('S ≤ 16*D^3', 'S < 16*D^3'),
    'rowCharges': ('bill j) ≤ 2*D', 'bill j) ≤ 1*D'),
    'retireVotes': ('r-13*D^2*t', 'r-14*D^2*t'),
    'mixedFees': ('a+b+4 ≤', 'a+b+5 ≤'),
    'oneFee': ('a+b ≤ GuardFee', 'a+b < GuardFee'),
    'replayPins': ('K+4+new', 'K+3+new'),
    'expandCopies': ('count ≤ 2^d', 'count < 2^d'),
    'exchangeWeight': (' * w y =', ' * w x ='),
    'dataExceptions': ('≤ 1024*(', '≤ 1023*('),
    'dataTail': ('1/64 ≤ stop', '1/64 < stop'),
    'dataDepth': ('2^T ≤ 64*L', '2^T ≤ 63*L'),
    'keepsPrefix': ('4*w i + v', '3*w i + v'),
    'outsideDirection': ('i ∈ P ∪ N, w i', 'i ∈ P ∩ N, w i'),
    'cappedPairs': ('≤ X.card +', '< X.card +'),
    'localizedMaximum': ('< u*a^(4*d)', '< u*a^(5*d)'),
    'localizedCost': ('≤ (28*d)', '≤ (27*d)'),
    'avoidDeletions': ('≤ (1-p)^', '< (1-p)^'),
    'freshOne': ('^L < (1-1/w)', '^L > (1-1/w)'),
    'freshZero': ('^L < (1-w/', '^L > (1-w/'),
    'clippedMovement': ('a ≤ Scaling', 'a < Scaling'),
    'scaleMass': ('≤ 4 * (Fintype', '≤ 3 * (Fintype'),
    'scaleHits': (': 1 ≤ ∑ i ∈ S, a', ': 2 ≤ ∑ i ∈ S, a'),
    'scaleChance': ('u j) < 1', 'u j) < 0'),
    'forcingControl': ('i ∈ T, i ∈ C', 'i ∈ T, i ∉ C'),
    'boundedPartners': ('    Q ⊆ V :=', '    ¬ Q ⊆ V :='),
    'pairVotes': ('≤ (2*L) *', '< (2*L) *'),
    'prefixCount': ('k ≤ L *', 'k < L *'),
    'graphAgreements': ('2^(agree p).card', '3^(agree p).card'),
    'singleSignal': ('g x = 1', 'g x = 2'),
    'survivingNodes': ('H ≤ 2 * active', 'H < 2 * active'),
    'chargeOnce': ('i / W i) ≤ 1', 'i / W i) < 1'),
    'weightedFloor': ('m i)^2 ≤ err', 'm i)^2 < err'),
    'ruleControls': ('i ∈ U :=', 'i ∉ U :='),
    'ruleCorners': (': Rule.Matches f g D x :=', ': ¬ Rule.Matches f g D x :='),
    'ruleDraws': ('R.card*price ≤', 'R.card*price <'),
    'ruleCalls': ('b p ≤ (2*b)^p', 'b p < (2*b)^p'),
    'ruleLeaves': ('2^b * n ≤', '2^b * n <'),
    'pivotChanges': ('a 0 + 2 * Pivot', 'a 0 + 3 * Pivot'),
    'manyReturns': ('t ≤ 32*clean', 't ≤ 31*clean'),
    'leaveCenter': ('a m ≤ 1 ∨', 'a m < 1 ∨'),
    'pairResidues': ('x=a ∧ y=b', 'x=b ∧ y=a'),
    'distinctLinks': ('E.card ≤', 'E.card <'),
    'overlapCost': ('card ≤ epochs.card', 'card < epochs.card'),
    'accumulatedCost': ('b*d ≤ used.card', 'b*d < used.card'),
    'enoughWords': ('B ≤ 2*z', 'B < 2*z'),
    'exponentMargin': ('1063*h+20', '1064*h+20'),
    'threeSignals': ('^2))/4 :=', '^2))/5 :='),
    'powerGap': ('19*(1-v)', '20*(1-v)'),
    'smallMoment': ('≤ 13*v', '≤ 12*v'),
    'errorFloor': ('(1-rho)/2 ≤ err', '(1-rho)/2 < err'),
    'sameState': ('(p i)^2)) ≤', '(p i)^2)) <'),
    'earlyVariance': ('= v^2 + ∑', '= v^2 - ∑'),
    'stateCap': ('≤ a*(∑', '< a*(∑'),
    'edgeCut': ('all ≤ 2*z', 'all < 2*z'),
    'readerRisk': ('nu/64 < total', 'nu/32 < total'),
    'earlyIntersection': ('¬ Disjoint J W :=', 'Disjoint J W :='),
    'lowerCenter': ('↔ i ∈ X ∧', '↔ i ∈ X ∨'),
    'upperCenter': ('↔ i ∈ X ∨', '↔ i ∈ X ∧'),
    'firstLayer': ('t ≤ X.card ∧', 't < X.card ∧'),
    'secondLayer': ('t+1 ≤ X.card ∨', 't+1 < X.card ∨'),
    'oddOrder': ('E.card + 1 = 2*r', 'E.card + 2 = 2*r'),
    'parallelWitness': ('∧ ¬ Orient.Together', '∧ Orient.Together'),
    'threeSwitches': ('3 ≤ A.card ∨ 3', '4 ≤ A.card ∨ 3'),
    'missingBase': ('    Augment.Exchange (Orient.punctured', '    ¬ Augment.Exchange (Orient.punctured'),
    'rimWithLoop': ('    Augment.Exchange (Orient.rimInd', '    ¬ Augment.Exchange (Orient.rimInd'),
    'positionCount': ('N p ≤ 8^p ∧', 'N p < 8^p ∧'),
    'costAtFirstSuccess': ('h i) ≤ b *', 'h i) < b *'),
    'allSlots': ('n ≤ 9*(32', 'n < 9*(32'),
    'gridOrder': ('test a x → GridSwitch.test b y', 'test a x → ¬ GridSwitch.test b y'),
    'gridPrice': ('^ 2 ≤ J.card', '^ 2 < J.card'),
    'lossOfData': ('f+j ≤ e+k', 'f+j < e+k'),
    'omittedControls': ('t ≤ 9*k+6*e+22', 't < 9*k+6*e+22'),
    'localAllowance': ('≤ v^(9*(32+2*a))', '= v^(9*(32+2*a))'),
    'exceptionalControl': ('≤ w^(32+2*a)', '= w^(32+2*a)'),
    'logicalCharge': ('q ≤ t.cherries :=', 'q < t.cherries :='),
    'depthPayment': ('(2*d+e+1)*v :=', '(2*d+e)*v :='),
    'tripleFromFailure': (' : Augment.Triple ind :=', ' : ¬Augment.Triple ind :='),
    'keepEverySlot': ('(r-X.card) :=', '(r-X.card+1) :='),
    'basesBetween': ('.card ≤ F.card :=', '.card < F.card :='),
    'restrictedRadius': ('d ≤ 2*k+e+5 :=', 'd ≤ 2*k+e+4 :='),
    'endCharge': ('9*k+6*e+22 :=', '9*k+6*e+21 :='),
    'accumulatedFee': ('2^(a+t+192) ≤', '2^(a+t+192) ='),
    'largePayment': ('≤ w^32 :=', '= w^32 :='),
    'gainAtLeaves': ('t.left t.right ≤', 't.left t.right <'),
    'moreValue': ('after - Lookahead.mid', 'after + Lookahead.mid'),
    'localCharge': ('g-e-(y-x)', 'g+e-(y-x)'),
    'globalCharge': ('t.loss + t.ending', 't.loss - t.ending'),
    'maximumAtHorizon': ('Forecast.fixed l r v k x', 'Forecast.fixed l r v (k+1) x'),
    'avoidCost': ('8*f ≤ q :=', '9*f ≤ q :='),
    'saveRoot': ('score + t < old :=', 'score + t < old - 1 :='),
    'connected_charge': ('≤ Boundary.fee adj T A ∧', '< Boundary.fee adj T A ∧'),
    'spent_boundary': ('≤ X.card :=', '< X.card :='),
    'bounded_traces': ('≤ (2*b+j).choose b *', '< (2*b+j).choose b *'),
    'late_entry': ('(s ∩ W n).card < y :=', '(s ∩ W n).card = y :='),
    'inserted_costs': ('v n ≤ v 0', 'v n < v 0'),
    'zero_counts': ('false a * Direction.count false', 'false a + Direction.count false'),
    'serial_price': ('≤ Direction.count false u', '< Direction.count false u'),
    'crossing_count': ('≤ 2^n * DownCut', '< 2^n * DownCut'),
    'adaptive_event': ('≤ Race.value', '< Race.value'),
    'counted_directions': ('≤ t.leaves ^', '< t.leaves ^'),
    'control_cost': ('Port.Cover b L', 'Port.Cover (!b) L'),
    'two_bills': ('Direction.count true v) :=', 'Direction.count false v) :='),
    'exit_payment': ('≤ (q+1+K)*k', '< (q+1+K)*k'),
    'exact_selector': ('2*Fintype.card C+K', '1*Fintype.card C+K'),
    'project_missing': ('∀ y, f y = false', '∀ y, f y = true'),
    'revealed_bits': ('(seen t).card ≤', '(seen t).card <'),
    'spoiled_bound': ('bad.card < b :=', 'bad.card = b :='),
    'same_code': ('P t i ≠ P t j', 'P t i = P t j'),
    'matched_projection': ('∧ ¬BoardGate.gate', '∧ BoardGate.gate'),
    'error_or_depth': ('source.card ≤', 'source.card <'),
    'layers_examined': ('min R (m*U) ≤', 'min R (m*U) <'),
    'fake_pins': ('Hits.Covers D E :=', '¬Hits.Covers D E :='),
    'replacement': ('Hits.Determines (E \\ U)', 'Hits.Determines (U \\ E)'),
    'two_measures': ('u+v < a+b', 'u+v = a+b'),
    'weighted_deletion': ('≤ r * ∑ i ∈ D', '= r * ∑ i ∈ D'),
    'last_query': ('j) = false :=', 'j) = true :='),
    'whole_overflow': ('p+q < g', 'p+q = g'),
    'prepaid': ('2*c*q ≤ r :=', '2*c*q = r :='),
    'pins_again': ('4*f - t ≤', '4*f - t ='),
    'scaled_slot': ('2^(k+4*L) ≤', '2^(k+4*L) ='),
    'call_fee': ('(u.plug a b) ≤ Discount.fee', '(u.plug a b) = Discount.fee'),
    'raw_discount': ('rank ≤ Discount.fee t', 'rank = Discount.fee t'),
    'whole_mass': ('.bad f).card ≤ Fintype.card', '.bad f).card = Fintype.card'),
    'discard_misses': ('then sgn y else 0) =', 'then sgn y else 0) ≠'),
    'viable_probe': ('Reserve.cost w H ≤ 4*v', 'Reserve.cost w H = 4*v'),
    'exact_support': ('↔ H = S :=', '↔ H ≠ S :='),
    'contains_set': ('↔ H ⊆ S :=', '↔ ¬H ⊆ S :='),
    'costly_slots': ('Survey.high w D q ⊆ S', 'Survey.high w D q = S'),
    'surveyed_weight': ('v ≤ 2^((r+1)*q)', 'v = 2^((r+1)*q)'),
    'forcing_run': ('m < q+2 :=', 'm = q+2 :='),
    'charged_sections': ('2^(k+t+7*L) ≤ v^(9*L)', '2^(k+t+7*L) = v^(9*L)'),
    'charged_large': ('2^(k+t+6*L) ≤ w^L', '2^(k+t+6*L) = w^L'),
    'near_limit': ('t ≤ 2*C :=', 't = 2*C :='),
    'postpone': ('2^m * w i ≤ 2*v', '2^m * w i < 2*v'),
    'one_projection': ('    i = j :=', '    i ≠ j :='),
    'spare_units': ('2^(k+a+b+14) ≤ v^18', '2^(k+a+b+14) = v^18'),
    'large_slot': ('2^(k+a+b+12) ≤ w^2', '2^(k+a+b+12) < w^2'),
    'raw_to_slots': ('q ≤ max 1 t.cherries', 'q < max 1 t.cherries'),
    'ranked_slots': ('.card ≤ (Ranked.capacity', '.card < (Ranked.capacity'),
    'fit_paths': ('.powerset ⊆ keep', '.powerset = keep'),
    'known_positions': (': i ∈ M :=', ': i ∉ M :='),
    'reserve_path': ('c ≤ l :=', 'c < l :='),
    'merge_reserves': ('≤ Reserve.w A B :=', '< Reserve.w A B :='),
    'profile_cost': ('≤ Reserve.bill w q s :=', '< Reserve.bill w q s :='),
    'control_depth': ('Strategy t 5 Six.full', 'Strategy t 4 Six.full'),
    'low_faces': ('[11,11,11,10,9,9]', '[11,11,11,11,9,9]'),
    'promised': ('(A ∩ T) y z', '(A ∪ T) y z'),
    'clique_use': (': edge i (block v) :=', ': edge (block v) i :='),
    'stopped_cost': ('v ≤ Reset.charge p f', 'v < Reset.charge p f'),
    'common_words': ('    f = g :=', '    f ≠ g :='),
    'private_transversal': (': H ⊆ B :=', ': B ⊆ H :='),
    'same_zeros': ('t.address x = t.address y', 't.address x ≠ t.address y'),
    'unseen': ('event.card ≤ ∏', 'event.card < ∏'),
    'collisions': ('^2 ≤ W.card', '^2 < W.card'),
    'list_split': ('∃ b, Packing.Heavy', '∀ b, Packing.Heavy'),
    'nested_groups': ('→ i = j :=', '→ i ≠ j :='),
    'product_bill': ('≤ 2*t.cherries', '≤ t.cherries'),
    'charge_count': ('t ≤ (r+1)*k', 't ≤ r*k'),
    'universal': ('→ i ∈ U', '→ i ∉ U'),
    'contract_or_extend': ('s x v ≠ s y v', 's x v = s y v'),
    'prime_count': ('T.card ≤ t.leaves', 'T.card < t.leaves'),
    'failed_lifts': ('T.card + B.card ≤', 'T.card + B.card <'),
    'lifted_support': ('p i = f x', 'p i ≠ f x'),
    'terminal_search': ('u.rank ≤ k', 'u.rank < k'),
    'covering': ('m i ≤ M*s^2', 'm i ≤ M*s'),
    'mark': ('≤ 2 * E.card', '≤ E.card'),
    'projection': ('a.weighted w ≤ t.rank', 'a.weighted w < t.rank'),
    'valve_bound': ('a.reward v + 1 ≤', 'a.reward v + 2 ≤'),
    'assembler': ('t.rank ≤ 7*r', 't.rank ≤ 6*r'),
    'truncation': ('4^d *', '5^d *'),
    'final_loop': ('build s [] = f', 'build 0 [] = f'),
    'result': ('2^e *', '2^(e+1) *'),
    'address': ('1003*q ≤ a', '1004*q ≤ a'),
    'count_cost': ('2240 * q * n', '2241 * q * n'),
    'mass': ('≤ t.leaves *', '< t.leaves *'),
    'reset': ('+ 2 * Reset.penalty', '+ 1 * Reset.penalty'),
    'moment': ('≤ Moments.kernel', '< Moments.kernel'),
    'product_support': ('.card ≤', '.card <'),
    'translate': ('(V \\ S)', '(S \\ V)'),
    'transfer_budget': ('u (14*t)', 'u (13*t)'),
    'walsh_certificate': ('1 = 500', '1 = 501'),
    'face_pool': ('pool.card * a ≤', 'pool.card * a <'),
    'face_width': ('2^S.card *', '3^S.card *'),
    'edge_minimum': ('Reset.allTrue p', '¬Reset.allTrue p'),
    'edge_gap': ('+ 2 * Reset.penalty', '+ Reset.penalty'),
    'catalogue': ('B.card ≤', 'B.card <'),
    'ignored_probe': ('≤ 2 * ∑', '≤ 1 * ∑'),
    'adaptation': ('≤ 2^d * total', '≤ 1^d * total'),
}


def run(*args, data=None, good=True):
    p = subprocess.run([*FLAGS, *args], input=data, cwd=BASE, text=True,
                       stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if (p.returncode == 0) != good or re.search(r'panic|segmentation fault|stack overflow', p.stdout, re.I):
        raise RuntimeError(f'bad exit or diagnostics in {args}\n{p.stdout}')
    return p.stdout


def controls():
    src = (BASE / 'Acceptance.lean').read_text()
    lines = src.splitlines()
    starts = {m[1]: i for i, line in enumerate(lines, 1)
              if (m := re.match(r'^theorem (\w+)', line))}
    if set(starts) != set(CHANGES):
        raise RuntimeError('every consumer must have one control')
    sections = list(starts.values()) + [len(lines)+1]
    # The consumers never reference each other. Test each edit in its own
    # theorem, in one Lean session, and require one type error in each.
    for k, name in enumerate(starts):
        a, b = sections[k]-1, sections[k+1]-1
        chunk = '\n'.join(lines[a:b])
        before, after = CHANGES[name]
        if chunk.count(before) != 1:
            raise RuntimeError(f'mutation drift in {name}')
        lines[a:b] = chunk.replace(before, after).split('\n')
    result = run('--stdin', data='\n'.join(lines)+'\n', good=False)
    errors = [(int(i), msg) for i, msg in re.findall(r':(\d+):\d+: error: ([^\n]*)', result)]
    if len(errors) != len(starts):
        raise RuntimeError(result)
    for k, name in enumerate(starts):
        local = [msg for i, msg in errors if sections[k] <= i < sections[k+1]]
        if len(local) != 1 or 'type mismatch' not in local[0].lower():
            raise RuntimeError(f'wrong rejection in {name}\n{result}')
        print('Rejected altered consumer', name, flush=True)


def replay():
    source = (BASE / 'Replay.lean').read_text()
    names = re.findall(r'`(CubeTree\.\w+(?:\.\w+)*)', source)
    if not names or len(names) != len(set(names)):
        raise RuntimeError('empty or duplicate theorem list')
    log = run('--run', 'Replay.lean')
    if re.findall(r'^Replayed (CubeTree\..+)$', log, re.M) != names:
        raise RuntimeError('missing result from kernel replay')
    print(log, end='', flush=True)
    token = ', `Quot.sound]'
    if source.count(token) != 1:
        raise RuntimeError('axiom allowlist changed')
    with NamedTemporaryFile('w', dir=BASE / '.lake', suffix='.lean', encoding='utf-8') as tmp:
        tmp.write(source.replace(token, ']'))
        tmp.flush()
        negative = run('--run', tmp.name, good=False)
    if 'Unapproved transitive axiom Quot.sound' not in negative:
        raise RuntimeError(negative)
    print('Rejected altered axiom allowlist')


if __name__ == '__main__':
    print(run('Acceptance.lean'), end='', flush=True)
    controls()
    replay()
