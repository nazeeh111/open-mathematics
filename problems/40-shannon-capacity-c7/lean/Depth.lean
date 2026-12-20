import Ledger

/-!
Pass from the depth-by-depth copy counts and admissible batches
to the endpoint estimates. Counts in a Level are totals at one
depth, after multiplication by the number of nodes at that depth.
The list is ordered from the first nonroot level to the last
internal level. The leaves are counted separately.
-/
namespace C7.Depth
open Ledger
set_option maxHeartbeats 5000000
set_option maxRecDepth 12000
set_option exponentiation.threshold 30000

structure Level where
  copies : Nat
  first : Nat
  reserve : Nat

def head (S : Nat) : List Level → Nat
  | [] => S
  | a::_ => a.copies

def fits (S : Nat) : List Level → Prop
  | [] => True
  | a::l =>
    a.copies ≤ S+a.first+a.reserve ∧
    10^40*a.first ≤ S ∧
    10^40*a.reserve ≤ (4096*63)*head S l ∧ fits S l

def sum (v : Level → Nat) (l : List Level) := (l.map v).sum

theorem levels {S : Nat} {l : List Level} (h : fits S l) :
    head S l ≤ 2*S ∧
    sum Level.copies l ≤ l.length*(2*S) ∧
    10^40*sum Level.first l ≤ l.length*S ∧
    10^40*sum Level.reserve l ≤ l.length*((8192*63)*S) := by
  induction l with
  | nil => simp [head,sum]; omega
  | cons a l ih =>
    obtain ⟨c,e,r,later⟩ := h
    obtain ⟨previous,bodies,ends,spare⟩ := ih later
    simp only [head,sum,List.map_cons,List.sum_cons,List.length_cons]
    rw [Nat.succ_mul l.length, Nat.succ_mul l.length, Nat.succ_mul l.length]
    unfold sum at bodies ends spare
    omega

theorem endpoint {S top d : Nat} {l : List Level} (h : fits S l)
    (height : l.length = 10^24-1) (root : 10^80*(top-2*S) ≤ 4096*63*head S l)
    (spec : 5*d ≤ 2100*(top+sum Level.copies l+S)) :
    5*d ≤ 10^28*S ∧ sum Level.first l ≤ S ∧ 2*sum Level.reserve l ≤ S := by
  have ⟨q,c,e,k⟩ := levels h
  rw [height] at c e k
  refine ⟨by omega, ?_⟩
  apply Wide.limits
  · omega
  · omega

theorem count_bounds {Z N : Nat} {l : List BatchData}
    (h : ∀ a ∈ l, N ≤ size Z a ∧ power a ≤ 10^30) :
    N*l.length ≤ count (inside Z) l + count (boundary Z) l ∧
    count power l ≤ 10^30*l.length := by
  induction l with
  | nil => simp [count]
  | cons a l ih =>
    obtain ⟨first,second⟩ := h a (List.mem_cons_self ..)
    obtain ⟨prev,price⟩ := ih (fun b hb => h _ (List.mem_cons_of_mem a hb))
    have add : inside Z a + boundary Z a = size Z a := by
      unfold inside boundary
      split <;> simp
    simp only [count,List.length_cons,List.map_cons,List.sum_cons,Nat.mul_succ]
    unfold count at prev price
    omega

theorem polynomial {S T Z r : Nat} {l : List BatchData} (pos : 0 < Z) (bits : Z ≤ 2^30000)
    (height : r ≤ 10^24) (tree : T = (10^80)^r) (main : S = 10^500 * Z * T)
    (enough : ∀ a ∈ l, 10^500*Z ≤ size Z a ∧ power a ≤ 10^30)
    (interior : count (inside Z) l = (10^24-1)*S)
    (leaves : count (boundary Z) l ≤ S) :
    0 < S ∧ (S+1)^(count power l) ≤ 2^S := by
  obtain ⟨number,price⟩ := count_bounds enough
  have len : l.length ≤ 10^24*T := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos (by decide : 0 < 10^500) pos)
    calc
      _ ≤ _ := number
      _ ≤ 10^24*S := by clear tree bits main; omega
      _ = _ := by rw [main]; ac_rfl
  apply Budget.scale pos bits (by decide) height tree main
  calc
    _ ≤ _ := price
    _ ≤ 10^30*(10^24*T) := Nat.mul_le_mul_left _ len
    _ ≤ _ := by rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ (by decide)

open Seven Seven.Template C7.Across
variable {Ω A N C R L I O : Type}

/-- The raw count and the routing hypotheses now suffice.
The bounds on copy counts are consumed one level at a time. -/
theorem from_levels {d S T r top c m : Nat}
    {Z J : Nat} {t : List Batch.Row} {ps : List Batch.Bucket} {l : List BatchData}
    (table : Checked Z Marked.base J t ps) (positive : 0 < J)
    (prices_ok : fundedPrices ps = true) (valid : ∀ a ∈ l, admissible S Z t a)
    (interior : count (inside Z) l = (10^24-1)*S) (leaves : count (boundary Z) l ≤ S)
    (bits : Z ≤ 2^30000) (zpos : 0 < Z)
    (height : r = 10^24) (nodes : T = (10^80)^r) (main : S = 10^500*Z*T)
    (enough : ∀ a ∈ l, 10^500*Z ≤ Ledger.size Z a ∧ power a ≤ 10^30)
    (ls : List Level) (schedule : fits S ls) (deep : ls.length = 10^24-1)
    (root : 10^80*(top-2*S) ≤ 4096*63*head S ls)
    (extent : 5*d ≤ 2100*(top+sum Level.copies ls+S))
    (plans : List Ω) (w : Ω → Nat)
    (tree : Ω → Delay.Tree A N C R L I O)
    (members : Ω → List A) (encode : Ω → A → Seven.Template.Row)
    (unique : ∀ i ∈ plans, (members i).Nodup)
    (size : ∀ i ∈ plans, ∀ x ∈ members i, (encode i x).length = d)
    (scheduled : ∀ i ∈ plans, (tree i).Schedule)
    (localRules : ∀ i ∈ plans, (tree i).Local (fun x y => apart (encode i x) (encode i y)))
    (fixed : ∀ i ∈ plans, ∀ x y,
        (tree i).input x (tree i).root = (tree i).input y (tree i).root)
    (complete : ∀ i ∈ plans, ∀ x y,
        (tree i).output x (tree i).root = (tree i).output y (tree i).root → x = y)
    (period : 10^40 ≤ m)
    (rate : Marked.base ≤ c) (small : c ≤ 4*Marked.base)
    (total : 0 < (plans.map w).sum)
    (raw : product (numerator Marked.base ps) l * ((c^5)^d * (plans.map w).sum) ≤
      extras S (sum Level.first ls) (sum Level.reserve ls) * product (denominator Z J ps) l *
        weighted plans w (fun i => score (c^5) (Marked.base^5) ((members i).map (encode i)))) :
    Code (Marked.smallest c (5*(m*d))) (5*(m*d)) := by
  obtain ⟨pos,poly⟩ := polynomial zpos bits (Nat.le_of_eq height) nodes main enough interior leaves
  obtain ⟨length,e,k⟩ := endpoint schedule deep root extent
  exact from_batches table positive prices_ok valid interior leaves (Nat.le_refl _)
    plans w tree members encode unique size scheduled localRules fixed complete pos period length
    rate small poly e k total raw

#print axioms C7.Depth.from_levels

#print axioms C7.Depth.levels
#print axioms C7.Depth.endpoint
#print axioms C7.Depth.polynomial
end C7.Depth
