import ExposureTree

/-!
Decompose the raw product into the factors for which probabilities
or numbers of choices are needed. A single chronological trace can
interleave choices for many different batches. Group its factors by
the quantity they pay for after summing the tree.
-/
namespace C7.PathCount
open Seven.Template C7.ExposureTree C7.Ledger C7.Batch
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

def matchingCost (b : List Bucket) := (b.map Bucket.ways).prod

theorem split_fees (b : List Bucket) : fees b = matchingCost b * prices b := by
  induction b with
  | nil => simp [fees,matchingCost,prices]
  | cons a b ih =>
    change (a.ways * a.prices) * fees b =
      (a.ways * matchingCost b) * (a.prices * prices b)
    rw [ih]; ac_rfl

def payRows (Z D J : Nat) (ps : List Bucket) (a : BatchData) : Factor :=
  ⟨D^(places (bins a ps)) * ways (data a), J^(size Z a) * prices (bins a ps)⟩

def payTags (ps : List Bucket) (a : BatchData) : Factor :=
  if a.last then ⟨1,1⟩
  else ⟨Pool.multi (amounts (data a)),matchingCost (bins a ps)⟩

def book (Z D J : Nat) (ps : List Bucket) (l : List BatchData) :=
  l.flatMap (fun a => [payRows Z D J ps a,payTags ps a])

def costs (S E K : Nat) : List Factor :=
  [⟨1,64^E⟩,⟨1,(16*10^40)^K⟩,⟨1,4^(2100*(2*E+K+4*S))⟩]

theorem receipt (Z D J : Nat) (ps : List Bucket) (a : BatchData) :
    (payRows Z D J ps a).up * (payTags ps a).up = numerator D ps a ∧
    (payRows Z D J ps a).down * (payTags ps a).down = denominator Z J ps a := by
  cases h : a.last <;> constructor <;>
    simp [payRows,payTags,numerator,denominator,h,split_fees] <;> ac_rfl

theorem booking (Z D J : Nat) (ps : List Bucket) (l : List BatchData) :
    top (book Z D J ps l) = product (numerator D ps) l ∧
    bottom (book Z D J ps l) = product (denominator Z J ps) l := by
  induction l with
  | nil => exact ⟨rfl,rfl⟩
  | cons a l ih =>
    have ⟨u,d⟩ := receipt Z D J ps a
    change (payRows Z D J ps a).up * ((payTags ps a).up * top (book Z D J ps l)) =
        numerator D ps a * product (numerator D ps) l ∧
      (payRows Z D J ps a).down * ((payTags ps a).down * bottom (book Z D J ps l)) =
        denominator Z J ps a * product (denominator Z J ps) l
    rw [ih.1,ih.2,← Nat.mul_assoc,← Nat.mul_assoc (payRows Z D J ps a).down,u,d]
    exact ⟨rfl,rfl⟩

theorem invoice (Z D J S E K : Nat) (ps : List Bucket) (l : List BatchData) :
    top (costs S E K ++ book Z D J ps l) = product (numerator D ps) l ∧
    bottom (costs S E K ++ book Z D J ps l) = extras S E K * product (denominator Z J ps) l := by
  change 1*(1*(1*top (book Z D J ps l))) = _ ∧
    64^E*((16*10^40)^K*(4^(2100*(2*E+K+4*S))*bottom (book Z D J ps l))) = _
  have ⟨x,y⟩ := booking Z D J ps l
  rw [x,y,Nat.one_mul,Nat.one_mul,Nat.one_mul]
  exact ⟨rfl,by unfold extras; ac_rfl⟩

theorem perm {l r : List Factor} (h : l.Perm r) :
    top l = top r ∧ bottom l = bottom r := by
  induction h with
  | nil => exact ⟨rfl,rfl⟩
  | cons a _ ih =>
    exact ⟨congrArg (a.up * ·) ih.1,congrArg (a.down * ·) ih.2⟩
  | swap a b l =>
    exact ⟨Nat.mul_left_comm _ _ _,Nat.mul_left_comm _ _ _⟩
  | trans _ _ ih jk => exact ⟨ih.1.trans jk.1,ih.2.trans jk.2⟩

def covers (f : Factor) (p : List Factor) :=
  f.up * bottom p ≤ f.down * top p

inductive Covered : List Factor → List (List Factor) → Prop where
  | nil : Covered [] []
  | cons {f : Factor} {p : List Factor} {l : List Factor} {r : List (List Factor)}
      (first : covers f p) (rest : Covered l r) : Covered (f::l) (p::r)

theorem across {bill : List Factor} {blocks : List (List Factor)}
    (h : Covered bill blocks) :
    top bill * bottom blocks.flatten ≤ bottom bill * top blocks.flatten := by
  induction h with
  | nil => exact Nat.le_refl _
  | @cons f p l r first _ ih =>
    have a : top (p++r.flatten) = top p * top r.flatten := by
      simp [top,List.prod_append]
    have b : bottom (p++r.flatten) = bottom p * bottom r.flatten := by
      simp [bottom,List.prod_append]
    change (f.up * top l) * bottom (p++r.flatten) ≤
      (f.down * bottom l) * top (p++r.flatten)
    rw [a,b]
    unfold covers at first
    calc
      _ = (f.up * bottom p) * (top l * bottom r.flatten) := by ac_rfl
      _ ≤ (f.down * top p) * (bottom l * top r.flatten) := Nat.mul_le_mul first ih
      _ = _ := by ac_rfl

variable {Ω A : Type}

def accounted (c D : Nat) (bill : List Factor) (d : Nat) (plans : List Ω) (w : Ω → Nat)
    (members : Ω → List A) (encode : Ω → A → Seven.Template.Row) : Prop :=
  ∃ (k : Nat) (stages : List Factor) (blocks : List (List Factor)) (root : Packet (Ω × A)),
    Tree (reward (c^5) (D^5) w encode) k stages root ∧
    0 < k ∧ k * ((c^5)^d * (plans.map w).sum) ≤ root.tickets ∧
    root.outcomes.Nodup ∧ (∀ x ∈ root.outcomes, x ∈ events plans members) ∧
    stages.Perm blocks.flatten ∧ 0 < bottom stages ∧ Covered bill blocks

theorem raw {c D Z J S E K d : Nat} {ps : List Bucket} {l : List BatchData}
    {plans : List Ω} {w : Ω → Nat} {members : Ω → List A}
    {encode : Ω → A → Seven.Template.Row}
    (ok : accounted c D (costs S E K ++ book Z D J ps l) d plans w members encode) :
    product (numerator D ps) l * ((c^5)^d * (plans.map w).sum) ≤
      extras S E K * product (denominator Z J ps) l *
        Across.weighted plans w (fun i => score (c^5) (D^5) ((members i).map (encode i))) := by
  obtain ⟨k,stages,blocks,root,tree,pos,start,nd,inside,order,nonzero,unit⟩ := ok
  have h := collect tree pos start nd inside
  rw [schedules] at h
  have p := across unit
  have ⟨a,b⟩ := perm order
  have ⟨i,j⟩ := invoice Z D J S E K ps l
  rw [← a,← b,i,j] at p
  let t := (c^5)^d * (plans.map w).sum
  let v := Across.weighted plans w (fun i => score (c^5) (D^5) ((members i).map (encode i)))
  let y := extras S E K * product (denominator Z J ps) l
  apply Nat.le_of_mul_le_mul_left _ nonzero
  calc
    _ = (product (numerator D ps) l * bottom stages) * t := by unfold t; ac_rfl
    _ ≤ (y * top stages) * t := Nat.mul_le_mul_right _ p
    _ = y * (top stages * t) := Nat.mul_assoc _ _ _
    _ ≤ y * (bottom stages * v) := Nat.mul_le_mul_left _ h
    _ = _ := by unfold y v; ac_rfl

#print axioms C7.PathCount.receipt
#print axioms C7.PathCount.invoice
#print axioms C7.PathCount.across
#print axioms C7.PathCount.raw
end C7.PathCount
