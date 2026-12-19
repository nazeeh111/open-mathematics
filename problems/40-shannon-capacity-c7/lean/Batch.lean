import Mean
import Multinomial

/-!
The interior-batch estimate in integer arithmetic. A row is a supply
signature with the positive numerators of its expanded alternatives.
A scaled multiplier includes the common number of copies of the table.
The hypotheses are a permutation of the supplied types into pools, and
one gain inequality per signature. No graph, logarithms or floating-point
computations are used.
-/
namespace C7.Batch
open C7.Pool
set_option maxHeartbeats 3800000

variable {α : Type}

def copies : Nat → List α → List α
  | 0, _ => []
  | n+1, l => l ++ copies n l

theorem copies_prod (f : α → Nat) (n : Nat) (l : List α) :
    ((copies n l).map f).prod = (l.map f).prod ^ n := by
  induction n with
  | zero => simp [copies]
  | succ k ih =>
    rw [copies,List.map_append,List.prod_append,ih,Nat.pow_succ,Nat.mul_comm]

theorem self_pos (x : Nat) : 0 < x^x := by
  cases x with
  | zero => decide
  | succ y => exact Nat.pow_pos (Nat.succ_pos _)

theorem own_pos (l : List Nat) : 0 < own l := by
  induction l with
  | nil => exact Nat.zero_lt_one
  | cons x l ih =>
    change 0 < x^x * own l
    exact Nat.mul_pos (self_pos x) ih

def units (c : Nat) (l : List Nat) := l.map (fun n => c*n)

def charge (c : Nat) (l : List Nat) :=
  (l.map fun n => n^(c*n)).prod

theorem scaled (c : Nat) (l : List Nat) :
    (units c l).sum = c*l.sum ∧ own (units c l) = c^(c*l.sum) * charge c l := by
  induction l with
  | nil => simp [units,own,charge]
  | cons n l ih =>
    change c*n+(units c l).sum = _ ∧
      (c*n)^(c*n)*own (units c l) = _ * (n^(c*n) * charge c l)
    rw [List.sum_cons, Nat.mul_add, ih.1, ih.2, Nat.pow_add, Nat.mul_pow]
    exact ⟨rfl,by ac_rfl⟩

/-- A multinomial with counts exactly proportional to the weights. -/
theorem weighted {c W : Nat} (l : List Nat) (hc : 0 < c) (fit : c*l.sum ≤ W) :
    l.sum^(c*l.sum) ≤ (W+1)^l.length * (multi (units c l) * charge c l) := by
  have h := (multinomial (units c l)).2
  rw [(scaled c l).1,(scaled c l).2,Nat.mul_pow] at h
  have len : (units c l).length = l.length := by simp [units]
  rw [len] at h
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos hc (n:=c*l.sum))
  calc
    _ ≤ _ := h
    _ ≤ (W+1)^l.length * (multi (units c l) * (c^(c*l.sum) * charge c l)) :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.succ_le_succ fit) _)
    _ = _ := by ac_rfl

/-- Price numerator, role frequency and entire pool frequency.
    The two frequencies are measured in numbers of occurrences. -/
structure Tag where
  price : Nat
  role : Nat
  pool : Nat
  deriving DecidableEq

def fee (t : Tag) := t.price * t.pool
def credit (D : Nat) (t : Tag) := D * t.role

structure Bucket where
  a : Nat
  b : Nat
  x : Nat
  y : Nat

namespace Bucket
def members (p : Bucket) : List Tag :=
  copies p.a [⟨p.x,p.a,p.a+p.b⟩] ++ copies p.b [⟨p.y,p.b,p.a+p.b⟩]

def prices (p : Bucket) := p.x^p.a * p.y^p.b
def ways (p : Bucket) := bin p.a p.b
def roles (p : Bucket) := p.a^p.a * p.b^p.b

theorem spent (p : Bucket) : p.ways * p.prices * p.roles ≤ (p.members.map fee).prod := by
  rw [members,List.map_append,List.prod_append,copies_prod,copies_prod]
  simp only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,Nat.mul_one,
    fee,Nat.mul_pow]
  have h : bin p.a p.b * (p.a^p.a * p.b^p.b) ≤ (p.a+p.b)^(p.a+p.b) :=
    (binomial p.a p.b).1
  unfold ways prices roles
  calc
    _ = bin p.a p.b * (p.a^p.a * p.b^p.b) * (p.x^p.a*p.y^p.b) := by ac_rfl
    _ ≤ _ := Nat.mul_le_mul_right _ h
    _ = _ := by rw [Nat.pow_add]; ac_rfl

theorem paid (p : Bucket) (D : Nat) :
    (p.members.map (credit D)).prod = D^(p.a+p.b) * p.roles := by
  rw [members,List.map_append,List.prod_append,copies_prod,copies_prod]
  simp only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,Nat.mul_one,
    credit,Nat.mul_pow,roles,Nat.pow_add]
  ac_rfl
end Bucket

def fees (ps : List Bucket) := (ps.map fun p => p.ways * p.prices).prod
def roles (ps : List Bucket) := (ps.map Bucket.roles).prod
def places (ps : List Bucket) := (ps.map fun p => p.a+p.b).sum
def inventory (ps : List Bucket) := (ps.map Bucket.members).flatten

theorem accounting (ps : List Bucket) (D : Nat) :
    0 < roles ps ∧ fees ps * roles ps ≤ ((inventory ps).map fee).prod ∧
    ((inventory ps).map (credit D)).prod = D^(places ps) * roles ps := by
  induction ps with
  | nil => simp [inventory,fees,roles,places]
  | cons p ps ih =>
    have hx : roles (p::ps) = p.roles * roles ps := rfl
    have hf : fees (p::ps) = p.ways * p.prices * fees ps := rfl
    have hi : inventory (p::ps) = p.members ++ inventory ps := rfl
    have hp : places (p::ps) = p.a+p.b+places ps := rfl
    rw [hx,hf,hi,hp,List.map_append,List.map_append,List.prod_append,List.prod_append]
    refine ⟨Nat.mul_pos (Nat.mul_pos (self_pos _) (self_pos _)) ih.1,?_,?_⟩
    · calc
        _ = (p.ways * p.prices * p.roles) * (fees ps * roles ps) := by ac_rfl
        _ ≤ _ := Nat.mul_le_mul p.spent ih.2.1
    · rw [p.paid,ih.2.2,Nat.pow_add D (p.a+p.b) (places ps)]
      ac_rfl

structure Row where
  tags : List Tag
  coeff : Nat
  terms : List Nat

namespace Row
def freq (s : Row) := s.coeff * s.terms.sum
def load (s : Row) := copies s.freq s.tags
def mass (s : Row) := s.terms.sum^s.freq
def ways (s : Row) := multi (units s.coeff s.terms) * charge s.coeff s.terms
def gain (W D R g f : Nat) (s : Row) :=
  g * R * s.freq * (s.tags.map fee).prod ≤
    f * W * s.terms.sum * (s.tags.map (credit D)).prod

/-- The score test after cancellation of the row sum, with the
    frequency factor k scaled from one table to the entire batch. -/
theorem from_score {s : Row} {Z D R g f k : Nat}
    (h : g * R * s.coeff * (s.tags.map fee).prod ≤
            f * Z * (s.tags.map (credit D)).prod) :
    gain (k*Z) D R g f {s with coeff := k*s.coeff} := by
  unfold gain freq
  dsimp only
  calc
    _ = (g * R * s.coeff * (s.tags.map fee).prod) * (k*s.terms.sum) := by ac_rfl
    _ ≤ _ := Nat.mul_le_mul_right _ h
    _ = _ := by ac_rfl

theorem lifted {s : Row} {W D R g f : Nat} (h : gain W D R g f s) :
    (g*R)^s.freq * s.freq^s.freq * (s.load.map fee).prod ≤
      (f*W)^s.freq * s.mass * (s.load.map (credit D)).prod := by
  have z := Nat.pow_le_pow_left h s.freq
  rw [load,copies_prod,copies_prod,mass]
  unfold gain at z
  rw [Nat.mul_pow, Nat.mul_pow (g*R),Nat.mul_pow (f*W*s.terms.sum),Nat.mul_pow (f*W)] at z
  exact z
end Row

def amounts (s : List Row) := s.map Row.freq
def supply (s : List Row) := (s.map Row.load).flatten
def mass (s : List Row) := (s.map Row.mass).prod
def ways (s : List Row) := (s.map Row.ways).prod
def classes (s : List Row) := (s.map (fun r => r.terms.length)).sum

theorem combine {s : List Row} {W D R g f : Nat}
    (h : ∀ r ∈ s, Row.gain W D R g f r) :
    (g*R)^(amounts s).sum * own (amounts s) * ((supply s).map fee).prod ≤
    (f*W)^(amounts s).sum * mass s * ((supply s).map (credit D)).prod := by
  induction s with
  | nil => simp [amounts,own,mass,supply]
  | cons r rs ih =>
    have t := Row.lifted (h _ (List.mem_cons_self ..))
    have u := ih (fun x hx => h _ (List.mem_cons_of_mem r hx))
    have hx : amounts (r::rs) = r.freq :: amounts rs := rfl
    have hm : mass (r::rs) = r.mass * mass rs := rfl
    have hy : supply (r::rs) = r.load ++ supply rs := rfl
    have ho : own (amounts (r::rs)) = r.freq^r.freq * own (amounts rs) := rfl
    rw [ho,hx,hm,hy,List.sum_cons,List.map_append,List.map_append,
      List.prod_append,List.prod_append,Nat.pow_add,Nat.pow_add]
    calc
      _ = ((g*R)^r.freq * r.freq^r.freq * (r.load.map fee).prod) *
          ((g*R)^(amounts rs).sum * own (amounts rs) * ((supply rs).map fee).prod) := by
            ac_rfl
      _ ≤ _ := Nat.mul_le_mul t u
      _ = _ := by ac_rfl

theorem refined {s : List Row} {W : Nat}
    (valid : ∀ r ∈ s, 0 < r.coeff) (limit : (amounts s).sum ≤ W) :
    mass s ≤ (W+1)^(classes s) * ways s := by
  induction s with
  | nil => simp [mass,classes,ways]
  | cons r rs ih =>
    have hx : (amounts (r::rs)).sum = r.freq + (amounts rs).sum := rfl
    rw [hx] at limit
    have h : r.mass ≤ (W+1)^r.terms.length * r.ways :=
      weighted r.terms (valid r (List.mem_cons_self ..)) (Nat.le_trans (Nat.le_add_right ..) limit)
    have t := ih (fun x hx => valid x (List.mem_cons_of_mem _ hx)) (by omega)
    change r.mass * mass rs ≤ (W+1)^(r.terms.length + classes rs) * (r.ways * ways rs)
    rw [Nat.pow_add]
    exact Nat.le_trans (Nat.mul_le_mul h t) (Nat.le_of_eq (by ac_rfl))

/-- Accounting for repeated supply marks. A matching of the individual
    positions, in any order, suffices to cancel the role powers. -/
theorem grouped {s : List Row} {ps : List Bucket} {W D R g f : Nat}
    (size : (amounts s).sum = W) (matched : (supply s).Perm (inventory ps))
    (gain : ∀ r ∈ s, Row.gain W D R g f r) :
    (g*R)^W * own (amounts s) * fees ps ≤ f^W * W^W * mass s * D^(places ps) := by
  have t := combine gain
  have left := Mean.perm_prod (matched.map fee)
  have right := Mean.perm_prod (matched.map (credit D))
  obtain ⟨pos,lo,hi⟩ := accounting ps D
  rw [size,left,right,hi,Nat.mul_pow f W] at t
  apply Nat.le_of_mul_le_mul_left (c:=roles ps) _ pos
  calc
    _ = (g*R)^W * own (amounts s) * (fees ps * roles ps) := by ac_rfl
    _ ≤ _ := Nat.mul_le_mul_left _ lo
    _ ≤ _ := t
    _ = _ := by ac_rfl

/-- The gain bound for a complete interior batch, after clearing
    denominators. The multinomial in the numerator counts signatures.
    The role binomials in the denominator are contained in fees.
    Spare places and the two end batches are charged separately. -/
theorem interior {s : List Row} {ps : List Bucket} {W D R g f : Nat}
    (size : (amounts s).sum = W) (matched : (supply s).Perm (inventory ps))
    (valid : ∀ r ∈ s, 0 < r.coeff)
    (gain : ∀ r ∈ s, Row.gain W D R g f r) :
    (g*R)^W * fees ps ≤
      (W+1)^(s.length + classes s) * f^W * D^(places ps) *
        multi (amounts s) * ways s := by
  have t := grouped size matched gain
  have hi := (multinomial (amounts s)).2
  have len : (amounts s).length = s.length := by simp [amounts]
  rw [size,len] at hi
  have lo := refined valid (Nat.le_of_eq size)
  apply Nat.le_of_mul_le_mul_left (c:=own (amounts s)) _ (own_pos _)
  calc
    _ = (g*R)^W * own (amounts s) * fees ps := by ac_rfl
    _ ≤ _ := t
    _ ≤ f^W * ((W+1)^s.length * (multi (amounts s) * own (amounts s))) *
        ((W+1)^(classes s) * ways s) * D^(places ps) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul_left _ hi) lo)
    _ = _ := by rw [Nat.pow_add (W+1)]; ac_rfl

def scale (k : Nat) (t : Tag) := Tag.mk t.price (k*t.role) (k*t.pool)

def repeatRow (k : Nat) (r : Row) := Row.mk (r.tags.map (scale k)) (k*r.coeff) r.terms

theorem scale_prod {p : Tag → Nat} {k : Nat}
    (rule : ∀ t, p (scale k t) = k * p t) (l : List Tag) :
    ((l.map (scale k)).map p).prod = k^l.length * (l.map p).prod := by
  induction l with
  | nil => simp
  | cons t l ih =>
    simp only [List.map_cons,List.prod_cons,rule,ih,List.length_cons,Nat.pow_succ]
    ac_rfl

theorem scaled_score {s : Row} {Z D R g f k : Nat}
    (h : g * R * s.coeff * (s.tags.map fee).prod ≤
         f * Z * (s.tags.map (credit D)).prod) :
    Row.gain (k*Z) D R g f (repeatRow k s) := by
  have lo := scale_prod (p:=fee) (k:=k) (by intro t; unfold fee scale; dsimp; ac_rfl) s.tags
  have hi := scale_prod (p:=credit D) (k:=k) (by intro t; unfold credit scale; dsimp; ac_rfl) s.tags
  have bound := Row.from_score (s:=s) (k:=k) h
  unfold Row.gain at bound ⊢
  dsimp only [repeatRow] at bound ⊢
  rw [lo,hi]
  calc
    _ = (g * R * (Row.mk s.tags (k*s.coeff) s.terms).freq *
             (s.tags.map fee).prod) * k^s.tags.length := by
      unfold Row.freq
      dsimp
      ac_rfl
    _ ≤ _ := Nat.mul_le_mul_right _ bound
    _ = _ := by ac_rfl


def repeatBucket (k : Nat) (p : Bucket) : Bucket := ⟨k*p.a,k*p.b,p.x,p.y⟩

/-- Sum the multiplicities per signature, and per role in each pool.
The functions f can distinguish all types with different numerical data. -/
def issued (f : Tag → Bool) (s : List Row) :=
  (s.map (fun r => r.freq * r.tags.countP f)).sum

def received (f : Tag → Bool) (ps : List Bucket) :=
  (ps.map (fun p =>
    p.a * [Tag.mk p.x p.a (p.a+p.b)].countP f +
    p.b * [Tag.mk p.y p.b (p.a+p.b)].countP f)).sum

theorem copies_count (f : α → Bool) (k : Nat) (l : List α) :
    (copies k l).countP f = k * l.countP f := by
  induction k with
  | zero => simp [copies]
  | succ i ih =>
    rw [copies,List.countP_append,ih,Nat.succ_mul,Nat.add_comm]

theorem supplied (f : Tag → Bool) (s : List Row) (k : Nat) :
    (supply (s.map (repeatRow k))).countP f = k * issued (f ∘ scale k) s := by
  induction s with
  | nil => simp [supply,issued]
  | cons r s ih =>
    change (((repeatRow k r).load ++ supply (s.map (repeatRow k))).countP f) =
      k * (r.freq * r.tags.countP (f ∘ scale k) + issued (f ∘ scale k) s)
    rw [List.countP_append,ih,Row.load,copies_count,Nat.mul_add]
    simp only [repeatRow,Row.freq,List.countP_map,Nat.mul_assoc]

theorem stocked (f : Tag → Bool) (ps : List Bucket) (k : Nat) :
    (inventory (ps.map (repeatBucket k))).countP f = k * received (f ∘ scale k) ps := by
  induction ps with
  | nil => simp [inventory,received]
  | cons p ps ih =>
    change (((repeatBucket k p).members ++ inventory (ps.map (repeatBucket k))).countP f) =
      k * ((p.a * [Tag.mk p.x p.a (p.a+p.b)].countP (f ∘ scale k) +
            p.b * [Tag.mk p.y p.b (p.a+p.b)].countP (f ∘ scale k)) + received (f ∘ scale k) ps)
    rw [List.countP_append,ih,Bucket.members,List.countP_append,
      copies_count,copies_count,Nat.mul_add,Nat.mul_add]
    simp only [repeatBucket,List.countP_cons,List.countP_nil,Function.comp_apply,scale,
      Nat.mul_add,Nat.mul_assoc]

theorem balanced {s : List Row} {ps : List Bucket}
    (h : ∀ f, issued f s = received f ps) (k : Nat) :
    (supply (s.map (repeatRow k))).Perm (inventory (ps.map (repeatBucket k))) := by
  apply List.perm_iff_count.mpr
  intro t
  rw [List.count_eq_countP,List.count_eq_countP,supplied,stocked,h]

theorem total (s : List Row) (k : Nat) :
    (amounts (s.map (repeatRow k))).sum = k*(amounts s).sum := by
  induction s with
  | nil => simp [amounts]
  | cons r s ih =>
    change (repeatRow k r).freq + (amounts (s.map (repeatRow k))).sum =
      k*(r.freq + (amounts s).sum)
    rw [ih,Nat.mul_add]
    simp only [repeatRow,Row.freq,Nat.mul_assoc]

/-- Only the lower half of each reported floor interval is required. -/
def floorTest (Z D R : Nat) (s : Row) :=
  ∃ m : Nat, 10^23 < m ∧
    (R * s.coeff * (s.tags.map fee).prod) * (10^35 + m) ≤
      (Z * (s.tags.map (credit D)).prod) * 10^35

theorem floor_gain {s : Row} {Z D R : Nat} (tested : floorTest Z D R s) (k : Nat) :
    Row.gain (k*Z) D R (10^12 + 1) (10^12) (repeatRow k s) := by
  obtain ⟨m,gt,h⟩ := tested
  apply scaled_score
  apply Nat.le_of_mul_le_mul_left (c:=10^23) _ (by decide)
  calc
    _ = (R*s.coeff*(s.tags.map fee).prod) * (10^35+10^23) := by
      rw [show (10^35+10^23 : Nat) = (10^12+1)*10^23 by decide]
      ac_rfl
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.le_of_lt gt) _)
    _ ≤ _ := h
    _ = _ := by rw [show (10^35 : Nat) = 10^12*10^23 by decide]; ac_rfl

/-- Scale a checked table to a batch of any positive integral multiple
of its total. The factor with exponent the number of signatures and
alternatives is the loss in the multinomial estimates. -/
theorem certified {s : List Row} {ps : List Bucket} {Z D R k : Nat}
    (size : (amounts s).sum = Z) (account : ∀ f, issued f s = received f ps)
    (pos : ∀ r ∈ s, 0 < r.coeff) (tested : ∀ r ∈ s, floorTest Z D R r)
    (mul : 0 < k) :
    let t := s.map (repeatRow k)
    let p := ps.map (repeatBucket k)
    ((10^12 + 1)*R)^(k*Z) * fees p ≤
      (k*Z+1)^(t.length + classes t) * (10^12)^(k*Z) * D^(places p) *
        multi (amounts t) * ways t := by
  apply interior _ (balanced account k)
  · intro r hr
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hr
    exact Nat.mul_pos mul (pos x hx)
  · intro r hr
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hr
    exact floor_gain (tested x hx) _
  · rw [total,size]

#print axioms C7.Batch.balanced
#print axioms C7.Batch.floor_gain
#print axioms C7.Batch.certified

#print axioms C7.Batch.weighted
#print axioms C7.Batch.grouped
#print axioms C7.Batch.interior
#print axioms C7.Batch.scaled_score
end C7.Batch
