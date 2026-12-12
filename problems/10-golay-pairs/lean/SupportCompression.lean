import Central136

/-! Compression by an order-preserving placement. Its inverse need only
preserve equality of differences. This is the direction needed for grouping
complete aperiodic correlation sums. The specialization at 164 checks the
four regular first-block supports and their complements. -/
namespace SupportCompression
open Golay SignParity

set_option maxHeartbeats 1000000

private def total (n : Nat) (f : Row) := ((List.range n).map f).sum

private theorem next (n : Nat) (f : Row) : total (n+1) f = total n f + f n := by
  have snoc (xs : List Int) (v : Int) : (xs++[v]).sum = xs.sum+v := by
    induction xs with
    | nil => simp
    | cons a xs ih => simp only [List.cons_append,List.sum_cons,ih]; omega
  simp [total,List.range_succ,snoc]

private theorem congrT {n : Nat} (f g : Row) (h : ∀ i, i<n → f i=g i) :
    total n f = total n g := by
  unfold total
  congr 1
  exact List.map_congr_left (fun i hi => h i (List.mem_range.mp hi))

private theorem zeroT (n : Nat) (f : Row) (h : ∀ i, i<n → f i=0) : total n f=0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [next,ih (fun i hi => h i (by omega)), h n (by omega)]
    rfl

private theorem addT (n : Nat) (f g : Row) :
    total n (fun i => f i + g i) = total n f + total n g := by
  induction n with
  | zero => rfl
  | succ n ih => rw [next, next n f, next n g, ih]; omega

private theorem cutT (a b : Nat) (f : Row) :
    total (a+b) f = total a f + total b (fun i => f (a+i)) := by
  induction b with
  | zero => change total a f = total a f + 0; omega
  | succ b ih => rw [← Nat.add_assoc,next,ih,next b]; omega

private theorem swapT (n m : Nat) (f : Nat → Nat → Int) :
    total n (fun i => total m (f i)) = total m (fun j => total n (fun i => f i j)) := by
  induction n with
  | zero => exact (zeroT _ _ (fun i _ => rfl)).symm
  | succ n ih =>
    rw [next,ih]
    simp only [next,addT]

private theorem deltaT (n i : Nat) (hi : i<n) (f : Row) :
    total n (fun j => if j=i then f j else 0) = f i := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [next]
    by_cases e : n=i
    · subst i
      rw [if_pos rfl,zeroT n _ (by intro j hj; exact if_neg (by omega))]
      omega
    · rw [if_neg e, ih (by omega)]; omega

/-- The map identifies the shorter interval with the entire support.
Equal positive differences between image sites have equal preimages. -/
structure Placement (n m s : Nat) (e : Nat → Nat) : Prop where
  range : ∀ i, i<m → e i < n ∧ s.testBit (e i) = true
  cover : ∀ j, j<n → s.testBit j = true → ∃ i, i<m ∧ e i=j
  increasing : ∀ a b, a<b → b<m → e a < e b
  reflect : ∀ a b c d, a<m → b<m → c<m → d<m →
    e a + e d = e b + e c → a + d = b + c

variable {n m s : Nat} {e : Nat → Nat}

private theorem reindex (h : Placement n m s e) (f : Row)
    (outside : ∀ i, i<n → s.testBit i=false → f i=0) :
    total n f = total m (fun j => f (e j)) := by
  let z := fun i j => if i=e j then f i else 0
  have point (i : Nat) (hi : i<n) : f i = total m (z i) := by
    cases hin : s.testBit i with
    | false =>
      rw [outside i hi hin]
      exact (zeroT m _ (by intro j _; simp [z,outside i hi hin])).symm
    | true =>
      obtain ⟨q,hq,rfl⟩ := h.cover i hi hin
      rw [← deltaT m q hq (fun _ => f (e q))]
      refine congrT _ _ ?_
      intro j hj
      by_cases eq : j=q
      · simp [z,eq]
      have ne : e q ≠ e j := by
        by_cases lt : j<q
        · have := h.increasing j q lt hq; omega
        · have := h.increasing q j (by omega) hj; omega
      simp [z,eq,ne]
  rw [congrT _ _ point,swapT n m z]
  exact congrT _ _ (fun j hj => deltaT n (e j) (h.range j hj).1 f)

private theorem upper (n : Nat) (w : Nat → Nat → Int) (p : Nat → Prop)
    [DecidablePred p] :
    total n (fun i => total n (fun j => if i<j ∧ p (j-i) then w i j else 0)) =
      total n (fun d => if 0<d ∧ p d then total (n-d) (fun i => w i (i+d)) else 0) := by
  let z := fun i d => if i+d<n ∧ 0<d ∧ p d then w i (i+d) else 0
  have row (i : Nat) (hi : i<n) :
      total n (fun j => if i<j ∧ p (j-i) then w i j else 0) = total n (z i) := by
    have split (a b : Nat) (hs : a+b=n) (f : Row) :
        total n f=total a f+total b (fun j => f (a+j)) := hs ▸ cutT a b f
    rw [split i (n-i) (by omega),split (n-i) i (by omega) (z i),
        zeroT i _ (by intro j hj; exact if_neg (by omega)),
        zeroT i (fun j => z i (n-i+j)) (by intro j _; exact if_neg (by omega)),
        Int.zero_add, Int.add_zero]
    apply congrT
    intro j hj
    simp [z,show i+j<n by omega,show i+j-i=j by omega]
  rw [congrT _ _ row,swapT n n z]
  apply congrT
  intro d hd
  by_cases cond : 0<d ∧ p d
  · rw [if_pos cond]
    calc
      _ = total (n-d) (fun i => z i d) + total d (fun i => z (n-d+i) d) := by
        simpa only [show n-d+d=n by omega] using cutT (n-d) d (fun i => z i d)
      _ = _ := by
        rw [zeroT d _ (by intro i _; exact if_neg (by omega)),Int.add_zero]
        exact congrT _ _ (by intro i hi; simp [z,cond,show i+d<n by omega])
  · rw [if_neg cond]; exact zeroT _ _ (by intro i _; simp [z,cond])

private def edge (x y : Row) (i j : Nat) := x i*x j+y i*y j

private theorem isolate (m k : Nat) (x y : Row) (hk : 0<k) (hm : k<m) :
    total m (fun i => total m (fun j =>
      if i<j ∧ j-i=k then edge x y i j else 0)) =
    corr m k x + corr m k y := by
  rw [upper m (edge x y) (fun d => d=k)]
  have eq : ∀ d, d<m → (0<d ∧ d=k ↔ d=k) := by intros; omega
  rw [congrT _ (fun d => if d=k then total (m-d) (fun i => edge x y i (i+d)) else 0)
    (by intro d hd; simp only [eq d hd])]
  rw [deltaT m k hm (fun d => total (m-d) (fun i => edge x y i (i+d)))]
  exact addT (m-k) (fun i => x i*x (i+k)) (fun i => y i*y (i+k))

theorem descend (h : Placement n m s e) (hn : 1<n)
    (x y : Row) (hx : binary n x) (hy : binary n y) (hc : complementary n x y)
    (hm : ∀ i, i<n → s.testBit i=decide (x i=y i)) :
    ∃ a b, binary m a ∧ binary m b ∧ complementary m a b := by
  classical
  obtain ⟨bits,hb⟩ := Central136.common n hn s x y hx hy hc hm
  let X := sparse s 0 bits
  let Y := sparse s n bits
  refine ⟨X ∘ e, Y ∘ e, ?_, ?_, ?_⟩
  · intro i hi; simp only [X,Function.comp_apply,sparse,(h.range i hi).2,if_true,sign]; split <;> simp
  · intro i hi; simp only [Y,Function.comp_apply,sparse,(h.range i hi).2,if_true,sign]; split <;> simp
  intro k hk hkm
  let p := fun d => ∃ a, a+k<m ∧ e (a+k)=e a+d
  let z := fun i j => if i<j ∧ p (j-i) then edge X Y i j else 0
  have hz : total n (fun i => total n (z i)) = 0 := by
    unfold z
    rw [upper n (edge X Y) p]
    apply zeroT
    intro d hd
    split
    · rename_i cond
      rw [show total (n-d) (fun i => edge X Y i (i+d)) =
        corr n d X + corr n d Y from addT (n-d) (fun i => X i*X (i+d)) (fun i => Y i*Y (i+d))]
      exact hb d cond.1 hd
    · rfl
  rw [reindex h _ (by
    intro i _ hi
    exact zeroT n _ (by intro j _; simp [z,edge,X,Y,sparse,hi]))] at hz
  rw [← isolate m k _ _ hk hkm]
  refine Eq.trans ?_ hz
  refine congrT _ _ ?_
  intro i hi
  rw [reindex h (z (e i)) (by intro j _ hj; simp [z,edge,X,Y,sparse,hj])]
  refine congrT _ _ ?_
  intro j hj
  have matchd : (i<j ∧ j-i=k) ↔ (e i<e j ∧ p (e j-e i)) := by
    constructor
    · intro he
      have ij := h.increasing i j he.1 hj
      exact ⟨ij,i,by omega,by rw [show i+k=j by omega]; omega⟩
    · rintro ⟨he,a,ha,ea⟩
      have eq := h.reflect i j a (a+k) hi hj (by omega) ha (by omega)
      omega
  simp only [z,matchd,edge,Function.comp_apply]

def place (r offset i : Nat) := offset+i+r*(i/r)

theorem block_embedding (r offset : Nat) (hr : 0<r)
    (inside : ∀ i, i<m → place r offset i<n ∧ s.testBit (place r offset i)=true)
    (onto : ∀ j, j<n → s.testBit j=true → ∃ i, i<m ∧ place r offset i=j) :
    Placement n m s (place r offset) := by
  refine ⟨inside,onto,?_,?_⟩
  · intro a b hab _
    have hm : r*(a/r) ≤ r*(b/r) := by
      by_cases h : a/r ≤ b/r
      · exact Nat.mul_le_mul_left r h
      have ht := Nat.mul_le_mul_left r (show b/r+1 ≤ a/r by omega)
      rw [Nat.mul_succ] at ht
      have := Nat.mod_lt b hr
      have := Nat.mod_add_div b r
      have := Nat.mul_div_le a r
      omega
    unfold place; omega
  intro a b c d _ _ _ _ eq
  have lower (i : Nat) := Nat.mul_div_le i r
  have upperB (i : Nat) : i < r*(i/r)+r := by
    have := Nat.mod_lt i hr
    have := Nat.mod_add_div i r
    omega
  have gap (u v : Nat) (lt : u<v) : r*u+r ≤ r*v := by
    have hh := Nat.mul_le_mul_left r lt
    rw [Nat.mul_succ] at hh
    exact hh
  have ha := lower a
  have hb := lower b
  have hc := lower c
  have hd := lower d
  have ua := upperB a
  have ub := upperB b
  have uc := upperB c
  have ud := upperB d
  unfold place at eq
  by_cases h1 : a/r+d/r < b/r+c/r
  · have t := gap _ _ h1; rw [Nat.mul_add,Nat.mul_add] at t; omega
  by_cases h2 : b/r+c/r < a/r+d/r
  · have t := gap _ _ h2; rw [Nat.mul_add,Nat.mul_add] at t; omega
  have t := congrArg (fun w => r*w) (show a/r+d/r=b/r+c/r by omega)
  dsimp at t
  rw [Nat.mul_add,Nat.mul_add] at t
  omega

#print axioms descend
#print axioms block_embedding
def configurations : List (Nat × Nat × Nat) := [
  (0x55555555555555555555555555555555555555555,1,0),
  (0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,1,1),
  (0x33333333333333333333333333333333333333333,2,0),
  (0xccccccccccccccccccccccccccccccccccccccccc,2,2),
  (0x7fffffffffc0000000001ffffffffff,41,0),
  (0xffffffffff80000000003fffffffffe0000000000,41,41),
  (0x3ffffffffffffffffffff,82,0),
  (0xffffffffffffffffffffc00000000000000000000,82,82)]

def regular := configurations.map Prod.fst

private def unplace (r o j : Nat) := ((j-o)/(2*r))*r + (j-o)%r

private def test (s r o : Nat) : Bool :=
  decide (0<r) &&
  ((List.range 82).all fun i => decide (place r o i < 164) && s.testBit (place r o i)) &&
  ((List.range 164).all fun j => !s.testBit j ||
    (decide (unplace r o j < 82) && decide (place r o (unplace r o j)=j)))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem valid : configurations.all (fun (s,r,o) => test s r o)=true := by decide +kernel

theorem regular164 (s : Nat) (hs : s ∈ regular)
    (x y : Row) (hx : binary 164 x) (hy : binary 164 y) (hc : complementary 164 x y)
    (hm : ∀ i, i<164 → s.testBit i=decide (x i=y i)) :
    ∃ a b, binary 82 a ∧ binary 82 b ∧ complementary 82 a b := by
  obtain ⟨⟨v,r,o⟩,ha,hv⟩ := List.mem_map.mp hs
  change v=s at hv
  subst v
  have h := List.all_eq_true.mp valid _ ha
  change test s r o=true at h
  simp only [test,Bool.and_eq_true,List.all_eq_true,List.mem_range,
    Bool.or_eq_true,decide_eq_true_eq] at h
  have cover : ∀ j, j<164 → s.testBit j = true → ∃ i, i<82 ∧ place r o i=j := by
    intro j hj he
    have t := h.2 j hj
    rw [he] at t
    exact ⟨_,t.resolve_left (by decide)⟩
  exact descend (block_embedding r o h.1.1 h.1.2 cover) (by decide) x y hx hy hc hm

theorem regular164_reversed (s : Nat) (hs : s ∈ regular)
    (x y : Row) (hx : binary 164 x) (hy : binary 164 y) (hc : complementary 164 x y)
    (hm : ∀ i, i<164 → s.testBit i=decide (x i=y (163-i))) :
    ∃ a b, binary 82 a ∧ binary 82 b ∧ complementary 82 a b := by
  have eq (i : Nat) (hi : i<164) : FromGolay.reflect 164 y i=y (163-i) := by
    simp [FromGolay.reflect,GolaySelector.intReverse,show i≤163 by omega]
  apply regular164 s hs x (FromGolay.reflect 164 y) hx
  · intro i hi; rw [eq i hi]; exact hy _ (by omega)
  · intro k hk hn; rw [FromGolay.corr_reflect]; exact hc k hk hn
  · intro i hi; rw [eq i hi]; exact hm i hi

#print axioms regular164
#print axioms regular164_reversed
end SupportCompression
