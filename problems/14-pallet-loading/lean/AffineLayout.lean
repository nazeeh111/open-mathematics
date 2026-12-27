import Blocks

/-! A verifier for a family of instances at once. The parameter z is
nonnegative. The long tile side is (d+z)*a+1, and the two board sides
are fixed multiples Q and R of that long side. Each coordinate and
multiplicity is affine in z. The test reduces to natural arithmetic. -/

namespace PalletLoading.AffineLayout
open Grids Blocks Lines Samples

abbrev Lin := ℕ × ℕ

def value (p : Lin) (z : ℕ) := p.1 + p.2*z
def plus (p q : Lin) : Lin := (p.1+q.1, p.2+q.2)
def times (k : ℕ) (p : Lin) : Lin := (k*p.1, k*p.2)
def below (p q : Lin) : Bool := decide (p.1 ≤ q.1) && decide (p.2 ≤ q.2)
def long (a d : ℕ) : Lin := (d*a+1, a)

variable {a d z Q R n : ℕ}

private theorem monotone {p q : Lin} (le : below p q = true) (z : ℕ) :
    value p z ≤ value q z := by
  simp only [below,Bool.and_eq_true,decide_eq_true_eq] at le
  exact Nat.add_le_add le.1 (Nat.mul_le_mul_right z le.2)

private theorem add (p q : Lin) (z : ℕ) :
    value (plus p q) z = value p z + value q z := by
  simp only [value,plus]
  ring

private theorem mul (k : ℕ) (p : Lin) (z : ℕ) :
    value (times k p) z = k*value p z := by
  simp only [value,times]
  ring

theorem long_eval (a d z : ℕ) : value (long a d) z = (d+z)*a+1 := by
  simp only [value,long]
  ring

/-- A plate of p equal staircases may be certified by repeating one
staircase horizontally. It need not reproduce the sliding columns. -/
private theorem copies {b d : ℕ} (side : b=d*a+1) (p t : ℕ) :
    ∃ k, Cert (p*(t*d*a+b)) (t*b+d*a) a b k (p*((t+1)*(t*d+d))*(a*b)) := by
  induction p with
  | zero =>
    obtain ⟨k,h⟩ := (flat a b 0 0 0 0).fill
    simp only [flat,zero_mul] at h ⊢
    exact ⟨k,h.enlarge le_rfl (Nat.zero_le _)⟩
  | succ p ih =>
    obtain ⟨k,h⟩ := ih
    obtain ⟨l,e⟩ := (rise (a:=a) side 0 0 t).fill
    simp only [rise] at e
    rw [Nat.succ_mul p, Nat.succ_mul p, Nat.add_mul (p*_) ((t+1)*(t*d+d))]
    exact ⟨k+l,h.next e⟩

inductive Entry where
  | H (x y : Lin) (cols : ℕ) (rows : Lin)
  | V (x y cols : Lin) (rows : ℕ)
  | S (x y : Lin) (copies steps : ℕ)

/-- Upper and lower coordinates and a certified count. -/
structure Region where
  x : Lin
  y : Lin
  right : Lin
  top : Lin
  count : Lin

def entry (a d : ℕ) : Entry → Region
  | .H x y c r =>
      ⟨x,y,plus x (times c (long a d)),plus y (times a r),times c r⟩
  | .V x y c r =>
      ⟨x,y,plus x (times a c),plus y (times r (long a d)),times r c⟩
  | .S x y p t =>
      ⟨x,y,plus x (times p (plus (times (t*a) (d,1)) (long a d))),
        plus y (plus (times t (long a d)) (times a (d,1))),
        times (p*(t+1)*(t+1)) (d,1)⟩

def part (a d z : ℕ) : Entry → Part a (value (long a d) z)
  | .H x y c r => flat a _ (value x z) (value y z) c (value r z)
  | .V x y c r => upright a _ (value x z) (value y z) (value c z) r
  | .S x y p t =>
      ⟨⟨value x z,value y z,p*(t*(d+z)*a+value (long a d) z),
          t*value (long a d) z+(d+z)*a⟩,
       p*((t+1)*(t*(d+z)+(d+z))), copies (long_eval a d z) p t⟩

def coordinates (r : Region) (z : ℕ) : Window :=
  ⟨value r.x z,value r.y z,value r.right z,value r.top z⟩

private theorem agreement (a d z : ℕ) (e : Entry) :
    frame (part a d z e) = coordinates (entry a d e) z ∧
    (part a d z e).count = value (entry a d e).count z := by
  cases e <;>
    simp only [frame,part,flat,upright,coordinates,entry,Window.mk.injEq,
      plus,times,value,one_mul,true_and] <;>
    repeat' first | apply And.intro | ring1

def separated (p q : Region) :=
  below p.right q.x || below q.right p.x ||
    below p.top q.y || below q.top p.y

def inside (w h : Lin) (p : Region) :=
  below p.right w && below p.top h

def good (w h : Lin) : List Region → Bool
  | [] => true
  | p::ps => inside w h p && ps.all (separated p) && good w h ps

def total : List Region → Lin
  | [] => (0,0)
  | p::ps => plus p.count (total ps)

private theorem fits {w h : Lin} {e : Entry}
    (ok : inside w h (entry a d e) = true) :
    Within (value w z) (value h z) (part a d z e).rect := by
  rw [inside,Bool.and_eq_true] at ok
  change (frame (part a d z e)).right ≤ _ ∧ (frame (part a d z e)).top ≤ _
  rw [(agreement a d z e).1]
  exact ⟨monotone ok.1 z,monotone ok.2 z⟩

private theorem apart {e f : Entry}
    (ok : separated (entry a d e) (entry a d f) = true) :
    Apart (part a d z e).rect (part a d z f).rect := by
  simp only [separated,Bool.or_eq_true] at ok
  let p := frame (part a d z e)
  let q := frame (part a d z f)
  change p.right ≤ q.left ∨ q.right ≤ p.left ∨ p.top ≤ q.bottom ∨ q.top ≤ p.bottom
  dsimp only [p,q]
  rw [(agreement a d z e).1,(agreement a d z f).1]
  rcases ok with ((l|r)|u)|v
  · exact .inl (monotone l z)
  · exact .inr (.inl (monotone r z))
  · exact .inr (.inr (.inl (monotone u z)))
  · exact .inr (.inr (.inr (monotone v z)))

theorem sound {w h : Lin} (es : List Entry)
    (ok : good w h (es.map (entry a d)) = true) (z : ℕ) :
    Valid (value w z) (value h z) (es.map (part a d z)) := by
  induction es with
  | nil => simp [Valid]
  | cons e es ih =>
    rw [List.map_cons, good,Bool.and_eq_true,Bool.and_eq_true] at ok
    have rest := ih ok.2
    rw [List.map_cons]
    constructor
    · intro r mem
      rcases List.mem_cons.mp mem with eq|mem
      · subst r
        exact fits ok.1.1
      · exact rest.1 _ mem
    · apply List.pairwise_cons.mpr
      refine ⟨?_,rest.2⟩
      intro p mem
      obtain ⟨f,hf,rfl⟩ := List.mem_map.mp mem
      exact apart (List.all_eq_true.mp ok.1.2 _ (List.mem_map_of_mem hf))

private theorem tally (a d z : ℕ) (es : List Entry) :
    ((es.map (part a d z)).map Part.count).sum =
      value (total (es.map (entry a d))) z := by
  induction es with
  | nil => simp [value,total]
  | cons e es ih =>
    simp only [List.map_cons,List.sum_cons,total,add,ih,(agreement a d z e).2]

/-- Test the affine coefficients, including the single-unit remainder
after dividing all areas by the long tile side. -/
def check (a d Q R : ℕ) (N : Lin) (es : List Entry) : Bool :=
  let b := long a d
  let rs := es.map (entry a d)
  decide (1<a) && good (times Q b) (times R b) rs &&
    decide (total rs=N) && decide (times (Q*R) b = plus (times a N) (1,0))

theorem exact_count {N : Lin} {es : List Entry}
    (ok : check a d Q R N es = true) (z n : ℕ) :
    RealPacks (Q*((d+z)*a+1)) (R*((d+z)*a+1)) a ((d+z)*a+1) n ↔
      n ≤ N.1 + N.2*z := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at ok
  have ap : 1<a := ok.1.1.1
  have hp := sound es ok.1.1.2 z
  rw [mul,mul] at hp
  have cnt := tally a d z es
  rw [ok.1.2] at cnt
  have rem := congrArg (fun r => value r z) ok.2
  simp only [add,mul,show value (1,0) z = 1 by simp [value]] at rem
  rw [← long_eval a d z]
  change _ ↔ n ≤ value N z
  rw [← cnt]
  apply criterion _ hp (by omega) (by rw [long_eval];omega)
  rw [cnt]
  let b := value (long a d) z
  have bp : 0<b := by unfold b;rw [long_eval];omega
  calc
    _ = (Q*R*b)*b := by ring
    _ = (a*value N z+1)*b := by rw [rem]
    _ < (a*value N z+a)*b := Nat.mul_lt_mul_of_pos_right (by omega) bp
    _ = (value N z+1)*(a*b) := by ring

theorem original {N : Lin} {es : List Entry} {A B U V g : ℕ}
    (ok : check a d Q R N es = true) (hg : 0<g) (hu : g ∣ U) (hv : g ∣ V)
    (hA : A/g=Q*((d+z)*a+1)) (hB : B/g=R*((d+z)*a+1))
    (ha : U/g=a) (hb : V/g=(d+z)*a+1) :
    RealPacks A B U V n ↔ n ≤ N.1+N.2*z := by
  rw [normalize_factor hg hu hv,hA,hB,ha,hb]
  exact exact_count ok z n

#print axioms sound
#print axioms exact_count
#print axioms original
end PalletLoading.AffineLayout
