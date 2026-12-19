import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Gaps in the displaced trinomial calculation.  The inputs to the
interval argument are propositions about a word H.  No finite list
of Golay pairs or conjecture on their lengths is used. -/
namespace GolayMismatch
set_option maxHeartbeats 3000000
set_option Elab.async false

/-- The crossed product identity behind the support recovery. -/
theorem recover {K : Type*} [CommRing K] (q r u v : K) :
    q*(u+v)+(q+r)*u-(q+r)*(u+v) = q*u-r*v := by ring

/-- Removing a common translation leaves a monic binomial, equal to
its reversal. In characteristic two, the final equality says the
other row is the reversal of the first. -/
theorem two {K : Type*} [CommRing K] [IsDomain K] {a b c d p : K}
    (fst : a+b=p) (snd : c+d=p) (nz : p≠0)
    (eq : a*c=b*d) : a=d := by
  apply mul_right_cancel₀ nz
  calc
    a*p = a*c+a*d := by rw [←snd,mul_add]
    _ = (a+b)*d := by rw [eq,add_mul,add_comm]
    _ = d*p := by rw [fst,mul_comm]

/-- The low exponent of a nonzero difference is fixed by the
determinant identity when the two rows begin and end together. -/
lemma tied {u v L : ℕ} (l : 0<u) (r : 0<v) (s : u+v ≤ L)
    (cancellation : u=v ∨ min u v=u+v ∨ min u v=L) :
    u=v := by omega

private lemma divideDiff {K : Type*} [CommRing K] {p x y : K}
    (h : p ∣ x) (k : p ∣ y) : p ∣ x-y := by
  obtain ⟨a,rfl⟩ := h
  obtain ⟨b,rfl⟩ := k
  exact ⟨a-b,(mul_sub p a b).symm⟩

/-- A divisor of z^N whose constant part is one is a unit. -/
lemma constantOne {K : Type*} [CommRing K] {z w p : K}
    (c : p=1+z*w) (n : ℕ) (hd : p ∣ z^n) : p ∣ 1 := by
  induction n with
  | zero => simpa using hd
  | succ n ih =>
    apply ih
    have h₁ : p ∣ z^n*p := dvd_mul_left _ _
    have h₂ : p ∣ z^(n+1)*w := dvd_mul_of_dvd_left hd w
    have e : z^n*p - z^(n+1)*w = z^n := by rw [c,pow_succ]; ring
    have t := divideDiff h₁ h₂
    rwa [e] at t

/-- In the selector identity, an agreement polynomial that divides
the interval polynomial must be a unit. This applies to either
agreement mask by commutativity, including every even dilation. -/
theorem evenDilation {K : Type*} [CommRing K] {a b c z p w : K}
    (n : ℕ) (unit : p=1+z*w) (multiple : p ∣ c)
    (ordinary : p*b=c*a+z^n) : p ∣ 1 := by
  have h : p ∣ p*b-c*a :=
    divideDiff (dvd_mul_right _ _) (dvd_mul_of_dvd_left multiple a)
  rw [ordinary,add_sub_cancel_left] at h
  exact constantOne unit n h

theorem threeClasses {r w : ℕ} (positive : 2<r)
    (residue : r%4=1) (width : 2*w=r+1)
    (oneClass : 2*r/3≤w) : r=5 := by omega

section Runs
variable {H : ℕ → Prop} {a i l h w E k g m : ℕ}

/-- The left row before applying any dilation. -/
def Q (H : ℕ → Prop) (i l j : ℕ) : Prop :=
  j<2*i+l ∧ (if j<i then H j else if j=i then ¬H i else H (2*i+l-j))

/-- The right row, read from its first occupied site h. -/
def R (H : ℕ → Prop) (i l h j : ℕ) : Prop :=
  h+j≤2*i+l ∧ (if h+j≤i then H (h+j) else H (2*i+l-(h+j)))

def back (L : ℕ) (S : ℕ → Prop) (j : ℕ) : Prop :=
  j≤L ∧ S (L-j)

def starts (S : ℕ → Prop) (g : ℕ) : Prop := ∀ j, j<g → S j

/-- The two possible readings from the right have a gap within the
first h+w sites. Here h+w is the first zero after the run of ones. -/
theorem rightEnds (hi : 1≤i) (wp : 1≤w)
    (bound : h+w<i+l) (stop : ¬ H (h+w)) (big : w<g)
    (extra : h+w<g ∨ (h=2 ∧ ¬H 1)) :
    ¬ starts (back (2*i+l-h) (Q H i l)) g ∧
    ¬ starts (back (2*i+l-h) (R H i l h)) g := by
  constructor
  · intro run
    obtain ⟨_,_,hx⟩ := run w (by omega)
    rw [if_neg (by omega),if_neg (by omega)] at hx
    apply stop
    rwa [show 2*i+l-(2*i+l-h-w)=h+w by omega] at hx
  · intro run
    rcases extra with a | ⟨h2,hx⟩
    · obtain ⟨_,_,ht⟩ := run (h+w) a
      rw [if_neg (by omega)] at ht
      apply stop
      rwa [show 2*i+l-(h+(2*i+l-h-(h+w)))=h+w by omega] at ht
    · obtain ⟨_,_,ht⟩ := run 1 (by omega)
      rw [if_neg (by omega),show 2*i+l-(h+(2*i+l-h-1))=1 by omega] at ht
      exact hx ht

/-- The left Q row can have a sufficiently long run only at the
transition i=h+w, or the short case i=1 and h=2. -/
theorem qEnd (hi : 1≤i) (wp : 1≤w)
    (hz : h=1 ∨ (h=2 ∧ ¬H 1))
    (stop : ¬H (h+w)) (occ : ∀ j, h≤j → j<h+w → H j)
    (big : w<g) (bigQ : h=1 → w+1<g)
    (run : starts (Q H i l) g) :
    (h=1 ∧ i=w+1) ∨ (h=2 ∧ i=1) := by
  rcases hz with h1 | ⟨h2,j1⟩
  · left
    refine ⟨h1,?_⟩
    by_cases a : i<h+w
    · obtain ⟨_,hx⟩ := run i (by omega)
      rw [if_neg (by omega),if_pos rfl] at hx
      exact (hx (occ i (by omega) a)).elim
    by_cases b : h+w<i
    · obtain ⟨_,hx⟩ := run (h+w) (by have := bigQ h1; omega)
      rw [if_pos b] at hx
      exact (stop hx).elim
    omega
  · right
    refine ⟨h2,?_⟩
    by_cases e : i=1
    · exact e
    obtain ⟨_,hx⟩ := run 1 (by omega)
    rw [if_pos (by omega)] at hx
    exact (j1 hx).elim

/-- The run in R ends before the first possible start of either
translated copy in a disjoint cover. -/
theorem rEnd (hi : 1≤i) (wp : 1≤w) (bound : 2≤l ∧ (h=1 → h+w≤l))
    (hz : h=1 ∨ (h=2 ∧ ¬H 1))
    (stop : ¬H (h+w)) (sym : ∀ j, j≤l → (H (l-j) ↔ H j))
    (per : H (l+1) ↔ H 1) (big : w<g) (long : i<h+w → h≤i →
      (h=1 → 2*i+w<g) ∧ (h=2 → 2*i-3<g)) :
    ¬ starts (R H i l h) g := by
  intro run
  by_cases late : h+w≤i
  · obtain ⟨_,hx⟩ := run w big
    rw [if_pos late] at hx
    exact stop hx
  rcases hz with h1 | ⟨h2,j1⟩
  · have len := (long (by omega) (by omega)).1 h1
    obtain ⟨_,hx⟩ := run (2*i+w) len
    rw [if_neg (by omega),show 2*i+l-(h+(2*i+w))=l-(h+w) by omega] at hx
    exact stop ((sym _ (bound.2 h1)).1 hx)
  · by_cases small : i=1
    · obtain ⟨_,hx⟩ := run 1 (by omega)
      rw [if_neg (by omega),show 2*i+l-(h+1)=l-1 by omega] at hx
      exact j1 ((sym 1 (by omega)).1 hx)
    obtain ⟨_,hx⟩ := run (2*i-3) ((long (by omega) (by omega)).2 h2)
    rw [if_neg (by omega),show 2*i+l-(h+(2*i-3))=l+1 by omega] at hx
    exact j1 (per.mp hx)

/-- With C=2a+1 and F the initial count, the number E of
double occupations in opposite pairs controls the available gap. -/
theorem margin {d C F : ℕ}
    (weight : m=4*F+2*C+3)
    (span : d=2*i+l) (pairs : E+i=2*F+1)
    (kap : k+l=2*C+1) (le : h≤d) :
    m = (d-h) + 2*E + h + k := by omega

/-- Conversion of the two run bounds into the inequalities used to
rule out the right ends and the left end of the second row. -/
theorem lengths (ll : k=a+1 ∨ k=a+2) (base : 2*E+h+k≤g)
    (runs : (h=1 ∧ w≤a) ∨ (h=2 ∧ w≤k))
    (inside : i<h+w → h≤i → k=a+2 ∧
              ((h=1 ∧ E+1=i) ∨ (h=2 ∧ E+3=i))) :
    w<g ∧ (h=1 → w+1<g) ∧ (i<h+w → h≤i →
      (h=1 → 2*i+w<g) ∧ (h=2 → 2*i-3<g)) := by
  refine ⟨by omega,by omega,?_⟩
  intro x y
  have := inside x y
  omega

/-- When i=a, l=3a+2 and i is odd, the representative of its
inverse has residue one modulo three. -/
theorem inverseIndex {q : ℕ} (ai : i=2*q+1) (ell : l=3*i+2) :
    let b := 3*q+1
    b<l ∧ b%3=1 ∧ b*i=1+q*l := by
  dsimp
  refine ⟨by omega,by omega,?_⟩
  rw [ell,ai]
  ring

theorem exceptional (hp : 1≤i) (e : i=w+1) (le : w≤a)
    (l2 : l=3*a+2) (notEq : i≠a)
    (gap : 2*(i-1)+1+(a+1)≤g)
    (stop : ¬ H i) (sym : ∀ j, j≤l → (H (l-j) ↔ H j))
    (run : starts (Q H i l) g) :
    l=3*i-1 ∧ g≤3*i := by
  have small : g≤3*i := by
    by_contra hgt
    obtain ⟨_,hx⟩ := run (3*i) (by omega)
    rw [if_neg (by omega),if_neg (by omega),show 2*i+l-3*i=l-i by omega] at hx
    exact stop ((sym i (by omega)).mp hx)
  omega

/-- In the last family the near translate misses one of two indicated
sites regardless of the orientation. The distant translate starts
strictly to the right of that site. -/
theorem noCover (large : 2≤i) (step : l=3*i-1)
    (hz : ∀ j, i≤j → j<2*i → ¬ H j)
    (cover : ∀ j, j<8*i-5 → Q H i l j ∨
              (3*i≤j ∧ R H i l 1 (j-3*i))) : False := by
  rcases cover (4*i-1) (by omega) with hq|hr
  · have z := hq.2
    rw [if_neg (by omega),if_neg (by omega)] at z
    exact hz _ (by omega) (by omega) z
  · have z := hr.2.2
    rw [show 1+(4*i-1-3*i)=i by omega,if_pos (by omega)] at z
    exact hz i (by omega) (by omega) z

theorem noBackCover (large : 2≤i) (step : l=3*i-1)
    (hz : ∀ j, i≤j → j<2*i → ¬ H j)
    (cover : ∀ j, j<8*i-5 → Q H i l j ∨
              (3*i≤j ∧ back (2*i+l-1) (R H i l 1) (j-3*i))) : False := by
  rcases cover (5*i-1) (by omega) with hq|hr
  · exact (by omega : ¬ 5*i-1<2*i+l) hq.1
  · have z := hr.2.2.2
    rw [if_neg (by omega)] at z
    exact hz _ (by omega) (by omega) z

/-- The other exceptional family has one full row. -/
theorem fullRow (large : 2≤i)
    (cover : ∀ j : ℕ, j<4*i → j≤2*i ∨ (2*i+1≤j ∧ j-(2*i+1)≠i)) :
    False := by have := cover (3*i+1) (by omega); omega

end Runs
#print axioms recover
#print axioms two
#print axioms tied
#print axioms constantOne
#print axioms evenDilation
#print axioms threeClasses
#print axioms rightEnds
#print axioms qEnd
#print axioms rEnd
#print axioms margin
#print axioms lengths
#print axioms inverseIndex
#print axioms exceptional
#print axioms noCover
#print axioms noBackCover
#print axioms fullRow
end GolayMismatch
