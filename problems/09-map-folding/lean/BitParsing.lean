import BitNames

/-! A total input language for three-literal satisfiability. Every string
of the right shape is an encoding. Every finite list of signed triples
has an encoding using the largest bit width of a name. -/
namespace ThreeRows.Bounded.Bits
open Source

def maxWidth : List Nat → Nat
  | [] => 0
  | x::xs => max (x.log2+1) (maxWidth xs)

theorem width_ge (xs : List Nat) (x : Nat) (h : x ∈ xs) : x < 2^(maxWidth xs) := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    rw [maxWidth]
    rcases List.mem_cons.mp h with rfl | h
    · exact Nat.lt_of_lt_of_le Nat.lt_log2_self
        (Nat.pow_le_pow_right (by decide) (Nat.le_max_left _ _))
    · exact Nat.lt_of_lt_of_le (ih h)
        (Nat.pow_le_pow_right (by decide) (Nat.le_max_right _ _))

def pack (s : Input) : Packed where
  src := s
  width := maxWidth (names s)
  fits := by
    intro j a
    unfold raw
    split
    · exact width_ge _ _ (occurs s _ _)
    · exact Nat.two_pow_pos _

theorem pack_size (s : Input) :
    (encode (pack s)).size = (maxWidth (names s) + 1)*(3*s.length+1) := size _

/-- Parse the number whose low d bits are supplied by f. This is
for the semantic proof. The printer compares bits without forming it. -/
def number (f : Nat → Bool) : Nat → Nat
  | 0 => 0
  | d+1 => 2^d*(f d).toNat + number f d

theorem number_lt (f : Nat → Bool) (d : Nat) : number f d < 2^d := by
  induction d with
  | zero => simp [number]
  | succ d ih =>
    rw [number,Nat.pow_succ]
    cases f d <;> simp <;> omega

theorem number_at (f : Nat → Bool) (d i : Nat) (hi : i < d) :
    (number f d).testBit i = f i := by
  induction d with
  | zero => omega
  | succ d ih =>
    rw [number,Nat.testBit_two_pow_mul_add _ (number_lt f d)]
    by_cases h : i < d
    · rw [if_pos h,ih h]
    · have e : i = d := by omega
      subst i
      cases h' : f d <;> simp

def readLit (w : Word) (d k : Nat) : Nat × Bool :=
  let base := (d+1)*(k+1)
  (number (fun i => w[base+(i+1)]?.getD false) d, w[base]?.getD false)

def readAll (w : Word) (d l : Nat) : Input :=
  List.ofFn fun j : Fin l => Vector.ofFn fun a : Fin 3 => readLit w d (3*j.val+a.val)

theorem read_len (w : Word) (d l : Nat) : (readAll w d l).length = l := by
  simp [readAll]

theorem read_at (w : Word) (d l j a : Nat) (hj : j < l) (ha : a < 3) :
    raw (readAll w d l) j a = readLit w d (3*j+a) := by
  simp [raw,read_len,hj,ha,literal,readAll,Vector.get]

def decoded (w : Word) (d l : Nat) : Packed where
  src := readAll w d l
  width := d
  fits := by
    intro j a
    by_cases ok : j < l ∧ a < 3
    · rw [read_at w d l j a ok.1 ok.2]
      exact number_lt _ _
    · simp [raw,read_len,ok,Nat.two_pow_pos]

def Shape (w : Word) :=
  ∃ d, d < w.size ∧ ∃ l, l < w.size+1 ∧
    w.size = (d+1)*(3*l+1) ∧ digit w d = 0 ∧ ∀ j, j < d → digit w j = 1

theorem shape (f : Packed) : Shape (encode f) := by
  refine ⟨f.width,bound f,f.src.length,?_,size f,?_,?_⟩
  · rw [size,Nat.succ_mul]
    omega
  · rw [header _ _ (Nat.le_refl _),if_neg (by omega)]
  · intro j h
    rw [header _ _ (by omega), if_pos h]

theorem read_record (w : Word) (d l k j : Nat) (hk : k < 3*l) (hj : j ≤ d) :
    record (decoded w d l) k j = w[(d+1)*(k+1)+j]?.getD false := by
  have eq := read_at w d l (k/3) (k%3) (by omega) (by omega)
  rw [Nat.div_add_mod] at eq
  simp only [record,decoded,eq]
  cases j with
  | zero => simp [readLit]
  | succ j =>
    simp only [if_neg (Nat.succ_ne_zero _),readLit,Nat.add_sub_cancel]
    exact number_at _ d j (by omega)

theorem encode_decoded (w : Word) (d l : Nat)
    (len : w.size = (d+1)*(3*l+1)) (stop : digit w d = 0)
    (pre : ∀ j, j < d → digit w j = 1) : encode (decoded w d l) = w := by
  let f := decoded w d l
  have eq : (encode f).size = w.size := by
    rw [size,len]
    simp [f,decoded,read_len]
  refine Array.ext eq ?_
  intro i hi h
  have digits : digit (encode f) i = digit w i := by
    by_cases top : i ≤ d
    · rw [header f i top, show f.width = d from rfl]
      by_cases t : i < d
      · rw [if_pos t,pre _ t]
      · have z : i = d := by omega
        subst i
        rw [if_neg (by change ¬ d < d; omega),stop]
    · let q := i/(d+1)
      let j := i%(d+1)
      have div : (d+1)*q+j = i := Nat.div_add_mod i _
      have low : j < d+1 := Nat.mod_lt i (by omega)
      have nonzero : q ≠ 0 := by
        intro nq
        rw [nq,Nat.mul_zero] at div
        omega
      have up : q < 3*l+1 := by
        apply Nat.lt_of_mul_lt_mul_left (a := d+1)
        rw [← len]
        omega
      let k := q-1
      have ks : k+1 = q := Nat.sub_add_cancel (Nat.pos_of_ne_zero nonzero)
      have hk : k < 3*l := by omega
      have he : (d+1)*(k+1)+j = i := by
        rw [ks,div]
      have cell := entry f k j (by simpa [f,decoded,read_len] using hk) (by exact Nat.le_of_lt_succ low)
      have pos := read_record w d l k j hk (by omega)
      rw [show f.width = d from rfl,he] at cell
      rw [cell,show record f k j = _ from pos,he]
      rfl
  rw [in_range hi,in_range h] at digits
  have inj (u v : Bool) : u.toNat = v.toNat → u = v := by
    cases u <;> cases v <;> decide
  exact inj _ _ digits

theorem shape_iff (w : Word) : Shape w ↔ ∃ f : Packed, encode f = w := by
  constructor
  · rintro ⟨d,_,l,_,len,stop,pre⟩
    exact ⟨_,encode_decoded w d l len stop pre⟩
  · rintro ⟨f,rfl⟩
    exact shape f

end ThreeRows.Bounded.Bits
