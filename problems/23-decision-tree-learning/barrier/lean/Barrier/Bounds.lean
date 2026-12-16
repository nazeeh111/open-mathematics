import Mathlib.Data.Nat.Log
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! Explicit uniform parameters. We use the conservative upper bound
2^(qh) on q^h so that all the exponents are natural numbers. -/

namespace UniformBarrier.Bounds


theorem trie {q h b P : ℕ}
    (hp : 5 ≤ P) (hh : 1 ≤ h) (rows : q^h ≤ P) (words : 2^(8*b) ≤ P) :
    1 + 5*P^3 * (1+2*q^h*2^(8*b))^h ≤ P^(8*h) := by
  have po : 0 < P := by omega
  have block : 1+2*q^h*2^(8*b) ≤ P^3 := calc
    _ ≤ 1+2*P*P := by gcongr
    _ ≤ 3*P^2 := by linarith only [Nat.pow_pos (n := 2) po]
    _ ≤ P^3 := by simpa only [pow_succ P 2, Nat.mul_comm 3] using
      Nat.mul_le_mul_left (P^2) (show 3 ≤ P by omega)
  have hw : 5*P^3 ≤ P^4 := by
    simpa only [pow_succ P 3, Nat.mul_comm 5] using Nat.mul_le_mul_left (P^3) hp
  have term : 5*P^3 * (1+2*q^h*2^(8*b))^h ≤ P^(4+3*h) := by
    rw [pow_add P 4, pow_mul P 3 h]
    exact Nat.mul_le_mul hw (Nat.pow_le_pow_left block _)
  exact calc
    _ ≤ 2 * P^(4+3*h) := by linarith only [term, Nat.pow_pos (n := 4+3*h) po]
    _ ≤ P^(4+3*h+1) := by
      rw [pow_succ P (4+3*h), Nat.mul_comm 2]
      exact Nat.mul_le_mul_left _ (by omega)
    _ ≤ P^(8*h) := Nat.pow_le_pow_right po (by omega)

theorem five {h : ℕ} (hh : 32 ≤ h) : h^5 ≤ 2^h := by
  induction h, hh using Nat.le_induction
  case base => norm_num
  rename_i h hh ih
  have step := Nat.pow_le_pow_left (show 32*(h+1) ≤ 33*h by omega) 5
  rw [Nat.mul_pow, Nat.mul_pow] at step
  rw [pow_succ 2 h]
  linarith only [step, ih, Nat.zero_le (h^5)]

theorem verify_budget {q b h k P G N : ℕ}
    (hh : 1 ≤ h) (hb : 1 ≤ b) (hp : 5 ≤ P) (size : 3*N ≤ k*h)
    (lo : P^4 ≤ N) (form : P = 2^(q*h)) (slack : 32*q*G*h^4 ≤ P)
    (rows : q^h ≤ P) (words : 2^(8*b) ≤ P) :
    2 * (2^(8*b*k+k) * (1+5*P^3*(1+2*q^h*2^(8*b))^h)^(4*G*P^3*h)) ≤
      2^(10*b*k+4) := by
  have expo : q*h*(8*h)*(4*G*P^3*h) ≤ k := by
    apply Nat.le_of_mul_le_mul_right _ hh
    linarith only [Nat.mul_le_mul_right (P^3) slack, size, lo, Nat.zero_le N]
  have pay := Nat.pow_le_pow_left (trie hp hh rows words) (4*G*P^3*h)
  have pow : P^(8*h) = 2^(q*h*(8*h)) := by rw [pow_mul 2 (q*h), ← form]
  rw [pow, ← pow_mul] at pay
  have fit := pay.trans (Nat.pow_le_pow_right (by decide : 0 < 2) expo)
  apply le_trans (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left _ fit))
  rw [← pow_add, show 2 * 2^(8*b*k+k+k) = 2^(8*b*k+k+k+1) by rw [pow_succ, Nat.mul_comm]]
  exact Nat.pow_le_pow_right (by decide) (by linarith only [Nat.le_mul_of_pos_left k hb])

/-- The geometric part of the parameter choice. -/
structure Range (N q h k P G : ℕ) : Prop where
  hh : 32 ≤ h
  hq : 2 ≤ q
  ge : 1 ≤ G
  hp : 32 ≤ P
  ph : h ≤ P
  pad : 32*q*h ≤ P
  rooms : 32*q*G*h^4 ≤ P
  form : P = 2^(q*h)
  lo : P^4 ≤ N
  hi : N ≤ G*P^4
  lim : N ≤ P^5
  size : 3*N ≤ k*h
  small : k*h ≤ 4*N
  mass : 6*P^3 ≤ k
  pk : P ≤ k
  pn : P ≤ N
  rows : q^h ≤ P

variable {N q h k P G b t r : ℕ}

theorem parameters (hq : 2 ≤ q) (hh : 32 ≤ h) (scale : 32*q*G ≤ h)
    (ge : 1 ≤ G) (form : P = 2^(q*h)) (lo : P^4 ≤ N) (hi : N ≤ G*P^4)
    (group : k = 3*N/h+1) : Range N q h k P G := by
  have poh : 0 < h := by omega
  have mult : h ≤ q*h := Nat.le_mul_of_pos_left _ (by omega)
  have ph5 : h^5 ≤ P := (five hh).trans ((Nat.pow_le_pow_right (by decide) mult).trans form.ge)
  have ph : h ≤ P := (Nat.le_self_pow (by decide : (5:ℕ) ≠ 0) _).trans ph5
  have hp : 32 ≤ P := hh.trans ph
  have pn : P ≤ N := (Nat.le_self_pow (by decide : (4:ℕ) ≠ 0) _).trans lo
  have pad : 32*q*h ≤ P := by
    have hx := (Nat.le_mul_of_pos_right (32*q) ge).trans scale
    exact (Nat.mul_le_mul_right h hx).trans (by
      rw [← sq]
      exact (Nat.pow_le_pow_right poh (by decide : (2:ℕ) ≤ 5)).trans ph5)
  have rooms : 32*q*G*h^4 ≤ P := by
    have m := Nat.mul_le_mul_right (h^4) scale
    rw [Nat.mul_comm h, ← pow_succ] at m
    exact m.trans ph5
  have gp : G ≤ P := (Nat.le_mul_of_pos_left G (by omega : 0 < 32*q)).trans (scale.trans ph)
  have limit : N ≤ P^5 := hi.trans ((Nat.mul_le_mul_right (P^4) gp).trans
    (by rw [pow_succ P 4, Nat.mul_comm P]))
  have size : 3*N ≤ k*h := by
    rw [group, Nat.mul_comm _ h]
    exact (Nat.lt_mul_div_succ _ poh).le
  have small : k*h ≤ 4*N := by
    rw [group, add_mul, one_mul]
    have d := Nat.div_mul_le_self (3*N) h
    omega
  have mass : 6*P^3 ≤ k := by
    apply Nat.le_of_mul_le_mul_right _ poh
    have h6 : 6*h ≤ P := by linarith only [mult, pad, poh]
    linarith only [Nat.mul_le_mul_right (P^3) h6, lo, size, Nat.zero_le N]
  have pk : P ≤ k := by
    have a : P ≤ P^3 := Nat.le_self_pow (by decide) _
    omega
  have rows : q^h ≤ P := by
    rw [form, pow_mul]
    exact Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
  exact ⟨hh, hq, ge, hp, ph, pad, rooms, form, lo, hi, limit, size, small, mass, pk, pn, rows⟩

theorem Range.powers (g : Range N q h k P G) {j : ℕ} (hj : j ≤ 32) :
    P^j ≤ 2^P := by
  calc
    _ = 2^(q*h*j) := by rw [pow_mul 2 (q*h), ← g.form]
    _ ≤ 2^P := by
      apply Nat.pow_le_pow_right (by decide)
      linarith only [Nat.mul_le_mul_left (q*h) hj, g.pad]

theorem Range.slots (g : Range N q h k P G) (colors : 2^b ≤ h) :
    k*q^h*2^b ≤ 4*G*P^3*P^2 := by
  have f : k*2^b ≤ 4*(G*P^4) :=
    (Nat.mul_le_mul_left k colors).trans (g.small.trans (Nat.mul_le_mul_left _ g.hi))
  linarith only [Nat.mul_le_mul f g.rows]

theorem Range.width (g : Range N q h k P G) (block : 8*b ≤ h) :
    (8*b+P^2)*(2*q^h)+P^2 ≤ 5*P^3 := by
  have hw := (block.trans g.ph).trans (Nat.le_self_pow (by decide : (2:ℕ) ≠ 0) P)
  have h32 := g.hp
  linarith only [Nat.mul_le_mul (Nat.add_le_add_right hw (P^2)) (Nat.mul_le_mul_left 2 g.rows),
    Nat.pow_le_pow_right (show 0 < P by omega) (by decide : (2:ℕ) ≤ 3)]

theorem Range.edges (g : Range N q h k P G) (resource : 8*t*4^q ≤ h) :
    2*(N*4*t*4^q) ≤ P^6 := by
  linarith only [Nat.mul_le_mul g.lim (resource.trans g.ph)]

theorem Range.rarity (g : Range N q h k P G) (resource : 8*t*4^q ≤ h) :
    2*(N*4*t*4^q) ≤ 2^(P^2) := by
  exact ((g.edges resource).trans (g.powers (by decide))).trans
    (Nat.pow_le_pow_right (by decide) (Nat.le_self_pow (by decide) P))

theorem Range.raw (g : Range N q h k P G) (colors : 2^b ≤ h)
    (block : 8*b ≤ h) (resource : 8*t*4^q ≤ h) :
    k*q^h*(8*b) + (N*4*t*4^q*P^2 + (k*q^h*2^b)^2) + 1 ≤ 2^P := by
  have h32 := g.hp
  have ph := g.hh
  have pk : k ≤ P^6 := by
    have x := (Nat.le_mul_of_pos_right k (by omega : 0 < h)).trans
      (g.small.trans (Nat.mul_le_mul_left 4 g.lim))
    exact x.trans (by rw [pow_succ P 5, Nat.mul_comm 4]; exact Nat.mul_le_mul_left _ (by omega))
  have size : ∀ j ≤ h, k*q^h*j ≤ P^8 := by
    intro j hj
    have hsize := Nat.mul_le_mul (Nat.mul_le_mul pk g.rows) (hj.trans g.ph)
    rwa [← pow_succ, ← pow_succ] at hsize
  have pairs := Nat.pow_le_pow_left (size _ colors) 2
  rw [← pow_mul] at pairs
  have guards : N*4*t*4^q*P^2 ≤ P^8 := by
    have a := g.edges resource
    have e : N*4*t*4^q ≤ P^6 := by omega
    exact (Nat.mul_le_mul_right (P^2) e).trans (pow_add P 6 2).symm.le
  apply le_trans _ (g.powers (by decide : (17:ℕ) ≤ 32))
  have po : 0 < P := by omega
  have higher := Nat.pow_le_pow_right po (by decide : (8:ℕ) ≤ 16)
  have mul := Nat.mul_le_mul_left (P^16) (by omega : 4 ≤ P)
  exact calc
    _ ≤ P^16 + (P^16 + P^16) + P^16 :=
      Nat.add_le_add (Nat.add_le_add ((size _ block).trans higher)
        (Nat.add_le_add (guards.trans higher) pairs)) (Nat.one_le_pow _ _ po)
    _ = P^16 * 4 := by omega
    _ ≤ P^17 := mul.trans (pow_succ P 16).symm.le

theorem Range.fit (g : Range N q h k P G) (hb : 1 ≤ b)
    (block : 8*b ≤ h) :
    2*(2^(8*b*k+k)*(1+5*P^3*(1+2*q^h*2^(8*b))^h)^(4*G*P^3*h)) ≤ 2^(10*b*k+4) := by
  have hh := g.hh
  have hp := g.hp
  have q1 : 0 < q := (by have := g.hq; omega)
  have words : 2^(8*b) ≤ P := by
    rw [g.form]
    exact Nat.pow_le_pow_right (by decide) (block.trans (Nat.le_mul_of_pos_left _ q1))
  exact verify_budget (by omega) hb (by omega) g.size g.lo g.form g.rooms g.rows words

theorem Range.groups_tail (g : Range N q h k P G) (time : 7*q ≤ t) :
    24*k ≤ 2^(h*t) := by
  have ph := g.hh
  have x := (Nat.le_mul_of_pos_right k (by omega : 0 < h)).trans
      (g.small.trans (Nat.mul_le_mul_left 4 g.lim))
  have c : 96 ≤ P^2 := (by decide : 96 ≤ 32^2).trans (Nat.pow_le_pow_left g.hp 2)
  have v : 24*k ≤ P^7 := by linarith only [x, Nat.mul_le_mul_left (P^5) c]
  apply v.trans
  rw [g.form, ← pow_mul]
  exact Nat.pow_le_pow_right (by decide) (by linarith only [Nat.mul_le_mul_left h time])

theorem Range.labels_tail {u : ℕ} (g : Range N q h k P G) (work : 8*q*N ≤ u) :
    24*q^(3*N) ≤ 2^u := by
  have pN : 0 < N := (lt_of_lt_of_le (by decide : 0 < 32) g.hp).trans_le g.pn
  have pq : 0 < q := lt_of_lt_of_le (by decide : 0 < 2) g.hq
  have a : 1 ≤ q*N := Nat.mul_pos pq pN
  have upper := Nat.mul_le_mul (by decide : 24 ≤ 2^5)
    (Nat.pow_le_pow_left (Nat.lt_two_pow_self.le : q ≤ 2^q) (3*N))
  rw [← pow_mul, ← pow_add] at upper
  exact upper.trans (Nat.pow_le_pow_right (by decide) (by linarith only [a, work]))

theorem Range.binary (g : Range N q h k P G) (hb : 1 ≤ b) :
    2^P ≤ 2^(10*b*k+4) := by
  have a := (g.pk.trans (Nat.le_mul_of_pos_left k hb))
  exact Nat.pow_le_pow_right (by decide) (by linarith only [a, Nat.zero_le P])

theorem Range.precision (g : Range N q h k P G) (hb : 1 ≤ b) :
    256*4*2^(5*P^3) < 2^(10*b*k+4) := by
  have pk := g.pk
  have hp := g.hp
  have a : k ≤ b*k := Nat.le_mul_of_pos_left k hb
  have margin : 10+5*P^3 < 10*b*k+4 := by linarith only [g.mass, a, pk, hp, Nat.zero_le (P^3)]
  rw [show (256:ℕ)*4 = 2^10 by decide, ← pow_add]
  exact Nat.pow_lt_pow_right (by decide) margin

theorem Range.clock (g : Range N q h k P G) (hb : 1 ≤ b) (r : ℕ) :
    4*(2^(10*b*k+4))^r ≤ 2^(32*(r+1)*k*b) := by
  have h1 : 1 ≤ b*k := (le_trans (by decide : 1 ≤ 32) g.hp).trans
    (g.pk.trans (Nat.le_mul_of_pos_left k hb))
  rw [show (4:ℕ) * (2^(10*b*k+4))^r = 2^2 * (2^(10*b*k+4))^r by rfl, ← pow_mul, ← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  linarith only [h1, Nat.mul_le_mul_left r h1, Nat.zero_le r]

theorem Range.rate (g : Range N q h k P G) (hb : 1 ≤ b) :
    Nat.log 2 (2^(10*b*k+4)) * Nat.log 2 N ≤ 400*q*b*N := by
  have x : N ≤ 2^(5*(q*h)) := by
    have := g.lim
    rwa [g.form, ← pow_mul, Nat.mul_comm (q*h)] at this
  rw [Nat.log_pow (by decide : 1 < 2)]
  have e : Nat.log 2 N ≤ 5*(q*h) := (Nat.log_mono_right (b := 2) x).trans
    (Nat.log_pow (by decide) _).le
  apply (Nat.mul_le_mul_left (10*b*k+4) e).trans
  have low := (g.ph.trans g.pn).trans (Nat.le_mul_of_pos_left N hb)
  linarith only [Nat.mul_le_mul_left (q*b) g.small, Nat.mul_le_mul_left q low,
    Nat.zero_le (q*b*N)]

theorem geometry {H : ℕ} (hq : 2 ≤ q) (hh : 32 ≤ H) (scale : 32*q*G ≤ H)
    (defG : G = 2^(4*q)) (big : G^H ≤ N) (defh : h = Nat.log G N)
    (defk : k = 3*N/h+1) (defP : P = 2^(q*h)) :
    H ≤ h ∧ Range N q h k P G := by
  have pg : 1 < G := by
    have he := Nat.lt_two_pow_self (n := 4*q)
    omega
  have pn : 0 < N := lt_of_lt_of_le (Nat.pow_pos (by omega : 0 < G)) big
  have bound : H ≤ h := by rw [defh]; exact Nat.le_log_of_pow_le pg big
  have eq : G^h = P^4 := by
    rw [defG, defP, ← pow_mul, ← pow_mul]
    congr 1
    ring
  have lo : P^4 ≤ N := by rw [← eq, defh]; exact Nat.pow_log_le_self _ pn.ne'
  have hi : N ≤ G*P^4 := by
    rw [← eq, Nat.mul_comm, ← pow_succ, defh]
    exact (Nat.lt_pow_succ_log_self pg _).le
  exact ⟨bound, parameters hq (hh.trans bound) (scale.trans bound)
    pg.le defP lo hi defk⟩

/-- Constants chosen before the input graph. T depends only on the
permitted polynomial exponent. J is the inverse soundness. -/
structure Fixed (A b t J q : ℕ) : Prop where
  a : 1 ≤ A
  j : 1 ≤ J
  bpos : 1 ≤ b
  sample : 8*A*b ≤ t
  groups : 7*q ≤ t
  lists : 16*t*4^q ≤ 2^b
  factor : ∃ z, t = J*z ∧ 8*q ≤ z

variable {A J : ℕ}

theorem constants (ha : 1 ≤ A) (hj : 1 ≤ J) (hq : 2 ≤ q) :
    ∃ b t, Fixed A b t J q := by
  let b := 32 + 512*A*q*J^2*4^q
  let z := 32*A*b*q*J
  let t := J*z
  have hb : 32 ≤ b := Nat.le_add_right _ _
  have pb : 1 ≤ b := by omega
  have hq1 : 1 ≤ q := by omega
  have hz : 8*q ≤ z := by
    have h := Nat.mul_le_mul (Nat.mul_le_mul ha pb) hj
    have hm : 1 ≤ A*b*J := h
    dsimp [z]
    linarith only [Nat.mul_le_mul_left q hm, hq1]
  have ht : 8*A*b ≤ t := by
    have hi : 1 ≤ q*J^2 := Nat.mul_le_mul hq1 (Nat.one_le_pow _ _ hj)
    dsimp [t, z]
    linarith only [Nat.mul_le_mul_left (A*b) hi, Nat.zero_le (A*b)]
  have rq : 7*q ≤ t := le_trans (by omega : 7*q ≤ z) (Nat.le_mul_of_pos_left _ hj)
  refine ⟨b, t, ha, hj, pb, ht, rq, ?_, z, rfl, hz⟩
  have b2 := (Nat.pow_le_pow_right pb (by decide : (2:ℕ) ≤ 5)).trans (five hb)
  have hl : 512*A*q*J^2*4^q ≤ b := Nat.le_add_left _ _
  apply le_trans _ b2
  dsimp [t, z]
  linarith only [Nat.mul_le_mul_left b hl]

theorem Range.heavy (g : Range N q h k P G) (A t : ℕ) :
    8*(A*k)*(16*t*h) ≤ N*4*t*(128*A) := by
  linarith only [Nat.mul_le_mul_left (128*A*t) g.small]

theorem Range.price (g : Range N q h k P G) (sample : 8*A*b ≤ t) :
    8*(A*k*b)*h ≤ N*4*t := by
  linarith only [Nat.mul_le_mul sample g.small]

theorem Range.exceptions (g : Range N q h k P G) (limit : 64*A*b*4^q ≤ h) (t : ℕ) :
    4*(A*k*b)*(16*t*h*4^q) ≤ N*4*t*h := by
  linarith only [Nat.mul_le_mul_left t (Nat.mul_le_mul limit g.small)]

/-- All inequalities for the same number N*4*t of draws, uniform
dimension n, and output exponent r. Only q and r affect the constants. -/
structure Margins (N q r b t k h u B p W D n v : ℕ) : Prop where
  big : 0 < N
  positive : 0 < N*4*t
  scale : 0 < h
  bits : 0 < b
  partition : 3*N ≤ k*h
  values : N*4*t = 32*(128*(32*(r+1)))^2*4*u
  groupsTail : 24*k ≤ 2^(h*t)
  labelsTail : 24*q^(3*N) ≤ 2^u
  budget : 8*(32*(r+1)*k)*(16*t*h) ≤ N*4*t*(128*(32*(r+1)))
  capacity : k*q^h*2^b ≤ p*B
  rare : 2*(N*4*t*4^q) ≤ 2^B
  room : 16*t*h*4^q ≤ 2^b*h
  width : (8*b+B)*(2*q^h)+B ≤ W
  mark : D ≤ 32*(r+1)*k*b
  cost : 8*D*h ≤ N*4*t
  allow : 4*D*(16*t*h*4^q) ≤ N*4*t*h
  space : k*q^h*(8*b) + (N*4*t*4^q*B + (k*q^h*2^b)^2) + 1 ≤ n
  fit : 2*(2^(8*b*k+k)*(1+W*(1+2*q^h*2^(8*b))^h)^(p*h)) ≤ n
  clock : 4*n^r ≤ 2^D
  precision : 256*4*2^W < n
  steps : n = 16*v
  binary : ∃ e, n = 2^e
  bound : Nat.log 2 n * Nat.log 2 N ≤ 400*q*b*N

theorem Range.margins (g : Range N q h k P G)
    (f : Fixed (32*(r+1)) b t (32*(128*(32*(r+1)))^2) q)
    (colors : 2^b ≤ h) (block : 8*b ≤ h) (resource : 8*t*4^q ≤ h)
    (limit : 64*(32*(r+1))*b*4^q ≤ h) :
    ∃ u B p W D n v, Margins N q r b t k h u B p W D n v := by
  obtain ⟨z, hz, enough⟩ := f.factor
  have pn : 0 < N := (lt_of_lt_of_le (by decide : 0 < 32) g.hp).trans_le g.pn
  have pt : 0 < t := lt_of_lt_of_le
    (Nat.mul_pos (by decide) (lt_of_lt_of_le (by decide : 0 < 2) g.hq)) f.groups
  have ph : 0 < h := lt_of_lt_of_le (by decide : 0 < 32) g.hh
  refine ⟨z*N, P^2, 4*G*P^3, 5*P^3, 32*(r+1)*k*b, 2^(10*b*k+4), 2^(10*b*k),
    pn, Nat.mul_pos (Nat.mul_pos pn (by decide)) pt, ph, f.bpos, g.size, ?_,
    g.groups_tail f.groups, g.labels_tail (Nat.mul_le_mul_right N enough),
    g.heavy _ _, g.slots colors, g.rarity resource, ?_, g.width block, le_rfl,
    g.price f.sample, g.exceptions limit t, (g.raw colors block resource).trans (g.binary f.bpos),
    g.fit f.bpos block, g.clock f.bpos r, g.precision f.bpos, ?_, ⟨_, rfl⟩, g.rate f.bpos⟩
  · rw [hz]
    ring
  · linarith only [Nat.mul_le_mul_right h f.lists]
  rw [pow_add, Nat.mul_comm]
  rfl

theorem scaling (q r : ℕ) (hq : 2 ≤ q) :
    ∃ b t N₀ : ℕ, 0 < b ∧ 0 < t ∧ 0 < N₀ ∧ ∀ N, N₀ ≤ N →
      ∃ k h u B p W D n v, Margins N q r b t k h u B p W D n v := by
  let A := 32*(r+1)
  have ha : 1 ≤ A := by unfold A; omega
  have hj : 1 ≤ 32*(128*A)^2 :=
    Nat.mul_pos (by decide) (Nat.pow_pos (Nat.mul_pos (by decide) ha))
  obtain ⟨b, t, f⟩ := constants ha hj hq
  let G := 2^(4*q)
  let H := 32 + 32*q*G + 2^b + 8*b + 8*t*4^q + 64*A*b*4^q
  have pt : 0 < t := lt_of_lt_of_le (Nat.mul_pos (by decide) (by omega : 0 < q)) f.groups
  refine ⟨b, t, G^H, f.bpos, pt, Nat.pow_pos (Nat.pow_pos (by decide)), ?_⟩
  intro N low
  let h := Nat.log G N
  let k := 3*N/h + 1
  let P := 2^(q*h)
  have ne : 1 ≤ 2^b := Nat.one_le_pow _ _ (by decide)
  obtain ⟨hh, g⟩ := geometry (N := N) (G := G) (H := H) (k := k) (h := h) (P := P)
    hq (by unfold H; omega) (by unfold H; omega) rfl low rfl rfl rfl
  unfold H A at hh
  refine ⟨k, h, g.margins f ?_ ?_ ?_ ?_⟩
  all_goals omega

end UniformBarrier.Bounds
