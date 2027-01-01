import MarkedRestore
import Mathlib.Data.Int.ModEq
import Mathlib.Tactic.Ring

/-! Algebra for simultaneous ranked insertions. The changes at each rank
are added as signed integers before the inverse is applied. Nothing changes
the ranks used for a later insertion. -/
namespace PalletLoading.Marked
open List

abbrev Changes := ℕ → ℤ

def spike (j : ℕ) (d : ℤ) : Changes := fun i => if j = i then d else 0

def tally : List ℕ → Changes
  | [] => fun _ => 0
  | j::q => fun i => spike j 1 i + tally q i

/-- Sum over all ranks of a word of length n, including both ends. -/
def total (f : Changes) : ℕ → ℤ
  | 0 => f 0
  | n+1 => f 0 + total (fun i => f (i+1)) n

def edits (n : ℕ) (left right : ℤ) (before after : List ℕ) : Changes :=
  fun i => spike 0 left i + spike n right i + tally before i - tally after i

def extra (w : ℕ) (inv d : ℤ) : ℕ := ((d * inv) % w).toNat

def packet (w c : ℕ) (inv d : ℤ) : Word := replicate (extra w inv d) c

def augment (w c : ℕ) (inv : ℤ) (f : Changes) : Word → Word
  | [] => packet w c inv (f 0)
  | x::u => packet w c inv (f 0) ++ x :: augment w c inv (fun i => f (i+1)) u

variable {w c h n m i r : ℕ} {inv a b : ℤ} {u v : Word} {f g : Changes}

private theorem total_add (n : ℕ) (f g : Changes) :
    total (fun j => f j + g j) n = total f n + total g n := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    rw [total,total,total,ih]
    omega

private theorem total_sub (n : ℕ) (f g : Changes) :
    total (fun j => f j - g j) n = total f n - total g n := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    rw [total,total,total,ih]
    omega

private theorem total_zero (n : ℕ) : total (fun _ => 0) n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [total,ih,add_zero]

private theorem total_spike (d : ℤ) (le : i ≤ n) :
    total (spike i d) n = d := by
  induction n generalizing i with
  | zero => rw [Nat.eq_zero_of_le_zero le,total,spike,if_pos rfl]
  | succ n ih =>
    rw [total]
    cases i with
    | zero =>
      have emp : (fun j => spike 0 d (j+1)) = (fun _ => 0) := by
        funext j
        simp [spike]
      rw [emp,total_zero,add_zero]
      simp [spike]
    | succ i =>
      have eq : (fun j => spike (i+1) d (j+1)) = spike i d := by
        funext j
        simp [spike]
      rw [eq,ih (by omega)]
      simp [spike]

def Ranked (n : ℕ) (rs : List ℕ) : Prop := ∀ r ∈ rs, r ≤ n

private theorem total_tally (ok : Ranked n u) :
    total (tally u) n = u.length := by
  induction u with
  | nil => simpa [tally] using total_zero n
  | cons j t ih =>
    obtain ⟨le,hv⟩ : j ≤ n ∧ Ranked n t := by simpa [Ranked] using ok
    rw [tally,total_add,total_spike _ le,ih hv]
    simp [add_comm]

theorem edits_total (hu : Ranked n u) (hv : Ranked n v) :
    total (edits n a b u v) n = a + b + u.length - v.length := by
  unfold edits
  rw [total_sub,total_add,total_add,total_spike _ (Nat.zero_le _),total_spike _ le_rfl,
      total_tally hu,total_tally hv]

theorem gcd_inverse (cop : h.Coprime w) :
    (h:ℤ) * Nat.gcdA h w ≡ 1 [ZMOD (w:ℤ)] := by
  apply Int.modEq_iff_dvd.mpr
  have eg := Nat.gcd_eq_gcd_ab h w
  rw [cop.gcd_eq_one] at eg
  refine ⟨Nat.gcdB h w,?_⟩
  omega

theorem extra_mod (pw : 0 < w) (inv d : ℤ) :
    (extra w inv d : ℤ) ≡ d*inv [ZMOD (w:ℤ)] := by
  unfold extra
  rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega : (w:ℤ) ≠ 0))]
  exact Int.emod_emod _ _

theorem repeat_eq {c : ℕ} (eq : (n:ℤ) ≡ ↑m [ZMOD (w:ℤ)]) :
    PhaseEquivalent w (replicate n c) (replicate m c) := by
  have em : n % w = m % w := by
    apply Int.ofNat_inj.mp
    rw [Int.ofNat_emod,Int.ofNat_emod]
    exact eq
  simpa using PhaseEquivalent.remainderCongruence w n m em [] [] c

theorem packet_add (pw : 0 < w) (a b : ℤ) :
    PhaseEquivalent w (packet w c inv (a+b))
      (packet w c inv a ++ packet w c inv b) := by
  unfold packet
  rw [replicate_append_replicate]
  apply repeat_eq
  rw [Int.natCast_add]
  apply (extra_mod pw inv (a+b)).trans
  rw [add_mul]
  exact ((extra_mod pw inv a).add (extra_mod pw inv b)).symm

/-- A persistent letter separates the insertion ranks on its two sides. -/
theorem augment_split (w c y : ℕ) (inv : ℤ) (u v : Word) (f : Changes) :
    augment w c inv f (u ++ y :: v) =
    augment w c inv f u ++ y :: augment w c inv (fun i => f (u.length+1+i)) v := by
  induction u generalizing f with
  | nil =>
    have ef : (fun i => f (0+1+i)) = (fun i => f (i+1)) := by
      funext i
      rw [add_comm,zero_add]
    rw [nil_append,length_nil,ef,augment,augment]
  | cons x u ih =>
    rw [cons_append,augment,ih,augment,append_assoc,cons_append,length_cons]
    have ef : (fun i => f (u.length+1+i+1)) = (fun i => f (u.length+1+1+i)) := by
      funext i
      congr 1
      omega
    rw [ef]

theorem augment_ext (w c : ℕ) (inv : ℤ) (agree : ∀ i ≤ u.length, f i = g i) :
    augment w c inv f u = augment w c inv g u := by
  induction u generalizing f g with
  | nil => rw [augment,augment,agree 0 le_rfl]
  | cons x u ih =>
    rw [augment,augment,agree 0 (Nat.zero_le _),ih (f:=fun i => f (i+1))
      (g:=fun i => g (i+1)) (fun i hi => agree _ (by simp [hi]))]

/-- Within a gap, no relative position of an inserted letter can matter.
The final multiplicity is fixed modulo the period by the total change. -/
theorem flat (pw : 0 < w) (c : ℕ) (inv : ℤ) (f : Changes) (n : ℕ) :
    ∃ j : ℕ, augment w c inv f (replicate n c) = replicate j c ∧
      (j:ℤ) ≡ (n:ℤ) + total f n * inv [ZMOD (w:ℤ)] := by
  induction n generalizing f with
  | zero =>
    refine ⟨extra w inv (f 0), rfl, ?_⟩
    simpa [total] using extra_mod pw inv (f 0)
  | succ n ih =>
    obtain ⟨j,eq,con⟩ := ih (fun i => f (i+1))
    refine ⟨extra w inv (f 0) + (j+1), ?_, ?_⟩
    · rw [replicate_succ,augment,eq,← replicate_succ]
      exact replicate_append_replicate
    · rw [total,Int.natCast_add,Int.natCast_add,Int.natCast_one,Int.natCast_succ]
      have e := (extra_mod pw inv (f 0)).add (con.add_right 1)
      convert e using 1
      ring

theorem gap (pw : 0 < w) (hinv : (h:ℤ) * inv ≡ 1 [ZMOD (w:ℤ)])
    (c : ℕ) (delta : ∃ j : ℤ, total f n = (h:ℤ)*((m:ℤ)-n) + (w:ℤ)*j) :
    PhaseEquivalent w (augment w c inv f (replicate n c)) (replicate m c) := by
  obtain ⟨j,eq,modj⟩ := flat pw c inv f n
  obtain ⟨z,d⟩ := delta
  rw [eq]
  apply repeat_eq
  apply modj.trans
  rw [d]
  have e : (w:ℤ)*z ≡ 0 [ZMOD (w:ℤ)] :=
    Int.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)
  have ec := (hinv.mul_right ((m:ℤ)-n)).add (e.mul_right inv)
  have dist : ((h:ℤ)*(m-n) + (w:ℤ)*z)*inv = (h:ℤ)*inv*(m-n) + (w:ℤ)*z*inv := by ring
  rw [dist]
  simpa using ec.add_left (n:ℤ)

theorem clean (pw : 0 < w) (c : ℕ) (inv a b : ℤ) (u : Word) :
    PhaseEquivalent w (augment w c inv (edits u.length a b [] []) u)
      (packet w c inv a ++ u ++ packet w c inv b) := by
  induction u generalizing a with
  | nil =>
    simp [augment,edits,tally,spike]
    exact packet_add pw _ _
  | cons x u ih =>
    have e : (fun i => edits (x::u).length a b [] [] (i+1)) = edits u.length 0 b [] [] := by
      funext i
      simp [edits,tally,spike]
    have ez : edits (x::u).length a b [] [] 0 = a := by simp [edits,tally,spike]
    have ep : packet w c inv 0 = [] := by simp [packet,extra]
    rw [augment,e,ez]
    have eq := beside (ih 0) (packet w c inv a ++ [x]) []
    simpa only [ep,nil_append,append_nil,append_assoc,singleton_append,cons_append] using eq

theorem tally_append (u v : Word) (i : ℕ) :
    tally (u++v) i = tally u i + tally v i := by
  induction u with
  | nil => simp [tally]
  | cons j u ih => simp only [cons_append,tally,ih,add_assoc]

theorem tally_above (hu : Ranked n u) (hi : n < i) : tally u i = 0 := by
  induction u with
  | nil => rfl
  | cons j t ih =>
    obtain ⟨le,hv⟩ : j ≤ n ∧ Ranked n t := by simpa [Ranked] using hu
    simp [tally,spike,show j ≠ i by omega,ih hv]

theorem tally_below (u : Word) (hi : i < n) :
    tally (u.map (n+·)) i = 0 := by
  induction u with
  | nil => rfl
  | cons j u ih => simp [tally,spike,show n+j ≠ i by omega,ih]

theorem tally_shift (u : Word) (n i : ℕ) :
    tally (u.map (n+·)) (n+i) = tally u i := by
  induction u with
  | nil => rfl
  | cons j u ih => simp [tally,ih,spike]

def fields (n : ℕ) (u v : Word) := u ++ v.map (n+1+·)

/-- Adjacent gaps separated by a persistent tile have disjoint rank ranges.
Vacancies from either face use the length of the *old* prefix. -/
theorem edits_split {p q : Word} (hu : Ranked n u) (hv : Ranked n v)
    (m : ℕ) (a b : ℤ) :
    let f := edits (n+1+m) a b (fields n u p) (fields n v q)
    (∀ i ≤ n, f i = edits n a 0 u v i) ∧
    (∀ i, f (n+1+i) = edits m 0 b p q i) := by
  dsimp only
  constructor
  · intro i hi
    simp only [edits,fields,tally_append,tally_below _ (show i < n+1 by omega)]
    simp [spike,show n+1+m ≠ i by omega]
  · intro i
    have hi : n < n+1+i := by omega
    simp only [edits,fields,tally_append,tally_above hu hi,tally_above hv hi,tally_shift]
    simp [spike,show 0 ≠ n+1+i by omega]

theorem split_insert {p q : Word} (w c y : ℕ) (inv a b : ℤ) (l r : Word)
    (hu : Ranked l.length u) (hv : Ranked l.length v) :
    augment w c inv (edits (l ++ y::r).length a b
       (fields l.length u p) (fields l.length v q)) (l ++ y::r) =
      augment w c inv (edits l.length a 0 u v) l ++
       y :: augment w c inv (edits r.length 0 b p q) r := by
  obtain ⟨e₁,e₂⟩ := edits_split (p:=p) (q:=q) hu hv r.length a b
  rw [length_append,length_cons,show l.length + (r.length+1) = l.length+1+r.length by omega,
      augment_split,augment_ext w c inv e₁,funext e₂]

end PalletLoading.Marked
