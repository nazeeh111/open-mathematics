import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! Coverage of the twenty lower row bounds after adding a static
threshold with probability 1/100. The second test uses upper bounds
at a single adverse Bernoulli layer. The integer inputs are compared
with the nine-row tree in four.py. -/
namespace Prophet58.StaticTable
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 10000

abbrev Table := List (ℕ × ℕ)

def lower : Table :=
  [(278274752,759424917), (20002368,192183957),
   (27948067,100230583), (14471298,86090794),
   (18981981,28281650), (64868441,143570501),
   (122702923,122702923), (229911493,357701145),
   (121466697,240575082), (37131321,132022534),
   (20579997,121466697), (23820292,35028272),
   (90257757,198775655), (168380837,168380837),
   (59668850,75178768), (152845554,242557399),
   (11771485,16348549), (70782017,152845554),
   (125383836,125383836), (300155372,300155372)]

def upper : Table :=
  [(278274754,759424918), (20002369,192183959),
   (27948068,100230585), (14471300,86090796),
   (18981982,28281652), (64868443,143570504),
   (122702927,122702927), (229911496,357701148),
   (121466701,240575083), (37131323,132022539),
   (20580000,121466701), (23820293,35028277),
   (90257760,198775662), (168380844,168380844),
   (59668852,75178772), (152845557,242557404),
   (11771486,16348551), (70782019,152845557),
   (125383840,125383840), (300155380,300155380)]

def scale99 (p : ℕ × ℕ) := (99*p.1, 99*p.2)

def policy : Table := (771200000,3856000000) :: lower.map scale99
def trial : Table := (662018420,3894226000) :: upper.map scale99

def profile (q : ℝ) : Table → ℝ
  | [] => 0
  | (a,b) :: r => min (a:ℝ) (b*q) + profile q r

def number (d j : ℕ) : Table → ℕ
  | [] => 0
  | (a,b) :: r => min (a*d) (b*j) + number d j r

def prophet (q : ℝ) := 4*q-4*q^3+2*q^4

theorem number_eq (d j : ℕ) (r : Table) (hd : 0 < (d:ℝ)) :
    (number d j r : ℝ) = (d:ℝ)*profile ((j:ℝ)/d) r := by
  induction r with
  | nil => simp [number,profile]
  | cons p r ih =>
    obtain ⟨a,b⟩ := p
    rw [number,Nat.cast_add,profile,mul_add,ih,Nat.cast_min,Nat.cast_mul,Nat.cast_mul,
      mul_min_of_nonneg _ _ hd.le]
    rw [mul_comm (d:ℝ) (a:ℝ),mul_left_comm (d:ℝ) (b:ℝ), mul_div_cancel₀ _ hd.ne']

theorem chord (r : Table) {l u q : ℝ} (hl : l ≤ q) (hu : q ≤ u) :
    (u-q)*profile l r+(q-l)*profile u r ≤ (u-l)*profile q r := by
  induction r with
  | nil => simp [profile]
  | cons p r ih =>
    obtain ⟨a,b⟩ := p
    simp only [profile]
    have left := sub_nonneg.mpr hl
    have right := sub_nonneg.mpr hu
    rcases le_total (a:ℝ) (b*q) with e|e
    · rw [min_eq_left e]
      linarith only [ih,
        mul_le_mul_of_nonneg_left (min_le_left (a:ℝ) (b*l)) right,
        mul_le_mul_of_nonneg_left (min_le_left (a:ℝ) (b*u)) left]
    rw [min_eq_right e]
    linarith only [ih,
      mul_le_mul_of_nonneg_left (min_le_right (a:ℝ) (b*l)) right,
      mul_le_mul_of_nonneg_left (min_le_right (a:ℝ) (b*u)) left]

def line (t q : ℝ) := prophet t + (q-t)*(4-12*t^2+8*t^3)

theorem support {q t : ℝ} (hq : 0 ≤ q) (uq : q ≤ 1) (ht : 0 ≤ t) (ut : t ≤ 1) :
    prophet q ≤ line t q := by
  rw [← sub_nonneg, show line t q - prophet q =
    2*(q-t)^2*(q*(1-q)+q*(1-t)+t*(1-q)+3*t*(1-t)) by unfold line prophet; ring]
  have a := sub_nonneg.mpr uq
  have b := sub_nonneg.mpr ut
  positivity

def site (i : ℕ) := if i < 10 then 0 else 2*i+1

def check (i j : ℕ) : Prop :=
  let t := site i
  90036000000*(4*j*200^3 + 8*t^3*j + 8*t^3*200) ≤
    number 200 j policy*200^3 + 90036000000*(12*t^2*j*200 + 6*t^4)

instance (i j : ℕ) : Decidable (check i j) := by unfold check; infer_instance

theorem grid : (List.range 100).all (fun i =>
    decide (check i (2*i)) && decide (check i (2*i+2))) = true := by
  decide +kernel

theorem endpoint {i j : ℕ} (h : check i j) :
    90036000000 * line ((site i:ℝ)/200) ((j:ℝ)/200) ≤ profile ((j:ℝ)/200) policy := by
  have t : (90036000000:ℝ)*(4*j*200^3 + 8*(site i:ℝ)^3*j + 8*(site i:ℝ)^3*200) ≤
      (number 200 j policy:ℝ)*200^3 +
      90036000000*(12*(site i:ℝ)^2*j*200 + 6*(site i:ℝ)^4) := by
    unfold check at h
    dsimp only at h
    exact_mod_cast h
  rw [number_eq 200 j policy (by norm_num)] at t
  norm_num only [Nat.cast_ofNat] at t
  unfold line prophet
  linarith only [t]

theorem cover {q : ℝ} (hq : 0 ≤ q) (uq : q ≤ 1) :
    90036000000 * prophet q ≤ profile q policy := by
  have locate (n : ℕ) (hn : 0 < n) (e : q ≤ (n:ℝ)/100) :
      ∃ i : ℕ, i < n ∧ (i:ℝ)/100 ≤ q ∧ q ≤ ((i:ℝ)+1)/100 := by
    induction n with
    | zero => omega
    | succ n ih =>
      rw [Nat.cast_succ] at e
      rcases le_total ((n:ℝ)/100) q with h|h
      · exact ⟨n,by omega,h,e⟩
      by_cases p : n = 0
      · subst n
        exact ⟨0,by decide,by simpa using hq,e⟩
      obtain ⟨i,hi,u,v⟩ := ih (by omega) h
      exact ⟨i,by omega,u,v⟩
  obtain ⟨i,hi,l,u⟩ := locate 100 (by decide) (by norm_num; exact uq)
  have tests := (List.all_eq_true.mp grid) i (List.mem_range.mpr hi)
  rw [Bool.and_eq_true] at tests
  have a := endpoint (of_decide_eq_true tests.1)
  have b := endpoint (of_decide_eq_true tests.2)
  push_cast at a b
  rw [show 2*(i:ℝ)/200 = (i:ℝ)/100 by ring] at a
  rw [show (2*(i:ℝ)+2)/200 = ((i:ℝ)+1)/100 by ring] at b
  have ht : site i ≤ 200 := by unfold site; split <;> omega
  have htr : (site i:ℝ) ≤ 200 := by exact_mod_cast ht
  have h := support hq uq (by positivity : 0 ≤ (site i:ℝ)/200) (by linarith only [htr])
  refine (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 90036000000)).trans ?_
  have ca := mul_le_mul_of_nonneg_left a (sub_nonneg.mpr u)
  have cb := mul_le_mul_of_nonneg_left b (sub_nonneg.mpr l)
  have cc := chord policy l u
  unfold line at ca cb ⊢
  linarith only [ca,cb,cc]

theorem witness : profile (541/2500) trial < 90000000000 * prophet (541/2500) := by
  have r : number 2500 541 trial * 2500^3 + 90000000000*4*541^3*2500 <
      90000000000*(4*541*2500^3 + 2*541^4) := by decide +kernel
  have p : (number 2500 541 trial:ℝ) * 2500^3 + 90000000000*4*541^3*2500 <
      90000000000*(4*541*2500^3 + 2*541^4) := by exact_mod_cast r
  rw [number_eq 2500 541 trial (by norm_num)] at p
  norm_num only [Nat.cast_ofNat] at p
  unfold prophet
  linarith only [p]

theorem guarantees :
    (∀ q ∈ Set.Icc (0:ℝ) 1, (90036/100000) * prophet q ≤ profile q policy / 10^11) ∧
      profile (541/2500) trial / 10^11 < 9/10 * prophet (541/2500) := by
  exact ⟨fun q h => by linarith only [cover h.1 h.2], by linarith only [witness]⟩

end
end Prophet58.StaticTable

#print axioms Prophet58.StaticTable.number_eq
#print axioms Prophet58.StaticTable.chord
#print axioms Prophet58.StaticTable.support
#print axioms Prophet58.StaticTable.grid
#print axioms Prophet58.StaticTable.endpoint
#print axioms Prophet58.StaticTable.cover
#print axioms Prophet58.StaticTable.witness
#print axioms Prophet58.StaticTable.guarantees
