import Sharp

/-!
The fourteen length-37 margin pairs. A decimal digit d, with units
digit indexed by zero, represents 2d-9. The second number stores the
37 correlation residues as ternary digits. Neither the orbit census
nor the exclusion of the smaller masses is part of this module.
-/
namespace Legendre.EightMargins
open Finset
set_option maxRecDepth 40000
set_option maxHeartbeats 12000000

abbrev N := ZMod 37
abbrev Record := ℕ × ℕ
def pairs : List (Record × Record) := [
  ((5652745454455553244431744355865723556, 437645741760449880),
   (5652745454455553355531744355865723543, 219249904339751630)),
  ((5834185457555334465455656334354244365, 321134677100525438),
   (5844185457556335465455656334364243353, 185595161457830340)),
  ((2454445432755335454256356254616568676, 425225798757473642),
   (2455445432755435554256356254626567664, 249994164297862200)),
  ((7345452422285554464456424746447556355, 171477645878990245),
   (7355452422385654464456425746447456343, 337166228495400757)),
  ((4454763427234536656338556543645642246, 198074467412934350),
   (4454763427244636656348556543545643234, 326959346976618480)),
  ((5332324753356626467474555345437245558, 427797835356139658),
   (5433424753366626466474555345437245546, 247596579610089888)),
  ((3337363566356646243246426444454366595, 224603769341197308),
   (3347364566356645343246426444554366583, 448968222013052294)),
  ((6744345544545682266465573443542525265, 174293846642891533),
   (6744345544645672266476573444542525253, 348563843503333225)),
  ((5556251464645544136625664756544635534, 330466975786159693),
   (4656251464645545136625664756644645522, 193972016688262789)),
  ((5644334232666355463662755642554484437, 271051372591731518),
   (5644334333666356463663755642454484326, 385821114271952496)),
  ((7655425135535524376434556445555348266, 260292245415839400),
   (7655435135545524376435556544555348155, 364862159941653602)),
  ((4735746464443543226545734255664456562, 21321850585096262),
   (4745846464443543226545834264664456451, 37015131422620152)),
  ((5565536496425322662633734455553554644, 62397764253043706),
   (5565546496425322662634634455554555533, 106257701019550140)),
  ((6546426534256542424275744665654536427, 434048320046752692),
   (6546426544266542434275744665645535416, 217058618758553942))]

def dig (a i : ℕ) := (a / 10^i) % 10
def entry (a : ℕ) (i : N) : ℤ := 2 * (dig a i.val : ℤ) - 9
def ac (a s : ℕ) := Sharp.tally (fun i => dig a i * dig a ((i+s)%37)) 37
def tab (r : Record) (s : N) := (r.2 / 3^s.val) % 3

theorem sum_eq (f : ℕ → ℕ) : (Sharp.tally f 37 : ℤ) = ∑ i : N, (f i.val : ℤ) := by
  rw [Sharp.tally_spec, Nat.cast_sum]
  refine sum_bij' (fun i _ => (i : N)) (fun i _ => i.val)
    (by simp) (fun i _ => mem_range.mpr i.val_lt) ?_ ?_ ?_
  · intro i hi
    change (i : N).val = i
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (mem_range.mp hi)]
  · intro i _
    exact ZMod.natCast_zmod_val i
  · intro i hi
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (mem_range.mp hi)]

theorem identity {a : ℕ} (h : Sharp.tally (dig a) 37 = 167) (s : N) :
    corr (entry a) s = 4*(ac a s.val : ℤ) - 3015 := by
  let f : N → ℤ := fun i => dig a i.val
  have ha : ∑ i, f i = 167 := by
    change ∑ i : N, (dig a i.val : ℤ) = 167
    rw [← sum_eq, h]
    norm_num
  have hb : ∑ i, f (i+s) = 167 := (Equiv.sum_comp (Equiv.addRight s) f).trans ha
  have hc : (ac a s.val : ℤ) = ∑ i, f i * f (i+s) := by
    unfold ac
    rw [sum_eq]
    apply sum_congr rfl
    intro i _
    simp only [f, Nat.cast_mul, ZMod.val_add]
  have h₀ : corr (entry a) s =
      ∑ i, (4*(f i*f (i+s)) - 18*f i - 18*f (i+s) + 81) := by
    apply sum_congr rfl
    intro i _
    dsimp [entry, f]
    ring
  rw [h₀, sum_add_distrib, sum_sub_distrib, sum_sub_distrib, ← mul_sum,
      ← mul_sum, ← mul_sum, ha, hb, ← hc]
  simp only [sum_const, card_univ, ZMod.card, nsmul_eq_mul]
  ring

def valid (a : Record) : Bool :=
  decide (Sharp.tally (dig a.1) 37 = 167) &&
  (List.range 37).all (fun i => decide (ac a.1 i % 3 = a.2 / 3^i % 3))

def residue (a : Record) (i : ℕ) := a.2 / 3^i % 3
def matchOn (a b : Record) (u : ℕ) : Bool :=
  [0,1,2,3,4,5].all (fun j => decide (residue a j = residue b ((u*j)%37)))

def passed (a b : Record) : Bool :=
  valid a && valid b &&
  (List.range 37).all (fun u =>
    u == 0 || ((!matchOn a b u) &&
       ((u == 1 || u == 36) || !(matchOn a a u || matchOn b b u))))

theorem residues {a : Record} (h : valid a = true) (s : N) :
    corr (entry a.1) s % 3 = (tab a s : ℤ) := by
  simp only [valid, Bool.and_eq_true] at h
  obtain ⟨p,q⟩ := h
  have z := of_decide_eq_true (List.all_eq_true.mp q s.val (List.mem_range.mpr s.val_lt))
  rw [identity (of_decide_eq_true p)]
  unfold tab
  rw [← z]
  omega

theorem to_match {a b : Record} (ha : valid a = true) (hb : valid b = true)
    {u : N} (h : ∀ i, corr (entry a.1) i % 3 = corr (entry b.1) (u*i) % 3) :
    matchOn a b u.val = true := by
  apply List.all_eq_true.mpr
  intro j hj
  apply decide_eq_true
  have e := h (j : N)
  have hj' : j < 37 := by simp at hj; omega
  have v : (j:N).val = j := by rw [ZMod.val_natCast, Nat.mod_eq_of_lt hj']
  rw [residues ha,residues hb] at e
  have t := Int.ofNat_inj.mp e
  unfold tab at t
  rw [ZMod.val_mul,v] at t
  exact t

theorem extract_result (l : List (Record × Record))
    (h : l.all (fun p => passed p.1 p.2) = true) {a b : Record} (p : (a,b) ∈ l) :
    passed a b = true := by
  rw [List.all_eq_true] at h
  exact h (a,b) p

theorem separate_of_test {a b : Record} (h : passed a b = true) {u : N} (hu : u ≠ 0) :
    ((∀ i, corr (entry a.1) i % 3 = corr (entry a.1) (u*i) % 3) → u=1 ∨ u= -1) ∧
    ((∀ i, corr (entry b.1) i % 3 = corr (entry b.1) (u*i) % 3) → u=1 ∨ u= -1) ∧
    ¬ (∀ i, corr (entry a.1) i % 3 = corr (entry b.1) (u*i) % 3) := by
  simp only [passed, Bool.and_eq_true] at h
  obtain ⟨⟨ha,hb⟩,f⟩ := h
  have hv : u.val ≠ 0 := fun e => hu (by simpa [e] using (ZMod.natCast_zmod_val u).symm)
  have good := List.all_eq_true.mp f u.val (List.mem_range.mpr u.val_lt)
  simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, hv,
    false_or] at good
  have cast (e : u.val=1 ∨ u.val=36) : u=1 ∨ u= -1 := by
    have t : u = (u.val : N) := (ZMod.natCast_zmod_val u).symm
    rcases e with a|a
    · rw [a] at t
      exact .inl (by simpa using t)
    · rw [a] at t
      exact .inr (t.trans (by decide))
  obtain ⟨cross,stays⟩ := good
  refine ⟨?_, ?_, ?_⟩
  · intro k
    apply cast
    have test := to_match ha ha k
    simpa [test] using stays
  · intro k
    apply cast
    have test := to_match hb hb k
    simpa [test] using stays
  · intro k
    have test := to_match ha hb k
    simp [test] at cross

end Legendre.EightMargins
