import Lean

/-!
Three separated ports have two fixed flank colors each. A spoke color is supplied
from its site's admissible list. The local choice problem also forbids a pair
of spokes which each match a flank at the other's site.
-/
namespace SixLists

abbrev Color := Nat
def colors : List Color := [0,1,2,3,4,5]

structure Site where
  first : Color
  second : Color
  permitted : List Color
  deriving DecidableEq

def flank (s : Site) (c : Color) : Bool :=
  c == s.first || c == s.second

def compatible (x y : Site) (a b : Color) : Bool :=
  a != b && !(flank x b && flank y a)

def fits (x y z : Site) : Bool :=
  x.permitted.any fun a => y.permitted.any fun b =>
    compatible x y a b && z.permitted.any fun c =>
      compatible y z b c && compatible z x c a

/-- All order-preserving choices of exactly k entries from a list. -/
def choices : Nat → List Color → List (List Color)
  | 0, _ => [[]]
  | _+1, [] => []
  | k+1, c::cs => (choices k cs).map (c :: ·) ++ choices (k+1) cs

theorem choices_mem {k : Nat} {allowed picked : List Color} :
    picked ∈ choices k allowed ↔ picked.Sublist allowed ∧ picked.length = k := by
  induction allowed generalizing k picked with
  | nil =>
    cases k <;> cases picked <;> simp [choices]
  | cons c cs ih =>
    cases k with
    | zero => simp [choices]; rintro rfl; exact List.nil_sublist _
    | succ k =>
      simp only [choices, List.mem_append, List.mem_map, ih]
      constructor
      · intro h
        rcases h with ⟨l,⟨hs,hl⟩,rfl⟩ | ⟨hs,hl⟩
        · exact ⟨hs.cons_cons _, by simp [hl]⟩
        · exact ⟨hs.cons _,hl⟩
      · rintro ⟨h,hl⟩
        cases h with
        | cons _ h => exact Or.inr ⟨h,hl⟩
        | cons_cons _ h =>
          exact Or.inl ⟨_,⟨h,by simpa using hl⟩,rfl⟩

def other (a b : Color) : List Color := colors.filter fun c => c != a && c != b

def sites (k : Nat) : List Site :=
  colors.flatMap fun a => (colors.filter fun b => a < b).flatMap fun b =>
    (choices k (other a b)).map fun l => ⟨a,b,l⟩

theorem sites_mem {k : Nat} {s : Site} :
    s ∈ sites k ↔ s.first ∈ colors ∧ s.second ∈ colors ∧ s.first < s.second ∧
      s.permitted.Sublist (other s.first s.second) ∧ s.permitted.length = k := by
  rcases s with ⟨a,b,l⟩
  simp [sites, List.mem_flatMap, List.mem_filter, List.mem_map, choices_mem, and_assoc]
  grind

def test (as bs cs : List Site) : Bool :=
  as.all fun x => bs.all fun y => cs.all (fits x y)

/-- The chosen names are distinct and have no reciprocal pair. -/
def Solution (x y z : Site) : Prop :=
  ∃ a ∈ x.permitted, ∃ b ∈ y.permitted, ∃ c ∈ z.permitted,
    compatible x y a b ∧ compatible y z b c ∧ compatible z x c a

private theorem liftTest {as bs cs : List Site} {x y z : Site}
    (t : test as bs cs = true) (hx : x ∈ as) (hy : y ∈ bs) (hz : z ∈ cs) :
    Solution x y z := by
  have h := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp t x hx) y hy) z hz
  simp only [fits, List.any_eq_true, Bool.and_eq_true] at h
  obtain ⟨a,ha,b,hb,hab,c,hc,hbc,hca⟩ := h
  exact ⟨a,ha,b,hb,c,hc,hab,hbc,hca⟩


/-- The first site in its own coordinates has flanks 0,1 and choices starting at 2. -/
def standard (n : Nat) : Site := ⟨0,1,([2,3,4,5] : List Nat).take n⟩

/-- Index-to-color lookup table. The first site determines the common relabeling. -/
def chart (s : Site) : List Color :=
  [s.first,s.second] ++ s.permitted ++
    colors.filter fun c => !flank s c && !s.permitted.contains c

def readColor (p : List Color) (a : Nat) := p.getD a 6

def normalize (p : List Color) (s : Site) : Site :=
  let a := p.idxOf s.first
  let b := p.idxOf s.second
  ⟨min a b, max a b, colors.filter fun c => s.permitted.contains (readColor p c)⟩

def Valid (s : Site) (n : Nat) : Prop :=
  s.first ∈ colors ∧ s.second ∈ colors ∧ s.first < s.second ∧
  s.permitted.Sublist (other s.first s.second) ∧ s.permitted.length = n
instance (s : Site) (n : Nat) : Decidable (Valid s n) := by unfold Valid; infer_instance

/-- Every normalized choice and flank test translates back to the old names. -/
private def agrees (p : List Color) (old s : Site) : Bool :=
  s.permitted.all (fun c => old.permitted.contains (readColor p c)) &&
  colors.all (fun c => flank old (readColor p c) == flank s c)

private def chartRow (n : Nat) (x : Site) : Bool :=
  let p := chart x
  decide (p.Nodup) && (p.length == 6) && (normalize p x == standard n) &&
    agrees p x (standard n)

private def normRow (p : List Color) (k : Nat) (y : Site) : Bool :=
  let s := normalize p y
  decide (Valid s k) && agrees p y s

set_option maxHeartbeats 0
set_option maxRecDepth 100000

/-- Test the normalized triples and check relabeling on individual pairs of sites. -/
private def certificate (n m k : Nat) : Bool :=
  test [standard n] (sites m) (sites k) &&
  (sites n).all fun x => chartRow n x &&
    (sites m).all (normRow (chart x) m) && (sites k).all (normRow (chart x) k)

private theorem tables : certificate 3 3 3 = true ∧ certificate 1 3 4 = true := by
  decide +kernel

private theorem color_bound {c : Color} (hc : c ∈ colors) : c < 6 := by
  match c with
  | 0 | 1 | 2 | 3 | 4 | 5 => decide
  | _+6 => simp [colors] at hc

private theorem in_colors {s : Site} {n a : Nat} (hs : s ∈ sites n)
    (ha : a ∈ s.permitted) : a ∈ colors :=
  (List.mem_filter.mp (((sites_mem.mp hs).2.2.2.1.subset) ha)).1

private theorem transfer {x y z sx sy sz : Site} {p : List Color}
    (hn : p.Nodup) (hl : p.length = 6)
    (ax : agrees p x sx) (ay : agrees p y sy) (az : agrees p z sz)
    (cx : sx.permitted ⊆ colors) (cy : sy.permitted ⊆ colors) (cz : sz.permitted ⊆ colors)
    (sol : Solution sx sy sz) : Solution x y z := by
  obtain ⟨a,ha,b,hb,c,hc,hab,hbc,hca⟩ := sol
  have mem {orig s : Site} (h : agrees p orig s) {i : Color} (hi : i ∈ s.permitted) :
      readColor p i ∈ orig.permitted :=
    List.contains_iff_mem.mp (List.all_eq_true.mp (Bool.and_eq_true_iff.mp h).1 _ hi)
  have pair {o₁ o₂ s₁ s₂ : Site} {i j : Color}
      (w₁ : agrees p o₁ s₁) (w₂ : agrees p o₂ s₂) (hi : i ∈ colors) (hj : j ∈ colors)
      (h : compatible s₁ s₂ i j) : compatible o₁ o₂ (readColor p i) (readColor p j) := by
    have e₁ := beq_iff_eq.mp (List.all_eq_true.mp (Bool.and_eq_true_iff.mp w₁).2 _ hj)
    have e₂ := beq_iff_eq.mp (List.all_eq_true.mp (Bool.and_eq_true_iff.mp w₂).2 _ hi)
    have eq : readColor p i = readColor p j ↔ i = j :=
      List.getD_inj (hl ▸ color_bound hi) (hl ▸ color_bound hj) hn
    simpa only [compatible, Bool.and_eq_true, bne_iff_ne, e₁,e₂,ne_eq,eq] using h
  exact ⟨_,mem ax ha,_,mem ay hb,_,mem az hc,pair ax ay (cx ha) (cy hb) hab,
    pair ay az (cy hb) (cz hc) hbc,pair az ax (cz hc) (cx ha) hca⟩

private theorem fromCert {n m k : Nat} (cert : certificate n m k)
    {x y z : Site} (hx : x ∈ sites n) (hy : y ∈ sites m) (hz : z ∈ sites k) :
    Solution x y z := by
  have ⟨table,hs⟩ := Bool.and_eq_true_iff.mp cert
  have ⟨hxy,hzs⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp hs x hx)
  have ⟨hchart,hys⟩ := Bool.and_eq_true_iff.mp hxy
  simp only [chartRow, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hchart
  obtain ⟨⟨⟨hn,hl⟩,_⟩,ax⟩ := hchart
  have ⟨hy',ay⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp hys y hy)
  have ⟨hz',az⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp hzs z hz)
  have hY : normalize (chart x) y ∈ sites m := sites_mem.mpr (of_decide_eq_true hy')
  have hZ : normalize (chart x) z ∈ sites k := sites_mem.mpr (of_decide_eq_true hz')
  have st : (standard n).permitted ⊆ colors := by
    intro a h
    have hm := List.mem_of_mem_take h
    simp [colors] at hm ⊢
    grind
  exact transfer hn hl ax ay az st (fun _ h => in_colors hY h) (fun _ h => in_colors hZ h)
    (liftTest table (by simp) hY hZ)

theorem three_three_three {x y z : Site}
    (hx : x ∈ sites 3) (hy : y ∈ sites 3) (hz : z ∈ sites 3) : Solution x y z :=
  fromCert tables.1 hx hy hz

theorem one_three_four {x y z : Site}
    (hx : x ∈ sites 1) (hy : y ∈ sites 3) (hz : z ∈ sites 4) : Solution x y z :=
  fromCert tables.2 hx hy hz

/-- A witness obtained from sublists remains valid when further spoke colors
are available; flank pairs are unchanged. -/
theorem enlarge {x y z : Site} {lx ly lz : List Color}
    (hx : x.permitted ⊆ lx) (hy : y.permitted ⊆ ly) (hz : z.permitted ⊆ lz)
    (sol : Solution x y z) :
    Solution {x with permitted := lx} {y with permitted := ly} {z with permitted := lz} := by
  obtain ⟨a,ha,b,hb,c,hc,hab,hbc,hca⟩ := sol
  exact ⟨a,hx ha,b,hy hb,c,hz hc,hab,hbc,hca⟩

#print axioms three_three_three
#print axioms one_three_four
end SixLists
