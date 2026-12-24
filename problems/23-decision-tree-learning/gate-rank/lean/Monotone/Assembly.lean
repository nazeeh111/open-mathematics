import Monotone.Color
import Monotone.Uniform

/-! Combinatorial assembly with an arity-independent rank factor.
The local alternatives are explicit assumptions of this module. -/
namespace CubeTree
open Tree

def slack (r : ℕ) := if r = 0 then 0 else if r = 1 then 1 else 7*(r-1)-2
def budget (r s : ℕ) := 7*(r-1)-5+s

lemma slack_inc {a b : ℕ} (le : a ≤ b) : slack a ≤ slack b := by
  unfold slack
  split_ifs <;> omega

lemma slack_strict {a b : ℕ} (le : a < b) : slack a < slack b := by
  unfold slack
  split_ifs <;> omega

/-- A single continuing route, with constant exits. -/
inductive Trail {I : Type} (h : Tree I) : Tree I → Prop
| same : Trail h h
| left {a i b} : Trail h a → Trail h (.ask i a (.leaf b))
| right {a i b} : Trail h a → Trail h (.ask i (.leaf b) a)

theorem trail_bound {I : Type} {h t : Tree I} (p : Trail h t) :
    t.rank ≤ max h.rank 1 := by
  induction p with
  | same => omega
  | left _ ih => rw [rank,rank]; unfold fork; split <;> omega
  | right _ ih => rw [rank,rank]; unfold fork; split <;> omega

/-- The index t is the weighted rank of a comparison subtree. Its output
argument is an ordinary, fully expanded tree on the original coordinates.
The final two constructors distinguish the two critical cases. -/
inductive Assembly {I : Type} (r s : ℕ) : ℕ → Tree I → Prop
| stop (b : Bool) : Assembly r s 0 (.leaf b)
| probe {a b : Tree I} {u v : ℕ} (i : I) :
    Assembly r s u a → Assembly r s v b →
    Assembly r s (fork u v) (.ask i a b)
| heavy {a b h : Tree I} {u v w k : ℕ} :
    0 < w → k ≤ 2 → h.rank ≤ budget (w+1) k →
    Assembly r s u a → Assembly r s v b →
    (w + fork u v < r ∨ 2 ≤ fork u v) →
    Assembly r s (w + fork u v) (h.plug a b)
| increased {a b h : Tree I} {u v w k : ℕ} :
    w+1 = r → k < s → h.rank ≤ budget (w+1) k →
    Assembly r s u a → Assembly r s v b → fork u v = 1 →
    Assembly r s (w+1) (h.plug a b)
| continueOnly {h t : Tree I} {k : ℕ} :
    k ≤ s → h.rank ≤ budget r k → Trail h t → Assembly r s r t

variable {I : Type} {r s u : ℕ} {t : Tree I}

lemma below_budget {a : ℕ} (hr : 2 ≤ r) (h : a < r) : slack a < budget r s := by
  unfold slack budget
  split_ifs <;> omega

lemma room (hr : 2 ≤ r) (hs : s ≤ 2) : budget r s ≤ slack r := by
  unfold slack budget
  split_ifs <;> omega

lemma normal {a : ℕ} (h : 2 ≤ a) : slack a = 7*(a-1)-2 := by
  unfold slack; split_ifs <;> omega

lemma bill {w k y b : ℕ} (hw : 0 < w) (hk : k ≤ 2) (bpos : 0 < b)
    (reg : w+b < r ∨ 2 ≤ b) (pr : y ≤ budget (w+1) k + slack b) :
    y ≤ slack (w+b) ∧ (w+b = r → y ≤ budget r s) := by
  rw [normal (show 2 ≤ w+b by omega)]
  unfold budget at pr ⊢
  by_cases h : b = 1
  · rw [h, show slack 1 = 1 from rfl] at pr
    omega
  · rw [normal (show 2 ≤ b by omega)] at pr
    omega

theorem assembled (hr : 2 ≤ r) (hs : s ≤ 2) (p : Assembly r s u t) (hu : u ≤ r) :
    t.rank ≤ slack u ∧ (u = r → t.rank ≤ budget r s) := by
  induction p with
  | stop => simp [rank,slack]
  | @probe a b m n i _ _ ia ib =>
    obtain ⟨l,h,st⟩ := fork_bounds m n
    obtain ⟨la,ta⟩ := ia (l.trans hu)
    obtain ⟨lb,tb⟩ := ib (h.trans hu)
    rw [rank]
    constructor
    · apply fork_limit (la.trans (slack_inc l)) (lb.trans (slack_inc h))
      exact st.imp (fun x => la.trans_lt (slack_strict x)) (fun x => lb.trans_lt (slack_strict x))
    · intro he
      have strictA (e : m < r) := la.trans_lt (below_budget (s:=s) hr e)
      have strictB (e : n < r) := lb.trans_lt (below_budget (s:=s) hr e)
      apply fork_limit
      · by_cases e : m = r
        · exact ta e
        · exact (strictA (by omega)).le
      · by_cases e : n = r
        · exact tb e
        · exact (strictB (by omega)).le
      · rw [he] at st
        exact st.imp strictA strictB
  | @heavy a b h m n w k hw hk ch _ _ reg ia ib =>
    obtain ⟨l,g,st⟩ := fork_bounds m n
    have la := (ia (by omega)).1.trans (slack_inc l)
    have lb := (ib (by omega)).1.trans (slack_inc g)
    have pr := (plug_rank h a b).trans (Nat.add_le_add ch (max_le la lb))
    have q : 0 < fork m n := by omega
    exact bill hw hk q reg pr
  | @increased a b h m n w k hw hk ch _ _ eq ia ib =>
    obtain ⟨l,g,_⟩ := fork_bounds m n
    rw [eq] at l g
    have la := (ia (by omega)).1.trans (slack_inc l)
    have lb := (ib (by omega)).1.trans (slack_inc g)
    have pr := (plug_rank h a b).trans (Nat.add_le_add ch (max_le la lb))
    have win : (h.plug a b).rank ≤ budget r s := by
      rw [hw] at pr
      rw [show slack 1 = 1 from rfl] at pr
      unfold budget at pr ⊢
      omega
    rw [hw]
    exact ⟨win.trans (room hr hs),fun _ => win⟩
  | @continueOnly h t k hk ch tr =>
    have win : t.rank ≤ budget r s := by
      have := trail_bound tr
      unfold budget at *
      omega
    exact ⟨win.trans (room hr hs),fun _ => win⟩

theorem tree_bound (hr : 2 ≤ r) (hs : s ≤ 2) (p : Assembly r s u t) (hu : u ≤ r) :
    t.rank ≤ 7*r := by
  have h := (assembled hr hs p hu).1
  unfold slack at h; split_ifs at h <;> omega

theorem ordinary [Fintype I] [DecidableEq I] (hr : 2 ≤ r) (hs : s ≤ 2)
    (p : Assembly r s u t) (hu : u ≤ r) (fresh : t.fresh)
    (d : ℕ) (f : (I → Bool) → Bool) (good : ∀ x, t.long x d = false → t.eval x = f x) :
    (t.cap d).leaves ≤ 2^d ∧
    4^d * ((t.cap d).bad f).card ≤ 3^d * 2^(7*r) * Fintype.card (I → Bool) := by
  obtain ⟨size,h⟩ := Tree.compile t d fresh f good
  exact ⟨size, h.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_right (by decide) (tree_bound hr hs p hu))))⟩

end CubeTree
