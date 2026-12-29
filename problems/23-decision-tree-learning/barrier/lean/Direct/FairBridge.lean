import Direct.FairCompare
import Direct.FairBudget

/-! Feed the cell names and parity to the actual block scan.
For each nonempty row pair, compile a comparison and three possible
corrections to a single ordinary Boolean tree. The empty row pair
uses exactly the signed target of the uniform lower bound. -/
open UniformBarrier Direct.UniformCost Direct.UniformCost.Width Direct.Omission
noncomputable section
namespace Direct.Read
set_option maxHeartbeats 2600000
set_option synthInstance.maxSize 8000

variable {I : Type} {d e : ℕ}

theorem patch (p : Input I → Bool) (h : Can I p d) (a : Bool)
    {f : Input I → Bool} (t : Can I f e) :
    Can I (fun x => if p x then a else f x) (d+e) :=
  Can.bind (v := fun b x => if b then a else f x) h (fun b => by
    cases b
    · exact t
    exact Can.const _ _)

theorem withSign {f : Input I → Bool} (t : Can I f d) :
    Can (Option I) (signed f) (d+1) :=
  Can.bind (v := fun b x => xor (x none) b) (t.reindex some)
    (fun b => (Can.read none).map (fun s => xor s b))

def plain (j k r : ℕ) (l : Blocks) (x : Input (Coord j k r)) : Bool :=
  (go (addr x) (Width.empty j k r x) l).bit

def label (j k r : ℕ) (l : Blocks) := signed (plain j k r l)

def heightCap (j k r : ℕ) := 4*(r*width j k) + r*5^(j+1) + 1

theorem fixed_value (j k r : ℕ) (l : Blocks) (t : ℕ) :
    ∃ b, ∀ x : Input (Coord j k r), addr x = t → plain j k r l x = b := by
  by_cases hit : ∃ x : Input (Coord j k r), addr x = t
  · obtain ⟨y,hy⟩ := hit
    refine ⟨plain j k r l y,?_⟩
    intro x hx
    have eq := hx.trans hy.symm
    rw [plain,determines x y eq,eq]
    rfl
  exact ⟨false,fun x h => (hit ⟨x,h⟩).elim⟩

theorem small_plan (j k r : ℕ) (l : Blocks) (active : ¬Omission.empty l) :
    Can (Domain j k r) (label j k r l) (heightCap j k r) := by
  obtain ⟨C,J,K,v,base⟩ := exceptions l active
  obtain ⟨c,hc⟩ := fixed_value j k r l C
  obtain ⟨a,ha⟩ := fixed_value j k r l J
  obtain ⟨b,hb⟩ := fixed_value j k r l K
  have h := (compare_with j k r C).map (fun h => if h then v else false)
  have p := patch _ (equal j k r C) c
    (patch _ (equal j k r J) a (patch _ (equal j k r K) b h))
  have price : heightCap j k r = r*width j k + (r*width j k +
      (r*width j k + r*(width j k + 5^(j+1)))) + 1 := by unfold heightCap; ring
  rw [price,label]
  apply withSign
  convert p using 1
  funext x
  simp only [decide_eq_true_eq]
  split
  · exact hc x (by assumption)
  split
  · exact ha x (by assumption)
  split
  · exact hb x (by assumption)
  exact base (addr x) (by assumption) (by assumption) (by assumption) _

theorem yes_tree (j k r : ℕ) (l : Blocks) (active : ¬Omission.empty l) :
    ∃ T : UniformBarrier.Tree (Domain j k r),
      (height T ≤ heightCap j k r ∧ T.leaves ≤ 2^heightCap j k r) ∧
      ∀ x, T.run x = label j k r l x :=
  (small_plan j k r l active).tree

theorem empty_bound (j k r : ℕ) (hk : 0 < k) (hr : 0 < r)
    (l : Blocks) (off : Omission.empty l) (T : DTree (Domain j k r)) :
    2^(r*k*9^(j+1) * (Fintype.card (Input (Domain j k r)) -
      2 * miss (label j k r l) T)) ≤
    T.leaves ^ (Fintype.card (Input (Domain j k r)) * 2^(j+1)) := by
  have same : plain j k r l = Width.empty j k r := funext fun _ => zero _ off _ _
  rw [label,same]
  exact volume_bound j k r hk hr T

theorem balanced (j k r : ℕ) (l : Blocks) (x : Input (Coord j k r)) :
    label j k r l (Option.elim · false x) ≠ label j k r l (Option.elim · true x) := by
  change xor false (plain j k r l x) ≠ xor true (plain j k r l x)
  cases plain j k r l x <;> decide

theorem dimensions (j k r : ℕ) :
    Fintype.card (Domain j k r) = 1 + k*r*12^(j+1) := by
  simp only [Domain,Coord,Fintype.card_option,Fintype.card_prod,Fintype.card_fin,
    dimension]
  ring

end Direct.Read
