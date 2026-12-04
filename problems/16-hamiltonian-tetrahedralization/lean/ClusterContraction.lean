import Std

namespace ClusterContraction

/-- Each entry is a tagged maximal visit to a cluster. Singleton lists of
visits and paths with separate first and last visits are distinguished. -/
inductive Row (α : Type)
  | single (a : α)
  | long (first : α) (inner : List α) (last : α)

def visits {α} : Row α → List α
  | .single a => [a]
  | .long a xs b => a :: (xs ++ [b])

def interior {α} : Row α → List α
  | .single _ => []
  | .long _ xs _ => xs

private theorem inner_mem {α} {r : Row α} {v : α} (h : v ∈ interior r) : v ∈ visits r := by
  cases r <;> simp_all [visits,interior]

/-- Definition by adjacent two-vertex intervals, so an infix of a walk
remains a walk without creating any new edge. -/
def Walk {β} (edge : β → β → Prop) (p : List β) :=
  ∀ a b, ([a,b] : List β).IsInfix p → edge a b

private theorem trim {α} (r : Row α) (keep : α → Bool)
    (h : ∀ v ∈ interior r, keep v) :
    ((visits r).filter keep).IsInfix (visits r) := by
  cases r with
  | single a =>
    cases ha : keep a
    · exact ⟨[],[a],by simp [visits,ha]⟩
    · exact ⟨[],[],by simp [visits,ha]⟩
  | long a xs b =>
    have hm : xs.filter keep = xs := List.filter_eq_self.mpr h
    cases ha : keep a <;> cases hb : keep b
    · exact ⟨[a],[b],by simp [visits,ha,hb,hm]⟩
    · exact ⟨[a],[],by simp [visits,ha,hb,hm]⟩
    · exact ⟨[],[b],by simp [visits,ha,hb,hm]⟩
    · exact ⟨[],[],by simp [visits,ha,hb,hm]⟩

private theorem equal_of_short {α} {xs : List α} (short : xs.length ≤ 1) {a b : α}
    (ha : a ∈ xs) (hb : b ∈ xs) : a = b := by
  cases xs with
  | nil => simp at ha
  | cons x t =>
    cases t with
    | nil => simp_all
    | cons y rest => simp at short

/-- Each internal visit consumes two external incidences. On a cluster with
at most three available contacts the displayed load bound holds whenever
the original cover uses each external edge at most once. -/
theorem contract {α β : Type} [DecidableEq β] (label : α → β) (edge : β → β → Prop)
    (rows : List (Row α)) (distinct : (rows.flatMap visits).Nodup)
    (walks : ∀ r ∈ rows, Walk edge ((visits r).map label))
    (load : ∀ c, 2 * ((rows.flatMap interior).filter (fun x => label x == c)).length ≤ 3) :
    ∃ paths : List (List β), paths.length ≤ rows.length ∧ paths.flatten.Nodup ∧
      (∀ c, c ∈ paths.flatten ↔ ∃ v ∈ rows.flatMap visits, label v = c) ∧
      (∀ p ∈ paths, p ≠ [] ∧ Walk edge p) := by
  classical
  let all := rows.flatMap visits
  let mid := rows.flatMap interior
  have inside {x : α} (h : x ∈ mid) : x ∈ all := by
    obtain ⟨r,hr,hx⟩ := List.mem_flatMap.mp h
    exact List.mem_flatMap.mpr ⟨r,hr,inner_mem hx⟩
  let pick (c : β) := if m : ∃ a ∈ mid, label a = c then some m.choose
    else if a : ∃ v ∈ all, label v = c then some a.choose else none
  have pick_all (c : β) (hc : ∃ v ∈ all, label v = c) :
      ∃ v ∈ all, label v = c ∧ pick c = some v := by
    dsimp [pick]
    split
    · rename_i h
      exact ⟨h.choose,inside h.choose_spec.1,h.choose_spec.2,rfl⟩
    · refine ⟨hc.choose,hc.choose_spec.1,hc.choose_spec.2,?_⟩
      simp [hc]
  let keep (x : α) := decide (pick (label x) = some x)
  have keep_mid (x : α) (hx : x ∈ mid) : keep x := by
    have ex : ∃ v ∈ mid, label v = label x := ⟨x,hx,rfl⟩
    have h := load (label x)
    have bound : (mid.filter (fun v => label v == label x)).length ≤ 1 := by
      dsimp [mid]; omega
    have same : ex.choose = x := equal_of_short bound
      (List.mem_filter.mpr ⟨ex.choose_spec.1,by simp [ex.choose_spec.2]⟩)
      (List.mem_filter.mpr ⟨hx,by simp⟩)
    simp [keep,pick,dif_pos ex,same]
  let result := rows.map fun r => ((visits r).filter keep).map label
  let paths := result.filter (fun p => !p.isEmpty)
  have flat : paths.flatten = (all.filter keep).map label := by
    have remove_empty (xs : List (List β)) : (xs.filter (fun p => !p.isEmpty)).flatten = xs.flatten := by
      induction xs with
      | nil => rfl
      | cons p ps ih => cases p <;> simp [ih]
    rw [show paths.flatten = result.flatten from remove_empty result]
    dsimp [result,all]
    simp [List.flatMap_def, List.map_flatten, List.filter_flatten, List.map_map, Function.comp_def]
  refine ⟨paths, ?_, ?_, ?_, ?_⟩
  · have h : paths.length ≤ result.length := List.length_filter_le ..
    simpa [result] using h
  · rw [flat,List.Nodup,List.pairwise_map,List.pairwise_filter]
    apply distinct.imp
    intro a b ab ka kb e
    have ka' : pick (label a) = some a := ka
    have kb' : pick (label b) = some b := kb
    exact ab (Option.some.inj (ka'.symm.trans ((congrArg pick e).trans kb')))
  · intro c
    rw [flat]
    constructor
    · intro h
      obtain ⟨x, hx, eq⟩ := List.mem_map.mp h
      exact ⟨x,(List.mem_filter.mp hx).1,eq⟩
    · intro h
      obtain ⟨v,hv,e,k⟩ := pick_all c h
      exact List.mem_map.mpr ⟨v,List.mem_filter.mpr ⟨hv,by simp [keep,e,k]⟩,e⟩
  · intro p hp
    have hp' := List.mem_filter.mp hp
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hp'.1
    refine ⟨by simpa using hp'.2, ?_⟩
    obtain ⟨pre,post,eq⟩ := trim r keep (fun v hv => keep_mid v (List.mem_flatMap.mpr ⟨r,hr,hv⟩))
    have sub : (((visits r).filter keep).map label).IsInfix ((visits r).map label) :=
      ⟨pre.map label,post.map label,by simpa [List.map_append] using congrArg (List.map label) eq⟩
    exact fun a b h => walks r hr a b (h.trans sub)

private theorem inner_sublist {α} (rs : List (Row α)) :
    (rs.flatMap interior).Sublist (rs.flatMap visits) := by
  induction rs with
  | nil => exact .refl _
  | cons r rs ih =>
    have hr : (interior r).Sublist (visits r) := by
      cases r with
      | single a => exact List.nil_sublist _
      | long a xs b => exact (List.sublist_append_left xs [b]).cons a
    exact hr.append ih

private theorem four_ports : ∀ a b c d : Fin 3,
    ¬ (a ≠ b ∧ c ≠ d ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d) := by decide +kernel

/-- The load inequality follows from the actual port identifiers: each
internal visit enters and leaves on different ports and distinct visits to
the same cluster cannot reuse a port. Unused identifiers are allowed. -/
theorem load_of_three_ports {α β : Type} [DecidableEq β] (label : α → β)
    (rows : List (Row α)) (distinct : (rows.flatMap visits).Nodup)
    (enter leave : α → Fin 3)
    (different : ∀ x ∈ rows.flatMap interior, enter x ≠ leave x)
    (noReuse : ∀ x ∈ rows.flatMap interior, ∀ y ∈ rows.flatMap interior,
      label x = label y → x ≠ y →
      enter x ≠ enter y ∧ enter x ≠ leave y ∧ leave x ≠ enter y ∧ leave x ≠ leave y) :
    ∀ c, 2 * ((rows.flatMap interior).filter (fun x => label x == c)).length ≤ 3 := by
  intro c
  let m := rows.flatMap interior
  let group := m.filter (fun x => label x == c)
  have nd : group.Nodup := (distinct.sublist (inner_sublist rows)).filter _
  have data {x} (h : x ∈ group) : x ∈ m ∧ label x = c := by simpa [group] using h
  change 2 * group.length ≤ 3
  cases hg : group with
  | nil => simp
  | cons x t =>
    cases t with
    | nil => simp
    | cons y rest =>
      have hx := data (x := x) (by simp [hg])
      have hy := data (x := y) (by simp [hg])
      have ne : x ≠ y := by
        intro eq
        subst y
        simp [hg] at nd
      obtain ⟨aa,ab,ba,bb⟩ := noReuse x hx.1 y hy.1 (hx.2.trans hy.2.symm) ne
      exact False.elim (four_ports _ _ _ _ ⟨different x hx.1, different y hy.1, aa, ab, ba, bb⟩)

#print axioms load_of_three_ports
#print axioms contract

end ClusterContraction
