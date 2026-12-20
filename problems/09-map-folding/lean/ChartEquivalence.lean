import ChartWord

namespace Morgan.Wire
open ThreeRows.Bounded ThreeRows.Bounded.Bits ThreeRows.Bounded.Tableau Uniform

variable {n : Nat} (g : Chart n) (roots : List (Rule n))

abbrev Pos (f : Nat → List (Rule n)) := Fin (explicit.size (encode f))

def image (f : Nat → List (Rule n)) (j : Fin n) : Pos f :=
  ⟨j.val+1,by change _ < (encode f).size+1; rw [length]; unfold extent; omega⟩

theorem inject_rule (f : Nat → List (Rule n)) (i : Pos f) (hi : i.val ≤ n)
    (r : Rule n) (m : r ∈ f i.val) (ok : r.enabled = true)
    (recurs : ∀ j ∈ r.children, Derives (rules explicit (encode f)) (image f j)) :
    Derives (rules explicit (encode f)) i := by
  obtain ⟨a,ha,eq⟩ := List.mem_iff_getElem.mp m
  have slot_eq : slot (f i.val) a = r := by simp [slot,ha,eq]
  have bound : a < explicit.choices (encode f) := by
    have lim := le_sum (List.mem_map.mpr ⟨i.val,List.mem_range.mpr (show i.val < n+1 by omega),rfl⟩ :
      (f i.val).length ∈ (List.range (n+1)).map (fun k => (f k).length))
    change a < (encode f).size+1
    rw [length]
    unfold extent
    omega
  refine .node (List.mem_map.mpr ⟨a,List.mem_range.mpr bound,rfl⟩)
    ((enabled f _ _).mpr ⟨hi,by rw [slot_eq,ok]⟩) ?_
  intro j mj
  obtain ⟨_,_,k,mk,e⟩ := (child f _ _ _).mp (List.mem_filter.mp mj).2
  rw [slot_eq] at mk
  rw [show j = image f k from Fin.ext e]
  exact recurs _ mk

theorem original (k : Fin n) :
    family g roots (image (family g roots) k).val = g k := by
  simp [image,family,k.isLt]

theorem lift (k : Fin n) (h : Derives g k) :
    Derives (rules explicit (encode (family g roots))) (image (family g roots) k) := by
  induction h with
  | @node i r m on _ ih =>
    exact inject_rule _ _ i.isLt r (by rw [original];exact m) on ih

theorem project (i : Pos (family g roots))
    (h : Derives (rules explicit (encode (family g roots))) i) :
    ∃ r ∈ family g roots i.val, r.enabled = true ∧ ∀ k ∈ r.children, Derives g k := by
  induction h with
  | @node i r m on _ ih =>
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp m
    obtain ⟨hi,e⟩ := (enabled _ _ _).mp on
    refine ⟨_,(slot_iff _ _ e).2,e,?_⟩
    intro k mk
    have mem : image (family g roots) k ∈
        (List.finRange (explicit.size (encode (family g roots)))).filter
          (fun j => explicit.uses (encode (family g roots)) i.val a j.val) :=
      List.mem_filter.mpr ⟨List.mem_ofFn.mpr ⟨_,rfl⟩,(child _ _ _ _).mpr ⟨hi,e,k,mk,rfl⟩⟩
    obtain ⟨q,hq,hb,hs⟩ := ih _ mem
    rw [original] at hq
    exact .node hq hb hs

theorem encoded_iff :
    language explicit (encode (family g roots)) ↔ accepts g roots = true := by
  rw [accepts_iff]
  constructor
  · exact fun h => project g roots _ h
  · rintro ⟨r,m,on,children⟩
    exact inject_rule _ _ (Nat.zero_le n) r m on (fun k hk => lift g roots k (children k hk))

open Usage

def emit (b : Budget n) (z : Input n) (rs : List (Candidate n)) (events : List Nat) :=
  encode (family (program (restrict b z)) ((rs.filter (valid b events)).map rule))

theorem machine_iff (b : Budget n) (z : Input n) (rs : List (Candidate n)) (events : List Nat) :
    language explicit (emit b z rs events) ↔
      ∃ c ∈ rs, c.localPart.good ∧ (footprint b c).Perm events ∧
        ∀ j ∈ c.children, Covers b z j (b j) :=
  (encoded_iff _ _).trans (Usage.solve_iff _ _ _ _)

#print axioms machine_iff
end Morgan.Wire
