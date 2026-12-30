import ChainExtraction

/-!
# Encoding one integral node

The earlier entries may already describe nontrivial subtrees. Give each
gap a reference with the correct dimensions or leave it empty. One record
per gap then passes the verifier with the original capacity and depth.
-/
namespace PalletLoading.ChainRuns
open ChainOrder Chains

variable {a b W H l n : ℕ} {u : Sides} {table : List Entry} {D : Layout W H l}

structure References (D : Layout W H l) (table : List Entry) where
  index : Fin l → Option ℕ
  valid : ∀ i j, index i = some j → ∃ e, table[j]? = some e ∧
    e.w = (D.gap i).w ∧ e.h = (D.gap i).h ∧ area (D.gap i) < W*H

def References.value (c : References D table) (field : Entry → ℕ) (i : Fin l) : ℕ :=
  match c.index i with
  | none => 0
  | some j => ((table[j]?).map field).getD 0

private theorem singletons {rs : List Run} (one : ∀ r ∈ rs, r.copies = 1) :
    occurrences rs = rs := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    have tail := ih (fun t ht => one t (by simp [ht]))
    simp only [occurrences] at tail ⊢
    rw [List.flatMap_cons, one r (by simp), tail]
    rfl

/-- The quotient in the reported entry is the whole area of the chain's
grids plus all child areas, divided by one tile area. -/
theorem encode_node (ha : 0 < u.a) (hb : 0 < u.b) (bez : u.Bezout)
    (hw : 0 < W) (hh : 0 < H) (t : Good u.a u.b table)
    (D : Layout W H l) (h : D.Divisibility u.a u.b) (c : References D table) (swap : Bool) :
    ∃ rs, rs.length = l ∧ evaluate u table ⟨W,H,rs,swap⟩ =
      some ⟨W,H,(W*H - (∑ i, area (D.gap i)) + (∑ i, c.value Entry.count i)*(u.a*u.b)) /
        (u.a*u.b), peak (List.ofFn (c.value Entry.depth)) + 1⟩ := by
  obtain ⟨E⟩ := extract_moves ha hb bez D h
  let step (i : Fin l) : Run := ⟨E.step i,1,c.index i⟩
  let rs := List.ofFn step
  have one : ∀ r ∈ rs, r.copies = 1 := by
    intro r hr
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hr
    rfl
  have refs (i) : childOK W H (width u.a u.b E.f (E.step i))
      (height u.a u.b E.d (E.step i)) table (step i) = true := by
    rw [← (E.dim i).1, ← (E.dim i).2]
    cases eq : c.index i with
    | none => simp only [step, childOK, eq]
    | some j =>
      obtain ⟨e,lookup,dims⟩ := c.valid i j eq
      simp only [step, childOK, eq, lookup, decide_eq_true_eq]
      exact dims
  have loc : Local u.a u.b W H E.f E.d E.R E.T table rs := by
    refine ⟨ha,hb,E.hf,E.hd,E.hw,E.hh,?_,List.ofFn E.step,?_,E.order⟩
    · intro r hr
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hr
      exact ⟨Nat.one_pos, show 1 ≤ W+H+W*H by omega, E.sign i, refs i⟩
    · rw [singletons one]
      unfold rs
      rw [List.map_ofFn]
      exact List.Perm.refl _
  have sum : loss u.a u.b E.f E.d table rs +
      total rs (childValue table Entry.count) * (u.a*u.b) =
      total rs (fun r => fee u.a u.b E.f E.d r.move) := by
    refine total_loss _ _ _ ?_
    intro r hr
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hr
    exact (child_sound t (refs i)).bound
  have gaps : total rs (fun r => fee u.a u.b E.f E.d r.move) =
      ∑ i, area (D.gap i) := by
    simp only [total,rs,List.map_ofFn,List.sum_ofFn,Function.comp_def,step,Nat.one_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold area
    rw [(E.dim i).1,(E.dim i).2]
    rfl
  have counts : total rs (childValue table Entry.count) = ∑ i, c.value Entry.count i := by
    simp only [total,rs,List.map_ofFn,List.sum_ofFn,Function.comp_def,step,Nat.one_mul]
    rfl
  rw [gaps,counts] at sum
  have balance : W*H - loss u.a u.b E.f E.d table rs =
      W*H - (∑ i, area (D.gap i)) + (∑ i, c.value Entry.count i)*(u.a*u.b) := by
    have := D.partition_area
    omega
  have depth : nodeDepth table rs = peak (List.ofFn (c.value Entry.depth)) + 1 := by
    rw [nodeDepth]
    unfold rs
    rw [List.map_ofFn]
    rfl
  obtain ⟨e,pass⟩ := (inspect_iff t).mpr loc
  refine ⟨rs, List.length_ofFn, ?_⟩
  rw [split_exact (v := ⟨W,H,rs,swap⟩) bez E.hf E.hd E.hw E.hh]
  simp only [inspect] at pass ⊢
  split at pass
  · rename_i accepted
    rw [if_pos accepted, balance, depth]
  · contradiction

private theorem peak_zero (l : ℕ) : peak (List.ofFn (fun _ : Fin l => 0)) = 0 := by
  induction l with
  | zero => rfl
  | succ l ih => rw [List.ofFn_succ, peak, ih]; rfl

theorem encode_empty (ha : 0 < u.a) (hb : 0 < u.b) (bez : u.Bezout)
    (hw : 0 < W) (hh : 0 < H) (D : Layout W H l) (h : D.Divisibility u.a u.b)
    (swap : Bool) :
    ∃ rs, rs.length = l ∧ evaluate u [] ⟨W,H,rs,swap⟩ =
      some ⟨W,H,(W*H - ∑ i, area (D.gap i))/(u.a*u.b),1⟩ := by
  let c : References D [] := ⟨fun _ => none, fun _ _ eq => by contradiction⟩
  have x := encode_node ha hb bez hw hh (fun _ mem => by contradiction) D h c swap
  have z (field : Entry → ℕ) : c.value field = fun _ => 0 := rfl
  simpa only [z, Finset.sum_const_zero, Nat.zero_mul, Nat.add_zero, peak_zero] using x

/-- For either orientation of an integral chain with empty gaps on a
normalized board, every positive attainable target has an accepted
depth-one program with one run record per edge. -/
theorem verify_layout (ha : 0 < a) (hb : 0 < b) (cop : a.Coprime b)
    (hw : 0 < W) (hh : 0 < H) (hn : 0 < n) (D : Layout W H l)
    (aligned : D.Divisibility a b ∨ D.Divisibility b a)
    (room : n*(a*b) + (∑ i, area (D.gap i)) ≤ W*H) :
    ∃ rs swap, rs.length = l ∧ verify W H a b n [⟨W,H,rs,swap⟩] (some 1) = true := by
  let u := sides (min a b) (max a b)
  have ord : (u.a = a ∧ u.b = b) ∨ (u.a = b ∧ u.b = a) := by
    change (min a b = a ∧ max a b = b) ∨ (min a b = b ∧ max a b = a)
    rcases le_total a b with ab|ba
    · exact Or.inl ⟨min_eq_left ab,max_eq_right ab⟩
    · exact Or.inr ⟨min_eq_right ba,max_eq_left ba⟩
  have ax : 0 < u.a := by rcases ord with h|h <;> omega
  have by' : 0 < u.b := by rcases ord with h|h <;> omega
  have bez : u.Bezout := by
    have norm := normalized_identity ha b
    simpa only [cop.gcd_eq_one, Nat.div_one] using norm
  have orient : D.Divisibility u.a u.b ∨ D.Divisibility u.b u.a := by
    rcases ord with h|h
    · rw [h.1,h.2]
      exact aligned
    · rw [h.1,h.2]
      exact aligned.symm
  have mul : u.a*u.b = a*b := by
    rcases ord with h|h <;> rw [h.1,h.2]
    exact Nat.mul_comm _ _
  let count := (W*H - ∑ i, area (D.gap i))/(a*b)
  have enough : n ≤ count :=
    (Nat.le_div_iff_mul_le (Nat.mul_pos ha hb)).mpr (Nat.le_sub_of_add_le room)
  have node : ∃ rs, ∃ swap : Bool, rs.length = l ∧
      evaluate (if swap then u.flip else u) [] ⟨W,H,rs,swap⟩ = some ⟨W,H,count,1⟩ := by
    rcases orient with ab|ba
    · obtain ⟨rs,len,pass⟩ := encode_empty ax by' bez hw hh D ab false
      rw [mul] at pass
      exact ⟨rs,false,len,pass⟩
    · obtain ⟨rs,len,pass⟩ := encode_empty (u := u.flip) by' ax bez.flip hw hh D ba true
      change evaluate u.flip [] _ = some ⟨W,H,_/(u.b*u.a),1⟩ at pass
      rw [Nat.mul_comm u.b u.a, mul] at pass
      exact ⟨rs,true,len,pass⟩
  obtain ⟨rs,swap,len,pass⟩ := node
  refine ⟨rs,swap,len,?_⟩
  have got : read W H a b [⟨W,H,rs,swap⟩] = some ⟨W,H,count,1⟩ := by
    change replay W H u [] [⟨W,H,rs,swap⟩] = _
    rw [replay, if_pos (show 0 < W ∧ W ≤ W ∧ 0 < H ∧ H ≤ H from ⟨hw,le_rfl,hh,le_rfl⟩)]
    simp only [pass, replay]
    rfl
  simp [verify, accept, cop.gcd_eq_one, hw, hh, ha, hb, hn, got, enough]

#print axioms encode_node
#print axioms encode_empty
#print axioms verify_layout

end PalletLoading.ChainRuns
