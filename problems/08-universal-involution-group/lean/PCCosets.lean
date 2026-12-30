import PCLayers
import PCCoordinates

/-!
Coordinates for each lower central factor. The representatives are
the masks supported in a single weight block. Distinct masks stay
distinct by evaluating their words in the admissible model.
-/

namespace UniversalInvolutionGroup.PC

open ColourDescent

set_option exponentiation.threshold 300

def UniqueMasks : Prop :=
  ∀ x y : Fin (2^268), repr U basis x.val = repr U basis y.val → x = y

def targetHom {A : Type} (C : Coordinates table A) (law : Admissible table) : Hom U C.G :=
  let N := model C law marks
  ⟨lift N,rfl,(lift_preserves N).2.2.1⟩

theorem map_basis {A : Type} (C : Coordinates table A) (law : Admissible table) :
    ∀ k : Ix, (targetHom C law).toFun (basis k) = C.g k := by
  have aux (d : Nat) (k : Ix) (hk : k.val < d) :
      (targetHom C law).toFun (basis k) = C.g k := by
    induction d generalizing k with
    | zero => omega
    | succ d ih =>
      by_cases q : k.val < 4
      · let i : Fin 4 := ⟨k.val,q⟩
        have eq : marks i = k := rfl
        rw [← eq,mark_basis]
        rfl
      have b : 4 ≤ k.val := by omega
      obtain ⟨_,_,lt,lt',_,e⟩ := parents k b
      have le : (left k).val < k.val := lt'
      have le' : (right k).val < (left k).val := lt
      rw [basis_bracket k b, Hom.comm, ih _ (by omega), ih _ (by omega), C.row _ _ lt,
        e,repr_single]
  exact fun k => aux 268 k k.isLt

theorem masks_distinct {A : Type} (C : Coordinates table A) (law : Admissible table) :
    UniqueMasks := by
  intro x y h
  have app (t : Nat) : (targetHom C law).toFun (repr U basis t) = repr C.G C.g t :=
    (targetHom C law).on_eval (fun k _ => map_basis C law k)
  have e := congrArg (targetHom C law).toFun h
  rw [app,app] at e
  have a := congrArg C.encode e
  rwa [C.encode_decode,C.encode_decode] at a

theorem repr_forms {x : G4} {s : Nat}
    (h : x ∈ U.forms (((List.finRange 268).drop s).map basis)) :
    ∃ v : Fin (2^268), Above s v.val ∧ repr U basis v.val = x := by
  have aux (d s : Nat) (le : 268 ≤ s+d) (x : G4)
      (h : x ∈ U.forms (((List.finRange 268).drop s).map basis)) :
      ∃ v : Fin (2^268), Above s v.val ∧ repr U basis v.val = x := by
    induction d generalizing s x with
    | zero =>
      rw [List.drop_eq_nil_of_le (by rw [List.length_finRange]; omega),
        List.map_nil, GroupLaws.forms, List.mem_singleton] at h
      exact ⟨⟨0,Nat.two_pow_pos _⟩,Above.zero _,(repr_zero U basis).trans h.symm⟩
    | succ d ih =>
      by_cases ht : s < 268
      · let i : Ix := ⟨s,ht⟩
        change x ∈ U.forms (((List.finRange 268).drop i.val).map basis) at h
        rw [suffix_cons i, List.map_cons, GroupLaws.forms,List.mem_append] at h
        rcases h with h|h
        · obtain ⟨v,hv,e⟩ := ih (i.val+1) (by dsimp [i]; omega) x h
          exact ⟨v,hv.of_le (Nat.le_succ _),e⟩
        · obtain ⟨z,hz,rfl⟩ := List.mem_map.mp h
          obtain ⟨v,hv,e⟩ := ih (i.val+1) (by dsimp [i]; omega) z hz
          have small : 2^i.val < 2^268 :=
            (Nat.log2_lt (Nat.ne_of_gt (Nat.two_pow_pos i.val))).mp (by rw [Nat.log2_two_pow]; exact ht)
          refine ⟨⟨_,Nat.xor_lt_two_pow small v.isLt⟩,?_,?_⟩
          · exact (Above.unit (Nat.le_refl s)).xor (hv.of_le (Nat.le_succ _))
          · exact (repr_push U basis i hv).trans (congrArg (U.mul (basis i)) e)
      · exact ih s (by omega) x h
  exact aux 268 s (by omega) x h

theorem lower_repr (rel : Presented) {x : G4} {r : Nat} (hr : r ≤ 10) (h : Lower r x) :
    ∃ v : Fin (2^268), Above (start (r+1)) v.val ∧ repr U basis v.val = x := by
  apply repr_forms
  exact cover_suffix U basis basis_sq
    (fun i j ij => ⟨_,table_strict i j ij, rel i j ij⟩) _ (lower_words rel hr h)

theorem repr_lower {r x : Nat} (hr : r ≤ 10) (h : Above (start (r+1)) x) :
    Lower r (repr U basis x) := by
  apply words_lower hr
  apply positive_eval
  intro i hi
  exact h _ (List.mem_filter.mp hi).2

theorem Above.drop {s x : Nat} (h : Above s x) : low s x = 0 := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [low,Nat.testBit_mod_two_pow]
  by_cases hk : k < s
  · have z : x.testBit k = false :=
      Bool.eq_false_iff.mpr (fun p => Nat.not_le_of_lt hk (h _ p))
    simp [z]
  · simp [hk]

theorem Above.product (s x : Nat) : Above s (2^s*x) := by
  intro k h
  rw [Nat.testBit_two_pow_mul,Bool.and_eq_true,decide_eq_true_eq] at h
  exact h.1

theorem low_kept {x y s : Nat} (h : x < 2^s) (a : Above s y) : low s (x ^^^ y) = x := by
  rw [low,Nat.xor_mod_two_pow,Nat.mod_eq_of_lt h,show y % 2^s = 0 from a.drop,
    Nat.xor_zero]

theorem layer_exact (rel : Presented) (unique : UniqueMasks)
    (r d : Nat) (hr : r < 10) (cut : start (r+1)+d = start (r+2))
    (bound : start (r+2) ≤ 268) : BinaryFactor r d := by
  let s := start (r+1)
  let t := start (r+2)
  have cut' : s+d = t := cut
  let a := fun i : Fin (2^d) => 2^s * i.val
  let rep := fun i => repr U basis (a i)
  have small (i : Fin (2^d)) : a i < 2^t := by
    rw [← cut', Nat.pow_add]
    exact Nat.mul_lt_mul_of_pos_left i.isLt (Nat.two_pow_pos _)
  refine ⟨fun _ hx => lower_square rel hr hx,fun _ y hx _ => lower_comm hx y,rep,?_,?_,?_⟩
  · intro i
    exact repr_lower (by omega : r ≤ 10) (Above.product _ _)
  · intro x hx
    obtain ⟨v,hv,rfl⟩ := lower_repr rel (by omega : r ≤ 10) hx
    let u := low t v.val
    have size : u < 2^t := low_bound _ _
    have hvu : Above s u := hv.low_part _
    have mul : 2^s * (u / 2^s) = u := by
      have h := Nat.mod_add_div u (2^s)
      rw [show u % 2^s = 0 from hvu.drop,Nat.zero_add] at h
      exact h
    have lt : u / 2^s < 2^d := by
      apply (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr
      rw [Nat.mul_comm,← Nat.pow_add,cut']
      exact size
    let i : Fin (2^d) := ⟨_,lt⟩
    have e : rep i = repr U basis (low t v.val) := congrArg (repr U basis) mul
    refine ⟨i,?_⟩
    rw [e, repr_parts U basis t v.val, ← U.assoc,U.invMul,U.oneMul]
    exact repr_lower hr (high_above _ _)
  · intro i j h
    obtain ⟨v,hv,e⟩ := lower_repr rel hr h
    have p : a i < 2^268 := Nat.lt_of_lt_of_le (small i) (Nat.pow_le_pow_right (by decide) bound)
    have q : a j < 2^268 := Nat.lt_of_lt_of_le (small j) (Nat.pow_le_pow_right (by decide) bound)
    have eq : repr U basis (a i ^^^ v.val) = repr U basis (a j) := by
      rw [repr_split U basis (small i) hv,e]
      change U.mul (rep i) (U.mul (U.inv (rep i)) (rep j)) = rep j
      rw [← U.assoc,U.mulInv,U.oneMul]
    have eq' : a i ^^^ v.val = a j :=
      congrArg Fin.val (unique ⟨_,Nat.xor_lt_two_pow p v.isLt⟩ ⟨_,q⟩ eq)
    have u := congrArg (low t) eq'
    rw [low_kept (small i) hv,low,Nat.mod_eq_of_lt (small j)] at u
    exact Fin.ext (Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos s) u)

theorem all_factors (rel : Presented) (unique : UniqueMasks) : Factors :=
  ⟨layer_exact rel unique 0 4 (by decide) rfl (by decide),
    layer_exact rel unique 1 6 (by decide) rfl (by decide),
    layer_exact rel unique 2 8 (by decide) rfl (by decide),
    layer_exact rel unique 3 18 (by decide) rfl (by decide),
    layer_exact rel unique 4 24 (by decide) rfl (by decide),
    layer_exact rel unique 5 44 (by decide) rfl (by decide),
    layer_exact rel unique 6 60 (by decide) rfl (by decide),
    layer_exact rel unique 7 60 (by decide) rfl (by decide),
    layer_exact rel unique 8 32 (by decide) rfl (by decide),
    layer_exact rel unique 9 12 (by decide) rfl (by decide)⟩

theorem class_exact (rel : Presented) (unique : UniqueMasks) : ClassTen := by
  refine ⟨fun _ h => lower_zero rel h, basis 267, basis_lower 9 267 (by decide +kernel), ?_⟩
  intro zero
  let i : Ix := 267
  have lt : 2^i.val < 2^268 :=
    (Nat.log2_lt (Nat.ne_of_gt (Nat.two_pow_pos i.val))).mp (by rw [Nat.log2_two_pow]; exact i.isLt)
  have eq : repr U basis (2^i.val) = repr U basis 0 := by
    rw [repr_single,repr_zero]
    exact zero
  have bad := congrArg Fin.val (unique ⟨_,lt⟩ ⟨_,Nat.two_pow_pos _⟩ eq)
  exact (Nat.ne_of_gt (Nat.two_pow_pos i.val)) bad

end UniversalInvolutionGroup.PC
