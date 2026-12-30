import PowerUnpack

/-!
One collection step, from right to left. An element that is already
central in the current suffix can be put at the end immediately. The
threshold is derived from the table weights. All operations on columns
are XOR and AND and their semantics are proved at an arbitrary bit.
-/

namespace UniversalInvolutionGroup.PC.Power.Batch

structure Parts where
  live : Factors
  parked : Factors

def cutoff (i : Index) := start (11 - table.weight i)

theorem cutoff_spec (i : Index) (h : i.val < 60) {j : Index} (h' : cutoff i ≤ j.val) :
    60 ≤ j.val ∧ 10 < table.weight i + table.weight j := by
  have wi : table.weight i ≤ 5 := by
    have t := table_mono (i := i) (j := ⟨59,by decide⟩) (by exact Nat.le_of_lt_succ h)
    exact Nat.le_trans t (by decide +kernel)
  have t := (table_cut j (by omega : 11 - table.weight i ≤ 20)).mp h'
  exact ⟨(table_cut j (by decide : 6 ≤ 20)).mpr (by omega),by omega⟩

def Parts.add (i : Index) (u : Factor) (r : Parts) : Parts :=
  if cutoff i ≤ u.1.val then ⟨r.live, u :: r.parked⟩ else ⟨u :: r.live, r.parked⟩

def Parts.prepend (i : Index) (s : Factors) (r : Parts) : Parts :=
  s.foldr (Parts.add i) r

def Parts.Valid (i : Index) (r : Parts) :=
  (∀ u ∈ r.live, i < u.1) ∧ (∀ u ∈ r.parked, 60 ≤ u.1.val)

variable {i : Index} {r : Parts} {s : Factors}

theorem valid_add (hi : i.val < 60) (u : Factor) (hu : i < u.1) (hr : r.Valid i) :
    (Parts.add i u r).Valid i := by
  unfold Parts.add
  split
  next h =>
    refine ⟨hr.1, ?_⟩
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hm
    · exact (cutoff_spec i hi h).1
    · exact hr.2 _ hm
  next =>
    refine ⟨?_, hr.2⟩
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hm
    · exact hu
    · exact hr.1 _ hm

theorem valid_prepend (hi : i.val < 60) (hs : ∀ u ∈ s, i < u.1) (hr : r.Valid i) :
    (r.prepend i s).Valid i := by
  induction s with
  | nil => exact hr
  | cons u s ih =>
    exact valid_add hi u (hs u List.mem_cons_self)
      (ih (fun j hj => hs j (List.mem_cons_of_mem _ hj)))

variable {A : Type} (C : Coordinates table A) (k : Nat)
local infixr:70 " * " => C.G.mul

def accounted (r : Parts) := value C k r.live * value C k r.parked

theorem account_add (hi : i.val < 60) (u : Factor) (hr : r.Valid i) :
    accounted C k (Parts.add i u r) = gen C k u * accounted C k r := by
  unfold Parts.add accounted
  split
  next h =>
    have comm : C.G.Commutes (gen C k u) (value C k r.live) := by
      apply gen_commutes_value
      intro z hz
      have t := (cutoff_spec i hi h).2
      have q := table_mono (Nat.le_of_lt (hr.1 z hz))
      omega
    change value C k r.live * (gen C k u * value C k r.parked) = _
    rw [← C.G.assoc, ← C.G.assoc, comm]
  next =>
    exact C.G.assoc _ _ _

theorem account_prepend (hi : i.val < 60) (hs : ∀ u ∈ s, i < u.1) (hr : r.Valid i) :
    accounted C k (r.prepend i s) = value C k s * accounted C k r := by
  induction s with
  | nil => exact (C.G.oneMul _).symm
  | cons u s ih =>
    have tail (j) (hj : j ∈ s) := hs j (List.mem_cons_of_mem _ hj)
    change accounted C k (Parts.add i u (r.prepend i s)) = _
    rw [account_add C k hi u (valid_prepend hi tail hr), ih tail, value, C.G.assoc]

structure Step where
  bits : Nat
  rest : Parts

def gatherAt (i : Index) : Factors → Step
  | [] => ⟨0,⟨[],[]⟩⟩
  | u :: l =>
    let r := gatherAt i l
    if u.1 = i then ⟨u.2 ^^^ r.bits, r.rest⟩ else
    let t := correctionWord i u.1 (u.2 &&& r.bits)
    ⟨r.bits, Parts.add i u (Parts.prepend i t r.rest)⟩

theorem gather_correct (hi : i.val < 60) (hs : ∀ u ∈ s, i ≤ u.1) :
    (gatherAt i s).rest.Valid i ∧
    value C k s = gen C k (i,(gatherAt i s).bits) * accounted C k (gatherAt i s).rest := by
  induction s with
  | nil =>
    refine ⟨by simp [gatherAt, Parts.Valid], ?_⟩
    simp [gatherAt, gen, condGen, accounted, value, C.G.oneMul]
  | cons u s ih =>
    obtain ⟨hr,he⟩ := ih (fun j hj => hs j (List.mem_cons_of_mem _ hj))
    rcases u with ⟨j,p⟩
    by_cases e : j = i
    · subst j
      refine ⟨by simpa [gatherAt] using hr, ?_⟩
      have h : gen C k (i,p) * gen C k (i,(gatherAt i s).bits) =
          gen C k (i,p ^^^ (gatherAt i s).bits) := by
        simp only [gen, Nat.testBit_xor, addGen]
      simp only [gatherAt, if_true, value, he, ← C.G.assoc, h]
    · have lt : i < j :=
        Nat.lt_of_le_of_ne (hs (j,p) List.mem_cons_self) (fun h => e (Fin.ext h.symm))
      let t := correctionWord i j (p &&& (gatherAt i s).bits)
      have ht : ∀ u ∈ t, i < u.1 := correction_higher lt
      have htr := valid_prepend hi ht hr
      simp only [gatherAt, if_neg e]
      refine ⟨valid_add hi (j,p) lt htr, ?_⟩
      rw [value, he, ← C.G.assoc, correction_swap C k i j _ _ lt,
        account_add C k hi _ htr, account_prepend C k hi ht hr]
      simp only [t, C.G.assoc]

#print axioms gather_correct

end UniversalInvolutionGroup.PC.Power.Batch
