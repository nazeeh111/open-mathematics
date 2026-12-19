import Columns
namespace Quartic.Columns
variable {R : Type}

-- A zero restriction to the two independent singleton coordinates
-- leaves a word orthogonal to all six-column patterns.
theorem kernelConstant {L : List (Col R)} (size : L.length = 6) (simple : L.Nodup)
    (even : ∀ j, (L.filter fun z => z j).length % 2 = 0)
    (i : R) (perp : ∀ j, (L.filter fun z => z j && z i).length % 2 = 0) :
    ∀ c ∈ L, ∀ d ∈ L, c i = d i := by
  let Y := L.filter fun z => z i
  let N := L.filter fun z => !(z i)
  have perm : (Y ++ N).Perm L := List.filter_append_perm (fun z => z i) L
  have len : Y.length + N.length = 6 := by
    rw [← List.length_append, perm.length_eq, size]
  have ye : Y.length % 2 = 0 := even i
  have one : ∀ j, (Y.filter fun z => z j).length % 2 = 0 := by
    intro j
    unfold Y
    rw [List.filter_filter]
    exact perp j
  have two : ∀ j, (N.filter fun z => z j).length % 2 = 0 := by
    intro j
    have e := (perm.filter (fun z => z j)).length_eq
    rw [List.filter_append, List.length_append] at e
    have both := even j
    have first := one j
    omega
  have m : Y.length ≠ 2 := by
    intro claim
    obtain ⟨z,e⟩ := equalOfTwo claim one
    have s := perm.nodup_iff.mpr simple
    rw [e] at s
    simp at s
  have n : N.length ≠ 2 := by
    intro claim
    obtain ⟨z,e⟩ := equalOfTwo claim two
    have s := (List.perm_append_comm.trans perm).nodup_iff.mpr simple
    rw [e] at s
    simp at s
  intro c hc d hd
  have aux : ∀ z ∈ L, (z i = true → 0 < Y.length) ∧ (z i = false → 0 < N.length) :=
    fun z hz => ⟨fun a => List.length_filter_pos_iff.mpr ⟨z,hz,a⟩,
                 fun a => List.length_filter_pos_iff.mpr ⟨z,hz,by simp [a]⟩⟩
  have a := aux c hc
  have b := aux d hd
  cases h₁ : c i <;> cases h₂ : d i
  · rfl
  · have f := a.2 h₁
    have g := b.1 h₂
    omega
  · have f := a.1 h₁
    have g := b.2 h₂
    omega
  · rfl

abbrev Key := Bool × Bool
def add (x y : Key) : Key := (x.1 ^^ y.1,x.2 ^^ y.2)
def bracket (x y : Key) : Bool := (x.1 && y.2) ^^ (x.2 && y.1)

/-- With the other four bits represented by their two local differences,
at least two of the remaining six columns agree. -/
theorem sixFour (L : List (Col R)) (size : L.length = 6)
    (op : R → R → R) (key : R → Key)
    (linear : ∀ c ∈ L, ∀ i j, c (op i j) = (c i ^^ c j))
    (keylinear : ∀ i j, key (op i j) = add (key i) (key j))
    (onto : ∀ q, ∃ i, key i = q)
    (orth : ∀ i j, (L.filter fun z => z i && z j).length % 2 =
      (bracket (key i) (key j)).toNat) :
    ∃ x D, L.Perm (x :: x :: D) := by
  classical
  by_cases simple : L.Nodup
  · have even : ∀ j, (L.filter fun z => z j).length % 2 = 0 := by
      intro j
      have h := orth j j
      have hq : ∀ a : Key, bracket a a = false := by
        rintro ⟨u,v⟩
        cases u <;> cases v <;> rfl
      simpa [hq] using h
    have ker : ∀ i, key i = (false,false) → ∀ c ∈ L, ∀ d ∈ L, c i = d i := by
      intro i hi
      apply kernelConstant size simple even
      intro j
      rw [orth,hi]
      simp [bracket]
    obtain ⟨a,ha⟩ := onto (true,false)
    obtain ⟨b,hb⟩ := onto (false,true)
    let code := fun c : Col R => (c a, c b)
    have inj : ∀ c ∈ L, ∀ d ∈ L, code c = code d → c = d := by
      intro c hc d hd he
      have same : ∀ i j, key i = key j → c j = d j → c i = d i := by
        intro i j hij hcd
        have k : key (op i j) = (false,false) := by simp [keylinear,hij,add]
        have s := ker _ k c hc d hd
        rw [linear c hc,linear d hd,hcd] at s
        cases t : d j <;> simp [t] at s <;> exact s
      have ca : c a = d a := congrArg Prod.fst he
      have cb : c b = d b := congrArg Prod.snd he
      funext i
      generalize hq : key i = q
      obtain ⟨u,v⟩ := q
      cases u <;> cases v
      · exact ker i hq c hc d hd
      · exact same i b (hq.trans hb.symm) cb
      · exact same i a (hq.trans ha.symm) ca
      · exact same i (op a b) (by simp [keylinear,ha,hb,hq,add])
          (by rw [linear c hc,linear d hd,ca,cb])
    have short : (L.map code).Nodup := by
      apply List.pairwise_map.mpr
      exact List.Pairwise.imp_of_mem (fun p q ne e => ne (inj _ p _ q e)) simple
    have sub : L.map code ⊆ [(false,false),(false,true),(true,false),(true,true)] := by
      rintro ⟨x,y⟩ _
      cases x <;> cases y <;> decide
    have h := short.length_le_of_subset sub
    simp [size] at h
  · have aux : ∀ K : List (Col R), ¬K.Nodup → ∃ x D, K.Perm (x :: x :: D) := by
      intro K
      induction K with
      | nil => simp
      | cons x K ih =>
        intro h
        by_cases hx : x ∈ K
        · exact ⟨x,_,.cons x (List.perm_cons_erase hx)⟩
        obtain ⟨y,D,e⟩ := ih (fun hk => h (List.nodup_cons.mpr ⟨hx,hk⟩))
        exact ⟨y,x :: D,(List.Perm.cons x e).trans
          ((List.Perm.swap _ _ _).trans (.cons y (List.Perm.swap _ _ _)))⟩
    exact aux _ simple
end Quartic.Columns
