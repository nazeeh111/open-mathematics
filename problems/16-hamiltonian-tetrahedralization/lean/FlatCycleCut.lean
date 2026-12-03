import Std

namespace FlatCycleCut

variable {V : Type}

/-- Count changes of status from the initial label through the intermediate list to the end. -/
def crossings (live : V → Bool) (a : V) : List V → V → Nat
  | [], b => if live a = live b then 0 else 1
  | x :: xs, b => (if live a = live x then 0 else 1) + crossings live x xs b

/-- All consecutive pairs, including those at both ends, have the specified adjacency. -/
def walk (edge : V → V → Prop) (a : V) : List V → V → Prop
  | [], b => edge a b
  | x :: xs, b => edge a x ∧ walk edge x xs b

def path (edge : V → V → Prop) (labels : List V) : Prop :=
  ∀ pre x y post, labels = pre ++ x :: y :: post → edge x y

private theorem crossings_split (live : V → Bool) (a x b : V) (l r : List V) :
    crossings live a (l ++ x :: r) b = crossings live a l x + crossings live x r b := by
  induction l generalizing a with
  | nil => rfl
  | cons w ws ih => simp [crossings, ih, Nat.add_assoc]

private theorem walk_split (edge : V → V → Prop) (a x b : V) (l r : List V) :
    walk edge a (l ++ x :: r) b ↔ walk edge a l x ∧ walk edge x r b := by
  induction l generalizing a with
  | nil => rfl
  | cons w ws ih => simp [walk, ih, and_assoc]

private theorem at_least_one (live : V → Bool) (a b : V) (l : List V)
    (different : live a ≠ live b) : 1 ≤ crossings live a l b := by
  induction l generalizing a with
  | nil => simp [crossings, different]
  | cons w ws ih =>
    by_cases h : live a = live w
    · simp [crossings, h, ih w (fun e => different (h.trans e))]
    · simp [crossings, h]

/-- Split off the first label of a desired color, keeping the preceding monochromatic part. -/
private theorem first_or_all (live : V → Bool) (wanted : Bool) (l : List V) :
    (∀ v ∈ l, live v ≠ wanted) ∨
    ∃ before x after, l = before ++ x :: after ∧ live x = wanted ∧
      ∀ v ∈ before, live v ≠ wanted := by
  induction l with
  | nil => simp
  | cons v vs ih =>
    by_cases h : live v = wanted
    · exact Or.inr ⟨[], v, vs, rfl, h, by simp⟩
    · rcases ih with all | ⟨p, x, s, rfl, hx, hp⟩
      · exact Or.inl (by simpa using And.intro h all)
      · exact Or.inr ⟨v :: p, x, s, rfl, hx, by simpa using And.intro h hp⟩

private theorem block (live : V → Bool) (a : V) (l : List V) (ha : live a = false)
    (bound : crossings live a l a ≤ 3) :
    ∃ before kept after, l = before ++ kept ++ after ∧
      (∀ v ∈ before, live v = false) ∧ (∀ v ∈ kept, live v = true) ∧
      (∀ v ∈ after, live v = false) := by
  rcases first_or_all live true l with all | ⟨p,x,tail,rfl,hx,hp⟩
  · exact ⟨l, [], [], by simp, by simpa using all, by simp, by simp⟩
  have hp' : ∀ v ∈ p, live v = false := by simpa using hp
  rcases first_or_all live false tail with all | ⟨k,y,rest,rfl,hy,hk⟩
  · exact ⟨p, x :: tail, [], by simp, hp', by simpa [hx] using all, by simp⟩
  have hk' : ∀ v ∈ k, live v = true := by simpa using hk
  refine ⟨p, x :: k, y :: rest, by simp, hp', by simpa using And.intro hx hk', ?_⟩
  simp only [List.mem_cons, forall_eq_or_imp, hy, true_and]
  intro z hz
  cases h : live z with
  | false => rfl
  | true =>
    obtain ⟨u,w,hw⟩ := List.mem_iff_append.mp hz
    subst rest
    rw [crossings_split, crossings_split, crossings_split] at bound
    have h₁ := at_least_one live a x p (by simp [ha, hx])
    have h₂ := at_least_one live x y k (by simp [hx, hy])
    have h₃ := at_least_one live y z u (by simp [hy, h])
    have h₄ := at_least_one live z a w (by simp [h, ha])
    omega

private theorem from_flat (live : V → Bool) (edge : V → V → Prop) (a : V) (l : List V)
    (ha : live a = false) (cycle : walk edge a l a) (bound : crossings live a l a ≤ 3)
    (unique : (a :: l).Nodup) (complete : ∀ v, v ∈ a :: l) :
    ∃ labels : List V, labels.Nodup ∧ (∀ v, v ∈ labels ↔ live v = true) ∧ path edge labels := by
  obtain ⟨p,k,s,rfl,hp,hk,hs⟩ := block live a l ha bound
  refine ⟨k, ?_, ?_, ?_⟩
  · have sub : k.Sublist ((p ++ k) ++ s) :=
      List.sublist_append_of_sublist_left (List.sublist_append_right p k)
    exact sub.nodup (List.nodup_cons.mp unique).2
  · intro v
    refine ⟨hk v, fun active => ?_⟩
    have hv := complete v
    simp only [List.mem_cons, List.mem_append] at hv
    rcases hv with rfl | (pre | keep) | post
    · simp [ha] at active
    · simp [hp v pre] at active
    · exact keep
    · simp [hs v post] at active
  · intro before x y after h
    subst k
    have h := (walk_split edge a x a (p ++ before) (y :: after ++ s)).mp
      (by simpa [List.append_assoc] using cycle)
    exact h.2.1

/-- A spanning cycle with at most three crossing adjacencies has a spanning path on
    the surviving labels. The input cycle can start at any label. The survivors
    inherit only adjacencies stipulated by the ordinary retention condition. -/
theorem surviving_path (live : V → Bool) (edge target : V → V → Prop) (a : V) (l : List V)
    (unique : (a :: l).Nodup) (complete : ∀ v, v ∈ a :: l)
    (cycle : walk edge a l a) (bound : crossings live a l a ≤ 3)
    (flat : ∃ x, live x = false)
    (retain : ∀ x y, live x = true → live y = true → edge x y → target x y) :
    ∃ labels : List V, labels.Nodup ∧ (∀ v, v ∈ labels ↔ live v = true) ∧ path target labels := by
  have opened : ∃ labels : List V, labels.Nodup ∧
      (∀ v, v ∈ labels ↔ live v = true) ∧ path edge labels := by
    obtain ⟨x,hx⟩ := flat
    rcases List.mem_cons.mp (complete x) with rfl | mem
    · exact from_flat live edge x l hx cycle bound unique complete
    obtain ⟨p,s,rfl⟩ := List.mem_iff_append.mp mem
    have rot : (a :: (p ++ x :: s)).Perm (x :: (s ++ a :: p)) := by
      simpa using (List.perm_append_comm (l₁ := a :: p) (l₂ := x :: s))
    apply from_flat live edge x (s ++ a :: p) hx
    · exact (walk_split ..).mpr ((walk_split ..).mp cycle).symm
    · simpa only [crossings_split, Nat.add_comm] using bound
    · exact rot.nodup_iff.mp unique
    · exact fun v => rot.mem_iff.mp (complete v)
  obtain ⟨labels, nodup, mem, ordered⟩ := opened
  refine ⟨labels, nodup, mem, ?_⟩
  intro before x y after h
  apply retain x y
  · exact (mem x).mp (by simp [h])
  · exact (mem y).mp (by simp [h])
  · exact ordered before x y after h

/-- With both classes present the spanning path is nonempty, also for one survivor. -/
theorem surviving_nonempty_path (live : V → Bool) (edge target : V → V → Prop)
    (a : V) (l : List V) (unique : (a :: l).Nodup) (complete : ∀ v, v ∈ a :: l)
    (cycle : walk edge a l a) (bound : crossings live a l a ≤ 3)
    (flat : ∃ x, live x = false) (survivor : ∃ x, live x = true)
    (retain : ∀ x y, live x = true → live y = true → edge x y → target x y) :
    ∃ labels : List V, labels ≠ [] ∧ labels.Nodup ∧
      (∀ v, v ∈ labels ↔ live v = true) ∧ path target labels := by
  obtain ⟨labels, unique', cover, ordered⟩ :=
    surviving_path live edge target a l unique complete cycle bound flat retain
  refine ⟨labels, ?_, unique', cover, ordered⟩
  obtain ⟨x, hx⟩ := survivor
  have mem := (cover x).mpr hx
  rintro rfl
  simp at mem

#print axioms surviving_nonempty_path

end FlatCycleCut
