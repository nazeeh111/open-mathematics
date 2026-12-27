import MarkedDescent

/-!
A finite test of marked windows yields a single pair of cuts and a
single decoded image for every copy of an unbounded variable.  Agreement
on the entire marked interior is obtained by overlapping windows.
-/

namespace FormulaAvoidability.B5.Marked

variable {m : Letter → List β}

def Present (m : Letter → List β) (w : Tape β) : Prop :=
  ∃ n, w <:+: encode m (iterate n)

theorem Present.infix {w t : Tape β} (hw : Present m w) (ht : t <:+: w) : Present m t := by
  obtain ⟨n, hn⟩ := hw
  exact ⟨n, ht.trans hn⟩

structure Alphabet (β : Type) where
  width : Nat
  leftMax : Nat
  rightMax : Nat
  fits : leftMax + rightMax < width
  starts : List (List β)
  ends : List (List β)
  small : List (List β)

variable {cfg : Alphabet β}

def Begins (s : Tape β) (l : Nat) : Prop :=
  (s[l]?).map Atom.first = some true

def Ends (s : Tape β) (r : Nat) : Prop :=
  (s[s.length - r - 1]?).map Atom.last = some true

structure Cuts (m : Letter → List β) (cfg : Alphabet β) (s : Tape β) (l r : Nat) : Prop where
  fits : l + r < s.length
  left : (erase s).take l ∈ cfg.starts
  right : (erase s).drop (s.length - r) ∈ cfg.ends
  first : Begins s l
  last : Ends s r
  shared : ∀ t, Present m t → erase t = erase s →
    ∀ i, l ≤ i → i + r < s.length → t[i]? = s[i]?

def FullWindow (m : Letter → List β) (cfg : Alphabet β) : Prop :=
  ∀ w, Present m w → w.length = cfg.width →
    ∃ l r, l ≤ cfg.leftMax ∧ r ≤ cfg.rightMax ∧ Cuts m cfg w l r

def SmallWindow (m : Letter → List β) (cfg : Alphabet β) : Prop :=
  ∀ w, Present m w → w ≠ [] → w.length < cfg.width →
    erase w ∈ cfg.small ∨ ∃ l r, Cuts m cfg w l r

theorem length_eq_of_erase {s t : Tape β} (h : erase s = erase t) : s.length = t.length := by
  simpa only [length_erase] using congrArg List.length h

theorem erase_take (s : Tape β) (i : Nat) : erase (s.take i) = (erase s).take i :=
  List.map_take

theorem erase_drop (s : Tape β) (i : Nat) : erase (s.drop i) = (erase s).drop i :=
  List.map_drop

/-- The first window supplies the left cut. The tail supplies the right
cut. Their certified interiors overlap or touch because of the strict
margin bound. -/
theorem long_cuts (checked : FullWindow m cfg) {s : Tape β}
    (hs : Present m s) (large : cfg.width ≤ s.length) :
    ∃ l r, l ≤ cfg.leftMax ∧ r ≤ cfg.rightMax ∧ Cuts m cfg s l r := by
  have fit := cfg.fits
  induction s with
  | nil => simp only [List.length_nil] at large; omega
  | cons a u ih =>
    by_cases short : (a :: u).length = cfg.width
    · exact checked _ hs short
    have long : cfg.width ≤ u.length := by simp only [List.length_cons] at short large; omega
    have len : ((a :: u).take cfg.width).length = cfg.width := by
      rw [List.length_take, Nat.min_eq_left large]
    obtain ⟨l, p, hl, hp, head⟩ := checked _
      (hs.infix (List.take_prefix cfg.width _).isInfix) len
    obtain ⟨q, r, hq, hr, tail⟩ := ih (hs.infix (List.suffix_cons a u).isInfix) long
    refine ⟨l, r, hl, hr, ⟨by omega, ?_, ?_, ?_, ?_, ?_⟩⟩
    · have h := head.left
      rwa [erase_take, List.take_take, Nat.min_eq_left (by omega : l ≤ cfg.width)] at h
    · change List.drop ((u.length + 1) - r) (a.value :: erase u) ∈ cfg.ends
      rw [show u.length + 1 - r = (u.length - r) + 1 by omega]
      exact tail.right
    · have h := head.first
      unfold Begins at h ⊢
      rwa [List.getElem?_take_of_lt (by omega : l < cfg.width)] at h
    · unfold Ends
      rw [List.length_cons, show u.length + 1 - r - 1 = (u.length - r - 1) + 1 by omega,
        List.getElem?_cons_succ]
      exact tail.last
    · intro t ht he i lo hi
      by_cases inHead : i + p < cfg.width
      · have agree : erase (t.take cfg.width) = erase ((a :: u).take cfg.width) := by
          rw [erase_take, erase_take, he]
        have same := head.shared _ (ht.infix (List.take_prefix _ _).isInfix)
          agree i lo (by omega)
        simpa only [List.getElem?_take_of_lt (by omega : i < cfg.width)] using same
      · have pos : 1 ≤ i := by omega
        have agree : erase (t.drop 1) = erase u := by rw [erase_drop, he]; rfl
        have same := tail.shared _ (ht.infix (List.drop_suffix _ _).isInfix)
          agree (i - 1) (by omega) (by simp only [List.length_cons] at hi; omega)
        rw [List.getElem?_drop, Nat.add_sub_of_le pos] at same
        rw [List.getElem?_cons, if_neg (by omega : i ≠ 0)]
        exact same

def inner (s : Tape β) (l r : Nat) : Tape β :=
  (s.drop l).take (s.length - r - l)

theorem split_inner {s : Tape β} {l r : Nat} (fit : l + r < s.length) :
    s.take l ++ inner s l r ++ s.drop (s.length - r) = s := by
  unfold inner
  have tail : s.drop (s.length - r) = (s.drop l).drop (s.length - r - l) := by
    rw [List.drop_drop, show l + (s.length - r - l) = s.length - r by omega]
  rw [tail, List.append_assoc, List.take_append_drop, List.take_append_drop]

theorem Cuts.inner_eq {s t : Tape β} {l r : Nat} (cuts : Cuts m cfg s l r)
    (ht : Present m t) (he : erase t = erase s) :
    inner t l r = inner s l r := by
  have hlen := length_eq_of_erase he
  apply List.ext_getElem?
  intro i
  unfold inner
  rw [List.getElem?_take, List.getElem?_take, hlen]
  split
  · rw [List.getElem?_drop, List.getElem?_drop]
    exact cuts.shared t ht he _ (by omega) (by omega)
  · rfl

theorem Cuts.inner_marked {s : Tape β} {l r : Nat} (cuts : Cuts m cfg s l r) :
    Begins (inner s l r) 0 ∧ Ends (inner s l r) 0 := by
  have h := cuts.fits
  have len : (inner s l r).length = s.length - r - l := by
    simp only [inner, List.length_take, List.length_drop, Nat.min_eq_left (by omega :
      s.length - r - l ≤ s.length - l)]
  constructor
  · unfold Begins inner
    rw [List.getElem?_take_of_lt (by omega : 0 < s.length - r - l), List.getElem?_drop,
      Nat.add_zero]
    exact cuts.first
  · unfold Ends
    rw [len, Nat.sub_zero]
    unfold inner
    rw [List.getElem?_take_of_lt (by omega : s.length - r - l - 1 < s.length - r - l),
      List.getElem?_drop, show l + (s.length - r - l - 1) = s.length - r - 1 by omega]
    exact cuts.last

theorem Begins.nonempty {s : Tape β} (h : Begins s 0) : read s ≠ [] := by
  cases s with
  | nil => simp [Begins] at h
  | cons a t =>
    have ha : a.first = true := by simpa [Begins] using h
    exact read_ne_nil ha t

/-- A common marked interior supplies a single decoded value at all
occurrences. The two literal trims themselves are also common. -/
def SplitImage (m : Letter → List β) (cfg : Alphabet β) (w : List β)
    (left right : List β) (body : Tape β) : Prop :=
  left ∈ cfg.starts ∧ right ∈ cfg.ends ∧ Begins body 0 ∧ Ends body 0 ∧
    ∀ t, Present m t → erase t = w →
      ∃ p q, t = p ++ body ++ q ∧ erase p = left ∧ erase q = right

theorem split_image (full : FullWindow m cfg) (small : SmallWindow m cfg)
    {s : Tape β} (hs : Present m s) (hn : s ≠ []) :
    erase s ∈ cfg.small ∨ ∃ left right body, SplitImage m cfg (erase s) left right body := by
  have step : erase s ∈ cfg.small ∨ ∃ l r, Cuts m cfg s l r := by
    by_cases long : cfg.width ≤ s.length
    · obtain ⟨l, r, _, _, cuts⟩ := long_cuts full hs long
      exact .inr ⟨l, r, cuts⟩
    · exact small _ hs hn (by omega)
  rcases step with h | ⟨l, r, cuts⟩
  · exact .inl h
  right
  refine ⟨_, _, inner s l r, cuts.left, cuts.right, cuts.inner_marked.1,
    cuts.inner_marked.2, ?_⟩
  intro t ht he
  have len := length_eq_of_erase he
  refine ⟨t.take l, t.drop (t.length - r), ?_, ?_, ?_⟩
  · rw [← cuts.inner_eq ht he]
    exact (split_inner (by rw [len]; exact cuts.fits)).symm
  · rw [erase_take, he]
  · rw [erase_drop, he, len]

#print axioms split_image

end FormulaAvoidability.B5.Marked
