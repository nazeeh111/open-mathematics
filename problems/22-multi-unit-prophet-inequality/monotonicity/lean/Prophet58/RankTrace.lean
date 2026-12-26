import Prophet58.RankVec

/-! Finite decision words, rejection deletion, and the conditional
rank law read from a full word. A true bit records a selection. -/
namespace Prophet58.Rank
noncomputable section

abbrev Bits := List Bool

inductive Word : ℕ → ℕ → Bits → Prop where
  | nil : Word 0 0 []
  | keep {j b l} (h : Word j b l) : Word (j+1) b (true :: l)
  | skip {j b l} (h : Word j b l) : Word j (b+1) (false :: l)

theorem Word.length {j b : ℕ} {l : Bits} (h : Word j b l) :
    l.length = j+b := by
  induction h with
  | nil => rfl
  | keep _ e | skip _ e => simp only [List.length_cons,e]; omega

def erase (i : ℕ) : ℕ → Bits → Bits
  | _, [] => []
  | b, true::l => true :: erase i b l
  | 0, false::l => false :: erase i 0 l
  | b+1, false::l => if i = b then l else false :: erase i b l

theorem Word.unchanged {i j b : ℕ} {l : Bits} (h : Word j b l) (hi : b ≤ i) :
    erase i b l = l := by
  induction h with
  | nil => rfl
  | keep _ e => rw [erase,e hi]
  | skip _ e => rw [erase,if_neg (by omega),e (by omega)]

theorem Word.deleted {i j b : ℕ} {l : Bits} (h : Word j b l) (hi : i < b) :
    Word j (b-1) (erase i b l) := by
  induction h with
  | nil => omega
  | keep _ e => rw [erase]; exact .keep (e hi)
  | @skip j b l h e =>
    rw [erase,Nat.add_sub_cancel]
    split
    · exact h
    have u := Word.skip (e (by omega))
    rwa [Nat.sub_add_cancel (by omega : 1 ≤ b)] at u

theorem trues (j : ℕ) : Word j 0 (List.replicate j true) := by
  induction j with
  | zero => exact .nil
  | succ j h => rw [List.replicate_succ];exact .keep h

theorem falses (b : ℕ) : Word 0 b (List.replicate b false) := by
  induction b with
  | zero => exact .nil
  | succ b h => rw [List.replicate_succ];exact .skip h

inductive Path : Tree → Bits → Prop where
  | full (c : ℝ) : Path (.full c) (List.replicate ⌊c⌋₊ false)
  | forced (j c : ℝ) : Path (.forced j c) (List.replicate ⌊j⌋₊ true)
  | take {p w z s r l} (h : Path s l) : Path (.step p w z s r) (true::l)
  | pass {p w z s r l} (h : Path r l) : Path (.step p w z s r) (false::l)

def avg : Tree → (Bits → ℝ) → ℝ
  | .full c, F => F (List.replicate ⌊c⌋₊ false)
  | .forced j _, F => F (List.replicate ⌊j⌋₊ true)
  | .step p _ _ s r, F => mix p (avg s (fun l => F (true::l)))
                              (avg r (fun l => F (false::l)))

variable {j b M : ℕ} {y cap : ℝ} {f : ℝ → ℝ} {t : Tree} {l : Bits}

theorem Path.word (h : Path t l) (ht : Fits j b t) : Word j b l := by
  induction ht generalizing l with
  | full b =>
    cases h
    simpa using falses b
  | forced j c =>
    cases h
    rw [← Nat.cast_succ,Nat.floor_natCast]
    exact trues (j+1)
  | step _ _ _ _ _ sl sr =>
    cases h with
    | take h => exact .keep (sl h)
    | pass h => exact .skip (sr h)

theorem avg_const (t : Tree) (x : ℝ) : avg t (fun _ => x) = x := by
  induction t with
  | full | forced => rfl
  | step _ _ _ _ _ hs hr =>
    rw [avg,hs,hr]
    unfold mix
    ring

theorem avg_shift (t : Tree) (F G : Bits → ℝ) (x y : ℝ) :
    avg t (fun l => F l + x * G l + y) = avg t F + x * avg t G + y := by
  induction t generalizing F G with
  | full | forced => rfl
  | step p _ _ s r hs hr =>
    rw [avg,avg,avg,hs (fun l => F (true::l)) (fun l => G (true::l)),
        hr (fun l => F (false::l)) (fun l => G (false::l))]
    unfold mix
    ring

theorem avg_compare (a : Valid M cap f b y t) {F G : Bits → ℝ}
    (e : ∀ l, Path t l → F l ≤ G l) : avg t F ≤ avg t G := by
  induction a generalizing F G with
  | full => exact e _ (.full _)
  | forced => exact e _ (.forced _ _)
  | step _ _ hp _ hu _ _ _ _ hs hr =>
    rw [avg,avg]
    exact mix_mono hp.le hu.le (hs (fun _ p => e _ (.take p))) (hr (fun _ p => e _ (.pass p)))

def finish (b : ℕ) (y : ℝ) (v : Vec) :=
  if b = 0 then put 0 y v else pad b y v

def posterior (M : ℕ) : Tree → ℕ → ℝ → Vec → Bits → Vec
  | .step p w _ s _, b, y, v, true :: u =>
      posterior M s b w (mult (up p (factor M y p w)) v) u
  | .step p w z _ r, b+1, y, v, false :: u =>
      posterior M r b z (put b (debit y p) (mult (down p (factor M y p w)) v)) u
  | _, b, y, v, _ => finish b y v

def law (M : ℕ) (t : Tree) : Bits → Vec :=
  posterior M t M M (fun _ => 0)

end
end Prophet58.Rank
