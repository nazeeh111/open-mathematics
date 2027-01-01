import CellWeights

/-!
A boundary tape is viewed through its two lists of depths. Shuffling
the lists preserves the weighted area for any residue on either
tile modulus. This includes zero-depth contacts.
-/
namespace PalletLoading.Cells.Section

def depths (t : Bool) (s : List Contact) : List ℕ :=
  (s.filter (fun u => u.face.kind == t)).map Contact.depth

structure SameTape (e f : Tape) : Prop where
  low : e.low = f.low
  high : e.high = f.high
  wall : e.wall = f.wall
  lists : ∀ t, depths t e.contacts = depths t f.contacts

structure SameBoundary (F G : Frame) : Prop where
  west : SameTape F.west G.west
  east : SameTape F.east G.east
  south : SameTape F.south G.south
  north : SameTape F.north G.north

/-- The weights on projected depths need not be residue indicators. -/
def sequenceCost (m x w : ℕ) (weight : ℕ → ℤ) : ℕ → List ℕ → ℤ
  | _, [] => 0
  | p, d::ds =>
    intervalSum (indicator m x) p w * weight d + sequenceCost m x w weight (p+w) ds

variable {a b m W H p q : ℕ} {e f : Tape} {s : List Contact}

theorem sequence_shift {n w : ℕ} (pm : 0 < m) (alt : w = m ∨ n = m)
    (weight : ℕ → ℤ) (x p : ℕ) (ds : List ℕ) :
    sequenceCost m x w weight (p+n) ds = sequenceCost m x w weight p ds := by
  induction ds generalizing p with
  | nil => rfl
  | cons d u ih =>
    have matchCost : intervalSum (indicator m x) (p+n) w =
        intervalSum (indicator m x) p w := by
      rcases alt with rfl|h
      · rw [interval_full _ _ _ pm,interval_full _ _ _ pm]
      · exact interval_same _ _ _ (by rw [h,Nat.add_mod_right])
    rw [sequenceCost,sequenceCost,matchCost,Nat.add_right_comm p n w,ih]

def contactCost (a b m x : ℕ) (weight : ℕ → ℤ) (f : Contact) : ℤ :=
  intervalSum (indicator m x) f.face.start (width a b f.face.kind) * weight f.depth

theorem split_cost (pm : 0 < m) (both : a = m ∨ b = m)
    (line : Line a b p q (s.map Contact.face)) (weight : ℕ → ℤ) (x : ℕ) :
    total s (contactCost a b m x weight) =
    sequenceCost m x b weight p (depths false s) +
    sequenceCost m x a weight p (depths true s) := by
  induction s generalizing p with
  | nil => simp [depths,sequenceCost]
  | cons u s ih =>
    cases line with
    | cons _ tail =>
      have low : depths false (u::s) =
          if u.face.kind then depths false s else u.depth :: depths false s := by
        cases h : u.face.kind <;> simp [depths,List.filter_cons,h]
      have high : depths true (u::s) =
          if u.face.kind then u.depth :: depths true s else depths true s := by
        cases h : u.face.kind <;> simp [depths,List.filter_cons,h]
      rw [total_cons,ih tail,low,high]
      unfold contactCost
      cases hk : u.face.kind
      · simp only [width,Bool.false_eq_true,if_false]
        rw [sequenceCost,sequence_shift pm both]
        omega
      · simp only [width,if_true]
        rw [sequenceCost,sequence_shift pm both.symm]
        omega

theorem tape_cost (he : Proper a b W H e) (hf : Proper a b W H f)
    (matchData : SameTape e f) (pm : 0 < m) (both : a = m ∨ b = m)
    (weight : ℕ → ℤ) (x : ℕ) :
    total e.contacts (contactCost a b m x weight) =
      total f.contacts (contactCost a b m x weight) := by
  cases hw : e.wall with
  | false =>
    have fw := matchData.wall.symm.trans hw
    rw [split_cost pm both (he.fills hw),split_cost pm both (hf.fills fw),
      matchData.lists,matchData.lists,matchData.low]
  | true =>
    have fw := matchData.wall.symm.trans hw
    rw [(he.empty hw).2.2,(hf.empty fw).2.2]

def edgeCost (g : ℕ → ℤ) (H : ℕ) (far : Bool) (d : ℕ) : ℤ :=
  intervalSum g (if far then H-d else 0) d

theorem horizon_score (h : Proper a b W H e) (m x : ℕ) (g : ℕ → ℤ) (far : Bool) :
    score W H (indicator m x) g (fun i j => horizon a b H i far e j) =
      total e.contacts (contactCost a b m x (edgeCost g H far)) := by
  unfold horizon
  rw [score_total]
  apply total_eq
  intro c hc
  have fit : (if far then H-c.depth else 0) + c.depth ≤ H := by
    have hd := h.depth c hc
    split <;> omega
  exact score_product (h.fit hc) fit _ _

theorem horizon_same (he : Proper a b W H e) (hf : Proper a b W H f)
    (same : SameTape e f) (pm : 0 < m) (both : a = m ∨ b = m)
    (x : ℕ) (g : ℕ → ℤ) (far : Bool) :
    score W H (indicator m x) g (fun i j => horizon a b H i far e j) =
    score W H (indicator m x) g (fun i j => horizon a b H i far f j) := by
  rw [horizon_score he,horizon_score hf]
  exact tape_cost he hf same pm both _ _

theorem panel_same (he : Proper a b H W e) (hf : Proper a b H W f)
    (same : SameTape e f) (pm : 0 < m) (both : a = m ∨ b = m)
    (y : ℕ) (g : ℕ → ℤ) (far : Bool) :
    score W H g (indicator m y) (fun i j => sidePanel a b W H i far e j) =
    score W H g (indicator m y) (fun i j => sidePanel a b W H i far f j) := by
  simp only [sidePanel,score_add,same.low,same.high,tape_turn]
  have sw (u : Tape) :
      score W H g (indicator m y) (fun i j => horizon a b W j far u i) =
      score H W (indicator m y) g (fun j i => horizon a b W j far u i) :=
    score_swap _ _ _ _ (fun j i => horizon a b W j far u i)
  rw [sw e,sw f,horizon_same he hf same pm both]

end PalletLoading.Cells.Section
