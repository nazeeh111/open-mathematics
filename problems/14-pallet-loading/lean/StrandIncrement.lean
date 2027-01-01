import StrandEndpoints

/-!
The reader can inject a new endpoint seed without recomputing the opposite
pass. The invariant concerns the union of both tables. It never requires
the table receiving a far-end marker to be independently closed.
-/
namespace PalletLoading.Strands

def zeroTable : Table := fun _ _ => 0
def inject (lo a : Table) : Table := fun i j => max (lo i j) (a i j)
def push (n : ℕ) (p : ℤ) (c : Calendar) (lo a : Table) : Table :=
  sweep n p c (inject lo a)

structure Cert (m w n : ℕ) (p : ℤ) (c : Calendar) (lo hi : Table) (s : Bits) : Prop where
  left : Bounded m w n lo
  right : Bounded m w n hi
  marks : ∀ i j, i < m → j < w →
    (n < lo i j → 0 < hi i j) ∧ (n < hi i j → 0 < lo i j)
  valid : Valid m w n p c (visible n lo hi)
  covers : Covers m w n s (visible n lo hi)
  forced : ∀ f, Valid m w n p c f → Covers m w n s f → Covers m w n (visible n lo hi) f

variable {m w n i j k : ℕ} {p l : ℤ} {c d : Calendar} {s z : Bits} {lo hi a : Table}

theorem Cert.reachable (h : Cert m w n p c lo hi s) (ha : i < m) (hb : j < w)
    (hk : k ≤ n) : visible n lo hi i j k ↔ Reach m w n p c s i j k :=
  ⟨h.forced _ Reach.valid Reach.covers i j k ha hb hk,
   Reach.forced h.valid h.covers⟩

theorem Cert.endpoint_keys (h : Cert m w n p c lo hi s) (ha : i < m) (hb : j < w) :
    (0 < lo i j ↔ Reach m w n p c s i j 0) ∧
    (0 < hi i j ↔ Reach m w n p c s i j n) := by
  rw [←h.reachable ha hb (Nat.zero_le n), ←h.reachable ha hb (le_refl n)]
  have hm := h.marks i j ha hb
  unfold visible
  omega

theorem Cert.empty (m w n : ℕ) (p : ℤ) (c : Calendar) :
    Cert m w n p c zeroTable zeroTable (fun _ _ _ => False) where
  left := fun _ _ _ _ => Nat.zero_le _
  right := fun _ _ _ _ => Nat.zero_le _
  marks := by simp [zeroTable]
  valid := by constructor <;> simp [visible, zeroTable]
  covers := by simp [Covers]
  forced := by simp [Covers, visible, zeroTable]

theorem Cert.congr_sources (h : Cert m w n p c lo hi s)
    (he : ∀ i j k, i < m → j < w → k ≤ n → (z i j k ↔ s i j k)) :
    Cert m w n p c lo hi z where
  left := h.left
  right := h.right
  marks := h.marks
  valid := h.valid
  covers := fun i j k ha hb hk hx => h.covers i j k ha hb hk ((he i j k ha hb hk).mp hx)
  forced := fun f hf he' => h.forced f hf (fun i j k ha hb hk hx =>
    he' i j k ha hb hk ((he i j k ha hb hk).mpr hx))

theorem Cert.flip (h : Cert m w n p c lo hi s)
    (hc : ∀ f, Valid m w n p c f → Valid m w n p d (reflect n f))
    (hd : ∀ f, Valid m w n p d f → Valid m w n p c (reflect n f)) :
    Cert m w n p d hi lo (reflect n s) where
  left := h.right
  right := h.left
  marks := fun i j ha hb => (h.marks i j ha hb).symm
  valid := by
    apply (hc _ h.valid).congr_slice
    intro i j k _ _ hk
    unfold reflect visible
    omega
  covers := by
    intro i j k ha hb hk hx
    have hh := h.covers i j (n-k) ha hb (Nat.sub_le _ _) hx
    unfold visible at *
    omega
  forced := by
    intro f hf hs i j k ha hb hk hx
    have hv : Covers m w n s (reflect n f) := by
      intro i j k ha hb hk he
      apply hs i j (n-k) ha hb (Nat.sub_le _ _)
      unfold reflect
      rwa [show n-(n-k) = k by omega]
    have hr := h.forced _ (hd f hf) hv i j (n-k) ha hb (Nat.sub_le _ _)
    unfold reflect at hr
    rw [show n-(n-k) = k by omega] at hr
    apply hr
    unfold visible at *
    omega

theorem Cert.pass (hp : 0 < p) (h : Cert m w n p c lo hi s)
    (hb : Bounded m w n a) :
    Cert m w n p c (push n p c lo a) (mark n (push n p c lo a) hi)
      (fun i j k => s i j k ∨ k < a i j) := by
  have ht : Bounded m w n (inject lo a) :=
    fun i j x y => max_le (h.left i j x y) (hb i j x y)
  have he : ∀ i j, i < m → j < w → inject lo a i j ≤ push n p c lo a i j := by
    intro i j ha hb
    exact le_trans (le_max_left _ _) (raw_le_sweep p c ht ha hb)
  constructor
  · exact fun _ _ _ _ => sweep_le _ _ _ _ _ _
  · intro i j ha hj
    have old := h.right i j ha hj
    unfold mark
    split <;> omega
  · intro i j ha hj
    have old := h.marks i j ha hj
    have new := he i j ha hj
    unfold inject at new
    unfold mark
    split <;> omega
  · apply ((sweep_valid c hp ht).union h.valid).congr_slice
    intro i j k ha hj hk
    rw [mark_visible n _ _ hk]
    have new := he i j ha hj
    unfold inject at new
    change _ ↔ k < push n p c lo a i j ∨ visible n lo hi i j k
    unfold visible
    omega
  · intro i j k ha hj hk hx
    apply (mark_visible n _ _ hk).mpr
    have new := he i j ha hj
    unfold inject at new
    unfold visible
    rcases hx with hx|hx
    · have old := h.covers i j k ha hj hk hx
      unfold visible at old
      omega
    · left
      omega
  · intro f hf hs i j k ha hj hk hx
    have old := h.forced f hf (fun i j k x y z v => hs i j k x y z (Or.inl v))
    have seed : Covers m w n (fills (inject lo a)) f := by
      intro i j k hi hj hk hh
      rcases lt_max_iff.mp hh with hl|hr
      · exact old i j k hi hj hk (Or.inl hl)
      · exact hs i j k hi hj hk (Or.inr hr)
    rcases (mark_visible n _ _ hk).mp hx with hl|hr
    · exact sweep_forced hp ht hf seed i j k ha hj hk hl
    · exact old i j k ha hj hk (Or.inr hr)

theorem Cert.reverse_pass (hp : 0 < p) (h : Cert m w n p (leftCal l c) lo hi s)
    (hb : Bounded m w n a) :
    Cert m w n p (leftCal l c)
      (mark n (push n p (rightCal l n c) hi a) lo) (push n p (rightCal l n c) hi a)
      (fun i j k => s i j k ∨ n-k < a i j) := by
  have r := h.flip (fun _ hv => hv.reverse) (fun _ hv => hv.unreverse)
  have e := (r.pass hp hb).flip (fun _ hv => hv.unreverse) (fun _ hv => hv.reverse)
  apply e.congr_sources
  intro i j k _ _ hk
  simp only [reflect, show n-(n-k) = k by omega]

/-- A finite sequence of calls to propagate, with arbitrary batches of
    fresh seeds (zero or one for endpoint-only calls). -/
inductive Trace (m w n : ℕ) (p l : ℤ) (c : Calendar) : Table → Table → Bits → Prop where
  | empty : Trace m w n p l c zeroTable zeroTable (fun _ _ _ => False)
  | left {lo hi s a} : Trace m w n p l c lo hi s → Bounded m w n a →
      Trace m w n p l c (push n p (leftCal l c) lo a)
        (mark n (push n p (leftCal l c) lo a) hi) (fun i j k => s i j k ∨ k < a i j)
  | right {lo hi s a} : Trace m w n p l c lo hi s → Bounded m w n a →
      Trace m w n p l c (mark n (push n p (rightCal l n c) hi a) lo)
        (push n p (rightCal l n c) hi a) (fun i j k => s i j k ∨ n-k < a i j)

theorem Trace.cert (hp : 0 < p) (h : Trace m w n p l c lo hi s) :
    Cert m w n p (leftCal l c) lo hi s := by
  induction h with
  | empty => exact Cert.empty _ _ _ _ _
  | left _ hb ih => exact ih.pass hp hb
  | right _ hb ih => exact ih.reverse_pass hp hb

theorem Trace.feasible {ban : Bits} (hp : 0 < p) (h : Trace m w n p l c lo hi s) :
    (∃ f, Valid m w n p (leftCal l c) f ∧ Covers m w n s f ∧ Avoid m w n ban f) ↔
    Avoid m w n ban (before n lo hi) := by
  have cert := h.cert hp
  constructor
  · rintro ⟨f,hf,hs,hb⟩ i j k ha hj hk he hx
    exact hb i j k ha hj hk he (cert.forced _ hf hs i j k ha hj
      (by omega) ((before_ends hk).mp hx))
  · intro hb
    exact ⟨_, before_valid cert.valid,
      fun i j k ha hj hk hx => Or.inr (cert.covers i j k ha hj hk hx), hb⟩

end PalletLoading.Strands
