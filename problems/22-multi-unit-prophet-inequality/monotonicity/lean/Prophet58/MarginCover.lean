import Prophet58.MarginChoice
import Prophet58.MarginCoordinates
import Prophet58.MarginCorner
import Prophet58.MarginError

/-! Put both numerical outputs on the scale of the marked cost. -/
namespace Prophet58.Margin
noncomputable section
open Affine Ledger

variable {k M : ℕ}

/-- Membership requires an actual row of the specified tables, together
with its index domain and a match with its larger total. -/
def Recorded (first second : List Strip) (k M : ℕ) (b : ℝ) : Prop :=
  (∃ x, (Margin.Hit first k M x ∨ Margin.Hit second k M x) ∧ x.test = true ∧
     (x.lower:ℝ)/Ledger.S ≤ Moment.estimate x.l x.m - 3/20000*size x.l x.m ∧
     b = x.amount) ∨
  (∃ r ∈ areas, Applicable k M r.left ∧ r.test = true ∧ b = r.amount k M)

theorem certified {first second : List Strip}
    (p : cover 5 (fun _ => 15) 6000 13 first = true)
    (q : cover 16 (fun t => 44*t-1) 3000 13 second = true)
    (hk : 5 ≤ k) (hm : 13 ≤ M) (hr : k < 44*M) (hd : k*M < 5329*(k+M)) :
    ∃ b, Recorded first second k M b ∧ b ≤ allowed k M := by
  by_cases far : 6001 ≤ M ∨ (16 ≤ k ∧ 3001 ≤ M)
  · obtain ⟨r,hr',a,h⟩ := select_area k M hk far hd
    exact ⟨r.amount k M,Or.inr ⟨r,hr',a,h,rfl⟩,Area.bounds (by omega) (by omega) a h⟩
  have data : ∃ x, (Margin.Hit first k M x ∨ Margin.Hit second k M x) ∧ x.test = true := by
    by_cases u : k ≤ 15
    · obtain ⟨x,a,h⟩ := cover_sound p hk (fun _ _ => u) hm (by omega)
      exact ⟨x,.inl a,h⟩
    obtain ⟨x,a,h⟩ := cover_sound (k := k) q (by omega)
      (fun t e => show k ≤ 44*t-1 by omega) hm (by omega)
    exact ⟨x,.inr a,h⟩
  obtain ⟨x,h,a⟩ := data
  have near : InBox k M x := by
    rcases h with ⟨_,_,_,_,_,e⟩|⟨_,_,_,_,_,e⟩ <;> exact e
  obtain ⟨low,b⟩ := Box.bounds near a
  rw [Box.corner a] at b
  exact ⟨x.amount,.inl ⟨x,h,a,b,rfl⟩,low⟩

/-- A failure of the desired strict bound forces the actual marked cost
above *both* computed totals for an applicable, arithmetically checked
row. This theorem identifies what the external cost proofs must rule out. -/
def Excess (first second : List Strip) (k n : ℕ) : Prop :=
  ∃ i j, k = i+1 ∧ n = i+j+2 ∧ ∃ b, Recorded first second (i+1) (j+2) b ∧
    b ≤ allowed (i+1) (j+2) ∧ Compared i j b ∧
    Nonempty (Calibration i j) ∧ ∀ C : Calibration i j, b < cost (j+2) C.t

theorem alternative {first second : List Strip}
    (p : cover 5 (fun _ => 15) 6000 13 first = true)
    (q : cover 16 (fun t => 44*t-1) 3000 13 second = true)
    {n : ℕ} (hk : 1 ≤ k) (ht : k ≤ n) :
    Strict k n ∨ Excess first second k n := by
  by_cases h : Reach.outer k n
  · exact .inl (IID.outer_gap hk ht h)
  unfold Reach.outer at h
  have f : 5 ≤ k := by omega
  obtain ⟨i,rfl⟩ : ∃ i, k=i+1 := ⟨k-1,by omega⟩
  obtain ⟨j,rfl⟩ : ∃ j, n=i+j+2 := ⟨n-i-2,by omega⟩
  rw [show i+j+2+1-(i+1)=j+2 by omega,
      show i+j+2+1=i+1+(j+2) by omega] at h
  have m : 13 ≤ j+2 := by omega
  obtain ⟨b,entry,ub⟩ := certified p q f m (by omega) (by omega)
  push_cast at ub
  by_cases v : Strict (i+1) (i+j+2)
  · exact .inl v
  exact .inr ⟨i,j,rfl,rfl,b,entry,ub,compared (by omega) (by omega) ub,
    calibration i j,excess (by omega) (by omega) ub v⟩

end
end Prophet58.Margin
