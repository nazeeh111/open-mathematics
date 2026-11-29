import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

namespace PalletLoading.DefectConstruction

/-- Layout derivations use unit vacancies, homogeneous grids, vertical cuts, and a
five-rectangle window. The window's four outer rectangles start at
`(0,0), (l+c,0), (l,d+e), (0,d)`, and its center starts at `(l,d)`. -/
inductive Layout (a b : ℕ) : ℕ → ℕ → ℕ → Prop
  | vacancy : Layout a b 1 1 1
  | grid (p q : ℕ) : Layout a b (p*a) (q*b) 0
  | rotated (p q : ℕ) : Layout a b (p*b) (q*a) 0
  | beside {w w' h k k' : ℕ} :
      Layout a b w h k → Layout a b w' h k' → Layout a b (w+w') h (k+k')
  | above {w h h' k k' : ℕ} :
      Layout a b w h k → Layout a b w h' k' → Layout a b w (h+h') (k+k')
  | window {l r d u c e k₀ k₁ k₂ k₃ k₄ : ℕ} :
      Layout a b (l+c) d k₀ → Layout a b r (d+e) k₁ →
      Layout a b (r+c) u k₂ → Layout a b l (u+e) k₃ → Layout a b c e k₄ →
      Layout a b (l+c+r) (d+e+u) (k₀+k₁+k₂+k₃+k₄)

/-- Each natural grid cell belongs to exactly one region inside a window and
to no region outside it. Half-open coordinates allow adjacent rectangles to touch. -/
theorem windowCellPartition (l r d u c e x y : ℕ) :
    (if x < l+c ∧ y < d then 1 else 0) +
    (if l+c ≤ x ∧ x < l+c+r ∧ y < d+e then 1 else 0) +
    (if l ≤ x ∧ x < l+c+r ∧ d+e ≤ y ∧ y < d+e+u then 1 else 0) +
    (if x < l ∧ d ≤ y ∧ y < d+e+u then 1 else 0) +
    (if l ≤ x ∧ x < l+c ∧ d ≤ y ∧ y < d+e then 1 else 0) =
    (if x < l+c+r ∧ y < d+e+u then 1 else 0) := by
  split <;> split <;> split <;> split <;> split <;> split <;> omega

theorem Layout.area {a b w h k : ℕ} (layout : Layout a b w h k) :
    ∃ n : ℕ, w*h = n*(a*b)+k := by
  induction layout with
  | vacancy => exact ⟨0, by simp⟩
  | grid p q => exact ⟨p*q, by ring⟩
  | rotated p q => exact ⟨p*q, by ring⟩
  | @beside w w' h k k' _ _ ih ih' =>
      obtain ⟨n, hn⟩ := ih
      obtain ⟨n', hn'⟩ := ih'
      refine ⟨n+n', ?_⟩
      calc
        _ = w*h+w'*h := by ring
        _ = _ := by rw [hn, hn']; ring
  | @above w h h' k k' _ _ ih ih' =>
      obtain ⟨n, hn⟩ := ih
      obtain ⟨n', hn'⟩ := ih'
      refine ⟨n+n', ?_⟩
      calc
        _ = w*h+w*h' := by ring
        _ = _ := by rw [hn, hn']; ring
  | @window l r d u c e k₀ k₁ k₂ k₃ k₄ _ _ _ _ _ ih₀ ih₁ ih₂ ih₃ ih₄ =>
      obtain ⟨n₀, h₀⟩ := ih₀
      obtain ⟨n₁, h₁⟩ := ih₁
      obtain ⟨n₂, h₂⟩ := ih₂
      obtain ⟨n₃, h₃⟩ := ih₃
      obtain ⟨n₄, h₄⟩ := ih₄
      refine ⟨n₀+n₁+n₂+n₃+n₄, ?_⟩
      calc
        _ = (l+c)*d + r*(d+e) + (r+c)*u + l*(u+e) + c*e := by ring
        _ = _ := by rw [h₀, h₁, h₂, h₃, h₄]; ring

def leftLeg (a : ℕ) : ℕ → ℕ
  | 0 => a*(2*a+1)
  | t+1 => 2*leftLeg a t

def armHeight (a : ℕ) : ℕ → ℕ
  | 0 => 2*(a*(a+1))+1
  | t+1 => 2*armHeight a t+a

theorem family (a t : ℕ) :
    Layout a (a+1) (leftLeg a t+(a+1)) (armHeight a t) (2^t) ∧
    a ∣ leftLeg a t ∧ (a+1) ∣ (armHeight a t+a) := by
  induction t with
  | zero =>
      let b := a+1
      let D := a*b
      have horizontal : Layout a b (D+1) D 0 := by
        have band : Layout a b b (a*b) 0 := by
          simpa [Nat.mul_comm] using (Layout.rotated (a:=a) (b:=b) 1 b)
        have blocks := Layout.beside (Layout.grid (a:=a) (b:=b) a a) band
        convert blocks using 1
      have vertical : Layout a b D (D+1) 0 := by
        have band : Layout a b (a*b) b 0 := by
          simpa [Nat.mul_comm] using (Layout.grid (a:=a) (b:=b) b 1)
        have blocks := Layout.above (Layout.rotated (a:=a) (b:=b) a a) band
        convert blocks using 1
      refine ⟨?_, ?_, ?_⟩
      · have blocks := Layout.window horizontal vertical horizontal vertical Layout.vacancy
        convert blocks using 1 <;> simp [leftLeg, armHeight, D, b] <;> ring
      · exact ⟨2*a+1, rfl⟩
      · exact ⟨2*a+1, by simp [armHeight]; ring⟩
  | succ t ih =>
      obtain ⟨packing, hleft, hheight⟩ := ih
      let l := leftLeg a t
      let h := armHeight a t
      let b := a+1
      have filler : Layout a b l (h+a) 0 := by
        obtain ⟨p, hp⟩ := hleft
        obtain ⟨q, hq⟩ := hheight
        have blocks := Layout.grid (a:=a) (b:=b) p q
        convert blocks using 1 <;> simp [l, h, b, hp, hq, Nat.mul_comm]
      have center : Layout a b b a 0 := by
        simpa using (Layout.rotated (a:=a) (b:=b) 1 1)
      have blocks := Layout.window packing filler packing filler center
      refine ⟨?_, ?_, ?_⟩
      · convert blocks using 1 <;> simp [leftLeg, armHeight, pow_succ] <;> ring
      · simpa [leftLeg] using (dvd_mul_of_dvd_right hleft 2)
      · have equality : armHeight a (t+1)+a = 2*(armHeight a t+a) := by
          simp [armHeight]
          ring
        rw [equality]
        exact dvd_mul_of_dvd_right hheight 2

theorem closedLeg (a t : ℕ) : leftLeg a t = 2^t*(a*(2*a+1)) := by
  induction t with
  | zero => simp [leftLeg]
  | succ t ih =>
      rw [leftLeg, ih, pow_succ]
      ring

theorem closedHeight (a t : ℕ) : armHeight a t+a = 2^t*((a+1)*(2*a+1)) := by
  induction t with
  | zero => simp [armHeight]; ring
  | succ t ih =>
      calc
        _ = 2*(armHeight a t+a) := by rw [armHeight]; ring
        _ = _ := by rw [ih, pow_succ]; ring

/-- The four congruences are written as divisible differences to avoid subtraction. -/
theorem residueDifferences (a t : ℕ) (ha : 0 < a) :
    (a ∣ leftLeg a t+(a+1)-1) ∧
    (a ∣ armHeight a t-2^t) ∧
    (a+1 ∣ leftLeg a t+(a+1)-2^t) ∧
    (a+1 ∣ armHeight a t-1) := by
  have hp : 0 < (2:ℕ)^t := Nat.pow_pos (by decide)
  have h₁ : leftLeg a t+(a+1) = a*(2^t*(2*a+1)+1)+1 := by rw [closedLeg]; ring
  have h₂ : armHeight a t = a*(2^t*(2*a+3)-1)+2^t := by
    obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hp)
    change (2 : ℕ)^t = k+1 at hk
    have h := closedHeight a t
    rw [hk] at h ⊢
    have hh : (k+1)*(2*a+3)-1 = k*(2*a+3)+(2*a+2) := by
      have he : (k+1)*(2*a+3) = k*(2*a+3)+(2*a+2)+1 := by ring
      omega
    rw [hh]
    have he : a*(k*(2*a+3)+(2*a+2))+(k+1)+a =
        (k+1)*((a+1)*(2*a+1)) := by ring
    omega
  obtain ⟨c,hc⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt ha)
  change a = c+1 at hc
  have h₃ : leftLeg a t+(a+1) = (a+1)*(2^t*(2*c+1)+1)+2^t := by
    rw [closedLeg, hc]
    ring
  have h₄ : armHeight a t = (a+1)*(2^t*(2*a+1)-1)+1 := by
    obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hp)
    change (2 : ℕ)^t = k+1 at hk
    have h := closedHeight a t
    rw [hk] at h ⊢
    have hh : (k+1)*(2*a+1)-1 = k*(2*a+1)+2*a := by
      have he : (k+1)*(2*a+1) = k*(2*a+1)+2*a+1 := by ring
      omega
    rw [hh]
    have he : (a+1)*(k*(2*a+1)+2*a)+1+a =
        (k+1)*((a+1)*(2*a+1)) := by ring
    omega
  exact ⟨by simp [h₁], by simp [h₂], by simp [h₃], by simp [h₄]⟩

theorem separatedVacancyFamily (t : ℕ) :
    let a := 2^t+2
    Layout a (a+1) (leftLeg a t+(a+1)) (armHeight a t) (2^t) :=
  (family _ _).1

#print axioms separatedVacancyFamily
#print axioms Layout.area
#print axioms windowCellPartition
#print axioms residueDifferences

end PalletLoading.DefectConstruction
