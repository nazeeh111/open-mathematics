import PhaseRuns
import PhaseWords

/-! A sweep modelled by the continuing tiles and gaps at each vertical cut.
A tile of height a contributes to the first word (width b), and conversely.
No assertion about the geometry of the gaps is needed beyond the supplied
equal-height equations and the lists of continuing phases. -/
namespace PalletLoading.Phase
open List

variable {a b x l r m n u v : ℕ}

/-- Prefixing unchanged symbols preserves the exact edit price. -/
theorem Edits.prefix {α : Type*} {w z : List α} (c : List α) (h : Edits b w z n) :
    Edits b (c ++ w) (c ++ z) n := by
  induction h with
  | start => exact .start _
  | @step p s i j k y _ ih =>
    have head : Edits b (c ++ w) ((c ++ p) ++ replicate i y ++ s) k := by
      simpa only [append_assoc] using ih
    simpa only [append_assoc] using Edits.step (v:=j) head

theorem Edits.onGap {w z : List ℕ} (h : Edits b w z n) (phase i j : ℕ) :
    Edits b (replicate i phase ++ w) (replicate j phase ++ z) (n + price b i j) := by
  have head : Edits b (replicate i phase ++ w)
      ([] ++ replicate i phase ++ z) n := by
    simpa using h.prefix (replicate i phase)
  simpa using Edits.step (v:=j) head

/-- The old and new numbers of tiles of each height are i,j and u,v.
Only gaps with differing vacancy counts can cost anything. -/
theorem gap_price {i j : ℕ} (cop : Nat.Coprime a b)
    (height : a*i + b*j + l = a*u + b*v + r) :
    price b i u ≤ l+r ∧ price a j v ≤ l+r := by
  by_cases same : l = r
  · have eq : a*i + b*j = a*u + b*v := by omega
    have he := PalletLoading.countsCongruentOfSameHeight cop.symm eq
    have hf := PalletLoading.countsCongruentOfSameHeight (i:=j) (j:=v) (u:=i) (v:=u)
      cop (by omega)
    unfold price
    rw [if_pos he,if_pos hf]
    omega
  have hp := price_le b i u
  have hq := price_le a j v
  omega

structure Words where
  A : List ℕ
  B : List ℕ
  deriving DecidableEq, Repr

def Words.height (w : Words) (a b : ℕ) : ℕ := a*w.A.length + b*w.B.length
def Words.runCount (w : Words) := runs w.A + runs w.B
def constant (i j f g : ℕ) : Words := ⟨replicate i f,replicate j g⟩

/-- Parse one inter-column cut from bottom to top. Each persistent tile has
one phase on both sides. In each retiled gap, all departing and arriving
tiles of a given height have the phase of the cut x. The two final indices
count left and right vacancies separately. -/
inductive Cut (a b x : ℕ) : Words → Words → ℕ → ℕ → Prop
  | done : Cut a b x ⟨[],[]⟩ ⟨[],[]⟩ 0 0
  | stayA {w z : Words} {l r : ℕ} (f : ℕ) (rest : Cut a b x w z l r) :
      Cut a b x ⟨f::w.A,w.B⟩ ⟨f::z.A,z.B⟩ l r
  | stayB {w z : Words} {l r : ℕ} (f : ℕ) (rest : Cut a b x w z l r) :
      Cut a b x ⟨w.A,f::w.B⟩ ⟨z.A,f::z.B⟩ l r
  | gap {w z : Words} {l r : ℕ} (i j u v d e : ℕ)
      (eq : a*i + b*j + d = a*u + b*v + e) (rest : Cut a b x w z l r) :
      Cut a b x ⟨replicate i (x%b) ++ w.A, replicate j (x%a) ++ w.B⟩
        ⟨replicate u (x%b) ++ z.A, replicate v (x%a) ++ z.B⟩ (d+l) (e+r)

variable {w y z : Words}

theorem Cut.height (h : Cut a b x w z l r) :
    w.height a b + l = z.height a b + r := by
  induction h with
  | done => rfl
  | stayA _ _ ih | stayB _ _ ih =>
    simp only [Words.height,length_cons,Nat.mul_succ] at ih ⊢
    omega
  | gap i j u v d e eq _ ih =>
    simp only [Words.height,length_append,length_replicate,Nat.mul_add] at ih ⊢
    omega

theorem Cut.edits (h : Cut a b x w z l r) (cop : Nat.Coprime a b) :
    ∃ p q, Edits b w.A z.A p ∧ Edits a w.B z.B q ∧ p ≤ l+r ∧ q ≤ l+r := by
  induction h with
  | done => exact ⟨0,0,.start _,.start _,le_rfl,le_rfl⟩
  | stayA f _ ih =>
    obtain ⟨p,q,pa,pb,hp,hq⟩ := ih
    exact ⟨p,q,pa.prefix [f],pb,hp,hq⟩
  | stayB f _ ih =>
    obtain ⟨p,q,pa,pb,hp,hq⟩ := ih
    exact ⟨p,q,pa,pb.prefix [f],hp,hq⟩
  | gap i j u v d e eq _ ih =>
    obtain ⟨p,q,pa,pb,hp,hq⟩ := ih
    obtain ⟨ca,cb⟩ := gap_price cop eq
    exact ⟨_,_,pa.onGap (x%b) i u,pb.onGap (x%a) j v,by omega,by omega⟩

/-- A path of whole columns. L and R are endpoint vacancy counts.
D counts the vacancies in all columns, including both endpoints.
For the singleton path L=R=D, with that column counted once. -/
inductive Sweep (a b : ℕ) (start : Words) (L : ℕ) : Words → ℕ → ℕ → Prop
  | first : Sweep a b start L start L L
  | next {w z : Words} {l r D x : ℕ} (past : Sweep a b start L w l D)
      (cut : Cut a b x w z l r) : Sweep a b start L z r (D+r)

variable {L R D H K : ℕ}

theorem Sweep.height (path : Sweep a b w L z R D) :
    w.height a b + L = z.height a b + R := by
  induction path with
  | first => rfl
  | next _ h ih => exact ih.trans h.height

theorem Sweep.edits (path : Sweep a b w L z R D) (cop : Nat.Coprime a b) :
    ∃ p q, Edits b w.A z.A p ∧ Edits a w.B z.B q ∧
      p+L+R ≤ 2*D ∧ q+L+R ≤ 2*D := by
  induction path with
  | first => exact ⟨0,0,.start _,.start _,by omega,by omega⟩
  | next _ h ih =>
    obtain ⟨p,q,pa,pb,hp,hq⟩ := ih
    obtain ⟨s,t,sa,sb,hs,ht⟩ := h.edits cop
    exact ⟨_,_,pa.compose sa,pb.compose sb,by omega,by omega⟩

theorem height_budget (ha : 0 < a) (hb : 0 < b) (total : z.height a b ≤ H) :
    z.A.length / b + z.B.length / a ≤ H / (a*b) := by
  apply (Nat.le_div_iff_mul_le (Nat.mul_pos ha hb)).mpr
  have left := Nat.mul_le_mul_left a (Nat.div_mul_le_self z.A.length b)
  have right := Nat.mul_le_mul_left b (Nat.div_mul_le_self z.B.length a)
  have ea : z.A.length / b * (a*b) = a * (z.A.length / b * b) := by
    rw [← Nat.mul_assoc,Nat.mul_comm _ a,Nat.mul_assoc]
  have eb : z.B.length / a * (a*b) = b * (z.B.length / a * a) := by
    rw [← Nat.mul_assoc,Nat.mul_comm _ b]
  rw [Nat.add_mul,ea,eb]
  exact le_trans (Nat.add_le_add left right) total

private theorem sum_runs {rA rB p q a' b' h d l r : ℕ}
    (ha : rA ≤ 2 * (p + a' + 1) - 1) (hb : rB ≤ 2 * (q + b' + 1) - 1)
    (sum : a' + b' ≤ h) (hp : p+l+r ≤ 2*d) (hq : q+l+r ≤ 2*d) :
    rA + rB + 4*(l+r) ≤ 2*h + 8*d + 2 := by omega

private theorem average_runs {rA rB p q s t a' b' h d d' l r k m : ℕ}
    (ha : rA ≤ 2 * (p + a' + 1) - 1) (hb : rB ≤ 2 * (q + b' + 1) - 1)
    (hc : rA ≤ 2 * (s + a' + 1) - 1) (hd : rB ≤ 2 * (t + b' + 1) - 1)
    (sum : a' + b' ≤ h) (hp : p+l+m ≤ 2*d) (hq : q+l+m ≤ 2*d)
    (hs : s+m+r ≤ 2*d') (ht : t+m+r ≤ 2*d') (spent : d+d'=k+m) :
    rA + rB + 2*(l+r) ≤ 2*h + 4*k + 2 := by
  have left := sum_runs ha hb sum hp hq
  have right := sum_runs hc hd sum hs ht
  omega

/-- Bound at the last column of any prefix. No extension to a complete
packing is needed. Endpoint credits are kept explicitly. -/
theorem prefix_bound {f g : ℕ} (ha : 0 < a) (hb : 0 < b) (cop : Nat.Coprime a b)
    (path : Sweep a b (constant m n f g) L z R D)
    (wall : (constant m n f g).height a b + L = H) :
    z.runCount + 4*(L+R) ≤ 2*(H/(a*b)) + 8*D + 2 := by
  have total := path.height
  have credit := height_budget (z:=z) ha hb (H:=H) (by omega)
  obtain ⟨p,q,pa,pb,hp,hq⟩ := path.edits cop
  change Edits b (replicate m f) z.A p at pa
  change Edits a (replicate n g) z.B q at pb
  have aRuns := phase_runs hb pa
  have bRuns := phase_runs ha pb
  exact sum_runs aRuns bRuns credit hp hq

/-- At a column of a complete history the two wall bounds may be
combined. The shared column's vacancies M were included in both paths. -/
theorem interior_bound {f g h j M D' : ℕ} (ha : 0 < a) (hb : 0 < b)
    (cop : Nat.Coprime a b)
    (before : Sweep a b (constant m n f g) L y M D)
    (after : Sweep a b y M (constant u v h j) R D')
    (spent : D + D' = K + M)
    (wall : (constant m n f g).height a b + L = H) :
    y.runCount + 2*(L+R) ≤ 2*(H/(a*b)) + 4*K + 2 := by
  have total := before.height
  have credit := height_budget (z:=y) ha hb (H:=H) (by omega)
  obtain ⟨p,q,pa,pb,hp,hq⟩ := before.edits cop
  obtain ⟨s,t,sa,sb,hs,ht⟩ := after.edits cop
  change Edits b (replicate m f) y.A p at pa
  change Edits a (replicate n g) y.B q at pb
  change Edits b y.A (replicate u h) s at sa
  change Edits a y.B (replicate v j) t at sb
  have a₁ := phase_runs hb pa
  have b₁ := phase_runs ha pb
  have a₂ := phase_runs hb sa.reverse
  have b₂ := phase_runs ha sb.reverse
  exact average_runs a₁ b₁ a₂ b₂ credit hp hq hs ht spent

#print axioms gap_price
#print axioms Cut.height
#print axioms Cut.edits
#print axioms Sweep.edits
#print axioms height_budget
#print axioms prefix_bound
#print axioms interior_bound
end PalletLoading.Phase
